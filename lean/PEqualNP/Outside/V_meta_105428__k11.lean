import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105428__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xeac8e000eac8e000eac00000eac00000eac8e000eac8e000eac00000eac00000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffeac8e000eac00000eac00000ffffffffeac8e000eac00000eac00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (9, 25), (11, 27), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 25), (18, 22), (19, 23), (19, 27), (19, 83), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (67, 83), (69, 77), (70, 78), (70, 86), (71, 79), (71, 87), (73, 77), (73, 89), (74, 78), (75, 79), (75, 91), (76, 77), (76, 78), (81, 83), (81, 89), (82, 83), (82, 86), (84, 86), (85, 87), (85, 93), (88, 89), (90, 91), (90, 94), (92, 93), (92, 94)]
def r1sG : List Nat := [6, 7, 9, 11, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28, 67, 69, 70, 70, 71, 71, 73, 73, 74, 75, 75, 76, 76, 81, 81, 82, 82, 84, 85, 85, 88, 90, 90, 92, 92]
def r2sG : List Nat := [22, 23, 25, 27, 29, 77, 30, 78, 31, 79, 25, 22, 23, 27, 83, 22, 23, 29, 25, 27, 30, 29, 30, 83, 77, 78, 86, 79, 87, 77, 89, 78, 79, 91, 77, 78, 83, 89, 83, 86, 86, 87, 93, 89, 91, 94, 93, 94]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [99021734353174]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc00f80fe07c03fcc70c1f6383f330c39e987bcb06337983773effffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff254fffd5ffc2feb7e27fce78dbf739bf3b3db9ed9fbcb5e7779af773effffff8042a0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (9, 25), (11, 27), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 25), (18, 22), (19, 23), (19, 27), (19, 83), (20, 22), (21, 23), (21, 29), (24, 25), (26, 27), (26, 30), (28, 29), (28, 30), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 106), (43, 59), (43, 107), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 116), (53, 55), (53, 61), (53, 117), (56, 57), (56, 120), (58, 59), (58, 62), (58, 122), (60, 61), (60, 62), (60, 124), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 78), (76, 108), (80, 112), (81, 83), (81, 89), (81, 113), (82, 83), (82, 86), (82, 114), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124)]
def r1sG : List Nat := [6, 7, 9, 11, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 19, 20, 21, 21, 24, 26, 26, 28, 28, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 41, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 53, 56, 56, 58, 58, 58, 60, 60, 60, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 73, 73, 73, 74, 74, 75, 75, 75, 76, 76, 76, 80, 81, 81, 81, 82, 82, 82, 84, 84, 85, 85, 85, 88, 88, 90, 90, 90, 92, 92, 92]
def r2sG : List Nat := [22, 23, 25, 27, 29, 77, 30, 78, 31, 79, 25, 22, 23, 27, 83, 22, 23, 29, 25, 27, 30, 29, 30, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 104, 57, 105, 106, 59, 107, 108, 61, 109, 62, 110, 63, 111, 112, 57, 113, 54, 114, 55, 59, 115, 54, 116, 55, 61, 117, 57, 120, 59, 62, 122, 61, 62, 124, 96, 97, 98, 83, 99, 100, 77, 101, 78, 86, 102, 79, 87, 103, 104, 77, 89, 105, 78, 106, 79, 91, 107, 77, 78, 108, 112, 83, 89, 113, 83, 86, 114, 86, 116, 87, 93, 117, 89, 120, 91, 94, 122, 93, 94, 124]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [99021734419222, 78268050118989, 99322126997075, 93678422351955, 101220471103565, 82683611649561, 101357823877198, 20956409187606, 82769171913037, 78285128931667, 21196927015702, 78285158899795, 82528655794253, 82666096629325, 56278153121049, 82666210091085, 101478167025229, 101357941514317, 93524109104665, 56278219831606, 101460869715534, 15780973320982]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 47
  | 7 => 570
  | 8 => 603
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf5d78a13f3139844df4548b4c9439cb4c067cfb8c001035dbe74452dbd58f4f8bb22420db96108cfb3d276a7b2b15729af516600a1c28151a1373b579bd9d0d68cf978fa8cdb9e198b72df2387b76a017d8064d1789afcba6ba43825651866255f93c5ed5e0cd01e5bbe0abb591d6efc591270ca558b55a3542f470d4a722e713daf0b163b605ea7378053da3701c37130d6b87e2db2f07e2a0b22fc275e69d925f06eca17f6bf5a13f9e9c2133958aa0549c06c03eb20ac0215ac44
  | 7, 0 => 0x122445001217d218120d0f3e11113fdd10d0e7411090d4930faae4700fa412380f5e5ebb0f2ad1fc0e6fa2b50e602a860e3a65150e150fb00de4d43d0d69f8b30d46f84d0cfefdb80c51f0e90bc4e2d70b4e86960a6e173a0a35e04f0983d0930975d7d209380fd40934966c08ff05a50891d3ec085c46f50800c97f07ca5b8c07c4f17b079798d6074f5184072f7f9a06e6a5af06d3b6a90679547206702c4b065e0f15060a6a3f05adbcb605936841052a474c04bc783903d8d98203d14905037b89870346024903037fac02d6b5970285c8da02608f560232ae4b0220a75201c0a2e7014b17eb00fe0bba00e3454100dcd761006590fa005db2ab0013caee
  | 7, 1 => 0x23981680231151c222ee6797228d49a22277646121c76e4920e5525020d44a1520b904b82095c482208e22142014f6c61fa8382e1ebb6f221ea09f651cd9d5571cbc460c1caf01861ca899fe1c9b82401c92a7e71c5f6c3a1c1b4f211bf5e1041aefe2661ae869901ad303bf1a8af6b41a64ce491a57b1961a48036e1a35a33b19f6988819a3723619724b94195e111b193520121931313f19011df918fa936918c6294d185335d217f3691517c4581e17b4472e173e0bcc1686e597166030cc165ad6cc164c7bca15e7beba14e5f051146ac20b144725c413f7d32513db80c413cca60e138e4896137d159a135c295e130cb9c812a6342412373fbc12344f22
  | 7, 2 => 0x30e893b330df926030c1874830bde471305d900f30166e862fa77c282f4f3ae72f45eb3b2f2f63272f2ce4cc2e2d98992e2af0ab2e0c5d4a2df7d7e62db8c1c32daf0cc52d8fa4172d709e112d3c4e342cc663a72c76e7bc2c6d3bcb2c5edd722c46766c2bb7946e2ba14e5f2b895bc02b87e9732b6264c42b4d2cc72b4cf2762b2ee6b12b2a4f652ae907422aa9d01f2a23f4e029ffda8d29e3487529d8b8d129689b0728e9e73f28e7344628a985ec2899f5ac28727a4427b71d74278b7ca5274327e326bde4b6268b5817265d765725c49196259602d1254d36b024e08d72249ed592244f18fe241e76af24115f1d23daaaca23d66c0123cde1d623ad2b28
  | 7, 3 => 0x446036eb4434ab2044046dfa434e2aa442e5da05428bfec1424e597a4234e402421dfd194211d02241ee1c4e41d9dc8d41c9edef41929f4341473f4b413538524128b85840f0e39e40c821be406732c94062af31400fab323ff7a18b3f3f760b3ea0d5ee3e0d8eb23e06d4c33df1af803da1925e3d6d90453cabcc2d3c5a87423c1464d73bdd40a63b9b79313b8dcaae3b8a2cb03af7f12a3a1d5fe839cb3ccd39a480be386169bc3852705d38095fd837235dc3367e9fd23675ac1535d2ac5935001e8d34fe19b3348dc0ab347febe2341521d833e070d533a2557d335a973e331534613304734332f7a626328181fc327dfa0532607e9c32574ada3104ac25
  | 7, 4 => 0x5a25d2055a04736659b50b9859aaf6c459a76437599c6c065867eba657b3b7685795859a577cac465778c06b57725e56575d7b0e571c0e9657070c4f568b717456175cb85574ae3e556ef3b354c5c3a1549072755473c18d5462dc1653b74a9a533f520a530a146a52dad344520526955144c9665127d968508cb8124f56601e4f3dc68f4f29e0d14eb8a3384e6690584e5f7b5c4d5727714cdeec904c4a486a4bf21a1e4ba1a81c4b81d44b4b4d97c54b4903c74afb74aa4af7ca634ad973d749dd75b74991c11b496aa61e4935677448eba98648d1af4748a6f85548a0f85a484b38dc48471d1647f53279472c79c247025da046837f8b44f1f742449cab7f
  | 7, 5 => 0x70607915705255ab7001187e6ed12c216e872d706e295eb96def1a866cf2dada6cf2899a6cea09f46cd6c8606c15e9156ac05b686a395ca76a1c891469fa57be69b08a83699823836810395f679e92206770f1946747949566fc8cd366b9bbb666b227d966a7d9e965f834e665d0d27e65a3f96a65a1aa9e6546fc1964e7d4c564e4a61b64598769640b0b21637407306297adce6275014361b8fef3617e618d6131b59c61072352601628c45fe8db155fbf91bb5f8fb3395f5fcfd65f3041385e0501665dfd2e695dcc6e765da43b845d81b6995ca815a85c6f7e7f5c09abb45bff5dc45beec3b25b5bdba75b2b97465aa9b1995a9addfb5a659f515a3f1ea5
  | 7, 6 => 0x91945fd9918535209113a2ba90faa9728ff1716e8fe15a178fdbb7558f599bbe8f212ce38e8f31768d32f1478a6c67b389a81592894cb10488eecc6487e6404787c77d858793ea2f86d07f6f85d32e1385337068848f9194847892e484554d618406884283b3d1098395fa1282af60f182649a208159c9f08120be188059dc05800163fe7f7740317f0d5c5f7e4275977e1a41d17da3ab0a7d6d98b07d58310d7d475ee27b92d5907b7562417b6994847b4e4f277a618aea785591a878273e62775bb92976f25705768628ac75fad05975f169c575d6697375904a5874d1d763734c64ea7318b3507261ed7971f0a601719899b970abd6ca709007b3708c04e0
  | 7, 7 => 0xb9375b9fb9355c5ab89a4bd5b84bc6d0b7ea6d47b6b87180b5f12616b5a4d64fb5663557b55bb435b530286ab4098ec8b2de4f3db1c24a7fb07fffe4affadb47afc067caaf44ccefadc0bf04ad87244fac5bd2c7ab96faafaafa63baaa9420a4aa1d5a1ca9e134e3a92d13a9a8a488f4a6478cf2a5fb676fa5d11986a5b70c88a58839a3a5131d6fa4e76e44a3fff08da3ea7307a3d0fcc8a16d9a7da12ecd69a11191f49ef5815a9ec525f09e2165459d1992669cc06a8a9ca0039b9c542b6c9a552cae9a3c17a69a1f04419a1ae87b99ffa31e9979e3b998b8596998b0fd069886f9ef97acbdb196ec295d968d516b93e2e59293da54a193646bf09334d6a1
  | 7, 8 => 0xfd9c6aa0fc792c06fc5978d2fa2f57b3f0c94cbfea86bbddea4dbb54e9ecc5f3e9d6bf0ce95de944e5d3c32de53031e4e2e25028e14cbadcdf9914e2df7e4a35df5e8ecfdeea97d0d9ec8cf9d8c49050d8bcdf0bd74b9fccd72631afd627f433d606e056d4a27a0dd39c51fed28a48fcd22da76ad229cd8fd01640fcce860bb7ce7fff8fce4e1258cded8847cdb60cafcd3d5fe9cd221a8ccc785317cc478247c952a32ec945605bc8ec387fc820d431c45af3f8c2dfd697c2d5e48fc1ef4465c047c27ec000232dbfee87bcbda6d551bd816734bc8c5f21bc0d280cbbf1e2afbb754ed7b94cd0e8
  | 8, 0 => 0xdadfa5a0d82bce40d3268a60c773f860c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a318f150a1fa6d609de22d109d68ccf08f35af2089092cb0833f08107db97c807c4f17b078c2302074f616d074f5184072f7f9a0703f3cf06d3b6a9069910f8068a02260674480d05dedabf053879fc04d9263804c0635404a55b440449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d030280728c024505f001dbcf0801701e9d01556713012c9525011ae94c00e490f200e34df100ddf2a300dcd76100cfb35b00c2c4c70028e6e600274461
  | 8, 1 => 0x1dca0a4a1d7eda631d6cc1251d29cf891cca14431c4f9d401c429a3b1bfa5e071b23c1681afe2ed51a8a871e1a69146e1a64ce491a017ca419cec22119adf71319629407194af0fa191da05119056fde18d249fc17beeb92179e92531795e89716fa6d0e168f19c1166637bb15ecdf7b15d5932115c9f8f41526407d14e4c63813e03d4013d5d67113b9b299137f559c13753dcd13172ba712d340b412859ef0127e0843120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b10cf47f7100ddd37100673930fd78a7a0fccaf800fc3b1df0f43a3cf0f3fa5900f0eb80d0ebf39420ebc67fb0e0eabe20e0815b50dd52f760dcb36fc
  | 8, 2 => 0x30f8a76830ef0df930be63352efa42272ee480802ecb0af82eaf12402e5ad0f42e4d59812de250752d9c2f0a2d8fa4172ca599e42c54b4db2c11e6672c07c3d52b7606152b6edaf12b61d0852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c14690298a64c92946da2728e43b1e28d33cda28c93b4a28775138281f543527b71d742770017726404a90263c19f42629e4ba2617efd52603f20d2591e646254a64ef25050bbd24ebbc0224582c842406283b23d66c0123d4433c23c8f7f12337f35b230d28dd22a83ace22643afd224ab55922406769211ed87820d53b2f20d44a15209a6c6e2073dbac1f598dcd1f233dd11dedaf2f
  | 8, 3 => 0x416b83fa41579f7d4129e34b41063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993fa2db913f6bf1183f3c68383ea9d6383e8e344a3e70b6583dd5d1c13d5b38783d4653de3d421e443c82caf53c5a87423c1a0eb13bef7fd43b7a38d33b6409d33ac240543ab903833a93fdb63958a0f3394fb8b4392c4c5d38e1339038b59803386f3fd6379bce51378e462f37839df3375cae673758d8c136c21e2336b8da2f3674907336703f8936650291360b263135d682b235c8138a353ad8eb351f28e73517af45343d60ba340a2dc333fa8a6f33ec113e3380ffa732f7a626326090e2321af59831f8b32431cd2cc231caa44b316461b0315793513152d1b9
  | 8, 4 => 0x5975dd8458d9d41758afec95586cdc5d5709eed657071c3856e8bb2356cab36256bc14ea55ca6f1f555817c954faa4b653af9a6d536d36bc52f4ce4052d9dbb352b0a2c65288adbf51b693ab5169f3c25146eedb50a5f51e4fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ea4dd984d0926484c976bcf4b8bd0864b7de2204b68370a4a3e1242493fdda948c49ed04881287348262bfc47aa86504747e7a8473ca4804732c7a14719203d467d24f3466ebc01465f8381462e36a1460f732745f211654553225e455186bb454ab35b451cc42c451c491b4518904744fac76444cc33124328eb01431145a443007ac44273a13c426ce2424210a9cf41dca50e
  | 8, 5 => 0x6ffad12e6ff842d26fe334a96efb5b9c6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266c7230226c3fb0cc6be756ea6bdfc9916bc50eb06ba28d866ab6de616aa6156169982383698745fb696c7d4d68cac957686b79bd67fd978d67c38335670c27f966b9bbb66633c4bb661c891c65a3f96a6589e6d0657e3cb1650d0185640b0b2163e0daa3632cf89862ec7d2c62e4a8246256236e61ea5a3f61437d3a611f4c9560e283726067bfc35fe8db155faa0f485f8fb3395f42f66a5ed814615ec4e5225e46c38d5e10b92b5dfdfb1f5df503545df314645d220a4f5ccd19515c09abb45b104e755abc8ed05aa50f235a659f51
  | 8, 6 => 0x8a31c0758836d176878f7c008552cf1784a4eb0984833e2e847d64f584554d6184515c6283f51b8583eba4b28379858d8335bccb8245fc6c81825f1680bf2f298059a252800163fe7fd0a08c7f1449e07f07cb617e29b6107e1a41d17d7af2fe7cd1c3137cacc4a47be7163e7be224367ba151157b6994847b560a617b4f81ea7b0410d47a7d51517a73dcc57a72d5957a4a86af79eed83c79eac4a4789c2ad67761408c775fe21d77180559769239d87656ba3b7610422375df2cbd75a3384475835276757c98e9757993917546e97a748f851c73f5bfea73d6544573c806ee739aba4d72f0848b7261ed79716e180b712eded371246430709f29e0709007b3
  | 8, 7 => 0xaa83b7faa9dcb0daa9167427a850758ba7d6ccb2a6478cf2a6132c8fa5979a20a5131d6fa31aba40a2dc573ea2856c09a22ad984a1f93924a1c2e01da1227608a11191f49fdffdca9f7083209f665d639e7fde839e6b37349ddc40279d99e6009d7dd3be9c702a6a9b2729919af4a6149a1f04419a1ae87b99a889eb99563c299953801d98d6290598a02c33980b9786973ed5bb971b78fa95beaa3695a5e4029575775e93ef512a93ada7f2936e5d7d931d62d092e93b1e92e0a5cc92b76c1d91ea8263913ca0a89132947790f3b9b090bb5efa904481bd8fe15a178e6174548dbb17a38d7d2b808cf9d90f8cf5db518b44b64e8af104c38a80765f8a59084f
  | 8, 8 => 0xd8a058a1d7575791d6d9413cd64c5e49d5785759d4029aa7d3360f72d2ef6187d2e7ae7fd22da76ad134612bd12c9509d0a04b2cd01640fccd996ed9cd75390ecd3d5fe9cd221a8ccbc2a3a1cacc134fcaa8a944ca247a61c88e04d1c8056c20c749d4ecc6961c3bc5b466f5c4c3a943c41d1915c35c2706c2838668c25b793ec2054b3fc1c7c6d9c1a17268c0b1d38bc01f313fc004294ebf043721be137c31bd29a123bc0d280cba926bc4ba5dd02cb9c254c7b917cd8fb8a6039ab87c35b6b7f3667ab6b87180b5416367b36f1e86b3294770b2f317fab2840b19afe6373aafb0ccd5ad2b887face34454ac857047ac6a2aeaac040c56aba72f48ab623f55
  | 8, 9 => 0xfb8c9ad2faea3f8cf9499722f4ea3e47f4062968f0c94cbfee573222ee43f5cfea5ac554e7b46f4be7484ecae5439b84e3ba066ae04b7191df7e4a35df632782deea97d0ded08536dec9a6b6dd836026dd26fa45dcdb46dbdcae7700db1011a3da3e4308d9ce1a0cd8bf007f
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6cd3d5fe9cbc2a3a1c2f82f95be137c31b2f317faaa83b7faa31aba40a11191f4904481bd7be7163e7b9511f56aa6156163e0daa3586cdc5d52b0a2c64328eb013dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0eecc0000eecc0000eecc0000eecc0000ee00ee00ee00ee00ee00ee00ee00ee00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xccccccccccccccccc0c0c0c0c0c0c0c0ffffffff000000000000000000000000f0f0f0f0f0f0f0f000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000ccccccccccccccccccccccccccccccccaaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffff00ff00000000000000000055aa55aa55aa55aa55aa55aa55aa55aafafa0000fafa0000fafa0000fafa0000fa00fa00fa00fa00fa00fa00fa00fa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xcccc0000cccc0000cccc0000cccc0000aaaa0000aaaa0000aaaa0000aaaa0000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff00000000ffff0000ffffaa55aa55aa55aa55aa55aa55aa55aa553333cccc3333cccc3333cccc3333cccc
  | 0, 4 => 0xf00ff00ff00ff00ff00ff00ff00ff00feeee0000eeee0000eeee0000eeee000088888888888888888888888888888888e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffcccccccc0000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 0, 5 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555cccccccccccccccc0000000000000000cccc3333cccc3333cccc3333cccc3333eecceecceecceecceecceecceecceeccffcc0000ffcc0000ffcc0000ffcc0000aaaaaaaa55555555aaaaaaaa55555555ffffffff00000000f0f0f0f000000000
  | 0, 6 => 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffffcfcfcfc0000000000000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffff00000000aaaaaaaa00000000ff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaaaaaaaa0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 7 => 0x66666666666666666666666666666666cccccc00cccccc00cccccc00cccccc00aa00aa00aa00aa00aa00aa00aa00aa00ffaaffaaffaaffaa0000000000000000ff00ff00ff00ff0000ff00ff00ff00ffff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 0, 8 => 0xfcfcfcfcfcfcfcfc0000000000000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000ffff0000ffffffff0000ffff0000eac8eac8eac8eac8eac8eac8eac8eac8ffffffff0000000000000000ffffffff00ffff0000ffff0000ffff0000ffff003333333333333333cccccccccccccccc99999999999999999999999999999999
  | 0, 9 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffff00000000cccccccc00000000aaaaa000aaaaa000aaaaa000aaaaa000fffffffffffffffff0f0f0f0f0f0f0f0333333333333333333333333333333330000ffff0000ffff0000ffff0000ffffeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 0, 10 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000cccccccccccccccccccccc00cccccc0011ff11ff11ff11ff11ff11ff11ff11ff00000000ffffffffffffffffffffffff0000000000000000ffffffffffffffff
  | 0, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000dddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
  | 0, 12 => 0xffffffff00000000ffffffffffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaaaaaaaaaaffffcc00ffffcc00ffffcc00ffffcc00ffffffff00000000ffffffff0000ffff
  | 0, 13 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffffffffffffffffff00000000fffffffffffffffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0555555555555555555555555555555550033ffff0033ffff0033ffff0033fffff0f0f0f0f0f0f000f0f0f0f0f0f0f000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 0, 14 => 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0fffff0f0fffff0f00000000000000000fffffffff0f0f0f00000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ccccc0c0ccccc0c0ccccc0c0ccccc0c000000000ffffffff0000000000000000c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
  | 0, 15 => 0xffffffff00000000ffff000000000000f0f0f0f0f0f0f0f0f0f00000f0f0000000ff00ff00ff00ff00aa00aa00aa00aaffffffffffffffffffffffff00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffaaffaaffaaffaaff00ff00ff00ff00cccccccccccccccccccc0000cccc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 0 => 0xffffccccffffccccffffccccffffccccccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00fffffff0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff00000000ffffffffffff0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 1 => 0xeecccccceecccccceecccccceecccccc0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ffffffffffff00000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffccffccffccffccffccffccffccffcc
  | 1, 2 => 0xff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffffffffff0000ffff0000ffff0000ffff0505ffff0505ffff0505ffff0505ffffffff00000000ffffffff5555555500ffffff00ffffff00ffffff00ffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 3 => 0xffff0000fafa0000ffff0000fafa0000ffffffffffffffffaa000000aa000000fafafafafafafafafafafafafafafafa33333333333333333333ffff3333ffffffffffffffffffffccccccccccccccccff00ff00ff00ff00ff000000ff000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000
  | 1, 4 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000555555555555555555ff55ff55ff55ffaaaaaaaaaa88aa88aaaaaaaaaa88aa88fffffffffffffffff0f00000f0f00000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0
  | 1, 5 => 0xf0f0f0f0f0f0f0f005050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c01111ffff1111ffff1111ffff1111ffffaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a00000000ffffffff00000000ccccccccffffffff3333333333333333333333335555ffff5555ffff5555ffff5555ffff
  | 1, 6 => 0xffff0000ffff0000fff00000fff00000aaaa2222aaaa2222aaaa2222aaaa222233333030333330303333303033333030ccccc0c0ccccc0c0cccc0000cccc0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000f0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 7 => 0xccccccccccccccccccc0ccc0ccc0ccc0fe00fe00fe00fe00fe00fe00fe00fe00ffff5555ffff5555ffff5555ffff55555555000055550000555500005555000033ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 1, 8 => 0xccccccc0ccccccc0ccccccc0ccccccc033333333333333333030303030303030fff00000fff00000fff00000fff00000ffaaffaaffaaffaaffaaffaaffaaffaa0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f11111111111111111111111111111111ffffffffffffffffaaaa0000aaaa0000ffffffffff00ff00ff00ff00ff00ff00
  | 1, 9 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffccccccccccccccccccccccccccccccccccccccccccccccccc0c0c0c0ffffffffffffffffaa00aa00aa00aa00000000000f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ffffffffaaaaaaaa000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000
  | 1, 10 => 0xfffff0f0fffff0f0ffff0000ffff0000fffff000fffff000ffff0000ffff000000005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffc000c000ffffffffc000c000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000
  | 1, 11 => 0xff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffff00000000555555555555555555555555000000000000ffff0000ffff0000fffff3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0ffffffff00000000ff00ff0000000000
  | 1, 12 => 0xffffffffffffffff555555555555555555555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffccffccffccffcc0000000000000000cccceeeecccceeeecccceeeecccceeeef1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100000000ffffffff00000000ffff0000ccccccccccccccccc8c8c8c8c8c8c8c8
  | 1, 13 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f300000000000000005555555555555555ffffffffffaaffaa0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccfcfcccccfcfcccccfcfcccccfcfaaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaaaaaaaaaaaaaaffaaffaaffaaff44cc44cc44cc44cc44cc44cc44cc44cc
  | 1, 14 => 0x3333333333333333ffffffffffffffffff00ff00ff00ff00ff55ff55ff55ff55ccccccccccccccccc0c00000c0c000000000fafa0000fafa0000fafa0000fafafafaf0f0fafaf0f0f0f0f0f0f0f0f0f0ffff1111ffff1111ffff1111ffff1111ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 1, 15 => 0xeeeecccceeeecccceeeecccceeeeccccffffffffaaaaaaaaaaaaaaaaaaaaaaaae0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0aaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffee0000ffee0000ffee0000ffee0000ffffffff0000ffff0000ffff0000ffff
  | 2, 0 => 0xfff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00ee00ee00ee00ee00fafaf0f0fafaf0f0fafaf0f0fafaf0f0ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffff55555555ffffffff5555555555555555000000005555555500000000eaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa
  | 2, 1 => 0xcccccccccccccc00cccccccccccccc00ffffffff00000000fffffffff0f0f0f0ffffffff000000000f0f0f0f00000000fffff000fffff000fffff000fffff00055775577557755775577557755775577ffffffffeeeeeeee0000000000000000ffffffffaa000000ffffffffaa000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 2, 2 => 0xffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffaaaaa0a0aaaaa0a0aaaa0000aaaa0000f0f0f0f0f0f0f0f0c0c00000c0c00000ffff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000
  | 2, 3 => 0xffccccccffccccccffccccccffccccccf0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0faf0faf0faf0faf0faf0faf0faf0faf01133113311331133113311331133113300000f0f00000f0f00000f0f00000f0ff0f0f000f0f0f000f0f00000f0f0000000fa00fa00fa00fa00fa00fa00fa00fac0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
  | 2, 4 => 0xcc00cc00cc00cc00cc00cc00cc00ccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffffff000000ff00000077777777777777777777777777777777ff00ee00ff00ee00ff00ee00ff00ee003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333333000033330000
  | 2, 5 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa000000000f0f0f0f000000000f0f0f0fff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00cfcccfcccfcccfcccfcccfcccfcccfccfa00f000fa00f000fa00f000fa00f000ccffccffccffccffccffccffccffccff
  | 2, 6 => 0x555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5f00000000ffffffff00000000ff00ff00eeeeeeeeeeeeeeee0000000000000000c8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fff0ff00fff0ff00fff0ff00fff0ff00ffff0000ffff0000eeee0000eeee0000
  | 2, 7 => 0xaa88aa88aa88aa88aa00aa00aa00aa00ffffffff88880000ffffffff88880000aaaaffffaaaaaaaaaaaaffffaaaaaaaad5d5d5d5d5d5d5d5d5d5d5d5d5d5d5d5aafaaafaaafaaafaaafaaafaaafaaafaffffaa00ffffaa00ffffaa00ffffaa000000eeee0000eeee0000eeee0000eeee32323232323232323232323232323232
  | 2, 8 => 0xffffffff000000003333333300000000ff00ff00ff00ff00ff00ffffff00ffffeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc00000000555555550000000055555555
  | 2, 9 => 0xffff0000ffffffffffffffffffffffffffff000000000000ffff00000000ffff0000ffff0000ffcc0000ffcc000088880000888800008888000088880000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000f
  | 2, 10 => 0xffff000000000000fffffaf0f0f0faf0f0f0faf0f0f0faf0f0f000000000000000000000ffff0000ffffff00ff00ff00ff00fa00fa00fa00fa00f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ff00ff00ff00ff00ff00ff00aa00aa00ff88ff88ff88ff88ff88ff88ff88ff88
  | 2, 11 => 0x3333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaa000a000a000a000a000a000a000a00000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffff00000000
  | 2, 12 => 0xfcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f000f000f000f000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa8888888888888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 2, 13 => 0x3333ffff3333ffff3333ffff3333ffff88888888888888880000000000000000ffffffffffffffffcccccccc00000000afafafafafafafafafafafafafafafaffffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00ffff0000ffff0000cccc0000cccc0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 2, 14 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffffffffff3333333333333333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc0000aaaa0000aaaa0000aaaa0000aaaa
  | 2, 15 => 0xffff3333ffff3333ffff3333ffff3333f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff00f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c05f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 3, 0 => 0xaaaaaaaa00000000aaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaa88888888aaaaaaaa88888888
  | 3, 1 => 0xf0f0f0f0f0f0f0fa0a0a0a0a0a0a0a000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 3, 2 => 0xf000f000f000f000f000f000f000f000f0fffff0f0fffff0f0fffff0f0fffffffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc000000000000000000000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0cc000000cc000000cc000000cc000000
  | 3, 3 => 0xf000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000ff000000ff00000022222222222222222222222222222222fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff000000
  | 3, 4 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000
  | 3, 5 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00ffffffffffffffffff00ff00ff0000000000ff00ff00000000ffff0000cccc0000ffff0000cccc0000ffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00
  | 3, 6 => 0xffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffff00000000000033333333000000003333333300000000ff55ff55ff55ff55ff55ff55ff55ff55f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffff00ff00ffffffff000000000f0f0f0f0f0f0f0f0000000000000000ffff0f0fffff0f0fffff0f0fffff0f0f
  | 3, 7 => 0xf0000000f0000000f0000000f0000000ffffffffffaaffaaffffffffffaaffaaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaaaa00aa00aa00aa00000000000000000033333333333333330000000000000000cccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000
  | 3, 8 => 0xfffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffccffccffccffccff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff88888888ffffffff88888888fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 3, 9 => 0x50505050505050505050505050505050ffffffffffffff00ffffffffffffff0055005500550055005500550055005500cccccccccccc0000cccccccccccc0000aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc80808080808080808080808080808080ffffff00ffffff00ffff0000ffff0000
  | 3, 10 => 0xffffffffffffffff8888888888888888ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000fff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0
  | 3, 11 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeef0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00ffff8888ffff8888ffff8888ffff8888
  | 3, 12 => 0xfffffffffffffffff000f000f000f000ffffffffcccc0000ffffffffcccc0000aaaa0000aaaa00000000000000000000c0c00000c0c00000c0c00000c0c00000fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x281c46040480580a07080880221602840401f0f00180a070e870360060284008090086980a0702024320060284008010c00180a07020242e1660281c08090a80180a1409824240060384408090080180e10078041c0d60281c12010600180a0b05024100060281c08060080180a040180802006
  | 6, 0, 1 => 0x38101233190c580a1018024020061784008090080180a0708010122e6038404401070b580a07080903600602840082c0080180a100a01056006028a808020080180a07010804a0060384008091480180e101403c020d60285008020480180a071382402006028104c021280180a100189002006
  | 6, 0, 2 => 0xa4508010120160281c20042200180e1002024024360281012012100180a0708010820160281c20042000180a07080107e0060282c083e0400180e04048f41c3c60281c0809008ed80a3a1c824700060281c20091b80180a07080d8023560281c08021a00180a2a0207036006
  | 7, 0, 0 => 0x280140e100488802e0503810023225001c0a070815c02550038140e5604804aa5470281c20042980400e0503810120129001ca25003840080900b9400a100a010120170293c08090093800e07080109a0125001c0a0708010124c0038140e1025804940d7080101201248001ce0503840900909001c0e1002024020e23b8140e04230247a007
  | 7, 0, 1 => 0x281c20040498862e0530840081f00801c0a070801012380038140e0400928b40073001c20040480400e0515040080900801ca005038403a0900b8140e5f2f004940070281c201d0486c00e0503840085d2e001c0a0708010b6010038140e101f004aa00703810124d0096800e050384008092c801c0a070801012580039400e10020a012017
  | 7, 0, 2 => 0x369400e1002024d6e0508010d8090f001c0a070802402550039400e1002004940e702840083e0092400e500281c2004049adc0a1000928aa49003814200404804d40070281c20690480400e0708010d02533801c0e13020240200073814cc1002024ca64702958080900924a8e0503810041f00801c0a1013024025500381c20090098c000e7
  | 7, 0, 3 => 0x281c20760480400e05038e8080935801c0a1002024024900381c2004048041c7570281c204b04804e8e0539840727200801c0a100a01012120039400e0404804b40e703840080935800e2e6d0384012012a801ca00503840140900b8140e10049c002007280140e103782402e0504804aa5a24801c0a0708010d01b0039b80a070812c12017
  | 7, 0, 4 => 0x2840088600a1400e0508050083400801c0a070202402840039b4200404804920070281d060900a0800e8103840080900801c0a07082006c0100381cfe1002024ca00702840fc090092400e050381012013e801cf80708010126b0738140e101b004f60070281cf404048f400e0708010f20100039c0a103c0d802490038140e1002024ee007
  | 7, 0, 5 => 0x2a2c080900a4800e0503841220148001c0a07080111e010038140e10048051c00702a3420090f15400e0503841180900801c0a8b0582402550038140e1004804c60070281c0802049ac00e0533040080900a29c0a07448101201003814202004804920070281c08090e06c00e05440a8081c00801d0e100207c020007381c200935954ce007
  | 7, 0, 6 => 0x281d101c0095400e0533040080935991c0a074e81004090038140e10020053800703840089b008385ae074d010120100039c2004049ac9267003a64209804804920072801c20040493402e050381012014b801c0a070812012550038140e1002024029670281c26040480400e9508010126b00039c0a94080101201003a4c0e100202402007
  | 7, 0, 7 => 0x2a34200404aa000e050829c120153001d4a070829002550038140e10020254600702a20081c0092400e0708274121200039c0a070801012a20039400a0702024025a70281c08090d96800e0503841420900835c0a100212012490039400a072f978120170281c20a00092800e054f840080900801c0a070801012014f38140e100206c94007
  | 7, 0, 8 => 0x395808090099ca8eb20384008b125001c0a07080241055003ac00a07082bc120170381012012d000e2e0503840fc7900801c0a070802424ae0038140e10022b4022d70281c74040092800e0508010120156001c0a0708025565500381c200404805540072801420090095492e0503840087900801c0e100200552000739b4a00702024025a7
  | 7, 0, 9 => 0x281c200f0095400e0708010d02500039c0ab70801012010038140e10020256c0070281c200400ad400e07080107c0133801cf80702024025a0738140e10022d0020070281c20b30480400e050802c083e00801c0e1000928aa67003a94200452004920070281c2004391ac00e050384012172a801c0a87080103e0100381cfe1002024d6007
  | 7, 0, 10 => 0x281c20240480400e0503a68080900801c0ec002024d6000738140e10022fc020070382402552d19c00e053984072091c001c20041302402670038140ebe02024020070284008090412400e055e84008095e001c0a074401002bb0038140e10048057400702a542004049ac00eb90281c200404ae1c0a0702008024a0038140e10020acd6007
  | 7, 0, 11 => 0x3840f0360099c00eca03840080900801c0a070202402c92a3a54080900968000e70281c20040480590e050384008c700801c0a070801002c60038140e9a3f024020070281d8a5e0480400e05038413a0415801c0a07620107a4a00381420040485c920070281c200900b0c00e0508010560300801c0a07080104ac20038140e100202582317
  | 7, 0, 12 => 0x281c08340096800e0503840080154801c0ad6080101201003814200404879aa0070281c20d400b4c00ed203840080900801da2076802402550038140e10678240200702998080900968c8e07080119c6b00039c0a0708274121200381012012d124ce00703840fc090099c00e050384008cd00801c0a070202402cc2a381c200900b2c000e7
  | 7, 0, 13 => 0x281c203600b7800e0503b74080900801c0a100a010d009003814200404994920072801c200404804e2e050384008dc00801c0e1002025b600073840080900b68000e70281c20d90092800e072b360080900951c0e10049acaa000738142004340984a00702b5c20390480400e500281c20040486dc0e101002402670038140e1004994aa007
  | 7, 0, 14 => 0x3a20081c0099c00e0508011c60124801c0a0708388120100381c200404805c2007282c80e100202562e05150403a0900801c0ec002004940007381c200424024ce0070281d8004049ac00e1002024d64900039c0a0708011c00100381cfe0404804b40074684008090f19c00e8b05810120133801c0a070202402df0038140e10021a04a007
  | 7, 0, 15 => 0x281c086b2516800e050384008ce35801c0a2a08010126b0038140e1002025d20070384050090095400e500384012012a99dc0a070801002e80038140e1004805960070281c200404b9dcce0503840d02012801c0a9502024025a003840de0900924000e702b9420040487800e0708010120107391ca207080240255003814201404804aa007
  | 7, 1, 0 => 0x78840080900bc000e0503841de0900801c0e0467004b40007381cac04048041c5470281c200404bb862e500281d8804048f5c0a0708010120176b840082804804920070284012220092400e500801012012499dc0a0702025d83d0038140e10023ac020072884008090092400e504a840080900839ca00503810040900b8140e1002025d4007
  | 7, 1, 1 => 0x284008093592400e050384008f500801c0e0900954b400073814200404805e8007080104c09008001ce0503840087932801c0e10020242e670038140e10798240200703840083e008001ce0579040080900801c0a07080106c1b0038140e1002025b6007028403a090092400e050801012016d001c0e1002024106700381c200125154000e7
  | 7, 1, 2 => 0x381012fe2d0001ce050384012fd00801c0a070801012fc0039400a0708010e401702bec20040480400e0404804b44900039c0a070801002fa0039400e7f08010120170284014090092400e05081bc120124801c0e103c0d80200073815f21002024020070801012017c0001ce0503b00080125001dee0503840089b00b8140ef60202402007
  | 7, 1, 3 => 0x280140e10021ac94e07080249a012a801e04070801013010039b40e1002024020e70281c20048002400e5003b00080900839c0e101002402000739400a9508010120170281c2604049ac00e05038400862250c5ca00503840082b00b8140e0404988643170281c20041586c00e0508011fe1f00801c0a0708010704a00381454100200494007
  | 7, 1, 4 => 0x280140e04049acb4e070836008090b801e12070801012010038140e1002420020070281cbe0900c1c00e05038120c0900801c0a071d010e4010038140e1000928aa0070281c12011915400e05038404401000b5c0a0702024c45a18b8140e1082824240070281e080400c0c00e05038119c012d001c0a072b01012012a381c200404994ce007
  | 7, 1, 5 => 0x297cbc090092400f0e03840080900801c0a07081e06c010038140e04010243c0070384012012ac3400e050801012017c001c0b0c080e412010038140e100202616007038400848048001ce0503840087935801c0a070801012018538140e0900954b400708010124d0092400e05080104c0900801d160b0202402000739400e1002338020e7
  | 7, 1, 6 => 0x281d8804158f400e0503840400900801c0b110801012010038140e1088024020070281c20048780400e050381012fe2d001c0e100488802670039b40e1002024020070384008011992800e0702024023319001ccc7f0801012013238140e0415808020070281012012d12400e100a010120133801c0a101308012010038150e100207cd6007
  | 7, 1, 7 => 0x280140e100233802e990281c200f00801c0a0702024031900381c20040485c000e70281c20048c00400f178b040080935801c0e1002024d6670038140f15020240200703840080900c501ce0708010120800039c0a070801013130038140e1004c48020070281d3404049ac00e5008010120124839c0a0709810024a00381c201d04804ce007
  | 7, 1, 8 => 0x281c20041f02000e0503840080190001c0a072b01012172a38140e10020ac3c00702c7c20040f80400e0503840131e00801c0a078e97812010038140e1002006380070281c08020489400e05080e412018d801c0a0708010900900381c200a04804ce0070281c211a0480400e500281c2004048e1c0a8b0581012010039400a0702004945a7
  | 7, 1, 9 => 0x281c20040485c00eb20384012b12a801c0e106c010126b0039b4a01002024024970281c20040482000e504081c200404805c0a0708010d1230038140e3a04804aa0070281d34040092800e0503c88080900801c0e100226c9a0116b9400a1002024024970284008090d92400e050384008b625001c0a071d01012380038140e103c00642007
  | 7, 1, 10 => 0x281c212a0095400e100a010120100039c0a079481012010038140e10020ac4a007028a820041b00400f178b01012012d001cf81002024024907381c080900968ce0070281c04090095400e0503812500193801c0e5f2f02402670038140e104e84894007930164a100202402e050381136012d0b5c0e1092010120107384008090092400717
  | 7, 1, 11 => 0x3841b0040092800e0503cbc08091e801ca00543840081f00b81c2098048065c0070281c08681296800e0708010126b00039c0a10021a03e1e0038140e04048f4003c70281c207e0499400e0596810120124801ca00503840087900b8140e1002026580070281c200404cac00e05038107c011e801c0e100488802000738140ec4048f4aa007
  | 7, 1, 12 => 0x2845e2c100202402e506501c200404805c0a070802444010039400e1002024026770384008090d99c00e07080101201074d1c0a0708012660100381d800900954000e73f84008090092400e0503840080999001ca00503a68080900b8140e1015804aa007038401409008001ce0503840e4012a801c0a0798978120100381420049802402007
  | 7, 1, 13 => 0x397cbc09008001ce0503840140900801c0a1002024033900384008ce00924000e73681c2004049ac00e0508010060900801c0a074401004010038140e1002006700070281c2004049ac00e0508010d64a24801c0a070801013370038140e10020266c0070281c126b2a96800e05080104c0935801c0e100202403350039400a070827412127
  | 7, 1, 14 => 0x281c20091c15400e051504012012a801c0a8b05810126b0038140e880e870020073304008090099cc8f3e03840080900801d320708260126b003814200404cf4920070281cac0400928a8e0503b0012012a801c0a664d01012013238140e10024f0120070381012012d0001ce050384008099d801c0b3a08010121e0039400a0708010d0257
  | 7, 1, 15 => 0x281cfc090096800e05038400809a2801ca00508010126b24bd100e1002024020070281c202b1200400e050397cbc0900801c0a1002024c44918b8140e040480687427a08140e101b00400e0502004945a24801c0a1002338024900381cfe9a020240200703840080958d0000e054582c140900801c0a070827468120038140e10020267e007
  | 7, 2, 0 => 0x2801420041302402e0503810121700151c0a8d020243c5a0038140e1004806920070281c26090095400e05039781201a4001c0a8b05810024a00381421051c824020070281c2004079ac00e0708010d64a33801d320708260024a003814200938004920072801c2004048041ce0708010121b00039c0e100200495470038140f460202402007
  | 7, 2, 1 => 0xa7814cc100202402e0503840089b00885c0e1002024020038b8400809009269c007369400e100202402e05a6840080900801c0a0708010d14c0039982004048041c6470281c160a0480400e508701c200404805ca00503840080900b8140e1002024360070281c74091b00400e0503840f2012a801e960708024034a0039400a0704804aa5a7
  | 7, 2, 2 => 0x2840080900d54c8e0503d50080900801c0a070854c12010038140e02100240200703840086b250001ce0533040080900991c0a0708012a401003840080900924ce00728015160b0202402e0503d44080900801c0a07a8010123d0039400e1002024d6677282640e104c02402eb20281c080919001ca20708010126b00381c200404988ce317
  | 7, 2, 3 => 0xa1002024035aacb9b6b00708010120178b040080900d5c00e0503842ac0900801c0a0708010d64a0038142004340949200703841b0090095400e0503841b20900801c0a0708088024a0039400a070801012177
  | 8, 0, 0 => 0x528140e1002024d60080001c200404bf8000e7038400809008001c318028400809af00492008000140ec0020240200703840160404804000e80281c215d02024020080384008090e004ce0080281c200404806b80080281c200404806b60080281c2009009acaa00800040080900924000e702ce80e1002024020080397c200404804000e80281e2c1002024d60080281c080900954b4008
  | 8, 0, 1 => 0x1454100202402007028400809009ac920080281c080900894b40080284008090f8043c0080281c20043f024020080281c200404806c60080281c2004049c8020080281c209d04804aa008038400809008f4000e80281c2078020d8020080281c2004b1024020086881c200404804ce0080281c200404804016180281ec01002024020080281c200404806be0080281c20040089494008
  | 8, 0, 2 => 0x281c2004049ac940080281c2004b4024020080281c2004240246c00803840080900968ce0080281c216702024020080281c2004100240200802a340e1002024d60080281c200404806cc0080281e081002004940080281c2004b282402008000140e1002024c43170281c200415824020080281c200404d9002008000140e100202470007000140e0400928b4007000140e100233802007
  | 8, 0, 3 => 0x281c200404db4020080281c200404db0020080281c20047f82402008280140e1002024021e80281ed6100202402008000140e1004804aa007029980e103f024020080281c200404da8020080384008090099c002d802840080900925e00085901c200404804ce00802a1c0e100207c020080281c200404da402008028413a040480492008029980e100202402008001400a0708010126b7
  | 8, 0, 4 => 0xb98140e1002024020080281c200404806aa0084c8140e101c8240200803a20200404804ce008b90140e1002024020080281c200404806420080281c200404988d60080384008ce04804000e80281c200404dc40200802840080900926e00080281c204b02024020080281c200404806de0080281c2004048f4003184c81c20044c024020080281c200404804016e80281c20043400494008
  | 8, 0, 5 => 0x281f00a0708010120188b81e2c1002024020080281c200404805dc0080281c217702024020080281c200404804003180281d881004804aa0080281d3a1302024020080281c200b02024020080281cac1002024d600800014200404804920070281c200900954000d802dd80e1002024020080281c200400dd4940080281cbe1002024020080281c086804804b40080281c21740202402008
  | 8, 0, 6 => 0x4581c200404804000e80281c208302024020080281c200404806b4008528140e0404804b400802b102004048049200802840080900924000d80281c200404804008a80281c200404de4020080001c200404804660070281e2c0404804b40080281c200404806f0008280140e1002024025580281c2004048047a0080281c20040480400e48528140e1002004940080281c2004048065c008
  | 8, 0, 7 => 0x3840089b04804000e803840085e04804000e80281cac0404804005480281c200404806900080281c2004049ac00e68280140e1002024022580281c217b02024020080281c2004049ac006480281c2004bd0240200802a1c0e1002024d60080281c200404804003c83981c200404804ce008000140e1302024020070281c20040487824008028414e0404804920080281c20040480680008
  | 8, 0, 8 => 0x2a2c0e10020f8020080281c2004048068600802dfc0e1002004940080384008090e004000e80281c2004bf02402008688140e5602024020080281c200431004940080281c08093100464008be8140e100202402008580140e100202402008001400a0702024025a7038400809008001c5480281c2004670240200802a340e0404804b40080281c217c0202402008a58140e1004804aa008
  | 8, 0, 9 => 0x281c20040f8d80200802a342004048043c008000150e100207c02007280140e10021a0120180281c205e048d80200802c300e1002024020080281c080931004b40080281c200404ab40200828016b00708010120186881c200404804000e8038400809009acce0080281cac1002004940080281c200404807000088b8140e1004804aa0080281c200900ac4aa008000140e10021e402007
  | 8, 0, 10 => 0x2e280e1002024020080281c20040480401898931400a07080101201802e200e10020240200802a2c0e1002024020080384008090099f0e0080281c2004c302402008c28140e1002024020088b8142004048049200802e100e10020240200802840080900ac4920080281c20040480706008029cc20041c824020080281cac0404804b40080281c2004c1024020080281c21810202402008
  | 8, 0, 11 => 0x45e2c100202402007c58140e1002024020080001c200404804ce0070281c20044d824020084c8140e1002024d6008282940a0708010120180281c20042f024020080281c207804804aa0080281c2004049acb8008368140e1002024020080281c204b0203c02008000140e9a02024020075901c200404804000e8280140f16080101201803840080900968000e80281e3e100202402008
  | 8, 0, 12 => 0x280151a0708010120180281c2004049acce0080281c200404870020085c9400a070801012018029980e1002024ca00803840de0404804000e8280140f250801012018000140e104e824240070281c080900968006480281c2004049ac9200803a20200404804000e80281c2004048071a0080281c2004048040054802a1c0e0404804b40080281c218c02024020080281c20041b0044a008
  | 8, 0, 13 => 0x280140e1004804aa008590140e10020247a0080281c200404806360080281c200404e400200803b10200404804ce0080281c2004048042e0080281c2004048071e008688140e1002024020080281c200404a90d60080281c200404804018e80384008090099c000d8280140e1002024024a8280140e10022bc120180281c208002024020080281c086801024020080281c200404804f6008
  | 8, 0, 14 => 0x281c20040e824020080281c2004049e4020080281c200404804b40080281cbe102f02402008000140e10021a04a0070281c2004048072e008280140e1002024c40180281c2004048072c00802e540e1002024020080281f281002024020080281c200404804019380281c200900848aa0080281c200404804640080384008090099f240080281f221002024020080281c2004048d8d6008
  | 8, 0, 15 => 0x4c8140e1002004940080281c219d02024020080281c200404806280080281c200404807380080281c209104804aa0080281c200404805ce008cd8140e10020240200802840080900848920080281c20040092b340088b814cc1002024020080281f321002024020080281f30100202402008280140e5608010120180281c200404804014282801420040480492008590140e100202402008
  | 8, 1, 0 => 0x281c2004340243c00803840960414024020080281c200405024020084c8140e0404804b4008029cc0e10048d8020080281c206f02024020080281c200404806980080281c2004048074200802a2c0e1002024100080281d101002024020080281f401002024020080281c200404804019f80281c20d002024d60080281c20041302402008cf0140e1002024020080001c20d80202402007
  | 8, 1, 1 => 0x281c20041b004940080281f4e1002024020080281c200452004940088b81c200404804ce0080281c08090096892008280140e100202402648029980e1002024d60080281c200404806ae008038400809009ac000e80281c20044d824022d80281c2009009552000802e980e100202402008d28140e1002024020080281c200404e90020080281f461002024020080281c21a20202402008
  | 8, 1, 2 => 0x1c200404804000e70281c20090f804aa0080281c21a902024020080281c204b02024020d802840080900878920080281c2004049ac003180281c200b02024d60080281c08091b004b4008000142004049ac920070281cbe1002024d6008d40140e1002024020080281c2004048055c0080281c20392f02402008028400809009254c0080281c200900878aa0080281c080900968ce008
  | 8, 1, 3 => 0x3b10200404804000e80281da00404804b40083e014200404804920080281c200404804d60080281c2004049ac000e80281c2004b2004940080281c209d020247a0080281f541002024020080281c200404804001680281c2004340244a0080281c212402024020080281c20d002004940080281c200404d780200802a2c0e0b02024020083e0140e1004804aa0080281c092804804b4008
  | 8, 1, 4 => 0x14200413024020070281c21af02024020080281f5c100202402008d68140e100202402008280140e100202402498029980e0404804b4008d60140e1002024020080281c0809008f4005480281c200404805bc0082801c200404804ce0080281c08090096b56008000140e1000928aa007282640a07080101201802840080900954920080281c16040480400548000140e560202402547
  | 8, 1, 5 => 0x281cbe0404804b40080293c0e100202402008280140e10020246c018000140e103c0d802007000140e1002024020070281c20040092800318688140e04048047a008280140e1002025480180281c960404804b40087b8140e100202402008280140e10020240267802840080900894920080281c200404806e00080281c08090e0047a008000140e0900954b40070281c20041c824d6008
  | 8, 1, 6 => 0x2a2c0e1005024020080281c20a702024020088b81c200404804000e80281d88100202402008000140e1010024020070281c20090095401b180281c0809008f4b40080281c2004048049c00802ec00e1004804aa0080281c2004360240200802a2c0e1002024d60080281c08090096800318001b40e1002024020070384008090099c007180281c160404804b40080001408090096892007
  | 8, 1, 7 => 0x281f6810020240200803840080900878ce0080281c2004d9824020080281c2004049ac00548280140e1068010120180001c2004049acce007528140e1004804aa008d90140e100202402008002640e104c024020070281c200404804013480281c080900968000e80281d060404804b40080281c2004048072400802840086804804920080281c20040f804002d80281c20042f024d6008
  | 8, 1, 8 => 0x281c20040480401bb8a58140e1002024020080281c200900928aa0080281c20040480401ba802af40e1002024020080281c200404ee40200828014cc0708010120180281c2009009577000852814200404804920080281c200404edc02008000140e1002120120070281c200404870d60080281f6c10020240200802c58200404804920080281c20040092b6a00800015160b0202402007
  | 8, 1, 9 => 0x281c200931004aa008002940e1002290020070281c2004df824020080281c2004049acb400802a2c0e10020049400802a3420040480492008df0140e100202402008280140e1002026e20183e01c200404804ce0080281c080900d0cb4008528140e100226c020080281c2004048f8020080281c20040480401bd80281c083904804b40080284016040487c020080281f78100202402008
  | 8, 1, 10 => 0x281d101002024d6008000140e10020242e00703840080900894ce0082801c200404804000e8e08140e10020240200802a2c0e0404804b4008000140e1002024100070281c2078048d802008280140e10020240231803840089b04934020088b8140e100202402008280140e1005810120180281c20140202402008001400a1002024024970281c21c00202402008280140e5f0801012018
  | 8, 1, 11 => 0x581400a070801012018e28140e100202402008e20140e100202402008810140e1002024020080281f861002024020080281c210502024020080281c200404804360080001c080900968ce0070281c200404807840080281c20040e004940080281d1010021a0020080295820040480492008280140e1002024020e80281c085e04804b40080281c200400928005480284008093100492008
  | 8, 1, 12 => 0x3840080900878000e802f200e100202402008028413a1402024020083301cfe100202402008e38140e100202402008280140e1002024020080001c2004049ac000e75901c200404805620080281d1004048700200802f180e1002024020080281c200400928b400802840080900924006480281c2004230240200803840086804804ce0080281d8a100202402008688140e0404804b4008
  | 8, 1, 13 => 0x3e01c200404804000e8001440e1002024020074681c200404804ce008280140e100217812018369400a070801012018e70140e1002024020080281c2004048079a0080281c200404f30020080281c200404f2c0200828015160708010120180001c206f04804000e70281c2004e502402008369400e1002024020080281c200404807920080281d101002004940080281c080900968002d8
  | 8, 1, 14 => 0x140e1002024d60074c8142004048049200803840080931004ce0080281c2004e9824020080281c20040480401d280281c2004048054c0080281c2004e882402008280140e1002024380180384008090099fa00080284008090092401598280140e1002024025480281c089804804b4008000140e100488802007001400e1002024026770281c2004048079e0080281c20040480400718
  | 8, 1, 15 => 0x3e0140e1002024020080284008091b00492008788142004048049200802f580e1002024020080281d881002024d60080001c080900968000e702840080900924ce0080281c200404f5402008000140e1005024020070281c2004048043c00802f500e100202402008029982004048040064803958200404804ce0080281c200952004aa00803840080900894000e8029cc0e0404804b4008
  | 8, 2, 0 => 0x2f6c0e100202402008000140e5f2f024020070281c2004048057800802841a004048049200802f680e1002024020080281c2004048044a0080281fb21002024020080281d3a0404804b40080281c200404805840080281f681002024d600803840086804804000e8280140e8808010120180281d1010020243600802f600e1002024020080384008090099c006480281c200404807ae008
  | 8, 2, 1 => 0x930140e10020240200803840080900924ce008028400809009240031802840160404804920080297c200404804920084a81c200404804000e80281c2004ee024020080281c200434024020080281c080900968000d8001400e1002024020e74681c200404804000e80281d8810020049400802840086813024020088b8140e1002024d600802998200404804920080281e08100202402008
  | 8, 2, 2 => 0x1400a070801012017000140e10020243600702a340e1002024020080281c200404988003180281fc01002024020080281e4a1002024020080384008091b004ce00802840080900924000e802840080900d68920080281c200404807be008590140e10020243c008ef0140e10020240200803958200404804000e802f740e100202402008810140e1002024d6008029980e100202402648
  | 8, 2, 3 => 0x281c080900969040083301c200404804ce0080281c2004049af9e008001f00e1002024020e70281c2004048060e008280140ec408010120180281c209d02024240080281c2004049af9a008a78140e1002024020080001c2004048040071702a540e1002024020080281c200404f84020080281c200404807a0008001b4a0070801012017038400809008001c648280140e1002024d6008
  | 8, 2, 4 => 0x2845c0a07080101201803840080900924000e80281c200404878d600800014cc10020240264703840160404804ce00800040080900924ce0070397c200404804ce0080281c200404804006480281c2004f20240200800254200404804000e702840085e04804920080281c20090e004aa008f18140e1002024020080281c2009009571a0080281c20040480401e2802a2c20040480492008
  | 8, 2, 5 => 0x3840085e04804ce008788140e1002024020083301c200404804000e80281c200404804920080281c20040480646008000140e10021ac94007000152a1002024020070281c200404804015980001cfe1002024020073e0140e1002024d60080281c20040487cd6008
  | 9, 0, 0 => 0x281c200404870020080281c200404804005480001c200404804ce0070281c20044d824020080281c20042f0240200802a2c0e1002024020080281c200404804000e80281c2004048047a0080281c200404804003180281c200b020240200800014200404804920070281cbe1002024020080281c204b0202402008000140e1004804aa007029980e1002024020080281c20d00202402008
  | 9, 0, 1 => 0x281c200434024020080281c2004048044a0083e0140e1002024020080281c2004048043c008000140e1002024d6007280140e1002024020088b8140e1002024020080281c200404805620080281d88100202402008000140e1002024020070281c200404804d60080001c200404804000e70281d10100202402008590140e1002024020080281c200404804b4008688140e100202402008
  | 9, 0, 2 => 0x281c200404804ce0080281c200404804920080281c20040480400648001400a07080101201702a340e1002024020080281e2c100202402008
  | 10, 0, 0 => 0x140e100202402007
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
  | 0, 0 => 0xfffff0000003ffffe000003ffe000e7c78f801c639f07f1c0666e1f2000000000000fffffffffff000001c1f01c01ff0707c03f81f86383f31c0700000000701f0000000c3c000e0000ff000038000fdf000600ff00383873b8da00e7366db2a06ee7dfffffffffff80000000000000000
  | 0, 1 => 0x1c0701f0fc7000001e00f00001e18000000000000000000000000000383e03803fe0000000000000000003ff003ffff00ffc0007ff81f800fff0000000003fc000000003e0000707c07000001c1f00fe00018e0fc0701c07c3f1c1c07c78e3cc30f79601c1c39c00000739b36c0003773c
  | 0, 2 => 0xe0e1cee368000019b60000019e7f8007ff800000000000000000003ff83b8c78daffe7319272afee985c1f1c000000707f980000063f400e0000fce000380001ff6003001fe00700000718001c00cc06400c0cc803ffc003fffff0007ffc0007f807fe001ffe0007f8003ffe007c03fc
  | 0, 3 => 0x1c0700000000701f0000000c3c0000707000000001ce60000000dd00380003803f00e00007f03c0c007e6380003e00000e0003c70001803c8000001cee060001c19b6c200399f7ffff800000000000fffffe000ffc007c47387250018ce6d8d501167bc7f1e3e1f8e71fc1fc71e66787cb
  | 0, 4 => 0xe007fe00007f801fffc003f03ff80e73f000000039cfe0000006df000000007038180007060c30800e61400000001f80000003f01e00003f300fff000fffffc001fff003e01fe707c07007fc000000f00780000f0c701c07c3f1c0000000000000000001c00001fe0007003f01f00303f3
  | 0, 5 => 0xfffffffffffe000000001ff807070e771b5fe3193249abf22304701c07c3f1c00000000000000000380e1c1e0718e03e038e199878341c0701fefc70701f1fbef30c3dffff8380000001fe0f8000001f1e003fc7c78c472500e7366db2af9118200000000000707c03f81f8000000
  | 0, 6 => 0xe018efce1ceb807cc67636b07a66800000007e0000000f00780000f0ff3fc3fc3ffc0000000000000000000000381f8c000383c61e40073cb000000000000039cd9b6ca8000007f8007ff800000000cdb000000cf00383873b8da00000000000000001c1f003fe00ff07c0007e07e3800c
  | 0, 7 => 0x1ce7e03e1f187383c78e398d867a8e0380f80000380f8f1c00061ef20000007380000000066d800000679ffc1dfffc6d00000000000000000ff000fff000003ffe000ffc1fe01ff8007000001fe000fe0001f00fc383e00000000e0f80000000c7000001c1c001c6000739b30190037732
  | 0, 8 => 0xfcff0ff0fff000000000000000000e7070ff71b439ce6fdf6546ddff800003fffffffffff800000fff8000000039df8c000383f6de40073ff00000000000000000000003fffff807fffff800001ffffff8000ffff38fe3f83c0e31c07c78e3cc30f797c6303f83c1cf18f870e38ce4f30a
  | 0, 9 => 0xfffff000ffffffffe000fffffe01807ff800000001fff0000000ff000000000000001c07c78e3cc00000001c1c00000000739b30000037730ffffffffffff83e01fc0fc31c1f9f1fc7f0781c7c7f070e38679e10d000003ffffff000007fffff0007fe01c1c39dfed00739bf6df50377ff
  | 0, 10 => 0x1c0701f0fc707c1ffe3ff3cc3de5fffffffffffffe000fff801f00ff07c1fc7fc01f1f07f80fc0f38f819fe001ffe000000000000000000001c0701f0fc70701f1e38000c3de471ffff00ffffc7fff020fff9ff00ffffffffffffffffffffffffffffe000000000007ffffffffffffffff
  | 0, 11 => 0xfff80fffff83ffe01ffffc3fc1fff00007000001c0000fe0001800fc3fc7c7fc7f3dff1fcf9e7ddf9f796380e00603820e0060c10621808c11c0001f0fc60701c1e38f20c39e5807ff8007ffe01fff0007fe0ff00c0383873b8da00e7360c30806ee1401c1c3fdfef00739bf7df70377ff
  | 0, 12 => 0xfffffffffffc00000000003ffffffffffffffffffffff000001fff0000383873b8da00e7300000006e801ffffe000000000000000000000001f07f1ff007c7c1fe03f03ce3e067ffffffffffe01ce6cdb6540ddcfbffffc7c0000ffffff8e000ffff90000000000007ffffffffff8003ff
  | 0, 13 => 0xe0f80e00ff8383e01fc0fc31c1f98f83f8ff803fffffffffffffffffc00000000000fffffffffffffffffc1f00001c60707c0330190638332ff1f1e311c97fc632649357e4460807c7ffffffe01f07fffffe0e1fff83e03800000e0f807f03f0c707e039cfc3fdfef0e73fbf7df71b7fff
  | 0, 14 => 0xe0e1ce0000039cd9b6ca81bb9e707c07007fc1c1f00cc06418e0ccbfffff803fe000000000000000001c1f01c01ff000000000000000000fffffe00ff83ffffffc0fc3ffff98e0380007e00380f8f0078061ef0ffffffffffff0000000000000000000001c01ff0000003f81f80003f3
  | 0, 15 => 0x3ffffe00000000000707c07007fc1c1f000000018e000003ffc003fff00e7300032a06e805ffffffffffffffffffffff80000000e001c0e360039c19b0ca01b99d7ff077fff1b5fe000fff801f00ff0701c07c3f1c1c07c00000030f001f9fe1fe1ffe7e7fe3ff1fe7bfbfb
  | 1, 0 => 0xfffff1f0fc73fffffe38f33fffe58e0387fffffe380f8fffffe61effc000007c3f1c0000078e3cc00079601ffe001fff807ffffffff83ffffe0fffe00ffff83ffffc0fff1fff9807c00007fc001f000007e00e000c00000000000ffffffffffffff801f9fe1c01ff07e7fe3f81f87bfbf3
  | 1, 1 => 0x1c0701f0fc70701f1e38f30c3de58f83f8ff803ffffff0ff87ffff0f3ffffc73b8dafffffe6db2afffe7dc1f01c01ff0707c03f81f8638000ffffffff0003ffffffff003ffffe7ffff800000000000000000000003fc003ffc01fff0007ffc0ff807f9fe0e1ffff8e7f83e3fffe67c7bff
  | 1, 2 => 0xfff1fffffc03ffe03fffc1fe07ffffff007fc000000000000000003ffffc000000fffff800000fff801ffffe062002fffffc01202fffc00000000000003fffffffffffe4460807ffffffffe01ffffffffe0ffffc7c1fc7fff1f1f07ff8ffcf38ff9e380e03e000e0e03e007006187808
  | 1, 3 => 0xe0f8e0000003ffffe0000031fa007ffffffffffe0000000000000000383e3bf3bffae0ff37fdbfac7efffc7f1fc1e071f1fc1ffffffe787fffffffffffffc701f1e38f30c3de5ff8007ff8001fe000000001f0000383e03803fe0fffffffffffc707e600000000000707c03f81f8000000
  | 1, 4 => 0xe0f80fffffff83e01ffffff1c1ff800007007fc000000fe07e0000fcc701c07c3f1cfffffffffff30f796000000000000e03e3c71e6000000ff1f1e311c97ffffe649fffffe61800000e7703001ce6cdb65401ccfbfffffffffffe0f80000000c70001c1f01c01ff071fc1ff8ff9e383f3
  | 1, 5 => 0x383e01fc0fc31c1f98f838818800a3e01900480a702003fffffffffff000007803c0000787c6303fffffff18c07fffffe483ff0000e1ce0068001cd9b602803b9e7ffffffffffe0000000000061ef2f8fe3f83c0e3e3f83871c33cf0869fe3e3ffffffff8c67ffffffc8bff
  | 1, 6 => 0xfffff0000003ffe00000003fc00000707007018401ce60c30440dd0d38fe3f8000e0e3f83870030cf0860380e0001f800e03e00000018780000e00000ff0383e01fc0fc0181f9807070e771b5ffffffffffe0ddcf80000000000000e7366db2a000001c1f01c01ff07ffffffffffffffff
  | 1, 7 => 0x1c0701f0fc7070001e38f00c01e5fe0007ff0001f8000fff001e00ff3fffff8c4725fffff9924d5fff983fe3e20000007f8c64000007c8800e3fffe0fffff8fffe1c7fff3fe1b8f83f8ff803e3e0ff00000071f0000383873b8daffffffffffffffffe0000000000000739b36d9503773e
  | 1, 8 => 0x1c0701f0fc00701f1e38f00c3de5f1fc7f0781c7c1f000e00618e00c3ffe00000000fff80000000ff0001ffc1dfffc6d7ff39bfff957f77fe1ffff1ff03fc7fffe03f0fcffe06718c0f008043c6301020823920003fffffffffff00e7300000006e801fe001ffe0007f8003ffe007c03fc
  | 1, 9 => 0xe0f80e00e30383e01fc0c831c1f90e0380f87e38380f8f1c79861ef2c701c07c3f1c1c07c78e3cc000787fffffffffff80000336c0000033c1f07f1ff007c7c1fe03f03ce3e06000000000001ffffffffffe0ddcf80000000000000fff8003ff07f807c1f1df9dffd00000000000000000
  | 1, 10 => 0xfffffe00ff83ffffe000003ffe007fffff000001fffff000001fff000000038c4725000001924d5000183c7f1fc1fff1f1fc1ff8ff9e787f7e0f80e00038383e001c00c31c018000000000001ffffffffffe000f03fc003ffc000ffffffffffff807f8000000000007f8003ffe00000000
  | 1, 11 => 0xfff000ff8003ffe000fc01fe0181807807800606007003806101013fc003f38000ff0007fd800f807f8380e03e1f8e0e03e3fffff987bffff1f1e311c97fc632649357e4460800007fffffe00000fffffe000fff8fe3f803fe0e3f83ff03f0cf0fe6000000000007f8003ffe00000000
  | 1, 12 => 0xfffffffffffffc632649357e4460ff8f8f188e4a00000000000000003ffffc73b8dafffff800000fff801fe0e1ffff8e000000000000000001c0701feff78701f1fbefb8c3dfff1fc0f00ffc3c7f01fe0fe39e0fcffffffffffff00000000000fff800380e03e1f8e000383c61e40073cb
  | 1, 13 => 0xe0f8fe00ff8f83e0ffc0fcf1c3f9800000000001fe3193249abf22307ff83bfff8da00000000000000001ffc1dfffc6d00739b36d9503773e1c0701fffc7c701f1e3ff3cc3de7807070e7703001ce6cdb6100ddcf80383873b8da00fffe6dbff07fe7e380e0061f8e0e03e0c11e61878c3
  | 1, 14 => 0xe3f8fe0f038fffffffffffffffffff8007ff8001fe319fff9abf22ff4701c07c3f1c0000000000000000000001f9dffd000003fedfd0003ffe0f8ee00ff8383e01fc0fc31c1f9ffffff008043fffff020823fff00000003fffffffffffffffff0007fe00000000000000003fffff800000
  | 1, 15 => 0x1ce7e1f0fc70739fde38f30dbfe5807070e771b401ce6cdb6540ddcf803800003fc0000007803c000078601c1c3ffc6f80739b37f9783773effff00000003ffff0000003ffc0071fc7f078001c7f070e38019e10d3ff9f8000000ffe7f000000fef80000001ffffff800003fffff8003ff
  | 2, 0 => 0x1ffff1fffffc7fffe03fffcffe07ff8007ff800038000fdf000600ff383e3b803fe0e0ff37f03f0c7efe7fff1fffe071fffc1fffe19ff87fce3000e0f00038c0001c70032001a7f8f8f188e4bffffffffffff2230400000000000ff18c9924d500000001c1c39dc6d00739bf6d950377fe
  | 2, 1 => 0x1c0701f00000701f1e38f30c3de4000000000001fffffffffff8e0fcc000000000001f07f80fc0f000001fffffc000007ffffff80007ffff0fffffe311f9fffe3e6493dffc6608e73f0ff7fbc0000000000000000000000000000fffffffffff0000003e0e23e3f8e8f83e7c73e69c7bcb
  | 2, 2 => 0xfffff0000003fffffffffffffe00000000000001fffff000000000003fc003ffc000ff00066d800f8067800000000000000000000007fffff00e0e000e300039cc0000001ba00707c07007fc000000000000000000739f8000000fffff80000036f801c1f01c01ff0707c03f80006383f0
  | 2, 3 => 0xff0701f0fc73fc1f1e38f33e3de5f00007007e0000000f00780000f0f83e03f3bfe0e0f807fdbf0c707ffc7f1fc02071f1fc1c08219e78400000001ff007c0000003f03c00006707c07000001c1f000000018e000003e38003ffa00ff30003fa07e806000e0001f8e0003e3c01e6007bc3
  | 2, 4 => 0x70000fc70001f0000f3003c01fffff8000001ffffffffffffffffc00000000000fffff800000fff801fffffffffffff8000000007c0000fffffe3f1f9fffe3e7cf3dffc67aff8000ff0001fe000fdf001f00ff3fffffffc0fffffff87fc3ffff879c7f1fc1e071f1fc1c00000678400
  | 2, 5 => 0xe0e0efcee36b839cdff6cab1bbff0f83f8ff803e0000000000071f033fc003ffc000ff0007ffffff807f801c1c39dc6d00739b36d9503740000e0e1cee368039cd9b60001bb9e0f8380fffe383e0f8f1ff9871ef3f80003800000e00007f0000c007e039ffe3e1fff8e7fffc71ff9bffcb
  | 2, 6 => 0xff1f1e31fffffc632649fffe4461ff8f8fff8e7ffe31933f9bff22337fffffffffff00000000000f807f839cfc3fdfef0000000000000000000000000fc00001c1e00f00039e1807070e071b001ce6cd86500ddcebffe03ffc000fff807ffc00ff07f9ffffe0000000e73f8000001b7c00
  | 2, 7 => 0x1cee060000019b60000019e000000000001ffffffffffe01c0000383873b8da00e737fffff06ee7dfe3e3c63f92ff8c67c93eafc8bc300f8e1ceffe803fcd9b6fe81fb9ffffff8e70001fffffcdb001fffcf0000007fbfde000007efbee0007ffc1f1dc1c071707c1838c19638434
  | 2, 8 => 0x38fe0e1c70cc000007f8007ff8001fe000fffffff00ffc0383873bfda00e7366db2a06ee7c000000000007ffffffffff83fc03fffffffffffc03ffe000ffc1fe01807ff8007ffe00000000000000003f3fc3fc3ffcffffffffffff7f7f7fe3e3c62392800000000007c88c1
  | 2, 9 => 0xfffffffffffffffffffffff80000000000000000fffffe000003ffffc000000ff07c000000f8f00000000000000000380000000070001f07f1ff007fffffffffffce3e060000000000003e0ff01f81e000000701f87f801e1c07f00f80e30f818000fe00000f8003fc00007807c00
  | 2, 10 => 0xffffffc00000000000001fff07c07007fc1c1f00fe07e18e0fcc00000000000000007fffff0007fffe001ffe000700003fec006003fce0000e00fc0383e01fc0fc3001f98e0380007e0000000f00780000f0ffc003ffc000ff0007ffc00000679fe001fffc0c7f8383fff847c73fe
  | 2, 11 => 0xe0f038c000001c70cc0001a007077fffffe01ce6fffffe0ddffc0383873b8dae0ff37fdbfa06ee7c000000000000000033000000033000e0e000e368039cc000ca81ba017ffffffffffe00000fffffe000ffc00003ffffff00000000000000000000000000007ffffffffff800000
  | 2, 12 => 0xfc070ff0fc73f01f1ff8f33c3dfd8e0380f87e380000000000061ef2f83e03803fe0e00007f0000c007e1c7f1ff9fc7df1ff9f3ef9de7f73e00e0e1cee368001c1830c2003985007000007181c1f00fe07e00c0cc80383873b8da00000000000000001ffc1c39dc6d7ff39b36d957f773e
  | 2, 13 => 0xe3f8ffffffff8fe0fffffff3c3ff800000e0703000000000000000003fffffffffff1c07c78e3cc0000003fcfe3ffc6f8ff3ff37f979f7f3effff0ffffff3ffff1fffff3ffdff8e0000f80000380f8f1c798600f23ffffc0000001c07c00000030f00001c1c39dc6d0e73fbf7df703773e
  | 2, 14 => 0xe0f80e00ff8383fcdff6feb1c1f9fffffffffe39fffffffff99fffffffffffffffffe3f83871c33cf0869f9fe1fe1ffe707c03f81f86383f31c0701f0fc73ffffffffffffffff8e73f0ff7fbdffffffffffe6dfffc000000000001c07c78e3cc30f7960000039dc6d00000336d9500033e
  | 2, 15 => 0xfffffe0f038fffffe1c70cfffe1a707c00007e01c1f00f007818e0f0ffc000000000ffffffffffff80000000000000007f8003ffe007c03fce0f80fc0ffe383fc1ff0fe31f9fd800000007e01c1f00fe07e0000f0c00000003f001c07c78e3cc000787fe3ffffe39fff8ffccfe6ffcfccd
  | 3, 0 => 0xe0e1cee368000000000001bb9f7ffffffffffe39cfefdf7dc6dffffffffc000000fffffffffff000000380e03e1f8e7fffffc71e6187bcb00e001cee300038019b6c801819f7ffff8f87e38380f8f1c79861ef2ff3fc0000000fcffc000000f7f00000000381c0c00739b36d9500730a
  | 3, 1 => 0x7c1fe03f03ce3e06007000007180000000000000000000003873801a0007300d80a00e819fe001ffe0007f8003ffe000000001c0701f0fc73ffffffffffc000007ffffffff1b5ffffffffe55fffffbfc00000000000000000000000001fffffffffffffffff36d957fff3e
  | 3, 2 => 0x1f0001ff00007c00003f000e00060f83fffffffe3e0fffffffe71ffffffffc000000ffffffffc00fff801ffcfdffffef7ff3fbffff77f7ffffffff1f0fc7000000000000000007ffff800000000000000001fff00383e03803fe0fff807ffff0c707e6380000000000e000000000180000
  | 3, 3 => 0xe0000e00000000000000000000007f8387fffe39ffffffffffff1efffffffc000000ff000000000f8000001c1c01c06100701830c11030434fff80fffff83ffffffffffffc1fff1fc78000001c7f070000019e1003ffe03ffffe0ff0007ffc00f807f9fe0000000007ffffc000007c0000
  | 3, 4 => 0xff000ffffc03fc001ffff03e01fffffff8f87e39fffff000001fff00000000738000fffffffffff00067839cfc3fdfef00739b36d9503773efff80e00ff83ffe01fc0fc3fc1f9ffffffffffffc1fe6ffb7f58fdfff83e03803fe000e00660320060665ffffffffffffffffc00000000000
  | 3, 5 => 0x1c0701f0fc73f3ff1ff8ff0c3de5ffffffff8001fe000fff801f00ff3ffffc73b8daffffffffffffffe7c01ffe001ffffffffffffffffffff00000000000003ffe000ffc000000e0380000001fffff00000061e003fffffffffffff0007ffc00000001fffffffffffffffffffffffc03fc
  | 3, 6 => 0xfffffffffffc701f0000000c3c007ffff8000001fffff00000000000000000000000e3f83871c33000001fe3e3ffe392ff8c67ffe6afc8bfde0f80000000383e01fc0fc31c0007f8007ff8001ffffffffffe0000007c1fc7fc01f00000000000000001ffffe3fe00ffffffc07e07fffc0c
  | 3, 7 => 0xe0000000000380000000003000007ff077fff1b5ffffffffffffddffbfffffffc00000000000000000001ffffffffffffff39bfff957f77fe000001ce0000000000000000000071fc7f0781c600000000000000000701c07038181c07c60c30830f6143e0fe0000000f83fc000001c7c00
  | 3, 8 => 0xe0000e000003fffffffffff001f87ffff8000001fffffcdb655fff000700007c0000fffffffffff300791ffffffffffffffffffffff83773eff070ffffc73fc001fff003e01fe007070e771b401ce6cdb65400000000000703818fffffffffff00e615f9f01fe1ff07e7c03ff1f87b83fb
  | 3, 9 => 0xe0180e001c838060064034304060ffffffff8001ffffffffffffffff3fc0038c4000ff000192400f80180380e00000000e03e3c71e618780000fff1cefffc03fff9b6ffc1ff9fff8387fffe38380f8f1c79861ef2c0000000380000000600300000605fffffffe0007ffffc000007ffc00
  | 3, 10 => 0xfffffffffffc001c1830c20039857ffff8007181fffffcc0641fffccbfffffffffff1c00078e000300791ffffffffff07fffffffff87fffffe0000e00000383e01fc0fc3001f87ffc07ffffc000000000000000003f3fc3fc3ffc1c07c78e3cc30f797c1f01c01ff0000000000006383f3
  | 3, 11 => 0xe0e1cee36803801980c80181997fffffffffffffffffffffffff003ffffc7fbfdeffffffefbeeffffffc1c01c01c60707003f81906303f2ffffffffffffffffffc0fc3ffff9ff8007ff8001ffffffff801f00ff3fc003ffc000ffe737fff2af807f9ffffe381c0c7fffff061847fff0a
  | 3, 12 => 0x1ffffffffffff00003f80006003f01c0700000003ffffffffffcc3c00007070000000000000000000000000000000000000000000000000001ffffffffffffffc03ffff87f83ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0844823ffffea92503ffeafae484af81346b9245f1c067608f224a5264a64b7fffffffffff000001d1f41ca5ff0747ca3f81f8739bf37d6f60844821f5bf4a92503ffeafbea023ff1280fa842fdf001f89ff097878f3b8da25e7366db2a5eee7dfffffffffffc94a56adb5f8042a0
  | 0, 1 => 0x5c2f25f0fc7160b71e28f328ede1c94a4c94c96f25295ab6d7e000003a3e8394bfe0809005502b00005402f74835bb500bdda807ff80dbc0fff4040840003fd084a92003f12ae747d07293681d1f28fe0281ce6fcd70bc97c3f1c5c2fc78e3ccb3f7964bc3c79cc2412f39b36c802f773e
  | 0, 2 => 0x25e1e3cee3689718d9b68a97339e7fea6fffdbef25295ab6d7e000a836a86b0c719adaa5219272aa2a185dbf7c10890476ffb9524a07ffd5fed404fde2503b5085ff6003f13fe10700121718041c20cc06408c4cca48aca4a5208ff4217ffc0003b007fe809ffe4a07fa10bffe007e27fc
  | 0, 3 => 0x5c2f2080482170bf0a10502cfca592f0f04220104bce6449200bdd47ba1a8394bf40e86947f03c0e737e6b8000be04802e0103c70005823c8256163cee160959c59b6c217bb9f7ffff84224112529500000001000095794f38e65255ade6d8d55d5e7b47a1aae968a51e81e95546260694
  | 0, 4 => 0xe845be52257fa112bfc003f921f83ef7f0422410fbdfe549281fff57c108487038180427060c30812e614d0d40ca5fa03434a3f01e0739bf300bfb000dafdb75aea92afff32ae747d07297fc191728fa07e1466f8f7afef7e7fbf9294ad5b6bf008500d1d40ca5fe03474a3f01f0739bf3
  | 0, 5 => 0x929496522503ffffea925000015012f0f1e771b49118c9924d543298570bc97c3f1c1004850a28c008500b85e5516975ae17e16aab9d9f96b7d6f67fefd71f5bf5fbef33fffffffb7b0422411fedfa549281fff57d222a146239225e7366db2aa111832529325325bfd7ef7fdbff800000
  | 0, 6 => 0xcd1bed9c1ceb3479c67636ae7666a41502287e0090528f00781466f0ffbfeffeffff9294ad5b6bf00854098564ba1f8c2617a3c61e459fbcb9294992992dedfdefdffefc000007fa027ff92816e842eff800b89ef097878f3b8da0084244922a008441d1f4025290bf47ca155aa7f39953
  | 0, 7 => 0x79cec63e1f19e723c78e39bb467aae1792f83610b85f8f1c28167ef2c95010f388402542166d8005c4e79ffc3dfffced494212adb150042a0ff404fff250248a5156d5000cd51ffa0276b1281fe842fe9001f89ff3a3e80001200e8f942a0140e732a64bc3c58dc6412f39b325902f773e
  | 0, 8 => 0xfcff2ff2fff242521568af0021503ef0f3ff73b4fbce6fdf655fddff800003deedf76d6b57fffffff7ffedad6cfbdfac36b7abf6de47fffff9294992992de4a52b56dafffdeaf805fdfbdb690017bdab6a80076a8e8f43683c0e3cebb6ad5573b372d70c627383c1cc31b870e38c89730a
  | 0, 9 => 0xfffff084daffffffea92fffffeaf805fd8002410017bd00028007600e4a5264a64b7debfefdf7ff0000004bc3c58cc2412f39b324802f773effffffffffffebf7bfedfff9edf9d1e86d0781c747a070e38669810d000003deedf70000055b6bf000540dbd7cfbdfed36f7bbf6df57fffff
  | 0, 10 => 0x5e2fb5f9fc7d7cbffe3ff3ecfde5ffffffffffffffad7fffd7ff99ff05c17c6b401f1706b80fc0f18c819fe809ffe4a0490002ada000002a05c2f25f0fc7170bf1e38f32cfde5c15fdc00ed7f057bd020ffe07600db5ad9b59b486d6b52a4940fffffe0000000000036b5a9524a07fbd5f
  | 0, 11 => 0xfffa4fffff83ffed5ffffc3fdffff42007291281d0800fe0001c80fc378fcf7c7f3dde3fcf9e7ddb3f796b01c08603822c0460c10625088c15c2b25f0fc6170bd1e38f22cfde5805fd8006d7e017bd0007fe07600c97878f3b8da25e7366db2a5eee7c4bc3cffdeef12f39bb7dd72f77be
  | 0, 12 => 0x6d6b66d66d2000000000003fffffffffffffffffffffffffffffffffc97878f3b8da25e7366db2a5eee7dffffe108904494a54000000040009795f9ad92fe5e5af57fafc632067fffffffffff6fef7efff7ebddefbffffd7d1b08ffffffae940ffffbf2529325325bfffffffffff800000
  | 0, 13 => 0xfafe9f7bffdfebf7bfedfff9cdf98b82f8d6803efedff55fa9ffff57e4a5264a64b7fffffffffffff7abfd1f40485d60747ca3701b0739b73da1e1c311c97686326493568446080484fbddbee01205ab6d7e000a83a3e8394bfe0e8f947f03f0e737e6fbdfcffdfef3ef7fbf7df77fffff
  | 0, 14 => 0x25e1e3cee368979cd9b6ca97bb9f747d07297fc1d1f28fe07e1ce6fcffffffb5bfe89294ad502b0008541f5fd3ef7ffbc94a56adb5f8002a0fffffed6ffa3ffffffd2fc3fffffae1792687e10b85f8f0878167ef2db5ad9b59b480000000000000854090541ca5ff02414a3e81f8519be3
  | 0, 15 => 0x9294992992dfffffffffffc00000747d07297fc1d1f28fe07e1ce6fcc02fec0036bf00b5a8003bf02a005ffffffffffffffffffffff8042a024e123c2e360939c19b0ca15b99d7ff0f7fff3b5ff8c6fffc55f99ff170bc97c3f1c5c2fc78e3ccb3f797f9fe5fe5ffe7e7fe3ff1fe7bfbfb
  | 1, 0 => 0xfffff5f4fc73fffffebaf33fffefae1797fdfffeb85f8fbefff67efac000015c2d140000050a28c000500017f6001b5f805ef4001ff81d803e8ffbe52ffffa3f7bfc0fff9edf9805d00006d40017280007e006600e4a5264a64b7fffffffffffff7abff9fe5da5ff47e7fe3fa1f87bfbfb
  | 1, 1 => 0x7d6f65f4fc71f5bf5ebaf33fffef8b82f8d6803e6e8d705f81eb99073ffffcf3badafffffeedb6afffeffd1f41ca5ff0747ca3f81f8739bf3ffffffff6d23ffffffff503ffffffffffcd6ed7f25295ab6d7e010003fd013ffc957ff4217ffc0ffc4ff9fededffffae7fb7ebfffe67fffff
  | 1, 2 => 0xbfb129dafc02f7a02dffc0ec01ffffffffffff25295ab6d7e010a83ffffe6b76bfffffffffffffffabfffffe14a906fffffd536a2fffd5f9294992992dfffffffffffe84420805fdfbdfffe017bdab6ffe076a8d7cbfd7f7f1f5f2fff8ffcfbbff9e280a434000e0a034007006086008
  | 1, 3 => 0xfffff0844823ffffea92503ffeafffffffffffff6fad7effd7eb99ef3b7efbf7bffaedff77fdbfaffffff47a1b41e071d1e81c38e19a60434ffffffffffff7affbf7dffecfdf5ffa027ff9281fe842fff801f89ff3ebfa7defff7fffffffffffe737e701201001250747ca3f81f8000000
  | 1, 4 => 0xe8fa0f7bffdfa3e51fedfff9cdf9800007295bc000000aa0560000a837afef7e7fbffffffffffffb3f7962008024120a2e17e3c71e6000000da1e1c311c9768e726497568cc6192f0f1e771b44bce6cdb654bddcfbffffffffffffafdeffb7ffe7b7e7d5f53cb7ff1f5fcbff8ff9f39bf3
  | 1, 5 => 0x1a1a50a805039cca989020810800a2401100480a000003fffffffffffdabdefdb7ffa3b7c704203ef76fbc10806adb5f8002a02541e3ce21689518d9b60297339e36b5b36b36900000000000167efaecf536cbe4f7b3d4bd7bebf4c0869b43c3ef77fbed0c66edb7fd08ae1
  | 1, 6 => 0xfffff0844823ffffea92503ffeaf92f0f14721944bce64cb244bdd4fa8f4368180e0a3d038708304c0868b85e49a1f842e17e3c21e059fbcbe8fa0e52ff83a3e51fc0fc39cdf9dbfafdf7f9ffffffffffffebddcf80202042209225e7366db2a000001d1f41ca5ff076fdabfa5f87fbfff
  | 1, 7 => 0x5c2f25f0fc7170bf1e38f32cfde5fea027ff1281fa842fff001f89ff3fffff2d572dfffffbb6dd5fffbbfb43c20001006d0c6440020508841a3fffa0fdbfe8ff7e1c7ffd3ee1b8b82f8d6803e2e0d701f81e31903097878f3b8da6def76edb6afffefe0000000000012b189124802f351e
  | 1, 8 => 0x5c2f25f0fc2170bf1e38f02cfde5d1e86d0781c745a050e28668800c3ffe90211200fffb52a4940ff7abfffc3dfffced7ff39bfff957f77fe1795f1ad02fc5e5ae03f0fc6320641080c00804304201020822000003fffffffffffb7f7bf7ffbf5eef7dffa9bfff6fbffeb5ffff5ffe27fc
  | 1, 9 => 0xe8fa0e52ef03a3e51fc0d839cdf9ef5fdefcff7fbd7fdfbefff67ef2d70bc97c3f1c5c2fc78e3cca3b787fffffffffffdbeb5fbff5fae67bc0501608400201408401200063206494a4c94c96fffffffffffebcd4780000000000000294000140033007fffffffffffc94a56adb5f8042a0
  | 1, 10 => 0xfffffed6ffa3ffffffd2fc3fffffffffff6b3691ffffffe9281fffffc000030c452500000112495000101d7f5bcbfff1f5fcbff8ff9f79ff7a0d00a020382834001c00c1100186d4a4ebcdb6ffffffffffff400f03ff537ffedf7ffffffffffffc4ff9240012520007fa10bffe00000000
  | 1, 11 => 0xbfb000daa002f7a000fc00ec0181806806800606007003806101013fd013f78940ff4217fd800fc4ff8b85e4be1f8e2e17e3c71e659fbcb480a04100c01202102001028446080000329128000000000000000a83afeb795bfe0ebf97ff0bf0ef3fef2529325325bffeb5ffff5f800000
  | 1, 12 => 0xffffffffffff6a73b76dbfe86570ed0f0e188e4b2421122492a000203ffffcf3badafffffeedb6afffefffededffffae490242adb460042a05c2f27faff7970bf1f3cfbacfdf5f57d0f29ffc3d5f29fe0fe3ce6fcdb5ad9b59b4800000000000fffffeb85e4be1f8e2e17e3c71e659fbcb
  | 1, 13 => 0xe8fa9e52ff8fa3e5bfc0fcf9cdf980000000000090108100081422107ffd7ffffdff9294ad5b6bf008541ffc3dfffced5bf39bbff952f77be5c2f25f9fc7d70bf1e3df3ecfde592f0f1e770b04bce6cdb610bddcf897878f3b8da25ef766db6a5ffe7eb05e4861b8e2c16e0c11e651d8c3
  | 1, 14 => 0xa3d0da0f038fbfedebd75cffdebfffa027ff9281fe94afff881fabff570bc97c3f1c582dc78a3cca3b78600001eb56f9000002ac95d0002a0edfbeed6ffa3a3f59fc0fc39edf9fffffc42a453fffff569aa3fff57e4a527deedf7fffffffffff0005400000125325b800002adb5f800000
  | 1, 15 => 0x7defe5f4fc71f7bfdebaf33fffefdbfafdf7f9ff6fef7efff7ebddcf9a3a8194bfc048a947c03e0a337c64bc3c7dfc6f92f39b37f97af773effff60844823ffff4a92503ffeafd1e86d07808147a070e38009810d3ffbf8211208ffeff2a4940fffabf25293ef76fbc94a56adb5f8002a0
  | 2, 0 => 0x17bff1addafc5effe03fffc6fe07ffa027ff9281fe842fff801f89ff3b7efbb5bfe8edff77f4bf0ffffffffa1bffe4f1ffe91fffe19fe27fca3404a0f01028d0041c70013021a6d4f4e9ccf6ffffffffffff42230648506084425da18c9924d5000000dbc3cfbdced36f39bf6d957f77fe
  | 2, 1 => 0x5c2f25f0fc7170bf1e38f32cfde5c94a4c94c96ffffffffffffce654e4a5264a64b79796bd5febf000001fffffdacda47ffffffa4a07fffffda9e9c311e9f6a63a6493de84460ffffffffffff25295ab6d7e010a82df5366b64b7fffffffffff5c4a38bc5e6be3f8eaf17e7c73e6d9fbcb
  | 2, 2 => 0xfffff9addafffffffffffffffeafc94a48000001fffff549280000003fd013ffc940ff4217ffc00fc4ff800000000000000000000007fbd5f25e1e2c6e320979cd992c817bb9f747d07297fc191728fa07e1466f8fffffc211208fffffaa4940fffabfd1f41ca5ff0747ca3f81f8739bf3
  | 2, 3 => 0xff6f65f4fc73fdbf5ebaf33fffeff43507297e8190528fa0781466f8fb7e93f7bfe0edfb57fdbf0ff7fff05213002051c148140821980000000000129005c0000002d03c00000747d07293681d1f28fe0281ce6fcc02ee80036ba00bd60003fa03b006905e48a1f8e2416e3c01e651dbc3
  | 2, 4 => 0x2f2000d87000b70000f300ec01fffff8422411fffff549281fff57c000000000006d6b52a4940ff7abffffffffffffffeb5ffff5ffe67fcfbdede3f1f9fef63e7cf3dfb467affa023ff1281fe842fdf001f89ff2df57eebc0ffb7d6b87fc3f5cc87947a1b41e071d1e81c38e19a60434
  | 2, 5 => 0xede1efdee76bb79cdff6cabfbbff0280b042001000000000000319033fd013ffedf7ff4217ffebffc4ff84bc3c79dc6d12f39b36d952f773e25e1e3cee368979cd9b6ca97bb9f2f97b2fefe38be5faf1ff9977ff3fb5013b58940ed4217f4800fc4ff8b97f6be1fdfae5ff7c71ffd9fbcb
  | 2, 6 => 0xda1e1c319edf68632649bfe84460ed0f0e9c8e6fb43193369bf422305b5ad9b59b4800000000000fccff8fbdfcffdfef084252a59570042a04c2b24d0fc2130bd1e10f02cfde592f0f1e371b04bce6cd9650bddcfbffe93ffdb40fffb57ffd40ff7fffffffe1089047ffffd524a07ffd5f
  | 2, 7 => 0x256163cee160951859b68217339e4b5adcd4e97fffffffffffe25c4289787afbfcff25e7377ffbf5eee7db47c38e3f92ed1ce7c93ead19bc325fbe3cefbe897fdd9b6fe97ff9ffffff9e73491fffffddb281fffdfc00001deadd60000054b2ae00054143a1941c07150e81838c19260434
  | 2, 8 => 0x9294992992decf52f5efafc000007fa027ff9281fe842fff801f89ff1b7af9f7bfda25e7376dbaa5eef7d2529325325bfffffffffff819803fffffffffffe4af7b56dffc0ed51805fd8006d7e0129500057e010003fbfeffeffffffffffffffff7f7f690140820180000000000005088c1
  | 2, 9 => 0xf7bb7ddb5ad5fffffffdfffc94a4c94c96f25295ab6d7e000003ffffc211208fffffaa4940fffabe084241008040213810208009710a9795f9ad92ffffffffffffc6320609024894802e2e0d701f81e000000541786b001e1506b00f80e18c818000b600000f80025400007804000
  | 2, 10 => 0x6522500000000000000015076fd276b7fc1dbf6afe97e1fefffc0000000000000000000000000001fe809ffe4a07fa10bffe007e27fce8fa0e52ff83a3e51fc0fc39cdf9ae1792687e10b05b8f00781476f0ffd013ffc940ff4217ffc005c4f79fec2dfffcac7fb38bfff847f77fe
  | 2, 11 => 0xa0b038c000001450cc0001012f0f7fffbfe4bce6efff7ebddefa97c7af3bcfaedff77fdbfa5eee7c408004844201020033000022033000a1a000c26802948000ca80a8017fffffffffff25295ab6d7e010a8000003deedf70000055b6bf0005400000000000036b5a9524a0000000
  | 2, 12 => 0xfc6f2ff2fd73f1bf1ff8f33dfdfda615926836100000000000167ef2fa3e8394bfe0e8d007f02b0e407e14fe3f79fc7dd3fb9f3ef9daf773e25e1e3cee368129c9934ca84b9955078052179c1d1f28fe07e08c4ccadfd7efbfcff9294ad5b6bf008441ffc3c79dc6d7ff39b76d957f777e
  | 2, 13 => 0xa3d0df7fb7de8f40f5efafd3035a021090e0703000080810410010803fffffffffffdebfefdf7ff0085406fcbe7dfc6f9bf3df37f97af773effff6ffffff3ffff5fffff3fffffae0202f85a28b85f8f1c799608f23ffffc211208debfea84140b3f2966bcbc7dde6f3ef7fbf7df72f773e
  | 2, 14 => 0xe8fa8f5affcbb7fddff6feb9cdf9fffffffffeb9fffffffff99fffffffffffffffffb3d4bd7bebf4c8d69f9fe5fe5ffe7c7ee3fd1fe73dbf35c2f25f0fc71f5bf5ebaf33fffefffffffffffffffffffffffffffffc000000000004c2b4284140b372960000069546900000224915000220
  | 2, 15 => 0xfffffa8f4bafffffebd75cfffebff47d02287e01d1f28f40781ce6f4fff5366b64b7ffffffffffffc4ab80000000000036a109524007e255cecfb2fd2ffe3b3fd1ff0fe3dfdfde45d06287f41d1f28fe07e1466f0d60b815c3f145c2fc78e3cca33787be3ffb7a39fef8f7ccfe6fdceccd
  | 3, 0 => 0x256162c66120000000000017bb9f7ffffffffffffffffffffffffffffffffe6b76bffffffffffff008001bd7f6be1f8e7fffffd75e659fbcb25e043cee300978c59b6c8179b9f7ffffafa7e39bd7fdf1c79967ef2ff3fc8201208fcffc2a4140f7f2b609434391c4d12f39b36d9509730a
  | 3, 1 => 0x1408401200061206107001217180010008804400008801407863001a0506300d80a18c819fe809ffe4a07fa10bffe000002a0debfbdf9feffffffffffffc021407ffffffff7b5ffffffffed5fffffffd01021000092000000000000001ffffffffffffffffffffffffffff
  | 3, 2 => 0x170041ad00005c08403f000612060b82ffffdbfe2e0d7abfd7e319ab3ffffe6b5208ffffffffd40fffabfffdfdffffef7ff7fbffff77ffffffffff5f4fc724a52b428a300214036b5b042241000000000001fff57febe83deffe0fffb57ffff0e737e6b80001000002e010142000582148
  | 3, 3 => 0xe8400e52250200001540000001507ffffffffffffffffffffffffffffffffc211208ffd6baa4800fccab84381841c06110e01830c11260434fffedfffffdfffffffffffffdfffd1e86802000147a07041000981053ffe93ffffe0ffd217ffeb0fc4ff9ffa9a1080007ffffd524a07e255c
  | 3, 4 => 0xff6a4ffffd03fdad5ffff03fdffffffffafa7e39ffffff5d799ffff7edf536fbecf7fffffffffff5c4e78fbdfcffdfef1af3dbb7dd72f77befffa4ed6ff83ffed5fd2fc3fdffffffffffffffffffffffffffffffffa3e8394bfe0a0f107703b0462765ffffffffffffffffffffff8042a0
  | 3, 5 => 0xdcbf2df0fef3f3ff1ff8ff2cfde5ffffffffb691ffad7fff801f99ff3ffffefbfeffffffffffffffffefe017f6001b5fb6fffd525fffffd5f0094900092dc02f7a000ffc000006f5fd8402411fffff54928167e52ffffffffffffffd6bfffebf008541fffffffffffffffffffffffe67fc
  | 3, 6 => 0xffffffffffff7affbf7dffecfdf5fffff8422411fffff5492800100020a4260240a3a3d03871c33000001febcbffe7b2ffad6fffe6afeaffde8fa0800da83a3e51fc0fc39cca9ffea6fffdbefffffffffffe000a805c17c6b401f1204a80b40f008001ffffe35a90ffffffd57ea7fffd5f
  | 3, 7 => 0xe84000000003a1000a80003900a87ffafffffbffffffffffffffddffbfffffffdb489294ad5b400008541ffffffffffffffbdffffdfff77fe254043ce2100000011240000011051e86d0781c7052050a286600008170bc8703a185c2fc68c348b3f6962e0be1080040b835c024000c640c
  | 3, 8 => 0xfad49f7bb7dffffffffffff901f87ffff8c66535fffffddb6d5fff57f7a5277e6db7fffffffffffb04791ffffffffffffffffffffffaf77beff6f6ffffd73fd1a5fffa33f33fe12f0f1e771b44bce6cdb6540108825ad6e7a7cbffffffffffff12e615f9f41fe5ff07e7da3ff1f87bbbfb
  | 3, 9 => 0xc81a0c101c832061064034284460fffffffffffffffffffffffffffff680030c4100da000192400a00180b85e4341b0e2e17e3c71e659f94b25fff3cefbfc97fff9b6ffd7ff9fffb7b7fffeb9bc5f8fbef9967efac0080010380000210600300022605fffffffeda47fffffffea07fffff
  | 3, 10 => 0xfffffffffffe5adebd7defc4b9d57ffff9637591fffffdc96c1fffdfffffffffffffde96afdf6bfb0c7d1ffffffffff47fffffffff87fffffe8d00e52b783a3e51fc0fc3901f87ffd27ffffc125200ab6d60000a83f3fcbfcbffcdcbfc7de3fcb3f7d6d0d40ca4da000000000000739bf3
  | 3, 11 => 0x25e1e3cee368839499a4ca91a9997ffffffffffffffffffffffffffffffffdffbfdeffffffefbeeffffffd1c01ca5ce0747083f81907313f2ffffffffffffffffffffffffffffffea6fff9281ffffffffa81f89ff3ff033ffe9d2ffe737fff2afc4ff9ffffe389d0c7fffff565a47fff5f
  | 3, 12 => 0x1ffffffffffffd6a57fdb5ff243f0debfb9a9daffffffffffffecfca592f0f04220100108400000001000120a8000120048294280140a33287ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 485 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 485 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 485 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 485 then wireAt i else 0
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
  | 7 => 78
  | 8 => 57
  | _ => 0
def CH : Nat → Nat → Nat
  | 7, 0 => 0xbf96f89dbe31eb63bb34bab4b2754e97ac65e7a8a5a38bb89b704e7b9a9a9c9d98d6290593ada7f2880948ff86eff6a48645f25585c8c0fd804a13717f137e127d7f39fa7a7d5151796f777575b65fd374d11cd371bb68616ed9ebf36ddd217a6dc9ac696bbd940c643c4cfc63e0daa363d7187c60c2b5c854b6764c5476faa352b0a2c651231ff24cd0924947ecec1745553f88437d77b841dca50e41ba6c903bf942313b30234f399419c33976a0a936d0c11e36656cff361da6be352a8716313cebec30f8a76830be633523fd98f4234c8084200418631f83d1e61e23ff711c71e4881749637516fa6d0e0b4468b70703f3cf0280728c01701e9d0145ee08
  | 7, 1 => 0xee573222ea5ac554e668c321dfc005fcdd26fa45db71c8ebd9baf25ad64c5e49d3e17c61cdc71827cd333cd1c55a2346c51ee278c1322c55
  | 8, 0 => 0xf8213c27f7e6f7f4e6c9add1e6b6c017cee4c0d7cdfdc547c2f82f95bcfc50b1bca76cc7bc493651b873dd03b3a73663b270e6dfb1c7f7b8b1835a13ab18fe74aa8f5ebaa44f8f049d74f308995f26dd95cf9faa8fd5b8278d7050208ca08ee27f4e6f717b9511f578bbf1df78684b4e6ffb47d66ecbe70b6a64da186905f1de687be4eb62c0d36d5ffebdc45cd9d4965ad63cb1574bad0e4ece85e748729a8741a5e6103ff68f7c362d840b34f2412820e76f151aea0a4d19d93785165c0719143b447a1133706109b19a3509362f25090539cd0542e9eb02364b0c0207384501203cb5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 7, 0 => 0x0
  | 7, 1 => 0x0
  | 7, 2 => 0x0
  | 8, 0 => 0x0
  | 8, 1 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 47 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 47 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 570 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 570 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 603 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 603 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366914372636238235624759634165760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [10, 0]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [7, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105428__k11_aux

theorem PEqualNP.Outside.V_meta_105428__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914372636238235624759634165760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366914372636238235624759634165760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105428__k11_aux.upper, PEqualNP.Outside.V_meta_105428__k11_aux.lower⟩
