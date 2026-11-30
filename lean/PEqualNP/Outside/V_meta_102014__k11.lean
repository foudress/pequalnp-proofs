import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102014__k11_aux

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

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xff888888ff0000008888000000000000ff888888ff0000008888000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0f0f0ff000000c000000000000000fff0f0f0ff000000c000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8f8f8ff000000c888000000000000fff8f8f8ff000000c888000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 51), (24, 88), (25, 89), (26, 90), (27, 59), (27, 91), (35, 51), (35, 99), (43, 59), (43, 107), (49, 51), (50, 51), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (67, 99), (72, 88), (73, 89), (74, 90), (75, 91), (75, 107), (80, 88), (81, 89), (82, 90), (83, 91), (83, 115), (97, 99), (98, 99), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122), (112, 120), (113, 115), (113, 121), (114, 115), (114, 122)]
def r1sG : List Nat := [19, 24, 25, 26, 27, 27, 35, 35, 43, 43, 49, 50, 56, 57, 57, 58, 58, 67, 72, 73, 74, 75, 75, 80, 81, 82, 83, 83, 97, 98, 104, 105, 105, 106, 106, 112, 113, 113, 114, 114]
def r2sG : List Nat := [51, 88, 89, 90, 59, 91, 51, 99, 59, 107, 51, 51, 120, 59, 121, 59, 122, 99, 88, 89, 90, 91, 107, 88, 89, 90, 91, 115, 99, 99, 120, 107, 121, 107, 122, 120, 115, 121, 115, 122]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [82580064121688, 47396228913203, 82648512026723]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd106df8c
  | 5, 0 => 0x454315ef
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a000000000a0a0a0a00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f008080808000000000808080800000000f0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | 6, 0, 0 => 0x3b5706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff001ffc0319d6a67f5c62e738bf931900067c0f80f81fc3f07c07df33e00000003c0fffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff843ffd173bd6aeff5d6be73aff973b842efd1fd4fbdfd7fafc7fdf33e52b842afd1ffffff52ae
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (44, 108), (46, 62), (46, 110), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (98, 102), (104, 108), (104, 120), (106, 110), (106, 122), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [24, 26, 28, 30, 30, 36, 38, 44, 46, 46, 52, 54, 54, 56, 58, 58, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 96, 98, 104, 104, 106, 106, 112, 112, 114, 114]
def r2sG : List Nat := [88, 90, 92, 62, 94, 100, 102, 108, 62, 110, 116, 62, 118, 120, 62, 122, 62, 124, 100, 102, 88, 90, 92, 108, 94, 110, 88, 90, 92, 116, 94, 118, 100, 102, 108, 120, 110, 122, 116, 120, 118, 122]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [85959982864484, 85891531826264]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x109cf4d1
  | 5, 0 => 0x1e05537
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000141414141414141414141414141414142aaa80002aaa80002aaa80002aaa800055005500550055005500550055005500aa000000aa000000aa000000aa00000141414140000000014141414000000002222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | 6, 0, 0 => 0x3d9886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xffc000fff8000f3cf1ffcf03f00ff07c3c03f3e39f000000f807c0000031fe0ccb2ca36d6bfffffc0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8a3fffa157f3cf5ffcfa3f5cff47ebc5ff3eb9faa175cfa47d57a28f5fe8ccb2ca76d6bfffffeb6f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 51), (23, 55), (24, 88), (25, 89), (26, 90), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 51), (35, 99), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (49, 51), (50, 51), (52, 116), (53, 55), (53, 117), (54, 55), (54, 62), (54, 118), (56, 120), (57, 59), (57, 121), (58, 59), (58, 62), (58, 122), (60, 62), (60, 124), (61, 63), (61, 125), (67, 99), (68, 100), (69, 101), (70, 102), (71, 103), (72, 88), (73, 89), (74, 90), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 89), (82, 90), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 100), (97, 99), (97, 101), (98, 99), (98, 102), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [19, 23, 24, 25, 26, 27, 27, 28, 29, 30, 30, 31, 31, 35, 35, 36, 37, 38, 39, 39, 43, 43, 44, 45, 46, 46, 47, 47, 49, 50, 52, 53, 53, 54, 54, 54, 56, 57, 57, 58, 58, 58, 60, 60, 61, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 97, 97, 98, 98, 104, 104, 105, 105, 105, 106, 106, 106, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [51, 55, 88, 89, 90, 59, 91, 92, 93, 62, 94, 63, 95, 51, 99, 100, 101, 102, 55, 103, 59, 107, 108, 109, 62, 110, 63, 111, 51, 51, 116, 55, 117, 55, 62, 118, 120, 59, 121, 59, 62, 122, 62, 124, 63, 125, 99, 100, 101, 102, 103, 88, 89, 90, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 89, 90, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 100, 99, 101, 99, 102, 108, 120, 107, 109, 121, 107, 110, 122, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0x3ffffffffffffffffffffffff
def pool6G : List Nat := [94687759066200, 115651614421859, 64005505046590, 86995358137176, 59577276258355, 87123935058020, 64035435537470, 59508234868798, 116751005344867, 51811522402867, 82580064121688, 115651611154531, 43255948138547, 59713453774948, 115651560822883, 62858614495283, 87063805515875, 116798132807000, 43255139620964, 84925183900504]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 39
  | 6 => 650
  | 7 => 2314
  | 8 => 1292
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbc64ba4e661bb7fa57e785e7
  | 5, 0 => 0xfaf750efe65f907bda559bd0cd4e4943cbac157aca7d048ec36d2b32bd1901dabb326a87baf9991aacc4a5d6a819ae7898c978c592ae43dd8474884383429c6c816abaeb755d2043649eb9a9626e1aa15b241e20516e6aa94b4e5c694aeed6b74a00d881464277f342b12e8a3a79c4fa36accd66295d8fff27e203e727d0b82c2758207426c54122256cfcd614517cbe1062bb8a04d86f00038308cb
  | 6, 0 => 0x148be458133a38a512f62ab612b6efe11290a6731244be1611f2d6e211e9babc117be1b21176d6b5116c5fb7113a78301063bff3101df5500f42895c0f16fb550eda84b20ec867210e129ac60dc5911a0db140450cd901190c52cb8b0c33b8220b2234e40b02508c0a74f6a70a5a52d60a31afe70a2f024c09fe743a09d210e409a901a9096ff56608b66d160863b3ff07ffefec077ea35706b129220697ad3605ac4ebf0551209a04fcb60d04c1f8bd047c4d100425ed97040e8880040dc92803ed970403eb20ac02bb5ad2029db88302529a1101c6b55201b1e652018a9abe01735e180142aefc011d86ac00453c24003fdc58003e1180003597df00123513
  | 6, 1 => 0x2f5fe4742e8bacbc2e6f19e82e6a59ab2e69cbf72dc82e312db2f07e2d9d2c3f2d4ad32c2ce5daf12c77dfff2c5aabf92c4b6df72c0753bf2c01fcd22b7663082b041f822af217332a588305294030be2868188f2861a910282dc50727f066a7274de05626ba5b1926526774260a110525e3906a25dce7af25841009232f8d6f23168cad220114ec21fe232b21e4b55221b7d72221639cdf20ff1b3720db29821fec3c9d1fb82d731f7eab091f57f7631f27d53e1e4192681cbf7c011ac251271a73430219218dad18660f5217f6bf5a17c26f2e17564a39170f3b8a16ccf49f16ae8780169d49db16899af31620beee15ad7cda1534a23a1526e25114c4a432
  | 6, 2 => 0x46d9b8fa462a732b45e76e6b432c53cb42cc4d8d4243a6714212c98d42066b3e41635879415b078141407a2a41031ea040b7b24d4080ca73406b1781404faac6401e1e1f3fb3ec073e339a2c3cbb57283cb28e093c1ffec23bf6f7843bd681733b96a0e83b3966eb3b35caa23ad680b839a3bab1390bcc2938ce095238588f6f3817c82337c6b00637b419f037aecd143734cb6b3701c37136f4a83036d46f7436b1306236a0c49c3651b67735c7345634f8229734b6d41534226513338431903334bdae32836c8132460b5e321797f3320e9b5f3202cc1b31238b58310640a230d6b87e30bc59a830aec29c305801232fda68312fbdc0be2fb167072f654a5b
  | 6, 3 => 0x5df13d025d53f8015d41966f5d3febd55ca5c04059d8bc93597920c0596a4c8a5960bc74594311d4591270ca58ce8e9358b4d30958a4cc4857d864a757163378550699d254ac7cc7543702e45408a79c54005e5a538d408952cc3cf652b2e2e95295406f522057a751eea7a551d1490751c09b0351bc929e51386609511d62da50b9ffe95055d71650408f5d4fd4d1174f9bfc504f9632404e571a5c4cfed7d64ce7f8e04ce779a24ce4b4174c615ffc4c34d1694a722e714a219f0049cbcec449ca1435499ac79748c44e66488304a9487d011348714e2248415a9c4829e16c47fdbe7d47d7b9f447bf107e478b0a27477bfb554773f5664754d67d46dde797
  | 6, 4 => 0x7b12566a7ae5f78f7983854278e1058f789afcba7733270976e082727649ed3c762cd21a757f234f756cf26374fc5d4b741a191f73b6d81c7396791c7318e02a72c38ca870ed799f7095f1e67023c3397009635a6f121ff56e5bde596d88b8746d24db0c6c0c6b746bfcf97e6bb3448c6b9f54cd6b933ea06ae96d6d6ac07fed6ab33fbf6a4bf21e6a01ee9269d3a7d069cb53a3692a159e69114d6468dd4b4b68871e9267d056d066bfc717661891cf66062a776601543265e8671665ddb53165dbb60565b6c7fa64fb3244649ec91264976db6645b74886425a81964015fe763bc03486298be0f628b6c5f605e3c145f92007c5e2696f05e1412015e0cd01e
  | 6, 5 => 0x98918d5997a51c2c9785756a9702d19e968c41f3948ac20a9464c08e93e694f293546340929cb60490d7f18490b0ee0c904d10a4900765918ff526188de0740d8dc931268d91ecf78cf978fa8cf6f2258cdb9e198c0236ae8b72df238ab1a1bd895a1c6689106177890e09fe88c28bc687fc09ff87aef9ad87510d74869ef362867f34a585e0620785aed9ab858761a2853bfdba8508891385075f2284edcd74838b0de7837bed8f8371525d8364a35381fbf50881c2949881558c9480a0151380428fa9800fbbee7fc127ba7fb287467f9a76bd7f6d8e597f54d1e87ec526f07dbc8b997d6fef637d4621b07cc562b77c965f5b7bcfe8287b7073f17b27c2e5
  | 6, 6 => 0xb21a17efb1c02771b19a5652b155eaeab046cb8fafcf9ec8afc50867af6eefc7af650a52af450564aeff87bcaefcc231ae871c42ae2122a7adf4fb33ad121fc9ac8f6181abd9196dabcc20adab423d3aab2cfb15ab213287aad5d9ccaa879e59aa41f346a9ac300ca981bb9aa957199ca8fbed6ca8f6f390a7659d22a7603191a726163ca7045f21a5e60416a5c3855ca4eede2da4400496a3da7d74a3b2cc9ca391abd3a3164ecca21145c4a1650ee9a15ff497a1373b57a060d535a03c5a74a0130abf9f4cab929f39a85e9dc52b9c9c7e88889c21031e9b47b3529aadd0439a9a336a9a098cff99b486699972ca5f995ed58c995abfc99950a9019936ed77
  | 6, 7 => 0xcab1785bca2c94b9c96f807ec9439cb4c8af7fc2c80ef411c7ab16a9c7831c36c76859f5c6d95c72c69243edc67a91ecc63c0ad2c58aa381c57362dbc56f5e24c5435591c531e83ec506208bc405e489c3e6bdc1c3c333fdc3bb56cbc29d82e8c2394064c14d4ac5c11ed75ac0b45a14c067cfb8c001035dbf6f4005bf5f408abf446e33bf191d62beff0a7abeae03e3be7b06cfbe67bfb3be095a62bdf8c20abdd80484bc870b24bc4e5c02bbed1a58bbdce0babbdc210dba96ea2cba318377ba1a5619ba059fb0b9685283b96108cfb8e1d069b7bdabbab7b65df7b76c9b45b4d727c2b484353cb47dde7bb4394f22b37d4853b3694a77b2e1de90b2222922
  | 6, 8 => 0xe08cac22df6fc107df4548b4debaa899de205856de069cccdd982ed8dc242db4db6ec025db4db37adaef20b9dadb39dbda94d0ddda4036b9da2189a6d9c334acd9be91f8d95a715fd8c91769d882c294d84de1f8d84b7e77d82ccf77d7d9f294d7d72d09d7cb8dcdd7c26d99d7ba627cd7b8639fd766b478d75b2d07d6c198d9d5a7a0d9d51e68b2d4a957ebd3c9782ad39bd525d35ed1e2d3302d16d300aedbd2869ae4d239c459d2165b0ed21460b5d1e29590d14b4f10d12d4ba0d0d970c8cfacee5ccfa55161cf0c190ecf08d429cec06eeece317428ce03662fcdd2ce20cd48434ecd4376accd345e5fcce07ac8cc83a36bcbdd043fcbb9cd70cba05996
  | 6, 9 => 0xfa830bc2f97cee42f97cdad2f963ead7f9473d09f7fff600f7b8ef7bf74b0d6af7449598f743d9c7f64d6a66f61eaa2ef5d81b13f5d78a13f490ecd5f42c556df3e51129f3988693f31492c2f2c02f32f0cad6b6f0a39f4af04d9281efe724c0eec841b7ee7bdf61ee6ce65cee650e59edf4ce83ecf5bfb8eae77055ea844cc2ea5cf426e9420ce5e9247c0fe8dffbfae888d66fe86216e0e839ab62e7ac0757e7a830aae76ca54ce704dad0e6f91584e6e38c63e68febd0e68d810ce60598abe5643b87e56175fce54397e4e4ef677ee3e6575be39e4fbde398693ae34286cce34217c4e315fd22e2f4c0f1e1e4c818e199c325e16539a7e0cf34b3e0a272b6
  | 6, 10 => 0xff9c03b1ff20fa41fed54f05fed3f6a6fd58ce12fd431a38fc8ff7dbfbd40522fb429702fa9a7e07
  | 7, 0 => 0x8c240fe08b20ca8089a90f10891d3ec0858b50d0846faa1080ed28007fc3f3507c502a807b3f6a507783f8507778738076ca8b507689f95074ec019072f7f9a070c7cda0706b2c407019c0706f3af7a06e6a5af06d3b6a906cb4f90069ee0590693111506702c4b061b55f705fb3df205adbcb605809f57053fd1390534e27e052a474c04d04f7504c274a2045ad592042cac6f03b6601303ab2eb5039d8bc8039ca40c037b8987037872b20357ab1f031ccbe502ff5ee202f6ee5302dd727602d6b59702c7129702c3a51a02af43b60285c8da028072e90209e45301db182601d9bbc601c1d4af01c0a2e7014b17eb00e3454100d8376400bd3370008cadbf
  | 7, 1 => 0xe470e660e41ea2f0e39746e0e22d6b90e150fb00d65691d0d54f9060d4eb07c0d4d055b0d44392c0d3044cc0d2a74c50d16c5540cff68d80cd582ae0c7697f70c52c6710c2a4b380c18ba750c0222b40be626c50bc281650bb3ce1c0b9faaee0b802fe30b6f40850b69124a0b3b2a3a0b37ca880b36d09d0b1cf3e20ad2e2880a91bd830a8910280a6e173a0a61ec200a5a52d60a5779500a43a2c80a439f390a40403c0a35e04f0a16b86a0a15f3e709e8b8d709a901a90998f671098f4acd098bc15f098867910986335a0983d0930980b3f909717e6809687eea09380fd4092ba000090bc326090ada020908571508ff05a508f56b6408f2a5d908d7ea3a
  | 7, 2 => 0x169dd27e16966c95166030cc165ad6cc1656649f165248d9163d2d17161db57d160187df15ff762c15e7beba15e1007b15cdc5e315c963171581e159150d896314e9bf2214c20e4a14a27132146ac20b1451c20913f1825713ecef1313df42de13db80c413cca60e13a9910b13870ab2137d159a1335302c1330ee4613208772130dea1f12a98643129c4b0a12373fbc1234443f12267b1d1217d218120d0f3e11ed677b11ec4a0911ca90d311b5688e11af082f11a581a2119b4df51184775f1171bb401129b4bb10ffd79210c2f50510ac30dd10820ec2107bd7e2106c9c2c1060928510516370103489f21021b6300fec53740fc78a690fa5401f0e9bbe83
  | 7, 3 => 0x1d0595161cf51ab41cd9d5571cd19f961cbc460c1caf01861cadccc41c9b82401c8e841f1c71e4881c234b381c1b4f211c0c404f1bf5e1041be51b771be0f1111bd7173a1bd202661bbca6341b8f52141b77b3c31aefe2661ae869901ae187861ad7126d1abab8251a8ed1bd1a8af6b41a74c3591a44a1e419f6988819edad7f19dea58d19b0ee6719a3b797199e9be8198ad642197d745f19352012191fe15719011df918c96e771874ded018660f52183977af182d10ee1827dd85182592c01815c0da17f3691517d1af2917d0b1b817c0edac17bf34b4179f56e0176dceee175808f0173e0bcc17319cfa1720c06617115e6916f4d72516d9da4616ac241d
  | 7, 4 => 0x252bac0a250a137524b2ba8124a7ac5a24a7126b249ed59224723869245d917e24115f1d23dea53123dab2aa23daaaca23d66c0123ca3ab323ac2890238fa2e92356b2fa233bb589231e03d8231151c22309c28b22ee679722e8322522e00f7c22d8c5ef22c8616a22bcc22e22b3a1fa227eed50227764612271615e22290fc9221de1df2203a0be21b2cd3a21af3d442192358f2174f911211c5a1e20d44a1520bf63c920b904b820ae554020a9d5a3208cfc252086e9f02085600720404435203127332014f6c6200b1fe4200418631fb1783f1f97bb241f5c86281ed15e401ec9a6f71e99ebb21e77c4801df8bd821d6063d91d5493601d48f2521d104330
  | 7, 5 => 0x2ba14e5f2b895bc02b6be6042b6264c42b4fb9e82b4a4e572b2e3cc42aafe87f2a9d14172a994cca2a6230c02a30658a2a2b1e112a17e7e329fa5bff29e3487529ada222296dc90b293ffe74293cc1c129118cb729018c1128e7344628d8faf328c747de28a985ec2891e9e2285ea28a284616bb2823bbeb2822d25f28025eef27c49a3a27b71d74279ef905279ce962279a9358278b7ca527893e31277b6c3e2763609f275e42542757fe68274785bf274327e327006b9226bde4b626a0a84a267a268c267858ab265d76572650a4c8263ee7db2616ccf42608a2b82604191425fb628a25d0e70c25c807b925b728c2259602d1258e4f99254d36b02546f25f
  | 7, 6 => 0x32385ea93233e70f320b3f6d31d5f72f31d1db693181203130fdb59830f8a76830e893b330d324b630c1874830be6335309f5c53305801233056d5993052aa5d3051f2103045cedd3037f1332ffdb8462ff423bb2fe11d9c2fda68312fce003c2fae21812fa440a72f9746aa2f8cd8d72f890e292f81e7802f4f3ae72f40f00d2f3605002f2ce4cc2f0f61bb2efc0c8a2ee22eff2ea2529b2e30869a2e2c100c2df7d7e62dcef4e22dcabd7e2dc2dfc42dadb0962d993d4d2d964cd22d920e5c2d8fa4172d6bd8602d62ead42d458a992d0bae422d0125432cd3970b2cc7021e2cc6e9a02cc663a72cb24ee02c8aa4522c5b01772c566e082c0bc31d2bd5c861
  | 7, 7 => 0x3a12801f39c3ebeb39c157c7399d3ed8398866643976a0a9395d73d2395642ba39529d45393eacb7390fc926390150a338e602e438cfb0da38be1d313844886a38236be837e6f419376dc589373c43c536c2c61036b8760236b585e236a54b32367e9fd2366f70bd3652973f364a8554362315593621d650360e644d35dbc0e435d9d3b035d2ac59358f61dc3582d567354007b0352c5bc1352a871635223f6635001e8d34fd8f9434ee810e347febe2347ab70e3424fe3e3422af8e34169700341521d83407c4b833af252d33a2557d335b067133534b41334882123315346132efd1de32dee43232d8423c32b82aad32988ce5328181fc327dfa0532607e9c
  | 7, 8 => 0x421a610e41e127b141c2214a41af5a8141a3b493416478b34128b858410fde8f40fa01ea4084be1e4081f8d6407127ea406ff8b6406732c94062af31404faac640438986403878c840383abf3fd7371e3fcc8e133fa462ac3f66c3a93f61959f3f5a453a3f4384b93f1d89ce3ed6458a3ec2225c3e9e3d9f3e8406a53e59480b3e5784fc3e43a00d3e06d4c33e02b9c43df1af803dbcd7213dab0aa53da1925e3d6d90453d459d153d0b30453ccbed2f3cabcc2d3c958eb53c58ab683c338dad3c2e3a943c26095c3c1464d73bdd40a63bcfc0b43bb1c68d3b8dcaae3b8ab2743b762e993b56b80b3af7f12a3ae77a163aa6996f3a6dfa2b3a3fb75d3a292a32
  | 7, 9 => 0x4974c047496638ed49640b98495d7fa149597aea494dc8ea494a500e493c1125492d7257491614e1491384b748f03d5148eba98648e27d6448e1b98148d1af4748a6f855485aadf0484b38dc48471d16483e998a483386db481ce81547f4ffc147d0da8747c2e0ae4762affa4714e58446dca76946d50fe246ccef2a46343317462622b546235d2a45f9c48845d8cf7445cf858c4574402345639814455f45b645553f8844b8afa144acb68144a83e89449e76da44904b14446036eb445677d744376a1544046dfa43c3903843c02be143595ccb4345535f43442cca434123f742e9274042aa23dc429820a9428bfec14286ca78427f1bbf427d6d0042652395
  | 7, 10 => 0x5132601451234980511e7b25510595cf50ba1ff550a91a6a5091884c508cb81250833f63507963dd50770ace506dc03150146892500371b34ff417044fdc9dd44fd24aa64f7a0c0e4f794c924f3dc68f4f2eb7bd4f2366ae4f0792e54edfaee24e6f646e4e6507c84e04f6154deb8f024dd8066a4db334394dac8f334d599d444d5727714d2bcbe84cb0d6d94cafc42b4ca055284c999c884c83a5fa4c5cf5284c4da15a4c44d5cc4c33e35d4c311dd24be2eb4c4bdc2bbb4bd606374bbd02394b96cca04b4f885c4b41df5b4b3ab72e4b0369744ac5b9a74abd17144ab5ff314ab3b23d4a6df7934a1511f04a122ea249ea995849dd75b74982a83a497b7dc2
  | 7, 11 => 0x5998ce0d5991bd9f5973576b5971588e59292b5758ad262f5855e6615843081a582e95fb57b394f057903a0257896fd05785f1eb577cac46572ffa5057105f8756cf2e8f56cc83c656be6d8f56b5173b56b3e7e0569d4a9c568b7174567d76b85670b7aa56522feb560077d455eca32755e5f96d55db901b55cf86e755cf124055b2637e556ff94e5566d9d955662b08554b87375506e36754b9a3ca549c90a65497707f549072755476faa353fe502253db85ac53d69f4a53b74a9a533d8a495302960f52f635d452bede4352b0354c529265b75283bea752747b555236a19e523518725205269551f3d5ae51bceae651b27c0b5165e34b5149e0dc51390d62
  | 7, 12 => 0x5fe8db155fbf91bb5f80e1005f57bf115f37d0405f1adc205f0410315efa27ce5ef5e3255ec6fa7f5e7eeda35e2696f05e21f32a5e0501665dfeae4f5de5ef405ddd22a35dc8ebe65da43b845d8b50955d448e255d414e7f5d2a089a5cd8755f5cd40f005cc574705ca815a85c6f06355c5f392f5c37febe5c2e1e3b5c16ec3d5c09abb45bf9ce315bf3cfaa5be9bf4c5bd210fe5bc1c96e5bb5aa935bac8a5f5b6d81d35b5bdba75b50d13e5b4549cd5b2f385c5b21f82e5b0f29b15b0e71645af582115aabb59f5aa9b1995a9d9cf05a8a387b5a85d80d5a6aa0d55a659f515a3f1ea55a3bb7835a38e5075a25d2055a04736659df87b459d3124059b96e77
  | 7, 13 => 0x68c1164a6884795d6810f87c67ed2e8267d0742167ba188f67b0b06267886c83678286006770f194676ab94367690736675f9fad675bbe4b67520e09672ca3926714e3fa66fc8cd3669ef612669225b26688032766545b9666028f3c65f834e665c90ccd65a3f96a658549d7654f566d653b971b6534f21a64f452d764e7d4c564e4a61b64cfb05664c9de656412c20e6401096263e67dd563d7187c63d279b563a10d956372dea86359ddcd6333ab206303950a62feb19d62f358f9629bc29f629bae85628ff35b62588ad16214d49561f1b53461c4ca0961824b9e61077a75610723526105ed1760b0a06660927ba860876a4b607aee0f60601bda603392ad
  | 7, 14 => 0x703d20ac70303bef7014f6926fc74e8e6edb41df6ed9ebf36ed18d1b6ec677196eb8d1a76e93a4626e5bde596e295eb96e144d456e1219f96e0351376def1a866d6e40fc6d2c29ab6d0275426cfe579d6cf2dada6cf2899a6cec92016cb351e06caaddd26c9e0db56c895a616c4c33a66c3955c36c30ddd46bcc5de36b9d1a836b91a0936b7f01cc6b7def1f6b56c2126b47c2456b34f9f16b1de3326b0f69a26af5956d6af397156add70fe6ac05b686a9942516a5d6d8d6a31dc946a19099f69ebfba369da8a6469d3a7d069d0a35669cebe9e6989a0f66971b3f8695656b3694e584d694b92c26947c9956937a9b769352f2a692a159e68c8a28a68c83129
  | 7, 15 => 0x776d562d7759e1837759196a7756b3d077353d237700022576feaf8876f2570576ed9d2676ba1dcf76b79a6b76aa4bf876a18abe761b003275f169c575b65fd375ae762f759e0618759330d2758df98c758401bd7567283f75517b82753cd87c7520957674ffc07c7473effc746f70fc744b2fc6743ee0ce74371f61743459d67429f33473fcdb2e73e2558d73803e2a736600f473631c9173528da17318b35072d6cc9f72d5e80772cc7d5d72bce2ca7265fc27725d1312725703227251f0aa724f2b1f722e46e571deeb4971b92228710157bd70ff6b9a70e66c6970dfdc7e70d4c4cb70d40c7e70ce1c1070b14818709007b3708c04e07063380a703f9d3c
  | 7, 16 => 0x7e09bf007e0913087dd0fff87d96e0037d89fc987d71db577d6c15fc7d58310d7d4e079d7d475ee27d2177ed7d17a9237d1437bf7cffcfc07cfd474b7cf4007c7c35fc257bf5e21c7bf58cb67bc7bc8f7ba30c417b92d5907b87862a7b7562417b72c8097b6994847b5f54757b4e4f277b4e07a07b3f20127b35e3317b2246947b205a2c7ab762d07a7d51517a3be3f47a1ed5ca79f7c63e79f6d08479a807f879945916797e3b767966c62c79604e49795538f87920274f78d1f4b478ce81dc788e60a078860f82786ac26e78431196783c078d782cf907781831677816723377f6ef0277f13b0877e1fdbd77dab3ce77cf2def7799965377967ecd77919002
  | 7, 17 => 0x852ccbc28508891384e4168c84b54a5f84a6760584a63bd984a2a9738496e31e8494ef12848f9194847892e484554d61842f58ea842ce847841fb4a5841b5931840eb8c683fc51d983e9904a83b5fb2483b3d10983af9fe383af9dc38395fa1283862077836042e583438fad83420aeb833e1322832734518320314983134f62830b170782af60f18266625e82649a2082483f678227d3658211b8428191f8fd816145a28159c9f08142ead8812d36fe80b868b780b5fa6480b0623380980f6f807d561d80761e00804e43567fe956f87f98ff3b7f7740317f61f45d7f34ac6f7f16c98d7edf79a77ebd748f7eb5b3787e4bab647e36fe467e25f20f7e1cc0b3
  | 7, 18 => 0x8bbd28898b7186288b4debf78b313f378aba1c4b8a9f34e18a543bd989e1cbbf89e0e4fd89da4aa789791292896d434e8956a05b89517772890f3eb2890e817388c3331f88bb8eed889e76a48891c5558889514788856b3a887a3a62886a1e118850a225881d97e088100a5d880cee8687f8a54687f7e5ee87ef607b87e6404787d7b3ca87cec30d87cbc63687bd0df2876543ae875bae16873f709d86f2881d86e56b8786cc72ee86c9ad6386ab9ee986a577988698f625868e9052868a9f7a8687d5498686679c868151188676cf718645f25585d9911b85c77d6f85c5752985bd93b885af16cb85ad787d85966c7e857a9b80854bebae8539a40785325e86
  | 7, 19 => 0x9113a2ba9110daea910866ae90fb7e4b90faa97290f0952e90eb6354907799549066cae39041c92b901edd42901dd4e8901abae7900765918ff2843b8ff1716e8f9568fc8f9538d68f7a7b728f212ce38f0c51aa8ef2db3c8eba48ad8e8f31768e8e00558e7adc4b8e51afca8e446f9c8e3540ef8e1d882c8e1ce3428e1bccad8e112fb38e0bc07a8de891008de4625f8dcebdaf8dc0145e8da7c21f8da4a5348da15e9c8d86b0a18d5e7dd98d5a122c8d5841f38d4c72af8d44168d8d32f1478d31ab898d1a424e8d03730c8d01ff228ce575f98cbb457b8cb338408ca089dc8c7a60c28c6299ca8c5bedf68c53b7df8c384a368c3351a28c1c911a8bf5056b
  | 7, 20 => 0x98c009e398b731ef9886f9ef9885e98e9876011e9845fb4397d5e87897b68f5e97a7e280979656a29751a6df97332a149727031896ec295d96dee70596dbb83896c9855e96c3850396a41741967d9921967ac339966adc71965daa89960ed42695dcf3a8958548aa957ed42b9560f37b95567c7d95100f3094e3145094cd206b946cd41594237a759408121693e694f293b582c793b4f31693abcbd1939604c3937bc7e49334d6a193328efd9331cd6c931c2250931b15cd92cbdb9a927e86e4927c3e88926d2fb69248a43492460ade921add9c91d10b0191c827d091bbdcff91bb27d091890c559181ceca9151945191437d9b912ca47d911ba78c9117501e
  | 7, 21 => 0x9f2e7a269f2837459ef5815a9ee672889ecbd49d9ebf4db09ebda5b29ebae6bd9eb96a409e8aa9979e88e1079e83c1c69e7e74ea9e7870f09e5a14da9e4b06549e1e2fe69e18a1319dede79d9dea2d989dc450069dbfc3e49da4174a9d94ea5e9d1992669d12b76f9d1299bd9d0baa739cf785229ce80e7d9cd746069cc7ef319cbc98229c8253ef9c542b6c9b8fb2109b67fdd89b4066ff9b0e5f319a9a9c9d9a98a4469a8db0ae9a8d30b19a824c549a82171b9a71029c9a5ced4f9a552cae9a1ae87b9a0adbb499ffa31e99f0740999d39a8b99a96ef699a7df6a999e74a4999799a0998ff080997b641d995ed58c993a6305991a769d98f6b6c898d14287
  | 7, 22 => 0xa5d729caa5c9b331a5b70c88a586cc79a51066fda5034202a4de9bc7a4cde5cda49e2640a4690bd4a45efae6a458f83ba450281ba44f2b4aa443ff5ca40dcb03a408e3d7a3f43a8ba3d65963a3d3bf86a3bfc2f4a39e8759a39daa41a38b0130a385af78a357bc29a31ddd0da3120dc9a2febe36a2d71065a2d4b0bba2d1f228a2d128c4a2d0fb92a29e7d11a264db11a257c8cfa23c6f93a23591f7a1dd55d5a1d88848a1d49452a1c4a359a1bba7cca17419bfa13e87c8a13bc272a12ecd69a0d8e4b1a0c97d86a0c1ccf0a0ac5e52a0aa0458a0a998c7a0a21810a02ec599a020cf0b9ffa87579fabd1cf9f9ed0dc9f9db1289f7e5b969f73db939f66ffb8
  | 7, 23 => 0xad5428b2ad46c322ad414d38ad3007c6acf5c393acbd1471ac9d4b7eac65e7a8ac5bd2c7ac52b293ac523555ac262f19ac16f3faac013418aba17a17ab8d39dcab51ddd3ab4f7075ab405b92aafa63baaaa6637baaa477dfaa98bc22aa5056b2aa1d5a1caa0b4670a9cdad30a9c70475a9c4022ca9c19100a9bafbb2a9ac300ca9774d6ea95088d8a9430d46a93de178a92d13a9a92cf8e1a8e27163a8cb05e8a89574a1a88a8f0ba84c7657a832cad0a83173c4a82e5aaba80d0559a80442f3a7dcc229a7b9e47fa7a3524ca71a47eba6dfbf41a6daaecca6d67604a6b9f95aa6a2b598a6971700a638dc61a616e4bfa610798ba6076445a5ecd2b1a5e60416
  | 7, 24 => 0xb4bc8804b4ac0da2b44b4698b4098ec8b40281c5b3ce7facb398956eb34a013ab33107d2b2df2d80b2de4f3db2cebd69b28eac9cb2846bcbb2754e97b25bfc39b25936aeb1e492b9b1e2dbb3b1bc2115b1935d20b17be717b16681aab165cbe1b163bc1fb134eff2b12d927fb125e16cb0cff7b7b0cee992b09778cab096b845b07fffe4b05ddf64b044a1abb03607c1aff6235baff01394afec66a5afe89d7eafdf39f1afddf874afc50867afbc9eafafa095e0af88a217af607fceaf5c0aa0af4ca8e9af44ccefaf2f0684af01cab1aefa95c5aedc33f9aec80526aeb1f0d4ae46bcf3ae42d19aae429fcbae1cc239adc0bf04ada54cd5ad97e07ead7a464a
  | 7, 25 => 0xbace1b3bbabe8c3abaa00935ba7e2584ba3c47a7ba2c554eba2a447dba1a5619b9f1baf6b9d39014b9b1511cb9a4f6d3b99cdd83b966b376b9509c4ab94cd0e8b9375b9fb9012b50b8f1c043b8edc05ab8e23f5db8a4789eb89c9b0fb89a4bd5b88b3d03b864182bb8160f6db80c81d9b7c8b347b7ae08a2b7a1f54db78e6097b789a7bfb777c4cfb754e947b739b4d9b72c1aa2b71eda74b71603e4b7103733b6a478edb690892eb678c9cab660bfc9b6608a90b659775cb63c00ebb6225a98b5f8b825b5f57ea1b5f12616b5ece8e1b5d55140b5c738d6b5ae0107b5a4d64fb5a47420b5a3bbd3b574d8fab55bb435b5582c3eb532e75fb51290e2b4f05d68
  | 7, 26 => 0xc1a826a6c19e8ce4c19d0f9bc18604b2c16f202fc1609695c1275bc5c11e067bc11c134cc0c99b53c0b3ed53c0ad224fc08604fec07bc497c06a3f94c05b6139c047c27ec041c7febf9f4a40bf96f89dbf7ad17dbf74741ebf6e1062bf5f408abf55ebf3bf3f0888bf1fe768bedf9ff7becc7e94bea80c7dbe65871dbe14056cbdd8f3b1bdbbc94abdb05b7abda6d551bd8f7662bd816734bd482c64bcf25bdabcb82618bc8f75a7bc8f5deebc870b24bc62989dbc42ac35bc2492bebc1030f8bbe8989fbbe2090bbbc864ccbbc40b66bba7e2a8bb9e36b6bb8d5eefbb45732dbb3876d9bb3418a8bb33d263bb0da5e8bb0ba955bb0a98bebb0557aabadec4f6
  | 7, 27 => 0xc8c84686c8bc9a67c8af9a56c8adbffac8863ca7c8755623c871f6cbc861f688c7f61b65c7b9d58ac7adb006c793c55ac731dc37c6b66a53c68757acc671ebdfc661a852c660c04bc647bb61c639282cc61e73d1c5fce653c5f95e5cc5d9fc4ec5bbbe75c5ba0898c58aa381c579d2b2c56630fac564a384c555c0e3c54d753fc5469705c5464492c537b917c5321e52c4b81831c4b5d64ec4a1cf13c490a242c46ae739c463f80ac45af3f8c42598aac4198dc8c40fe739c4083ae5c403ad38c3e25d53c3d239f0c3b495f9c3376a2fc3246cf4c31dbbbfc31497b5c313fc70c2f96f19c2f55353c285137dc24e5a2fc21db6f2c1ef4465c1e75878c1d7e97b
  | 7, 28 => 0xd0100f4bcff9bd74cfcce651cfc159bbcf9b1b1bcf007eb0cefcf6b9cee80324ceb75b5dce973472ce860bb7ce7c4248ce6fb730ce6a2ac0ce229952ce143b7dcdf4cdc0cdd8c93ecdd53e1bcdb5eb8acd9a948acd97494dcd8e717ccd886acdcd679067cd443f56cd3d5fe9cd2dcdf1cd12eb77cced2969cce34eafccd5d24dccba9fc1ccb48282ccb0237dccae6b2cccab5ddbcc9c318dcc88d239cc493475cc478247cc2b7762cc057ca9cbcd89eecbbbebbacb82671bcb7526edcb6e2144cb66181bcb5fe99bcb3ef343cb214f4fcb10e67ecb03894ccae03e26caa7c217ca9d12e7ca9be243ca148ff1c9ebfcccc9dbe0cfc9b8d592c945605bc934f044
  | 7, 29 => 0xd64c5e49d633f60ad63069a2d62da417d61bb810d61abb1cd6076318d600ba5dd5fe0f03d5f6f301d5f63ab4d5d8c46bd5d2f3f6d5d02e6bd5aab7c9d59ba571d582a74bd5723b89d5669d3bd4fca1f7d4e71ac7d4a41cafd4a27a0dd46da0e1d455c817d4550fcad43ff3dcd43ee6d4d4149cced40d082cd3beedddd3b13f3bd39c51fed35ed1e2d2c617f7d29e6d04d27663d3d275bea4d240b5b8d202a09cd1fb5ae4d1e01d20d1d9204fd19027c3d182e795d17678aed16d7dc2d1590e6ad140a754d120e6c4d0f9b3c2d0e8f49cd0e77031d0e5aa67d0d19668d0cfb8d0d0ced0ddd0c6a752d0a00e0cd07dbd24d0563805d0328d07d02fd559d02833ba
  | 7, 30 => 0xdc9c6169dc8ee90edc730046dc3e8f5edc3351e5dc2f9540dc203b73dc198727dbef145fdbc2816ddbbbd8b2db8828b0db5ed6a3db57c61adb4036e2db3e4505db2d59dedb234179daf816e5dae8fa02dad63e3adaa84752da706628da6dc7f8da208f12da05f54ed9ec8cf9d9caaaf8d9c529f5d9a8f6bdd972d370d969bdaed9384a3cd92f797bd8c49050d8c02ba6d8b3a6c1d8a943e7d896998dd84cc917d823e535d8211faad8034276d7f2c462d75b2d07d74fbb92d74b9fccd739dc77d7377236d72631afd71d3c72d716ea4ed71006a7d6f36b0fd6f0f57fd6ecf6dfd6e6c563d6cee20ad6c198d9d6bf8ec1d69e9c4fd69cffafd68ad725d67fb7ad
  | 7, 31 => 0xe3f0f065e3d9d697e3d48edae37f76d6e36cade1e358905ce3540c96e329c42fe31ab5a9e3006fe2e2f11c14e2ea49c8e2c5c393e289872de2646d41e2326e0de2279065e2269ec9e1e899f6e1db59c8e1d7d1d1e1b1ba0ee1923675e1693461e13de105e12bb335e123dac1e10476d7e0f8803fe0cf0ae9e098ac6fe062fcdbe0466f40e02ea024e0277a65e01c9ac7e0183b01dfdf8bdfdfc005fcdfb0ad65dfa6d682df7e4a35df386690df358e02defa8b5edeea97d0deafbc18de92ec96de50faa1de4f43d2de096a95dda7b50cdd9b6548dd8dea65dd8c6fafdd85be9cdd6ea5dadd5f9754dd596074dd455094dd1950dedcd3cf97dcc2863adc9f5b07
  | 7, 32 => 0xeb477ce2eb2e0965eb1ba777eaf3ab7deae1ca45ead7139aeab89a10eab87239eab25453ea86bbddea72a264ea5ac554ea267ae4ea010cc7e9d6bf0ce9d2a346e9c7d1f7e96eb876e9615dc4e8e23e30e8bdf12de8b96856e8975068e8600d58e8555ecde83bfeede82dfdbce7f9ecdfe7ed8c62e7e1bd1ee7da129de7d186bee74bdd42e73c13c8e735b29ae712377fe6e89f22e6cb2dc4e6be85d3e6b42733e668c321e604c103e603d098e5fdd998e5eb0704e5d3c32de592816be560b635e53031e4e51bf545e51bd518e512fc49e4d4099de4cb9d88e4c54533e4ae3a4ae49b19a4e485ba91e4802607e45009ede44e0aebe44858dae441dd62e3fe676c
  | 7, 33 => 0xf264f621f256d183f25253aef23ccafbf21c923ff1ee5b8bf1e5d68df1814993f180fe26f1584bc4f14fc0fbf1378f9cf0e783b6f0cb14e4f0c94cbff0b3f493f0af8180f0980234f07fc531f0343b8cf03180b6f014d348efee25bfef9e0145ef9d6152ef222639eef46f13eecbb1d5eec41471eeaa9cb3eea400fdee9f484bee9d5c85ee7bdf61ee61ccc7ee5c41c7ee587d50ee545ea6ee42a838ee0f2c2aedc8dd90edc280a3edb5ee6dedb4ffc6edb1d2a7edaa811fed853575ed784389ed3781dfed143264ed027a25ecfb6a2aecc76e41ecc76811ecb0f16cec8630b2ec4e636dec48cf8fec1a5c24ebcdba36eba62559eb8a2c20eb7388ebeb50b2f4
  | 7, 34 => 0xf83b914df80b89c9f7c7322ff7c53387f7c26dfcf7aedcd5f7ae3510f7a652a3f7a0f4e2f79fce03f78095e2f778a92bf766e720f75b0d17f7481018f72cb833f71cb87af70d42a1f702fcf0f6e335e7f6d70d67f6be1b59f6b5523af64e45d9f64807a8f617cac1f5fc8564f5ef30d3f5edb246f5ed564ff5d07cd1f5c2e3c4f5aa601df5a78aebf55246cef53c2b1cf53ae9b1f510cbeff4d944e9f4d1d519f4a87c20f494a606f48dc47df47c8197f42637cef4162c1df40ddffff3e928d1f3e51129f3c09ea2f3a0b23af3977d39f38b7a51f38ac399f3667e36f342bbfbf329fe9df30e905af2fc3cbbf2cf0fadf2a5904bf29d48ebf293406af2840f3f
  | 7, 35 => 0xfedb5971fed01455feb05e48fe3e28e3fe2600bafe204b9ffdd56a8efdd312f1fd9c6aa0fd902d83fd5aec58fd576461fd0886c5fca9a531fc792c06fc72c2dbfc6db308fc6a6169fc5978d2fc09642efbdf11d5fbc1fe0ffb9fd784fb7822e1fb4c1dc1fb44f4a7fb3a3c78fb303ff5fb1d43cffb16da05faf3cfb5facdb0a8fac8a1c7fab63cc8faa3dbfefaa06856fa838ea4fa77f12afa73d564fa72eb9afa6d2ca9fa63eaaefa16eee0fa0eb0fffa009b7ef9edf692f9deadd5f9dd9ba3f9a47232f98c8aadf97bbcf7f979d8bdf972b67df9573119f926833ff906bdb1f8e82114f8e4b3acf8b68fc1f8b350f3f8adcb76f87f3635f8652d4af85763bf
  | 7, 36 => 0xffe094c3ffd52eb8ff6babe3ff54216aff26c921ff0e5f39ff0ad47aff080eeffeff169ffefc7330
  | 8, 0 => 0xc51f0e90c3965cf0c0d30c80bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609de22d109b19a3509362f25090539cd08f56b6408f35af208f2a5d908acfdab089092cb0833f08107c4f17b07a4118e078c230207783f8507778738074f616d072f7f9a0706b2c406d3b6a906a7e25c069910f8068a02260636a78e0611f02b0542e9eb04d9263804c06354039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d03025d084f02364b0c02211b0c0207384501dbcf08017be39a0151f42a0149a9e5012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x18f6971718d249fc188bc8eb183573b717d0b1b817beeb92179e92531795e89716bebe4f168f19c115ecdf7b15dc6f6415d1728715c9f8f41526407d14e4c638143b447a13f1825713e03d4013d5d67113bb23dd13b9b29913a62290139e092c1398ef50137f559c13741cbf13172ba712dcf80212afea6012859ef0127e0843120d0f3e1207000812034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7107bd7e21046f544100673930fd78a7a0fc3b1df0f3fa5900f3808bd0f0eb80d0f011b9a0ebf39420ebc67fb0e5a47ce0dcb36fc0dadfa5a0d3268a60ce9471e0c995b070c96cc030c7be21b0c773f860c5d09e5
  | 8, 2 => 0x27fb74ab27b71d74279ef9052788a41f2770017726bb1858264ef7d7263c19f42629e4ba2617efd52603f20d25c7729b254a64ef25050bbd24bbdf59248ae7172472386924582c842406283b23d66c0123c8f7f12356b2fa23511c7e2337f35b22628db6224ab55922081eaf211ed878210bef7d20e76f1520d53b2f20d44a1520c162cc209f67772073dbac1f6c42e51f598dcd1f521a9e1f233dd11f1de2f31e6c691a1dc4a91f1da0ad9c1d6cc1251d48f2521d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1afe2ed51ac0a6871a8e34071a8a871e1a69146e19d9378519cec22119adf713194af0fa191da05119056fde
  | 8, 3 => 0x34fd8f9434f2412834ee810e343d60ba3415ef49340a2dc333fa8a6f33c6600133af252d3380ffa7335439d732f7a62632ebe777326090e2321af59831e4c1ee31caa44b31a90883316461b0315793513152d1b930f8a76830ef0df930be63352f407caf2f2a78582efa42272ee480802ecb0af82e8161812e5ad0f42e4d59812e1d54c32de250752dc2dfc42d964cd22d8fa4172d85324f2d616a342d0125432c54b4db2c1b908a2c07c3d52be60a062b7606152b6edaf12b61d0852b1fd4852adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb292cd5a028e43b1e28d33cda28c93b4a28c7ba93285ea28a
  | 8, 4 => 0x40bb7374407127ea404faac6404f1c0b404bf1993f6bf1183f3c68383f2f8ff33f22939f3f2081f13ed6458a3ebff62d3eaffdf93ea9d6383e8e344a3e70b6583e26646d3dd5d1c13d79f0be3d6e44253d4653de3d421e443cecc7523ceb48163cc69ad73caadeff3c82caf53c5a87423c4fa8a53c1a0eb13bef7fd43b6409d33b256fed3ae77a163acd677c3ac240543ab903833a4adc8f3a292a3239c157c739b588833958a0f3394fb8b4392c4c5d38e1339038b598033828b640379bce513799a41a37933a55378e462f37839df33758d8c136c21e2336b8da2f36703f89366502913621d650360b263135d682b235a63ddb352c5bc1351f28e73517af45
  | 8, 5 => 0x4ee79c974eca5aec4ea4dd984ddd2f934db846f84d8b8bdc4d654bd94d625a1e4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864b7de2204b68370a4b53c2cf4b4f885c4a3e124249f943504982a83a4974c047493fdda948c49ed0488161e44881287348729a87485d335648262bfc47fa03ff47aa8650479eb2bf4747e7a84732c7a14729fcca4719203d467d24f346710d20466ebc01465f8381462e36a1460f7327454ab35b451c491b44a1f912446b0d1e4464ac9d44474d2343baff444328eb0143193243431145a442b3a25d4273a13c426ce242423aaae8422334834210a9cf41ce8a6741bedf3841a5e610416b83fa41579f7d4129e34b41270551
  | 8, 6 => 0x5b03cc9f5b0107145abc8ed05ab1743c5aaf22835aabb59f5aa50f235a85d80d5a659f515a3189ca5a04d7e259e10fc75998ce0d5985c23759140b1a58d9d41758afec955843cc14583fe4dd57d4acff57897d185709eed657071c3856cab36256bc14ea56b3b5c655cccda355ca6f1f55c416e955802c59555817c9554b873755432b305531749d54faa4b654e22ead5497707f547a381d544945c953af9a6d53a138d5536d36bc52f4ce4052d9dbb352c743405288adbf5259d3f6520cb61851fdb13b51e8ca4851b693ab5184b1505146eedb50a4bc8750770ace4ff417044fd860234fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54f0792e54ef8d9b4
  | 8, 7 => 0x65a9e55465a3f96a65a07173659bd6d4658d4dec6589e6d0657e3cb1655ad617653f837665386bc5650d018564f452d764bf7039649c97a1648b31c7640b0b2163edca6b63e0daa363c0dad36379968f63794d07632cf89862e4a8246256236e623d59bb61ea5a3f61c4ca0961aab76f619d587e615fcb7161437d3a611f4c9560de9ed76068b1075ffebdc45fe8db155faa0f485f9c88fb5f42f66a5f0070025ed814615ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d2578a05d220a4f5d17cb925d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c4f4d0e5c2e1e3b5c09abb45c0969285be9bf4c5b642e405b4549cd5b104e75
  | 8, 8 => 0x716e180b712eded37124643071219ea570c409cc709f29e0709007b3703826c06ffb47d66ff842d26fe72bac6f18262b6f08a1796efb5b9c6ee24f846ecbe70b6e9f6f316def1a866deb298d6ddf9bf86ddf391b6dd143dd6dc9ac696db13d6a6d9071996d7021b16d0443e06ce1db266ccba2d86caaddd26c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6c0355d96be756ea6be59fe46bdfc9916ba28d866b6945db6ad2bbe86aad1ab56aa615616a49ed7c69dfb63469a020e96990f250698745fb696c7d4d6905f1de68cac9576810f87c67faecc967c38335679d2e7c670c27f966b03c9966a00faf66963696668492776633c4bb661c891c
  | 8, 9 => 0x7b560a617b4f81ea7b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a72d5957a4a86af7a32246e7a00961c79f7875079eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e781bbe8877e7dc9d77cf2def777bd8b37761408c775fe21d7703944876f5200b76ce8273769239d8768099a47665f6b47656ba3b763fb6b17610422375df2cbd75ae762f75a33844759e061875846a72757993917546e97a75091c447506df3b74b531aa744b2fc67433b9e77432ac4a741e5852741b9d7c73fcdb2e73f5bfea73f2d57473effae773d8428573d6544573c806ee739aba4d736600f472f0848b72de8bd97265fc27724be98d7238ba20723112c2
  | 8, 10 => 0x873abcfc873a781286b12f5d86b0ee8f869920c38679d8ee866a8faf866762fa863e8dca85e9baae85618e778529b7e684a4eb09848e733984833e2e846c584a84554d6183f51b858379858d8335bccb82d244e082912c53825ef9ea8245fc6c81a96b4a81825f16817a4a4981474735811449ba80f8674380bf2f298080963d80761e00805cdfa18059a2527fd0a08c7f4e6f717f3218677f07cb617edf79a77eb1fcf27e6dab6a7e66cd0b7e439ce07e3282a17e29b6107e29734e7ddf8e827dbe67387d7af2fe7cd1c3137cacc4a47c9d6db97c5cd0ed7c5139427c35fc257c0430ef7bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b699484
  | 8, 11 => 0x92b76c1d926d21cf925f47ca924c0e4492271bc392251e7692239134920cf37f916cbbed913f15cc913ca0a89117501e90f3b9b090ca03d590bdf75290bb5efa904481bd9016997d8fd5b8278fac9e2b8f9deae28f7e85b78f532f108f07ff298ed83cbc8ebfc4d98ebcff4e8e51afca8e446f9c8e2a5d028dbb17a38d8d8c8c8d7d2b808d7050208d6ad0bf8d6196138cf9d90f8cf5db518cbb457b8ca131358ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38aebb8cd8abc432d8a80765f8a59084f8a31c07589e55ab8896abc1d891d8b73890870db88895147887fc3178836d17687d44ae6878f7c00878bfb77
  | 8, 12 => 0xa02f27bea01ea369a011c4b79fe86e8d9fdffdca9fabd1cf9f8dc5079f796eda9f7083209eb0b8559ea809f79e7fde839e57715f9e3da5289e2ebeaa9ddc40279d9b0b2d9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79cf9dcd99cc887c49c702a6a9c2db8489bab54569b2729919af4a6149ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd9980045f99563c299953801d98a02c339856c76d980b978697e95e7b973ed5bb971b78fa971b0b0c971576b396f806e596bfd52d961097e395f6170295beaa3695a5e4029575775e94964da3943c37c093ef512a93ed392e93b4f31693808039936e5d7d93676f2d92e0a5cc
  | 8, 13 => 0xac6a2aeaac0707d9ac040c56ac03c689abb93d63aba938e9aba72f48ab8d39dcab8343f3ab658904ab623f55ab5143c1ab31a285aaf8f363aae6729eaaab0016aa8f5ebaaa83b7faaa3c91deaa179779a9dcb0daa9c4022ca9a9ef92a9167427a87d0737a854886da850758ba8249728a7d6ccb2a7c9a9c0a7b6a8d1a7b45779a7a3524ca7451c10a7325707a71f529ca707e295a6ca2c42a6c36e48a69ea38aa6762c30a641cd3da6132c8fa5b90342a5979a20a54897d8a4c18116a46f7ccda408e3d7a3d3bf86a3bc95ada390573ea381d7eaa34e479da2dc573ea2856c09a2816e63a230c1eda22ad984a1f93924a1227608a11191f4a0cdf1f5a0580e3a
  | 8, 14 => 0xbb73ec4ebb57e24fbafd5248baf6b536bac7e909ba7e2584ba6412eaba5dd02cba304ae5ba0d321fb9797ea2b94a71c2b91eec95b91bb9acb917cd8fb91526ddb8a6039ab87c35b6b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db574d8fab54ee1f2b5416367b3f98d29b3a73663b398956eb36f1e86b359fd8cb3294770b2f97e81b2eae545b2c58594b2b08fa7b2846bcbb2840b19b270e6dfb1c7f7b8b1b9b89cb1935d20b1902a73b1835a13b12b8a76b0ba412eb074c118afe6373aafb0ccd5af18598aaedf1bd4aec42586ae42d19aae0204a9adeac070ade48d5aade478c5adb40031ad414d38ad3efc7bacf5c393ac857047
  | 8, 15 => 0xca6f605dca247a61c9ebfcccc9eba3e0c9c2ec3ac9819739c95ae30ec93813c2c92832a7c88e04d1c8755623c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6b13515c666052ec665ab70c647bb61c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c439c78cc401c7bcc397ce49c3951c46c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc249bed2c23db30dc2054b3fc1c961a3c1c7c6d9c1c2c016c1a17268c1162fb5c0b1d38bc05ae385c01f313fbf932072bf604b5fbf258e37bed389eebe91cc00be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbca839f7bca76cc7bc61b383bbec2fc5bbe65413
  | 8, 16 => 0xd6d774dfd64c5e49d6416443d5a17579d58cc4afd56e1b5dd56ac50dd54d50f2d4faffb6d4f91132d4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4289873d4029aa7d382f9b6d3803890d35e22d2d3261dd9d303e22ad2f20251d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd2093797d1bae1c4d170931fd134612bd0cad57cd0a58c92cff9bd74cfa4cb5dcf7e006acf2bfc21cf1e1ca8cee80324cee4c0d7ce88a557ce791111ce2f4783cdfdc547cd75390ecd3d5fe9cd221a8ccd12eb77cd087d4bccf611f9cbf8a2e1cbf52518cbf453a8cbc2a3a1cb9ed109cb56f0a8cb4cccc0cb0bf4d2caff024acacc134fcaada87dcaa8a944
  | 8, 17 => 0xe42de242e3e7eb29e3db6be9e39c45fae3006fe2e2b31bb3e2699555e1daa23be1b418c1e1693461e145aa89e08e1412e052c65fe02ff8c6e0183b01dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfdbee33dfb9ecf3df995cf2df7e4a35df752a01df632782df333469df3041e7df14aed6deea97d0ded08536dec9a6b6de745541de2301cdde19c3cdddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc73032bdc730046dc400327dbcd82d2db9cc1d4db22e5a3db1f1e4fdb1011a3dadfddefda67937eda3e4308da3bba91d9d7a6ccd980a4dad92f797bd909a4cbd8bf007fd8a058a1d886ad6cd76b586dd7575791d744e4e4d70629ebd6d9413c
  | 8, 18 => 0xf0c94cbff09d6ea6f09436cef014d348ef8f5aa1ef602a22ef56e089ef463ff4eee682d4ee9ef714ee48f08aee43f5cfedd61869edc22ff3ed560f72ed529dd5ed4cb68ced407379ed143264ec49cb77ec02065cebd29a6deb9a0147eb937f53eb6e52dfea5ac554e9c11186e9b0e5b2e98d012ee98519f3e955a311e917f60fe90c618ae8975068e857eb01e8509b6ce815afe5e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae6ede709e6dd75bfe6c9add1e6b6c017e682d354e6593239e646e807e642a797e61bc707e60659a2e5ca1755e5b9d19ce5b3348ae548998ee5439b84e5427ecae4fa4eb6e4f1973be4ee52bee4c69a9de48b24f7e45009ed
  | 8, 19 => 0xfc959272fc6c8787fc481500fc1715cdfbdf11d5fbd7cab9fbb7c077fba678c4fba4bd59fb97cd91fb8c9ad2fb7f6cb6fb6d6566fb443382faea3f8cfad91c3efab63cc8fa8ae9a3fa3b72c5fa15893bf9ebca26f9cf5244f98822def9305a69f886cad6f8213c27f81e769cf7e6f7f4f7cc7253f7aaf52ff7705476f6d70d67f6ba45b7f6b1a46cf65a6128f6318ff3f617cac1f5fca222f5e2e823f5d284e5f5a78aebf589f083f50052a3f4ea3e47f4e5aef1f4a87c20f49d0e79f43ab31cf4063ffcf3f7ad9df3481209f2d80fa1f2d2750bf2b86089f29d48ebf2721ab8f2301733f1b3c92ff1585dc2f1551f9cf11ca230f0fd7c3cf0ec9208f0ca0198
  | 8, 20 => 0xff6babe3ff4ee851ff42f187ff27f417fea82cddfe27bbcafe2600bafe1aa226fe02d276fdcbb131fdae81a5fcfd74c7
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a71f529ca31aba40a11191f49222e770904481bd8cbb457b85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f8f8f8f800000000c888c88800000000ff880000ff000000ff880000ff000000cccccccc00000000cccccccc00000000ff880000ff880000ff880000ff880000f8f8f8f800000000f8f8f8f800000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f000000000ffff0000ffff0000cccc0000cccc000088888888000000008888888800000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000cccc00000000000088888888888888888888888888888888ffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xcccccccc00000000cccc000000000000ffff0000ffff00000000000000000000ccccccccccccccccccccccccccccccccff000000ff000000ff000000ff000000cccc000000000000cccc000000000000ff00ff00ff00ff00cc00cc0000000000f8f8f8f800000000c8c8c8c800000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xcccccccccccccccccccc0000cccc0000aaaaaaaa00000000aaaaaaaa00000000ff88ff88ff00ff00ff88ff88ff00ff00ffffffff00000000ffffffff00000000f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0f8f8f8f800000000f888f88800000000aaaaaaaa00000000aaaa000000000000f0f0f0f000000000f0f0000000000000
  | 0, 4 => 0xffaa0000ffaa0000ffaa0000ffaa0000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f000000000c0c0c0c000000000cc88cc88cc88cc88cc88cc88cc88cc88cccc0000cccc0000cccc0000cccc0000f8f8f8f8f8f8f8f8c888c888c888c888ff00ff00ff00ff00cc00cc00cc00cc00ffffffff00000000cccc000000000000
  | 0, 5 => 0xffff0000ffff0000ffff00000000000007070707ffffffff07070707ffffffff33333333ffffffff33333333ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ff88ff88ff88ff88ff88ff88ff88ff88c888c888c888c888c888c888c888c888
  | 0, 6 => 0xffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffff000000000000ffff000000000000333333333333333333333333333333330f0f0f0fffffffff0f0f0f0fffffffff00000000ffffffffffffffffffffffff
  | 0, 7 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cccccccccccccccccccccccc00000000ffffccccffffccccffffccccffffcccceeeeeeee00000000eeeeeeee00000000cc33cc33cc33cc33cc33cc33cc33cc330000000000000000ffffffffffffffff55555555555555555555555555555555ffffffff00000000ffff000000000000
  | 0, 8 => 0xff00ff00ff00ff00ff000000ff0000000000ffff0000ffff0000ffff0000ffff33333333cccccccc33333333ccccccccaaaaaaaaaaaa0000aaaa0000aaaa0000eeee0000eeee0000eeee0000eeee00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff00ff00ff00ff00ff00ff00fffcfcfcfc00000000fcfcfcfc00000000
  | 0, 9 => 0xff000000ff000000ff00000000000000f0f0f0f0c000c000f0f0f0f0c000c00003030303ffffffff33333333ffffffffa8a8a8a800000000a8a8a8a800000000bbbbbbbbffffffffbbbbbbbbffffffffc8888888c8888888c8888888c8888888cccccccccccccccc000000000000000000000000ffffffff0000ffffffffffff
  | 0, 10 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ff000000ff000000cc000000cc000000ffffffff00000000cccccccc0000000000ffffff00ffffff00ffffff00ffffffccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f000000000f000f00000000000ffff0000ffff0000eeee0000eeee0000ff00ff00ff00ff00f000f000f000f000
  | 0, 11 => 0xf0f0f0f0f0000000f0f0f0f0f0000000fcfcfcfc00000000cccccccc00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff0000ff00ffff00ff0000ff00ffff00aa00ff000000ff00aa00ff000000ff00ff00ff00ff000000000000000000aaaaaaaaaaaaaaaa8888888800000000cccc8888cccc0000cccc8888cccc0000
  | 0, 12 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000fafafafa00000000fafafafa00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c8c8c8c888888888c8c8c8c888888888a8a8a8a8a8a8a8a88888888888888888c8c8c8c800000000c8c8c8c800000000
  | 0, 13 => 0xffffffff00000000fffffffff0f0f0f000000000f0f0f0f0f0f0f0f0cccc8888cccc8888cccc8888cccc8888aaaa0000aaaa0000aaaa0000aaaa0000fcfcfcfcfcfcfcfcccccccccccccccccffffffff00000000ff00ff0000000000ffffffffffffffffcccccccc00000000cccccccc000000000000000000000000
  | 0, 14 => 0xff00cc00ff00cc00ff00cc00ff00cc00aaaa8888aaaa8888aaaa8888aaaa88883333cccc3333cccc3333cccc3333ccccffffffffffffffffffff0000ffff0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ff00ff00ff00ff00f000f00000000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a588888888888888888888000088880000
  | 0, 15 => 0x44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aa55aa55aa55aa55aa55aa55aa55aa55ffffffff00000000eeeeeeee00000000c888c88800000000c888c88800000000ff00ff00ff00ff00cc000000cc00000088888888808080808888888880808080
  | 1, 0 => 0xffffffffffffffffcccc0000cccc0000ffff0000ffff00000000ffff0000ffffffffffffffffffffff00ff00ff00ff00aaaaaaaaaaaa0000aaaaaaaaaaaa000077777777777777777777777777777777c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 1 => 0xffffffff33333333fffffffff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffffffffffcc000000cc000000cc88cc88cc00cc00cc88cc88cc00cc00cccccc00cccccc00cccccc00cccccc00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888ffff0000ff000000ffff0000ff000000
  | 1, 2 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0c0c0c0c000000000aaaaaaaaaaaaaaaa8888888888888888c888c888c000c000c888c888c000c000bbbbbbbb33333333bbbbbbbb33333333a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0bbbbbbbb00000000bbbbbbbb00000000ffcc0000ff000000ffcc0000ff000000
  | 1, 3 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f333333333f3f3f3f333333333f3f3f3faaaa888800000000aaaa888800000000cccccccccccccccccccc000000000000cccccccccccccccccccccc00cccccc00ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000
  | 1, 4 => 0xaa888888aa888888aa888888aa888888aaaaaaaaaaaaaaaa8888000088880000ffccffccffccffccffccffccffccffcc55555555ffffffff55555555ffffffff88888888ffffffff88888888ffffffffffffff00ffffff00ffffff00ffffff00f8f8f8f8f8f8f8f8f888f888f888f888f8f8f8f8f8f8f8f8c8c8c8c8c8c8c8c8
  | 1, 5 => 0x33333333333333333333ffff3333ffffaaaaaaaaffffffffaaaaaaaaffffffff37773777377737773777377737773777aaaaaaaa55555555aaaaaaaa55555555ff00ff00ff00ff00c000c000c000c00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 6 => 0xf0f0f0f0f0f00000f0f0f0f0f0f000000000ffffffff00000000ffffffff0000fafafafa00000000aaaaaaaa00000000f8f8f8f888888888f8f8f8f888888888ffffaaaaffffaaaaffffaaaaffffaaaaffffffff00000000ffffff0000000000cccccccc88888888cccccccc88888888aa88aa8800000000aa88aa8800000000
  | 1, 7 => 0xa8a8a8a888888888a8a8a8a8888888880f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fff00ffffff00ffffff00ffffff00ffffffaa0000ff000000ffaa0000ff000000f0f0f0f080808080f0f0f0f08080808000ff00ff00ff00ff33ff33ff33ff33ffcccc3333cccc3333cccc3333cccc3333cccccccccc00cc00cccccccccc00cc00
  | 1, 8 => 0xa8a8a8a8000000008888888800000000f0f00f0ff0f00f0ff0f00f0ff0f00f0faa00aa00aa00aa00aa00aa00aa00aa00ffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555aaaaaaaa22222222aaaaaaaa22222222f0f0f0f0c0c00000f0f0f0f0c0c00000ff00cc00ff00cc00cc00cc00cc00cc00
  | 1, 9 => 0xcc00cc0000000000cc00cc0000000000ffcc0000ffcc0000ffcc0000ffcc0000aa88aa88aa88aa88aa88aa88aa88aa88ffaaffaaffaaffaaffaaffaaffaaffaaff008800ff008800ff008800ff008800aaaaaaaa0000000088888888000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fff00aa00ff00aa00ff00aa00ff00aa00
  | 1, 10 => 0xaaaaaaaaaaaaaaaaaaaa000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccc8888cccc8888cccc0000cccc0000ffffffffffffffffcc00cc00cc00cc00aaaa8888aaaa0000aaaa8888aaaa0000cc88cc8800000000cc88cc8800000000ffccffccff00ff00ffccffccff00ff00
  | 1, 11 => 0xffffffffffffffffffff000000000000ffff0000ff000000ffff00000000000077777777ffffffff77777777ffffffff0000ffff0000ffffffffffffffffffff77777777000000007777777700000000cccccccccccccccc3333333333333333ff00f000ff00f000ff00f000ff00f000ffffffffff0000000000000000000000
  | 1, 12 => 0x9999999999999999999999999999999900ff000000ff000000ff000000ff00000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff44444444000000004444444400000000000000000000fffffffffffffffffffffcfcfcfcfcfcfcfc0000000000000000ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 13 => 0xffff0000ffff0000ffff0000ffff00cccccccccccc0000cccc0000cccc0000ccccccccffffffffccccccccffffffffcccccccc33333333cccccccc333333330f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffcc0000ffcc0000cccc0000cccc000044444444cccccccc44444444cccccccc3333333333333333cccccccccccccccc
  | 1, 14 => 0x3333ffff3333ffff3333ffff3333ffffff000000ff000000ffaa0000ffaa0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0000ffff0000ffff3333ffff3333ffffaaaaaaaaaaaaaaaaaaaaaa00aaaaaa0033cc33cc33cc33cc33cc33cc33cc33ccff00f000ff000000ff00f000ff000000ffffccccffff0000ffffccccffff0000
  | 1, 15 => 0xffffffffffffffff8888888888888888aaaa8888aaaa8888aaaa0000aaaa0000ffffffff0000000000000000fffffffffafafafafafafafafafafafafafafafaff00ff00ff00ff00ee00ee00ee00ee00cc888888cc888888cc888888cc88888855555555555555555555ffff5555ffffaa88aa88aa00aa00aa88aa88aa00aa00
  | 2, 0 => 0xf0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f0f0f0f0f0c0c00000c0c00000cccc888800000000cccc88880000000000ff00ffff00ff0000ff00ffff00ff00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaff0000ffff0000ffff0000ffff0000ff05050505ffffffff05050505ffffffff33333333000000003333333300000000
  | 2, 1 => 0xaaaa5555aaaa5555aaaa5555aaaa5555f0f0f0f0f0f0f0f0c000c000c000c00055555555000000005555555500000000555555555f5f5f5f555555555f5f5f5f0000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000ff00cc00ff000000ff00cc00ff00000003030303ffffffff03030303ffffffff
  | 2, 2 => 0xfffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000ffffcc00ffffcc00ffffcc00ffffcc00cccccccccccc8888cccccccccccc8888ffff00ffffff00ffffff00ffffff00fffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000
  | 2, 3 => 0xffffffffff00ff00ffffffffff00ff00f0f0f0f0fffffffff0f0f0f0fffffffffaaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fffffffff0f0f0f0fffffffff0f0f0f0
  | 2, 4 => 0x8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0033ffff0033ffff0033ffff0033ffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefff0fff000000000fff0fff000000000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 5 => 0xcccccccceeeeeeeecccccccceeeeeeeeffffff0000000000ffffff0000000000ffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffccccff00ff00ff000000ff000000ff00000088888888cccccccc88888888ccccccccccccccccccccccccccccccccffffffffffffffffffff0000ffffffffffff0000
  | 2, 6 => 0xffffffffccccccccffffffffcccccccc333333333333333333333333ffffffffffccffccffccffccccccccccccccccccf0f0f0f0f0f0f0f0f0000000f0000000ffffffffffffffff000000000000ffff0000000000000000ffff0000ffff0000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00cc00ff00cc00ff000000ff000000
  | 2, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcfcfcccccccccfcfcfcfccccccccc22222222222222222222222222222222faaafaaafaaafaaafaaafaaafaaafaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 8 => 0xfefefefe00000000fefefefe00000000ff00ffffff00ffffff00ff00ff00ff00cccccccccccccccccccc8888cccc8888ffffffff00000000f0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff
  | 2, 9 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffff33333333ffffffff33333333ffff3333ffff3333ffff3333ffff3333fafafafaf0f0f0f0aaaaaaaa00000000ff00ff0fff00ff0fff00ff0fff00ff0ffafafafafafafafaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000
  | 2, 10 => 0xffaaff00ffaaff00ffaaff00ffaaff00ff00ff00ff00ff00ff00cc00ff00cc000000ffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00ff00ff0fff00ff0fff00ff0fff00ff0fffbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 2, 11 => 0xffffffff00000000ccccccccc0c0c0c000000000c0c0c0c00000000033003300330033003300330033003300f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0faf0f0f0faf0f0f0faf0f0f0faf0f0f08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f03030303030303033333333333333333
  | 2, 12 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c000fffff0f000000000fffff0f00000000000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505ffff00ffffff00ffffff0000ffff0000
  | 2, 13 => 0x33ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaccccccccddddddddccccccccdddddddd888888888800880088888888880088000000ffff0000ff000000ffff0000ff0055554444555544445555444455554444
  | 2, 14 => 0xccccccccffccffccccccccccffccffccff00ffccff00ffccff00ffccff00ffcc111111111111111111111111111111115555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffffffff0000ffffffffffff0000ffffffffcccccccc00000000cccccccccccccccc30303030303030303030303030303030
  | 2, 15 => 0x5555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333ccccccccccccccccccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc00000000000000000000000000ff00ff00ff00ff
  | 3, 0 => 0xffffffffffffffffffffff00ffffff00ccccccccccccccccccccffffccccffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaaa000000aa000000aa000000aa0000000000ffaa0000ffaa0000ffaa0000ffaafff0f0f0fff0f0f0fff0f0f0fff0f0f0f0000000f0000000f0000000f000000055555555550055005555555555005500
  | 3, 1 => 0xfffffafa00000000fffffafa000000000f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfc00000000fffffcfc00000000ffffffffcc00cc00ffffffffcc00cc0000ff00f000ff00f000ff00f000ff00f0babababababababababababababababa03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00
  | 3, 2 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffffffffffffff3333333333333333ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ffff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffaaaa0000aaaa0000ccccccccccccccccc8c8c8c8c8c8c8c8
  | 3, 3 => 0xcccccccc88008800cccccccc8800880000ff00ff00ff00ff0fff0fff0fff0fffccccccccccccc0c0ccccccccccccc0c0fff0fff0fff0fff0000000000000000007070707070707070707070707070707bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaff000000ff00ff00ff000000ff00ff00fffff0f0fffff0f0ffff0000ffff0000
  | 3, 4 => 0xccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffaa00ffffaa00ffffaa00ffffaa0088888888aaaaaaaa88888888aaaaaaaa00000000ffff000000000000ffff0000
  | 3, 5 => 0xffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f00000003333000033330000333300003333ffffffff00000000ffffffffffffffffffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 3, 6 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc888888883333333333333333fffffffffffffffffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f00000000000ff00fffffffffffffffffffcfcfcfcf0f0f0f0cccccccc00000000cccccccccccccccccc88cc88cc88cc88
  | 3, 7 => 0xffff0000ffffffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000ff000000ff000000ffff0000ffff0000cccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff
  | 3, 8 => 0x333333333333ffff333333333333ffffffccccccffccccccffccccccffccccccffff0055ffff0055ffff0055ffff005500000000000000003333333333333333ff33ff33ff33ff33ff33ff33ff33ff33ffffffff00000000aaaaaaaa00000000f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 3, 9 => 0xffffffff03030303ffffffff03030303fffffffffffffffff000f000f000f000ff00ff00ff00ff00ffaaffaaffaaffaacc000000cc000000cc000000cc000000f888f888f888f888f888f888f888f888ffffffffffffffff0000ffff0000fffffaaaaaaafaaaaaaafaaaaaaafaaaaaaacdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 3, 10 => 0xfa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3aaaaaaaa0000aaaaaaaaaaaa0000aaaacccccccccccccc00cccccccccccccc00ff00ffaaff00ffaaff00ffaaff00ffaa5555555555555555444444444444444433330000333300003333000033330000ffffffff00000000ffccffcc00000000
  | 3, 11 => 0xfffffffffffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000ff0000000055ffff0055ffff0055ffff0055ffffff00ff55ff00ff55ff00ff55ff00ff550000ff000000ff000000ff000000ff00ffffaaaaffff0000ffffaaaaffff000000000000f0f0f0f000000000f0f0f0f0
  | 3, 12 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aafcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffafffa00000000fffafffa00000000ffaaffaa00000000ffaaffaa00000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00
  | 3, 13 => 0x5555555555550000555555555555000000ff00ff00ff00ff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f8888888888888888ccccccccccccccccc8c8c8c8c8c8c8c88888888888888888ff00fff0ff00fff0ff00fff0ff00fff0ffffccccffffcccccccccccccccccccc
  | 3, 14 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222cccccccccccccccccc00cc00cc00cc00ffffffffffffffff0000000000ff00ff333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaaffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff000000
  | 3, 15 => 0xff00f000ff00f000f000f000f000f000ccffccffccffccffccffccffccffccfffffafffafffafffa0000000000000000ff00f000ff00f000ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee00ff00ff00ff00ff00f0000000f0000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00ff00ff00fc00fc00fc00fc00
  | 4, 0 => 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aaccccc0c0ccccc0c0ccccc0c0ccccc0c0ffff0000ffff0000ffffffffffffffffffffffffffffffffaaaaaaaa00000000ffffff00ffff0000ffffff00ffff0000cccccccccccccccccccccccccc00cc00ccccccccfcfcfcfcccccccccfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33
  | 4, 1 => 0xff00ff00ff00ff00ff000000000000008888888888880000888888888888000000000000cccccccc00000000ccccccccffffccccffffcccc000000000000000033223322332233223322332233223322f8f8f8f8f8f8f8f88888888888888888ccccc8c8ccccc8c8ccccc8c8ccccc8c800cc00cc00cc00cc00cc00cc00cc00cc
  | 4, 2 => 0xf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cfafafafafafafafa0000000000000000ffffffffffffaaaa0000000000000000
  | 4, 3 => 0xccccccccccccccccffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00ffffccccffffccccffff0000ffff0000f0f0f0f0fffff0f0f0f0f0f0fffff0f0eeeeeeeecccccccceeeeeeeecccccccc37373737373737373737373737373737ddddddddddddddddcccccccccccccccc
  | 4, 4 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffffffffcccc0000ffffffffcccc0000fafafafaf0f0f0f0fafafafaf0f0f0f0ffaaffaaff00ff00ffaaffaaff00ff00ff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00ffff8888ffff8888ffff8888ffff8888
  | 4, 5 => 0xcccccccc00cc00cccccccccc00cc00ccff000000ff000000ff00ff00ff00ff0088aa88aa88aa88aa88aa88aa88aa88aaff00c000ff00c000ff00c000ff00c000fff0fff0ff00ff00fff0fff0ff00ff00f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555
  | 4, 6 => 0xfafafafaaaaaaaaafafafafaaaaaaaaafffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000ffffffffcccccccc000000000000000033337777333377773333777733337777cccccccc88888888cccccccc00000000cccccccc88880000cccccccc88880000fffa0000fffa0000fffa0000fffa0000
  | 4, 7 => 0xffffffffcccccccccccccccccccccccc00000000fafafafa00000000fafafafaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00ffff0000cccc0000ffff0000cccc000000000000aaaaaaaa00000000aaaaaaaa33333333330033003333333333003300
  | 4, 8 => 0xaaaafafaaaaafafaaaaafafaaaaafafa333333337777777733333333777777770f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000032323232323232323232323232323232cccccc88cccccc88cccccc88cccccc88ff000000ff000000f0000000f000000033773377337733773377337733773377
  | 4, 9 => 0xfffcfffc00000000fffcfffc00000000cccccccccfcfcfcfcccccccccfcfcfcffffffffffffffffff0f0f0f000000000f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffffffffffc0c0c0c0c0c0c0c00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0033ffff0033ffff0033ffff0033
  | 4, 10 => 0xff003300ff003300ff003300ff003300cccccccccccc0000cccccccc00000000bbaabbaabbaabbaabbaabbaabbaabbaaffffffffffffffffeeeeeeeeeeeeeeeeccccccccccc0ccc0ccccccccccc0ccc0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0000aaaa0000aaaa0000aaaa0000aaaaff00ff00ff000000ff00ff0000000000
  | 4, 11 => 0x55445544554455445544554455445544ccccddddccccddddccccddddccccddddaaaaaaaafafafafaaaaaaaaafafafafacccccccccc000000cccccccccc000000000000ff000000ff000000ff000000ffffffffffffffffff00000000fffffffff0f0f0f000f000f0f0f0f0f000f000f0ccccccccc8c8c8c8ccccccccc8c8c8c8
  | 4, 12 => 0xff00aa00ff00aa00ff000000ff000000cccccccccc88cc88cccccccccc88cc88ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccc0c00000ccccccccc0c0000000000000555555550000000055555555fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa
  | 4, 13 => 0xf0f0f0f0fafafafaf0f0f0f0fafafafaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffffff05050505ffffffff05050505ff00ff00ff00ff00ff00ffffff00ffffff00ff00ff00ff00ff00f000ff00f000aaaaffffaaaaffffaaaaffffaaaaffff
  | 4, 14 => 0xfafa0000fafa0000fafa0000fafa0000ccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ff00000000000000ff00000000000000ffffffff00000000ffffcccc00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 4, 15 => 0xffffffff00000000fcfcfcfc00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff3305550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaa000000aaaaaaaaaa000000000f000f000f000f000f000f000f000fffffffffff000000ffffffff00000000
  | 5, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ff00a000ff00a000ff00a000ff00a000cc88cc8888888888cc88cc8888888888ffccccccffcccccccccccccccccccccc0000ffcc0000ffcc0000ffcc0000ffccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 5, 1 => 0xccccccccccccffffccccccccccccffffffff0000aaaa0000ffff0000aaaa0000ffff0000ffcc0000ffff0000ffcc0000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000c8c88888c8c88888c8c88888c8c88888ff00ff00ff00aa00ff00ff00ff00aa00ffffffffffccffcc0000000000000000
  | 5, 2 => 0xffffffffffffffffff00ff0000000000fffcfffcfffcfffc0000000000000000ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000ffffffffffffffffff000000ff000000ff000000ff00000000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000
  | 5, 3 => 0xff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fcccc888888888888cccc888888888888ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff00008888888888888888888888880000000000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222
  | 5, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffcccccccc80808080cccccccc80808080f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa000000000000000054545454545454545454545454545454cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000
  | 5, 5 => 0xff00ff0000000000ff00ffababababababababababababababababffffaaaaffffaaaaffff0000ffff000000ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffffee00ee00ee00ee00ee00ee00ee00ee00
  | 5, 6 => 0xffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000ffccff00ffccff00ffccff00ffccff00ffffffffccccccccffffffff00000000ff00ff00ff00ff00fa00fa00fa00fa00ffffaaaa00000000ffffaaaa00000000
  | 5, 7 => 0xff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000cccc00ff33ff00ff33ff00ff33ff00ff33ffffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa0000
  | 5, 8 => 0xfaaafaaa00000000faaafaaa0000000033333333333333330000000000000000aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa0000000000000000ffffffffffff0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50055005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55ff
  | 5, 9 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00aaaaaaaa00000000aaaaaaaaaaaaaaaa33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffccffcc00000000ffccffcc00000000
  | 5, 10 => 0xffff0000ffff00000000000000000000000000000000ffffffff00000000ffffcccc00000000ffffcccc00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000f0f0f0f030303030f0f0f0f030303030ffff0000ffff0000aaaa0000aaaa0000
  | 5, 11 => 0xffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccceecceecceecceecceecceecceecceeccffffffffaaaaaaaa000000000000000000ff00ff00ff00ff00f000f000f000f0fffffcfcfffffcfc0000000000000000
  | 5, 12 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffcccccccccccc55555555555555550000000000000000ffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 5, 13 => 0xffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 5, 14 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000
  | 5, 15 => 0xffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 6, 0 => 0xff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000ffffffffaaaaaaaaffffffff00000000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000
  | 6, 1 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa
  | 6, 2 => 0x55005500550055005500550055005500ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00
  | 6, 3 => 0xffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0fffffff0fffffff0fffffff0fffffff0ffaaffaaffaaffaaff00ff00ff00ff00fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 6, 4 => 0xffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0cc00cc00cc00cc000000000000000000ececececececececececececececececfffffffffffffffffffff0f0fffff0f055550000555500005555000055550000ffffffffffffffffaa00aa00aa00aa00ff00ff00f000f000ff00ff00f000f000
  | 6, 5 => 0x50505050505050505050505050505050ffaaffaaffaaffaaaaaaaaaaaaaaaaaafaf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000
  | 6, 6 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000ffccffccccccccccffccffcccccccccc0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfc
  | 6, 7 => 0xfffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaeeeeeeeeeeeeeeeeccccccccccccccccfff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 6, 8 => 0xcccc0000cccc00000000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000fffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x20070180040140201000400c02004004
  | 5, 0, 0 => 0x20020840a001407030200281650500f07c1e001408074020100050700506c0400140703c0b034005020070681500141403c1506400501c1805c1005940503c0403400500c070081500141403c130340050200c0480d02540801c1104000501c0f0380d0014070300b028095
  | 5, 0, 1 => 0x200f0840d00140801c020a00050500c0800a00140503c04040005020070440a0014140601704000501c020380a00142701c02054005070030980100140801c250340050500f05c1000140803c120340050200700824001414008230280050700801c2200141406015064005
  | 5, 0, 2 => 0x70080e04000501c0c02c0d025407060150641650500f08c0d00141403c040a8005020290080100141400823040005
  | 6, 0, 0 => 0x80740f0100d001800070080303b0400060003a0200703c040e58000e00703c150401660000801c020dc100018000bc3603015040096000330d40c054100d1800070140301f028006000070300402c100258000cc1403c040400060000801c1e0c8310018000200703c1f078006000300bc0703015041800020070540a0b8006000080500f0402d0018000200703c040b02b6
  | 6, 0, 1 => 0x3301c0c054100d18000200703c240780060000703c150344600180002007030101140060000801c020542c00180007014030151100060001c0500c10c0a001800070080840a1080060001c0200c0480a0018000200706015064006000080541e0c441001800020071003f0780060002f01c0c0f8100258000f40703c230780060000801c0f0f00a00180001c0f0540e078006
  | 6, 0, 2 => 0x801c4e010100018000e007030170401660000801c0c0404d0018000e80801c400fc1060002f03015040410258000200703c151300060001c03021028460018000200703c370340060000801c0f12c2d001800070080500c1280060000801c040e43100180001c0f010101180060000801c0f0dc1e12580001c0c054101201660000811c0f0541e0018000bc07030100c8096
  | 6, 0, 3 => 0x801c0f0e42d0018000700c07c1015000600038030150404105980002007030550340060000803c15078540018000701407c101080060000801c0f14c0a00180002007148150780060001c01c0c1440a0018000200703c010340060000803c500541e00180002014008150280060002f13c0c054100258000200f0101e1040060003a070070300e0298000e007030100c8166
  | 6, 0, 4 => 0x2f01c0c0541e0258000e80803c040404160001c020071740a0018000205c030150400060001c03023028540018000500f0541e1180060001c0201d06c040018000701408c0a1080060000816c0f0541e0018000701403c150a80060001c0200c0a0001698000200703c041640060000801c0f1601e0018000702701c0c15c0060000801c0208c0a0018000700803056028006
  | 6, 0, 5 => 0x1c0500c0a83200180007008030281040060003301c0c194100d18000700c03821028006000080d80c0f810025800020071901518c0060000801c0f1881e00180002004040311040060000703c04038100018000e007030150781660000801c0c178610018000200703c60078006000080505f01010001800020070305e028006000080500f0100a0018000e80801c15078316
  | 6, 0, 6 => 0x8030210286f0018000200f0402d1040060000803c0403441001800020071b8040400060000703c5304046001800070140306d1b00060001c01c0c03863001800020071906b040006000081a80c0541e1698000200703c690406860001c01c26038100018000e007060150401660003a0200703c040798000204703c0404000600008050670541e0018000bc0703015198096
  | 6, 0, 7 => 0x801c0f05c1000180007008030790280060000803c04040540018000200703c151e00060001c1dc0c08c7600180002007148040400060001c01c0c04075001800020070101e0c40060000803c50010100018001d01403c1507800600007190151cc460018000200c154210404960000803c720541e0018000700801c151c40060001c0500c07c7000180009c0703c15078006
  | 6, 0, 8 => 0x1403c04040460018000cc1403015040346000380500c054190018000e014200150400060000801c0f0107f0018000200703c041f80060000801c640547d0018000200703c150783460001c0200c0547c001800020070307b0280060001c0140c010100018000e014030150400060000801c0c1540a0018000700801c0c1e80060000801c02180100018000200c01012040096
  | 6, 0, 9 => 0x801c02028320018000e81c020070302860000801c0f0782d00180002036030150780960001c0500c21c0a00180007007030150408660000801c0f1b41e0018000208503c150785a6000140301f0406f0018000e80801c040403160002f01c0c010100258000200703c042100060000801c0f0108300180001c0c178101180060000801c0f2081e0018000700801c81028006
  | 6, 0, 10 => 0x3a0200703c040358000700801c8e0280060000703c1e0c8460018000e81c0500c0542a6000140301508010001800020071003f02800600008008150284100181c020140308d0280070003801c0c010100598000500c08c0a1bc0060000801c0f2301e001800070140308b0280060000801c8a0108900180005040030230400060008801c0f0541e0018000203503c15078006
  | 6, 0, 11 => 0x3301c0c054390d18000200703c042540060001c02007030940018000206a030040405a60000801c0f24c320018000200703c152480060000f0541e1044600180002007030910b40060009001c0f01010001800020070300a23c0060001c020141740a00180007008030210340060003a0200703c100b58000500f01013040006000080d80c054660258000200703c15078006
  | 6, 0, 12 => 0x801c0f0549c001800070140309b040006000740500f01010001800070140309a040006000082640c0541e261800020070402d0c40060000801c0f010970018000200f1c8040400060000801c261540a001800020070100d0c40060001c0500c08c7600180001c0f010391180060000803c040284100180002007008040340060002701c0f010100018000700801c96034006
  | 6, 0, 13 => 0x82940f0041e0018000201403c152900060000819c15078410018000207703c150780060000801c0c010a300180007014030040a80060001c01c0e028420018002881403c150780060001c02007284150018000cc0703c150403460000801c0f010100d18000200719c1e0c80060001c020072800a0018000700827c0c0541060000801c9e054100018000200703c10274006
  | 6, 0, 14 => 0x1c1dc0c08c0a0018002200703c04040006000080d40f010100018000201403c152a00060001c0500c08ca700180002036030040400960000801c1805c100018000208503c040405a6000071003f040460018000700301c260540060000801c0f0342d0018000bc07030150280960000703c0402c100018000e80801c020540a60001c0500c08c0d0018000701403015298006
  | 6, 0, 15 => 0xf010101044600180002007190601cc0060003a0200703c040298000cc0c054101043460001c01c0e174101258000e014030150a80060001c020071748300180007008030ab0280060003301c0c040320d18002a80801c0c0541060001c020a9054100018000201422804040006000080500c1540a0018000200703c650780060003a01c0f0541e1198000e00703015028166
  | 6, 1, 0 => 0x801c672c41e0018000700801c250280060000801c04028310018000200703c152c00060000801c020100a00180002099030040409860001c01c800542a0598000700801c960280060000801c180541e00180007014030102bc0060002f01c15040420258000200703c042b8006000070541e0c44600180007008030210280060001c02007030ad00180002007030152b0006
  | 6, 1, 1 => 0x703c040784600180002007010810400060003301c0c0541e0d1800070140301f0400060000801cb40100a0018000201403c15078006000b301c0f0106c0018002881403c040400060000801c150402e0018000e007054101081660000801c020fc0a001800020071545d0280060003a0200719c150798002c814030150400060000801c0215c0a0018000200703c04224006
  | 6, 1, 2 => 0x70300e0286f001800020070305520c006000071000c038100018000200703c150789860000703015040b60018000200703c0a0b40060001c0500c08c0a0018000e014030150e40060000801c8a0103900180007014030151c00060001c0205d028410018000207703c040400060000801c0c010b5001800070142001f0400060001c0200715c7d0018000bc0703c15078006
  | 6, 1, 3 => 0x803c15290410018000200703ca80c80060000805002054100018000200719c040780060001c01c0c2e4100018000200703ca40c8006000082640c2e01026180007008098210280060000801c0f0106300180005064030151b00060003301cb7054100d180002007030200280060000703055038101258000e80703c04040466000380500f054100018000200703c55028006
  | 6, 1, 4 => 0xbd03c15078460018000e014030100c8006000380500c05c100018000200f010120400060000801c18010100018002f00703c150780060003801c0c07c100598000200f054a81040060000801cbb0100a00180002007008230400060001c0200c028ba0018000700c0542a1500060001c01c0c0a046001800070140542a10800600007010100c4460018000500c05410120006
  | 6, 1, 5 => 0x1c0502608c0a0018000cc07030040403460000801c0f0102a00180001c0f0402d118006000070301502c100258000201403c040400060000801cc10101000180001c0f0100d11800600008228040404100180007008030c00280060000803055028410018000201403c150340060000801c0f010bf0018000e81c020071740a60000801c15078be0018000200705425078006
  | 6, 1, 6 => 0x1c0200709824001800020070305e31c0060001c01cc6054100018000702703024314006000c401c0c054100018000200703c040409860001c020070301530d8000200703c3e078006000080740f010100018000200703c041300060003811c0c05410059800070070300e034006000080d80f0541e0018000200703c153080060000801c0f08c0d0018000bc0703c04040006
  | 6, 1, 7 => 0x801c15290310018000700801c0a3240060001c3200c1b46c0018000e014060150400060000700815028460018000e80801c0f054a860001c020211740a0018000200f0541e1040060001c0500c07c2a0018000e80801c6e0101060003a0200703c152918000e014030150780060000801c8a0101e0018000200703c1e0c80060000801c0f0104b0018000200703c15244006
  | 6, 1, 8 => 0x8330070081500180002007008010280060001c0200c08483001800070cb030230280060000801c04094100018002f40f010101180060000801c0c0a06f0018000700801c5d18c0060000801c0c1a40d02580002007008370280060003a0e014030150418000200703c153280060000801c0f010390018000202901c020540060003a02007228040418000e80801c0c1540a6
  | 6, 1, 9 => 0x80506405473001800070140301f0e40060001c01c0c0380a0018000200703cd1040006000083400f33c100018000200205410104006000080d80f010100018000200703c042900060000801c4015c100018000201403c530400060000703c04028460018000700803c210280060003301c0c0540a0d1800070ce030013340060000801c02040320018000500c0542a1bc006
  | 6, 1, 10 => 0x380500c010100018000200c154210280060001c0500c0541900180007005030040340060000801c643541500180002007228100b40060000719c150784600180002007228040340060000801c0f034320018000e80801c0f0541e60000801c0f2c41e00180007014030130340060001c0500c3501000180007008030d30285a60000801c0f010a80018000200703c04348006
  | 6, 1, 11 => 0x3301c15040420d18000700801c0c040da60001c0500f08c0a001800020d903c150780060000801c26154100018000702701c260540060000803c0404041001800070140302320c006000080500c1781000180007014030571b00060003301c0c054103618000200703004040d860001c0500c054d70018000200f0540d1040060001c02007358100018000701403c1f040006
  | 6, 1, 12 => 0x2f01c0c054100258000e80801c020541060000801c64030240018000700803015040e06000080500f0783200180002007030690280960001c0500c21c101258000200703c530e4006000df0500c0541002580037807030150400960001c02007280100018000200703c04374006000dc0e0070301504180002007154250280060000801c0c010db001800020070305518c006
  | 6, 1, 13 => 0x703015040e502580001c0c054103903460000801c0f180100018000200703c0438c0060000801c0f01092001800020071003f18c0060001c01c260380a00180002099030151f89860000801c0f15c1e0018000200703c040780060000803c150841e0018001d00703c15078166000e20cc0703015041800070070300e040e160001c01c0c02c0d0018000700303001028006
  | 6, 1, 14 => 0x801c0f0106600180007014030ee0400060000801c0f3b41e00180002007030ec0400060003a0200703c1503580002007010103ac0060000801c0c1783900180007007030ea028006000080500f010390018000e007030150641660003801c80054100598000200703c153a40060001c02007030e80418000700801c0c39c0060000803c15078e60018000e00703015040166
  | 6, 1, 15 => 0x83c40f0541e001800070140301f078006000f001c0f04c100018000700c054103bc0060000801c0f14c780018000e014030150280060000801c8a0100a0018000e81c0200c0840a60000801c021800a00180002007030042440060001c01c5d0284600180007014030130280060001c01c0c21c0a0598000e80801c0f0101060000801c0f14ca80018000200703c04334006
  | 6, 2, 0 => 0x1c3380c0040a00180007014030153cc0060000801c0f2e01e001800020070083f0400060001c0500c0380a00180002007008570400060000801c641cc320018000200f14c101040060000801c0f01076001800020141003f040006000083640f0101000180002007008040400060001403c1508c1e00180007008030103c8006000070301508010059800020070540d0c4006
  | 6, 2, 1 => 0x703c152904600180007014200150a80060001c0500c054f90018000200703c820400060000801c0f010f800180007014030150a80060003a070140301f041800070140300a3dc0060003a0201403c150798000e81c3d80c054106000082f40f0541e001800020072d00404000600008190151cc41001800020071003f1300060001c02007054103d5800070070300a3d0006
  | 6, 2, 2 => 0x38030150405400180001c0f054a81180060003805015040420018000700c03856028006000083200f0541e001800020071540a1080060000803c04084100018000cc1403015040d86000080500c010103618001d00703c04040166000083300f010c5001800070070300b0280060003a07014030230298000200703cc20c80060000801c0f0402d0018000200703c04034006
  | 6, 2, 3 => 0x1c0500c054fe0018000200703c130340060000801c0c054103f5800020073f05e04000600007228040404600180001c0c1540a1180060000801c0f24432001800070070385d0280060002701c64030150018000200f010103980060001c0200c3ec0a00180007014030fa1b00060000801c0f14c1e001800020140541e0c4006000080305e040410018000200705425328006
  | 6, 2, 4 => 0x330500f0541e0018000201403c040780060000801c5d0286f00180002007054734040060000801c0f079000018000200f078321040060003a0200703c530418003380703c150780060003301c0c054840d1800020071005d0400060002f0500c054100258000200703c150640060000801c400fc390018000500f010101b00060000801c02054ff0018002209903015040986
  | 6, 2, 5 => 0x1c020074180a0018000200703d050400060001c01c0f0380a0018000e007030150a81660001c0200c0480d0018000500f01023040006000380500c054100598000200c054104100060003a02007190151cd8000200703d030340060001c4080c05410001800070070300e20c0060000801c0c1781e001800020f103c040400060001c0200709828001800020072ec04040006
  | 6, 2, 6 => 0x801c0f0100a00180001c0c1540e0280060000801c0f054930018000210903c040400060000801c3f04108001800070140302318c006000380500c07c100018000e80801c0c1781060001c0502608c1000180001c0f0541e1180060000801c0f33c0d0018000e8080500f010106000082f40f010100018000200f010391040060000801c0f1a40d0018000200741c04040006
  | 6, 2, 7 => 0x801c64010730018000700c0380a1040060001c020074380a0018000e80801c0f0783260001c0500c05c10001800020400fc101040060000801c0f0110d0018000bc07030150e40960001c02014030280018000200703c154300060000801c5f0101000180002014010100c40060001c02029098010018000710b01c0c0541060002f01d0a05410025800020c803c04040006
  | 6, 2, 8 => 0x80500f0100d0018003380703c04040006000070081504046001800070070301543c0060002f01c0f054100258000e80803c150784160003801c0c0543905980002007190571cc0060001c020071740d001800070072001f040166
  | 7, 0, 0 => 0x1c02085054101085a7000740200703c040400070001c01c0c054101183470001c0200c054a81040070001c020070309a0400070000801c0f40c040400070000805015040421bc0070000803050054101bc0070001c0200c0f8101040070001c02007030231d80070001c44c0c054103980070000801c0c154100c80070001c02007448100c91170001c0200c0dc0a104007001100bc07030150400970000803004040411bc007
  | 7, 0, 1 => 0x803015154101040070001c22007054101080070001c02112054101051170001c02035054101080070001c2f40c0541e1180070001c020070402d1080070001c45414030150400070001c020070309b0400070001c0200c010120400070003a0700801c151741070000801c40030150e40070001c2f007030150780070001c020070100d1080070000803015040541bc0070001c020071b4101080070001c0200703114040007
  | 7, 0, 2 => 0x801d1203c040400070000801d1e054101bc007000a20200703c150780070001c020074740c0540070011c02007030150400070001c3380703015040007000e20700801c0c0541070000801c0c0547f1bc0070000801c0c0547e1bc0070001c0211b468100c80070001c0200c0040a1040070000801c0f1a4040400070001c0200703119040007001180200703c150280070001c45c07458040400070001c0200c054c0040007
  | 7, 0, 3 => 0x1c2ccc8030151b00070001c01c0c1b4101180070001c02007030154800070001c2140c054101185a70001c1d014030150401670001c2881403015028007001180200703c530400070000801c64030150780070001403015040461bc0070003a0700801d0a0541070001c0200703c150780070001c02007030104000070001c02007428151980070011f02099030040400070001c02014030150340070001c0200c04032104007
  | 7, 0, 4 => 0x1c02007031240280070000801c0c054831bc0070000801c4003c150400070001c01c0c0541048c0070000801c0f010cf0400070001c01c0c0402d118007000080500c03c150780070000801c0c4880a1bc00700008484070301507800700008030ed040411bc0070000801c26008150400070003a0700801c0c25c3270001c1d007030150a81670001c0cc14030150400070001c02014030040400070001c01c0c0100d118007
  | 7, 0, 5 => 0x1280cc07030152100070001c0bc07030040400070003a0700801c0c0543970001c01c0c055271180070000001c0f010101180060000801c0c054841bc0070001c02007030b10e40070001c02014030570400070000846c0703c040400070001c01c100c8421180070001c020140301529c0070001c0d40c054101180070000801c0c055261bc007000000cc07030150403460001c02007030040a80070001c0200703010494007
  | 7, 0, 6 => 0x1c0212d030150405a70001c02007098153fc0070000801c0c010390000970001c020a5030010280070001c02036030150780070000801c0f010100002b70000801c0f0540a1bc0070000801c0c4b0101bc0070001c0212b030150400070001c02007030154a80070000801c0f0dc150780070001c02007030230340070001c02007031290400070000801d1e054ae1bc0070001c02077030150280070000801c1403c04040007
  | 7, 0, 7 => 0x801c0c054104040070000801c0c4bc101bc0070000801c0f0541e0005a70000801c0f010103140070001c05410108411180070003a0700801c150284270000801c0f054040280070000801c0c0101e1bc0070001c4b814030150400070001c0201d030040400070003a070bd030150404670001c0201403c150e40070000801c64054100011170001c02007030fa0400070001c020072dc150e40070001c0200703069040497
  | 7, 0, 8 => 0x1c02014030ed0400070001c02007030150413370003a020071900c0541070011002007428150400970000801c0f054010780070001c02007054ae1080070003a0700801c0f0541070001c1d0140301f0400070001c0200703c153340070001c0200703cb10400070001c0200703c151980070001c4c814030150400070001c02007030040409870001c02007031314000070001c02130030150400070001c020070303e078007
  | 7, 0, 9 => 0x83400703c040400070000801c0c054104200070001c02007228150280070001c01d380fc101180070013702007030040280070000801c0f010100000970001c020d9030150e40070001c01c0c054101180070001c02007030104d80070000801c0c054550780070001c02007030152440070001c02007031350280070001c020144d0150400070001c01c67054101180070001c01c0c0540e2540070001c0200744815079117
  | 7, 0, 10 => 0x3a070080d80c0541070003a0700801c0c054a470001c02036030151980070001c0213d054104f00070000801d3b030040400070001c020070301e0c80070001c02007030650280070001c020070300412c007000080e007030150a80070001c01c80054101180070001c02007030974e80070001c01d39030151180070011002007030150e4097000080e014030150400070011f0200703c150780070003a0700703015028467
  | 7, 0, 11 => 0x3a0700801c0c0dc0a70001c020070540a50c0070000801c150e4421bc0070001c01c0c508105040070001c020070105d0400070003a02007030040406f70001c01c0c054ae1180070001c020150845d0400070001c02007054891080070000801c40030100c80070001c0200c054105000070001c02007054104fc0070000801c0c3b41e1bc0070001c01d3e054101180070001c0200c08410028007000300200703004040007
  | 7, 0, 12 => 0x1c37c07030150401670001c0214b030150400070001c02007008150400070001c0200c0541e1040070001c02014030155280070001c02007030372544970003a0700801c0c0f81070001c52414030150400070001c020070303e1980070001c294ce030010400070001c52014030150400070000801d47030150400070001c0211b468150780070001c5180c054101180070001c02007031450400070000801c0c51004040007
  | 7, 0, 13 => 0x81000c054101040070000801c0f0541e1040070001c02014030390c80070014e0200703c15040007001100200703c150400970001c53414030150400070001c2cc070546c1080070001c02007030155300070001c28814054101080070001c0500c054105040070003a0700801c0c054a87000000700801c5d0280060001c0200703c151d80070000801c0c028321bc0070001c09c07030240400070001c020d903c15040007
  | 7, 0, 14 => 0x1c02077054101080070001c0200706c040340070001c01c0c054891180070000801c0f0541e0004970001c02014030b80400070003a02007030151541070001c0200c0541054c0070001c02007030155480070001c01c15078421180070000801c0c054951bc0070001c02007428040400070001c02007030150415170001c02007031500280070014f0200703c150780070001c2880c054101500070011f02099030b8040007
  | 7, 0, 15 => 0x1c020072d0150400070003a0700801c0c0403270001c02007030cd0c80070000801c0c054971bc0070001c020a5004101080070001c1d007030150e41670001c02007030660c80070001c02007030102bc0070001c5500703015040007000304400801c0c0541070001c020070306b02800700007030150e4461bc0070000803015028411bc0070011801c0f054101180070002701c0c054101bc0070003a0700801c0c0040a7
  | 7, 1, 0 => 0x1c0200c054393980070003a0700846d1a0541070001c2f40c01010118007000b202007030150400070001c0201403c100c8007000082940703c150780070001c020072dc100c80070003a02007030ed0406f70001c01c0c054105540070001c02007030570e40070000801c403f0150400070011002036030150400970001c020070306b184007000740500c054101bc0070001c02007030040e40070001c0200c054210e4007
  | 7, 1, 1 => 0x1c02007030105600070001c02007031420280070001c0200703c15034007001280cc07030150403470001c1dc0c054101180070000801c0c054101bc3470001c55c14030150400070003a07008030150404170001c45c07458150280070001c0200c054cd10400700110020070303e0400970001c0200c2c4101040070001c0200c054661040070001c0215603015040007000080500f054100780070001c020070100a108007
  | 7, 1, 2 => 0x1c0200703c040400070001c020b7054101040070001c0200f054210400070001c01d5c0541056c0070001c02014568150400070013702007010101080070011f0209903015028007000a20200703c040400070001c02007055590280070001c0201403015040d870001c1d00703c150401670001c020cc03c153140070000803004040410000970001c2940c004101180070001c02007030b80409870000703c15040461bc007
  | 7, 1, 3 => 0x801c64030570400070000848407030040400070001c02007030760c80070001c0200703c570400070001c02007194101080070001c020d9030100c80070001c02014030150280070001c5800c054101040070000801c0c0541057c0070001c02007030d30280070000801c64030040400070003a07007054101084670001c020070301f0400070000703c15010101180070001c020070315e0340070001c020070300a574007
  | 7, 1, 4 => 0x1c02007030155a00070011f0209959c15040007001660700801d650541070001c02007054631080070001c0200f054103980070001c02007031640400070001c0bc07030150280070011002007030100c80970001c01c0c0100a1180070016302007030150780070001c02007030ed0e40070001c0500c08c100280070001c020072001f0400070000801c0c054105880070001c0200705473584007000080500c03c04040007
  | 7, 1, 5 => 0x1c02036030040400070001c0f407030230400070001c01c0c0540e0400070001c02007030042900070001c0200703024314007000080e007030150e40070000801c0c0100d1bc007000000200703c152900060000801c0c1b4101bc0070001c02007030b85a80070001c01c0c054105a40070000801c0f0dc04040007000082140c054101bc5a70001c02014030530400070014f020070301e0c80070000801c4003015078007
  | 7, 1, 6 => 0x1c02007030d10400070000801d38190150400070001c0200c0dc210280070008801c0c054101bc0070001c01c8a05410118007001280cc35030150400070000801c100c8421bc0070001c020d0030cf040007000080d40c054101bc0070013701c0c010101180070001c0200c054761040070001c02007030230280070001c02014030154340070001c01c0c0fc0a1180070000801c0c0402d1bc0070001c0201459c15040007
  | 7, 1, 7 => 0x1c020a5030105bc0070001c02007054105b80070001c02007030150289870016d0700801c0c0556c70001c02007030042a00070001c0200703004348007000000200703c152a00060001c0200c054d30405a70014f0200c0541e1040070001c020070316b0400070001c01c0c194101180070001c01c26054101180070001c050fc030151b00070000801c0f010100005a7001170200703c15078007001100200c05410104097
  | 7, 1, 8 => 0x1c02047030150400070001c02007030b10780070001c02007448040411170001c0500c054230e40070001c01c15041431180070001c02007030240400070001c0200c054105cc0070001c02029030010280070001c5c814030150400070000805410108411bc0070001c02007031710400070000801c0f010010400070001c020070300a5c00070001c0500f054101b00070001c01c0c054631180070001c0200703ced040007
  | 7, 1, 9 => 0x1c1d007030100c81670001c020cc030c50c80070011f0200703c040400070001c0200759c150409870001c5d80c0541011800700007030100c8461bc0070001c02007030152103470001c020070300d0c80070001c020070300a5d40070001c02007030155d00070000801c0c154040400070001c02007030370404970001c0200709837040007000080e00703c150400070003a0700801c0c0541e7000080301515421040007
  | 7, 1, 10 => 0x1c02014030104000070000801c0c03c1e0c80070001c01d380300e0400070001c020072dc15078007000000200722804040006000080511e054101bc0070000002007030550280060001c02007030b80e40070001c33814030150400070003a020071000c0541070001c0200c084100c80070001c02007031770400070001c020070303718c0070000801c64030151b00070001c02047200150400070000801c0c0101e000097
  | 7, 1, 11 => 0x801d39030151bc0070001c22007030151f80070001c0200c0540d1040070001c020070545d0280070003a02007030150286f70001c020f103c150400070001c0200703179040007001280cc07030150400070000801d380fc101bc0070001c020cc01c0c15c0070001c0200c054105e05a70000801c0c054101bc0070001c02014030150b02b7000000e014030150400060000801c67054101bc0070001c0201403c15078007
  | 7, 1, 12 => 0x1c020075f0105c00070001c0200703c390c80070001c0200c010101040070011f02099054101080070001c02007098150b00070001c0500f054230400070003a070080500c0543970001c1d00c054101041670001c0211b468040400070001c02007030105ec0070001c020bd030150e40070001c0200c040323980070001c01c0c1ac101180070000c05410104461bc0070000801c80054101bc0070001c020070317a040007
  | 7, 1, 13 => 0x1c02014030fa0400070001c020070542a1080070000801c0f010101040070001c02035030152100070001c020d9030150780070001c02014054101080070000801c0c054101200070000801c15154250400070001c0200c15c101040070001c0200c140150400070000801c0c054ae1bc0070001c01c0c0546c5fc0070000801d3e054101bc007000080300f0541e1040070003a0700801d7e0541070017d0200703004040007
  | 7, 1, 14 => 0x1c02007030043740070001c0200f054391040070000801c0f010100004970001c0f477030230400070001c0bc07054101080070001c02182604150400070001c01c04040421180070011002007030150780970003a0700801c0c054cd70003a0700801c0c2c41070003a0700801c0c0546670001c02007030156000070014f0200703c040400070001c0200c054101500070001c02007428150280070001c0200703cb8040007
  | 7, 1, 15 => 0x80e007030100c8007000080e007030170400070001c02007030151fc0070000801c0c03c040e40070000801c15078421bc0070000801c0c054690400970011f2640c054101180070003a070080500f0541070001c01c0c0541060c0070001c02007030580400070001c020c8030150e40070003a0700801cb70541070001c020bd03c150400070001c0500c0406c0c80070000801cfc03c150780070003a0200703004040097
  | 7, 2, 0 => 0x1c0200c3b4101040070001c02007054101089870001c020070fc106240070001c02188030150400070001c61c14030150400070000801d3b03c150780070001c01c0c0542a1180070001c2f40c0540a118007000082940703c040400070001c02007030530e40070001c02007031860400070001c0500c054101180070001c02185030156100070000801c0c054891bc0070001c0205b030150400070001c0200747815040007
  | 7, 2, 1 => 0x3a0700801c0c0547670003a070083640c0541070001c02007031900400070018f0200703015040007000080e00c054101040070001c02007054106380070018d0200703015040007000b301c0c0546c1bc007000a20500c054101bc0070018c02007030040400070001c02007030154980070001c020140301e0c80070001c0200c0541062c0070001c02014098150280070001c0200759c150e40070001c020070318a0c8007
  | 7, 2, 2 => 0x81dc0c054101bc0070001c0200c054210780070014f02007030b10780070001c1d007030150781670001c0500c08c100c80070001c020070301064c0070001c02192030150400070011002007030151980970000801c64030150280070000703015078461bc0070001c020c803c150400070001c0200703c150280070001c020070312c0400070001c020070314a0c80070001c0500c054106440070001c02007478152b8007
  | 7, 2, 3 => 0x86640c054101bc0070001c01c0c054101189870001c02007030570780070016302007030040400070001c66014030150400070001c0200703c53040007000082940c004101bc0070001c02014054100c4007001970200703c150780070001c020070300a6580070001c02007098230280070001c02007030040780070001c65407030150400070000801c0c054106500070003a53c0801c0c0541e7000000200703c15078006
  | 7, 2, 4 => 0x801d1e054391bc0070001c33807030150e40070001c0200c054106780070001c020070319d0400070001c0200c0541e3980070001c0211a054100019c70001c02036030150280070001c020070541066c0070001c02007030600400070001c0200703c154340070001c020070300438c0070003a02007054101086f70001c020070319a0c80070000801c40030040400070001c0200c0554a1040070001c0200703004248007
  | 7, 2, 5 => 0x1c0cc14030150e40070001c02014030040e40070001c020070303e028007001170200703c040400070003a070080500c0403270001c02007190151cc0070000801c0c3b5a11bc0070001c020bd030100c80070017201c0c054106800070001c020070319f0400070000801c0c0100a1bc0070001c02007030394000070001c02007030153a40070001c02007030620400070001c0200c0e4321040070001c01c0c054ea040007
  | 7, 2, 6 => 0x1c0200703015041a570001c69007030150400070001c01c15174101180070003a01c0c054101186f70001c68c07030150400070001c0500c054130400070001c0200725c321080070001c01c0c054870401670003a0700801c0c0540d70000801c8a054101bc0070000801c0f0401e0c8007000083300703c150780070001c0200715c100011170000801c0c0fc0a1bc0070001c68814030150400070001c0200c2e010104007
  | 7, 2, 7 => 0x3a0700801c0c0101070001c02007031a70400070000801c8a054040400070001c02007030532a00070001c0200703004334007001280cc07030650400070000801c0c054550280070003a07008030150841070001c02007030041980070001c24007030150400070000801c0c194101bc0070001c02007030ed0780070001c02007030156982b70001c02007448150291170000801c26054101bc0070003a070083300c054c57
  | 7, 2, 8 => 0x1c020c8030100c80070001c020070300a0c80070000803c150401e1040070000801c6403c150780070001c0200703c150b02b70003a0700801c0c15c1070000801c0c054631bc0070001c0200703c10400007000080e007030150780070001c0200f040321040070000801c0c0402d0000970001c3380703c150400070003a020070300f0541e7001a901c0c054106a00070001c02007054391080070000801c0c0100d000097
  | 7, 2, 9 => 0x1c020070301f0a80070000801c0c3b40a1bc0070001c020140301f0400070001c01c0c08c106b00070001c02035030150403470001c02007030531e00070001c01d0a054101180070003a0700803015040e67001ab0e80801c0c0101070001c2f415040421180070001c0cc1403c150400070001c0201403c040400070001c020d0030010400070001c020072dc040400070001c01daa030150400070000801c15041431bc007
  | 7, 2, 10 => 0x1b20700801c0c0541070001c02007031b10400070001c02007031b00400070001c01c0c054391180070001c0200c0540a1040070001c020070310d0c80070001c09c07030150400070001c0200759c100c80070001c0211b468150280070000801c0c01010001af70001c6b807030150400070001c021ad030150400070001c01c0c25c321180070001c020070305e0400070003a0700801c0f0543970001c3c00703013040007
  | 7, 2, 11 => 0x1c02007030041d80070000801c0c0402d4000070001c020d903004040007000080e007060150400070000801c0f010100e40070000002007008150400060001c0f41403023040007001b40700801c0c0dc1070000801db303c150400070001c0500c0540e0400070001c1d014030150400070001c0500c054230780070000801c6405410108007000080300f010101040070001c020070301525c0070001c0200c1c815040007
  | 7, 2, 12 => 0x1c0200c0550d1040070001c02007030b80780070001c02167054101040070001c021b7468150400070001c01c0c054103d00070011002007030040400970003a07014030150406c70001c1d014200150400070001c01c15028421180070001c6d807030150400070003a0700801c0c3b41070001c0200c14c101040070001c02007031b50400070001c3380c054010400070000801c0c1ac101bc0070001c0201403023028007
  | 7, 2, 13 => 0x1c020070dc0a1080070001c6ec07030150400070000801c04040421bc0070001c02007054390c40070001c01c0f054101180070001c01c0c6e8101180070001c0500c054103dc0070000801cfc03c040400070001c02007030150403470001c6e407030150400070011f0200c054106e00070001c02036054101080070001c020cb030150280070001c02007054a41080070003a0203801c0c0541070014f0200703004078007
  | 7, 2, 14 => 0x1c02007030157000070001c0500c054106fc0070000801d1e040321bc0070001c6f807030150400070001c020070f8101080070001c02014030370404970001c33807030100c80070000801d1e03c150400070003a070080500c0541e70001c01c0c6f4101180070001c020bd03015078007001bc02007030150400970011701d16054101bc0070001c0201403024040007000071900c054101180070001c0200703065210007
  | 7, 2, 15 => 0x80500c054101bc0070001c01c0c054a41180070001c01c0c0540b0400070003a070140301508c1070001c01c14030150a80070001c0cc14030100c8007001280200703c150780070003a0700801c0c0554a70001c03015040543980070001c02007030820400070000801d3b03c040400070001c02007054a81080070001c02007030043e00070001c020070302c0c82b70001c0200703c1e0c80070001c02047030150a8007
  | 7, 3, 0 => 0x1c020070040a1080070001c02007030040340070001c021c3030105740070000847815040411bc007000000200703c150340060001c020070306d0400070001c3380c054101040070001c02085030150405a70000801c0c0542a1bc0070001c03015038560400070000801c0f054107080070003a0700801c0c0e43270000801c15154101080070000801dc1054101bc007001280cc14030150400070001c0d80c05410118007
  | 7, 3, 1 => 0x1c02007040321080070003a0700801c0c2e01070001c71407030150400070001c02035030150400070001c020143f0151cc0070001c02007030107104970001c1d007030040401670001c020cc030043140070001c01c0c0dc0a1180070001c0200c0542c1042b70001c02007030c20c80070001c02007030100b40070002f01c0c054101bc0070000703004040461bc0070001c0200f0541e1040070001c0200c04100104007
  | 7, 3, 2 => 0x1c01c150385d040007000080500c054ae1bc0070001c02007031c80400070001c020070301071c0070001c01c0c054a81180070001c01c0c038100280070001c021c603001040007001970200703c040400070001c020070303f0340070000801c0c03c040780070001c0200c3ec150400070001c01c0c0f8101180070001c22007030150400070001c020c803015078007000000200703c040400060001c0200c01021040007
  | 7, 3, 3 => 0x1c02015040421040070000703015154101180070001c0200759c150780070001c01d12054101191170001c0200c010103980070001c0500c054107280070003a070082f40c0541070000801c64030150b00070001c020147240c0540070001c020070308c0400070001c02007030530780070000007008030210280060001c020854f8150405a70003a07008030150e44170000801c40030150280070000801ced040421bc007
  | 7, 3, 4 => 0x1c0200c738150405a70001c02014030151f80070000801d3803c150780070003a070087340c0541070001c02007010960400070001c01c0c040321180070001c02007030910c80070003a0200703c150401e70001c020070301f0e40070011f02099030151f80070001c01c0c0040a1180070000801c0c054101bc9870001c0200703c040e40070001c021c6031cc0400070001c0200772c0c0540070003a0700801c0f040327
  | 7, 3, 5 => 0x1c46d1a054101180070001c01c0c0540e0e40070001c02007030b10280070003a0700803c150404170001c020070dc5d0404970001c5340703010744007000087400703015040007001cf020070301504000700007030ed040461bc0070001c020070980a0c80070001c02007030130340070001c020074e0570400070001c02014478150400070001c02007030d4040007000083300703c040400070001c02014030151fc007
  | 7, 3, 6 => 0x1c0200703c1f0400070000801c15174101bc0070000801c0c0100a000097000080e007030040400070001c74c0c054101180070001c02014030152100070001c0200703015748007000740e007030150401670003a020070300f0101070001c03015040411180070001c020140301520c0070001c0500c010101b00070003a070083200c0541070001c02014031220280070003a0700801c0c0540a70001c0f407030230e4007
  | 7, 3, 7 => 0x801c150401e0c40070003a0700801d670541070001c02007030152b80070001c02007040320c40070001c020070301e4000070001c01c0c055d51180070001c0201403c150280070001c0200c078321040070003a0700801c0c14c1070001c02007031d40400070000801c0c054a31bc0070001c2cc070306d1b00070000801d1e0541e1bc0070001c020072dc150280070001c020260540a1040070001c3380703015078007
  | 7, 3, 8 => 0x1d90200703c150780070001c020070300a5bc00700000070140301f0400060000801c0c0541e7600070001c020cc75c0c0540070001c02007030151f89870001c020070302320c0070014e0200703c100c80070001c0cc14030150780070001c02014030040780070001c02007030571b00070001c02007758150400070001c53414030100c8007000000201403c150780060001c02146030150400070003a0700801c0c0550d7
  | 7, 3, 9 => 0x1c020071003f0400070001c77407030150400070001c01c0c054107700070001c02007031030340070001c021db030150400070000801d0a054101bc0070001c02007030045280070000801c0c054553280070001c0f40703c230400070001c02007030370e44970001c01c0f0540e0400070001c02047030150e40070001c02007031520c80070001c2f40c054107680070001c02007030240e40070001c0201417c15040007
  | 7, 3, 10 => 0x87880703c150400070001c02007031050400070000801c0f010100b40070000801c0c055e11bc0070001c021e0030150400070000801c0c0541077c0970001c02007030650403470003a0200703c150780070001c020070541e1080070001c020d9030150280070000801c0c25c321bc0070001c0500c010230400070001c77814030150400070001c02007030154c40070001c02015040311040070001c0200703c23028007
  | 7, 3, 11 => 0x1c020070541079c0070003a070ce01c0c0541070001c33807030153340070001c0200c054107980070001c020070300a7440070000837c07030150400970001c02007030690340070001c051e5030150400070000801c40054101080070001c0200703015790007000000701403023028006001280cc07030150e40070001c020073f00c0900070000878c07030150400070011002007030150280970000801c0c054391bc007
  | 7, 3, 12 => 0x3a070080500c0101070001c0200c140150e40070001c020bd030040400070001c02007030870404970001c0200703c370404970001c01c0c0dc0e0280070000801c15028421bc0070001c0200c010391040070003a0700801c0f0541e70003a0700801c0c0410070001c0204703c15040007000bd03015040461bc0070001c28814030150400070003a07008030100c84170003a02007478150406f70001c0200703c24040007
  | 7, 3, 13 => 0x1c020140300a0c80070000801c0f054101bc0070000801c0f010100780070000801ded054101bc0070001c02077030150400070000801c0c154100004970001c0200c054391500070001c01d16054107b00070001c02007031eb0400070001c02007030157a80070001c7a40c054101180070001c01c0c7a0230400070001c01c0c0541e1180070001c02014054391080070001c02007030cf0340070003a070330500c054107
  | 7, 3, 14 => 0x3a0700801c150404270000801c0f054040400070001c02007054cd108007001f002099030150400070001c020072c4101080070001c020070546610800700007030151540e0400070001c02199030150400070001c0200c090100005a70001c02007030157bc007000071000c054101180070001c0200c054107b80070001c020a5030010400070001c0203503065040007001280cc0703c15040007001280200703c04040007
  | 7, 3, 15 => 0x1c0200c07c101040070001c02007478150e40070000801c04040420000970001c01c0c038100c80070001c1d007030150281670000801c0c03c040340070001c020070301524c0070001c02007030107cc0070001c0200f010101040070000801cfc190151cc0070001c02014030152540070001c02109030040400070000703015028461bc0070003a0700801c0c055f270001c7180703023040007001f10200703015040007
  | 7, 4, 0 => 0x1c020070541e0c40070001c02007030ed684007000080d80c054101bc0070000801c0c054a41bc0070001c0200f140150400070000801c0f054ae1bc0070001c0500c054391180070001c020c8030040400070001c22099030150400070000801c40030370400070001c09c14030150400070001c02185030153140070001c02007030040280070000801c0c03c100b40070001c0200c054210280070001c0200703015041f47
  | 7, 4, 1 => 0x801c0c0f8101bc0070001c0200c0540a398007001370200703004040007000000200703c530400060000801c0c0dc0a1bc0070001c1d014030150a80070014e02007030104000070001c021f8030150400070001c020077dc150400070003a071320500c0541070001c020076cd5e0400070001c0200f054101500070001c02007030107d80070001c02007030570280070001c02007031f50280070001c020140301525c007
  | 7, 4, 2 => 0x1c02007030650400070000801c0c054a81bc0070001c0200c08c0a1040070001c021fc030150400070001c02007030044340070001c021fb030150400070001c0200c7e8150400070000801c0c0dc550404970001c0500c054107e40070003a07007030150404670001c0200759c040400070001c01c0c054cd1180070001c0f40c08c101040070001c01c0c2c4101180070001c03015038101040070001c01c0c05466118007
  | 7, 4, 3 => 0x1c020074e03f18c0070000801d12054101bd1170001c01cb7054101180070001c0200c7fc150400070001c02007031fe0280070001c02014030150403470001c02007054761080070001c020d9054101080070003a0700801c0c0783270001c02047030100c80070002f01c0c054100000970003a0700801c260540a70000703004040460000970001c0200703c151fc0070001c0200703015041fd70001c0200703c151f8007
  | 7, 4, 4 => 0x1c02007030130280070000801c0c040321bc0070001c02007030ed0280070001c0200703c1520c0070001c0200703d220280070014f020070541e1080070000801c0c0040a1bc0070001c02007030ee0400070001c02007032020400070001c020070541050c0070011002007054101080970000801c0c804101bc0070000002007190151cc0060000801d3803c040400070001c0500f054101180070001c0220003015040007
  | 7, 4, 5 => 0x1c33807030040400070001c020073f0730c80070003801c0c05410000167002050713201c0c0541070001c02112140150411170000801c0f05604078007000080e007030150280070003a0700801c150403170001c80c14030150400070001c0200c0dc101044970001c0bc07030150400970003a07008030150784170001c0200703c152100070001c0217603015040007001280cc07030100c80070001c0200c09010104007
  | 7, 4, 6 => 0x1c02007030013340070001c02007030040b02b70001c02007030158280070001c02007032090400070001c0200c7f8108200070001c0200703c040780070011f22099030150400070000846d1a054101bc0070001c02014030040340070001c020140306d0400070001c0500c0541f0400070001c0200c056071040070000801d1e010101bc0070001c01c0c054761180070001c02007032060280070001c3640c05410118007
  | 7, 4, 7 => 0x1c0cc1403004040007000000201403c040400060001c02014040321080070001c0200c140100c80070000801c0f054108340070000801c0c2b8321bc0070001c01c0c08c100020c70001c020070301082c0070001c0200722815224007001280cc0c054101040070011001c0c054101180970000803015040411bc0070001c020070301f0780070013702007030042240070001c02014030100b40070001c020070545d254007
  | 7, 4, 8 => 0x1c0e007030150401670000801c0f054230780070001c02007054108480070001c02007030150b2117001480cc07030150400070001c0200c040321500070000801c0f0f0150400070001c02007030280400070000801c4003c040400070000801c0c010107600070001c02007030150421070001c02007030970280070001c0220f030150400070001c02007030658380070001c22014030150400070014f01c0c0541e118007
  | 7, 4, 9 => 0x1c0201d030040340070001c0200703c620400070001c0500c054230280070001c02007030158500070001c0200c054120400070000705410108461bc0070001c020074e40c0a0007001100200703c150780070001c020070540d1080070003301c0c054100241670000801c0c010100241670000801c64030600400070003a0700801c0c01039700213070082140c0541070001c020fc0547310400700000020070305e040006
  | 7, 4, 10 => 0x1c020070300e0280070001c37807030150400070000801c02030150280070003a0200703c040400070001c020070101010800700008030152b8411bc0070001c02007031030280070001c0500c10c150400070001c02015084101080070001c02007032160280070001c0f407030230780070001c02007854150400070001c020070303c0280070001c01c0c0540e0780070001c1d007054101081670001c020cc054c5108007
  | 7, 4, 11 => 0x801d1e3b4101bc0070001c02015040423980070000801c0f868150780070011f02099030150400070001c0500c054100a80070001c0500c040321180070001c02007030b80280070001c02007030108640070001c02007478100c80070001c0200715c101080070001c020070307f0c80070001c020070307e0c80070001c02007032180400070001c0200785c150400070001c00c07030150280070001c37c1403015040007
  | 7, 4, 12 => 0x1c02007030840c80070001c02007054108740070001c020070300a3dc0070001c02007704150400070001c020144e03f0400070001c02014030150400070003a0700801c0f0101070001c01c0c0540d1180070001c87014030150400070001c02007030830c80070001c0f407030103dc0070001c0201419c150400070001c09c07030150e40070001c22007030150409870000801e1b054101bc0070001c0200703069028007
  | 7, 4, 13 => 0x1c02221030150400070001c03015084101180070001c02047030150780070001c0200759cb80400070003a070080500c0540a70001c0211e054101040070001c1d014030150e40070001c88007030230280070001c3300c054c51180070001c020070321f0280070001c020bd030150280070001c02007030240780070001c0200c0547f1040070001c0200c0547e1040070001c87807030150400070003a0700801c0c07c107
  | 7, 4, 14 => 0x1c01c0c15c101180070000801e2403c150400070001c02007030cf0280070001c02007200150a80070001c020070304b0b40070000888c0703c15078007000070300f0541e1180070001c8880c054101180070001c0200703c0a0c80070001c02014200150400070001c0bc07030150400070001c01c0c010101180070001c020144e40c0540070001c0206a030150405a70000801c0f010100340070001c0200703037078497
  | 7, 4, 15 => 0x3a0703d01c0c08c1070001c0200c054841040070001c020073b4101080070003a07007030150381070000801c0f0541089c0070001c89807030150400070001c02014030152b80070001c020144f8150400070001c87007030230400070001c0200c054831040070022502007030040400070001c02007030370340070001c09c073f00c054007000000200703c1e0c80060001c02007098040280070001c0200c4880a104007
  | 7, 5, 0 => 0x1c01c0f054391180070001c0200f0540a1040070001c020078a8150400070001c09c0703c150400070001c020070983f0280070001c8a407030150400070001c02007030150e43470001c02007030158a00070003a0700801c0c08c0a70001c050150406c108007001370200722804040007001280cc07030150780070001c02007098570280070001c03015040e61180070001c0200703c152540070000801c0c0541e1bc007
  | 7, 5, 1 => 0x1c02007010100c40070000801c0c03c040280070001c0200c0101e104007000000200f0541e1040060001c1d01403c150400070001c02007030150409870000801c0f054530400070001c020c8030150280070001c01c0c054103940070001c01c0c144150400070001c0200703c1525c0070000801c0c01010708007000088ac0703c150780070001c0200f1c815040007000080e007054101080070001c030150406c150007
  | 7, 5, 2 => 0x80500c054391bc0070001c01c0c3b410118007001180201403c150400070001c0200c054560400070001c0200c0541e1500070001c02014030152240070003a0700801c0c0901070003a0700801c0c5c41070001c02007030530280070001c020140541e1080070001c0222e030150400070001c02007030010340070001c0200c140150780070001c02029030010400070001c0200c0562d1040070001c0222c03015040007
  | 7, 5, 3 => 0x1c02007030570b00070001c02007030108cc0070003801c0c054101180070001c0501508c101080070001c02007030390b40070001c02007032320400070001c0200703c150403470001c020070306d0e40070001c020070301512c0070001c02085030150e45a70001c02007032310400070001c8c007030150400070001c09c0c054100005a70003a0700811c0c0541070001c0200759c150280070001c020070322f040007
  | 7, 5, 4 => 0x3a02007030150406f70001c02007030041640070000801c0c054cd1bc0070000801c0c2c4101bc0070000801c0c054661bc0070001c02007030150423670023502007030150400970001c2cc14030151b00070001c02007030580780070001c22007030150e40070001c0301508c10150007000000200703c040e40060001c020070e4321080070001c02035030150e40070000801c0c010100023470001c0f407030231d8007
  | 7, 5, 5 => 0x1280cc072dc150400070000801cb7054101bc0070003a0700801cfc0547370000801c0c054552540070000801c0f010101b00070001c0500c0541e1180070001c020072e0101080070000801c0c054ae8e40070001c0205b030150780070001c02007030108e00070001c020070301528c0070000801c0f488150780070001c02007478150780070001c02050054100011170000801e37030150780070003a4a03301c0c054107
  | 7, 5, 6 => 0x801c0c0563d1bc0070001c020bd054101080070001c0200c004108f00070001c0200703c040340070001c0200703c6d0400070001c0223b030150400070001c0208503c150405a70001c02007030950c80070001c020150e4421040070001c01c0c0554a1180070000801c0c0f8100000970003a0700803004040417000080bc07030150400970000801c0c19c15078007000080500f054101bc0070001c8e81403015040007
  | 7, 5, 7 => 0x1c020070300a4000070001c0203503c150400070001c01c0c0e4321180070001c0200c028321040070001c71814030230400070001c09c07030100c80070000801d1e0540a1bc0070001c020070323f0280070000801c0c054108f80070001c33807030150280070003a07008050150404270001c0200703c100b40070001c0203603015040097000080500f054040400070003a07008030500541070003a02007030152b86f7
  | 7, 5, 8 => 0x1c02007032420400070001c01c0c2e0101180070000801c26008150280070001c0cc14030150280070001c0200719c150e40070001c02014030040280070001c0200c904150400070001c1d014030100c80070001c02007030157840070000801c0c0545e0400070001c02007030970c80070001c02007030109000070001c2200703c150400070003a07008030150405470001c1d0070301f040167000080cc0703c15078007
  | 7, 5, 9 => 0x1c02007200150e4007001100200703c040400070001c09c0c054101040070000801c0f010230400070001c0200703010918007000080e007030150401670000801c6a03015078007001370200703c150780070000801c0c054761bc0070001c0200705410914007000083640c054101bc0070024402007030150400070001c0200c054951040070001c0200706c040400070001c020074e03f0e40070001c020070301090c007
  | 7, 5, 10 => 0x1c020070540a1080070001c01c0c056471180070001c01c0c0100e0400070001c2f40c054101180070001c0201422815040007000f00200703c040400070001c03015038210400070001c0200c054971040070003a0700801d1e0541070013702014030040400070003a0700801c0c0547f70003a0700801c0c0547e70001c2f007030150400070001c0500c054106a00070001c030150e4411180070001c020140303f028007
  | 7, 5, 11 => 0x703c150401e1180070000801e4d03c150780070003a0700801c0c4880a70000801e4c054101bc0070001c02014030650400070001c01c0f040321180070001c02014098150400070001c020074f8150e40070024b020070300404000700000020071003f0400060001c020070324a0280070001c02007054109240070001c020c8054101080070001c02007030100c83470003a07014030150404670001c9200703015040007
  | 7, 5, 12 => 0x1c020070550d1080070001c020140541050c0070000801c64030150400070001c02007031e80280070001c0500c054109440070001c02007031ba0400070003a0700801c0c0548470001c020140301518c0070001c020077b4150400070001c0200714c101080070001c52007030150401670001c02250030150400070000893c07030150400070003a0700801c0c0548370001c020070324e04000700000070070300e028006
  | 7, 5, 13 => 0x801c0f0541e0c8007000080500c040321bc0070001c02007032560400070001c020072dc152100070001c1d047030150401670001c02007030159540070001c03c15040411180070001c02007098230400070001c020cc030243140070001c02007032540280070001c02007032530400070003a0700801c0f0540a7000b30200703c150780070001c0200c054101043470001c61407030151b00070001c0200703252028007
  | 7, 5, 14 => 0x801c0c0540d1bc0070001c0200703c152b80070000801c0f01010028007001180200703c150e40070001c020070302318c0070001c0200703069040687000070300f01010118007000080e0070301f0400070001c02085030100c85a70001c3200c054101180070003a0700801c0c0101e70001c02047030040400070001c01c0c0540a1180070001c0200c0dc210404970001c0225703015040007000000e80801c0f0541e6
  | 7, 5, 15 => 0x1c01d67054101180070001c020140306b0400070001c0200703037028007001280cc07030040400070000801c0c010101bc0070000803015084101bc0070001c0500c0541096c0070000801c0c05410969af70007401c0c054101bc167000083300c054c51bc0070001c01c0c14c101180070001c02259054101040070001c22007030100c80070001c02007032580400070001c02035030100c80070001c0203603015040007
  | 7, 6, 0 => 0x1c02099030150409870001c33807054101080070001c020073f0041cc0070000801c0f0542c078007000088ac0703c040400070001c0200c0402d1040070001c0500c054103980070000801c0c0565d1bc0070000801c0c15c101bc0070001c020070303e0400070001c0200c0100d1040070001c0200c1b4101040070001c28814030150e40070001c020070325c0400070001c01c0c0550d1180070001c02139030150005a7
  | 7, 6, 1 => 0x1c020073f0571cc0070001c02007984150400070001c0200c054790400070001c020070542c1082b70001c2200c054101040070001c02007032600280070001c020070540a0c40070001c02007041001080070001c020070301597c0070000803015040e61bc007000000200f010101040060001c0213e054100005a70001c020100c8421040070001c02007008150280070001c09c07030150780070001c020070325e040007
  | 7, 6, 2 => 0x1c0200c010101500070001c0500c08c100004970001c45c1445815040007000082140703c150780070000801c0c054550400070001c020a5030010e40070001c0cc140541010800700000020070541e0c40060001c02014010101080070001c0200c140040400070000801c0f054391bc0070000801c0c010ae1bc0070001c1d014030150780070001c0200703c152240070001c02014030158500070001c02077030150e4007
  | 7, 6, 3 => 0x1c020072d0150280070003a0700801c0c0283270001c0200703263040007000080e047030150400070001c2cc0703c151b00070001c2881403c150400070001c02007030100c80070001c02007030170400070001c0200719c100c80070003a0700801c150e44270000801c0c0541e9880070000801c0f054040e40070001c020076cc3f0400070001c02007030010280070000801c0c1ec150400070001c0cc0c05410150007
  | 7, 6, 4 => 0x1c02007030041fc00700014030150406c1bc0070001c01c0c0542c1182b70001c02007030041f80070001c02007031cc0280070001c02007032660400070000801c0c1a4040400970001c0200c054109966470001c01c0f0541e1180070001c01c0c041001180070000801c0c3b4101bc0070001c030100c8411180070001c02007200100c80070000747815040461bc0070001c020074e40c0c80070001c0200703015078347
  | 7, 6, 5 => 0x1c020a503c010400070001c0200c054101040070001c020074f8100c80070003a0700801c0c0549570001c0bc14030150400070001c0500c010101180070000801c0c3b4040400070001c02067054101040070001c0207703c150400070001c02007030152d40070001c01c0c056689440070000801c0f488040400070001c02007478040400070001c02267030150400070001c02014030150a80070003801c1403015040007
  | 7, 6, 6 => 0x1c0208005410104007001180200703c152a00070001c02139030151040070001c0500c054870400070001c020070300420c0070001c020070305d0280070000801c0c054ae0780070003a07007030150e44670003a07008030150284170003a0702701c0c0541070001c02007228150e40070001c02007030820780070001c02007030ae0c80070013702007030040e40070001c021380fc101040070001c0226903015040007
  | 7, 6, 7 => 0x26e070089b40c0541070001c02085030150785a70000801c0c9b0101bc0070001c01c15040421180070003d0200703c150780070000801d38030550400070001c0204f03015040007000000bc0703015040096000080500c0541e1bc0070003a070740500c0541070001c02007030042100070000801c0c3b4ae1bc0070026b02007030150400070001c02007030650e40070003a0700801c0c0549770001c0226a03015040007
  | 7, 6, 8 => 0x1c02007031310c80070001c01c0c07c100001670027102007030150400070000801c0c0554a1bc0070001c0200c054ae1040070001c020070301e0b40070001c020070301f028007000080cc0703c040400070000801c0f0541e0001670001c0213e054101040070001c02007032700280070001c0200703c040280070000801e6f054101bc0070001c020070303f20c0070011f02099030150409870001c020070306d078007
  | 7, 6, 9 => 0x801c400543f040007001370200703c04040007001f002272030150400070000801c0c0e4321bc007070080500c0548d040008001180200703c100c80070001c02007030890c8007000140301508c101bc0070001c22007030150780070001c0500c0548b0400070001c0201403015040987000000200703c040780060001c02007078321080070001c02035030150780070001c020cb030150400070001c020070543950c007
  | 7, 6, 10 => 0x1c28814030100c80070001c02015078421040070000801e7403015040007000089cc07030150400070000801c0c2e0101bc0070001c0200703c650400070001c0f40703023028007000000e007030150401660001c01c0c0540e0280070001c0200786c150400070001c020070308c0780070001c02007478ed0400070003a071bb01c0c0541070003a0700703c150404670001c0500c054103900070000801c6a03004040007
  | 7, 6, 11 => 0x801e4d03c040400070001c05277030150400070001c020070306b0e400700008030150e4411bc0070001c2f41403015040007001180200f054101040070001c0200c054891040070001c0200703c1518c0070001c02007032760400070001c02275030150400070001c02007030430280070000801c0c055a11bc0070000801c0c1ac5e0400070001c2cc070306c0c80070001c01c0c08c0a0001670001c020072dc15040347
  | 7, 6, 12 => 0x3a0700801c0c1b41070001c0200719c150780070000801c0f040321bc0070001c0200703037040e170001c02007030159ec0070001c02077030100c80070001c02014030159e80070000801c0c0541023c0070001c020140545d0400070003a02014030150406f7000082f40c054101bc0070023502099030150400070001c01c0c078321180070001c0211a054109e40070001c01c260540a118007002780200703015040007
  | 7, 6, 13 => 0x1c02047030150280070003a070080d40c0541070001c0200703015a000070000801e7f030150400070001c02007030240280070001c0202901c260540070003a0700801c0c0402d70001c0200c4d4010400070001c0500c010130400070001c020074e03f0780070001c2cc0c0546c1040070000801c0c0567e1bc0070001c0227d03015040007000b30200703c040400070003a0700801c0c0100d70001c02007030159f0007
  | 7, 6, 14 => 0x1c01c15040311180070001c020070301538c0070000801c40030150400070001c45c07458150e40070000801c0c3b4108340070001c03015078411180070001c02007200150780070001c01c0c05410a040070003a0708801c0c0541070001c0200701039108007000000e80801c0f0101060001c02007030370284970003a0700801c100c84270001c02007098370280070000801c0f010100c80070001c2400703004040007
  | 7, 6, 15 => 0x1c0bc0742815040007000083200c054101bc007001280cc07030150280070001c020072ec150280070001c02014030970c80070000801c0c0540a1bc0070001c02007030b81f80070011f02099030150e40070001c020074f8150780070000801c0c03c152900070001c020352dc150400070000803c15040411bc0070001c02014428150400070001c02007030930c80070001c02007032180e40070000801d381003f040007
  | 7, 7, 0 => 0x1c0200c0100a1040070001c02284030150400070001c09c07030040400070003a07007030100c84670001c02007032830400070000801c0c14c101bc0070000801c0f0102c0400070001c02007098010280070001c02007228100c80070001c33027030153140070001c02007030042540070001c02014030150e40070001c0200c054212540070001c02007032820400070003a07008054101084170000803c1501010104007
  | 7, 7, 1 => 0x801db303c040400070001c0200c140150280070003301c0c054100003470001c1d014030040400070001c0200719cb10400070001c02286030150400070001c0200703015a140070000801c0c0550d1bc0070001c0200707c101080070001c020070300425c0070000801d67054101bc0070017d02007030040280070001c02007098100c80070001c0bc07030150e40070001c01c0c010391180070001c020cc01c26054007
  | 7, 7, 2 => 0x1c020070328a0400070001c0200c0540a1500070001c02289030150400070001c0200703010274007000082140703c040400070001c02007030630c80070001c0200c0fc0a1040070001c02007030150428870003a0700801d380fc1070000002007010100c40060003a0700801c0c0541070001c02007a1c150400070001c02007030b10400070001c0200703c152fc0070001c020140540a1080070003a0700801c67054107
  | 7, 7, 3 => 0x1c01c15038101080070001c0201403c150400070001c0200c194101040070001c02007174100280070001c02026054101040070003a0700c054101044670003a0700801c800541070000801c0c010100000970003a0700801d390301570001c020070403250c0070001ca2c07030150400070001c0208a054101040070011f0209903c15040007000000700801c0c0a0006001180200703c15078007001370200c01010104007
  | 7, 7, 4 => 0x1c02007030158f40070001c0200c7f80a1040070003a0700801d3e0541070001c28814030150780070001c61414030151b00070001c02007030150e49870001c0cc07030150403470001c0200708c0a1080070001c02007030040403470001c58007030150400070001c0200703c150a80070000805064030150400070001c0200703015a300070000801c0c228040400070001c01c0c5080a1180070001c0f40708c10108007
  | 7, 7, 5 => 0xdc0707401c0c0541070000007014030150a80060001c0200703015a440070001c0500c0540a1180070001c02015041431040070001c0200c05410a400070001c020070328f0400070001c01c0c07c101180070001ca3814030150400070001c02007478150280070001ca3407030150400070001c0bc0703c150400070001c01c0f010101180070001c0200c054631040070003a0700801c0c054ae70000801c0f0541e118007
  | 7, 7, 6 => 0x801c0c8fc040400070001c02007090101080070001c02007030150429670001c0200759c151f80070001c020d9030150400070001c020a5030010780070000801c0c0542c1bc2b70001c02007032950400070000801c0f0541e1bc0070000801c0c041001bc0070001c02014030152900070001c02007030150429470001c022930301504292700008030100c8411bc0070001c0207703015078007000ce01c0c054101bc007
  | 7, 7, 7 => 0x11002007030150400970001c020070dc10108497001f00cc0703015040007001f002007030040400070001c02014030370280070003d0200703c040400070003a0700801c150784270001c02047054101080070001c0bc36030150400070000801c0f054040780070000801c0c010104000070001c020070300d0b4007000330500c054101bc007000080500c010101bc0070001c01c0c0100b0400070000801c0f01010000687
  | 7, 7, 8 => 0x1c020070303ea680070003a4600801c0f0541070001c020140303e0400070000801c0f010100001670001c0200c05410a640070001c0200703c15040987000740e014030150400070003a0700801c0c0548970001c0200703010a600070001c02297030150405a7000000200703c040340060001c1dc0c054230400070014f0200719c150780070001c02085030040405a70001c01c0c08c0a1180070001c020140325c040007
  | 7, 7, 9 => 0x1c02014984150400070000801c15040421bc0070001c0229c030150400070001c45c07458100c80070001c0bc070303e0400070001c02007930150400070001c22007030040400070000801c0c0552a1bc0070001c0cc35030150400070001c02035030040400070001c0200c1ac101040070001c02014030152a0007000000200703c100b40060001c020070545d0e40070003a02007030150e46f70001ca6c1403015040007
  | 7, 7, 10 => 0x1c01c0c090101180070001c0200c054ab0400070001c020070540a66c0070011f02099030100c80070013702007030040780070001c0200c05410a7c0070001c02293030150405a7000080500c054550400070003a070b301c0c0546c70001c02014448150411170003a070a20500c0541070000801c0c010100245a70001c0200705410a791170000801c0f054108e40070001c020070329d040007001280cc0705410108007
  | 7, 7, 11 => 0x1c020073f06b0400070001c02007030650780070001c02014030100c80070001c0200703015a8c0070003a0700801c0c7ac1070001c02007032a20400070001c02004040421040070001c0200703010a840070001c01c0c0dc101184970003a07007030150784670001c11c0c054101180070001c02007428150e40070001c02014030010280070001c022a0030150400070001c020070300a7100070001c0200722815078007
  | 7, 7, 12 => 0x1c0200703015a9c007000080500c3b4101bc0070001c0bc07030100c80070003a070082940c0041070000801e3703c150780070003a0700801c6e0541070001c020a5030013340070001c02007032a60400070001c02050054101080070000801c152b8421bc0070003a0200703c150406f70001c02007a94150400070001c020070302a0c80070001c0200703015042a470003a070081dc0c0541070001c45d1605410104007
  | 7, 7, 13 => 0x801c400301518c0070000801c0c01010aac0070001c022aa03015040007002a90700801c0c87c1070001c02007030040400070001c0200c054210400070000801d1e054107600070001c0200719c040400070001c02007032a80280070001c1d007030150401670001c020070541e50c007001bc0cc07030150400070003a0200703c150101070000703015040461bc0070001c02014031cc0280070001c0201504042150007
  | 7, 7, 14 => 0x1c0200c05410ab00070001c020070547e1080070001c0bc0c054101040070001c03004040411180070001c02007200040400070000801c9903c150780070001c020074e40c0100070001c02007030570400070001c1d007200150401670003a0700801c0c0100a70001c01cfc054731180070001c2f40c054391180070001c0200c0542a1040070000801c0c078321bc0070000801c260540a1bc0070001c0222203015040007
  | 7, 7, 15 => 0x1c02007030210280070003a4dc0801c0c0101070001c020074f8040400070001c020070dc5d0280070001c02007030100c89870001c05015040421180070003a0700801c0c0fc0a70001c030500541011800700007030152b8461bc0070001c0200c05410398007001ab02007030040400070001c0200703c970c80070001cab414030150400070000801c0f054102a00070001c020070306d1b00070001c020070547f108007
  | 7, 8, 0 => 0x1c022b1030150400070001c0200705483108007002b00200703c150400070000801c15040311bc0070000801c64030150e40070001c020074880a1080070001c020070306b0780070000803015078411bc0070001c0bc4f03015040007000082640c05410abc0070001c02077030151d80070001c0200703c150e40070001c03015040541180070001c02007030042b80070003a0700801c8a0541070001c0200703015ab8007
  | 7, 8, 1 => 0x1c0200c054101049870003a0700801c0c0546370000801c0c154100280070001c2f40f05410118007000740200703c150780070001cacc14030150400070001c09c07030150280070000801c15010100c40070012801c0c054103900070001c020070301f1c00070001c0203642815040007002b202007030040400070001c02007054841080070001c01c0c054106fc1670003a0700801c0c1941070003a0700801c26054107
  | 7, 8, 2 => 0x1c02007030042240070001c01c0c038100004970001c45c07458150780070001c020070101e1080070001c02036030150e40070001c020074283e0400070001c02007030ed0400070000002007008150280060001c01d1e054101180070003a0700801c150414370001c1d014030150280070001c020072dc650400070001c01c0c0547f1180070001c01c0c0547e1180070001c02007030150a00070000801c151545d040007
  | 7, 8, 3 => 0x1c01c0c05410ad80070000801d1203c150780070001c22007030b80400070001c02182468150400070000801c6403c150400070001c01c0c054831180070001c0200c05410ad40070001c02007032b40400070027802014030150400070001c01c0c4880a1180070001c0200c8bc10104007000080e007030150400070000801c0c010391bc007001180200703c040400070001c02007174100c80070003a02007030100c86f7
  | 7, 8, 4 => 0x801c0f010101180070001c02014030150780070001c01c0f0540a1180070001c2cc07030041b00070001c02007030ed2b80070001c28814030040400070001c0200703015042b97000080cc07030150403470001c0200703015028347000080e00703015064007000080e007200150400070001c01eb8030150400070001c01c0c054841180070011f02099030150780070001c020070303e0e4007002b70700801c0c054107
  | 7, 8, 5 => 0x1c01c0c0101e1180070000001c0f0541e1180060000846c0703c150780070001c02007448150e5117002be0200c05410af40070001c020070303720c0070001c020f1030150400070001c02007428100c80070003a0700801c0c1ac1070001c020070326c0400070001c02015174101040070001c01c0c05410af00070003a0200c054101046f70001c0200c05410aec0070001c020470301f040007002ba0200703015040007
  | 7, 8, 6 => 0x1c0200c054c5b040070001c0200c05410b000070001c0200703c370280070000801c0f010101bc0070000801c0f054040340070001c0500c054230400070000801e2403c150780070001c01c140301f0400070001c02077030040400070000805040030150400070000801c1403c150780070001c0203603c150400070000801c0c054550e40070001c0bc07030150780070001c0200703c152900070001c022bf03015040007
  | 7, 8, 7 => 0x3a0711701d160541070001c0200703c152a00070001c02007b08150400070001c020070306d0280070001c02085030150285a70001c0210a054101040070003a0700801c040404270001c0200703c3e0400070001c01c0c0dc0e0404970001c00c0703015040007000080500c0540a1bc0070001c02007030870280070000801c02030150400070000801c0f054100b40070001c02007030390c80070000801c0c07c101bc007
  | 7, 8, 8 => 0x200703c040280060001c02007028321080070001c02035030150280070001c020070300120c0070001c2f40c040321180070001c0200703097400007002c30700801c0c0541070001c0200c25c321040070000801c40030151300070000801c40030230400070001c020070300a0b40070001c02007030156680070000801c0c3b4391bc0070001c02007030b80400070001c02014032820400070001c020c80306d040007
  | 7, 8, 9 => 0x13702007030100b40070001c020bd030150400070001c0200c056c5b100070000801c0c08c0a1bc0070001c3c007030230400070013702007030040340070001c020070308b0280070000801c0f054550400070001c0200c054391040070003d01c0c08c101bc0070003a47c082640c0541070000703015038101bc0070001c01c14030230280070001c22007030150280070001c02007030150789870001c0211b468150e4007
  | 7, 8, 10 => 0x1c020072280404000700008330071900c0540070001c02007030550280070003a0700801c0c87c0a70001c0200703c100c80070003a0700801c0c0542a70000801c0c054200400070001c02007054951080070000801c0f0541e0000970003a070080500c0541070001c02014030153340070001c020360303e0400070001c88007030230400070001c02014030b10400070001c02014030151980070001c0200703c01028007
  | 7, 8, 11 => 0x1c020070980404000700008b200703c150400070001c02007b1c0c054007000330500c05410000097000080500c010100000970001c01c150e4421180070003a0702f01c0c0541070001c2200759c150400070003a07007030040404670001c02015028421040070001c0e014030150400070001c09c07054101080070001c0bc07030151980070000801c64030100c80070001c02007030159f80070001c020070301065ac67
  | 7, 8, 12 => 0x1720500c054101bc0070001c02007098570400070001c01c0c028321180070000801e3703c040400070001c02257030100c80070001c0200703015b380070001cb3414030150400070003a0700801c0c056cc70001c1d014054101080070001c02007032550c80070001c0200703010b2c0070000801c0f3b4101bc0070001c05138030230400070001c020142dc150400070001c020070549710800700008b280c05410b24007
  | 7, 8, 13 => 0x801c0c03c150340070001c0200f054101040070001c0200c0040a0005a70000801c0c0dc101bc4970000801c0f010130400070001c020070545d0780070003a02007030150786f70001c02109030150400070000811c0c054101bc0070001c020070983f0400070001c020070300418c0070001c45cd9458150400070001c01ecf054101180070001c0200703015040d870000801c0c090101bc0070001c1d00c05410150007
  | 7, 8, 14 => 0x1c0200703015b500070000801c0c5dc101bc0070003301c0c05410b4c0070001c01c0c054951180070001c020c8030150400070001c020074e03f0280070001c0200703015b480070001c02007b44100c80070001c0500c05410b400070001c02036030100c8007000081900c054101040070001c0200719c150280070001c02007030a40c80070001c020070101050c0070000801c0c0dc550280070000801c0c51015078007
  | 7, 8, 15 => 0x3a070088b80c0541070001c02007030a80c80070001c02007428150780070001c0200703015042d870001c02007030530400070001c01c0c054971180070001c02014030151d80070001c020070301536c0070001c01c0c0541072ad770000801c9903c040400070001c03015028411180070001c02007200150280070001c0200705410108347000000200719c15078006001abb580801c0c054107002d50200703c15040007
  | 7, 9, 0 => 0x14f02014030150780070000801cfc054731bc0070001c02007030154340070001c020074f8150280070011002014030150400970001c0200c05410b64007001f00cc1403015040007001f002014030040400070001c0200c054102e80070001c0200c054a4104007
  | 8, 0, 0 => 0x4dc1c02007030150e40080700833007030150280080700801c0c054130400080700801d38030040400080700801c0c3b41504000807007030159a010118008070080500c054106100080700801c0f488150400080700801c0c0540a0011180700801e37030150400080700801c0c054109680080200703015004101bc0080700801c1504039108008071a20200703015040008070080cc07030150e4008070080301504042104008
  | 8, 0, 1 => 0x1c0200c040321040070000801d1e054101bc0070001c33807030150400070703d020140301504000807007030150403911800807008030150400a104008070080cc0703c150400080700801c0c056040780080700801c99030150400080700801c0c056060400080700801cfc0541010800847c0801c0c054101bc0080700801c0c05410002da80700861407030150400080700801c0c054106b00080700801c0c0400a0c8008
  | 8, 0, 2 => 0x700801edc030150400080700801c0c0f0150400080700801c0c05410af40080700801c6a030150400080001c0cc1403015040007070b302007030150e40080001c02014030040400074dc1c0200703c150400080700801c0c054108340080700870c07030100c80080001c02007030150b02b7070080500c054100001680700801c0cb6c150400080001c0200703c150780070001c02007030104000070700801c0c05497040008
  | 8, 0, 3 => 0x1c02007054101080070707402007200150400080700801c0c054b804000802007030150406f0004980700703015040466a00084401c020070301507800853c0801c0c054101bc0080703d02007030230400080700801c0c0540e040008070073f00c054101180080707402007030150400080700801c0c054230780080003a0700801c0c0543970700801c0c054390c80080700801c0c40c150400080200703015040411bc008
  | 8, 0, 4 => 0x700801c0c0561f0400080700801c0c86815078008070070301504046944008070b30200703c150400080700801d12030150400080700801c0c054103dc0080700801c0c010101cc0080700801c0c488100c80080700801c0c054690400080700801c0cb78150400080700801c0c0541e1080080700801e4d03c1504000847c1c02007030151f80080e81c02007030040400080e81c02007030150406c807008b740703015040008
  | 8, 0, 5 => 0x1c01c0c054101180070700801c0c01010034008072e102007030150400080700801c0c041960c80080700846c07030150400080700803122054101040080700801ee003015040008aa41c02007030150400080700801c0c054cf04000847c0801c99030150400080700801c0c054106fc0080003a0700801c0f0541070700801c0f054100c8008020a501c0c054101bc008b7c1c02007030150400080700801c0c0542c0e4008
  | 8, 0, 6 => 0x20070300f054101bc0080001c020070301e0c80070e9100700801c0c0541084a0080cc07030150400080001c02007098150280070700801c0c054106980080700801cfc030150b00084a01c02007030150280084401c02007030151980080700801e24030150400080e81c020070301508c1080700833007054101080080700888c0703015078008070080cc07030100c80080700801c14030150400080700821407030150e4008
  | 8, 0, 7 => 0x700801c0c0dc15254008070cc01c0c05410118008070082140703c150400080001c02007054100c40070001c0200c0541e1040070700703015040460011180700801c0c054100003480700801c0c054530400085f41c0200703015028008070080cc0c054101040080e81c0200703015040428020070300f054040400080700801c0f0542c0400080700801c0c05410002e284dc1c02007030100c80080700801c0c0541089c008
  | 8, 0, 8 => 0x700801d39030150400080e81c02007030150400a80700801c26030150400080700801c0c05439000168070b302007030100c80080703d02007030150e40080700834007030150400084601c02014030150400080700801c0c05410002e3845c0801c0c054101bc0080700801c0c05410000098070075700c054101180080700801c0c054109880080700801d3d030150400080700801c0c054107280084dc1c0200c05410104008
  | 8, 0, 9 => 0x70080500c054101bc0080700803015040321040080700801c0c8fc150400080700801c0c054ae040008070b30200c054101040080700801c0c010101b00080700801e6d030150400080700801c0c0541050c0080700801c0c48815078008070080500c054101180080700801d3803015028008070082140c054100005a80001c02007030040e40070700801c0c054109e40080003a0700801c0c0403270700801c0c05439002e48
  | 8, 0, 10 => 0x1c02014030150280074a01c02007054101080080700801c150401e1080080001c020070301f0400070700801c0c054109940080001c0200703c04040007070080cc07030150780080714d02007030100c8008070080500c054040400080700801c0c0b0100c80080700801c0f054100001687c01c02007030150400080703d0200703c150400080700801c0c054104000085981c02007030150400080003a0700803015040417
  | 8, 0, 11 => 0xe81c02007030150280080001c0f407030230400070001c01c0c0540e040007070f002007030040400080e81c02007031220541084401c02007030040400080700801c0c01023040008071de020070301504000807008030150b0101040080700801c0c0564a0400080e81cb580801c0c0541084dc1c02007030150780080200703015040391bc0080700821407030100c80080700801c0c054100245a8070080500c0543f040008
  | 8, 0, 12 => 0x72e60200703015040008070a2020070301504000802007030150406f8e40080700801c0c950150400086f01c02007030150400084a01c01c0c05410118008072e5020070301504000807007030150401e1180080700801c0c94815040008070bd01c0c05410118008020073f00c054101bc008070082140c054101040080700801c0c7a0150400080700801de5030150400080700801c0c010101080080001c0200703023028007
  | 8, 0, 13 => 0x700826414030150400086ac1c02007030150400080001c02007030370404970003a0700801c0c0541e70001c02047030150400070703d02007030100c80080700801c0c0541e0c80080001c02007030240400070e81c0203301c0c054108070b30200703015078008070087180703015040008070086141403015040008072e702007030150400080700801c0c054100029288143a0700801c0c0541080700801c0c05410aac008
  | 8, 0, 14 => 0x700801c0c054100005a80700801c0c980150400080703d0200c054101040080700801c36030150400080700801c0c0fc10028008001280cc0703015040007ac81c02007030150400080000801c0c054101bc00747c1c22007030150400080700801c0c010100280080700801c0c0dc150400084601c02007030150e40080e9370700801c0c0541080700801c0c040320001680700801d38054101080080700801c0c054391fc008
  | 8, 0, 15 => 0x1c0200c140150400074601c0200703c150400080000801c0c054ae1bc0070700801c0c05401040008070074e00c054101180085b43a0700801c0c0541080707402007030150a80080700833007030240400080001c0200c010101040070e81c0213201c0c0541080707402014030150400080001c020073f0151cc0070700801c0c0542c0780080700803015040410001680700801c0c054391180080700809c0703015040008
  | 8, 1, 0 => 0x700805112030150400080700801d38030370400080700801c0c055cc040008020cc01c0c054101bc0080700801c0c05410a7800847c1c02007030150400080700801c0c054040e400802007030150406f0011180e81c02007030150403280001c0200c054101500070e81c02007031650541080700801ee8030150400080700821407030150780080001c02014054101080070e81c2cc0801c0c0541080700801c0c054391bc008
  | 8, 1, 1 => 0x700801c0f054101bc0080001c0500c054101180070700846c140301504000807008bac07030150400080700801c0c054100020c80700801c0c488040400080001c02007478150400070001c02007030151fc0070001c02007030151f80070700801c0c05410ba800802007030150406f68000807008ba407030150400080700801c0c0543f0e40080e81c02007054101080080700801c0f054101180080700801c0c054107b0008
  | 8, 1, 2 => 0x703d020070301507800853c1c02007030150400080001c020070301521000753c1c0200719c150400080700801c0c0541f0400080700801c0c054101040080700801c0c056700400084601c02007030152a00080700801c0f054040400080001c020070301520c0070700846c07468150400080001c0200703122028007070080500c054100002b80700801c0c05410bb00080e81c02007030150b0108072030200703015040008
  | 8, 1, 3 => 0xbb81c02007030150400080001c0200703004078007000000200703c150780060700703015040731180080700801c0c0403274400807008bb40703015040008070082200703015040008070080cc07030040400080700801c0c0541e0001680700801c0c054100004980001c0200703c150280070700801c0c0115e040008070080500c054103140080e81c0208501c0c0541080700801c0c054100026480e81c01c0c05410118008
  | 8, 1, 4 => 0x700829407030150400080700801c0c054ff0280080700837c0703015040008070080500c054100000980700801c99030150e40080700801c0c10c150400084401c0200703015028008070070301508c10000168bc41c02007030150400080700801c0c054230280080700801c0cbc0150400084dc1c02007030040400084601c02007030100c80080700801eef030150400080700801c0c0541077c0080703d01c0c05423040008
  | 8, 1, 5 => 0x700801c0c0dc150404980e81c0f40801c0c0541080700801c1504042bdc0080721c02007030150400080700801c0c05424040008bd81c02007030150400080700801c0c056f50400080700860807030150400080700801ef4030150400084601c0200c054101040080700801ef3030150400080700801c0c040321180080700801e3703c150400080700801c0c05410002f280700801c0c0540a108008072200200703015028008
  | 8, 1, 6 => 0x1c020070300a0c800707008be007030150400087c01c02014030150400080001c02007054391080070003a0700801c0c0101070700801c0c010100c80084a00801c0c054101bc0080700801c9903c1504000807008030150404111800802007030150401e1bc0089b81c02007030150400080e81c0200703015040168070b302007030040400080707402007030150e40080700801c0c040321bc0080700801c0c05410b4c008
  | 8, 1, 7 => 0x703d02007030151d80080700801c0c0102c0400080700801c0c054105840080001c0200703015254007070740200703c150400080711702007030150400080700801e7203015040008070082640c054100005a807008030150101010400807007030150404656c0080700801ef9030150400080700801d12030150e40080700801c150406c1080080700803015040411bc0080700801c0c0fc100c8008070080500c45815040008
  | 8, 1, 8 => 0x700801d1203c150400080700703142054101180080700801e970301504000807008214070300404000807007030150406c1180080700801db3030040400080001c1d014030150400070001c020070301525c007bec1c02007030150400080700801c14030150e400807008030150fc101040080001c01c0c054391180070001c0200c0540a1040070700846c07030150e40080001c09c0703015040007be81c0200703015040008
  | 8, 1, 9 => 0x700801c0c0541e1180080700846c0703c150400080700801c99030100c80080700871814030150400080001c0200703015040347070080301504041b10008070080500c054100029280700801c0c05668040008070b302007030151b0008070a202014030150400084401c020070541010800807008031fe05410104008020074e00c054101bc0080700801c1508c1010800847c1c02099030150400084601c0200703015078008
  | 8, 1, 10 => 0x4401c01c0c05410118008070070301508c101180080700801c0c0541e1bc008070080500c0dc15040008070080500c468150400080700801c0c054390000980700801c0c25c100c8008070088e807030150400080700801c0c054100009880700801c0f054100002b8070cc09c07030150400080700801c0c488150280080700801c1403c150400084a01c02007030152100080700801e93030150400080001c01c0f05410118007
  | 8, 1, 11 => 0x703301c0c054100001680700801c0c010100001680700703015040421180080700801cd903015040008070080cc07030150280080001c0200703004034007070080500c054100005a80001c020070306d0400070001c02085030150405a70707402007030100c80080703d02007030040400080700801c0c05404078008000080500c054101bc0070700801c0c010100006880700801c0f05410314008070082640c05410104008
  | 8, 1, 12 => 0xe80801c0c054101bc008070080500c054010400080700801c0f054100000980700801c0c054107100080700801c0c054106a0008070080301504041af4008072fc02007030150400080001c22007030150400070700801cfc03015040008000000200703c040400060001c02007040321080070700801c0c0543f0780080001c02035030150400070700801c150400a1080080001c02007030100b40070e9180700801c0c054108
  | 8, 1, 13 => 0xbfc1c0200703015040008070080500c055cc0400080c01c02007030150400080001c02015040421040070700801c0c458150e400847c1c02014030150400080700801d3b030150400080200703015040731bc00807008bf80703015040008bf41c02007030150400080700801d12030100c80080e81c0200703015040468070740200c0541010400884c1c02007030150400080700801c0c054106240084dc1c0200703015028008
  | 8, 1, 14 => 0x70080a407030150400080001c0200703015040007070b3020c803015040008070b302007030150280080001c0200719c150400070700801c0c040320002b80e81c0200703015010108070084480c054101040080700801c14030100c80086d01c02007030150400080001c01c0c040321180070700846c07030100c80080700801c0c510150400080700801c0caa0150400080e81c02007030150406f807007030150400a118008
  | 8, 1, 15 => 0x700801c0c054210400080001c03015040411180070001c02007200150400070700801c99030150780080700801c0c040c50c80080700846c0c054101040080711302007030150400080001c020074e40c0540070700833007030153140080700801c370545d0400080e81c02007030150fc1080003a0700801c0c0540a70700801c0c0540a0c80080700801c0c0dc100280080719702007030150400080001c020074e03f040007
  | 8, 2, 0 => 0x700801c0c040320000980700801c15040420030080700803015040c5104008072b002007030150400080700801c0c054103980080001c02007030152b8007070080500c05410000498070a202007030150e40080001c020074f8150400070700803015040410002b853c1c02014030150400080700801c0c0541096c00847c1c02007030150409880700801d220541010800802007030150406f001af8070080500c05410104008
  | 8, 2, 1 => 0x700801f03030150400080700703122054101180080700801c0c0dc150e400807008c0807030150400080700829414030150400080700801c0c08c100004980711702007458150400080700801c0c468150e40080700801d5c03015040008070080cc07054101080080707402007030150780080730102007030150400080700833007030150400080700801c0c0542c0280080700801c0c00410028008070070301504046768008
  | 8, 2, 2 => 0xe81c020072640c0541080000801c0c054391bc0074601c02007030040400084dc1c02007054101080088d41c0200703015040008070a20200703c15040008001180200703c150400070700801c0c054100030480001c0200703015224007070080301504041000098070082140703015028008070084f40c054101040080700801c0c054108f00080001c020070541e1080074a01c02007030150403480700801c0c05410680008
  | 8, 2, 3 => 0x700801c0c054010e4008070080bc07030150400080703301c0c054101180080700801c0c010101180080001c2cc07030151b00070700801c0c040324000080001c2881403015040007070080500c03c1504000807008484070301504000802007030150406c1bc008c141c02007030150400080700801d12030150780080700860814030150400080700801c0c054390005a8070070500c054101b00080700801c6403015040008
  | 8, 2, 4 => 0x700801c0c054040340080000801c0f054101bc0070700801c0c0546d04000847c1c02007030150e40084a01c02035030150400080700801e24030150780080e81c1d00801c0c0541080700801c1504042c180084dc1c01c0c054101180080001c02077030150400070700801c0c054870400080700801c14030150780080001c01c0c0541e1180070700846c07030150780080700801c0f0dc150400080700801c0c458100c8008
  | 8, 2, 5 => 0x70080527203015040008070080311605410104008070070500c054230400080003a0700801c1504042707008c2007030150400080000801c0f054040400070703d02007030150280080700801c15040321080080700801c0c05410002c680700801c0f054100005a80700801f07030150400080700801c0c054100b40080001c020a503001040007070b302007054101080080700801d12054100011180700801c0c010101bc008
  | 8, 2, 6 => 0x700801c0c054550400080e81c020070301587c1080700801c0c054103900080e81c020074480c0541080700801c0c0103f0400080001c02007030040280070700801c0f054010400084400801c0c054101bc008070080301504265104008c281c0200703015040008020070301508c101bc008070080311a054100005a80700801c0c0548b0400080700801c0c0540a0001680711702014030150400080700801c0c05410003098
  | 8, 2, 7 => 0x700801f0c030150400080e81c0211b01c0c05410807007030150403211800853c1c02007030150e40080700801c150b0101080080001c0200722815040007aa43a0700801c0c0541080013702007030040400070700801c0c05439104008070a202007030100c80080700801c0c0541e00009847c1c0200703c150400080001c020070303f028007070b301c0c05410118008c2c1c02007030150400080200703015040421bc008
  | 8, 2, 8 => 0x700821407054101080080700801d380543f0400080e81c02007030150402b80200703037054550400080700801c0c3b4101bc0080700803015004100005a80700801c0c054390004980001c02007030650400070001c020070981504000707008b2007030150400084a01c02007030150400080e81c020070500c0541080700801c0c05410b040080700801e7703015040008070082f407030150400080003a0700703015040467
  | 8, 2, 9 => 0x801c0c040321bc007072d502007030150400080700829407030150e400802007030150400a1bc008022ca01c0c054101bc0080e81c0200703015040c585f41c02007030150400080001c020070541050c0070700801c0c0dc100c80080700801c0c010130400080700801c0c468100c80080700801f0e0301504000807008a4c1403015040008070a20200c054101040080700801c0cc34150400080001c020070301518c007
  | 8, 2, 10 => 0x803015040411bc0070700801c0c004100c80080708501c0c054101180080e81c02007030150400980700801c0c458150780080700803037054101040080700801c0f05410000498070080311a054101040080700801cc8030150400080700801c0c040320005a80700801c9903004040008070080500c054100e400853c1c0200703c1504000807007030150404650400807007030150b0101180080700801c0f05410104008
  | 8, 2, 11 => 0x700801c1504042000168070084b40703015040008070740200703004040008070082f40c0541011800807311020070301504000847c1c02007030100c80080700801c0c40c04040008070082940703c150400080703d02007054101080080700801d38030150400080700803015040410005a807008050fc0301504000807008c4007030150400080700801c0c03c150e40080700801f0f030150400080001c020070306b040007
  | 8, 2, 12 => 0x200703122054101bc008070a202007030150780080711702007030150e400807008c50070301504000847c1c0200c054101040085983a0700801c0c0541080700801c0c1a4040400084601c02007030150280080731302007030150400080001c45c07458150400070001c02007010101080070e81c020079b40c0541086301c0200703015040008070080301500410104008c481c02007030150400080700801c0c05410820008
  | 8, 2, 13 => 0x71d902007030150400080700801c40030150400080700801c0c010cf0400080001c02007030150a80070700801c0c040321040080700703015040460001680001c02014030150400070700801c0c0540a11800807163020070301504000807008a3807030150400080703d01c0c054101180084601c02007030530400080e81c02007031160541080700801c0c490150400080011f02099030150400070700801d1203004040008
  | 8, 2, 14 => 0xe81c02007030150400080700801c0c05410abc0080203301c0c054101bc0080700801c0c010100002b80700801c0c0540a1bc0080700801c0c054105fc0080700801c0c0dc150780080700801c0c468150780080700801c0c040320004980703301c14030150400080700801c14030040400080001c0bc07030150400070001c01c0c010101180070700846c0703004040008070082940c0540104000853c1c02007030100c8008
  | 8, 2, 15 => 0x70080301504041000498070080500c054100011180731602007030150400084dc0801c0c054101bc0080700801c0c054100021180700803015040410026480700801c0c0541e0005a80700801c0c0101031400853c1c0200c054101040080700801c0c054040280080729b02007030150400080000801c0c0541e1bc0071d0080e00703015040008071170200703c150400080700801c0c040324e8008c541c0200703015040008
  | 8, 3, 0 => 0x70083400703004040008070082940c054101040080700801c0c01010000098af81c02007030150400080700801c0c05410c5c0080700801c0c054650400080700801c0c056c50400080700801c0c054010780084a01c02007030650400080e81c2880801c0c0541084dc0801c0c054040400080001c02007030150409870700833014030150400080700801c0c4d4150400080700801c0c0543f0280080700829407030100c8008
  | 8, 3, 1 => 0x4601c02007054101080080001c020070545d0400070003a02007030150406f707008c6407030150400080200703015040321bc0080700801cfc030150e40080700801c0c05410001af84400801c0c054100000982cc0801c0c054101bc0080e81c02007030370541080e81c020070311a054108020070300f054100780086ac3a0700801c0c054108c601c020070301504000847c1c02007030150780080700801c0c03c100c8008
  | 8, 3, 2 => 0x700801c0c0541e1040080e81c02007030150041085381c020070301504000802007030150406f7600084401c02007030150400980700801c15040421180080711702007030100c80080700801c9903015028008072ad0200703015040008070070301504046002d780700801c0c055500400080700801c0f054100e40080e81c02007030150405a8070080300f05410104008c6c1c02007030150400080700801f1a03015040008
  | 8, 3, 3 => 0x700801dd7030150400080e91f0700801c0c054108020073f064030150400080700801d380301518c0084601c01c0c054101180080001c02007030970c80070700801cfc03c150400080700801c0c0541e00049802007030150b0101bc0080700801c0c458040400080700801c0c05410bdc0080700801c0c054100019c80001c020074281504000707008c70070301504000853c1c02007030150780080700801c0c1ac15040008
  | 8, 3, 4 => 0x1c020070540a1080070001c2f40c054101180070700801c0c508150400080700801d7c03015040008070082940703015078008070080500c604150400080731d02007030150400080707401c0c054100001680700801d3b03c150400080707402007030150280080208501c0c054101bc0080700801c1501010108008071170200c054101040080001c02007030150e400707008acc07030150400080700801c15040421bc008
  | 8, 3, 5 => 0x801c6403015040007020074780c054101bc0080e94f0700801c0c0541080001c0200703c1504000753c1c02007030b1040008070a202007030040400080700801c0c054390011180e81c02007030150404180700801d12030150280080700801c0c0554a0400080700703015040461bc0080700801c0c054108100080700801c0c054d30400080700801c0c054105740084a01c0201403015040008070080500c05410078008
  | 8, 3, 6 => 0x700801c0c054100031f84401c02007030150400080700801c14030150280080700801c0c0542304000807007030150fc101180080001c01c0c0540a1180070700846c07030150280086a41c01c0c054101180080e81c02007030150404980e81c02007030150416c80731e02007030150400080700801c0c040390c80080700833007030150e4008071970200703c150400080700801c0c03c15078008070070301501010118008
  | 8, 3, 7 => 0x700829407030153340080700801cfc030100c800807220020070301504000807008030150403910400807008330073f00c0540080700801c0c054105e000802007030150406f0001680001c02036030150400070700801f20030150400080001c02007030152900070700801c0c054103fc008070f002007030150400080700801c0c0dc040400080700803037054210400080700801c0c468040400080f40801c0c054101bc008
  | 8, 3, 8 => 0x700801c0c01001040008070083f00c054101040080700801c0c054105d40080001c02007030152a00070700801c0c868150400080700805138030150400080001c020070303e0400070700801c0c010100005a80700801db703015040008070083300703c150400080711702007030150780080700801c99054101080080001c02007030370280070700801c0c05410c840080000801c0c010101bc0070e81c020a501c0c054108
  | 8, 3, 9 => 0x700801c4703015040008072cd020070301504000847c1c0200703004040008070740200705410108008070083300c054100005a80700801d38030230400080001c02007030010280070700888c070301504000807008b2807030150400080203301c0c054100000989b83a0700801c0c0541080000801c0c054550400070700801c0c0540a000098070080e007030150400080001c02007448150411170e81c020070300f054108
  | 8, 3, 10 => 0x707401c0c054101180080700870c07030150400080732302007030150400080001c0200c054101040070700801d12054101080080e81c45c0801c0c0541080700801c0c054104340080001c0211b46815040007070088ac07030150400080000801c0c3b4101bc0070700801c0c05410b400080700801c0c05410c880080700801c26030150280085c80801c0c054101bc0080001c02007030100c8007070072640c05410118008
  | 8, 3, 11 => 0x700801c0c054107680080700801c0c01010000498070080500c054101cc0080700801c14054101080080700801c0c140150400080001c01c15040421180070700846c07054101080080700833007030100c80080700801c0c4581502800853c1c02007030040400080700801c0c010101040080700801c0c040320011180e81c02014030150400080700801c0c054970c80084a01c02007030150e4008071130200c05410104008
  | 8, 3, 12 => 0x4a01c0200703c150400080700801c0f0541007800807117020d9030150400084600801c0c054101bc0080700801c15040c5108008070083300c054101040080700801c0cc90150400080700801c0c48815040008071150200703015040008070080301504041001118070074480c054101180080700801cfc03015078008072d602007030150400080700803015040413980080700801c0c054101500080700801c15040420002b8
  | 8, 3, 13 => 0x70b3020070306d0400080707402007030150401680700801c1504042000098070a202007030150280080700801c0c054106580088141c02007030150400080e81c02007030150403980200703015040461bc0080700801cfc054100011180700703015040460002b80700801c0c05410003008070070500c054101180080700801f26030150400080711b01c0c054101180080700801c0c05410003258070082940703004040008
  | 8, 3, 14 => 0x700801c0c0dc150280080700801c0c468150280080200703015010101bc0080000801c40030150400070e81c020073f00c05410847c1c02007030b80400084dc1c02007030150400080700801c0c04032002c68ca01c02007030150400080001c02007030150780070700703015040c511800802007030150406fb240080700801c0c03c040400080732702007030150400080700801d38030150e4008070080cc0703015040008
  | 8, 3, 15 => 0x7074020070301f040008070084c807030150400080001c02014030150e40070700801c0c0541e0011180711702007030040400080700801c0c0540a0005a80700801c0c934150400080700801c0c054100032980700801d3803c1504000802007030150fc101bc0080000801c0c0540a1bc0070700703015040460000980700801c0c0543e0400080700801c150404250c0080712e02007030150400080700703015041ca118008
  | 8, 4, 0 => 0x1c02007030153340070001c02007030b10400070700801c0c054100c80080001c02007030151980070700801c0c05410cb0008070080500c054101b00080700801c0c05401028008070b302007030150400084a01c02007030100c80080700801c0c05410c180080700801c0c0401e0c80080700801c0c0572b0400080700833007030150780080700801c0c0542c0002b85b41c020070301504000807008ca80703015040008
  | 8, 4, 1 => 0x714802007030150400080700801f2d030150400080700703116054101180080001c0201403c150400070001c020072dc150400074a01c0200c0541010400807008030150401e1040084dc1c02007030152240080000801c0c0101000009702007030ed054101bc0080700801c0c054106e000847c1c02007030150280080700801d1e054101bc00802007030150425a1bc0080e81c02007030150e40080003a0700801c0c054107
  | 8, 4, 2 => 0xe81c020cc01c0c0541080e81c0200703c150400080714d02007030150400084401c02014030150400080700801c0c0572e040008070a20200705410108008070080500c054230400080700801c0c05439c5c0080e81c02007030150411183701c02007030150400080700801c0c054105040080700801c0c0542c040008020072640c054101bc00847c1c0200759c150400080700801c0c05410024168070085240703015040008
  | 8, 4, 3 => 0x700801c0c0540a0004980011002007030150400970707401c14030150400080700801d38030100c800853c1c020070301502800802007030150406f834008070080500c054101080080700821407030150400080001c02007030151d80070700801c0c0540a1040084401c0bc07030150400080001c020d9030150400070700801c0c010100e40080700801c0c05410000e180700801db303015040008070740204703015040008
  | 8, 4, 4 => 0x700829407030150280080700801d1e030150400080700801c1504042cc40080700801c15040420005a80700801cfc03057040008070084e00c054101040080000801c15040421bc00707008214074f815040008070a201c0c054101180080700803015040414f00080700801cfc030040400080700801c37054101080081d00801c0c054101bc008cc01c02007030150400080014f02007030150780070700801c0c05439cbc008
  | 8, 4, 5 => 0x700801c0c054107080080700801d383f0150400080703d02007030150400080700801c0c738150400080700801c0c05410000688070070303705410118008070070311a054101180080700801c15004101080084dc1c02007228150400080001c02014030100c80074a01c0200703015078008070080500c05410028008020074480c054101bc0080700803015040418200080700855c07030150400088941c0200703015040008
  | 8, 4, 6 => 0x700703015040460005a80001c0200c054210400070700801c0c05410003338070084480c140150400080700801c0c08c100280080700801c0c05410002e480001c1d007030150401670001c020cc03015314007020070500c054101bc00847c1c020070541010800807008cc807030150400080700801c0c03c150280080000703015040461bc0070211b01c0c054101bc0080700801c0c054100001680001c0200703015034007
  | 8, 4, 7 => 0x700801cfc030151b00080700801c0c054100023480e81c0200c054101040080700801f35030150400080001c0200c054103980070200703015040c51bc0080700703015004101180080700801c0c040730c80080700801c35030150400080001c02007030570400070700801c0c05410cd00080000801c0c03c1507800702007030150406f0002b80700821407030150405a80001c02007030040400070e81c02007030100c8008
  | 8, 4, 8 => 0x53c1c02007054101080080700801d3803015078008070a533807030150400080733702007030150400080700801c0c010100011180700803015040731040080700801c15040421040080700801c0c054100033680e9280700801c0c0541080711702007030150280084401c02007428150400080e81c02007030150401e847c1c01c0c05410118008070080500c054101500080700801c1504042bb00080001c0200703c150e4007
  | 8, 4, 9 => 0x700803015b14101040080001c02007030ed040007020070301501010000098020074e04003015040008ce41c02007030150400084401c02007030150e40084a01c020072dc150400080700801f38030150400080700801c15040420004980700801c0c054230e4008070080500c4881504000807008330070300404000807172020070301504000802007030150406f0000980700801c0c054b10400080700801c0f054101b0008
  | 8, 4, 10 => 0x700703015040460004985381c02007030100c80080001c020140301507800702007030152b8101bc00853c1c01c0c05410118008070080cc14030150400080700829407054101080080700801c0c054105bc008070070301504041118008000080e007030150400070700801c0c05439108008070083380703015040008af81c0200c0541010400807008cec070301504000807008ce807030150400080001c0500c054101b0007
  | 8, 4, 11 => 0x1c02007030390c80070e81c02007030150780080700801c0c054107440080001c0500c0542304000792c1c02007030150400080700801c0ccf4150400080200703116054101bc0080e81c020074e00c0541080001c020070301552800707008cf007030150400084dc1c02014030150400080700801c0c05410002d78071d902007030150780084401c0200703c150400080700801c0f054230400080703d0207703015040008
  | 8, 4, 12 => 0x700801cfc030150280080700801c0c054394340080700801d7c030100c8008cfc1c02007030150400080700801c0c0406c0c800807007030370540e0400080001c02007030b80400070700801c0c05439c880084401c02036030150400084601c0200703015040008070087880703015040008070a501c0c054101180080700801c0c054101fc0080700801f3e030150400080700801c0c010100b40080700801c0c0dc10000498
  | 8, 4, 13 => 0x700801c0c05410b2400807008030150406c104008070a201c14030150400080700801c0f054100280080003a070080500c054107071170200705410108008070080500c054100c80080718702007030150400080001c020bd03015040007070070300f054101180080700801c0c040325740080700801c0c054101180084401c020070303e0400080001c0200c05439104007070b30201403015040008d001c0200703015040008
  | 8, 4, 14 => 0x1c0200f054101040070700801c0c055f50400084401c02007030100c8008070082940703001040008070088ac0703c150400080700801c0c08c100c80080700801c0c054040400080700801c77030150400080700801c0c054106440084a01c0cc07030150400084a01c02007030040400080700801c0c054101bc0080700801c0c010100780080000801c0f054100780072880801c0c054101bc0080001c0200703c100c8007
  | 8, 4, 15 => 0xd041c02007030150400080000801c0c03c040400070700801c0c040321080080700801c0c054ae1bc0080001c020c8030150400070200703037054101bc0080711701c0c05410118008071980200703015040008070080a407030150280080001c0200703015028007020070311a054101bc0080e81c0200703015040738070080500c0542c0400080700801c0c488150e40086a41c02007030150400080700801c0c05457040008
  | 8, 5, 0 => 0x1c02007030154340070700801c0c054100034480700801c0c7f8150400080001c0200759c1504000702007030150406f0005a80700821414030150400080001c02007030530400074401c0200c054101040080700801c0c057430400080700801c0c040325c0008070080301508c10104008d081c0200703015040008
  | 9, 0, 0 => 0x700801c0c054100005a80000801c0c054101bc0070700801c0c0dc150400080700801c0c46815040008070a202007030150400080700801c0c458150400080700801c0c054100000980700801c0c054103140080700801c0c054100002b80700801c14030150400080001c01c0c054101180070700846c07030150400080700801d12030150400080001c02007054101080070707402007030150400080700801c9903015040008
  | 9, 0, 1 => 0x700801d38030150400084a01c02007030150400080700801c0c054100780080700833007030150400080700801c0c054100011180001c02007030150400070700801cfc030150400080700801c0c054100e40080711702007030150400080700801c0c03c150400080700829407030150400080700801c0c0541000049853c1c02007030150400080700801c0c0541010400847c1c02007030150400080700801c0c05401040008
  | 9, 0, 2 => 0x4dc1c02007030150400080001c0200703015078007070080cc07030150400080700801c0c488150400080001c0200c054101040070001c02007030100c80070700801c0c054100280080700801c0c054101080084401c02007030150400080700801c0c054230400080001c0200703c150400070700801c0c054101b00080001c02007030150e40070700801c0c054101cc0080e81c02007030150400080001c0201403015040007
  | 9, 0, 3 => 0x700801c0c0543f0400080001c02007030150280070700801c0c054040400080700801c0c054101bc0080700801c0c054101180084601c02007030150400080001c02007030040400070700801c0c054100001680703d02007030150400080700821407030150400080700801c0c0542c0400080003a0700801c0c0541070700801c0c054100c8008070b30200703015040008
  | 10, 0, 0 => 0x1c0200703015040007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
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
  | 0, 0 => 0xff00003ffe0ffc03fc07ff000000000000000000f3c60000000000000000ffc000007ff3838300000000038e2f3e60000000060600000ffc000007ffc0000000000003c0fcfffe00000e000003c3800e003cc079c3ffffffffffffc00000000000
  | 0, 1 => 0xf03f3f3e0003fc001fff0000038e20001e730000000000000000030f1800000001fe0ff07bc0fcfcf9f82ff0007ffc00000e388000000000001818c0c440000c3c7863fffff80000000000000000003fc001fff00003ffff0001fff
  | 0, 2 => 0xe0e0c000000000e3880000003fc001fff0000000000000000e0e0c7873c3990e38bcf9f9cc0000000000003ff000001ffce0000000000000e388000000003fc0000fff803800f300000000000000000000383cf980007070d99accd570619cbd796b
  | 0, 3 => 0xe0e0c7873c3990e38800079cc7070c000000030619cbd600000ff00003ffe0ffc03ff1fff3ffffe00000003fffffffe000000007f83fc1ef03f3ffffe080000000000003c000ffc60001c1c300000000c186400000000000000000003c0fc0000000
  | 0, 4 => 0x1c00066680000ffc640007ffc00001ff8ffc7fc0fcfffffe3000000000000000383c38000003801818f0e443800f3c7e73e0000787000000e38800079cc00001ff8ffc7c0000f3c7e6300ff00003ffe00e003cc079c3ffffe0000000038e20000000
  | 0, 5 => 0xff0007ffc0000ffffc0000003ffffffffffffc3f030001fff1f1f3fffffffff1c743067ffffffffffffffff0619cbd796b1c1c3666b33550000000000007070d99accd570619000196b00ff06063fff1ffc03ff1fffc00001818f0c440000f3c7e63
  | 0, 6 => 0xfffffffffffff0e38bcf9f9cc03fc0000fff83ff00ff0000000ff000000000ffc03fc07ff3ffffffff0000000000000000ff00000000000ffffc00000007c7ce1e30f19bc71d0c1818cfffffffffffff0fc0c0c1fffc00001fffffffffffffffffff
  | 0, 7 => 0x7803c01800383c38780b83831e1cf0e6438e2f3e6000ffe0c7fffc399fffffcf9fffff3f3c000000033efbfbf60001fe03878fc3860e077cc679c00000000000003fffffffffffe3e3c9994ccaa3e798d0a1a53ffffe00000003ffff0000000
  | 0, 8 => 0xff00003ffe0ffc000007ff003ffe000ffffc0000fffe0001f1f3f873c399f1c7430679cc7070d99a000030619000196bfc0007e780000cfbec0007defffffe01f00f843f03030607dff00ffffc001f003fc03f800f8383000000003f8fefffe000
  | 0, 9 => 0xffc00000000000000000f0003c0fcfcf9e001f1f3fffffffff1c743067ffc00000000000030018cbd60001f1f3fffffffff1c773f7fffc00001818c0c440000c3c7e63e0e0c7873c39900000000000000001fffffffc0000fffffff
  | 0, 10 => 0x7863c31900383cf9f98c000000000000038000001e70fffff800000000e38bcf98003ffffffffffffc00fffffe003e0e0c7803c0180e38bcf9f8080000000000003c000fc00000ff0007ffc0000cfbec0007dec03fc0000fff83c000fc01f80
  | 0, 11 => 0xf03f3f3e7e03838300000000038e2f3e6000000007f83fc1e00383c38780803fc1fff0007fff00ff00003001c000000000ffc032c07ff003fc0000fff80000000000001c1c3666b3355000030f1800380001e1c0000038e2c3c7e73
  | 0, 12 => 0x66033014f03f3f3e64087070d99accd570619cbd6000e0e0c787000000e38bcf9f9cc7070c00000003c6fdfffe0000000066633315c00632f5e58c00001818c0c4400e0f3e78630000066633315000030f1e18c000000000000000e0f3e6000
  | 0, 13 => 0x7fffffff000000007ffc0000000000003c0fcfcf9f82e0000787303110e38b0f1f9cc7000199a000030619000196be0e0c7ff3ff9f0e38bcf9f9cfffffe00000003ff00ff00000fffffffffffff0e38bcf98003838300000000000000000000
  | 0, 14 => 0xe000003c380ffc03cc07ff07000199ac0c470619c3c796b1fe0c078fc399f1c77cf98633fffffffffffffffff0001fff0000066033014c0063234640803fc0000fff83c000fc00000e3e3ce61730b4ce46b234645800001818c0c4400000001863
  | 0, 15 => 0xe0e0c1810c0880e388c0818407070c000ccd030619cbd7968000007f83fc1ec0063234640b8c732665ccd2b06e6cb29968fffff80000000cfbefefd800000000000000000000f3c600000ff00003ffe00e00000079c000001800c00400000c3c7802
  | 1, 0 => 0xfffffffffffff0e38800079cffc001fff000000000fffe000fffffffffffffffc03fc07ff07070d99a000030619cbd796bfffff9f9cfceeffffcf0e1e7000001e00f006000e0f3e7e02000007803c01800383c38780800001fe0ff07bc0fc0001f82
  | 1, 1 => 0x7ffffffff1c743067ffc00001fe0ff07b00f8f8f1f02fffffffffffff0e00000079c003800000f0e003800f3c7e70e0e007873c3800e38bcc079cc00001e00f0063c0fcfcf9e021c1c360630311c18672f5e18ffc00000000003ffff0001ffc
  | 1, 2 => 0x1f1f3e7ef3f77f1c773f7e7bc00001fe0ff07800e0f0e00001c1c3666b3355000030f1e18c00000000f00000000f3c7e001f1f3878c3c66f1c773f7863000001980cc0530018cbd79021f1f380000000f1c773f780038000000000003ffe20001ffc
  | 1, 3 => 0xff00ffffc001fffc03fc07ff00000001f00f87c0fcfcf807d1f1f387fc3fe7f1c7430607f470000000000030619c3c6000e0e0c7873c3990e388000000383831e1cf0e6438e2f301e7300ff000000000ffc03fc00003ffffe000fff8000000000000
  | 1, 4 => 0x60630311c18030f1e5ac7070d99accd5400000001863e0ffc7873fff9fff8bff9ffff8f8f3fffffffcf9e63429fff000007fffffff000030f1fffffffc1ffffff83ffffff01fff000007fe3ff1ff0003ff1ff8c00001ff8ffc7c00e0f3e7e63
  | 1, 5 => 0x1f1f3878c3c66f1c77fff86307070dffffffff0619cbd7ffffffff9f9c3ceeffffc30e06707070c665332ab0619cbd669400ff00003ffe000003c00780000001fffffffffffffffe000ff00f807ffc01f000ff01fe047070d980cc0530619cbd7902
  | 1, 6 => 0x7f800000f03f3f3e7e0803ffffff000000000fffffff1c1c300000000c18672f5800000001818c0c47c0fcffff863ff1c37fff3355fffff2f5ffffffffe00000003ffffff00000e0e0c606303110e38bcf9e18c00700000000030600cbc6000
  | 1, 7 => 0x60630311c00632f5e18fffffe67f33fac3f0303066fd00fff8003ffffffc03ffffff07000000000003ff190001ffc0000060030010f03f3f3e600bfc03ffff0007fc7ff0cfe18fe01f3f8703c660e38830679cf83830000f0e0038e2f3e7e70
  | 1, 8 => 0x30f1800003ffffe000f87c0fc0307f82001c000033340c18032c065a3fc000000fffffffff00000001c1c3666b33553e798d0a1a507070c1820c1130619cbd61080000078000000f03f3f3e780803800000f0e003800f301e70
  | 1, 9 => 0xe00000000000e003cc0000380001e1c00003ffe20001fff001c060633351c18032f1e5ac73fcd99afffd7ff19ffd7fff0000000030300ffc030c07ff07070c000000000000c3c6000fffff807c03e1ffc7c3c787f400700000ccd03ff00cb01ffc
  | 1, 10 => 0x1c1c3666b3355c186400000007c7cfe03f01e007e1f0e1e0e000006603fc14f0063f347e0b80001e1cc0c4438e20001e73fffffffffffff0e003cc079c07000199a000030619c3c796b00e00000000000e003cf1800383ff0000fff83ffe2ffe7ffc
  | 1, 11 => 0xfffffffffffffffffc0000003fc00000000003ffff0000000fffffffffffffffffcf0e7ffc03ffe000fffffffffffffffffffff80000000ffffcf0e000383831e1cf0e67c71d0c1818c000000003fc00ffc03f007ff3ffffe0000000000000000000
  | 1, 12 => 0x3030e1e70f33304131f3e39ffc001fff0000000ff000000300fff8003ffff00003ffffffc03ffffffffffc0000fffffffe0e0c000000000e388c08000000000000ffffffffffffffffe0e0c7ff3ff9f00000000000003fc0000fff8000ff00fe003
  | 1, 13 => 0xffff07fffffe0003fffc0000f83831e1c0000038e20001e73e0e0c7fffffff0e38bcf9ffff838301e30f19838e2f3e618cfffff87fc3fe70fc0c0c187f780001e1c0000038e20001e73e0e0c7873c3990e388c0879cc7c7ce1e30f19838e2f3e7e73
  | 1, 14 => 0x1ffff878ffffff1c77fff86300000000000003ff190001fff000007f83fc1e0fc0c0c181f403ffe000fffffc71dfffe18c1c1c3666b3355c18672c065af807f1e1c0f1e7c7e20ce618f0000000000000ffc03f007ff3ff831fff00003fffff3e7fff
  | 1, 15 => 0xfffffffffffff000030f1e18c7000199ac0c470619000196bfffff80000000000000007ffc7070dffaffd7fc6fdfffffeb00ff00003ffe0cf803ec07de000001818c0c443800c3c7e73e3e3c9994ccaa3e79bfff9a5000700000ccd030600cbc7968
  | 2, 0 => 0x7803c018f03f3f3e000000001fe0ff07800e00001e02e0000000000000e38b0f18003fc03e000fff8000ff00ffffcfcfcf666b3355cfbefefde5ac0003e0000007fff0000ffffce3e3cffffffff0e4080007ffc7c7ce00000003c71d0c18000
  | 2, 1 => 0x1ce3ce668ccaac1864d0a65ac00001fe0ff0780000f001e00e3e3c800000003e798d0a00038f8f267f33facf9e634286fd00fff8003ffffffffc0007ffc00001fe0ff07bc0fcfcf800000e0000000000ffc03cc07ff07c7cffffffffc07010001fff
  | 2, 2 => 0xff0007ffffc1effffff3e7ffc00001fe000003c0fc0001f82ffe007fffc380fffffcc07fff83831e1cc0c4438e2f3e7e73ff00ffffc001fffffc03ffffffffffffffffffc0fcfcf9f82000007f83fc1e000000000003ffffffffffffffffffffe000
  | 2, 3 => 0xfffff8003ffe0fffffffffff000001ffffffffc0fcfcf9fff1c1c30003fc00f1867ff5fe03ffffe00000003fffffffe00000ff07f83fffeffff3ffe7ff800000000ff003c000fc01f8000e007863c3990e383cf9f9cfffffffe0ff07bfffffffff82
  | 2, 4 => 0x1c360633355000032f5e18c7070d99afffd70619cbd7fff1f1f3878c0000f1c74306063073f0d99afcf573e19fbd7f7b1ffff878fffff00077fff8003f3f3df9efcf773efbfbf7f7b00ff000000000ffff3ffe00007070d99fccfd70619cbd797f
  | 2, 5 => 0xe0e0c7e7bf3dd0e38bcf9fdeffffc000000003ffffff00000fffff8003ffe0ffc03fc07ff383831ffff0e6438e2f3e7fff00ff000000000ffc000007ff000001e1cf0e640000c3c7e73e0e0c7873c3990e38bcf9ffffffffffff00003fffffffffff
  | 2, 6 => 0xffffff873c399fffffffff9cc7c7ce1e30f19bc71d0c19fffe0ffc7873fff90e38bcf9f9cc00001fe0ff07bc0000001f80fffffffffffff0000000000000000000000003ffff0001fff1f1f3e66b3355f1c773f7e5ac03800000f0e03ff000001ffc
  | 2, 7 => 0xfffff807c03e10fc0c0c1800000001fe0ff07bc000fc01f80ff00ffffffc1ff03fff3ffe0c00001fe00007800fc00f8002e0e0c7873c399fe3fbffff9cc7070c1820c113061908101081c1c3666bff55f1867ff5ffaf83831ffcffe7ff8feffffff3
  | 2, 8 => 0xfcfcf00000000ffbfffff800003ffe000fffffff00ff01ffce0e0c7873c3990e38b0f1f9cfffffe00000003c0fcfcf8000fffff800000000fc0c0c1800383fffe1cffffc38e2ffffe7300e0c0003c39900003cf98003fc03ffff0007c00fffffe003
  | 2, 9 => 0xfffffe66b3355ffffffffe5afffffe1e30f19bfffffffe18cff1f3fffc3c66ffffc3067ffc7070dfe0ff07b0619cbd600000fff8003ffe1ffc03fc1fff07070dffaffd7f0619cbd796bff0007f800000ffffc0007e0bffffffff00003ffff0001fff
  | 2, 10 => 0x1cff0666bffe0ffc67fc07ffc03fc0000fff83ff00f301ffc00fffffffffff00003fff800ffc001fff0007fffff0001fffffffffffc03ff003fc0ff800c7c70d9fbccd57c71dcbd79efffffffffffc1e00000000000383831e1cf0e6400e0f0e1e02
  | 2, 11 => 0x7fffffff0000000079cc000000000000000e0f0e0000001f000003c60f1c00300063003ffffe0fffffc0fcfffff82000000003fc1e00003f3e000000001fe0ff07bc6fcfcf9feafffffe07f03f10fc0f0f1e1fc7c7ce00300183c71d0c1818c
  | 2, 12 => 0x3fc00f03f3f3e7e0000001fe0ff07bfffffffffff0000000000000f03f3f3e7e0b83830000f000038e2f3e7e00ff00000000000ffffff3e000000001ffcffe7c00000001ff3e3e3c801400a00e4080000053fc03ffff0007fffff0001fff
  | 2, 13 => 0xff1fffffc3c7ff1ffc33f863fffffe01f00f843f03000007d1c1c3666b3355fffffffffffc00000000000030619cbd796be0e0c79f7cfbb0e38bcf9fbdc00000000c0c000000c3c786000fff8003ffe000003fff80038f83066530220f9e63020694
  | 2, 14 => 0xe0e0c7873fff90e38bcf9fffc03ff0000fffe7ff00ffe7ffc0303081840c223041010202138f8f266033028f9e63428680ff00fffffffff003fc03f800ffc001ffffffffffff0001fffe0e0c000000000e38bcf9f9cc000001e00f01bc01c0c18180
  | 2, 15 => 0xe3c8000ccaa00000d0a000000001fe0ff07bc6fdfffffebfffffe0630311ffffffffe18c7c7cffe3ff1fbc7fdfcf9f8e1f1f3ff8ffc7ef1c74306063383831e1cf0e6438e2f3e7e02e0e0c7803c0180e38bcf98000000000000000000ff00fe003
  | 3, 0 => 0xfffffffffffffffffffc07fff83831e1cf0e6438e2ffffe731c1c3666b3355ffc672f5fffc00000000000030600000196800ff30003fff500003ff5800000001fe0ff07bfffcfcf9ffe0000000000000f00000007e038f8f200033280f9e63428694
  | 3, 1 => 0xff1c300000000ffffffff8003ffffe01f000003f03030607dffe0c00000000ffffffff8003ffffe000f0e03ffffffffe70ff0007ffc001e003fc03e000c7070d9facfd5fc61dcfdf9eb1f1f3800c006001c04000003000700000ffd03ff00ff01ffc
  | 3, 2 => 0xff0007ffc0000ffffff3e7ffffffffffffffffc71d0c1818cff00066680000ffffc0007ffc00001fffffffc00000001fff1f1f3fffc3c7ff1c74306063c03fc0000fffffff00ff01ffcfffffffffffffc186400065af83831e1cf0e6400e0f3e7e63
  | 3, 3 => 0xe0e0c000303000e38bcf9e183fc03ffff0007c3fff03fe07fe0e0c7873c0180e38bcf9f9cc03fc1fe0ffff800000000000fffff801c00e00fc0c00000707c7cf9fbcfddf0619cbd796b000000003ffe0ffc000007ff3fc001fffff07bffff0001fff
  | 3, 4 => 0xe0e0c7fffc39f0e38bcf9f9cc0000000000000f9e63428694fffffe66bfff5000000000003fc001fff00003ffff000196bff0007f800000ffffc0007ffbfc701fffccd03ffffcb01fff00000666b3355000030f1e5ac00001fff0000000000001fff
  | 3, 5 => 0x7fffffff000000000003fc001fff00003ffff0001f8200ff00003fc00ffc03fc07ff0007ce0000f19800000c18000fffff80000000fffffffffffffc001fff00003f8fe0001ff3fffff8003ffffffffffff800003ffe000000000000fffe000
  | 3, 6 => 0xff07f83fffef03f3f3e7e0bf0001f9e00003fffb0001fffe0e0c7873c3990e38bcf9e18c7c7ce1e30f19bfffffffffffe0e0c7f83fc1efe3fbffffe0800001fff0007ffffffffffffe0e0c7f83fc1e0e38bcf9800383831e1cf0e643800f3c7e73
  | 3, 7 => 0x3fff8003fc001fff00003ffff0001e73e0e0c7873ff9f0e38bffff9cfffffffff00003fffffffe0000000000000000ffffc0007fff83830000f0e6438e2f3e6000e00007ff00000ffff80007ffffc03ffffffffc00ff00fffff
  | 3, 8 => 0x1f1f3878ffffff1c74306063383831e1cf0e67ffe2f3e7fffff00cfffc000affffc00a7ffc0000000000003c71d0c1818c1fff3878fffe6ffc77fc67ff3ffffe000000030619cbd6000000007ff3ff9ff03f3f3e7fcc7070d9fbcfddf0619cbd79ef
  | 3, 9 => 0xfffff800c0060ffffffff8033fffffffffffffc000fc01f8000ff00003ffe0ffc67ff5fffc000000000000038000001e70000006063ff11f0003ff1ff8fffffffffffffc0000fffe0001c1c3666b3355f18672f5ffaf8f8f3e1df0ee439e2f3e7e77
  | 3, 10 => 0x1c00003ff40f1803fc07fa000001fe3ff1fbc0fcfcf9f8e1c1c300033355c18672f5800383831e1cf0e0038e2f3e7e7300ff30003fff5ffc03ff5fff38f8f2665332a838e230206101f000078c0000f1c740000633ffffe00000003ffe2ffe6000
  | 3, 11 => 0x7ffffc001fffff003fffffc01fffff0007ffc0000ffffc0007ff38fffe665ffffc00e6fffe00000ffc8003ffeaffc03fca7ff003fc0000fff800000ff00000ff1c37ffc0000fffff2f5fffc00001fe0ff07800000001f82
  | 3, 12 => 0xfffff807c03e10fc000c001f3fc00dfff0005400ff00d6003e00007ff00000fe3f80007fcc7070d99accd570619ffff96b1cff300000000ffff7fff800073fcc00000003ff19ffd60001c1c37e7bf3ddc18672f5fdec03fc0000fff83ff00cb01ffc
  | 3, 13 => 0xe3e3c999400003e798d0a1a53fc03ffff0007c00ff00fffff000007ffffffff03f3f3e7e0803ffe00000f840000030600000000606303110e38bcf9f9cc00001e18f0c640000c3c786300ff00003fffeffc03ffe7ff3ff831ffff0e6438e2f3e7e73
  | 3, 14 => 0x7ffffc1ff03f3f3e7e0c7c70c1e30c113c71d081018ce0e0c7873c3990e003cc079c3ffffffffffffc000000000031f1f3878c3c66f1c74000063000001818c0c470619cbd796bfffff80000000fffff2f58003ffffe00000003ffffffffffc
  | 3, 15 => 0x3fc00f0003f007e03ff83fffff0e7c38fff3ffe731cff37febffff00000000000000000000ff003ff000001ffc00fc00003f3c0ffc03ec07ff003fc0000fff83c0000001f801c1c0666b3340c18672c065ac03fc0000fff83f800ff01ff0
  | 4, 0 => 0x1c1c366680015c18672f5800f80001e1cf006038e2f0e1e73ff0007ffc0000fffffffffffffffffffffffff0619cbd6000ffff07ffc0000ffffffc07fff83831e1cf0e6438e2f3e7e70e0e0c7ff3ff9f0e38bcf9ffcc03fc0000fff83ff1dff19ffc
  | 4, 1 => 0xff00003ffe0ffc00000000000001818000000000c3c7863000007873c3990000000079cfff831ffff0e64000000000001c1f306083c64f1c64304063000001ff8ffc7c0000c3c7863e00007873c3190e38bcf9f9cf80031e1c0006400e200e6003
  | 4, 2 => 0x7f83fc1ef1ff7f3e7e3800001f80fc07300f8f8f1f02000007f83fc1ef03fff3ffe0c7070d99accd570619cbd796bff00ffffc001fffffffffffffffffe01c00e043f0303060711c1c37febff5f000000000003ffffffffccd5400000000000
  | 4, 3 => 0xe38bcf9f9cffc001fff00003ff190001ffffffff800003e00fc0c0c181f3ff831ffff0e67ffff0001fff000007ffffc1ef03f3f3e7ffff3f3de1cf0e673efbfbf7e73fffff879c3ce6ffc7c30606738f8f3e7df3eec38e2f3e7e73
  | 4, 4 => 0x7c03e10000000001f7fc001fff00003ffff0c19fffffffff8700000fffffffff9cc7070dfe0ff07bc6fdfffff821cff30003ffe0ffc67ff5fff003ffe000fff83ff00ffffffc00e000003ff80ffc03fc07ff3fc001fffc0c47ffffc3c7fff
  | 4, 5 => 0xe0e0c787000190e38bcf9800c0000000000003ff00ff01ffc1c003666b0315000670f5e18c00000000f0003ff00f001ffc00ff00003ffe0ffff3ffe7ff000001fe0fffffc0fcfcf9f82ff0007ffc0000ffffc0007fff8f8f200500280f9e63428694
  | 4, 6 => 0x1c1c3666b3355f1bf7fffe5afffffffe0ffff800000000000fffff8003ffe0ffffffff8003fffffe1cf0e64000000000001ffff878cfceef1c74f0e063383831818c0c4438e2f3e6000e0e0c606000000e38bcf9e18c70001ffa00003fffd0001fff
  | 4, 7 => 0xffffff873c3990e38bcf9f9cc00001ffaffd7c00000001feb1c1c37fff3355c18672f5fffc7c00e1e300018001d001800000ff00003ffe0ffc03fc079c3fc001e1c00003ffff0001e7300000666b33550000000065ac7c7ce0000f183c71d0c1818c
  | 4, 8 => 0x1c1c3666bff5fc1867fffe5ac7c7ce7e73f3bbc71d0c1879cfffff807c03e10e0080c181c7ffffe00000003fffffcf80001c1c307883c46f1874306062383801e1cf0e4438e2f3c7e730000000000000f00000007e03fc7fe7e70f1bbc7ff0c3818c
  | 4, 9 => 0xe0ffc00000000ffffbfff800383831e1ff0fe438e2f3e7e7fffffffffffffff03f3f3e000000001fe0ffffbc0fcfcf9ffeffffff803c018fffffffff80bffffffffffffc00e0f0e1e02fffff806803410fc0c0c181a7fc00ffff0001bffff0019fff
  | 4, 10 => 0x1f000003c60ffc003007ff383831e1c0000038e2f3e60001c1f3666b3f75f1c673f5e7bffffffffffffff3efbfbf7f7be0e0c7803c3980e38bcf9f9c87070df9afcd7706f9fbf7f6b001c300033355000032f5800003fc000000003ff00ff00000
  | 4, 11 => 0xe0e3c1810cca83e788d081a53838f3e1cf3eec38e2f7efe731c1c37febff5fc18672f5ffaf838300000000038e2f3e7e700000f8000001f0000003f8003ffffffffffffc00000001fff000007f80001ef03f3f3e000b83831e18f0c6438e2f3e7e63
  | 4, 12 => 0x1c000033340ffc000007ff383831818f0e4438e2f3e7e73fffffffffffff003fc03f800ffc03ffff0007c00000000000e0e0c780000000e38bcf9f80800000665332a800000000694000007f83fc1ef03f3f3e7e0bf070df9eccd573efbcbd7f7b
  | 4, 13 => 0x7febff5ff03f3f3e7fac03fc0000fff83fffffffffff0000000000000ffc03fc07ff383831fffffffc38e2f3e7e73fffff801400a0ffffffff805003fc0000fff83ff00ffffffc00ff00003ffe0ffc03f007ff073fff99afffff0619ffff96b
  | 4, 14 => 0x1c0007fe80000f1bf40007faf83831e1cf0e6438e2f0e1e7300ff00003ffe0ffc03fc07fffffffe00000003c6fdfffe000fffff80000000ffc67ff580000000000000003ff000000000fffff80000000fffffcf9800003801e00f0e6038e0f3e1e72
  | 4, 15 => 0xfffff80000000fe3fbfff80007070dffffffff0619cbd796b00ff38003ffe6ffc03fc67ff38f8f2665002a839e600280141c1c3666b3355f1c773f7e7bc7070c000000030619cbd7968ff00f807c00010000c0018007ffffe00000003fffffffe000
  | 5, 0 => 0x7f83fc1ef03f3f3e7ffc03fc0000fff83ff03ff07ffde3e3c9994ccaa3e798d0a000000000000cc003ff00c801ffc00e00606303110e003cf1e18f83831e1cf0e6438e2f3e7e7300ffc0003fff900003ff980007070d99afffff0619cbd796b
  | 5, 1 => 0xe0e0c7873ffff0e38bcf9f9cffc00199a00003ffff000196bff00078700000ffffc0007ffc7c70f9fbccd5f061dcbdf96bff0007ffc0000fff880007ffc00001e18c0c4400e0c3c7e6300ff000033340ffc03fc07ff3fffffe1cfffe400000000000
  | 5, 2 => 0xfffffffffffffffc03fc0000383ff1ffcffffc00000000000e3e0cf9f7c39b0e39bcfbf9cffffffffffff8000000000000fffffffffffffffc000007ff0000000000000000000000000e3e3c9810c0883e798d0a1843fc03ffff0007c00ff0000003
  | 5, 3 => 0xff00ffffc0000003fc03f800c00000000000003f03030607de0000606303110e38b0f1e18c03fc0000fff83ff00ff01968ffff07fffffe0ffffc0007ffc00001818c0c440000c3c6000ff00ffffc001f00388039800c7c7ce1820c113c71d0c18108
  | 5, 4 => 0x1c1c3666b3355c18672f5ffff83831800c004038e2f3e7802000007f83fc1ef03f3ffffe0bfc70dfffffd7c00000000000e0e0c1990cc8a3e398d0a1a4383830000f0e0038e2f3e60001f1f3878c3c66f1c74306000003fc0000fff83ff00ff01ffc
  | 5, 5 => 0x7ffc001f00000000000c7c7cf99bccdd70719cbd796fff1c37fff3355ffffc0007ffffc031fff0006400ff00e600300000078c3c6600000000063003fc0000f0e03ff00ff01ffce0e0c7873c399fffffffffffc03f00000fcf033e00fb01f78
  | 5, 6 => 0xfffffffffff003ffe000ffffc0000fffe000ff00ffffc001f003fc03f800383831e1cf0e6438e2f3e7e73e0ff07873ffe0fff8bfc07ffffffffe1cf0e67fffffffe00000ff00003ffe0f1803fc07fa3fc70c00000003ffffcbd6000
  | 5, 7 => 0xff00003ffe0ffc03fc07e03ffffffff0007ffffffffe003ff00f80000000003fc03f800003ffe000ffffc0000f3e6000ff1fffffc3c7f003fc33f800fffffe00000003fffffffe18cfffffffffc399000000000003fc001fff00003c6fd0001feb
  | 5, 8 => 0x1c1c300000000f1867ff580007c7ce1e30f19800000000000ff1cfffff335fc1bff2ffe5ac7000d99a00054001900d60030000000000000fffffffffffc00001fe5ff2fbc0fcfcf9f96e300c9994000a0039800a0003ff8fffff332fc00ff34fe003
  | 5, 9 => 0x3fc1ef03f3f3e00007070dfffccd7f0619cbd796bffff00003ffe0ffffffc07ff07070c000000030619cbd796b1f1f387803c06f1c74306060003fc1ffffffffff00ff01fff000000003ffe0000000007ff383ff000000003ffe2ffe6000
  | 5, 10 => 0xfff8003ffff0000000000000000000000003fffffffe000ffe0c00000000fffffcf98000707cf99acfddf0619cfdf96b000000003ffff0000000000038f8f2665332a8f9e600006940000007803c06f03f3f3e0603fc001fff000030619000196b
  | 5, 11 => 0xffffffe7bf3ddfffffffffdeff3831f9ef0e673efbf3e7f7be0ffc7ff3ffffffffbfffffff83831e1cffe67f8e2ffe7ff3e0fcc7873f3d9cfb8bef9fdeffffff99accd5400000000000ff00ffffc001f003f003e000bff831fffffe7c00000000000
  | 5, 12 => 0xffff37ffffff5fffffff5fffffffffffffffffffffcbd7fffffe0c7873c399fffffcf9f9cf8f8f2665332a8000000000001cff3666bfff500000000000383ff1e1cfffe400000000000ffffc7ffffff9fffffff9ffff83831ffcffe7fc0fcfcf9f82
  | 5, 13 => 0xff0007ffc0000ffc000007ff3ffffffe0ffffbffffffffffe00ff07f83fffeffc03fc07ff003fc000000f803f00030007cfcfff7e7bfffdfffefffdfffc03fc0000fff830600cb0196800ff07f83fc1effff3ffe7e0b80001ffcff07bf8fefcf9ff3
  | 5, 14 => 0xe0e0c007003810e0080c181c7ffffe000ccd03ffffffff968fcfcf7e7bf3ddc18672f5e5affffffffffffffc6fdfffffebfffffff83fc1ef03f3f3e7e0bfc70dfffccd5400000000000ffffff873fff9fffffffffffffc001fff00003c0fc0001f82
  | 5, 15 => 0xfffffffffc399fffffffffffffffc1ffffff83ff00ff01ffcfffffffff3355fffffffffffffc70d99accd57ffffcbd796bffffffffffffffffffffffe0bfffffffffffffffffffffffcfcfcf7ffbffdfffbfffffffec03fc1e00fffe3ffe0ffe1ffe
  | 6, 0 => 0xff000033340ffc03fc065a3fc00001f000003f03000007dfffffe66b3355ffffffff8003f3f3df9efcf7400000000000e0e0c7ff3c399fe3fbcf9ffcc73fcd99accd57ff19ffd796bffe0c7fffff9fffffffffffffffffe01f00f8400000000000
  | 6, 1 => 0x1c0007febfc1ef1bf7f3e7fafffffffffffffff8feffffff3ffffffffffffff03f00007e0803801fe0ffe7bf8fcfff9ff2fffffe66bfff5fffffffffffffffffffaffd7ffffffffffebffff07fffffe0000000000003fffffffffffffff19ffd7fff
  | 6, 2 => 0xe300000cca03e400d001a53fc001ffff0063fffff0e1ffffffff8003fc00fffffffffe0000001fe000003fffc0001ffeff1c37fffff5ffffffffffffffffffffffffffffffffff96bffffffffffffffffffcf9ffff83ff1e1cfffe7ff00ff01ffc
  | 6, 3 => 0xff00000000000000000000003fc001fffcc053ffffc8d1fffffff07ffffffefffffffe7ffc73fcd99afffd7ff00ff01ffcfffffff800000fffffffffe0803fc0000f0e03ff00ff01e70ffffffffffffffff8bff9fffffffffffffff83fffffffffff
  | 6, 4 => 0xfffcf7ffff3ddfffffefdfffc7070dffaffd7fc0fcfcf9f8200e000003c38000000000000383831f9cfce7738fafbf7f73fffffffffffffffffff3e7fff8c00066500000f9e60000694fffffffffffffc18032c065a003fc0000ff003ff00ff01f80
  | 6, 5 => 0x1980cc0a30390d0a1a0073fcd99afffd70619cbd796b001c07f83ff5ef1bf3ffe7fab83831e1cf0e640000c3c7863fffffe66b3355c18672f5e5afffffffffffffffffcfff9ffefffffff83fc1e000000000003ffffffffffffffffffffffff
  | 6, 6 => 0xff0007f83fc1effffff3e7e0bfc001fffff0780000000000000e000003ff80fe003fc07fc3fffffffffffff0018c8d190200ff00000000000000000000383ff1e1cf0e67ffe2ffe7e731c1c300680341018040c181a7fffffffcffe7fffffffffff3
  | 6, 7 => 0xffffffffffc1efffffffffffc7070dffaccd57c6fdcbd7febfcfcf7e7bf3dd0e38bcf9f9cc03fc1fe0fff83fffcff01ffe00ff06603fff4ffc63ff47ff873fcdffaffffffffdffffffffffffe6033014ffffffffe40bfc001fffff07bc0fcfcf9f82
  | 6, 8 => 0x380001e1c0000000000000000ff1c37fff3355c18672f5e5affffffffffffffffffffffe73fffffe6680000ffffffffe5afffffffe0ff07bfffffffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92ff02abfffe0ffd03fc07ff1b5b7f550aa87fdafffffea23b69206afd55e0ffdad450ffff93935410a08657aebf3e6a23b69206afd55e0ffdad450fffdb5b7f550aa87fdafffffea2380e402833c3805e903cc079c3ffffffffffffea594aebd5dc
  | 0, 1 => 0x4949ad502a81ef43f3f3e280bfe481fff55783ffff5143fff2424540420211428af0f1a08d2526bfe0ff07bd0fcfcf9f82ff9207ffd55e0ffffd450fffc90915818c0c450a2bc3c7863fffffd542aa1fa9652baf0003fe481fff55783ffff5143fff
  | 0, 2 => 0xe4e4d504282195ebafcf9a88ffe481fff55782a59400015dce4e4d7873c3995ebafcf9f9ce4a480aaf55783ff405101ffce4800504000005ebad450a88e4bfc0aaffff83ff40ff01ffc6d6dfd542aa1ff6bfffffa88cf0f1d99accd570e3bcbd796b
  | 0, 3 => 0xe4e4d7873c3995ebafcf9f9ccf0f1d110888570e3bcbd6823b6ff56afffff1ffdafff1fffffffff550aa87ffffffffea236d6dfffc3fe1ff6bffffffe8db5b7f550aa87fdafffffea233c3c744422215c38ef2f5a08d2526b540aa07bd0fcfcf8a02
  | 0, 4 => 0xbe9206efd55e0ffded450fffdb5b7fff8ffc7fdafffffffe34949ad502a81ef43f3f3e280a93915a1cf0e457a6bf3c7e73e4800787141805ebad450f9cdb5b7fff8ffc7fdafffffffe392ff02abfffe0ffd03fc07ff3fffff550aa87ffffffffea23
  | 0, 5 => 0xff9207ffd55e0ffffd450fffe4a480aaf55780250000015dc1b1b2afbd7de6a14503065773fffffffffffffafbfefffdff3c3c7666b3355810422a54520f0f1d99accd570e3bcbd796bb6ff56afffff1ffdafff1fffc91915a18f0c455a6bf3c7e63
  | 0, 6 => 0xffffffffffffffffffffffffe4bfc0aaffff83ff40ff01ffc92ff02abfffe0ffd03fc07ff3ffffffffffffea594aebd5dcff92055400000ffffd450a88c6c6ca1e30f19a85140c1818cb6b652afd57e10bc0c0c1d7f400000aaf557815a6b5143fff
  | 0, 7 => 0x404087803c018543a3c38780b93935e1cf0e657aebf3e7e73fff6d7fffd7f9fffffcf9fffff3f3d510a88777efbfbf6a2389e42ad33c3865e953cc679c000000000000015a6b5142a23c3c389994ccaa3c710d0a1a53fffff550aa87ffffffffea23
  | 0, 8 => 0x92ff02abfffe0ffd03fc07ff001b7e000aa87c0000aebc0001b1b2ad316986a14503065140f0f1d99accd570e3bcbd796bfc9007e7951c0dfbed450fdeedad9401f00f842f03030607d6d00fd540001f002fc03f800fb7b7f550aa87ffafffffea23
  | 0, 9 => 0x929202abd55e0ffd014407ff12526bf40fa07bd0fcfcf9e02121202abd55e0014000005770b0b1d110888570a3bcbd68233f3f7efff7ff7e3cff3f7f7fc90915a18d0c455a6bd3c7e63e4e4d7873c399082028a9514000000aaf55780000000015dc
  | 0, 10 => 0x6464d7863c31956bafcf9f98e4a480aaf55783ff405101ffcfffffd542aa1fffffffffa88db5b7f550aa87c00bfaefe003e4e4d7843c2195ebafcf9f88d2526b540aa07bd0d4fcb8a00ff9207ffd55e0ffffd450fffe4bfc0aaffff83f540fe01fdc
  | 0, 11 => 0x4949aff83fc1ef43f3f3e7e0bb7b7f550aa87ffafffffea234949aff83fc1ef43f3f3e7e0a4bfc0000aa803ff40ff00a2092be02abf77e0ffd036c07ff24bfc0aaffff82a500ae015dc3c3c7666b3355c38ef2f5e5af92915e1cd0e457aebd3c7e73
  | 0, 12 => 0x4949af703b81ef43f3f3e6c08f0f1d99accd570e3bcbd796be4e4d7873c3995ebafcf9f9cdf5f7f550aa87fdefffffea232c2c766633315c28ef2f5e58d91935c18e0c655aebf3e7a632c2c766633315c28ef2f5e58d91935410a08655aebf3e6a23
  | 0, 13 => 0x2abd55e00000000057712526b540aa07bd0fcfcf8a02e4a45787343915ebaf4f1f9ccf040199a445030e3b414396bededffff3ff9ffebfffffffcffffff550aa87fffd4ffbca20fffffffffffffffffffffffff93935410a08642080a2a4000
  | 0, 14 => 0x92f602abfd7e0ffd03cc07ff0f0d1599ac4d470e3bc3c796b1b76d078e9679a14528a90633ffffffffffffffffffffffff0808266033014c00e3234640a4bfc0aaffff83f540fe01fdc8a8a2661730b4c84e3234645890915818c0c450a2bc3c7863
  | 0, 15 => 0xc0c081810c0881c300c081840f0f1d99accd570e3bcbd796b4949aff83fc1ee02f3b3e760944f22ccaccd2b0e84cb29968fffffd542aa1fffffffffa88c91915010a08455a6bf3c6a2392ff02abfffe0ffd03fc07ff090915810c08450a2bc3c7823
  | 1, 0 => 0xffffffffffffffffffffffffffe481fff55782a59400015dcffffffffffffffff53fef7ff0f0f1d99accd570e3bcbd796bdbdba9f9cfceebd750f0e1e7191935e10f08655aebf3e7e234949afd03e81ef43f3f3e78092526bfe0ff07bd0fcfcf9f82
  | 1, 1 => 0x2abd55e00000000057712526bfe0ff07bd0fcfcf9f82ffffffffffffffff53fef7ff293915a1cf0e457a6bf3c7e73e4e407873c3805ebafcd0f9cd2526bf40fa07bd0fcfcf9e023c3c764632315c38ef2f5e18ffe481fff55783ffff5143fff
  | 1, 2 => 0x3f3f7e7ef3f77e3cff3f7e7bd2526bfe0ff07bd0fcfcf9f823c3c7666b3355c38ef2f5e5ac91915a10f08455a6bf3c7e233f3f7c7ce3e77e3cff3f7a6bcb0b1d990cc8570a3bcbd79233f3f7c5422a17e3cff3f7a08fda481ebf55783ffeb5143fff
  | 1, 3 => 0x6d00fd540001f56b5146f28812526b54faa7fbd0fcfcf8a5e1b1b287bc3de6a14503060770f0d15110808470e3bc3c6823e4e4d7873c3995ebafcf9f9cf93935e1cf0e657aebf3e7e7392ff00002aa00ffd03fc02883ffffffffffffea594aebd5dc
  | 1, 4 => 0x34345626b1351c38af0f1e5acf0f1d99accd570e3bcbd796bf6ffd7afffff9fffafff9ffff0f0e2eef777a8f1c434297dc242456aff57f1428af0f1f7fffffc1ffffff83ffffff43fff6d6dfffe3ff1ff6bfffffff8db5b7fff8ffc7fdafffffffe3
  | 1, 5 => 0x1b1b2878c3c66a14503060630f0f1dbbfddfd70e3bcbd7dffdb9ba979c3ceea965030e0670f0f1d33599ad70e3bcbd6cb792ff02abfffe0fd503f807f7000000aaf557815a6b5143fff244952ac3fc01f410ff01fe04f0f1d990cc8570e3bcbd7923
  | 1, 6 => 0x4949aff83fc1ef43f3f3e7e0801b7eaafffffc0000aebd5dc7d7dfd542aa1fe3affbffa08db5b7fd58eac7fdaffffffa63ffbe77fff77f5fffff6f5fffffffff550aa87ffffffffea23e4e4d706383195ebafcf9e98cd0f15010888470e2bcbc6823
  | 1, 7 => 0x2c2c764632315c28ef2f5e18edad9423f11f842f0303064fd92fffaabfffffffd03fef7ff2fa481bbf55783ff7b5143fff4949af503a81ef43f3f3e6809b403f5500007c00bf00fe003e4892f87169865ebad756f9cf93935e1cf0e657aebf3e7e73
  | 1, 8 => 0x2c2c744422215c28ef2f5a08d24915fe055807d0fc5245f82103c0222b3340c38032c065a3fe48155000003ffff5142a233c3c7666b3355951426a54d20f0f1d1928c9570e3bcbd692b4949afd03e81ef43f3f3e780a4bd80aaff5f83ff40f301ffc
  | 1, 9 => 0x80e40000282005e903cc02883da481ebf55783ffeb5143fff343c5626b3351c38af2f1e5aefbfddbbffffd7ff7bffd7fff92b602abf57e0ffd034c07ff0f0f1d110888570e3bcbd6823b6b65007c03e10bc0c0c181f64af80aafddf83ff40db01ffc
  | 1, 10 => 0x3c3c7666b3355c38ef2f5e5ad494a1e03f01e155e8f0e1e0e084926e83fc14f41e3f347e0b92915e1cd0e457aebd3c7e73ffffffffffffffff53fef7ff0f0d1599ac4d470e3bc3c796ba4e45404282115e9afcf1a88fdbff5ebffffe7ffebffe7fff
  | 1, 11 => 0xffffffffffffffffffffffffffe481fff55783ffff5143fffdbdbabfbdfdeebd750f0e5f7001b7e000aa87d5a6bfffea23dbdba9500a80ebd750f0e080393935e1cf0e642080a2a545092db02abffde0ffd03f407ff3ffffffffffffea594aebd5dc
  | 1, 12 => 0x27275e1e70f3362cbf1f3e39db40015500000000bf0042003006df8002aa1f00002baf000001b7eaafffffc0000aebd5dcc0c08100080081c300c08080000000000000015a6b5142a23ededffff3ff9fa8252baf57424bfc0aaffff82a52bae435df
  | 1, 13 => 0x6d6d05542aa00002feb90800f93935e1cf0e657aebf3e7e73e4e4d7affd7f95ebafcf9ffff939354b3a59e57aebf3e6bafb6b6502fc17e10bc0c0c187f7da481ebf55783ffeb5143fffc0c083831c1881c300c0859406c6ca1e30f19bdf7f5d5abaf
  | 1, 14 => 0x1b7ff878ebe7fa1452baf06324a480aaf55783ff6b5143fff4949aff83fc1ea2a5eb6ed68401b7e000aa87c0000aebc0003c3c7666b3355c38ef2f5e5add86f54b30f1e685ab0ce618f92db02abffde0ffd03f407ff3ffdb5ffff5fe7fffff3e7fff
  | 1, 15 => 0xfffffffffffffebeffbfff7fcf0d1599ac4d470e3bc3c796bfffffd542aa1fa9652baf0001f5f7fffaffd7fdefffffffeb92ff02abfffe0ffd03fc07ff292915a1cd0e457a6bd3c7e73c3c389994ccaa3c710d0a1a50d0f1589accd470e2bcbc796b
  | 2, 0 => 0x4949afd03e81ef43f3f3e78092526bfe0ff07bd0fcfcf9f82e4a45504202115ebaf4f1a88db403ffff557fc00bf00ff5dffcfcf766bb35ddfbefefdedae4a4beaaf557ffff4051bdffc828202abd55e00840000057706c6ca1400a01a85140c18000
  | 2, 1 => 0x3c518e669994ac38ed95ae5ad2526bfe0ff07bd0d4fcb9f80c3c389100880a3c710d0a08030f0e266f337a8f1c434286dc006df8002aa1f569affffa88d2526bfe0ff07bd0fcfcf9f8292f602abfd7e0ffd03cc07ff048480aaf55780050000015dc
  | 2, 2 => 0xffdbafffffdfeffffff7efffd24001fe055003d0fc5041f82fff607fffd7e0fffffcd0ffff93935e1cf0e657aebf3e7e73ff92ffffd55ffffffd47fffffffffffffffffff5fcfefdfde4949aff83fc1ea0252b2e5603ffffffffffffffffffffffff
  | 2, 3 => 0xffffffffffffffffffffffffd2526bfefff7fbd0fcfcf9fde3c7d76ec3fe15f79efff5fe8ffffff550aa87ffffffffea23dbffaffbffffeffff3ffe7ff801240aa0ff003d040fc01f80e4e4d7873c3995ebafcf9f9cffffffff0ff87ffffffffffa3
  | 2, 4 => 0x242c760632315428af2f5e18cf0f1dbbfddfd70e3bcbd7dff1b1b2878c3c66a14503060632f3f1db9efcf577e7bfbd7f7b096df8502aa1f00052baf0003f3f3df9efcf777efbfbf7f7bdbffad502aa1effff3ffe2888f0f1d99fccfd70e3bcbd797f
  | 2, 5 => 0xe4e4d7a7bd3d95ebafcf9fdeffffc1550aa803ffffff42a23ffffffffffffffff53fef7ff393935ebff5fe57aebf3e7fff92ff02abfffe0ffd03fc07ff090915a1cd0e450a2bc3c7c73e4e4d7873c3995ebafcf9f9cfffffffffffffffffffffffff
  | 2, 6 => 0xffffffd73eb9ffffffffff9cc6c6ca1e30f19a85140c1818cf6ffd7afffff9fffafff9fffd2526bfe0ff07bd0d4fcb9f80fffffffffffffa9652baf577000000000000015a6b5142a233f3f7e76b3b57e3cff3f7e5ae4bd80aaff5f83ff40f301ffc
  | 2, 7 => 0xb6b65007c03e10bc0c0c181f52526bfe0ff07bd0d4fcb9f806d49fffc3fc1ff43fff3ffe0d2402b5400007800bc00f8002ededffd73eb9ffebffffff9cc606081820c112041008101083c7d76eebff55f79efff5ffafb7b7fffcffe7ffaffffffff3
  | 2, 8 => 0xfdfdfd542aa1fffbfffffa88e4bffeaaffffffff40ffbdffce4e4d7873c3995ebafcf9f9cffffff550aa87ff5fcfefca02b6b65004002010bc0c0c1808793b7fe1cfae7d7aebffffe730064d00028219000028a90001b403f5500007c00bf00fe003
  | 2, 9 => 0xffffff76bbb5fffffffffedaffffff5f3af9fffffffffebafff9b2fffd7de6ffffd756fffdf5f7fff0ff87f8ebfefffda392ff52abfffe1ffd03fc17ff1f5f7fffaffd7f8ebfefffdebff9207fc15400ffffd450fe8fffffffffffffffffffffffff
  | 2, 10 => 0xbeff06effffe0ffdeffd0fffe4bfc0aaffff83ff40ff01ffc006df8002aa1f00002baf0003fe481fff55783ffff5143fff6d24fd540021f002fc0bf800cfcf9d9fbcddd78f3fcbd79effffffffffffffa9652baf577393935e1cf0e6570e8f2e5e52
  | 2, 11 => 0x2abd55e000000000577101021400a006150e8f0e0a02121b0028c3c60a1400300063125b7ffe0ff87fd0fcfefdf820049a8002a81e00002b2e00016566bfeaff57bdefcfdf9feab6b65607f03f14bcaf0f1e1fc48480003001800500000000c
  | 2, 12 => 0x4949aff83fc1ef43f3f3e7e092526bfe0ff07bdafffdfbfa30000000000000541a1410280b93935e10f08657aebf3e7e23ffdbad542a81effffff7ea88c00000aac55600000000015d082820001400a0084000000053fe4bffff557ffffff51fffff
  | 2, 13 => 0x7f1bfd7cc3c7fa16fc33f863edad9401f00f842f03030607d3c3c7666b3355d79ef6f5edac00000000000010a2b4142823e4e4d78f7c7b95ebafcf9fbdc90915818c0c450a2bc3c7863006df8002aa1f00002baf00030f0a0665312a0f1c43020694
  | 2, 14 => 0xe4e4d7affd7f95ebafcf9fffe4bff4aaffffe7ff40ffa5ffc0303081840c222041010202130f0e266033028f1c434286806d00fd540001f002fc03f800ffe481fff55783ffff5143fffe4e4d504282195ebafcf9a88c2424a1e00f01a80140c18180
  | 2, 15 => 0x4188000880a0000090a00012526bfe0ff07bdafffdfbfa3ffffff563ab1fffffffffe98d6d6ebfe3ff1fbd5fcfcf9f8e5b5baff8ffc7ea1652b2e563393935e1cf0e657aebf3e7e73e4e4d7843c2195ebafcf9f88c0000000000000002b0042003
  | 3, 0 => 0xfffffffffffffffffffffffff93935e1cf0e657aebf3e7e73bebe76eff77f5ffdef6f5fffc4040088a445030e004101968006d70002aa1500002ba500036f6ebfefff7fbfffcfdf9ffe000002a815400f41014007e030f0e2665332a8f1c43428694
  | 3, 1 => 0xfffffd542aa1fffffffffa88edad9401f00f842f03030607dfffffd542aa1fffffffffa88fffffff5cfae7fffffffffe736d00ad540001e002fc03e800cf4f5f9facfd5f8e3fcfdf9eb12120000c00600140000000324bfc0aaffff83ff40ff01ffc
  | 3, 2 => 0xffdbafffffdfeffffff7effffffffffffffffea594aebd5dcff9207ffd55e0ffffd450fffc00000aaf55780000000015dc1b1b2878c3c66a145030606324bfc0aaffff83ff40ff01ffcfffffffffffffebeffbfff7ff93935e1cf0e657aebf3e7e73
  | 3, 3 => 0xe4e4d706383195ebafcf9e98db403f5500007c0abf01fe023e4e4d7873c3995ebafcf9f9cf6ffebfefffffaa594aeb95dc92920001c00e0094000000070fcfdf9fbcfddf8f3fcfdf9ef929202abd55e0ffd014407ff3ff6ebfffff7fbfffffdfbfff
  | 3, 4 => 0xe4e4d7873c3995ebafcf9f9cc000000000000050401000200fffffffffffffa9652baf5773fe481fff55783ffff5143fffff9207ffd55e0ffffd450fffffef81fffddf83ffffdb43fff24245626b1351428af0f1e5ac00000aaf55780000000015dc
  | 3, 5 => 0x2abd55e0000000005773fe481fff55783ffff5143fff92ff02abfffe0ffd03fc07ff00024a0000a01800000c18000fffffd542aa1fffffffffa88ffe481fff55783ffff5143ffffffffd542aa1fffffffffa88c01b7e000aa87c0000aebc000
  | 3, 6 => 0xdbffaffbffffefd7f3fbe7f7bfa481fbf55783fffb5143fffe4e4d7873c3995ebafcf9f9cc6c6ca1e30f19bdf7f5d5abafededfffc3fe1ffebffffffe8c00000000000015a6b5142a23ededfffc3fe1ffebffffffe8f93935e1cf0e657aebf3e7e73
  | 3, 7 => 0x3fe481fff55783ffff5143fffe4edff873eb9f5ebafffff9cfffffffffffffffffffffffff929202abd55e0ffdad450ffff93935410a08657aebf3e6a23ff9207ffd55e0ffffd450fffdb403ffff557fc00bf00ff5df
  | 3, 8 => 0x1b1b2878c3c66a14503060633dbdb5ebff5fe7ffebf3e7fffff928fffd55eaffffd45afffc0000000000000000000000009bff2afbfffe6ffd53fc67ff3fffff550aa87fafbfeffe8234949affb3fd9ef43f3f3e7f48f0f1d9bbcddd70e3bcbd79ef
  | 3, 9 => 0xfffffd54eaa7fffffffffa8bfffffffffffffff5d4febdfdc92ff02abfffe0ffdaffd0fffe02000a0c506017a405101e70246d56ae3ff11f69afff1ff8fffffffffffffea594aebd5dc3c3c76eeb7755f79ef6f5ffaf9b9b5e1df0ee57bebf3e7e77
  | 3, 10 => 0x107d02aabff40f7903fc07fa12526bfe3ff1fbd0fcfcf9f8e3c3c744422215c38ef2f5a08f93935e1cf0e657aebf3e7e7392ff72abffff5ffd03fe57ff30f0e2665332a8f1c434286941b120078c1460a14500000633fffff550aa87ffffffffea23
  | 3, 11 => 0x3ff6c1fffff783fffffd43fffff9207ffd55e0ffffd450fffd05b7e440aa87c0084aebc00092ff8aabfffeaffd03fca7ff001b40000aa8000000ae00000ffbe77fff77f5fffff6f5fffc00000aa05500000000001580
  | 3, 12 => 0xb6b65007c03e10bc000c101f1b401d5500005400bf00d6003ed8007ff15580febfd450ffccf0f1d99accd570e3bcbd796bfffffd542aa1fffffffffa88efbfdd110aa857ff7bffd6a233c3c76e7b73d5c38ef2f5f5ee4bfc0aaffff83ff40ff01ffc
  | 3, 13 => 0xc3c389994ccaa3c710d0a1a51b403f5500007c00bf00fe0034949affbffdfef43f3f3e7f780091400000804000002040002424560630311569af4f1e98d91935e18f0c650aabe3e7c6392ffaaabffffeffd03fee7ff3ffdb5ffff5fe7fffff3e7fff
  | 3, 14 => 0x4949aff83fc1ef43f3f3e7e086c6881e30d1928514081018ce4e4d7873c3995eb03ce979c3ffffffffffffea594aebd5dc1b1b2878c3c66a1450306063090915818c0c450a2bc3c7863fffffd542aa1fffffffffa88fffffffffffffffffffffffff
  | 3, 15 => 0x92db02abffde0fd503f007f73b793ff5cf0e7d7afff3ffe73fffffffffffffa9652baf57724b6c0aafff783ff40fd01ffc92fe02abff7e0ffd03ec07ff24bfc0aaffff83f540fe01fdc3c3c0666b3340c38ef2d0e5ae4bfc0aaffff83ff40ff01ffc
  | 4, 0 => 0x3c3c744422215c38ef2f5a08f93021e1cf06617aebf1e3e73ff9207ffd55e0ffffd450fffffffffffffffffafbfefffdffffff07fffffe0ffffffd0ffff93935e1cf0e657aebf3e7e73e4e4d7af3d7995ebafcf9ffce4bfc0aaffff83ff40ff01ffc
  | 4, 1 => 0x92ff02abfffe0ffd03fc07ff090915818c0c450a2bc3c78630000028314180000000005143ffdb5ffff5fe6a594a2a55dc1a1b2068c3c64a14403040631b5b7fff8ffc7f8abfefffde3e4e4d7873c3995ebafcf9f9cd900354100006400ab00e6003
  | 4, 2 => 0x4949aff83fc1ef43f3f3e7e0921229f80fc07350f8f8f1f024949aff83fc1ef43fff3efe0efaf9dbbfddfd7af3bcbd7dff6d00fd540001f56bfd47fa88edad9401c00e042f0303060717d7dfffebff5fa1252baf5723ffffffffffffea594aebd5dc
  | 4, 3 => 0x569ad450a88ffe481fff55783ffff5143fffb6b65007c03e10bc0c0c181f7ffdb5ffff5fe7fffff3e7fff4949affbffdfef43f3f3e7f7bf3f3df1cf8e777efbfbf7e739b9b2879c3ce6a945030606739f9f7e7df3eedfbeff7efef7
  | 4, 4 => 0x3c01e0000000000173fe481fff55783ffff5143fffffffffd73eb9ffffffffff9cdf5f7fff0ff87fdefffffffa3beff76efffff5ffdefff5fffe4bffeaaffffffff40ffbdffc92ff02abfffe0ffd03fc07ff3fed95fffd5fc7ffffd3c7fff
  | 4, 5 => 0xe4e4d504282195ebafcf9a88e4a480aaf55783ff405101ffc2c24764630315428ef0f5e18e4b480aaff5783ff40f101ffcdbffaffbffffeffff3ffe7ff92526bfe0ff07bd0fcfcf9f82ff9207ffd55e0ffffd450fffe0a0800050028071401000214
  | 4, 6 => 0x7d7dff76bbb5ff7bfffffedafffffffffffffea594aebd5dcfffffffffffffffffffffffffffffff5cfae7ea594aebd4501b5ba878cbc6ea1450b0e063393935c18e0c657aebf3e7a63e4e4d706383195ebafcf9e98ffe481fff55783ffff5143fff
  | 4, 7 => 0xffffffd73eb9ffffffffff9cc00000aaa55500000000015c83c3c76eff77f5c38ef2f5f7fc2400a140000180014001800092ff02abfffe0ffd03fc07ff3fe481f5c50603ffff5143e7300000222911400000000045206c6ca1e30f19a85140c1818c
  | 4, 8 => 0x3c7dfe66bbb5fc38efbffe5ac6c6ca3e71f39a85140c1859cb6b65007c03e10bc0c0c181f7fffff550aa87ffffffffea231919287883c46a1050306062393915e1cf0e457aebf3c7e73929202abd55e0fd5014007f716c6ea5e30f1ba85940c3818c
  | 4, 9 => 0xfffffd542aa1fffffffffa88f93935e1ff0fe57aebf3e7e7fffffffffffffffd7f3fbf7f792526bfefff7fbd0fcfcf9fdeffffffd43ea1ffffffffff88fffffffffffffff5fcfefdfdeb6b65006803410bc0c0c181a7fe48bfff5579bffff515bfff
  | 4, 10 => 0x929b02abd7de0ffd017407ff393935e1cf0e657aebf3e7e733e3f766ef3f75e3cef3f5e7bfffffffffffffffffffffffffe4e4d7873c3995ebafcf9f9cdf1f3df9afcd775efbfbf7f6b002c700022215000022a500024bfc0aaffff83ff40ff01ffc
  | 4, 11 => 0xc2c381894cca83c700d081a5393977e1cf2e6d7aebf7efe733c3c76eeb7755c38ef2f5f7af93935e1cf0e657aebf3e7e730000f8000001f0000002f0003ffffffffffffea594aebd5dc4949ad502a81ef43f3f3e280b93935e18f0c657aebf3e7e63
  | 4, 12 => 0x92be02abf77e0ffd036c07ff393935e1cf0e657aebf3e7e73fffffffffffffa96febbfd77db403f5500007c009400bc000e4e4d7843c2195ebafcf9f88c000002251128000000000494dbdbaffbffdfefd7f3f3e7f7bf2f1df9edcf577efbdbd7f7b
  | 4, 13 => 0x4949affabfd5ef43f3f3e7f2a4bfc0aaffff83ff6bff43fff000000000000056901440288393935ebff5fe57aebf3e7ffffffffd556aabfffffffffa8de4bfc0aaffff83ff40ff01ffc92ff02abfffe0ffd03fc07ff0f1f7f99aeed7f0e3befff96b
  | 4, 14 => 0x7d1007fe95540f7bfd450ffaf93935e1cf0e657aebf3e7e7392ff02abfffe0ffd03fc07ff3fffff550aa87ffffffffea23fffffd542aa1fffffffffa88e4a48000000003ff405100a20fffffd542aa1fffffffffa88f03921e0cf0e617ae8f3e1e72
  | 4, 15 => 0xfffffd542aa1fffffffffa88cf0f1dbbfddfd70e3bcbd7dff92ff2aabfffe6ffd03fc67ff30e0a2445002a8218400280143c3c7666b3355c38ef2f5e5acf0f1d99accd570e3bcbd796b24005004000010000c0018007ffffffffffffffffffffffff
  | 5, 0 => 0x4949aff83fc1ef43f3f3e7e0a4bfc0aaffff83ff43ff03ffdc3c389994ccaa3c710d0a1a524a680aafdd783ff40d901ffca4e45606383115e9afcf1e98fdbdb5ebff5fe7ffebf3e7fff006dd0002aa1900002ba90000f0f1d99accd570e3bcbd796b
  | 5, 1 => 0xe4e4d7873c3995ebafcf9f9cffe481dda44503ffff5143b6bff9207ffd55e0ffffd450fffcf4f1f9daccd5f0e3fcbdf96bff9207ffd55e0ffffd450fffd90915e18d0c455aebd3c7e6392ff02abfffe0ffd03fc07ff3ffffffffffffea594aebd5dc
  | 5, 2 => 0xffffffffffffffff53fef7ff3ffffffffffffea594aebd5dce5e4df973c39b5ebbfcfbf9cfffffffffffffea594aebd5dcffffffffffffffff53fef7ff24a480aaf55782a50000015dcc3c389910c88a3c710d0a1841b403f5500007c00bf00fe003
  | 5, 3 => 0x6d00fd540001f002fc03f800c00000000000000a030102021e4a45706303115ebaf4f1e98e4bfc0aaffff83ff40ff01ffcffff07fffffe0ffffffd0fffc90915818c0c450a2bc3c78636d00fd540001f002fc03f800c6c6ca1c20e11a85140c18108
  | 5, 4 => 0x3c3c7666b3355c38ef2f5e5af93935c10e08657aebf3e7a234949aff83fc1ef43f3f3e7e0bffffffffffffea594aebd5dcc1c189990cc8a3c310d0a1a4393935e1cf0e657aebf3e7e731b1b2878c3c66a145030606324bfc0aaffff83ff40ff01ffc
  | 5, 5 => 0xf8f9d99bccdd70f3bcbd796fffbe77fff77f5fffff6f5fffdb40355500006400bf00e600300000028c14600000000006324bfc0aaffff83ff40ff01ffce4e4d7873c3995ebafcf9f9ce43f00a8efcf037e40fb01f78
  | 5, 6 => 0x569ad450a88c01b7e000aa87c0000aebc0006d00fd540001f002fc03f800f93935e1cf0e657aebf3e7e73f6ff07affffe0fffaffd0ffffffffff5cfae7fffffffffe7392ff02abfffe0ffd03fc07ff3fef9d55088857ffffdbd6a23
  | 5, 7 => 0x92ff02abfffe0ffd03fc07ff3fffff550aa87ffffffffea236d00fd540001f002fc03f800c01b7e000aa87c0000aebc0006d09fd540281f002fc33f800ffffff550aa87ffffffffea23fffffffffffffa9652baf5773fe481fff55783ffff5143fff
  | 5, 8 => 0x3c7d74442aa15f79efff5a88c6c6ca1e30f19a85140c1818c7d3cff76b335fc3aff2ffe5acb001d11000054003b00d60030000000000000569ad450a88d2526bfe5ff2fbd0fcfcf9f96410089100000a0021000a0001b507f5502207c00bf24fe003
  | 5, 9 => 0x4949ad502a81ef43f3f3e2808f0f1d99accd570e3bcbd796bffff07fffffe0ffffffd0fffcf0f1d110888570e3bcbd68231b1b287803c06a145030606024bfc0aaffff83ff40ff01ffc000002abd55e0000000005773dbff5410aa867ffebffe6a23
  | 5, 10 => 0x6df8002aa1f00002baf000000000000000015a6b5142a23fff6d55428219fffffcf9a88cf0f5f99aced5f0e3bcfdf96b00000000000000000000000030f0e2665332a8f1c434286944949ad782bc1ef43f3f3e2e0bfe481fff55783afbf4143dff
  | 5, 11 => 0xfffffff7bfbdffffffffffdeff3d35f9ef4f677efbf3e7f7bfffffffffffffffffffffffff93b75ebcffe67faebffe7ff3f4fcd7a7bf3d9dfbafef9fdeffffffddaeed7ea594aebd1486d00fd540001f002f003f000bffffffffffffea594aebd5dc
  | 5, 12 => 0xffff77ffffff5fffffff5fffffffffffffffffffffffffffffff6d7d73c399fffffcf9f9cf0f0e2665332a8a1842428494beff76efffff5a9442ba55773dbff5ebffffe6a580aea55dcffffd7ffffff9fffffff9ffffb7b7fffcffe7ff0fcfefdfd2
  | 5, 13 => 0xff9207ffd55e0fff514407ff3ffffffffffffffffffffffffdbffaffbffffefff53fee7ff24ad8000f00f802f00030007cfefff7efffffdfffefffdfffe4bfc0aaffff83af00ef01dfcdbffaff83fe1effff3ffe7e8bb726bffcff67bfafffdfbff3
  | 5, 14 => 0xa4a45007003810a80c0c181c7fffffddaeed7fffffffffb6bfcfcf7e7bf3ddcbaefafdf5effffffffffffffffffffffffffffffffc3fe1ffd7f3fbf7e0bfef9dfffddfd6a5948a955dcffffffffffffffffffffffffffe481fff55783f5fc5041fde
  | 5, 15 => 0xffffffffffffffffffffffffffffc1ffffff83ffd4ff01ffcffffffffffffffffffffffffffef9dddaccd57ffffdbd7b6bffffffffffffffffffffffffffffffffffffffffffffffffffdfdffffbffdfffbfffffffef4bfe1eaffffe3ffe8ffe1ffe
  | 6, 0 => 0x92ff0222bbb40ffd03fc06da2da48001f007802f03010207dffffff76bbb5fffffffffedaff3f3df9efcf762490aab5558ede4d7ff3d799febffcf9ffcefbfdd99aeed57ff7bffd7b6bffffffffffffffffffffffffedad9401f00f842500020405c
  | 6, 1 => 0x7d59affebfd5ef7bfff7effafffffffffffffffffffffffffffffffffffffffd7f3fbf7f7b27b6bfecffe7bfafcfff9ff2ffffffffffffffffffffffffffffffffaffd7ffffffffffebffff07fffffe0a9652b805773ffffffffffffffffffffffff
  | 6, 2 => 0x82c300894cca03c500d001a53ff4a1ffff57e3fffff1e3ffffffffffc3fe1ffffffffffe8f6e481fef55783fffc5141ffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbff5ebffffe7ffc0ffa5ffc
  | 6, 3 => 0xff92055400000a96500000003fe689fffdd7d3ffffd9d3fffffffafffffffefffffffefffefbfddbbffffd7ff50ff95ffcfffffffc3fe1ffffffffffe8e4bfc0a0cfae03ff40ff01e70fffffffffffffffffffffffffffffffffffffffffffffffff
  | 6, 4 => 0xfffef7ffff7fdfffffefdfffdf5f7fffaffd7fd4fcfefdfca80e402833c380080028805143b3b3df9cfce777afbfbf7f73fffffffffffffffffffffffff0e08066511280f1c41000694fffffffffffffebe53bef77f24bfc0aa0ff803ff40ff01fa0
  | 6, 5 => 0x414189980cc0a34310d0a1a02fbfddbbffffd7af3befd7dff597daffabff5ef7bf3ffe7fab93935e1cf0e652aabe3e7c73ffffff76bbb5febeffbffe5afffffffffffffffffcfffdffefffffffc3fe1fa9652baf5603ffffffffffffffffffffffff
  | 6, 6 => 0xffdbaffc3fc1effffff7efe8fff6ebfffff7faa594acb95dc80ed02ab3ff80fe903fc07fc3fffffffffffffa5bceefddde92ff00002aa00a9402b800003dbff5e1cfae67ffebffe7e7334345006803410380c0c181a7fffffffcffe7fffffffffff3
  | 6, 7 => 0xffffffffffffffffffffffffdf4f1dffaddd57deffdbd7febfcfcf7e7bf3dddfbefefdfdef6ffc1feffff83fffcff41ffe9aff26ebffff4ffde3ff47ffbffffffffffffffffffffffffffffff743ba1fffffffffec8fff6ebfffff7fbf5fcfcf9fde
  | 6, 8 => 0x392001e1c5060020800001450ffbe77fff77f5ebeff2f5f7ffffffffffffffffffffffffffffffff76bbb5fffffffffedaffffffff0ff87ffffffffffa3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 98 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 98 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 837 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 837 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 837 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 837 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 5
  | 6 => 80
  | 7 => 364
  | 8 => 179
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc1fd51a5c082c174abd3a3f81e84eb6d0dde8dca
  | 6, 0 => 0xc856307cc78fdccec586c632bcc8c918ba3fc92db8853f15b635ed40b165cbe1b1020753ad1398d2ac078487a87d7a1fa4690bd4a22cb02e9fc20bca9d6cb8979c445ddf9b4cf22c9535c4918dd9d1bb8c1891cf87b636a6868a9f7a830992b47e4bab647e1bd7ca7d8b5da67a8585a57a3be3f476db410673dd156973b5fd92738c7f3b6b4125646aa7ce496a9fbd8f620ae0bd60db286d5da819af5c2e1e3b5c07af175a8a387b599ba1d657ae0bc650a91a6a49e001f248f9918746cb4c1a3801eec433dd9dc832a66c68306129d22ff423bb2efbb5c02d1b1e122b2e3cc429731ec6277b6c3e21c90fe419a327f311a8a2b90a1981c005ea9c6f028efbaf
  | 6, 1 => 0xfca9a531ebddd7f9eb52050fe8600d58e733c66ce461b2ebe3d566a9d8e9f23ad887af9ed1321a7ad0707af5ce6a2ac0cd443f56cb8fef48cb3c9508c9c91773
  | 7, 0 => 0x2cdd6e902c6796e52bb7946e2ae324b12a8b648829689b0727531fb926fc55d82648ad60260f2fa523f414232398168022ccbf0422689d9620e552502095c4821f370ef21e8a14b01dd37b561d5ce7251c655f9f1ac69b8f1a7a4d4019a37236195e111b1931313f1838238b183573b716db87d516d19f1c13bb23dd12344f22122445001221086011e582e410b3a9d91002ae950fd0eae90eb4685e0eacf1130ea94ab10dcbec5d0db22c3a0d69f8b30cd142340cbe7aec0c51f0e90c49e7480ba0536c0b9cd77b0b9916730b20270b0b1de2630975d7d2091783d607c4f17b060a6a3f0562d82e04bc7839043c606d03e2c6230168b25100ddacaa002bd691
  | 7, 1 => 0x5cbea7345c35b7855b72c70959df749a59cbb91359b50b98588f44ed588dd5fc584ff6c5583bc269551c374054ce354b548979ee547ddd8e53f4d42851a4352d510572814ff74e764f73a01a4ddd2f934c76b6584c4dbb464c0a60d84bd466e34970e2f84601871a452fd3f844eab50e44a77520449cab7f421dfd1941c9edef414c2a24413e9ec740cfa0e03f2fa3903e9969a23e29e5f33d7fd1de3d79f0be3d6446dd3caadeff3c7aba583c5a87423c3132a739b588833843d31437235dc337230fee3720725736fff84635a6f5cd3575812334dbac8032f7a626327e91ab3272b1403224facd30f6cd0c2ff1a14d2fab20bf2e44bd4a2db8c1c32d2626e5
  | 7, 2 => 0x89aeb17089a81592890870db88ff2a5885d32e13846c584a846045eb84585ca1840e18d983d55b4e8146080f80cee8fd7fefb15a7f898a637e36f1407ddf8e827d6d98b07c0430ef7bfd909a7b35cfc17b31f1ee7b2df68d7ae5581c79f7875078b9629278273e627752afe97431651f723e6fcd715801f070c409cc705096566f63ad416e91b7936dc9ac696da735336d9071996d82a8a26cf6ca2c6cba44456c15e9156bdbbe3f6bc734426ba53ddb6889e073682c2ebb679e9220679d2e7c65cee4de65a07173655ad61764b2fce3642b931f640b0b2163e0daa363794d0762ccf2c461dffa8f617e618d5fd8f5d75fc444005f58cc9f5d81b6995d2738d7
  | 7, 3 => 0xb7599c14b73af671b71e0759b6b87180b590f1f0b53d267fb49679e9b404ef9ab2547671b1bad7c1b14d27d4b12b8a76b0c1209bb076beafaf18598aaf12edf9abc06816ab658904a99c75d2a8994e10a890d603a71f529ca5e09c2aa4dd9dcda454e127a2b7fc6fa20951b7a11191f4a00816c69f9aa2089ef765f29ee8402f9e57715f9bec02c39b69b2ca9b33c62d9a8f70539a3a2cdd9a1f044199e8769b98b8067498a1d40c97acbdb19757991a97457b0a9602e4ce95c5ea9c94e2ad2693eac5e8928f374990c31ddf8faa386b8f61e81d8eac1c1c8e13ba918dbee48b8d6196138cd57b3f8b7973b78b34deab8b21d3018b15cc168a702b088a6c67b3
  | 7, 4 => 0xe2e25028e1510ed0e13c4d92e0943642e08e1412df9f142bdf752a01df6afa58dedfcd84ded6b6a7debad3e1de745541de6f68a2dc5d1dd8dc1e7956db4e918ddb126aabdaf427ebdaeafa2fd8bcdf0bd81f4c62d7d4ee3dd70629ebd60f97a1d4faffb6d2fc7aced1b788efd1b7081dcff89383cfa4cb5dcf1008b0ceb9b6ddcdb430fbcd88a925cd221a8cccf611f9cb6ca610cace491fca8bab1ec952a32ec8844109c7e3b267c7aad043c62dc337c439c78cc25b691bc1816788c16ce0f6c03691f8bf42b562bebb03bdbe7db39cbe31eb63bdb64b1ebd35ff49bbec0b8abbacd4a2bad5d967baaa81e8ba8cc0ebb98de3f4b934e840b8326cf4b7a087e6
  | 7, 5 => 0xff27f417fee8281afcef2995fcd4e632fc6c8787fc3f4841fbb3eaeffb97cd91fb7b65c8f9ff19d6f905cab7f7bd783cf7aaf52ff758da70f697ab8df6819ca5f4c34a57f477ebd1f3fdbfd7f3cf99bdf3b14701f3034888f2eaf353f2cad73cf2446344f0efa983f01e2c64efe40df0eefdf988eee682d4eb5b6847ea43a18aea27aeb4e9608915e917f60fe8d49d57e888e5d8e825346ae76fbce9e5cf861ae5ba54d6e43165f4e3d1af63e2e37376
  | 8, 0 => 0x53064a725169f3c250a5f51e4999d4f8475dbbe8455186bb4518904744fac76444bce07c43007ac441063c8740fbaa5140c7e7073ff68f7c3ef803273eeef4383e95daab3d5b38783b7a38d33ad1ad2e3a93fdb63a5d6d8d375cae673674907335758c3a353ad8eb31cd2cc230290db42eaf12402dbc729b2d8692982aa02e0c29d9da5e298a64c92946da27281f543524ebbc0222a83ace227957f71dedaf2f1b5837d81b23c1681aea0a4d166637bb165c071915d5932113753dcd134c04e31203cd3d0fccaf800f1efb710e0815b50dd52f760d82bce409d68ccf07db97c805dedabf05c70dc8053879fc0449746d03b7b6530373a72900e490f200e34df1
  | 8, 1 => 0xb31d631cb2f317fab1c03c6daec60e88ae13f666ad8c860fad2b887facd12ef0ac905a35ab2c30bba787170ba58c2264a4219285a31aba409f665d639e6b37349b53d30199a889eb988a940b96d0746a95cf9faa9422854892e93b1e9222e7708e6174548c564a1f8bbd1c568a1e349e87eccaff86ca8c498552cf1785096e75847d64f584515c62833507757df89e587b9511f57b42f7367a73dcc5762e800a75835276757c98e9748f851c73ce2ab671ed8a396ffad12e6fe334a96fdeeb236992b6f7687be4eb686b79bd67fd978d6673a3f365b7cff064fe0ced62c0d36d628e8b8f6123ef4760e283725d931383599a7f12586cdc5d56f6dacc55eec6f4
  | 8, 2 => 0xff87ae4aff1600c5fbb254fcfbb07c3ff6288c93f4d53b27f4985f28f4062968f3b5d1abf27bd459f110d2ecf0cb414af08bbb4af023cf4befced22eea6b2033ea52f08fe04b7191def13f23dccf8335d9ce1a0cd8a178c2d85ec19bd7202886d5785759d5615f69d3360f72d12c9509d0a04b2cd037d80ccf539ec1ccaea0ebcb166e46caea6e3dcad798a1c8d4d1d4c6961c3bc5d12534c3c94e1ec319c056c28895cfc2838668bffa6377bf203be4bf043721beaa9bedbc493651b8d96746b8c5c946b873dd03b5f3d32a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x6110020082190403844008019082100e0104200
  | 6, 0 => 0x208200004104000082080801041000008020000400400008208000104100002082020041040400820800010010000208202003204040082080000401000020820200010400008008000104100002082000041040000800800010410100208202004104040082080000401000000820000410400008008000104101
  | 6, 1 => 0x20820200410406086410080104100002082020041040000820808010010000208202004104000082080801041010020820000410400b0801000010010000200200004104040080080001041010020820200410404008208000100100002082020041040000820808010410100208200000104000080080000c8101
  | 6, 2 => 0x2082020032040400820800010410100208200004104040082080c604020000208202c84108040082080800401000020820000410400008208080104100
  | 7, 0 => 0x40082080800000010000000200000004000000000100100002082000000000000000008000000000000000000000040000000000000000000000200000004000000080000001002002000000000000000008000000100000002000000000000000800000000000000200410404000000080000001
  | 7, 1 => 0x40000000800000000020820000000000000000080104100001902020000000400000000000000100190202001004000000000800000000000000200400400000000080000001002002000041040000820800000000000000000000000000000000800000000000000000100400000000080000001
  | 7, 2 => 0x2000000000020080001041010020820200000004000000080000001000000000000000400000008000000100000000000000040082080000000000000000200100400000000080104101000000000041040400000008000000100000002000000000000000000000010000000200000000000000080000001
  | 7, 3 => 0x40000000000000000000000000000004000000000000001000082000032040400640808000000100000002000000040000000801001000000000200000004002008000000001000000020041040400000000000000000190202004004000000000001041010020820000000004000000080000001
  | 7, 4 => 0x2004104040000000000000010000000200410400000000080000000000000000000000000000000000000000000002004104000000000000000000000000200000000000000000000001000000000000000000000008000000000000002004104000000000800000000000000200000004000000000000001
  | 7, 5 => 0x200000004000000000100100000000020000000000000008000000100080200000000000000000800c810100000000004104040000000000000010000000200000004000000000000000001902020000000400000000004010000000000000000000000000800000000020820200410400000000080000000
  | 7, 6 => 0x3204040000000000000000000000200000004000000000000001002002000000000400000008000000000000000000000040000000801001000000000000000000000000080000001002082020000000400200800000000100000002000000040000000801041010000000000320404008208000000001
  | 7, 7 => 0x2000000040080080000000000000000000000000008208000104101000000020000000400000008000000000208200000000040000000800000010000000000000004008208080000000000000020000000000000008010410000000000000000000000000000000010000000000000004008008000000001
  | 7, 8 => 0x2000000000000000800000010020020000000000000000000000000000000000000000400000000000000100000002000000000000000800000000000000200100400000000000000000000000020000000400200800000000100000002004104000000000000c81010000000200000004000000000000001
  | 7, 9 => 0x3204040000000800000010020020000000004000000080040100000000000041040400000008000000100000000000000040000000800000010000000200000004000000080000001002002000000000000000008000000100000002004104000000000000000000000000000000000000000000000001
  | 7, 10 => 0x208202004104040000000800000000019020200000004008208000000001000000020000000400000008010010000208202000000040000000801041010000000000000000000000080000001000000020000000000640808000000000000002000000000000000000000000000000000000000000000080000000
  | 7, 11 => 0x400400000000080000001002082000010040000000000000000100000000000000000000000000c8101
  | 8, 0 => 0x2000000040000000000000010000000200000000000000000000000000000000000000000000008000000100000000000000040000000800000010000000000000000000000080000000000000020000000000000000000000000000000000000000000000800000000000000000000004000000080000001
  | 8, 1 => 0x2000000000000000800000010000000000000000000000080000000000000020000000000000008000000000000002000000000000000800000000000000000000000000000000000001000000000000000000000008000000100000002000000040000000800000000000000000000004000000080000001
  | 8, 2 => 0x2000000040000000000000010000000200000004000000000000001000000020000000000000008000000100000000000000040000000000000010000000000000004000000000000000000000020000000000000008000000100000002000000000000000800000010000000000000004000000000000001
  | 8, 3 => 0x40000000800000010000000000000004000000080000000000000000000000400000000000000100000000000000040000000000000000000000200000000000000000000001000000020000000000000008000000100000002000000040000000800000000000000000000004000000080000000
  | 8, 4 => 0x2000000040000000800000000000000000000000000000000000000000000000000000000000008000000100000000000000040000000000000010000000200000004000000000000000000000020000000000000008000000000000002000000000000000800000000000000000000004000000000000000
  | 8, 5 => 0x4000000080000000000000020000000400000008000000100000000000000040000000800000000000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 650 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 650 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2314 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 2304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2314 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 (range_split z7_1408 z7_1424))))) (range_split (range_split (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568)))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)) (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 (range_split z7_1696 z7_1712)))))) (range_split (range_split (range_split (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)) (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856)))) (range_split (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920)) (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))))) (range_split (range_split (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 z7_2064)) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144)))) (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 z7_2256) (range_split z7_2272 (range_split z7_2288 z7_2304))))))))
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
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1292 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 1280 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1292 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624)))))) (range_split (range_split (range_split (range_split (range_split z8_640 z8_656) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784)))) (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))) (range_split (range_split z8_880 z8_896) (range_split z8_912 (range_split z8_928 z8_944))))) (range_split (range_split (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024))) (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104)))) (range_split (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184))) (range_split (range_split z8_1200 (range_split z8_1216 z8_1232)) (range_split z8_1248 (range_split z8_1264 z8_1280)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340245878311154871513060017507590471680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102014__k11_aux

theorem PEqualNP.Outside.V_meta_102014__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871513060017507590471680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245878311154871513060017507590471680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102014__k11_aux.upper, PEqualNP.Outside.V_meta_102014__k11_aux.lower⟩
