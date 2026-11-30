import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101146__k11_aux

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

def dom_89 : Nat := 0x30303030000000003030303
def goal_89 : Nat := 0xffffaa00ffffaa00ff000000ff000000ffffaa00ffffaa00ff000000ff000000
def roots_89 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_90 : Nat := 0x50505050000000005050505
def goal_90 : Nat := 0xffffcc00ffffcc00ff000000ff000000ffffcc00ffffcc00ff000000ff000000
def roots_90 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_102 : Nat := 0x55000000550000005500000055
def goal_102 : Nat := 0xffffffffc0c0c0c0f0f0f0f000000000ffffffffc0c0c0c0f0f0f0f000000000
def roots_102 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffffee00ffffee00ff000000ff000000ffffee00ffffee00ff000000ff000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffccc0ffffccc0ff000000ff000000ffffccc0ffffccc0ff000000ff000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0f0f0f0f000000000ffffffffffffc0c0f0f0f0f000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffccc0ccc0f0f0f0f000000000ffffffffccc0ccc0f0f0f0f000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffaa00ff000000ff000000ffffffffffffaa00ff000000ff000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffcc00ff000000ff000000ffffffffffffcc00ff000000ff000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffeec0ffffeec0ff000000ff000000ffffeec0ffffeec0ff000000ff000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffeec0eec0f0f0f0f000000000ffffffffeec0eec0f0f0f0f000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffee00ff000000ff000000ffffffffffffee00ff000000ff000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffaa00fff0f0f0ff000000ffffffffffffaa00fff0f0f0ff000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffccc0fff0f0f0ff000000ffffffffffffccc0fff0f0f0ff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffeec0fff0f0f0ff000000ffffffffffffeec0fff0f0f0ff000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_89
def pairsG : List (Nat × Nat) := [(8, 24), (9, 25), (9, 73), (16, 24), (16, 80), (17, 25), (17, 81), (64, 80), (65, 73), (65, 81), (72, 73), (72, 88)]
def r1sG : List Nat := [8, 9, 9, 16, 16, 17, 17, 64, 65, 65, 72, 72]
def r2sG : List Nat := [24, 25, 73, 24, 80, 25, 81, 80, 73, 81, 73, 88]
def mpG : Nat := 0xfff
def pool6G : List Nat := [18731447701528, 71541426034768]
def xsM : List Nat := roots_89.map (· &&& dom_89)
def goalM : Nat := goal_89 &&& dom_89
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x840898a8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c0c000300030000000000030003008080808000000000808080b0303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 90 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_89 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_89 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_89 == dom_89) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_89 goalM u ys) : RunD dom_89 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_89 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_89 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_89 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_89 roots_89 goal_89 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_89 goal_89 := by
    have h0 : isConstB dom_89 goal_89 = false := by decide +kernel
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

end S_89

theorem low_89 : Lower dom_89 roots_89 goal_89 5 := S_89.noCircuit

def isoMv_90 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_90 : Lower dom_90 roots_90 goal_90 5 :=
  lower_iso isoMv_90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89

def isoMv_102 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_102 : Lower dom_102 roots_102 goal_102 5 :=
  lower_iso isoMv_102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89

theorem low_91 : Lower dom_91 roots_91 goal_91 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a000000000a0a0a0a, 72, 73)] (by decide +kernel) (by decide +kernel) low_90

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505050500000000050505050, 66, 70)] (by decide +kernel) (by decide +kernel) low_90

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500000055000000550000, 64, 80)] (by decide +kernel) (by decide +kernel) low_102

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_121 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

def isoMv_122 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (8, 24), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 84), (21, 29), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (64, 80), (65, 73), (65, 81), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 70), (68, 84), (69, 71), (69, 77), (69, 85), (72, 73), (72, 74), (72, 88), (76, 77), (76, 78), (76, 92)]
def r1sG : List Nat := [6, 7, 8, 9, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [70, 71, 24, 25, 73, 26, 74, 27, 75, 28, 29, 77, 30, 78, 31, 79, 24, 80, 25, 81, 26, 82, 27, 83, 28, 84, 29, 85, 30, 86, 31, 87, 80, 73, 81, 70, 74, 82, 71, 75, 83, 70, 84, 71, 77, 85, 73, 74, 88, 77, 78, 92]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [25354354380824, 73766319560784, 83851808949834, 83661924210768, 24250514753816, 20939094446104]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xeecf016cccf51d64b6d73b3083d52acc755dd7703f14285820ec9bd0
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff000000000fff0fff0aaaaaaaa00000000aaaaaaaaffffaaaa00000000ffffaaaaffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccffffffff0000000000000000
  | 0, 1 => 0xffffcccc00000000ffffccccfffff0f000000000fffff0f00000ffff000000000000ffff0000000000000000ffffffff00ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xc432606b4316063216a069432166421680647316065432106
  | 7, 0, 0 => 0x4321606
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffe00ff00ffff039c6cccccd9a039c6ffffcd9a00000ffff0000fc0000000fffce3e00ff00fe03001f8f0f0f1e3fffff00000000
  | 0, 1 => 0x1f8fffff1e3e3e00fffffe03fffff0000ffff00000ffffffff03fffffff0003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffedaff55ffff279c6cccccd9ab7de7ffffdfbe92525ffff56acfd0925555fffce3e48ff00fe0348bf8f0f0f1e3fffffaaaaa953
  | 0, 1 => 0xdaffdfffff7eff3f6dfffffeaf6dada0000a95300000555556ac02f6daaaa0003
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9ed0beff
  | 6, 0 => 0xfe90c564dee9d2efdc0183aac39c23c2981c673a7043c768321c2a842c88a3222045feb608bdcc87
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x16609
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_89 roots_89 5 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 2 => checkCutEntry dom_91 roots_91 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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

namespace S_111
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (9, 73), (10, 74), (11, 75), (12, 44), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (64, 96), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 100), (69, 71), (69, 77), (69, 101), (72, 73), (72, 74), (72, 104), (76, 77), (76, 78), (76, 108)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 9, 10, 11, 12, 13, 13, 14, 14, 15, 15, 32, 32, 33, 33, 34, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [36, 37, 38, 70, 39, 71, 73, 74, 75, 44, 45, 77, 46, 78, 47, 79, 36, 96, 37, 97, 38, 98, 39, 99, 44, 104, 45, 105, 46, 106, 47, 107, 96, 73, 97, 70, 74, 98, 71, 75, 99, 70, 100, 71, 77, 101, 73, 74, 104, 77, 78, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [38514100428836, 83851808949834, 83747823559776, 46240746660132]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd027c552b1606fc2a8489e0aa3f1d6579ccc690e855ac9dc6bd4974159688df51a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0cccc0000cccc0000000000000000ffff000000000000ffff00000000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fffff0000ffff0000000000000000
  | 0, 1 => 0xffff0000ff000000ffff0000ff003333000033330000333300003333eeee0000eeee0000eeee0000eeee0000000000000000ffff0000ffffffff0000cccc0000ffff0000ccccffff0000aaaa0000ffff0000aaaa00000000ffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0xe5732065472d06547c306b547326a5472069547306473280654720665432106
  | 7, 0, 0 => 0x5473206
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe3e000000fe3f001f80000000000000ffff0000fc000ff00ffc0001f8f0f0f1bc039c6cccccd721c1ffffff01c0fffff00000000
  | 0, 1 => 0xfc000ffffffc0ffe070f0f0e43039fefcfcfdfe00000ffffffff001f8fffff1bc039c6ffffcd72fffff0000ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3e485555fe3f48bf8a0a0a1a892525ffff5617fd092ff00ffc048bf8f0f0f1bc279c6cccccd721c1b7aaaa01c0fffffaaaaa9e8
  | 0, 1 => 0xff5b7ffffffd7b74070f0f0e436fbfefcfcfdfe0000055555617daffdfffff7bfb7de7ffffdf776dada0000a9e8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa45a153
  | 6, 0 => 0xb00286749bd58270825358d18166842f39d473da2c92a790
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x36
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 72, 73)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (8, 24), (9, 25), (9, 73), (12, 28), (12, 44), (13, 29), (13, 45), (13, 77), (16, 24), (16, 80), (17, 25), (17, 81), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (32, 36), (32, 96), (33, 37), (33, 97), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 73), (72, 88), (72, 104), (76, 77), (76, 92), (76, 108)]
def r1sG : List Nat := [4, 5, 8, 9, 9, 12, 12, 13, 13, 13, 16, 16, 17, 17, 20, 20, 20, 21, 21, 21, 32, 32, 33, 33, 40, 40, 40, 41, 41, 41, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 65, 68, 68, 69, 69, 69, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [36, 37, 24, 25, 73, 28, 44, 29, 45, 77, 24, 80, 25, 81, 28, 52, 84, 29, 53, 85, 36, 96, 37, 97, 44, 56, 104, 45, 57, 105, 52, 56, 112, 53, 57, 113, 80, 96, 73, 81, 97, 84, 100, 77, 85, 101, 73, 88, 104, 77, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [23146741190680, 76042753549408, 75956719523920, 76042618872928, 22317813025048, 54053326115864, 75922494462025]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x62bf36f6
  | 6, 0 => 0xd61221bdb31c75feab927ca78b6345505ee3a7ef5c549113328aca9e159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444444444444444444444444444444473332222333322223333222233332222cc00cc00cc00cc00cc00cc00cc00cc033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033002200330022003300220033002200c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333388008800880088008800880088008800000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00cf33333333333333330303030303030308888888888888888888888888888888a2222222222222220000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4519e064351d06c4351964319b06435a906435108643517064635106
  | 7, 0, 0 => 0x4351906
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
  | 0, 0 => 0xfc631c731cc65039cff8cfff9afc0003f0003fc0000ffff000000000fc00ffc000000038000398e3e00000fc3e3ffff000000000
  | 0, 1 => 0xffff03ff003ff00000380003980000fffffffff03fffc0fffc03ffff0000fc3e3039ce38ce339a039c000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd8631c731cc656fbdffacfffbefc844bf0257fc9252ffff481434929fd20ffcac6c844ba0257bce3e02495fc3e3ffff924a92a10
  | 0, 1 => 0xb6d602df00353248443802139800006db56d5ef037bb40fda803ffffb6dffebf3279ce38ce339a279c820882210
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x29ee06f4
  | 6, 0 => 0xce189fc0c3e03a5073bf584e7330ab0913568186
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_89 roots_89 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(4, 36), (6, 38), (6, 70), (8, 24), (10, 26), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 24), (16, 80), (18, 26), (18, 82), (20, 28), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (32, 36), (32, 96), (34, 38), (34, 98), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 80), (64, 96), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100), (72, 74), (72, 88), (72, 104), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 16, 18, 18, 20, 20, 20, 22, 22, 22, 32, 32, 34, 34, 40, 40, 40, 42, 42, 42, 48, 48, 48, 50, 50, 50, 64, 64, 66, 66, 66, 66, 68, 68, 68, 72, 72, 72, 76, 76, 76]
def r2sG : List Nat := [36, 38, 70, 24, 26, 74, 28, 44, 30, 46, 78, 24, 80, 26, 82, 28, 52, 84, 30, 54, 86, 36, 96, 38, 98, 44, 56, 104, 46, 58, 106, 52, 56, 112, 54, 58, 114, 80, 96, 70, 74, 82, 98, 70, 84, 100, 74, 88, 104, 78, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [24250497519640, 44307996362276, 83657612466256, 83743646688352, 72628606477382, 22317762759192, 83743512077408, 72894891956294, 46275089813528, 72628271323210, 22042884329496, 83658083932240, 72894556411978]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 31
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xebdf7bab
  | 6, 0 => 0xeac4b3cfe0379701d6936ff5d37497c9affe837ba2731a4e9406effe8eac80a88870eb766be170976aed4a9064803cb05de93095576f6dfb5204903b4b8d86624b190a204900c2cb37c11af0365b989035b991902f2285752c0bc92f233de51b1d503e851d37a65c1c041e2e199158640794ed70055a1b150474f488
  | 7, 0 => 0xdd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451aa2731a4e77c76deb7435522360b05f564900c2cb45cf79b53b20f4e134e3af232faee1db183a16db17d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888000000000000000155555555555555540000000000000002aaaaaaaa2222222000000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555555544440000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaab55551111555511115554000155540002aaa8888aaaa8888aaaa8888aaaa8888c44444444444444444440000444400000000222200002222000022220000222200000000000000015555555555555554888888888888888888888888888888880000000555555550000000055555555
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a44444444444444455555555555555554888888888888888800000000000000044444444444444445555555555555555aaaa8888aaaa8888aaaa8888aaaa888801540154015401540154015401540156220222022202220222022202220222044444444444444444444444444444444
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155115511551155115511551155115512aaaaaaaaaaaaaaaa82828282828282855555555555544445555555555554444aaaaaaaaaaaaaaaa888888888888888955555555111111115555555511111112222222222222222220022002200220055555555555500005555555555550000
  | 0, 4 => 0x2aa82aa82aa82aa82aa82aa82aa82aa855555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x161030811980103081195600a10308141805040c2046600308124819802844c3081600a1030504980103081446600a1020503d8010e0c20466004343081198010308130660040c204b19802840c204960030812061d801030811856
  | 6, 0, 1 => 0x7040c204660040c205b1d802840c204760040c2049198010341748660040c20461d806840c148660040c205919801030895c660142840c2059810308118770130c204819800c141220660040c25c61d8008140f2066
  | 7, 0, 0 => 0x1030816d019c01030905c662840c205019c0103081187600308140819840e1081406710308140919c02840c205061200c205019da10308140677c40c205019c40c2050187710378205019c40c274140670040c205019801130c20466
  | 7, 0, 1 => 0x6040c205019c01030812466
  | 8, 0, 0 => 0x1030814066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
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
  | 0, 0 => 0x78000000000fffe00000000000780000000000001fffe000000001f801ff800fc0007e0007f8e3800001f87c70078000000000
  | 0, 1 => 0xfffe07fe007ff0079f801ff800ff87f8e7ff8c90079c001c6000ff8600e6000c90001fffffffffff8638e6398c9fffe0001fffff
  | 0, 2 => 0x1c7ffffe07838ff87fffffffffff860000000000079fffffffff0079ff19fff3603fff81fff80700000701c07360079c719c6736
  | 0, 3 => 0xfffffffe00000fc79c7f9c67fefffe0001f87c70079fffffff36ffffc719c67360079ffffc673600780700007300001ffffff800
  | 0, 4 => 0xff8007e1f87ffe381f801fffc7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24f9041104424ffff249525424b6fd2495044249245fffe902834923fa41ff958fc1097e04aff8e388492bf87c7ffff249525424
  | 0, 1 => 0xb6dc05be006a76dfbfe51ffd7cdb27fae7ff9d924f9c611c6534920400a6000810000db6adabdbdb0638e6398c96dba00016fd7c
  | 0, 2 => 0x1c77b6d407838db06fbeefbbdbdb0620842100024f9df7bdefff6dfbff59fff7e03ef681fb50072498c709c273624f9c719c6736
  | 0, 3 => 0xffffffffb56a7fcf9d7f9ceffeffff6dbffd7e7fffffffffffffffffe79de7736b6fdffffd67b724f9871146734db67ffffffbdb
  | 0, 4 => 0xff98dfebfafffebabfb6bfffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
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
  | 6 => 19
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc9dcc0d1b6213bcd9fe2d8ea7829dace77c76deb6806fd8b62e1810159c88df7556cd20e47d0e34d2cc3c1981f376cbd17bcb809154a00fa14e06d2410cc2e1b047586ce01993be90114de3f
  | 7, 0 => 0xa95904f99eb586be91edaff88a8e20286b3ea211635d6ed1407e18382ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xa0853251104ca
  | 7, 0 => 0x109119504
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 5 => checkCutEntry dom_90 roots_90 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 31 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 31 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(4, 36), (5, 37), (6, 38), (6, 70), (7, 39), (7, 71), (8, 24), (9, 25), (9, 73), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 82), (19, 27), (19, 83), (20, 28), (20, 52), (20, 84), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (32, 36), (32, 96), (33, 37), (33, 97), (34, 38), (34, 98), (35, 39), (35, 99), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (72, 73), (72, 74), (72, 88), (72, 104), (76, 77), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 20, 21, 21, 21, 22, 22, 22, 23, 23, 23, 32, 32, 33, 33, 34, 34, 35, 35, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 69, 69, 69, 69, 72, 72, 72, 72, 76, 76, 76, 76]
def r2sG : List Nat := [36, 37, 38, 70, 39, 71, 24, 25, 73, 26, 74, 27, 75, 28, 44, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 80, 25, 81, 26, 82, 27, 83, 28, 52, 84, 29, 53, 85, 30, 54, 86, 31, 55, 87, 36, 96, 37, 97, 38, 98, 39, 99, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 80, 96, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 84, 100, 71, 77, 85, 101, 73, 74, 88, 104, 77, 78, 92, 108]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [56175005949988, 75931117951049, 73887050111056, 83851808949834, 72628623189318, 75956752882256, 83747823756392, 22317779470616, 73766924198982, 25354354643996, 45136941827620, 83657629440336, 83748695990316, 76085736776800, 46240746660132, 73732431291462, 73766319560785, 83851034761289, 83851034761290]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 68
  | 7 => 510
  | 8 => 363
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcce7d17c9c65a26c1cc20c389155d9c85dd391e72d5162d6adadcca1fb8d856
  | 6, 0 => 0xf4237fe4f191c8bde732cb8ad12d4ba0cd255671cc31c48ac562eb1bc3314cd0c2c7c3d2bf6d5af3bf5600d8b96108cfb6efd8a6b3ea889db2a42e40b278fbffafbfa0e1a9a7bfd9a7c5677ea79916a49f62e841986a7122963fbbf49283665a911513b99021ed858e10c5718732e838819fcc2a7af675f56e4115bd6da94caa6ca8a16d698f0375695695cb59d4c78a591270ca57e3b19054dec3b6536ed55a4fcf5d4b4ed230724da2f98849ace6e2463bb6e34331cba43be1e4f531cce88d309969092f0debdc2d94106d2cae798e27e60e692757aaad1c542f14144f87bc13b507eb0c554e5909ec2e11099572390788f4fd04865a17043d0a48041fcc3e
  | 6, 1 => 0xf5ea1808f5b19f05f4c312b7f4a3ba93
  | 7, 0 => 0x1e6a2cb51e5468921e40eba91e0eed781d3c27601cd5ccc51c355ec21baa94c31b4ae3291a5e9e631a05dbac188bd45b1885cd54185335d2179f56e01779615f17650aec16d2a805169a057a15e1007b14eea7e713a74aa01361064e126be41311a83f7a11a7f58910e1ff4e10c61fff1092fa65107ee145106f59aa0fa5fd120f4dab8f0e150fb00daa57250d634f9d0c902a490c5d80320befe3130b37ca880a35e04f0a03363809f6888909ecdd2d09928d3a087b508f07b3f6a50781f07a06eb86ba06a874ac067e8d7004f632b004c274a2044cc764044817e303f8ce1903d1490502d6b59702c0323a02bd11b1029be8b6024d75cf01d9bbc60151c799
  | 7, 1 => 0x3ced208a3c0a1c683af7f12a3a8e268839f0b0df39ac2e7f395b1a33377e35a035ecdf8f357a787a3504a78034dbcbf634b1ebf234126f5e33dabf4633d4889233aaa62733444f00328181fc30fc9c9530ea050630c1874830b68aa3304603d92fa77c282ea2529b2e1cd4c82dfeff862dd1e7c02ce16d0d2cc663a72c5fa0942b6bd6b12b57f9062adb17f52a79db8b29ce02d529c92c4f295b615629118cb728b48a2f27daf6192773b8db274327e3272ca48627081a18265d76572637f0272634f4c42525f79c251ff9a024b4402b24226c1b23daaaca23b2d78a2337d4dd21b89a86213c928e204a2fe52040fe80202744752014f6c61fb278471ebf9978
  | 7, 2 => 0x5f57bf115ed23b835ec9502f5ec709475e7334735d6411ef5d557ca95d501d965c6f06355bfa40e15beaa7ec5b7021465a53194659e6eac658d23770571f67065610d5ad55ca1a56541e9fcf52b2bba45275974e523ac7af5053c1a2502950cc500047f24fdab0ff4fa6e9cb4eddeff44ed921a54ec637de4de81f684d7ce0cc4c83a5fa4bec6c984b5bdbda4afb42544aa167104a77870c498c6bec48a0f85a485b9b8f48471d164776b23b46250cd24612929c4444f1a24417dafc43e2c85b436df6ca434e2aa4428bfec141c1df4a417fc0944077b8d44073459e3f939def3f8ec7693ea2494b3e7ea2cb3e7243073e60d2653e2428083d3953f53cf23fa0
  | 7, 3 => 0x809451947f7b54437f570ff07f3c4e7c7ea82eef7e70ae527dd646447d475ee27cff4c067c4de4f57c2e1b827b0c71ee7afe81e17abc8ee479f31e1879ceda537945febf78a437e7776d562d77238cbc7713c9a17708dc6a76f2570576e2099a75ad6749755d61e37501708f74e005d273cf1318738999e372bf37277165b75e712f4fe9708c04e06ff9f4c36fc629b76f0d31046ef1ab4c6e9fc14b6e93a4626d7144b56c51769d6c1996f76bc2002f6b3c4b4b6b1610486b12ba7569395a2a6929db1068f20d47685cccf866e9484066dd5caa6546d6d46482279c630a18df62b8b0a9623649a861d0533a61b2090b61b207b261b0553760171ebd5f97c6c9
  | 7, 4 => 0x9fad2b389f7181e09f67f14c9f31683c9f2dd7079eeef80b9e0341399be130f59b92527f9b6abb3c9b0d9c679b05a1269a9c48d39a588ae199f2fabf996de2db984822e497462e21974608a8972ba97396ec295d9669c25c96482b6395e6026195c3dd1095a69de293fd4e3491c74ca491a1805b9176385891594fe8913fc5b28f6852a28f4736618f2421718ebddac68db848208d32f1478ce6217b8cd964bb8c2d8d838c1de0528af777108aa5a0ec89b5f81088dc4f82884a06e7883da61f875bae16868b433b8470c927845e76be842f8c8e83bc0cd483bb23a983337b93828287ca81c1eef58168d1ec8150ff1981141d2980fa3ff280dbab6280a42742
  | 7, 5 => 0xc1d8c557c17e92afc0659019c0147bcdbfdc2143bf0d2c90be2daaedbdcc3961bc83d1adbbc3745abace1b3bbacbd0f8ba8d4357ba3ba995b9b17a84b94cd0e8b8f8f515b8327a40b7b5fe2fb6a0808bb633bef0b5e996d6b55bb435b54488cab5371cfab4b86120b471f2e3b3dfc361b20a6775b1a6cc0fb15854ebb0cb3c40b083ae49b01c0696afa095e0af6debc9ae322b3fadc1bc9cad49e388ac574cb8ac132a3dab915a7fab1e6490aaf7b587aa1d5a1ca84b7043a8487c74a8069e47a736751fa69833a6a681b707a5f12649a56f79faa500c3e0a314a13ba2836283a26cdf26a0c698b2a0ba5741a0b36611a03c146ba03607f49ff826e09fe9ec66
  | 7, 6 => 0xdac23ca4da89dfb6da222d67d9f0c788d9c529f5d8de652fd79fc674d654ba97d62b2b33d600ba5dd5da16e7d57e535cd545c405d5272566d5221d85d411b917d40d082cd4035e0ad2866056d2855fafd275bea4d1d9051ed1a91410d15ac8aad0916c12d066fb3cd0563805d045cd86cf7c1695cf407144cf007eb0ce7c4248ce5c2e9ccdedf9b9cd7b9949cd2dcdf1cc669e25cbaf31f0cb781917cb214f4fca9d5ba4c9ba31ecc9691da0c9505111c945605bc813aa97c805a4b1c7d6f5bac76058dbc5e1a1b0c5ab5ab7c56630fac53386e3c5330afec4cca68cc4a27a40c4378b27c42072cbc3aba13ac38757b6c3246cf4c2cf61aec2366b3dc1ef4465
  | 7, 7 => 0xff6ee95eff206256fed42663fe8e9fb3fe73b633fd3cf676fd022995fcd36892fb1b8d44fb0084e5faf178c3fa979d7ffa860c56fa6d2ca9fa06cc4ff9eac5a8f992519bf9573119f7c4f1aef7215584f6767b64f665e77af6331220f4c4b163f430ed6ff380d692f295e96df222443af1ee5b8bf19ff405efdfcd40ef8eb8f4ef5f6388ef35183beed4678eee26a438ee0badebedb1d2a7ed8889f2ed853575ec1a55b1ebf5478cea460e1fea125014e9d2a346e85339ade618b202e5abbc3ae4d20265e441dd62e4205b86e3e10bace2a40986e02fe6a6de50faa1dd2b985edd17d239dcc11cffdc198727dbb49797db620d20db2135be
  | 8, 0 => 0x34a6bbf3348ca9593415ef49331bd8e23271372f31b11721316461b03158e5f72eeb9d9e2ecb0af82de250752dba14ed2d9c2f0a2d8fa4172d137bb42d0d3d162b61d08528e43b1e25eb3ab625050bbd24582c84242898c822643afd21491ba620d53b2f20d44a151ebe6d631d6cc1251d6b14241d29cf891cf51ab41c92f1f71a69146e1a19358c19056fde17f479d317beeb92179e9253177f261c1634e8be15ecdf7b15c9f8f4155b231b13e03d4013525e1412034bf411afeca81134d98b10cf47f71088948f100673930f5b4b4d0f4b63b70dac57240d0d0f390c5d09e50c00dc9d0b006cfe0a1fa6d6072f7f9a0437229602c61e3b0067243900274461
  | 8, 1 => 0x5e76f40d5e10b92b5d220a4f5d16d8ca5cf92bd15c851c6a5c09abb45bd7019d5b5f44915b104e755b0a368f5abc8ed05a659f515a4f1bf45a3189ca5a2ad2705a10bfd658afec95587c4011582b812f56dcfc7456bc14ea546fb41b5464510052f4ce4052979231528823fa5287781552307e335214412e5193eedc4fd860234ef8d9b44ed5f4fa4d5b0f1f4d2c78994bda97b4485d3356484a46c9476eb6fa4747e7a84729fcca4553225e454ab35b451b37f94210a9cf4129e34b40cb005240bb73743fb6052e3fa2db913f6bf1183ea9d6383e8e344a3e70b6583db6d5af3ab9038339a40a0838b59803379bce513758d8c136703943360b263135ca05f6
  | 8, 2 => 0x8679d8ee863e8dca85ed797e85d3cf87855fe17684554d618379858d8324efd282b4986e82912c5381825f16815e91d780761e007e439ce07dc3de7e7dbe67387caee35a7b6994847b4f81ea7ae5581c7a915ed17a4a86af79e8677d794784407824a817781bbe887718055975f5044775ae762f7432ac4a73e2a59b73d65445739aba4d72b08f16728000f8726fb1a8702538917014b70e6f3bee466ddf391b6ccea5ed6ccba2d86c7d91a16c53776b6aad1ab5698745fb67fe43646734e6cc66337e2b65c297b665a3f96a6589e6d0641f14036342d33f6256236e6252acaa61c4ca0961aab76f612176f460de9ed75fe8db155fdbcaf95f74f2955f09e6af
  | 8, 3 => 0xb7304f88b6e81122b6b87180b655f301b4e46663b4ca53c9b2eae545b2de2e72b2aee19fb1b9b89cb1969067b12b8a76af29480eadeac070ad512624ac857047aba938e9aaab0016aa2928b5aa048108a8fc6209a7699ab9a69ea38aa3a5a005a2dc573ea23a47c4a22ad984a1227608a09a0343a01ea3699fdffdca9e7fde839e57715f9d4346a79c8471599b35b8879b2729919a1ae87b99f353819856c76d980b9786973ed5bb973ed327971d1063971b78fa96bfd52d95a94f0e93ef512a936e5d7d925af4c592251e76913b18399016997d8f76f72b8f0d1f5a8d0962348cf9d90f8b46ae338a59084f8a31c0758a2e6d01887fc317879fc4ff869920c3
  | 8, 4 => 0xe0197569dffc3c88df80c0bcdf333469deea97d0ded08536de1a2cf5dd999779dd836026dd2676c2db9cc1d4db6181a4da3bba91da117184d9997548d980a4dad92f797bd8a058a1d86244efd8233b4ed76b586dd7575791d63718a9d6324223d4a1fb70d4289873d3dcceafd3c2bc15d395ba5ad303e22ad2ef3c3dd18f0176d08ef8b3cfe6e6c3cf7e006ace21b05acd6a2309cd1adb1fcc905a49cc498e70cb9ed109cb29cfb9caa8a944ca78034cca6f605dca4e20e1ca0f6bfbc4c3a943c3031b4ec2797b39c2054b3fc15b53dbc1162fb5c01f313fbf6fd654bf45b7d7bdab94d2bd29a123bceb6dddbcd86f7eba7e2584ba6412eab8df237ab7f3667a
  | 8, 5 => 0xff958801ff11ddb5fea82cddfe1aa226fcfd74c7fc53be82fbd7cab9fba678c4fb615ed6fa3b72c5f891dd94f855826cf7e6fda7f7c4f1aef7705476f5fca222f5d284e5f4e5aef1f3af6996f39a63bcf2d80fa1f28e22a6f1551f9cf0c136c1f062e301efd70c9eef463ff4eef0d408ec628b55eb9a0147e956365ee7489cb8e715d5c7e6f73c5ce6666fb2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e144e1ca
  | 9, 0 => 0xf1b3c92fddcd7784d54d50f2cd3d5fe9c56e85b2c45d8fa7b777c4cfb398956eac905a35abfe9dd5aa83b7fa904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a1414675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffeeee0000000000000000ff00ee00ff00ee00ff00ee00ff00ee00f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ee00ee00ee00ee00ff00ff00ff00ff00c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffffff00aa00ff00aa00ff00aa00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c00000000000000000ffffffffffffffffff00ff00ff00ee00ff00ff00ff00ee00ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xee00ee00ee00ee00ee00ee00ee00ee0000330033003300330033003300330033ffffffffccccccccffffffffcccccccceecceecceecceeccffccffccffccffccffffeeeeffffeeeeffffeeeeffffeeeeffccffcceecceecc0000000000000000ccccccccccccccccccccccccccccccccffffffffeeeeeeeeffffffffeeeeeeee
  | 0, 3 => 0xffffccccffffccccffff0000ffff0000ff00ee00ff00ee00ff00aa00ff00aa00ffffffffcccccccc0000000000000000ffffaaaaffffaaaa0000000000000000ccccccccccccccccffffffffffffffffffffccccffffccccffffccccffffccccffcceeccffcceeccff00aa00ff00aa00ffffffffffffeeeeffffffffffffeeee
  | 0, 4 => 0xffccffcceecceeccff00ff00aa00aa0000003333000033330000333300003333ffffffffaaaaaaaa0000000000000000ffffccccffffcccc0000000000000000ffffffffccccccccffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff000000000000000000ffcceeccffcceeccffcceeccffcceecc
  | 0, 5 => 0xeeeeeeeeeeeeeeeefffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00ff00ff00ff00ff00ff00ff00ff00ffff00ff00ee00ee00ff00ff00ee00ee00ffccffccffccffccffccffccffccffcc00000000111111110000000011111111ffcceeccffcceecc0000000000000000
  | 0, 6 => 0xffffffff00000000ffffffffffffffffffffaaaa0000000000000000cccccccccccccccc0000000000000000eeeeeeeeeeeeeeee0000000000000000003311330033113300331133003311330f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffeeeeeeee0000000000000000
  | 0, 7 => 0xffff1111ffff1111ffff1111ffff111100330033113311330033003311331133ffccffcceecceeccffccffcceecceeccf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffff11111111ffffffff11111111ff00ff00ff00ff0000ff00ff00ff00ffffffffffffffccccffffffffffffccccffffffffffccffccffffffffffccffcc
  | 0, 8 => 0xffffffff00000000f0f0f0f000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffccccccccffffffffffffffffcccccccccccccccccccccccc00000000ffff0000ffff0000ff000000ff00000011111111111111111111111111111111ffffffffffcceeccffffffffffcceecc
  | 0, 9 => 0xccccccccccccccccccccccccffffffff33333333333333333333333333333333f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffffccccccccccccccccccccffffaaaaffffaaaaffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000033333333333333330000000000000000
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffff00ffffff00ffffff00ffffff00ffffffffffffaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffffff00000000555555550000000055555555ff00ff00aa00aa00ff00ff00aa00aa00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 11 => 0xf000f000f000f000f000f000f000f000ffccffccffccffccccccccccccccccccaaffaaffaaffaaffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffffffffffffff0000ffff0000ffffffffffff00000000000000000000ffffffffeeeeeeeeccccccccccccccccffffffffff00ff00ffffffffff00ff00
  | 0, 12 => 0xffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaffaaffaaffaaffaaffaaffaaffaafffffffffffff0fff0f0f0f0f0f0f0f0f0fff0ccc0fff0ccc0fff0ccc0fff0ccc000005555000055550000555500005555fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 13 => 0xfffff0f0fffff0f0fffff0f0fffff0f0ccccccccccccccccc0c0c0c0c0c0c0c0000000000000000000ff00ff00ff00ffffffeeeeffffeeeeffffaaaaffffaaaafff0fff0fff0fff0f0f0f0f0f0f0f0f033333333333333333030303030303030fffff0f0fffff0f0000000000000000000000000333333330000000000000000
  | 0, 14 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaaffffffffffffffff0000000000003333000000000000333300001111000011110000111100001111ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcffffffffeeeeeeeeffffffff00000000cccccccccccccccccc00cc00cc00cc00
  | 0, 15 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000ff00ff00ff00ff00ff000000ff000000ffffffffee00ee00ffffffffee00ee00ffffffffffffaaaaffffffff00000000ffffffffaaaaaaaaffffffffffffffffaaffaaffaaffaaff0000000000000000ffffffffffffccccffff0000ffff0000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0
  | 1, 0 => 0xffffffffffff0000ffffffffffff00000000000000005555000000000000555500003333000033330000000000000000aa00aa00aa00aa00ff00ff00ff00ff00ffffccccffffccccffffcccc00000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaeeeeeeeeee00ee00eeeeeeeeee00ee00000f000f000f000f0f0f0f0f0f0f0f0f
  | 1, 1 => 0xffff0000ffff0000ff000000ff00ffffffffff00aa00ffffffffff00aa00ffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffffffeeeeffffeeee0000000000000000ffffeeeeffffeeeeccccccccccccccccccccccccccccccccccffccffccffccff00000000333333330000000033333333
  | 1, 2 => 0xffffffffffffffffffffccccffffcccc33333333333333333300330033003300fffff0f0fffff0f0ffff0000ffff0000cccccccccccccccccccc0000cccc000033333333333333333333000033330000ffffccccffffccccffffffffffffffff11111111111111110000000000000000fffffcfcfffffcfcfffffcfcfffffcfc
  | 1, 3 => 0x5555000055550000000000000000ffffffff00003333ffffffff00003333aaaaaaaaaaaaaaaafafafafafafafafaffffffffffffccccffffffffffff0000eeeeeeeeeeeeeeeeeeeeeeee00000000ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaafffffffffffffaaaaffff0000ffff0000
  | 1, 4 => 0xffff3333ffff3333ffff0000ffff0000ffccffccffccffcc000000000000000000000000ffffffff00000000f0f0f0f0ffffffccffffffccffffffccffffffccffffffffffffff000000000000000000ffffffffffffcccc0000000000000000ffffccccffffccccf0f0c0c0f0f0c0c0fffffffffffff0f0f0f0f0f0f0f0f0f0
  | 1, 5 => 0xffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaccccccccccccccccffccffccffccffcc00000000555555550000000000000000ffffccccffffccccff00cc00ff00cc00eee0eee0eee0eee0eee0eee0eee0eee0
  | 1, 6 => 0xcccccccccccccccccccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000f1111111111111111fffffffffffffffffafaeaeafafaeaeafafaeaeafafaeaeaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffffffff00ff00ff00ff00ff00
  | 1, 7 => 0xf0f0f0f0f0f0f0fffffffffffffffffffffffff0000000000ff00ff00ff00ff00ff000000ff0000aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffff0000333300003333ffffffffffffffffffffffffff00ff00ffffffff00000000
  | 1, 8 => 0x33303330333033303330333033303330ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0fff0fff0fff0fff00000000000000000aaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffccccffffffff00000000
  | 1, 9 => 0xffff0000fffffffcfffcfffcfffcfffcfffcfffcfffc00003333000033330000ffff0000ffffffeeffeeffeeffeeffeeffeeffeeffeeffffeeeeffffeeeeffff0000ffff0000aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffcccfcccfcccfcccfcccfcccfcccfcccf
  | 1, 10 => 0xfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff0000ff00ff00ff00ff0000000000000000fffffafafffffafafffffafafffffafa00000f0f00000f0f00000f0f00000f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffff
  | 1, 11 => 0xf0f0f0f0f0f0f0f000000000000000000000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcccccccc000000000000000000000000ffffffff
  | 1, 12 => 0xfffffffffffffffffffff0f0fffff0f0ffffffffffffffffffffffffaaaaaaaafffffff0fffffff0fffffff0fffffff0ffffffffffaaffaaffffffffffaaffaaffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffffffffffffffffffcfcfcfcfcfcfcfc
  | 1, 13 => 0xfffffffffffff0f0fffffffffffff0f0fefefefefefefefefefefefefefefefe0f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f000ffffffffffffffffffffaaaaffffaaaa00f000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 1, 14 => 0xffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x403090b0050403080b0750403060b0050a04030201504030905005040308050750403060500504030201005
  | 6, 0, 0 => 0x403080d1d1c6001b0403020d006000a0403060d11600041a03080d07600040308190d00600150403090d00600180403080b00600150403080d0760004030d171600600150403060d006000a040314080d600041303080b006000403080d00126000a0403020d116001004080b0f0060004030e0d0c006
  | 6, 0, 1 => 0x403061132006000403060d31006000403080b00306002f040308010060004032e11220060004030b2d2c006000403082b0b006000a04032a0d176000403080b29006000403080d0028600040308270d006000403060d26006000403080d252462303080d2200217000a040320080d600041f031e0d006
  | 6, 0, 2 => 0x390403080d076001004030b2c00600390403060d006000403080b17006000320080d37006001b0a0403020d6003804032b0d0060004032a17320060003060d1137006000403080d36356000a041a03060d6001b0403080d346000403060d00246000403200832006000403080d33006000a0403080b2d6
  | 6, 0, 3 => 0x403080d3e006001a03060d37006000a04033d080d60004030811223c600041a030632006000403080d11076001804030805006002f0a04030801600390403090d006000a100403080b600153b03080d0060004030d11223a600032a0d1737006000403080b003460004130308050060004080b2d0f006
  | 6, 0, 4 => 0x403080b4100600400403080d00600041a3f080d006000a040308012d6
  | 7, 0, 0 => 0x40842112232007001004080d110f007000403080d4c220070015044b0308320070004034a11222c49700000403080b2d00600040308223200487001b0a0403080d2d7000a03080d4711227000403461122324570004032d11322c00700440403080d220070015040822320f0070018390403080d0070004030d43222c007000408420d2d11007
  | 7, 0, 1 => 0x1b0a04080d220f700041122322c0f007000403080d002535700040308510d4e00700044b03084e3200700044b03080d0048700500403080d26007000403080d4f22007000408224e320f0070004080d220f00487000a10150403080d70004030d112c00347001b0a0403082232700040d2d112c0f007000a0403084d1122700390403080522007
  | 7, 0, 2 => 0x5804030e0d1100700041a03080d00347001504030b222c007000403081122570070004131a03083200700040308562200487000a0403080d1711700150403080e0d00700041a03084a22497001b0a044b03080d70004551f080d22007000a540403080d117001b530a0403080d70004080d110f5200700044b0311322c00700041a03082d32007
  | 7, 0, 3 => 0x403060d2d11007001004032a080d007000a04080d2d110f70004030d222c001d70038100403080d007000403080d2d5e007000403460d22453570004030d115d2c007000403080d5c11007001b500403080d007000403080e0d4e0070403080d220021358000a0403082d1132700045b080d11225a7000a0403080d43227000403080d5911007
  | 7, 0, 4 => 0xa044b0308113270004030863112200700530a040308113270000041a03060d006000403080d5200357000a04081122320f700041303060d1100700582303080d2200700040322322c0035700040362080d22007000408420d220035700150403080d610070004032a0d2d2c007000a0403605f11227000a0403080d1134700180403080d11007
  | 7, 0, 5 => 0x44b03080b110070008420d11223700700530a04080d110f7000403080d220068700044b030d2c00357005004030d4e2c007000403080d67222470004080b11220f0070003080d223700487000403080d4e6100700040d222c0f003570003460d11223745700030d2d112c37007000a040308510d1170066040308651122700150403080d64007
  | 7, 0, 6 => 0xa0403080e0d11700044b03080d6e007000d11222c0f37007004b03080d4e370070004080d6e220f0070004030d11226d45700046c1f03080d00700500403086b11007000403080d226a00700080d224e0f37007000403084a0c22007001b0a03080d22377000403080d644e007000403084a112269700031122322c37007000a150403080b227
  | 7, 0, 7 => 0x4030d222c260070039100403080d007000403080d73220070050041a030d2c007000a040308720d227001a030822323700700131a03080d37007000a0403082232357000a04032a080d2d7000403081132001c700710403080d11007004b030d112c370070004030d70222c007001a03080d2d3700700046f1f080d22007000a0403080d221d7
  | 7, 0, 8 => 0xa5004030d112c7000403080d1177007000a030811223237700760403080d11007000a0403080d11617000403080d227500700150403080d41007000a044b03080d357000a500403080d4e7002f0a0403080d11700530a0403080d357000403080d1174007003b0403080d1100700041a03060d11007000a04080d220f357000a03080d2d11377
  | 7, 0, 9 => 0x4084d11220f0070004030d11412c007001b04030d222c007004b03080d4711007000a4b03080d11377000a0403080d7022700530a03080d1137700080d4711220f0070004030d112c007a7000a080d11220f377000a0403080d1164700030d222c370035700047903080d220070004032a0d2d17007000403080d781100700500403080d00247
  | 7, 0, 10 => 0x100403080b00600150403086b220070015041303080d007000a0403080d2226700040308171132007000403080d1129007000a50041a03080d7005004037e0d11007007d0403080d11007005404030811320070050041f03080d00700044b03084d11007000403080d001c35700101504080d0f007007c0403080d11007007b0a0403080d117
  | 7, 0, 11 => 0x4084a11220f49700048303080d2200700044b03080d430070004030811320034700390403080b22007000403086b224e0070004082d11320f00700041a03080d820070004080d43220f007000403080d8111007000a03080d22373570053150403080d007000403081122800070003080d1137001c700041a03080d41007000403080d7f11007
  | 7, 0, 12 => 0x2f1b0403080d007000a1504030d222c700872303080d22007005304030d112c0070018150403080d0070004030d222c880070004080d110f0034700530403080d4e0070087047e0d11220070087041f080d22007000403080d118600700044b03084a11497000a0403080d11417000403080d2200857000a040308840d117000413030d112c007
  | 7, 0, 13 => 0x1504080b220f007000a04030d224e2c7000403080d1100917000490030831220070004080d11228f007008e0403080d11007008d0403080d22007000403080d118c007000403080d11008b7000403080d8a1100700440a0403080d227000403080d1100307000a0403080111227002304030d222c007000403080d892200700540403080d00357
  | 7, 0, 14 => 0x41a95080d220070004080d220f001d70004030d94222c00700043f03080d110070004030d0c222c007000a0403086b11227000403080d22930070003080d171137007001504037e0d22007000a041303080d1170004032a082d320070004030d222c002470053041a03080d0070015044b03080b007000403080e113200700920403080d22007
  | 7, 0, 15 => 0x4030811326100700040308510d00357000403460d11222170018041a03080d00700044b0308320035700500403080d00487000004033d080d0060004037e0d224e00700500403460d1145700040822320f003570004032a080d00347000a0403080d2288700044b03080d001d700042a080d2d0f007000403080d2296007001504030d642c007
  | 7, 1, 0 => 0x81122320f370070004030811643200700041a03080522007005004080d4e0f0070004131a03060d00700049803080d11007001b0a500403080d70003080d1137003470050040311322c00700080d2d110f370070004030d644e2c007000a041a030d222c700500408420d1100700049703080d22247000a230403080d22700041f030d222c007
  | 7, 1, 1 => 0x50041a0308320070004080d70220f007009e0403080d22007000a0403089d0d117009c0403080d22007000a0403080d94227000403080d9b11007000a0403080d0c227000403080d2d26007000403080e0d003570039540403080d007000a0403080d22247004b030811323700700049a080d1122007000403080d11990070050040d112c0f007
  | 7, 1, 2 => 0xa50040308113270004033d080d110070403080d112200a380003080e0d1137007000a04037e0d11227000a041f03080d227000403080d2200a27000403080da122007001b0403080122007000403460d171100700040308a011220070004030822322600700044b03080d7000700041303080d26007000403080d1100367000403080d11009f7
  | 7, 1, 3 => 0x4a703080d220070004030d112c0025700150403082b0d007000403080d2d00a670003080d1122a500700041a03080d74007000a5004080d110f7005004030d2c00357000403080d4e002570004a403080d2d007000a04030d11642c7003904030d222c007001b0403080d2d00700150403080d29007000403080d610035700032a080d2d37007
  | 7, 1, 4 => 0x1b530403080d00700150408420d220070004080d11410f007001b04080d220f007000403080d1100aa70003080d116137007004b03080d370035700150403460d22457001504030d2d2c0070004030811413200700080d220f37003570004a41303080d00700040308a90d22007001b0403082232007000403080da811007000403080d6400357
  | 7, 1, 5 => 0x403086b2d110070015044b030d2c007000403224e322c0070004030d222c00487000408420d224e0070015040d222c0f007000a0403ab080d22700041a03080d00257001004030d112c007005804420d112200700760a0403080d1170003080d116437007000403460d224e457001b044b03080d007000360084711220070015040322322c007
  | 7, 1, 6 => 0x10041a03080d007000a150403080d2d700044b030d4e2c007000403080dad220070003080d2226370070004030d112c5200700040d224e2c0f007000a0403ac080d117000a0403080d11257001b0a04030d222c70004130308113200700150403080d00307000403080d4e52007000a500403080d35700041303080d31007000a390403080d227
  | 7, 1, 7 => 0xa100403080d117005304080d110f00700041a0322322c0070004131a030d2c0070004080d220f8800700b40403080d110070004032a080d41007000a150403082232700041a0308b30d0070053040308113200700b20403b10d1122700041a030d2d2c007000403b00d1122007000403080d8200247000403080daf11347000403ae0d1122007
  | 7, 1, 8 => 0x44b03080db7007000a15044b03080d7002304080d220f007000a040308224e327000a0403080d224870003080d11413700700530a150403080d7001b03080d223700700000403060d11006000403080d2d00247000a04030d2d112c7000a1504080d220f7000403080d11b600700041a03080d5200700044b03080d880070004035f1122b5007
  | 7, 1, 9 => 0x870403080d110034800041a03080d008b7000a044b03080d4e700040308ba112200700530a0403080d4e7000a0403080d1152700380403080d2d007000a04080d224e0f700b90403080d220070004030822320024700041303080d002470050b803080d11007000a04031122322c7000403080d115d0070023044b03080d007000a0408420d11227
  | 7, 1, 10 => 0x30d224e2c3700700044b03080d0c007002f1b0a0403080d70000040320080d0060004030d1122bd007000413032a080d0070004080d0c220f007000a044b030d112c7000a041a03080d2d70004037e0d2d11007000403080d11bc00700530a04030d112c7000403086b220035700bb03080d1122007000a040d11222c0f70004030b11222c007
  | 7, 1, 11 => 0x920a0403080d2270003086b1122370070004031164322c00700c00403080d22007000403081122bf497001303080d1137007000403460d70224570004030d6e222c007000a041a0308223270004037e112232007000a04131a03080d700041f03082232007002f0403080d1100700150403080d001c700530403080d0035700be03080d11225a7
  | 7, 1, 12 => 0x403084a1122c57000403080d11c4007001a030d222c37007000a0403080b11227007b0403080d11007006f0308471122007000a04030d222c357005303080d1137007000403080d11c300700530a041a03080d70050040811320f007000403080d4e001c7000403080d22c2007000408420d702200700041a03080b22007000403080d11c1007
  | 7, 1, 13 => 0x3904030822320070039041303080d0070004037e0d2200357008703084d11220070015b803080d220070003080d22370024700030d4711222c007000a030d11222c377000403080d22c70070004037e0d9422007000a0403080d6e22700040320080d1100700390403080d2d007000004032a0d17006000a03080d224e377000403086bc622007
  | 7, 1, 14 => 0x4080d110f00257001f03080d22370070004030d11ca2c007000403080d11c9007001b0403080d2200700540403080d4e007005004080d0f00357000a0403080d111c7000403080d2d16007000403080d11007a700101504030d2c0070004030d642c00357000403600e0d1100700150403080d170070004034d11222c007000403080dc822007
  | 7, 1, 15 => 0x403080d22cd007001b0a0403080122700041a03084d2200700030d11642c3700700150403080d00347000403460d2d11457001504080d2d0f007000403080d1182007000403cc0d1711007005404030d112c007001a03080d4722007000a1a03080d223770004cb03080d1100700037e0d112237007
  | 8, 0, 0 => 0x403080d1122cf0080403080d2d1100348032a080d112237008046f03080d220035854044b03080d11008000403086b1122007041a03080d22320080403ce080d112200800041303080d11007be041a03080d2200803080d11222c370080004030d224e2c0070403080d2d17110080403080d11222600850041a03080d1100804030d1122322c008
  | 8, 0, 1 => 0x6f03080d112237008044b03080d11004981504030d11222c00800041a030d222c00704080d11220f004980403080d1122005a800230403080d22007045503460d11220080a0403080d11223280403080d112200a68000a150403080d2270abe0403080d1122800530403080d1100704a403080d1122008000403080d22880071b0403080d1122008
  | 8, 0, 2 => 0xd00a0403080d112280403460d11222c00815041a03080d22008040346080d224e008870403081122320081b0a0403080d22008580403460d1122008000403080d2200247660403080d1122008000a04030d11222c7870403080d2d110080403460d11220045815040346080d220080403080d1122b5008000a0403080d224e7040360084a1122008
  | 8, 0, 3 => 0x5004080d110f00750040360080d110080408d20d11220f0080a0403080d2d1100810500403080d110080004030d11642c007041a030d11222c008500403084a0d11008005004030811320070a150403080d11228d10403080d1122008000a041a03080d2270403084a0d6e220080004037e0d112200750045b03080d1100800041f03080d22007
  | 8, 0, 4 => 0xd70403080d1122008530a0403080d1100887045b080d11220080403d6080d11220080a040346080d112280403080d112200d580a04080d11220f008870403080d22003580403080d11220024804d44b03080d110080a0403081122320080403080d1122d30080403080d1122bf008044b0308d20d110080a0403080d6511228041a0346080d22008
  | 8, 0, 5 => 0xdc0403080d112200800150403080d2d007be0403080d2d1100850045503080d11008000403080d1100257b20403080d112200800500403080d0035700390403080d220070403080d1122db0080a041a03080d1122803084a0d471122008da04030d11222c008d9150403080d22008380403080d11220080403080d1122d80080a044b03080d11008
  | 8, 0, 6 => 0x15040360080d22008be04080d11220f00800100403080d11007046f03084a1122008150403084a0d220080403080d11220021800150403082232007500403080d1100458be04030811223200815045b03080d220080403080d2d1141008040346080d7022008da041a03080d220080a0403080d2200358500403080d6711008dd0403080d1122008
  | 8, 0, 7 => 0x403084a0d224e008045b030d11222c0080a03080d112237008044b03080d11320080403080d1122de0080015044b03080d00700040308224e32007000403080d2200487046f03600811220080ada0403080d11228be044b03080d1100804080d1122320f008000403460d11224570004030d2d112c007045b03080d224e008001504080d220f007
  | 8, 0, 8 => 0x41303080d2d110085004032a080d1100800040d11222c0f0070403600d11222c00800044b03080d4e007041a03080d222600804034a0d11222c008000403080d11520070004080d224e0f007040360080d224e008001b0a0403080d227390403080d11220080004031122322c007500403080d112c00839870403080d22008580403600d1122008
  | 8, 0, 9 => 0x1504080d11220f00815045503080d2200804a41a03080d22008041a0360080d2200850046f03080d11008000a0403080d2d117041a03084a0d22008b80403080d112200800041a030822320070403080d1122160080004131a03080d007be0403080d2200358049003080d112200804030811223200df800044b030d112c00700041a03080d2d007
  | 8, 0, 10 => 0x530a0403080d117000a04080d11220f70a040360080d11228000403080b11220071b0a0403080d11228045503080d224e008150403080d22004580004030d222c00357040346080d2d110080a0403084a0d11228150403080d672200815044b03080d11008000a04030811223270403084a11220049804134b03080d110080a045b03080d11228
  | 8, 0, 11 => 0x580403080d224e008041a030811223200804131a03080d11008044b0346080d11008150403080d222c00800030d11222c370070446080d11220f008041a03080d312200887046f080d112200804030d6711222c0080403080d224e0045854500403080d110080003080d224e37007040308e00d1122008000a044b03080d11704034608112232008
  | 8, 0, 12 => 0x403080d5e1122008be0403084a0d1122804030d11222c00d58001a03080d22370070403080d1122e1008041a03080d6722008000a0403080d22357000403080d11001c70403080d224e2c0081504032a080d220085804030d11222c008660a0403080d1122838150403080d220080a040308b10d11228875803080d1122008049703080d1122008
  | 8, 0, 13 => 0x403084d1122007046f03080d224e008e4500403080d11008041a03080d22002480a0403080d1122458000a03080d11223770403e3080d11220080a0403080d67112280a0403080d5f11228d10a0403080d1122858041a03080d22008040346080d2200358e20403080d112200804032a0d11222c00815046f03080d220080a045503080d11228
  | 8, 0, 14 => 0x403080d11226d0081a03080d112237008e6500403080d11008000403080d171100739150403080d2200800540403080d110070a0403080d11222c8041a032a080d2200804e503080d1122008da044b03080d110080346080d112237008046f030d11222c0080010150403080d0070a580403080d11228da04080d11220f0080403080d112200c58
  | 8, 0, 15 => 0x403084a1122320080a046f03080d11228000403605f1122007000403080d11003470004080d2d110f007040360080d2d11008045b03081122320080a500403080d11008100403080d2d11008b20a0403080d112280403084a0d2d11008000403084a1122497000403082d11320070403086b0d1122008045b03080d2d110080a04032a080d11228
  | 8, 1, 0 => 0x150403080b22007044b0360080d11008d00403080d112200839041a03080d220080403080d112200df80460080d11220f00854870403080d11008044b03084a0d1100800040308510d1100704030d11222c0049804084a0d11220f00800044b030811320070004081122320f00704036008112232008045b0346080d1122804e703080d1122008
  | 8, 1, 1 => 0x403084a0d2200358044608420d11220088704030d11222c00800040308223200357045503080d2d110080403080daf2d110080004032a080d2d007045b03080d2200358870403080d224e00804901a03080d220080403e9080d1122008000403080d22001d7045b03080d9422008000403080e0d11007041a03080d2200498e80403080d1122008
  | 8, 1, 2 => 0x3081122323700704030d11222cea0080a150403080d22008000403080d1161007040308671122320085b03080d11223700800044b03080d0035700500403080d4e0070403080d2d1100458045b037e0d11220080004080d220f00357040360080d22003580003080d2d1137007045503081122320080a0403080d1122498040360080d0c22008
  | 8, 1, 3 => 0x403080d2d112c0080a0403080d224e008044b03080d67110085804030811223200800080d11220f370070360080d112237008000403080d11640070403cc080d2d110080403080dec112200804080d6711220f00803084a0d11223700804eb4b03080d1100804030811223200458005004030d112c007580403080d2d110080403d20d11222c008
  | 8, 1, 4 => 0x40308ee0d2d11008045503080d220035804032a08112232008000403080d222600758044b03080d1100804971a03080d220080050041a03080d007041a0308d20d220080403081122322c0080403080d1122006980a870403080d11228be0403084d11220085804080d11220f008040308112232ed0080a04030d11222c008004b03080d1137007
  | 8, 1, 5 => 0x403080d114100750040346080d11008001b0403080d220075503080d112237008046f030811223200804f003080d1122008be0403080d4322008044b032a080d110080403080d220045358ef0403080d11220080003080d223700357042a080d11220f0080a041a03080d22008046f03080d2d11008000a500403080d1170a040308d20d11228
  | 8, 1, 6 => 0x1504030d222c0070403080d222c0035803080d11223700458be04030d11222c008d90403080d1122008da0403084a112200803080d67112237008049503080d112200887be03080d1122008be0403080d224e008580403080d2200358
  | 9, 0, 0 => 0x4032a080d11220080403080d11222c008580403080d11220080403080d1122004580003080d1122370070403080d6711220080403080d5f1122008045503080d1122008000403080d220035700044b03080d110070004080d11220f007040360080d11220080403084a0d112200800040308112232007045b03080d1122008000403080d2d11007
  | 9, 0, 1 => 0x41a03080d1122008040346080d1122008000a0403080d11227150403080d112200800041a03080d220070004030d11222c007000403080d224e0070403080d11223200800150403080d22007be0403080d11220080a0403080d112200800500403080d11007040308d20d1122008870403080d11220080403080d112200498046f03080d1122008
  | 9, 0, 2 => 0xda0403080d1122008
  | 10, 0, 0 => 0x403080d1122007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 68
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1ffc00000000000000000000000000000ff80000000ff9f80000000000000000fff00fc003c0000000ffffffff000000000000000000fff00000fffff0000000000000000fff0000000ffffc0000000000000000fff00ffe03ffffffff0000000000000000000
  | 0, 1 => 0xfffffff000fffff00000ffffff0000000000e380000000e39980f0fe00000000000fff00ffe03f0000000000fc000fc000fc1e3c000000000000000fc000fc003c0000000fffffffffffffffffff0000000000fff0000000ff9f80ff00000000fff0000000ffffc0
  | 0, 2 => 0xff80000000ff9f8000fe01f03f0000f03f0f0000030001fe0fffffffffc0f0fc1e3c0001fe0fc0ffff0fc0f0fffffc00f1ffcfffff8fcfffffff9fbe0001fe000000000000000000000001fe0fc0fc0f0fc0f0fc1e3c00f1ffcffffffffff8fcff9fbe
  | 0, 3 => 0x1fe0fff00000fffff0000000000000000e380000000e399800001fe0000000000000000000000f1e1c00000000000000000000001fe0fffffffffffffffffff0001fe0ffffc0f0ffffffc1e3c0001fe0000e380000000e3998000f1ffcfffffffffffffff9fbe
  | 0, 4 => 0x1fe0000fff0000000e39980fffe01f00003f0f0000003e1c300f1e1c00000000000000000000001fe000000000000000000000001fe0ffffffff0000000000000f1e1ce38e38cce38cce399b2ff0000000000000000000000000001fe0fc0ff8f0fc0f0ff9fbc
  | 0, 5 => 0xf1ffcffffffffffffffffffff001ffffff000ff000ffffe00000f1ffcff8ff8fcff8fcff9fbe00ffffffff000fffffff00003f0000000000fff0000000ff9f80ff01fe0fc0ffff0fc0f0fffffcff0e00300000000007030060410001fe00000000000000000000
  | 0, 6 => 0xfffffff00000000fffffffffff00f1e1c00000000000000000000001fe0000000000000000000000f1ffc0000000000000000000fffe01f03f0070f03f0f0060430f01fffffffffff000ff001fc0000000000000000fff00fc003c00f1ffc0000000000000000000
  | 0, 7 => 0xff0e003fff00703fffff006041fffe01f03f0000f03f0f0060430001fe0fc0ffff0fc0f0ff9fbcf0fe000ffffffff000ff001fc0ff0e003ffffffff00703006041ff00000fff000fffffff00003f0001fe0ffffffffffffffc1e3cff01fe0fffffffffc0f0fffffc
  | 0, 8 => 0xfffffff000fff0000000ffffc0ff0000000000000000000000000001fe0fffffffffffffffffff0001fe0fc0fc0f00000000000000000000000000000000000000ff0e00300700703007030060410001fe0fffffffffc0f0ff9fbc
  | 0, 9 => 0x1fe0fc0fc0f0ffffffffffffffe01f03f03f0f03f0f03e1c3f0fe00000000000000000000000001fe0fc0fc0f0fc0f0fc1e3c00f1e1cfffe38ccfffffe399b2fffffff00000000fff00ffe03ff0fe0000000000000000000000fffe01f0000000000000000000
  | 0, 10 => 0xf01fffffffffff00000000000fffe01f00000000fff00ffe03fff00000ffffff00fffffffffc000f1e1cfffffffffffffe399b200f1e1cfffffffffffffffffffff0e1e3000000001c7331c664d0000000000fff0000000e3998000f1e1cffffffffe38cce399b2
  | 0, 11 => 0xf0000000000000000000ffe000ff01fe0fc0fc0f0fc0f0fc1e3c00fffffe38e38cce38cce399b200f1ffc000ff80000000ff9f80ffffffffff00000fffff0000000000000000000000000000000000f1ffcfc0fc0f0fc0f0fc1e3cff00000ffffffff00000ffffc0
  | 0, 12 => 0xffffffffc0fc0f0fc0f0fc1e3cf0fe000fffffffffffffffffff000000000000000fff00ffe03f00ffffffffe38fffffffe399bffffe00000000000fff00ffe03f0000000000fc000fff00fc1e3cff0e1e30001c733000001c664dfffe000000fff00fff00ffffff
  | 0, 13 => 0xf0fe000fff00000fffffffe03f0001fe000000000fc000fc003c0000000fff000fffffff00003f00f1ffcfffe38ccfffffe399b2fffe00000000000fff00ffe03ffffe01f0000000003f0003e003f0fe0000000000000000000000fffe01f0000000000000000000
  | 0, 14 => 0xf1e1cfffe38fffffffe399bf00f1e1cffffffffffffffffffffffe01f000000000000003e1c3ff0e00300000703000000060410001fe0fc0ffffffc0f0ffffff0001fe0fc0fc0f0ffff0fffe3f00f1ffcffffffff000000000000001fe0000fc00000000fc1e00
  | 0, 15 => 0xf1ffcff800000ff8fc000000ff0000000000000000000000000000000ffffffff00000ff9f8000f1e1cffffffff0000000000000f1e1cfffffffffffffffffff00fffff00000000000000000000001fe0fff00000fffff00000000f1ffc00000000ff800ff803e
  | 1, 0 => 0xfffffffffffff000000ff0e1e300000000000001c664dfffe01f00000000000000000000000000000fff0000000ffffc00001fe0ffffc0f00000000000000f1ffce38e38cce38cce399b20000000ff8ff8fc00000ff9f800001fffffffffff000ff001fc0
  | 1, 1 => 0xfffffff000fff0000000ffffc00000000ffffffff00000e39980fffe01fffffffff0000000000000f1e1ce38fffffe38ccffffff00f1ffc000000000000000000000f1ffcfc0fc0f0fc0f0fc1e3c0001fe0ffffc0ffffffffc1e3ffffe01f0000000003f0f03e1c3
  | 1, 2 => 0xfffffffffffc0f0ffffffc1e3cfffe01f00003f000000003e1c0f0fe000fff00000fffff0000000001fe0fc000000fc0f0000000fffe01f03f0000003f0f0000000001fe0fffffffffffffffffffff0e0030000000000000000000f0fffe0ffffc0f0ffffffffe3f
  | 1, 3 => 0xff0e1e30000000000000000000fffe01fffffffff0000003e1c300f1e1ce38e38ccfffccfff9bf0001fe0fffffffffffff00000000f1ffcff8ff8fc000000000000000000fff000fffffff00003f00f1ffffffe38ffe38ffe399b200f1e1cfff00000fffff000000
  | 1, 4 => 0xfffe01ffff00000fffff000000ff01fe00000000000000000000fffffff00000000fff00ffe03fff01fe0fffffff0ffffffffffcff0000000000000000000000000001fe000000000000000000000001fe000000000fff00fc003cf0fe00000000000fff00ffe03f
  | 1, 5 => 0xfffffffff8ff8fcff8fcff9fbeff00000000fffff00000ffffff0001fe0fffffffffc0fffc1ffc00f1e1ce38fffcce38ccfffff20001fe0fc0ffff0fc0f0fffffcff0e1e300000000000000000000001fe0000fc00000000fc1e0000f0000000ff800ff800ff9fbe
  | 1, 6 => 0x1fe0fc0e00c0fc0f0e0183000f1e1ce3fe3fcfe3fcfe3f9f30001ffffff000ff000ff000000ff0e003fffffffffffffffffff00f1e1ce38e38ccfffccff99beff00000fffffffffffffffffff0000000000fff0000000ffffc0ff00000000fff0000000ffffc0
  | 1, 7 => 0xffffffff000ff001fc0fffffffffffffff0000000000000ffffffff00000fffff00000000ffe1fe3fe38cfe3fcfe399b30000000ffffffff000ff001fc0f0fe00000000000ffffffffffffffe01ffffffffffffffffffffff00000ffffffff00000000000
  | 1, 8 => 0xfffe00000003f0003f0003e1c3000000000000000fc000fc003cfffe000000000000000000000000f1e1cffffffffe38ffe39ff200f1e1ce38e38ccffffffffffffffe01f03f03f0f0000000000000f1e1ce38e38cce38cce399b20001fe0ffffffff00000000000
  | 1, 9 => 0xfffff00000fffffffffffe0fc0ffff0ffff0fffffffffe01f000fffff00000fffffffff1ffcff8ffffcff8fcfffffe00f1ffcfff00000fffff00000000ffe1ce38e38ccfffcce399bf00fffffe38e38ccfffffe399bf0001fffffffc0fffc0fffc1e3c
  | 1, 10 => 0xfffe000fffffffffff00fffffffffe000000fff0000000ffffc000fffff0000000000000000000f0ffe1cfffe38ccffffffff9bf0f01fff000fffff00000001fc0f0fffe0fc0fc0f0ffff0fffe3f0000000fffffffffffffffffff0000000fffffffffffffffffff
  | 1, 11 => 0xf01fff0000000000000000000000000003f03f0f03f0f03e1c3ffffffffffffffffff00ffe03ffffffffffffffff00000ffffc0fffffff0000000000000fffffff0fe000fffffffffff00ffe03fffffffffffffffffc0f0fc1e3c000000000000000fffffffffff
  | 1, 12 => 0xffffffffff00000fffffffe03ffffffffffffffffe38cce399b2fffe000ffffff00ffffffffffffff1e1cffffffffe38ccfffff2ffffffffc0ffff0fc0f0fffffcff00000fffffffffffffffffc000fffff00000000fffff00003fffffffffc0fc0f0ffff0fffe3f
  | 1, 13 => 0xf0fe000fffffffffffffffe03ff0ffffcff8ff8fcffffcffffbf0f00000000fff0000000001fc0fffffff0000000000000ffe000ffffffffffe38ccfffffe399b200fe00000000000fff0000003ffffffff000fff00fff00ffffffffffffffffffffffffff000000
  | 1, 14 => 0xfffffffffffff00fffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffff924924aa924aa9215287720444492ffa0024955ffbfc0e0de22024924955fff00fde03f8889112ffffffff492004940174444889fff49200fffff24aac03320444492ffb0024955ffffc0201222024924955fdb00fde03ffffffff924924aa924aa921528
  | 0, 1 => 0xbbbb776000b6dff00000db553f5520404492eba0024955e7bbc0f0fe22024924955fff00ffe03f22126606c0fc050fc050fc1e3ca09a22024924955fd200fd403f00000006db6db556db556dead7ff20444492fff0024955ffffc0ff20444492fff0024955ffffc0
  | 0, 2 => 0x3320444490ff80024854ff9f8000cc01b02d0000f0360a000003aa9bff2fffffffffd2f0fd5e3f3333fe4fd2ffbf0fc9f5fffffc77f7ffdfffffafcfffffffbffebb33fe4900924a0900a09215282213fe0fc0fc0f0fc0f0fc1e3cbbfbffeffffffffffafcffdfbf
  | 0, 3 => 0x6657fe9fffd92a0fffffb4bee87720444492fba0024955f7bfc0aa9bff2924924aa900a090142855f5e9d92482088924aa8211202213fe0fdbfdbf5fdbf5fdfeff6657fe9ffffd2f0ffffffcbefc7733fe4d92fbaa0b49f5f7bfe8ffffffffffffffffffffffffff
  | 0, 4 => 0xbb33fe4d92fffa0b08e4fbdda899a801600002d0f0000003410399f9f1e924924aa820888211206657fe9924900a0924aa901428aa9bff2ffffffffd92a0d9543f11f1e1ce38e38cce38cce399b2ffa9556924924aa000009215007733fe4fd2ffaf0fc9f5ffbffc
  | 0, 5 => 0x33f3ffcffbffbfdffbfdfffffff02199b924249aa249aaffe00033f3ffcff8ff8fcff8fcff9fbe00dfbbbb6d000ffdb6aa00003fbb20444492fff0024854ffdf80ff33fe4fd2ffff0fc9f5fffffc440400100000000005030020407733fe4900920a0900a0921528
  | 0, 6 => 0x7776eed00000000b6dffb6bfe8ddfdf9f924924aa924aa8211202213fe0900900a0900a090142833f3ffc920920a8920a892152888cc01b02d0050f0360a0040030f01ddfdb6db6aa000ff001fc0605622024924050fff00fca03cbbfbffe924924aa920a8921528
  | 0, 7 => 0xcc4c88bfff49703fffff24eac144cc01b02d0000f0370b002043bb33fe4fd2ffff0fc8f4ffdfbcf0fe2204924920092455920ae8cc8d113ffffffff49703496057ff204442499245549200921517eedfffbffffffffffffffdfeffffbbff6fffffffffdbf5ffffff
  | 0, 8 => 0x8889112b6db6dff49200494017fffffffdb6fffaab6dffffffe8ff204440009240000000921500aa9bff2fffffffffdbf5fdfeff2213fe0fc0fc0f0d80a0d8143c4444889db649200b6dff24aac0cc0c0030070070300703006041ffbbff6fffffffffdbf5ffffff
  | 0, 9 => 0x2213fe0fc0fc0f0fc9f5fcbefcddec01f03f03f0f03f0f03e1c3f0fe22024924955db600db403feedfffbfe4fe4fafe4fafc1e3c55f5e9dfffebaccfffffe7bbf2fffffffb6db6dfffffaafff53ff0fe2200000000092400920028ddec01f0240240a0240a020100
  | 0, 10 => 0xf01ddfdb6db6aa000aa001500fdfe23f26d26d5ffff0affe13fff64ccdffffff00fffffffffc0ddfdf9ffffffffffffffeffbf711f1e1cefbefbddefbddeffbf766060e100000000145331426489920404492fff0020844ebd98099f9f1effffffffebaccebd9b7
  | 0, 11 => 0xf0200000002490024900ffe000ff33fe4fc0fe4f0fc0f0fe1f3c11fffbff3ce38eef3ceee399ba33f3ffcdb0ff8a8b68fcff9fa8ffffffffffdb6aafffffb6bfe8cccd99b924924aa924aa000000bbfbffefe4fe4fafe0f8fe1f3cffa9556ffffffff6db55ffffd7
  | 0, 12 => 0xffffffffe4fe4fafe4fafe1f3cf0fe2206db6db55fff55ffeaff0000000249249556db006de01711fffbff7de38fffbeeee399bfffff776b6db6dfffff00fff53f66566606dbfd250fff55fcbefcaa0a162000145330000018440dfffe6646dbfff55fff55ffffff
  | 0, 13 => 0xf4feaa9fff6db55fffffffeaff2213fe0b40b40f0fc0a0fc143c0000000249000554920000001777f7ffdffffbaecffffff7bffafffe664249b6d55fff00fff53fddec01f02d02d0f03f0a03e103f4feaa992400000924aa920028556400d000000000240a020100
  | 0, 14 => 0x11f1e1ce79e38ddebacce399b755f5e9dfffefbddfffffeffbf711200040000000000000020100880800200000503000000040012213fe0fc0fc9f5fc0f0fd5e3f2213fe0fc9fc9f5fdbf0fdfe3fbbfbffeffffffffdb2a8db553f2213fe0d80fc0a0b40f0fc1e28
  | 0, 15 => 0x33f3ffcff8db0a8ff8fcb69fa8ff20444492db60024955b6bfc0bba9556ffffffff6da54ffdf97ddfdf9fffffffffdb6aacb513799f9f1effffffffefbddeffbf711fffbf924820aa924aa821128eedfffbfffdb6aafffffb4bee833f3ffcb68b68fcff8a8ff953e
  | 1, 0 => 0xcccd99bfffffffffffff6dead72202060000000000000010040899a80160000240a000000201001120404492efb0024955effbc06657fe9ffffd2f0db6aad8143c77f7ffdf3cf38ecf3ceef39dba33a1554ff8ff8fc6d854ff9f96000199bdb6492aa000ff000ac0
  | 1, 1 => 0xbbbb776000b6daa00000db5528dda9516ffffffff6db55effbd7dded11fffffffff4b60a4b411711f1e1ce38e79dde38ccebd9b777f7ffd924920a8924aa92152877f7ffdfe4fe0f8fe4fafe1f3c2213fe0fc9fc0f5fd2f0fc1e3f556400d0000000002d0f02a1c0
  | 1, 2 => 0xffffffffffff6faffffffebffcddec01f03603f0a02d0f03e1c0f4feaa9fff49200fffffb6aae82213fe0fc0d80a0fc0f0b41e28ddec01f03f0360a03f0f02a1c06657fe9ffffdbf5ffffffdfeffcc0c0030040040200402000000f6fffe9ffffdbf5ffffffffeff
  | 1, 3 => 0xaa0a162000104220000010040899a9116ffffffff492004b411711f1e1ce79e79ddefbcceff9b7eedfffbffffffffffffffdfeff33f3ffcff8ff8fcdb0a8db153e4444889fff49255fffff24aad711f1f9ff3ce38eee38eee399b2ddfdf9ffffdb6aafffffa6bbe0
  | 1, 4 => 0xddec89ffff4b60afffff26abc0ff33fe4900924a0900a09215287776eed00000000b6daab6b528ff77fedfffffff0ffffffffffcffedddf924924aa924aa921500eedfffb924924aa924aa9014286657fe9b6db40f0fffaafcb43cfcffbbbb6db6dfffffaaffe03f
  | 1, 5 => 0xfffffffffcffcfeffcfeff9fbeff20444492fff5524955ffffd72213fe0fd2fd2f0fc0f5fc1efc11f1e1cebaefbcce79ddeffbf22213fe0fd2fdbf0fc9f5fdfefc66060e100000000104221004086657fe9db6fd2a0b6dfffcbee833f26646d8ff854ff854ff9fbe
  | 1, 6 => 0x2213fe0fc0f80e0fc0f0f41e3811f1e1ce3be3bcde3bcde3f9f3000199b924000aa000aa000000cc0c0036df6df576df576dead771f7e3ce79e78dcfffccffb9beff204446dbfff556db55ffffd700000004926db00249556deac0ffedddfdb6fffaab6dffffffc0
  | 1, 7 => 0x4924920000055000ac0fffffffffffffffdb6aadb553f00dfbbbb6d000aadb6aa00002811fde1fe3de38cfe3ecee399b38889112ffffffff49255494ad7f0fe22024924955fff55ffeaff99a80166db6ff5f6db556febd7ffa9556ffffffff49200db5517
  | 1, 8 => 0xddec00401b03f0503f0503e1c32212660240b4050fc000fc143cfffe664000924009240092152811f1e1cebaebacce38dde39bf211f1e1ce38e38cce79dde7bbf2ddec01f03f03f0f0360a034103ddfdf9ff3cf3ceef3ceee399b2eedfffbffffffffdb6aad9543f
  | 1, 9 => 0x2495500000494017fffffe4fdbffff5ffff5ffffff99a801600026d5f000004b4117fff3ffcffaffffcff9fdfffffe77f7ffdfffdb2a8fffffb6bfe811ffe3ce79e38ddfbecce399bf11f7ebde38e38ccf3ceee399ba2213ffbfe4fc0fafc0fafc1e3c
  | 1, 10 => 0xffff776fffffffffff55fffffffffe664492fff00b6d55ffffe800dfbbb924000aa924aa000028f5ffebdfffefbddffffffffbff0b01556000924aa00000001500f2fffe0fc9fc9f5ffff0fffe3f8889112ffffffff6db556dead74444889fff6db55fffff6dead7
  | 1, 11 => 0xf01ddf924924aa000aa001500000000001b01b0501b0501e0c3ffffffffffffffffffaafff53fffffffffffffffffffffffffff33326640000000000000921528f8ff332fffffffffff00ffe03ffffffffffffffffff6faff5f3f0000000000000002495524aac0
  | 1, 12 => 0xffffffffffffffffffffffffffffffffffffffffffbeeefbddbffffeeedffffff55ffffffffffffff9f5effffffffefbddfffff7fffffffff6ffffafedfffffffcffedddffffffffffffffffffd70056aa900000000924aa000028ffffffffedfedffffffaffff3f
  | 1, 13 => 0xfcffbbbfffffffffffffffeafff3ffffcff9ff9fdffffcffffbf0f00444492db60000055001fc0fffffff924b6daab6daafff528fffffffffffbeeeffffff7bffa00de22024900055db60000003fffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 14 => 0xfffffffffffffaafffffffffe8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 241 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 241 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 241 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 241 then wireAt i else 0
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
  | 6 => 58
  | 7 => 914
  | 8 => 781
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff1f91b4fbb9981dea375a9ce9dfe5efe4ed2557df39e77bdf320702d2e074c6d2855fafd16d3070d12a4ff6cb7a2250c4378b27be0dcdb9bd171af1b9d25f45b44e34a9ad5b836ba122ba5ea01d76029b29d4d1983e84af981bd7a69757fd268b47354d8a57dae88a0fb3a8880dcdf886074a9880b1944a7dd64644734ceaa97263bfc26c49bf7061a9a33c5b9aefbc58ea149b5610d5ad4ab3ced6491f0856429744e63fb69c7f346c800c2c027adf26b4151526475c8a261c49db24b4402b22ee5e3f1ed3bd641d93cff51d178c511c8b9ca21757caf314ba7d4613ef45f210dd6d6e039e794e
  | 7, 0 => 0xf951dac0f6354fd0f00ef090eb4685e0e262e370ddfc2d80dac57240da73adf0d943bdc0d6c20160d69f8b30cea597a0c51f0e90c495abd0b5267ab0b35b8ad0aec1de60ac3c2f00ac27edd0ab151050a81360c0a606dbb0a5fd68b0a448bfe09e90569091053d10891d3ec0845c53908188a6807e64fbd07afb53307a8ba9d076ca8b50703f3cf06b831c806702c4b0653c13a064eee3f064b52160645cb3f060dadcc05f4b6be05e56fe505c9580405b5f86d04daee2e04bc7839049c212e044f8bc204311bd203b4ae7b038237f102a5da070285c8da0217f6ea01dfc60501c8edaf0184448501701e9d01520e1400ed565700e345410033d29f002483ea
  | 7, 1 => 0x1d5524821cbc460c1cadccc41c1edb651c1b4f211bf5e1041be289bb1bb37d8c1b8667f21b6db82a1afada881abab8251aa9c63c1aa030a61a4bff821a156fdb19832d15198234671931313f190d62d619011df918b82046178e88c9177f261c175808f0173526841706bbbc166030cc162a77ff1609011a15e7beba15611b671557faf4153fddbe152e33751527cf5b14e04d83149189b6148683bf146ac20b14675938144c3f8c13675ed813525e141297dbf8126d9114124b489e12373fbc12344f221218da5a12189431120d0f3e1170a81411427efe110d860010f36abf10d0e74110c2f505105fae6e102d92940ffd77280ff995ac0ff491300fb83edd
  | 7, 2 => 0x2bdfc8002bba257a2b2ee6b12b2191372b03cfe62b00135a2ae907422acad5e52a23497e29e348752962a4fc2959e7a128fb3b4428e7344628b46a2128a985ec28727a4428643ac728538302283e128927a6ab2b279c0d6727848d53276fbca327085b0226b6df3d268b58172686edaf2604191425f32dae25c8bcd825c134f625b09a1425952790255ab8c62559c8a3254655d724d1ae5b2490f63623f41423236cd5f9234d752522c02b9a22776461222f34b6214d3cad21491ba62141864720e5525020b904b820ae5540208cfc252086e9f0205b4efb1f83d1e61e502afe1e2849d61e15127d1e107f421e0400751de50b0d1dbcaf411db1811b1d79596f
  | 7, 3 => 0x3e87bd2c3d6d90453d4c1ae43cc63f523cb5178d3bd3869b3bb7bdcc3b3596cf3a18d2d1395d73d2393e2975389ff052385043c438468b1c3804dfb937f4cfd037246ae4371bbcba36e9b4de36c9134d36c0f0bc367e9fd23652973f35d2ac5935a094a834f5a8ff34e5111d34b5acc0349f4f66346607f83449995d343fe18a33fed9d133ad0e6933a2557d334420223315346132607e9c325fc7243245056c31fa49f931e4767f31d1f65631cb1f3231b1172130e2f8b830be633530166e862fbed9f72f3605002f30353c2edc79862e2d98992e17c79a2e08965c2d9ecf902d7e1fcd2d72c6fd2d3c4e342d0d3d162cf997152c89e7172c1954252bf01319
  | 7, 4 => 0x54afdd6d5442c47554101a5e5402e19b53d021ab52ffcd5b529eb812528bda6c5263eb3151f57419511fbe8b511a28bf505c8c795030d8994f9b58fd4f3155844f0922304ee0a3f94e13becf4deb255e4d5727714d00fea84cdeec904cafc42b4ca8ccdc4c0247bc4af7ca634add0e754ad8304c4aa28d594a50ca294a01e49c497468f2490b1989487a7262480d3d3747c2e0ae476eb6fa4763d512467018b646168c2a45f52fd445d495dc45cebaee449cab7f446036eb43ca99a442e5da0542d1484942bf322f420c42fc4208250f41d1236f41c196ce412ec8844128b85840ca57f63fea01423fa7cfbb3f8a892c3f674cd43f0ca2f23ec585cf3e96e1f9
  | 7, 5 => 0x67506bad6748e19f673ef01566991e536621c3a7661cab1865da727365392d3d6507beae64e4a61b648a54eb646f49c663e0daa362fb681962e3bf6262d1bbfe62ccf2c4628166f961434150612176f4602730d05fd8ab745ef28c9d5ed58aa55e7a48b85e79d2f75e0501665ddd122b5d81b6995d2738d75cd78c065c8581a55c5e381e5c4483305c19f3645bffbf695bd7019d5bc1c96e5bbae5095bb897685ba7b3515a82492a5a3f1ea55a25d20559fde2ca59f643b9598fc8a5595a8fb5594ce2995830b5a35821f3d6577b60b057589504574a2e1a57105f8756d22b9056b3e7e056a319c956706fb255e5f96d5595cf545525312454ff352254c44085
  | 7, 6 => 0x7b4e4f277b4e07a07b286e4b7b2246947b0f8c157a9af9cf7923b56e78af36c178975718788830f1787a557c7825b272770960d076b53c2b76b425d476b37fda768628ac765476527618654276030299759330d2757ec6317567283f754e146e7481677e744c28c07447234b7415c86473e0f25573a2ad45731e70dd7318b35072fb49e772e9199271809d0170f9077f709b34bc7047e4446fdca9896fb786d66eedf2db6e290c286de78ef06d778bd56d4f5a716cf2899a6c84b2156c7d91a16c11d7556bd7c96d6bd440796b7f01cc6b34f9f16b141f176b04a4196aeacc3e6ac05b686a96cf486a3df4676a2a681b6a0863af6903158267a26e0d67681402
  | 7, 7 => 0x8d4c72af8d2739828cadea3e8c4661908bd4864e8b05909f8b02c9b08ab5742a8a891d648a6c67b38a60965c8a222c1b89a8159289a68d6f898c180c897430fa896d434e88b31da2881bae09880948ff87ef607b878ee1848746381b86edd94586d2dcde8698f625867a8758864f6fe9862eae2a860a47fc849f6e4b848f9194847892e484634d44846045eb842f35f48418d0d183f258eb83a36f538395fa1282ee644582649a208255a15a81d3c32f81ae02be8159c9f081039ef480b062338031dae57ff7c77e7f16c98d7eeebb767ebd748f7ea358697e95877f7e8f65687e36f1407e0913087cc47f257caee35a7c8e66227c09507f7c06d0a07bcad19b
  | 7, 8 => 0x9f73db939f6208409ef5815a9ef1b5419ee8402f9e522e459dede79d9d7f04d19d693aad9d4acfdf9d1992669cc227399cc20a7c9cbdc6f39c444d279c115c8e9aff38ec9a757b5a9a552cae9a323d8799ffa31e99dcb4f3998c1a00993a63059907b8ee98f0df74981c1dba980446f1979656a297826af9975b89c197558bde96e4dc7b9699d7ee96908a2095faf2c5956579cb952370f794b4569093f85ae693e5cbe99329b468928f37499254013c9250f5f5923e8a8f922dcc2591a06b6c919a97cf9113a2ba90fc68cc90f3924a901e67d38fe0a3e08fb7e0da8f7116658f1371988f0d1f5a8efc4adc8ef38f198ec5d16a8eb62a0d8e4095808e0c591b
  | 7, 9 => 0xb7599c14b739b4d9b6783b91b5a4d64fb5179399b4acccbbb48a66c7b48743cdb43b05b8b3d4c4eeb3a760c3b398956eb2df2d80b2b73e45b2115aa0b1d6f7a8aef18a41aee092f6ae59e497adf88a58ad3ce00bac82173dac5bd2c7ac0faa16abfe9dd5abc4f88baba21d90ab4a57d0aa7e99a0aa706fdcaa69395baa06d6bfa9ff5d3ea964a337a92d13a9a84df81ca84c7657a833fadca7d3d57ba76b286fa6eefa16a6b27d86a699e0a7a668c145a640357ba5efcd55a5bf1129a5577d20a544fc09a5196083a4e9eed6a4dddfcfa48b30b0a46ae2b5a3120dc9a30fcab5a2d4b0bba1bba7cca17419bfa14e09a6a0b572eaa09a0343a08d7b9c9fd130d6
  | 7, 10 => 0xc5117161c506b13dc49e94e4c45d8fa7c3ec82f8c3eaac78c39c7124c3031b4ec2cd0c77c2b11c0dc1e6d52bc1ae50e5c18604b2c1609695c11c134cc10ff2eac0f11e14c047c27ec03691f8bff03c62bfdf6843bfcc71d9bf9eb5febf1368babf071140bef72578bea16afebe6838b1be32d5b9bda6d551bd9c8963bd67066dbd343ab3bd0e7074bcb499b3bcb49530bc9c0c5fbbd88bbfbba811cdbb3c340fbb1f6992bae25455ba4cdd92ba307dcfba2d1138ba2541ddba2102eeba1050b3ba0d184db9d79baeb9d3c315b951b987b93ea27ab8adcae5b89a4bd5b88be143b8160f6db80069d2b7abe818b7a1f54db7a087e6b79e80bcb78e6097b777c4cf
  | 7, 11 => 0xd3c8e790d3c5372bd3984e2ad39206b0d3014440d2deebe0d2abcf64d28a48fcd1cf9a3bd168923cd126340dd10a9143d0e504acd0cf9e62d02833bad008803ecffe75a4cfd71f6ecfb91ec9cf765337cf755041cecbb142ce9f144ace860bb7ce763cc4ce6bcf8ace46616dce143b7dcdf784aecdd1fc9ccdd09c0ecd9d00cecd88a925cd679067cd3d5fe9cc731093cc478247cc3ff22ccc3dd6abcc15e770cbedf5bbcb37e1d1ca9d12e7ca78034cca631999c8bb1e6fc887f139c87af868c81f2730c7701672c6c2a7c0c6adc326c6ac3bd8c65ac91bc654369ac6380503c620ae6ec5c6048cc5c05a0ac59b4121c57678aac55a2346c5321e52c518da20
  | 7, 12 => 0xe3efa473e3d9d697e2e25028e2bad37ce29286f1e238abade2269ec9e18f4f1fe17c80c5e0f8803fe0a04c60e07e1902e01c9ac7dfdd4bbcdfb58e84df2f56a6de8d753ade635fcdde495e59de409382de297fe9de1a2cf5de1622acdda7b50cdd93bbabdd1950dedd18b4c9dca9fd68dc9f5b07dc71d6f2dc3ecb7bdc1e7956dc185a64dbf4f892dbef145fdbe64988dbbbd8b2db8b9fa6db8828b0db640746db57c61adb3971b1db126aabdae8fa02da7d8061d9ec8cf9d98405e5d969bdaed9653f2fd9521e35d90dbaecd8c02ba6d8aed5b3d7afbafdd74b9fccd73a597fd72631afd723b091d6dbf9d0d6724d8dd633f60ad57f5945d46a395dd3cffe8d
  | 7, 13 => 0xfaa06856fa2ef616f9bc3bd3f9b12052f9494da8f9450ecff93ef24ef905cab7f900f0f7f7f5358ff7cea0c2f7aedcd5f7470b40f6be1b59f6ba9977f6a6a6fdf64f3ef9f64e45d9f5e99d22f59aeb95f494a606f48dc47df44badfaf3e928d1f2c866d9f264f621f25e5fc3f10f8f43f0eb88a8f0bb5d0ff0b3f493f05a6807f04df056effe0a6fef875debeefdf988ee7470cdee5c41c7ee573222ee0f2c2aedacc351ed861738ed755617ed2790bbed11b001eca9b022ec3446d8ebadf43beac73b67eab87239ea2c7e8ae95de944e913cc9ce8b96856e7e1bd1ee7bf7392e776c717e6753491e5d3c32de59cc803e56d3d5be5661d35e485ba91e45caeae
  | 7, 14 => 0xffe836c7ffdf9f6aff68985bff002d24fee102d9fed634b2feca7ba8fdc784e3fd9b6b34fd3b8b21fcef2995fcead502fc792c06fc5978d2fc09642efbc92630fb8547f4faa106b5
  | 8, 0 => 0x136fccfe13172ba712afea60127e08431203cd3d11f56dd811aa665d10fb98ac0fd78a7a0f3fa5900f3ad1d20f0eb80d0e0815b50d82bce40ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c0d30c80bfe0a830b15f2c70b0609310a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c156509de22d10958a75709362f25092d7b59091c8009090539cd084ce4640833f081082f42f207db97c806f8520306eb5efe069910f8068a02260650719206313f6305dedabf053879fc05133d1404f8aa7204d9263804c06354048b09aa0449746d039fa6b503976f4402b2e7c0029f3d0301dbcf08018e46f80163536b011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x27dc96a027b71d742770017727335ae826e82b0126e769e826516308263c19f42629e4ba2603f20d25cf8ed2254a64ef252c39f924ebbc02247c3e7f2406283b23d8dc0a23d66c0123c8f7f123ba19b0237cdf752374e4992337f35b22cbe4a522a83ace224ab559209f6777204a082920413c611f62a8161f598dcd1f233dd11f1de2f31e9031351e4a28f41e1f0c7f1dedaf2f1de9b2d51cb620801c4f9d401c21cf931b7a5e6c1b5837d81b23c1681afe2ed51ab0bdc01a80a4a91a3c9bce19cec221198c7073194af0fa18f6971718d249fc188416221795e8971783eafc168f19c11526407d14e4c638144d75e413e066d313d5d6711398ef5013741cbf
  | 8, 2 => 0x3c47a3c83c1a0eb13bef7fd43b6203c23ac240543a93fdb63a5d6d8d39d18c6139b58883394fb8b437db8c5937839df3375cae673674907336703f8936650291357b370535758c3a353ad8eb351f4ba5351f28e734f24128340a2dc333fa8a6f3380ffa7330faf92326090e2322fe9df31cd2cc2315b8c383157935130f8a7682efb36e42ee480802e8161812e5ad0f42dc2dfc42d85324f2c75d4d22c6d94d32c6412602c54b4db2c3f58a52c05ae5b2b7606152b6edaf12b6276682b57d14a2b1fd4852adb030f2a709c152a4383fa2a134ad92a03bd0c29c14690299e18fb2993b03c298a64c9294880552946da27292cd5a028f77bf628c93b4a28c111d3
  | 8, 3 => 0x5259d3f651e8ca485169f3c25148bef550d3f8894f67b15a4f47666b4f3dc68f4f23b3f54ddd2f934d60ad1d4d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934b8bd0864b7de2204982a83a48c49ed048812873487a726248262bfc4824f9f147b97a1f47aeab8247aa8650479eb2bf4732c7a14719203d4674aa7a460f732745c4a49d455186bb451304ac44cc331244bce07c44a1f91243ce3f7143007ac441bedf3841a5e610416b83fa41579f7d4127055140fbaa51404f1c0b404bf1994005044c4004bb263ff68f7c3f465bba3f3c68383ef803273e95daab3dc259163d64d1663d5b38783d4653de3d421e443d0801793cecc7523c82caf53c72e43a
  | 8, 4 => 0x66a00faf668492776673a3f36633c4bb661c891c65cf86ba65bf9eef65a9e554658d4dec657e3cb1650d018564ea79b1642c250c640b0b2163e0daa36341849a632cf89862e4a82462e15165623d59bb61f6fab761cbcfb861ba2ea6619d587e61437d3a611f4c955f9c88fb5f0070025ec4e5225e7a70745e46c38d5dfdfb1f5df356535df314645ccd19515c2d31435b9300ff5b642e405ab1743c5aa50f235aa362225a9e160e5a04d7e259ad0f6d595bcad858d9d4175863acf857f54dac57b36da457071c3856f6dacc56d70d6f56cab362566fec935566f34b5531749d54faa4b6547a381d53f2a6e1536d36bc53580fea52d9dbb352c743405288adbf
  | 8, 5 => 0x78dc266778bbf1df789c2ad67761408c775fe21d7703944876f5200b76ccd572769239d8768084537656ba3b765248257610422375a3384475835276757c98e97579939174e40e3c744b2fc67433b9e774202eff73f2d57473f1f2d173c806ee737eae2a733d97b7731551ac730253f47289c442723112c2722f1a60712eded3709f29e0709007b36ffb47d66ff842d26fe334a96fdfd4706efb5b9c6e9f6f316e6019a66def1a866ddf9bf86dc9ac696d7021b16d097f346ce1db266c3fb0cc6c2af9786be59fe46bdfc9916b6945db6af684036a971b2969f7689d69a020e96990f250696c7d4d68cac957686b79bd6845dcd767c3833567887f66670c27f9
  | 8, 6 => 0x8c564a1f8c2c63ac8c11d1b58bf9ac1f8bd5dd3d8b313f378b0f80e88af104c38addefd28abc432d8a80765f891d8b73890870db887d9a7e87d44ae6878f7c00878bfb77873e4523873abcfc85f394f385618e778517eb8785096e7584c7ef06847d64f584515c628418d0d183eba4b28335bccb82f60cfb82bdd06b8245fc6c81a0fddb8162dfe380f8674380bf2f2980a4cea9808328c3805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677edfe1557eb1fcf27e66cd0b7e29b6107e22d36f7e1a41d17d8efbe07d7af2fe7cd1c3137c5b23ec7bf5a68f7be224367b34b1e67b0410d47a7d51517a73dcc57a72d5957a55ec8979eac4a4796de2c7
  | 8, 7 => 0xa1f93924a0996627a08a9f8fa0580e3a9f9d36f59f7083209f665d639f1e214a9ee876949ea809f79e87d3649e80c2f39e5286c59ddc40279dbed3489d99e6009d7dd3be9d74f3089d5b548d9c702a6a9c5f7a039c2db8489af4a6149abe4f199a74c3bf9a6fb1559a2e810c9a24df7599e605dd999d40fd9953801d98a02c33988a940b983b62c497c1956c97a08bf0971576b395f6170295a5e4029575775e94ba15be948b20549462b9ff93ed392e92e0a5cc92b76c1d924c0e449247594f916cbbed913ca0a890ca03d590bdf75290bb5efa904481bd8f7b7f1a8f50254b8f2bc7448e53f6198dbb17a38d9263128d8d8c8c8d7050208d6196138ca08ee2
  | 8, 8 => 0xb917cd8fb91526ddb8e99161b8d96746b8a6039ab77b7096b6b9fdb8b5f3d32ab5c96880b55cf615b3a73663b38388a0b36f1e86b359fd8cb2c3d893b21132e4b1b07a29b1835a13b0ba412eafe6373aafb0dd90ae97cbcaae42d19aae320383ae0840e0adb40031acd12ef0acade3f4ac905a35ac88f15aac6a2aeaac36fad4ac0707d9ac03c689abd1ae2faba72f48ab8343f3aa0ea173a9dcb0daa9167427a8836763a87d0737a86d7689a854886da8249728a81a4110a7da70eca7b45779a787170ba7451c10a7325707a729c84aa6c36e48a6980beaa641cd3da6132c8fa570bcdca51d260fa4c972f6a46d1040a437b696a4219285a2bcd0bba2856c09
  | 8, 9 => 0xcb4cccc0cb22ca65caea6e3dcaada87dca5fb61aca247a61c93813c2c88e04d1c887f139c8056c20c7d6cdfec7b2b977c78ef939c74fc98cc749d4ecc712a95cc6961c3bc5d12534c5abd254c57678aac550af1cc4fea445c404d970c401c7bcc3c94e1ec3b2d527c397ce49c35c2706c31a71ffc30c1d85c2938dd3c25b793ec24a4dcbc1c961a3c1c7c6d9c1a17268c11ea7c2c007f3c7bffa6377bf932072bef6fdbcbeaa9bedbe9151c1be46a967be3cff8dbe28080dbda79e73bccc0212bcb08eaabca76cc7bc96a868bc61b383bc493651bbfe3380bbe65413bb004d94baf6b536bac7e909ba5dd02cba193071ba1050b3ba09eb20b9b6b765b94a71c2
  | 8, 10 => 0xe1f7d916e1daa23be1b418c1e11b01c6e0d994a5e052c65fe02ff8c6dff6d8e6dfdc66f4df7e4a35df632782df3590d5dcdb46dbdcae7700dc73032bdc63cb42dc11c6f9dbfc84aadba8f6f6db9620ccdb22e5a3db194a79da40aaa2da3e4308d962ace9d8bf007fd866e599d85ec19bd7a55292d744e4e4d7202886d714b7dfd64c5e49d6069045d5a17579d5785759d56e1b5dd544fd3ed4950c5cd4555e61d4029aa7d3770f2dd3261dd9d2ffd68cd1d1994cd1866965d170931fcfe6bf07cfa4eee7cf2bfc21cf2a06eacee4c0d7ce984a8ace077de0cdfdc547cd8669b3cd75390ecd221a8ccd1d64afcd087d4bccf611f9ccb1442eccaea0ebcb56f0a8
  | 8, 11 => 0xf9305a69f8213c27f7e6f7f4f7e43a7df6b1a46cf65a6128f589f083f50052a3f4eb2b32f4ea3e47f4d53b27f4ae1d67f4a87c20f43ab31cf3481209f2d2750bf2becd6af2a17b2cf29f9c74f2355aabf16dda4df110d2ecf0cb414af0ca0198f0c94cbff07ed1b1efced22eefa70086efa22a00ef56e089edc89cd9ed4cb68ced407379ecd2ff23ec4d3744ec49cb77ec02065ceb6e52dfeb387d72ea35130de9ece1f0e9c11186e9b0e5b2e98d012ee955a311e92f5526e90c618ae8083267e7b46f4be7919837e646e807e6004226e5b9d19ce591dc4ae5443967e4f1973be4c3df4fe4491768e3e7eb29e39c45fae2b31bb3e28d7487e2699555e25122e0
  | 8, 12 => 0xffa59132ff42f187ff1600c5fe120a71fdcbb131fdae81a5fc481500fbb7c077fb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa15893b
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47dec9a6b6d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba227957f719d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x20018830480800c4182404006140c20100000000020018830480c00c60824020000000006000000000000185030804000000000000611012030030a061028000000001000c41824040000000000000000000180000000000000000000e000000000800000000020018830480c002408240a00000000000000000000001883048080000000006001204120500000000018018830480800000000080004881203
  | 6, 1 => 0xe0000000003000000000200000104424004081c406000000000400102031018018c104804000000000800000000040009020902f518d404c0c00c4182404000000000700000000020000000001c00c4a024060000000006001020a1018001620480c00000000080000000000000000000300000000010000000000c0002881203
  | 7, 0 => 0x3088a901800000000140000000006000000000d000000000280000150414000000000e0025101203000000a0810000003840c002c928406000000c1050000000002000001504040000000006000000e102000000000200000000010000000000e00000801020000060881000000000080000202202000000000b000040510180000048414000000000a000000000500000000038000000003400c22024060003806203
  | 7, 1 => 0x7082800000000040000000002000000000b00000000060000225080c0000000008000000a1020002c809018018440480c0000000016000000000c00014031018001a40480c000a00c406000000c101000000000000000000020000001820a0000105101000000000000000000010000001c204000000a1030003480901800000000100000000000001649420300000000000000040440400000822020065101203
  | 7, 2 => 0x90810008140480c000102c4060000054105003106090100000304408000020a202000000000400000000018000014441400000822020000016103000000000080000000010000000c202000000e102000000000180000048408008c8284060003806203000000000500000000010000a01c4060000000002000000000480000520414000000000200028c1203000000b08100000028404000b2024060046414203
  | 7, 3 => 0x508080000018408008a804406000000a10200024071018000004841400ca182406000004110500024031018001602880c0000014202000541220300000208808008501880c0000202204006500220300028071018019430480c00000000160002816203000000508080000050414000b0044060000000002003008a90180000000000000000000e000480620300000070808000020440c00000000080000041101
  | 7, 4 => 0x280710180000000008000002c20a0000005105001b20a10180000304408000901c406000000000b000000b08100000048408000d182406000000e10200000070828000002841400000a8202000480e20300000000018008102880c000028820a000291520300000000020008503880c000000000a0000101105000000000000000000024000000000a000000000700000000020000041040800000242040000000000
  | 7, 5 => 0x2088080000000000000000001a00000c11020000060881000000000240000000002000000c101000000000500000038414000020220a00000c1102003120b1018000000001c000000000e000000e1020012a0310180000200408006082c4060000000003001b20a10180000414404000b128406000000000b000000908280000000010006480c40600068c12030000003082800c105880c00c41aa4060000000000
  | 7, 6 => 0x10a0a1018000000002c000001420a000000e10200000070808000000000800000a8202000000e10200000050818000005840800002082040060085203000000508180000000014000502440600000000020002809101800000184040000024206000000000a0012a071018018015480c000008220a00204c12030000020882800c145480c0000000004000000000200014011018000001840800000000000000016101
  | 7, 7 => 0x100000048404000000000e0002901203000008208100000000024000020220a0000014101000002a08280000048414000000000800000021010021a0a1018000000000c000000000600000161050000020882800000000240000000006000010510500000000018008105880c008a82c406003540620300000000050018105880c000a0244060000014102000006088100000048404000000c20a0000080103
  | 7, 8 => 0x18000000001c0000000004000000210300000240828000041440400000000020000000007000000000380000000010000000000e004605520300000000018000a00880c0000000004000000000900000000020001600880c000000000200635012030012a0a10180000048404000000001a000001210200000a4082800c905080c00c6a02406000000e10200000090808008504880c00000000180000000000
  | 7, 9 => 0x2320a1018000201880c00ca004406000000000d000000000600000000004004a92840600059012030001c80901800000484080000000004000000000200000808810000000000c000000000e00050d52030000c809018001a40480c00000a820a000000000c003006a90180000150414004a824406000000e1020000c809018000000002400648244060016494203000002a0808000000001c00002022040000000004
  | 7, 10 => 0x4071018000000001c0000000006000014c10100000000010000005840800c082c40600000c110200000808808000a01880c006a8244060005802203000040710180000000004000000001a0060416203000000000200000000000000500c4060000105101000aa809018000000001000c41aa406000000000900000000068000201880c00ca004406000001210100000808808000a30480c00000000000003901203
  | 7, 11 => 0x8000000000c00000000000025006203000000000380000000020000000000e00654c12030018203101800000000000000014204000000a1050000000001800000000040000082202000285520300000000018000001840800000000080060416203000000000680000000010002a804406000001210200000000018019430480c000502c406000280e20300000000058000000000c000009020a0015055203
  | 7, 12 => 0x68000000001c00050284060000006102000000a0808001601880c00000000080030455203000004888280000000000000b00c4060000041105000000000380000058414000020220a00000c11030000000004800000000000000100204000000000100000a40828000040440800000142020030416203003106a90180000304408006c828406000001210500000828828018940480c00000000080030406203
  | 7, 13 => 0x10207101800000284080000000008004540e2030000409101800d825480c000008220a0000812203000aa0b1018000000003400000182020000014103000000508280000008408000001c20400000000000012a4a10180000000034000001c204000580e20300102031018018440480c008a80c406000000000c00000808808000000001c000002220a00620d520300028051018000e05880c00c2202406000000a101
  | 7, 14 => 0x9082800001504040000000006000001210200000000010000000000800000000080000000009000008288080000058404000008220200008062030000000002800000284080000000000000000610100000000010001425080c0000000004000480a20300000050828000000001c0000082202000000000a000000000580000000024000002420a0000016103000140910180000000030000000000e0000000009
  | 7, 15 => 0x21205101800005204140000000018000000000000182091018001225080c0000000016000000000b00000060828000000000c0000182204000010110100000000018001405880c000000001a00304122030021201101800004044080000000002000000000500000050808000203880c000a02c40600000121020000080882800000000100000000006000000e10300000000058005925080c00c6a02406000000e101
  | 7, 16 => 0x808810000000000c00c222a4060005501203000000908100000404404000b02440600000141050000000005000004044040000000016000481620300000000008000000000c00000000000001901203000000b081800000584080000000014000000000300000000050000012041400000aa2040000012101000000000180000058408000000000800000000050022a0a101800000000300000000004000014c101
  | 7, 17 => 0xa208080000000004000101c406000000000000000000018018105880c0000014204000004810500000000018000000000c000500c406000010510500000000038000000001c0000000008000000a102000000000380000000034000002c20200305092030010209101800000184040000000008000080620300328011018018445480c00000a820a00000000070012a4a1018000001840400072024060000054105
  | 7, 18 => 0x182031018005415480c000029820200000000010000000001000004044080000000004000080e20300000070828000040440800000000000000000001000040910180000000004000d20240600000000070032a809018018930480c00000000040000000005000000000300000028408000b2124060000006105000140710180000000014000a814406000005410100000000018000040440c000000000e0003901203
  | 7, 19 => 0x18001505880c000502840600000000040001c031018009525080c00000000140000000007001322a10180000414414000000000600028022030002c031018000e01880c0000000000000001610200108429018000000001c000a9824060000000007000000000080000000030000002420200000000060000c809018005415480c0000202202000280e2030000000000000000084140000000000000000a102
  | 7, 20 => 0x1800000000140000000014000001610500000090818000000000000c220240600611012030000007080800000000000042a024060000016102000002088080000008408000000000e000000000200000000060000000000000000000080000000007000000000380000414404000b01c406000000000300308809018000040441400030aa406000000a10200000000018000000001c00000000080002816203
  | 7, 21 => 0x328809018008421480c000000420600068c120300000000050000000001c000008220a006110120300004091018019440480c004280440600001011020001409101800000384140000000004000580e20300000a4082800000184040000000006000000000700000000050000005840800000000060000000007000000000200000000004000000000e000001410200000000000000204880c00c2202406001540e203
  | 7, 22 => 0x580000058408000502c406000000e105000000000680000000034000a02c406000500e2030000000006800000000300000208204000005410500000208858001401880c0000028206000000e1010012a8090180000404408000000000c000000000200014091018001401880c0000000004003250120300000070808008502880c000000000a000014c101000000b08180000000014000000000a0000054101
  | 7, 23 => 0x240310180000000024004a81440600304122030000000001800d8104804006090a4060000000007000002a0808001201880c000020a2020015414203000000b08080000000010000000c204000000000d000000000180000304408004a8044060000014105000002a08080000414414000000000e00000000010002807101800c104880c000020a20a000000a1020000000001800c900880c0000182204000010d101
  | 7, 24 => 0xaa0910180000000010000001c204000001610100000a60808008505880c00c222a406000000000300000000020000015040400000000060000006105000000000200000058404000901c406000000a10100000000038000000002400000000020000006101000000508100000028408000b0244060000000004000000b0828001203880c0000202204000000000b0000003081000d540480c00000000020000041101
  | 7, 25 => 0x34609018000005840800000000160000000004000000000280000058414008480c40600068c120300000000038000a35480c000000000000254c1203000000b081000000000000000000008000000000100000030828000000000c0000182204000001610100000000038000002840c00002982020000016102000002a080800d500880c000021a202000010110200000070808001604880c00000000060000000003
  | 7, 26 => 0x20018105880c000020220a000000000b000000b0810005415480c000000000a000000000d000000000100000050404000002c2040005012203000002a0828000040440400000000060000105105000280910180000000008000000000e0025416203000000000380000000034008481c4060000000009001920b10180000520414000002c2020000048105000000000180000404414000001c20a0000054105
  | 7, 27 => 0x90810000a40480c00001002040000000005000000000480000018408000000000e000000000b000006088100000414404000520240600038062030000000003800d505880c0000000008000000e10200000208848001501880c000000000a000010510100000090810000005841400000000100021085203000002a0808000005840400c082c406000000000100000030810000000001c000000000e0000000007
  | 7, 28 => 0x120000016103000140110180000038408000000c204000000000900000848828001a30480c00000000080060095203000000000180000000014000002c20a00000121010002a0710180000028414000a2124060000000005
  | 8, 0 => 0x2a08280000404408000000000a000000000200000000010000005040c0000000016000005510300000030818000003840c0000014206000005510200000808818000000002c000000000600000d5103000000000100000000008000000c2060000006103000000000100000000014000018220600000d510300000808818000003840c0000182206000010110100000090810000000000c00000000060000006103
  | 8, 1 => 0x608818000001840c000000c2020000095103000000000580000000008000001420600000000050000080881800000000080000000006000000e10300000000028000001840c000001c206000010910300000428818000005840c000000001a00000000020000009081000004144040000000002000000000200000000008000003840c000002c206000000e10300000428818000000003400000aa2060000000005
  | 8, 2 => 0x28000030440c0000202204000001410300000000058000005040c0000108206000001610300000808810000000840c0000000016000000000b00000608818000040440c000000000a0000014103000000000080000404414000000000800000151030000007081800000000280000000004000010110100000070808000000000800000000120000000005000008088180000000004000022a2060000016102
  | 8, 3 => 0x280000000008000002c2060000015103000004208180000414404000000001800000000000000005081800000584140000000018000001210300000648818000000000c0000182204000000610300000608818000000000800000000080000000002000000000100000000004000000000400000c910300000000058000000840c0000014204000001410300000428818000000001c00000142060000000004
  | 8, 4 => 0x848818000041440c000000c202000000000d00000000010000000000800000282060000000001000004a0818000005840400001822060000000007000006488180000000004000000001a000001210300000000038000035440c0000024206000001510300000000008000025040c000001c2060000000001000000a8818000000000c0000108206000000000100000090818000004840c00000000020000000002
  | 8, 5 => 0x600000000010000002c206000008110300000408818000001840c000000001600000000050000000001800000484040000014206000001210300000000018000000000c0000000012000001610200000050818000000000c00000000060000101101000000b08180000000014000002c20600000d5103000000b0808000030440c000001c202000000000a00000000018000042440c00000000080000000001
  | 8, 6 => 0x628818000000002c000020220200000c91030000000001800000184040000000004000000000b000000000080000000008000000000e000000000100000000010000000002c000001c2060000000002000000000500000000014000000000a000000000100000000008000000000c00000000160000081103000000a0818000000002c0000000004000000a10300000828808000000000800000000080000000005
  | 8, 7 => 0x280000000004000000001600000000090000000001000000000340000014204000000e10300000428818000000000c000000000a000000a10200000000010000000000400000822060000055103000000308180000038414000000c2060000000005000000708080000000008000002c20200000c510300000000010000000000400001aa206000000610500000000010000001840800000000040000055103
  | 8, 8 => 0x8088180000000034000001c20a000000000200000808818000001840c000000000800000d410100000828808000030440800000000040000000000000000000280000038414000020a20a000010110300000070818000000840c00000000160000101102000000000080000000008000000000200000c910500000030828000002840c00000282060000000001000000000280000000010000000000e0000006102
  | 8, 9 => 0x1840c00000000060000000005000000708080000104404000020a20a0000000004000000108180000000010000002c2040000014103000002a08180000000008000000000600000000090000001081800000584080000028206000000610100000000028000015040c00002022040000000005000000b0828000003840c000021a2020000012103000008688180000000004000002c2020000000004
  | 8, 10 => 0x100000000004000000000a00000121030000000005800000000080000128206000001610500000000068000004840c000000000e000000000500000070828000040440c0000000008000000e103000000a881800000000040000108206000000a101000000000080000414404000000000a000000000100000030828000002840c0000000002000000000b00000000010000032440c0000000002000000a103
  | 8, 11 => 0x280000000014000002c204000000000500000000020000041440c0000024204000000000900000000010000043440c000000000000000c110300000070808000025440c0000000006000000000b0000003081000000000040000000004000000610300000868818000042440c0000182206000000a10100000000008000000001c0000024206000000000100000000008000001840400000000060000000001
  | 8, 12 => 0x2088080000000008000001c204000000e10300000000010000010440c000000000a000008110300000000018000004840c000000000a0000016103000000000280000000008000000001a000000000000000208818000000000c00001822040000000002000000b08180000000008000000000a000001610100000070810000001840c0000000004000000000100000050818000041441400002122060000000009
  | 8, 13 => 0x18000000002400001282060000000001000000b0808000000001400000000020000012103000000b0818000031440c000000000200000c510300000000008000005840c00000142040000115103000000000100000000008000001420200001011030000000002000000000080000000016000005410100000000018000000000c00000000040000081103000000b0828000000000400000000040000000004
  | 8, 14 => 0x5800000000140000082202000000000c0000003082800000000100000000004000000a10300000000010000000001c00000282060000000002000000000100000028408000000000a0000000000000000508180000000000000021220a000000210300000000048000005840c000000000a00000000010000000000000000000040000000004000001410300000010818000000001400000000060000000005
  | 8, 15 => 0x3081000001504040000202206000000a10500000000010000004840c00000000160000000002000008288080000000008000000000400000000050000060881800000000340000000000000001610200000000028000000001400000142020000000001000000000100000000008000001c20a000004110500000000028000000001000000000040000000009000000908100000000020000000000a0000012103
  | 8, 16 => 0x10818000002840c00000042060000012101000000000200000304408000001c2040000000001000000000380000058408000020220a0000016103000000108180000104414000020a20a000000e102000000000580000000014000002c2060000006103000002a0818000040440c00000a8206000001210500000000008000045440c000000c2060000101103000008088180000018408000022a2060000000001
  | 8, 17 => 0x86881800000000100000182206000000000200000000008000000001000000a82020000006103000008088280000104404000000000a00000000070000009082800000000100000202206000000a103000000000480000000014000002c20a000000a10300000050818000040440400000000040000002103000000000080000028414000012820a000000000d000000308180000104414000010220600000c1102
  | 8, 18 => 0x50828000005840c0000024202000000e10300000000010000040440c0000000016000000000200000608818000000000c000000000a000000610300000050818000000000c000020220600000c11030000020882800000000140000182206000000e101000000000280000000014000000c20600000000010000005080800000000100000004206000005510300000000010000000001c00000a820a000000000d
  | 8, 19 => 0x10818000030440c0000014202000001610300000808828000000000400000000120000012102000000000100000048414000002c20600000000020000005082800000000140000000002000005410500000000018000000002c000002c2060000016103000002088080000000008000000000a000000e10300000000058000040440c000000000a00000c110300000208818000000000400000000020000000001
  | 8, 20 => 0x28000030440c0000000004000000000b00000090810000005040c000000001a0000054101000000b081800000000080000128206000000000100000000010000000003400000000020000095103000000a0818000002840c0000000012000000000500000000028000000001c000000000a0000095103000000b0818000000000c000000000a000000210300000000018000040440800000000160000000001
  | 8, 21 => 0x10000000840c0000000008000000000200000828828000004840c0000000008000000000000000000028000000000400000242020000000000000000000000000018408000000000e000000000100000608818000000000000000a820a00000000040000005081000000000040000202206000000610300000010818000000000400001822060000000002000000a0818000000001c00000000160000000002
  | 8, 22 => 0x10000030440c000020a20600000121030000007081800000000000000202206000004110500000828818000001840c0000000002000000000400000428818000040440c00000142060000000005000008a88180000018408000000c206000000000200000050818000040440400000822020000016103000006088100000150404000000000e000000000d00000090818000000001c000001c2040000000000
  | 8, 23 => 0x20000000000400000242060000101105000000508180000000004000002420a000000000200000000050000003840c000000000600000000090000005081800000000240000000004000000210300000000010000000001400001822060000000002000004a8818000000000c00000000020000000002000000108180000000034000001420a00000c11020000080881000000484040000000000000000e102
  | 8, 24 => 0x1410300000000020000000002c0000000002000000000200000050810000000003400000000020000000009000000b0818000040440c00000000040000000002
  | 9, 0 => 0x100000000008000000000a000000000100000000008000000000c0000000004000000000300000000008000000000c0000000006000000000200000000018000000000c0000000006000000000300000000018000000000c0000000006000000000300000000018000000000c000000000a00000000020000000001800000000080000000002000000000500000000018000000000c00000000020000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 5 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 6 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 7 => checkCutEntry dom_89 roots_89 5 s ws hint
  | 8 => checkCutEntry dom_90 roots_90 5 s ws hint
  | 9 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 10 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 11 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 12 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 13 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_89 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_90 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 510 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 510 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 363 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 363 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938382020995283322331463680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101146__k11_aux

theorem PEqualNP.Outside.V_meta_101146__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938382020995283322331463680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938382020995283322331463680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101146__k11_aux.upper, PEqualNP.Outside.V_meta_101146__k11_aux.lower⟩
