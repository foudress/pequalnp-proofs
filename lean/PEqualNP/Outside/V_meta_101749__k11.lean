import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101749__k11_aux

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

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfcc0fcc000000000fcc0fcc000000000fcc0fcc000000000fcc0fcc000000000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff000f0000000fffff000f0000000fffff000f0000000fffff000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfec0fec000000000fec0fec000000000fec0fec000000000fec0fec000000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffffa00f0000000fffffa00f0000000fffffa00f0000000fffffa00f0000000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffffcc0f0000000fffffcc0f0000000fffffcc0f0000000fffffcc0f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffffec0f0000000fffffec0f0000000fffffec0f0000000fffffec0f0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffffffffffec0f0000000fffffffffffffffffffffec0f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_46
def pairsG : List (Nat × Nat) := [(6, 38), (10, 42), (12, 44), (14, 46), (34, 38), (34, 42), (36, 38), (36, 44), (40, 42), (40, 44)]
def r1sG : List Nat := [6, 10, 12, 14, 34, 34, 36, 36, 40, 40]
def r2sG : List Nat := [38, 42, 44, 46, 38, 42, 38, 44, 42, 44]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [39729121471014]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000154000001540282800002828444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc30e3343b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffaeb757b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (16, 48), (20, 28), (20, 52), (24, 28), (24, 56), (32, 48), (36, 44), (36, 52), (40, 44), (40, 56)]
def r1sG : List Nat := [12, 12, 16, 20, 20, 24, 24, 32, 36, 36, 40, 40]
def r2sG : List Nat := [28, 44, 48, 28, 52, 28, 56, 48, 44, 52, 44, 56]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39668522163248]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe5991ea5
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11001100110011008080808080808084444444400000002222000022220001000100010001000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331bf8007c003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bfd6afd52b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_60 == dom_60) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 40, 41)] (by decide +kernel) (by decide +kernel) low_46

namespace S_61
def pairsG : List (Nat × Nat) := [(9, 41), (12, 28), (12, 44), (13, 29), (13, 45), (16, 48), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (24, 28), (24, 56), (25, 29), (25, 57), (32, 48), (33, 41), (33, 49), (36, 44), (36, 52), (37, 45), (37, 53), (40, 41), (40, 44), (40, 56)]
def r1sG : List Nat := [9, 12, 12, 13, 13, 16, 17, 20, 20, 21, 21, 24, 24, 25, 25, 32, 33, 33, 36, 36, 37, 37, 40, 40, 40]
def r2sG : List Nat := [41, 28, 44, 29, 45, 48, 49, 28, 52, 29, 53, 28, 56, 29, 57, 48, 41, 49, 44, 52, 45, 53, 41, 44, 56]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [40772345338928, 27544299253788, 40789658578985, 44036721810476, 23146202214428, 39668537960752]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6931935d
  | 5, 0 => 0xe335c3d379ad02ed788d0285782e51cd75f1a61030ead96720f2b41e
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888033003300330033cc00cc00cc00cc03232323232323232cccccccc00000003333000033330000c800c800c800c803030303030303030
  | 0, 1 => 0x303030303030303cccc8888cccc888800033330000333300000000cccccccf000300030003000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3257c53b25053507a5250795325875320765325405
  | 6, 0, 0 => 0x325075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19b32c8fe1f8380f03e3f67dfffc000001ff8000c03e3c079e
  | 0, 1 => 0x1c3f86119bffcffe007c00fffe00001e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39b32c8aa1583aaf53eff6fdfffeabacabffa9aad53ebc2f9e
  | 0, 1 => 0x143d061bdfffdb540054005514942a9e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x6d6fcf81
  | 5, 0 => 0xe3c1d732653667d8145017b203425ce7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(6, 38), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (16, 48), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (24, 28), (24, 56), (26, 30), (26, 58), (32, 48), (34, 38), (34, 42), (34, 50), (36, 38), (36, 44), (36, 52), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [6, 10, 12, 12, 14, 14, 16, 18, 20, 20, 22, 22, 24, 24, 26, 26, 32, 34, 34, 34, 36, 36, 36, 40, 40, 40]
def r2sG : List Nat := [38, 42, 28, 44, 30, 46, 48, 50, 28, 52, 30, 54, 28, 56, 30, 58, 48, 38, 42, 50, 38, 44, 52, 42, 44, 56]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [39729121471014, 39677145652272, 37478122265648, 28682364790300, 24249992228892, 37443895832618, 44075191770160, 37443895832620]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 26
  | 6 => 18
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x466f8975
  | 5, 0 => 0xef7eb60cda29c5d9bcc42c3ab916002eb88e7d9fb6cffbabb4e09519b20430949bf2f7f8915cd8778c8fef7d87871d387b5fe0e678657e985520dbb9512dd5fe4a70dfc03b0dd74531c95a62303f19ef2e345f44289078e8226651e71a3d9d9117b655ee0d4f1233
  | 6, 0 => 0xeffd9163b88e7d9fa4e5cfac9e7b792b9c08994085d3f3cd7d2307bf616ad6cd5f32b75e43894f773ee0119020b8053b1a3d9d911a38d81412ad22850c99170a02274ca801faf53b
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222222222220001555400015556aa82aa82aa82aa84444444444444444aaaaaaaa0000000155540001555400028002800280028004440444044404440
  | 0, 1 => 0xaaaaaaab555511115554000222222222aaaaaaad4445444544454440a0a0a0a0a0a0a0a0154015401540156a802a802a802a805050505050505050
  | 0, 2 => 0x22222222000000015555555554015402a802a80000000005555444455554444aaaa8888000000015401540154000000000088880000888c444444400000000
  | 0, 3 => 0x15555555555540002a2a2a2a2a2a2a2a5555505055555050aaaaaaaaa0a0a0a15555555511111112a002a002a002a005500550050005000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x1d0495a8e624a14629208a31251151248b7a8c4882944941dea3124eb54a0867a8dc24a14624a1aa31258851a48b328c4822946941cca3114245
  | 5, 0, 1 => 0x49441ea24a1af51a510328c59411449411ea31116a518b08228c4945d6824a1eb6155045
  | 6, 0, 0 => 0x1892823d8031250751d0494118034a0865f0c494118624a08a6188a94118031251051893d4118624d504600c4822947c12504618928091803125045d8c49411b43125046
  | 6, 0, 1 => 0xe824a14024a08f5
  | 7, 0, 0 => 0x3125045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc4cd33ff003ffc3fcfc0eccb3ffc000000ffc000000f000cc33
  | 0, 1 => 0x3fffc0effc003bfffc0eccbfe3fc3087f0fc1e03c0f8700f3d
  | 0, 2 => 0xfc40003fff03ee0000000efff3038000380f000fc400300e0000
  | 0, 3 => 0x3ffffc01fb3efc70fffdffc3cf7ffccb300300fb80003c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd84cd31b6002bfdbfcfc9eccb3ffeabae49ffd448154f096cc33
  | 0, 1 => 0x15452dffff727b76ddbeddbfa3683085b0ac1e93d4f9725f3d
  | 0, 2 => 0xd848923ffffffe9280aadffff7b7eab8fa4f53e48000209e88a3
  | 0, 3 => 0x3ffffff7fb7eff7bfffdfffffffffeefb69354fba4f53e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
  | 4 => 1
  | 5 => 18
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x18ff61a4
  | 5, 0 => 0xeffd9163ddf667acdd689e26ce9ea68eca011d10c492eaf1b26930b29ec973069e7b792b98532ea095bc81018a42ac8385d3f3cd69386e264c93db9b4bb708f843894f770c99170a
  | 6, 0 => 0xfd6d7d12ef945754a21300478159b5294a8681084a759e842957f7c7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x800010000000000000080000000020000000000000000000000000000800010000000004000000000
  | 6, 0 => 0x10000200000000080000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 18 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 18 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (9, 41), (10, 42), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 49), (18, 50), (19, 51), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (23, 31), (23, 55), (24, 28), (24, 56), (25, 29), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (32, 48), (33, 41), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (40, 41), (40, 42), (40, 44), (40, 56)]
def r1sG : List Nat := [6, 7, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 40, 40]
def r2sG : List Nat := [38, 39, 41, 42, 43, 28, 44, 29, 45, 30, 46, 31, 47, 48, 49, 50, 51, 28, 52, 29, 53, 30, 54, 31, 55, 28, 56, 29, 57, 30, 58, 31, 59, 48, 41, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53, 41, 42, 44, 56]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [29751828164636, 44131412420138, 44075207960880, 40746743110700, 38582146052134, 39729121471014, 40798282068009, 40772378175024, 25353816124444, 44139968800300, 44045345299500, 37443979782438, 37478138194224, 38547719204906, 25353781850140, 29751913229340, 27578574972444, 40780969024564, 44096683646008, 25353865736220, 39677161449776]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 12
  | 5 => 105
  | 6 => 749
  | 7 => 426
  | 8 => 30
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeaf41d66dc639042dba2bab7b51fab41abf93ec49f25b2ec9d6058c763aab43644d1a9f42ee57bae25d30b480853832d
  | 5, 0 => 0x9799829d94d7a88c8f4176b68b0b074c859233a7855a5ec0853937df7e94501a7e5a75b37d4f84c87cbf033e7af26481795e783f75cff03a6b3eb8d66b2117f4666bf8a2662bfc1364f86c2c61d51b7e6192c967604c2f1d5f5124165cfabdd8561c94aa50eeb5074ba9d39447f603fa46d48fd9465727454606e225457a8313436ee4953b7055253b6b60013af4bcb23a32a9983a233e0b371aaba62e0dbe5526b3db85244278ac2426e6d5227aa822219321532146c89020488c00202215df1d14025e1b879f731a35a9ec1a16488e19b9f28d18234e611212c3fa1170c20a0f17c56a0b1c307609bdb5bb0830d45e05bbdc2b02e354b5025315ab022987b7
  | 5, 1 => 0xfdb85797fd93b713fc4d1cc9f83a854cf82380f9f14d79b6f0960d43ed67e663ed5a4f87e962c951df283db2dd446da2d8e223add8c44284d8acf3f8d7dc4a2cd5712b8bd4c37509d30dcfb8d16758a9ceabc10ace263c6dcd1643f9cbb7cc7fc2f2f18fbfe0aea9bfad78c3beafbb1fbb98ecddba346190b6fae8e0b6e8e97dae779337ab23472da4228cf3a2ff1743a06713569f6a72559e8c9e819d395d939a6aa0e0
  | 6, 0 => 0x1769e4221768cf8b1746a36f16e4096e16101a2314409076142861a113b13c8e138b2c4d13244ead13115dd912d8e3c812bf73eb12b7be2111d3f4b711b98cfd113550d411210d190f856abc0f7412130f47b66e0ecd8dd70e1b8dce0d5c2dd90d50eb7d0d00b0500ca5de4b0c73f20d0c5be1980c3118350b9d9bb50b8dbacc0b7c470e0b5c9e590b59fd7b0a5b58820a5a9dcf0a37a9f3095cee99094cec42090ca4c608c78f8508a115d8085f251307b4d75d079a1363071ebcc606de02a206b6b959068b2e44061ec7a90618093a04ee497a045abc41044924e60434951c031706ff0207ae4701770a7301767e4a01766d810056d6c50010041b000d3fda
  | 6, 1 => 0x2c25485b2c076e612b7a1cfb2aef28452ae868082ae33e892a68e7fb294cfc6729450b2728b9c5e4286f4ff127a43a8b277a89f32701103d26ec1b5526aab89b265652fe264c30bb26135ace2608ac4425eb7b9e25999f732591c76d25825071257762602522ba3a24f266bc2436788624009d112352cdb522e4e3742279c58121ac820b21615074214a2d0221155e4a20a75a51208e510e20089c141ff093861f9fd7081f6445561f511eb71f4a28031e8136e51c44150a1bb968751bb087d11b4f49211b1e7a201ae7fbd11a9dc9601a81704b1a5e63101a3020dc19af0e96190aaafc18d450f9188acc7a17b1544817a0522f1788ef501783d36c17744cf8
  | 6, 2 => 0x419260b7417b9a4a4155dacd40d19f5740437f4a3faff2113fa021c53f6a061b3ebf5c103e9d33a03dfc07773cf99d683ca896f23c67abd03c5d338d3bc9a6543b8623143b7a7d2d3b1ea6523ae66e3e3a8d85f339d4ef28397815b6395f96ae38f7a7cf38ef186338cc097538a997b938682f7c383ffab6382e8b0537bcebda3796d2f8374956833710c81936e7f0bb361d9e3a361d32bd35ab7128359d53f135604dd335389f9734be87043465e45b3459aef93426fff1340feda73376f899333c765832ea982232e2e9aa3202f7a331ffc3f7317c0015305bb51230251abe2fb5d0db2f5cbd842f0560702e4fb54f2d861d322cf5eb502cc6f9c52c625e17
  | 6, 3 => 0x598830bf58ec8b5b58e18e7558bdf1445875724e584258bc580f57e756654ff455ff2e3755e38a7e5527c5005511616d54c65b6454aaee14540d25dc53627e045343900352c4bc56522c2f29520d5c2451e844e1510dbc6750eeb50750e906c74fdef5c44f780cbc4ea2bd074e78d8a94db9c2c54d4c66a74cf01bbb4cc2d6d04c4635e04c2526b84b3060ba4a4de9fd4922247a490b118a48d89101485ac8da476d8aaf471e576f4710061746d9fd76469f38734687595b4666b990465d31f04619389b45ec42b745eb8b7045eb319d45701e224557a46445166e0d44e903af4495af1f448e9c83448677754421a80f43e1698743be6a8e43bdc42542ed00d2
  | 6, 4 => 0x6e8f62fd6e3138026dcb66586d3b379b6d11c6576cd7fb416c8189526bf8e81b6b9610316b48d6c06b0f70576afde7bc6a85f1cb6a36bc4969cd7c746960870b6915d84d68b84301689eda766821124f678e9f796724a5556723e75a670d796266d1242466c4c6f165d9ab4365c942966539ae4663e8e7d063b20ec3630c16d363024c6d62fa632862d8cb5d629542a9628b0288628562b1626416666247b46a62210416618bb5536078f6e25fe569a95ef79c135ede85a65ec1425d5e5c21de5dc250ec5d7c96365d5ec7d35d4025d25ceeb28c5cd1fa5f5c70547a5c2df5455c0373715b711d515b45a6f85a794e8e5a49f41f5a2cc3f45a1bbdf859d37501
  | 6, 5 => 0x82c0ac9d8280c95f82771924825b8c1e80f5fc9980a2987a801b2c618002ddb17fb334ef7fa181447f9e142e7f2faef77f0a86f57e8081947e6b005c7e2064b97e09b8877dffcae67de56a837dd55d6a7cdf2d337c5a51ca7bdf88aa7bc583277bb6c85f7b95687c7a99b4867a2269da79eb1b2979e743ee7983600479578df07935e1137913776877daf179779a8f9a76f1123b76e9cbec76c4269676b7804a7699a98e762b996976291f79760633f3759e1ba874867f457470988674391d8f73de60047317046472d43c1372962ff272472a7e71cfe87571ac95c371898f42715349d8703bd3726ff14a9a6fd76ce56fcecbca6f0a6fb16ef5db166e949cb0
  | 6, 6 => 0x99f4fa1499db1c5f98f98a9098e83418989fe9d8980c5c9f98075cab97b07d6e96e3c84d96b7b78a95bdb7e295ba234694afff55941c721c9419aea4933339f892f9ae4292f5b0a6928ecd3d923b94a0919631ea9180cfe591674873909c654490857e20903926a6902012399003d8178faebee28f93f4a68f54f8808f4be6f88ef96b888eb3be838e9d47588e7a40d78e777fa88de370b98db69eb28d904d768d517e338d2051f08ceb33998ce19b978cac7ac18c8eb2028c764f188ac8737d8ac431318a7a9db88a5e0e56898f820a8969485888b703e688a00637883d2e4d8815f7d887a505d887997d838711789f86b039ef84e7af0583b727ea82ee16fb
  | 6, 7 => 0xaf81c9c5ae7a07f8ae607326ae0e0b74add0281aad9d91afad81abe0acb6cb9bac9f7077ac670bebac3c988dac2f3536aba47018ab857edeab6e7098ab387394ab10e2dfaa5dbccea8dca043a87daad0a8758606a862aa31a8527f85a826a669a7dfe943a7b0e629a76b4f4da70aed3fa6d7c214a6b17e2ea6768364a655fa48a651a406a65095b0a49c6fdfa4374f60a4261954a406231da3c7f93da3b29f2fa3a0eb84a37295e4a31726e2a303ad69a22bb6c1a21d565aa213cabda20ba88da2033cf7a1dea0f3a1a60776a19fbf82a06fa8c19f67cab99f3919e79ea6c2f29e2dbe589cffc86e9c8c23ff9c029e899beb460f9b8625909b5bb1f19af07c7b
  | 6, 8 => 0xc2631117c2252c64c21cc1efc1438dfbc11a1cdfc0b000c2c058724dc050b0ecc013389bbfc27170bfb9dd08bfa11cd6bf7654e6bf6179e7bf2ee437beff635cbe0c0570bdeeac33bd8addddbccc3fbdbcaf6157bca3e7fabc5ccbbebc3bcf88bc38b284bbf07120bb61a7a0baa52b5cba839583b9d9c977b997a420b9417d94b892642bb878f4a0b853b2e3b84f911cb7beecdcb7328aa2b721a5bfb711908ab703ac90b6e8e97db68c435eb5a0a8acb533f09fb4f54b09b4c8bb29b46a907fb3d70346b371f52cb312af53b31267dfb28d0a91b2614162b2454cc9b23f27e3b1a7c4f6b13c9edfb0fc2df8b0790a9ab0560419afe57d61afd8040dafc276e0
  | 6, 9 => 0xdc67067bdb55ecaadab9d88ddab3238cda416baada3fbdddd96efa81d90b1697d8f8318fd8d7a20ad8ab21d0d791971dd660aba2d62a5effd5f4af1ed5e6e299d5729a07d4f151f6d4641903d42fe3e2d3d218a7d329cf76d22c0ad0d228ce82d1adc1ced19c6925d1840cecd106bb02d054452ace7b33b9ce68f660ce5d270ecde7a680cd96b701cd84ce96cd56adafcceca621cc7d1510cc798117cbf6500ecb1a2b04cafebd09c9f55571c90c04c4c8b38556c85bf6e1c85246a6c7f8fea7c7c869a8c7230208c6fa342cc677af25c621d4a3c614d73bc6062cb0c58e6271c57caec6c4e9218dc46d4402c403fe51c3cecc72c395e637c34137aac2b0c10b
  | 6, 10 => 0xf376a56cf2975e5df183bd6ff0e3bc15f0b188acf038ea50efe511ddee58d852ee297679ee07adcbee05fc0dedc6dd7decb2ef96ecada898ec46f312ec3fca8ceb5aa787eb582a0deb58211beb53de99eb412c1eeb0d7803eb045f26e9ce492de95e0499e9465b51e85bc3b8e807bb1ee802ba24e717b92de65553bee5d3fff0e542f83be50d3a86e4dee232e4d6fbb7e4af6b02e4960501e37a1297e368e5ffe3128638e2de9862e2a22ed1e203a75be1ff0cbae1abb9bde1712910e0db269ee08c37d7e054a0c7dfef47acdfd0b776de7fd5e9de683cc5ddc133acddb0c131dda81b4cdd9663e9dd77a033dd71a4dadd6a7e71dcf9d80cdce40062dc91ce6b
  | 6, 11 => 0xff9cf6eefeb28dccfe9be3d6fe6faf54fe6d91adfe42c9bdfe035558fdf6ab44fdda0474fdbc5e20fdaf3c84fda08b11fd93ab53fd90beb6fd85683ffd6e64c1fd3b8abffceac4e6fc62bf02fba06cc8fb9a1774fb7df61bfb7bd62efae848f5fabb26d6fa9321d7fa6851c8fa5c17f7fa59d27ef9d87076f9446187f7bd89f7f799725af78fbaa8f760f6a9f73451dbf7086efef66a3fbdf63f4529f5ece40cf5ad2c0ef59f4fabf59bd365f50b40bcf378519a
  | 7, 0 => 0x25db464a25029ba324c4815c241a19e723f30f8223d0090123bebf21233181132232fccd21f40ce02019f95b1f1e75001eb180c41e75c6c31c8b4a7a1c7f660e1c02e4e51bebd8d51b96e8611ae5543519c3701b1983ef5b196939d2181674c717c2485d17b1544817802805164e93da1558a5db14c25be714b7efae147be17a14445611122bc8a911ecc407116ebe31108cbea20ff672820f52f7e70ecd7e060de1f81f0db3a33c0d359d660c19eec00bf185b20b8161930b0c603f09d69a71093db6800934282e082a043d0701029106d33f7405a02dba059994e1046cf47e0451cc9a0402104d03be3f6102c7e1c6022dc36b01c0cf2f0122554d00653881
  | 7, 1 => 0x45d1eda14541e84844aae862443331984411bffa43cfd02242a809fe41f538a1419260b740fd5c8940fa3842409f8ab4408d44064066ab093ff9b6cd3fd89f2f3d4b1aee3cc117773ca8ff913c847ce43c2d8a3e3c2af9bb3c0c48d03c05e1c63bd5fbc93bcc4b8e3a9cdd1a3a2919be3908675938f6b3ae3889bf7235db239335c89bc935982e95352ef43834bd92e333ac49493357dd2733513a60333c7658323532a7321505a531bd3e1b31b30d7c315f0dca313507a630d6b16930c2219f30b17a1b30a94148304644a5301873803015b40f2cc710002c9d909e2ad2a9b429a772d928a5bcb4289aca2c27e4956726f8d6fa26ebfa1426c74c06265c5504
  | 7, 2 => 0x6bf88c416bee9c076bb673cc6a75398c69415288690b0d3968c0f37f67f04f8667108e52670bfc616640f86d655e0be1643af6726438425e63d8096f63b2ef386288740161d112ae6162aa7e60c081b760548533602cf47e5fecffb25f037e3e5eec2d245c0fa18f5bcd8fcd5b92ecf35b8b47325a0f56b159bf3e1358bcfd23574ecf15563d6c9d560409b255fdc57d555e780a552e066a54552b86538ed0be5310cae852fb4385527d3daf52652dd551529dc4509cfade4e7e3e764def43ed4d2885244cae6cf64c50a0f34c1adfbd4b8b4c2a4b0d46544a7e3c9549dab08a497b091348a30f48480f820f47e56217479295b946f3f1d64633febd45db6409
  | 7, 3 => 0x9c0a3ca09ba011c39b0132a1993e76f1988d5bb697e4107297941ecf977f3c5696ccd29d95546bd094ffe11f9492ddb2940855f6938a468191bd45d290dbaaa28fbe19f28ef731fc8d8425078d44af8b8c1ee6088b1d15ca8af19b8f8ae474e18ac1d3288a89889189d6b79189bfb9c887ec3b4887052ecb85b3ccb1859d96c684df166e84013fe783c2ed8d83b31a7d83a643c383199136824ebd768208b7c08128f3f38077f719804dee4d7db3707d7db0481d7a98c0657a05332c79fc07f6795af53878684e62773a3b4c7437449d7316fbd67278be2071e7969571e530e771bccea5711403f870dd06eb6f7a8d556f36b6b86ef5db166d7b8cdc6c96dad2
  | 7, 4 => 0xc3101f35c2afbfe3c21cc1efc18ac36bc182a07dc0b770c8c088584abfb0bb14be769f18bdf4d4f6bc79815cbc327097bb5f66ffbae78f97b9daa94fb9653685b8b93da7b7f96484b7794bf6b4f59f32b4552c9db3bd8432b2a876d2b19e29acb1838f47b14a7c74b0b62913afd73875aef48215ae607326ad7136f2acd99b96ac94bceeac584a90aba7945faa7ba693a99d0106a888922ba7e56db2a6bea662a68bd339a60dcd63a5fb4e81a5ef1c78a5dd0329a54975f0a42a80b8a3ac4ce7a396f37fa304b735a27129fca1cf80fca1c9ba37a0c6aa12a06ff038a022680c9fab6f719e60f45a9de491ff9dd97e959cee05e09ce2885c9c33cacc9c26fc24
  | 7, 5 => 0xea2c2158e9a376e3e9877a69e7baf5ffe620c3aae50d18f3e45de151e2a22ed1e2760958e1edd638e183f5d5e173acfee010dfbade77eca4de53bb01de355179de1a1845de0af868ddb2f137dd3b2710dccedae9dc851221dc06615adb5c5c89db27b5cbdadd5957da3ecbd9d8b0cf2cd7fdd228d7c3a15ed62a8a16d5f72ec6d5994774d505ba3bd3f2fbcad3bd1fd5d35f5289d2cbc550d2c7c583d271ba71d24ac501cff609b7cef2f817cedaf033ce26f5aacd95c2e0cc669043cb78c448caae28b9ca373dc7ca261786c9d81675c98e47ffc8fabac6c8a5ea29c840604cc7abb727c63fb68ec58557c3c5825014c575c09bc54d108ec4cca2acc3753fb4
  | 7, 6 => 0xffb3f673ff123350feeb374ffe6ba077fe3e3619fdf4a2a0fd76da79fcd4c3e5fc8f5eb8fc4e4806fc3c9b70fb1f0ac0fabb6945fab21684faa3a2ccfa4e329af9f9b931f9ee12aff8037aa5f542c7dcf4fa5cf0f3181916f2c3d571f1dccc71f183bd6ff10c8520f0ef3257f08e7f4af071128bf05ab396ef073491eeca28f2ee13b96eed6bfb6ded6973f8ed652011ece046c1ec4ae460ebf3dd49eb54f661eace13c6eac36ef1
  | 8, 0 => 0xfe971ab2f92dd199f61649e1f582bca8ee12c54deab44034e5f2c308df3078b4d43a869fc708d5a6c68acfd0c02871debc1d1430b749d50ab4743d2ab40748eeb158ad0fb03b1c5fa42346309393fe438ff96af677cbd1825d017f5149134c5c46d957713ef2c9303d084ce71957081117a485a0167ebc1d
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ee00ee00ee00ee000000ffff0000ffffffffffff00000000ffff0000ffff0000ff00fe00ff00fe00f0f0c0c0f0f0c0c0
  | 0, 1 => 0xf3f0f3f0f3f0f3ffffffefe00000000f0f0f0c0f0f0f0c000000000fffffffffffffecc00000000ff00ff00ff00ff00ffffffcc00000000ff00ee00ff00ee00
  | 0, 2 => 0xf0f0f0ff0f0f0f0fe00fe00f000f000ccccccccccccccccfeccfeccfa00fa00ffffff0000000000ffccccccff000000aaaaaaaaaaaaaaaafe00fe00fe00fe00
  | 0, 3 => 0xfeccfecceecceeccf000f000f000f000eee0eee0eee0eee0ffff000000000000ff00ff00ff000000cccccccccccc0000eeeeeeeeeeeeeeee00ff00ff00ff00ff
  | 0, 4 => 0xff000000ff000000cccccccc00000000ffcceeccff00aa00ffffffccffffffccffccffccffccffccffcceeccffcceeccf0f0f0f0f000f000ffcceecc00000000
  | 0, 5 => 0xcccccccccc00cc00feccfeccfeccfecc0f0f0f0f0f0f0f0fffffccccffff0000fff0fff0fff0fff0fcccfcccf000f000ff0000ffff0000ff0033003300330033
  | 0, 6 => 0xccc0ccc0ccc0ccc0ff00aa00ff00aa00eeeeeeee00000000fef0fef0fef0fef0ffffff00ffff0000ffffcccc00000000ffff0000ff000000ff00ff0000000000
  | 0, 7 => 0xe0e0e0e0e0e0e0e00ff00ffff00ff00fffffa00ffff0000ffffeeeeffffeeeef0f0f0f00f0f0f0ffffff0f000000000ff00ff00f000f000fa00fa00fa00fa00
  | 0, 8 => 0xcfcfcececfcfcece01ff01ff01ff01ff1111111111111111ff00ff00ff00cc00ffffccccffffccccffccfeccffccfeccffffccccff00cc00cfcfcfcfcfcfcfcf
  | 0, 9 => 0xfcfcccccf0f00000ffff00000000fffffeccfecc00000000ffffff00ff00ff00fffffff0000000000ff00ff00ff00ff0ffffff00ffffff00eecceeccffccffcc
  | 0, 10 => 0x133013301330133f00ff00ff00ff00ff0f00f0ff0f00f0ffffffafa00000000ffff0000f0f00000f0f0f0f000000000fefefefefefefefefffff0f0fffff0f0
  | 0, 11 => 0xccc8ccc8ccc8ccc8fefefeccfefefeccff00cc00ff00cc00fcccfcccfcccfcccfff0fff0f0f0f0f0fffff0f0f0f0f0f0ff00ff0000ff00fffeccfecccccccccc
  | 0, 12 => 0xff00fa00ff00fa00fafafafa00000000fffffeccfffffeccfeeefeeefeeefeee0033113300331133ccccccccfffffffffffffefefffffefef0f0f0f0f0f00000
  | 0, 13 => 0xfffffffff0f00000aaaaaaaaffaaffaa0f0f0f0f0f0f00003333333333333333fa00fa0000000000ffffaaaaffffaaaacccccccccccc8888fffffffff0f0f0f0
  | 0, 14 => 0x50500000505fafaeaeafafaeaeaffff0f0fffff0f0f0f0f00000f0f0000f0f0f0f0f0f0ffff0000cccc0000ccccffaaaaaaffaaaaaafafafafafafafafa
  | 0, 15 => 0xfafffafffafffafff0f0f0f0f0c0f0c0fffafffafffafffa0303333303033333fc00fc00fc00fc000000333300003333ffffaaaaaaaaaaaaffffaaaaffffffff
  | 1, 0 => 0xfcfcccccfcfcccccff00ff00ffffffff00000000ff00ff00eeeeeeeeffffffff00ff00ff00f000f0fffffaaafffffaaaffaaeeaaffaaeeaafafafafac8c8c8c8
  | 1, 1 => 0xf000f000f000f0050505050000000033333333333300000333033303330333fffffafafafafafaaaffaaffaaffaaffaaaaaaaaafafafaffefeccccfefecccc
  | 1, 2 => 0xfff0fff000000000fff0ccc0fff0ccc0ff00ff00ff00fffffefeeeeefefeeeeeffffffffffff0000aaaaaaaaffffffffffeeeeeeffeeeeeef0fff0fff0fff0ff
  | 1, 3 => 0xfafafafafaaafaaaaaffaaff000000003333333333003300f0f0f0f0f0f0c0c000000f0f0f0f0f0faaaaaaaafafafafa33303330333033300000eeee0000eeee
  | 1, 4 => 0xffffffffff000000000033330000ffffffffffffff00ff00ccccccccffffccccf0f0f0f0f0f0f00033333333303030300101010101010101ffffaaffffffaaff
  | 1, 5 => 0xfffff0f0ffff0000f0f00000f0f00000fefefefef0f0f0f0eeffeeffeeffeefffffffcfcfffffcfc0000fafa0000fafa0000550000005500ffff0f0f0f0f0f0f
  | 1, 6 => 0xffffffff00ff00ff00ff00ff00000000ffffeeeeffffaaaaccccccccffccffccf0f0f0f0f0000000ccccccccc0c0c0c0fcfcfcccfcfcfccc0000333333333333
  | 1, 7 => 0xf0fff0f0f0fff0f0fa00fa00aa00aa00aa00aa00ff00ff00f0f0f0f0f0fff0fffffffffff000f000fefefefeeeeeeeeeff0fff0fff0fff0f0f000f000f000f00
  | 1, 8 => 0xffccfcccffccfcccaabbaabbaabbaabbffffffffccccccccffff00ff00ff00fffafafaaafafafaaafaaafaaa00000000cccfcccfcccfcccfaaffaaffffffffff
  | 1, 9 => 0xfffff000ffff0000fff0faf0fff0faf0fffffffffafafafa3333333300000000faaafaaafaaafaaafffffafaaaaaaaaaaaffaaffaaaaaaaa0505050555555555
  | 1, 10 => 0xfaaafaaaaaaaaaaaccccccccccffccfffefefefe00000000fafafafaaaaaaaaa00ff00ffffffffffffff0505ffff0505ffffaaaa00000000ffff3333ffff0000
  | 1, 11 => 0xffffccccffffffff0000000000ff00ffffffeeee00000000000000ff000000ffccccccccfcfcfcfcff00ff00ff00aa00fcfcfcfcfcfcfcfcfafafafaffffffff
  | 1, 12 => 0xfcfccccc00000000aafaaafaaafaaafa05050505ffffffff0f0f0a0a0f0f0a0afffffafaffffaaaa00003333ffffffff050505050505050500ff00ff00ffffff
  | 1, 13 => 0x5555000055550f0f0f0f0f0fffff00ff00ff00ff000000ff00ff0fff0ffffafafafafa00fa00aaffaaaaaaffaaaaffffffffffffccccfffffafafffffafa
  | 1, 14 => 0xaaaaaaaaaaaaffffff00ff00f0000000fafafafaeaeaeaea1100110011001100ffccffcc00000000cccccccc00cc00cc000000000f0f0f0fffccccccffcccccc
  | 1, 15 => 0xffffeeeeffff000000000f0f00000f0fffffeeeeaaaaaaaafefefefeccccccccaaafaaafaaafaaafff00ff00ff00f000ffff0000fafa0000fffffcccfffffccc
  | 2, 0 => 0xccccccccccccffff000000000000ffff0000cccc00000000aaaaaaffaaaaaafffafafafafafa00000f0f0f0f0fff0fffffff0000ffff00ff000f000f000f000f
  | 2, 1 => 0xf0f0f0f0ffffffff00000000f0f0f0f0aaaaaaaaaaffaaff0000111100001111fafafa00fafafa00ffcccccc00000000ccffccccccffccccffffcccccccccccc
  | 2, 2 => 0xffff0000ffffffff00000000ffff00000000333300000000ffff00ffffff00ff00ff000000ff0000aaaaaaaaffffaaaafaeafaeafaeafaea0f0c0f0c0f0c0f0c
  | 2, 3 => 0xf0f0f0fffffffffcccccccccfcfcfcffffffa00fffffa00cccccccc0c0c0c0caaaafafaaaaafafaaaaaaaaabbbbbbbb0000ffff0000ff00f0f0f0f0f0f0a0a0
  | 2, 4 => 0xff00ff00ffafafaaaaafafaaaafcccfcccccccccccffff0000ffff0f0ffafaaaaafafaaaaafac8fac8fac8fac8ffffeeeeeeeeeeee0500050005000500
  | 2, 5 => 0xffffeeeecccccccc0000ffff0000f0f0feaafeaafeaafeaafffafafafffafafaffffccccf0f0c0c00fff0fff0fff0ffff0e0f0e0f0e0f0e0fff0fff0ff00ff00
  | 2, 6 => 0xff00ff00ff0fff0f11111111000000000f0f0f0f0f000f00fffffafaf0f0f0f0ff0fff00ff0fff00cdcdcdcdcdcdcdcdfafa0000fafa0000fafafafafafaaaaa
  | 2, 7 => 0xffffee00ffffee00f0f3f0f3f0f3f0f3fefefefeaaaaaaaa0000555500000000ff00ff00fc00fc00ff00ff00fa00fa000033333300333333ffaafaaaffaafaaa
  | 2, 8 => 0xffffffff0f0f0f0f0f0f0f0f00000000ccccccccc8c8c8c8fffffafaffff0000ffccffcccccccccc055505550555055505ff05ff05ff05fffffffff0fffffff0
  | 2, 9 => 0xff000000ff00ffffffaaffffffaafcfcfcfccccccccc0000ffff00000000fffff000fffff000ff00f000ff00f000cfcfcccccfcfccccfcccfccc00000000
  | 2, 10 => 0xfffffffffff0fff0fcfcfcfc00000000f000f00000000000fff0ff00fff0ff00f0f0f000f0f0f000ffffffffffffaaaaccffccffccffccffffffffffffffff00
  | 2, 11 => 0xffffffffffccffcc0000000033333333ffeeffeeffeeffeefffffffffffff0f0fffffffffcfcfcfcfffcfffcfffcfffc0000f0f00000f0f00303030303030303
  | 2, 12 => 0xfff0f0f0fff0f0f0f0f0f0f0c0c0c0c0ff00ff00cc00cc00ffffffffeeeeeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1808200640180810064098480e1140180820004018080a0f4070081400401808100d4010180a0c405808140740480810074018180a0440180802004
  | 5, 0, 0 => 0x18080e0514284c4e071304540602128280ea03010880e18501890040803a80c04230401d404220501c18a13010842a11501808400a03a80c040a0f81d406020f0742aa1c0d81c34115018080c190c280814150885d406020b01c2aa030102828075
  | 5, 0, 1 => 0x18085c070c28e804390a8454040a1701c18a0e010280e15501808140d0ca80c0438038dd406331b01c2aa03010280c35501808461003a80c04340f055466320501c22a311801c5e11501808142e16a84c580a0384540602158a822a031481c2a115
  | 5, 0, 2 => 0x1808140622a8c804440384541c43010280ea0301108140750188c0e0502280c0423030154381b0389822a41010c00e1150180814401fa80c041003855404070a8447ca030101c0c055018f414070aa80c78020503540602050641ea02050ec2a115
  | 5, 0, 3 => 0x18400e1502280ca00a2784549c0a0385422a03010289a07501808460516a80c780205019462300389822a03260b00e115258083c1508a80c041508929406490901c22a032180820075018085c1003a808140724031406020511c5aa030101c2a465
  | 5, 0, 4 => 0x18280c1902280c045b1c0554065a1602822a03010402a2d5011640e1508a80c040a2c01d40602050b80ea03010280e57501808ac1508a80c0401038554060a2a85422a54010280e2650108c0e0506294c72520a845406020514400a03010280c055
  | 5, 0, 5 => 0x10280e35312800060203015006610102800a0301040b80750e06cc01508a80c04380397d4123c010280ea020801c2a0c501808145e03a80c040a28819412022e81c22a320106c0e1150190c040103a80c045c03815412020501c32a31180842a115
  | 5, 0, 6 => 0x205018320c5018285c0702280c040a1701940602110285aa3201028cc07501808140724280cca020501d40602051900ca03010280e635
  | 6, 0, 0 => 0xcea0a0a844e8c000101c4c110c0318000301028e61508b000040a03844e40c60000c04710385430c0001808e20a038998006801028e0520ab000de02051482a1160000c040a03854dcc00018081415089b58000335008146c16b0000602051ac0e15600024040a0385422c00019a8040a039a580068051482a1102300006020519c0e156
  | 6, 0, 1 => 0xd04020501c2ac0001809020a03855800030102900070ab00006023f81c2a1860000c040a3f05422c0001808fa380385580003010280e113e30000602119ec0e1160000c040a0d0445ac00018280e11021e9800033c80814073630000678010280e1560000c040a03854eec000190c040a3b01d8006801028a411363000040a310445a0c6
  | 6, 0, 2 => 0xc040a0386480c0001a2cb40205055800020501c6e1106300004070aa28300c60000c040a0385512c0001808460a2881d800030101c2218393000060205220e00760000c040a2781c22c00018081470039e98000321808360708b00006020521c222d6000090c070a8450ac000180814100385580003010280e8431300006020385422836
  | 6, 0, 3 => 0xc040a4381c32c000190c040a03a49800020501c5e11063000060203899141860000cb402050642ac00350280e1502031800030124414070ab000060248054228f60000c82020501c22c0001828e007021c9800030501c2a4502300006020501c2a8e60000cd402050842ac0001808140708a35800020501c326206300006020501c228c6
  | 6, 0, 4 => 0x1a8040a039b018c00018280e15022618000001808460702a800060a1c01c2a0460000c620a0a8445ac03218092e0a03845c000301258140708b00006024a81c2a1160000c6402050445ac0001808149403855800020501c6a1506300006020501cc41160000c666a0501c2ac00018080e3708861800930e0282a1116b00006020d81c34116
  | 6, 0, 5 => 0xc040a1c01cd8c0001808149f0385580003010280e154f3000066a010e40e1560000c040a038453ac00018080e350a861800020501cc492063000064301029381160000c0423050645ac0001808141508a6d8000329828a41508b0000602038bc221860000c040a0385534c00019a80e150c01180003010280e114cb000066a0501c4c046
  | 6, 0, 6 => 0xc042b0f0642ac00010290e0708831800020501d481106300006020528c2a1160024c381b0385422c0001808140708a89800033c808141516b00006020501c2aa160000c620a038642ac000190c1470038118005a010282a1106300006a00101c2a1860000c64020501c32c00019a8040736061800020501c3411063001261c0501c32156
  | 6, 0, 7 => 0xc381b0385422c0001aa0040a0a8458000921808140708b00006331381c2a1160000c04070d04430c005380860070a8458000321808140702b000061b03854220460000c04970f05422c000101cc4110c03180003218081407453000064301028100760029486021801c22c0001808140708a9980003010ac70070ab0014a021801c5e116
  | 6, 0, 8 => 0xc040a1085422c0001828222d021c980032010280e11063000060a0385408aa60000c780a0385408c000180814070aaa5800030106c0e11363000063c1900814076001a0040a3301c2ac000194004390a8458006801028a4190ab00006024381c221860000c041b3801c2ac00019680415088618000301028222d3d3000065a010284c116
  | 6, 0, 9 => 0xc581c0501c22c0001808140708ac180003010282a4516b0000602051700c1160000c8602051980ec0001808142a0384580003578295c1508b0000602052b40e1560000c8602408280ec00010ac3c150883180003160280e11023000060203ab02a186000c414070a84418c0001aac040a00045800030501c2a92023000040a03054220c6
  | 6, 0, 10 => 0x814075a04418c00018080c150886180003010280e9236300006320101c221860000c040a5985422c000180872075904580002118280e19063001261c03854221860000c5802051c00ec0001808440a03855800930e0280e2608b0000602159703c1160000c040a5881c22c003500814151683180003051700e1102300006020501c327a6
  | 6, 0, 11 => 0xc04390385422c000180846070c8618000335008140759300006530501c226c60000cd4020a8b430c00019a8040a130b580003012e42a115c3000f2020501c2a0c6002dc04070a8456cc000180814380a8b58000329828e0070ab00006b516008140760000c042b0f09822c0001808145c3801d800031881c2a110c300006310501c4c116
  | 6, 0, 12 => 0xc040a0385580c00018097e150886180003010297c070ab000d00229054221860012c040a0385422c0034008145213045800030501c2a8a0230000643050445a0460000814070aaf418c000180814bc0a845800bb01028a41508b0014a3003854220460000c78020501cf4c000180814ba03855800a5188c00e1508b000d053051482a116
  | 6, 0, 13 => 0xc04c70501c22c00018081407451b1800a5010c00e1136300006020501c2ac660000c8602051c05ac00628c8040a0384580003051c00e6c0230014a02181c00e1560000cf2020385430c0001b1004070a845800030501c0a150230000679010280e266000081407089e818c000180814c303855800030102984070ab00006020501d82116
  | 6, 0, 14 => 0xc92021c01c2ac0001828cc070a811800030501c22cc02300006311801c2a1160000c86020532c0ec000180814944381d800000180820070aa800040a038548a0c60000c860a0386408c0001b28040a03855800030101c22183d3000066a01028c01560000c040a0385592c00018083615088b580003010280e15643000140708810e40c6
  | 6, 0, 15 => 0x1a8040a0389818c00018080e1522861800036900814070ab000062c01028222d60000814380385418c000180836070c85580003010282a9216b0000602051c00ecc60000c7802050545ac0001b44040a039b18000368008140708b00006cf0501c2a1160000c0e110c010e4c00018099c0a03855800cd01028cc070ab0000602051900e156
  | 6, 1, 0 => 0xca60a0a8445ac00018081407420558000301029b20008b000064301028421160000c040a6c01c2ac000180814d7038558000301028422f08b000060205170222d60000c78430501c08c0001808b60a3805580003010280ed608b0000602053540e1560000c8602053500ec00528080e1508b4d8006a0101c2a180630000602051980e6c6
  | 6, 1, 1 => 0x37c040a0384418c0021808147003831800021801c2a116f30000602051c00e6260000dba020501c2ac000189c0e1508b718000328028e0ae0ab0000602050b80e1560000c66430501c22c00019a804071306180003010e00e150c30000602050e00e2660000c040a03b6c22c00019a804da03855800430501c2204063000060a0398822046
  | 6, 1, 2 => 0xc040a0aa285ac000194c14070c8558000305044d82d0230014a0218054222d60000c040a0a8b5c8c000106c0e15088318000301028b8070cb00006e3010280e1560000c040a03845c4c000190c0e110c0118000321808140770b000060a380545a0460000ca00a57044d8c00018080e1508b818000301048140708b000064301028a2076
  | 6, 1, 3 => 0xc14cb0385408c000180814eb0385580003010e4a41508b0000654010280e1560000c04070aba830c00018081470360b5800e919008140708b00006e821808140760000c86021c81c22c000180814e70384580003010280a1516b0000643011c00e1860000cd4020501c6ec00018080e1573061800030108c14071ab00006020501c2ae56
  | 6, 1, 4 => 0xc8602050645ac005280860070c8558000368808141516b00058020501c220c60000cd4020501c5ec0001809e00a3801d80003010280e6c77b0000602050d80e6c60000c040a0a845dcc00018080e1508bb580003010281a1508b00078020501c2a0c60000c04070a845d8c000180856cb0f0558000301028c01508b00006020d81c4c116
  | 6, 1, 5 => 0x6020501832a0001984040a03855800031e0080e150c3000a60a03854220c60000c14d40385408c00018082070038558000301028cc1516b00006020501c2af460000c04f30501c32c00018081411660b580003010c070070ab000040a2e01c220c60000c040a6581cd8c00018080ef2088618000301028e0072fb000040a2905422f16
  | 6, 1, 6 => 0xc045c0384430c000180814d4039b1800033500814070d30000602051fc0e1560000c040a7a81c2ac00018e814ae0a8458000301028324016b000060205054220f6001a8040a0398818c00019244e700385580003160080e110c300006022201c2a1160000c04070aa4830c00018284215088118000318828421508b00006020501c4c926
  | 6, 1, 7 => 0x10c040a088b418c00018280e15708118000a03844d804063000060205188222d60000c040a10844d8c000180814070abdd8006801029a8520ab000063c21808142d60000c14510385408c00051c00e1502031800032981c2a110c30000602050786e1160000ca60a0389822c0001809ec070a845800032489c0e113630000602051c042156
  | 6, 1, 8 => 0xc8602088b430c000181c226c0c01180003010280e2645300006020501cd8e160029404300389822c0001809f4070a84580003740280e15023000063903854220460000df20a3801c2ac00019c00e150c011800020501c2a6e063000060a3801c4c046000081470039b018c00010280e050a831800037c008140708b000040a03855140c6
  | 6, 1, 9 => 0x4c040a0389822c0001808e0073606180003010282a2d77b0000602050d82a2d60000cd402050182ac00018c8d4020501d80043010280e19063000000301088140750000c040a03864c4c000194014ae0c855800030101c0a150c3000f0020501c2a0c600344040a0385418c0001b7486020501d80003010e4e0070ab00006020501c2afb6
  | 6, 1, 10 => 0xc041e0a84600c0001bfc040a038558000301029961516b0014a130101c2a1160000c04f0050445ac00018295c1508bf980068010e4a41508b000040a3301c2a0c60000c14190a8b408c00019a8042b0f055800020501d0862063000040a03845980c60000dd0020501cd8c0001bf4040a038558000301029f8070ab00006021c81c226c6
  | 6, 1, 11 => 0xc86020503422c001e10c040a038318000321808146008b000d06a01028a41560000c04660385430c0001808146603899800030101c22cc0c300006a0010280e1560000c040a0385608c000180815030385580003010282a1181300006430101c321860000da2020385430c0001b44040a0389980003808280e1508b0000602053640c116
  | 6, 1, 12 => 0xc050a0501c22c00018f086020386180003010400e190ab000066a010280e7a60000c04078484430c0005054222d020318000384008147003b00006020501e0e1160007014070a8460cc00018280e110241580003013c014070cb000a00a57054220c60010c040a03a4818c0001808140731249800032489c2a1116b0000602053502a2d6
  | 6, 1, 13 => 0xc9227038642ac000180814070ac31800430101c2218063000060203988221860000c86022201c22c00019415c15088618000301028c01a08b0000602051442a2d60000814700a8b418c000194014ae13045800033090c040a03b000040a03855340c60000c04230501c8ac00018080e1e02855800035790c140708b00006020542c0e156
  | 6, 1, 14 => 0xc040a380985ac000501c321502031800030102842190ab000060a03ac8220460000814070abbc18c000180815110385580002050d80e150630012632010280e1160000c040a03ab02ac0001808141508c41800030a8445a18023000040a87854230e60000c1426088b408c0309808147003855c000205044d82d06300006020501c2b0d6
  | 6, 1, 15 => 0x45c14070a8462cc0001808226c168618000319008140708b000064c0101c226c60000c04070aa7830c0001808140708c55800038a01c2a1189b0000602051c00eb260000dd002050545ac000102996070a83180003010e42a1116b00006020501c001960000c04700a8b430c00010280e158903180002780280e11063000064c011c00e156
  | 6, 2, 0 => 0xc040a6581c4cc0001809e0070886180003010280e158d30006402050c00e1160000c92021085422c000181c32150c011800030116c3c1508b001261c051802a116001a0040a292c822c00018280e1508c65800033500815180ab00006020385430ef60000c04360385430c00018081407133bd8000301028b8cb03b0000602050d80e266
  | 6, 2, 1 => 0x280e154901018c000187014600a845800031e0081407003000060205470222d60000814210a84418c000180872070c85580003010280e1914300006020501c2b1b60000c040a03ad022c000000c040a1701d400031200814070cb000060a3005422046001244e070a84418c000190c04074506180002053500e1506300006026581c2a186
  | 6, 2, 2 => 0xc86020501c6ac0001c8610020501d80002051440e1506300006026a01c2a1860000c040a30044d8c00019244e071304580003010280e159030000624011740e1160000c040a6a01c4cc0034008141508c7d80003010280f1e08b0000602119740e116002ec04300385422c0001808147030055800037e90c040a03b000071d010280e156
  | 6, 2, 3 => 0xc922c0501c22c00019a8041b0385580003010280e113d30000e1508860080c60000c7802118280ec000501c4c1102031800020501c2ae10630000602054940e1160000c040a038557ac000180842150886180003920280e1508b000040a03a48d80c60000c040a9181cd8c00018081522038558000301028422608b000070801028222d6
  | 6, 2, 4 => 0xc040a03899c2c005280860210a84580003010ac2a11953001d0020501c2a0c60000c04710501cd8c00010e40e150883180003010c06c070ab00006022881c2a18600008e0070a86018c0001028e00713031800030102a52190ab0000602051c0001560000c05280f05422c00018080e1508c9d80003010282b2616b00006241e00814076
  | 6, 2, 5 => 0xdd0020501c4cc00018b0d4020501d80003010e40e2608b000060a03854232e60000c04700389830c000180814b2088b58000301028e0073930000602054b40e1560000ca6390385422c00019300415088b5800038400814070cb0000602960280e1560000c0e260886008c00018080e15708618000203844d818063000072b010280e116
  | 6, 2, 6 => 0xc04301085422c000180a6615088b5800037e8c8040a03b00006020501e641560000dd00a9881c2ac0001c84040a03855800030102a60070ab0000602158786e1160000c14071b84408c000181c2a8a0c0118000301245e00a03b000066a01028b80760000c86020501e18c0001ba004070a861800039780814070ab000040a0c8545a0c6
  | 6, 2, 7 => 0xc040a918545ac000180814642e01d8000321808561e08b000060a038d42a0460000d16020501c2ac00018080e1564861800030501c5e1102300006310501c5e1160000c86020501822c0084008140708831800030101d146c0c30000602054c0c01560000c04190a8b430c0001808460a0381580003260080e190ab0000602051c00e376
  | 6, 2, 8 => 0xc04106c81c2ac000180a6e070a84580003010280e159b3000d03a010282a1160000dbe020501c22c0001940580a0384580003219a8040a16b00006020501c2ae660000c040a3801c5ec000180814760385580003350280e6c023000060205054233560000e68020501c2ac00529a804300385580003010285c7003b000040a0aa485a0c6
  | 6, 2, 9 => 0x82a111686018c00018280e1a0881180003014e014070ab000980203854220c6000081426088b418c000180814600c855800020501db611063000d04301028a41160000c0471050545ac000501cc41102031800030106c0e1508b00006020501c0c1960000814074205418c004987014070d04580002053600e1506300007080101c22186
  | 6, 2, 10 => 0xca60a03ac822c000180814070aaa9800030102868070ab000065a01028e01560000c040a9e81c2ac0001808149f108558000335008140766300006020501c2b3c60000c053b0385422c0001808147003869800030989c0e1508b00006020d9802a1160000c053a3801c2ac0001028e00731031800020501d641106300006020501c23396
  | 6, 2, 11 => 0xc040a0385684c000180814070ad058000301028b80708b0000740010782a1160000e7e020501c2ac000101c32150c031800037414014ae0ab000060203ac8221860000cb40205044d8c000190c040a38001800030102a7c1508b0000602054440c1560000c0426088b430c000180814873801d80003260080e2608b0000602050445a726
  | 6, 2, 12 => 0xc040a380182ac00018c8040a3801d800930e028e0070ab000866a010280e0c60000c040a0a8b47ec00018ac3c1508811800033500814073130000602a18280e1960000c86020501c8ac000102a46070a8318000301029381508b0000602050dc222d60000c14060a84408c00018082a8a1686180003190280e11023000040a30054220c6
  | 6, 2, 13 => 0xc620a03844d8c0001808147003d1580003010285e1116b0000744010280e15600008e20a0385418c0001808142e1c01d80003118280e190230000602159c03c1560000c04510801c2ac0001808c015088618000301028c02608b0000631051c00e1560024c380a03844d8c00019a814151681180602050e00eae0ab8000602118280c196
  | 6, 2, 14 => 0x643350080e1860000c040a1a8545ac00018081549088b580003010ac3c1136300004070aa48300c60000c05230385430c00018081548038458000321808143803b000040a03899240c60000c14070ac6c08c0001808152303899800030102810070ab0028e020505423466
  | 7, 0, 0 => 0xcb4020501c2a117000000643010280e1960000006d1010280e1560024c0602051c00e1570000ca00a03854220470024c061c0501c2a1170000c040a03ab8321570000e96020501c2a1170000c042b03854221870000c040aa501c2a1170000c042b0501c4c1170024c060a0385422047000000602051c00e6c60029406020501c226c70000c040a03854231f70000006020501c0a156
  | 7, 0, 1 => 0xc040a03878226c7001a00602051482a1170000c040a181c00e1570000c040a3801c3c1570000c040aa681c2a117001a00643010280e1170000c040a03854234c70000c920205054222d70000ca0020501c226c70000c143003854220470000c14070f05422047000000602051980e1560000c86020501c001170000006020501c22cc60000ca002051c00e1570024c06020501c226c7
  | 7, 0, 2 => 0xc040a0a8445a1870000c040a03ab84c1170000c98020501c2a11700000060a0a8445a0460000c92020501c321570000c042b038782a1170000c040a0385422de70000086020501c220c60000c040a038182a1170000006020501cc4116000000650052b82a1160000c4843010280e11700000063c21808140760000c040a1801c226c70000c8602118280e11700008140757054220c7
  | 7, 0, 3 => 0x60a038642a0460000c74020501c2a117002dc06020501c2a1170000c04070a84430b670000006020501c2aef6000000602050d80e1560000c040a0385422d370000c8602053640e117001a0040a039482a11700000060205044d82d60000006430101c22186000000602051c02a2d600294060205054222d70000c866a010280e1570000cd4020501c2a2d70000c04075705422187
  | 7, 0, 4 => 0x6491381c2a1160000c92020385422187000000602053500e1560000c0423050182a1170000c92020501c4c1170000c05430501c2a117001a0060a03854220470000ca00205054222d70029406020501c3215700124040a03854220c70000c86020501ca41170000006020532c0e1560000c040a038642a187000000602780280e1160024c060205054222d70000cd4020501c2a0c7
  | 7, 0, 5 => 0xca0020501c321570000c0423051c00e1570024c06020d81c2a1170000014070a844080c6001a006020501c226c70029406490101c2a1170000c040a03854234f7000000602050842a1160000e9c6a010280e1570000c040a381980e1570024c06020501c321570000c040a18054222d70000c460a03854220470000c040a0f054222d7001a00602051c00e157001bc06020501c2a117
  | 7, 0, 6 => 0xc040a03898221870000006070a844300460000c040a1801c3215700314066a010280e15700000060a03898220460000c040a03878321570000c78020501c321570000c04860501c2a1170000006020501c2ae1600000040a03844d80c60054006020501c2a1170000c040a0385422fe7000000602051440e15600000040a3801c2a0c600294040a03854220c70000814070a844300c7
  | 7, 0, 7 => 0xcea0205054222d70000c1407290542204700140040a03854220c70045c040a03854220c70000c040a6c9c00e15700000060203844d81860000c040a0a8445ab870000006e8010280e1560000006021c81c2a1160000c040a03854234670000006023801c2a1860024c040a03854220c70029406020385422187000000602051c00e2660029406020501c4c1170000c14d90385422047
  | 7, 0, 8 => 0xc040a4381c2a1170000ca00203854221870000c040a03948226c70000ca0020501c4c11700008143003854220c70000814070f054220c700548066a010280e157000000602050642a2d60000c040a3801ca41570024c060203854221870024c06020501c4c1170000c0407a88542218700008140731054220c70000c040a039002a1170000c040a03855141870000c9202038782a117
  | 7, 0, 9 => 0xcd402158280e1570029406021801c2a1170000c040a03d4c2a1170000c14070a844094c70000c042305054222d7003340602051c00e157000000708010280e1160000c043003854221870000c04070f054221870000c040a1801c4c1170000c040a038784c1170051c060205054222d70000c04900385422187001a0060205054222d70000c040a2e01c3c1170000c040a0385422857
  | 7, 0, 10 => 0xc040a139c00e1570000c040a3801c2ae170000c040a3801c2a0470000006020a8445a18600000064c0101c2a11600000060205098222d60000c04b905054222d70000c040a289c00e1570000c040a03d542a117018081430039482a1180000c26020501c2a117001a006020501c321570000c05540501c2a1170000c040a03854230070000c64020501c2a11700000040a0a8445a0c6
  | 7, 0, 11 => 0xc042b050782a1170000c040a8781c2a117000000602038642a186001a0040a03854220c70000c040a29054222d70000c04070a844308f70000c0430038782a1170000dd002051c00e1570000c041c0501c226c70000c86020501c222d70000c040a03854230e70000c040a1381c226c70000c041c051c00e1570000c040a03844d80470000c040a6c854222d700000040a038642a0c6
  | 7, 0, 12 => 0xc045b0501c2a117000000602388280e1560000c042303854221870000c040a03948321570000006433500814076001a00602038542218700000040a03855240c6001a006020501c4c1170000006020548c0e156002ec06020501c2a1170000c86020501c220c7001a006530501c2a11700008460a03854220c7000000602051802a1160000c040a03854227a70000e28020385422187
  | 7, 0, 13 => 0xc040a6581c3c1570000c041c05054222d70000c8632010280e1170000c14070a8445a0470000c926a010280e15700008140729054220c70000c040a13854222d700000060203898221860000c040a0a8445a047003a406020501c2a1170000ca00a03ab82a117002940602050842a1170000814d903854220c70000004070a844300c600000040a03898220c60000c14070a844094f7
  | 7, 0, 14 => 0x66a0501c2a0460000c041c0501c321570000c14070a844080c70000c040a1381c321570000c040a038642a0470000c0407290542218700000060203855141860000c05280501c2a1170000c040a03844d82d70000c040a039484c1170000c8602051c00e1570000c040a2881c321570000c040a3801c2a2d7003140643010280e1170000c04d903854221870000c860a0385422047
  | 7, 0, 15 => 0xc040a038842a1170024c066a010280e1570000814070a844080c70000c042b0501c6e1170000dd050010280e1570000c040a03854235870000c040a0385422b670000c86020501c227a700000066a010280e6c60055c06020501c2a1170000c040aab01c2a1170000c040a03844d80c70000006020501c6a15600294066a010280e1570000c040a3801c2a0c70000cd4020501c2a187
  | 7, 1, 0 => 0xc040a1381c4c1170000c04070a844300470000c040a03898220470000c8602158280e1170000006020521c0e1160000c040a0385422f1700000065a010282a1160000c040a2e81c2a1170000ca06a010280e1570000c66020501c2a1170000c040a0d81c2a11700008380a03854220c70000814070a844191670000c040a2e01c2a11700000040a03988220c600008142703854220c7
  | 7, 1, 1 => 0xc040a384c40e1570000c04f30501c2a1170000c040a0a8445b467003a40643010280e1170000c860205054222d70000c055a0501c2a117003140602051c00e1570000c040a03854235970000cd402050c00e1570000cd4020501c3c1570000c047d051c00e1570000c786a010280e1570000c041c03854221870000c041c0501c4c1170000c0427038542218700314060a0385422047
  | 7, 1, 2 => 0x294040a1801c2a1170000e80020501c2a1170056c06020501c2a117000000602118280e1960000ca002050782a11700000066a010282a2d60000c040a038642a2d70000c040a20054222d70000c040a0a8445a0c7002dc06020385422187000000602158782a1160000006310501c2a116000000602050182a116000000632010280e1160000c040a038542306700001261c0501c2a116
  | 7, 1, 3 => 0xc040a039882a1170000c042b051c00e1570000006020501c227a60000814070a8445a0c70024c0602051802a1170000c7843010280e157000090c0a03854220c70000e2e020501c2a1170000c560a0385422047001a006021c81c2a1170000c040a038642a0c70000c040a292b82a1170000c040a03d442a117000000679010280e1560000c04301381c2a11700000d002051482a116
  | 7, 1, 4 => 0xc040a03855240c70000cd402118280e1570000c8602051740e1170000c040a03854235e70000c04070a8445a1870000c040a03898222d70000c040a28b640e15700000060a038440872600314060205054222d70000c055d0501c321570000c042b0501c226c70057006020501c2a117001a0066a010280e1570000c040a6a01ca41570000c040a4801c2a1170010c040a03854220c7
  | 7, 1, 5 => 0x66a0101c2a18600000066a010280e266000000602050e00e156001a00650010282a1170000c04070a844300c70000c040a03898220c70057c06020501c2a1170000814070a844188570000c04f00501c2a1170000d56020501c2a1170000c0423053640e1170000c040a0a8445a7470000c9243010280e11700000d4020501c2a0c60000006020501c2a4560000c86020385422187
  | 7, 1, 6 => 0xcd4020501ca4157002940643010280e1170000c040a03ab8226c70029406020501c5e1170000c040a03854232a70000c040a03854228f70000c040ab081c2a1170000c86020501c221870000cea020501c2a1170000c040a3801d5c1570000006430501c220460000cd402053640e1570000c040a0385422b870000c040a039802a1170058006020501c321570000c040a0385422dc7
  | 7, 1, 7 => 0xca043010280e1170000c05630501c2a11700314060203854221870051c06020501c2a1170024c0643010280e1170000c04070a844311370000c040a03d882a1170000006020d81c2a1160000c042b05054222d70000c040a038002a11700314040a03854220c70029c06020501c2a1170000e28020501c2a11700000064301028e00760000d5e020501c2a117001a006020501d64117
  | 7, 1, 8 => 0x24c06020501c341170000c86020501c3c11700008150f03854220c70000c04970501c2a1170000c9202051c00e1570000c040a3d81c2a11700000062c010280e1160000c042b0501c321570000c14070a844095970000006020501c2a9260000c040a03854222870000c48020501c2a1170000c920a1381c2a11700000063c010280e1560000c920a03854220470000814070a844190e7
  | 7, 1, 9 => 0xc040a3801c2a18700000060a3801c2a04601924a0020501c2a11800294060a03854220470000c040a57054222d70029406310501c2a1170000d5643010280e1170000c040a380e00e1570000c14070a844300470000c04b90501c2a1170000c040a03988220c70000006530501c2a1160000c040a290782a1170000c92020501c226c7000000602051700e1160000c8602050c00e117
  | 7, 1, 10 => 0xe10020501c2a1170000c040a03844d8187002940602051c00e1570000006020501c2a8a600000064301028222d600000060a03844d8046000014a021801c2a1160000c040a1c81c2a1170000dd06a010280e15700008560a03854220c7
  | 8, 0, 0 => 0xc040a3801c2aca50180814070a845c06020501c2a110c3800060a038542204601924040a0385422e000190c040a03845806020501d5c1508b80c042b0501c2a1176280c040a0385422e00019a8040a03855806020501c2a1106380c86020501c2a1170180814070a8445ae030107014070a845c06020509c0e1508b80c040a0385422047
  | 8, 0, 1 => 0x6020501ca41508b80c040a6c81c2a1170000c04070a84430c0001808140713045800020501c2a1106300c04230501c2a1173400c040a0385422e000180814070c85580003010282a1116b00c040a1801c2a1170180814070f05422e032800814070a845d2603010280e1508b80006020501c226c6
  | 9, 0, 0 => 0x6020501c2a116
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0001fe1fe30000001e01fe300001f8001f9cffffe00001fffffffe0000000000001ffffe00000001fe001ffc0000001fe1e03
  | 0, 1 => 0xffffffe1fe01c0fffc000000000000001fe1fe300001ffffffff003f000000000f0001fe001ffcf03f00000000000001fe001f9c
  | 0, 2 => 0xf03fe01fe1fe30000000001fe0003f1e1e19e1b003f198001ff4f000000000000003f1fe0000000e38d9999599600001f8001ffc
  | 0, 3 => 0x3f1f9e19f9f0000000001fe00e001f9f81f9f0000000000000f0001fe000000003f1e1e180000e3fdf9f9df9f0fffe01ffe003
  | 0, 4 => 0x1fe000000003f000000000003f1fe001994f03f1fffffffff03f1ffe19fff003f1ffe19f9f0fc0000001fe0003f000000000
  | 0, 5 => 0x3f1e0001e18003f1f9e19ffff03fffe01e01c003f1ffffe000ffc01fffe1fff003f000001fe00fffffe0000030fc0e001e6000
  | 0, 6 => 0x1e1e01e1b00001fe0019940e3fc000000000fc01f9fe1ffff0001ffffe000003f00000000000001fe000000f000000000000
  | 0, 7 => 0x3fdf801c01c0fffffe001ffc00001ffffe0000e3fdffffff9f0fc01fe01e01c0fc0000000000f000000001fe00000198001ff4
  | 0, 8 => 0x3fdffe1fe1fffffe07ffe003f1c0206062060f0001fe001e18003f1fffffe1b003f1ffe19fff003f1fe001e18f03ffffe1fe1f
  | 0, 9 => 0x3f001fe00000000000001fff003f000000000f0001fe001ffcffc0000000000ffc01fffe001ff0001fffffffc003f1ffe19fff
  | 0, 10 => 0xffc0e061e6000003fe0001ffe0f03fe01fe001c0ff8c000000000000001fe00000fc00000000000fffdf9ffdfff0fc01ffffffe3
  | 0, 11 => 0x381e1e11e1b003f1f9ffdfff00001fe001e18003f1e1e19ffbffc0001fe1fe30fc0001fe1fe3f000001ffe003003f1e1e19e1b
  | 0, 12 => 0x1fe001ff40ff8c00000000003f1ffffffff0e3fdf9f9dfffffc0e001e6060003f1ffffffff0fffdffffffff0fc0001fe0000
  | 0, 13 => 0xffffe01fe00000e38dff995ffef03fffe01e000ffc0e1e1e61e400000000000000e38dfffff996003f1e1e19812ffffe01fe1fe3
  | 0, 14 => 0xf0072000000080e38d99ff5f97f03ffffffe01c00001fe01e0000fc0001fe1fff003f000001e1b0e38dff9959960ff8d99ff5ff7
  | 0, 15 => 0xffff99fffff70fc0001e01fe3fff8dffff5fffffc0e1e0061e400001e0001ff8ffc0e000001e40e38d999959960e38dffffffff
  | 1, 0 => 0x3f1e1ff9e1bf0001ffffffff00001fe001ffc0e3fdffffffff0fffe01fe00030e38dfffffff60e38dff995f9e0ff8d81e11e13
  | 1, 1 => 0xfc0001fe0003f007200000000ffc0e1e1e6000ffc0e1e1e60040ff8d99ff5ff70ffff99fff9970e38dff99f99e003f1f9ffde1b
  | 1, 2 => 0xffc000000000000001fffe1e1bf0001fe001fff0e3fdf9ffdf9ffffffffffe0000e38dffffffff0e3fdfff9df9f0fffe01ffffe3
  | 1, 3 => 0xff8d99995ff60fffe00000000ffc0e1e0001e40fc0001fe1e03f03fffe01e01c0e38d99ff5ff7ffc001e1e01e40e3fc00001f9f
  | 1, 4 => 0xffffffe000000ffc0e00001fffffffffe001ffc003f1fffffe1b0fc0001fe1fe0ffc0e001e01e0f0002060020000fffffffff997
  | 1, 5 => 0xfc01ffffe0000000001fe00000fffc01fe1fe30fffff9ffff9f0fff1fffffffb0ff8c00001ff7f000000000668f03fffe01e01c
  | 1, 6 => 0xffffe01ffe0030fffe000000000e3fdfffff996003f1ffe19fff0fc0000000000003f001e01e03003f1e1ff9ffbffc0e1e1e61e4
  | 1, 7 => 0xfc0001ffffe3000019800199400001fe001ffc0fc0001ffffe3ffffe00001fe00fffdf9f9df9ff03fffe01fffcf0001fe00001c
  | 1, 8 => 0x3f1ffe19ffb0ff8f999f7996fffffe1e19e1b0fffe01ffe0030e38d99ff5ff60e38c00000000003ffe1e1fe1b0ffffffffffff
  | 1, 9 => 0x1ffffe0000fc01fffe1ff7fffff99ff5ff7ffc0e000000000e38d99995ff60ff8d999959960ffff99995996f00726666a669
  | 1, 10 => 0xe38d99995996003f1e1fffe1b0fffc000000000ff8d999959960fffffffffffff0073ffffe0080e38c00000000ffc0fffffe000
  | 1, 11 => 0x3f1ffffffff0000001ffe0030e3fc000000000fffe00000003003f1e1ff9ffbf0001fe0019940fff1e1ff9ffb0ff8dffffffff
  | 1, 12 => 0x3f0000000000ff8d99ff5997f0073ffffffff0038dfe01e0140ff8dfffff996ffc0ffffffffff00726600a0080fffe01ffffff
  | 1, 13 => 0xf1c7200000669f03fffe01ffff0fffe01ffe0000ffffffffe01f0ff8d98001ff40e38d99fff996ffffffffffe1b0ff8dfffffff7
  | 1, 14 => 0xe38d99995ffff0000000000000ff8d99f95f97f000006000060f03f000000000003f001e1800300001fe01e01c003f1ffe19e1b
  | 1, 15 => 0xe3fdffffe000f03fe0000001c0e3fd999959960fffde1e19e1b0e3ff9999f996f0001fe001fe00000199ff4000003f1fffffffb
  | 2, 0 => 0x3f1e1e19fff0000000001fff003f0000000000ffff999959970ff8d99ff4000f03ffffffe01f00001ffffe003003fe0001e000
  | 2, 1 => 0xfc01ffffffff0000001fe1fe30e38d99fff997f1c02000000600000199ff5ff4003f000000000003f1e1fffe1b003f1e1e19e1b
  | 2, 2 => 0x1ffffffff00001ffffe000ffc0e000000000ffffffffe0030000001ffe0000e38dfffff9960e38d99f95ff7f03f1fe01801c
  | 2, 3 => 0xf03ffffffffff003f1ffe1fe1f00001fffffff4003f1e00180180ff8d99995ff70e38d9f9f79f6ffffe00001ffc0fc0001fe1982
  | 2, 4 => 0xfffe01ffe0030e38dff99f996003f1e1e19e1b00001ffffe01c0e38d99ff59960038199e11ff70e3fdf9f9df9ff000066000008
  | 2, 5 => 0xe3fde1e19e1bffffe00001fe30e38df9995ffe0ff8dffff5ff7003f001fe1e03fffffffffe01f0e00001f81fe3ffc01fe001ffc
  | 2, 6 => 0xf0001fe01fffcf1c0200000000f03fffe00001c0ff8c01fe1fe3f0001fe01fffcf03f3e7e1be1b0000199ff40000ff8d99ff5996
  | 2, 7 => 0x1ffffff9c0fc0e01fe7fe30fffd99995996f1c7200000000f0001e0001ff8f000198001ff4ffc0e001e61e40e38dff995ff6
  | 2, 8 => 0xffffffe01e01cf03fe00000000003f181e11e130ff8dffffe000f03f1e1e19e1bf1c726666a009ffffe67ffe00bffc01ffffffff
  | 2, 9 => 0xf000000001ffcfe38dfffffffe0fff1e1e19e1bffffe0000000000001ffffffe000001fe001fe0003f1ffe1fe1b003f000000000
  | 2, 10 => 0xffffffffe1fff0fff0000000000000000000000f0001fffe1ffc0000001fe1fe0ffffffffff9960ffffe1fffe1bffffffffffffc
  | 2, 11 => 0xfffffffe19fff000001e1e61e4fe3fdfff9dffffffffffffffe3fffffe1ff9ffbffff1ffff9fff0fc0000001fe3f000e1e006004
  | 2, 12 => 0xfc01fffe1fe30fc0001e01e03f0001e0001e18ffffff9f9df9f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4fc90abfe1fe346c90abea1fe334125f8a81f9c76db40000155ffffff5555f55f8924bffffeaa0f4925feaa1ffc0b490abfe1ea3
  | 0, 1 => 0xb936f5415e01cfffff5555f55f4fc90abfe1fe300000aaaa0aa0fffff5555f55ff4925feaa1ffcfffff5555f55fb4125feaa1fbc
  | 0, 2 => 0xb036ffeabeabc74925faaa1ffc227f1e1e19e1b76ff5fbeb9ffffdb6f5555f55ca27f1ffeb9ebb1e38d9999599674925faaa1ffc
  | 0, 3 => 0x76ff5f9e99fdf44800aaaa1fe03e5b5f9f81f9f8924b5555e000f4925feaa1ffc227f1e1e19e1b3e7fdf9f9df9f0b6da0155e003
  | 0, 4 => 0x80001feaa0aa0227f14141941bb67f5ffeb9fbfffffffffffffff6ff5ffeb9fffb67f5ffeb9fbf4fc90abfe1fe3b67f55541951f
  | 0, 5 => 0x227f1e1e19e1b76ff5fbeb9fffb036f5401e01cab7fbfffffebbffdb5fffe1fff66ff1ebeb9ffb82491feaa0aa30900a00146000
  | 0, 6 => 0x225b1e1e01e1b94105feaa1bb43e7fd5151d51f7fdb5fbfe1ffffdb6ffffffffcab7fb5555f41b8924bffffeaa0f49255400155c
  | 0, 7 => 0x3036d5001c01c0b6daabffeaa3ddb4ffffffff4bf7ffffffffbf4fc9001541543cfedb5555f543f4925feaa1ffc54905baaa1ff4
  | 0, 8 => 0xb27fff5e1fe1f8b6da0555e003c180206062060f4925feaa1ffcab7fbfffffebbf6ff5ffeb9fffab7fbfffffebbb27fff5e1fe1f
  | 0, 9 => 0x2b7f1ebff9ebb8924b5555e00076ff55141955ffdb6ffffffffcfffff5555f55fbb5b55554001ffdb6ffffffffc367f5fbeb9fbf
  | 0, 10 => 0x8900a0414600044a4aaaabffe039124abfe0abcdffdf5555f5578924bffffeaa04fc90015415437fffdfbffdfffcfedbffffffe3
  | 0, 11 => 0x227b1e1e11e1b7fffdfbffdfffa0121feaa1eb866ff1ebeb9ffbffdb5fffe1fffcfedbffffffe3f49255400155c76ff5f1e19f5f
  | 0, 12 => 0xd4905feaa1ff45ff9d11555557fffffffffffff7effdfbfbdfff4980a00146040227f1ebeb9ebbfffffffffffff4fc90abfe1fe3
  | 0, 13 => 0xfffffffffffff1e38dbbbb5bb6b036f5401e01cdd80e1e1e61e454905100015549f3cffffffbb6227f1e1e19e1bfffffffffffff
  | 0, 14 => 0x20020000000081f79dbbff5fb7b936fffffeabc8024b5401e0004fc90abfe1fe3225b00000141b9e38dffbb5bb65ff9dbbff5ff7
  | 0, 15 => 0x5ffdfbbfffff74fc90abfe1fe3fffbdffff5fffd480e1400614464921eaaa1ff854804000001449f3cfddddf9969f3cffffffbb6
  | 1, 0 => 0x2b7f1ebff9ebbf4925feaa1ffc00000aaaa0aa03e7fdfbfbdfbf0b6da0155e003dfbcffffffff6be3adffbb5fbe5ff9db1f55f57
  | 1, 1 => 0xb49001540003a00624400a008dd80e1e1e61e49900e14146004dffdffffffff71f7df99ddf9971e38d999959962b7f9fbffdebb
  | 1, 2 => 0xffdb55554155fab5b1fffe1ebbf4925feaa1ffc3f7fdfbffdfbffffffffffffff1e38dbbbb5bb6be7fdfffbdfbf4fedaabffffe3
  | 1, 3 => 0x5ff9dbbff5ff71f7df1155f117dd80e1e1e61e44fc90abfe1fe3301240000001c1e38dbbbb5bb6dd8041e1e01e4365b40000151f
  | 1, 4 => 0xfffffffffffff5480400000144fffffffffffff227f1ebeb9ebb4fc90abfe1fe3dd80e1e1e61e480002040020009f7dffffffbb7
  | 1, 5 => 0xcfedbffffffe309000abfe0aa07fffdfbffdfff3f7fff9fdff9fefffbfffffffb56d94000015576082000000448b936f5555e01c
  | 1, 6 => 0xfffff5555f55f0b6da0155e003bf7ffffffffbf227f1ebeb9ebb4fc90abfe1fe3227f1e1e19e1b6fff1ebff9ffb548040a0a01e4
  | 1, 7 => 0x4fedaabffffe35490598881dd414105baaa1bb44fc90abfe1fe3fffffffffffff7fffdf9fddfdff4b6ffeabfffcb01255400001c
  | 1, 8 => 0xe6ff1ffeb9ffb1f38f999d7996ffffff5f5ff5f8b6db5555e0035fb8dbbff5ff65eb8d11115556227fbe1e1fe1b1f7dfbbfffbb7
  | 1, 9 => 0xcda4bffffffe0dfd95fffe1ff7fffffffffffffdd80e141461445eb8dbbbb5ff6dffdfddddfdd71f7df99ddf997a00626622a228
  | 1, 10 => 0x5eb8d99995dd6227f1e1e19e1b7fffd5155d55f5ff9d99dd5dd70b6daabffeaa3a926bffffeaa89f3cf5555f116dda4fffffebe4
  | 1, 11 => 0xab7fbfffffebb0000000000000bf7ff5555f51f0249000000003227f1ebeb9ebbf4925feaa1ffc6fff1ebff9ffb5ff9dbbff5ff7
  | 1, 12 => 0x2b7f14155941b1f79d99dd5997a0062eeaaaaa89034f5401e014dffdffffffff754804aaaa0be4a00624400a0080b6da0155e003
  | 1, 13 => 0x60c3000000449b036f5401e01c0b6da0155e0030b6da0155e0035ff9dbbff5ff71f3cf99ddf996fffffffffffffdffdffffffff7
  | 1, 14 => 0x1e38d99995996f4925feaa1ffc5ff9db9fd5fd7c080006020060f6ff55541955f227f14141941b0000000000000a27f1ffeb9ebb
  | 1, 15 => 0xbf7ffffffffbf301240000001cbf7ffddddfd9f7fffdf1f5df5f1e3cf9999f996f4925feaa1ffc8924bffffeaa0efffbfffffffb
  | 2, 0 => 0x227f1e1e19e1b0000000000000225b00000141b1e79d999959975ff9dbbff5ff7b036f5401e01c8924bffffeaa00024a0001e000
  | 2, 1 => 0x4fc90abfe1fe300000aaaa0aa01e38d9999599640800000000405db0dbbff5ff4a27f15541941b2b7fbe1f5fe1bab7fbf5f5fe1b
  | 2, 2 => 0x8924bffffeaa000000aaaa0aa054804000001448b6dbffffeaa30924a0155e0001e38dbbbb5bb65ef9dbbfb5ff7b03655401801c
  | 2, 3 => 0xb036ffeabeabc227f1e1e19e1bddb4ffffffff4227f14141941b5ef9d99995dd71e38d9b9b59b676db40000155f4fc90abfe1fe3
  | 2, 4 => 0x2490000000039e3cfdd99f99666ff1e1e19f5b8924bffffeaa01f38dbbff5bb656f95bbeb1ff7bf7fffdfdff9fa002044000008
  | 2, 5 => 0xbf7fff5f5ff1f76db40000155f7ebadfbbb5ffedff9dffff5ff7ab7fbfffffebbbb7ff5555e01f4ec90abfa1fe3ffdb5fffe1fff
  | 2, 6 => 0xf4925feaa1ffcc180204042040b036f5401e01cdffdffffffff7f4b6ffeabfffca27f3e5e1be1b09209bbff4aa05ff9dbbff5ff7
  | 2, 7 => 0xbd36fffffffbc4fc9aabfe7fe37fffdd9dddddf60c3000000449f4925feaa1ffcf4925feaa1ffc5d80e00146144deb8dffbb5ff6
  | 2, 8 => 0xfffff5555f55fb036f5401e01c227f1e1e19e1bdffdffffffff7f6ff5f5e19f5fa14724444a009ab6fa4555e00bfffffffffffff
  | 2, 9 => 0x749240000155cffbeffffffffe6fff1e1f59f5b76db40000155fcda4bffffffe0c4801feaa1fe0a27fbf5e1fe1b66ff14141955b
  | 2, 10 => 0xfffffffffffff6fff14155955b4480000001540fd925fffe1ffc4d800abfe1fe0fffffffffffff2b7fbe1f5fe1bfffffffffffff
  | 2, 11 => 0xfffffffffffff000000a0a00a0feffdfffbdfffffffffffffffffffffffffffffffff5ffff9fff46c90000015439000e14006004
  | 2, 12 => 0xcfc91fffe1fe34fc90a1f41f43f4925f4a01f5cffffffdfdffdf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 356 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 356 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 356 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 356 then wireAt i else 0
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
  | 4 => 3
  | 5 => 33
  | 6 => 596
  | 7 => 404
  | 8 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdf283db2c985e4a36d535864
  | 5, 0 => 0xfcd022e9ef9ff7e7eb4e6a0adce122e6d43b1b0cd34bb158cd10010db56810d8afd93e75a9131683a7bf06cf9ea83b489833bc468d904d7680ef4a477e01281a7935e1136e70299d69502552666ca50960be840f54bbb3ff52bf78f84c94665b4c32a63349592de246efc1d337ba38e32fdf90212a5fa0a12894fc1b274e61d102488852
  | 6, 0 => 0x213ae119210d82f72109b4d620fd6b5a20d54d3220d1f9c12090380e20171dae1ffac3d51faca7e11d1bc8901cb356241c92a5c71b558ba11a201684189a086218917f9417b900e117021128165410291558a5db150aee641487069a146dd678140296db1182c6e910ef39b0108dfb001050454c103477ae1007fdc50fb57c4d0db0d3410c19eec00b8161930b448ef20b0f9f02097f42550920a14b088b9c37086456d6082a043d07fe25ca07f9458e07e0118d07c7c2ea077e2f71074c8454070b6e270700674a06a21a96069b9cd5066ef7a7063edf00063e36ac05fe04c00573298d0524aa2c035dc8b30295a90b01f0378001925d2d00a31e230077fe78
  | 6, 1 => 0x3e471fb43de08a373cd566513cc603293c9972a23c4fdf293bd217023b83ac583ae6eff43a3b06ec3a191304390e7ca23908675938876712379ef89d35823129355702dd351634a534eea3f03471866a3417365833d8291933bdd48c336432ef32a180f4323bd534322db3b73173559f307586e53065cdc12fdef9f82f27ccae2eb2f45a2e4233932decfa542d7eac952ceb62442caf1be12c6ef5f72c57d50b2c32132d2b7d99b12aa184d629f7ba8529a3862c2916daf829025dfc281aa24228036cc527bf8f0326ebfa14260ff3232531939824e7ddb02494ac00246ee1062433327223d00901230cdfeb22e73032220e8aa621d6d25821a00198217ea905
  | 6, 2 => 0x58814a3c587424935858fe225750f37056ca67325671b1505654fad8560c90d155dbdb8a55db648e54b718e254552b86544d099753ddd8b053d640c151e284d151af8c1e4fb993734f5a6fd74ed4d1d34ed4afe64ec6e29e4e1ebec24df6befc4dd3b87b4da7da944da559464d79976c4d595cf34ce69ba94c7d48184be9badf4bb9438c4b7212494b1bed884a33b8c749dc9e1c499b5245494076a149134c5c486c406146f8474e46a91b01464aa448464827a345f7656045e1f0ef45d63c9845b7170f4555d85f4516d08944e3171544aa8ae14479c3844468a0a243b78a884389e25841f538a14197cdb14183d77f3fd782c63f8979b43f313b653ed9fec5
  | 6, 3 => 0x71e7969571e3024d71b483b47197b2e1715db15b70f57a3e6fc98b456fb0589f6f0cb6a46ed9c95b6e9fd2286e89a2ed6e73c30c6d96c7aa6d3fe0e16cfb97846c5e9d666c195fe56b9f4e406aca05646aa885416a9ddd186a86c4cf6a7ad6976a4ef8b06a4a0e8869fdfe6a69de120469b6814f69904ec96908fc9968a9f521681b51e8665cb1ba6547369d641557546383c832632aacbf630e1ff062ef45bf62d89129626bd2a8624689f4622c5a9961e3211861c65e3560956ca760548533604f49695ff7ae685fae7b465f16df6a5e7535e45e1189e65ddeb8575dd275755d322de45cda09215c9ba2565ab529955aaea9d159452015594090be58b55985
  | 6, 4 => 0x8c8448838c5c99298c57a6608b9244918af19b8f8a85b8638a5834ad8a34afee89f22b2a89a3748f8758866387181f8f86eeafff86c1ed9a8577d885854780948498e7e78480c3ef84224d3683b63187838ebffd8341e6cc83222298828233cf822b0cab819b4b08819592b6814cb7ca8129060280e01cf38061f7477ff2edcb7fed9d407f7faf457d9e80da7c6b304c7c01d0737bb3936c7b5a16757b1c54007ad078527acc2fde7a88c6c77a2788177a05332c79db45ca793f434278888f66787f67e777bb55907747644076eb3c56768b69a97603a2dd75985b98755c77a175319faa73cad9217394cc8b7319db9a7318cf6c728a496371faf6d871f6bc2a
  | 6, 5 => 0xa826a19ea8251c4ca7fa25aba7eb8b52a7c38a13a7c35ddfa7741fd7a6ff52c9a69b6edfa680339fa5cc4276a5bd579da55dc5efa4cfdf58a49fd24ca39dd200a37f1985a3209d3aa26bfddca1c9ba37a13cc7e8a0c6eeada06ff038a065672ca03d47609fe39e249facb8849f1bbe409eafc1bc9e8831079d020fbe9c9854c09c33cacc9be6e58a9bc07e1f9bb7090c9afff91c995be1e198e0281f97b4d8af979e7853979436cb971839ac96de7161951e6b5993b384789393fe4392b0680f92890d2d91e648fb919d2cb5908fe423906b263d8fdbcb6e8fd8b9218f5a36088f1ba4238e9053338e6dd0b98e4e62f08e26e5f78dd828c28d48f9728ce582d2
  | 6, 6 => 0xc063f449c03d124fbf131bf8bec23783be50368bbd575833bb6563aabb50a754bb37a523baaf0255baa417eaba93939dba3fb5e4b9c1c96cb9720104b96ffa0db960c546b8f3fceeb87e0ee6b86aab19b8679c3bb8606fb5b80fdac9b7e9fff7b763de43b749d50ab6632867b6125a89b5fcf7eab536b543b4743d2ab464d06fb43c1602b40a363cb3d14336b334208fb2e361a3b1cdb429b1c9a275b16c7579b0ce6252b08c28c5b03b1c5fb02a2632b00b423fafd73875af9698f9af007b4baef48215aec61f7eae6c4ac7ae341a2eae111fefad51179facc407ebac614bdbab94a992ab534708aa939139a9f97d09a8ca7341a89c4f66a89a1b07a836e608
  | 6, 7 => 0xe1ea2e85e1c1dc37e0e275e3e0431105e024f6c0df3078b4df03824fdecb2cc1de3d101add580b4fdbb86e3adb11496dda8f0755d9dae7efd7f80d61d7730725d6dd4b10d6d828a2d5cd1e69d5a65f81d473ac8ad43a869fd3f2fbcad2ffe58bd2b65212d29b16a9d23889ebd2303464d1ddd35fd1c9ed1dd15b7c90d0d35e2ad0973915d00fdd70cf548207cba64ec0cb5b9707ca739fb2ca6916a6ca523962ca33ecfcc9ff4b44c978dbe5c93ab5fac9139cb6c840604cc80c58dcc802f5cdc7d9c888c646c6bec6456ce1c55adcc7c4fad538c464d16cc408eb36c342c27ec2eec356c2d568e0c204e40bc1e189cfc18f9538c11abc60c0eb8503c0d37634
  | 6, 8 => 0xf7032598f6ddcdfbf6b5bc52f69a08d6f65e2a99f63bfaf0f61649e1f5dd3d9ff582bca8f55f4681f54d7692f4dba8cdf4468a17f40d7516f3181916f2d88875f202be39f1a8011cf0b46d5ff0939f61efa703a7efa55d17ef594c6aef11659cef0000a9eef1cdc0ee3274feee27f9cdee1eed6dee13b96eee12c54dee117acbee0d2566ed652011ed4fbe9eecd82439ecbbafafec7303baec41d777ec2bbba2eb9e1ad9eb54f661eb34d81fea77d118e9fafc7ae92b2b22e91c5749e87487cde85192bee800842de785a314e71abdcee64094aee6044e4be5ad0775e4eb3f11e458c67ce43bc7c0e3e26edde3c858aae3b93d05e2a7a904e23f74c0e218a69e
  | 6, 9 => 0xffdc8cf9ff52eed6fe6ba077fe30dc64fd03f230fce467a3fce2b41cfcae0856fca1a5e7fc697111fc672583fbada986fb0d4a40fad792e2f938d80af7c0730ef7a8e1abf79d463ff79c521ef735bca1
  | 7, 0 => 0x24f1d90e2472ac89244dff9123a42b1a2358f6eb22e094e2212e127120bd10b42029837b200848ee1dbf2e791d1de2b21d0c61251c4478291c1160c61b9b06e31b7dd38d1a28899f18b98c20186b8f5c1681b180167ebc1d161ad833147387c8141f8fdd140ddc3213ec0a3313b478a2131d3b541295c32811f546a611c9fc59101b3e7b0f88aeee0f310df40ef521b50db6ae630d31a8270c56f7340c11c00d0b8d2fd30b8bbf6b0b5d6d290ae68dfb0a6e47250a4a180909c8d28f0820a78307852a5a07540f0806a906ea0626d8910564122f04e60c590499b2c1041be4ce0346c6ec02fbbdeb02f5fddb02b75e6a0295a90b0211e87400f26ece002f4827
  | 7, 1 => 0x509f8ca35062e4425036a980502e2e444ed214934e2e245a4d2f3c8a4cfebf194cd3f7294c8d80f44c86d5c94b550f714b36c4a049c137dd48be36e9487c560146e757da46d9577146cd9c504691d9b8452bb7f6443935d24389e258436cd639435ab78b422b9d8a41a8351a40826b97400015073eca17bc3e22f7d83d084ce73cf2573b3b9517d93b8c25f93922a460391c69b538d4e1af386dc67537890e223661bf2536496b5d35895b043578c84e34d1c21a3471866a33ddf93131dfadd331c32ec32ee5f83b2eb1aa0b2e84000a2d6782ad2cf45da32ce9fef52c6e01d62c4612372b537948292e66d9290f7cbd27ded557267c85392564f23a2563fe19
  | 7, 2 => 0x7adb1b2478e4f5a27834b39877bcf31076abcfae76a6ae13739f2b3971e3fb216f7c68896ef5715c6ef35e706ee55b736ecdfb846e8f07bc6bbf6b7e6b22e6936afb3f026ad542766aae48df69904ec96986998d6874221a6855adb567e36ec2679e3ab86722ad00668b0c226650e12d664a2e4d6608c41365a802da64bb1a686430b85d63ff7f4763a0070f62a89ff76271ccbe61d2dd3a61279f2a608a602b60546a1f603fd0126013f4556001d5a75f9333e95e4f53365e4e7aea5b7844285b1760205ab5abb159ba9996595bb8d458871ddb583d6cc157b2449a56713ef9563a363755ffc22954d9f8a6537f76e652b23514511c8af050d632f750c1bb7d
  | 7, 3 => 0xa3dc3944a065672ca039bc45a02c3f059e626cf09deb9d439d1d8b149bea8a5f9bca85189b94a72a9b5cbbda9b4c7f429b0e75849982f7c798a6ec689825ead296f519d9966e67f095feb81b94ea215094dbd1b492c42ceb9242763791ffdd0791869cbe911bcb6190dec3a290943691902d5b0c900cc7b68fd39d578f3934cb8ed4acb68cac4f718c0b847c8b9a7c8c8b3625d88b3305c98b02f438895dd9a188c8f860868acfaf861a5c8185db4289853493fa85203f7884fccbd184d2c17584135e9583490ab0824f20f6819592b681555e53813e6f728130b34b80b18522806485287dd7bdf57dc3c7c37d4e05b97c3a52057b7c8fb07b6389707b5a1675
  | 7, 4 => 0xca94fea2ca5b3b4dca446c1ac9b1feafc9ad816cc972257ac90dcec6c87c4895c832d664c82a4e78c796c13fc66c1ee5c629c73fc5a6a101c2d474bfc2c42a54c2157f87c181f24ec11b76cfc0d361dbc09467eac08ae272c060a091c026c9e4bff74d00bf75efa6be3ac516bd90d5bfbd15572dbae239e0bab4727aba8fd8e1ba11faf3b9fd1a70b9c4a930b98f1528b8db3bf4b7aa7e56b6270e0bb5e0fc76b492f31bb158ad0fb0b06ff8b0316723b01ce2bfafe37ca7af99e6ccaf359018ae08364cadacd301ad8c8e58ad066350ab7128a0aabb0592aa7319c3a9536d8da8fc3611a8aceb64a8845e94a7de7870a6ea9da8a64e8b36a5ef21d7a55b949e
  | 7, 5 => 0xf43dcd05f2628577f06fce5fefb3e998ef7c4fd9ef2e9b0fee9658e8ee3f6fdfee18b783edacebacec663512ebc575f6eb406b8feaacf0eceaac3b0be8f3ed30e78c552be72b167be6044e4be5f93c5de4bfa865e44b50b2e4386609e27e82b9e1f09bddde8d3599de7c5035de6a2f18ddc41370dd44ebefdc5b1b28db2c04c2db1575efdae1e332dabcacbbdab6ff36da5e734eda2371fdd982c8fbd97c8480d916e5cfd8d84504d848c9e2d80e38fad71460e3d6a4388cd6363344d5caa58dd50030ebd358ca24d2b37aa2d2a1a93cd1ef3accd175aa0ed111535ad0bc3a17d0926277d0145ca1ce54a77fcdef810bcdc8ba32cd52d7cdcae5370fcad7f953
  | 7, 6 => 0xfffe4d6bff9fd6b2ff33d146ff0c4979fee14d72febb539efe83ae67fdffbd4bfbadfa39fba0a51cfa7850b9fa359d84f8da05a4f79c521ef75ba0adf7278333f601b9b0f5ccb364f5a51193f46969da
  | 8, 0 => 0xf9554771c43bc065c0a94172ba47a138a7eb8b52a0e187959437159c8f8b65ae8302b3d67319db9a69904ec962a89ff74e31041e44efaef6448b58423e51fe3b3ba45360358f846f242a74e0196926bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80210801302aa006000000040101
  | 5, 0 => 0x100000000008004a082400000000000300000200808000000000800000000020025041200000000000080094104800004a0824000000000001000000000180094104802804210a60400000841000001440101000802108000040824404000000000200128209000009410480000031024040020500202000000000100148304808000a00c404000004010100000200808008003880800a21024054021085302
  | 5, 1 => 0x15500200
  | 6, 0 => 0x2120110100000410408000000000000000411000001c031010000e0488080000000004000000000400000000000000043040800a221240400000411000000c05101000c101880800070044040001900202000000708000109420808008481c404000500e20200000000020000600880800a6212404000000000400190649010000000000800001082000000000000000000000180000000010000000000000058c1202
  | 6, 1 => 0x2a091010000000000c0062988404005210d202000000000180000000004000010820000048022020000080081000000000100000000008000000a100000000000000000304400000000420400038c12020000405101000810288080000000002005210520200000608810011400880800a020a404000000610000000000000000e02880800072004040004802202000000000100000000010006080c4040020412202
  | 6, 2 => 0x8008000000000010004a00c40400048062020001c051010000e018808006aa004040003900202000000000080006008808008480c40400000000040018205101001414308080000082200000080a2020021060901000000184000000000008000004110000000000010000e048808000010820000038062020000000001800003204080000182200000000000300000000020000003840000091824040000000004
  | 6, 3 => 0x1c09101000000384000000082200005110920200182031010000e0088080084a1040400000000020000042080000c8324808000000000400000c11000000020881000000000080000000006000180a202000000000100149430808008000c404000000a102002888690100000000010000300440400000000020000000001000000000040000000006005310520200282641010000020040000a09084040000000004
  | 6, 4 => 0x210011010000000000000a420a4040000000000002280110100000028400000001c2000000000002000000000000000000010000001c200000380a2020020a6090100000000000000000000400000061000001c801010001200880800a010a40400000121000021007101001090488080000182200005110d20200000000000000031440800000242000000000004000000000200000000010000000000800000c1100
  | 6, 5 => 0x8000000420000000411000020005101000c1048808000000000000054122020000007080000c531080800000000080000000004002884090100109420808000010020400304c9202000000000180000000010000901440400000000030012a0910100012400808000010020000000000030000000001800c12148080000000000000004110000004051010000002840000848144040042500202
  | 6, 6 => 0x10000000000400a0990404000008410000280869010000000000400001022040003905202002026090100000000008000900c404000000a102000000108100000000008000000000800000000040000c01101000150188080000024200000000610000014609010000000000c00a0a1840400000000020000000001000000000080000014204000000000400000420800000000000c000700c404003050d202
  | 6, 7 => 0x90810009410480800000000000051109202000044290100015048808004a08240000000c1100001906490100000000010000018220000038c9202000000000100000000010000000c200000000000400000050800010541080800000000020021085202000000308000000038408000900c40400000000030001c42901000060288080082804404005250c20200200031010000000000800000822000042006202
  | 6, 8 => 0x2908290100101038808000000000400434022020012807101000000000080000000004000280e2020000000001000000000080007200404000480220200000090800000001840000000242040000000003002888690100000000008000018220000000000000028262101000000000100001192404000390d2020028a8610100114018808000001c20000000000020001c0910100006028808008621a4040040006202
  | 6, 9 => 0x5080000000000100000100200004000a2020000005081001080288080000000008000000e100002108010100144424808000000000400000121000000c8290100000104400004210a404000000000100298849010000004840000090144040051081202000248010100000000010008a182404004201220200014011010010c434808000a01c404000000000400000000000000000000c00000000020000000004
  | 6, 10 => 0x2a091010000000000c0000000008000000a10000000000020000643480800000000060000000000000000000200000018400000900c40400058c12020000007080000000484000000000000005050c2020000c64901001094208080000000004000000000200000000000011501880800000822000000000004000000508000000000004000008220000018852020020a821010011400880800000000040000000001
  | 6, 11 => 0x244290100000000010000000000600000000020029086901000000000100007004404000000000400000000020000001840800a620a40400054122020000c60901001153048080000000000000000000400202031010000000000c000000000800000000040029082901000124148080000000008000000e10200000070800000030440000000000040002806202002928610100100018808000a01c40400000c1100
  | 6, 12 => 0x1000000000080080192404000490d202000000000100000038400000000000400000121000000000001800d5018808000700c4040002885202000006088000000000010008010a40400038c120200000420800011403880800000000080000006100000000000100144434808000000000400048c92020000009080001413108080000000008005150c2020020a051010000000000c00000000000041500202
  | 6, 13 => 0x14801010014943080800000000080000000000000000000100101048808000000000200000000020021a0510100000304400008021a40400058c12020010842901000000000100000000008000000a10000298849010000a04880800a2102404000500e202000000000200012400808000000000400450c1202002908690100006008808008621a4040000000002000004208000081304808000000000400028c9202
  | 6, 14 => 0x2884090100000028400000000000400058c120200000000010000000001000071824040000000002000000000180000000000000000000400000000020000c01101000000384000000024200000000000400298829010000020040000a0908404004040a20200000208800000e018808000020020000000000020020a82101000d5400808000301c40400000000040000000001000000000080000000000000000e102
  | 6, 15 => 0x100000400400000000000800450022020028262101000000000080000000002005150c2020001c0910100000028400000000000400000411000002a091010000000001000000142000000000000000000000200000038400000000c2000000000002000000000080006008808000010820400304062020001c01101000000000100084a10404000000000400102071010001403880800000000040000000001
  | 6, 16 => 0x20000004840800a210240400304122020022860901000150488080062988404005210d202000000708000000304408008621a4040000000000002126090100140424808000b182404000000000400000000018000000000000a421a40400000000040001c051010000001840800072004040000000004000000000200000018408000000000400038c1202000000000200000000004000700440400000c1100
  | 6, 17 => 0x20000000000c00030044040000000002000000000000000048400000301440400204062020000000000001493048080000000004003040a20200290829010000000000c000000000800000000020012a0310100000000004000000000000000000040001c03101000000484000000000006002108520200190649010011502880800a621240400000000000001c011010000000000000090044040000000003
  | 6, 18 => 0xc09101000000484080000014204000000000400000090800000000000c00000000020000084100002988290100000000008000000420000504c8202002824210100000018400000000000800415042020000005080000d540080800000242040000000000
  | 7, 0 => 0x20000002840800000000000000100102000000508000000000000000010220400000000020000020880000000184000000208204000000e10200000848810000041440800000000040000104102000000908100000038400000001c20400000000000000084081000002104080000000000000000000400000000000000021040800000000040000041102000000000000000304408000001c2040000000000
  | 7, 1 => 0x308100000304400000020a20400000000020000000000000004304080000190204000000a10200000800810000003840800000000080000000001000006288100000000008000001420400000121020000080081000000184080000024204000000000400000000000000003840800000000080000000004000002088100000048408000000000400000c110200000000020000001840800000042040000006102
  | 7, 2 => 0x82081000000000100000000000000000000100000420800000000000800000000000000041102000000000000000000000000021020400000000040000000001000000284080000200204000008510200000808810000001840800000000040000000004000000508000000000000000000000000000121020000080881000000184000000000000000008110200000000010000000001000000000000000012100
  | 7, 3 => 0x4088100000048408000000000800001001020000003081000003044080000014200000001210200000620810000021440800000000000000000004000000000000000000000000002420400000c110200000000000000004840800000142040000006102000000908000000104400000000000000000c11020000000002000003044000000000008000000000400000070800000004840800000000000000006102
  | 7, 4 => 0x2000000184000000082200000000210200000648810000000000000000000080000101102000000000000000000010000001c2040000000004000006088100000000010000000000800001081020000042881000000000080000000004000000000400000000020000000000c00002182040000000002000000000000000320408000001c20400000c81020000064881000000000040000000008000000a102
  | 7, 5 => 0x324408000018220400000c1100000000108100000000000000001c20000000021020000000002000000000000000000000000000000000000000000000030440800000000000000000000000008688100000038408000000000800000000020000007081000000000000000182204000000000200000000000000000840800002022040000000000000000000100000028408000018220400000c4102
  | 7, 6 => 0x3081000000000000000004204000000e100000000708100000000008000000000000000021020000084881000000000000000014204000000a100000000908100000000000000001c2040000006102000000308100000008408000001c204000000000000000428810000043440800000000000000000002000006088000000048400000000000800000c1102000000708100000038408000000c2040000000002
  | 7, 7 => 0x100000038408000000c20400000c11000000000000000000484080000182204000000210200000840810000000840800002022040000084102000000000100000310408000020a2040000000004000000000200000000000000021820400000c510200000070810000000000000000000000000000004000000000200000000010000021a204000001210200000000000000020440800000822000000000000
  | 7, 8 => 0x908100000000010000001c20400000c1102000000308100000000010000010a20400000061000000000000000000284080000014204000000e102000008008100000000008000000c2000000006102000008488100000324408000008220000000c11020000000000000000000000000000004000000e1000000003081000000484080000200204000000000000000000020000001840800000142040000100102
  | 7, 9 => 0x200000000004000020020400000c510200000070810000004840000000242040000012102000000000200000028408000020020400000c110200000000000000043440800000242040000000003000000508100000400408000000c20400000021020000000000000000000080000000000000001210200000000010000020440800001822040000109102000000000000000028408000020a2040000000000
  | 7, 10 => 0x80081000000384080000024200000000a1020000000000000004004080000014204000000000400000000010000030440000000000000000000002000000000200000000010000001c20400000000000000000002000004104080000024204000000000000000608810000002840000000142040000002102000008408100000210408000018820400000411020000000002000000184000000000000000000a102
  | 7, 11 => 0x40881000004244080000182204000000a102000008288100000028400000001c20400000c11020000086081000000184080000190204000004110000000070810000000000000000000080000000000000000708000000048400000000c2040000000002000000000080000304408000000420400000c910200000010810000000000c0000000008000000000300000030810000000840800000000000000000000
  | 7, 12 => 0x2840800000000000000100102000000308100000000008000018a2040000000002000000000000000000000000021a2040000006102000000000200000048408000000000400000000040000000002000000000000000004204000000a102
  | 8, 0 => 0x80000000000000000000200000000010000000000000000000040000000002000000000100000000008000000000400000000000000000001000000000000000000004000000000200000000010000000000800000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 105 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 105 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_736 : ∀ i, 736 ≤ i → i < 749 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 736 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 749 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736))))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 426 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 426 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 30 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 30 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 0, 64)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (340282366920938463463374606061405208576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101749__k11_aux

theorem PEqualNP.Outside.V_meta_101749__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606061405208576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938463463374606061405208576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101749__k11_aux.upper, PEqualNP.Outside.V_meta_101749__k11_aux.lower⟩
