import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110829__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffcccc00000000cc00000000000000ffffcccc00000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xececececc000c0000000000000000000ececececc000c0000000000000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffa0a0f0000000f0000000f0000000ffffa0a0f0000000f0000000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffccccf000c000fc000000f0000000ffffccccf000c000fc000000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffececf000c000fc000000f0000000ffffececf000c000fc000000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (34, 98), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (66, 98), (74, 106), (80, 112), (82, 114), (88, 120), (90, 122), (96, 98), (96, 112), (104, 106), (104, 120)]
def r1sG : List Nat := [26, 34, 42, 42, 48, 50, 50, 56, 56, 66, 74, 80, 82, 88, 90, 96, 96, 104, 104]
def r2sG : List Nat := [58, 98, 58, 106, 112, 58, 114, 58, 120, 98, 106, 112, 114, 120, 122, 98, 112, 106, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [114530541269090, 114564666122864]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781fe0f3e3996342b37ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffaf3eb996b56b77fff5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (42, 106), (43, 107), (45, 109), (46, 110), (47, 111), (66, 98), (67, 99), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (77, 79), (77, 109), (96, 98), (97, 99), (97, 101), (100, 101), (100, 102), (104, 106), (105, 107), (105, 109), (108, 109), (108, 110)]
def r1sG : List Nat := [14, 15, 34, 35, 37, 38, 39, 42, 43, 45, 46, 47, 66, 67, 69, 70, 70, 71, 71, 74, 74, 75, 75, 76, 77, 77, 96, 97, 97, 100, 100, 104, 105, 105, 108, 108]
def r2sG : List Nat := [78, 79, 98, 99, 101, 102, 103, 106, 107, 109, 110, 111, 98, 99, 101, 78, 102, 79, 103, 78, 106, 79, 107, 78, 79, 109, 98, 99, 101, 101, 102, 106, 107, 109, 109, 110]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [115754962079330, 84986286137934, 115754927022693]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000ffcf83f80f83c6387ce730007fbdef31b666b5affffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe557ffcf83fa8f83e73afce739cdffbdef73b666b5afffffffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (20, 28), (21, 29), (24, 28), (25, 29), (37, 101), (44, 60), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 101), (76, 92), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124)]
def r1sG : List Nat := [12, 13, 20, 21, 24, 25, 37, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 69, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 100, 104, 105, 105, 108, 108]
def r2sG : List Nat := [28, 29, 28, 29, 28, 29, 101, 60, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 101, 92, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 101, 113, 101, 116, 120, 109, 121, 109, 124]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [62867204567068, 115677115784304, 115642958093413]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9a5f4b52
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33333333000000003333333300000000cccccccccccccccc00000000000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x3468d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffc0ffffff00000003ff0ffc3cf83c0ef03b3c603cf0f3cf31b32dccb6affc00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9fffc0ffffffaae40ad7ff6ffdbff83d4ef53bfd697cf5f3ff73b32dccb6affeab9aae40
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 28), (14, 30), (14, 78), (20, 28), (22, 30), (24, 28), (26, 30), (26, 58), (34, 98), (38, 102), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 58), (56, 60), (56, 120), (66, 98), (70, 78), (70, 102), (74, 78), (74, 106), (76, 78), (76, 92), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 112), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124)]
def r1sG : List Nat := [12, 14, 14, 20, 22, 24, 26, 26, 34, 38, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 56, 56, 56, 66, 70, 70, 74, 74, 76, 76, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 100, 100, 104, 104, 108, 108]
def r2sG : List Nat := [28, 30, 78, 28, 30, 28, 30, 58, 98, 102, 58, 106, 60, 62, 110, 112, 58, 114, 60, 116, 62, 118, 58, 60, 120, 98, 78, 102, 78, 106, 78, 92, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 98, 112, 102, 116, 106, 120, 110, 124]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [114530541269090, 99189424004154, 118979962215536, 61772038020154]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74d37497c977c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaab555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x15401540154015401540154015401540002aaa80002aaa80002aaa80002aaa91111111111111111111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4310a664210966432186632107665432106
  | 7, 0, 0 => 0x4321066
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff80003fffffffe0000000000007fffffffc0001ffff0000ffc07fe03e3c3c0f1c07ce7cc0f330f1c87c03323e336fd6
  | 0, 1 => 0x3c3f0e3f8318ff003f801fc1ffccdc1cc9029
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x553500001ffffffff2acb04000000354d3effeab2bffff80aaffe07fed3efc3d4f5d57cffcc5f372f1c9fd57327e736fd6
  | 0, 1 => 0x3c2b0a2a830055001f8012c12a8cd818c9029
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf1c05751c9dcc0d114e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 28), (13, 29), (14, 30), (14, 78), (15, 31), (15, 79), (20, 28), (21, 29), (22, 30), (23, 31), (24, 28), (25, 29), (26, 30), (26, 58), (27, 31), (27, 59), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (66, 98), (67, 99), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (77, 109), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (96, 112), (97, 99), (97, 101), (97, 113), (100, 101), (100, 102), (100, 116), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 20, 21, 22, 23, 24, 25, 26, 26, 27, 27, 34, 35, 37, 38, 39, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 57, 57, 57, 66, 67, 69, 70, 70, 71, 71, 74, 74, 75, 75, 76, 76, 77, 77, 77, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 96, 97, 97, 97, 100, 100, 100, 104, 104, 105, 105, 105, 108, 108, 108]
def r2sG : List Nat := [28, 29, 30, 78, 31, 79, 28, 29, 30, 31, 28, 29, 30, 58, 31, 59, 98, 99, 101, 102, 103, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 58, 60, 120, 59, 61, 121, 98, 99, 101, 78, 102, 79, 103, 78, 106, 79, 107, 78, 92, 79, 93, 109, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 98, 112, 99, 101, 113, 101, 102, 116, 106, 120, 107, 109, 121, 109, 110, 124]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [115634364641378, 100293248293946, 62038276662556, 95860304256078, 100258720062522, 85054197472334, 100258385239118, 119122216439398, 115685739273328, 118945784492386, 62875795219002, 115651548028005, 99189440847162, 115823917145189, 115685736473200, 28786639856924, 62875323210810, 119122216426612, 100259190372380, 100259105959994]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 179
  | 7 => 1442
  | 8 => 936
  | 9 => 55
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x704a868d5c1865883369c7b9
  | 6, 0 => 0x5d88dc4e5d4fc7eb5cc65be75c95286b5c6d7e33594311d4591270ca58cd11035896577c5759650d55ec9d3b52db392750f23a4d4f67317b4cd657584a722e714a219f00482da9bf44bd9bbc44211fef441ee5034320af3f41e34521415cd873410153aa40c700493ff530653db60dca3b7c76223a6464d239a196613701c371364881dd35c2670034e3dcaf3265fee82f6632172de818422da262152c37b41b2a2f954b29867f20274b37c82742bd21265065ea24d79c642030fe281e5413231a8cda1117f6bf5a173c2f3a1661155e14d842ea13fd840713204c4510b4e7a6101dc71a0f36c44b0cf95e9b08842f7207f83b8f04ee6d6703f2e4e903eb20ac
  | 6, 1 => 0xaed4ad3eae6201c8ae1288acadf4fb33ac2deafcabf47c4faaa909efaa6a22e1aa686bb3aa293e28a9e0ef06a895137ea8399c24a72e3c89a64ce86da5feb99ba4088595a37633b1a10f204b9efdc6609ed14b879a6eedf09a584fad97e2908a9436e0d090db2d638e7bc27b8cf978fa8cdb9e198a91f67e89f7d1be890e09fe8837ac848763092e8676138984c4dfba841bc98f836b2d9e827c8e2f816a23fc7e60ab3a7e5afc1a7cfb40037ce2cf0e7bde4caa7abadbe97a26a7b4789afcba779abbe37747ab73742f473973f73073733bac7d6fecf7ca6e4065b26b1a143a6a22ec2769d8073f66b398d1628a77f46182354260e27952600fc13a5e882f58
  | 6, 2 => 0xff68ba9efe010d0dfdbca722fceda352fcc73906fb4f0224fa9a7e07fa21ddacf634ef68f58fd286ee4aa60ced8cb20eed279848e86049dbe7ac0757e704dad0e61dd170e60aac35e558b309e3ef3edce0a272b6df9f2beadf4548b4df1f1ac5dd17ce62d7b84166d7775cadd47d3dc6d24490aad23bf3b3d12d4ba0cf8a878cceede554ce28adb5cab14746ca6714f6c9c15ba7c41c6b72c405e489c2b52095c21c1dcec1dc9a0dc18e893ec11ed75aba540b84b9ef4932b96108cfb8aec7cab4a46f24b2b3fb23b1c02771
  | 7, 0 => 0x9e8b8d709e56f4408ff05a5089a90f10891d3ec08809e49087b508f0877c898085b41480853a23f080ed28007afb533079c6dbe0758499e0755a699072f7f9a06eb86ba06e6a5af06e51c2a06931115067fba6506702c4b064302cb0630f1ee060dadcc054191a1052a474c04e2684b04d04f7504c8ed3704c274a204b784ae049cc46f049c212e0453a7160439375003ab2eb503688d6502ed7fe902d6b59702c0323a02af43b602a5da0702884e510268c7ad02225ac90218019b01d9bbc601c0a2e701701e9d016262400151c799014b17eb0145ee08010c7b6f0104198300e3454100a943aa00a7770100828467005a07ef00569969002483ea001cc999
  | 7, 1 => 0x163d5819163d2d17162a77ff1626f00815e7beba15c9631715497591152e3375150382cc14c0bcb2149189b61488b2a1146ac20b1426747f13f3707213db80c413cca60e1385109f137d159a13675ed813525e1412e3be4f12c267c9124bebdf124b489e12456c1d12373fbc1217d2181210122411ec4a091170a814115dfbf91101aadf10a1038e10820ec2106f59aa1019c3b40fa5401f0f645b660f050e7a0e9bbe830e9ae28d0e586b1a0e150fb00c902a490c52c6710c18f2de0c110c300c00dc9d0bfe21200bda75390b9faaee0b918e6c0b5aefaf0b4507a70b37ca880aef37990aec1de60a9bb57a0a91bd830a7485a10a5779500a35e04f09ecdd2d
  | 7, 2 => 0x2080df25205b4efb201b7f3d2014f6c6200418632003596b1ff036351fe61bc21fdd55ed1fb56d7a1fb278471fa1abf61f58caf81f3c79491f33d85e1e6a2cb51e502afe1e4bb9171e40eba91df2033f1d79596f1d3c2d0e1cf51ab41cbc460c1caf01861cadccc41c8e841f1c71e4881c1b4f211c0f84c21bf5e1041bd7173a1bc4a2331bbca6341b8602ee1b84f9731b77b3c31b4ae3291b072cbb1aefe2661ae869901ad7126d1abfa9ea1abab8251a8af6b41a7d1fc819fed26a19edad7f198d37cb192304301919e216190d62d619011df9188ddd571885cd541874ded01823ad1117f3691517bf34b417ac9467179f56e0175808f016c7a70f166030cc
  | 7, 3 => 0x2aaf75172a90604b29e3487529b8cb43295b6156293cc1c12931c02928f4c9af28e7344628a985ec287a1f84284d8d952834324928063d3828025eef27db75e527daf619278b7ca5278056112757fe68274327e3272ca486267858ab26653d7e265d7657263cde682634f4c4261edfee2604191425fbf88525d99be225c8bcd825b8ea7e259602d1252993fe251ff9a024d1ae5b249ed5922490f636246cacb82457c9732456bfc224115f1d23ec7f8923daaaca23b2d78a238c1e28234d75252304fb0d22febb0022ee679722cbbd5722bed460227764612271615e21e026002192358f20ef212b20e0c95520d44a1520ae5540208e2214208cfc252086e9f0
  | 7, 4 => 0x3652973f364a85543613f7823601a23235e429ae35bd0c7535a094a8357a787a354007b0352a87163524f82634ee810e34dbcbf634b1ebf2347ab70e33a2557d33153461328181fc327dfa053233e70f3204fa4d3168332f3164e7e83144371030fc9c9530e893b330cb4cad30c1874830be6335307d7e7c305d900f2fce003c2fa1bc442f4f3ae72f3605002f01fb1e2efc0c8a2edc79862ea3725f2ea2529b2e31d6302e2d98992e0e63d32e08965c2dcef4e22daa3e912d8fa4172cf997152cc663a72c680b9e2c5edd722c1954252c0bc31d2bf013192bdfc8002bc41b672bba257a2bb31bf82b895bc02b57f9062b2191372b03cfe62aff62512adb17f5
  | 7, 5 => 0x41c1df4a417fc0944173eeaf4128b858412617ef40ace5ed407c8821406732c9405a00c340438986403d4dc33fd7371e3f7e665d3f61959f3f4384b93f3f760b3f0ca2f23ea2494b3ea0d5ee3e7a741d3e7243073e4b1ee13e43a00d3df1af803dab0aa53d6d90453d45f12b3d306db33d0b30453cf23fa03cabcc2d3c766e513c763adf3c26095c3c1464d73bdd40a63bb7bdcc3b8dcaae3b6da7023b56b80b3b3596cf3b0067963af7f12a3aaab52d3a6dfa2b3a15bdcf3a12801f39f0b0df39cae2fd398866643976a0a9395d73d23904278738b4604b386169bc37d726b9377d400337754f5e373c43c537246ae436b1bf2b36ae235836a54b32368c4a3b
  | 7, 6 => 0x508548005025c54b50163bdf4fe997fa4fd24aa64f2366ae4ef628104eec50ff4edfaee24ec9c2a14eafde7c4e50438c4dec75334deb8f024daf738d4d974eeb4d5727714d3320ad4cdeec904cbf4ce24cafc42b4c940c4e4bec6c984be803844bcddd2b4ba9c4c84b49022a4b1abb974b17522e4b0b215c4abd17144ab3b23d4aa167104a77870c4a1e2fb04a0ee071498c6bec496638ed495d7fa148a6f85548471d16480d3d3747555d4e473b8c36472b46ac463433174598f8e74585f89845553f88448c154e4482dbe7446036eb443b71ab4417dafc438a343e4361a93f434e2aa442bf322f428bfec1424d1e51422a4e42421a610e41e127b141dca50e
  | 7, 7 => 0x5bb897685b56835f5b3d4abd5ae63bb05a9eb6445a6f4f0a5a659f515a51b0685a4f1bf45a3f1ea55a25d2055a1bbdbb5a04736659fde2ca59e6eac659c7dc1a598fc8a5593190ac58ee55845891ac815821f3d65801c42a57efe95c571f670657105f8757070c4f56cf2e8f56b3e7e056b38935569130f856901fa956887ab056650c99563011c7560b054655e8acb955e5f96d55d15a34556ef3b3554ca5bc550f262354ff3522549851f0548765b65476faa3546ab4455442c4755428944e5410e65d5402e19b53e2c52953ba0d8353b74a9a5302960f52f635d452bede43529eb812525c070052564fcc522f72ed51bceae6516870d55127d96850ffbcde
  | 7, 8 => 0x66028f3c65f834e665a3f96a657a267a6566451d6522b22b64e7d4c564e4a61b64db244e6482279c641f140363d7187c630a18df62fa3f2962e9a1cf62d1bbfe6236c44d6219dbb56200f11861c90b8661c56d4a61c4ca0961b2090b61b207b2614187b8610723526105ed1760e056b160927ba8601628c45ff749165feaad155fe8db155fd6dc105fbf91bb5f97c6c95f81a1c95f57bf115ef28c9d5ece81bf5ec9502f5ec709475e84028c5e7eeda35e21f32a5e1180a65e0501665dfd2e695dfc1d035ddd122b5dd1ec855d557ca95d448e255d2a089a5d2039a05cb7b4485c7829765c6f06355c09abb45bfa40e15bf9ce315be1c1aa5bd90eab5bc1c96e
  | 7, 9 => 0x709b34bc70988420708c04e0706e7105703d20ac7034ea247014b70e6ff9f4c36feafa706fbc41e66f6c091b6f0d31046ed9ebf36ebd3d3c6eb3f09e6e93a4626e7d88a06e379d406e295eb96dee6d9f6de78ef06d7144b56cfe579d6cf2dada6cf2899a6c8448876c51769d6c3955c36c38ee186c0ef7276b9f19b56b12ba756b0f69a26b04a4196af397156acca3e36ac05b686a9942516a77507169a3cd406989a0f669840b4f68f7627768c9207468c8312968afb5526884795d6810f87c67fe436467f50e07678a283067886c8367828600675519e267494377673ef01566f34cfd66f2a25166e9484066afd5556689ded7664a37e86609cdbe6602d479
  | 7, 10 => 0x7d17b4527caee35a7c8e66227c7cab337c5a822b7c4018437c0960437c06d0a07bf5e21c7bd4fcb57bc7bc8f7bbd82d77b92d5907b7562417b6994847b4e07a07b2246947b205a2c7a9af9cf79f31e1879a807f8799459167923b56e7907e91678bfda4378af36c1789757187856e101785591a8783dceec77f5cd5477d0a06477be71ec7791900277848f7c776d562d77238cbc76f25705768628ac7664c19b762e75cc75b65fd375ae762f7570a549755d61e3753cd87c750cc31e74ffc07c7477b38173dba24373bb31c973a2ad45736600f473631c917318b35072b66a12725cb80172226be5721be5d971ee1d66715faa2e715db38f70f0696570abd6ca
  | 7, 11 => 0x87c5dd0987bc9a84878ee184875bae1686e9adc286e0833686d2dcde8698f625864f6fe9864a17618645f2558611d767856d995c8561294c84d3cffb84a63bd9848f9194847892e484554d61844e15b2842f58ea842ce847841b1ca483b3d10983af9dc38395fa12836a57f883420aeb83337b9383134f6282649a208255a15a823ec0d7822613d18215a08081d3c32f81c1eef58159c9f08139b63e812d36fe80b06233809a22398094519480761e0080295af17f7dac247f570ff07f0d5c5f7ef0b9af7ebd748f7e95877f7e92f75d7e8f65687e8830077e1641fe7e0913087ddc08ac7dc3de7e7d7fd5b67d7f39fa7d78da657d58310d7d4e079d7d475ee2
  | 7, 12 => 0x94aba7e19487dfc6944ae95793e5cbe993e3147793dbdd1893c53f1393b4f316939971f692cbdb9a9254013c92165aca91a1805b919a97cf91945fd9916abb3b91519451913fc5b29113a2ba9110daea90fc68cc90faa97290e37b6190c20f4b9079741d901e67d38f7116658f4736618f235d358f156fc48ef38f198ebddac68e8f31768e1bccad8e112fb38de891008de4625f8dde53a18dc931fe8d4c72af8d391bff8d32f1478d321c798d31ab898d1a424e8d0962348ce6217b8c3351a28bee0bd78b9bc9e58b34b7658b313f3789b5f810898c180c896d434e8959ec9e88dc4f8288d88a2d88856b3a884a06e78822531b88100a5d880cee8687ef607b
  | 7, 13 => 0xa0d0ad3ba0c97d86a0c6f477a0c698b2a0801229a07a6f98a07618059ff826e09ff4e7b19f73db939f62cb0c9f473ef19f215fbd9ef5815a9ea443139e9ddfd89e4b06549e36d2649e1e2fe69dede79d9db3b2ca9d94ea5e9d8b78239d65f69e9d1992669d1829b39d1299bd9cdbcf409ca0039b9c9face29c9763979bc9c8119bab27c59b8fb2109b680f909b0e5f319b02a3d69ae143e99abd2e659a8db0ae9a757b5a9a552cae9a3e72399a1ae87b99d39a8b99a96ef699a7df6a998ff08099664168993a630598f6b6c89886f9ef988194bd97fff7a597c78bb997bb0c79979656a297047a5c96ec295d967bdb71965f42d895738f3a955aa24e94cd206b
  | 7, 14 => 0xacc4bd5cac9d4b7eac65e7a8ac5bd2c7ac523555ac16f3faab915a7fab4a57d0ab392a54ab1e6490ab15b541aa6a22e1aa5056b2aa1d5a1caa06d6bfa9e134e3a9cc75e1a9be5ca7a9472e0fa92d13a9a9084913a7df69cca7dcc229a783613da76b286fa71f4004a71bd314a6d67604a699e0a7a6971700a696b787a681b707a67bea5ba66ecf14a640357ba62644baa6122c92a5ed39f8a5ecd2b1a5df2d46a5b44f89a5b00606a541e7aea500c3e0a4a9a228a476667ba44775c2a37e4e9ca323c780a3120dc9a3058112a2ff69a9a2feb719a2d4b0bba23591f7a232fd31a20e0a97a1ff4b3ca1c4a359a1bba7cca17419bfa16164ffa1340ca8a1237dda
  | 7, 15 => 0xb7b5fe2fb7ae08a2b7a1f54db78e6097b754e947b739b4d9b736e016b6fad843b6b77083b655f301b5c78f63b5a4d64fb57b861fb55bb435b5582c3eb54488cab50cda0bb5049979b4e46663b48a66c7b471f2e3b45d2689b4098ec8b3dc40a1b3d61c99b3839ff3b2df2d80b2b73e45b2754e97b24ac5edb23aac22b2115aa0b2050e1db1f69d32b1aaa775b1a4cd32b1935d20b17be717b096b845b06b73f1b05bfabdb0040d53aff6235bafae72acafa095e0af9c5338af7c2f46af497b24af2ac814af29480eaeb1f0d4aeac7f4faea20834ae500f21ae322b3fadf88a58adc0bf04adbefb81ad97e07ead89a750ad5428b2ad3a037dad3340f4acf8b329
  | 7, 16 => 0xc19d24fac18604b2c17e92afc1609695c153693cc1275bc5c10ff2eac047c27ec041c7fec029304abffe1095bfcc71d9bf96f89dbf83f7c1bf7ad17dbf3fd4d6bf16cc31bf127549bf0d2c90bed35d5dbeb062d7be844f39be6838b1be4ea189be2ad96ebdd2b3b4bdc50318bda6d551bd816734bd67066dbd482c64bcf52ed7bcd86f7ebcd0c1c0bcbcc066bcb82618bcb499b3bc8f5deebc6486b8bc62989dbc5c52a1bc53f60abc346a2ebbd7c7acbbc864ccbbc3745abbb2d512bba7e2a8bb70eca8bb3418a8bb0557aabace1b3bbabe8c3aba7e2584ba2d1138b9b17a84b94cd0e8b9375b9fb8c36772b89a4bd5b84bc6d0b7fa50e7b7d46b43b7c8b347
  | 7, 17 => 0xce143b7dcde4a846cdb60cafcd97494dcd886acdcd7b9949cd679067cd3d5fe9cd3421fbcd203388ccfc7b30ccf20270cc88d239cc669e25cc493475cc478247cc057ca9cb761153cb214f4fcb03894cc98542edc951df9bc945605bc8a8244fc893a476c89041a3c871f6cbc861f688c80901c9c7d6f5bac76058dbc72e71cbc61e73d1c5fce653c5f8d7a5c5c6048cc5bbbe75c59b4121c56630fac55a2346c537b917c5330afec5321e52c49f11efc47e3942c47709d4c46159fdc454b06bc4497720c42598aac4198dc8c3f8e2d3c3ec82f8c3b8207ac3aba13ac3246cf4c31dbbbfc313fc70c2aac395c25696b2c21db6f2c1ef4465c1e6d52bc1a7f180
  | 7, 18 => 0xd698ab1fd670a0d3d66a4724d64c5e49d63f6913d633f60ad6076318d600ba5dd5ef94f4d582a74bd56132d8d545c405d4e71ac7d4b8aee9d4ac1b9bd4a41cafd45cea96d445b925d43ee6d4d42cda16d40d082cd3e51f19d3cffe8dd3beedddd3b5ed70d3984e2ad395ba5ad34c6c91d345fb93d31f1a50d30e7a80d2f06e18d2c617f7d275bea4d234f3ead202a09cd17678aed16d7dc2d168923cd16747ead15ac8aad14c61b5d130158dd12d17d1d0f9b3c2d0e8f49cd0e5aa67d0af28cfd06952e4d066fb3cd045cd86d02833bacfdb168ecfd71f6ecfb91ec9cf4d4a37cf4c4c6acf363497cf0cfdf0cf007eb0cefcf6b9ce85770ace4da72fce2a00c4
  | 7, 19 => 0xe02ea024e0277a65e01c9ac7dfc005fcdf6be908df565032deea97d0de50faa1de495e59de1622acddf1c139dda7b50cdd749ccbdd632c39dd5f9754dd455094dd41dc4add1950dedcc2863adcc11cffdc9f5b07dc8abbcedc40dd8fdc3e8f5edc198727dc185a64dbef145fdbc2816ddbbe72bfdbbbd8b2dbb49797dba99926db8b9fa6db69d66cdb57c61adb2656a1db15adefdae8fa02dad63e3adab7518dda86b84eda706628da0b77e9d9ec8cf9d9c529f5d9bdf3e6d9b4fd8bd969bdaed9541a87d92f797bd8de652fd8c02ba6d8ab8c6dd8233b4ed7f60505d7b888aed7b762f6d79fc674d74b9fccd739dc77d72631afd723b091d6ecf6dfd6cf9d79
  | 7, 20 => 0xecb0f16cec953893ec63bf3bec48cf8fec1a5c24eba62559eba35667eb8a2c20eb7388ebeb6b3dcfeb50b2f4eb31f22aeb1ba777eaf3ab7dead661aceaca10f1ea5ac554ea4dbb54ea4cc358ea450fffe9d2a346e95de944e8aa65b2e875cb50e7e1bd1ee7889a4fe776ca17e74bdd42e73c13c8e6cc7cd7e6af0601e69c1567e6311454e60aac35e5d3c32de5abbc3ae5661d35e52a800ee4d7559fe4b57172e4b3fc33e4ae3a4ae485ba91e3fe676ce3e115d3e3d9d697e3aa4360e37b7936e36cade1e31ab5a9e29b2344e293de15e25b2778e22be860e2279065e1843e2ce144e1cae13de105e0f8803fe0cf0ae9e0a04c60e075f5ffe062fcdbe02fe6a6
  | 7, 21 => 0xf8b68fc1f87c35dcf860be5ef85763bff855826cf8458c3cf7aedcd5f7a652a3f76bee8ef75ce064f7481018f6be1b59f6b5523af665e77af65f197bf5d72480f59c2682f51b9b1bf4f61812f4dc82a0f4b52652f494a606f48dc47df4216b0bf417d57ff40ddffff3c3f0e4f37b5fc6f32ad085f3077764f2967310f264f621f26323a3f25056e8f234ecb7f1a6c6a7f16413b5f13e1ccef116c312f0f98832f0e6f45bf0ca90eaf0b3f493f09c7637f0900a86f008d9a9eff34a12efd58197ef9d6152ef2bee39ef189e53eec41471ee9f484bee98eaf0ee5ea42fee587d50ede010e7edbe51e7edb1d2a7edaa811fed853575ed784389ecf5c8ddecbb661c
  | 7, 22 => 0xff6b44a2ff68985bff369054fee102d9fed01455fe6a0aaffe3e28e3fd3cf676fd3b8b21fd1e2335fcd36892fc792c06fc5978d2fc09642efb9fd784fb763187fb48fb2efb3c0fc5fb3400ebfb1b8d44faebec65fac76612faa06856fa860c56fa73d564fa6d2ca9fa0eb0fffa0e9511f9d49f2af9a9375ef9573119f93ef3d4f906bdb1f8d54773
  | 8, 0 => 0x120d0f3e12034bf411f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f71088948f100673930fd78a7a0f6354fd0f4b63b70ebf39420dcb36fc0dadfa5a0d7d6c860cd5cba30c96cc030c6a0e1c0c5d09e50c51f0e90c3965cf0c00dc9d0bfe0a830b0609310adca4e30abeb7b10ab35a530a7b81a90a79ceff0a7084620a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a3509362f25090539cd072f7f9a072b442106f8520306d864de06b831c80630f1ee05576b580542e9eb048b09aa04372296039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d030207384501701e9d01203cb5011ae94c0028e6e600274461
  | 8, 1 => 0x247c3e7f24582c8423d66c0123c8f7f123511c7e22cbe4a522643afd224ab559216a7a5e211ed87820fe59dd20e76f1520e0c95520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51ebe6d631d6cc1251d29cf891cf51ab41bfa5e071b7a5e6c1b2c93f61afe2ed51ac0a6871a8a871e1a69146e1a512f1a1a19358c19d9378519adf713198c7073194af0fa19056fde18f6971718d249fc1884162217d0b1b817beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c63814675938143b447a13f1825713e03d4013b9b2991398ef5013741cbf13525e1413172ba712afea60127e084312125046
  | 8, 2 => 0x342ef2dd3415ef49340a2dc333fa8a6f3380ffa7331bd8e2326090e2322fe9df321af5983211bcff31caa44b31a90883316461b03157935130f8a76830ef0df930be63352f407caf2efb36e42efa42272ee480802ecb0af82e8161812e5e87332e5ad0f42de250752dc2dfc42d964cd22d8fa4172d85324f2d616a342c76797b2c6d94d32c54b4db2c07c3d52b7606152b61d0852b1fd4852adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad92a03bd0c29cf964b292cd5a028f77bf628e43b1e28d33cda28c111d3283e128927b71d742770017727335ae8263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e258b089325050bbd24bbdf59
  | 8, 3 => 0x462e36a1460f732745c4a49d454ab35b451c491b44a1f9124464ac9d4424224d43ef3faf4328eb01431145a44273a13c4210a9cf41dca50e41a5e610416b83fa4129e34b40cb005240bb7374404bf1994005044c3fb6052e3f6bf1183f22939f3ea9d6383e8e344a3e70b6583e26646d3d421e443ceb48163c82caf53c5548163c1a0eb13bef7fd43be217903b6409d33b6203c23ac240543ab9038339def1f939a40a0839a231d33958a0f3394fb8b4392c4c5d38b598033804dfb9379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f893670394336650291360b263135d682b235a63ddb357b3705351f28e73517af4534f2412834ee810e
  | 8, 4 => 0x5a4f1bf45a3189ca5a04d7e259e10fc758d9d41758afec95583fe4dd57b36da457897d185709eed656bc14ea566fec935627727b55b0691a55802c59555817c955432b3054faa4b654b439e852ffcd5b52f4ce4052d9dbb352d7e4e852c743405288adbf528823fa52877815527b42665259d3f652564fcc520cb61851b693ab4fd860234fb656414f67b15a4f47666b4f3dc68f4f23b3f54ef8d9b44d8b8bdc4d5b0f1f4d1f0d0a4c976bcf4c3413564c197ce34beff0934bb054c54b7de2204a46c8134a3e12424982a83a48c49ed048812873485d335648262bfc47b97a1f47aa8650479eb2bf4747e7a84729fcca4719203d46a7880d467d24f3465f8381
  | 8, 5 => 0x6905f1de689a8b936845dcd76810f87c67fe436467c38335679d2e7c6718f76466a00faf66963696668492776633c4bb66337e2b661c891c65cf86ba65a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1650d0185648b31c7641f1403640b0b21639ff5ea62e4a8246256236e623d59bb61c4ca0961aab76f619d587e615fcb7161437d3a60de9ed75ffebdc45fe8db155f9c88fb5f42f66a5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d220a4f5d17cb925d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c5f392f5c09abb45b104e755b0a368f5abc8ed05ab1743c5aa50f235a659f51
  | 8, 6 => 0x7824a817781bbe88781b5a2d7761408c775fe21d7703944876f5200b7656ba3b7610422375f5044775ae762f75a3384475799391756a51b37546e97a7506df3b744b2fc67433b9e77432ac4a74202eff73f2d57473e2a59b73d6544573c806ee739aba4d737e3fee736600f472f0848b72de8bd97265fc277261ed79724be98d723112c2716e180b709f29e0709007b3706ee5427014b70e6ffb47d66f18262b6efb5b9c6ecdba586e9f6f316e99fac66def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86caaddd26c6fb5386c3fb0cc6c2af9786c21c35c6bd100ab6b6945db6ad2bbe86aad1ab569a020e96990f250698745fb
  | 8, 7 => 0x869920c38679d8ee863e8dca85ed797e85e9baae85d3cf8785a5fba685618e7784a4eb0984554d618379858d8338b34d8335bccb8319792382912c53826e74648245fc6c81a96b4a81a0fddb81825f168160916380f8674380bf2f2980a4cea980761e00805cdfa18059a2527fdacc907f4e6f717eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7dc3de7e7dbe67387d8efbe07caee35a7cacc4a47c6652a27c5139427c29ac4f7bf5a68f7be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a4dbe1a7a4a86af7a32246e79eed83c79eac4a4796de2c779413ee278bbf1df789c2ad6
  | 8, 8 => 0x980b978697c1956c973ed5bb971b78fa971b0b0c971576b396bfd52d95f617029575775e94ba15be94964da3948b20549403e07a93ef512a93c5d46693b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e7692239134916cbbed913ca0a89117501e90f3b9b090bff9e990bb5efa904481bd9016997d8fd5b8278f7e85b78f76f72b8f532f108f0439188e53f6198d8d8c8c8d7050208d0962348cf9d90f8ca08ee28bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af104c38aebb8cd8abc432d8a59084f8a31c075896c6154891d8b73890870db88f3d1a288d9bf08887fc317887d9a7e8836d17687d44ae6878f7c00873abcfc873a7812
  | 8, 9 => 0xaba72f48ab8343f3ab5143c1ab24231eaaab0016aa83b7faaa0ea173a9dcb0daa9950cc8a8b166afa89baf21a87d0737a86d7689a81a4110a7b45779a7a52599a7451c10a7325707a69ea38aa6132c8fa5e1048ba5979a20a54897d8a53e5d47a381d7eaa2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1893cd7a1798e48a1227608a0cdf1f5a0580e3aa01ea3699fe86e8d9fdffdca9f796eda9f7083209e7fde839ddc40279d9b0b2d9d99e6009d7dd3be9d74f3089d5b548d9d4346a79c702a6a9b2729919af4a6149ac5a49b9abe4f199a6fb1559a24df759a1ae87b99f3538199e605dd99563c299953801d98a02c339856c76d
  | 8, 10 => 0xbb314856bb004d94baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8a6039ab7f3667ab777c4cfb7687b7fb7304f88b6e81122b6b87180b6ad522db655f301b6074455b5c96880b55cf615b4e46663b4ca53c9b428e0a8b3a73663b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b2eae545b2aee19fb270e6dfb1c7f7b8b1b9b89cb1aaa775b1969067b1935d20b1835a13b12b8a76b0ba412eb0a24d24b07988ffafe6373aafb0dd90afb0ccd5af29480eae42d19aadeac070ade478c5adb40031ada8e087ad512624acade3f4ac88f15aac857047ac36fad4ac0707d9abd1ae2faba938e9
  | 8, 11 => 0xd3261dd9d303e22ad2ef3c3dd220727dd2093797d1d1994cd1866965d134612bcfe6e6c3cf7e006acf1e1ca8cee4c0d7ce88a557cdfdc547cd8669b3cd75390ecd6a2309cd3d5fe9cd1adb1fcb9ed109cb0bf4d2caada87dcaa8a944ca6f605dca5fb61ac95ae30ec93813c2c88e04d1c8056c20c78ef939c74fc98cc665ab70c5abd254c57e8c6bc57678aac56e85b2c550af1cc541960cc4fea445c4c3a943c4724e40c397ce49c35c2706c31a71ffc2938dd3c2797b39c24a4dcbc2054b3fc1c7c6d9c1162fb5c01f313fbf45b7d7be91cc00be9151c1be3cff8dbdadf2e6bda79e73bd29a123bceb6dddbcd86f7ebcb08eaabca76cc7bc61b383bb73ec4e
  | 8, 12 => 0xe39c45fae2699555e25122e0e24d3f82e1b418c1e144e1cae11b01c6e0ad28e6e0839152e02ff8c6e0197569dffc3c88dff6d8e6dfdc66f4df80c0bcdf7e4a35df632782df3590d5df333469df3041e7deea97d0ded08536de2301cdddcd7784dd999779dd836026dd2676c2dcdb46dbdcae7700dc400327dbfc84aadb9cc1d4db6181a4db22e5a3db194a79db1011a3da67937eda3bba91d9997548d980a4dad962ace9d92f797bd909a4cbd8bf007fd8a058a1d8233b4ed76b586dd7575791d744e4e4d702bf77d64c5e49d621e117d6069045d5a17579d56e1b5dd54d50f2d4e71ac7d4a1fb70d4950c5cd46d5c29d4289873d4029aa7d3e96be5d395ba5a
  | 8, 13 => 0xf43ab31cf412b20ef3af6996f2d80fa1f2cdd8a2f29d48ebf1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fa02bdf0f52b22f0ca0198f0c94cbff09d6ea6f062e301f02010b5efa70086ef8f5aa1ef56e089ef463ff4eef0d408ee9ef714ee936416ee5c5056ee43f5cfedc89cd9ed529dd5ed4cb68ced235708ec49cb77ec02065ceb9a0147eb6e52dfea5ac554ea35130de9ece1f0e98d012ee955a311e90c618ae857eb01e7b46f4be7a23e5ee7919837e7489cb8e7484ecae6c9add1e6b6c017e6666fb2e646e807e642a797e60659a2e6004226e5b3348ae56d3d5be548998ee5443967e5439b84e4ee52bee4c3df4fe48b24f7e3e7eb29e3db6be9
  | 8, 14 => 0xff6babe3ff42f187ff27f417ff26a433fea82cddfe9888c1fe2600bafe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfd6b0a0dfcfd74c7fcd07d12fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2fa3b72c5fa15893bf9305a69f855826cf8213c27f7e6f7f4f7e43a7df783d16bf7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f50052a3f4eb2b32f4e5aef1f4a87c20
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffcccccccc0000000000000000ffffeeee00000000cccccccc00000000cccccccccccccccc0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc00000000cccccccc00000000ffffeeeecccccccc0000000000000000
  | 0, 1 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffffffff00000000cccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ffffffffff00000000ffffffff00000000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ecececec00000000ecececec00000000
  | 0, 2 => 0xfffffffff0f0f0f00000000000000000ffff0000ffff0000ff000000ff000000ccccccccccccccccccccccccccccccccffffffffff00ff000000000000000000cccccccccc00cc00cccccccc00000000ffffffff000000000000000000000000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000
  | 0, 3 => 0xff00aa00ff00aa00ff00aa00ff00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a055555555555555555555555555555555aaaaaaaa00000000aaaaaaaa00000000ffffeeee00000000ffffeeee00000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ececececccccccccececececcccccccc0000ffff0000ffff0000ffff0000ffff
  | 0, 4 => 0xeeeeeeeeeeeeeeeeccccccccccccccccffffffff00000000ff00ff0000000000f0f0f0f0f000f000f000f000f000f000ff00ff0000ff00ffff00ff0000ff00ffcccccccccccccccccccccccc00000000ffffaaaaffffaaaaffff0000ffff0000ffffccccffffcccc0000000000000000ffffffffccccccccffffffffcccccccc
  | 0, 5 => 0xcccccccccc00cc00cc00cc00cc00cc00aaaaaaaa000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a033333333333333333333333333333333f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ee00ee00ee00ee00ee00ee00ee00ee0000000000ffffffffffffffffffffffffffffccccffffccccffff0000ffff0000
  | 0, 6 => 0xffffffffffffffff333333333333333333333333ffffffffffff0000ff000000ff000000ff000000ffff0000ffff00000000ffff0000fffffff0aaa0fff0aaa0fff0aaa0fff0aaa0f000f000f000f000f000f000f000f000cccccccccccccccccccc00000000000000000000ffffffff00000000ffffffff
  | 0, 7 => 0xeee0eee0eee0eee0eee0eee0eee0eee0fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000eeeeeeee00000000eca0eca0eca0eca0eca0eca0eca0eca0eeeeeeeeeeeeeeee0000000000000000ffffeeeeffffcccc0000000000000000
  | 0, 8 => 0xf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f000f000f0f0f0f0f000f000ffffccccffffcccccccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffeeeeffffeeee000000000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0feeeeeeee00000000eeeeeeee00000000
  | 0, 9 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0ff000000ff000000ff000000ff000000ffffaaaaffffaaaaffffaaaaffffaaaa0000111100001111ffffffffffffffffccccccccc0c0c0c0cccccccc00000000cccccccccccccccccc00cc0000000000f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f000000000ffffffffffffffff00000000
  | 0, 10 => 0xffffeeee00000000ffff000000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000ffffeeeeffffeeeeccccccccccccccccaaaaaaaa000000008888888800000000ffffeeeeccccccccffffeeeeccccccccececececececececececececececececcc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 11 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffecec00000000ffffecec00000000fe00fe00fe00fe00fe00fe00fe00fe00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0cccc3333cccc3333cccc3333cccc3333ffffffffff00ff00ff00ff00ff00ff00f0f0e0e0f0f0e0e0f0f0a0a0f0f0a0a0eeeeaaaaeeeeaaaacccc0000cccc0000
  | 0, 12 => 0xff00ff00ff00ff00ff000000ff000000ffff0000ffff00000000000000000000ffffffffeeeeeeee0000000000000000ff00ff0000000000ff00ff0000000000ff00f000ff00f000ff00f000ff00f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccccccccccccccccccc8888cccc8888ffffaaaaffffaaaa0000000000000000
  | 0, 13 => 0xff00cc00ff00cc00ff00cc00ff00cc00f0a0e0a0f0a0e0a0f0a0e0a0f0a0e0a0aaaaaaaaaaaaaaaa8888888888888888ffffeeee00000000eeeeeeee00000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffcccccccccccccccccccc0000cccc0000ffffffff00000000ffff000000000000
  | 0, 14 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaaaaaaaaa00000000000000000000000033333333ffffffffffffffffffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0aaaaaaaa888888880000000000000000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaffffeeeeeeeeeeee0000000000000000cccc8888cccc8888cccc8888cccc8888
  | 0, 15 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0ff00ff00ff00ff0000ff00ff00ff00ffeeeeeeeeeeeeeeeeeeeeeeee0000000000001111ffffffff00001111ffffffffcccccccccccccccc3333333333333333ffffececffffecec0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0eeeeeeeecccccccceeeeeeeecccccccc
  | 1, 0 => 0xffffeeee00000000ffffcccc00000000cccccccc33333333cccccccc33333333ffffaaaaffffaaaacccc8888cccc8888ff00ee00ff00ee00ff00ee00ff00ee0000000000ffffffff33333333ffffffffff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000fc00fc00f000f000fc00fc00f000f000
  | 1, 1 => 0xffffffff0000000000000000fffffffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffeeeeffff0000ffffeeeeffff0000ffff000000000000ffff000000000000ffffeeee00000000ffffaaaa00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffeeeeffffeeeeffff0000ffff0000f0f0f0f0f0f0f0f0f000f000f000f000
  | 1, 2 => 0xaaaa0000aaaa0000aaaa0000aaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccccccccccc00cc00cc00cc00ff00fa00ff00fa00ff00fa00ff00fa0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffff0000ff000000ffff0000ff000000aaaaaaaa88888888aaaaaaaa88888888
  | 1, 3 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffaaaa00000000ffffaaaa00000000ffffffff00000000cc00cc0000000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000a0a0a0a0ffffffffa0a0a0a0ffffffff
  | 1, 4 => 0xffffcc00ffffcc00ffffcc00ffffcc00ffffaaaacccc8888ffffaaaacccc8888ffffffffffffffffff00ff00ff00ff00aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffff0000ffffffffffff0000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff00
  | 1, 5 => 0xeeeeeeeeaaaaaaaa0000000000000000ffffffff00000000ffffffff0000ffffffffeeaaffffeeaaffffeeaaffffeeaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff0afaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafaf
  | 1, 6 => 0xffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000eeeeeeeeccccccccaaaaaaaa00000000ffffeeeeffffeeeeeeeeeeeeeeeeeeeefffffffff0f0f0f0fffffffff0f0f0f0eeee0000eeee0000eeee0000eeee0000
  | 1, 7 => 0xccccccccffffccccccccccccffffccccffffeeeeffffaaaaffffeeeeffffaaaafffffffff000f000000000000000000011115555111155551111555511115555ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 8 => 0xeeaaeeaaeeaaeeaa0000000000000000aaaaaaaaffffffffaaaaaaaaffffffffff00cc00ff00cc00ff000000ff000000fefeeeeefefeeeeefefeeeeefefeeeeefcfcccccfcfcccccfcfcccccfcfcccccffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550
  | 1, 9 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffff00000000ffffff00ffffff00ffffff00ffffff00aaaaaaaaaaaaaaaaffffffffffffffff0f000f000f000f000f000f000f000f00a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ccccddddccccddddccccddddccccdddd
  | 1, 10 => 0xf000f000f000f000ff00ff00ff00ff0000ff00ff00ff00ff00ffffff00ffffffffffffffffffffffccccccccccccccccffff5050ffff5050ffff5050ffff5050fff0fff000000000fff0fff000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0afafafafafafafaf0000000000000000
  | 1, 11 => 0xeeeeeeeeeeeeeeeeee00ee00ee00ee0000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000cccccccccc00cc00cccccccccc00cc00ffffcccc00000000ffffcccc00000000fc00f000fc00f000fc00f000fc00f000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 12 => 0xffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffffffffccccccccccccccccccccccccff00ff00ff00ff00ff00aa00ff00aa000000000000000000fffffffff0f0f0f0ffccffccffccffccffccffccffccffccffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 13 => 0xffffffff00000000ccccccccffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaa0a0a0a000000000a0a0a0a000000000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaff00ff00ff00ff00ff00cc00ff00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 1, 14 => 0xffff0000ff000000ffff0000ff00aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000ffffaaaaffff0000ffffaaaaffff0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa
  | 1, 15 => 0x33332222333322223333222233332222ffaaffaaffaaffaaffaaffaaffaaffaa030303030f0f0f0f030303030f0f0f0fffaaaaaaff000000ffaaaaaaff000000eeeeeeeecccccccc0000000000000000ffffa0a0a0a0a0a0ffffa0a0a0a0a0a000005555000055550000555500005555eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 2, 0 => 0xffffaaaaffffffffffffaaaaffffffff5555555550505050555555555050505022222222222222222222222222222222a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 2, 1 => 0xfffffafafffffafafffffafafffffafa00000000ffffffff0000ffffffffffff50505050505050505050505050505050000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000ffffaaaaff00aa00ffffaaaaff00aa00a0a0a0a0a0a0a0a0ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 2 => 0xffffffffffffffffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeee11551155115511551155115511551155555555555555555555005500550055005555555555005500555555555500550000003333000033330000ffff0000ffffffffaaaaffff00000000000000000000
  | 2, 3 => 0xfffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f00000555500005555555555555555555503030303030303030303030303030303fcccfcccfcccfcccfcccfcccfcccfcccccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcffffffffffffffffcccccccc00000000
  | 2, 4 => 0xffff0000ffff0f0fffff0000ffff0f0fff000000ff00ff00ff000000ff00ff00ffffaaaaffffaaaaffffffffffffffff00ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeeeeeeeeeeeffffffffffffffff00001111000011110000111100001111
  | 2, 5 => 0xffffffffffaaffaa00000000000000001111111111111111111111111111111155555555000000000000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaa00000000ffffffffffffffffeeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 6 => 0xff00ff00ff00ff00ff00ff00003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaaffffe0e0ffffe0e0ffffe0e0ffffe0e0aaaaaaaa00000000aa00aa000000000000000000ff00ff00ff00ff00ff00ff00eeeeaaaacccc0000eeeeaaaacccc0000ccccccccccffccffccccccccccffccff
  | 2, 7 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa005555550055555500555555005555550000000000ff00ffffffffffffffffff55555555000000005555555500000000ff00ff00ff00f000ff00ff00ff00f000
  | 2, 8 => 0xeeeeeeeeeeeeeeeeeeee0000eeee0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaffcfca8a8fcfca8a8fcfca8a8fcfca8a800ff00ffffffffff00ff00ffffffffff00fc00fc00fc00fc00fc00fc00fc00fc
  | 2, 9 => 0xffffffffccccccccffffffff00000000aaaaaaaaa0a0a0a00000000000000000eeeeeeeeee00ee00eeeeeeeeee00ee0000000000000000003333333333333333eeaaeeaa00000000eeaaeeaa00000000ffffececffffececffffececffffececaaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 2, 10 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffc0c0c0c00000000000000000ffffffff00000000ffccffcc00000000dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffccccccffccccccffccccccffccccccff00ff00ff00ff00ff00ff0000000000
  | 2, 11 => 0xffffeeeeffffeeeeffffaaaaffffaaaaffffffffffffffff00000000ffff0000ececececececececa0a0a0a0a0a0a0a01313131313131313131313131313131300005f5f00005f5f00005f5f00005f5fffffaaaa00000000000000000000000055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa
  | 2, 12 => 0xfffffffffffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaa00aa00aa00aa00aaccccccccccccccccccffccffccffccffbbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeffffeeeeeeeeeeeeffffeeeeeeeeeeee0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 2, 13 => 0xf0f0f0f0f0f0f0f0f000f000f000f0011111111111111110000000000000000ffffeeeeffffeeeeffffccccffffcccc0000ffff0000ffff0000ff000000ff00ffffffffffffffffffff000000000000fcfcececfcfcececfcfcececfcfcececaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 2, 14 => 0x333333333333333333330000333300000000aaaa000000000000aaaa000000005555555555550000555555555555000000000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000fc00cc00fc00cc00fc00cc00fc00cc0011111111111111115555555555555555
  | 2, 15 => 0x33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f01111111155555555111111115555555555555555555555550000000000000000ffffffffffffffff0000000000ff00ffffff1111ffff1111ffff1111ffff1111
  | 3, 0 => 0xeeee0000eeee0000eeee0000eeee0000555500005555ffffffffffffffffeeeeeeee00000000aaaaaaaa00000000ffffffffffffffffff00ff0000000000fcfcfcfc00000000fcfcfcfc0000000000003333000033333333333333333333ff00f000ff00f000ff000000ff000000afafafaf00000000afafafaf00000000
  | 3, 1 => 0xcc00cc00cc00cc00cc00cc00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff0fff0fff0fff0fff00ff00ff00ff00ffffffff00ff00ff00ff00ff00ff00ffffff2222ffff2222ffff2222ffff2222000055550000ffff000055550000ffff
  | 3, 2 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaa00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ffeeeeeeffeeeeeeffeeeeeeffeeeeeeeeeeaaaaeeeeaaaa0000000000000000ccffccffccffccffccffccffccffccff
  | 3, 3 => 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaeeaaeeaacc00cc00eeaaeeaacc00cc00aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc000f0f0f0f0f000f000f0f0f0f0f000f00ffff5555ffff5555ffff0000ffff0000ffff0000ffff0000ffff00ffffff00ff
  | 3, 4 => 0xff00c000ff00c000ff00c000ff00c0000000000000000000ffffffffccccccccffffaaaaffffaaaaff00aa00ff00aa00ffffffffffffffff000000000f0f0f0fffffffffffffffff000000003333333300005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0f
  | 3, 5 => 0xffffeeeeffffccccffffeeeeffffcccc00000000ffffffff00000000ff00ff001111111111111111333333333333333333333333330033003333333333003300fefefefefefefefefefefefefefefefefffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000eeeeaaaa00000000eeeeaaaa00000000
  | 3, 6 => 0xffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0ecececececececec0000000000000000ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
  | 3, 7 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffffffcc00cc000000000000000000eeeeeeeee0e0e0e0eeeeeeeee0e0e0e0cccccccccfcfcfcfcccccccccfcfcfcfeeeeeeee000000000000000000000000cccceeeecccceeeecccceeeecccceeee
  | 3, 8 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafaececa0a0ececa0a0ececa0a0ececa0a0000000ff000000ff000000ff000000ff
  | 3, 9 => 0xff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffeeeeeeee00000000cccccccc00000000ff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333ffffa0a000000000ffffa0a000000000
  | 3, 10 => 0xaaaaaaaaffffffff00000000000000001111111111111111ffffffffffffffffeeeeeeeeaaaaaaaacccccccc00000000eeeeeeeeffffffffeeeeeeeeffffffffffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff
  | 3, 11 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0000f000f000f000f000f000f000f000fffaaeeaaffaaeeaaffaaeeaaffaaeeaaffffeaeaffffeaeaffffeaeaffffeaeaffffaaaa00000000ffff000000000000ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000
  | 3, 12 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc000000000000555555555555000055555555555522222222000000002222222200000000aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33
  | 3, 13 => 0xececececa0a0a0a0ececececa0a0a0a0eeaaeeaaeeaaeeaacc00cc00cc00cc00ffffffff00000000fffffffff0f0f0f0ffffffffffccffcc00000000000000005555555555555555555555550000000011111111000000001111111100000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc
  | 3, 14 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffff00ffffff00ffff0000ffff0000ffaaaaaa00000000ffaaaaaa0000000000005555000055550000ffff0000ffffffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000fffffffffcfcfcfc0000000000000000
  | 3, 15 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff5454545454545454545454545454545433333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffff00ccffff00ccffff00ccffff00ccffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0fddddddddccccccccddddddddcccccccc
  | 4, 0 => 0xccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050
  | 4, 1 => 0xff00ff0000000000ff00ffababababababababababababababababaaaaaaaaaa00aa0000000000000000001111111133333333111111113333333300ff00cc00ff00cc00ff00cc00ff00ccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00
  | 4, 2 => 0xfcfcfcfcccccccccfcfcfcfccccccccca0a0a0a0a0a0a0a00000000000000000eeeee0e0eeeee0e0eeeee0e0eeeee0e0ff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaafffffffff000f000fffffffff000f000
  | 4, 3 => 0x11111111ffffffff11111111ffffffff00ff33ff00ff33ff00ff33ff00ff33ffffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000aaaaaaaa00000000aaaa000000000000ddddddddddddddddcccccccccccccccc0000000000000000ffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 4, 4 => 0x3ff03ff03ff03ff03ff03ff03ff03ffffffffffffffffffcccc0000cccc0000ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 4, 5 => 0xff00ff0000000000ff00ff00ffffffff00000000cccc000000000000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffffff03ff03ff03ff03ff03ff03ff03ff0300005555ffffffff00005555ffffffff000000000f0f0f0fffffffffffffffffffffffff00000000ff00000000000000
  | 4, 6 => 0x55555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500005555000000000000555500000000ffeeffeeffeeffeeffeeffeeffeeffeeaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff
  | 4, 7 => 0xfafafafafafafafafafafafafafafafaffffffffaaaaaaaa0000000000000000ffffa0a0ffffa0a00000000000000000fffffcfcfffffcfc0000000000000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 4, 8 => 0x555555550000000055555555ffffffffffff00000000000000000000ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000
  | 4, 9 => 0xffffffffffff0000ffffffff00000000ffffccccccccccccffffccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffffffffff000000ffffffffff000000333333330000000033333333000000000f0f0f0f000000000f0f0f0f00000000ffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000
  | 4, 10 => 0xfffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ff00ff00ff00ff00aa00aa00aa00aa00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 4, 11 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 4, 12 => 0xff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000
  | 4, 13 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc0000000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000
  | 4, 14 => 0xffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0fffff0f000000000fffff0f000000000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff000000cccc0000cccc0000cccc0000cccc
  | 4, 15 => 0xfff0fff0fff0fff00000000000000000fcfcfcfcfcfcfcfccccccccccccccccc0000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaff
  | 5, 0 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00
  | 5, 1 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 5, 2 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000
  | 5, 3 => 0xfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000
  | 5, 4 => 0x30303030303030303030303030303030ffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c02020075010030080601540400c02004005
  | 6, 0, 0 => 0x102609415028096010240081502809601003008230741260302200c020542160800400c020200960300407c1e0540960100300801074076010030080e07005606c0400c1a0540960300300819060096044030401502817603016008150281460100300813028126044030400f028096010020380a034056030040080b028096
  | 6, 0, 1 => 0x10030080107007606c0400c020b0096030040cc320540960300400c0209c216010030083102812601003008190c00960100208c0a034126030040942f0280960300406815034096010020040a03407601003008230482e6010030080e0b40560300400c1a0b0096030040ac2a0540960a40400c0208c0a60302800c0209c096
  | 6, 0, 2 => 0x1003104150280960100300840054076030040c83f054096030280f8020280960103d0401502817601003008230f0126010030083b054396030040c83a05409601003008150383960300400c020543860dc0c01003068156010030080a0d81260303500815028146010030082307012606c04008150340960300300815028346
  | 6, 0, 3 => 0x10260c8150b40960100300815018096010030084b028126010030084a02812601003124150c00961200400c020540a60300411c15028096010030380a110056030030081506043601026118150280960300400c021144360300400c1511043601003008230b41260dc1b0100300815601003008010b407603004108020540a6
  | 6, 0, 4 => 0x105a0082302812601003008150c04360302800c5905409603016118150280960305600c021600960105700c020540960305600c021544360300400c021500560303509415028096010030080e14c0561480400c02004096030040c8511400960304f138320540961340400c020380561300c0100300815600c020380a060056
  | 6, 0, 5 => 0xc0208c0a06012601003008400546561340400c02004076030030681506009600c020040a06007601064118150281460100308c0a1101260300418c62054096010030040a1100760300400c020540060300400c02184606010030085f08c1261780400c02054096030041745c054096030160c8150b4096030030085b028096
  | 6, 0, 6 => 0x300400c0205471601003068150c00960300400c021c0436030041bc6e0540960300400c021143960305600c1a154096010030080e1b40560a0030080e02809606c0300815060096010030086c11409606c0400c15110096030031ac150280961a803008150280961340400c0208c1260300400c021a46061a06700815028666
  | 6, 0, 7 => 0x300400c020547a60300400c791e00960302200c021140960300400c77028096030040f85c054096010030080e0282160300400c6203c0960300400c020544360300400c021440760302800c0205443606c5600c02154096010030080e0147661d40400c020040a6030041d032054096010030080101c736010030087208c126
  | 6, 0, 8 => 0xdc0c010030081960302800c0205460621c0400c0205409601003008860280960300400c022140560300421002054436010030080a20c05609816008150288261a0032041502866603004200151fc096030041bc0205443603004008150287e6010030087d05412601003008151f00960300400c620541760300400c020287b6
  | 6, 0, 9 => 0x6c0400c020544362446400815028146010030080124007601003008150288f6030042382a0540962348c00c0205409622c0400c0205409622c2800c020540960300400c1a0544360100300823048766030040f4620540960300400c150288a60308900c0205466603004200150b4096010030080101c7660102622015028826
  | 6, 0, 10 => 0x30041bc02144096030040c8950b4096030350082f02809603003204690286660300400c020b0436030670084502809606c041bc02054096030042101a054096010030080e0740560302800c021440960300425062054096010020540a24c0960309200815028096030041bc1a05409606c0400c02054096010030086c054096
  | 6, 0, 11 => 0x300407c8e054096030040081503443606c0421002054096
  | 7, 0, 0 => 0xc27c020540a2780970000c0105a008150280970000c2740400c020b00970000c00c160085f0540970000400c020380a0b00970000400c020549c0280970000400c790540a0c00970000c00c0226c150600970000c010032680a0b09970000c0103e0085f0540970000c00c02170150600970000c00c02100150600970000c01003008620b00970000c01003008152600970000c00c151101825c0970000c01003258021e0097
  | 7, 0, 1 => 0xc010030085f0544370000c00c0217c2c0600970000c00c02054a80600970000c01002188150340970000c29c4e008150280970000c2980400c020540970000c010030085f0546570000c010a50540a1108270000c0105f054440340970000c01002054a40340970000c28c0400c021c0097000a22740400c020540970000c0107400c02054097000370300400c02284157000a001064008150b40970000c0100208c0a034097
  | 7, 0, 2 => 0xc00c160540a110097000ae01003008150280970000c2b40400c020540970000400c02054ac0c00970000400cab008150c00970000c010aa0c80a0b00970000c0103e0540a1100970000c01003008150281770000c010030082c0243970000c274040081503409700004008150380a0340970000400c0209c150c00970000c244030540a1100970000c01003008152a40970000c0109a0540a0349970000c010020540d0242e7
  | 7, 0, 3 => 0x400c02054b80c00970000c28c0400c020544370000c2dc03008152d86670000c01003008152d40970000c294020540a0608270000c2d00400c020540970000c0085f0540d0600970000c010032045f0540970000c01003008152cc0970000c01003008b2054097000b1010030400f0280970000c28c03008b00540970000c01003008450247670000c0100300815024af70000c010030ac5f0540970000c010020282c034097
  | 7, 0, 4 => 0xc28c0400c020540970000c0f8020540a0600970000c01003008153000970000400c022fc0a0c00970000c2f80400c020540970000c0100300815028bd70000c01003008152f00970000c01003008bb0280970000c01003008152e80970000c13404294020548270000c01003008150b4147000a223003008152e40970000c010032205f0540970000400c02054b90c00970000c00c0a0b0440600970000c010020540d024397
  | 7, 0, 5 => 0x3701003008150b4307000b1010030405f0540970000c01003054c61100970000c1340405444034097000b101003040150281770000c010c5008150280970000c0a0c5008150280970000c01003310c30080970000c010030082307009700037030c2010030081570000c134040f8020540970000c0540a1100d0600970000c1340400c2c1100970000c0105a008150288270000c3040407c020540970000c0a0030540a110097
  | 7, 0, 6 => 0xc00c810540a0600970000400c02054cf0c0097000ce01003008150741270000c3344e0085f054097000cc0300400c02054097000370300400c020549770000c010030542d32c0970000c1340400c020544370000c134030082c0600970000400c02054ca0c00970000c00c963240a0600970000c010630081507409700056010030080e0280970000400c020540e0700970000c01003008c80540970000c0100300815024c77
  | 7, 0, 7 => 0xc0106f0085f0540970000c00c02054c60600970000c134020540d0600970000c1340400c810540970000c010020540a3580970000c00c880540a0600970000c0a003008d5028097000370300400c020b07670000c3500400c020540970000c010d30c8150280970000c1340400c96324097000040f4020540a0241270000c010d20540a3440970000c1342800c020540970000c0100300815024d07000041a003008152d8097
  | 7, 0, 8 => 0xdb01003008150700970000c010da008150280970000c010030081501c7670003703004008150347670000c3344e0540a1100970000436403008150c0097000370300400c5f054447000370300400c02054a470000c1340400c880540970000c010d8008150280970000c01003008d51b4057000370300435c020540a7000370300400c0208c0a70000c01003008230f00970000c01003008690281270000400c15074440c0097
  | 7, 0, 9 => 0xc01003380150b40970000c00c02054900600970000c28c041bc020540970000c13c0400c320540970000c0104e008dc0280970000c01003008df054097000370309d010030081570003701003008150380a70000c010020540a3780970000c00c15070440600970000c01064118150280970000400c020546d0c00970000c0100300815028dd7000370300400c020542e7000370300400c02188157000a001064008dc028097
  | 7, 0, 10 => 0xb11340400c100540970000c010030089507409700037030030085f0541870000c0103d008150247670000c1340439002054097000e30300400c020540a7000370300400c020282c70000c010e21400a1100970000c2dc03008150746670000c010030083c0b00970000c3840300815028097000293380400c020540a70000300815074180c00970000c0100300869024767000b100c100540a0600970000c0106f0540a110097
  | 7, 0, 11 => 0xc01067008150281270000c00c02054e90600970000c010e80c81502809700037030042a8320540a7000e70100300815028097000e601003008150281270000c15803008550247670000c01003310020540970000400cc30080a0c00970000400c0226c150c0097000370300400c020543970000c0103e0080a0240570000400c02170150c00970000c01003008e50280570000400c02100150c00970000c010840085f054097
  | 7, 0, 12 => 0x400c02054a80c00970000400c790540a02412700020010030040a1100970000c0100300815024ee70000c010033b4151100970000c388021400a0600970000c01003008dc028147000370300400c02054ec70000c1bc020540a0600970000c010640c8150b40970000c01003008150280770003703004008150280d7000ce01003008230281270000c00c023ac150600970000c010020543c0340970000c010ea00815028097
  | 7, 0, 13 => 0xc0103d008150280970000c01003204690280970000c01003008230b4097000cc0dc0c010030544470000c13404388021400970000c010630080a0b00970000300815060970c0097000f10300400c020540970000c01003054f01100970000c1580400c020544370000400c020540a3bc0970000c134041bc0205409700037030030540a1101870000c28c0421002054097000ce01003008150482e70000400c0217c2c0c0097
  | 7, 0, 14 => 0xc010030082c3e4097000041a003008150740970000c010023e0150340970000c00c020540a3dc09700004294020540a0c0827000040085f0540d0c0097000a00106411815028097000f60300400c02054097000f50300400cf40540a70004d3cc0400c02054097000370304d010030544470000c010020c895028097000ce010030080a0b01270000c01003008d50147670000c3c80400c020b00970000c0106700815024767
  | 7, 0, 15 => 0x40f8020540a0c00970000c0100300815240077000ce010020540a0341270000c3c804008150340970000c01003008d50282170009100c020540a0c0097000a223003008150247670000c010030540a3f40970000400c0a0b0440c00970002000c020040a0600970000400c020540e0b40970000c010fc00c020540970000c0100300815024fb70000c2340400c020540970000c0104e118150280970000c3e80400c02054097
  | 7, 1, 0 => 0x40540a1100d0c00970000c010031e4150247670000c0105d008150280970000c13404210020540970000c00c0205504060097000370304d00c020541870000c40c034085f0540970000c04403008150740970000c010020540d3e40970003703101010030081570000c010030540a40009700003058020540a0c00970000c010030082c3fc097000201340400c020040970000c010fe0082a054097000cc0dc0c00c02054187
  | 7, 1, 1 => 0xb10103d040150280970000c01067204150280970000c2dc030080a0b06670000c16835008150280970000c01003118150281470000c4280400c02054097001090300400c02054097000030080a0b0180c00970000c0104e0c8150b40970000c00c02055080600970000c41c0400c02054097000a0010640085f0540970000c01003008154180970300400c020540a0482180000c01067008150280970000c010020b105034097
  | 7, 1, 2 => 0xc2dc020540a034667000020540a034180c00970000400c810540a0c00970000c24403008152b00970000c010030090d0b00970000c010030c8510540970000c00c150b4440600970000c0105a008150281470004d010030082c0c00970000400c963240a0c00970000c010030685f0540970000c010020540a4308270000400c020540a0c00970002800c020540a0c00970000c01003008150290b70000c01003008dc074097
  | 7, 1, 3 => 0x370300400c020543c70000c01003008154480970000c28c0400c1a0540970000c00c020540a4440970000c010020550d0340970000c01003008150251070000c43c0400c620540970000c01003054440246070000c01063008150700970000400c020540a4380970000c0880400c020b00970000400c02054c60c00970004d010020540d0c00970000c010022540a0340970000400c880540a0c0097000a0010640540a110097
  | 7, 1, 4 => 0xc04403008152900970000400c15070440c00970000400c0205518028127000a0190020540a0600970000c08804008150340970000c010030081545c6070000429426008150288270000c00c02055050600970002001003008010280770000c01003055161100970000c1586f008550280970011501003008400540970000c01003008154500970000c010030081544c097000ce01003008150701270000c010030085f054147
  | 7, 1, 5 => 0x309816008150280970000c010030540a1101470000c010033240a4700970000c0109400815028097000a013404190020540970000c00c02054b60600970000c2dc03008150282170000c010030080f0740970000c00c02054180246070000c0111b008500280970000c010030091a0280970300400c960080a0480580000400c02054900c00970000400c2600815024767000041a0030080a0b0097000370300400d190080a7
  | 7, 1, 6 => 0x400c02054e90c0097001210dc0c010030081570000c0105a008150740970000c1340400c1a0540970000c01003008154800970000c044030080a0b0097000370300418c020540a7000041a0020540a0340970011f0100300815028097000cd138020540a0c0097000370300400c023e01570000c00c02055160600970000c01003008152e009700037010030085f0543070000c010020540a4780970000c0100300815474097
  | 7, 1, 7 => 0x1250300400c02054097000370300400c02054f970000c010030089507009700004388021400a0c00970000400c02100150241270000c13c0400c020b00970000c010020540a4900970000400c020540a48c0970000c0100300922054097000041bc020540a0c00970001b010030085f0540970000c2dc030081507066700037030f201003008157000ce01003008150f01270000300815070180c00970000400c023ac150c0097
  | 7, 1, 8 => 0x12c00c020540a4ac0970000c13c04008150340970012a0dc0c010030081570000c010020742c0340970000c1340400c020541470000c01003009290540970000c010d20542d0340970000c01003008150741770000c01003008154a0097000370300400c020b105700037010030540a1103070000c49c03008150280970000c044020540a03409700004498020540a0c00970000c00c020540a0601470000400c2600815028097
  | 7, 1, 9 => 0x371340400c02054307000370300400c022540a70000c01132008150280970000c0100300931054097000cc0dc0400c020543070000c01003009300280970000c010030080f2900970000c01003008150292f70003700c020540a0603070000c010030082c4b80970000c01003008150252d70000c01003008780b00970000400c023b4150c00970000c010023700a0340970000400c2622015028097000a306c0400c02054097
  | 7, 1, 10 => 0xc01003008692d8097000ce01003008150b41270000400c02055080c00970000400c26008150288270000c00c021540a4d80970000c01003008450740970000c010020552e0340970000c0113500c020540970000c01063008150b4097000370300400c020550d70000c010fe07c020540970000c010021e0150340970000c4d00400c020540970000400c26008154cc0970000400c02055040c0097000041a00300815070097
  | 7, 1, 11 => 0xc1580400c1a0540970000c01003008154ec0970000400c150b4440c00970000c01032054500b40970013a0300400c020540a70000c01003009390b0097000200300400c021440970000c04403008150700970000c010031180a0b00970003703022010030081570000c0105a008150242e70000c010032a02c1100970001b1340400c020540970000c01138008150280970000c3080400c151100970000c010020540a4dc097
  | 7, 1, 12 => 0x370300400c024fc1570000c010032685f0549970000c0113e008150280970000c0113d00815028097000370106800c020540a70000c01002055390340970000c01003008dc0700970000c010460540a0340970000c010a5008152087670000c3c88c00c020540970000c01003008400540970000c010152a0440340970000c0100203c0a0340970000c01003008152901770000c0105a0080a0b00970000400c020553c0c0097
  | 7, 1, 13 => 0xc2dc03008150b46670000c01003055441100970000c0103e008150247670000c010030080a0b01770010300d020540a0c009700003008150b4180c00970000c010030081550c0970000400c0217c3b0540970000c010030c82d0b00970000c29416008150288270000c24403008150247670000c0100350802054097000a0010020540a5040970000400c0217c150380970000c010030b0440247670000c010020540a500097
  | 7, 1, 14 => 0xc010aa0c85f0540970003703148010030081570000c010320542d0340970000c01003204150281270000c010151100d0247670000c01003008950b4097000370301100c020540a70000c01003009470540970000c01067008152d80970000c01003009460b00970000c01003008155140970000c0100308c0a1100970000c00c16008150247670000c0a003008150281270000c01003008510b00970000400c02055050c0097
  | 7, 1, 15 => 0xc28c0400c020b00970000c010030094b0540970000c5280400c020540970000c01002055460340970000c0105a008155240970000c01002144150340970000c010a500815028827000370304f010030081570000c0100217c150340970000400c02054b60c0097000370300400c020742c70000c2740400c151100970000400c150380a1100970000c00c020b0180247670000400c02054300246070000c010020540a034177
  | 7, 2, 0 => 0xc010960f8c90280970000c00815034180247670000c0103e008150280970000c00c5f054440600970000c00c02054a40600970000c01151008500280970000400d50008150281270014f01003008150281270000c010030081505d4e70000c00c0208c0a0600970000c010030282c1100970000c010030094d054097000370300400c023700a70000400c02055160c00970000c0a003008150247670000c010030080a530057
  | 7, 2, 1 => 0xc01015028440340970000c274030081506009700003008150380a0600970000c28c04008150340970000c01003009540540970000c00c9a0540a0609970000c01003009530b00970000c00c02188150600970000c1340400c0208c0970000c01003054440243970000c5480400c020540970000c010030080f0700970000c010a5220150288270000c01003008150740770003703004008150740d70000400c2600815420097
  | 7, 2, 2 => 0xc00c16220150280970004d01003008150380970000c010030081545c3970000c0105a008150700970000c01003008150284370000c00c020282c0600970000c1340400c9a054997000370300400c020552e7000041a003008150b40970000c0100300869074097000a001064008152b0097000370300400c021e01570000400c020540a0c01470000c01003008150286570001b1580400c020540970000c0105a09415028097
  | 7, 2, 3 => 0xc0100300815564097000b71a003008150286670000c008150280d0600970000c04403008150b40970000c01003055581100970015701003008400540970000c15803008550740970000c2a8320540a0600970000c01003008150295670000c00c02054180243970000c1340400c020b0097000045540300815028097000cc0300400c020b00970000c010021140a0340970000c0103d008150740970000c0100205553034097
  | 7, 2, 4 => 0xc1340400815034097000370300400c152a04470000c57c0400c020540970000c010020702c034097000370300400c0203c0a70000c1580400c021440970000c57c2800c020540970000c134042a8320540970000400c020540a0c15e70000c0100300815574097000cc03004008150340970000c00c02054ec0600970000c01003008150701770000c01003008155700970000c010030081556c0970000c01003008150255a7
  | 7, 2, 5 => 0x400c020540e14c0970000c13403054440600970000c01003008d50740570003703004168020540a70000c01067008150740970000c01003009630b00970000c01002055620340970000c5840400c020540970000c01003008152b01470000c01003008dc0b40970000c0103d040150280970000c3344e00815024767000370300400c020553970000c010030540a580097000370300400c460540a70000c0100300815318097
  | 7, 2, 6 => 0xc010032380a0b00970000c0100300815198397000a223003008150740970000400c6400815028147000370300400c151107670000c01003008150244370000400c02055680c00970000c010e4008150280970000400c020540a59c1270000c010e2008500247670000c01003008540540970000c5984e008150280970000c0a003258020280970000c010020540d5940970000c0106f008150247670000c0100300964028097
  | 7, 2, 7 => 0xc2dc0400c020546070000c010030080a0b007700037030040080a0b00d70000c01003008155c00970000c010030540a5bc097000370300400c02144157000370300400c0217c1570000c01003008150256e70000c01003008150847670000c01003008450700970000c5b40400c020540970000c00c020540a5b0097000045ac03008150281270000c010035a802054097000370300400c320542d70000c01003008155a4097
  | 7, 2, 8 => 0xc010020540a034077000ce0105a008150281270000c01003008780040970003703003008150607670000c0106f008150280970000400c020380a0240570000c00d020540a5d00970002001003008010247670000c0108e0540a0340970000c00c0205418025737000c201003008150c00970000c0117200c020540970000c010031e4150740970000c010c35c4020280970000c0103d00815290097000370300400c02055467
  | 7, 2, 9 => 0xc010630085f0540970000c01003008150297970000c010030080e0280570000c010021a40a0340970000c5e00400c020540970000c010030080a5dc0970000c010a5008154208270000400c02054970c00970000c00c02054185d8097000f30100300815028097000370300400c150284470000c0103d0080a0b009700037030a3010030081570000c01126008150280970000c010030080f0b40970000c01003008155d4097
  | 7, 2, 10 => 0xc00c020543c0600970000400c0208c0a0c00970000c00c16008154200970000c010030080a5fc0970000c0117e008150280970000c010035f415028097000ce010030085f0541270000c00c020540a5f0097000370300400c021140a70000400c020b030024767000370300400c020555370000c0105a008150b40970000c01063008155180970000c01003008155ec0970000c010030082c0257a70000c0103e00815410097
  | 7, 2, 11 => 0xc01003008150b4177000cc0dc0c010030081570000400815034300247670000c1582200c020540970000c010033e0151100970100360c020540a0241280000c010030080a6080970000400c5f054440c00970000400c02054a40c00970000c010020540d0257a70000c01181008150280970000c01003055801100970000c01084008150280970000400c023540e0280570003703003008150281870000c158021540a034097
  | 7, 2, 12 => 0xc0100300815620097000ce010030540a1101270000c00c020541861c0970000c3c80400c15110097001860300400c020540970009d01003008150c00970000c010020b42c0340970000400c9a0540a0c09970000c0100300815614097000370304d010030081570000400c02188150c00970000400d84008150281270000c08803008150246670000c010630540a110097000370300400c020702c70000c010670080a0b0097
  | 7, 2, 13 => 0xc01171008150280970000c0118b0540a1100970000c00c023e0150600970000c010030b105110097000030085f054180c00970000c010023540a0340570000c01003008150700770003703004008150700d7000a2230030080a0b00970000c010020540a6280970000c01003054443e40970000400c020282c0c00970009d01003008150040970000c6240400c020b00970000c010a5008150281470000400c2600815074097
  | 7, 2, 14 => 0xa2230020540a034097000ce00c020540a06012700004008150280d0c00970000c3c803008150600970000c01003008690700970002001003008012400970000c01003008150259170000c010026400a63c097000a02446400815028097000042a8320540a0c0097000a001064008150247670000c010020558e0340970000400c02054300243970000c18c020540a0600970018d0318c00c020540a70000c2dc030085f054667
  | 7, 2, 15 => 0xc010790540a0340970000c01003008270b00970000c00c020b105060097000030540a110180c00970000c010020559503409700004098020c815028097000ce1340400c020541270019403004294020540a70000c00c02054183e40970000c01003008450b40970019323003008150280970000c0103d008150700970000c1340418c020540970000400c02054ec0c00970000c0119200c020540970000400c023182c0c0097
  | 7, 3, 0 => 0xc01003008150507670000c0100209c150340970000c6640400c02054097000a001064008150280970004d01003054440c00970000c010032540a1100970000c01003008ac0b00970000c010032ac020b00970000c66003008150280970000c044030080f02809700004008153180d0c00970000c010030081565c097000370300400c8e0540a70000c15803008550700970000c01003658150280970000c2dc030540a110667
  | 7, 3, 1 => 0xc670020540a0600970000c01003008d50700570000c0119b008150280970000c01067008150700970000c01003118dc0280970000c0880400c15110097000373c40c010030081570000c01002054ac0340970000c010ab00815034097000370300400c021a40a7000041a0030085f0540970000c01003008b90b00970000c010030540a6680970000c01003008150246070000c010030087d0540970000c2440300815028147
  | 7, 3, 2 => 0xa223003008150700970000c0100300815025a27000370305600c021540a70000c01002054b90340970000c6840400c020546070000400c100540a6800970000c0440300815028177000370300400c020559f70000c00c020550d0600970000c0103300c020540970004d00c02054180c00970000c00c022540a0600970000c010030099e05409700037030040f4020540a7000a00102600815028097000370300400d9d008157
  | 7, 3, 3 => 0xc1580400c790280970000c010031e415070097001a60300400c020540a70000c01003694020540970000c0100300808054097000370300400c020b42c70000c0100300815029a470000c01003008150281470000c0880300815060097000041a0030540a1100970003701003008150c07670000c0100300815029a370000c1340400c02254097000370300400c020557a70000400c260080a0b00970000c044030085f054097
  | 7, 3, 4 => 0xc13c0400c151100970000c010030742c1100970000400c020040a0240770006800c020540a0600970000c1580400c0209c097001090dc0c010030081570000c01003008150b40770003703004008150b40d70000c010a5008150748270000c044030540a110097000370300419c020540a70000c010031e4151fc0970000c01003008cf0b009700004098020540a0340970000c01003009a80540970000c011a700815028097
  | 7, 3, 5 => 0xc00c16008150740970000400c020540e1b40970000c010d900c020b00970000c010033700a1100970000c0103e008150740970004d0106800c020540970000c01003008690b40970000c010030080a6b00970000c010036ac5c054097000372888c00c020540a70000c01002054cf0340970003701003008150283070000400c020543c0c00970000c0100300815029aa7001a901003008150281270000c2440300815074097
  | 7, 3, 6 => 0x370100300815318307000b10300400c620540970000400c02055b20c00970000c010021400a6c40970000c01002055b00340970000c010030086d0b0097000370300400c790540a70001b01003008150280970000c01015074440340970000c01003008010280770000400c0208c0a0241270000c6bc0400c020540970000400c020540a6b80970000c0103d008150b40970000c010030083a0540970000c01003008156b4097
  | 7, 3, 7 => 0xc0a003008150740970000c00c023700a0600970000400c023e0150c00970000c010030552e1100970000c010020540a6d40970009d01003008150241270000c010030080f0281770000c010030083f0540970000c010031e0151100970000c2dc03008690286670000c0100300815025b470000c010d9008150340970000c13c03008150600970000c00c020742c0600970000c01003008156cc0970000c15803008550b4097
  | 7, 3, 8 => 0xc1340400c02370097000370300400c02054ac70000c00c026e015060097000f201003008150c0097000370300400cab0081570000c008150740d0600970000400c26008150700970000c010030085c0b00970000c01003008400b00970000c010031185f0540970000418c020540a0c0097001b701003008150280970000c010020546d034097000370300400c0209c1570000c01003008230281270000c01003055b6110097
  | 7, 3, 9 => 0xc01003008230247670000c0100226c150340970000400c020b1050c00970000c01003009bb0540970000c01002170150340970000c01002100150340970000c01003009ba0280970000c01003008a80b00970000c0100300815025b970000c00c021e0150600970000c01003008151800570000400c02054f90c00970000c01003008d50b40570000c01067008150b40970000c0105a0085f0540970000c058020c815028097
  | 7, 3, 10 => 0x400c020540e0247670000c01002054a80340970000c01003008150483970000c2dc67008150286670000c010030085f054177000a223003008150b40970000c01003055391100970000c0103d258150280970000c00c020b01825c0970000c6f40400c020540970000c0100300815029bc7000370300400c02054b970000c058020540a0248270000c0100303c0a1100970000c010c30080a0340970000c00c020552e060097
  | 7, 3, 11 => 0xc00c152a0440600970000c138020540a7000970000400c020540a6fdbe7000b700c020540a0c06670000c00c0203c0a0600970000c244030080a0b0097000a003016008150280970000c008150341825c0970003701003098020540a7001250dc0c010030081570000c010031e4150b4097000000300400c02054436000041a003008690280970000c010a50080a0b08270000c0100217c2c0340970000c0105a0540a110097
  | 7, 3, 12 => 0x400c020550d0c00970000c0100317c151100970000400c02055c20c00970000c1340400c0203c0970000c010030540a1101770000c010d7008150280970000c00c160080a0b00970000400c022540a0c00970000c3344e008150740970000c01003008155100970000c00c02055390600970000c0103e0080a0b00970000c00c460540a0600970000c01003054a91100970000c06c0400c020540970000c01003009c1054097
  | 7, 3, 13 => 0xc00c02055c40600970000c13404168020540970000c2740400c020540970000c1480400c020540970000400c020540e0280970000c010e2008500740970000c0106f008150740970000c0443d0081502809700000010030080e028056000370300400c02054cf70000c244020540a0340970000c1340400c460540970000c0100a0b0440340970000c168020540a0600970000c010030081570c0970000c0100314415110097
  | 7, 3, 14 => 0x3703004364030081570000c00c02144150600970000c00c0217c150600970000c7140400c020540970000c28c0400c151100970000c00c020540a060177000041a06700815028097000b10100360c150280970000c01003008b21140970000c00c320542d060097000370300400c150744470000c00c15110180247670000400c020ec150280970002201003008150c00970000c010030085f1140970000c058020540a034097
  | 7, 3, 15 => 0xc134040082c0340970002001003008010740970000c010963240a0340970000c011ca008150280970000c010032200a0b0097000370300400c020546d70000c0a0020540a0340970000c010030080a7240970000c1340400c020541770000c01003008150243970000c7200400c020540970000c010020540a71dc670000c00c02055460600970000c0080a0b00d0600970000c010032040a0b009700037030044d403008157
  | 7, 4, 0 => 0x1100c020540a0c00970000c010880540a034097000a00106400815028147001d00300473c020540a70000c010a5008150708270000c00c15028440600970000c28c03008150600970000c01003009ce0543970000c011cd008150280970000c010810540a0340970000400c26008150b4097000370300300815074187001cc01003008150280970000c010030081572c0970000c010031140a1100970000c01003008c60b0097
  | 7, 4, 1 => 0xc1340400c151100970300400c02144150241280000c13c03138020540970000c24403008150700970000c01003009d30540970000c0104e008150281470000c0100305444024d070000c010030702c110097000370300400cc30080a70000c138020540a025d27000370300400c0226c157000370300400c02170157001d10100300815028097000cc0300400c15110097000370300400c021001570000c01002054c6034097
  | 7, 4, 2 => 0x400c26008950280970000400c0205430025d77001d60300400c020540970000c00c16008150700970000c01003008157540970000400c02750150c00970000c01003008d50543970000c158040f8020280970000c0103e008150700970004f01003008150c00970000c01003008511400970000400c020742c0c0097000b1010030400a0b00970000c00c02055530600970000c01003008900b00970000c0100300815560097
  | 7, 4, 3 => 0xc010032385f05409700004008150740d0c0097000cc0300300815060097000b1010100540a0340970000c76c0400c020540970000c01002054900340970003703003008150609770000c3344e0080a0b00970000c01015070440340970000c011da00c020540970000c0103d0080f028097000370300400c0217c2c7000047640300815028097000370300400c02054a870000400c023700a0c00970000c0100376002054097
  | 7, 4, 4 => 0x400c02055e20c00970000400c02055e10c00970000c011e0008150280970000c0a003008150700970000c01003008152140970000c010030085f05407700037030040085f0540d70000c010030081577c0970000c0106f0080a0b00970000400c020540a20c0970000c1340400dde0540970000c4040400c020540970000c00c020702c0600970000c010320540a7740970000c01003008e90b00970000c011dc00c02054097
  | 7, 4, 5 => 0x400c027a40a7a00970000c008150700d0600970000c010023ac150340970000c01002054e9034097000370309100c020540a70000c19c020540a024667000370300400c0a0b04470000479c03008150280970000c01003008157980970000400c020552e0c00970000400de5008150280970000c15867008150280970000c0100300815790097001572740400c020540970000400c021e0150c00970000c010030082c78c097
  | 7, 4, 6 => 0x400c460540a0c00970000400c152a0440c009700037030030080a0b01870000400c0203c0a0c00970000c01003008157a80970000c010030540a11007700037030040540a1100d70000c01003008510240570000c01079200150280970000c0103d0085f0540970000c01003008dc2b0097000a001064008150740970000c0103d008150281770003703003058020540a70000c1340400c0218409700037030040f8020540a7
  | 7, 4, 7 => 0x20010020040a0340970000c010023b415034097000377b40400c020540a70000c01003009040b00970000c0100300815029ec7000370304d010030082c7000370300400c963240a7000370300400c020540a70000400c02054980c00970000c0106300815024767000370302800c020540a70000c00c8e0540a0600970000c01003008157ac097000cc0dc0c010030082c70000400c02055390c00970000c010031a40a110097
  | 7, 4, 8 => 0xc010030081561c0970000c010670085f054097000cc0dc0c010020540d70000c158031540a1100970000c01003009ef0540970000c28c5600c021540970000c01003009080b00970000c01003008157b80970000c1340400c8e0540970000c0105d0085f0540970000c00c020540a06007700037030020540a034187000370300400c810540a7000ce010030081504876700004168020540a0c00970000c0103d0540a110097
  | 7, 4, 9 => 0xc01003008157c80970000c010020540a7c40970000400c320542d0c00970000c00c021a40a0600970000c0100205504034097000370300400c02054c670000400c15110300247670000c1340400c02054077000370304d010020540d70000c010a5008150b48270000c0100300815029f070000c011dc1bc02054097000370300400c880540a70000c3344e008150700970000c01003008150741470000c01003054440257a7
  | 7, 4, 10 => 0xc1340400c021a40970000c010032585c0540970000c0100300815029f370000400c02055460c0097000040080a0b00d0c00970000c0f4020540a060097000a2230030085f0540970000c0106f008150700970000400c02144150c00970000c01002055080340970000400c0217c150c00970000c01003008156000970000c24403008150b40970000c2dc03008450280970000400c020540a0c01770000c010030b42c110097
  | 7, 4, 11 => 0x300400c1a0540960000c011f500c020540970000c00c02054180257a7000ce01003008150281270000c134040f4020540970000c010033540a110057000370300400c150704470000c010670540a1100970000001003008010280760000400c02394010280970000c00c16008150b4097001210300400c020540970000c01063008150280970000c0103e008150b40970000c01003008157d00970000c010e200850070097
  | 7, 4, 12 => 0xc01003008950247670000400c15028440c0097000a301003008150c00970000c40c034080a0b00970000c00c020b42c0600970000c01003008153e40970000c01003009f80540970000c011f70540a0340970000c2dc03008151987670000c010a5008950288270003701003008150743070000c7d84e00815028097000372c40400c100540a7000030081506030024767000370300400c020549070000c010150b444034097
  | 7, 4, 13 => 0x370300400c02054e970000c01003008153fc0970000c011fc008150280970012a0300400c020540970000c7ec020540a034097000a0010640080a0b00970002001003008010700970000c1584e008500280970000c0a003008150b40970000c011fa0081502882700000010030082302812600037030cd138020540a70000c010030540a7e499703056010020c8500280980000c0118b00815028097000a2230030540a110097
  | 7, 4, 14 => 0xc01002055050340970000c01003008b60b009700037030041bc020540a70000c010030082c0246070000c40d020540a0340970000c008150b40d0600970000400c021140a0c00970000c01003008157f80970000c010030080a7f40970000400c02055530c00970000c00c023540a060057000370300300815070187000370300400c023ac1570000c19c020540a0600970000c00c1600895028097000041686400815028097
  | 7, 4, 15 => 0x400c020040a8240970000c0120800815028097002070300400c028180a70000400e050540a8100970000416826008150280970000c0100280c0a0340970000300815028180c00970000c01003008158080970000c1340400c023540570000c1340419c020540970000c012010c8150280970003703004388021400a70000c01003008158000970001100c020540a0241270000400c15318440c00970000c010037fc15028097
  | 7, 5, 0 => 0xc010030080a0b01470000300815318180c00970000c0100205516034097000041a003008150247670000c00c790540a0600970000c01003008158300970000c010020540a82c0970000c0120a0540a0340970004d01003008150c00970000c2dc03204150286670000c01002054b60340970000400c020702c0c00970000c010020540d0246070000c0100309c151100970000c0119c00815028097000cc01003008150c0097
  | 7, 5, 1 => 0xc00c0209c150600970000006c0400c020540960000c00c020540a84c6670000c0100300815848097002112740400c020540970021001064008150280970000c01003220950280970000c1340400c790540970000400c260085f05409700004008150700d0c009700004190020540a83c0970000c01003008158380970000c1340400c1e054097000370800400c020040a7000370300400c023b41570000c01003008150520d7
  | 7, 5, 2 => 0x41a003008150280970000400c260540a1100970000c0106f008150b409700004230030084005409700037010030080a0b0307000370300400c020550870000c0100385c0217c097000370300400c020561670000c00c02054ac0600970000c01003380150289970000c3344e008150b40970000c010020540a034147000370300400c020550470000c04403008150247670000c0100300a150540970000c0121400815028097
  | 7, 5, 3 => 0xc010030081502a1c7000370300400c150b44470000c1340425002054097000041a0030081586c097000041a003204150280970000c00c02054b90600970000400c8e0540a0c0097000a001064008150700970000c01003008230740970000c0100300a1a054097002190300400c020540a70000c010e2008500b40970000c24403008dc0280970000c012180c8150280970000c01003008dc0247670000c010a511815028097
  | 7, 5, 4 => 0xc0106f008010280970000c01003008150262470000c01003054cf1100970000400c020540e0740970000c012230081502809703056138020c8150280980000400c020543088809700221010020540a8800970000c010030081587c0970000400c020540a0c007700037010020540a0343070000c010020540a8780970000c01067008690280970021d01003008150280970000400c0203c0a024127000200100300840054097
  | 7, 5, 5 => 0x4d01003098020540970003703003008150b41870000c0100300815025d770000c01003009d40540970002001003008010b40970000c010030081501c7370000c0105a0082f0280970000c010a50c8150b4097002290300400c020540a70000400e28008150280970000400c021a40a0c00970000c010020540a89c0970000c1580300a2602809700003098020540a0600970000c01003348150b40970000c0100300815894097
  | 7, 5, 6 => 0xc01003008151600970000400c02054300257a70000c3080400c020b00970000c0122d008150280970000400c020540a8b00970005600c021540a0c00970003728004190020540a70000c010d900c151100970000c0122b008150280970000c01003008150701470000c01003008158a80970000400c0205423028127000750300400c020540a7000370300400c02055057000040f4020540a0c0097000370310300d020540a7
  | 7, 5, 7 => 0xc010030080a8c4097000b10440304015028097000370300400c02055167000048c0020540a8bc0970000c01003008154b80970000c01080008150280970000c00c15074440600970000c24403118150280970000c01003008157880970000400c020b42c0c00970000c0100300815784097000370300400c02054b670000400c020562e028097000370300400c020546070000c010030080f0247670000c0100330c0217c097
  | 7, 5, 8 => 0xc01003008158d40970000c012340082a0540970010701003008150c00970000c01003100151100970000400c023540a0c00570000c2240400c020540970003701003008150703070000419c020540a0c00970000c40c63408150280970000c40c0400c620540970000c01003008270240570000c0105a008150247670000c01003008158cc0970000c010030082c25c097000370300400c020563270000c3080400815034097
  | 7, 5, 9 => 0xc244030085f0540970000c0100317c2c1100970000c01003008a40b00970000c010030081505c7670000c010030081502a3c70000c010a50085f0548270000c01003008954200970000c010020540d25c0970000c01003008158ec0970023a8e40400c020540a70008c00c020540a8e00970000c00c020546d0600970000c01003008158dc0970000c010038d8150280970000c0100326c1511009700004008150b40d0c0097
  | 7, 5, 10 => 0xc01003008150263d70000c010020b00d024767
  | 8, 0, 0 => 0x300400c320542d025c000300400c6400815028098000000300400c15110091d9c000300400c0217c2a054098000a00100300815028300260000300400c020540a0263e80000c010d900c020540a0260000300400c020540a4d80980000c2dc0400c02054091da0000800c01003008150740980000c01003009e90540a0260000000c0105a008150280970000c0100300815029bf02600001003008151400a0c00980000c0108c00c020541d026000030040081502844034098
  | 8, 0, 1 => 0xdc0c0100300815075c000000c00c02054180247670000c01003008150742c0260000300400c0226c150280980000c010aa00c02054091da00001003008150280d0c00980000c0100346c020540a0260000300400c02100150280980000c010030081502a200260000300400c260081502809800000030040080a0b00d025c000dc0c01003008150b40980000c0100326802054091da0000000c0100300851054097000000300400c0217c15025c000000c0100300815028177
  | 8, 0, 2 => 0xc010fe00c0217c150260000304d010038fc02054098000a00300400c02054ac0260000300400c0217c150249980000c0124100c020540a0260000000c010030540a1100970000c2dc0400c810540a0260000000c28c0400c020540970000400c020540a0c009016000030030081502818900098000ce0300400c020541c0260000300400c4e0081502476800157010030081502830026000030038fc020540a0600980000c2dc0400c020540a0260000300400c0205455070098
  | 8, 0, 3 => 0x30030081502818025c000324301003008150280980000c010aa00c020540a026000030040085f0540a0340980000c01003908020540a02600081c0c0100300815028098000a001003190020540a0260000300400c020540a84c0980000c010030085f054090e6000010e200c020540a0c0098001150300400c020540a0260000000c0100300845028097002110304d01003008150260000300400c9a008150280980000c010030085f0282c0260000300400c0205518028098
  | 8, 0, 4 => 0x370300400c020540a1120000300400c020540a026458000200300400c020282c0260000300400c020540a680098000000304d0100300815025c0001003008100540a0c0098000000300400c020702c025c000dcce0300400c020540a80000c010030081502a440260003380c01003008150f0098000370300400c020545502a000000cc0300400c020540970000c010fe00c150284402600003004230030080a0b00980000c010a500c020541d0260000300400c0205409048768
  | 8, 0, 5 => 0xc01003008150280992200040c0400c020540a0c00980000c010a5008320540a0260000304d01003008150249980000c01003008150280904a0000300400c020540a91c0980000c1349d01003008150260000300400cd2008150280980002003004008150280d0260000300400c02354151b40980000c3f80300815028180260000304d01003008620540980000003004008150700d025c000300300815028180249980000c01003008150280991a00003004230020540a034098
  | 8, 0, 6 => 0xc01003008e50540a026000030042a803008153a40980000c01003008153180a0260000304d010020540a0340980000c0100373c020540a0260000300400c020540a928098000000300400c8e0540a025c002880c010030085f0540980000c010a5008150280920a0000300400c020540a774098000000dc0c010030080a0b1c000300400c020541d0246680000c1340400c020282c0260000304d010fe00c020540980000c1580400c020541d026000030049240300815028098
  | 8, 0, 7 => 0xc1340400c02054700260002880c010030540a110098000000300400c021a40a025c000300400c020540a71c0980000c0108c00c020541c026000030cd0100300815024768000a003004294020540a0260000300400c0245c0a0b0098000ce0300400c020542d0260009300c01003008150280980000c01003008151542d0260000300400c020540a92c098000000300400c020540a01dc003d40c0100300815028098000000dc0c010020540a035c0003004008150282c034098
  | 8, 0, 8 => 0xc010a5008150280d0260000300400c02114150280980000c010032580217c150260000000c01003008150257a7000000305600c021540a025c000dc0c010030085f0540a80000c01003008d5054091da0000316601003008150280980000c01002055170280d0260000300400c020564d0280980003703239010030081502a0000800c010030081507009800000030040f4020540a025c00030043f803238150280980000c010a500c020282c0260000300400c020540a048828
  | 8, 0, 9 => 0xa20304d01003008150260000dc0c0108c00c020540a80000c0115100c020540a026000030c101003008150280980018d0dc0c010030081502a0000300400c020540a8240980000c6840400c020540a026000030cd0100300815028098000000300400c020b42c025c000300400c02738150280980024f0300400c020540a0260002880c00c020540a0600980000c0100300815024821da0000324e01003008150280980000400e3f00815028300260000000400c0205430024767
  | 8, 0, 10 => 0x10030081502830025c002800c2440300815028098000a00300400c02054091da0000300400c0235415028098000b10300400c020541d0260000dc200300400c020540a80000c010030080a0b00919a0000000c010020542d0340970000c0100325815028440260008e80c0100300815028098000000300400c023540a015c00000370300400c020541c7000000300419c020540a025c0003056010030080a0b00980000c01003008150702c0260000300400c0205450024768
  | 8, 0, 11 => 0x300400c790540a025c0003003258020540a060098000cc0dc0c010030081502a000030b701003008152d80980003703004630030081502a0000dc0c010030085f0540980000c010020540a0340919a0000304d0100307c020540980000c0100300815074180260000300400c020540a0480580000c01003008150280920a0000300400c023b4150280980000c15804008150280d0260000300400d5000815028098000002888c00c020540a025c0053c0c0100300815028098
  | 8, 0, 12 => 0x43f80300815028300260000300400c02054090147680000c0100300815029f90260002800c01003008150280980000c01003008150041d0260000100300815028300249980000c1340400c96008150260000dc0c01003008150282c8000370300400c023d01502a0000300400e50008150280980000c010a500c020541c0260000300400c020540d024768000370304d010030081502a0000300400c020541d0c0098000b10300400c100540a0260000000400c02054c60c0097
  | 8, 0, 13 => 0xc0100300815028cb0260000dc0c010030081545c0a80300400c96008150280904a4000325201003008150280980000c010e200c02054091da000030048d003008150280980000c0100300815028090860000300423003008150b40980000c43c4d01003008150260000000c010032ac020540970000c010030081502a510260000100300815028304ac0980000c0120100c020540a0260000dc0c010030540a110098000000300400c0209c15025c000300400c020540a5d0098
  | 8, 0, 14 => 0xc0100300815029670260000dc0c1340400c02054098002550300400c020540a0260000300400c020282c9500980000c1340400c02054f9026000330370300400c020540980000c0125300c020540a0260000300400c020541c0246680003703004294030081502a0000300400c020540a025c68000370300300815028180260000305601003008150700980000c01003008150280d0260002c40c01003008152900980000c010aa00c320540a0260000800c01003008150b4098
  | 8, 0, 15 => 0xc0121800c020540a0260000300400e57008150280980000c40c0400c02054091da0002c40c010020540a0340980000c01003380020540a0260000300400c020282c0600980000c010030081502809182000000370300400c020542d70000c01003008150b42c0260000300438803008150280980000c0116b00c020540a0260000300400c6400815074098002560300400c020540a0260000000400c2600815028097000200300400c020040a0260002c40c010030080a0b0098
  | 8, 1, 0 => 0xc01064008320540a026000030049640300815028098000000300400c1507444025c002880400c020540a0c00980000c010020540a034180260007400c0100300815028098000370300400c020540a19a0000300400c960080a0240580000c2dc0400c020541d0260000300400c020282c0c00980000c010030081502a380260000dc0c1580400c020540a80000c010030540a112580260000000c010030081533c0970000c0a00400c020540a0260000300400c0205516028098
  | 8, 1, 1 => 0x25c0300400c020540a0260000300400c4e008150740980000c010030085f0544402600003004008153240a03409800000030030081507418025c00030042a803008150740980025b0300400c020540a026000031030100300815028098000ce0300400c0217c1502600003004008150040a0340980000c00c020540a0625a0260000300429403008150b40980000c010036ac020540a0260000300400c9a0081507409800000030043640300815025c0003004008150280d0c0098
  | 8, 1, 2 => 0xc0100300815070180260000300400c640080a0b00980000c1580400c020542d0260000000c0100330c02028097000ce0300400c150284402600003004009900540a034098000000300400c0226c15025c0001003258020540a0c00980000c0100305455028440260000300400c0217c154b80980000c010a500c022540a0260000000c010030085c054097000a003004190020540a0260000000c0100300840054097000b10300400c020541c0260000300400d8400815028098
  | 8, 1, 3 => 0x30040085f0540d025c00030b7010030080a0b00980000c1580400c020040a0260000300400c02054010700980000c01064008150280d0260003380c00c020540a0600980000c0100300815070300260000000c00c020541825c0970000c0104e008320540a0260000300400c020541d0241280000c0100300815028090520000000c010030085f0b0097000000300400c02054a8025c000300400c020542d024668000a20300400c02054b90260000300400dfa00815028098
  | 8, 1, 4 => 0x370100300815028300260000300413802054500280980000c1340400c02054440260000300400c020540a5300980000c010030081502a4002600003004008150280d8800980000c3080400c020540a0260000300400c020540a048998000000309100c020540a025c000000c010030282c110097000372c40c010030081502a0003380c1340400c020540980000c00c020540a110180260000300400c63008150280980000c0104e008150280920a0000000c010a500815028827
  | 8, 1, 5 => 0xc010030082a0540a0260000dc0c01003008150283080025e0300400c020540a0260000a40c010030081502809800000030040540a1100d025c002800c0104e008150280980000c0100385c020540a026000030049740300815028098002110300400c020540a0260000000c00c16008150280970000c01003268020282c0260000dc0c01003008150281880000c2dc04008150280d0260006500c01003008150280980000c01003008150291c0260000000c0103e00815028097
  | 8, 1, 6 => 0x30020540a03418025c000000c01003204150280970000c01003190020541c026000030042a8020540a0340980000c27c0400c020540a0260000dc0c01003008153240a80000c9800400c020540a0260000000c1340400c020b0097000000300400c963240a025c000000c0a00300815028097000370300400c020540102a00003004268020540a0340980000c01003138020282c0260000000c00c020282c0600970000c010aa00c020282c0260000300400c0297c15028098
  | 8, 1, 7 => 0xc2740400c020540a0260002c40c01003008150b4098000200300400c0217c150260000000c0100300815318097000000304d010020540d025c00030cd0100300815074098000000300400c880540a025c000300400c02054090482e80000c0100300815029c00260002800c01003008150281480000c0100317c1502844026000010030081502830025be80000c28c0400c0217c1502600003004138020540a0340980000c0108c00c0217c150260000300400c0205661028098
  | 8, 1, 8 => 0xc0100300815028090e600003004008150280d0241280000c010d2008150280d0260000300400c020540a6c4098000000300400c1507044025c000300400cc3008150280980000c00c0217c15028180260000300400c02354150740980000c0126500c020540a0260000300400c020542d0600980000c0108c00c1502844026000030b701003008150700980000c9900400c020540a02600003003008150281898c0980000c010030080a0b00904a0000300400c1502844026628
  | 8, 1, 9 => 0xc01003009020282c0260000300400c02054500740980000c010030080a0b24b0260000000c3344e008150280970000c01003008150042d026000000370300400c0217c1570000c010d300c020540a0260000300400c9a008150700980000c01003008150740920a0000300400c020542d0c0098000370300400c640081502a0000304d010030085f05409800000010030081507430025c000800c010030540a110098001a90300400c020540a026000000b10100304015028097
  | 8, 1, 10 => 0x3004388021400a025c000304d010030540a1100980000c0100326815028092660002880c0100300815024768000a00300400c020541d026000030a31340400c0205409800037030b7010030081502a0000300400c1502844998098000200300300815028180260002c40c010032581502809800000030041bc020540a025c000300400c02056260280980000c01003138020541c0260000000c00c020541c060097000000300400c023ac15025c00030042a80300815070098
  | 8, 1, 11 => 0xc010a500c0217c150260000dc0c01003268020540a80000c40c0400c320540a0260003380400c020540a0c00980000c010020540a71c0d0260009a80c01003008150280980000400c0205455028300260000300400c020540a025d280000c01002408150280d0260000800c1340400c02054098000000dc0c010030540a111c00030049a403008150280980000c010030540a0b0440260000300400c0217c1545c0980000c0100300815028099a20000300400e6700815028098
  | 8, 1, 12 => 0xc010033a0020540a0260000dc0c010aa00c020540a80000c00c020540a0b0180260000300400c1545c0a110098002070dc0c010030081502a0000002001003008010280970000c01003008150740d0260000000c01003008ed0540970000c3340400c020282c0260000300400c020541c0241280000c1340300815028180260009ac0c01003008150280980000400c020540a110300260000300400832054500280980000c01003008150380a0260000dc0c01003008158180a8
  | 8, 1, 13 => 0xc33404008150280d0260000300400c029b8150280980000c0100325802054091da000000370304d010030081570000c010a500c15028440260000304d01003008150b009800000330370300400c02055c0001003008d50540e028098000b10301100c020540a0260000300400c020541d0240580000c01003190020542d026000030049b40300815028098000a20300400c020540a0260000dc0c01003138020540a80000c010030081502a6c026000000370300300815028187
  | 8, 1, 14 => 0xc010020c8150280d0260000300400c1f008150280980000c010030085f0540919a0000300400c020282c0248280000c2dc0400c020542d0260000300300815028189c00980000c00c02055170281802600003056010030085f05409800000010030080a0b030025c00030db01003008150280980000c010e200c020541d026000030042583e00815028098000048c00300815028300260000300400c023540a0b00980000c01003008320282c0260000300400e6f00815028098
  | 8, 1, 15 => 0xc9c80400c020540a0260002800c010030080a0b00980000c1580400c1502844026000030a31580400c020540980000c01003258020540a0260000304d010a500c020540980000c01003268020542d02600003004008150280d0248280000c0127100c020540a02600000004008150280d0c00970000c2940300815028180260000000c010030542d110097000370300400c020540a04a0000304d010030081545c0980000c01002354150280d0260000800c0100300815028078
  | 8, 2, 0 => 0xc3340400c020541c026000031030100300815074098000a003004008150280d0260003d4370300400c020540a80000c01003138020542d0260000310f0100300815028098000000310300d020540a025c000000c00c020542d0600970000c010aa00c020542d0260000dc0c0100373c020540a8000370300400c02054091da0009d00c01003008150280980000c01002054500280d0260009cc0c01003008150280980000c010030540a1100919a000030041680300815028098
  | 8, 2, 1 => 0xc0100300815028f90260000305601003008d50280980000c01003008d50541c0260000000c01003008154580970000c1584d010030081502600055c0c010030080a0b00980000c0100360c020540a0260000000c01003008150246070000c010030080a0b00d0260000327501003008150280980000c1580300815028180260002c40c010030080f028098000370300400c024081502a0000300400c023e0150280980000028004190020540a025c00010030085f0540a0c0098
  | 8, 2, 2 => 0xc0100300a770540a02600003004388030080a0b00980000c010020540a034090160000327601003008150280980002001003008150283002600003004008150280d025c680000c01003008150700920a00055c0c010020540a0340980000c7d80400c020540a0260000000400c020541c0c0097000b70106800c020540a0260000300400c020542d024128002100300400c020540a0260000dc0c01003008150280980000c010030081502a0f0260000108c00c020540a0c0098
  | 8, 2, 3 => 0x370300400c020c81502a0000300400c0217c150600980023a0dc0c010030081502a0009e40c0100300815028098000a00300400c020541c0260000300400c020400a0b00980000c010e2008150280d0260008840c01003008150280980000c01003008159e00a0260000305601003008500280980000c01003008151401c0260002c40c010030085f054098000b10300400c020540a05e0000dc0c3340400c020540a80305601003008150280904a4000000c0100300815028147
  | 8, 2, 4 => 0xc010030540a1101802600003103010030080a0b00980000c00c020540a060099f60000dc0c01003008150288280000c01002040150280d0260009f00c01003008150280980000c010030085f054300260000300400e7b00815028098000b10300400c15028440260000003701003008150283070000c0127a00c020540a02600001003008150282c0c00980000c0100300815028096fa0003380400c020540a0241280004d0100300815028300260000dc0c01003008d50540a8
  | 8, 2, 5 => 0xc158b700c020540a026000030cd01003008150b40980000c40c04008150280d02600003004a0003008150280980000c010030540a110300260000dca00300400c020540a80000c0100325802055040260002c40c00c020540a0600980000c010030081507009016000010030081545c0a0c00980000c0100300815028099fe0000300400c029f8150280980000c01003008150700d0260000dc0c01003008151400a80000400c020540a0c2040260003380c0100300815028128
  | 8, 2, 6 => 0x400e0500815028300260000dd570300400c020540a8000370300400c020540a0360000300300815028180c00980000c01003008d50542d0260000300400c02056830280980000c010030081502a820260000000c3080400c020540970000c010e200c020541c026000032810100300815028098000ce0300400c02054091da000030b700c020540a0246680000c0100300815154091da0002c40c1340400c02054098000042940300815028300260000300400c150040a110098
  | 8, 2, 7 => 0x400c020540a0c00919a0000300400c3d008150280980000ca100400c020540a0260000300400c02054500b4098000560100300815028300260003380c01003008150280980000c1340400c020540102600003003008153240a0600980000c15803138020540a0260000300400c020542d0248280305601003008320540a0264000dc0c01003008150280580000c1340400c02054300260000300400c640085f0540980000c00c0205401028180260000000400c020542d0c0097
  | 8, 2, 8 => 0x300400815034091d9c000300400c020540a4b8098000000300400c5f05444025c000000c01003008230280970000c01003a14020540a0260000310301003008150700980000c0100319015028440260002800c01003008150b40980000c2dc0400c0217c150260000300400c0217c5c0540980000c010030085f100150260000dc0c010e200c020540a80000c1340400c02054c90260000300400e3f0080a0b0098000000300400c020b0091d9c000300400c020540a430098
  | 8, 2, 9 => 0x429403098020540a0260000328601003008150280980000c2dc0400c15028440260004540c010030085f0540980000c0123000c020540a0260000108c00c020540a024128001d00dc0c010030081502a0000000c2740400c020540970000c010032680217c150260000000400c020540e0280970000c0106800c020540a0260000000c0100326815028997000370300400c020401502a0000000c01003008620540970000c01003258320540a026000030048fc020540a034098
  | 8, 2, 10 => 0xc0100326815028440260000dc0c40c0400c020540a800000030042a8320540a025c0003004a1c0300815028098000000300400c02054090e5c000300400c020542d0240580000c1340400c64008150260000300400c4e0085f05409800000030030085f05418025c00030042a8030085f0540980000c01003008150b40d0260004b00400c020540a0c0098000000300400c020282c025c002c40c0103d008150280980000c00c6400815028180260000300400c6700815028098
  | 8, 2, 11 => 0xc0108c00c02054091da0000304d2dc0400c020540980000c0100313815028440260000300400c02a241502809800000030030540a11018025c00030042a8030540a1100980000c010fe00c020282c0260000300400c9a0081554c0980000c010e200c020542d0260000300400c020282c024998000a20300400c020541d0260000309f010020540a0340980000c2dc0300815028180260000328801003008150280980000003004008150280d025c0003004168020540a024128
  | 8, 2, 12 => 0x400c020540a060300260000300400c020540a0266280000c2a80300815028180260000304d01003268020540980000c40c0418c020540a0260002c40400c020540a0c00980000c010fe008150280d026000030a70100300815028098000200300400c02054091da00003004008150280d0249980000c00c9a00815028180260000000c1340400c151100970000c010030085f0540904a0000323901003008150280980000c010020540a0349e0260000300400c020540a98c098
  | 8, 2, 13 => 0x370300400e3f0081502a0002800c01003008dc028098000000dc0c01003008151d9c000800c01003008150280980000c010030090217c150260000300400c020542c0247680000c010030080a0b0099a2000a280c01003008150280980000c40c0400c020542d0260000100300815028308bc0980000c28c0400c020540a0260000300400c9600815074098000000304d00c0205418025c000304d010aa00c020540980000c010030540a1100904a0006340c0100300815028098
  | 8, 2, 14 => 0xc3340400c0217c15026000000370300400c020540a70000c01003009ce17c150260002880c010030080a0b00980000c0100300815a380a0260003300c01003008150280980000c0128d00c020540a026000030b701003008690280980000c1340400c020540904a0000300400c02a30150280980000c01003008150280905e00001003008153240a0c00980000c00c020540a0600904a0000300400c15028449280980000ca2c0400c020540a02600001003008150040a0c0098
  | 8, 2, 15 => 0xc0100300815a3c0a026000030cd010030540a110098000370300400c020540a26600001003190020540a0c0098000a00300400c460540a0260000300400c0217cd50540980000c010030083217c150260000319301003008150280980000c29403058020540a0260002880c010020540a034098000200300400c020549002600001003009e90540a0c00980000c0100300815029410260000100300815029bf0c00980000c010a500c02054091da0000dc0c0100300815074098
  | 8, 3, 0 => 0x2910300400c020540a0260000300400c0205409198768000003380400c020540a049c000000c3c80400c020540970000c1580400c02054091da0000300400c960080a0b00980000400c020540a0c1e8026000030042940300815028098000000300418c020540a025c000300400c0217c150248280000c010030081502809a420000300400c79008150280980000c2dc0419c020540a0260000dc0c010fe00c020540a8000000300400c023e015025c000000400c0217c150c0097
  | 8, 3, 1 => 0xc6844d010030081502600003004008150280d63c0980000c3344d0100300815026000a480c01003008150280980000c01003814020540a0260000300400c1502844024828000a00300400c0217c1502600003004258020540a034098000000300400c020b105025c000000400c15028440c00970000c010a500c880540a026000030cd00c020540a0600980000c010020540a034d10260000000c01003008153e40970000c0100335415028440260002dc0400c020540a0c0098
  | 8, 3, 2 => 0x400c4e00815028300260000304d0100300832054098000a00300400c150284402600003004a5403008150280980000000c020540a06030025c00010aa00c020540a0c00980000c010030081502a940260000305601003008150280980000c0123400c0217c150260000300400c02a4c150280980000c00c02354150281802600003003008320540a0600980000c0100305450028440260002880c01003008150700980000c3044d010030081502600001003268020540a0c0098
  | 8, 3, 3 => 0xc010030f8020540a02600003003008151400a0600980000c1340400c020540920a0000000c01003008154340970000c01003a5c020540a0260000004d01003008150c0097000000300400c022540a025c0055c0c010030085f054098000b101003008150280904a0000300429403008150288280000c010030085f0540d0260000dc0c010030080a0b00980000c00c020540a0600920a0000300400c020540a0269680000c1340400c02354150260000000c2dc0300815028667
  | 8, 3, 4 => 0x400c020540a0c00904a000030560100325802028098001570300400c15028440260000300400c96008150700980000ca640400c020540a02600003004388030085f0540980000c010030540a1100d0260000000c0880400c020540970000c010030081502809a620000300400c0217cb0054098000372880c010030081502a0002800c00c020540a0600980000c1340400c02054500260000300400c150284432c0980000c01003008150280901e0000dc0c010020540a034098
  | 8, 3, 5 => 0x15703003008150281802600003004388030540a1100980000c00c020540a03418026000000041a003008150280970000c010030081017c150260002c40c01003008150247680022103004008150280d02600003004a6c03008150280980000c01002056780280d02600001003008150040a024128000ce0300400c020541d0260000300400e9a008150280980000c010030540a110090160002800c1340400c020540980000c01003008151541d0260000312c0100300815028098
  | 8, 3, 6 => 0xc40c0400c0217c150260000300400c02054300247680000c1340400c0205409016000a740c01003008150280980000400c0240815028300260000dc0c01003258020540a80000c010036ac0217c1502600003004a700300815028098000000301100c020540a025c0055c0c1340400c020540980000c0100300815028099f60000304d01003008150340980000c158041bc020540a0260000300300815028180240580000c0100300815060091da00001003008153180a0c0098
  | 8, 3, 7 => 0xe60300400c020540a02600001003190020540a0241280000c134043880300815026000a7c0c0100300815028098000a20300400c020542d0260000000c01003008dc0280970000c0100300815004091da0002c40c01003008150280980000c010a500c020550802600003004a7803008150280980000c388030081502818026000031030100300815518098000000304f0100300815025c000300400c023540a024058000000300400c020742c025c000dc0c0100300815070098
  | 8, 3, 8 => 0xc010031bc020540a0260000000c01003008154b8097000a20308c00c020540a0260000300400c020540a0c00980000c1340400c02040150260000000c0100300878054097000cd0100300815028300260000300400c020540a8bc0980000c33403138020540a02600003103010030540a1100980000ca800400c020540a02600003003008100540a0600980000c010030080a0b2820260000304d0100300815024608000ce0300400c0208c0a0260000000c010020541d034097
  | 8, 3, 9 => 0xc40c4d01003008150260000300400c02054cf0280980000c010030080a0b2a302600003004008151540a0340980000c0100319002054091da000030b70100300815028128002a20300400c020540a0260000300400c96008150b40980000c010030080a0b0440260000300400c02054c60c00980000400c0235415028300260000310300c020540a0600980000ca840400c020540a02600001003008320540a0c0098000ce0300400c020282c026000030043880300850028098
  | 8, 3, 10 => 0x300400c0205539025c000300400c0264015028098000000300400c460540a025c000300400e3f0085f0540980000400c020540a0c00920a0000000c01003054a8110097000000300400c0203c0a025c003380c010020540a034098
  | 9, 0, 0 => 0x300400c020540a0248280000400c020540a0c00970300400c02354150280980300400c020c815028098030cd01003008150280980300400c02408150280980300400c020540a0241280000c1340400c020540970300400c4e008150280980000c00c020540a060097030042a803008150280980300400c9a008150280980000c010030540a110097030b701003008150280980000c010030085f0540970300400c6400815028098
  | 9, 0, 1 => 0xdc0c01003008150280980300400c96008150280982880c0100300815028098030043f803008150280980300400c020540a0249980000c01003008150280970300400e3f008150280980000c01003008150247670310301003008150280980300400c02040150280980300438803008150280980300400c020540a02405855c0c01003008150280980300400c020540a0340982800c01003008150280980300400c0205450028098
  | 9, 0, 2 => 0xc01003008150b40970300429403008150280980300400c0205517028098000370300400c020540a70300400c020540a0b00980304d01003008150280980800c01003008150280980000c01003008150700970300423003008150280980300400c0217c150280980000c010020540a0340970000c010030080a0b00970300400c020540a1100983380c01003008150280980300400c02054550280980000c0100300815074097
  | 9, 0, 3 => 0x300400c02054c90280980300400c02054010280980300400c020540a0c00980300400c020540a0600982c40c01003008150280980300400c020540a024668030560100300815028098
  | 10, 0, 0 => 0xc0100300815028097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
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
  | 0, 0 => 0xfffff0f0c07fb00000000000001c1c00000000003c3cf1fb00000000f0f0c07fb00000000000000000fffff0000fffff0000ffc0ff00ff000ff80fc000ffe0fc3fe0e000ff0f87c03fc0fe1c03ff000000000000003c3cf1fb00001c1cf0f0c07fb0000000000000
  | 0, 1 => 0xf00007803c3cf1fb033cffff00000000003c3cf1fb000000ff00fff007f03fff001f03c0ffff000000000fffffffff000000fff00f30784003c3f1e4f0fc1c1cccccae666e3332cd96cab2fffffffffffff0000000000000000000000000003f3cfdff0000
  | 0, 2 => 0xffff00ff0f87c00000000000000000fffff0000fc0000000fc000000f0f0c07fb03c3cf1fbf33cffffff000ff8000000000000000000f0000078003c3cf1fb0000ffff0000000000000000000000000000ff00000fffff000003c0e0e000000000003fc0fe1c0000
  | 0, 3 => 0x1c00ff000e600fc000cd80fc32e00000ff0f86403fc0fe1403ffe3e33333519991cccd3269354d1c1c000000000e3332cd9600001c1c000000000ffffffdff0000000000ff0e07c03fc0fc1c03fe0000f0f0c07fb03f3cfdfff33cffff00000ffff00000ffff003f
  | 0, 4 => 0x1c1cfcfcee7ff03c3cf1fbf33cffff000000000fc000ffe00000e0e000000f80000000fe00003fff0000fff007ffc000ffe003c00000f0f0c07fb03c3cf1fb00001c1cfffffe666fffff0000ffc00000fffff07fb0000000000000fffff0f0c07fbffffffffff33c
  | 0, 5 => 0xf0000078000000f1e0f03c1c1c0000000000000000000000000000cc0e06403300cc1402b2ffff0f0f3f804fc3c30e040cc3e00000fc0f87c03f00fe1c03bf1c00fc000e780e0000fde0f83e0000ffffffffffffffffffffff0000fffff07fbfffff0000ffc0
  | 0, 6 => 0xfffffffffffffffff0f0f3f804fc3c30e04ffff0000ff0000000fc0000000fc000000fffff000000000ffff003f1c00ffff0e664fffc0cd94fff2e00000000f80000000fe00003f0000f0f0c07fb03c3c000000000000fffffffff000000000ffff
  | 0, 7 => 0x1c00fcfc0e7fce3f00fdfcfbbee000f0000ff8000000ffe0f03fff0000000f800fc000ffe0003f1c1cccccae666e3332cd960000ffff000000000e3f3efdff00000000f0cc0e7e403300fdf4f2be1c1cfcfcee7ff00000000000001c1cfffff07fb0000000000000
  | 0, 8 => 0xe01f0000ff8030003ffe03003fe0e000000f80003fc0fe1c003f0000fffff07fb03c3cf1fbf33c1f1fff00f0783fc03f01e3fc001c1cfffffe7ff000000000000000ff00fff007ffc000ffe0fc3fe0e0ff00f078303fc0fe1cfc001c1c000000000e3f3efdff0000
  | 0, 9 => 0xfffffe064fffffcc14fff20000ff0000000fc0000000fc001c1cfffffe666fffffcd96fff2e3e3000001800fffffffffffff000000f00007803c3cf1fb00000000f0f0c07fb00000f1e00000000000ff0f87c03fc0cc1403ff0000ffffffffffffffffff0000
  | 0, 10 => 0x1c1c000000000fffff000000000000fffff07fbffffff1fbfffc0000f0f0c000003c3c0000f3001c1cfffffe7ff03c3cf1fbf33c1c1c00000000003030c19200001c1cf0f0c07fbffffffdfff33c0000f0fcce7ff03f3cfdfff3be0000f0000078000000f1e0f03c
  | 0, 11 => 0x1c1cfcfcee7ffe3f3efdfffbbe0000000000000ffffffdff0000fc00fc000ff80e0000ffe0f83f000000fc0e07c03f00fc1c03befffff0f0cf80403c3c0e04f303ffffff000ff80fc000ffe0fc3f000000ff0e07c03fc0cc1403f21c1cfcfcee66603c3c0000f300
  | 0, 12 => 0xff00ff000ff80fc0000000fc000000fffff00000000000000000fffffcfcee7ff0000000000000ff00000000000fc000ffe00000e000ff000f800fc000fe00fc3f000000ff0e06403fc0cc1403f20000f0f0c07fb03c3cc192f3301c1cfffffe6660000000000000
  | 0, 13 => 0xff0000780fc000f1e0fc3c000000cc0e06403300fc1402be1c1cccccae66603030c192c2301c1c000000000e3f3efdff00001f1f00ff0078303fc001e303c0000000000fffffffff0000003f0000f0f0c07fb03c3c0000f300ffff000000000fffff00000000
  | 0, 14 => 0x1f1f0ff030078ffc03f0180f3c1c1cccccae666000000000000000000f0f3f804fffffffffffff0000ffcc0e064ff300cc14feb21c1cc0c08066200000000000001c1cfcfcee7ffe3f3efdffcab21c1cfcfcee7ff00000000000000000f0f0c066203c3cc192f330
  | 0, 15 => 0xcc0e06403330cd9602b2ff00ff000ff8003fff001f03c01c1cfcfcee7ffe3f3efdff0000e3e3fffffffff000000200ffff0000f0f0c07fbfc3c30e040cc30000fffffe7ff0000000000000e0e000ff0f87c03ffcffff03ff1c1cf0f0c07fbe3f3efdfff33c
  | 1, 0 => 0x1c1c000000000ffffff1fb000000000f0f3f80403c3cf1fb0cc31c1cfffffe66603c3cc192f3301c00ff000e780fc000fde0fc3e0000ffffffffffc3c30e04ffffff00ff000ff800000000000000e0e000ff0f87c03fc0000003c0e00000000f80000000ffe0003f
  | 1, 1 => 0xffff000000000000000000ffffe00000cc0f86403300fe1402bf1c1cfffff0000ffffffdffffc00000000000000fffff000000001c1c000000000fffffcd960000e0e000ff0f87cfc03f01e3fc001c1cfffffe7fffffff0000ffc0e0e000ff0f87c00000fe00003f
  | 1, 2 => 0x1c1c00000e66600000cd960032e0e0f0ffcffff03ffcfffff3ff0000f0f0c07fb00000f1e0f03cfc00ff000fe00fc000ff80fc3f00ffff000ff8003fff001ffc3f00ffff000007ffc000001ffc000000ff0000000fffff0000fc001c1cc0c080662e3332cd96c230
  | 1, 3 => 0xfffffff007ffffff001fffc0000000fff000003fff000003c01c1c000000000fffffcd960000ffff00000000000000f1e000001c1cccccae666e3f3efdffcab2fffffffffffff03fc0fe1c03ffe0e000ff0f87c00000000000000000fffffffff03300cc14ffff
  | 1, 4 => 0xfffff0780ffffff1e0fffc1c1cf0f0c0662fffffcd96f330ffffffffffffffc000ffe0fc3f1c1c00cc0e064e3332cd9602b21c1cfffffe7ffffffffdfffffefffffffff0000fffffffffffc0000000cc0e06403fc0fe1c03ffffffff000ff80ffffffffffc3f
  | 1, 5 => 0x1c1cccccae6660000000000000ffff000000000fffffffff003f1c1cfffffe7e6ffffffdf6fffe1c1ccc000e600e3332cd96c8321c1cccffae666e3ff2cd96cbf2ffe0ffff0fffcfffc0fffcffff1f1cffccae7e6ff332cdf6feb21f1fffccfe7e7ff33fcdf7feb2
  | 1, 6 => 0xffffffffffffffffff0000ffc01c1cccccae666e33320000ca801c1cffccfe7e7e3332cd96feb2e3e3fffff0000fffff3269ffc01c1cf0f0c07fbe3332cd9600001c1cfffffe7ffe3f3efdfffbbeffff00ff0f87cfffffffff03ff0000fcfce0000e3f3e0000fb80
  | 1, 7 => 0xfffff07fb03c3cf1fbfffc1c1cfffffe666ffffffdfffff2ffff00000f8000000000000000e3e30303119991c0c13269044d0000f0f0c07fb03c3cf1fbffff1c1c000000000e3332cd9600001c1ccccca0000e3332cd96ca801c1cffccaffe6e3332cd96febf
  | 1, 8 => 0x1c1cfcccae7e600000000000001c1cfffffffffe3332cd96ffff0000ff0000780fc0000000fc001c1cfcffee7ffe3ffefdfffbfe0000f0ffc07fb03ffcf1fbf3fc1c1cccccae666fffffcd96cab2ff1cfffffffe6ffffffff6ffffe3e03333019981ccc03268354d
  | 1, 9 => 0x1c1cfffffe666e3332cd96cab2ffffffffffffffffffffff0000ff00fffffff80fffffffe0ffff1c1cccccae666fffffffffffff1f00ff0000780fc00001e0fc00000000ff0f87c03300cc1403ff000000f00007803c00f018033ce3e3f0f0c1ffb03c3cf3fbf33d
  | 1, 10 => 0xe00000000f800fc000ffe0fc3f00ff00fff007f03fffffff03fffffffffffffff03c3cf1fbf33ce0e0fffff1818fffff3208ffcdffe0000000000fffc0fffc0000e0ff00ffff87f03ffffe1f03ff00e000ff0007c03fc0001c03c01f1fffccfe7e70000000000000
  | 1, 11 => 0x1c1cfcfcee7ffe0000fde0f83e1fff00fff07ff03fff01ff03c0ffffffffff87c00000000000000000f0000078003c3cf1fbf03c0000000000000ffffff1fb0000e000f0000f80000000fe00f03f1c1cffccae666ff332cd96feb2ff1fff000ff83fc000ffe3fc3f
  | 1, 12 => 0xffff000000000fffffffe00000ffff00ff0f87cfffffffff0000fffff0f0c07fb03c3cf1fbf33cff00ff000ff80fc000cd80fc320000000000000fffffffff03ffff00fff0cfffbffc3cfffbff3f0000fffff007ffffff0000ffc0ffff00ff0f87c03fc0fe1c03ff
  | 1, 13 => 0xfffffffff000000000f33c1c1cccccae66600000000000001c1cfcfcee666e3f3ecd96fbb2000000000000003300cc1400001c1cccfcae67ee3f32fd9ecbbeff00ff000ff80fc000f1e0fc3c1c00cccc0e664e3300cd94cab2e0e0f0ff0fffc03fc0fffcf3ff
  | 1, 14 => 0xffff00000ff8000000ffff003f1c1cffffffffffffffffffffffe0e000ff0f87cfffffffffffff000000000000003fc0fe1c03ffffff000000000fffffcd9600001c1cfffff0000fffffcd96ffc01c1cccccae666fffffffffcab21c1cffccfe666ff33fcd96feb2
  | 1, 15 => 0x1c1c0f0f3e004fc3c30c040cc2ff1cffccaffe6ff332fff6febf1f1fff00f0783fc0030000fc001c1cff0000000ff332cd96fc001c1cf0f0c07fb0000000000000000000cc0e064fffffcc1402b2e3e3000001999000003269000d1c1cfcccae7e6e3332fdf6fabe
  | 2, 0 => 0x1c1cffffffffffffffcd96ffffe3e30033018181cccd3269014d1c1c0c0c2e004e03020c0408820000c0cc8e66603330cd96c2b2e0e0ffffff87cffffffe1cffff000000ff0000003fc0000003c01c1c000000000fffffffff00001f1fff00f0783fc03f0000fc00
  | 2, 1 => 0xfcfcffffffe7efffffff9effff0000fffffffff00000ffffffffe0e000330181800cc03208014d000000000000003fff001f03c0ffffccffafe7e00000000000001c1cff000e600fffffcd96fc32000000cc0e064fffffffffffff1c1cccccae666e0000cd80c832
  | 2, 2 => 0xfffffffffffffe3332cd96cab21c1cfcfcee7ffe3332cd96cab2fffffcfcee7ffffffffffffbbee3e30333518191cccd02090541e3e33333519991c0003260340de3e33300019801cccd3269340dffff00000f80400000ffff003f1c1cfffff00000000000000000
  | 2, 3 => 0xe0e0000000000fffffffff000000e000fff007c03fff001c03c0e3e30000019991cccd3269354d1f1f0f0030000fc00300000c00e000f0f0cfffb03c3cfffbf33f0000f0f0c07fb03c3cfffff33f0000f0f0c07fb03ffcfffff3fffffffffffffff03c3cf1fb0000
  | 2, 4 => 0xfffff0783fffff0000ffc00000ff000ff80fc0000000fc3f1c1cfffffe666fffffffffffff00fffffff07ff03fff001fffc00000fffffffff000000000ffc01c1cfcfce0000e3f3efdfffb801c1cfcfcee7fffffffffffffffe3e30000018000000002000001
  | 2, 5 => 0xffffffccaffe60000000000000e3e30303118001c0c102000441e3e300000000000000000000000000ffffffffffffff0000ffff0000fffff0000000000000ffc01c1c000000000fffffffffffff1c1cfcfcee7ff03f00fc1c03be1c1cccccae666e3fffcd9fcbf2
  | 2, 6 => 0xfff007f03fff001f03c0ffff00000f804000000e0400031c1cccccae666ff332fff6febf0000fffffe07cffffffc1cfffe1c1c000000000e0000cd8000000000ff000ff80fc000ffe0fc3f1c1cf0f0c0000e3f3ecd96f3000000f0fff07ff03c3cf1fbf3fc
  | 2, 7 => 0x1c1cccccae666e3f3efdfffbbeff00f0000ff80fc000ffe0f03fe00000000f800fc000fe00003f0000ccccae66603300cc14cab2e3e300335199900ccd3269014d000000fff007ffffffffffffffe3e30000000001cccd32690000ff00ff000f800fc000ffe0fc3f
  | 2, 8 => 0x1c1cfcfcee7ffe3f3e0000fb800000ccccae064e3332cc14cab21c1ccfcfbfe66e3332cd96cef31f1fffccfe7e7e3332cd96cab21f1fccccae7e7e3332cdf7cab20000f0ffce66603ffccd96f3f200fffffffffff03fff001fffff00e000ffc007f03ffc001f03c0
  | 2, 9 => 0xfffff0f0c07fbfffffffff00001c1c00cc0e06400000000000001c1cfc000e780e3f3efdfff83e0000000000000fc3c30e040cc31c1c000000000e3332fdf600000000fffffe7ffffffffdfffffe1c1ccc000e600e0000cd80c8321c1cccccae666fffffcd96fff2
  | 2, 10 => 0xffffccccae666fffffffffcab2ffff00f0000780000000000000ffff000000000ffc3cfffb0000e0e0f0f3c1ffb03cfcf3fbf37d1c1cccccae66603300cc1402b21c1c00ff0e064fffffcd9603f20000fff0c07fbffc3cf1fbff3cff00ff000ff80fc000ffe00000
  | 2, 11 => 0x1c1cfffffe7fffffffcd96fff2fffffffffffff000000000ffc00000f0fcce7ff03300cc1402b2ffff0f0331800fc0c302000c41ffff000001f9b0000033eb000d1c1c0000000000000000000000e3e333335199900c0c3069310c1f1fccccae666ff33fcdf7cab2
  | 2, 12 => 0xffffe000ffffff800ffffffe00ffff1c1cccccae66603332001602800000f0f0c07fb03ffff1fff3fc1c1ccfcfbe666ff3f3cd96cef21c1cccfcee67fe3f3ecd9fcbb21c1cfcfcee7ffffffffdfffbbe1f1cff00a0782fc03201e2fc00
  | 2, 13 => 0x1f1fff00f0783fc00001e0fc00e3e303031180000000000000001c1cfffffe7ffffffff1fbfffcffff00000ffff00000ffe0003fffffffffffffffffff000000000000f0ffce7ff03ffcfdfff3fe1c1cccccae666e3332ffffcabf1c1cfcfcee7ffe3332cd96fbbe
  | 2, 14 => 0xffff0f0f3f804fc3c300000cc01c1c00000000000000cd960000e3e33333500001cccd326935401f1f0000007830000001e300001c1c00000e66600000000000001c1cccccae666fffff000000000000f0000078000000f1e0f03ce3e30303118001cccd3269354d
  | 2, 15 => 0xffff0f0f3f804fc0000e000c03ff00ff000ff8000000ffe0f03fe0e000ffff87f03fc0fe1c03ffffff00000f87c00000ffff003fe3e33333519991c0c10200354de3e33333519990000000000000fffffffffffff00000000003c0e3e3fffff1800fffff0200ffc1
  | 3, 0 => 0x1c1c00000e7ff00000fdff003ee3e3000001999fffffffffffff1c1c000000000e3332cd960000ffffffffffffffc000ffe00000e0e000000000003ffcffff0000ffff00000f804fc3c30e040cc3e000ff000f800fc0000000fc001f1f000000000ff33fcdf70000
  | 3, 1 => 0xf0c007b03c3c001b03001c1c00cca0066e3332cd9602800000fffff0000fffffffffffff0000000000000fffff0000ffc0ff1fff00fff83fc000ffe0fc3fffff00fff007f03fff001f03c01c1cfffffe004fffff0c04ffc2e3e300000ffff000003269003f
  | 3, 2 => 0x1c1fccccfe667e333fcd97cab2e0e000ff0f87c03ffffe1f03ff1c1cccfffe666e3fffcd96cbf200ff00fff007fffffffffffffffffffffff0000fffff0000ffc01c1cfffcee7fffff3efdffffbe1c1cfcfcee666000000000000000fff0fff07ff03ffff1fff3fc
  | 3, 3 => 0xcc0e064e3332cd96cab21c1cf00000780e3332fdf6f03c1c1cccccae666e3ff2ff9ecbffffffff000ff80fc000fffffc3fe000ff000ff80fc000ffe0fc3f1f1fff0000780fc03f01e3fc00e3e3fffff1999fffff0000ffc00000fffff0000fffff001fffc0
  | 3, 4 => 0xff0000000fc000f000fc3c0000000000000ffffffffff33c1c1cfffffe666fc000cd80fc32fffffffffffff000000000fc00fffffffffffff0000000000cc3e3e30000019990000000000000ffffffffffffffffffcd96fff20000ff00f0783000000000fc00
  | 3, 5 => 0x1c1cfffff07fbffffffdfffffc0000fffffffff000000000fc3fe3e3030311800fc3c30e040cc3ffff0f000f800fc3c30e040c03fcfcfcffeffffe3ffefffffbffffffffff0fffc0000000000000ffffff000ff80fffffffff00001c1c000000000e3f3ecd960000
  | 3, 6 => 0xffff000000000ffffffe1c00001c1cfcccee7e7e333ecdf7fab200ff00ff0007c03fff001f03c00000f0fcce7ff00000000000001c1cfffff0000e3332cd9600001c1cfffffe666e3332cd96fff200ff000f30004003c3000400c0001c00ccae06603332cc1602b2
  | 3, 7 => 0xfffffffffffff000000000ffff0000fffffffff00000000000001c1cccccae666ffffffdffcab2fffff0000078000000000000001c1c00fc0e07ce3f3efdff03be0000fff0f07fb03c3cf1fbff3c1c1c00000000000000000000001c1cf0f0ce7ff03c3cfdfff33e
  | 3, 8 => 0xfffffffffffff03fff001f03c000ff00fff007f00000000000001c1cfffffe666fffffcd9600001c1cccccae7ffe3332fdffcabee3e333335199900cc03208014d1c1cccffafe7ee3332cd96cbff0000f0fcce06403f3ccc14f3b200ff00000007f00000001f0000
  | 3, 9 => 0xfc000ffe0fc3ffffffffffffffe3f3efdfffbbeff00ff000ff80fc000fffffc3fffff000000000fffffffff03c01c1c00000000003c3cf1fb0000ff00ff000ff80fc000fe00fc3fffff0f003f804fc0030e040c030000000000000fffffcc140000
  | 3, 10 => 0x1c1cfffffffff0000000000000e3e3030311800fffffffffffff1c1cccccae66603c3cf1fb00001c1cfffffffffe3f3efdffffff1c1cfffffe66603fc0cc1403f2ff00fffffff800000000000000ffff000000000ffffff1fb0000ff00ff000ff80fffffffffffff
  | 3, 11 => 0x1c1cccccae666ff3f3cf96cef3e0e000ff0f87c03fc0cc1403f2001f0000f00030003f000300001c1cffccae7e6ff332fdf6febe1c1cfffffe67effffffd9efffe1c1c000000000fffff00000000ffff000000000ff332fff600001c1cffccae666fc0000000fc00
  | 3, 12 => 0xffff000000000fffc0fffc00001c1cccccaffffe3332cd96cabfffff00000000003ffcffff0000e3e3333351999000003269354d1c1c000000000e03020c0400001c1cfffffffff000000000ffff1c1cfffffffffe3332cd96cab2ffffff000ff84fc000ffe4fc3f
  | 3, 13 => 0xcc0e06403f3cfdff02b21c1cfcccae7e600000f1e0f03cffff000000000fffffffff03fffffffff0cfffb0000000000000e3e33333519991cccd32690000e3e30000000001c0c1020000000000fffffffff03c3cf1fbffff0000f0f0c07fb000000000f33c
  | 3, 14 => 0xe0e000ffff87c03ffffe1c03ffff00fffffff80fffff0000ffc01c1c000000000ff332cd960000e3e300000199900000ffff003ffffffffffff800000000000000e3e33030401991cccd3269310c00ff00fff007f03fff000003c0fffff0ffcffff0000000000000
  | 3, 15 => 0xe0e000ff0f87c03fc0ffff03ffe0e030334199900ccc3269314dffff0f0f3f804fc3c30e040000ff00ff000ff80fc000ffe0fc000000fffff007bfffff001bffc0ffffffffffffffc0000000fc000000000000000fc03f01e3fc00e3e3f0f0c07fb1fcfdf3fbf33c
  | 4, 0 => 0xf0f0c07fbfffffffffffff000000000000003c3cf1fbf33ce0e0fffffffff03fc0fe1cffff000000ff0f87c00000000003ff0000f0fff07fb03ffff1fbf3fc1c1cccccae666e3332cd96ffffffe000ff0f87cfffc0fffc03ffe0e03333518181cccd3208354d
  | 4, 1 => 0xfff007f00000000003c01f1fcfccbe666ff333cd96ceb21c1ccc000e6000000000000000e3e30f0f3f8041c0c102000cc3000000fff007b03fff001b03c0e0e000ffcf87f03ffcfe1f03ff00000f0f3f8040000000000cc3ff00ff0000780fc000ffe0fc3c
  | 4, 2 => 0xe0e0f0f0c07fb03ffcfffff33c000000cc0e06400000000000000000fcfcee07ce3f3efc1cfbbeff00cc000fe00fc000ffe0c83f000000000000000000ffff003f1c1cccccae666ff33fcdf7feb2fffffffffe666ffffffffffff2ffff00000f800fffffffff003f
  | 4, 3 => 0xe3e3fffffffff1c0c10200ffffffff00ffff87f03fff0e1f03c3ffff000000000fffffffff0cc3fffffffff07fb00000000000001c1c000000000e333200000000e3e3f3f3d1ffb03c3cf1fbf33c0000000000000ffffffffffc3fe0e0ffff0f87cfffc0fe1cffff
  | 4, 4 => 0x1fff0ffff007ffffff001f0fc0fffffffffffff03c3c0000f3000000fffffe06403300cc1402b21c1cffccae6660000000000000ff00ff000ff80fc000ffe0003f1c1cccccae666000000000cab2ffff00fff007ffffffffff03c000ff00000000003fff001f0000
  | 4, 5 => 0xff000ff80000000000fc3fffff00000000003c3c00000000ff00ff00fff83fc000ffe0fc3f0000fffffffff03fff001fffffff1fff003ff80fc003ffe0fc3fe3e3fffffffff000003269ffff0000ff00f0783fffffffffffffffff000000000fc00000000000
  | 4, 6 => 0xe3e33333519991cccd00003540e0e300ff5f87d03fcdfe1d03ffe3e30000000000000032690000ff1cfffcefffffff3effffffbf1c1cccfffe67fe3332cd96cbf21c1c000000000e3332cd96cab2ffff000f0f804fc3c30e0400c3ff00ffffffffffc000ffe0ffff
  | 4, 7 => 0xfcfcccffafe7ee3ff2ff9ecbffffffccccae66600000000000000000fffffe0640000000000000e0e0fffffffff00000000000001c1cfffffe7ffe3332cd96cab2ffff000000000fffffffffffff0000000000000fffffffff0000000000000ffff000000000003f
  | 4, 8 => 0x333351999000000000354dfffffffff00000000000000000ff00fff0cfffb000000000000000000000000001cccd3269354dff00ffffffffbffffffffbffffe0e0f0ffcffff03fc0fe1c03ffffe0ffffcffffffffcffffffffffff00000000000000ffff0000
  | 4, 9 => 0xfffffffff0000fffffffff00000000f0f0c07fbffffff1fbf33cfffffffffffff03c00f018033cffffff0000000ffffffffffc00ffff000000000fc3c30e0400001f1f000000000fc03f01e30000ff00ff000ff80ffc3cfffbfc3fff1cffccaffe60000000000000
  | 4, 10 => 0xfffffffffffffe3ff2ff9ecbfffffffff0cfffbfffffffffff3fffffffff0fffcfffffffffffff00000f0f30000fc3c300000cc0ffe0ffff0fffcfc000ffe0fc3fff00fffff0000fffffffe0ffc0ff00ff000ff80e0000cd80c832e0e0f0ffcf87c03ffcfe1cf3ff
  | 4, 11 => 0xffff00000000003fc0fe1c0000fffffffff07fbffffffffffffcff00fffffff80fc000ffe0fc3fffffffffffffffffffffff03fffffffffffffffffffffffffc3fe0e000000f87c00000fe1c003fff00fff00fff8ffc00fff8ff3f0000f000c07830003c01e3f000
  | 4, 12 => 0xff00cc000e600fc000ffe0c8320000ff00f0000fc03f0000fc00ff1cccccae666ff332fff6cab2e0e0ffffffffffffffffffffffff0000000ff8000000ffe0003f1f1fff00f07830000000000000ff00ff000ff8000000f1e0f03ce0e0fffff0000ffffffe1cffc0
  | 4, 13 => 0xfffffffffffff03ffcfffff3fffffffffffffff03fc0000003c0ff00000000000ffc3cfffb000000e300335001900ccd00090140ffffffccaffe6ffffffffffebfffffccffafe7efffffffffcbfffffffffffffffff332fff6febfffff0f0f3f8040000000000000
  | 4, 14 => 0xff00fff0cfffb03c3cf1fbf33c0000fffff0078ffffff018fffce0e0000000000ffffffe1c0000fffff00000780ffffffffff03cffffffffffffffffffffffcab2fffffffffffffffffff1fbfffcff00fff0cfffbfc000ffe0fc3f00000000007fb00000f1fb003c
  | 4, 15 => 0xffe0ffff0fffc0000000000000e0e0f0ffcffff03c3cf1fbf33cffff00000ffff0000000000000ffff00ff00000fffffffff03c0ff00f00000780fc000ffe0f03cfffffffffffffffc3cfffbff3ffffffffffff80fffffffffffff1cffccfffe67fe3fffcd9fcbf2
  | 5, 0 => 0xffe0ff000ff80fffc0fffcfc3fff00ff000ff80fffffffe0fc3fffe0ffff0fffc03fc0fe1c03ff0000fffff0000ffffff1fbffc0fffffffffffff00000f1e0f03cff000f000f800fc0000e000c03ffe0ffffffffcffffffffcffffff00fff0cff80ffc3cffe0ff3f
  | 5, 1 => 0xff1cffccaffe6e3332cd96cab2ffffccccae666e3332cd96cab2ffffffffffffffffc0fffcfffffffffffffffff03fc0fe1c0000ff00000000000fffffffe00000ffffffffffffffffffffffffc0ff00ff000ff8000000fe00003ffffffffffffffffffffe1cffff
  | 5, 2 => 0xff00ff0000000fc000ffe0fc00ff000000000000000000000000ff00f0f0c07fbffc3cfffbf33cffff000000000e3332cd960000fffffffffffff00000fe00003ffffff0f0c0000ffffffffff300fffff0ffcffffffffffffff3ffe0e0f0ffcffff0000000000000
  | 5, 3 => 0xffffffffff87cfffffffffffffff1c000000000ff332fff60000ffff00f000078fffffffff033cff00ffff0ff80fffc0ffe0fffffffcffffafffeffff2fffeffffe0e0ffffff87c03fc0fe1c03ffe0e000ff0f87cffffffe1c03ffe0e0ffffff87c0000000000000
  | 5, 4 => 0xe0e0000f0f804003c00e0400c3fffffffffffffffffffffff33ce0e0ffffff87cfffff0000ffc0ffffffffffffffffffffe0ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffafafafff92aaba95f0028ffffaaaaf8557b7ebff9ffa0004545f0f0c2ffb02828a15b00289292fffff5000fffff56a0ffd7ff00ff550ffa8fd554ffe0ffffe8e855ff0fafc4bfc0fe1c5fff4545a0a0c055327c3cf1fba000fffffafafafff92aaba95f0028
  | 0, 1 => 0x4545f0f0c2ffb27c3cf1fbf33cffffaaaaf8557b7ebff9ffa00000ff00aaf005702aab001f0000ffffaaaaf8557fffffffffa00045baf05a32fac25697f1e4f33c3c3cccccae666e3332cd96cab2fffffffffffff92aaba95f00286d6da0a8c855767f3cfdffa000
  | 0, 2 => 0xfffffffffffff92aaba95f00289292fffff5000fffff56a0ffd74545f0f0c2ffb27c3cf1fbf33cfffffffffffff92aaba95f00284545f0f0c2ffb27c3cf1fba028ffffaaaaf855792aaba95f00009292fffff5000fffff56a0ffd7e8e800aa080544bfc0fe1c0000
  | 0, 3 => 0xbe00ff550f620fd554dfa0fff7e8a855ff0faec4bfc0fe145fffc3c33333519991cccd3269354d3c3c8888a8446e3332cd968000ffffaaaaf8557fffffffffa000e8e855ff0fafc4bfc0fe1c5fff6d6df0f8cafff67f3cfdfff33c6d6d00000afff00000a95f0028
  | 0, 4 => 0x7d7dfcfceefffa7e3ef9fff33cffffaaaaf8557fffffffffa000e8e855ff0fafc4bfc0fe1c5fffff00aa0008500fd554ffe0a0004545f0f0c2ffb27c3cf1fba028bebeffffff666fffffdfb6fff7d7d7fffff7ffb92aaba15b0028fffffafafafffffffffffff33c
  | 0, 5 => 0x4545f0f0c2ffb27c3cf1fbf33c3c3c8888a84468222289160000282844cc0e26443300cc144ab2baba0f0f3d004d83c30e040cc3e86855fd0fafc4bf40fe1c5fff7d00fc540efa8e5514fde0fbbe0000555507aa86d55456a0ffffd7d7fffff7ffbffffff7fbffff
  | 0, 6 => 0x6d55456a0ffd7baba0f0f3d004d83c30e045fd79292fffff5000fffff56a0ffd79292fffff500092aab00000000bea8ffff0f664fffd4dfb4fff7e80055550faa849540fe005fff4545f0f0c2ffb27c3cf1fba0280000555507aa80000000005fff
  | 0, 7 => 0x7d68fcfc0effce7f14fdfcfbbeed00f5550ffa86d554ffe0ffffff00ff550ffa8fd554ffe0ffff3c3cccccae666e3332cd968020ffffaaaaf8557f7fbffdffa0006d28f4dc0efec67714fdf4fbbe7d7dfcfceefff82a2aa95f0028fffffffffffff92aaba95f0028
  | 0, 8 => 0xe8175555ffaab4956bfe035fffe8e855ff0fafc4bfc0fe1c5fffd7d7fffff7ffbb7ebff1fbf33c1717aa00f0503b403f01e3a000fffffffffffff92aaba95f002800ff00aaf00576ffff56bfffd7e8e800aa080544bfc0fe1c00007d7da8a8e8557e7f3efdffa000
  | 0, 9 => 0xbabaffffff264fffffdeb4fff79200ff5505000fd55456a0ffd7bebeffffff666fffffdfb6fff700000000000006d55456a0ffd74545f0f0c2ffb27c3cf1fba0284545f0f0c2ffb27c3cf1fba028a8a855ff0faec4bfc0de145fff0000555507aa86d55456a0a028
  | 0, 10 => 0xffffaaaaf8557fffffffffa000d7d7fffff7ffbffffff7fbffff0000f0f0c000027c3c50a0f314fffffffffffffb7ebff9fff33c3c3c8888a8446a3232c9968000fffffafafafffffffffffff33c6d6df4fccefff67f3cfdfffbbe4500f05002fa825414f1e0f33c
  | 0, 11 => 0x7d7dfcfceefffe7f3efdfffbbeffffaaaaf8557fffffffffa000fd00fd550ffa8ed554ffe0ffff686854fc0eafc43f00fc1c5bbe2828f0f0c800427c3c58a4f314ffffffffffffffffffffffffffe8e855ff0fafc4bfc0fe1c5fff3c3cfcfcee666a7e3ed9b6f334
  | 0, 12 => 0xff00ff550ffa8fd554ffe0ffff9292fffff500092aab00000000fffffefefefff92aaba95f0028ff00aa0008500fd554ffe0a000fa00ff550faa8fd554fea0ffffa8a855ff0f2644bfc0de145ff74545f0f0c2ffb27c3cf1fbf33cbebeffffff66692aab89160020
  | 0, 13 => 0xd700ff5507fa8fd554f7e0ffffe82855dd0faec4b740fe145fff3c3cccccae666a3232c996c230ffffaaaaf8557f7fbffdffa000858555ff055034bfc057435fd79292aaaaf2aa8fffff56a0a0284545f0f0c2ffb27c3cf1fbf33cffffaaaaf8557fffffffffa000
  | 0, 14 => 0x52525af032af893c03f018533c3c3cccccae666822228916002000000505050006d55456a0ffd7ba28ffdd0f264ff754deb4fff73c3cc8c8aa66682222891600207d7dfcfceefffe7f3efdffeabafffffefefefff92aaba95f00280404f0f0c266227c3cd1b2f334
  | 0, 15 => 0x2c2cc4cc8e66663330cd96cab2ff00ff550ffa890000a94000287d7dfcfceefffe7f3efdffa0280000555507aa80000000005fff4545f0f0c2ffb4a968a75b0cebfffffffffffff92aaba95f0028ededf5ffcffff6fffcffffffff7d7df8f8eafffe7f3efdfff33c
  | 1, 0 => 0xffffaaaaf8557fffffffffa0004545a5a5c555327c3cf1fbacc3bebeffffff666b7ebfd9b6f334ff00ff550ffa8fd554ffe0ffff0000555507aa84814006005fffff00ff550ffa890000a9400028e8e855ff0fafc4bfc0fe1c5fffed00f5550ffa86d554ffe0ffff
  | 1, 1 => 0xffffaaaaf855792aaba95f5fd7e82855dd0faec4b740fe145ffffffffffffd557fffffffffffd79292aaaaf0000fffff56a0a000ffffaaaaf8557fffffffffa000e8e855ff0fafc26a94a8bca028ffffffffffffffffffffffffffe8e855ff0fafc4bfc0fe1c5fff
  | 1, 2 => 0x2c2c00000a6660000089160020ededf5ffcffff6fffcffffffff4545f0f0c2ffb27c3cf1fbf33cfe00ff550fea8fd554ffa0ffff00ff55fff7aff02aab001f5fff926dff5505057fd55456bfffd79292fffff5000fffff56a0ffd73c3cc8c8aa666e3332cd96c230
  | 1, 3 => 0x92fffffff5057fffff56bfffd7009200aaf000002aab00000000bebeaaaaf8446fffffdfb6a000ffffaaaaf8557b7ebff9ffa0007d7dececee777e7f3efdffeab2fffffffffffffdbfebff5f5fffe8e855ff0fafc02a80a81c0028282855dd0faec43300cc145fff
  | 1, 4 => 0xd792fffff7fa8ffffff7e0ffffbebefafafa666fffffdfb6f334ffffffffffffffffffffffffff3c3cccccae666e3332cd96cab2fffffffffffffffffffffffffffffffffffd557fffffffffffd7282844cc0e2644b740de145ff7ffffffffffffffffffffffffff
  | 1, 5 => 0x7d7dececee77782a2aa95f0020ffffaaaaf8557fffffffffa000ffbefffffffeeffffffff6ffff3c3cccccae666e3332cd96cab2bcbcddffaf666ebff2df96dff7ffe8ffff0fffcfffd4fffcffff3f3ceeccae766f7336cdf6eab23f3feeccfe767f733fcdf7eab2
  | 1, 6 => 0xffffffffffffffffffffffffff3c3cccccae666e3332cd96cab23c3cccccae666e3332cd96cab2d3d3fffff5111fffff76e9ffd77d7df8f8eafffe3b3aeddf8028ffffffffffffff7fbffdfffbbeffffffffffffffffffffffffff1010fcfce4000e7f3e54a0fb96
  | 1, 7 => 0x4545f5f5c7ffb27c3cf1fbffffffffffffff777ffffffffffff7fffffffffffff92aaba95f0028c3c3030311999180c1224904494545f0f0c2ffb27c3cf1fbffffbebeaaaaf8446f3bbbcd9680003c3cccccac446e3332cd96ca923c3cddddafeeee3332cd96dfff
  | 1, 8 => 0x7d3cfcdcaefee82222a95600283c3cddddafeeee3332cd96dfffd700ff5507fa8fd554f7e0fffffdfdfdffeffffefffeffffffffc5c5f5ffc7ffb6fffcf7fbffffbebeeeeefe666fffffdfb6eab2ffbefffffffeeffffffff6ffffc3c03333019981ccc43268354d
  | 1, 9 => 0xbebeffffff666f3bbbcd96cab2ffffffffffffffffffffffa028ff92fffffffa8fffffffe0ffff3c3cccccae666ef776dfb6fff71700aa0000500b401401e0a000282855dd0faec43300cc145fff404050f002af803c00f018533c4545f0f0c2ffb27c3cf1fbf33c
  | 1, 10 => 0xe80055550faa86d554fea0ffff00ff00aaf005702aab001f0000fffffffffffffb7ebff9fff33cd2d2fffff5898fffff76a8ffdfffe8aaaa08554fffd4fffca000e8ff55ffffaff4bfebfe1f5fff00e800aa0005402a80001c00003f3feeccfe7679222b89570020
  | 1, 11 => 0x7d7dfcfceefffe7f3efdfffbbe05ff00aaf055702aab015f0000fffffffffffff92aaba95f00284545f0f0c2ffb27c3cf1fbf33cd7d7aaaaf0553ffffff7fba000e800f5550faa86d554fea0ffffbe3cffddaf666ff776dfb6fff7ff05ff550ffabfd554ffe3ffff
  | 1, 12 => 0xffffaaaaf8557fffffffffa000ffffffffffffffffffffffa028fffffafafafffb7ebff9fff33cff00ff550ffa8fd554ffe0ffff00000000000006d55456a0ffd7ff45fff5cfffbffd7cfffbffff9292fffff5000fffff56a0ffd7fffffffffffffdbfebff5f5fff
  | 1, 13 => 0x555507aa8000000000533cbebeeeeefe66692aab891600203c3cfcfcee666e7f3eddb6fbb6282800880804443300cc1400007c7cdcfcaeefee3f32fd9edbbeff00ff550ffa8fd554ffe0ffff3c28cccc0e664e3310cd94cab2ede8f5ff0fffc6ffd4fffcffff
  | 1, 14 => 0x6d6d00000afff00000a95f00283c3cddddafeeeef776dfb6ffffe8e855ff0fafc6ffd4febcffff00000000000004954056005fd7ffffaaaaf8557fffffffffa000bebefffffd446fffffdfb6ffd73c3cccccae666ef776dfb6eab23e3eeeccfe666f733fcdb6eab2
  | 1, 15 => 0xbaba0f0f3d004d83c30e040cc3ff3cffddaffeeff776fff6ffff12120a00300009000300000000be3cffddad446ff776dfb6ffd77d7df8f8eafff82a2aa95f0028babaeeeefe264fffffdeb4eab2414100000099900000204900087d3cfcdcaefeee7736fdf6fbbe
  | 2, 0 => 0xbebeffffffeeefffffdfb6ffffc3c33333519991cccd3269354d38380c0c2c004c03020c0408822c2cc4cc8e66663330cd96cab2fafaffffffafcffffffebcffff808055ff050004bfc056005fd73c3c8888a8446ef776dfb6a0001717aa00f0503b403f01e3a000
  | 2, 1 => 0xfefeffffffefefffffffbeffff0000555507aa80000000005fffc0c011330189808cc03208154d00000000000000000000000000fffffffffffff92aaba95f0028bebeffffff666fffffdfb6fff7282844cc0e2646f754deb4fff73c3cccccae666e3332cd96cab2
  | 2, 2 => 0xffffffffffffff3bbbeddfcaba7d7dfcfceefffe3b3aeddfcabafffffefefefffffffffffffbbe82c3032351011188c902090441c3c33333519991cccd3269354dc3c33333519991cccd3269354d28280000080040000008040000bebefffffd44692aab89160000
  | 2, 3 => 0xffffaaaaf8557fffffffffa00000fa00aaf005402aab001c000041410000009990c4443269354d12120a00300009000300000000ed45f5f5cfffb6fd7cfffbffff4545f0f0c2ffb27c3cf1fbf33c4545f0f0c2ffb6fd7cf7fbfffffffffffffffffb7ebff9ffa028
  | 2, 4 => 0x9292fffff5000fffff56a0ffd79200ff5507aa8fd55456a0ffffbebeffffff666fffffdfb6fff700ff00aaf005702aab001f00000000555507aa80000000005fff7d7dfcfcec557e7f3efdfffb967d7dfcfceefffeff7effffffff00000000000000000000000000
  | 2, 5 => 0xfffffffffffff92aaba95f00288282030311000180c102000441c3c322225011110889204900009292fffff7aa8fffff56a0ffff00005555050000000000005fd73c3c8888a8446ef776dfb6ffd77d7dfcfceefffc3f2afd5f5bbe3c3cccccae666e3332cd96cab2
  | 2, 6 => 0x282800000800400000080400003c3cccccae666ef776dfb6fff7fafaffffffafcffffffebcffff3c3c8888a8446e3332cd9680000000555507aa86d55456a0ffff3c3cf8f8e8446e7f3eddb6f3144545f0f0c2ffb27c3cf1fbf33c
  | 2, 7 => 0x3c3cccccae666e7736ddb6fbb6ff00ff550ffa8fd554ffe0fffffa00ff550faa8fd554fea0ffff282844cc0e26443300cc144ab241c3002250999008892049000800000000000006d55456a0ffd7c3c32222501111cccd32692000ff00ff550ffa8fd554ffe0ffff
  | 2, 8 => 0x7d7dfcfceefffe7f3efdfffbbe3838ccccae264e3332cc94cab23c3ccdcdaf666e3332cd96cef33f3feeccfe767f333bcdd7cab23d3dccccae767e3332cdd7cab2acacf5ffcf6666fffcdfb6fff700ff55fff7aff02aab001f5fff00ed00aac005702aa8001f0000
  | 2, 9 => 0xfffffafafaffffffffffffa0283c3cccccae66682222891600207d7dfcfceefffe7f3efdfffbbe00000000000004814006000cc37d3ca888a8546e7736fdf6a000ffffffffffffffffffffffffff3c3cccccae666e3332cd96cab23c3cccccae666ef776dfb6fff7
  | 2, 10 => 0xffffeeeefe777fffffffffeab2fffffafafafff92aaba95f0028ffffaaaaf8557fffffffffa000c5c5f1f3c3ffb2fcfcf3fbf77d3c3cccccae666c3322cd164ab2bebeffffff666fffffdfb6fff7d745fff5c7ffbffd7cf7fbffffff00ff550ffa8fd554ffe0a028
  | 2, 11 => 0xfffffffffffffffffffffffffffffffffffffff92aaba95f5fff6d6df4fccefff43b28ed5f4aba92920b0331000980c3020004414545000000d9b00000214b0008bebeaaaaf844692aab89160000c3c333335199914c8d3069310c3f3feeccfe767f733fcdf7eab2
  | 2, 12 => 0x5fd7fa92ffffffaa8ffffffea0ffff3c3cccccae66682222891600204545f0f0c2ffb27c3cf1fbf33cbebecfcfbf666fb3f3cf96cef33c7dccecee677e3b3acd9fcab2fffffefefefffffffffffffbbe1714aa00a0502b403601e2a000
  | 2, 13 => 0x1717aa00f0503b403f01e3a00082820303110001008100000000ffffffffffffffffffffffffff6d6d00000afff00000a95f0028ffffffffffffffffffffffa028ededf5ffcffff6fffcffffffff3c3cccccae666e3332cd96cab23c3cdcdcaeeeee3332cd96dbbe
  | 2, 14 => 0xbaba0f0f3d004d83c30e040cc32c2c0000084460000089160000c3c33333511111cccd32693545050500000050300000014300002c2c00000a6660000089160020bebeeeeefe666fffffdfb6a020c500f55507fa86d554f7e0ffff82820303110001c4c512203545
  | 2, 15 => 0xbaba0f0f3d004d83c30e040cc3ff00ff550ffa8fd554ffe0ffffe8e855ff0fafc4bfc0fe1c5fff6d6d00000afff00000a95f00288282131311888180c10200154dc3c33333519991088920490008fffffffffffff92aaba95f00289292fffff5000fffff56a0ffd7
  | 3, 0 => 0x6d6d00000afff00000a95f002841410000009996d55476e9ffdf7d7da8a8e8557e3b3aeddf8000ffffffffffffffffffffffa028ededa0aac85576fffcffffa0002828000008004481400e040cc3fa00ff550faa8fd554fea0ffff3f3faa88f8547f733fcdf7a000
  | 3, 1 => 0x4500a0c005302828001b00003c3c8888a8446e3332cd9680009292fffff5000fffff56a0ffd700000000000006d55456a0ffd7ff17ff55fffabfd57fffe3ffffffffaaaaf855792aaba95f0000babafffffd004fffff5ea4ffd74141000002bb90000020490028
  | 3, 2 => 0x3c3fccccfe667e333bcd97cab2e8e855ff0fafc4bfc0fe1c5fff3cbecceefe666e3bbbcd96cab200ff00aaf00576ffff56bfffd7fffffffffd557fffffffffffd7ff7dfffdefffffff7effffffff3c3cfcfcee66682a2a8916002045fff0faf2fff27ebff1fff33c
  | 3, 3 => 0x282844cc0e26463310cc94cab27d3cf8d8aafeee7736fdf6f33c3c3cccccae666eb772df96dff7ff6dff550fffffd554ffffffffff00ff550ffa8fd554ffe0ffff1717aa00f0503b403f01e3a000d3d3fffff5999fffff76e9ffdf9292fffff5000fffff56a0ffd7
  | 3, 4 => 0xd200ff5507aa8fd554f6a0ffff00000000000006d55456a0f314bebeffffff666fffffdfb6fff7fffffffffffff92aaba95f0028fffffffffffff92aaba95f0ceb41410000009990000020490008ffffffffffffffffffffffffff00000000000000000000000000
  | 3, 5 => 0xffffffffffffffffffffffffff0000555507aa80000000005fff8282030311000581c106000cc3baba0f0f3d004d83c30e040cc3fdfdfdffeffffefffefffffffffffffffffffff92aaba95f0028ffffffffffffffffffffffa0283c3ca8a8e8446e7f3eddb6a000
  | 3, 6 => 0xffffaaaaf8557fffffffffa0003d3decccee767e733ecdf7eab200ff00aaf005702aab001f00006d6df4fccefff02a28a95f0028bebefffffd446f3bbbcd9680003c3cddddaf666e3332cd96dff700ba000a300040028300040000283c44ccae26643322cc164ab2
  | 3, 7 => 0xfffffffffffff92aaba95f5fff0000555507aa80000000000028ffffeeeefe777fffffffffeab2fffffafafafff92aaba95f00287d7dfcfceefffe7f3efdfffbbe4545f0f0c2ffb27c3cf1fbf33c7d7da8a8e855782a2aa95f00006d6df0f0cafff27c3cf9fff33c
  | 3, 8 => 0xfffffffffffff92aaba95f002800ff00aaf005702aab001f0000bebeffffff666fffffdfb6a0207d7dccccaefffe3332eddfcabac3c333335199918cc93249154d3c3cddddafeeee3332cd96dfff2828f4fcce26467f3cdcb4fbb6006d00000005700000001f0000
  | 3, 9 => 0x6d55456a0ffd7ffffffffffffff7fbffdfffbbeff00ff550ffa8fd554ffe0ffffffffaaaaf8557fffffffffa0007d7da8a8e8557a7e3ef9ffa000ff00ff550ffa8fd554ffe0ffff3a3a0a00380049000308040000babaaaaaf8044fffffdeb4a000
  | 3, 10 => 0x3c3cddddafeee822228916002882820303110007d5d556a0ffd77d7dececee777a7e3ef9ffa0207d7dfdfdeffffe7f3efdffffffbebeffffff666dbfebdf165ff7ff92fffffffa892aaba9400028ffffaaaaf8557fffffffffa000ff00ff550ffa8fd554ffe0ffff
  | 3, 11 => 0x3c3cccccae666eb372cf96cef3e8e855ff0fafc4bfc0fe1c5fff00170000f00030002b00030000ff3cffddaffeeff776fff6fffffefeffffffefefffffffbeffffbebeaaaaf8446fffffdfb6a000ffffaaaaf8557fffffffffa000be3cffddaf666ff776dfb6fff7
  | 3, 12 => 0xffffaaaaf8557fffffffffa0003c3cccccaeeeee3332cd96cabaffffaaaaf8557fffffffffa0004141111101999000002049154d3838080828004c03020c0400003c3cddddafeee8222289165fff3c3cddddafeeee3332cd96cabaff28ff550ffacfd554ffe4ffff
  | 3, 13 => 0x6d6de4ecce77767f3cfdffeab27d3cfcdcaefeea7636f9f6f33cffffaaaaf8557fffffffffffd7fffffffffffff92aaba95f0028c3c33333519991cccd326920088282020210000180c1020000004545f5f5c7ffb27c3cf1fbffff0000505002aa8000000000533c
  | 3, 14 => 0xe8fa55ffffafc4bfebfe1c5fffff92fffffffa8fffffffe0ffffbe3caa88a8446ff776dfb6a00041410000009990000020490008fffffffffffff92aaba95f0028c3c33232509991cccd3269310c00ff00aaf005702aab001f0000fffffffffffff92aaba95f0028
  | 3, 15 => 0xe8e855ff0fafc4bfc0fe1c5fffc1c13133419990cccc3269354dbaba0f0f3d004d83c30e040000ff00ff550ffa8fd554ffe0ffff92d7fffff5053fffff56bbffd7ffffffffffffffffffffffffff00000000000002401400a0a000c7c7f2f2d2ffb3fcfdf3fbf33c
  | 4, 0 => 0x4545f0f0c2ffb6fd7cf7fbffff00000000000002541450a0f314e8e855ff0fafc4bfc0fe1c5fff0000555507aa80000000005fff45d7f0faf2ffb27ebff1fbf33c3c3cccccae666e3332cd96dff7ffe8ffff0fffcfffd4fffcffffc2c23333518981cccd3228354d
  | 4, 1 => 0x3e3ececcbe666f3333cd96cab23c3cccccae66682222891600208282070715000180c102000cc300d700aaf005302aab001b0000e8ed55ffcfaff4bfe8fe1f5fff00000505050000000000000cc3ff00ff550ffa8fd554ffe0ffff
  | 4, 2 => 0xededf0facafff6fffcfffff33c282844cc0e26402200881400207878fcfceeafce7f3efcbcfbbeff00ff550ffa8fd554ffe0ffff000000000000000000000000003c3cccccae666e7336cdb6eab2ffffffffff777ffffffffffff7ffffffffffffffffffffffffff
  | 4, 3 => 0x8282575717aa8180c102005fff28ff00aaf805702aab081f0000ffffaaaaf8557fffffffffacc3fffffffffffff92aaba95f00283c3c8888a8446e3332cd968000c7c7f3f3d3ffb37cbdf1fbf33c00000000000006d55456a0ffd7fae8ffff0fafcfffd4febcffff
  | 4, 4 => 0x12ff0aaaf005792aab001f0000fffffffffffffb7ebff9fff33cbabaffffff264d3babcc144ab2be3cffddaf6669222289160020ff00ff550ffa8fd554ffe0ffff3c3cccccae6668222289164ab2ffffaaaaf8557fffffffffa00000ff00aaf005702aab001f0000
  | 4, 5 => 0x555507aa80000000005fffffffaaaaf8557b7ebff9ffa000ff00ff550ffa8fd554ffe0ffff0000555507aa80000000005fffff12ff553ffa8fd557ffe0ffff4141555507bb90000020495fff00000000000006d55456a0ffd7ffffaaaaf8557fffffffffa000
  | 4, 6 => 0xc3c33333519991cccd3269354de8eb55ff5fafd4bfc9fe1d5fff41410000001110000020490000ff7dfffdefffffff7effffffff3c3cccccae666e3332cd96cab23c3c8888a8446e3332cd96ca92baba0f0f3d004d83c30e040cc3ff00ff550ffa8fd554ffe0ffff
  | 4, 7 => 0xfcfcddffafefeebff2ff9edfffffffeeeefe77792aaba95f0020babaffffff26492aab88140020fffffffffffff92aaba95f0028ffffffffffffff3bbbeddfcabaffffaaaaf8557fffffffffffd700000000000006d55456a0a0000000000002aa80000000000028
  | 4, 8 => 0x111101888000000000154dfffffffffd55792aaba95f0000ff45fff5cfffb92828a95b002800000000000000c44412203545ffd7ffffffffbffffffffbffffededf5ffcffff4bfe8ff5f5fffffedffffcffffffffcffffffff6d6d00000855700000a95f0000
  | 4, 9 => 0xfffffffffd557fffffffffa000d7d7fafaf2ffbffffff7fbf33cfffffffffffff93eabf95f533cfffffffffd557fffffffffffd7baba0a0a38004d83c30e0400001717aa00f0503b403f01e3a000ff45fff5cfffbffd7cfffbffffff3cffddaffee92222a9560028
  | 4, 10 => 0xffffffffffffffbffbffdfdfffffffffffffffffffffffffffffffffffffffffffffffffffffff92920f0f35000d83c306000cc3ffe8ffff0fffcfffd4fffcffffff92fffffd500fffffffe0ffd7ff00ff550ffa8f1110edc0cabae8e8f5ffcfafc6fffcfebcffff
  | 4, 11 => 0xffffaaaaf8557dbfebff5f0000ffffffffffffffffffffffffffff92fffffffa8fffffffe0ffffffffffffffffffffffffffffffffffffffffffffffffffffffff686800000aafc00000a81c0028ff40fff50fff8ffd54fff8ffff0505a000c05032403c01e3a000
  | 4, 12 => 0xff00ee440e720fd554ffe0eab21212aa00f0000b403f00a0a000ff3ceeccae766ff776fff6eab2ffffffffffffffffffffffffff6d0000000afa800000a94000281717aa00f05039002b01430000ff00ff550ffa8b5414f9e0f33cfafafffffd054ffffffebcffd7
  | 4, 13 => 0xfffffffffffffffffffffffffffffffffffffffdbfebff5f5fffff45aaa0c8553ffd7cfffba00000c30022500110088900090000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbaba0f0f3d0049028308040000
  | 4, 14 => 0xff45fff5cfffbb7c3cf9fbf33cd2d2fffff7af8ffffff6b8fffffafaaaaaf8054ffffffebca000fffffafafafffffffffffff33cffffffffffffffffffffffeabaffffffffffffffffffffffffffff45fff5cfffbffd7cfffbffff4545000002ffb00000a15b0028
  | 4, 15 => 0xffe8ffff0fffc92a80a95c0028ededf5ffcffff27ebcf9fff33c6d6d00000afff00000a95f0028fffffffffd557fffffffffffd7ff00fa500afa8fd554ffe0f33cffffffffffffffffffffffffffffffffffffffffffffffffffff3cffcceefe677e3bbbcd9fcab2
  | 5, 0 => 0xffe8ffff0fffcfffd4fffcffffff92fffffffa8fffffffe0ffffffe8ffff0fffcdbfc0ff5c5fffd7d7fffff5553ffffff7fbffd7fffffffffffffb7ebff9fff33cba000f050d000d81400e000cc3fffaffffffffcffffffffcffffff00fff5cffa8ffd7cffe0ffff
  | 5, 1 => 0xff3cffddaffeef3332edd6cabaffffeeeefe777f3bbbeddfcab2fffffffffffffffffffffffffffffffffffffffdbfebff5f0028ff92aaaaf8500fffffffe0a000ffffffffffffffffffffffffffff00ff550ffa8d9540ff405fffffffffffffffffffffffffffff
  | 5, 2 => 0xff00ff550d500fd554ffe0ffd7ff00aa000850090000a9400000ff45faf0caffbffd7cfffbf33cffffaaaaf8557f3bbbeddf8000fffffffffffffdbfebff5f5ffffffffafaf8557ffffffffff314ffffffffffffffffffffffffffededf5ffcffff02aa8a95f0028
  | 5, 3 => 0xffffffffffffffffffffffffffff3caa88a8546ff776fff6a000fffffafafafffffffffffff33cff80ffff0ffa8fffd4ffe0fffffffcffffafffeffff6fffefffffafaffffffafcdbfebfe1c5ffffafaffffffafcffffffebcfffffafaffffffafc92aaba81c0028
  | 5, 4 => 0xa8a8050f0d004483c00e040cc3fffffffffffffffffffffff33cfafaffffffafcffffffebcffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 676 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 676 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 676 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 676 then wireAt i else 0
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
  | 6 => 35
  | 7 => 629
  | 8 => 460
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf57defd7ee35acb0db7f5932da0b77e9d698ab1fd5ef94f4d325d30bc5b79dd7c4e69f39b05bfabdb01b1604a63dad2ea15bcbd28f8ff5a18f78a00f8c8664118694372d78c6ec1974702bf2668b4264610a8fb06066b50b5c2a9eb3533351e2511ca3c04cde8daf41cbdc7636fbdd8e36f2538426026c7d21c7589d19e9efed0bf173e00b9ffc97000e8ba5
  | 7, 0 => 0x1615c02c160187df157da31b1538356614c20e4a146759381403919013f1825713b004451268610c12344f221224450012210860120d0f3e11ed677b1184775f116fd0db10cb24df101631ce0fd0eae90f9bb3750f6354fd0f3ad1d20f00ef090d69f8b30d3721ed0cebf57e0ce5b7c40cd142340ccacdd60c7697f70c51f0e90c1a8ae60b20270b0ac65b250a6e173a0a4627ff0a05ad640975d7d209380fd40915a7cb08d25643083b5b85077c0398074f518406e2624606d864de06b831c806774d0f05f4b6be053151330508f76c04bc783904b3b9c5048be233048b09aa0469870f039d8bc803864bf002df34f90285c8da012c01f600ddacaa00d8554d
  | 7, 1 => 0x2ba14e5f2b6264c42b46e2812ae907422a9d14172a7f57d22a5c92ff2a52b62929ebb72428f77bf628ab0abf2879f2b528727a44283e128928124cda27b71d74278a8ea8278a5c5027658a0526cf67d326bde4b62690bff92650a4c826256a522616ccf4249f76b323f4142323d66c0123a126b023958748231151c22233433e221f48e1220049b521833ea121811b9d2116864820e5525020cdd0012095c4821ec9a6f71ebb6f221dd37b561d63285b1d5ce7251d54a8761c9b82401bf9dfd31afeb1ca1ad303bf1aa030a61a8c942419f6988819a37236195f3bea193520121931313f18780cfb17d0b1b8172286eb17115e6916fee69616d9da46165ad6cc
  | 7, 2 => 0x483e998a46a7880d4567e38b4424224d43c02be1429614b64238d4a841ebe010406ff8b6406abf2a4062af313fa462ac3e57cd213e2400eb3da1925e3d7fd1de3d79f0be3d459d153c74cccf3c58ab683b7ba0d23aafa0d53a13611739b5888339a231d3398eef7039170b0e3804dfb93757743e37235dc336e9b4de35d2ac59347febe2343e2e1c342ef2dd341521d833e5cd29335a973e330fd5ca32607e9c321c086432041ec831e4291431df1fd530fdb59830f8a76830cc821c2fb9dcdc2fab20bf2f2ce4cc2e8bd2fe2e5e87332e51cea52df7d7e62dc2dfc42dc2b55f2d9f33e42d964cd22d81fb0b2d457aa52d3c4e342d1f897c2c76e7bc2be875e4
  | 7, 3 => 0x60a491855fd6473d5fc444005f80e1005f4ccf1d5f1c13215ec9c80b5e7a70745dd98a345d81b6995d2738d75c8581a55c5f392f5c4423e25c19f3645bf685265b72c7095b5bdba75ae670115aa9b19959a76ea15991bd9f5991b0c85913636a58e63e39585f81d557b36da457896fd0577cac46566fec935627727b5560122953f4d42853d69f4a53877f18536a91e252ffcd5b52d7e4e8527b426651fa356a51f84f4f51b27c0b511a28bf50bcc399508cb8124fd735c54f794c924f3dc68f4e04f6154ddd2f934c76b6584c350c634bf6ce9c4be2eb4c4bd606374bb054c54b38e61c4acb698b4a1cc89e49dd75b74982a83a494aa0a148eba98648d1af47
  | 7, 4 => 0x7fefb15a7f7740317f22958b7f1ebabe7f16c98d7e36f1407e09bf007dfe23147ddf8e827d0b10b77a7d51517a4dbe1a7a36134c79f6d084784311967827639378273e6276d7146b760eb67b7567283f749cf5a0744b2fc673f9fb95728c1df77265fc277261ed7972562a0c722f1a6071d703ac71b92228718e101470d5566e709007b3705e45556fea429c6def1a866dc9ac696d9071996d0f56f16cd6c8606caaddd26bdbbe3f6b7f01cc6b606f4e6a5d6d8d69745b966889e073679e9220679d2e7c6770f194672a9d2f663e1bf46602c52a65cee4de65a550f965a0717364a7e10a647e4f74640b0b2163e67dd563e0daa3639ff5ea62ccf2c460f4b700
  | 7, 5 => 0x9b6fb6219b69b2ca9a9a9c9d9a5a1d339a3a2cdd998be16498c5d58397acbdb197457b0a95ac90399574a010940676a0923e8a8f9172b724913362cd9117501e90c31ddf9085ce4d9066cae3903084ac9004c8ca8ff1716e8faa386b8f212ce38f0439188e2cdb3d8df3f5888da15e9c8d6196138d44168d8c5bedf68b4205528b02c9b08b00c48f8abe55c88a6c67b38a11c34589aeb17089aaf21e89a81592899abba38955c375890870db88f3d1a2882df267881bae0987e6404786a6bff6868e905285381e9d85325e86846045eb84408b868422344c83f258eb83e6ada883bdb7d782f8317e82c7909582af60f18141899c8114bdd5800163fe7ff07779
  | 7, 6 => 0xb5c738d6b5c72fceb52dcc2ab3c8953ab3a760c3b398956eb358ba44b357b0b5b2de4f3db2a1d77eb28eac9cb14d27d4b12b8a76b1209a82b0a24d24b03607c1b032b5edafc067caafb0dd90af18598aaef18a41aec2a81dae42d19aac93430fac52b293ac20b071ac013418abd1ae2fab658904aafa63baaaab4b85a9a9145ba9873909a964a337a86f5cd3a84c7657a8338574a7a52599a728727da668c145a5b70c88a53e5d47a4d55030a4cde5cda49e2640a46037bda454e127a2d128c4a28f9fb3a20951b7a13bc272a11191f4a0fd57dfa0b572ea9f3571869f19e2ab9ee8402f9ddb5bdd9d693aad9d4acfdf9cbee8b19c6c5b109c542b6c9c4501d1
  | 7, 7 => 0xcf1008b0ced100d5ce860bb7ce7418f4ce229952cdb5eb8acd88a925cd1e72efccf611f9ccb0796dcc63f5ddca8e7499ca6dabcfca0578e5c9e68fbfc9cbe29ac952a32ec90df1b9c8677298c8024131c7f61b65c76e04fac6adc326c639282cc62dc337c5f95e5cc57678aac506b13dc49e94e4c463f80ac45af3f8c439c78cc412c2bac3f6374ac2a9caabc2938dd3c26c7280c25b691bc244f79fc219e298c219a844c1816788c11c134cc07bc497c03691f8c0160020bfe9d392bf9f569dbe455becbda7dd9bbd8f8998bd343ab3bd0f724abbacd4a2bae5d9d9ba28122bb9012b50b89c9b0fb7abe818b777c4cfb7599c14b6b87180b69bac16b5f12616
  | 7, 8 => 0xe9615dc4e8d49d57e804970ae7ce666ee720889ee6d02b6de668c321e5fdd998e5eb0704e5d574bbe56d3d5be4cb9d88e4b06ecde453c108e43165f4e42b15fce3d1af63e3136f0be2e37376e2e25028e2a5312be24d3f82e2269ec9e2134819e1f6455ae17f25fde13c0a65e123dac1e11b01c6dfd75648df7e4a35dedfcd84debbf3e3de83f0e0dc8733d7dc3ecb7bdc2f9540dc1e7956db89aee9db80ec10db640746db321b75db2aea41db126aabdaf1cd85dac79d07da208f12d962ace9d83d9c09d7c9d0fdd7064a02d63069a2d621e117d4fca1f7d4f9c91cd4a27a0dd3e96be5d39c51fed3014440d2b03036d1d9204fd0aad1dcd09a36e9cfd87c68
  | 7, 9 => 0xffef333fffed5e5cffdf9f6affd52eb8ffa51c9eff8e117aff6babe3ff27f417fefc7330fe9888c1fe2600bafd9c6aa0fd5d2f32fcef2995fcd4e632fbb3eaeffb9b0fd5fb762a92fb70e3a1fb48ea22fb1d43cffaec58acf9dc8960f95093e6f926833ff905cab7f783d16bf7610cd8f72cb833f6819ca5f64e45d9f5feb24ef5aa601df55246cef4d3bca8f4a87c20f3e928d1f31f4ae7f29d48ebf0f52b22f0efa983f0c94cbff0af8180ef5f7cd1ee936416ee5c41c7eda1b045ed438186ec3446d8eb5b6847eab87239ea86bbddea2a57a9
  | 8, 0 => 0x1cca14431cb620801c4f9d401b5837d81b23c1681aea0a4d1ab270b819cec221191da0511795e897165c071915d5932113d5d67113753dcd12dcf80212859ef01203cd3d11f56dd811984aaf113370610fccaf800fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ebc67fb0e0815b50dd52f760d82bce40ce9471e0c773f860c0d30c80a944c7d0a7c280e0a318f1509d68ccf09cffd8208f35af2089092cb0833f08107db97c807c4f17b074f616d074f5184069910f8068a02260611f02b060e483705dedabf053879fc04d9263804c063540455b2390449746d03b7b65302aad2c502364b0c01dbcf08012c952500e490f200e34df100ddf2a3
  | 8, 1 => 0x41bedf3841579f7d4127055141063c8740fbaa51404f1c0b3ff68f7c3f96d4a93f3c68383f2081f13ef803273edf9d383e95daab3dd5d1c13d79f0be3d5b38783d4653de3cecc7523c5a87423b7a38d33a93fdb63a909cad3a5d6d8d39b5888338e13390378e462f375cae6736749073360eea8235758c3a353ad8eb351a71ab34fa3e95343d60ba330fd5ca32f7a62632ebe77731e4c1ee31cd2cc22eaf12402eada9342e4d59812dbc729b2c1b908a2b6edaf12a709c1529c1469029bd37e2299e18fb298a64c92946da2728c93b4a281f543526e82b01254a64ef24ebbc022406283b23771c992337f35b22a83ace227957f71f3737ef1e6c691a1dedaf2f
  | 8, 2 => 0x687be4eb686b79bd6820446d67fd978d670c27f96673a3f3658d4dec653f837664fe0ced63e0daa36379968f632cf89862df2e2261ea5a3f61cbcfb8611f4c9560e2837260b4fdac606bdc575faa0f485f0aed525f0070025efc72495d9313835c4f4d0e5c19f3645c0969285b642e405a9e160e586cdc5d5843cc14582c6ced57071c3856f6dacc56cab36255ca6f1f548865cf547a381d53af9a6d53a138d5536d36bc51e8ca485169f3c25146eedb4ea4dd984ddd2f934d654bd94ceeee9e4b8bd0864b68370a4979bcf2493fdda948729a87475dbbe84732c7a146710d2045f21165455186bb4518904744fac76444bce07c43007ac442a96605426ce242
  | 8, 3 => 0x8d4cfa1f8cf5db518c564a1f8bfe1f158a80765f8a4c211089aaf21e87eccaff878bfb7786ca8c4985096e7584cb225e848e7339847d64f584515c6283f51b8582d244e0800163fe7fd0a08c7f3218677f19460a7df89e587ddf8e827d7af2fe7cd1c3137ba151157b9511f57b71e4607b42f7367b0689127a73dcc578684b4e77e7dc9d77cb5356769239d875835276757c98e974b531aa73f5bfea73d84285737eae2a72973ea3722f1a6071ed8a39712eded37124643070c409cc6ff842d26fe334a96fdfd4706fdeeb236ecbe70b6dbc6b376d9071996c7230226be756ea6be59fe46bdfc9916ba28d866aa615616a43e0666992b6f7696c7d4d68cac957
  | 8, 4 => 0xb074c118af18598aaec60e88ae13f666ad5b52d7ad2b887fac905a35ac03c689ab658904aa913bfaaa8f5ebaaa179779a9873909a9167427a854886da8249728a7d6ccb2a7b6a8d1a787170ba6c36e48a641cd3da595d4a4a570bcdca4c972f6a445f1fca4219285a3bc95ada390573ea31aba40a11191f4a02f27be9f665d639ed6f20d9eb37de09ea809f79e87d3649e6b37349e2ebeaa9d88b8ae9c5f7a039c2db8489c0081ff9980045f99601a5b988a940b96d0746a9676bde995cf9faa95a5e4029501a0859422854893ed392e92e93b1e923e8a8f92271bc39222e77090bdf7528f50254b8f07ff298ed83cbc8ebfc4d98e6174548dbb17a38d619613
  | 8, 5 => 0xcd087d4bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb56f0a8cb4cccc0caff024acaea6e3dcad798a1cacc134fca247a61c9eba3e0c9d63b18c8d4d1d4c7b2b977c749d4ecc6961c3bc65c11b6c5d12534c439c78cc401c7bcc3fbbc62c3c94e1ec319c056c30c1d85c2f82f95c28895cfc2838668c25b793ec23db30dc1c961a3c1a17268c1905420c0b1d38bc0847af0bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be447e4cbe137c31bd343ab3bcb2b5c1bca839f7bc493651bbec2fc5bbe65413bb57e24fb8d96746b8acea46b893fc46b883a0bab87c35b6b873dd03b64c94f2b5f3d32ab54ee1f2b4bc9425b2f317fab1c03c6db1209a82
  | 8, 6 => 0xf6b1a46cf6288c93f60d202bf4ea3e47f4d53b27f3f7ad9df3e99500f3b5d1abf3481209f2d294c6f2d2750bf2721ab8f110d2ecf0fd7c3cf0cb414af09436ceefced22eedd61869ed407379eb937f53ea52f08fe9c11186e9b0e5b2e87f2d23e79942e3e6c5ad87e682d354e5b9d19ce4f1973be2b31bb3e2a438f4e1f7d916e1daa23be18cd7c5e079795be052c65fdf752a01dec9a6b6dd4e61d9dbe4cf51dac79d07da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d714b7dfd70629ebd6d9413cd5785759d3803890d3360f72d2ffd68cd2ef6187d2e7ae7fd2cc32a8d292fa8ed20732cdd170931fd12c9509d0a58c92d0a04b2cd037d80ccf2bfc21
  | 8, 7 => 0xff4ee851ff1600c5fbb07c3ffb7f6cb6fb443382faea3f8cfad91c3efa8ae9a3fa551912f9cf5244f98822def83aaf27
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8a08080000228203141010000045040628203141018a08080000000000000000000000000228202000000000000000800001141018a080c5040400000000000000000000000001141018a0808000022820314101
  | 6, 1 => 0x4504040000114101
  | 7, 0 => 0x508100000800002161020708100000800000121020000000000004204061020000100000400004000020000083840908204000010000100000000000061020000100000400006000020000080000c0000402102
  | 7, 1 => 0xb08100000800000021020000100000800004000000000100000c00002000000000182840800006000020000000000c00004000030000003840804204000030000000000c0000200000
  | 7, 2 => 0x100000800006000020000180000800004000000000180000c0000400003000010000040000200000000000000000000000001000018000010820406102000000000081420400001000002104080000200003
  | 7, 3 => 0x8584080000000003050810084080000600002000000484080000000003000000000080000000001000010184080000400002010810584080000000002000008000080000000001000008000040000600000
  | 7, 4 => 0x708100000800002000010000100000000004000010000000000000004000000000080000c000020000000001008408000040a10200001008408000020000200000058408000020e102000008000040000012102
  | 7, 5 => 0x180000c0000016102000008000000000400000000018384082c204000010000000000424204000020000100000400000000000000101840800004000020000180000c0000000002000010000000000400000
  | 7, 6 => 0x101840800002000030000180000400000000000000000000400002000000000080000c000020e1020000180000800004000000908100000400006000030000000000400004000030308100000c2c20416102
  | 7, 7 => 0x4000000708104840800006000030000000000000004000000000180000000004841020000002840800000000010000183840800000000000000080000c1c20400000010810000040000000001
  | 7, 8 => 0x1800008000021210200000000008000040000203081000000000060e102000018000040000400000000000000040000000002000000000080c20400000000000000000000200001000010000040000406102
  | 7, 9 => 0x184080000684102000008000000000012102000010000000000200001000008000042420400003000008000000000000000000010000040000000001070810000040000600002010810000040000000000
  | 7, 10 => 0xc000000000209081000008000040000242081000008000060e1020000100000c0c2040a102050810000001c204000020000080000800002000010000000000c0420402102000000000080000400001
  | 7, 11 => 0x708100000024204841020000100000000000000020000021040800002000020000100000c000061210200001000008000020000000001828408000040000000000800008000000e1020000100000c0000200002
  | 7, 12 => 0x100000000000000010000004840800004000030b08100000c00006000000000080000400000000000000080000c0000000002000008000080000600003000010000040000400002000000584082c20400000
  | 7, 13 => 0x8000040000200000000010000040000000001090810284080000200002000000000080000006102000000000001420400002000000084080000200001090810000000000202102000010000000000084102
  | 7, 14 => 0x1000008000000000300000000000000060000100000800008000020210200001008408000060000200000000000000060000200001000008000020000200000048408000000a10200001000000000000e102
  | 7, 15 => 0x84080000600001000000000040000000000000010000000000000001000010000040000114101000000000002c20400002000000000040000200000000010000002c20400000010810000001420400002
  | 7, 16 => 0x8000000000000002000008000080000406102000010000000000600002000000000082c204021020000180000800002000030000100000000004121020000080000c000040a102000018000000000200001
  | 7, 17 => 0x4000038a08080000800006000010000002840800004061020000000000400000061020000121040800000000000000180000800000000000108100000c1c2040e102000008000040000600000
  | 7, 18 => 0xc00000000030000000000800000000010000000000000002000010508100000c14204000000000000000400004000020108102840a2820200003000000000040000400002000010000041c20400003
  | 7, 19 => 0x9081058408242040000200001800008000000a102000000000040000600001000010000080000016102000010000000000402102
  | 8, 0 => 0xb0810000040000600003000008000000000400002000008000040000000002000008000081c2040a102000010000080000000002000008000000000600000000000084080000200003000000000080000406102
  | 8, 1 => 0x10000002c20400000000000000080000000003000018000040000600002000018000080000400003000000000040000600001000008000080000200002000010000081c20400001000000000080000000000
  | 8, 2 => 0x100000400004000020000100000c0000400000000010000080000400002000018484081c20400000000018000080000000003000010000002420400002030810000000000200000000018000080000400000
  | 8, 3 => 0x180000c00002000020000003840800000000000000180000400004000010000000000800004000000000080000400004000030308100000c0000000002000000000040000400002000010000080000400002
  | 8, 4 => 0x80000000006000020000102840800006000020000180000c000000e102000000000080000600001030810000040000400001090810000000000200001000010000000000400000000010000000000400003
  | 8, 5 => 0x1000000000040000005081000008042040000200001000008000040210200001000004000000e102000010000080000400000000010484080000400002000010000080000006102000018000080000600002
  | 8, 6 => 0x80000800002000020000000000400002000020000180000000004000000000180000c0000412102000000000040000400000000010000080000600001000018000000000600002000008000001420400003
  | 8, 7 => 0x100000c00004000030000180000c00004000000000080000800000000000000000000800004000010000000000824204161020000100000800004000010b08100000c0000400003000010000080000600003
  | 8, 8 => 0xc00002000010000000000800002000010000080000000004000000000000000800004000020000080000800000000010000100000800000000020108100000c0000000001000018000080000200002
  | 8, 9 => 0x800008000040000000001000008000000a1020000100000c00006000010000100000c2c20402102000010000000000000000000000000000000600000000008000000000600001000010000080000000000
  | 8, 10 => 0x708100000c0000600001000000000040000400000000010184080000000002000012104080000400000000018184080000200001000010000080000400001000000000080000000003000010000080000400002
  | 8, 11 => 0x80000800000000010000100000c04204000020000000000800004000030000000000400004000010000180000800004000000000103840800004000000000100000c00006000010000100000c0000216102
  | 8, 12 => 0x108100000800000121020000100000c000020000200001018408000040000200000800000000020000200001000000000020000200001800008000060000100001000008000060000100001800000000040a102
  | 8, 13 => 0x5081000008000020000300001000008000000000200000800004042040000200001000000000060000300000000008000020000100001000000000060000100001000008000020a1020b0810484080000400001
  | 8, 14 => 0x80000000002161020000100000c0000200001000018000040000200003
  | 9, 0 => 0x80000400002000010000080000400002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 179 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 179 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1442 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 1440 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1442 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440)))))))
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
private theorem z8_928 : ∀ i, 928 ≤ i → i < 936 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 928 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 936 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448))))) (range_split (range_split (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560))) (range_split (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)) (range_split (range_split z8_640 z8_656) (range_split z8_672 z8_688)))) (range_split (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864)) (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 55 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 55 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340281980044870052865995841730527625216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110829__k11_aux

theorem PEqualNP.Outside.V_meta_110829__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281980044870052865995841730527625216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281980044870052865995841730527625216 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110829__k11_aux.upper, PEqualNP.Outside.V_meta_110829__k11_aux.lower⟩
