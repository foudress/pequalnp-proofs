import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131955__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xbb88bb88bb88bb88bb88bb88bb88bb88bb88bb88bb88bb88bb88bb88bb88bb88
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xf3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0f3c0
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaaaaff00aaaaff00aaaaff00aaaaff00aaaaff00aaaaff00aaaaff00aaaaff00
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0f0ff00f0f0ff00f0f0ff00f0f0ff00f0f0ff00f0f0ff00f0f0ff00f0f0ff00
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xfbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8fbc8
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaaaabb88aaaabb88aaaabb88aaaabb88aaaabb88aaaabb88aaaabb88aaaabb88
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x33c033c0f3c0f3c033c033c0f3c0f3c033c033c0f3c0f3c033c033c0f3c0f3c0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffaaff00aaaaff00ffaaff00aaaaff00ffaaff00aaaaff00ffaaff00aaaaff00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff00330000003300ff00330000003300ff00330000003300ff00330000003300
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfafaff00fafaff00fafaff00fafaff00fafaff00fafaff00fafaff00fafaff00
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0f0f3c0f0f0f3c0f0f0f3c0f0f0f3c0f0f0f3c0f0f0f3c0f0f0f3c0f0f0f3c0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfff0ff00f0f0ff00fff0ff00f0f0ff00fff0ff00f0f0ff00fff0ff00f0f0ff00
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfafafbc8fafafbc8fafafbc8fafafbc8fafafbc8fafafbc8fafafbc8fafafbc8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xbbc8bbc8fbc8fbc8bbc8bbc8fbc8fbc8bbc8bbc8fbc8fbc8bbc8bbc8fbc8fbc8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xffaabb88aaaabb88ffaabb88aaaabb88ffaabb88aaaabb88ffaabb88aaaabb88
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfffaff00fafaff00fffaff00fafaff00fffaff00fafaff00fffaff00fafaff00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfff033c0f0f0f3c0fff033c0f0f0f3c0fff033c0f0f0f3c0fff033c0f0f0f3c0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfffabbc8fafafbc8fffabbc8fafafbc8fffabbc8fafafbc8fffabbc8fafafbc8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 8), (1, 3), (1, 9), (2, 3), (10, 8), (10, 11)]
def r1sG : List Nat := [0, 1, 1, 2, 10, 10]
def r2sG : List Nat := [8, 3, 9, 3, 8, 11]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038234249224]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35aae
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

def isoMv_14 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_14 : Lower dom_14 roots_14 goal_14 4 :=
  lower_iso isoMv_14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_25 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

def isoMv_28 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_14

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c, 1, 3)] (by decide +kernel) (by decide +kernel) low_25

namespace S_46
def pairsG : List (Nat × Nat) := [(0, 8), (2, 6), (4, 6), (4, 12), (10, 8), (10, 14), (46, 14), (32, 40), (34, 38), (36, 38), (36, 44), (46, 38), (42, 40), (46, 44)]
def r1sG : List Nat := [0, 2, 4, 4, 10, 10, 46, 32, 34, 36, 36, 46, 42, 46]
def r2sG : List Nat := [8, 6, 6, 12, 8, 14, 14, 40, 38, 38, 44, 38, 40, 44]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [50775875651592]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb11d4b33923136467e874297
  | 4, 0 => 0xffcf8301ff76d4affe2ca5b1f61d6d03ec9d8a3dd9456f18d6ebb3f3d0ddda85cfbe9d3cc60f72c5c35f6814c2e1b495bca0c5ccb0d41f91a42de4389ba572c198bd95d18f6b1d3b8c5e60a97ede6bd87e12e00a7c3520e87bc1298c79d318267757785a73140e85728c303a705335606e7b6fba6a68ec5b662cfb125dd90eeb5a3c1b8f53a1b28f5141b3ea4a21cfc941ba3b36405670ef393cb159371afb2f3677dc1a1a250b581507eaae137976b01320c85e08a8b586089b14a3
  | 5, 0 => 0xff76d4aff007c948dd72ead4d97ab5ead9456f18d2ed3719c59b7b69c44c091ac28cd7a47bc1298c72c78a155fba8dea5ee23c8b528307633ff7bee03ed72c813743dafd3677dc1a1b93d66012a8842b067b17a9
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa8a80000a8a9010000010102a8280000282d5000000550022220000222354000000440282800002828444400004444
  | 0, 1 => 0xa0000000a00001540000015682800000000444400000000a2a20000a2a214140000141400000002aaad55500000000
  | 0, 2 => 0xaaaa000022220000000141400000000222255000000000088000000880155540000015682000002820555000005550
  | 0, 3 => 0xa0a000008081010000000002220000022200000000055002a2a00002a2b555400001416aa200002aa2040400000404
  | 0, 4 => 0x1555400015402aaa80002222555500005050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x510030810cc20403
  | 4, 0, 0 => 0x1010164101015411404342044c642010ce448100e410d006420444042103c0420100e4101343410030a42042c34204183410028942041c64
  | 4, 0, 1 => 0x654040410030642040ca4100189420401b45c4043468400a420400a4114006404d00e42190534101303420018e420401845c404041010c94
  | 4, 0, 2 => 0x2042c0420400642047c0411400a420028e4204043410019e4484040404030e46840404040389420405d410d00a450100e410101c4
  | 5, 0, 0 => 0x2041c1014020404042191010148101006500810029084040405888101014010100c400404025001140404204040296120404050080403908101013580810101401013404
  | 5, 0, 1 => 0x204006420404f0148101003520404039402040434
  | 6, 0, 0 => 0x2040404
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfdfa840e7cf8701a37840b933972
  | 0, 1 => 0xa10078fb903940bb351b300fffc0
  | 0, 2 => 0xff3400c00cb840e1c3fcfa103e7c
  | 0, 3 => 0xb902840e1c00305effff3e5c9132
  | 0, 4 => 0x3ff0ffcbfcc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbdb8b66d2474f9d267499bdb8b66
  | 0, 1 => 0x91a0b06bc00b00fffd09101fff80
  | 0, 2 => 0xfe6406e019b4800183f86bdbbfff
  | 0, 3 => 0xbd98b002d98079d267f91fffc000
  | 0, 4 => 0x3ff9ff9bfee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1f20c73d016351dcc5d2063cb0f821dc6fcba7ec59b7b69ad27e4519d105aad90721d766e10ea065ee23c8b5431dbea528307633ff7bee03713f79126c04d270d54b179067b17a9
  | 5, 0 => 0xba375f73add82a4b9b4ce1c861d03a91
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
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

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303030300000000, 24, 56)] (by decide +kernel) (by decide +kernel) low_25

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 8), (10, 8), (24, 8), (24, 56), (26, 58), (32, 40), (42, 40), (42, 58), (48, 56), (50, 58)]
def r1sG : List Nat := [0, 10, 24, 24, 26, 32, 42, 42, 48, 50]
def r2sG : List Nat := [8, 8, 8, 56, 58, 40, 40, 58, 56, 58]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [28699408205832]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf831c37ad2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe398ffe90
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_30 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_60 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_46

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 8), (1, 3), (1, 9), (1, 17), (2, 3), (10, 8), (24, 8), (10, 11), (16, 17), (18, 19), (24, 25), (24, 56), (26, 27), (26, 58), (32, 40), (33, 35), (33, 41), (33, 49), (34, 35), (42, 40), (42, 43), (42, 58), (48, 49), (48, 56), (50, 51), (50, 58)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 10, 24, 10, 16, 18, 24, 24, 26, 26, 32, 33, 33, 33, 34, 42, 42, 42, 48, 48, 50, 50]
def r2sG : List Nat := [8, 3, 9, 17, 3, 8, 8, 11, 17, 19, 25, 56, 27, 58, 40, 35, 41, 49, 35, 40, 43, 58, 49, 56, 51, 58]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [28699408205832]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9113e543
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f00f0f0f0f00000000f0f00000f0f0000c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a00f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x47515
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0f383ffc000f00fd033c32b000e003bc7c31f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xae5f397ffe800f88fc2334b29255e5e7946831a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe4fac21bcf7e460ec7c13f32bc079af2a1841c5a9545ce886ecbae435bafac8c0f0260ba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2215c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 16, 17)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 8), (2, 6), (4, 6), (4, 12), (4, 20), (10, 8), (24, 8), (10, 14), (46, 14), (16, 20), (18, 22), (24, 28), (24, 56), (26, 30), (26, 58), (32, 40), (34, 38), (36, 38), (36, 44), (36, 52), (46, 38), (42, 40), (42, 58), (46, 44), (46, 62), (48, 52), (48, 56), (50, 54), (50, 58)]
def r1sG : List Nat := [0, 2, 4, 4, 4, 10, 24, 10, 46, 16, 18, 24, 24, 26, 26, 32, 34, 36, 36, 36, 46, 42, 42, 46, 46, 48, 48, 50, 50]
def r2sG : List Nat := [8, 6, 6, 12, 20, 8, 8, 14, 14, 20, 22, 28, 56, 30, 58, 40, 38, 38, 44, 52, 38, 40, 58, 44, 62, 52, 56, 54, 58]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [50775875651592]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 5
  | 5 => 66
  | 6 => 123
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe547489bdead96cb680b02a75bec6a5a4d525344
  | 5, 0 => 0xf8d96105f6afbe03f5d37905effb36dbe92639b5e849c584e7033ddae4bf2d89de9797cfdc2a4051d3e79bd6d318a8b1c938923dc868acb8c8339ab7c574222abac42631b94fd1d9b94478c8b4a2ecf4b1caadcdac6df98da5f7b5279f31745499c4c6fa990929c9968e5c79927423bb9070b0a289a477897e7c88e17d908d537ca3badf763693696fec06cc62d5736962c562405ce287be5a386222596cacad5815664757cb001855d155f64df819c048e2ca9848b25dcc483da96c482203a64719ce5f459fb6ea420539b536864a973516ae5734e58cba32fafaa62def369128e1c41022dcd63a1eb82cc01308fd040c7e64e603f1dc75038ba2ac01ce68ed
  | 5, 1 => 0xff328e7bfb2b10e0
  | 6, 0 => 0x90cb0ee88f166cc68c26b56e8b32a04a893272f186fa538286b9d33084de9fd17db383d374685c7d6fec06cc6cd73de56787a0be67852a3066a7adb465eb5323650554025cb7dc245c4358d95a555809582b078f5520dbb9547c4b6f546878094d54d3a94c93db9b4c8498174bd84eaf4a70dfc0482ccf6f46c3f18243f6759242a4d7b0420539b541782dc63f2ed2b23c2f2c4e3b0dd7453a7cbc833a74bea936fc7e4e36864a972e5c8bc22d8b32a729eee8cc28e1c410244abdba22dd9ca42051a90c1539161d15384fb30fcbd32f0f9f7bc20d603d620d4f12330b5e997d0b281df30838bf6e0717cd5806c6225405ae739b040787cf01dd37550043396a
  | 6, 1 => 0xfdfd34e7fd38dddbfc7971e2fc0dce55fbc51578fafa2682f8cb3ae5f64d55eef4d7710ff34d38eef1e2ab49f18e07f4f115197ff03a920ced2bffb1eaeccef4ead57825e718df22e1bd88b2df8881bcdf503134db726faad9d1d6f1d88a11b3d70f1a9dd6177c6fd49b80c5d4191629d0f31148d0c273b1ce85b9caccb0eb11c79a7315c643154fc6330426bea2891abe66fc16bd4a6355bcda4e93b9d7929eb6cffbabb6ae9b28b28a5633ae1cb33dac1fffb2abab4b52a90d58d0a90a14a1a503cea2a48f84a6a3a241369ec973069eb9aac29e8d53559c0957f79ac66fc398532ea09409aec9915cd877
  | 7, 0 => 0xf9219bcdf438b0ceef945754c872f5e8b9f5ec8eb88e7d9fb0c2758fa92b7524a4e5cfac9e7b792b616ad6cd5f32b75e4a8681083ee011903460b32e2957f7c720b8053b1a3d9d9112ad228502274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a00a0a0a0b1045104510451046aaaaaaa800000005005500550055005aaaa0000aaaa000154015400015401568282828282828284444444444444444
  | 0, 1 => 0xaa00aa000000000001540154015401560202020202020200101010101010101222222222222222200000001540154020a0a0a0a0a0a0a0d500550055005500
  | 0, 2 => 0xa000a000a000b5555555554015402aaaaaaa802a802a8055005555555555aaaaaaaa202020215555555401100110282828282828282d550555050505050
  | 0, 3 => 0xaaa0aaa00000000155115510000000000000000002a802ad555000555550005aa88aa88aa88aa8955415541554155422202220222022205000500050005000
  | 0, 4 => 0xaaaaaaaa00a000a15555555400140016aaaaaaaa22222224444444400000000880088008800880000000001555555548880888088808885505550505050505
  | 0, 5 => 0xaa00aa00000001515151515151515000000002aa22aa20044004400440044aaaaaaaa002200231155115511551156222a222a222a2228011001100110011
  | 0, 6 => 0xaaa0aaa141554155415541540280028002800285500550050005000aaaa0088aaaa008941414140000000000000000028282828005000505050505
  | 0, 7 => 0xaaaaaaaaaa88aa8955415541540154002800280028002800505050500000000aaa8aaa8aaa8aaa95555555551515152a002a002a002a005555555550505050
  | 0, 8 => 0xa888a888a888a8884040404040404042aaaaaaaa80028000000000050505050aa80aa80aa80aa8155555555554155402020202020202021100110011001100
  | 0, 9 => 0x15151515141414142a282a282a282a285544554455005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa0c4094062038040a0c08640a0c200406080804
  | 5, 0, 0 => 0xa7040100a0cd8f0045418f02007295060400e5066879800a14188324542833000ba96063c01152a0c40100a0c0802839498310045a92060400e5062001114a0c80f0039428310346283100458a5
  | 5, 0, 1 => 0x63c08050a9c1810039418802005283103c5915060088e44a981880201528302907285066d1915060458e44a141880285419f02007283402078050668f9800a1418b2239419e10008a831e0401d5
  | 5, 0, 2 => 0x2a0c40116a0cf010039419a30011295060402f5062001128a141ae1a394283026472850668c0b506200805aa1419a3065428302a962ab062008050a0c0a350a0c7815401428310054a83020070a5
  | 5, 0, 3 => 0xa0db006aa1419a68014a831e040283103c03054a0c42422a1598100394188164512833e200115063c0111ca141900039418f022c7295060088e5062190062a54181163942831001829506200115
  | 5, 0, 4 => 0x1c036400728310040375
  | 6, 0, 0 => 0xa0c09800398a8506200806000c40100515c05060400e64a141810039818802007226001419a3001428376200806066840100898188020110a6064040f0201828302c800e674141880201828336200a360a0c0804639828310e40806
  | 6, 0, 1 => 0x2c14188022d80031e0400e50a0c40022899f85062008060a0df0802018005062059150a0c40100f581881e04c0060a0c0801a398015060400e50a0c7810039828310008bc6700c40f02018015062008050a0c0801cd58a85060400e6
  | 6, 0, 2 => 0xa0cd8800458b03100402260a0c40100298283362008b60a0c0801639800310008a250a0cd08300182836c0400e62c141880045802506200a450a0d7010039828310045916000c401168940033e2008050a0c43602019c0506684006
  | 6, 0, 3 => 0xa0c4004645a105062008060a0c4004845828310008c1606207810039819a103c08060a0c40117018283100401762a0c4010039819b10040226000c40100294283340400e60a0c4010075819b3c20080606207ae0201818802008a26
  | 6, 0, 4 => 0x700c40100898005060458e5000cf0802014003363c08050a0c40154018283862008060a0c401302d8283100400c600141885c355c05062001164a1418800458283100402860668f8802018005062009957014188022d8016063c0805
  | 6, 0, 5 => 0xa0c40117198003103c01150a0c42e022d8005064040058a1418802018283020088e6000c40f022d400302007225062009800898b05060400e60a0c40f00458005066c0a35062008045118005060088e50a0c0aa0039828302007226
  | 6, 0, 6 => 0xe018864014283342008b6066c40f02018283020072f60a0cd08026581885c0402260a0c400164581881e0401160a0e40802018283202008060a0c42e00458283100403162c0c40f0201828310008bd60a0cd8100398283111c0806
  | 6, 0, 7 => 0x283100088e60a0c08048398283112808060a0c43402018283342001160a0c0801cb19c0310040246000c8081e014283100404060a0c4011639828311240806
  | 7, 0, 0 => 0xc40100894b0506200806001418800454283100402260014188022d4283100400e60a0cd0802018283100400b60a0c42e02018003103c08050a0c40100358283103c08060014181003942831004c00670141880201928506200806
  | 7, 0, 1 => 0x283100590060a0c401008d8283100402460a0cd880201828310040116
  | 8, 0, 0 => 0x506200805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf3ff19ffb8ef7fff0201f918703f003f2007c01c7c33c02399f165a2
  | 0, 1 => 0xf80080783e187c32002006009a413074d2e8001e380f2136821f079e0
  | 0, 2 => 0xf00c301ffffe783fff0e3fe0ffefffffc08e7ffe140bcc3fdc61fe011c
  | 0, 3 => 0xff008067c404000000c3fe01fe43cf8bef107f9e7f03e0c3401900100
  | 0, 4 => 0xfffc08e7ffe1c0ffffcb459f101000f830d00001fbfc01c30b9ff1ffe3
  | 0, 5 => 0xf07c00067fd96f8000f9c58010402fffc18effff9efffe3cf4660e821d
  | 0, 6 => 0x3c7e7e7e1c7c01c00381f00100f00bf2106780400000fdc7e01fee3
  | 0, 7 => 0xffffef107f9e7800c0f1c1e618000cffbeff7fff96f83e0c341fff811c
  | 0, 8 => 0xcf8b2d100380073fff0200000001c0f83cf07fffe7f30c2c9440001840
  | 0, 9 => 0x67fc04703fcc3799f179e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5cf8030cd218e43fffa0001842988fa43f085793585973e5f3d9536586
  | 0, 1 => 0xaf26800286c18592264b0c42090613564d3c8000a7a5a676bcf5e4f9e9
  | 0, 2 => 0x7fffe7a7fffac2ca1b2ffffffed0c7fff501a8c1a0c3fffff9e
  | 0, 3 => 0xfffe80077df40000000c2df487e10efbfef7ffffffff2a6cb0c1842988
  | 0, 4 => 0xfffeb0b7fff4003fffeb0d95340008a030c00000bffcd5934f35e4d061
  | 0, 5 => 0x50d80006f7dbe780005bde8130406fffe9086d6d9e5b2a6cb0c2080210
  | 0, 6 => 0x17ffae7cbe794360c2d5e4f988fadbf0b2e7c000000000c20000061
  | 0, 7 => 0xffffef7ffffe7a68c1a0c3460d000ffffffffffffe7a388d311fffff9e
  | 0, 8 => 0xcebb6c70a302863ffff3100002f9eefbfef7fffffffe08080004a49869
  | 0, 9 => 0x6f7dbe7b7bedf3ddf7f9e9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 75 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 75 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 75 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 75 then wireAt i else 0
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
  | 5 => 140
  | 6 => 235
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6c3885df6af9fb906ac8e4b768cfb5286754361860681beb5d3a2cd05bec82db580b67545350812553497b3752b858725295a8db51cc0cbf514bd8034e4f5b494be203cb4abed99b4a2dee0b482ccf6f47c0968d44489535439f5f5040bf71083f7df2123f6de0e93d8dad733cddbbc13aefbaf13885561236152b5634e406453460b32e316304a6300ad86e3007a5522cf08da32b9149c826307d9c25fd771925caf8572569b40e255adc7524e62815233f3a98224835931fc9359a1ebc4ac51db558461cc98f361a3d9d9119eac4f018044fc916544bea1618088315384fb313b4ace2118e0b630c99170a0c463e690af02e840a97b53a0a19722f05303a4a
  | 5, 1 => 0xd9b1d047d7a932b2d724f273d571d3f7d530cd1bd4f2824dd3e6e705ceb6ec80ce85b9cace5bb87cc6910f2ac5ceb85ec5891970c529a807c498b253c3abbc83c37c78a7c167ac32c022e4a4c01acac4bccf93f1bb401678b88e7d9fb69c0e3db4578ba1b448b408b1ea3423afc1275aabab4b52a9977e7fa92b7524a90d58d0a71ab1d4a47e3339a21ca0d39e7b792b9a347604996b274d98532ea0929499b4902ee17e8f1df8f58f0fc5ab8e732c768c71d32989e4f555895e04bb89216adb882fb80f8689eef6863e8df1859e318a83706a15829fc5f67fbaf07a7a7b205f79fafc40750af48174c152d073a99fef723474fc6f8832b16ee2a9f66eca3d30
  | 5, 2 => 0xf89cca0cf64d55eef0cd18e7f0b38c8ceb0d24ade926e38fe4a1eab7e4537499e3de8d89e0ebe6d1dd5d5476da0f3190
  | 6, 0 => 0x41add2ab41198cc140d4c2e94082b7d03ea55e613b4d48c638eb2da8389af75a36c831cd364db46035c232b43484217c3430462c33f562683330c95131c95a622deafb612d4f1bbe2bcc839029fd525229e206dc29c2915f29573de429186e5427dd5e9b26d2e27b25351936226651e722448be920e937f11f7c0f2b1e20ac6f1e19899d1dec13431c004cf21b56082419b565d91943b97d17c52d8717b655ee175bf37816a6373313afef9c1355d8d1133c174a12a1467012461eb011b6feb811327c0e106662df0fda308c0f0569e00df60a700de22c090cbc72200c99170a0b12039908ce59ae07715fa304ef2b30041c7f9402587f5e018fa1c0005183e9
  | 6, 1 => 0x8b03fdee8ac78e468973a603884a4a058730977f87271ee18659eb508634cdb6861b12ef85fd3e0484dfda798239f0c3818518768176b9757deca0477db42a847d1800dc7b62296b7b4d420b7b35d1fe7aa9ae6b7a55ad69725c7890724e1d2c723d3aa8719696316db4f8616d738d916d4e52e86a90c1b568e5567068cf3417684a53f467f6157266a0421165007d2a64ec89ae6314e4ea6304fc68616ad6cd5e0f38715dce554d5a72549f586bdc58581a250b558e0723528e1145511f93eb4e0866dc4ce1e6e64b4bde274ad47ae34aa6d13a4a8681084a7d49104822e58747fdffd54563143145093d4044cf5126445e367d429731b74236b40842007438
  | 6, 2 => 0xcb100c80ca0de3f7c9da9c6bc62e3ea9c5ea55e1c3d03564c3c15dcbc17fe893bc7c23c6bb3a59e8b9f5ec8eb90b1695b89ae6efb81aee53b6cb362eb378d4a3b29a675cb1bcfd2fafb786ceaf93ea70af3f809fadf05bd0ad9b8ff1ad39bea2ac1b3a35abd77041a9ad1fc7a962e3a7a921514da5170262a4eaa3e3a4e5cfaca403bdbda292d48aa1bc92ada16944b8a02e17639f91547c9e144f3c9d5a66e79bf2f7f89b89bde99aa3662799ffdb2c99f2e1fe99ac4388988dc7ea98029d5f979de81295b3f9e79564aadd9560467f9426efe893dd575c93787a5490f8d48d8f69c98f8f4fdf338efe3bb08d99ad0a8c8fef7d8c7b4dc38c218fa68be7ff48
  | 6, 3 => 0xff679edafda217eaf8ea366bf89ee378f70f6671f67be79df66b0519f6119cdef55f493df5584717eff19a92eea04230ed559ffbea4e3e79e84d7c5fe7de3c41e797c824e707fc9ee58bc701e55f6f94e3fe4f6be36f554fe3289260e2a4a7fbe106bd8ae02c2911df87792adec720cedde55a01dd689e26dc8f015fdc861626dc5800a5dc4a21ccdaa5b390da3f6721d86d9421d7c1ea25d79d2b27d5cacec8d54d5e5cd2f8d1adccad6bd0
  | 7, 0 => 0xfd6d7d12effd9163e96adfead1229a47a21300479c08994085d3f3cd8159b5297d2307bf4a759e841a38d8140c99170a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x609804008503880024641000080e2004290840085018800040310021402200629884009003880190031000180e20040900400000000040c05100414c820000000008c8028800040510034081200409904000000000da0429000280e200208804010021480000000003440a20042990400c9320800000000132002200
  | 1 => 0x841000018a200003044000040080000c410000102200003004000042880000c91000008220000018400000708000002100000802000032040000050802140a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3924500493c204e34c28b2890412041c60410461440c2040
  | 5, 1 => 0x3ca5ca28a28a4960500523d540a54140a0120082812944c1
  | 5, 2 => 0x28111c45249d49e31d2ca71229b14a292681658090050185
  | 5, 3 => 0x41204a05728105429f2412dc3c904a3ce20155940404850a
  | 5, 4 => 0x75081b3562816ce3ca
  | 6, 0 => 0x3e62a49a58a404f48590a48f88516484f8c58413cf88f061
  | 6, 1 => 0xaea14f98a066292a413e49a59254a894a0658458a69c14a5
  | 6, 2 => 0x453c148a92104589284a14a967152b244ac9682a14a93e2
  | 6, 3 => 0x2a1925b52bc14a69a215214196f92e4a2b0a88f9ad94a4aa
  | 6, 4 => 0x3e392e2a98a69412a68811413cf2a5a0a8414a48529b0070
  | 6, 5 => 0x3cf8a53e29054929814a79a32a284f3ca8af92b8658818a5
  | 6, 6 => 0x4924a69859afbab845052041841929b24aa10692ad14aa81
  | 6, 7 => 0x58624a12a5c233ca
  | 7, 0 => 0x145145145145145145
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 4 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 66 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 66 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 123 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 123 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 8), (1, 3), (1, 9), (1, 17), (2, 3), (2, 6), (4, 6), (4, 12), (4, 20), (5, 7), (5, 13), (5, 21), (10, 8), (24, 8), (10, 11), (10, 14), (46, 14), (16, 17), (16, 20), (18, 19), (18, 22), (24, 25), (24, 28), (24, 56), (26, 27), (26, 30), (26, 58), (32, 40), (33, 35), (33, 41), (33, 49), (34, 35), (34, 38), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (46, 38), (42, 40), (42, 43), (42, 58), (46, 44), (46, 47), (46, 62), (48, 49), (48, 52), (48, 56), (50, 51), (50, 54), (50, 58)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 10, 24, 10, 10, 46, 16, 16, 18, 18, 24, 24, 24, 26, 26, 26, 32, 33, 33, 33, 34, 34, 36, 36, 36, 37, 37, 37, 46, 42, 42, 42, 46, 46, 46, 48, 48, 48, 50, 50, 50]
def r2sG : List Nat := [8, 3, 9, 17, 3, 6, 6, 12, 20, 7, 13, 21, 8, 8, 11, 14, 14, 17, 20, 19, 22, 25, 28, 56, 27, 30, 58, 40, 35, 41, 49, 35, 38, 38, 44, 52, 39, 45, 53, 38, 40, 43, 58, 44, 47, 62, 49, 52, 56, 51, 54, 58]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [50775875651592]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 98
  | 6 => 860
  | 7 => 1560
  | 8 => 454
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd928cc956ea6e06a
  | 5, 0 => 0xaad6bf24aa3fea27a399c6b4a22682d79929b0f6943d61288f8b6c6f8ecd23598cb7e8048b46e7a2889f514688606f9881a8d37d8115463f80d30faa807f2e647f5721697f093b057e2718977bb7267b6eb321426cb868aa6977b0b564c973df61433828613141b759d7abec57eab8d7555371ef54bf32b2534e837451b3770149f66a7c46302f6945afaafe44e5f3d143f71d2a4191d0623c2e3fba3bb8627239833918377c4b0133d9ae813320958e3123a61f30bc812b2fa5bdb128d7f3c024de996623c944e9217db4a41f1750301e29b8181bc944ad199ef9ef180855c316925ef114ea21fd0afa756c08d7e04707ede7d1078cefa901efa0ea00df2f26
  | 5, 1 => 0xfcd04228f8dccd6ef7906f7af1ce14c3ed408101ebd126cfe6615e51e5e1719be438110ae1ce100fe0f6c5f2dee8d0d8da4f1c9bd95f82d0d92719d6d526f6a7d2007e2bcde67185c8c7775ec4035024bd55e705bc5daed7bbfec185ba346190b9cfab4eb7f1f964b6b3421fb3454c63b2094f22b1751c2db04b6d21b0319729afd53be6addfe515
  | 6, 0 => 0x133523f81323c98212faf3b412daa16f12a8bcce11f5d01311f1a9ab11274d2310e7a86710d20559104e48c50ff6c5e80fb28dd10f46a7b50f311da90f092dd00efd143c0ee6955f0e7b274c0e7567050e1079a70cf5da2f0ca3b5de0c62855f0bd83bfb0ba24a020ae77f360ae3b0660ae279150abd53d00a57ffc10a1b62fe0a0a19df09d8efbc09d5ab84095e84ee09429c3909141e6f08ec02b808635ee108265c8d07a15c9e0792cf5407294c5e0715540106ec36c206c27f8c06bb058c063e8fe505915fd90539ecd50524616004cef88a04b872f004ab5bb50498a6dd040bf59903067c4b02911c0a025a9599024456a4023e14c500f7d2a500bf18a7
  | 6, 1 => 0x26a892602688c711267af52c2677482225c887c4259d9ae0254f633224cbee1424c4a2c624bfbde4248a625e241a1c8a2402d8e523b9f4492384a0232348d71f23369bc0230caaff22ce41002293695e2272e824226b03a022649c5e222c8e5721cb7f7c2195a08c205a95701fbe65101faa53541fa465b81f82c3c41f2c61431f20a58b1f17b8491ee756a81deea9611ca6eed41bdb83b01bb66fb51b88ff9d1b06b56a1a6e78b819dd72a919b77579186331471846ce7d184144a1182580d817ace86d177c24c6177170ee173fcca616af240916aa730516925c4e16890e5c1653bfc415d769f61530f30e15168ef71433a44913bc49b213ba7a12139e1aa7
  | 6, 2 => 0x3bd37f5f3b394c9c3b2afc9d3ac12caf3a50c89e3a2f063939aa4f6c39a8763f383a77d1383941f2381aa4aa37aeca8137a5b4b437a5a486377d550c377c4b0136f989a936a8270e367c0500364fd84c35ba75eb3508df4734e75fe0345baf3b34428f673422d9473390e8573362346832fc7e7c329039f6327ae4c032670e5b322a0c073178ee7e305a78f62fa3d1842fa3b1842f89a8812f8096512ed2a8042ebc226a2e9c56572ddf97e42dd139c52cc342782c8cef2e2bf875492bedc5d12b7540f52b5c24492b2b37862adb424c29050fa028b80379285b7d98285365fa27add7e8278941ed27731cee275b92052715f16826f234c626e6075e26c2811a
  | 6, 3 => 0x4c684bd84bf903914bc9405a4ba9d3944b79c6204ae701da4ac1eb5a4a4d55594a3f336149fd00b749ae02ce4986733e48eb062248e58c7a48b89e414881c4db487a798d487169da4802432546c4c7b7463b06884607132545ef580545db778745d842c7457a8313454a3712451a7cea450fcf40449e43aa43fb581c43d2978843d0192d43ccdfed43cae02b43aebfc6435ca4fb42e2380a424b102241e6cd9641730c30416bc0e24163b70941437c20412982ce40be460c40608d3b401e61a03ffd5c943fe6abb53fdd0eb23f3297283f27a1e03ed70c713ebf5c103ebdbff53e0f30ba3db4ec083d99a5313cde50e93ccb2b353c4e8c133c1b71bc3bd59e55
  | 6, 4 => 0x6082bf2d6062430f605387c65fd2e99f5f5c80d45f4b2bb75edfae3a5e327e2e5e2781395dea9a3c5d8e50585d251a035ca549e45ca0b8405c93e9705c2eed465bc2c77c5b79ac535acc306f5a7907335a5c0a245a40fc1e5a02e0a759a780fe59851f155902ed465883ea505876da11580ce874577e281557180b2f562ef99a5612059956034d9f55c01473559eb514555fd3c355000bce54ffd9b9543154da5421ee4053b7ed0253a42cae535f91495354b1c052d24f3552887ecb525f2d125242b7f5520d888251b3770151b18762519890625147a847504aa24b501403704eeacd1e4ede262a4e7957324e1dcc044dc98a5c4db524ef4d3a4b3a4cf28a79
  | 6, 5 => 0x6f4de68c6ee8b1026e7403406e3412e76dfb5b3b6dcb96cf6db742606d50cf2f6d36bf876d3049b76d2046926d1854d66c5e9d666bf9dda16bcc255d6ac4ea206aba7bd46a0d4c996a010c0e6919a2166914e03c68c30b8a686756716813ab776758ce566747e8e867377d8e66cedaaf66c467c266c2059e6665aa5b661f21366603ca2065824d5565727670656b2b226503497a64f952e7649e3bec6488e0e9647e4f5963adfee6637dd5906370238c63628ccd635e23ba62e224a462de11fd62d8cb5d62d38a92623e274b61da81d361d91fd661cb64ce6186cf606184e205617e3c3f616ac2cf6151d567613d265960efd20760b2cfb360abd6886088fdb2
  | 6, 6 => 0x88db829f88263da48763d5ad875d8dfa8746ee6487347efa86365ac0856a29a6855998d284f9d9598461ad4f8444ab9884095e8d83c49660838bece08373fc2c83319e9b82b042a0828799ca8272df2481ea047c81aeace18181d78f809983fe80551d027fa6d8737fa2648e7f8e7b3e7f405c637e64b1e87e5f3bc97dcb6a407dbb9c7c7d56143e7d52f4a47d3a182f7cfaa5e27c1ca9cc7bf11d917bb7267b7ba061757b9dd0b07b40b9687ace9f55791d3d757739f78677366acc761edcfd760b20f275ccefd47576c4be75547ea27452eaad7408bcc4736eaa5972facf5f71e23e7071d3a2cb71a6f7d57110921f704cef9f6ff3077f6feee1176f793060
  | 6, 7 => 0x9b0122649ac9244d9948dc3a989f4bee9837c2619833b3129802477797aba2fb974349d19733f93196d95d4b9620cdb994c97a9c949f163794793c6c943a6bc3942aa91b93cd98dc93a4b7de939b4f199391693f9305c1c792fcc8ac92c48afd92705f6692452ed992175af191e25f7891db2e50903bfae08f7625ea8f3fca548f2c92718ee932258ec454608eaa24fc8eaa24538e953daa8e8c90638e46e9118e2e0c0b8dfc68998de0fb728d81850a8d4d94e98cdc7ad78cb044e58c95ff338c810a2e8c78e2518be4ed6f8bdccf508b8a7eda8b8551708b474e318b40d5d38b30229c8a28818c8a2717598a10f82789d69919898d05a08989ed488954f41b
  | 6, 8 => 0xacad79afac768e9eac1e2b92ac1d4406abf2ec2cabcbd8b1abb25c5bab6d51c0ab23472dab0731fdaa7a0925aa3fea27aa1999e5aa0499f4a9a37780a989727fa98398f3a96993e6a9440bdda882e42fa8319cf6a759c3b8a726a547a6dc3950a6b841c8a67db735a67b8ad8a65948dca63d7091a5f83be0a5f695d2a5c1ad00a5a410efa54468e2a537ae56a4f182c7a4ef3c19a4a694ffa45d5e2da4548742a4000126a3dd424ea3c5c7bea236a9dca219dcb6a1c51ec1a10e7a12a0fa1022a064adc1a00ed06c9fd9d1899f5760bc9f36a4059f2eb7e69e3a0efa9e28f5ab9de9c7569d30def79d132a089d0e682e9c2591f09be5edea9ba24f159b24b701
  | 6, 9 => 0xbd553683bd007826bcfd5dbcbcd131e9bcb5ee88bc8a1bd1bc740ee0bc48b084bc460cb5bc0a48b6bbed9928bba73123bb5a982ebb2fd68cbadd6ab4bacc42f9ba3faa5aba346190ba295d2eb95ec9e6b94cf4ddb8ece19fb8add3cdb8a03c6cb8001813b7f0428ab7747781b7318030b7172fa1b6948d3fb6526f58b533d216b518acaab4e178b0b4dee07db4d96112b4b42d83b42c3106b360b09db32bfcb1b3096afcb278d09ab25605efb24d5a0cb1f98e7cb1e2f2b3b1497049b1463453b1382e74b1105d76b0e189dfb09dde73b092519eaff2a2f1afced237afcd0887af5d484caf543c18af4055a1aefd88d3ae98a90eae4283f3ae3b3197ad8c6fe0
  | 6, 10 => 0xd07069b6d02f6864d01f4ecccfd728e6cf683322cecc3dd5ce98c438ce5a5944cddf4c90cdb755c7cd830333cca45cb8cc3a5956cc1d8c30cbfdef38cbcb90afcbcb5cb3cbc8ce3bcb16fcb1cae9fc62ca6eb196ca685d3bca34ec83c9dd8103c943a257c920ba2ec8d1b90fc8882596c87dbdc0c8597a77c7bf47b4c7a4b10ac75974f2c716d982c71217a8c6c41291c663a078c5bcbcddc5615727c528667bc4eff10dc4ccd3c7c42f56ebc3c4a733c36c3c6dc32e2226c29ccb59c2285febc20c70eec1ce8be2c1b1abbfc150597fc0fd80ebc0edc441c0acfb09c07085d2c067196bc037e7b6bfada45bbf8eb4d8bf572015be832b61be1d5e1ebde8c3c1
  | 6, 11 => 0xe2493e23e22d262ae210c6dce20a0008e1749da7e0b558c8e0b33483e017b384e0066a65dffbd8d5df462a45df0e40bddefd2283dee5282ade1a911bde031007dde60bf8dd97496add864c7fdd580b4fdd4cb873dd467f02dcf47b25dcc02595dcb75612dc59b569dc29181adb8db05fdb382d48da941f08d9a47bd8d982503dd95363cdd916b235d8de4abdd8aba81cd881c8a2d856e61fd840a72ad7cccf89d78488d0d72803ced708d53cd6b12929d65e77cfd5f69ba6d5e28764d5921377d5910ca2d571013ad4ee053bd47db89fd4701a29d42cd49bd38d21f9d325338bd2a973e1d259b322d244139cd1f6193ad1c5f4e6d1ac8316d169122dd07d516c
  | 6, 12 => 0xf6ca0f01f6296e59f6019eb2f5a0b63ef55cc843f54d8444f52b20adf524d58ef3f9334cf3cf21eaf3b44ff6f3b12a27f3559773f2cf6355f2beae2ff1deb6d0f1d7d436f1b2c03bf1894492f162538cf0e113eaf0209498efd0fc94ef7ea502ef33a0c5eec80053eeb932cded4df83aed408101ed31d1a0ed2150faed10e6fdece83e27ecab748fec78e6d3ec58e4b7ec1b222deb9cda82eaccb049ea389ac9e9e4c2ebe9d85c56e9d2dd78e8e16311e8c86e06e86fec57e7f60c43e7a6d6ebe6fc12ede6d12609e68dcb4be64c5ffee64a994be60b1a2de5aae09de578d72be5338606e50535b1e4e2e5e5e4adcd8ee3bdf79ee3bc95c2e3311f07e2db15ee
  | 6, 13 => 0xff95c2f1ff80ca77ff5ef257feffba94fe7b083cfe3a7eccfdcfc8eefd859273fc7745b2fc7398a8fc401973fbf4b7d8fbe3fa4cfbb8e150fb0c04bafac0f34cfa4fad11fa373097f9c5dbf9f9b644cff99e4feef907846af8a9b110f8675426f828deddf80d7718f7be2035f7629c57
  | 7, 0 => 0xbd00f4f0bb25d320b87a54f0b7770420b1cf0520ad79ab60acc9fe20ab113b20a92e5090a5362330a3643350a35091a09f7460b09e5203509897a5809864c26095e84ee0918ed400903c15308fc76050828fed707f341540798ef0d07479dc4071ebcc6070b6e2706a471e50690e69f0672c3e8064c071e063c79fb060a10d405e0f05005b2eac505a7c76305a60b08058b24640560aa72053be41f04fa6d9d04e3ea0204cef88a04c05c350451cc9a03f5a31803dc30aa03c4280903643482036355ec034f280402f02ad202a697590244bc38023e59480229742c020a3495020181a201766d81012d94cb01189fc600af5a5c001c45a10010041b0001bf79
  | 7, 1 => 0x16e3f63b16b303a41681c0691674e95d1656f99b15befc29156f27221525de6914d1b9a3140984d7140467c513fda56313eef65413e81e5613c64d7e13b13c8e138b29e3137f72bf133bd6551332ca0112c08b4312a8bcce129e49aa1293ecd8128628ed1268a31c11a2fa931159d12b11514c7711428062112ec5f510d12bc4108d2ef010886d161082e40b107eac711079dc011048e8a5103915951037ef7310200e991008ac790fe2f5fd0fcc143d0f9f8c4e0f88b3880f66eb650f4801f60f342ea80f250b2c0e888f2a0e5684bd0d8687440d4c96070cfdf2310cd48c5c0c93bc140c79b8d20c5be1980c3025590c26e5a30c0be1630c0603c10c060043
  | 7, 2 => 0x2132c46a2118d8ca20fee97020b4d99e20814bc4202b40b21ff093861fe54a321f9748ee1f9548cc1f66c0511f2f304f1f2c61431f1742f61ec8b1a91ec8714f1ea89fbe1e8ab49f1e6d8bf11e1b2e8b1df5c4f81de93ccb1dcd076e1daf8ff81daa88951d07736e1cfe81b51cc9328e1cb356241caf8fab1c37570e1c3192771c01b2da1bf4b44a1b60776d1b3609e11b19bbc61b0088931af0de741aa51f3a1a2448241a0a201f19f58fc019d6e25419bfab7f19b77579197293191969e467196939d21935b49819324a89191c880718cdd86c18b812dd18b1b33e182077a417e67a9117e0543f17bd6853176a6ff91747ce40173fcca61714a0de16e4b5ab
  | 7, 3 => 0x29fa197129d523c1298071452976761529688374293af780292d555f2920d6ee28f8703f28f432d328f04e5128cc0ea028c54331289037b828827cdd285b1271282ec36b27e375cc27c7baa727a635ee27a10094277a89f3273a431b26c65b7f26c28b4726a60199269314442651f78026099ed525f87f7325de550125ddc9eb25c5372925b7586925a2fee725791f772520386424cbee1424c4815c24a4de90246a0b8a2447b0d5241a1c8a2414ac972405376e23b0b507237aa6622363757d2316e1e122f4630822d74d3422b12ef022a39c5a2296124d2272c853226f3018220099e721da66e821d6d25821bc88db2185dc3721677a51214525f52133656e
  | 7, 4 => 0x3545db6c35389f97350e8d4334d04f5c34c730bd3426fff13423d1bf33e34a7d33d9a15133be8340338b1457333fecef3309ff4532c1423a32a1c46d32559f433219776631da1a7e31c427d73122624030b5147d309c69a1306461c73056ea8e303247ff302f8f992fbba9302fa9ba822f98e42b2f76da822f748e8a2f3f93992f15f2d72efe1d172ee7997c2e8a83252e557c142e20d3d72e1f778a2e19b6e22df952922de664b72dd5e4112dca65fb2db8ca292da362162d727c8c2d4ca52a2d0b08af2cf366bf2ceec5e32cc6f9c52cafca952caf054c2ca863242c79ea952c0d41422bfbe86e2bc1539e2b7a1cfb2afc2a3f2ae6ef722a71ab6e2a6a8d17
  | 7, 5 => 0x3f42d3233efbbcfe3ef2b2903ebf5c103e9101993e7f362e3e098a5f3dc9fcf83d71fd593d4d45463d1fbb2e3d1bf2473cf1100f3ce2df743c7bdb083c0964e83c08061b3bfbed763bd37f5f3bc01a9d3b9f59253b4c5dfc3aa0418d3a99cd023a90de6a3a906e1c3a8c1c903a8927f03a7a6f103a7a495e3a76391a3a046aa139f7320a39cfc3b739ae918a39aa4f6c393fefff3937de2238de45a83889bf72386dc675382d8f773809d1e037f723b837ba5ddd378ac532374bf4fe374100aa3729f273372231663701a1ab36e6415536d83bd636a8270e364fd84c3622fc1e3611028335d968a535ccf2f835ba75eb35a264d33574f6883564cd08355b3601
  | 7, 6 => 0x4acf5bef4abb17904a5e07514a48c1364a07ce4749d837ae494f19304910e1cf490b118a4906e25f48f220d548c10a3548b7e81148b5303e4881c4db486b9cc5486063774819470e47e5621747b577304759feb746da15bd469f3873463f6b22463466834606945f45eb319d45d63c9845bd00e645701e224553c501453f38bf44e3171544d7578644d5ebfc44abca64448a93e8447f5f9c44637b7c4421a80f441d36e543ff470e43d95130436ce94c436627984340b35a42f9159c42e2380a4292c41e427e80294266f78e425f547841e403b9418491fc41730c3041055e2c40e6327b40a1669c408d44063fe1dd833f9fabee3f73c4e33f5fe1ad3f4ed1d3
  | 7, 7 => 0x52d24c9252afc25752a138a652267abf522332d0520b52db52084b2c51e1314351bb968e51ba44bf519c3b7e517d14ef51701364516061af516010e051529dc4514ab3ee513f899f510364c85102dbdc50c083ea50b9b8a34ffb3acc4fd21b104f961a4d4f2fba634ec830d64eb232304ea88e0a4ea882354ea2bd074e8a2c674e68e09d4e40162e4e3c11704e1dc9614e10be834d7df7ce4d5ffaea4d5504014d2f3c8a4d21e0a34d0e53624d0ca3304ce69ba94ccd68b54ccc84524c9756d04c7de44c4c41a4724c36b62c4c1c1e684bfbcd8a4bf51ad84bc0d4de4b9c124d4b6fa6144b59e9114b491e144b4480574b3060ba4b2f84ac4b2026574afc9a30
  | 7, 8 => 0x5c8704475c8048ac5c7c04cf5be9f13f5b9b72085b7cb4335b799ad45b7034a45b6d297d5b56f5935b0429155aef23a75a79a54a5a711b145a2e99a55a2cc3f45a2b544f5a106cc35a0f56b159f9b7b859d8d2e559adaf2659851f155919a25158c7185158c2049758ac93265883ea5058558d36583d0f915827d276581d665c57c2bfa157b0cc4c578a7e97577e2815576b3227574e6661574a3c075737fc8657378c385735f67a57238dd856f51c3656d3c25556cabf7a56ae68fc56ac129e565e118d5604927d55f82092558acbc4555728c2550d95495478803b54617bf95431b23f53f6003c53aba0db5391b86c538ed0be538785705356191253347f10
  | 7, 9 => 0x6826a7526821124f67d6a2c8679a9a75675e66dd6742a7d36722c01366f87fdc66bf6d0966ae51336603f64965b9e4e5658fd57365727670655c4e5a6555913864dc587464a3f1076493563e6483cd4064499c7663c6203c62f8a9ea62e1216e62d8cb5d62adb27b628d6eec6262777d6242053b6216a7f361cd3b2561c69d9161a87c95618e74ac6186cf60617fd3bf613ba4ef6125e0e06104bb2160656e9f601407685ff2ebbb5fded30d5fd2e99f5fbe25655fb61dce5fae7b465f687c825f4dc09b5f16df6a5f0fe0325f00935f5ef7b5895ec14b6a5e7bfcba5e46b5315e2781395dfc82eb5de69a595d958aae5d48b03d5d2b433d5d0781ef5cf0c082
  | 7, 10 => 0x70d99df770cd5ae470aa80fa708db2d5708a573770827fab707dcbb8707543f1704d6d5270244ed2700eb7ac700bae0e70065eca6fa224ac6f6ddda66f2f67706efc04706eb6c9266e9fdaee6e9f0d0f6e8c9f706e73d1506e550da16e3412e76e0d8dc26e09f0ed6df1abd96dc9b1f96dbd01f26db1357f6da404a86d60d6bf6d3fe0e16d3049b76cf69bd96ce2ddcd6cabb9786c8189526c6b07056c5e9d666c42b8326c3ef1636bee0e686ba2e3c56b6f4ef26b38251d6ae8dddb6ad9b6196ac996826ac4e77d6ac103f16a9b66bd6a90f3806a8773836a3a5f1d6a36bc4969f45ddb69eb262169bc6b2669273a4168f4775068e67464689eda76688c5c72
  | 7, 11 => 0x7b28e4477b2108ee7ace9f557ac25a5c7a5716df79c81d30796641d978d0df7878c49a0a788c2ff57860e639782d52757823d24f77f2f36777b386e2777e32b677496a09773a3b4c7732ec04772ab2d97724a428768d3e1e765f42f5764ca334760b20f275e78e8a75d49a81759fc1c77579e8487573558e753a741a7480d247747932367452eaad74391d8f7438a3987412504373e5a4f873e0128273dbe72873b111937397502c73964a89737a9ffe7371dd967370e283731c15217307025a72c4b9af72ba3b11728af817727e079d722d8195721cf68871fe46de71f50d2471e9119171d3a02871b483b4718b26087162bd457148cf8b711b87ca70e3dc69
  | 7, 12 => 0x841371a88413062b840c6ea583b99a7683b3418683b15ea08394a9d48370cad08346192582cac7cb82c0ac9d829a5eec828799ca827719248252eaa1824703698236f38f821c9d5a82154e12820ee78981ef6bed81dd580081aeace180f8cbb080de33ee80ceed00806fd193803de5b1803b486080245b57802347c3800ad06f800315897f8b9f887f89bf0c7f6227847f348d087f18940b7e9acbe47e7c2fb57e7085547e62c7897dd204a97d9567e67d9280387d6b8e997d305a8b7d147a627d0c8cbb7d0b4e037cf70da37ce0aeae7cd889d67c9fbb307c85f1297c7dc63b7bec30057bd8a2127bd6da417ba061757b9edc3f7b6ea85d7b564d3e7b50240a
  | 7, 13 => 0x9007b8409007a5c38fddc3298fd5231c8fcf0a838fccc2048faea48c8f96699a8f8cf8c18f6eb9328f1ba4238f166a708ecbd7548ec7b0ec8ec451bd8e902fad8e81080f8e5910f58e46ca478e24afd38ddbb8e98d9225708d7ea7078cb5433f8c357e788bd6858c8bd60d088bb723848b537b518b33bd8c8ac431318abbf4d48a7a9db88a65c16a8a2f7db28a29618389d0fe83895abefd8952d79488d4431e88b6d63c8856635b8833f5518813295a87e29fff87bb51d9874f8de98738119c87347efa872ef2b787181f8f86b097268687ba56867fb449864345b38618a37a85c19340856958398529ebd28526b2bc84cdc56e84c6349984310318842aef14
  | 7, 14 => 0x99179fc898a38a68989a6e7d987780ca9863be119858bd1b9811ba8398050c1c97fd6b5a979421729791bdef9785ee34975ed5789733f9319694eff296631514965c958995fc3bbb95c31af895a6933f959ee8589594c00d957001b395546bd0951eb3b8950fa57494cd45fc949a11839493f2d8948fb7e2947eb6bd9412f020940baf2d93da0a2093d933dd9350940a934ff48a9347c9399316e1b7930ebcb392fb6e8992f9ae4292ea23de92d2023692acd3a99289fbce9270e19092646ea3923924e791e1923691b1205b919e49ef91621657915e442a91248d7d911fadd990f2ef9690d9bb3a9093149b90880b65908305449061903f90312b6290127432
  | 7, 15 => 0xa2fae475a2d48ef2a2428056a1c51ec1a160699fa14b3eada14856ffa13deac6a13530fba0ca5129a0ba2447a0855b69a068cacba05b89aba05aa764a03d47609f75ed569f6f4fdb9f67cab99f65ca979f2eb7e69f0c24059ed629319ece09959eb1c3c19e7922d89e68ddc59e08b2919debb0569d7c221c9d5b48799d132a089d12b9ba9d0ab1d49ce503cd9cc2af719cbdea8b9c946c519c7f14889c7c6d9a9c3c10989c31310f9c0945a09ba8ca2e9b5a16b29b53791e9b27dcd09b205ca99b1f37449afd8f8d9af1f8a09ae8c2cb9ad10a5e9a817b329a67f3379a3c86029a399e549a06608999fc5eea99f4fa1499bb987e99b7a33f99428cac993a6632
  | 7, 16 => 0xae4ef5bfae49084eae34b292ae056246adb6f100adb1d04aad5c62cbad4fc582ad49c89fad3a86e4ad245454ad227b27ad09eef0ac204cd4abbb8f22ab94a992ab377bdcab3462c5ab28cf69ab10afb7aad29c7aaab59f25aa844201aa82d705aa530286a98f4f02a946f7e0a9208db7a89c906ba888922ba85e41a0a8442ce6a7d5b423a7c8dcf2a7b3f797a76b4f4da75d4f65a715035ca70efd7da70aed3fa68175b5a6768364a66aaf8fa6661967a63d7091a5ef34eaa5b52466a5ae4bb6a5a410efa54714f0a4de7bb2a4d45cc5a49c6fdfa473baa0a4626ff5a4484375a3de66afa3d0ef76a33c0575a33be304a333f748a317fe4ba303ad69a2fca04d
  | 7, 17 => 0xb8997bc3b884b789b854ecfeb80431b8b7d97460b7825681b773c9b7b758a4ccb6ee135db6de6756b6c4937ab5fc712db5e1844eb5902909b58df277b57e6b57b5681dccb5642ef3b52bb7ccb520c544b4f6aef2b4e8245bb4ddbbf1b4a387b6b4826f84b4603763b426fbacb3c03e33b3842a74b34d471eb33c0441b2a359d7b29c2d66b28f99edb26a3914b24bb139b1e9f931b188cfc2b18896bbb15f4223b14a7c74b0e9a2f8b0c998f2b0c74a2eb08e7f29b08bd20bb05ce45cb044ba39afb77c2bafb5dacfafb22933afae9a9daf9cdcf9af7ea0c3af5a27acaf572221af3a1f85af2d9b4caf1c0d65aee5e214aed822e5aeb1faadae7c8ff5ae7a07f8
  | 7, 18 => 0xc52d6e65c52b8c4ac5164066c512954ac50fba8ac4f3c18dc4cca2acc4b98e87c4a0e81cc45b15b3c3970a15c3583e79c32e2226c32893d1c2e7ba3dc2582b12c232b877c1f89e37c1e7bfecc197d0ecc172e78ac1438dfbc0e86e36c08a7c9fc0324461c0115bb8bfc70d9dbf6f1fc0bf581b4abf1f539ebee9f73abeb104f9beb078ccbe9f660cbe3bf042be390894be31cb13bdfeffd1bde508e2bcf03cf9bcc92f26bcab593dbc3bcf88bbfcd59abbce6b82bb9f5d81bb5f66ffbaa52b5cba9c640eba99de39ba506113ba4d6184ba312f74ba0b67bab9b21282b970d61fb9695cedb9645222b9557c6fb95247afb94d0b18b9238bb6b8e8478ab8a2641c
  | 7, 19 => 0xd05f4c48d05844a8d02ab901cfd353a5cfb8d3e0cfa8f22ecf2e0516cf047b41cef39fbcced80c3fced1b316ce95b829ce8368cace5aae32ce403cb8ce361821ce317d5acd8357a1cd43454dcd3f927ecd3ae17acd359d45cd2585cccd197cd1cc7cf22ecc67d89bcc5e9a47cc06253ecbfdef38cb78ada8cb4f5e73caf82cfdcac05273caa8f2f0ca8b2c30ca374c7cca1ff028c9fb379ac9e39e8ac97e9765c8d9d8abc8c8ea72c8c8794ec8a0afe7c88bdcdec85246a6c8122111c7db80e1c7cf9c77c79e44c6c78dca68c76aca4fc731f1eac72a8082c722d832c71fc81ac7183362c6faa50bc6e637d6c6d99631c6ceb6a8c6af14d6c5bcbcddc58eebc9
  | 7, 20 => 0xda753f05da3971f1d9e0ee8ed9b5d8add9a7dbbbd98f9349d97dcf08d95feaead95402cdd933afb6d91a05bad9046a3fd8ed43cdd8d69c0bd89dfb22d8961c4ad825c4b2d8114742d809fbf4d7f5b952d7bcbfb8d793416cd779ba3cd74112a8d7120befd70d9e6ad6e1b064d6d8e7e8d6d828a2d68c64d4d65e32c6d64d8f7ad64c4e03d64732f5d6279ec7d5fe0fffd5d51448d55324bed53d1000d4e65e8fd4a7fe70d466f399d454066cd42cd49bd41890d1d4138bfad3953179d36d52f2d30500dbd2d954e0d2c7c583d28c41a5d22718d9d20b4d0fd1c7e360d1b1b30ed1ac8316d18f4277d16ca0bed130e37ad10eeb0ed1085540d0b92cb0d08811f6
  | 7, 21 => 0xe6341ff9e61c5f1fe5fd372de5efa957e5eae77de5631679e54da7b3e542f83be529538ce4c2d473e46f4b18e3c6f487e39e53bae38d55f2e36d0c67e368e5ffe31c2994e30df211e2c0314fe2bced21e28a04cae20b1b97e1e47322e1d29937e17cfb70e16bb0c1e1040843e0b9caaae0b0c46fe017b384e00e5142dffb111edfe4abf0dfddf97bdf85cadedf73e289df5c7fb8deb9fbbcde91cd35de8ede08de3eef08de3480bcde0db03bdd82a33bdd580b4fdd22f5f6dd193586dcafc6e1dc9fdce0dc7a461adc797160dbff3966dbebff0fdbb5b57bdb5796e8db4e2beedb3dab48db20b1e6db08856fdac1edd0dab9d88ddaa9237fdaa45531da778c38
  | 7, 22 => 0xf21bf636f1fe0360f1d95b6df1bbfcddf1af66a1f1923b7af165d328f135a164f1195156f1160c4cf1153c05f0fcd919f0cc6f54f07b02c5f05e0487f0241cf5efae6c75ef929b43ef6b2279ef6634edef5ee5a5ef335fc1ef17d598eed05226ee4102f7ee396f22edfada7dedecc577eddbee4ded9ab98fed8d83bded8ab639ece046c1ecb91f5fec9ca3e1ec97425dec7a71c1ec3e9ef2ec1a7a9beb9e1840eb994dbceb8c4128eb49207aeb222eefeaec1db0eab6f1b8eaa19e10ea3d9d77e967877be8eda6b4e899e251e8538ae5e8216d20e75621b1e72c0a9ce727fe11e7001d28e6eae76be6e4ee01e6ab28e9e69551c9e645392be63e8d6de6343ff9
  | 7, 23 => 0xfbfba3a5fbdaa587fbce5a74fbbcb1d0fba0428cfb795988fb6b568bfb2d2338fb2abd33faf397f8fad792e2fac83e9afac0f34cfa8bb0e5fa5d4e62fa44015bfa3cb213fa01bf3efa0187f4f96dfabbf964d1c6f95b18eaf9208f7cf91f3fb8f8d39dbaf8aedb32f87e8759f874971ff84a8b11f8456696f7f54a0af7a500cdf786ff07f760f6a9f7568747f72f125df705f1c8f6fb34a4f6f0fbb0f6da13f8f6c05a35f68ec12af660409df642186cf6019eb2f5ccef89f545a6acf528b1c9f517e2e5f4fbdc77f4ecb29af488d54ef440ca70f42435d0f414bef3f3f82decf3e08fc8f3dbc5eff391f779f3892a6cf367d1f7f2c6f385f2abe031f22dc195
  | 7, 24 => 0xfffea3a6ff640b3dff58e3f3ff56d438ff1f3eceff0402b5feff5658feb95951feabadeafe6faf54fe6aa313fe24198cfdc40b2dfda6a532fda28674fd99ff10fd630203fd5f990ffd03f230fccb74fdfcbedbcdfcb56f5efc8bca0cfc7569eb
  | 8, 0 => 0x1eb180c41d3ebfa81c3bd1d81c02e4e51ae554351a52295d1a442660196939d2181674c717416487164e93da153f23a914c25be714b7efae1444561113c64d7e133606d9126ac74e122bc8a911b6e00f117fcfcb1101c9f5108d2ef0108cbea2108a262d0ff672820ed133ec0ecd7e060e9187990e62c7b30e532e160de1f81f0db6ae630db3a33c0d359d660d31a8270c9500f20bf185b20b8bbf6b0b203b970a9f6c0309d69a7108719fb807f8bba507f0d0240769545207540f0806940e550626d8910499b2c1046cf47e0451cc9a0402104d03e5727603490f6b0346c6ec0327c5450306fda90295a90b01c0cf2f019bcd0d011dc73700f8abef002f4827
  | 8, 1 => 0x408d44063fd89f2f3e22f7d83d99f5103d41059b3cc117773c05e1c63bcc4b8e3b8c25f93a9cdd1a3a2919be392a12193889bf72386dc675382614fb380b1a5e3661bf2535db2393352b3a5934bd92e33423d1bf33c0c90033ac4949327c9e7a3263f9b831b30d7c317904b9315f0dca30a941483069bd2d2f21b87a2dbb214e2d7c3bfb2d6782ad2cc710002c9d909e2b5379482b384c952afc5b692ad2a9b429ac839628a5bcb4289aca2c2870b3da27d93e0026dddbc726c74c0626b60929268e2ccc2563fe192547379b25029ba324c4815c244d7067241a19e723bebf212331811322d42c94225227cd2205790021f40ce0212bd5322085ba6f2019f95b
  | 8, 2 => 0x63d8096f639e21dd61b3740a60c081b75f938c875db7a25f5bcd8fcd5a0f56b159bf3e1358bcfd235883ea50563d6c9d563a363755da7180555e780a5514da2a53ebb6ee5391b86c538ed0be5310cae851529dc4509cfade4fc5f4ae4e828a574def43ed4d2f3c8a4d2e4be94cae6cf64c50a0f34c1021324bba97004b8b4c2a4b36c4a04b0d465449d837ae49c137dd49a1a3af490e14d748a30f48482cc71147e5621747aec13b479295b946e757da465f78f8465969df4541e848452bb7f644aae862449d41de4488eff64433319843cfd02243a4cbbe43a4bde942de074342a809fe41cd32dd41ba41a0414c634940fd5c8940f62fdf40b9cff8409f8ab4
  | 8, 3 => 0x8cac4f718b9a7c8c8b607f798b1d15ca8ae474e18ac1d3288969c3558899f1fd878389bf877f470c87052ecb86bb2776868acfaf85b3ccb18513d73f84d0ab2d83c2ed8d83b31a7d83199136816c4ed88130b34b8129707a8077f7197fbb0c1d7f82a65d7e0ce9f17db0481d7c7dc63b7a98c0657a51c304795af53879200ff0779b444e773a3b4c764401fc7584e273752fd48173e927a17278be20711403f870e422b070dd06eb6f36b6b86ef35e706ee55b736e05b5cd6e04382c6d7b8cdc6d6ed5cb6c96dad26c8cdfa26bf88c416bee9c076bbf6b7e6b3d020a6a75398c69da4585690b0d39684ad96a679e3ab8675a94b06716b473670bfc6163e033f7
  | 8, 4 => 0xb275c1e6b25ec8e9b1838f47b14a7c74b0b62913af8e44b8af1d0a4eadf473f8ad7136f2ad1f9a1cac584a90aba7945fab7128a0aabb0592aa7ba693aa70fe3da99d0106a9536d8da8d53ae9a888922ba7787976a5cfa42ba5937c4ea558841ea4c9dd97a3ac4ce7a38fee89a323bf6aa312e913a1cf80fca0c6aa12a022680c9e60f45a9de491ff9d3b975e9ce2885c9c6b500d9bed4a379972845b98e639c89845f2fc97e41072979476b89794217297941ecf977f3c56966e67f096608734960bbbd995546bd094ffe11f94acc9529492ddb292a93537924276379150519690970119902d5b0c8f66a91b8ea1b5b78d8425078d29a2818cea63e38cb80d3c
  | 8, 5 => 0xd35f5289d304bc80d2c7c583d271ba71d175aa0ecff609b7cee4c42bce904c00ce63f497cd52d7cdcc3c097fcbfdef38cb78c448cb3cc489caf82cfdcae5370fca5896e9ca261786c9d81675c98e47ffc972257ac8f91191c7fd48dcc7abb727c638f60bc634e73dc629c73fc613a061c58557c3c5825014c55b362bc4da6697c4cca2acc47d69b0c3753fb4c3101f35c242cba7c21cc1efc1ad5ec7c18ac36bc0cf08e9c088584ac060a091c016ba9bbfb0bb14bf942fc8be769f18be2c3e52bbfbc9c3bb5f66ffbb553d6fb9653685b940c30cb8b93da7b7f96484b7794bf6b750509fb6e02c80b6c414e4b60aa1c8b5e0fc76b535655eb4ed1118b399a266
  | 8, 6 => 0xfcd4c3e5fc4e4806fbcfa734fbadfa39fb3c38d9fac83e9afab21684f9f9b931f8efc2edf8037aa5f71c65bbf528b1c9f42e45c1f303c3f4f28c5bebf1dccc71f10c8520f08e7f4af071128bf05ab396ef6634edef2e9b0feee8ad45eeca28f2ee9b0dd6ee9a4055ed92d7bbece046c1ec4ae460ebeba476eb5881baeac36ef1eaacf0eceaa4b7c1e9877a69e8f3ed30e8a9e5dbe78c552be72b167be68136c5e604fcffe3cc9162e2760958e183f5d5e010dfbadfcb65f5dfb8f64bdf5c7d15de9c7c68de53bb01de2570bcde0af868dc06615adb747efcdb5c5c89db2c04c2dabcacbbd8ec7b58d7fdd228d65b2656d5f72ec6d544585fd4b5a9d7d3f99519
  | 8, 7 => 0xff123350fe96364ffe3e3619fdf4a2a0fddfc652fd76da79
  | 9, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959393fe4377cbd1826e42438262a89ff75d017f5146d9577144efaef63ef2c9303d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000ff00ffcccccccccccccccc0000ffff0000ffffffff3300ffff3300ff00ff3300003333ff003300ff003300f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaa
  | 0, 1 => 0x3333333333333333ffffccccffffccccffff0000ffff00ffff00ff0000000000ffff0000ffff0000fffafffafafafafaff00ff00ff00ff00aafaaafafafafafa
  | 0, 2 => 0xffccffccffccffccffff00ffffff00fffff0fff0000000000f0f0f0f0f0f0f0fff00ff0000003300ff00ff00aa00bb00aaaabbbbaaaabbbb0000333300003333
  | 0, 3 => 0xffffffffcccccccc33333333ffccffcc00000000cc33cc33cc33cc33ffffffff0000000000ff00ff00ff00ff00000000ff00ff00ffffffccffffffcc
  | 0, 4 => 0xffffff00ffff0000fff0fff0f0f0f0f0ffffccccaaaa88880000330000003300ffffcccc00003333ff00ffff000000fff0f0c3c3f0f0c3c3f00ff00ff00ff00f
  | 0, 5 => 0xffff3333ffff3333f0f0f3f3f0f0f3f35505550505050505c3c3c3c3c3c3c3c300ff00ffffffffffff00cc000000000000ff33cc00ff33ccffffffff00330033
  | 0, 6 => 0xff00ff00000000ffffff0033ffff003300ff00ffffffccffffff00ccffff00ccccffccffccffccfffafac8c8fafac8c8fff0fff0f0f0f3f0f0f0c0c0f0f0c0c0
  | 0, 7 => 0xff00cc33ff00cc33ff00ff0000330033ffffbbbbffffbbbbfafafbfbfafafbfbf0f0f0f0fff0fff0aaaaaaaafaaafaaaf0f0f0f0ffffffff5555555505050505
  | 0, 8 => 0xf0f0f0f000000000000000000f0f0f0fff33ff330033003333cc33cc33cc33ccaaaaaaaafafafafaf0f0f0f00f0f0f0fffffffff000f000f33333333cccccccc
  | 0, 9 => 0xffffffff00ff00ffffffffffaaaabbbbffffffffff00ff00ffffcccc0000000033333300333333000f0f3f3f0f0f3f3f00ff00cc00ff00ccffffff0000ff0000
  | 0, 10 => 0x3f003f003f003fffffffff00003333cccccccc0000000000000000ffffff00ffffffffccffccffcccccccc00cc00cc00ff00ffff00ff00f0f0f3f3f0f0f0f0
  | 0, 11 => 0xff00ff00330033ff00ff00ffffffcc0000000000ff00fffff0fff0fff0fff0f000f000f000f0000000ffff00003333ffffffffaafaaafaaafaaafaaafaaafa
  | 0, 12 => 0xffff3030ffff303033ff33ff33ff33ff0033003300330033ffffffffccccccccffff0000ffffffff00000000ffffccccff33ff3300000000cc00cc00cc00cc00
  | 0, 13 => 0xffffffff000000ff5505550555055505f0f0f3f0f0f0f3f000cc00ccffccffccffffffff00ff33ff00003333fffffffffffffffff0f0f0f00f0f0f0f0f0f0c0c
  | 0, 14 => 0xff00cc00ff00cc00fff0fff000f000f0000f000f000f000f00000000fffffff000000000ffccffccffffffffffffffccccccccffccccccff00ff00ff00000000
  | 0, 15 => 0xffff00ff00000000ffccffcccccccccc00ff00ccffffcccc00000000ffffcc00ff00ff33ff00ff33cccc00cccccc00ccf0fff0fff0fff0ff00f000f000f000f0
  | 1, 0 => 0xf0f0f000f0f0f0000f0f0f0c0f0f0f0c00000000ffffffcc0f0f0c0c0f0f0c0cf0f0f0f0f0f0f3f3ffffccff00ff00fff0f0f0f0f0f00000ffffcccc00ff00cc
  | 1, 1 => 0xf0f0f0c0f0f0f0c000000000fffff0f0ffffffff00000f0f00000000fff0fff000003300ff00ff00fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0ff330000ff330000
  | 1, 2 => 0xffffffff000030300000003300000033ffffffff00ff00ccff00ff0000000f00f3f3f3f3f3f3f3f33030303030303030cccccc00cccccc0000000000f0f0f0f0
  | 1, 3 => 0x3333ffffffff00030003ccffccff00ff00ffffffccffffffccff000000ff000000ffaaaabbbbaaaaaaaafafaaafafafaaafafffffcfc00000000
  | 1, 4 => 0xffffffff000033ff0000ff330000ff33ffffffff00cc00ccf000f00000000000ffffffff00000303ccccccccffffffff00000000ccccccccffff000fffff000f
  | 1, 5 => 0x333333330000000000f000f0f0f0f0f0000f000f0f0f0f0f330033003300330000ff0000ffffff0000f000f0fff0fff0ff0fff0f000f000fffff0000ffffcccc
  | 1, 6 => 0xff00ff00ff000000ff000000ff00ff00ffff00ffffff000000ff00ff00cc00ccccccccccfcccfccc0000000033333333fffff0ff00000000ffffffff33333333
  | 1, 7 => 0xcc00cc0000000000f0f0f0f0f0f0c0c0ccccccccffccffcc0000030300000303ff33ff33ff33ff33aaeaaaeaaaeaaaeaffffffffffccffccfffcfffc00000000
  | 1, 8 => 0xff00f00000000000ffffffffffff0000f0f0f0f000f000f0ff00ff00ffccffccffffffcc0000000000000000ffc0ffc0ccccccccccffccffffffffff00fc00fc
  | 1, 9 => 0xf000f000ff0fff0f0f0f0f0f00000000ff00cc00ffffffff30303030ffff0000ffffff0000f000f0ffffffffffffff00ffffff00f0f0c0f0f0f0c0f0
  | 1, 10 => 0xfffcf0fcf0f0f0f0f04545454545454545ffffffff003f003f00000000fffcfffcffffcc00000000000000303000003030ffffffff00f000f0
  | 1, 11 => 0xf000fffffffffffffffff0000003300ff00ffccffccffffff00f0ffff00f000ff00ff00f000f0fffffffff0fff0ff00cc00cc00cc00cc33333333ffffffff
  | 1, 12 => 0x330033ffffffffff00ff00fff0fff0ffff00ccffff0000aaaabbaaaaaabbaaffc0ffc000000000ff00ff00cc00cc00ff00ff0033003300000f000f00ff00ff
  | 1, 13 => 0xffff00c0ffff00c0ffffffff000033000000000000330033aaaababaaaaababaffccffcc00cc00ccaaaaababaaaaabab00000000ff33ff33fffff0ff00ff00ff
  | 1, 14 => 0xffffcc00ffffcc00fffff0f00000000000000000ff0fff0f0303030303030303ff00ff00f000f00000000000fffffcfcffff000033330000ffffffff00c000c0
  | 1, 15 => 0xfffff00000000000ffffffff00000f00ffffffff00ff00f000000f00ff00ff00aaaaaabbaaaaaabbbabababababababaaaaaaaaaaaaabbbbffff333300000000
  | 2, 0 => 0xcc00ccffffffffffff0000ffffcc00fffffcfcfffffcfcfffff0f000ff00f000ff33ff00ff33ff0000333300000000f0f0f0f3f0f0f0f3ffff0000fffff000
  | 2, 1 => 0xffffff000000000000000000cc00cc0000000f0fffffffffffffccff0000000000ff00ff00ff0000fffffff000000000ffffffffffffff00f0f000f0f0f000f0
  | 2, 2 => 0x33003300ff00ffffff3333ffff0000000000ffffffffffffffffffbabababaffffffffffff00ffc0ffc0ffc0ffc0ffff00ff00ffffffffff00ff3300000000
  | 2, 3 => 0xf000f000f000f00f3f0f3f0f3f0f3f0fffff0fffffff0ffffffffff0000000fffffc0c000000000ffffffffffffccccf0fff0ff00ff00fffffffffff0f000f0
  | 2, 4 => 0x3333333333330000fff0fff0ff00ff00ffffccc0ffffccc0ffffffff33003300fffffff0fffffff0ffff0c0cffff0c0ccfcccfcccfcccfccc0ccc0ccc0ccc0cc
  | 2, 5 => 0xf0c0f0c0f0c0f0cffc0ffc0ffc0ffc0ffffffff0f000f00fcfcfcfcf0f0f0f000ff00f000ff00f0f0fff0fff0f0f0f0ccc0ccc0ccc0ccc0fffffc00fffffc00
  | 2, 6 => 0xfffffffff000f0003330333033303330cccccccccc00cc00fffffffffffff0f0fffcfffcfffcfffcffccffc0ffccffc0fffff0f0fffff0f0fffffffffffffcfc
  | 2, 7 => 0xfffffffffffcfffcfff0ffc0fff0ffc0ffff0f00ffff0f00ffffffccff00ff00fffffffffff0fff03333333333003300fc00fc00fc00fc003333303033333030
  | 2, 8 => 0xffffffffffffcc00f0f0f0f0f000f000fffcfffcff00ff00ffffccccffff0000fffffff0ff00ff0000fc00fc00fc00fcfcfcfcfc00000000fcf0fcf0fcf0fcf0
  | 2, 9 => 0xfffffffffffffff0ccffccff00000000ffffffccffffff00fffffcccfffffcccfffff0f0ffff0000f000f000ff00ff00ccfcccfcccfcccfcfcccfcccfcccfccc
  | 2, 10 => 0xfcfffcfffcfffcffcc00cc00ff00ff00fcfcfcfccccccccc000000000000ffff0f0f0f000f0f0f000f0f0f0f00000000ff00ff00ff00cc00ffccffccff00ff00
  | 2, 11 => 0xffffffffcc00cc0000000000000f000fffffff00ffffcc000003000300030003ff0cff0cff0cff0c0f0f0f0f0f000f00fffffffffcfcfcfc0c0c0c0c0c0c0c0c
  | 2, 12 => 0xf0f0f0fff0f0f0fffffffcfcffffccccc0f0c0f0c0f0c0f0f0fcf0fcf0fcf0fcf0f3f0f3f0f3f0f3ccccc0c0ccccc0c0fffff000fffff000ff00f000ff00f000
  | 2, 13 => 0xccffccffccccccccffffffccffffccccffffffffffc0ffc0f300f300f300f300ffffffffff00cc00ff30ff30ff30ff30fffffcf0fffffcf0000000000000ff00
  | 2, 14 => 0xff0fff0fff00ff00fff0fcf0fff0fcf0ffffccccffffcc00000000000f000f0000c000c000c000c0f0f0f0f0c0c0c0c0ff00fc00ff00fc00ffffc0c0ffffc0c0
  | 2, 15 => 0xffccffccffccff00ccccccccc0c0c0c0fffcfffcfff0fff000cc00cc00000000ffffffc0ffffffc000000f0f00000f0f00000f0000000f000000000f0000000f
  | 3, 0 => 0xffffccccff00cc00000033ff000033ff0300030003000300f0f0f0f0f0fff0fffffffffcfffffffcff33ff33ff00ff00f0c0f0c0f0c0f0c033003300ff00ff00
  | 3, 1 => 0xf0fff0ff00000000fffcfffcffccffccffffffffc0c0c0c0cccccccccccc0000ffccffccffc0ffc0ffccffccffccccccfffffff0ffffff00fff0ccc0fff0ccc0
  | 3, 2 => 0xffccfcccffccfccc0000000033003300cccfcccfcccfcccf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x200c020040180802004
  | 5, 0, 0 => 0x581c0c000a282c1806040694161d0087000a1b05818101a5058240c080ca8581801000414300b0600422a0b0b83002115070582a0100282c26000a04141c0b0980422a0b09004221050581c020007a8381a0c008014160a0481810a070081800055
  | 5, 0, 1 => 0x7058020015a8382c2a00801418020080020a1b05804002951402c021c00289c2c26030014160c0087000a2505824021150584c021108286c16010e001416030080048a2305824020050b088020600286c16091080141620030003ea090087800055
  | 5, 0, 2 => 0x702c262e00282c060900845436010e0000aa0e0584c02005058043c000d28d01801198014360b048c822a0b1884c0c0050584c600600282c4c070300141c2f0980400a0e0b030001450584c5c0600282c120c030b543609160000aa0b098040c005
  | 5, 0, 3 => 0x702c02001aa82c26010004141606040683ea1b05870001450d82c58000d28382c26060014360e0b09800a0e058c4260050582472061c2838161318001416370081800a2f09804001050701018010028386c0c0080141601030006aa0b03020561a5
  | 5, 0, 4 => 0x2082c400600282c020020069416310980020a0b09818001450580438000fa82c0e0103001416131800020a1b058fc02005058f8020600286c1c3d048f1416091d81874a0b048185a2b505848020608a8101801000414160c1001800a0b098b800105
  | 5, 0, 5 => 0x5914023300286c40060001541c160600400a0b1c818861a50702c26000a286c02002201541c0b0380400a1b1e824781050584c020608a82c123b0310d41c0b0900422a0b008006a10505854400600286c1c0b10001416420300034a2f0182402005
  | 5, 0, 6 => 0x1c16060c000a1b05880000f5
  | 6, 0, 0 => 0x278382c090080189e0e05824600062702c12010884181c0b1305c18006058300233030018160918018001962682c0e01030018980b048b80c0060583002000792d8360b09804001061402c0206000698360e05800941a60d8382c01001258900b00818001a60d8385e0900845816470300034466
  | 6, 0, 1 => 0xd838165e0080189e060005034056058981806001758363400818001a60d82cb85b0004183609008001e5a62c82c02062c0698360b048c00c1162b02c0206000698160c00818005762b02c12012a8018160903000285462982c1201290018160900818005160d82c1250000418300e0589818006
  | 6, 0, 2 => 0x8001e1a0287d81c0b048c0006260d8382c09000518166100818001a61a03002060006981609098040c0060006c16091600141645048040c0060b8740260000158080b06004000f60d8bc12000a0418ac0b048040c116058300200080918360b00818005f60583060060006981c0b0e804001a6
  | 6, 0, 3 => 0x58240206001b189e0b2e16c0c0060d82c0e01030018d60b048040c006278240206000158160900800d41063482c1247000418360b04818006862782c000f0a0698366704804001062b0381609000518360e31804001a60d82c02003319581c0b00050341f63202c02520006981c630480400196
  | 6, 0, 4 => 0x581c1801030018165b03000ea1f6058240206001d181609008180073639038160c008018160c009c40c0060d8382c01001c18de0b060040c006308240200078158360b00818dc1a62782c4c0c030018ac0b09804001060d82c123c088418360b049b4001062082c02060006985e0b00800341f6
  | 6, 0, 5 => 0xd8382c77008018d20b40818001a64002c1201030018360e3f804001a6059f818011980181c0b04804007d60702c122e0007d8160900818007c60d82cf609008458360e009e8001a60c02cee2a0080189e0b04804000f605830f206001e1816173b8a8020061402c1801030018167600818001a6
  | 6, 0, 6 => 0x582402060022d81609008001e6262782c128a448018368800818001a60d82d0e06001d58360e05824008660582402060021581c4c05800281a61305c1806000158162603000341f60d82c2e0100111816091500400106058240c004207d8360e05825060064102c02060006981c0b0480400196
  | 6, 0, 7 => 0x582476060024182e0c00980000560d838168f000698360e058245c116058040c000d23991a0b00818001a60d82c2e770005181c0b06004001a60702c12010023185e0900800201f62782c1201000418161500818001a60d804c000328158360e058b8001a605824020015841836340480466006
  | 6, 0, 8 => 0xd82d3201030699300b00818001a64b82c1201000418a60b060040c006058040c000d1518360b3b804009664a82c12010300181c1604804001f60d82c0c004206981c0b0483002116058252801030018360949801240560702c2601030018300b06005220060d86016770005183a010300034056
  | 6, 0, 9 => 0x2b03816010006981609060002810605830029d030019380b060040c0060b03002060026d816010310c341f60d8bc12010884181c0b06004660060702c12300006581c4c058245c006058240200081898161d008001e1a60d8bc02000d0418360b04805341060a82402000781580c000a0680a1f6
  | 6, 0, 10 => 0x702c12130080189e0b04818001463182402000807d8160c00818006560c02c18010300181c1606004001a62b03816090084581c0b060c0001a60d8394009008018980b04804009f6058e40c000d2418360e1a004001a6058001e140d07d8980b04818008464f02c1201030018360e0582460116
  | 6, 0, 11 => 0x48040c000286581c4c0b024020060d8381609001a1836010300034a661382c4c090003d8360b048b8600065282c0206000698162652018001a65182c1201030018360e02024020060580544000d2858d20b0a818001a60d8386c09008018982f04804001060002c1201001014001b0580438005
  | 6, 0, 12 => 0x58240c000a1898360e0b0c0001a6048040c002d07d816090081800ab60585cee010007d8ac0b04800281062782c0206001c1816090081800aa605aa41201030018360e059e4007862782c2e01300018d60e0582402006540240206001898165c2d818001960c02c188f0300194e0b048040c006
  | 6, 0, 13 => 0x582402b30006581a0b060040c0060d8382c7900801812012a8000ab265882c02060006981609008001e196580240200578158165c2d818008c6060040c000d01581201030000a8c605818002b0d2b981c0b04804007360d82c0c000d2b58300b3b804001f60585c1801002b189e0b048040c586
  | 6, 0, 14 => 0x5824020007a318165c04818861f60d82cc0000a1958360b00819741a65c838160c008018360e0b03002006058040c000d1a98160c0300034ad605ae00206000698000b049080c0050c02c1830030018365c2d8001e0562782d6e01030018360e04ad8020060d8396a010006989e0b0081800b46
  | 6, 0, 15 => 0x702c120100215816094522400196059780206001898000b0081800515060046606000158160900af400a16058740c000a0698360b048c000bc6058245c000807d8166100818006560702c12004207d9040e05804001a6072001609008018360b5d804660060585402060026d8160c008001e1a6
  | 6, 1, 0 => 0xd82c5c000d0418980b0b9dc020060002c2601030014360e05801081a605831148900069816090081800c261402c0200078698160c00b040c0066002c0206000698167e00afc001a60d82c12be0004181c0b0a804001a6348248e00078158160900800201960702c12010022d94a3400818001a6
  | 6, 1, 1 => 0x582418010884189a0b06004001063482d8a06000698161300818001064c0381601000698360b048b8221060d83816c4008018361700800cc0560c30c1677008018162a00818001a60c1301677008018360b180001e1a60583002000d04182c0b0a8040c0060583002330003d92a0e0582402006
  | 6, 1, 2 => 0x58040c000d3299920b110040c0060d8387a09008458360b04804004460d9e40c003c0158360b64018001a66182c1201000419380e05830020062602c120100041816c700818001a62782c0206000698360b008001e5f66302c4c090003d8160103000561a60d8d00200078698160918000201f6
  | 6, 1, 3 => 0xd83996090080189e09008001e0560702c18010019581609030002819604804000f158158000b048e40c4350d85802000d0418360b18000341060702c2e0c0080181201030000a7360daa00206000698980b048b8001060d82cf2062c0699500900818001960713016090021181661008001e1a6
  | 6, 1, 4 => 0x58300206001759a40b00818001a6518381609008018160130000ca1f6058040c000d1898360b048b800d166802c0206000698160119818002b60582476060033d8360b3c8001e7860d82d9c0600069816090081800cd60d82c1230088418ac0b0080034106278381609000519980b00818001a6
  | 6, 1, 5 => 0x5b38180600069816090980400106058300c000a0698160903000288c6278bc16090080181609008001e7366482c2a010003d8165e00818001f605818001a5707d94a0e05804001a60d82c1206088518ac0b04804221066a02c1201030018c8012a800340565c830020600015816090081800d36
  | 6, 1, 6 => 0x3202c02006c0698160700818005d60702c12000a1898360b13024001062602c12300004189e0e05804007066602402000781589e0b18018001a60583002060035d8360b6b018001a60d82c12016a83d81ca804804006260585c0260000658360404804001060d82c1220030018300e058311e006
  | 6, 1, 7 => 0xc038160c180018160c00818b01a60d82c02330012589e0b060040c0062782c02060036d8162604830001060702c2e0c180018120c0003c280560d82d2600490698360b048b80c00605830020007a6d9b40b04b140c0060d82c0233003658160c6b018001a6278d002060006982a010300034056
  | 6, 1, 8 => 0x1402c12010300181c0b2f00400626058240e01030018360e178245c0063782c1201030018363403000281a60d839b8010006989e0b130240c00605824182e0300181615008001e1a60db100206000158160c008cc00d960da2002000786981c0b00800346a6348381647000698160c1981800146
  | 6, 1, 9 => 0x702c5401000698160900818221f6278240c000a015816090081874196060040c00328158160103000569b6058040c000d37d8000e0584c020052b02c1201030018162603154001a66f02c12010300182e0c00818000561382c4c060006982c0b06004000f60d82c02060037589e0b3c81800786
  | 6, 1, 10 => 0x2782dc401030018360e05b8402006278381601000698360b5f018001a6058240c000a1cd8160103000341960702c0200158698160c0081800e06528040c000d01583634008cc00d960702c26010004181ca804804001f62b02c122e030018820b03000281a6058881801030018d21b05818b01a6
  | 6, 1, 11 => 0x585c0260001cd9600b008015e1a65282c0200078698c80b2a800281a6058040c000d2318820b048040c0060b02c0206000ad89e0103000e00560d82c0206088698360b048040ce462782c1200078518360e05b20001a6058300200079958ac0e178240200605b8c0206000698300b06004000f6
  | 6, 1, 12 => 0xd85cc0000a01589e0b008001e7067402c02060006981c0b008003462668038160100069816010300034e7605b9802060006581c0b0480400cd62b02c1230030018163003000341f60db940206000698160c03000289b60702c12000a065812010003c0a19605804aa000d2c98363d0480422106
  | 6, 1, 13 => 0x6004000f0d0158360b048040cea6058540c000a069816010300034e960c02c5401030018360b00870c00060702cbc010007d8300b06004001061782c1201000659860b00818001a61a0040c000d07d8360e05824221460588802060026d81c0b06004005d60585c1801000418d2470300034056
  | 6, 1, 14 => 0xb02c18060005185e0b06004001a63482c8e00078698a60b00948001a60da2912000d0158160103000566564102c12010300189e0e0b004001a60c02c0206000ad8360b04805d810627838163000069816eb00818001a6268300200078158980b048040c1160702c18000a0698160103000be1f6
  | 6, 1, 15 => 0xd8382c000a0699dc0b048040c0060da7016010012581c16060040c00627838160c008018167903000f01f66482c0200078ad8160c2d818007560002c120c030214360e058245c0066302c4c060006989a0b0081800516058300206003b581c0b0600400ac60718c02000d07d8360e05804b01a6
  | 6, 2, 0 => 0xc02c1806000518500e058240200605824180600211836e100818000560006c16010011149e0103000340567802c02060006980206000ac340560dbbc0206000698360b048b9120060d82c4c06000698980b18018001a60589812060006581c0b048305c0060d82c4006001d581603048040c006
  | 6, 2, 1 => 0x2b0381609008019bc0e058240200605804000f1586983626048001e05617824180100041816170e9dc020060d82c12002504194a0b03000281a62782de601030018362f048b800106058040c000d1cd8160c0081800966058240206003c98162606018001a60dbc40206000698160c0300028656
  | 6, 2, 2 => 0x60040c000297589e0b03000287062b03816091700181c160483002006680040c000d01581c0b04804221f60dbe01201000418360e1a024020067b82c2e0c0080181206000500a1967b02c02000786982e01300000a1f62782c020007869816010300034f566482c1800078518360944801e8056
  | 6, 2, 3 => 0x2702c1201030458360e05af8001a6058741201000418180600050340560d82c1201033ed81626060cc0c0060702c02000d0659000b00818001a60006c1620030014360b00818861a60d82c2601030018000b0980400105058240206218658360b00819f41a6130241800078158360b048040cf96
  | 6, 2, 4 => 0x2083816090080189e0b00800341060d8040c580d0158820b2d818007560583002000797594a0b008cc00d960d8d00233000698362f048c0001060d83816010886989e0b45224001a66802c0200078698360e0582402e46059141801030019980b008001e1a60d824020600299816090003c28196
  | 6, 2, 5 => 0xd8d002600006992a0b00818001a62783002060001581c1600800341f6058240206003f181c0b18000341f60d8382c09180018160c0003c281a60d80466006c81584e0b1305c0c006058300206000918ac2f04804001060d98c1201000418360900be81e0560582400140807d818010300158056
  | 6, 2, 6 => 0x71301609008458000b038040c0057f82c0206000698360b2e0800c0060d82c00140d0418360e0582402ea60c038162a008018360b0b80438006618381601000698360b009601e1a67f02c1201030019fa0b00818001a60702c2e2a00801816c400818001960583002060012d8ac0e0582460006
  | 6, 2, 7 => 0x1b02c1801030019040e05824020060d838165b001d58360b3b80400656140240206000158ac0b098040c0060c0381601000ad8360b04c040c006800240206000658360b04844281062782c18010003d8360b048f00c1160d8240206001698360b049b40c0060702c2e01000ad8360b0087000656
  | 6, 2, 8 => 0x3782c12010003d8361805804010360d82c4c060026da0c09008180019605854b606001d58300b061dc020060dc141630000698ac4c05824020068202c0206000698360b0b804010362b02c1201004098160103000565d60585c1877008019920b0081800ab60d8381a09008018080b060040c006
  | 6, 2, 9 => 0x58740260001958360e05898001a6071301630000698300b0e804c00060589818060026d8360b048b800106058040c000d41d81c0b01824020060d82c020007b759dc0e05824020062602c12000a0418500b04804000f67b02c0c000a06989e0b03000281a60d8601677478018160600050561a6
  | 6, 2, 10 => 0xd85816260300181c0b13030001a6058982a060006989e0b00818002b605824182e000418300e05830001460d82c2e771800181c0b04830008460d82de606001d581c095b004001f60702c2e0c0005182e0c008001e0560d82c128f0004180206000680a196071302c01000698360b3cc200c006
  | 6, 2, 11 => 0x582402061c07d8361805824021160d82c1279031618360b3d8040024605804000f0d06589e0b008cc00d960d82c2e09008458820b2e16c0c006208240206000158360e0480802006058300c000a17589e0b00818b01a60702c18010025981c0b0480400f262782c12010300183618059dc60006
  | 6, 2, 12 => 0x3213016010006981c8005804001a62082c12010003d8360e0584c02006059140206001958ac0b04804001060d838160900be58160100068201f62782c02060042d8361604804001060585c8a0103001a140b00818001a68482c18010003d8360b048c00010605a2912000d07d82c0b130300c006
  | 6, 2, 13 => 0x58988e06000698161700818006c62782c180600051816c40081800736058040c000d4358360b03000941a60d8580206001258ac0b048b8001060b8040c001581594a0e05824020060d82c66000a36589c0e0582402116058241830000418360e0582402fb60582402110807da180b00818001a6
  | 6, 2, 14 => 0xd82c02110d041836c905898000f60d82c1201720418360b009800065605898180600195a1e0b008001e1a60582402bd004398160c008cc006560c02c4c0c0300181c0b06004002460588812010300189e0b048c00c0062602c0200078698161706004660060d96c0c003a81581c0b62004001f6
  | 6, 2, 15 => 0x6482c4c0c0003d8000b048043c005540040c000d07d8160c00980006560c02c1801300018500b04818001460d82cb600079d58161d00818001a60d82cbc01030018360b0300034ae6278d012010300181609030015c1963782c12060005192a0e05804001a605c4012010004181626032fc001a6
  | 6, 3, 0 => 0x5824020007a3991a0b04804000f62b0381613008018360e05826020062b02c1206000518980b00800341060d83816091e04582e0c03000280560d83816093680181ccb04804001f6058246006001898160c0300034ae60d8980c000d0158ac0b048c0001062782e2201030018360b0081838006
  | 6, 3, 1 => 0x27804000f0d0158e40b060040c006059f80255000698160600050341960732c1201000658360b44801e81a60d82c4c000786981609008001e5460d82d1430000698160c0081a240061402c0260001958360b048001e8462602c12010884184c0c03000340560e8240200078158500b0b804c0006
  | 6, 3, 2 => 0x58240206001f58160917018001f6278bc1601000698160103000351560580466006c87d8161504804001068a02c12017d03d81626060001e1a60718c120100189836f1008001e1a6058040c580d07da260b060040c006000382c0c0080149e0e05800281a6048001e140287d836e1008001e056
  | 6, 3, 3 => 0xd8382c5c0080198801030000a1f6278381609008018360b04a0c0c0060daec020056015a300b00818001a60583002060045d8360007850340560002c1206040ad54a0900818000560d82c1200420418160304804001067702c1201000418371604804001060d82c12010e0018820b0481800146
  | 6, 3, 4 => 0x8e02c1201030018160103001ba1f60d8395009008018160900818008c68d82c020600069a1e0b03000281a60d8bc16000a0698360b17018001a66d02d8a0600069a344c05804001a6058323201030018360b04818008662602c0c000a06984e16060040c0060d82c02fa078699300b0480400106
  | 6, 3, 5 => 0x8603816010006989e0b13018001a67402c120103001818010003d58056058980c00158698360e17804001a66485818010300181609060040c1160d82d1e06000698360b048b80c1160d82404010004183609008001ea66
  | 7, 0, 0 => 0xd82c12019081800e4f0582402062a801c000e0582418000a3000120c008001e0560d82c02069000034e00058541206000518360e05824001408386c120119818000570d8381609008023ee006182c1201030018d20b0491c0c000d386c161704980001470d82c131e0081800e1b8e82c020600069c00690491c0c0002b06c1c0b048b802007
  | 7, 0, 1 => 0xd82c4c010300034e1b9182c12010003dc3722058240c000a3800360b18018001a66482c12010300056e0b04ad802060007de0a98058240206003c68160900818001f72602c12010300020e000583002330300181c0b04804001f50b86c165c00818001a70d82c12010300108e4d3482c124703001c160906004000f0d382cb8090081800197
  | 7, 0, 2 => 0x6c68010300034c1b0582402330003dc165c060040c000d382cb80900818008c70d82c128a4480034e000718c12010007d837250582402060038005e0b0483002006001a41609238001ec000d8251489000158360b04805820600393d920b048040c0072682c120c008001ef132782c120103001e481b05824020600386c1c0b04b8802007
  | 7, 0, 3 => 0xd82c12010003e4ee4d05970180103001cc80e0582402000fb86c127900818000570c038160c0081800e4d0d82c128a44801c360b049dc0c000a39a436c9059700c0070589818010300034e006302c4c09030018168a00818001a0fb86d920b930040c0070d82c12020081800e1b0582402000d041c37050702c12300038381617060040c007
  | 7, 0, 4 => 0x2602cb8090081800e1b058040c000d4add8c0b04830020007b990360903000280570006c161700800ccc1b05ca8020600069e341b058040c000d3c68360b04af80c0072686c16090080020e1b0702cb80900051c000b888040c000cb06cb809008001e0570d82c2e0900ca400e1b9402c120103001c120c00818c00002bbdc160900818001f7
  | 7, 0, 5 => 0x6c16260481800c002602c1230030018360900818000559386c160900818012f7059702a090300028e1b07130160100069c360103000281a02b86d380e05824020070d83816090080178e1b0702e5c0900801cd20b2e0240c000fb86c16010300034497058048e06000683ef2d0d82c120600051c1726048040c000fb86c165c04cb00c007
  | 7, 0, 6 => 0x3206c1c0b0080034ec905824180600051e681b05824020007b86c17330481800147058240206000ac34e00278240206000158360b990240206003cc4160906004000f70d82c1279008001ee0b060040c000d365c000900818002b02b4c0360e05824020073202c2e090095400f0f05970120103001c1c0b04804000f0fb86c5e0b2e02402007
  | 7, 0, 7 => 0xd838160900800cae4d7b02c120103001e6e1b0597012060039349e0b048040c0076d06c16010300034e1b6482c2e0130001c9a0b048040c0015bc68360e05824001470d82c12010003e6ce1b7b82c020600069dec0b048040c000d386c12060003c280570d82c12e10081800e1b0585c12019a801c9e0b048040c000d3800360b3c81800786
  | 7, 0, 8 => 0xd82c120103000bae1b05824026000041c360e05804000f0d38240206000143e1970d83816099c80400e0b0a85c120103001c000b04804000f15b06c020644800340573486c165c0300034f1a2602c120103001c360b008cc0c006cb86c172600818001a70d82c02000785034e00058240206001cd8360b04804000f9c3801920b0a8040c006
  | 7, 0, 9 => 0x702c1201000403ee4f0d82c0c000a069c2e1d048040c0002b86e7a0b04818001479e038980b0480400e180702c120c00801c161704804c0000fbc8dec0b048040c0070d82e66170098000e1b00818001a0287dc00f605824020007b4ec160900818001f70d82c12010003e74e002782c12010003d9721b048040c0002b83816170483002007
  | 7, 0, 10 => 0xd82402060047c0aec62782c120103001cc80e2602c120100382c120c00818005d79f86c16090081800e1b0582402060035dc9e0b04804660600386e0a0b04804000f70d82c2e011980034e1b0702c120100199c360b00c200c000d3b40160900818001a70019016012a80034c1b0c038160947801c00b905830020600306c1c0b9f02402007
  | 7, 0, 11 => 0xd82e80010300034e1b05804000f0d07dc363400818001a6cb82c120c03000281a75c86c1609008001ee0b04804000f0f865c001b0702c12be00306c160103148001a7000241806000500ac1b05824180100041c000b060040c004db06c1601448001e1a70003816090080032c1b05824025b00041c360b2e098120600386c1693008001e1a7
  | 7, 0, 12 => 0x2782c12010318000e1b0585c026000069c001b0702c120108b06c12e200818000570dc8c16090300028e4f9882c120103001e86f605824020600382c2e1d04804000f70d82c02060006a84f3b0d82c020600069c001b0b804c00002b001980b04804000f60d82e82010300034e090081800050fa85d960b048040c000fb86c1c0b04818004a7
  | 7, 0, 13 => 0xd82d760103000cae1b05824020007c7dc9a1b0585c026000386c160900818b01a76482cb8150081800e000702c18010006989e1b05824020600382c127700818001f70d82c0206003d034e1b0702c2e0918001c000b0a8040c000d3038980b04804000f70d83816010006820e1b05824020007a6dc165c13024180600393416090601800147
  | 7, 0, 14 => 0x320240206000143ee0e05824188a00801c1c0b049dc54010038001c0b048c0001f60d82c120119801b2e0026838160c0080189e0b049e4020600386e0a0b04a29120070d83816090084420e00058241800078518360ba28240206003838165c04804001f70d82c12330300028e1ba202c020600069c36180702c123000382c120c0081800ac7
  | 7, 0, 15 => 0xd82c1201a501800e1b05806920600069c001605830020600313c1609060040c0070d82e90010300034f3b2682c180103001c360b00818001a5a386cb80903000280572782c12012d81800e0e05874120103001c360b2e0040c004db82c18010300034707a386c16090081800e1b058068c0600069c3705058240200083b2c16090081800197
  | 7, 1, 0 => 0x5ccc1201030003ee560d82c120100041c360b0081a24000d3800360b04800281060dcb81201030000ae0b048040c000cb3dc360b3b8040c000d382c120103154001970dd2c1609008001ee4f058040c000a069c360e05cf81230003801860e05824020060006c16c40081800c1b1382c020600069c160103000341f2eb86c16b700818001a7
  | 7, 1, 1 => 0xdd3016090081800f1a0702c12010007dc1c4c05824020008386c160917004001070d838165c0080034e1b058046606001c1c1c0b0481800140fb86c160900818006270d83816090080108e4f0702c020600069c1201030001e050fb86c2c0b04804000f76306c16170098000e007f82c12010300198c6905824020007b86c16010300034467
  | 7, 1, 2 => 0x583002062a80034e1b059702e5b03001c37310585c026000386c1601a7018001a70dd3416090081800e1b05c44020600175e261b058040c000d3800360e0b004001a63206c0206000680ae1b05970120007851d920b048040c000cb800360e058c0001a61382c18010300034e1b05824f20600051c000b970300206003415300e0582402007
  | 7, 1, 3 => 0xd82402550003c0ae0005970b6060007d8360b998040c000d386c1c0b049dc00147058040c00158683ee000dc141609180018000b0b830020600313c160103224001a705d403a090081800e1b05cb812010003dc360900818006502bd3c360b048040c0070d858165c0081800e1b0702c128a18001e0af605824020600382cb81500818001a7
  | 7, 1, 4 => 0xd82c120103001c0e1b059ec120103001e341b0702c02000d3801ec0b04818001468d06c1c0b04af800e002782c1206000518000b060040c0032b06c1c0b03000281a70b8241801030000ae1b00818000f0d015c9e0b00818001a0fb800300b060040c0060002c12060005056c1b04ce4020600015c360b04d440206003b24160c00818001a7
  | 7, 1, 5 => 0xd82c02060006aa8e1b0702c02000d125c360900818006602b8014a0b00818001a60d82c120600052a6e0e2602cb80900801c360b0e8040c000d3934160900818001f70d82c2e09008001ee1b058180014a9069c9ac905830020600386c16bb008001e1a70d838160100069b2e4c05824ee0103001c36a8058240206003990360b008001e1a7
  | 7, 1, 6 => 0xd82c12010355800f236482c180103001c00090081800050cb06c171900818001a70dc8c16094381800e006482c18010003d83705058240c000a386c1609008001e6570006c1c0b1302400c1b0702c135500801c000e2602c12300031a416170491c0c0070d8bc16010300034e1b05824023000041c16b80b824020600386c300b04804000f7
  | 7, 1, 7 => 0x3816260483000cb00d82c020600069c9e0b048040c003c38009e0b00818007060002c4c150481800c690d82c120100041c360b03000281a0fb93c1c0b04804001a75c86c16090300028e1b05d5c020600069c161704830020007b82c1206000503e1970582402060006832e4f058040c000d065e460b048040c000fbb0d920b048040c007
  | 7, 1, 8 => 0xd83816091701800e4f0b02c120103001c360b0300029580d382cb817060040c0078d038980b0480400e1b0585c128a44801c000c00818001a02b038980b04818001470db242c010300034e1b058240c000a26dc9a1b058040c000d382c120119818001f72682c12010300032e0b7302402060007dc16170e8240c000a3c241609060040c007
  | 7, 1, 9 => 0x2c128a448003ec1b0c02c120100041c36c905970020007bb24160c00818c0007048311401030000ae1b9182c020600069d721b0585c02600038009a0c00818000560db2416790081800f590d82c020600069ca64f05824020600386c1c0b04804005d70d82c0206002bc34e1b0585c120100041cb8090081800050fb8001609008001e196
  | 7, 1, 10 => 0x3493c16090081800e1b0582402060027dc360b008cc0c000d3b1816090081800197058241806000523eeb00d824020007815c000b0480400100fb06c160900818015a70d82cb809030008ce1b0702c12000a069c00690591c0c000d3000360b0b980001460d8240200078680ae008502c1201030018360e058251e06003934160c00818001a7
  | 7, 1, 11 => 0x8782c12010300034e1b0b02c120600051c362f0582402000d3801920b00818002b60597012010003c3ee1b05d40120103001c16093c8040c000fb86c160900818015e700190980b0480400c1bae82c120103001c360b048040c00ae3930160900818001a70d82eb6090300028e4d0d838160900051c000b06004000f0d31343609008001e057
  | 7, 1, 12 => 0xd82c127903000eae0b048040c6000065c3663058040c000d382c2e0900818002b70002c1201030021ac642782c020600069e620b048040c000cb86c5e0900818001072693016090081800e1b058240206003b5cc60b048040c000cb86c12010003d5e05700134160c008001ec1b0702c1201002b1c36c905898120600386cb8010300034057
  | 7, 1, 13 => 0xd82c131e008001ee1b8b02c12010003dc360b0496c0c003ab86c1c0b0080034707058040c000a0683ee4d8782c120103001dec0b0b8240206003b18160c00818001a70d82c02063000034e4f0585c120103001c171100818001a0fb934362f05824020070006c168a4480034c00058981247030018165c13054120600382c180119818001a7
  | 7, 1, 14 => 0x5282c020600069b2e1b0581800140d1d5cd20b00818aa000d39581c0b048040c0070043c1609008001ed5f0d838160900801c1c0b00818001a0fbb241626048300c0070d82c02a20300034e1b07058120103001c9e1b0702c1201003800980b04804000f60702c1277008003ee0b04805440600065c001b05804001a08302ea009060040c007
  | 7, 1, 15 => 0xd858160103000e0e1b058040d6200069c1609060040c000cb86ec20b04804000f705824025b0300032e1b05970020007869e681b058040c000d382c180103180001a70d82c1360008001ee1b05825140100041c9e0b00818000f0d38001626048197e00691c3c16090081800f3105830020600069c001b05824021108306c167900818001a7
  | 7, 2, 0 => 0xd82c02060006964e0b061e4020600069c160103224001a0fb801500900818001f60d83816093000028e1b04804c00007815e0a0b048040c000fb86c020600069b20573206c16060005034f240d82c12010003de140b2e0240206003800161d048040c0060d82c18010300034e1b05824020600231c360b00818001a6db8381609060c00c007
  | 7, 2, 1 => 0x5830025b0300034e1b0582404010003dc360b04818001432b800160103000561a60d83816012a80034e1b6482c02060047dd720b048040c000fb800362604818000560d826aa01030000ae1b05804660630001c360b048048e0008386c300b04818001470d82c13630081800e1b0702cfc0900801c360b00818f4000d386c1c0b3b804001a7
  | 7, 2, 2 => 0xd82ec8010300034e0b0b824180600051c360b048040c003abb24160c00818009b70d82c0c000785034e1b9e02c120103001c004c05824020008306e980e05824020070d82c1201030012ce007b02c0206000698001b05b8402060030009e0b00818001a60d82c4c090300034e006482c1806000518000b048300c0057306c1c0b0480400627
  | 7, 2, 3 => 0xdb2416090003c28e0b048040c008f87dc3705058040c000d38004c0906018000562782c128a0081800e0e059f8120c00801c360b3c818001a3c386c16010003c34d970d82418010003c0ae1b6482dc40103001c9a1b05898120600386c12012d8001e0570582402060026c3ee4f048040c000d015c367f058040c000d38009a0b00818002b6
  | 7, 2, 4 => 0x5c86c16010300034e000d82c1289003d18360b048040c00b43cec360b04d180c007058040c000d07c32e0b048300206001d5c360b0b804c00032b800360b13024000f60003816170600400c1b05826ce0103001c36180585c026000386c160c008cc0c0070dbdc16170480400e1bb302c120103001c1626048300c000d386c160103594001a7
  | 7, 2, 5 => 0xd82c12e1008001ee0e2602c127700801c00d0058040c000d313c1609008001e1a70585c3a010300034e1b0702cf60900801c9e0b048048e0600386c1c0b04806520070d824020600014bae00059f812012a80181c0b04804001a0fb80016090300028196000601c0b0600400c4d05898120c03001c000b0b804c0000fb06c1c0b04d4402007
  | 7, 2, 6 => 0x2c1201030022ac1b82838160900051c2c0b048040c000fb86c1601030023e1a70d82c02810300034e1b0585d6e0103001c000b13024180007b038980b00818001a70002c180103000bac1b0481800140d015c9a0e0582402000fb86c160900af40c0070006de209008001ec1b05824020008345c165c0e824020600386d920b2e01800147
  | 7, 2, 7 => 0xd838160900cd400e002682c180600051836090081800ac02b86c300b3b8040c0078293016090081800e0b00818001a0fa85c360b04804000f2eb82cb80903000281f72782cb8010300034eb92682c180103001c360b0b9dc020600386ed20b048040c0073203816090095400e00058300c000a06989a1b04818001402b86d920b970040c007
  | 7, 2, 8 => 0xb586c16090081800e1b00818001a38015c16c4048040c000fb800160c0081800ac62686c1c0b0080034e0b9702402060007dc360b2e024f206003800360b00818b01a60d82d76090080158e690597012062a801c360b048001e140d386c176a04804000f71382c2e0c0081800e1b05824020600091c001b048001e1402b06c16e200818001a7
  | 7, 2, 9 => 0x6c5e0b0480028c000d82c122e0300181c0b0a824020600386c160900818004b70d8381609000523ee008d13016090080189a1b05824000f0a3800360b008cc00d960d99c1609008001eec63482c020600069eda1b058240206003800980b04818001462786c1201030000ae000d82c12017d03d8360b04db0020600386e960b00818001a7
  | 7, 2, 10 => 0xd82cb8060005034ec90585c180103001c360b04818001442386c1601b7818001a70d83816094980400e1b05804600600069c376e0582402060038009e0b060040c0060d82c13210300028e64058040c000d07dca61b058040c000d3802360b048040c00605830020600068f0e008782c1206000518d21b058240c003abd7c36090081800057
  | 7, 2, 11 => 0x2782c12016281800e180582402060007dc165c04830b606003cc5ec0b04804000f70d83816090300108e1b5002c120103001c360b04dc40206003990175004804aa0070c324160c0081800e4f058040c000d365c16091d8040c000fb86ee00b04804000f70d82c120103000e6e1b1a02c020600069e1e0b048040c004db838160900980001f7
  | 7, 2, 12 => 0x713016090080034e1b4e02c020600069c360b970040c000d393c360b04804000f70582418010300020e1b0702c12010027dc360903180001402b800162604818002b60d83816011980034e1b05804000f0d1c1c001b070bc12010031a416090081800197058240206001943ee1605830020600069c360b048b80c0008386c1601b9018001a7
  | 7, 2, 13 => 0xd81016090081800e003782c1201030018000b0491c0c002332601c0b048040c0070d8040c55000680ae1b1b02c120103001c160900818001987386c1c0ba802402007058040c00078683ee0b04830020007ab1c371d05824020600382e5ce3048040c0070d9f81201030000ae1b058053a0600069c17330b8300206003db81609060040c007
  | 7, 2, 14 => 0x58040c000d07d20e1b0585c020600069c360e05804c0000d39a4160c00818001a70582476010300032e1b058040c000d5cdd920b04804000f0fb82c2e090081800197000a016090081800c1b0585c127700801c001b0702c120025306c1c2f04804001073206c16012a80034e4d07130160900801c360e058240200ac3b18360b048001e147
  | 7, 2, 15 => 0xd82c1206000525ee1b05804aa0007869c0017060040c0002b06d920b2e21c0c0073486c12010003c0ae0b048040c000f951c360b00818001a32b86c300b00818001a76d13c16010300034e1b9882c120007851c360b03000281a6cb86c160c00818009b73f0241801030000ae1b0702c120100065c820b048040c003ab86c300b049dc02007
  | 7, 3, 0 => 0xd8240206948000ae1b05824600600041c163900818001a0fb86c161500818001a70006c68090081800c690d82c0c000d1e1c12010300034050fb82cb809060040c0070585c18010300034e1b058240206005d1c9e0b048040c002eb800ac0b048040c0066482cb801030003ee1b058040c006c069c360e059e402000d386c173900818001a7
  | 7, 3, 1 => 0x8532416090081800e5605824020600041c360b0081800660d386c1c0b0b82400147268240206000143ee1b0b824020007815c9a0b0b8300206003c141c0b04804001f72782c12060005034e1b6482c020007869c000b0483060060030001c0b0e824020060d838160c0080034e1b0597012060047dd920b06228020600386c1c0b0096c001a7
  | 7, 3, 2 => 0x3202402062a8000ae4c0585c120103001c1c4c05824026000386c1777048040c0070002cc2090081800c000585c18010003d8000b00818001a0cb06c300e05824001470d82c12b60081800e1b05dd8120103001c16170e824026000386c1c0b0480400a170dad416010300034e1bba82c120103001c1617048040c0073b86c2c0b3c8040c007
  | 7, 3, 3 => 0xd82c120600050bae1b0702c1201001d5c010905830020600306c5e0b0b824020070c13016090081800e1b9e038160900801c1609008001e1a0fb800360e31824020060d82c12010300092e1b0702c120100259c000e0582400140fb30c1617048040c0070013c1c0b0080034c0004804000f0287d89e0b00818a4000d386c2c0b060040c007
  | 7, 3, 4 => 0x10416090081800c1bb3038160900801c002f0582402000fb3181617060040c0072782c020600068e0e1b82838160100069c9a0b04804000f0fb86c1c0b2e16c0c0070c43c16090081800e1b058240206005e1e340b048300206003b18d20b2e0240c0070d82402069a8000ae0b04a28020600065c30c3058240206003c3c1617048040c007
  | 7, 3, 5 => 0x6c0200078680ac0b06228020600069c16090091c0c000cbb24160c00819220076d06c16090081800e1b05bcc020600069c360903000291f02b82cb80103000341f70d82c020630000caf090d82c12010003dc362f05804000f0d382c2a0900818007570d82c12010003ef4e1b0702d760900801c360b048040c00bcb93436010300034057
  | 7, 3, 6 => 0xd860160c0081800ec60582402000787dc9a1b05804000f0d3b24161d048040c0070d83816094500028e1b04a28020007815c004c058040c000d32c0360b008001e1a77b82c120c0081800e0900818c0000287dc360b0481800ac0a39901c0b048300200764c3c1609008001ee1b04a4c020600015c001b0702c00140d34c41617060040c007
  | 7, 3, 7 => 0x8d06c16091801800e1b0702c2e7700801c001b6482c4c0600313c160103154001a70583002470300034e1b058040cbf00069c360b3d824020008382e4c09060040c0070043c16010300034c4f0d82c120600051c001b1782c02000d306c160c00818006570702c120103000d4e690702c124703001c360b03000281a38386c02330300034057
  | 7, 3, 8 => 0x58040c000d3643ee1b048040c00ac015c360b1305c120600386c300e059dc0200782838980b0480400e0e0582418010003dc360b0b824023300386c16010003d5e1a70dd8416010300034e000585c0206000ad9930f05970020600386c176000818001a70dd401201030000ae1b05824000f0a47dc165c04818001f4839a4165c048300c007
  | 7, 3, 9 => 0xddec16090081800e1b00818c0000d015e470a05824020600386c1609008cc006576482c1206000503ee0005d4018010300189ec9058040c000d386c1c0b00800347870d82402470003c0ae000d82cb606001d58360e058240200123c4c9e0b00818001a70d82c02064880034e0b99874120103001d4a1b058040c000d3cc41609008001e1f7
  | 7, 3, 10 => 0x6306c16010003c34e1b0702cb8092d801c360e0582514890038001c4c05824001460d82c02330003c34e1b0582402000a041c820b2e0240206003cec360b048040c0070d82efa090081800e000589812060007dad61b0702c120100386c1201030000a1970d82c02060006af8e006482c4c0c030018160c008197e000d386d920b06004000f7
  | 7, 3, 11 => 0x23416090081800c1b0702c12000a211c360b04804c00032b86c1c0b008c0001a70585c120103000e6e1bb7038160900801c360b0315400140d386c300b04804c00070d9e40206000680ae00058541201030018360ba8024020007b93c360b00818007070002c18010300032c000d8381609170018c81b0702c123000382c4c17048300c007
  | 7, 3, 12 => 0xd83816091700020e1b9102c120103001c360b00b140c000d386c1601300001e1a70c0381609008003ee1b0702c137100801c373105804000f0d38003a0900818000560d8300206000680af3b05824180103001c165c0a824b606003800360e058251e0060d804b606000680ae1b058040d7e00069c000b048040c00473038161704804001f7
  | 7, 3, 13 => 0xd82eaa010300034f6e0702c120c00801c360900818000550b86d960b048040c0070da701c0b0080034e0e05824540103001c000b048040c002a31a4360e05804001a70d8381609180001ee0e05824180100041c361704818001402b86c1609008001e1970587412010300034e1b6482c0c000a069c001b058240c0042302c2e0906004c0007
  | 7, 3, 14 => 0x2782c12010300028ec905824020600455c00090300028050fb06c160900800201f70013c0206000680ac1b059e4020007869c0098058240206003000161706018001463486c16470300034e690d82e4c0903001cc80b2e0240255003934161d048040c0070582402060007cbae1b05824028900041d720b0b8300206003800360b13018001a6
  | 7, 3, 15 => 0x2693c16010300034e1b0c038160100069c360b2e025e606003800162606018001a62783816090081800e000587412010003d8360b06004000f0d386c1c0b0b804001a70d82cb85b03000eae1b05804b60007869c360900818007502b82c120600050341f70d82c12010344800e1b05dfc120103001c1c0b048040c0015b800362f0480400106
  | 7, 4, 0 => 0x1581c0b0480400d090d82c120600051e5a1b05824020600382c120c3b8040c007000381601000683ec002682c4c0c03001836bb048040c0002b86c1601c0818001a78986c16090081800e000d8382c09008018360b048040c00c039c8360b048040c0072682c1206000503ee1b0585c120007851c000b048040c430fb06c5e0b0480802007
  | 7, 4, 1 => 0x381609060c000c1b058240200079d5c1c0b04a2802000fb800360600050340562782c12010322400f1a3202c12012a801c360e05824600008380016091c818009060702cb8090600400e0005824000f0a07d8360b0081800920d3800360b70804000f60013c16010003c34c1b058040c000d175c360b048040c0081b82c120103001581f7
  | 7, 4, 2 => 0x2686c16060005034e1b0702c120100365c00690585412060033189e0b00818001a70d83817760480400e0e05824020600189c36c9058251e0600386c128a03000280572782c02330300034e560702c120100041c9e0b048040c000fb86c1782048040c007058040c000d1c03ee1b05ccc120103001cc809060040c0002bb261e0b0481800147
  | 7, 4, 3 => 0x702c120c0300028e1b04804000f49015c30c30702c12010038241801030001e0570c038980b0480400e1b058040c0056069c360b04e100206003934160c00818005d70d83816090080092e0b99824180103001c00a5058240206003000162604a900c0060de0c16090081800e0e2602c2e0900801c360b048040c008bb800160900a8800a16
  | 7, 4, 4 => 0xd838168a0080034e1b00818001a3c015c360b049dc600600386db80b00818001a72782c02063000034e0005b1002060007da62f6058040c000d382c120103000561970d82c13190081800f1a0702c120c00801c9f31058040c000d39bd920b048040c0070ddc016010300034e000d82d7601002b18160900d280c000fb800360b0003c281a6
  | 7, 4, 5 => 0x582402060007cc4e1b058cc0c000a069c360945019120002b86c980b0480400107058040c55000683ee1b05824020008409c36f6058040c000d386c1c0b2e024600072786c16010300034e1b058240c000a569d920b3f030020600386c1609ab8040c0070d83816170098000e1b9e82c120103001c9e0b048040c000cb86c160103000561a7
  | 7, 4, 6 => 0x2cb80c2d81800c690d838165c04801d920b00818001a0fb86c1c0b0091c001a7058300206000ac34e1b0702e4c0900801c000b04818002b573000360b0481800ad60d82ea0090300028e1b64858120103001c360b008cc001a6cb93c167900818001a70d82c1201030030aec60d82c0c000a069ebe1b058040c000d386cb8092d81800057
  | 7, 4, 7 => 0xd82c12060005032e1b0c038160c00801c000b06004000f56306c160103000350b70d82c0c600005034e000713016010006981617060040c0032b86e620b03000281a70d83816170600400e180585c180103001c360b008001e1a3c393c160c00818001a70b8240206000143ee1b04804000f56015cc81b05824020008393c16012d818001a7
  | 7, 4, 8 => 0xd82c12010003c96e0e2602c128a00801c361605804000f0d3b40360b00818001a70d8bc16090080158f1a0d838160918001c360b2e024b60007b86c16013000034d970002c120103000d4c69059702a0903001c000b048300c0056b00016b8048040c0060d82cfc010300034e690d8040c000d015c17260a824020600386c1609b6004000f7
  | 7, 4, 9 => 0xd8381609a000400f096482c180103001c000b0e8240c000a306c160c03000281a70d82c120103000aee0b3f030020600069c361700818001a02b82c2e09008001e1f75c82c3a090081800f2305824180103001c001b0c02cee0100306c167903000281a75402c1201030003ee1b05830020600175c360b048046606003800360b0b9dc02006
  | 7, 4, 10 => 0xd8101609008001ee1b6482c0c000a47dc360e0582402007a38001c0b0a824020060d82c12010004048e0000818001a0287d8360b048c00c000d382c120103558001f73486c16010003c34e0b04830023303001c37430582402060039909e0b048040c0079d86c1c0b0480400f090582402060007dc378705824020600386c16090081801867
  | 7, 4, 11 => 0x2c2e1d0098000c000d83816090021189e0b048040c0007b800160906229120062682c0206000683ee1b0585c020007869c360b049e4020600386c160903000287570d8d012010300034e09450040c000287dc9a1b058246006003cec1615048040c0070013c16060005034c5c04830020600015c360b0081a52000d3800167e048057e006
  | 7, 4, 12 => 0xd82f14090081800e0b88824020600065c16b82e024020600386f120b048040c0070002c122a0081800c0b0481800148f87de121b058040c000d386c16010003c346570d82c1201030026ce4f0d82c180103001c360e058269001003800360b048c0000f60002c120c0080020c1b058040c000d5e9c001b058245c0008306c1788048040c007
  | 7, 4, 13 => 0x3232416090095400e1b058040d3500069c1c0b048040c000cb82cb80906004000f764c3c16010300034e1b05ccc120194801c360b0bd80020600382c120c3c8040c007002601c0b0480400c1b0585c120100199c360bc5824020600382c120103000281970d82e22010300034e0005804000f0d07d8c80b00818aa000d386c120103001b2057
  | 7, 4, 14 => 0x8d06c1609008001ee1b058040c00a9069c360b00800cc0f0d39c8360e05824020070d82c12013881800e1b0b8040c6000015d8c0b00818001a0fb9bc360b048040c0070002c12c70081800c0b008cc0c000d07dc368a00818001a02b86c160900818013a70013c16090081800c4f058040c000d1e1c360e058257c06003800160900818002b6
  | 7, 4, 15 => 0x2993c16010300034e1b05970120100041c1c0b060040c000d3838165c0a824020070d83816090080206e000598412010003d8360b03000291f0d393c2c0b00818001a70d82c127903000f0e0e05824187700801c501b05824020600386c1609008180153784934160c0081800e0ba802402060007dc160c0081800140d386c1c0b048040c117
  | 7, 5, 0 => 0x702c1230030003ee4d0702c180103001d721b05824020600386c1c0b99824020076482c2a090081800e690d970120600015c360123818001a02b82c020630000341f70006c16091800020c1b93024020600015c3609008001e1402bcc4160103000341f70d82d26010300034e000daa01201030018c60b00818001a0fb82c12010322400197
  | 7, 5, 1 => 0xc02c3a090081800e1b058040d8c00069c160c0081912000d386c1609170040c007059e40206000683ee0005824020600189836f705824020007b9a49e0b00818001a78282c120c0081800e560d82c120103001c000b930300206003000ac0b0480400106058054406000683ef098782c120103001c3617060040c0002b86c168a008001e1a7
  | 7, 5, 2 => 0xd82c12060005020e0b060040c000d07dc160900818001f463990160900954001a70d82c02060056034e0b0096c0c000d07dd720b04830020600386c2c0b03000281a76482c120103000a8e1bc1838160900801c161d048040c0032bb0c1c0b048040c0070019012012a8000ac0b99854120103001c360ba80040c000d3801a40b048040c006
  | 7, 5, 3 => 0xd82c02060006832e4f05970120103001c16170481800140fb86c1c0b049dc600072782c2e010300034e1b05824000f56051c000b67024180600306d920b00818007570d82402890003c0ae0b2e0240206000adcd21b05970120007bc68360b04804001070d82526010003c0ae1b058048e0007869c360b93024020007be34360b00818001a7
  | 7, 5, 4 => 0x702c12010007cc4f3b0d82cb85b03001d601b0702c1201003cec360900818000570d82c2e0900a4400e1b07058020600069c3609a00040c0002b93c360e05804001a70d8240200078143ee00058982e0c030018360e058c00c000d3800360b04b580c0060006c1c0b2e16c00c0b0483002060026dc9a64058240255003bd8165c048040c007
  | 7, 5, 5 => 0xd838160900052b0e000585c180130001837050582460060038001609063580c0060585412010300034e00059702a5b03001816090081800750fb86c120103001e8057000541201030000ac003202c1201003618360bad824020600386c300b04805220070006c160130000cac690d82c0c000a069c361704804c00002b82c120c00818011f7
  | 7, 5, 6 => 0xd8d016090081800f3b0d82c12010003dc360b00818001a50b9341c0b04830020070d82c02870300034e4d05854120103001c360b0b81800140d382c12010300032a17ac86c1c0b0480400e530d82c120103001cc8c90583002060039bc160900818009b70006c16094980124c000587402060006981c0b0483002000d3904360b048040c007
  | 7, 5, 7 => 0xd85812010300136e1b058240206002f1e460b0a824020600386c1c0b130240c0070713016091801800e1b0702c120119801c000b0a824020007b000160600050341f69d9a416092381800e1605824180103001c360bc70240206003800368804804000f62782c120103001b2e1b04d20020600015c000e058240200353000d20e058248e006
  | 7, 5, 8 => 0xd82cb8170098000e1b0761c160900801cc80b048040c000cb86e1e0b00818001a72782d14010300034f300d82c120103001c374405824020007b82cb80906018001470006c165c7981800c1b05824029d03001c160900af40c000fbb24160c00818000f70d82c020600068eae1b2602c020600069c360b62024020600386d380b048040c007
  | 7, 5, 9 => 0xd82c120103000cae1b05ddc120600051c360bc78040c000d38004e0b130240c0062e0541201030000aeda2782c120103001c362705824020007b86c16095b804000f70d8382c090080034e1b05824760103001c36c905970b606003c68360b04818001470d83816091800034e0b97024180103001c1c0b13024180600386c16bb00818001a7
  | 7, 5, 10 => 0xd82e665c2d81800e1b0702f100900801c000b048040c006fb02c2e09060040c0070702c120c0098000e1b99824020600015c000b130240c5500306c1c0b049e4020070582402060003c32e6405830020600069c160900af40c000cb86c173304e040c0070d82c1277008001ee4d0d838160918001c16010300034780fb93c160123818001a7
  | 7, 5, 11 => 0xdaec12010003c0ae0b048040c000807dc160900818001948386c160900e400c0073206c1c0b0480028e0b04830020600195cc81b04804000f02b8001c0b048a8020060b02c0206000683ef3c2602c120103001c360b0b8251e060038601609060040c0071382c120c008001ee0b2e024b6060007dc360b4501800140d382c180152018001a7
  | 7, 5, 12 => 0xd82c12010300322e000702c1201000ad94a0b048040c000d382c1201030003e7377bb4816090081800e1b05804000f49069c000b00818002b0cb1a5920b0491c0c0070583002060003c34e1b0702c1201002c9c360e0580400140d382cb81504804000f705824020007ab03ee1b058040c000d241c3618058251e0600386dee0b0481800147
  | 7, 5, 13 => 0x582472010300032e000d970b606000158360e05824000f0a38a01617048040c0070002dc6090081800c69058040c000d07dc360b0b824020056386c178204804000f70d82cb8790300034ec90582418010003dc360b960040c000d386c173304804000f70013c1c0b0480400c4f05824020629001c360b048040c002a380016090081800196
  | 7, 5, 14 => 0xd83816091818000e4f058240206001c1c360b00818001a08386c160900954001075c99016090095400e2805824020600195d601b048040c0002b86dee0b0b804c00070006c16090081822c1b05824ee0100041c360b2e16c0c000d386c163900818001a705ccd70090081800e1b05a280c8900069c9e1b00818001a02b86c1792048040c007
  | 7, 5, 15 => 0x5c86c160900cd400e1b0c02c123003001d920b2e030020600382c2e0103000341f7002c01609008015ec1b0702c028900069c360b008001eac0d3934360b2e16c0c0070d82c12010003ea8e1b6482c128a44801c006405824aa000a3000160c00818001a60002c12010300118c1b05898180600069c360d05824020600386c1617048c00c007
  | 7, 6, 0 => 0x8283816090600400e000d82cb85b0003d8ac1b0702c1201003d643609008180005705824ee2a0081800e0b2e02402060037dc000b048c00c000fb4dc360b00818001a70d8381601000683ee4f058058a0600069c000b04804aa005932e4360e05824020070d82c12010304420e09060040c000d015c360903000295802b8381609008003e197
  | 7, 6, 1 => 0x9d86c16090300028e4d04830020600015c360b9982514890038001c0b04804006260dc8c165c2d81800e4f0d82c020007869c000b048040c0073b03816170e82402007
  | 8, 0, 0 => 0x6c160900819220070006c1609008001eaf70006ec20b048040c0070006c165c00818001a70006c1609b00040c0076306c160900818001a80002c120c0091c0c0070006c1609008197e0070d82c120119818001a8000021e0b048040c00600000362f058240200600134360b04804000f70db241609060040c0080db2416090096c0c00800000980b048040c006002c0360b04804000f7
  | 8, 0, 1 => 0x6c16010300034d970006c120c00818000570006c12012d818000570006c16090081afc0070d82c127900818001a80006c1c0b04804600070006c160903154001472686c160900818c00082686e620b048040c00800318360b04804000f70d82c120103180001a80002c120c008197e0070dcc4160900818001a80d82cb809450040c0080006c1201031800005763134360b048040c008
  | 8, 0, 2 => 0x6306c160900818c00080d83816090081800148001a4360b0491c0c0079d9a4360b048040c0082686c1609060040c0082686c16090096c0c00800000360b130240c0060006c1609aa8040c0070db24160900818009b8001a4360e05824020070d82c120c00818001a80006d920b04818001470dc8e620b048040c0080006c160900980000f70d82c12012d818001a80006e620b04804000f7
  | 8, 0, 3 => 0x134360b04818001475c934360b048040c0080d838160900818001f80006c160903000281a700000360903000280560d838160900819120080d82c1201030001eac80006c160900818005d7000001c0b04804001f60dcc4160900818c00080006c300e0582402007000001626048300c0060006c160906004000f70006c1c0b0b824020070006c16090096c000f70013c160900818001a7
  | 8, 0, 4 => 0xdc16620b048040c0080002c120103154001f70db241617048040c0080006dec0b048040c0070013c360b048040c0070d82c120103000347880006c160103000347070006c160900818002b70006c1c0b04a2802007004c5ec0b048040c0070006ee00b048040c0070d82c2e0900818aa00800000360b048001e1460006c16090081800ac73486d920b048040c00800000360e05804001a6
  | 8, 0, 5 => 0xd82c2e1d048040c0080006c160103154001a70006c167e048040c007001a4360900818000570006c160903180001470d82c1201030003e198000001c4c05824020060006e620b04818001470d82e6617048040c00800324160900818001f70006c1c0b048048e0070002c120c00818002b70d858160900818001a80d861920b048040c00800318360b04818001470057c360b048040c007
  | 8, 0, 6 => 0x6c16090081a520070002c120103000341f72686c1617048040c008000001201030000a1f6000001617060040c0060db241609450040c008001a4360b04804000f70d82c2e0900818001a83206c1c0b048040c0080006c160906018001470002cfc09060040c0070006c2e0900818000570006d920b00818001a7269a4360b048040c0080d838980b048040c0083486c160900818001a8
  | 8, 0, 7 => 0x134360b00818001a70006c128a00818000570006c16090081a6a007003261e0b048040c0076306c1617048040c00800000360103000340560006c1711048040c007000001609008001e1f600190160900818aa00700424360b048040c0070006c160900818017a70db2416090091c0c00800134160900818001f70006c161704804000f70d82e6609450040c0080d838160900818000f8
  | 8, 0, 8 => 0x4c4160900818001f70d82cb8090081a520080006c1609498040c0070018c160900818001f700000360b008001e1a62686c1609450040c008000381609060040c0070d838160900818001080006c160903000291f70d82c2e0900818c00080002c120c00818001470dcc41617048040c0080006c160900818015270d82c128a00818001a80db241609008192200800318160900818001f7
  | 8, 0, 9 => 0x6c160900818015870002c12012d818001f70006c1750048040c0070006c16090081b180070002c120c00819120072686c16090091c0c00800318360b00818001a70d82c2e09060040c0080006c160119818001a70d82c2e090096c0c0080002c120151018001f70006c160945004000f70d82c120123818001a80006d920b060040c0070006c120123818000570002c120103180001f7
  | 8, 0, 10 => 0x5c86c1617048040c00800000161d048040c0060006c160c00818001a70006c16012d818001a70006c167900818001a7001a4360b04818001470dcc41609450040c0080006c1c0b048c00c0070006c160900818001970006c160103180001a70d838165c048040c0080006e620b00818001a70006c16090091c000f700634360b048040c0076306c1609450040c0080002c120c00818001f7
  | 8, 0, 11 => 0x6c160945018001470002c120c00a900c007001901609060040c00700000360b03000281a60dc141609450040c0080006c16bb048040c0070006e1e0b048040c0070006c160900818007570006c980b048040c00700000160903000281f6000009e0b00818001a600134360b060040c0070006c16090081800a178d06c1c0b048040c0080006c161704818001470d82cb80900818001f8
  | 8, 0, 12 => 0xd8601617048040c0080006c2c0b00818001a72786c160900818001a80006c165c0496c0c0070006c16091c8040c0070006c160945019120073206c165c048040c008001a4160900818001f70006c1609960040c0070006c160103000347870d82cb80900818007580006c1609008001e9270002c120c00818000f73486c1617048040c0080006c1c0b04804001472686c160900818005d8
  | 8, 0, 13 => 0xdb24160900818001480006c161700818001a70d838160900818aa0080d83816093b8040c0088486d920b048040c0088d190360b048040c008001a4360b00818001a7004dc360b048040c0070d82cb80900818000f80006c1c0b04804001f70002c2e0900818001f70006c1c0b04805120070006c1609008001eac70006c1626048300c0070d82c2e0900818006580006c16090081800107
  | 8, 0, 14 => 0x6c1c4c05824020070006c120103000280570002c120123818001f70db24160900818001f80006c16090081800d970d82ea00900818aa00800468360b048040c0070d82c2e090091c0c0080db24160900819120080002c4c09060040c0070002c128a00818001f70002cb809060040c00700000160103000341f60d82c2e09450040c0080006c1626048040c00700000360b048c00c006
  | 8, 0, 15 => 0x6c1c0b04804000f70006c12010322400057001a4360b2e0240c0070006c160123818001a70006c1726048040c0070006c1609008001e1472686c1c0b048040c0082686c16090081a6a0080006dee0b048040c0072686c1609008180014800190360e05824020070d838160900818001a80006c161700818c00070006c168a00818001a784934360b048040c0080d82c120103000281a8
  | 8, 1, 0 => 0xd838160900818c0008004ec360b048040c0070006c1609a08040c0070006c1609a00040c0070006c1609008001e1f70006c160900a24000f70006c160949804000f72686c160900818001f80db24160900a1c0c00800000c80b04804aa0062686c160900819120080d82c120103000341f80006c1201030000a1f784b18360b048040c0080006c1617060040c0070d82c120103224001a8
  | 8, 1, 1 => 0x6c4e0b048040c0070006c16095b8040c0070db24160900818000f80006c1609a40040c0070d8381609060040c0080d83816090096c0c0080006e880b048040c0070d82c2e0900e040c008000001c0b04830020060006c16090081800f473206d920b048040c008000001615048040c0060006c160900818007070006c1c0b04804001070006c161704804c00070db261e0b048040c008
  | 8, 1, 2 => 0x6c1c0b04818001470006c1201030001e057003241609060040c0070006c1733048040c00726990360b048040c0080002cb815048040c0070002c120c00818aa0070dc141c0b048040c0083206c160900818001a800190360900818000579d86c165c048040c00800000360e05824600060009c1609060040c0070006c1c0b2e024020070006c160900818004670006c16093b8040c007
  | 8, 1, 3 => 0x2c0360b048040c0070db24165c048040c0080006c160903000281f70013c360b00818001a700000360b2e16c0c00663190360b048040c0080d82cb80900818aa0080006c5e0b048040c0070006c160900818015472686c160900818000f80006c161d048040c0070006c160903000295270006c16bb04804000f700190360b04804000f700468360e05824020070d82c1201030001e1a8
  | 8, 1, 4 => 0x160906004000f60006c1609008cc0c0073486c1c0b048040c00800000d20b0491c0c0060dcc4160900818000f8001341609060040c0070006e460b048040c00700564360b048040c0070d8381609008c00c0080006c16090081800af70d82e665c048040c0080002c120c00818001a70006c160903000295876306c160900818000f800000120c00818000563206e620b048040c008
  | 8, 1, 5 => 0x6c16093c8040c007001a4160900818aa00700038160900818001f70006c160900a880c0072686c165c048040c00800000360b04804001060d8601c0b048040c0080002c120103000281f7003181609060040c0070002e220900818001f700000360b04a29120060d8381617048040c0080006cc60b048040c0070d82cb80900818001a80006cb80900818000570d82c2e090081800148
  | 8, 1, 6 => 0x6306c165c048040c0080006c1c0b049dc020070006c16090081800b270006c160103000281a70002c120103224001f70d82c12010300034d980d82c2e0900818001f800190360b04818001475c990360b048040c0080dc8c165c048040c0080006c16090081ac40070d82c2e0900819120080006c165c04804000f7004d0360b048040c0070002c120c00818c0007004c41609060040c007
  | 8, 1, 7 => 0x6c160103000341f78d318360b048040c008002e4360b048040c0070002c1201030003e1970006c160103224001a70006e0a0b048040c0070d82cb80900818c00080d8381609450040c0080dcc4165c048040c0080006c1609030001e14700001ec0b048040c006000009e0b048040c0060006c1c0b00818001a70002c120c0096c0c00700000160900818002b60006c1c0b04804aa007
  | 8, 1, 8 => 0xdbdc160900818c00080006e960b048040c0073206c1617048040c00800134360e05824020070006c1609710040c0070db24160900818aa0080006c1c0b04804001a700000360b0b804c00060002c1201030003ea1700000160906018001460006c160900818011f700038980b048040c0070006c160900818009b70d82cb809060040c0080002c2e1d048040c0070d83816090091c0c008
  | 8, 1, 9 => 0x6c1c0b04804c0007001a41609060040c00700190360b00818001a700190360b04804aa0070d82c120103154001a80006c120103154000570002c1201030001e1f72686c160900d180c0080006c172e048040c0070d82c2e0900818000f80006c165c048180014700190160900818001f70006c2c0b048040c0079d934360b048040c00800318d20b048040c0070d82c12010300034708
  | 8, 1, 10 => 0x6c1c0b04830020070006c1c0b04804b60070002c123900818001f70006c1615048040c0070002c2e09060040c0070006c1601030001e1a70006c16090081800d870006c16099c8040c0070006c160900954000f72686d920b048040c00800001920b060040c0060006c160900818006570006c300b048040c0070db24160900818001a82686c160900818aa0080002c1201030003e907
  | 8, 1, 11 => 0x6c1609798040c0070002cb80900818001f72686c160900818001a80006c5e0b04804000f70db24160900818c000800000160c00818001a600134360900818000570006e0a0e05824020070d82cb817048040c0080006c120103000340570006d920b2e0040c00700000160900818001963486c165c048040c0080006c160900818006670dc8d920b048040c0080006d920b04804000f7
  | 8, 1, 12 => 0x6c1609008001e1a70d82cb815048040c00800000360e0582400146000003609008001e0560002c120c450040c007000009a0b060040c006
  | 9, 0, 0 => 0x6306c16090081800e000d82c12010003d89a1b05824020600386c160900818001a70006c1201030000ac1b6482c120103001c360b048040c55003800360e05824020060d82cb8090081800e00058241801030018360b048040c0007b990360b048040c0070d82c1201030003ee1b05824020644801c360e05824020600386c16090081800147
  | 9, 0, 1 => 0x1b05824024703001c360b04a280206003800360b00818001a60002c1201030003ec1b0585c120103001cd21b058240206003800360b04818001460d82c120c0081800e1b05824025b03001c360b048040c6000386e620b048040c007
  | 10, 0, 0 => 0x360b048040c006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f80001f0fffe3f818719d03003ffff801dffffc00007fe200003ffe78010fcf0000007e02000038fe00010fc00007070000e0e
  | 0, 1 => 0x1c07e78e62fcffff8187fff030fc00007fe2fff03f8000010000fc00007fe200003ffe70010fce03f8007e1f0000007e70000fce
  | 0, 2 => 0xe3f8187f9f030fc07ffffe2fff03ffe00010000fc701fffef03f03f800001000003f80000100000007e78000fcf0007e78000fcf
  | 0, 3 => 0x7feffffe3f8180e72fcfe3f81800100001fffe7f07dfcfffffff8010000fc07ff81e0fff0000007e0f000fff8187fff030
  | 0, 4 => 0xfff8007ff200003ffe00010fc0fff81800100000000000000000fff8180010fcf03ffff8010fff038807801000fff881f81f003f
  | 0, 5 => 0xfc07e7ffe2fcf038fe78010fcffff818ffff0311f88078e7200ffc07ffffeffff03f8000010000fc001801e0030ffffff8070fcf
  | 0, 6 => 0x3f8000010ffffc07e7ffe2fcffc07ffffefffffc00187fe2030fffffff1fdfff038800001000003ffe00010fc00388000010000
  | 0, 7 => 0x3ffe7fe1ffcf03f8000070fcffc07e7ffe2fcf038fe78010fcf038fe07e1ffc00007070000e0e038fe07fffffffff8f8ffff031
  | 0, 8 => 0x38fe000100000000007fef03f1fffe78070fcfe000180f820300007070000fce038fe07fff03fffffff81f003f1c07e7f18d030
  | 0, 9 => 0xffffff81f0fffffffff8010fcffffffffe1f000fff81800100001c00000e62000fc77ffffefffffc001801e0030fff80001f0000
  | 0, 10 => 0xfc07ff81e0fffffffff8010fcfe3f81800100000000007fef000fffffff1fdfffe3f8180190030fc07fffe0f000038fe78010fc0
  | 0, 11 => 0xfc07ff8060fcf03f8007fff03000000001e0fff03ffe07e1ffc0038800001000003ffff8010fcfffffff8010fce0007e70000fce
  | 0, 12 => 0xfc07e07fe2fc0fc07ff8fe2fff1c07e78060fcffffffff19d030fc00007feffff0000007fef0301fffe7801000003f800701d000
  | 0, 13 => 0xffffff8010ffffff818ffff031038fe00010fc0e000187f8f030ffffff81f0fff0007e7ffeffffffffff8010fc0fc701fffef030
  | 0, 14 => 0x3f8007e1f00003ffe00010fc0fc001f81e003f0000007feffc00000007f8f030ffffffffff030e3fffff19dffffc07ff8000000
  | 0, 15 => 0xfc07ff8000000e3f818719d030fc00187fef0300000007fef00003ffe7fe1ffcfe000187180030ff8fff81f0fff0007e00000fc0
  | 1, 0 => 0x388000010000fc70187fef0300000007fef030fc70187fef030038fe00010fcfffffff81f0fff038fe00010000fff81801f0030
  | 1, 1 => 0x3880000100000000007fe2fc0ffffff801d03f0000007e0ffc00000007e0f000e3fff8719dff003880000100001c00007e62000
  | 1, 2 => 0xffffff8010fc00007e78000fcfffffff81f003003f800001d0001f8fe78e72fcf0007e00000fc0e3f800719d0000000000000fc0
  | 1, 3 => 0xfcfffffff807000fffffff81f0ffffffffffffffff0007ff8000fff0007e78000e0e0007e70000fcefffff80010000
  | 1, 4 => 0xffffff8010fff03ffe7801dfcfffffff81900300388000010000ffffff801000fe3f8187ffffff000000718d030fc001fffe203f
  | 1, 5 => 0x1c07e780000000007e00000fc0fc001fffef03f0000000e02000fc00007fef0000007e07e0ffc0fff81f81f003ffc00007fef030
  | 1, 6 => 0x3f8007e120000000007e0f000fc07ffffe2000fc07ff8180030e3f818719d0300000000e62fcfff8fff8010000ffffff8e72fcf
  | 1, 7 => 0x3f8000010000038fe00010000e3f8187f9f030000007800000f1fffe7fe7ffcf0007070000e0effffffff9f030e3fff80010000
  | 1, 8 => 0x388000010000fffffffff2000038fe00010fc003f8007f9f030fff81800100000000007e0f000e3f81871fdfffffffff8190ff0
  | 1, 9 => 0xfff81fffff03f0000007e0f000ffffff8010fc0fc00007fef0000007e07fefffffff8007fff000038fe00010fc0
  | 1, 10 => 0xfff03ffe00010fc0fff818ffff031ffffff81f0fff0000007f8fff0fff80000100000007e00000fc0ffffff8010fc0
  | 1, 11 => 0xfc001fffeffffffffff8010fcffc07fff1edffffc07e07fe2fc0fc07ff8000fc0ffffff81f0fffe0001801800301c07e7ffeffff
  | 1, 12 => 0x1c07e7ffeffff03f8007e1ffc0fc00187fe20000007070000e0e03f800001000003f800701d00003f8000e12000fc001f81e0fff
  | 1, 13 => 0xfc00007fe2000ffffff80100000000000060fcf0007e70000fcee3f81801900300007078000e0f0000007e6ffcfff8fff81f0fff
  | 1, 14 => 0xfff8007fff000ff8fe000100000000007fef03f1c00078e6200f03f80000100000000007fefff0fc00000e62000ffffff8010000
  | 1, 15 => 0xff88000010000ffffff801d000ffffff81f0fc00070007e0f0000007e78000fcf0007e70000fce0007070000fcffc07e78000000
  | 2, 0 => 0xe000187fefffffc00007fef000fffff87fffff0ff8fe001f0fc0fc07ff81e0fff0007e78000000038fe78010fcffc00007fe2000
  | 2, 1 => 0xfff8000010000000000700d00000701fffeffffffffff8010000fc07ff81e0000ffffe00010000ffffffffff0000007e00000fc0
  | 2, 2 => 0x1c07e781e0ffffc07e7ffe20000007ffffeffffffffff8010fcefffffffff2fffff8fff81f0fff03f8007ffffff03ffe78010000
  | 2, 3 => 0x70007e0f000038fe00e12fc0ff8ffffff2fffffffff801003fff88000010000ffffffffff030ff8fff81f0fffffffff8010fc0
  | 2, 4 => 0x1c07e78e6200003ffe07e1f000fff8007fff000ffffff8e12000ffffe07ffffc0fc70187fef030e3f8187f9f030e388180190030
  | 2, 5 => 0xe070187f8f03003f8007e1f000fffffffe1f000e3fff80010fc0fc07e001e0fc0ff8fff8010fc003f800701d000fff8007fff000
  | 2, 6 => 0xffffff80100000007e00e02fc0e3f818701d000fffffffff2fc0e3fff87f9fff0e3f8007f9f000ff8fe07ff2fc0ffffffffffff0
  | 2, 7 => 0xffffffff9fff003f8007e1f000fc70007fef000fff8187e1f000fffffffe1ffc01c07e78e0200003f800701d0001c07e00e62fc0
  | 2, 8 => 0xffffffffff000038fe00010000e3fff87e1f000fff8187ff2000ffffe07e1f000e007f80180ff0e3fff8001000003ffe0701dfc0
  | 2, 9 => 0xfffffffffffc0ffffff8010000fff8187fff000fff8187fff030ff8fe07ff20000388007e1f000e3fff8719dff0e3f818719d030
  | 2, 10 => 0xfffffff1fdfff03f8007e1f000e3fff8719d030000000000dffffc70007fef000fc701f800000003f8007e1f000e3f8187e1f000
  | 2, 11 => 0xfffffff01d00000000001e003ffff8007fff0001c0007806000fe3f8187f9f030fc701ffe0f000fffffff19dff0e07018718d030
  | 2, 12 => 0x38fff8010ffffffff87fff030038fe00010fc0e38ff80190ff01f8fe78070fcfe388007190000ff88007ff20000388007e12000
  | 2, 13 => 0xfffffff19d030fff8187fff030fffffffe1f0000388000e12000fffffffe1f00003ffe07e1ffc0ffffe07ffffc0000000000d000
  | 2, 14 => 0xfff81ffe1f00003ffe07e1ffc0fff8187fff0000000007e0f0000000000000000038fe0001000003f8007e1f000ff88007ff2000
  | 2, 15 => 0xe3f8187f9f000e3f8180010000e3fff87e1ffc0e000180000000fff8007fff00000701f800d03f007000000d00000001f800003f
  | 3, 0 => 0xfff8187e1f0000007ff8000fff0000000e02000038fe001f0ffffffff87fffff01fffe7fe1f00003880000100000000007e0f000
  | 3, 1 => 0xff8fff8010000e3fff87f9f030ffffff8010000e3f8187190000e3f8187e1f000e3f8187f9f030ffffe07fff00003f8007e1f000
  | 3, 2 => 0xe3f8187f9f0300000000e02000fff81ff1fd03f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x93f242c9e0b7ae36939719c27201bb7b801f6f7fed6c6ffe3d8d93f242c80348592d242fe034854b8ff02558fe025270f12a4e1e
  | 0, 1 => 0x1c96c68e63d8dff6dbd7ffcb7afe44847fe0b7a93f242c800000fe44847fe0908fffffffffcffe93f242fe1f4856d2fbf37fcffe
  | 0, 2 => 0xf3fb7bff9f6f7fe4dbd7fe0b7adbfff2c800000b4700fdaa701f93f242c80348593f242da0748525b74f92a7e9f0092428003485
  | 0, 3 => 0x37fffffe369394663d8df3fb7bc8000008f6484707c908ffffffc8000006c0dbd01e0b7a000000361f485fffffffffffff
  | 0, 4 => 0xfff6c6ffe0908dbfff2ed58fe0ff6dbd5aa4a1a0092428003485ff6dbd480348593fb7bc8002724b1db2a55bb6527824d24b849a
  | 0, 5 => 0xfed6c6ffe3d8d4b9ff2a55bfe592d040c803001571936ab3b26d6c0dbd37fffff93600048000006c9fff81e3fffffffffc860908
  | 0, 6 => 0x93f242c800272fe44847fe09086c0dbd37fcb7afe4dbd7fe0b7aef6dbd71fcb7a6f2dbd37fcb7adbfff2ed5bfe54b0db02558b60
  | 0, 7 => 0x9360007e1c00093f242c860908fff7cfffe7f9f6fbfffb7fffff4b8ff0375ffe525270f36bce9e4b8ff037fffffdad8f0c803001
  | 0, 8 => 0x4b8ff0000000000000012a701f9ff6c6c860908709b7b8f836f725270f37fcffe4b8ff012a701fffffffc8a001a1c96c6b99c272
  | 0, 9 => 0xffffffc9e0b7affffffdaa7e9ffffffffe1f485ff6dbd48000001c96c68e63d8db4f24fdaa749f6c0dbd01e0b7afff6c6c9e0908
  | 0, 10 => 0x2c048d00e091affffffc803485e36939400000000000037ffd8dfffffff9fcb7ae3693941802726c0dbd361f4854b9ff2a558fe0
  | 0, 11 => 0x6c0dbd006090893f242fffffff00000001e0b7adbfff2ff5ffe5038240241848001bb7b8003485ffffffdbe4f7e6d2fbf13e4f7e
  | 0, 12 => 0xfec6c47fe0d887c9fff8fe3fff0c04840060908fffffff99c272fe44847ffffff00000037fcb7a9ff6c6c800000836000701c000
  | 0, 13 => 0xffffffc80027292d040ec1b0814b9ff2a55bfe5600939379f6f7ffffffc9e3fff009242b7fffffffffffed58fe0b4700fdaa401a
  | 0, 14 => 0x9360007e1c000dbfff2c940b6024000d00a001a00000037fffed000000379f6f7fffffffffffffe36939719c2726c0dbd0000000
  | 0, 15 => 0xfe4dbd4800000f3fb7bf99c2726c0dbd37fcb7a00000037fc90893f242fe1f485e2493971802726f8ffd25f8ffa480db00140b60
  | 1, 0 => 0x4b86c02558d80b4700fdaa701f00000037fffffb4600d5aa401a4b8ff0255bfe5ff6dbd49e0b7a4b8ff02540900ff6dbd49e0b7a
  | 1, 1 => 0x4b8ff02558fe000000037f8fe8ffffffc807017000000375ffe5009242b61f485ebeff975dcff243093021182609e44847e60908
  | 1, 2 => 0xffffffc8004800000000000000ffffffc9e0b7a93f242c8070055f9ff6af7bfed0886c00440d80e36000719c0000000002558fe0
  | 1, 3 => 0x3485ffffffc820008ef6dbd41e0b7aff6dbd7ffcb7a000939000027225b74f92a4e1e6f2fbf37e4f7effeffd4800000
  | 1, 4 => 0xffffffc8036f701b242801f485ffffffc9802720382400000000ffffffc803005e3693977fffff000000319c272fe448d7fe091a
  | 1, 5 => 0x1c96c68800000480db02558fe024000d12a701f1092428e034856c048437ffd8d480db0375ffe5b7f24fc8a001afe44847ffcb7a
  | 1, 6 => 0x93f242fe000009240007e1f485fe4dbd7fe09086c0dbd0180272e36939759c6f20000000663d8dffcffd4800000ffffffce63d8d
  | 1, 7 => 0x83600040000004b8ff02558b60e36939779f6f700100280030059ff6c6fe7fd8d652f3f13a4e7effffffff9f6f7fbfffbc800000
  | 1, 8 => 0x93c2404800000ffffffffe09084b8ff00140b6093f242ff9f6f7ffffffc800000000000371f6e5e3693971fcb7affffffc9c0b72
  | 1, 9 => 0x2418480b7f24fdaa701f000000361c000ffffffcc40d80fe44847fffd8d480db037ffffffff6c6ffffd8d4b0db02558b60
  | 1, 10 => 0x272cbeff06558fe0d25830e91b061ffffffc8e091a00000037dfff7ff648448000000082400000480ffffffc940b60
  | 1, 11 => 0x24000d37fffffffffffc8000006c0dbd31fcb7afe4db47fe0b686c0dbd0140b60ffffffedf8ffa60093901802721c96c6bffffff
  | 1, 12 => 0xc048437fffff93f242ff5ffe5fe4dbd7fe090825b74f92a7e9fd3fb72c80000093f242f81c00093f242ce0348524000d01e0b7a
  | 1, 13 => 0xfe4db47fe0b68ffffffc803485000000006090825a74f12a4e9ef3fb7bc98027225370f92a7e1f000000367fd8dffcffd49e0b7a
  | 1, 14 => 0xff64847ffc908ffcff4480000000000036bf49f1410068a2300d93f242ec1848000000037fcffafe44844e60908ffffffc900260
  | 1, 15 => 0xffc6c44800000ffffffc807005ffffffc9e0b68003002b61f48525270f12a4e1e2da7cf16e4f9e25270f12a7e9ffed6c6c800000
  | 2, 0 => 0x60093937ffffffe44847ffc908ffeffd7ffcffaffcff449e0b686c9fff81e3fff00924280000004b8ff02558fe0fe44847ff8d88
  | 2, 1 => 0xfff6c6c800000000000301c00000300bb7fffffff6dbd48000006c0dbd01e0908fffff6c800000ffffffffffd8d4a0db02540b60
  | 2, 2 => 0xc048401e0b7afed6c6ffe090800093937fffffffffffdee4f9effffffffe0b7a6f0dbd21f8b7a93f242fffffff93f242c800000
  | 2, 3 => 0x907002da070055b9ff2af5bfe5ffcffd7ff8ffaffffffc800012ff4db44800000fffffffffcb7a6f8ffd01e0b7affffffed40b60
  | 2, 4 => 0x1c96c68e60908dbfff2fe1f485ff6db47ffcb68ffffffce03485fffff6fffffedfe648d7fe491af3793bfb9f2776309392198272
  | 2, 5 => 0xb0700bda87017d3fb72ff1f6e5ffffffda07005ebeff96558fe06c0db401e0b686f8ffd2558fe0c36930711c260ffe6c47ffcd88
  | 2, 6 => 0xffffffec184801896c28e43d85e36939701c000fffffffff8fe8fbfffbffdfff7f3fb72ff9f6e5ffcff47ff8fe8fffffffffcffa
  | 2, 7 => 0xffffffffdfff7dbfff2ff5ffe5fe7486ffe790dfffffffe1f485ffffffff5ffe51c96c68e0348583e240741c4801c86c40e60d88
  | 2, 8 => 0xfffffffffc9084b8ff02418480fbfffbfe1f485ff6dbd7fe0908fffff6fe1f485680db901c0b72ebeff94000000cbeff0755cfe0
  | 2, 9 => 0xfffffffffffedef6dbd4000000ffffffffffd8dffeffd7ffcffaffcff47fe0908038240361f485eb6db971dcb72e3eb79759c6f2
  | 2, 10 => 0xefeffd75fcffa836000761f485ebeff9719c272000000001f6f7b47006daa700db4700fc80000093f242fe1c000f3fb7bfe1f485
  | 2, 11 => 0xfffffff81c00000000000a001afff6c6fffc9080400040020008b3f24bfe9f497b4700fda07005fffffffddcff2a060095084012
  | 2, 12 => 0x4b8ff92558ff2ffeffd7ffcb7a4b0db02158b606b8ff925d8ff24f8ff42578fe8e349307198260ffc6c47ff8d8893c2407e18480
  | 2, 13 => 0xef6dbd719c272fffffffffcb7affffffff1f6e5139242ae1b485fffffffe1c0009bf6c2fe5fd85ffeff47ffcfe8000000001f485
  | 2, 14 => 0xb7f24ffe1f485dbeff07f5cfe0ff6dbd7ffc908000000120700540093001002604b8ff0211826093e2407e1c480ff4db47ff8b68
  | 2, 15 => 0xf3fb7bff9f485e369396118260fbfffbff5ffe56009390000000fffff6fffffed00300b800701700300280070050000090000012
  | 3, 0 => 0xff6dbd7e1c000009b7b80036f71010028a030054b8ff025f8ffafffffffffffff9ff6c6fe1f485438b7025186e0109242be1f485
  | 3, 1 => 0x6f8ffd0000000fbfffbff9f6f7ffffffe918260e369397180000f3fb7bff1f6e5f3fb7bff9c272fffff6ffffd8ddb6db07f5cb60
  | 3, 2 => 0xf3eb797f9c6f20000000603485e7693d71bc27a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 403 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 403 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 403 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 403 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 100
  | 6 => 2593
  | 7 => 5047
  | 8 => 881
  | 9 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa3e898bea2278ce29f6cfd429f5a76c79f36a4059acf72cd996359d5985e4497974349d1933409549254a12a91262c628ef611028e0dd5358c2550a9894edb3189380da880a742ae7fe4f69f7fdc59607f0199997e2822a27d4f84c87761b22d7678369675ad830e73f85377736cca067349c7856f7e328d676d3ac45d24d80e5c63f4a25bc1065f5078d5ed4cd75e004ba9d39441b2b98d4080dba73da6abd43aa400e238e47718377d550c3459ec392b626ac02675267323b91a89206b83061f58fce11e5beaaf1dfce2c61d15c5421a3c32851726e7521693de0a126f47871155aa970f1de8280ee0c79e0c3f047e0c3dfa7309e0dbdb08d7243102e354b5
  | 5, 1 => 0xfe967080f4aaa5a9f4a99b9ef3f9334cf3c303b1f2108140f16ad54af0eab7bdeab8d143e51a38aee4fcd012e22d262ae1656550ddee1767dae26573d3c14311d00dacd4c8373744c53a4005c387bd94c261f411c2023073c146f94bbd11e779b9dac189b6eed59cb6540b6aade138ecad90f0e2ad04b1f8aab4ee83aa6dd19ea9f250b8a5f5f94da5387f65a500fa42
  | 6, 0 => 0x5189a00051180da04ef07a804ea1b9f04e6bdd804c59d4a048b9d9e046b69f404639dc1043b317704363dfc041a0a48040c66a103ecc48203cc891003c63e5103c1d79e03abd14303a0c0ff03817e8203580c470321a40d031666ab03103d400306fda902ffd07002ed76e002e69d1e02e58f2b02cd5b9c029d6ebf029b3eb6029742320295a90b028d2e5902651188025d0df7025447a5023e5948022429e40211f5a702090d4e01c84e970188a937017bc28801766d81015b005a014ff8f2014ef8ac0129a41b01137e960105700b00f8abef00f68a2d00d8e5c500c5628b0099314e00970b64007821f900513ef4003bcc6d00142a83000f88a700004a05
  | 6, 1 => 0xa53623309fa4f0909ed590809e7367d09dd6d7c09d74c7609d61b6709a9f761098b4f2e0980610709779203096868050967f97a093b5c2e09369f28092fd76b09291e27091ce0da0902f8a808e8af6308e5813108c8993108bdab3608bb10b30887f283086b243f0863ab9b085db15708429e82081dc83408063edd07f3415407d7695207d0354107c03b0007baf99f077611d30759a7c007522af607479dc40728c5210722e32e070f02b0070bcdf006d7db0806b1ddd3069f96590673c38c066970b70644bf33063d008e063862270635a3f9063251c4062fd90c0618093a05e32b3405d843ec05bee91205af157805a60b08055c64600527a03c051b4561
  | 6, 2 => 0xfef4c4f0f92340d0f84a6410f7a172e0f663a960f528ddc0f4dcc020f3fd6670f149c910f0723220eaea5d40e9f4dc10e8f62350e6bfede0e6080520e3c25620e346c360e1b8dce0dff82120dedd4870de709170ddcbf800dc001ce0dade53f0da501c20d8d53f60d8687440d8463c70d7be6840d79843e0d53ba3f0d4e8ef30d3cf7a70d2dcd2a0d2d9d960d1d80790d069ba00cfc23630cee65510cea3ee90cd656920c9149740c73f20d0c678a730bf576830bdf82cd0bd8dcda0bd678dd0bd659e00bd00da40bcaea6a0bbd62e00ba7f0c70b9fdb790b69d6800b223ad30b1187be0af31bda0ae5d40c0ad225960a7c255d0a79f2080a6c9cb30a641445
  | 6, 3 => 0x15ee574515d9e3c315b13aed1575b6c9153f23a9153c883b150ad6791503efd114eb782b14d2f7b214b3ba6d14ab78b214a5bbb714887efa146039ad145b541c144428c614067e0d1404829513f2701713e9ada913e50f3d13c863c613b13c8e13810b821375eae21361e3c91352b10b1327bfc4130cb00912c2a18b12b81c61128de5f6125cf235124fc72b12387bfd12380ad912348d0412256a3212213122121e074711ed987711a2fa93119846e4114bd2c51138c65611251fc21110513d11062ea81103cca210fc299310ed63b710da72be10da5bda10bf090910aa6fc410952ed1109255e1108d2ef01051d032104bcd8a1045a41f10229977100e0d6e
  | 6, 4 => 0x1adb09761ad927f61ad7a2311ab6fa4e1ab2e3be1aace10f1aa3f2cf1a97ec0a1a958ce01a46ab791a36786f1a31cd941a28d8991a23491b1a13433619f58fc019a4c687199ebce9198212a3197e5ef6197d1a2f196ed1f3196ca7cb195c3283192dc7d3191b85121916829d19151d4818e3578118d0a23918b1b33e185ac1ca185750ac182be3b6181674c71815480817e1af3c17ce8c2a17a3e77c1798201a1783027b175ea32c175a149117560c60173ddc21170992f816e4b5ab16d78c7d16bb49d916b506d916b2969816b26fb216afe62c16a0ecb8169af1d716563981163ee1681634bba216276e4a1623553c16189b47160b65ea15ef553415ee5b77
  | 6, 5 => 0x2097e5d520326f7120289c9e202726d7202182fc2019f95b20061bfa1ff2102c1ff093861fde28751fd460be1f8cfe2f1f82f79c1f82295d1f6f55d81f66c0511f3d310b1f0a70a81ed63e481ec1db811eb41ffd1eaa2d2f1e9f253a1e8136e51e7d35611e7770981e75518f1e69b5e51e4c94cc1e2af2de1e186e6d1e0960b31e0717c61e06cafd1de8d7301de8a87b1dccc0fc1dafee251d7e9edc1d6a2abe1d43744d1d305f041d203c581cf85d101ceb76021cdbcbe31cc9c8a81c89f04f1c67e3551c37570e1bfdf2541bfd6bb41bad4a561ba376d81b60e7e51b54d1d61b52e1711b49ffd71b2f9ca01b253d011b1f85101afed4021af4c62f1ae55435
  | 6, 6 => 0x273755492726485c271d03af26fabff026e26c0a26d5725c26c07f5f267d2ca9265053d8264c30bb263f6103263ec461261eb01f26135ace26109e932603096f25fe2e6a25b515bc2582335c2564c952255b909a24f7fe9d24f23a5024df4e5224cb5a8824a69e8d24a2883f249340072467591c243cf21724268b89241394c3240715bb23fc7f8523e8a32a23e80a2d23b4798b23941cb92373e1a223646c7922ff24d422f6795022d74d3422c34837228a6fa6223d91bc223b9a0e2231115822154121220d8cad2209a91121f40ce021ea9e2f21c87ec521b2ab7a21a84b1b218f182721744c2d216cbb662164a623210abbdd2109a14220e568b420bd7cfc
  | 6, 7 => 0x2c6ef2492c63e2322c4208c22c3fd7872c1e38312bfd83c62bf9abf82bb8d3d72b9deecd2b7a1cfb2b7611c72b6163842b3da3802b397d182b094ecc2b00ec7e2afc5b692afc2a3f2afae31f2af702962aee85942aedfda82ae88feb2adb68342ab3b9702aae00bb2a9abade2a7963a22a4f44ab2a4c7b362a17d9fd2a13b39529aed9ef29a83e80298bee032980714529547209295255dc290d54ec290305d228da382728d82d2228aa19302894c1512892b192288899a12884ead128835af4287b74112879d0dc286fdc46286575ba285acf4d285367de2819748828195c5d28087c6427dc2b3827d601cd27c8b75a27c19bb627a635ee277d41c627640ce6
  | 6, 8 => 0x338d8b4f3389ca193384108133420ff33338718f33347131331406d1330864a333041a0d32eec14b32e930ab32dfd22e328f4bb1323ceade3204226431dc29c031db18cc319e4bcd3181ce4431803b4a315d573a3155da70312c749b312191e73109efe730b17a1b30aba0b130997bb43056ea8e2fe647602fd7a63b2fae1ef82fa9ba822f748e8a2f74730a2f105ee62f1051e62eee73662ee1d4512eab36602ea3382d2e8e9e7d2e72fc752e4fb54f2e46ce872e15d1572ddedca32dddcede2daaeabe2da60fdb2d9e18d82d83b4092d6e42982d5bbbc12d4599c22d2d68ca2d0885ea2d0262e82cfebf032ce981e82c8a09042c7381fd2c730f602c7183bc
  | 6, 9 => 0x3932175d3925fe3a390ad29c3906387d38f5605f38db5c0f38d8f4aa38cdb21238a610a83899df9638970d1b38642fcc3803318c37fbeff237e06efa37d69b6137c392c037bf6c5837ba595c379f4e1a379c8cdb379a7acf375c57023737b123372eaf0237272a04371275ec370a4b1a3703b4ad36ecc90d3690fcc33687b5ae367bbb3b365f911236487ed23633b883363242bc3628b0ea3615f00f3605cedd35dbf1e235c2a32e35a264d3355d4c49354f3c063525ea4d34d260d134bd92e334b9a36934b49b2d34949911347fd4d734702ab83467d976345711ad342e502a3426fff13423d1bf33f41bef33e11e5333d9c16733d88edc33a4090d33931aa8
  | 6, 10 => 0x3fa469c13f84b83c3f7e6b503f5d162f3f42d3233f1cbc8a3f0aa89d3efe3e423edbfd7e3eb538373e9101993e8c2e743e8774703e5bb59f3e1ea4523ddf76763dd7bf783dd235cb3db0bf5e3d6089e83d24a8ba3d1efb483cf74d003cf326573ce2c1c13cd15bd93ccc73903cc117773cac6c483c94345f3c93e2f63c72daf23c383c7e3c29cc043c07c4dd3be2ac813bcc4b8e3bb28d163ba6aa0d3b7415ff3b4c5dfc3b3d46613b3c75d03b09de223af777873af245df3ad774693ac2b8833abf8c893a97d29a3a90de6a3a8c1c903a84cd903a62543b3a532a043a44a9603a44a02a3a3425e23a1239b33a05da733a03e33e39bf92e439b2d81e399e07e6
  | 6, 11 => 0x46828623467633264657be394622d06e461f4ae1460ecd324601a1ce45d4a7ed45bf172e45af039a45aa23ee458c27bd45701e22456b353045414f07453f853d44e5269844e157ae44bf780944851fc5446329834461cf974452167e444d540a4445702c4440f8c244269117441ceac0441252e843cfd02243b392e643a66a4d439f6ebc43611f164331774d42f5c25942e82a7742e67f1f4292b328428b616b42818d7d4280768f4274edd64272e4f14243c870421e5f374201905341f1f92941ce453441a8bf4b41a5c9804185f44b41826078414338c44139bf4241204cd840f7c75040edc8b640e8652540c8f13b409e1b6d406493374049a5833fb4ea67
  | 6, 12 => 0x4c01b7b94bd0eb074bcd86674ba48c3c4b7caab04b77fba74b71d4c04b5c0cb54b42c78e4b2d35af4b2378404b0b17e04ae9182e4ad172374accd0644ac0c1eb4aabf7a44a9649f34a8831514a601d994a58250b4a48c1364a42abde4a2cd7f349f537ca49bb835549ac6b2e49a13744499af8684971ec70496a6fcb495262d04934d57649149a1f490c185f48facd0148e926de48deb89248d9edc248c3207d48c1d88448adba2d488a136648766c38485768f34837fab04827b98d48213b17481e863947fe546647ec57f547e9457347e0153e47d0fa2a47ba633447a7ee5547765786476dda3847276b5146ec4c2946ca3d1146b6bc9646ac8888468d23fb
  | 6, 13 => 0x538420bf5366d796533535615306af2e52b184145293b41b526a90c752571758521d0bd7519a3948517d14ef516010e05138d3ed51278ed850fe2fc950fbe2dd50c083ea50b3ac7250974e525092c26f5090aed15082dfc05080dc23507519d6506210e75001dde44ff7df894fde0d8b4fac0b864fa291354f904ec74f79dc1a4f6f137e4f628b704f5e1ff94f58a3504f2ff3c24efbae174eb232304e8a104e4e712c5d4e65962a4e5e7ed94e4e776d4e4d46fe4e17443d4e0bed094e070bd74dfa91524df467e74df27c0f4df26b5a4d69dcfb4d35b9f34ce9ef694cd01e9a4ccbf8324cba495e4cb8dc994c8ab0c14c58a61e4c50d89e4c48f4c04c32595a
  | 6, 14 => 0x59ac65255993bb2c598dcfd65978501d59783e04592b136c59237e8a5907203f58e8915458d2458658ce634158ce1e1758c2049758bcfd2358ac9326589ad2b158924df7588e8eb65881067a583d0f9158327a425827d27657e1921f57c8fdb757c8d93657a7119057957e2757825c0f5769d69f574e865e5749493c5746b12b5738c8965737fc8657333aac56ff980956b11b5f569f077256705c53566fdd495667c082566791ac564852af5644f0655596772e558acbc45583839c55747fe0556d618f551bea085513e25154fe929954fb75e554efca1354dbdb1d54c1720f5491bade548c261554472c4153e967f153d8c34c53c7623e53ad5a915391b86c
  | 6, 15 => 0x6030fe0660097e575ff2ebbb5ff151f45fe70be05fe0e9555fd95df05fbe25655fa6144d5f9e11475f85e0a35f64b0e55f51cd255f4464545f3c4f115f3c4d2a5ec476c25ebef6c95eb54cc45e788f4a5e6377085e5eeeaa5e5d5e735e4e9e345e46b5315e41f3575e3a8d5a5da858db5d8f83415d6a97fd5d6103bc5d5e87df5d57afe15d1909a35cfac31f5ccdf2275c5c08835c409a585c26ebfc5c0ddb355c0379ce5bfbd55b5bf62e6c5be9f13f5bdfd93a5bd9cf015bb3fb725b963d7f5b2769375b18a40e5a98b3975a7f35805a5e9fda5a5c3e285a4057de5a38c0aa5a3578555a2cc3f45a1f56485a1567d95a155a4f5a0c885559f2b43d59d74f71
  | 6, 16 => 0x67714dd46737576a66fcf85c66f3f9f466e5e95f66cf536c66bee87d669b611c6680fb23667eac3b6660e307664a7a626622344b6614480b66118de765fcb67365f5318d65d72ed965b684ef65a12402659b6aac657cb2ae654163c1653d59ad65333af3651344c3650679ec64f7b6ed64dc587464d245e764baf817649f729b64818a93646b9c44644ea83364123754640d757a63fd873f63e4ecad63e30fe063dd539563c8d42363a03fda63936a04636ac12e6341b5bf632f3d0a6321799362f8a9ea62d1618c62c3f42d629b420c628562b1624056796210bc8c61c9c07c61b0299e61a2fd946145929d60fe401360e9f0cf60c081b760a1bfe560a05d56
  | 6, 17 => 0x6d3fe0e16d085cdc6d0085086cf0b04c6ceb68816cabf1606c9c852d6c8189526c5a66be6c55d0e46c533d056c20a5576c2084ea6bf5a8a36be7d6966bdf4b4a6bca71ef6ba978fa6b8293ac6b76bbaa6b3b3c046aa7e44d6a9b66bd6a999a2b6a73df4c6a70fe2c6a6879a86a6842b16a53a82a6a51a4f16a42869e6a10d72669f0dd4f69eba2ff69d154e669ba67b469a98e2e69a3d13f699d12e5699c497c69904ec969821aca6973ad10696cda59695167546948c3f86918c09368c42c0d68c1fa2f68b9e66b68b265ff68af7acd6894b11368496b0b6826995268255b5d680978ab67ea907467ea1ea167e46de967c12a9f67bb5db467ae2a0667939648
  | 6, 18 => 0x734ab41473222c487312237a730fc7d97304096472ccf28272c6cff7729d792a729461e8725b186d725a7255723330f17224ea91722235b371f1d59a71d4d97a71b483b471a852d67170b030714345157140c3fa71271cb770fa6d1770effba370d0661770cdec8b709b0c517091452d7086359d705b6db370592c39702b3edb7020915d7002a5cf6ff14a9a6fea19d66fe98c426f76cd076f73cd9c6f66af226f5ec0626f4b210c6f3d40736f1afeae6efe35746ee192206ec5c1916ebd63ad6ebbb6b26eb6a9866e92c66f6e6869d16e5103846e4f079e6e4243826e3a91d16e33359e6e2ed2116e2557896e209a3a6e043c1e6dd94f3a6dc1739f6d47fe95
  | 6, 19 => 0x79356a12792cd40c7922746d79200ff078ffcdbd78ed408978eb4ea278deae8a78b5b080789de19b7894ee7578929ee8784383c47830bf1a782415f177d27bf9777a519b7739696d7706196e76d3ce1476d1182f76cfa7ac76c4582a7696ad8a7686ce33767f984c76751ba17666786d7656860176548818764a134f761f5c20760cee1f7605673375ff7d0475f69de475d49a8175c8232275b819ad75823d9b75482a507530e52974fef6d274fd368574bdb4dc74afa71e74a33f5374a2b3a2749790de7495e554744e2fac744c70b0744719df74297a2b73f0675873ef352c73ccf36773bd46aa7397d8a3738fb9077382e79c7371c75b7369aafc734f7de8
  | 6, 20 => 0x7f370aac7f21c20d7ef826717ef04ed37ec521897e956a587e893c277e70de987dbd6a677dbb4e8e7daa197b7da5eb9d7d9567e67d910eeb7d8b0d047d7df5f57d38e4db7d2e14cb7cd889d67cc0cbeb7cb0de5c7c9763957c9728707c8ec2dc7c8807717c6543817c4d32697c4875417c2cfebf7c19adc17c114a797bfcbc477bf7970a7bee464d7be36d2d7bd1104c7bcc9cb17bcbd9547b80c4697b8043c57b5ce8577b50e6937b3832d67b2e13387b27c8d97aff20037ae169ca7ad1cd877abf4a2e7ab75bec7aa0105a7a98c0657a868f3a7a6f5a907a65c0617a4411a97a3ece907a24a60879edc87479e1bd057969202579644771795e1f5179419307
  | 6, 21 => 0x857797a685679d5f853bcf2f850eeab084f05558849fc796849c6311848d9d35848b8c05845f4287844050358430736e8413f7f4840f361a840c6ea5840040db83fc074583edda3083c5d272839745348396c01c83742a3d8373aa1f8370cad08368fc1983649ec9835beb14834e05d5833bb76a831cf515830677ff82f225d882dfadc682c5b41182ab229182735d0782617583825cb3a9825abf028240bf0b822b81f08228e4e981f72b9281ef6bed81e603c681e5419981e42a9981dd5800818eed81818a7e8f814444db813bac008136ea26811d801e80ff700680bf2ac6808661d780793968805659047fea7edb7fd0a3547f857baf7f7e24977f457798
  | 6, 22 => 0x8cc7a3a78cb8c27c8c95f86c8c93be228c848aed8c66c0b18c4a87da8c4405f38c3d70238c2a78058c1aebb88b9f85c08b9a44b08b8de4ab8af423878ae78a9c8a5bf1058a29cd3e8a19a66b8a10fc4489aa42cb89a3f66c899f6b63899632788968605f896537288953a5b9893f7e4f892b3fd5891bddfe890d2d0b88ec1a95888f7376887d864a88629e24883e3cd48839b94f88257d9a8822bf8987d1aef687c510b987a8da238781cbe3871cb91d87191cef87181f8f87136a3c87105d5586e9e01086e18ee486dad9a2869831fd8694e250868bcae0864ed45e864aef5b8647876f8644e052861f70e68607294885eda0b985bed322858e1df5857f9743
  | 6, 23 => 0x93008bf792fd9fb492f9ae4292d3e34292bd95e592a69b209280755b925e806b9227799c9224c1c99219584f9208fdc891e096a591d8f7fc919631ea91815709917221c49168ae49915efa7b915a253891367fa69109482190fd7efa90f38ecc90dd9c2690d9bb3a90ad9b2390a4e1a590a13530902d5b0c902251fd8fddc3298fb5df208fa2e4558f8cf8c18f8543528f66dace8f1ba4238ee764c38ee2a2e98ee007ee8e6fcf8c8e4b5d388e35a5dd8e2f00478e2b32378e2b0c5f8e17ce4c8e172be18e14f8928e13f7218de8e9368de87da08de745af8d7ea7078d59a8068d5541328d4a06098d4565398d25290d8d169c708d1380278ceb93af8cd642cb
  | 6, 24 => 0x9930a7f999179fc8990cccb5986db46a984d99ec9845f2fc9832818b9827e2859825d691980ade769800f6a397f785e097efd19897cd617397ba1ff397b4e4f997b4d8af979421729785be29977d6b86976bcf24976b5180975ed5789719da8496df31e696a2c31f967c34bb967354209669206d966802a09659805e9656ec7f962454d1960d6e4696053d6d9602e23c95ef19fd95a6933f95a66215955cffc6954d8a9d952686f7950fa574950f75da94dd2f2e94cb9050949f1482948fb7e29479e8509405793f93f1ac009399597c9393fe43937ae96d937ae0179378364b934e65a6934c73729347c9399346e911932e2e5e9329a46393293708931f1a8a
  | 6, 25 => 0x9f5f5d459f55f36b9f369b309f33bf719ee7dd279ed629319ed2a00c9ece09959ea6eecd9e9f478f9e9842f79e7f541f9e6a861e9e569a279e3ccd099e34cdc19e02d1ef9df513e89d9b881d9d994c669d6591c79d5956139d4504219d13f6189d0b4a189c7f14889c31e7609c0c57eb9c01b5679c0032149bf8bc9e9bf3a15c9b9b45a39b9361459b90661a9b6c3fa59b61d1599b5c2cfa9b5a03019b27dcd09b119f1a9afc89019af5becc9af3624a9aef64fa9ae32a6a9ab792b69a94f4a79a86eef69a855bec9a7e6c4f9a75c6029a5cdbb39a3c86029a1ec66099fe063199f4fa1499ef1dd799ed3bbc99d444bc99b553cb998a714899428cac9931dcf6
  | 6, 26 => 0xa6927256a691012aa67baef0a66e3288a668f2fba6661967a6512ef0a5f81852a5e158b7a5dd4caaa5ca04b2a55570c6a531c2b2a4fad8bda4f179e4a4e0bce2a4d24ecfa4d05daaa473baa0a4730a0aa470843aa46aa1a0a43afb49a4341380a409ce84a3f3f09da3ef2ec3a3d0ef76a3c3d739a38f8e10a3445205a323bf6aa31d40b1a3188b05a308389fa2f94360a2eefe1ca2e25e04a2a4571da296c43ea27af850a257e7d9a190e44aa185d9f4a1693c21a155b62ea14b3eada13ea1a0a1205dd7a0f44524a0f3d190a0d7918aa0bf9eaaa09a5d04a06fa8c1a04e5edea03d4760a02fecaba00da6aa9fff9d479fbd1c339fb9dc6f9f6cd22d9f64b6dd
  | 6, 27 => 0xadfa116baddba56eadc981ecadc37119adc35881ad96e289ad81abe0ad459646ad40f3b4ad245454ad227b27acf10260ac987316ac9395eaac5c612cac420587ac08f2b4abf31b67abd20908ab99d814ab87260aab6e7098ab28cf69ab180e20ab0f3eecaad28fe4aa620a34aa3c941aaa14d430aa03ddd0a9cce35aa9a1c3a8a9928932a981d411a9529027a9492712a9413eefa93db95ba915b5dea8fbd5eba8ee840da8b9e630a8b817d6a8a5e556a87f71bda87024eaa86c394ba82b5118a7f58c16a7e64a35a7d5b423a7aa9ac3a7a99b17a79a9dbea78ebc7ea7720d1fa75fa373a7365d53a723e299a716c0d0a7117f37a70caceba69db951a69872bd
  | 6, 28 => 0xb43591fbb4334265b414abbeb3f0d1c3b3eaae77b3db174db3b54960b3b24457b37bab2eb371f52cb363ef66b3575533b32eef4fb32c56e8b31e3f80b310dc85b3009e7ab2f6302eb2f5cc43b2dd3b52b295deb5b29322f0b27e0792b2560266b24f5defb24db15bb241c9efb233a099b22b98efb22a9c77b2292d14b219bac1b1597b5eb1420f90b12c6977b0b62913b03ee8f2b02ed5acb01a55f8aff3918eafeb550aafe26158afacba4aaf91cd6faf8ab8beaf839d42af7ea0c3af7b87ffaf6b4cd9af67badaaf3edd0aaeee88d3aedab495aecbdfe5aeb70c70ae9485beae69baf9ae688e72ae65ea58ae62f201ae4fac10ae447debae3f7e7aae101e1f
  | 6, 29 => 0xba04a7adb9e172a3b990a83bb97c2b4fb976e7ccb975f055b9695cedb9653685b95c6a06b9557c6fb95247afb9318d05b90ee01ab8cd9329b8a97675b89fdabab888a3f9b87428a0b854ecfeb840f959b832afc1b82ebbd9b82a9571b8262209b7f58f37b7ee43e9b7a40b11b7825681b77f0683b76d0ea6b758f0acb733fbd3b703f9cfb7024a39b6ef4329b6db90bbb6db23feb6d6a9e3b6a60560b683f91eb60b7017b604a2dcb5e1a8aeb5da9890b5b397d1b57273e1b5681dccb55d9ff3b55d00aab55ace8db4f2f90cb4ed1118b4ddbbf1b4d962f6b4b2ca15b4a387b6b49fa8edb4774670b4747f8fb45fa07fb45c0315b4586f66b452206bb4458a1b
  | 6, 30 => 0xc1fc4927c1f2a3d0c1db6089c197d0ecc18fc6c3c1896da3c16284f2c15c3977c158f1cfc1126c37c0d80fabc0b5521bc06ccfe7c060a091c043dddcc035039ac02dbb72c01f3f2bc0111dc0bfd3e7f6bfae9365bf8a1525bf8612f3bf70933abf57b40bbf27ec29bf1354eebeff635cbee0dea8bea3be1ebe93675cbe54573abe3bf042be12b27abdfc0beebde195d2bdd1526fbdaad0dbbda5319abd521520bd4b78b3bd2750a1bcddd20abcd5b388bc8424d5bc7f6817bc49dd1bbc3bcf88bc2ca6f5bbfbc9c3bbf2bcfebbc1cc9abb83383abb6abbc0bb0cf79bbafdb843bae9cff8bae3eb25bae14ba0baa52b5cbaa290dfba454443ba3142cdba0f5725
  | 6, 31 => 0xc885b61fc86e3598c869cefbc8422997c82d8d10c827eabec818f1ffc80f7b9ec7e964b0c7e568fcc7c34179c7a5d5bbc78dc19ec78a936cc78015b0c7636435c7515038c731f1eac71117d1c6fa342cc6d99631c6bd94efc6a857d4c68c931bc68bd58bc6860839c682c402c5f750d6c5eada8dc59710bfc58ac3d0c5893a07c565feffc52ff14bc52b8c4ac5237affc52091f1c500387bc4d6fbcac4b1d979c47cd23fc474ee61c440357cc43948b1c431f82cc42cd1ebc4229849c3d9850ac3bdac3bc3946434c37652fec356cafcc3463c26c3343735c31b4f42c3107c2fc30db0c6c2ad99bac26334f3c25f196dc2582b12c24b2f0bc21cc1efc208f289
  | 6, 32 => 0xcdf2de3dcdc2ed25cdbb0106cd753037cd35f8c6cd2f9a87cd2cb4f0cd2ac3b7cd292c01cd20f02bcd075ce3ccec3d11cce16d69cca80697cc7cf22ecc3c097fcc343edfcc310736cc22a61bcc1dfceecc126af5cc0ab354cc02db25cc021569cbe536a8cbc7a13acbac28e5cb8f5d17cb8b8aeacb89896ecb88e17ecb7e7914cb287210caf82cfdcac34e24cab73c3bcab3d7e1ca9d2391ca95cd6cca921017ca9143b6ca70a008ca6a769dca58b31cca5830e3ca535851ca4dc579ca2b20daca1b1d52ca01fb82c9ea613bc9bd8be9c9893235c96b7a33c959e7b6c93a195bc9326760c9213798c8f91e14c8e76677c8d9d8abc8d66e65c89a3983c89798d3
  | 6, 33 => 0xd52c7ee3d513cb52d500d448d4e0f41fd4d1b38dd46d1d43d4623ca9d454066cd4474abbd429749dd41883aad4120648d403029ad3f2fbced3c105cad394d557d358a304d3315ec6d32123a0d31307a3d30aab60d2a994d0d294c84ad293fa19d283a229d26435e6d24f82ecd22b0b99d1f93b90d1ebee3fd1c5a1a2d1bc92d8d17f58b3d1792f48d16efec7d1662fced1570d0dd1279213d122aeded10e9cb9d1085540d0cda928d0930e8bd061f1fed053618bd02b6f52d00d8bc0cfd60d6bcfa8f22ecf994254cf89ee0ccf86904acf82a2becf80246acf330d3bcf2569d9cf105bd0ced04b30cea4f6face776a1ace4cb6adce3eaac3ce1dc8c9cdf7a017
  | 6, 34 => 0xdb2f1a2adb2c04c2db20b1e6db12fd6ddb0dd160db03640fdaeb582edac1edd0daa91dd6da87ee24da814efcda70f1f4da67ba7ada079cc8da05fa20d9f9333cd9f296cfd9e0a6c1d9dae7efd9a611d5d990a7fcd97dcf08d97c5941d964a7abd95e51a1d948d1e8d91bec1bd8ec7b58d8d7a20ad873e9cfd86999d2d8535b8ad82c9285d7f7cf9ad7e89202d7c8c2a6d7b1da44d7ae5a42d77866afd76846cbd7533556d73691cfd72dbce8d72bc128d7262aa1d722e05dd71732f6d70008bad6e4c616d6de2023d6c1b311d68890bfd6716eb1d6381cf3d637c657d5e25cf3d5df03dbd5d4a397d5c671b9d5ba49f9d57aa8bdd5710694d55324bed5459e93
  | 6, 35 => 0xe0b712bbe09fc7aae0788463e068ed39e04b4372e0168a15e010678adfed5a42dfddf97bdfd9be02dfc26d5edf9740e8df73e289df6bcd46df5e9600df5b128fdf3a5626df37acb4df29acc9df1ab78adf1511a5df09e834df04904adf0422f5dee9d978dee16b6bdeb6798fdea73730de93417bde8cdca8de648a05de3eef08de203460de09a30eddfa4de7ddede434dddec6c7ddb0c131dd7b40b8dd772a58dd630002dd2f09aadd1717cddd09f804dcf50e73dcd70201dcb4f0c6dc9410eedc71d337dc65c13ddc604efbdc5ebb8adc59b1e0dc5160d5dc094d36dbfca872dbe06c38dbd77df8dbd405f8dbcd1d99dbba730adba85fcedb64955cdb3a8578
  | 6, 36 => 0xe8297adce803160be7fb49e7e7e8b463e7a8d25ee782c1ace76a6c40e75e9919e748234be7377b1ae707d935e7001d28e6f87a19e6c47bbfe6adc1e2e664aa05e63240fce5f4209ae5bd2872e5a0d6eee580f6c7e57667b4e562b928e54ede62e54da7b3e54a1c88e5185bb9e4ed2736e4a7da90e48bb2bbe4344982e3a43f97e39955eee378139ee373cd37e36d0c67e3592be9e355f729e3506803e339482de329e21ee2c92bb5e2a75a5fe24836b6e229d183e218f3dde213aafbe2097eb4e1f93eb1e1e13e57e1d2aa66e1c5912de1a7ba8be18d0093e161d635e1516c6ae1476d27e11d910ae107ebe7e103af6be1014f7ae0db269ee0c6506be0c25820
  | 6, 37 => 0xee8081b9ee7924ebee4b806dee1f8969ee1b02a6ee026a45edb5bad5ed92d7bbed843b2bed74a808ed7362b0ecebe0c2ecbd7771ecac36b2ecab9700eca1df27ec99a3c3ec9712aeec8faf72ec878fd6ec6d06f8ec6c31d8ec528a07ec4ede85ec443843ec3fca8cec23bed0ec1ae002ec017c18ebf6b17febeaabfdebe74499ebbd88acebb211e1ebacee1deba6651deb9e1ad9eb8a7f8aeb473d75eb1e8836eb1929d6eaf45683ead0b2b3eabc86e9eabbc5e9ea2a8221ea262e0ee9fd1998e9f69f0de9d6e428e9cb1b36e9bc24cae9ae7affe9addc66e99a86a9e96aa916e94f24b3e9153832e90d3e03e8e63e3be8a76d98e878e940e872ec00e83f9fbc
  | 6, 38 => 0xf4c47380f4b242f8f4a4375bf49b75c0f473c11ef458f860f4286fc3f4274364f414bef3f40118edf3f3d38cf3ee10b5f3cd48bdf39796abf37d28e9f357318af3554e84f324e712f2fccd8ef2eb15f1f2e7c688f2901f42f26d7e75f25b3195f23f7728f22d40e1f22b9a38f206a547f1d39cfff1c25765f1bfa95ef1b1ed68f18e42e6f17f7d0af17ca4aef1750596f151225cf145a15df135a164f0fde3a6f0f90680f0e3c17bf0d5ebaff0c5b3ccf0c58980f0bd33aaf0b46d5ff0a6c26af05ddd5ef0500f92f02f3876f011d535f0112d58effdb2b4efba9ba1efa9c072efa64b3cef6b2279ef3e15c7ef272a79ef17d598eeb73f32eeb6a67beeace534
  | 6, 39 => 0xfc4ca45efc42960afc3c3965fc2c3a7cfc1506acfc12eb62fc0cef19fbfc1191fbecacadfbc04252fba784f5fb888987fb83f310fb67b10bfb4e554cfb4d49d3fb3b3221fb2ddc00faddda95fadc0168fac83e9afab4796efa9ed8c5fa96be05fa8e9893fa7405b1fa5c0f94fa571105fa2f1eccfa11a52afa113b3af9fa9748f9ca9844f98d9d86f900cffcf8f2f638f8e255aaf8de1e95f8dbcbfcf879ae99f7e2461df7beb080f79d0aaaf79af572f787f0e7f7199774f7114a1cf705f1c8f6eb3920f6d7a009f6a96e52f69881caf680a1a8f67e384df64432f5f636fa38f61649e1f5ece40cf5a67af9f5936db5f528b1c9f4fe06d5f4fbdc77f4c724f9
  | 6, 40 => 0xfffd1545ffe84affffbdd9b1ff56d438ff52ed9aff4ea662ff09a572feff5658fea05ccdfe9be3d6fe65ec23fe57b5e6fe4220b7fe3e3619fe2d2417fdfcd4b3fdf89d7cfdf4a2a0fdf2010ffdeaccc3fdb3413afdb13aedfdae2d85fd76da79fd66408bfd382704fd2298e2fcf71076fcdf2751fccdb276fcb785a6fc9650dbfc67e560
  | 7, 0 => 0x306fda902c2c7cf02c2c05c02a36d9d029758200295a90b028e484802828f6e026f38e50263fddc025a201d02590893024965c902463e4702428f47023e56a5023cbf6c0229321f022445db021dfac802137a500212a70a01ef9d1c01e7700301dfe0b301d838ff01c3b20001be086c01bda42401b6409301a9052f01a5ef43019f51af019520ef018e690b0188bf720186b89e016d7b8201608235015f401001387c5e0129179e01271ba70118105d00fd20bf00fb7f9100f8abef00e24e8900d20e8600bcc889009c464700868fed008025c0005feef2005299d5003aa60a002f4827002526510024240800230765001e4071001cddfa00161144001528ba
  | 7, 1 => 0x5f764e205ee8e6e05eae67805e1d8b905dba0bf05d44a0605d2cb9505d05fe505b8ad5a05b329cf05ab6a7705aa94bf05a6943005a46387057b19b9057257a4056af0ba0540afd10533fba60532d237052b65450512b2b404e13ce004ddb57304d7a42704d618c104d064d104bfe65604bc825a04baaeb00499b2c1049176ec04715e16046cf47e046222c80443c89804297839041cbc310414a87704104b4c0405c0820402104d03fe5f7803fcd6e203f28e3f03ef618d03e788be03e5c5ff03e0152903b1e82a03ad58cf039a82b70393422b038d424b0386ba7c03867875036d4857036a9062035871b40342ee7a0331cac6031c85c9031a9549031029e1
  | 7, 2 => 0x87d45640873b600086df8bb0864153d085cc24608576a7b084aa39808456411083a96f1083884a108359101080df7c008028ac807f8bba507f2e66c07e56cd407cf1bbc07cc8a0207cb813407c8d1c207c6446507adb2a407a7f294079bcfdd07983db6078cc032078c51520779d67f076e1a64074e4c28074e33b2073e6337073cf994073325e0072330e40705884b07053cc806ee887a06d5386706d28a6306d1977a06d133fa06cf00e606cef44c06c6785a06c3dd2d06b47476069821270694c2350690dfb0068d4b130688c19b0682030e0680e71e0674bcee065ecaa2065bbb96065b88aa06487f4b063ab42b0637d6560626d8910620bd3c0614be9f
  | 7, 3 => 0xb1cb3f40b1c948a0b0d46330afaed940af1588d0ae4e73e0ad8cd4a0ad3eeb70accc2510ac3454b0abbeaee0ab7dfd80a9cd3050a9b02040a75aa570a61674a0a5db90d0a5c8d270a5c89780a49c2db0a200d4a0a1c88f40a148f340a0eeb570a05c5b709ed590809dbbd9309bca5c509baeccb09a70b7209a5801e098a34cd097f4255097df1900975e90a0971ca1b09646595095537f9094ba77a094a91aa093db680093d71cf0931d263091ee937090b2c30090422d808f2644d08e7c17a08e5813108e5089808d775d308d21a8508c78f8508c04d1d08bd92c008b89cc708b4050608b0543108ae6dda0895d519088ec9d5088d0f520883b66b087fffaf
  | 7, 4 => 0xed4b88e0ed34a340eb7ba700e9b16d60e7fee610e7b5b730e7ac7480e6bfd880e6190cb0e61175a0e5b61820e5a0b6a0e5774d70e4dee2b0e499dbe0e447fec0e41de8b0e2eaff00e2bde830e26dbd90e0b84730dfa82c30de050250dbd20e90db6ae630daeef0b0da44e150d9d98750d6a41550d4b6ee40d4180e80d39b4950d37803a0d31a8270d2f75e70cf8593e0cd494d50cd3e9650cb31c320cab27dd0c8fcf4b0c86d19d0c6a64f80c2ff16d0c2d1daa0c2225300c10da480bf1fbec0be15d200bb0e87d0baeb4de0b9fdb790b9db11b0b85342d0b84e4a10b70e1e80b619aaf0b51b6a80b45d6cd0b3f3fcc0b32932f0b2837460b236e970b2284d0
  | 7, 5 => 0x121c0e931218d9d311f6ae9f11e7921f11e48b0611e39ce011bea57911a1a99b119997dc1194d57e11936e71119004a51182c6e9116cda671158bc8d111d3581111b7f221117f30010d0e51c10c9a57610c7913810c3b4c610bf090910bc215b10a37a6b109959ad10987933108dfb00108cbea210873aff107e292e10777657106c5f9a105cb296104dd56b103e1b85103db42410239262101cf310101b2bde100f61e21008be920ffcebd70fe704c20fd8b3870fd4c59b0fcf05c80fb89c5c0fb172a50fa887960f9d10be0f8331ec0f7d0cdf0f5e8c8c0f52f7e70f4449ac0f27162b0f1edb380f10c86d0efc0cc20ef2837c0eeac9300ed51c0e0ed4fd10
  | 7, 6 => 0x159e41e51585b988157fbb2e15653d6815613a26155737d0154ef378153f23a9153eb35b1508247e14fbddd214e20fca14c71e6b14b7c4bd14b7034414afea8514a9875614a8673b149a4ea1148f3e3a14887efa14725711146dd67814685099143aa3a7142e49d61425a526141401ac1410a82113ff4d9413fbf3e813f695b113e34d8013deb8c613c54b9e13b639f413a93110138deea0136abd3a136786d4135b0b8e1357233a13495b611345c7c5131e106713181fe31314bc6c12ed65f812e6d71512e4a74a12e220cf12d4145e12b75a7112b5ce281288b04612848f601280b1f6127d3d8e125ba482125642ce1236eff11231c29f122fef11122391de
  | 7, 7 => 0x18ec5cbf18d1849618c4871418b4e50418b26e22189eabce189dfeec18917f9418889a7a18666d5b185b6cd1184e84e3184d3c3618399e8e181b6ec817ebe64817e17fa417cbc60d17c2485d17bee38a17bc20f017b09b2617a611ad17a485a01796873517919cb61783d36c1779933a1769b970176707ad1755c047173ca74e172babbb1729af3a1702826616fc749216f8c3a616f1fadc16ec8eb016e93f8616e4f06916e4b30816ddbd6216c879a316c7550716c4ecbb16b0e23816a73b5f16a0d74d168319a41682538b167bf11216734848165c62ec165c5055164e93da1635ced6161b607615f0416f15e3d4b915c5698315c20c2115bf0bfb15b13aed
  | 7, 8 => 0x1cc8338b1cb541a71ca711891ca1fc5c1c9ddb011c9476741c92c2ce1c8c110f1c7962b61c743d161c70d8431c6686f61c54452b1c322ba51c321cbe1c1695531c080e181c0377111c02e4e51bc135ad1baf7f6c1ba9074c1b96e8611b91cdf61b8c8acb1b77905d1b5aa7ce1b330f991b30b0d61b23c8ae1b1b19511b0c122d1b01564c1ae4f2fc1adb9ef91accccec1acb72991aa077081a8dde0a1a74c2051a6bf0781a6b10fc1a5e63101a2dd4781a0fd8341a0cd3ab1a0397ba19ed676819e4b47719b9535819996e07198257a3196c97d4195e48381957519219570811194a9f68192f3fd61929eff619257c811907eea118fae06a18f64aca18f4e10a
  | 7, 9 => 0x1fcef5c61fcadddc1fc846b61fc1b3651fa98a421f90ee121f90ec081f8803311f8633a91f72fc451f5952f51f4677561f3bbd681f2b4afe1f25c4b81ef8920b1ef21b201ee0c4a71ee037e11eda7e581ed593121ecad99b1ec8cee61ebc9cbe1eb4212a1eb1f0a11ea9cc221e9a33da1e99e7201e96a9301e93cd9d1e85d81f1e82e74f1e7c9ddf1e6d19541e69adb71e6353211e35e4141e2bbd6f1e0058df1df4fadf1df400891df3a9141dd9276e1dca328c1dc7c5df1db44a151dab82391da1c6791d84f2641d714dfe1d64beba1d3a8f331d3526381d2535041d1ff9bc1d1d84151d1bc8901d1a31a91d134ea11d05f3ec1d00799c1cf35bee1cd5a488
  | 7, 10 => 0x236d96762354fc28234439c9232fdfb7232cf3a2231515432305e8be2304dae022eebb1f22e36ade22d42c9422b0f35f227123322267088322637d4c225227cd224a0743222a6a2d222383cc222342b722111fa6220e8aa622072a1f21f0ebfc21e55e3321be55de21a06acf21905012218a645621701c682164fee02161cccc215f50272156469b2143e56e213b829921315ac72130611f212d177a212bd5322125b1672120153521125065210940e420d1d0a420cb727a20c3557f20b6d82820a9da74208cb324208715aa206d00e32059c65c2051b98a204cfb9c202d96912013111e1ff8840e1ff874121ff253b41fde3fe01fd0b1ef1fcf789c1fcf4aa1
  | 7, 11 => 0x26a960d4268b8afd26893acd2663c3e1265fed5426385dd626144d36260e7d4425fd7cc625e255d825db8f8125cd4ba525c7bf3b25c57f8825bbaabe25b8e72925ae656825a5bd0325a4549625a39e9925a22a7f259f1f6f259918d0257d279f25720095256f056d25651281255eaa502554a61f25492096254384522542408c253ae15325390a63253426f525029ba324fe889724e4108724df761324cb8b5524bc32c924b5c5fe24aa78c724a75246248b27262487e54d24831ff62473a81e2451e21424394cfe2422aaa3241a19e723f4b53323efb98523eecc9523dff6a623cb2a4223bebf2123a8da942399309c2380f572237b121b2379a87f2371f15e
  | 7, 12 => 0x293780c029368a86291beca429199ff82902148e28fec53828f8e7e628e6c93828e4fcec28e13c0c28e07b2128d581f528d4f63b28d0eb4928d0b9a828c3a7c328bf031828acf73c289b7f93289b69732890bff02885da4d287632fc2870b3da28708577286f84522860c631285367de28508030284c4ca3281da14c2817f98f280aeba427f2fc1927f2ae0427d6d48b27d27a5a27bf8f0327a28a29279502472794709c278e11f227872db92761c81c27591a1a273c4f3c2739c305273446c72731a442272400482709b68a27079622270504e827041c8626f3c2d426ebfa1426e77b1b26e2a90726d8735f26d06c1026c8b5c626bbad5026b7a5be26b60929
  | 7, 13 => 0x2c1729ca2c12ac102bfcdcd62be357312bc312f32bacb4a92b9f72c22b8991172b8260c92b7e36a02b7940bf2b6d142c2b67fde22b3e9fc02b3c2bd82b3290202b3208062b2604c72b18b8892b112ef82b08aee72aff1c0f2afc5b692afbe5a92ae5fe032ae3339f2ad101ba2ab1ef782ab1acaf2ab0e0152aa8dd792a9ff2af2a9ac7da2a97eee72a8f35402a88612a2a8854e22a7f6c962a7c4f212a71985b2a6bb0532a5f79ad2a5af2ea2a4db51f2a3e98622a335b0a2a20277c2a19c0be2a18d0022a14a16929ff93fd29f5790b29ebd86a29e3d32f29c9cb4929c42b6f29bfe79b29b7a5ed29b4905c29a3cdc7297fb01a297400f8297019d62959a0af
  | 7, 14 => 0x2f3d7c162f33f4072f27a1862f14219e2ef590472ef501342ef118992ed106232ecf95bd2eb188b62e980a812e8cc1e52e80ed852e79a6882e73ac012e70a3f82e65c3952e4f101d2e46958b2e4154952e28a2bd2e11824d2e0a57882e05bfc72dfd8d012df7aa6c2dee4d682de05b922dbd37962dba570b2dadc47c2da43e262d8a2b0a2d7eac952d6682232d4cbee52d4a76662d4599c22d3c6fde2d3c22ed2d2035432d1a98902d1928f62d189d522d15dbf32d0aad232cff6d652cf45da32ceadb072cc710002cbfb75d2cbf26472cba5f7d2ca409f32c9c92ba2c9aed5b2c8eb4552c87d0ef2c7739642c7696b32c6407552c60eef42c35d6762c20af0d
  | 7, 15 => 0x32f5b1f632ea982232e95e9632e8b81232d4864e32c69f34328aacd032887c6f327eb4c2327d8805327951d13276ea7c32617ec13260b7ac3247800a3244612c3242eb653217679231fc6b1f31f3ad7631eb022d31e1e8f431ceea5331b52cbf31af960a31af429a318e383a3188d9d4317904b9316e3c8731673d073157be82314f85573139c5a8312ec516311656bb30ddb14330dae18130dac11430d3ff15309aac20308f3f3f307c5741306bc8b93033c9c6302c87ea302a880b302a0ae330056e012ff39f242ff0c8502fb342932fb2e2e22faa7f832fa75c792fa60ebd2fa0d4092f9ebac62f953ec82f903c322f849e6d2f843a0a2f7e31ac2f4f8e47
  | 7, 16 => 0x3675237c366721783661bf25366071743648c2b7362670f83620a03036156f8735e6fc5f35dd39db35db239335d7765e35ac22d8359ae37e35937adb358f6ee53582312935747c403572de9c35636ed435611ca3355565713553e225353f3678353642a93532e67c350939373502d30834d143a234c8134534bde41134b3dda734b097af34824e4b34678be93465f32b346473883457b942344dc78334484942343da55134300a76341c5d50341b7b7933f8bf9833e7440a33dbbb8933c0d8fd33ba360733b8069c33b2c29e339944133397ecf4338de447338929b9337ef3c933725b2e337098c0335aebf5335987b833513a60332b6cf03326806b33036e71
  | 7, 17 => 0x3a8916763a7ec4033a6372fa3a5836753a5731083a2abd073a12271c3a1198d439f12b3139e6e1d739bd49e739b3d94b39ad638a39ab16d839956045398c5e683977cb6c39626ac1395f96ae3944bdf93929bb1a3914fdaa38e99df938dd1c3938d12d8038bdfb4538baf39638a48b9f3899b8e13893beba38879a07387cf5323865c14c3864c6d4385fd14f385f1663385e3e023849e4bb38326dc1382a8b53382685c93805db103805462e38019ffe37fd769b37e65f7c37e2065137d7a33a37c6110237b752b637808de037394ce0373557a1371be021370a73e83705812c36fb12e036f914db36f8386a36f64b1d369cf6e6368a8117368845d536831daa
  | 7, 18 => 0x3e118bac3e066e433defb9ad3de268403de0be6f3dccbcab3dc733513da547b63d99f5103d82fb2c3d6f2a1f3d6e98473d5ebb083d5db2783d28a0723d249fa53d1bc8603d10b9f73d084ce73d03c2b33cdef75a3cdd86b93cd921923cd54ec73cc98e253cc6eb813cb7623b3ca233863c9b179c3c83af333c771e663c6977bf3c5fea2a3c4b2c0a3c339e8b3c2f78233c1fe1e43c1c44223c05e1c63bfbc27a3bf0696a3bed95723be83a803bcdabd33bbb8b303ba83fd63b8ba3563b6671ed3b62a3043b3a3a8e3b33f5c33b22fa393b1437703b13b3de3b0b4b273ae45aa93add98ba3ac40a993ac38fcc3aa0f6463a9cdd1a3a987e5d3a8f9eaa3a8e3164
  | 7, 19 => 0x4177f91141588a444109df9d40ff75b740fd5c8940fbfef940f8462740f03e2a40e06b1a40bd4a3540ba3bb340b7d67f40b04b7940a486c740a16ab9408d53e2408b7b4f40811af0407b21bb405b72514053abe340470c924046e1d3403aa2ec402f62f5401f9d22401e87ad400633023ff414543fe5ea7c3fd8ec833fcfecc43fb809763faa646c3fa021c53f775e1d3f633f803f5b35893f36e8fe3f1506d33f0ea2f53f0377453ef2c9303eecfcd43edb0e773eb167ca3e9bf4f73e9204e53e7f90f43e682fc53e65ce043e5e03e83e4a2a2a3e4191e33e3948983e2a98cc3e294fff3e24e9a83e2424c43e233f573e22f7d83e1dda913e19f81b3e1439d7
  | 7, 20 => 0x44e903af44e505a344bf6ebc44b0da5c44ae4d9044a2d48b4488eff644841ad044828ec6446ec0764469fe2f44462f214433319844327f68442d00d1442c3919442afad043f9671443f8662a43ee782e43e863f143c11da543b8204c43b50de243a70ae543a5743a438fb41843879ed5437f917b437cd2bb435ab78b432efcf8432ead39432db48f4328f2a342fc4e1d42e11d4e42d4ec9142c7653f42bd3b9a42b870d042a809fe426f3ed64258c7cf424b9550423d3c4e423b0fde4234b332422b496e4224a1e64222f01b41eec1fc41e95e1441ca504a41c7521f41c5f7d741c3487d41ba41a041a8351a41982af64197cdb1418f7b724184918f4183d824
  | 7, 21 => 0x480cac4447ef23c547de67bc47cd22e347c65c0e47c14fa347a379854798a982479295b9478cd2884787c204478064a1477ab962477912bf476e0a9b476d00b6476cf968475adaba475aa13c473a6d9247308869472f49f7471241884702e8f446f3f1d646d9577146b099304697f60b4695a02f46831588465a29d3465969df464f4da1463352ca46151040460ecd324600690545e8d46945e12de845e0043845d6547545d5b36a45b6924c45af514245a85849459eb65d459ded53459b34fa459a7aba458c1b08457ce1024566e4914566213445630b794561370c455dd4814559b20f454de4cd45346050451f4596451830d84516de6e451526ee44efaef6
  | 7, 22 => 0x4b2460544b17c2144b15169e4b0721694aee95694ac781234ac0c02e4ab175a44ab096b74aacdde34aac3dc34a97a0934a8e4a264a8d58c24a83e25a4a7942af4a632e214a2198354a17b4804a0fc93a4a0a94454a058ddf4a04c69849fc338849f3dd0149f1948249e592db49d9a00e49c137dd49b1cb3f49a68b81499b5245498aeb90497e8ab74976abbf496451b7495d70bd495a2b5d494076a1493ae4af492fd248492a2f2d48fdf2d748fae86848efca7f48c7cd2948c04c38489e7dbe489cb0184897f058489636af488b4d574879a9734873125e485e935b485d290d484a66674841a8d1483e4957483be7674831b49d4830af33481ecaf24811c57e
  | 7, 23 => 0x4eabf50f4ea3893b4e9787944e95000b4e828a574e732c964e64a8444e5a8cf94e503f8a4e2ff7f04e2e2ce84e1ca4aa4e162c9e4df6d1214df00e084def43ed4de32c214de1bf624dc26e9b4da171e74d9636cc4d5aaba94d5415874d3d42104d2885244d20604a4d1a63024d194e6b4ced57874cdb51174cd7dc0e4cd1a6274cc2d6d04cb2d9fd4cacc4fc4caa099a4ca9aba14c9ad3b34c980e0e4c905c754c7f88724c74d9df4c55d7474c3d8b974c3bfec74c36ac474c2e2dab4c1021324bfe37d34bfbeabe4bd380b74bd0eb074bc0c26b4ba5e68f4b994c934b92cec84b7f91094b7b1c284b72ec144b5a26174b550f714b36c4a04b3675aa4b341487
  | 7, 24 => 0x52083abf51fb152a51e1ba9751da19ef51d54e5151c02e4f51affe5e518d45d0518c5e8351750ba651657796515e990d5144eb7451439bea513f75ad5137f641510295ac51004d2d50f7724e50f73d0950f4e59f50cafb8050c215eb50b5442c50af841c50af34d550a3743350816807504b97f05047ce895047705c5046459e50448b1c502eaa455025993950122cbe500d7a3150039fe04fe8b9594fe586c24fdfc6254fddcc1c4fd685d44fd423654fcde3704fcc83ec4fbcef414fb750c94fa4e9104f9eaaa04f6fc6d44f67ad934f5a6fd74f47ef4c4f441adf4f3f67de4f3f04dc4f1775264f064b1d4ef588884ee29ddf4ee201a54edbdb8e4eae2841
  | 7, 25 => 0x553eb09b5539a68b55226e725511610f550243ad54dbdb1d54d6592e54c65b6454c1720f54c16f6c54ac8cf354abc92154920a80548fcd22548cc5b5547f701d547db453546b96795466d4b0545e03ba54552b86542a9fec541b19695414ab955410031f540efd8e53f8e5f453e05ed253dc75bd53d4fcc953c21ccb53be501853bbb74d539e2506539bb88d538571565375ddbd535d66b75359b3fb534cfb7a5349833c532862f053272c7c5321ec175310cae852fc976052f5f8e752f219fd52ea78b252e0191352ce996352bc8da352a96c2e529c53485294bc725281bc6d527463545271f78f5270f6e452368d01522f6d7b522e4789522d31bc521c2316
  | 7, 26 => 0x58c7437a58c37ad758b5a95e58a7d3995896b7bc58871ddb58849cff5874c9ef58543af758224c155813abce58119e9858039e4a57e59be057dde31c57db40a857c7099b57c5e87c5790cf04578e79015789f01b578258d057661409576429cd572f6f4b571af9ba571999785717228e570150cb56fb2fd856f3747f56dc016156d70a4956cabbf056a14018569fd4f8569e151f56691898565a3d77563a36375638135156337c84560409b255fd98a955f262bd55e3586255ca845455b241e655aeacda55a3223c5593c9de5593c3105583839c5582580355784b9c55749f3c5573b03655734399556da6c7556508a5555672e15551815c554eef9755440dc2
  | 7, 27 => 0x5bb9c0fe5bb6bcf65ba41d8b5b8e44f75b8b47325b62bd445b60eb4b5b4c7f215b38b7205b3254e55b2333b25b1b4a615b1a06355b11e29c5b04eb6c5affc35a5af33ad65aec2af05aeb2e685ade90fb5aca5d735ac4f8ad5abd25a55ab8a9c85ab5fe6b5aafba365aacf0c25a96d7c95a95afcd5a8cedec5a799ce85a757c235a715b805a6f97535a5fdbb45a46ee105a3cffa55a24f22f5a1ff0525a1effc55a1ee8a45a10c59a5a0fd8f959f1917d59cb464e59cb15b459bf3e1359ae9bb4599f20be5992e51b59798c0c597460c8594545ac593da0815937a381592dcc2059253d1f5916f36a58fc5c9c58f9f4ac58ec85ee58e9a7b558d6963f58d35d34
  | 7, 28 => 0x5ed6e6e85eca98925eca5fea5ec1425d5ebaaa545e7b8a525e7132cc5e6d15f35e4bf8bc5e4644e35e3b09385e2b0c335e1f2af35e0dad8d5e053f7f5df3faaf5df32cf65de6ba4b5de5946e5dd47c0b5dc0c5455dbde5815db7a25f5db26f455dadfbca5da496675d995c535d8cd9335d7e13575d75ad0c5d6df2175d5ec7d35d4fb8a95d472c355d42352f5d411aa75d3912945d37c7f85d196ec15d1909a35d186c365d1815015d068fe35d017f515cf961705cd503df5cc01deb5cb8464b5c90af7e5c8886c75c5f9ddf5c5b81815c47f1045c4617e25c4539315c2c90b25c135d195c0102275be5986e5bd98c4f5bcd8fcd5bccee735bc6de3d5bc2e7e0
  | 7, 29 => 0x6205d8836202cc7461f7222a61d9161e61d3b15861c7627361ac135561a5907461998e51616dfee361546abb615159d76151516d6144815f6142d568610788a560fd5a8260e5b79460dd91ac60d99d8460d6c19560d3573560b9d37860a9d917609ba710608f820d608f01096088d7de607f8486607ce25b6061a65e605c2bfe60480c0b604039b0603fd012602ebcf160222eeb601bb43c6018ea436016a8c9600e2fe860017eb05ffef8e65fe70be05fe54eea5fdec53c5fd1ad645fc954d95faa2c4f5fa624535f902a125f8d0a7e5f8387e25f83829a5f7c77c85f6459b65f48864b5f455d895f3975ba5f13a1b05f0d19ab5efcd1995ee0e9d25edf85f5
  | 7, 30 => 0x65b4cf4a65a37f6d659ce0e76598c753658f52d0657bce9e656b230a653c54e46539ae46652273bc65156ff364ef0a7e64c5e90e64b7656c64aea52064a08c94649f79ed649ef46b64943412646591ce644cf8db644528a2643eff376438425e642cc93863d45e7463d1e19963c722cc63b3b7eb63a5592a639e21dd639357186363145663629167635ccb64633cbe4b6326e6f96324045f6319f45763175dd663006fa362fec6b962fcf4c862ddcc1362d6318562c0cceb62bc2e5c62b0a60762a89ff7629b960b628c736e628be68f628562b1627d29de6269971862673e9162626a1b624d9435624a5f756245d47962415fa3623567bb622d0e09622150c7
  | 7, 31 => 0x68e2ad1668e1164068e057d568ddca6368ce079f68cdc73668c40f0e68badc8d68b1740068a3fc9b689e793d6889fe28688509b668832f496802b2e767f8c41b67ea907467e8562f67e20fe067d1992867cbe91067adb0e367a8f73067a6219967a1484c679e3ab8679da48a679c45596793ee46677efbbb67796d5c67712c07676ae4a96767de4a675a94b0673d759c672a4ad967255205670bfc61670425a96700896266eeb3b266e46e6666c4c6f166c0728d66af1a9a66adcb036684c0856680be2a6673126166704cbc6658320f6653a3d9664606fd6640f86d663c67766625159d6609914066028b8665fdfdb165f6761865e93dc065df9c0165b5e2c8
  | 7, 32 => 0x6b024b4d6b02182c6b010c036afc23066af2ed266af0fd6a6aefe1a56ada373b6ad97ffd6accd4e26ac987926ac5e7666ac0491a6abab8cc6aab1d2a6aa9d6126aa51a336aa33a2e6a9e878f6a7bb2e16a698cb76a6356dd6a59f7936a55093d6a4ed5a06a4b76f66a38ec4f6a22bee66a161b426a10009a69f54bfa69de091c69dc4ea969da458569cae70769c6928369c1e80369c1909169b06abd69a82609699d12e569904ec9698f8f776985d50269859b2d697efa2a69716f05696e78c469658b74695ad2556954d60169548d24694eff3a6948c3f86948762e6940c098693e0e7b692befcd690e7607690b0d3968ff83c268fcf56368ea371768e6a22a
  | 7, 33 => 0x6d8dd8eb6d87aff76d7663b46d72199c6d5d19f86d567dbe6d4f0de56d325cb36d2616d36d1b550a6d07a26e6d041d796cfd717f6cdf4af96cd730016cca26066cc833996cbc204a6cb49a9d6ca5bfe46c96dad26c95637b6c9140786c6cfb206c6660156c604bb06c5816526c55d0e46c55ce416c502f716c4a4ff06c4406466c40ebc86c3d6c836c383a706c3019736c2320c06c0ecbaf6bee9c076be971366bd746be6bd541576bd4a1b96bcc8d236bc2830b6bbdf11a6bad69396ba70ca76b9d21576b9ca6a46b8cbb396b78b4ba6b750a8b6b6da3eb6b58ac7e6b504f2a6b45dd4c6b3c1e276b3af8516b38a08c6b3017626b2864856b21c4956b0c1f90
  | 7, 34 => 0x70be612170a090c0708c3952707653cd70716037706b614570617092705d195970592c397050cc06704a6590703978877032d0ab7030f8c6702759d9700f7e03700d67676ff7d2056ff14a9a6fec830e6fea95456fe06a1c6fd9346f6fd59d1b6fad33bb6fab47cf6fa312836f9d17036f7696206f508a4a6f4597c26f43ea976f2eb18f6f22f5106f1b81706f172c546f0b2f436ef35e706eec8df16ee69dbb6ee55b736ecf3bf56ec31e366eae97dc6eac48236eac0e176e991aae6e8c3a3e6e77cd116e7696f56e74d7686e52abef6e4243826e3d60666e36e1126e3433cd6e22d0096e05b5cd6df347416df0fec26deaba066db6f5ff6da923b46da035b1
  | 7, 35 => 0x73c4e75773a86ee773a5532973944620736b23c97367eba97357c994734c9f767340fc757337f265732cb951732864177322a3cc7321287b731d845a72fae8f172f3819f72d4c4c272ccf28272c7a5f272c1e66372beea2b72bc21e472ab5f4f72a6bec272a6417172a2f37b728f2aeb72800926727f3775724ad6d27239a4b07238611e722f6230721de3b6721a61b5721403af7206812871faf0d171f64f5d71f599e571f2bb8171ebea7c71e37b3771c994c971a728ff71a437ce719645337191dec9717d774a717845627176d99b7171ba157152b6dd712d4622711403f87101265370f7a15070e541f070dd06eb70db175f70d14bca70d1106770cf873f
  | 7, 36 => 0x77863a7877540ede773ab3cf773a9c7c77323623772c349e771e382077026e9376ebcd8676d0c1e376bbf7e376b21c7076a8ae26769bbd887695efda7691306e768b955476883f0f767f6a6e767941037643d38276358746762a3a1b7616bf837613d0ac76010ff075e8794b75e68e4475ce4c8d75c5f8b175c0145375bec120758efba475885984757b653c75651cdf755e1631755497e57537c4017526b5217510f5ce74fde93274f972b174f44fdf74f244e374e4177e74e27ce574dd2a1a74d9cfda74ce106174a7de2074a69c9374898536747f74f3747865f374730a6574707fb4746f8f6a7440f11774381a62743129e87413256c740d7d1d73ff5c9c
  | 7, 37 => 0x7a6bf5b27a552bc07a5040567a451b037a32e6c47a2be2bb7a12260f7a0e315979fad49979ef6f1079e3759f79d94eb879d6185279c53e6079b5f00179a9ddf47999a798798ccf5179716f92796200be795f7c13795d564e795af538795984b57956335e7941415e792a76d3792a5aac79291a607926b78a7922799579200ff0790cff89790c63d478ec5c8c78ebe05e78ebb70b78de9bf378d5ff0b78ae1181789e7b0c788cb79c7881ab047879d86178740b52786dfc59786a6656785ddb12785978f078511ff2782718a17819dc187803e34177f91bf477e69a5177e56edc77dfd53c77dbdffd77d4988577d2564377cbd18277a59800778a701c7788076c
  | 7, 38 => 0x7e387f3f7e2e4f667e1ec8e37e1b01e17e1ad5ed7e151cff7e13b2997e0ce9f17dfc59867df1392a7de629e77de5e2f37ddb6c327dc7732a7db5a8e77d96ea5b7d8920d07d87996f7d60063a7d5b202e7d57d0637d4a419d7d3d964e7d0f3df37cfc430d7cf5c9777cf150857ce6a8517cde0bb17cb6e8067cb55eb97c9f7e7c7c7f02d67c68dd4f7c3b9ef67c34d6c77c34289a7c25581e7c14e1757c02c2c77bde17317bd6c72e7bc4a8807bb3add87ba3efb57b5dc4677b3759e07b36f6787b2874407afac6a87ad104f37acc2fde7acc1eb87ac56af77abee6457ab727927aade3e47aa33c1d7aa0aa587a91539d7a8fa28f7a8cb28a7a831aff7a809641
  | 7, 39 => 0x8147aab08130b7408130b34b8128f3f3811a9ba18119fa0280fcaa6180ef51e580ec46be80e61d5380e3c6c680d3e75480c69aef80c5100980a4e2c780a290518077f7198074ee73806e40e8806cc812806c43f7806a4ba9806943d180576af38051538380411c17803d6fd28032d812803070bd802e846980231ba08013c5f67fe707dc7fb81bdb7fb1a60d7f9af1507f8349fe7f7cb5047f6c93bd7f6971e87f52e1c27f5150ba7f4a128c7f3d56057f328afa7f2ae24b7f2a29347f2619507f1dbf9e7f1a8fd67ef81d4a7eee8de77eed37017eed067d7ec9c7b37ec462ed7eb814087eadfcaf7e9642097e94aef27e831f977e7f01357e6b005c7e5eb078
  | 7, 40 => 0x847346cd8467a9d1845477a68453f5e78444c2a68440af1f8428a1a9841e33b9841b456683facee083f540f783e19bc583c5d27283c5622483c51d2483c2ed8d83bfa90783b647ca83b31a7d8363c3f6835f684e835717dc8352a4868342e145833dca2283324e8f832f1604832ab1238315c73283000c1682f711c782ca2daa82b6236a82b2a86082b0af5c82afa0b1829f10148299a3a482983f53828acd55828ac9e3828886c882880f3f8275bc7c826c8033823c975a8232e6648207b7348206218881f9f34981eef3de81db8c7a81c8c2f481aaba4d819c32b2819b6b35819592b681947e7e817f7581817986fa81704eb8816d22cc81573a698157242d
  | 7, 41 => 0x87b698fb87a82a1f878389bf877e346f877cf9938778f3be8778745f875b92a987536823874a584a87494fde873c288b8737715887303edc87299de487276c6e870d7b5f87056712870115af8700b22f86f886cd86d62f9686cbdfd286c3604986bd3dbe86bbf5c586bb989c86b129c2869f76178698154f86945ef88669f43a8669e68786453eb986355d73860c2be68608582185fefde185e2a80485dae8ac85d13f4785b6fcdc85a7cd0585a4cbd1859253148577d885857544508574e552856a8c2985679d5f85646c2b856379db8539b2dc851b0f9a85079a6384ffe30684ffc7a184edaa7184eb872d84db242e84d45d5d84c5baaf84b77d6d84b1beab
  | 7, 42 => 0x8a8e0fa58a8d37428a7535398a4f8b7f8a34c1dc8a323b078a2f0bc18a1f63b689fb74e689f3be1789f0af2c89dea0d689dcda8889bf680789aec08a89934ba98987375c898652168984b62e897d0b8e89695a1c895dfe56894e9e1a8945ac3a89403b99892b3fd5891c2945891b32c988efdc9e88ef6b0288ddb23a88d9841188d65ada88c7d11788c5534e88be59ce88b334a088a614e5888486d18875e2ba8874e246886a15268869664f88650f36885bec3388522a6488505af7883b20ae8826a03488257d9a881a7216881287ac87faff6987f6dc7087f4d5fe87f0933087ef3f0887db306f87d82b8587ca6cc487c93d7087c474bf87bd1ad887bac33d
  | 7, 43 => 0x8e29d7d78e26e5f78e1df7b78e1bf7958e0fce5a8e032ec18dff31bb8dabfb228da850658da1d1578d9ebf6c8d8425078d7e646a8d7aed198d7869e68d607ade8d3bd3218d3aeff68d28b2708d27d7738d235a548d145d498d0437758cfc5fa38cefa32f8cea63e38ce6acb38ce0caf98ccad26d8cbb13f68ca1dd548c9493468c8d25288c839dfd8c6cb7f68c5fd6378c491a168c3afb688c095adc8bfbe3e68bdc7e198bd8ba188bc7411e8bc6b8af8bb9cc5e8bb1328c8ba1dbf28b793b1c8b7555028b69ff958b67488a8b55b5f88b414eb68b3cc4688b0551fa8b04dcb88af2be0a8ae474e18ae2f1388addff2e8acc513a8ac1d3288aa94f158aa2abe8
  | 7, 44 => 0x91b41eab91b3d82e91a4f7c691a36be291a197e89180cfe5916040ff915985fb914d9559911e52c690ccfe8890bda49790bd793590ac72a090962ebf908d554b908ca3269078869d907751c89073fc36906c05739063d3a4904dddc7904c71459044a7e790211671900e35ef900c738d8ff516208ff3586c8fe81a918fdfe3ad8facd3798fa4fb548f9f0b0e8f81b9038f7bf8f38f73c7e18f583d648f5565b78f533e868f4ddcde8f3b88678f215ec08f1d7bc08f10fff38f088a868ed8dd848ed6728c8ecf435b8ecc8e8d8ec351418eb6e2ca8ea3cbff8ea2faab8e97e38c8e97211d8e68f6f78e550e5e8e4b49138e3d634f8e3467d78e2eee348e2a00f8
  | 7, 45 => 0x94ffe11f94c3f89494c0f6be94bebc6f94aecca494ad781794acc9529492ddb2948722919478ee589478e90694726a86946478b494603ffe945f6d9c9430c686941f45fe940b257293ddf4ff93d56e6b93a98caf939c81439393fe43938d5b47938b73e29389847c938876f39386a16f935f4f1a93593a8c9352aeb493529cdd934e65a69345020293384e8a93247f63931aebb0930703179301392e92e53e3792ddd80692dc81ee92cbf65192baeec892a48079929274fd9291bd31927da6629274a528925becf9925aa1b3924276379238ce43923619c092332bdb922628d291fddc5f91f07b6991ecb7d991ea244691e71e3c91e2fa7491d39d7891b813ea
  | 7, 46 => 0x97e9fd5897e3684197d1cea797aa230d97a7d927979c74f497941ecf9781008d977f3c56977abe1e977147d69767597b975b29f0975793bd9752bd69974a5a399747c874972d529c9728c2da971c53999709d55196fce5c696f762a396f6d33c96f46af096f1393896de716196d0132196b1d1c096ae3f2d969a8a4c9677bd2a966a24959667cfd89653217096517699964fe9e0964ecda7964c72dd96134b26960d6e469603f29e95ff8a1295ff77d895f24b8195dce18f95cdd5a695cdc01a95c62ad995aabc219590b85b958acb4f957a9ecf956ad3289556de6895522fc3954c1bfa954a07bc952d57ed952cb062952b22c59528819895225003950f3526
  | 7, 47 => 0x9bab3d6d9ba70e929b9703f59b810b9e9b5bb1f19b5baa0a9b3849059b30d4819b17b3729b0132a19aeb76b19ad9e68b9ab8455a9aaff0389a9d4eb79a8cdd559a81450f9a5e5fd59a4707359a43ff869a3d974f9a25efa49a1ce59d99ffef8899eeacab99c9a77399b965eb99b1d5d899a0f400999c1609998e521e998dc66d9986c4ba997e3ccf997a459a9972845b995ebe0b995097ba9944d26b993f19229937be1a9933b1f7990ffb6b98f75e4d98f5fe4c98f04ae198c6cc9598a4197098a2066198a0d9849897bb259889ad269874b75a986e80b79859555f9851bf2298455cd7983b3f259836ef26980dc992980965479805a3e197fd24de97fb4442
  | 7, 48 => 0x9e7937709e702b1b9e672afb9e60f45a9e59eb029e5912e49e56811f9e500e169e4ff7719e4e53079e469a269e36b0469e33d4ec9e2dbe589e2479149e11f3cf9e0d47ce9e0b4d369e0665df9e05ebda9df165509de491ff9dd3f92e9dc7e98f9daa7bcd9da9a9399d6bafb19d6001c99d5b790e9d5991039d4e037f9d3e30579d1c0c8f9d185a189d17cb689d0c31949cf4c6399cee05e09ce83a339ce646e89ce2885c9cdc8e519cd4d4749ca75a479ca6e41b9c96052b9c7f2c819c6d66999c6cacbb9c4613889c44bee19c3461a49c3145639c2888319c233c8f9c194e349c14133a9c0a3ca09c0988769c0841379c029e899bd4a9df9bd36dae9bb85e6a
  | 7, 49 => 0xa1c22db6a1bcf586a19e83e6a19ac5dda1947d15a1920643a18ed7a9a177ed5aa14a8c27a11fe7aaa116a24ca1146739a10bf6fba101dc92a0fdb8f1a0f982e0a0e18795a0d0a45ea0ce2c04a0c15f01a0bf9eaaa0be116ea0bc3159a0a63845a0a58af5a0a0262fa09c7f18a093d74aa072054ba06bbb55a06a0ba9a0522798a04acc1ea048e404a03a73baa03392daa02ab1c0a0230024a022680ca01eb4169fffb3829ffe73fb9ff98a179ff09b9b9fd634209fc06a3d9fb9dc6f9fb4570d9fb4079d9fa6e6819fa3366c9f9d87719f892c1d9f6457389f58475f9f06ad0e9ee7c6f89ee39f5f9eb146729eab00239e99c5e79e99574a9e8c1cca9e7b41be
  | 7, 50 => 0xa4dca679a4d4300ea4d35194a4cfdf58a4cbf3dfa4c25faea4b9a5c8a4b7b929a4a067c7a49c6728a497b14ca497a2f7a4586718a451de7ea4490adba43fb11da42ac53aa42a80b8a427599ba4234630a406231da403f25ca3f6f2dea3f3bc78a3e1e4caa3d1a40ca3bd8ff3a3b74bbea3b71eeaa3aa68c5a3a7b9afa39fc079a361e8daa35ea4b2a35d342fa359e2d8a3569a00a350c817a33ce8a0a3324d9ca323bf6aa312e913a30f535aa30f43b0a306c09fa304b735a2e072faa2d910b0a2abd7d4a2a4571da2a0d34ba29686b8a293f09fa2785d63a26fa34ca24ca910a241a4fda23d3a6aa2171f1da21667e8a214873fa1e7ef97a1d1a3aea1c9ba37
  | 7, 51 => 0xa80a6233a7f0bf8ea7de7870a7db6d6fa7da4189a7d2085ea7ca4bdba7c14813a7b6abeea79b69aca78974f5a778c454a75ecfa8a75ec7e1a73ab329a73712f8a7352dc1a73369e3a72b3a68a721042fa71daad5a71603c1a7153f15a70d7892a706ef3da6f8f8b1a6e4eccba6d49e51a6bd7744a6b4cb06a6b3cf90a6b0199ca6ae84b7a69f120fa699bdbfa697cd48a6964205a672bf8ba6578d2aa640a41ca6375980a6365dcfa6213dcda61e7dd3a612076ea5f33676a5f1ecc4a5ecf5e0a5d62380a5cfa42ba596fabaa593fad9a58968f4a5789ecba56dc7a2a56961e6a53f8738a5041c51a50189bfa50155e6a4f18a74a4ef6b11a4ebb0fea4e58793
  | 7, 52 => 0xab49c28aab387fadab2ca36dab277858ab1cd5c8ab007fefaac02858aab8de38aaadf602aaaaab15aaa11690aa8ef7e2aa7ba693aa731485aa687f22aa6547cdaa48ef73aa48add8aa45ef92aa452991aa43a713aa29db81aa28bfdcaa0d975eaa0b2f28aa0163e3a9ce7a41a9b55587a99fc019a99a62a7a9984c37a9925c3da987160ea9851227a97834fda9775949a9744f92a9622045a9536d8da93b3cbfa930a090a927f774a91fa54aa917ebcda8fd293da8f1a5d6a8dc7571a8d53ae9a8d0e661a8cd2faea88e2dfda8866956a88398c5a8697a5ca862bd1da843d86da8417749a84135a5a82ed5cca82cfdd2a82101fba81eb15ba810996ba80feb7f
  | 7, 53 => 0xaea402e0ae8e3c58ae8466bdae732135ae6c4ac7ae43e66cae3d2a08ae39d5bdae170e0fae04ef61adf473f8ade71943add5809cadcd7a96adbbcfe7adb6c9f7adb0dd5dadae2acaada685f3ad9e6328ad880433ad81abe0ad74bff1ad61bd40ad543dbdad4fb26fad444677ad400959ad3d93c1ad3a5d5bad1d40b0ad1aed5fad13ee5aacf5cd26acf4fbe3acebc603ace9ddb2acd6670dacbf819aacb391a9aca5b365ac93858aac906d29ac72a514ac5bebacac584a90ac526cf0ac4ee4a6ac3db7aeac2a5629ac15fde2ac111203ac08012babf9e0bdabf7798fabea1c8aabd2f8e8abc85e73aba7945faba669f7ab9c9261ab8b1150ab7d3674ab7128a0
  | 7, 54 => 0xb177d426b165918ab15b9b5ab1597b5eb158ad0fb157a81eb1514e89b1498684b1200722b11b3480b10a3f49b106867fb104e2a9b103a1b5b0efac67b0ec7e09b0e89d2fb0dcbed4b0d183e5b0c810ccb0bf6537b0a9dfe2b09ea48db08f15ebb08c3973b086c2b3b08687b5b08645feb085131bb07148bcb0598918b0458977b03b1c5fb03ac6feb0311491b0231d59b01e0bfbaff9baf9aff56afdafedb434afec201eafdef203afd5efccafc2d7e0afb7d47aaf9eea97af98e252af84165faf81c9c5af7e5c2daf6cfa4baf552038af3e8548af3327ccaf250e7caf0ce2c6af0a1d0eaef59bccaedd696eaedc937aaed670efaec114e0aeb8f7e5aeacd1bb
  | 7, 55 => 0xb4e35bdcb4ddd1dfb4d9ef3db4d28f2cb4b08363b4abb72fb499ddf7b4957160b4868a20b47aa5bdb46b6fb3b44bdb85b449b658b436000bb4265a72b40748eeb403b48eb3fa7eaeb3ef1ffcb3e784d1b3e25050b3d1d119b3c5e788b3c24a54b3b30757b3aebd22b380bb08b36c0fb2b3686ebfb35e9826b3562109b3520c41b341a868b32f5becb320141eb3156a73b313de72b31142b1b30f35e5b2f35618b2ea0eb9b2e61f3db2dfd59fb2cdb6f1b2cca7dab2ba2b05b2a668b1b299699db27d87b3b275c1e6b26e8101b25c6253b2560266b23ccd8fb2254347b2232babb1ea3e9eb1d56b86b1b90588b1b85809b1918fb0b1873939b1838f47b18017d5
  | 7, 56 => 0xb8110090b7fafb32b7f96484b7f58f37b7df6721b7c19378b7c03409b7bed18eb7bc432ab7aef41ab7a8f6efb7a54ad1b793cbc6b787d481b77e14b7b760e134b749d50ab737b8cab727b69fb72709ceb70873a4b6fea666b6fad8c9b6e36c7eb6e02c80b6cf96beb6c3f589b6ba5908b69842c0b6967739b68b64efb66db2f5b6608407b657f013b6501e65b645a547b63e8ff7b6358400b62da85bb62871f1b6270e3bb60cb810b60aa1c8b5e0fc76b5e0ad80b5df9bc7b5b77e2ab5b461f1b59e2c06b59cf503b59b2efdb58b1f69b581834bb5784485b56264b1b556e661b54c23f5b54a1540b53fbe01b533f09fb530cb42b528e0d8b50d9741b4fddd0c
  | 7, 57 => 0xbbb190d4bbaadf54bba5b072bba1be75bb92d206bb922139bb7b7f1abb6bf353bb6282babb5675ffbb53be6abb49c479bb475f2cbb35131dbb21f33dbb1f7adbbb1e0599bb151e4fbb0d16efbafab8a0baf4be4abae435a9bad421dfbac6ac71bac15411baa42b16ba97e60bba92f12fba910802ba602075ba4adb37ba2cb096ba1ffb5cba0bd188ba021482b9fd1a70b9fb3ed2b9f6f76eb9cd3fe6b9a82248b9920d61b98be3f6b985498cb9839c69b97b98a3b978f1bfb91232bfb8e55231b8db78a7b8db4ad6b8d85c30b8d3c4d2b8b97ddfb8b4c543b8ad9e04b89f0619b89bc33ab87a8bcab87677fab8750d6ab8644295b839de42b82ebfcdb822290d
  | 7, 58 => 0xbf894475bf851e63bf6ea05ebf666733bf48c4b4bf1f9e0abf039099befb92b4bef99761beee1fccbecd8a39beaf0f29beab9042bea165c7be766b2cbe6f6822be695d85be631d16be54e56bbe4929dbbe4109e1be25fc8cbe196fedbe16890ebdfd3d9fbdbb02bebdb59ca2bdb23caebda2ea98bda123c0bd8f3857bd8d30adbd85b98bbd7b9c44bd6f3cb2bd6b7298bd5c98c4bd5c6ceabd569d44bd3004cebd2fcf22bd1857eabd16353ebd10db30bd0e6676bd0264adbcf9db5fbcf98975bcc3dd08bc962477bc885194bc878051bc55a6dcbc4e049dbc43a405bc3f83edbc2b40afbc1d1430bc018bd9bbf07120bbecc5edbbdbb2cabbbf3c0ebbb787a8
  | 7, 59 => 0xc254872dc2427bd8c23b429cc23ae845c22d90fdc20f561cc1fec366c1fcd675c1f7a3afc1d21335c1c74be6c1c7035ec1bb2dd9c1a1f633c19a451bc197ce49c18ac36bc180741ac17f1d37c158b17ac12f60eac127e76fc124aa0ac1200313c10d84cbc10c93d2c10ad5d9c101672ec1009540c0f598bec0e7a473c0e46e0dc0ae4188c0ad9bb0c0a94172c0a7fd53c088584ac0828f42c0766008c0741789c067e00cc06606e6c0540b58c053e838c04efcebc0344e46c02871dec0178e5dc00f909ec006f5e4c005c2cec0032752bff60ab6bfe71078bfd73578bfccba17bfcca165bfcadd86bfc2f9a8bfc1787dbfb0bb14bfad3a07bfa6dc52bf964610
  | 7, 60 => 0xc5bc2214c5b84604c57fd30dc5545aadc5502ebcc5481b76c5465ca3c5338d44c532c1fdc5260c42c524134fc51c6308c517fb9fc51224fec505dcf1c504e21bc4f17c22c4d7be61c4cf2a05c4c4b8d6c4b7b787c4b61c7fc49270edc48b4146c4815fa5c46e2e25c46ba281c46975e9c462afcdc45b31e5c45797f3c4355a20c4337fcdc42e7276c4299f1ec427e45fc4107e2bc405f0aac3f04a81c3e8ca67c3e5b604c3d59e60c3d46081c3d045c4c3c1548fc3c143e6c3aa5cb7c38bd864c37633d5c36b9981c361f8e1c35cbd48c354292ec3535a80c349e4c9c33155b1c3101f35c2f55222c2f3e102c2f3dd45c2ecb9cfc2b65222c2a56e5cc2a488fe
  | 7, 61 => 0xc91ed64fc90b667ac9098cacc8f8b2c0c8f237e8c8e76677c8c9026fc8971b8cc895a397c88de134c886553ac885a4f9c88007cbc87a937dc8766482c869cefbc864a3d4c861da35c83d4d94c825829cc81b12f1c7ef4cbdc7e84179c7e4a5b2c7e24d44c7dd2e0fc7c57366c7c213eec7b58e37c7a0b93ec76e594cc740ca57c73cb660c722c4afc7147b79c708d5a6c703eb0ec6fe3e7cc6fa342cc6f1b55ac6d9a3e1c6d01dfac6cea91ac6c77440c6c14ad5c69e7be3c69c512dc690441dc68acfd0c677c7a3c65854a2c64dd986c6496e6ac62c8e1bc62b88fcc62abf24c62aab9ec629c73fc60dec1ac5f9b7e5c5d622bcc5ce3492c5cd6b88c5c197f6
  | 7, 62 => 0xcca51854cc9441fdcc6e980bcc5dabe0cc3c097fcbf2bf10cbde152dcbc67032cbacd557cb9384a6cb914436cb901850cb7d8f0bcb7d4e04cb76685acb69ce5ecb5b9707cb50d9e6cb5012d4cb3a78bdcb349801cb275507cb1e139ecb0f48bccae5370fcae3ff00cae0f3d9cadbe063cadbbbf8caca598ccabe2c2bcabb9f48ca990205ca6e16cdca6dbb23ca62ee03ca5ef8c4ca546425ca510f31ca3d6bbfca3444cdca288e20ca286de4ca2828fbca261786ca08f644c9fb10a3c9f3d846c9ea613bc9e8e892c9d7625fc9c45eccc98e47ffc98cdb97c976101fc972d9b9c96fe6b4c95b1a9dc93615f1c93586ddc92a9da8c9285529c92022dec91fbe5d
  | 7, 63 => 0xd008a737d00843b7cff609b7cff42cabcff2d151cfe0b2a3cfd949c0cfb93b24cf972bc8cf8adf10cf89ee0ccf73c5f6cf6d9401cf5420d8cf104267cf07a581cf06334fceea398ccee55a3ecee27a34cedaf033ced5c5e4cebb68a3ce9d354ace9c234ace94deb1ce8a0b2ece6b0b63ce5f7625ce4859b3ce43ae61ce2e5755ce2e3032ce07748ecdefb0f9cdda49e2cdd69de4cdca863dcdc8ba32cdba0f3fcdaffc61cda89e8dcda55937cd995b30cd6d5593cd58f545cd52d7cdcd4803e3cd47fa33cd460717cd3787ddcd2e3d4ecd23c31fcd16988dcd0866afccffafb3ccf7e195ccf52781ccf29522ccf25505cce31d9cccdc4331ccc52a17ccb03778
  | 7, 64 => 0xd342f70ad33e04d2d31e59f0d30cb086d30c0f25d2ffe58bd2e2b363d2d8ea63d2d79b92d2b65212d2b09aded2a175c4d28da698d28c47b6d271ba71d25fdb2ad257e8b9d24ac501d248728ed23c8d64d23b9873d23889ebd2338d10d2310868d21f9782d21ea73bd21d77dcd210ee89d2098388d204cc86d1efac84d1e5404bd1cce4d6d1c8a31cd1c6eaa5d1bac628d1b1315ad1a0f434d1967357d1851a34d171a6aed10ff778d10d190dd10ba971d106a349d0f46623d0f39e1bd0f045e1d0eed897d0d31777d0b2fbe9d0b1cce0d0930e8bd09297b6d0884855d0766f05d073df2cd06fa9abd06f0e94d06ac56ad0523ab0d0390299d033f968d023bb42
  | 7, 65 => 0xd61a90f7d616616dd611a401d60da729d5fbe00cd5db1a0ed5c34813d5ba5b61d5ab43d9d5aa7164d5a576d8d59f3e98d57fac65d571cd3ad56e2ed0d5443201d543c564d525d3e5d5220327d51f7162d51b0240d4f171c4d4f0f799d4cbda4fd4b5a9d7d4b0fdb3d4ada4aed4a9ada2d4847d5bd47ce68ad47b92b8d476c93dd470aa0dd44455f0d43a869fd438ecc3d41e742ed4144138d4130060d40edea2d40a27d4d3ff0dd7d3fcff7dd3f92539d3eac63ed3d3e2c2d3cb818cd3c51035d3c3f027d3b5450fd3b4ff11d3a57e94d39cc05ad39bfbb1d394c8cad38ce4ecd384b116d37f1829d37be477d379eceed36c2b26d35f5289d35944dbd3571d07
  | 7, 66 => 0xd9a4f755d99d9646d984ba31d97c5941d95bb36bd95b6233d9393f92d92ea3f0d9137c0cd9109240d8efac19d8d63aa6d8c3bfbfd8bf10e2d8b20ce6d88137bcd875e4e0d871e3f2d8697810d85670a3d841a5abd836a5cfd8316a54d81973e6d80bf947d80be5c6d80abeddd808765ed7fdd228d7fb8f7bd7f82372d7ee481dd7eac8bdd7e768cfd7e5e446d7dd9946d7d7b214d7c8ad1bd7c3a15ed7ad4458d7809995d774e66cd757587dd73f0427d734ab98d71460e3d710acf1d70b7f96d6e7a459d6d18c3bd6b7954cd6b4be06d699340cd698d3ddd69896cdd6968a6fd6827ea1d67efbc7d67be305d669bb3cd6632613d65bfa0ad65b2656d62f68fb
  | 7, 67 => 0xdd09945fdd0967ecdd06e3d7dcd300c9dccedae9dcc02db3dcba6b17dc8e32f7dc8c6496dc863b2bdc851221dc759617dc6bdf6adc580c1cdc52b190dc43b0bbdc15be7adc06615adbf3b568dbda1018dbbe3bcedbaaaeb5dba90328dba1d926db96031edb8f26fcdb873ec1db79602cdb73afb5db64955cdb5f6a8ddb5e72d1db5c5c89db5bb524db27b5cbdaf3b57ddae88803dae827fddadbdb6bdad6de3adad5335fdac314b1dac2d36cdabfe321dabcacbbdab95c9ddab5fe11dab41f72daa3ea24da868036da803c01da74f836da67f459da5fee47da449fe3da40191eda2fd49dda0692a4d9e72c21d9dae7efd9d3059ed9c9671ed9c9159dd9c6cb2f
  | 7, 68 => 0xe04d6edde03bd2b0e01d51f1e0168a15e010dfbae0017d31dfefc40fdfed7db2dfdeb1b3dfd9aa84dfd0a4c9dfd018bfdfcf7e54dfb96348df99d6a4df93d7ebdf86cf84df7f786adf68f3efdf4fd36fdf476871df38302cdf312fc3df273f89df130c3cdf106807def80f00def0c092deec8b08deeb28edded551a2dea768b3dea260c9de9849e3de97d81dde665dd6de5925cfde53bb01de4dbcd2de498400de49630fde41b497de3eec65de34bdb4de2e2f83de2a09ecde165839de020722ddf50938ddde2f58ddbc8b86ddb6b6d1dda6c4c1dd90b284dd8e4a38dd64019fdd4749f8dd332c75dd2b7fa1dd29ad5edd2587bbdd244168dd1717cddd12e907
  | 7, 69 => 0xe2d452cfe2d0f16ee2ba2073e2b96760e2b50a36e2b13be7e2a3a791e2a13387e29557f5e2914eb6e283c095e2785dd5e277a43ce27552aee2664f93e264e5f0e258b97ae255cb53e23a18e3e2380896e22fec40e22ca416e22c01f2e21dfef5e21d3ceee21911f7e2178fcee1fd13fee1f74cd8e1f6e0a8e1f35799e1f1d1f9e1edd638e1e94c04e1e4d452e1c90c86e1b9431ae1ad3903e184e9f6e180cfa2e173acfee16490aee1560784e1476a84e1431b74e13e594fe1382fe4e13706dae1123f13e10d0fe1e102d5cae10255e0e0ec0fbee0e4ad7be0e3dbfae0dc783ce0b85613e0b4305ee0b33524e06f8279e05ed1b0e05ce993e057fc0ce0500651
  | 7, 70 => 0xe62b425de626c786e604fcffe5f2c308e5e1b3ece5d30d51e5c81ac9e5b161a2e5aec729e5ae6e8ce59e0477e59d96b3e5996144e5968180e5728106e5705445e54ede62e54e6e14e54da510e549cb3ae5419b8be521b1c7e51e8298e50d18f3e50cd6afe50bc1f0e4b821f4e4aea01ae4a7316be4a63fcce4966ad9e48f5f95e47b2b3be46f7636e46a920ae45de151e44ca77ae437c9cfe415aa6de40862a6e4052d0ee3fca9b5e3ea8b07e3e359c6e399e8fbe38f2d78e3764d97e371f8d8e36ea3a8e35d3fd8e356b114e34c9d2fe32f3b3ce32e44eee32ad76de3247725e3245969e31177c2e305afbae2f9a903e2f73a11e2f59de5e2eeb616e2deeb6e
  | 7, 71 => 0xe9a04d5ee9a01815e985868ae9840b59e9799f20e97494e8e964c3aee95e1494e922a171e90fd60ae9060583e8fd456be8ea5ac2e8d4beb1e8c7fbc5e8bab8e2e8b721c7e8b32ee1e8abfc23e8988455e887fcf0e885de1ce881f5cbe87a4e92e85a7ff3e854581de84b73e1e848e2f8e847af82e8336057e829ac06e818e661e817d8d4e80761dfe7eb30e7e7e5d496e7e58adae7e40de4e7baf5ffe7a7b2fee79dfa21e79d5b38e7750cb2e77177a8e7532840e747056de7464db5e7365e60e731742de72b167be6ed781be6e489dbe6d3c175e6cd35a2e6c57e21e6aaed47e6a4096ae6a29096e69fcaf1e6936f92e67c845ee673c6dde634e7cde6318b73
  | 7, 72 => 0xec182ab0ec14f7caec0e5b5dec0e5227ec000843ebedbabeebec8f1debdaeb21ebd5c2afebd032e7ebcd953bebbd88aceba52384eb9e1ad9eb9304d6eb8e72e5eb883869eb874b40eb7e1f2aeb72283ceb706397eb676dd0eb5bbcf8eb529a86eb2e7917eb1f2649eb10434ceafe4b99eaf45683eae6dc86eae3802cead8cca8ead47602ead2b863eacca4d1eac36ef1eab44034eaacf0eceaab3116eaa78c21ea9c0e9dea981764ea94d34aea8c07c4ea8b3a97ea72deceea6a2fdcea5edef2ea50b532ea2a795eea20e6d9ea074306ea00d31be9f4609de9e08265e9ce8d00e9cda674e9cae13be9c3c2e1e9bf0dace9bdb6a9e9b46a8ee9a4ea40e9a376e3
  | 7, 73 => 0xefdaafc1efaeb364efa703a7ef95be8def85ff8eef80087fef7db586ef7ab892ef5e2fc4ef5ce72fef4b8c84ef35bc87ef2e9b0fef2c4c96ef02a9ebeee2b68feede1611eeca28f2eebdf7d6eeb4623aeead141beea65556ee8c5e67ee81192aee803053ee6d2563ee5cbc09ee524217ee3221f0ee2c4487ee2ae944ee12c54dedf34286edd691e5edd63798edc90ab4edc3c90ceda5e1e9ed92d7bbed564a06ed27dc13ed26731fed25ffc0ed13ceafed105b43ecf958ccecf6989eecde4c59ecd82439ecc8d02fecc388c2eca6d8f4ec9c7955ec99ef6dec9398baec8d6f4fec72facaec65e546ec58b372ec4ae460ec3e49e4ec28e3f4ec20b13cec192f01
  | 7, 74 => 0xf2f55546f2f16498f2df2f8ef2d2b8d4f2d02965f2b77ab3f2a525acf2882c51f27ff80ff2670b65f25ee065f25261f5f24c3dacf240fd0ef23f930ef2372064f22dfdf2f21b68b1f205c88bf1f9061df1eae380f1e406f9f1de31ecf1d27860f198f40df170600af16d981ff161492af151225cf1350785f1267429f11de759f10a9594f101fc6ef0faafcef0f343e2f0e80b01f0e4d49bf0d9a7dcf0d999e6f0c49457f0c046e0f0be3d76f0b6b375f0b66f51f0a5d202f0a4ef4bf0a000a7f09e83d6f09b91cef0857a5ff07522b8f072ab7ff071128bf06a7954f06840fef05ab396f04f03a7f047ce9cf041e202f03a2d22f02d76b9f025679cf019c018
  | 7, 75 => 0xf60f6f16f60f61a4f606d993f5f16f3af5ed84a4f5ece40cf5e05daef5c74da0f5b7100ff5b084d1f5aca487f59ef3d0f59b1712f5967a7cf58eacb7f582842ff56e4c46f5611b7ef55f4681f54a0a26f542c7dcf5407403f52de445f521c318f51c6e0df50ca84ff4fa1d32f4e4b923f4dba8cdf4b893baf4b303e2f4a423e9f4a1f9dcf49f418ef49e69cff498ae1cf48ea279f476af49f469dc77f46956cdf4679897f4668ff9f41c0488f4081177f3fec01df3db11d9f3caa704f3b54d48f3b09a9bf3a8a818f3a77070f39aa1fef396896af38f0fc2f37c1dabf375d4f4f3733036f34d028ff32a4c71f3201a90f3117e40f3087430f303c3f4f3031826
  | 7, 76 => 0xf9554771f94aa2d5f938d80af9333263f92dd199f923219df91b5e93f8fbfd03f8f99c2bf8ec7033f8de9fadf8dbc959f8b97696f8ab8971f8806e93f87cc516f8677c43f848f742f833943df82e5cddf82ca004f821a1bdf80590edf8037aa5f7f33085f7ca2db7f7c46fa3f7b5b8adf7b1d95df79cbb55f795dc06f7949bb9f7813a1af77a45c3f7696f6cf75a92f6f7566a5bf75095bbf72ec109f7239106f713d73ff6fb910ff6f63604f6f4507cf6ebbdfff6e2d052f6e28123f6d62584f6bcfca1f6b5bc52f6a9cb55f6a4b60bf69af728f68f2ba7f68e4a3df6782e31f670f085f66671a5f644b462f63fb8f9f62f3c0af6260755f61f6178f61649e1
  | 7, 77 => 0xfd8afa16fd87d69ffd6ada13fd676c26fd5d7e2afd5c799efd536d0dfd3a4cc4fd32634cfd2bc142fd106000fd05efccfcef1659fcecae0dfcd69e68fcd4c3e5fcb72a1cfcafb956fcaa14ddfc510e04fc4e747bfc3bb189fc212756fc1f4ed7fc0d9566fbfc5270fbd1bd7cfbc7748afbc60337fbc1bc8dfbadfa39fb898e25fb88fb78fb77b89bfb71c623fb6ae941fb5f8379fb50f6a5fb504875fb3e6e67fb2e4632fb1502d4fae284f3fac745adfabc2d41fab6ff8cfa9321d7fa72be0efa6aefcffa4e962dfa3dd24dfa25ad8bfa11d0d1fa10fd1df9f9b931f9f4bc95f9ee6814f9dfd8fef9c44b15f9c37331f9bbe27ff995223ff98630cef9611aa0
  | 7, 78 => 0xffff8f86ffff0634fffade40fff69ef7ffe4f2f3ffdc7f40ffdb729fffda8dd9ffd1f151ffc8d28effbe0adbffb86463ffb3f673ffaa18f5ff945926ff919918ff86098aff57afedff570128ff559785ff533941ff4da10aff3d1588ff144998ff123350ff083ac1fef2921bfee7923dfed3200efed22cecfea4321afe9922fbfe971ab2fe7e7e7afe745987fe69f639fe55b94cfe554becfe2aad26fe236c5afe1d1863fe0dd74efdfa76aafdfa5569fdf3875ffdee75b8fdeaed64fde47742fddd6bbcfdcf3106fdccdb51fdba94a3fda51dacfd9d02e8fd93ab53
  | 8, 0 => 0x141a2b17140ddc3213ec0a3313b478a2131d3b5412fd05a512d88d1712b5374512a036a6128177ed126f593f11f546a611c9fc5911afac1a116093e1111d5c611106cdc710eee49c10dfc44d10bcd6ce10af5719109989db0f970d4b0f88aeee0f1c517e0eb2ba8a0cf6d6570cda57470cd4669f0cd29d6b0cc838990c5bdf350c11c00d0c041eab0bedd9ed0b5d6d290b15b6280af1fed60a4a180909efeca509c8d28f0907828d080127790790ca2a07852a5a076d9aca075d3abb06d33f7406cca1c505a02dba04be9b5d0426a5410406a80e02fbbdeb02f5fddb02c7e1c6028b04db021cff930211e874020fff7e0185e19d01737d880122554d00f26ece
  | 8, 1 => 0x21a9023c214b27412136416c20bd10b41feb40ca1feab86f1fd5f0941f96edc61f28e87e1eaec2be1e21c84f1e1b1b781e08fcca1dbf2e791da3c2791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51d0c61251cc1ea541c91f0b51c7f660e1c567a591c1a73291c1160c61b9b06e31b54b30e1b30b0d61ad3e37a1a6beff41a51558f1a2ecfee1a28899f19edd2a919e4b47719b15e6819959b0d1983ef5b194eea6e1917953718ed5c0818b98c20186b8f5c1867ad14180f157b18097fbf1803566017c2485d17c02815179ba56817802805175be9b21742223f1703b38d16c885cc167ebc1d161ad833155b0707147be17a14755aa7147387c8141f8fdd
  | 8, 2 => 0x37a8b67b376a4f6936aa1577368f6cac36209e1535e8537e35895b043578c84e34f9221f34bca48e33e83ed833e1e4f433dbc03533833edf33740dd1336115603265f79931c32ec3313507a630b17a1b30a6803d307f0a6530797d6f2f55b7b22f1583e82ee5f83b2ea7d59d2cfda1512b7a0cc62b6f941f2a82788c2a5066c529e93d172990644b293de185292e66d92900b4f728f2496d28dc6999280d857f27a4a97827928aca27819342276f815f273fec7026fabff02639e61125e00859250036df24f1d90e24ba3ed6249d63ef2492319724915091240356ad23d4986c23937e852373bfe12358f6eb2238b79e2232fccd220a9a9b21d460ea21b44742
  | 8, 3 => 0x4fed6a864f4e6d214f2308104ef5be6c4e2e245a4dcff4e94cfebf194c8d80f44be20cd84b43cfa04a1cb69d49e5240849dfd619493d4cfb4937a4af48be36e947732a214749554c4716cec6470ecdb246f3f1d646d9577146ce968746cd9c5045d1eda1455fb1d044ea489043cc419643cb0728438a0115436cd639436b49e5435ab78b4303f2f442ed440f41e4c45341a8351a41a234a6411da5b7409e34a440826b97405648193ff1a89f3eca17bc3e0800243da3a9703da141243d88f5423d0bb5b13d084ce73c8ae61d3b9517d93b76d13c3b6b92a33a97ffb83a4a87f93a4179283a3b4fbd39c95bf039c3735239559c2f387f886f3860df7e37fc88ca
  | 8, 4 => 0x608a602b604bbc7e6013f4555ff63ef25fecffb25f9333e95f6ce3e65eec2d245ebd6c475e6214035e4e7aea5e471a635e0ed8325dece3b65c6c86d75c5597f65c0fa18f5b919bb95b7badac5b1760205a9a33625a5fb9955a24f22f595bb8d459428c4e592b668a58871ddb58652e3d56cff38d56cdce4e56a65876567ab1f456713ef9564fc878564cc3ef562852a05619d07f560409b255fdc57d55b00d5b559741d6552f3dc753fc1e2653fb90b353e9ff7853e3298153d94335533d435d532b31af52e2f8d752c6dafb52b2351452652dd552377d0751bfab725123e0195111b38450c1bb7d50c14ee050ba5f8b50a840dd509f8ca3506e3a1a5046c442
  | 8, 5 => 0x7134998b70821968706ffaba70227bd6700149d46fef2b266fb5b6716f9675c96f653f376ebd78496ea16f056e8f07bc6e85fdac6e3ca8b56d97aec66d686cfc6d42739e6d16df326ce0bd3b6cd46e566c66751b6bf5ec266bf2d3266be3cd786bd02c766b58cb236afb3f026aeac5db6a314b076999900369904ec96952e2d9694eed6369415288690b81846874221a6855adb567e36ec267af13ba6722ad0067108e52664a2e4d6640f86d6608c41365a802da655e0be1655be55d64ede0156438425e6430b85d63ff7f4763e020e463ce023663716914630363cc62a89ff7621b7fc561677585615096cd61318505611f665760f5b64260bf4dc96091d258
  | 8, 6 => 0x836a9b7e83490ab082fc9636824f20f6824ebd7681a2fbbd813745fe8128f3f38124f5e780b18522804dee4d80067e947f1e4fa97e67abc27e2a903d7dd7bdf57dd6920f7dcefbd27dc3c7c37d57e2b57d55c27b7c40e7c27c3a52057c1b05047bdc910e7b9abeb87b7c8fb07b4367897af98ef17ac297f57a7938dc79fc07f67985c097794a64cd7937382478e4f5a27834b39876e1ad9c76cf8eee76b73a4776abcfae7673e45e7663a7c67651891876374ac775b7bbb075a337077596bf2d75910ad3759045d8751d0c7d749f06a7747725a7745985b373f742fa73be14ec73a4843a739f2b3973793d24735a86ea72f58c2c71e3fb2171cfbe3471801e44
  | 8, 7 => 0x94213f909406f9df93a06ffc93494f8993080b4c9301e1e192e1305c92bd4609928a05769244de83923c767591ffdd07917f8e97913e368f911bcb6190dec3a290c13cd390943691900cc7b68faa1b9f8f9730f68f95124e8f0252678ed4acb68e5c135a8e349d828e3118c78dbf9f568d4f66ca8d452c7b8ca877188c53b6888c27a7848c0b847c8b3625d88a3f96dd89941c66895dd9a18911bc2488f2ca4188c8f86088c3fb8588a3b6dc8875e2ba881c49d687b4a88f87a8462486c3604986ac8c48867440dc861b4d85861a5c8185db4289859d96c685823cea84fccbd184d2c17584362643841693fa84135e9584013fe783b8206d83974926836cb1a6
  | 8, 8 => 0xa185d949a184c90da12b7e51a0bdc985a08ce91fa0643912a05927dda04f7c21a039bc459f9b20929f574e1a9e34edaf9df24a1a9deb9d439dd97e959dc6e8679d717a869cf9c3bc9cee05e09c4dfd449c26fc249c0a3ca09c08a19f9bea8a5f9bce994c9bca85189ba44aeb9b87d20b9b4c7f429b237b579b0e75849b0132a19a8d182a9a80d3c49a7af97c9a31aaa69a02cdee99f9d8c3999e3acc99661cd8991cda3d98e90a5598c8770b98a7fe43989ed46797b3be8397a2ad889790a9e0977c745d97181da996f519d9967edfc89629213695f9626495cb9afe95b97c5095a70165958aec45956af0e494ea215094dbd1b494ab5faf9452b81d943d5a67
  | 8, 9 => 0xb5bdd37bb41a71fab3c7f7b0b35ff266b3439a7eb22b6cb2b1f1f8aeb19e29acb15ac357b158ad0fb0b06ff8b040f069b0316723aff87daeafe37ca7afabcd08af99e6ccaf359018ae9fb3e9ae6ff2a8ae5dd3faae08364cadb8d1c0ad70b361ad066350acd99b96acab5189aba98afbab8e1314ab858806ab75d046ab4015eaab2b8525aaea7c7eaa7319c3a906a98fa8fc3611a8f48ae1a8aceb64a837e8f9a7e190d1a7de7870a7420870a70cc526a6ea9da8a64e8b36a61c3eeda5ef21d7a5dd0329a5c5513da5938a8ba54e664ba549f6c7a4c92733a451de4ea42a80b8a3d3d878a3bd12ada32013a5a304b735a2729855a26835d3a203df1fa1ea2ffd
  | 8, 10 => 0xcad7f953cacb121cca965058ca94fea2ca93785dca8c625dca1e5d15c9ad816cc90dcec6c8edb51ec8bac5fac88323f1c87c4895c840604cc82a4e78c7b80108c74aa3c2c6dc9e7ac66c1ee5c5af49adc52d073fc5164b1ec33bcbb0c2d474bfc2157f87c1645d2cc1522335c11b76cfc0edcc81c09467eac026c9e4c02126d4bfa320febf75efa6bef995f1be3ac516bd95ab3dbd880469bd541193bd4946fdbd15572dbcc844cbbc64b401bbe6ae2bbbc46b4fbb32f41dbaf4e799bab4727aba7a062eba53eca2ba11faf3b9fd1a70b9fc0058b9c192a0b98f1528b96ac126b93140c9b8db3bf4b8285278b806c79fb7ba7b55b7acf0edb6b375dab65b2236
  | 8, 11 => 0xdcc2c8e0dc851221dc5b1b28dbff73e2dbe0235adb64955cdb27b5cbdae1e332dab6ff36da70651bda5e734eda3ecbd9da1ba67fda025fd3d9f67adfd99ad6ebd992242bd982c8fbd963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7c1c93cd753c3f4d749a837d7000549d6d37c15d69e5019d676da41d6363344d5e14379d5be2d13d58f793dd4c65289d4b4a79ed48d31c6d428db12d358ca24d2b37aa2d277431ed2598addd20f18d0d1c37e0ed111535ad0c3bd27d0bc3a17d0ab1f49d09be3c2d03a22d3cf7791e2cf54f589cf46f35bcedaf033ceca0d03ceb7c1d8ce26f5aace0e84ffcdef810bcd79adfbcccd458fcca5cfb7cb884e68cb41d630
  | 8, 12 => 0xf198da04f13196a3f0715766f06fce5fefb5a3deeecba126eeb98278ee3f6fdfedacebaceda087bded71f1d3ed6973f8ed070007ed03ec8becf3ebfdece124ddeccf062fecc677f9ec9f0221ec85e6b5ec58a0dbebf3dd49ebe13684ebc5bbfbeb500845eb1c83beeb047504eacf38b1eace13c6eaac3b0bea2c2158e9f6ba3be95ac8b5e7ea849ce7baf5ffe76e1fb8e7125d9fe6c3db03e6a45857e6918e0be62388c3e620c3aae5f93c5de5856fa9e50d18f3e45de151e44b50b2e4386609e337d007e286305de2182b15e1f09bdde1edd638e07b3ab3dffd34dddf0b1436deae0fc1de7c5035ddce86eeddc8da88ddb2f137dd44ebefdd1717cddccedae9
  | 8, 13 => 0xfffdfc59ff89d50dff652815ff33d146fee14d72feceb7ccfebb539efe5a0e72fe073c2afddc089cfdb187fafcf71076fc2019cdfbd97b37fba0a51cfb8cf931fabb6945faa3a2ccfa359d84f9dd0963f98cef47f87f3071f879cc89f7fa7a3ef7e5a0b6f7e1aeb9f7af6be0f7a272fef779aaaaf75ba0adf6b22f67f6b00b97f6a010b9f5b49804f542c7dcf4ed8e48f4da989ff4c886ecf4b6683ef46969daf3f2f90df3c7c4c5f36e4cfcf303e5cdf26d989ff24622c7f2084b3af1de1c4af1af9c79
  | 9, 0 => 0xf9554771dcc8f24bc43bc065ba47a1389437159c8ff96af68f8b65ae8302b3d669904ec94e31041e448b58423e51fe3b3ba45360358f846f26bd9f66242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xb2084000000894048c08000000000005000d9058c1302eca000b2028041d26016431000002c02c841810000000105107ec8800b082805d9420164250080000000000018018c45406300000000000000cd5305080290080000000000038000000005109000008601c4000000000000010002a8a8091817648405885402000000001220fd9410164150080000000000048000000009103ec1020b1008040000000000023908c82c60a017610105900402ec9000b1028040000000000007b08482c842010000000000005
  | 1 => 0x1820302460400000c9320800004aa1020181000020381230200034608246040042002018c08000022a0510000184524c13020028a64a106040006914324c08000000c09100000001344c200002320b10260400460d5214c08000000007082800d90081230200292a418260400460d5210c08006c8040518100000001081050012a842006040001816304c08000018a26100001094200e302000008201c4000006914304c080040a9060981000004540e2000000082a084000016416304c0800002286210000118524c1302
  | 2 => 0xc20a0006944304c08000d2286298100145510c130200312a0a106040000085120800000021a031000010942002302000008a1924000000000028414006a98209181000c14150430200000000000000032416420c08008c982051810000043006200003088a9826040000000314414000021007100000003150c200002028a1826040000095018800004202c42981000002540e2000021001014604000008403880000c2a1082181000c13540a3020028a8a1826040052544304c08008c10240181001843040a302
  | 3 => 0x2320b18260400650c1018c0800c0a1080181000000180e200001820502460400460c9008c080000228261000000000012105000002400c400000010832480000000a809100000814200630200000a4a1840000001094208000082a0807181000002140a200002306080460400460c1028c0800000a8051000000a058c1302002306280c6040000104018800008a80c05181001080588130200000648144000046414028c0800c49828418100006059083020010a42024604000004c01880000a2a80841810000000006100
  | 4 => 0x40b21060400460c5028c080060a2a05181000c145085302003108a8046040065508028c0800ca814091810000045406200003188a80460400000852108000082a0801181001154500a302000000021820a0061514214c08000022846100000d9050123020022a8a1826040002894048c08008428860981000c145081302000008a18a4000065508400c0800071280918100185420123020030a840146040032508008c0800c2a10071810000045049200002326080c6040030545420c08008a288609810001a4200e302
  | 5 => 0x2a0244040000016430800000018a62100000c1500853020022a010146040030406028c08000001c0510000000058c1202000002a0044040046145304c080040900091810008130508302002100b182604000180e048c080082a0805181000060280e302001024000c60400001080188000020880091810000000000002000006281440000604c9008c0800000140710000000000c510a002120b210604004640a038c08006a982051810011832406302002280b18260400654c1410c0800c2a1001181001080280e302
  | 6 => 0x702440000650c5048c08006c82a051810001a51508302000004280c40000610c1048c0800000a8051010000043048200002104a0046040000105430800000010a0910000144058c1302000008480c40000000c90488000042a104218100149058c1302000006a02440000404c1400c08000000007080000004350c200001b20a0146040046095100c08000100c09181000952500230200004030146040010440028c080040a1007181001080590930200000050244000046081028c08008c18a01181001191500a302
  | 7 => 0x6281c4000042006028c0800c218201181000003250c2000000042a0840000460c9028c080000290629000000013048200001020b2106040036481018c080000090091000000a038123020000c4a0246040010016104c080020a1020181000003141220000000828904000046416324c08004c82809181000c121484302000002401c40000000c40288000064a1003181000004300a200001826a824604000010c130800008c1aa2018100118254023020028a0b2106040005414028c08008c982091810011830406302
  | 8 => 0x1028410060400454c1028c08004002c40981001452050830200000a420a4000030416420c08008202c829810000041048200001aa840826040065508018c0800010140718100000310122000032860824604000004c028800000018a8210000118520c130200000868144000046416214c080042982421810000202812302000008a01c40000654c1210c08006c8040318100118354803020031286a1060400514d5420c08000002a031000008142002302000040301c6040036481200c080084a10031810011915002302
  | 9 => 0x1300b218600000004d43080000002086210000085521053020032864824604000011421080000c49820518100000450c820000000000242000030508018c08006c12a01181000004100a200000000500c400000011413480000caa10821810010825012302000aa2a00460400104c1100c08008c10207181001953040a302001b2a0a10604000010501880000ca98242981000d920412302000006201c4000046416314c080060a1001181001813250830200232a29826040016514200c08002ca80841810010530504302
  | 10 => 0x1824a0246040005508028c0800002082610000185305083020010a42004604000014d4108000084004071810008130480302001928a10a6040021484038c0800c422a05181000150501230200230a418a604000004c038800004082c40181000004340e200000006a80c4000051544420c08000000c0510000141450c9302000006a89040000460d5204c0800a4a2860981000004200a2000000c0502460400624c1018c0800000980910000118204023020000086824400000004912080000a2a12841810011835441302
  | 11 => 0x3026280460400001454308000084982841810001a45085302002000b2026040020480038c08008400c07181000004140a2000022aa21826040046416424c08002a8a805181000002140e20000328848246040061548414c08000019203100001054508530200282a021060400464c1420c08000d22840981000c142508302000822001c60400624c1048c08000021207100000c14200a302000000700c4000046549304c08008c12a209810019530508302000000b2104000035508008c08000c9280918000108058c9302
  | 12 => 0x28a86a106040045514008c0800c218240181000d545081302001820100c6040046085210c08000020a071000018530406302003286090a604000010504880000002184290000141450c53020028a60a106040046085008c0800c6a0280181000001500e200000000b0904000061508400c0800a282c609810019420412302002020b2006040036441100c08006aa100518100148510c130200000a600c4000046085038c08004c02c841810019421412302001b240a106040040500038c08008c102031810009542104302
  | 13 => 0x1000a014604000005503880000c298209181000003100620000082a21826040000104324800000021a24100001182140a302000000000a208006550c028c00000018a03100000003240e20000202800146040062501420c0800608040518100118214063020022a0b182604000004831080000c21aa40981000d91040a302002028000c6040030402048c08004a92809181000004508520000302868046040036441048c08000021862100000002100620000000a401c40000001481348000000128091000000031448200
  | 14 => 0x4a0244040000108018808000019284101000003040a2020000042a10404000011420480800001aa40901000002540220200000002182000000104038808000018220101000002001220200000800144040000114304808000018a09101000000010d100000002a80440400000000284000000282841010000021484202000006a8244040000105038808000000403101000002048020200000010144040000000410400000018284101000000381220200000861084000000081420808000010003101001853040a302
  | 15 => 0x2a900404000000204880800001aa01101000000180e20200000841084040000000314400000012a80101000005010d20200000862104000000000420400000021020101000002040e20200000a09924040000040008808000021a051010000042406202000008401c40400000c9028808000002a0510100000450c9202000000a82440400001040488080000228011010000000084100000000011820000000c1048808000008201101000004350520200000001902000000000310400000021a031010000005881202
  | 16 => 0x40804404000010800880800001aa8010100000510c120200000a420240400001444308000000182429010000050085202000000b0824040000000414400000022805101000000281220200000400144040000105410808000018a051010000000109100000008200440400001151008080000128031010000000048100000008402440400000c9008808000000c091010000045485202000004a8244040000105008808000002803101000004540a202000004202440400001141048080000014071010000031406202
  | 17 => 0x8a00c404000010d0488080000212051010000051508202000002081c40400000810488080000182011010000042100202000000b20a4040000115304808000021284101000000501220200000a021240400000d5420808000029086901000001044020200000000982000000108028808000000c0510100000520c12020000080a004040000084028808000028242101000004210420200000608824040000115324808000020a8410100000058c5202000002a814404000010d4208080000028051010000042412202
  | 18 => 0x2001440400001150088080000192031010000041406202000000009220000000c5420808000018282901000002500220200000001922000000144420808000002c86901000003050020200000a0a0840400000400488080000202011010000043012200000008a18a4040000081028808000012a209010000005908202000008098240400000c120080800002926090100000514c120200000840824040000101420808000022a409010000030406202000000101c40400000162148080000202071010000000085100
  | 19 => 0x400044040000016404808000020805101000003500a200000008080c40400000410488080000280629010000035440202000004280440400001153148080000082031010000042504200000004001c40400000c1410808000008007101000003050920200000841004040000085038808000020a051010000045484202000006090840400001142148080000190031000000030481202000006a90a4040000115104808000002c649010000020406202000006a8144040000055048808000020a091010000015500202
  | 20 => 0x6280440400001484308000000000468800000040412202000006402440000000164008080000128209010000040002202000008290a4040000109430800000020205101000004000e202000004a880404000009403880000001aa421010000043402202000004280c40400001080488000000108011010000005880202000006490a4040000084038808000012a8210100000424c1202000008202440000000d520080800001aa20901000001040a202000006aa084040000000134400000019209101000004500a200
  | 21 => 0x1c20400000550488000000218641000000035006200000008482440000001414348080000212051000000025006200000006a824400000010c410800000012a09100000004001220200000a098a4040000115200808000022803100000000590920200000a020a404000008404880000002000310100000500c920200000829824040000085048808000010a0510100000520c5202000008a1004040000140420808000021201101000004150020200000a420a404000014d404808000021207101000003200e200
  | 22 => 0x2102040000000324408000000080081000000004110200000001002040000000314408000000042881000000010d102000000020820400000004144080000000030810000000002102000000020220400000004244080000000420810000000040102000000018220400000000284080000000408810000000012102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1c12014060441003c05020050380003405024010240c0200b0280902007018050140400c0200400
  | 5, 1 => 0x24020501b0381a0241406406054060581804c08024120301701415000160501501c140201301410
  | 5, 2 => 0x501406414050050400905c0802814014000501405012020180401b0741a0701000c120540805014
  | 5, 3 => 0x140400c19
  | 6, 0 => 0x24300bc2e0182d0b0090241d0ac2a04411024290a01100027098250901308c22074210801f07813
  | 6, 1 => 0x110431084104c1504c400fc3e0f43c0d0130ec3a0e418024130e0060dc370d8110d434008330c831
  | 6, 2 => 0x7409150531481d1445013c09018091384d07424100111304b1284911835120110d047118091141c
  | 6, 3 => 0x54631882a04c611805f0541d054570745e04409174090545c16c5a04c300244c1645815c5609055
  | 6, 4 => 0x4c730e0530746d07c721c4571c04a0186f1b8111b46c13c131ac6a1a4111a067198111941d08864
  | 6, 5 => 0x9085210830f8822044a2007f1b45004c661f85c1f47c1ec7a0447917c780c44a038771d8501d474
  | 6, 6 => 0x4484130090248f1dc090748e054092048d14002074132308b09c15228842242f2205021c8702486
  | 6, 7 => 0x2709b268092141d0241d0246717c9926097054962146b2080914c951a4562501c24c922440919090
  | 6, 8 => 0x1dca90ec72140020780e2a00929c92298a50545529027220a3288a11cc8d074a00fc9f1cc1d2789d
  | 6, 9 => 0x3c182607922cb12c0af074530243201815088ae2b49b1f8091dc151f0022b0152acaa0a01102453
  | 6, 10 => 0xbcb9054b812c982dc7f11cb61f421194b52b80214c091d4980440f0ecb4284531dcb304c15038b2
  | 6, 11 => 0x541104cc52f87b31058138c33080f090c125c0f180521d40e30061054bf2f8132f4bc2ecba05409
  | 6, 12 => 0x241d344d033cce1bc6c018af2e0cd0f811330cb328090d8c93200931cc6114810543e2c8151b85d
  | 6, 13 => 0x18d81d4b8000d73587e054d51ec6105475054d42b0d31e813024ac05415348bf04cbd1c43e0241d
  | 6, 14 => 0x23cbe3880f1cce138015024750382c038df1e07f038de2e0b70b08a324dd1d4dc370d736cda024d9
  | 6, 15 => 0x1582204c9904cbe214e73988b2549a07c720540228c0e270e502409024e437c240881538c9007c72
  | 6, 16 => 0x100090bcec044a7070d20187e024eb28ce80242504c113a89e26c38268090601d3a41905406054e8
  | 6, 17 => 0x441104c730cc09190a1090f02d02314cb637c1d04cef104ee04c5113ced04453214092941d01809
  | 6, 18 => 0x3e0153001d3dc1d054f63d415074e92cc153a0f40187d3cc652d4731cc15168c504c13330f2070f1
  | 6, 19 => 0x3ec1d1fc790881104c7f04c533e87e1ecc51e409098542841d3a0c4018a50081d3e41325c53074a5
  | 6, 20 => 0x23c1137d000f0022f8241406923413008ff1388c054d3054810180d00811024fe3f4cb1ccfc00836
  | 6, 21 => 0xf024414d7208e44102c238150445302411054eb024240550302411408f3404092f8f40900b0246b
  | 6, 22 => 0x3f10b4289a054f43f8e504c11024a40442342422024150750804c8f41ce20750615c1d154e00249d
  | 6, 23 => 0x1e41c07453141121d51140c1805510044094040e3501d0250f04d0e0b0f50c0901d10d0450c01802
  | 6, 24 => 0x54ee0451904c021d4e0460cf0745645c3709c8b075162e0092b80e149154507f1d513074e307505
  | 6, 25 => 0x2b000244d31e08104c0614c1d17c091b8a40cce81b85e01909478150541d430024751c3a11b03d1a
  | 6, 26 => 0x499254902c025231a8530080947c1d03c13094f7489213b050220ac0dc26480fa02411414eb0b51f
  | 6, 27 => 0x3c09170152c48d0088c4b0cb044b8074f51cccc1412b4a84c4741d1f82b1fd29019280242f31527
  | 6, 28 => 0xf0154613539104238de4d0224cd26024092e09821c4e0389c4c89914d31235300252f33d2e44d2d
  | 6, 29 => 0x4ec453f00f04ceb088d61300904d07134b226c1d1f93a110e8154194e4090b1384dc3f4b42327536
  | 6, 30 => 0x249a03941298b633009500784388504c304fc4d1cc314413e0553d3f53c2cc1121c090741507409
  | 6, 31 => 0x2fd460441d5143f1cc6504c6f2e91e0241104d150541d15d441591a50c9e024060454215c1c15c09
  | 6, 32 => 0x1354b3e873460093bc700b40633c9b2ed4a0241d2847f5244e3346e0747b0b013054a552147330ae
  | 6, 33 => 0x440f33c0951c530551b54491540024194f03c1d1cccf1cc133dd4e2b94d024d4330180454c01837
  | 6, 34 => 0x2450220980744e09c132b10546c130dd550447355113074cf05409139530ad52044ba46c490187f
  | 6, 35 => 0x4cc020247214ced03c23415314d81d4c0221ccc8258130740f55d0535d56090a31cce00c4662c4bd
  | 6, 36 => 0xd411000061f8f515ce30c8cc1cd224b44c4fc1105438560153d40f4c01507411330ec3792633024
  | 6, 37 => 0x4c80d024150255d380a80255c064534c813018870715b4d95a4ed591d5130e013025101e4134c40f
  | 6, 38 => 0x5116458c7f04d62054d733c13071320006e074094cd614e0be13cb229873485605007457d330455e
  | 6, 39 => 0x504eb5a0da130095004003809390a509c0259c253ad6607426054541e02621d652e009054eb4cc13
  | 6, 40 => 0x5087404d6c0341505453024113241126cbb4154202564024f404c1d1fd6b074150916a0bd691ec53
  | 6, 41 => 0x1856000002708d438f423cd550811055481316d170090380f0748d32ce02c93e04c022c00004cda
  | 6, 42 => 0x15c4d038091cd18104e805409140e4199395380904c09008734602a465511c91c551700816f5b8da
  | 6, 43 => 0x45730541308806440792c1103b4151cd18330402cd705c8cd32415320e7045710181131c501a806
  | 6, 44 => 0x57c5c4681502499060564584c2589d1f0351cc535d4060245002409138311402c538b61cd740450c
  | 6, 45 => 0x52578074cf14c5f0246e1d40915c1d31c130241d5dcd11586554c73064e7478dc13d3e5d8bd5001d
  | 6, 46 => 0x8c8603d6f09567208812f8353dc905a17a0997937050594020396009c5f074350801335c09000e4
  | 6, 47 => 0x2a1811584c44d6344c09018132f8091790544980044095fc7f5f8da0bcbe5f40904d7c3ed7b0d415
  | 6, 48 => 0x4d353d02360ce00086a59c3a0457a080c017c3733d8214c8214d1c42015229680444e0740913c24
  | 6, 49 => 0x414131008b24cb30541559d05624091a53a620e861d861940e198506156f610cd025670441127136
  | 6, 50 => 0x3f4ac2cd8662d8139c6d0454a0ec1103905075100251d0898a270150b06a138411f8f10240204c8b
  | 6, 51 => 0x198f024023a0110540604c52044091b82404ced0443d2d8fd0258e3090c47ccf634500f98c05510
  | 6, 52 => 0x44cf1a86c2d84016cd86485314c116446a0255302535158155d826640690706a3a02a008991340e
  | 6, 53 => 0x38196654d44f80e6504c0244d24009054fc419901306850413024e4194732a5932044429844024da
  | 6, 54 => 0x256e0d8da4f856600131fc0203d930541d35078044092344c054cc4f98e170550748b044a80540e
  | 6, 55 => 0x44a3208152099733453024660b02c5f0e9024c309015025822f94504409420bb0245344c7321969
  | 6, 56 => 0x169850b8631f056074a00451c0501505522024ec57c000097e3f01332d9904c000751066009458cc
  | 6, 57 => 0x484ca1941d5344a07415669520244f47823130b66198b14c6a0255f2d1730653422c0f0f8af4691d
  | 6, 58 => 0x618471386314c110740236023024064112f0b0096719b04ca0064c20441d47c1d4e9773a00908ca9
  | 6, 59 => 0x51c7303c2c08c0904519018dc0459f2bd9e04c154d40e35d9d5a02615026555840446e668c304c24
  | 6, 60 => 0x7592680154640263c8c054091400e44d8f33c295b5592e13c0240636824128135b0bd2940e5ed92
  | 6, 61 => 0x578061b015140650544e4182123c4a054ad3b8060a8c614d590242419ca963d34055780814a1cd5d
  | 6, 62 => 0x22c091f89839c200741d3616222c0953d7c1e18e1101168802684090e4401119f51c5f044980ec1d
  | 6, 63 => 0x69c6e2643b0f9a61e05d044ae1a5a5170b414da40241103800690e90646d32cad33d1068d2c0746d
  | 6, 64 => 0x13811478cc5441d4580e30c8521406090cc0445e008025cd1a6a4c32600009065075726a1850548b
  | 6, 65 => 0x2043500073260a91381d0241504c0203cb44e05d0385655815224242d40e26cca0b0130181507011
  | 6, 66 => 0x284a12a4bd3601302415038155d99e075ac60ca6039ab5541d611706a898064800241515c6537c82
  | 6, 67 => 0x5409300561c58c368112a42744d57400fe5b4536bd5b07853054822a4156b8da3c80e0548c5edad
  | 6, 68 => 0x15dab1a8244d87305559009b124013054c10fdb02ec9d074730254a03c5f27c091f00925c0e1d406
  | 6, 69 => 0x38b50246510db01080e3701d1e1371001d0ed2d055b314c1d5781d16db2348df35d796589304d98
  | 6, 70 => 0x32c1504424128d904d346dc0914db66d45039d6012c401cc0257d34589b4255030456b0546814c73
  | 6, 71 => 0x129a242422008e64d9a1024000e4e2044136c0dc5345e4d0ba67c111297a4001505413024cc00815
  | 6, 72 => 0x19a214c1504c155941d33c09075510986f1306c5a01d1b5a2054026d0b56e1a9510270242704c15
  | 6, 73 => 0x3b45f14c1105402298002046537c1d23009624800544e0d0b46a08302572024810241c5b01d0dc11
  | 6, 74 => 0x8c1d14d571802237c1515cf80b80e0086a1e4e0074bd0243504d3b001b93154d17837080095d413
  | 6, 75 => 0x360bb0e0df2a171055601109827ca315cac0443d008090240637c09234986e94d0fc736307947835
  | 6, 76 => 0x2d04c6f1b316c154404e6c81d14c536ec0614c1141050150f332c11019573601112898044c104c6d
  | 6, 77 => 0x244f0081107579580ba0440904d5f054e51a00e6f86504c821941146884054096f453054061f00e
  | 6, 78 => 0x1e9682247b024136e0865c413208bd0245314c11248661557a2450015c096fc000241d2242c0541d
  | 6, 79 => 0x441d5b08d008130440f25038054150183a04d181f07703809280110751e04409130137001c1947f
  | 6, 80 => 0x23ced44c27384e0044a01b4da055890fc272e9810f01d655153a09831014024d82b1b825979044da
  | 6, 81 => 0x15
  | 7, 0 => 0x738bd039cd075cc72dca075c97205371c0e718b8715c404c1522c0970c53038cd019c2139c2001c1
  | 7, 1 => 0x75dc804c0902460008ac75853755d4045370381d025d3128067481300009181d1075d0001cf7148b
  | 7, 2 => 0x4dde7139e673813795e4045e30241d78811785a5039e077c0277811775dc76dda22c1371dd9715d8
  | 7, 3 => 0x749f3025f20082c721f17c00930dcd055ef73c247b80e74406739ed024cd7b0064ddeb7a9dc7a5e8
  | 7, 4 => 0x70c157e9f9775f87dc4e710c37d9f5715c5000247240002413334607784e04d37009cd709e27d002
  | 7, 5 => 0x81dc181a05811f60901580e0204c0e80411801ff009c57f9fd7f1fb7740630c00741d7044000180e
  | 7, 6 => 0x7120f2600e73e090240214e0e0381304e0d2b01370a0c0006d182010020b04c0982a0904e0830c53
  | 7, 7 => 0x85ddf02402858090242c855df038b8850110090b37e13734cd4de12334020446084610055c802400
  | 7, 8 => 0x8440e87d377a0cd87a1d0761c054028420d7a0150384e0006086dd78681d730094dc098641386011
  | 7, 9 => 0x2a5de045df88cac8880004c11000ac0246a0182c0241d768002b1377f813884a90444e026200741d
  | 7, 10 => 0x14c138ae2a075fd04e298a0cd89c0e1e05371dc414c09748097b62614c06711c23362585a24805c9
  | 7, 11 => 0x74118bc137480913a1c8c9ce8c9c6804098b631026308bc0981e0b76a2e04e2d181fe000a900a2c
  | 7, 12 => 0x3a36335ed8bddd8d6348b2093341181000024137da33000b8741c6534022b00e7b01100853044cd
  | 7, 13 => 0x3480e858068f8138f63c02619335e904de900053180138ee3a14dda001c68b9e28e63884a3775c1d
  | 7, 14 => 0x25d207478000ac74a3590415044097f8094de1e900534ddde2e21c755fa7f8020b1c74dc538fe04
  | 7, 15 => 0x5647708607c002919c7055c581050811dd04e32915e6001d7806440385375c097380e8364377642
  | 7, 16 => 0x7f9d87f0cc0080275c1592dd20542478de2759d42de4a92411745c47d85373c0685dd7921ec019cb
  | 7, 17 => 0x2e2047b4cd8c94d93a437b01d75c067add775c117f5378b64d931e514ccf17d378b5c27bddf77630
  | 7, 18 => 0x7e22c7700e7d42c71800054099440914ccd8d81d6d015075f1055d778c02940538500e7185093e44
  | 7, 19 => 0x80c02835ef025da8801104e2f7884e95015000b884a468fdde94dc77d8ac94806760ac7e41d018cd
  | 7, 20 => 0x964028e22603e4c7f65803a5783c3183a568b8119541d045fe0245382e018e411814237181177ddc
  | 7, 21 => 0x7bc0987013334130c5c775c1593ddf75c1575de8038000181d024533361371a5a054130761101a01
  | 7, 22 => 0x78c11045f67d815334b7825d0045ce8ba1e811ef7424485a1500243730cc008110000e0025b0c635
  | 7, 23 => 0x81013886108f0d988e0c0764c740538e65895dd7979da14e4c0fa5d1e00214e2e7825c8d81d0461c
  | 7, 24 => 0x75c11075f68a9ce984098f5d037dc615dc78d60c0180907660044137485393c0204e1e044cd97c09
  | 7, 25 => 0x14c9398a057b0608720c9105f0000900a152b002864df03a437f4110264c71c0993dda8b80e8d45f
  | 7, 26 => 0x3a0493c5f14c5687a14018df07665008009904e7a45f8f01181c0e1826302453045de024df75e04
  | 7, 27 => 0x74a582f9c814dc574a688781504d370253404c1d99c4e0741d04e3574a342e24382666748ac2e000
  | 7, 28 => 0xa0902415056047f409924110540014dd79ac53038098b66a1e23b0002c7a00e2e2048e8359a5d5
  | 7, 29 => 0x24ac0081180e35026420263c7b5da74a29019e30c40014e6c0000e799e77e81d78c2c9701d7b21e
  | 7, 30 => 0x4c0900244709c6044022e1ec045d7038137881d01809074537700200a6d180156f9fa04dfd00222
  | 7, 31 => 0x7e9ce72e0c8b47c880ac991e2760099c1cf0541d70802055370760c2b23c9be6e95de673413901e2
  | 7, 32 => 0x3806939ea1f1fc9665475de21e1fa14c099bc0e8720979630778138b2042b0cd9685314c0082671
  | 7, 33 => 0x91a3c03a737ac001e1e60b209851c814e40054138b45f831d79c8b87d8e8866140441103811159c4
  | 7, 34 => 0x6d415959e3019c67684e00a6288e0596274039d7851d7075e304c157fc150462a024730761c8f212
  | 7, 35 => 0x8ae4c01811075957c9e33a00e7ec53181db001dc84279336788382c2b1d773a779d8099d5eb18006
  | 7, 36 => 0x2de7c0541515a1e044068103174a448b473719c90463c8f060804092b27b9e8ac055da7400975e3d
  | 7, 37 => 0x799ca92e368b4d995e367b0ac9fc488b2091820408e7e8264414cac08c008c22d8040e958029027d
  | 7, 38 => 0x4608002812b0029862b2fa4a79a5704ddc980004dc0e75e21774237e809a000e15a2703a5436409
  | 7, 39 => 0x263001f68fc099d5d27f00e7301198a5b76400726300f9d7001f77aa40001d714e2b08e3c05682
  | 7, 40 => 0xa16098c05fa10098f1e69120d14c600b0b88a40981e8371e357765b04413009de14e564ddcd03990
  | 7, 41 => 0x73a6b7728697e10039c615dd20442472e4b8b64475c138e80604dde721d5960ac0084e04e5b14e2b
  | 7, 42 => 0x2de0a771ce9141f731df04e6c0001115de68246a009fc0c4069b9c58b415000d975e1c79a8781a52
  | 7, 43 => 0x75dc904431859ce71853044530b1c809000a21de9a8570766d8480003809001c401a14950cd75dd7
  | 7, 44 => 0x2b05f8bdfa14da418009994720000e01a719201d00a5804c0004dde7194d9f41d77400045f471689
  | 7, 45 => 0x39e39480679a2b771c48e5e702453018130b01104dcc7081553c1504c150541514e39719d7a28cd
  | 7, 46 => 0x4de4085009075c900011766777a1e30244e01800a324e7a0001402c018008b80ea2d3714e058361c
  | 7, 47 => 0x90c1575ddc8700972009921c48d63c7640e78ddf0261c0562d70a2b14c1d14c0e09c536f0117d9e2
  | 7, 48 => 0x6923625a0c2b015024098704a7c9df07411044a90740273c158500e7321f86e507da447263f17c15
  | 7, 49 => 0x75853181ff019fe74811a0c067180e0467076e0c0240e74800729ce0268d828009d46076802055ec
  | 7, 50 => 0x381d721c6000c3181fd98c530445315a1c8e5dc831c58f1c44de0c912080567a2581300a6a809f6
  | 7, 51 => 0x7fa361821785053738cd9aa152e28e04409181e8719ec0261014e85871df928130380e04e38831ec
  | 7, 52 => 0x810ac8421d7381d002340460178cac884ac02409a3dd2851d72e1fd73a0c8b9c51e0132adc207409
  | 7, 53 => 0xa4a912b0537ac53749fc00235738098181d901ea840117180614e90001dd2600f0442c92813025e6
  | 7, 54 => 0x75c57042104453026127080e8a66b7f8537180e75c028400200a93748608960f044ac88e44055ee
  | 7, 55 => 0x9541374a3214dfa2a5c813a127781d912310763301809039c68ee942f9c4075d7336410184c00284
  | 7, 56 => 0x8b1f671dfd03c56776042b00e00a7ea0853a560c799fa8d0532f41da1a2b775f68300675c0f92c24
  | 7, 57 => 0x141c20f937000cc04413950027e9d0a0a9685237075c2929d28721c039ec0083e82e2c8bc0903800
  | 7, 58 => 0x8723214c31a5e1c780110241d045370267da09db1e289009c5765c914dc43340e8522d00219045dc
  | 7, 59 => 0x97299741e5a61fe70a514de39055c81e23c7d81d7a00e1e241181fc061f917c137300975c3e00271
  | 7, 60 => 0x8d01d92294a725d0565735a9b9a80005638805df7f9e901934334cd025c704dc6019c48ac351829a
  | 7, 61 => 0x541d8b8537180214e461801182a2b7bccd045d00382c77009965c5716437385903a6b024020b26a
  | 7, 62 => 0x7ca018785fa7813911cf71813158cd0741104c5690dfe074021c8062fe8c0d415776188f29d90a4d
  | 7, 63 => 0x3a056024317f9e6335fe3a0537600614c09719cb33651725d8054568d8099105f75cac0741d1c800
  | 7, 64 => 0x9000271ddf74a0204e6a334ac37c11769f604dffa3c2c159fe0762e04610848729a056739e81400e
  | 7, 65 => 0xa8240055c2074bd8c0130080e00a9f0022e748ac925379567a054067168b8ba981f1e88205004cea
  | 7, 66 => 0x2e07800a6402415045f604de887800140137d8ac14dfc0386002411039cc002010263c7222b7f42c
  | 7, 67 => 0x441d045ce0081d25a4875c53715da8d45f04c09026449021798e2e019e62fe470266a8540603a1f
  | 7, 68 => 0x3c21c054001820c055fd960537713704e977881d811c7258537bea24de1d0463c0b002a84099225d
  | 7, 69 => 0x71c1102537025f6025d79a81373a3000860259eda8c2c0005f8f0090c5ce8881597a43749377d806
  | 7, 70 => 0xa097d9ef9880e996042e0004dc608a1c68a4151cdce026449c00e90c0098c4e039e6949dc008bd
  | 7, 71 => 0x71a7304c130465e074067162e14c008c813025f80b01171a6379aa4025c9336310766a00a8471c1d
  | 7, 72 => 0x56370269a03a1c8726704c09a965c79a2c0381114e2b0466617dc6039e177009159d4024157a612
  | 7, 73 => 0x24cdaa0003fc532b1e602453824cd9e04e87a1904c11a9ea61cc110240e04c0014e357f41d8ac0e
  | 7, 74 => 0x8be092142b25f00a3c4dded000cd00a419781317dd798249830092fa1c0c4028c9e9aaa91aa627
  | 7, 75 => 0x78e387da108b5f6091da22ccd8701d00878001e8841da03800ab00e076ab076577d81187a54001e8
  | 7, 76 => 0x1584e84e6a7bc1393df698604091d29ba1e0000074230930ac14ddc2fa7f1826804e6a8727301809
  | 7, 77 => 0x76a48872682fe4392a3c88aaa7424014dce81ddd718028f01d75e4d00290a05dc9c9c572cb8731c9
  | 7, 78 => 0x8da4f925f6046510181d7481d2e236024ac870c373a570185f334249d6ad825d79ee6a7a20418244
  | 7, 79 => 0x74013885fca7dda886217bdef741ce0750f04de685a44a28131b6af8fe86054157add8025efaba3c
  | 7, 80 => 0x7f6770567604c159305303a6f001d7000009565a976230440e15aa48167f14dc6039e614eb0074ac
  | 7, 81 => 0x7142714c1175c1514c0003a079ae6d8f2537a1d28f1147f20914e7979e1eaa8db9660430c157b5cc
  | 7, 82 => 0x2609026048e860024e875e5874878931cc719c475ddf84a5a14e19039d77b8cf08dc20563c04409
  | 7, 83 => 0x8001578a03a3409a04008b137056ad978ac2a62baba7e7bce87764fa8c539120c8b63094a0479811
  | 7, 84 => 0x9023f778133a1dc04c53055fb738132dc530000911a4c2f6548781387a68044ac749e20461c000ac
  | 7, 85 => 0x92c0f039d70380271a1c0265e13811000097bc0e92415779dc93c022b80e2f6040266a1381304402
  | 7, 86 => 0x8c9fe9323025a6607689038538123f49dcc7a61275c728b537aa409025c82f400045378b9c902605
  | 7, 87 => 0x9fa127f0b8879ce075e3158150c5c404e35806483324f001d7a140675c0007409180ac4de67ac227
  | 7, 88 => 0x741177e2a7b806054022b0cd8b4ac75c4685406001c2984110260997ddc7901d14e3e05453025d7
  | 7, 89 => 0x2636911d9075ce0185304c062b1c687809019ce8500000813718099a01304ded075dc9141d7bdea
  | 7, 90 => 0x7684e9ba65075d781409025cb75c1301a1c000118c0091800e78015008cd9c9ec025f0771da02413
  | 7, 91 => 0x444e98dc27485f009fe71c0e04dcb96212748b814e1404d37711c979a1d17c15749de038cd04ddc
  | 7, 92 => 0x89cac83258055f18241114c0204c1105400a50fc720b888a780080e732b102607831c98344c8c009
  | 7, 93 => 0x8d27d7addf70402854532e00e0187302411855f404c1104dc62b0609321e0264c2e26d75c11335fe
  | 7, 94 => 0x3a10749c6018ac026a414e1b0c40e4dc0e019fa9e81d851dc7a29c7200900a4f798110560c811c5
  | 7, 95 => 0x39d70768373a309c21e04dc49e40e7f9dd50c1375d379de76acc009bde1ac8097981115e5a88def
  | 7, 96 => 0x7f0cd2e24c13937055e40029804c0914c060467b7b011074119a0090187302400044134dc539c9ce
  | 7, 97 => 0x7d81d075d72b21f01a4f8b5ec14c119493705604056001e212039d775e499d8097741104dd705663
  | 7, 98 => 0x85853771de018707885f735fb7360472a359307824e54334098324e872238b1f5a72099f9c8705c7
  | 7, 99 => 0x9b80e7d8110180e7460d7d811002b4008df93ccdad0117f5c68124907415a11d387a14a560a71873
  | 7, 100 => 0x4413964132b0ae33e938723205453026010021c815c2541d704dd703ab54ddcc33c007240904453
  | 7, 101 => 0x18cf73a369ec11a5285018117d0537f8ac76853724cd01a81334cf0240e7b81d00860761c2025e8
  | 7, 102 => 0x8b5d704431000ac0247c97c028ac150024c180ac8626a0c4114dc1d04cac8507377e3037ccf779de
  | 7, 103 => 0x258bf1813792a250381503c939140904c1d0264f905df720069000034e99ad204818132e2950901d
  | 7, 104 => 0x2411765da8241190e041c8cdad9d3001d703dd79dc02a7853075cc02400018111e1dd8526804dfa
  | 7, 105 => 0x4c097380e749de7766514c098b80f8d9c9008cc05681044cd0441314de0a14cc00a498ae1804611
  | 7, 106 => 0x8402c7d0130b0098360117dc2140ac71c117387503813a69ec4a811a64cf01a988fe1f75ccc7980e
  | 7, 107 => 0xa0195c5314e51769c5911ce181c689a439adce1e1de17e629a8cd7fa2400235719c833075054ac
  | 7, 108 => 0x711dea30097720175dc80c4cd019dfa5c00930604de340241381c027edc682811075ce91000158ac
  | 7, 109 => 0x8b5a18ce0c850098580904dd70466a78813025fa14e4f74a1b71860811ce074118580604c02076b7
  | 7, 110 => 0x3360473a830023b88411008007b1d79c235024150080e7f46077c1d71415535fa535c5009e2825d4
  | 7, 111 => 0x7bc11776630540204e28009e40082ca2e3f182b087c02045de054098f5c783015771fa8240000009
  | 7, 112 => 0x710020b29c1801d1822b721de8ba05836041e0567a1c70b1d814dc78ba1518015131378040e75c53
  | 7, 113 => 0x8d41195e2ea85cf14c132b2798241100937850117fa8f0264871c6017de27a4ac7a00089c2303853
  | 7, 114 => 0x7960ba8c5335409ab409775dd04613aa80e0380eae1fd91011046904dc13009d67a00995c00019f5
  | 7, 115 => 0x859cf719c67481101a2d910152b2640246090c537b65791c53090098ae9371a35798060253707620
  | 7, 116 => 0x44737f81197a5d90c007f4027adf904c0e7e0ac04e1c9880968694001c701a559c8007f9f102636
  | 7, 117 => 0x83cbf92a2583857054532b2a5019d704c7300205025d288695715d20381515c568ac0e045ec9a9de
  | 7, 118 => 0x9751ce046398a2a784e3c04473901ec7468e0541504c15aa211335c80020c7f4094dc097768f
  | 7, 119 => 0x7763e7226a1ce2e5d0137f4b875de9871e0a441582413aa460aa1df025c68b1d904e301801d07402
  | 7, 120 => 0x2e00004dc2026b971c4c98a5c2b00e01a16a6a99719d702698ab073754a9045d714dc67140602413
  | 7, 121 => 0x39f6044099ac15ad9e698aa60026a8f2701cd3799dfd5340e04df678e239cc1d9a81d04453039d5
  | 7, 122 => 0x77e1601a0ba40ac001379341d7522e8ba0a7481180c1d809d18a800848784dde804c6072dc577a8f
  | 7, 123 => 0x870090457804e3c33664001dda989804c538124c75c0287000135e675c5f75d37a30111800007411
  | 7, 124 => 0x440971a8aabc788124404dcc039d78b20485a4377c5f870158b60c8d6348d41390deb0240e0766a
  | 7, 125 => 0x831d7788067d811a2c06831c60d67f7f0601e0062b257850119ee3c7169f71a217bc15024137f011
  | 7, 126 => 0x334602b00903a1c14e538581100a3c14eba725e2909c60460b965d73341d74a57009d70022e80603
  | 7, 127 => 0x90d4d9001d770cd8f009056358baa1045e27d8007b00e0454d73a1692009001fd0269f7bc2c025e2
  | 7, 128 => 0x7264f0094d2b053a8c13a36aa04c0078a64811d8074098b4008100985a49a9dfd9100091002919df
  | 7, 129 => 0xa1411739d204644335d784a4379a478b5c977c151585317c5613a35775ed736560005f0240687a68
  | 7, 130 => 0x740e82409038ac002480005685a2d2e1c7870ac02456076b4000151f0e8024539245603a142b060
  | 7, 131 => 0x1da008028721e8b9d204c137840004c8b87a1479aa68e81d7b015978007680e22dfd0086015a6b
  | 7, 132 => 0x718097201d14dec7da5e2b1377f5c4a04539d5c51e1cd7d1dd0541d076b0a941d95c098f01574860
  | 7, 133 => 0x544e851c2001e991291aa5c690c09aa0008f0090263575dd50f80914dd22b2708a2a7834531800e
  | 7, 134 => 0x7724b73a09ab1ef14cb7749c6074118d000045dc0241d4dc13a2e09911e617c139c8538c1df03853
  | 7, 135 => 0x37c6d1e015001c5a99c98f23c3641d038092b0d99cc0974a860001574c4e04cb804cac0085307644
  | 7, 136 => 0x13a9014c09961f67f813738110562e77c60019ec03abb84a0c14dfd03a3c7700915a4393aac14e60
  | 7, 137 => 0xab4ac719d73364f009e80242c001d798c60aa9ef03a788b860761ee73262af0118c1d7038565c435
  | 7, 138 => 0x7a21c001d7a84000542c14c157261571a3c8f01d1302c8e4609322b05671024b8871f689c0903811
  | 7, 139 => 0x4d960540204e1ca7e3c90eb4336217a1ef008502f8060244c93c0e75658134098d657a2a1eabe04
  | 7, 140 => 0x2b078930009b0ac79800075c2132b20025d72c0e1e24f22c1d01abd7da7f03800055f68b5c605644
  | 7, 141 => 0x891fc002375a6819ca6d03a4f93002749d288e048f253026af7e4ac054cda71d7964602b1ce711d7
  | 7, 142 => 0x2e0027c8008d1d7001ec872a914c138f1d2039fd08dfe849fc99a2f04c7c7b21e0769114e2c14dd7
  | 7, 143 => 0x265714e1e9a0530380693009a35c587aa4a9435074c3ab4118106030e57018099a824038ac74853
  | 7, 144 => 0x665d78e8788e9e291c350085374c158524e14e3704de6054008f1cd0d60c8adca0080f75d3704453
  | 7, 145 => 0x985da0440e6a25d024022e00275dc67f8600d4138f1da7385614cac802575fa44925db8321a75e2b
  | 7, 146 => 0x725ee0461d1e01175c150087574815a55fc4dc5379a652e20c716018f23c15a14871fa055ec019dc
  | 7, 147 => 0x4c0e7f1d9841d78f81d1300e0385371e3404c3175c0270802025cd7d013018130740913813ac1c4
  | 7, 148 => 0x7d6300264c0240e8ea068b4091f0a9045d72fdd20241d2a4097181114e4b04478738098f1e804400
  | 7, 149 => 0x55c57201193a327d811798247781385a1c9aa4f771d7046047107c04e3173002738be7080285a8a
  | 7, 150 => 0x33460720530b221026219bdc64ddc985a1c14c158d9c78bc111f218018137c009181ce79a1403815
  | 7, 151 => 0x2b2390245f960007f0568820c0264c87c1d0000004dd7924cd000138f1c51cc11335d77700ea8460
  | 7, 152 => 0x7c61c8c809891d0a4e6a9e1d2a1d377f24f98cac039c914e0404c09758098fdfe0c5f6aca1902614
  | 7, 153 => 0x14dd714e079ea2d8b8117fa8473a158ac13931da1283100013a35377f20189e26738090381193c06
  | 7, 154 => 0x786b2001c2002368ce097f9dc001eca1a6418244af9ce92eb4024099002c8063c93dc8830ac81006
  | 7, 155 => 0x540203a8104e7217c11931dd74a3b72402a4c1d798607385314e14138098964f7c05619ea57f400
  | 7, 156 => 0x725c70001177a718da57a5dea4dc1371e7d14e3f00289139c9002442e2430741d8723e8f66c83c00
  | 7, 157 => 0x21c710cd13a397180e01809055d28485300a00719fc17c023a27a98c06
  | 8, 0 => 0x2b2c2b2acb85ac3b2a162b2c9b2257b02c5b1c53b0c53b1ac1b02c52b0537a2c4b0ec2b06c0002bf
  | 8, 1 => 0xb46c02b2c314c02b0053b42c8182c8b240eb3dfab0ec4b3860b06ca182c2b26c6b36c7b300085a10
  | 8, 2 => 0x76c7b26c3002c40540004413b02c014c0004ecbb2400b4ec714ed2b16c4b32bf14ec14dc0014ed0
  | 8, 3 => 0xb26c2b16c2002c4b2240b4000026d375c5300813076c807400b38132b0cd75c13b0ac0b3dd7b3800
  | 8, 4 => 0xb26c4b2c00b1cacb4dd7b365700800b1ac303a577dac995c02b2ec2076d0b0ebf14c09002c8b02d3
  | 8, 5 => 0x73ac8b2ad300811b4c53b36c814ecf0180903aceb36c7000537180201accb1ec9b22cfb02d3b2015
  | 8, 6 => 0x14ed30001314ec7336ca14ed3026c003ac803ad201ac904c5378ec103809b4ed3002c500013026c7
  | 8, 7 => 0x14ecbb45c6b0dc6b02cd14c0003ad0b36d3046c0b26c801860002c0b3ec2002c1b2dd0b341db0c1d
  | 8, 8 => 0x2b1e3788000240014c027d800b4ac714ed1b4060002d3b36d2000538581514ec2b0ed171ac178802
  | 8, 9 => 0xb1ec0afec5002c333400b4ac414ccdb46c1b36cc04400b46cd04c0e14c53b2eca14ec3039d701ac9
  | 8, 10 => 0xb080014c53b0cacb26c8180ac002c2b0c6014ec31805373ac6741ceb26c874000b4ac2335d0045d0
  | 8, 11 => 0xb1acf78ad2b3853b02c4001e2b1ac3b085378abf4dc53b46c0b42ccb08537e9e8b32c414ec32b2cd
  | 8, 12 => 0x14ecc076d2b0ed375eccb22c7b15e3b4a10b46d0b100675de3b200275ecab385378c00b46c8b2ec0
  | 8, 13 => 0x85ac8b1ebf73ad3045ceb14ac14ec6b480204537b3c0914ec2b380eafec8b4413afecf002ce7e853
  | 8, 14 => 0xb3ac8afc09076c818240b1ad2b2053b32d3b1c53b2ad1b1ac233453b46bfb26d3b3ec973ac5002c2
  | 8, 15 => 0xa10002c3b4ed3842cfb16c8b385314ecd14ecc04ec0b06c3b2013b1ac97d800b32c9b22d2b3ec2
  | 8, 16 => 0xb041d7eac40000eb0c15b4ed37eac6b16c97eac004ecc14ec8002c2b2a10b1053b3eceafdd7026d3
  | 8, 17 => 0xb16c000accb2acb044cdb26c495e57026c04decd04c114dc154dc0003ac8b0ed3b3c00b16ce2b137
  | 8, 18 => 0xb14062b2d0b2640b0000b04609000e14ec9902c2336c0002c1b3ece044cd076d0b28cdb3409b4c00
  | 8, 19 => 0x9b42c8b0ac3b2800b26c2b0ac9afc092b2c2002c9002cb7dac6b1ec3b0c537dad3039f6002c0
  | 8, 20 => 0xac1b4ec3b4accb200914ec104400b2c00b4aca026d1b00530180eb0c00b2ec9b12ca002c7b06d0
  | 8, 21 => 0xb0ac2b2c53b2853b4abfb02d3002cdb0053b0ac471ad1b0ec1b4240076c0b0800002c9b2853b0009
  | 8, 22 => 0x842cc001e8002d0b2ec0b36c3002c1b0815b22cb7dac7026c175dceb485314c00b42c673800b46d0
  | 8, 23 => 0xb4c00002c204453002bfb09d000053b3ec6002ceb2ec2018ac2b009000cdb0ace7a01d4dc06afec8
  | 8, 24 => 0xb02c3002c178accb3c53b38532b2c633400b0ec8b2c53b32c8002d3b1406b1853b42d3182c814c00
  | 8, 25 => 0xb46c5056c32b2c314ec3b26c975c5314ed378ec973a1601ac52b05314c02b3dceb36ce14c5314dce
  | 8, 26 => 0x73ac9002c3b1ad2039c671802b24132b2c014d374dc004ded2b11e8b08004dc157a060008097a2d3
  | 8, 27 => 0x15b12ca14ec9b48ac045d7008002b2c305453b4453
  | 9, 0 => 0x14cac2b0ac2b0532b0ac2b0ac2b0ac2b0ac2b0ac2b05314c53
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 4 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 6 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 8 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 9 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 10 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 98 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 98 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_848 : ∀ i, 848 ≤ i → i < 860 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 848 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 860 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))))))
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
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1552 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1560 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))))) (range_split (range_split (range_split (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split z7_1120 (range_split z7_1136 z7_1152))))) (range_split (range_split (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))) (range_split (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)))))))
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
private theorem z8_448 : ∀ i, 448 ≤ i → i < 454 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 454 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18445261695727893448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [15, 10]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131955__k11_aux

theorem PEqualNP.Outside.V_meta_131955__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445261695727893448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445261695727893448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131955__k11_aux.upper, PEqualNP.Outside.V_meta_131955__k11_aux.lower⟩
