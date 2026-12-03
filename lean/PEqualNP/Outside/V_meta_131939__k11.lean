import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131939__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x30303f3f30303f3f30303f3f30303f3f30303f3f30303f3f30303f3f30303f3f
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x8888888877777777888888887777777788888888777777778888888877777777
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xf0f0f0f03f3f3f3ff0f0f0f03f3f3f3ff0f0f0f03f3f3f3ff0f0f0f03f3f3f3f
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xbf37bf37bf37bf37bf37bf37bf37bf37bf37bf37bf37bf37bf37bf37bf37bf37
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x3030373730303737303037373030373730303737303037373030373730303737
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x8800ff778800ff778800ff778800ff778800ff778800ff778800ff778800ff77
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xf8f8f8f837373737f8f8f8f837373737f8f8f8f837373737f8f8f8f837373737
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x88888888ff77ff7788888888ff77ff7788888888ff77ff7788888888ff77ff77
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x8888888800007777888888880000777788888888000077778888888800007777
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xf0f0f0f030303f3ff0f0f0f030303f3ff0f0f0f030303f3ff0f0f0f030303f3f
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xb830bf37b830bf37b830bf37b830bf37b830bf37b830bf37b830bf37b830bf37
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xf8f8f8f8bf37bf37f8f8f8f8bf37bf37f8f8f8f8bf37bf37f8f8f8f8bf37bf37
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xf8f8f8f830303737f8f8f8f830303737f8f8f8f830303737f8f8f8f830303737
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x888888888800ff77888888888800ff77888888888800ff77888888888800ff77
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf8f8f8f8b830bf37f8f8f8f8b830bf37f8f8f8f8b830bf37f8f8f8f8b830bf37
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(16, 0), (6, 2), (18, 2), (6, 4), (16, 20), (22, 20)]
def r1sG : List Nat := [16, 6, 18, 6, 16, 22]
def r2sG : List Nat := [0, 2, 2, 4, 20, 20]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee46287ed16e9930a3da4e001ebf1bc1155a570a01fc784e
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa440046a80284400440a000b54000280028400040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xce68e3a61a30d466883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x291fee575aaa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f9e061f0e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (34, 2), (3, 35), (33, 35), (34, 35)]
def r1sG : List Nat := [32, 3, 33, 3, 34, 3, 33, 34]
def r2sG : List Nat := [0, 1, 1, 2, 2, 35, 35, 35]
def mpG : Nat := 0xff
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc861fdf84935a5243f7ec647
  | 3, 0 => 0xa04898758fe29c2c4935a52436d64f1e1f74f149
  | 4, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x300000003c0000000ca0000000a00000000f800000008f00000000700000007
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x13228882
  | 3, 0, 0 => 0x6c33118288cc7633
  | 4, 0, 0 => 0x6c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x45ba6e2a2ad5d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f8e61fe0e01f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_35 == dom_35) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 5 := S_35.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(32, 0), (6, 2), (34, 2), (6, 4), (6, 38), (32, 36), (34, 38)]
def r1sG : List Nat := [32, 6, 34, 6, 6, 32, 34]
def r2sG : List Nat := [0, 2, 2, 4, 38, 36, 38]
def mpG : Nat := 0x7f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa22c07f1
  | 3, 0 => 0xd913e385c98f37ffbea12614834a950169ecf1220aa7cb22
  | 4, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xab0000000100880000008d00000005088000000881400000016a800000005000000040
  | 0, 1 => 0x5500000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x814343731463145314331323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x346909abd9729a
  | 0, 1 => 0x7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f414f8ac1f870
  | 0, 1 => 0x76
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 5 := S_38.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (6, 2), (3, 11), (6, 4), (7, 5), (7, 15), (14, 10), (14, 12), (14, 15)]
def r1sG : List Nat := [3, 3, 6, 3, 6, 7, 7, 14, 14, 14]
def r2sG : List Nat := [1, 2, 2, 11, 4, 5, 15, 10, 12, 15]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03f4ffc6b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf2370b3a69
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 2, 3)] (by decide +kernel) (by decide +kernel) low_22

namespace S_27
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (18, 2), (3, 11), (24, 8), (25, 9), (26, 10), (19, 27), (25, 27), (26, 27)]
def r1sG : List Nat := [16, 3, 17, 3, 18, 3, 24, 25, 26, 19, 25, 26]
def r2sG : List Nat := [0, 1, 1, 2, 2, 11, 8, 9, 10, 27, 27, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2112282d
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0ca0a0a0af0f0000f000f008080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb3a6aefd5dc022a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf38ea6e00fe0e20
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (6, 2), (34, 2), (3, 35), (6, 4), (7, 5), (6, 38), (7, 39), (32, 36), (33, 35), (33, 37), (34, 35), (34, 38)]
def r1sG : List Nat := [32, 3, 33, 3, 6, 34, 3, 6, 7, 6, 7, 32, 33, 33, 34, 34]
def r2sG : List Nat := [0, 1, 1, 2, 2, 2, 35, 4, 5, 38, 39, 36, 35, 37, 35, 38]
def mpG : Nat := 0xffff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 4
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe439d967bb4da4f56ec2c0b314657225
  | 5, 0 => 0xa7119739a58940fe661cc8033e9727f5385d57c42b3eec7d
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000cccc00000000aa000000aa00000000ffff00000000f0000000f0bb000000bb3300000033
  | 0, 1 => 0xcc000000cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32814726542504432104
  | 5, 0, 0 => 0x32504732855328505028544328655328545
  | 6, 0, 0 => 0x32854
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffc020354e07daf82507903d4f3805
  | 0, 1 => 0xc7fa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe78d640754601bffe40af807dc72987
  | 0, 1 => 0xd678
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 12
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1a2cef2e7213d63d0a42455cb872bd7b96977bf9b62dff79989b7317ea6ce1f76e5fe7b6829b511630cbc935a1d3e36
  | 5, 0 => 0xc4a547d2ba6e77ceb6f5a4a5a7717904a25e4798a0788b979b5b931992bf07eb8fe2317a8ac538fc76e5fe7b708f56695e2627a43bfcf2ea2b6625b429f1a578195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000000081101000010a1000a10102101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3b0762688
  | 5, 0 => 0x5b6baeb6eb6db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 5 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 3, 11)] (by decide +kernel) (by decide +kernel) low_35

theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_35

namespace S_54
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (6, 2), (18, 2), (34, 2), (6, 4), (6, 38), (16, 20), (22, 20), (22, 54), (32, 36), (34, 38), (48, 52), (50, 54)]
def r1sG : List Nat := [16, 32, 6, 18, 34, 6, 6, 16, 22, 22, 32, 34, 48, 50]
def r2sG : List Nat := [0, 0, 2, 2, 2, 4, 38, 20, 20, 54, 36, 38, 52, 54]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 14
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x59a8444c
  | 4, 0 => 0xf76b1961ed06a379cba82240becd0cf0ac8b541ba69ffa60a3d5e392759c4d0965a381ff59e1b2aa551bcebc36a24718271a1bd315e9732b
  | 5, 0 => 0xff2f4bbff5222b96e8206d5c9f7c71e13e52eb7d359d7af4165a03e50763e46b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2000200020002154010001540102a802a80000000540054005400548000800080008154015400400042a8000002a800050005000500050
  | 0, 1 => 0x88008000880081540140015401408800880088008c50045004500450a000a000a000b10011001100110000028000000295001500150015
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x510c45e0d45e0f45e0345eab4560a451db4513b451cb450a9451084510745603451434
  | 5, 0, 0 => 0x510ab5051ab4510a355140a505e0a40510d4510ad5051034
  | 6, 0, 0 => 0x510a4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x33edf04ab7c0d93c12ce24364
  | 0, 1 => 0x8db33ed520fffff26eb7c304bc9b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5683bc0f903ffca903fe0ce03fe0
  | 0, 1 => 0xa903fe0568ea5f007ea5c007d5bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 18
  | 5 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe1d16dcfc6531311bd9da288a40592cb98a0ade88f640bff8aee3b2b86e9c2f883d179e5804afdb77d22532a5cb4a4a25211672e4a72ebcd3fcfae5935c94a7b29be26e715991147
  | 5, 0 => 0xe1d84cacdc3a832fd19745bbcf0cd7f9a56c3aed9f5e47599f2d00d69ac8fd7986e9c2f885bd89af5d3dccc23870716c2a68454a1198c2390ee9ea8c0b24ce3b0784a33b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210140100401010610006101851000210000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x221646103746543210
  | 5, 0 => 0x88000000088088880
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

namespace S_31
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (6, 2), (18, 2), (3, 11), (6, 4), (7, 5), (7, 15), (24, 8), (25, 9), (14, 10), (26, 10), (14, 12), (14, 15), (16, 20), (17, 21), (19, 27), (22, 20), (23, 21), (23, 31), (24, 28), (25, 27), (25, 29), (26, 27), (30, 28), (30, 31)]
def r1sG : List Nat := [16, 3, 17, 3, 6, 18, 3, 6, 7, 7, 24, 25, 14, 26, 14, 14, 16, 17, 19, 22, 23, 23, 24, 25, 25, 26, 30, 30]
def r2sG : List Nat := [0, 1, 1, 2, 2, 2, 11, 4, 5, 15, 8, 9, 10, 10, 12, 15, 20, 21, 27, 20, 21, 31, 28, 27, 29, 27, 28, 31]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 253
  | 6 => 212
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x674cf1d93deaca1c
  | 4, 0 => 0xdee6f00dd892c4bfd85b380dd53c3910c50151bfbed82883b584c850b25bfe65af309d02ab0c1bd0a6776593a574ecd69e9ee1339511b840950713257ddb421c59c6dabf45e28cee1cf31feb1586f08009f7b310
  | 5, 0 => 0x3c04827f3ad271c93a573983392a38fa38474d1237cb9da4367226b7364724a535898a7134b537fc33f0837b32f3ca58310d263c30cddae5301dfb692fff77e52fd44b0c2e8d6ee92e5796e62c11b0282bd1dff5292beacd2904c08427b9bfe1275feaf026ca9b36268c13352672df1824236c5823a1d14b22fde74222c05eb221e63d1421dcf78621394f3620b1b87a203054331fdd2fa61f204c821e33f1491dee001f1d85073f1c5bc2e01c51eeb617c271a217371abf16babfbc13db9d6b12fcbeaf12a81bdc11f2b0cd116d14df103905f40fe4b4190f66138d0e8ecb220e6c83b40cccfff90c2762b40b3838f807dc989506aa135405af3f9c02bca769
  | 5, 1 => 0x82ce5f45821d6b5981b3d79c8191b1447e4ef4bf7b3d85f67b09250e7a93284b7a43f4b879772173794d1fda78be67287869c45575f4cee07565c2c374f4315b746c32ea74365f8d73eaa0627144f0a770f9e1716f9e87496f23e7886c51a7bf6a01a6eb68c4bac66875372267b376c867923585669761cd65d1371464c83c1164751784623f7186621cef1d612db6235e6570615df6d5265b8117fa59ae55af58f55e3f58dbdd6457b6d2df57ad9d85556ce7a45074b9fb5041d6d2502cc2f34ff536414d39a74d4d2d6a6f49a10af3496057ce488542c24797b9b446ad1459452bf8d543559077412000e53fbdc28e3fb055723e7cfcf93d4e10283cf96d55
  | 5, 2 => 0xc305114ec2122b76c1a9de49c11757bebd6f45febbe68ddebb20a908ba1b872db94cf54cb7285fd4b6037f4bb5213178b3c20ab2b35c2351b3429a87b2d4fedab1521169b0b486ebb00ac050af79e300ab00695ba8a04638a827173aa7e2a114a6d75964a61adecfa5c63bfca571fdeba2082316a1dce95fa039fcb59faf90669e5659189d8d461d9a7608739a29f37399efd8c2992f1fbb98b3bfd5960d1409957ad7c4955267ba94d72f74948d1e1f944f98b89422df4892b4184b91d18f2b8f9a5f5b8f1215608e38f2d18e15e7548c33a7a08acfdfff8aa9c62d8a2a236989f9fb948957be4d88f9fcdd86ccc3668651d5e685a7a0cf849df8cf83f599c2
  | 5, 3 => 0xffd187defee910f3fec88cdbfeb36f0bfe75684efe47a66bfcd625f1fc881907f865c12bf83a821df5754050f333b5c6f1d3af0cf0918878efeecaf6ef211502eea19148ed5ab07fed1266f9ec90cac8ebf9cdd9eb3a3890e891fca0e7d8ac28e7d43fcbe7bfa2fae5632a44e46cd8a6e4109d38e3f68882e35ff6f2e1db345fe1d6113be186918cdd4e5536db59c1c8db2051afda35420bda16aea8d9ea4f98d96f1752d64de4f4d5602fc2d554551bd2ce7592ce7266cdcd91e4bbcd39c9f0cc3c7f4ecb4b7dc3cb031d2ccae9bdc4cad520f3c98a7fc3c6b95945c5b05e42c51bba08c47fad39c344b0b7c32f975ac30560d6
  | 6, 0 => 0x4f6731104f65843d4e94281c4e744b384c17dab44ad7f59e4848ada047dfadaf4782c8ca472e25f7439320594237b62b41e773a941011a4f3fd137863fbe43133f63e2d23e4f75373c94afaa3b4dcee1377f2b0435cf795d33d80d653339792631a1e55230b117c62eb518e42e71161b2e3f09212d2c60c42d0c83e02c4f21532c11b0282c0bd98a29ef65df27b9bfe125bdec56251e67732515df972311a020227960cb21c6893b1fe940211e69702e1e2551cb1c27b8bd1b2ce85219b66b4e1949af15165c1b5614db3e841463a74f13f52d3d13a4a2a81301e52612b3f5a81288ee2a117fcf9b1070a54c0ae759fb0752e6ef06271e1905d2f10500dfd255
  | 6, 1 => 0x9d7cd1db9d5a4f729bc8334f992a284c974979bd94580ad79443ba289432be94932c0ffa930c331692b4184b91c7c61d8f5b40ab8d14c11b8ce78f538c5977d48c33a7a08ad788108a03e792887f5fa9878831b484c7e0ed84691f64840e858a81788a9180f7dc487f95d5887f5dffb97df80bbb7cc1fbe47cc16fdf7cab4ef278a547bc788001d47529471774365f8d736c0bfb7308fdf9712a8d6570e709316f92c96d6c51a7bf68adf97d66bb133662c36fa261b03f6d6011f9b35f9423af5e39b65b5e2e0e30599be9b258fb8f2d58e6f25c58c2679458af978457f58c9057647bd9574bdd86573d80645606e48853b9c92352b9fb6450e1ccfb4fb414b6
  | 6, 2 => 0xf14c2e50f0a4feebeea19148ee7f0edfecfb3426ec7b6f4cec4ef7f4ec16e3e1eb523aece9a3dbc4e73aa1c6e6f78b7ee5577e01e5514195e39fa026e2aafe28e214b9b9ddf615bed96ae784d8caa672d8344ba8d6950074d36f260fd1cf2b62cf3ca80ccd39c9f0cb3a316ac9ea7394c885181bc42dbd66c3efb6a9c1ba8ce1c18f363bc13b0927bf55ea1abeb7bba7bd3d2f9abaef8eabbaa62ab4ba91efa4b9e3b15eb9ac9224b8825174b833ffb7b4e4a95bb49b635db41bdfa3b2d4fedab1ed5575b0999e17b066581eaf19960bade2fa2fa9e72701a7b7f99da78f0814a4249164a25fa3a0a252f922a1454acb9ff48b659fd341cf9faf90669e13164a
  | 6, 3 => 0xffd187deffbd0d8eff5b7bcaff29d782fe96cb13fd9f3052fd4f8bcbfb6ff64ffa9d9133f93d6d4cf8b3c781f7c77553f65e095df5e18fc2f5c54831f51ce924f51082ecf414322bf3f45547f2d7842a
  | 7, 0 => 0xf8b3c781ea902df2e39fa026e269044ac3e14ac6b98e8086b96ea3a2b41bdfa3aacb8ff0a78f0814974979bd92b4184b7f5dffb97dae4e1262f72036599be9b2564c93565051d66b2c356191258c480e1f16380d1e29e5df14e17f6b0d59fc0a090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0ccccccccffff0000f0f00000f0f0ffffc8c8c8c8aa00aa000f0f0000
  | 0, 1 => 0xaaaaaaaa0f0f0f0fff00ff00c0c0c0c088888888fcfcf8f8fffff0f0ffffc8c8
  | 0, 2 => 0xfafafafaffffcccccccc88883030303037373737ccccc8c8c3c3c3c3f0f00f0f
  | 0, 3 => 0xcc00cccc00cc0033333333ff33ff33f0f0c0c00000ffffcccc3333fcfcfcfc
  | 0, 4 => 0xccccc0c000000f0fff00cc0044444444fc00fc00bbbbbbbb5555555500ff00ff
  | 0, 5 => 0xffffaaaabb33bb33fcfcf0f0ababababf0f0f3f3ffffc0c0cccc0000fffffcfc
  | 0, 6 => 0x32323232ff03ff03a8a8a8a8aaaaa8a8bb00bb0054545454fffffafa0f0f0c0c
  | 0, 7 => 0xff05ff05f3f3f3f300003333ff00ff33aaaabbbbff30ff30aaaa888800fc00fc
  | 0, 8 => 0xeaeaeaea0000555503030f0fbbbbaaaafafaaaaa05050505eeeeaaaafcfccccc
  | 0, 9 => 0xff00ff55aabbaabbbabababa555544440c0c0c0cffff33333333000000003f3f
  | 0, 10 => 0xff44ff44cdcdcdcdff33ff00ff11ff11ff00fc0000ff00ccffff303003030303
  | 0, 11 => 0xeeeeeeeefff0fff0ffffffccfffffff011111111ffffff00ffccff0000330033
  | 0, 12 => 0xf0f0fffcfffcfefefefeffccffccffc0ffc00000ccccccc0ccc0ffffeeee
  | 0, 13 => 0xf000fcccccc00fff0ff00000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x182026080803
  | 4, 0, 0 => 0xa6010142e1808042c1ca8141a087804101c1014123459440a1c0934121c90140a3488f41a4030f40a0808e41a0c60b40a283014121c1014101c30140a101014
  | 4, 0, 1 => 0x2e0c30141a0c10f40e0809a41a1cc8f40a1c9014
  | 5, 0, 0 => 0x541c30f40a583a91e81540d0e9c7a8d0e185a650a94d861ea24687243d428d0e90ea893018f0f50a8c38f3aa14e07447546870c8402830e187a05121c30f3ea2439e1e75449c0e187a851a6c30b5
  | 5, 0, 1 => 0x12bc38602a14e070c8546870c88d2850e1970f54a1c30f34a187811c6942ad0c787a8530307a05123420616a343a13a69430f1c0102881a1c10f50a34d8f3aa146870cb1428d0e3c9a851aac30f5
  | 5, 0, 2 => 0x461c30f34a14b87027546980c3d3285381c30f50a3459d1ca246870cd1448d0c84728d0e3ce9a50a1d1333aa34b861e0142870c79128d0e3cea650a3438664a586872a3d58890e180a851a187b05
  | 5, 0, 3 => 0xa3438f6ea146866a39428d4474728d361879a50ad83861ea2438f3a8142982e180a851a1c90f51a0c38642a7038f3a69428d3031aa891a1079d50a1d1013aa343864869428d30087a850e181015
  | 5, 0, 4 => 0x2e1c30134a3430b1c6943863c3d328d0e0879a5621438602a14698188543861e04028d0c8470052c343a71ea002870405048d0e19ca850e187b85126030f40a14d863c3d550d0e190a961a1d4a15
  | 5, 0, 5 => 0x12187811ca3479d1c69448d0e84ea8d0ea47bd512356861ea597870c0542bc0e187a890818f0f50e3c09d34a146870ced42ba0e3cea850e1912051234c066aa14b87040542ad0c3d028d2e0c30f5
  | 5, 0, 6 => 0x128c3861ea246980c3d428d0ed4ea891b0030f5061c30f02a14d861e8142bf0e187a891a1c79d51234c0642a1430f1c7d428d7c3ca2891a1d38b50a7879d1ca14e061e39448d0e1912894a1c30f5
  | 5, 0, 7 => 0x5e143011ca187811c014b0d523c72852e1030150e187a04ca14684043d42870c0612851ab432151a0c30f1ca342061e99449c0e3ceaaa0e1878152c1d48f02a143c10c05448d0e19228d0e185805
  | 5, 0, 8 => 0x2c343a972a146878875448d0e087a851a1d38b50a3438644a242061e81429c0e185a85861c30151a1c79d00a143862a05431e1e38d2881a1c30f51a1c59d34a341861e99448d309c7a8530307815
  | 5, 0, 9 => 0x1a0c38616a2438f02754b0d5a187a850e7911d50a34d8642a14e070c89428f3a3902850e180c650a703a13aa343866a6946874474d2892e1c30150a1d70f3aa146861f15428d0e3cea891a1858e5
  | 5, 0, 10 => 0xa34c0c16a1c31e1e01650d0e3e4a8d0c2c70050a34c271ea343864299448d1e74a28d0e187c85123479d1caa86870c2d4b0d0ea45a89301878150a343391ca1438f3a7d42878e180a85381c79d5
  | 5, 0, 11 => 0xa3509d1ca1cf0f3a69428d0e1a629c0e1879a50a1c32202abc2870275550d0e3cea861e3901a51a1878096a1468a0c3d42ad0c3c0a891a1032150a1c32266a341871e754b250ea47a8d0e187a65
  | 5, 0, 12 => 0xa6118c1ea2431e1e39428d1e7472961a6d48f50a1d11d40a167870c3d448d0e2cea8d0e3059a50a3438b28a14686443942a50c3c72851a1c34e51a3ce8e00a1c30f3e69428d0f34eaaa1a6030f5
  | 5, 0, 13 => 0xa23438f3aa146ad0c2d55070c787a870c3c02052c1d49e1eabc3860269428d183e82851a1dc9d50a7079d1ca0c3863c3d448d0e19aa891a1d11d50a343241ca14d861e0542a30c3c72891a6030b5
  | 5, 0, 14 => 0x121030f02a24c230c3d428d043c728d0c3c71a51a1878e4ca14c1e183d428d3619ca85a81c30f50c7878e00a269870c3d46830c307a891a6079d51a6060f34a143861f4946864238d2870c3c0a65
  | 5, 0, 15 => 0x51a1d11d50b5c38648a152871e7544861e3902851e04e8e50a7038b3aa246861f4146870ce4d2851ab479d50a343d61ea14b860239438f3a80d285aa1c79d5
  | 6, 0, 0 => 0xa35f070c3d800d0e1878052c143861e0586870c3ce9a60a3438652858287081878160a611870c3d800d0e1859a50b646870c3d828d0f1c30f60a706870c3d828d301c79d60a343861f1984851a1c30b61234b870c3d828d0e187d86
  | 6, 0, 1 => 0x14e070c3d4b051a1c339600243861e05400d0e3ce9a5b8146870c3d828d0e187db6001430f1c8144851a6030f60a34386182d82870c3c72060a343861f41ad051a1c79d62c146861e39828d0e1938f612146871e7582870c7879d6
  | 6, 0, 2 => 0xa34c06183da5051a1c30f612343861e69848d0e187a660a3438c1e7580051a1c60b52c34386523d80091a1878e50a603863c3dae851a1c30f60a34386443d82870c3d01a600143861e7d57851a1c79d6001439e1e7546980e1879a6
  | 6, 0, 3 => 0x14686423942870ca478165e343861e6980070c7879a50a34386423982870c3cea0600bc2870c05428dbe1878e600a86870c3d40161a1d48f50b786861e398b051a1c30b612143863c3d828d0e1030b6b4343861e69800d061c30f5
  | 6, 0, 4 => 0xa1c31e183d80050e3cea0500146861e39448d0e1879d61a1c30c1e69828d0e1909a60a343291e39828d0e187e260a34386c23d80091a1c30b52c146871e75828d0e1079d6c0146870c3d80051a6060f5003430f1c014b054a1c30f6
  | 6, 0, 5 => 0x2c343861e69828d301c33560a34386427580091a6030f51a1c30f359d84850e187a060b986870c3d848d301c30f60a372870c3d80091a1c79d52c1469b0c3d828d2e1878e60a603861e81828d0e187a660b906861e3982e31a1c30f6
  | 6, 0, 6 => 0x146870c8940050c3c08e550246870c3d80051a1d09d50a1c30f023980051ab430f5b4246870c3d829c1a1c79d60a356870c3d828d0f7c79d6001c30f4069428d0e1879d62c143863c3d828d0e1948b60a1c2063c3d82de1a1c79d6
  | 6, 0, 7 => 0xa3430f1c6984851a1c321600146870c9142e41a1c79d60a34c070c3d828d801c30f662246870c3d82870c3c09a612bc6870c3d80090e18f0f500146871e75428d0ea479d60a1c30c1e81828d301c32160a35f071e75829c0e1879d6
  | 6, 0, 8 => 0x94146871e7582870c3c09d650146870c3d8b050e187a060a1c2061e81800d0e1909a50a34c170c3d84851a1c30f6001469b0c3d4687be1879a60a343a21e75828d0e1810f60a3438f3b25828d2e1c79d60014e071e756f0d0e1879a6
  | 6, 0, 9 => 0xa34386166986970e1879a600246840c3d428d0e187cb612586870c3d80052e1c301562146870c3db20d0e1879a60a3430f3a39828d0e1862160a1c3293c3d80051a1858e50a34386163980051a1c10f500343861e69400d0e187a65
  | 6, 0, 10 => 0x12146861e39828d0e1859d62c146870c8584850e1878160a343840c85828d0e3ce9a60a343861fa1828d301878e62cbc6870c3d80051a3ce8e50a3438f3a51828d0e3ce8e60a603861e0580090e187a05001438f0275428d2e1c10f6
  | 6, 0, 11 => 0x14687167542870c7878e6003430f1c6940091a1c32151a1c30f3589828d0e1911d60a343861f0982e91a1c30f61a1c30f1c6982870ca47a060a343c10c3d848d0f7c30f6001c30f02696d051a1878e62c146870c3d84de1a1c30f6
  | 6, 0, 12 => 0xa343861fad828d0e187bd60a1c31e1e69828d861c30f60a343862a3d828d0c3c74b600246870c3d448d0e1948f654146870c3d828d301c30b612343864e3d82870c3078160a34386d43d97851a1878e6001431e1e39428d2e1030f6
  | 6, 0, 13 => 0x146874475428d0c3c7006b8246870c3d84e41a1c30f6
  | 7, 0, 0 => 0x12146870c3d828d301c30f600146871e75428d0e1879d600146870c2d428d0e1879a600146861e39428d0e1878e600143861e05428d2e1c30f60b906870c3d80051a1c30f50a34386523d80051a1c32150a343df0c3d82de1a1c30f6
  | 7, 0, 1 => 0x91a1c30f500143861e814b051a1c30f60a343840c3d828d0e1860f65e146870c3d80050e18f0f500343861e696d051a1c30f6
  | 8, 0, 0 => 0x51a1c30f5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38d390e3cf3fafff2c25c380000c38d3dac3cd3da18008003c72c25
  | 0, 1 => 0x1b60b4e3c72c6ffc0fc00c38d390034034ae3cf3fafffffb5fffffff
  | 0, 2 => 0xdbedbdefffffffe3c236a00000003c32c25e3cf3fadfbdf95c38004a
  | 0, 3 => 0x3c03fae00f0001c30c05fc3fc05c38d390000d3dae3c2020e3cf3fa
  | 0, 4 => 0xe3cf3b0000004afc0fc00e08f0b0e00f0001f70f4fe49f4b103f03ff
  | 0, 5 => 0xfff2f6f1c30c05e3cf3b01f70f4fc38d390fffffb5e3c2020fffffff
  | 0, 6 => 0x1820804fc3fc05034034a1b60b4e1c00c00e08f0b0fffffff3c72c6f
  | 0, 7 => 0xfc1fc21dfbdf950000000fc0fc001b60b4efc0fc001b60b4e03c03fa
  | 0, 8 => 0xdbedbde000d0901c30c4f1f70f4fdbe0b4e2412421fbe2b6ee3cf3fa
  | 0, 9 => 0xfc0fc901b70b4f1b60b4ee49f4b1204206afff2c251c30c05000004a
  | 0, 10 => 0xfc8fcb0e7df7fbfc3fc05fc1fc01fc0fc0003f03fffff2c251c30c05
  | 0, 11 => 0xfbefbfeff8ff90ffffffffffffb50410401ffffc25ffcfc200030005
  | 0, 12 => 0xd390ffcfffafbefbfeffcfffaff8ff90000d3dae38f390fffffff
  | 0, 13 => 0x7006fe3cf020ff8fc0000003da
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7bc380aa4b278fff0000d7b0000d7bffffaa48240ba48a402840000
  | 0, 1 => 0xbb68b462843c7ffe4fe408208200aa48240fffc3c0fffc380fff8240
  | 0, 2 => 0xfffcbc6fffb278aa4824055b418055b7dbfaa482408208e07d7b3c7f
  | 0, 3 => 0x38aa4b24055b4d87fffffc7d7b8200000ffffaa44d87ffff3f8
  | 0, 4 => 0xaa482000003c7ffe4b2400003038fe4f240fffcfc744974b901b01bf
  | 0, 5 => 0xfff8b46fffcfc7fffc380bb68f47d7bcf87fff8200aa40000ffff3f8
  | 0, 6 => 0x55b4986fe4fe47bb68340bb68340fe4ce4044970b8fffcbc62843078
  | 0, 7 => 0xfe4fe79d7bcf870004d87fe4ffc7bb6cfc7fffffc0bb6824001b01b8
  | 0, 8 => 0xbb68b4600074b90003c7ffff8b46fff8b460003439bb68b46fffb278
  | 0, 9 => 0xfe4fef9bbf8bc7fffcbc644930382843078fff4d8755b00000007dff
  | 0, 10 => 0xfe4fe78aa4b679ffffe40fedfec1fe4f24001b0038fff41800000c07
  | 0, 11 => 0xbb6bb7efffffc0ffffe78fffffc04494481ffffe40fe4fe4001b0187
  | 0, 12 => 0xc380ffffff8ffffbfefe4fe78fe4fe40000b278aa4b240fffbb7e
  | 0, 13 => 0x3faa4b240ffffe4000001bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 108 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 108 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 108 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 108 then wireAt i else 0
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
  | 4 => 9
  | 5 => 264
  | 6 => 283
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd2fe7edbc613d40a929fe7118de795a65b98ff5a435590773e1141bb3064b30206f616a0
  | 5, 0 => 0x348936fc3339792632fc675631885e822e3f09212d7299be2d0c83e02c578ad82bc73ea82b3114af2af7648b29ef65df27b4859b26b5479226a5cbac25500662251a9bf72515df97249b183d240a507f2406806c22d7cb3e22c5d36b2287ccae227a29fa1fbaad3d1f16380d1b49a3511ae126f51a80767419cd888319751fbc18306a4818052693165c1b5615e6a9dc15d708f514e17f6b14ac1c17144dd237142b9d5f137692ce1333796212b3f5a810bb40040f6d08d10ef46d2c0e24eb630dc07dda0d674edf0be933c909b30680098f9d3308d8769f087b1dd70871e9ba083a5e55053e0454033350e5025dc5c701dadd0601bc14db01496f42004cc024
  | 5, 1 => 0x79e457ac79188c797861a74975c9994275611ce675006c6570552b026f8f4c696b3db38a6933001b684073cb6782717167422934670b17bb61245beb5e3c0a1a5e2e0e305c3c0acc5b7ac67b5acd224f599be9b258e5ba15574bdd86550d7fce5493a5435461d1ea53f9558e5398a50d531f795752b9fb64528c6b4c51ff36bd50e1ccfb5051d66b4fc88c7e4faf070a4f8e5b594f6731104f1e0bf04ef3cef24e780e394e744b384e12e8404c8ec1674c06f15e4a987d0f49492b114782c8ca472e25f746a49b1f443f929643ef940642c00ffa41f0a53840bb57993fbe43133ad443743a8e0deb3a34a5233921b2e337be54073759a6f0373ed04d36209ee4
  | 5, 2 => 0xb9985443b96ea3a2b833ffb7b6f14ab1b5fabc6cb532f956b49b635db41bdfa3b2e758eeb230bb12ae8e567cad0c613dad0ace29acdfced7acd85ba9aa66aabba9e72701a8f8042aa7a7eaf9a690455ca57d1fdca4249164a22441b9a0d3f2aaa0a3477b9d4005eb9bc8334f9baa0d909acea3769aa52bb998be0fcf984b3036970c960a9492f514930c33169099ead48cd71f268c1936e08ba499e58b2aac9d8ad7881088d77a7488877be4887f5fa987903cd284c7e0ed83eff46c83adf59c836dfe32821ec34082087a6f80f5f3fb80a2cf6e801559427f95d5887e9014d47dc220d87dae4e127c3b9b517c052b8d7bd83e937bd6b82b7b268c217a38d9cf
  | 5, 3 => 0xf3f45547f3c9d25af2ece819f1a4491bf14c2e50ee7f0edfed8fec08ebff8787ea902df2e9c2c2a2e9bf9ca5e96f9e15e72f4211e6992cd1e5d701bbe5577e01e415909ee2ad81f8e1d7edc9e15508f5de2deb8ddcbeda5cdb22c55fd92c4335d7f19c04d7eeb8b8d6ba86dbd4268c8ad398826ad396e601d32203add3150e8dd1635ecfd027e4f2cfa6f918cdf71ee9ccded240cc912221cc25d5bbcc231324cbc6b609cb866976caef5cd6c952aa70c9496eafc831c481c770dc6ac5316579c43b8777c42dbd66c3efb6a9c36bcc95c1e36d3bc05b89a0bf55ea1abe76846bbe1f2973bcc62435ba618120ba427b5db9f904c4b9d004d4b9cddc46b9bafe07
  | 5, 4 => 0xff2d688cfc719bf6fa92a44af966b97bf8b3c781f6f65b19f6b4061ff489cb05
  | 6, 0 => 0x34b0cb8f34868e87346fb8d33414ebf132d3405c3216e1eb315e8b56303a1b042fea22ca2fe39c9c2d87391b2cde55712ca7a2c42c56ab272c3561912b00d0ed2a6b98592a2db61c29bbdef9298cf01627bebc30258c480e24daf21d22f1cff82200a8ef21c99be521a8620b20f514d6202fbf561f16380d1e50a10f1e3bac671e2ba0b81e29e5df1ceeb5ef1b578f6c1826968b1806b9a716dcec8a162a946a151f252714e17f6b1495c97613f25c94116b7904105d54730e4e5b030d59fc0a0ca0bf240a03e2b509e2bbbd0974d4bb0963a5f50953e59e090d6eb4083a5e550728aace055409fa042f0bce03732ac503254368019d2ee6004cc024001d64ce
  | 6, 1 => 0x6e312aad6d5a53076bf2120f6be43cfb6b17bd386add4a646ad94e756972d9fb67a584b96782717165d90366656abff2648bc13a6432baff63f4caac62f7203662446dd55f84236f5eb225885dc57e915d70ffef5c34cd135c2e13b05b4f406c5ab570fb58b3bd535809953c579c512c56c7e66c569c8b90564c935655e50f0853e6ec1b53d5a2c952e40069522a38b651bb5c445193853b5171b7b9516b5db450ce08e55051d66b4f6aa5084d92769f4c6898454c67d2ee4bb75dea4975830c492843f747e1d63d47bdfd5c46261df4461d1dc94523fb8544686d6243e31893431deb01428d03544188c1e53f4a3df73e959a683e92dad43a490d1239f726de
  | 6, 2 => 0xaa9dcc29aa4f73efa99b710ca8c42078a88cb28aa84eabcda7b2679fa70fd270a365da49a2ce3168a23928b7a0d53b08a096d74e9f9ebb499f4e83cf9ee863539eb86ca49dcd98c69d7eda3a9d4bf3ff9acea37697d8addb95f1bcf59546424993cd9f949398e02492a2669991a0241691657f4891223d359100802390b3b74b8fd54a878f9570a78c461a4b8bf7695e8b2aac9d8acd77968a836d5f894af97987cc21bc86981ddb863508a88508766b84245e1383db8ebf839f2b3c82dce69480abcf997f482aa17f2d989a7f162ddf7dae4e127d809bfb7d2e058d7b72526d7861a749776eabe0776b283a770f4e3f764585d575ff193a6f89a1c16f367d34
  | 6, 3 => 0xe89e8f0de67ee6c5e5c07ab4e4063d6fe3804b31e269044ae20eb7c4e0c3f1ace05b7550dffac4cfde666465de17f42adc6c9a6ddc072e4ed8f0e129d8d3f1efd8534a6bd850eaa1d5d7a2ced4876499d4201d1ed33acc35cf07b5a9ceef2316cedefa1cce52c4facba2ea2ccaea9644ca6672bfca5afc2cca3a6bcec9b67325c7366336c68dcd26c5375be9c522e6d0c4ba6a74c42de69ac3f01dcec3e14ac6c110e8e5bfe4b3a3bce62531bc0693bebc00cda0bb6d5d4fba882aebb98e8086b96ea3a2b8a18bcab799c159b762f0afb6ae09a1b53566ecb534a195b331484eb32f8d75b2b1ba1eaf753242af59c7e4af58523baf39eb00aee9ec70aacb8ff0
  | 6, 4 => 0xfed8b612fe66fc6bfc65aecbfc4bc64afb45f17ff9cd4ecaf9818a2df7af5776f7190802f6aed2c2f62828bdf609668af5955851f414f67ff2c3a399f1e8a254f1063df3ef4bcd50ef362d54ee9983a6ee22fab7ed2257f0ec4ddb83eba9b53beba23326eaca1ee4ea902df2
  | 7, 0 => 0xd5d7a2ceceef2316b762f0af9dcd98c68fd54a87569c8b9034b0cb8f21a8620b202fbf5609e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84080020081000811020000c2040032440800428800000a1000001c2040030440800000008000a102000000040000000c00030800000210000000000001004000020080c1081202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1906210420
  | 5, 0 => 0x68d2220c4c6944c184e942d49220e61908619443
  | 5, 1 => 0x4a463395e94b58e0318612183691a44b4e52a0c2
  | 5, 2 => 0x49d251958242c444c0e931d8c2bd2621c6e10d83
  | 5, 3 => 0x394ec62c2d6b563188217b0a44b5a82108f1a4ae
  | 5, 4 => 0x211c319487435a4798e5115232897048ce323529
  | 5, 5 => 0x71ca760c4b411ec619c262c674a4cd2306138c65
  | 5, 6 => 0x208e9124a9199e268ce4739e918929791a4684a4
  | 5, 7 => 0x4386d235cf38ca51b04b31da66158751d2360de9
  | 5, 8 => 0x185a34ac4b
  | 6, 0 => 0x3192318ce338ce77a1c318ce818ce331c6419c66
  | 6, 1 => 0x39e2358cee48e265186470d2749d9118c6719d8f
  | 6, 2 => 0x18c6718d2339d296486f1a48919ca74bc6618ce7
  | 6, 3 => 0x30c6832ced18d2390d6649ce319ca32b46939d23
  | 6, 4 => 0x18c6938d2319c63198c348ce3190e3399c738ce8
  | 6, 5 => 0x38d6673c6738ce919e0c29d2939864248633a1a3
  | 6, 6 => 0x18cc791ce919ce918c6339ce36322631dc318c67
  | 6, 7 => 0x1a4636a4c719d2719c63408e719c6739e49395eb
  | 6, 8 => 0xd31335a719ce931c6729c69318691ac67
  | 7, 0 => 0xe719c6738c63
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 253 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 240 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 253 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240))))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 212 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 212 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(32, 0), (3, 1), (33, 1), (3, 2), (6, 2), (34, 2), (3, 11), (3, 35), (6, 4), (7, 5), (6, 38), (7, 15), (7, 39), (40, 8), (41, 9), (14, 10), (42, 10), (14, 12), (14, 15), (14, 46), (32, 36), (33, 35), (33, 37), (34, 35), (34, 38), (40, 44), (41, 43), (41, 45), (42, 43), (42, 46)]
def r1sG : List Nat := [32, 3, 33, 3, 6, 34, 3, 3, 6, 7, 6, 7, 7, 40, 41, 14, 42, 14, 14, 14, 32, 33, 33, 34, 34, 40, 41, 41, 42, 42]
def r2sG : List Nat := [0, 1, 1, 2, 2, 2, 11, 35, 4, 5, 38, 15, 39, 8, 9, 10, 10, 12, 15, 46, 36, 35, 37, 35, 38, 44, 43, 45, 43, 46]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 3
  | 5 => 111
  | 6 => 105
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7e30ade20291ba352
  | 5, 0 => 0x7b25ac1a79afeae179aaad77791115b976397b386e532d296da2dcea6b7e21406b51bfe169c1544067a8c2a566bfe6f86676a01d64c1e31e6437be47638b56365d367e675cf4f6f65983f2985958a1c158727b21568395d8562cb367510f251d4efd6d1948dd25c247b6044a4602d13f45722de144ec9f153e46d3fc3a9251ee371896cc35b20ca435a2d5933504006b3434fc1e2d1badb12aca90a82a4617db2a1e13e329ad6990284267f72744aa93256d5c0e23b08f0e230353b71f15fa291d8e9c481ab9905f1a53dce41a1af20118fcc35f16232d3f141a840e1261b5ef0a11b2d30850adef07adea40073ca6ea06f6f792058bd1e9056b85070215b14e
  | 5, 1 => 0xfed4d303fe35fddbfe2be0fafb2a73b2f9be67b3f378154bf076a803f027e6d0ef0a9c04ee438d4ceabb4136e6bd7b5ae43552a9e1be5abcd98186fad7d00ed4ce09bedccbea3cfbcae039dfc6197f3cc4d157c7c44398a1c1ec0d1dc136714cbf183f5cbaa34479b959e440b6efb193b4caa61dafef78caad675019ab52b9b8aa488379a78c522fa74716319c2757e1982961c0951cccf793c2f9868bb319d688d1a29c87dd27ad8592500382bcaec57fa6dc4d7d67b6d87d295bfe
  | 6, 0 => 0x98fa57c1958f6af2915af28d8d7de1dc8cca83998a2428ec897d8e16874f1d03859250037ffebd7f7df175d97cf4cfdc7c65767e777a736e744376e47436c2fc6ce020e06b6a5fa76b4aab856acb8a7f6975341166e558d16580f8fb600da1ef5d0c34a75cb65ad2532edde450d3c3544ff9332d4d8837c64ab32bdd4970cc8e4617139e45e89c5636b08dcd3654b14c33ec86d52feb7fd12ece6e812dcbfdf02d532f8b25ef70e423941d5b2371b0c9209ca4e0207043811f7033c91c85056e19fcdcbd19e066be14bc681a140214ae13a6f85712a2c9fe125502070f49110e0bde243f09e86dfb097b22780909185606a6168f0628cfec0514ee4f0352024a
  | 6, 1 => 0xff34a24cfd67bf67fb2154dff7c23afbf365579cf34f8eabeb07a135e9bee8a2e990715ae7bb38bee1ccd6d3e1c070afdd60eb97dd076d0fdcbcbfbbdb4c0b13da8bdfaed99c8040d8bda17ad3df60b8d2ad1fe8cfd813ffcf99e309c98a839ac90d9a38c6197f3cc1d923f7bfbf85dbbda4b1c1b7e37ecfb656a56fb4931f91b2f0e612af85f943ac515e29a8d0f915a3ae2370a37fac28a145a79a9db90ea69db35b61
  | 7, 0 => 0xd975ad84d37ae575cec1e1d5cb56f506983672418151f4be7f3856a27bde9db26bca2ef0499cf9b33f42ac8c3c6da0a31f8672b6058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc00003333aaaa0000aaaaff000000ff0000000000ffffffff0000ff00ffff00000000f0f00000c0c0888800008888
  | 0, 1 => 0xffff0000cccccccc0000cc00ff050000ff05fafa0000fa00f0f00000f3f3ff110000ff11cccc0000ccccf0f00000f0f0
  | 0, 2 => 0xaaaa000088880000000000ccbbbb0000bbbb3333000033ffc8c80000c8c83333000033334444000044440f0f00000f0f
  | 0, 3 => 0xffffff0000ff33cccc00000000bbbb0000aaaaff330000ff33555500005555cccc0000c8c8373700003737
  | 0, 4 => 0xff000000ff33ff440000ff44000000003333ff000000ff55ff330000ff00ffff00003333eeee0000ee00ffcc0000ff00
  | 0, 5 => 0xfcfc0000fcfc0f0f00000c0c545400005454333300000000aaaa0000bbbbff030000ff0300000000cccca8a80000a8a8
  | 0, 6 => 0x33000000ff555500004444cccc0000c0c0323200003232ffff0000ffcccdcd0000cdcdffff0000aaaafcfc0000fc00
  | 0, 7 => 0xffff0000fcfc000000005555eeee0000eeeeffff0000f0f0cccc00008888ffff0000eeeefefe0000fefeabab0000abab
  | 0, 8 => 0xfcfc0000f0f0050500000505f3f30000f3f3ffff0000ffaa000000000f0f111100001111eeee0000aaaafafa0000fafa
  | 0, 9 => 0xffff0000fafaffff0000fff0030300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa2038640a04004406080804
  | 5, 0, 0 => 0x41401220a3c105004141050224ba8210243165041449520a084090c514182104c328510248845042070624a08281120141051244828f0420706504344090ca08608121941051624328214204865
  | 5, 0, 1 => 0xa24d1008a08421121947851074d282402049a504204803ea781081219411b102402830420d1251e1409d0ca0828838494288004822823620d1251e1440008a144092a114105106432820a203185
  | 5, 0, 2 => 0xa2000452a0848e0c4141052a4882820a214125060840922a3c10510a141271024328312188045049840922a1441d0c9541241024328f04140805048c40624a00105020111020a2002820a043125
  | 5, 0, 3 => 0xa2401008a3c2883a0151051019628240204805041440956a0c10800494f02101892831e084005046c40024a0c108125544091c1822823620495504203123ea08288009542882a48228254204865
  | 5, 0, 4 => 0x48040624a0c1082a49410510c832823620a925041441724a140890c1158820a209a82102471a51e1441d2ea0980812194188126822820a20495504157930ca082890cb9410510256a830424d105
  | 5, 0, 5 => 0x42048e00a144130c114188120022820a21a805041441524a082880cd141050224d2b304207065060848020a0828800a54d8812182282121881f50a204a808a082882249411b121882850c488045
  | 5, 0, 6 => 0x3c29d0c4141201218828310189045362031208a144092e1141820c48828236189105042049a3ea082892e4141051025c28210243375046c40934a1441a241141051025b2820a689105
  | 6, 0, 0 => 0x1440624114105102432560415e890c41810510743126780828812018105121880460a2048608a580020a18910504157880c499885102430460414409344987820abc40661e08288126981051025d86674082881219810572204866
  | 6, 0, 1 => 0x828834495e020a2031260414441121982c01024304644082880c4980020a2098651e144093a198003042048057e0828812198002102431f504144090cf9818210243126063c1081219811b102431260a21e890c11800236204865
  | 6, 0, 2 => 0x144862011400f0a20e865041440624b18002402048650abc4090c11810512743106060843d12198003042031250008d880c4947820a20497604144090d0981051024a86606c410812198105102401261e08288120181051024d046
  | 6, 0, 3 => 0x8289344141055e2049a604144150c498105102400460416008261980020a20012504144092a49800f041440050008288125541051025a86604144090d0d87820a203126060a008121981821024706600082881245410510243296
  | 6, 0, 4 => 0x82882a49410510f431260414406241180031024304504144090d2181058e20486604144090d198003042431050609788121998820a203126041578812a180051024d04578144090c1181058a204866880c108121981051024e9a6
  | 6, 0, 5 => 0x14409001141058a20312604144093a018288121890460008289004165020a204866660c10812198785102430460415788120181058020312606084090c7d8105121891061e082890c419e020a2049a600084091c19648304204866
  | 6, 0, 6 => 0x18820a24310662082c0102587820a04486678144093a1991020a2048660414409261981055f004866000c108126941bc04204866
  | 7, 0, 0 => 0x51024304504144093a1980020a24310504157881219810580204866041443d121981051024304600082880c4958820a204866000828812014105102431261e082881219800304204865000828812695e020a204866
  | 8, 0, 0 => 0x20a204865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6040080c605acef83f800000e9fdaffff8097ff16025003a7c400001aca
  | 0, 1 => 0xffffffff18f8020fe7f8084c6ec004003a7c43e1fe001c63e7fe800e9f10
  | 0, 2 => 0x31816b380001fda39c1eb3ce707fdf003a7f68e706005c63e14c3ff160ef
  | 0, 3 => 0x7f6bfffe025c6040080e707acff9ff801739fa531c63e7febff16025
  | 0, 4 => 0xf83f8003f8fe53000000003e0fe510f9ff8017ff16025f7bf0093f8fe020
  | 0, 5 => 0xc63e7febff160efc63e14c0e70600531816b3be7fe005003a7f680001aca
  | 0, 6 => 0x1c07f7f39fa531c63e7cc0c604004ffffffff39fbffbffc5ebbf18f8020
  | 0, 7 => 0xfffffffc00e8510f7bf7ffbfffff35c6046babffffffff7bf7ff8e707acf
  | 0, 8 => 0xc63e7cc3391202139fbfc57ffffaef000003282102001f7856bb8c6edfde
  | 0, 9 => 0x3ffffffffffffcd4e706005
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6a9de1dce45ac6f83fa100007eb7ffffff303ff81480ad7070014a418c0
  | 0, 1 => 0xfff673e35ad9cc0f83fa1e7ffe5cc0ad79fc1fe1fe941d6b673e2b5e1f00
  | 0, 2 => 0x7390630000000387bd9ef1ca52633fd6b07300a526307842610e14a1e0ff
  | 0, 3 => 0xcfffffffc7d6a05201ef45ac6f97fad1e31ba539d6b07300a53e33f
  | 0, 4 => 0xf83fad1ff0fec7800098c1fe0fe979f97fa103ffa7787f7b77303faffcc0
  | 0, 5 => 0xfffe7fe14a180f88c6e14e0a5000007399ef1fe0fe847001621e1ce41ac0
  | 0, 6 => 0x1400cfe3198438d6b07200a524306fffff3e35adbcf9fff17b1bfff9cc0
  | 0, 7 => 0xfffe7fe0003a139f7b77bfbffe1f80d6b07303ffddefeffff7ff9ce47ac7
  | 0, 8 => 0xfff87e00001a039ad79fc1fffffec6000781fc2122101f7b17b1bffe5fc6
  | 0, 9 => 0x3ffe5fc6ffffff000006007
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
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
  | 4 => 15
  | 5 => 209
  | 6 => 242
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe792937bdfe53c8cb829e63db0f84c02ad12c2cf975f2f2a94982c756f8f55f24dbda9aa44ec9f1530f177d92d098c8e2bf6922f1516108b142117ea
  | 5, 0 => 0x48302efc465417d645bf42a245bb828f450e92ac42aa1bc241c6fd8140ad272b4050c54d3fcf2ce53e8f28b53e310b0b3c16750c3ba04c273b576e793a2dc8d338821eb736dcd79e36b14d6734024d1d33df003831b9e72c314e8a3730a6eccd30a1b3ac2f79fd242cca1d522cbd14d929f51169283844692632d0dd243386d521de63d321c567681f8672b61c85056e1b7e4da71b2a2d3919a50bc118a941be188c0f51176e2bb3172a982416e96b4a165fe77315e8eb69155db53f14ef6d5d13ce79ba1379de900f8615460e10540d0d0870d20b87e91808e9c98a08dedcba08552a7f079693cd0633712f058fe4650576dc4805345356052b0c5b0482daa6
  | 5, 1 => 0x94649014941b522a911479378dc9fe8e8db253fc8cac1af08c322c8f8c0fe4ea8a612d248a2428ec89cc57f089b5896d874f1d0386c3e72485850d46825e0fe6821af6ae7fad61757fac8a517ce331f27bde9db2793b6f4379155d79755b9f857554724074bf80bf744376e472a8b113724116657128e2e57026a4b66f6c0a7c6f435b016e59101d6c6f6cd26c6afc2e6a51b02968bf73a26813567f67d2b18063ca8101630dec1a62e890cc62af410461bba1235fb5d0f35f9de47a5d0c34a75b3710ea5af87fe65900d0c5585a206b5507063354070b67527452c15044b4374ff66aaf4f9963e44e8931f14bfc22cd49fd11e149b63bc4499cf9b3488750a8
  | 5, 2 => 0xe8f171eee8bd0804e45af6f6e3cc9800e2b9b57be11515cfde3a26f2ddb8521adc96b901d9c1ad18d9a72b47d975ad84d804e018d7da4862d6e6fc7ad5196807d2917437cfd82637cf6cc942cec1e1d5ce512dc7cdbdb488cd334a29ccb19334c98a839ac6b606f9c6a69a68c66e9d41c5245a88c4475401c444ff07c40dafefc355f32dc145a48cc07fa09ebf52b0f5bf2622abbddcefbcbcefc264bca2d123ba40534eb9c29e7cb8974261b76d086db6089c1ab5cbd4efb1ef0574b115164fb078117cb062755bac2041c3aa3fc014a79d4384a6fd1bc5a336703da16c76149ea601499e105a449c8067df9bb53fb49ade7bad989ec6b29889a3b39561d875
  | 5, 3 => 0xffbce903fd617014fd0076c5fce31ee5fa8c642bfa8087a7fa23f5bdfa0f9f45f7aee06bf7221c5bf719cdbef620b385f5d062b4ec99d77fec66020feb6ce7d6ea991f2a
  | 6, 0 => 0x3eeadb903d6e2c573b576e793b28c1d23adc66a73aad94143aac697b3752c90a37397a4e36fb28fc3645a9003602a4dc35ad773a348c76163321440532320ccf31b9e72c31b0149c30d6ffe22f9f757d2ca0dbd52be83d992ba0e59d2ac37c4c29ce8d8626e19bf926cd203e25ed758a23f7e924237793bd22bc7a4a228b45be2261619321de4b0821c36011213471ea1facb8561e8492181dc9851b1c5f9d8d1bd883b61bb76bd81a35c4a8198a91a418d172881825760713cdd306137fdc2e117b9b0a115886ef112d08c51095e27e0ffda3820e7023560e0202b80bf0396e0b40e5b70aea335409bd60210641460f05427a1e053fdb7b0534535602ef017b
  | 6, 1 => 0x7fa40e6c7f3856a27df55b907cb1d1a97c8fff5c7c1ba1ea7b86ccb67b34c34d7a2ae7427a0fba2a794e7baa76af78627620d9db759fbe6d7553634273d2db88735d5bff71f6c462719924807167d63b6eef96c16e5434c46dfce96c6d13ab906cee0d7a6ccdcd166bf371d96a6fe81767cd6ed1676f700467243b136716144b65d0755f643bcb12641f6b8163675adf626ee82d6199633c60e5074d5ec168625e850c2e5e6ee5bf5c5547a35ba028a85ac8c95f5929e4ca58fb8eb35802747a57d3fd325580c95555659c3d5290905450ae33c74c7768a74c178a704b8a6aaa4a4e5b5d48e71ff1463cb7eb460f770545dc8d8143aa6ef040f974af3f42ac8c
  | 6, 2 => 0xc6174aa0c5ac41f6c4efad0fc066cd23bfeb6912bf5f40dcbe3cbf05bdcaf761bcda40dbb98a0a69b942854cb8b5244fb83c4765b7a9e9b2b7640795b6929e85b6522288b603d9b0b5005bf3b37fd439b317d927b2fcac0fb120c0deb0b497b9b097d676abded2d6aaf6fc74aa11eff1aa0e7879a892be35a873e607a8640d78a848e060a835d8cba8076183a7a8cba9a67bfd7ba58c2fe5a426fadaa3a686d7a23286429fa9b1759c0f89c89bc5e50598cbe07998c5d9dc9812195e9774e46f91b53ca18f977ff88f6d2d8d8ee030b88eb098a68db76d598d9cd6c78bf6bb2a8a37eba789bd03a787659d5886e30040869b2c72855cdd6b83c024c880538a1c
  | 6, 3 => 0xfd811e5cfd31b98dfb1f86a4fae0e8cefaa79ad1fa8c0fccfa5f37d6fa0b22b5f9289e59f90d7141f78ce987f71d06d6f69f542df5a92930f3adac55f01f3dabec8120f5ec42ee19ec224d2aeaf55d81eaa90256e9dd8801e8457dafe645f105e4de95fbe412e5d9e36264dde35cd0e7e27e5e1ee1e8a0f2df139509db51547ddaf71e6eda270f2ed7c2ee4fd628af5ad4683e24d3c484d3d1aae6b7d0d157b6d08351f3d048b0d9cfc0bdb8cf73437fcef53eedce512dc7cc33711ecaf0158eca851d4cc8a5e75a
  | 7, 0 => 0xec19ac9ce9475e4de2354b11ddfd62dfdb303c9fd0d157b6bcaa8a54a7be4e76a2db35a48dc9fe8e67219c70578aea253c08d0233b576e792c66de4118745f7a14f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20080000000184040064880400000000e100000004088100011018804000000c2040014002201000000108100000324400002001c402000280e2010018a621008000000000c00000000020000000002001020310080002038804002080c402000000e101002084090080000010402884081c6020031440200000002008121504204c05828210260200304042000b20840980d20c5100c04006210240400100c5200
  | 1 => 0x21062900800c10288040060902402001000e200000006208080012204804006281c402003140a2010010a2010080050038804000100c4020030406201002004290080085008804002081c40200314062010000c0510080041028804004081c40200000021000000c0710080000000010008018a40200000061000010a07100800020288040000000000001000a2010008003100800c5100804002000c400000000a102
  | 2 => 0xc9101000004088080000214404000018a2020000040101000006088080000028404000008220200000021010010a40900800c5008804006081c4020021406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8482101c1060a100830208080
  | 5, 0 => 0x407c89e2e74e1b3468c9822408172c54a13162c911204078e1a3058a
  | 5, 1 => 0x5a3962b54a45a84e40f8a2498895204882522407222291196446908a
  | 5, 2 => 0x22895b240694195ac581a5e58c9e3e54fae4aa09a43648bac2844a93
  | 5, 3 => 0x4a30591224501c2a5cf9036d088b109199156410153c408112e7941b
  | 5, 4 => 0x141dc94204c92b165c8104ae17916e4101156d8d19165c8972451a91
  | 5, 5 => 0x20d608a80fd52c4689f1434f4d3c16807143c70d1076612ba325cb8c
  | 5, 6 => 0x1246421a2281c81620ac71084bd30f
  | 6, 0 => 0x2232246247a51e50a0fc92042425185c916231c84621148442430612
  | 6, 1 => 0x4a408c69644fa54a7e31094ed2ca20408a550312923c40f3b8b24f4b
  | 6, 2 => 0x9064f92209482525146101840f44985cb9b4aa1290911c89e188061e
  | 6, 3 => 0x2030bc63c3129e2040e47771a5cb1910946405a54450948c62440911
  | 6, 4 => 0x331261e204090c22424114a70f103c408c922952a5392c644904480c
  | 6, 5 => 0x4a44892205a392911d2a5204880c59208444082412771864b3912519
  | 6, 6 => 0x231a5c83c7a6103c9661e929480c88b08451912296891861e2120e2c
  | 6, 7 => 0x91e20952c63e94810912560c4a5a348
  | 7, 0 => 0x4a448914a40891224489122452912041291
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 111 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 111 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 105 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 105 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (3, 1), (17, 1), (33, 1), (3, 2), (6, 2), (18, 2), (34, 2), (3, 35), (6, 4), (7, 5), (6, 38), (7, 39), (16, 20), (17, 21), (19, 51), (22, 20), (23, 21), (22, 54), (23, 55), (32, 36), (33, 35), (33, 37), (34, 35), (34, 38), (48, 52), (49, 51), (49, 53), (50, 51), (50, 54)]
def r1sG : List Nat := [16, 32, 3, 17, 33, 3, 6, 18, 34, 3, 6, 7, 6, 7, 16, 17, 19, 22, 23, 22, 23, 32, 33, 33, 34, 34, 48, 49, 49, 50, 50]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 2, 2, 35, 4, 5, 38, 39, 20, 21, 51, 20, 21, 54, 55, 36, 35, 37, 35, 38, 52, 51, 53, 51, 54]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 1
  | 4 => 15
  | 5 => 65
  | 6 => 52
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7e908c07
  | 4, 0 => 0xf8b5ec16ce47cd4fbdbf771baa13baee9ee3e0b185d2e9fe8449fd9e64ca66df58ca02c33ec876ac3327ffdc2fd65dc11e1674b407a80501045662e6
  | 5, 0 => 0xf2cc687eee40dfb9eb86d295e8cf4a6be857c023e2f4d572dd132fd9db14363ed8cadc67d6f49951d689ed13d398f17bd2ade889cd928a98cb5470f0c9dd57eac920c52dc8f3495bc4d5eebabd7f879dbc8860fcbba7ead6b807c83ab152e4d9a963a8e3a90b248ca74597dfa1aa6abca1a65ebf9f0ade1f9d734e809d61b84391d2d7b08e8135958b84e32f85f2566585d2e9fe8567ef517bad50237a32732e76e0d113762663e471639c6370a2e0f26c4f74826a85ed1467344af96213d7b65d455fc8564cb0843b51b80434d058a3308582302b7463a9242293fe23cfe64b211915ab1a42c2ef16c940691666b9c015133c5912f52b5510f1d9f404504f8c
  | 5, 1 => 0xfd8eb885
  | 6, 0 => 0xfc29f7a8f85d582bf6644440ed43ddede8b0d211e79dcaf9e4899326cfa2248ecafa4c56ca9ba222b2fb3da0ab525bfcab07f9e6a6bd2373a542467ea4c44fb69367956491900c658f1cbef18bf2a1508b0cbb4287ac8133856379f18544b8f7731eda286ed249926e01e2966b4505db6ada599d568436f953a251f4534ad11c5322413351cff42750d8cd86474baa2a44a985df3d7cca673baa6c9a2d32edb22ce1f3bf20430dda1fd54fb91b3338d019b85bdb1085cab81028c99f0ffdbcad0392d44e0311e4a202524f2000513693
  | 7, 0 => 0xd8f9f269d1cd36f1cffad92497e340d878d9ffb02932dee327b801ee236d2b7b11927a610322b61c
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000000000ff00ffff00c800ff00c8f000f000f000f037003700370037ff00ff00000000f000f000f000ffc800c800c800c8
  | 0, 1 => 0xff00003700000037fa00fa00c800c803000300030003ff00ff00ff0000fc00fc00fc00fcfa00fa00fa00facc00cc00cc00cc
  | 0, 2 => 0xbb00bb00bb00bbff00cc00ff00c0fb00fb00fb00fbff00ff00330033aa00aa00aa00aa330033003300330f000f000f000fff00ff00ff00c8
  | 0, 3 => 0x4000400040004ff00f000ff00f005000500050005ff00ff00c800c8ff00ff00ff00f0ff00ff00cc00ccaa00aa00bb00bbcd00cd00cd00cd
  | 0, 4 => 0xff00ff00fa00faff00ff00ff00cccc00cc00cc00000000000000000ffe00fe00fe00fecc00cc00c800c8ab00ab00ab00ab32003200320032
  | 0, 5 => 0xcc00cc00c000c000000000330033000000000f000fff00ff00f000f0f300f300f300f3ff00ff00fc00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x1440064402100408400f408400e408728d408710342c2280408700c42c2103408728341ca0064085280408904841c40c640851034
  | 5, 0, 0 => 0x891083d5c08710056c2113494711748650875d2455a0871005087108654b08a2485087244614b08421750961084d421491085087544494b5044d251d349119421c920c5
  | 5, 0, 1 => 0x1c420019421442005087112754b0845d250021c40d07244486508710049401c4006400214401021c9103509e1085d421c401d56821ca25472440065085244014b0934915
  | 5, 0, 2 => 0x1c421719421ca2005087217455e1134865087289494b08910050872448140087280408754421421c461d52d41084d471087465087289014204421350871080d421c421f5
  | 5, 0, 3 => 0x2c210875421c400359c21c4014221344f59821254d4b084200509e11749421084e45087288754211348f52c224449421e310051ca24819421c9122500b08401021c42215
  | 5, 0, 4 => 0x21cd1085
  | 6, 0, 0 => 0x6821c44d260872844d260027844d252c21084cf66ea0842136087a4421360021c421d508724421260072442065a021c4213608724421d60021c420050021c9112568278421365021c421360872442006
  | 6, 0, 1 => 0x9c21c910860871084ec60871084eb60871084cc60878c91086a821c44d265021c44d260021084cf500b08910856821c84d161ca1084c6609e1084d262c2108953601e1084c650021ca24850021c42175
  | 6, 0, 2 => 0x21c9100598b084213600b0844d2501b08421356821c910860871085d260021c45d25087108b5361c42134866087213491600721344652c2284213600711348656cb08421360021d34915087a444d26
  | 6, 0, 3 => 0x2c21084d26000087100400b0884d156821ca1136
  | 7, 0, 0 => 0x6821c42136087284213600278421350021c9108500b08421350871084d260071084c650021c84d150021c44d25a821c42136
  | 8, 0, 0 => 0x21c42135
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf83f8112007ffbb7e0fff76801e3c40ffc18337ff80044800f1f32001f3e64
  | 0, 1 => 0x7cc80f800448c6f9f3a1ce0c01bffff83378c7cff90c6fdf3e631f3fe4
  | 0, 2 => 0x39ebd47ffc7ff724e7fff3fffe0c11b31ab54787383006fff0e1dfffffffff
  | 0, 3 => 0xc6000301f07ff32739020c1ffff3f76fffffbb7fffcffd8c6af51ee73f7fe7
  | 0, 4 => 0xffff7efdffffffff18f80c000000224f7bf7ff98c7cfd90e7af51f98c08018
  | 0, 5 => 0x318f1ea00000c0090003855bfff8f548e7f7e2dffff3ff6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83f8000001b37fffaff90056befc00294d9bffffe4c802b5f7effeb593200
  | 0, 1 => 0x1bfe028037ffffc99000000001fffffe401ffffff83fffff0e6b5933e0
  | 0, 2 => 0x7befdc3ffd7fc803fffff0ffffffe1f73ab5438529b307d4a081fffffff200
  | 0, 3 => 0x3c1fafff00000000f1fff93200fffffc01ffe4cf81cebf70feb5933e3
  | 0, 4 => 0xfffffc39ffffcf835ac9900000001fffffffff9ad64c801cead50f94a6cc1c
  | 0, 5 => 0x35ac99000006cc1f000003fffffff802b5f7e0fffffffe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 36
  | 5 => 156
  | 6 => 206
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb888a25f85d582bf7bcb7bef7a28419f46b15a3e0fc5959c25cd7d1be550635b5ca9b51b308fbeeb2b48f65afeadc37af62ed4aabbd44b7a44a65678932fade7c1ea4f876e0d11374201b936e71eb2c61e6fe2c5e955c115990aeee4d298bf34bc1769f48deb5803bce49e130df74622ec2f5c42660d700221c95ce0a1e2d93099436cb03d68d27035d2e8e0342fae9
  | 5, 0 => 0x5d5310f55beb59115b0e51c45a8a3fc759083a82559d275c559487f5555083fe55036c17549a3c4c5306a68151773f914ff1b3794d2c691e4ce2e40a4b41b53a49ed41f249841e57487fd8e4474baa2a4464b83a43d04e1443cae66e4384ebff401bfd7f3e74b4bf3b0832f03ab129753a15aee639f798423530816c31e2a7e730df7462306b4e8b2daac6872a6e6b3527b801ee2620c458259238132447a83123d3c0c5236d2b7b22b2576922754a642132ee481e5e82d01bbb6fb8190dbd61156d984513a60440138c478712c8c44a1213228711927a61116c197610d7a64f0f6cb0860ca875940c8ccfdc0bfc332f08cf4e0805f74db20595e82b0246cc45
  | 5, 1 => 0xce48de71cb5e9d1ec6aa8b6fc4bbbb15c1c3a5a5c1a27e7bc0912a16c04fbfd1ba4b4002b9d67dadb934b12ab55cfbb1b49d662fb2fb3da0af5dab68ae750eb7abac3d89a9fff9b7a84e93f1a8364334a644f84ba5e2e6eba3d437baa3b0f6209f75db9c9d5f94499d4560a49bb1d3f89aa61c19998da01f97e340d89742a06b97286cc696db0122966c73ef92290c648d88013d8d6dcd98884c4fe3811d18de8102e539808242067fa22fb67de0bd8c7b26855a7a62361e78d9ffb078d44c6878395f4376b435d575e79cbb75cd69166fce627c6f2dc20f6c060c72680fa3e466de1d31665eae29663b16a16620e2fc65d7a02564c4382861e2c07e5d9d730b
  | 5, 2 => 0xfbc0e648f7e9e132f42bcbc0f3fbe359f141aa86ed1a20deecaf74a0ec31d57ce9e6352ee953d8a1e8dc6013e8649e2de59b5ebbe43fb21fe39ccd60e22454abe0da6ea1e085f5a2e011e329dbbedeccdb7df5f2db54328ed4839baed0655d0fcffad924cf5a38b7cf2cd2d4ceffbd87
  | 6, 0 => 0x5071cd614f577b814f3d47dc4f2bed7f4d851db449a9e3904973cb5a47bc2be1479e5ac5459eca2342c57b41416dcc4a41189b3a40c6c3393e5066413d22f5d73aa3c6ac39f23b44380162aa37b848e436a95e293660e9cf336d847a331fa08631d366d82f7892332d3aa8552b4844bd2aa13bac2932dee328b2eab9284bd6bb27c6ef9a26f831bc267978ee25dd97ca25cd91e924cc98e722df363321ce839f2182bb76216efda01bda94ab1b3fc826185a3515183709d6180b7bd417fe875e1757a8a7156d8568155351c3153da8bc14a6b23411cc40550ff292320fa80a5c09fa3b3c0728131f049f74ca044a20d50211824901e5f4470176ab71005678fc
  | 6, 1 => 0x8fd40b788f79c49e8f028b4c8dfb50e08cef5f288c5f2bff8b4509788a68fb8789982971886248c087e8588e84f7d11f84d010b88322b60d82112b26811e803b80acfaac8092c7077fd3c42d7fb17ead7e36a1b87df95a5e7dc654b37c89c1b17a847ae579ebcb45783eeb3e76ef8fab75a9ceb274e14ff7744373fa7409845b73c1d5c9739c8f0d7325903172c2b7ec704b57ba6fbbb0286edab9be6eb2bb816e78821b6d263ee76c5436476beba399695907986935e58e692d799668ed19c968111a2b66643a2463502a1163069edd60769a715fd736de5d0008a45acf0d6c59d128af59a155e65996289b566a035455bbd1f4551d18f7550043335246f923
  | 6, 2 => 0xebaf4939ebabc705eac79de7e96d8581e953d8a1e8b0e5d9e55b1352e350cf1be2d729e9df4f67d6de1e2226dbfaeb30db7df5f2d9d115ebd8b524c4d70844bdd619cee1d3806238d3461684d2c52149cf589f7ace10691fcdabbf73cd0e31adca4e242cc7af0354c5095a34c3cd90dec1fb3311c1ead472c16b656ac0ddadeac079e10cc04e530abe98f3a0bde63789bc5f6c20ba154586b437223bb1990b34b14e5d99b1452999b0f20223b0102358ac2e5e41ac211ca7abf10b2eaa84bb06a82ef62ba6a2efcea5e2e6eba52812d9a3bd1d10a2e56dfaa2103d09a0dd3c669bb8b28299e654b5990c6155983974ae9661eed3941ee1eb92096e9e90aa0272
  | 6, 3 => 0xfea998f5fbe5292afb295814faaf1ab3fa943a71fa5cabccf950f3edf5231009f31e5a74f1a37d7feff69d78edb8bde4ed58a70cebd3e294
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67f150752eede69525bf98b147bef1a836ba2e0454a5e2e6eba3f876e69661eed3963660d182092a6e6fce627c6e21827567d0cec255bbd1f444608fe23ed527902659db282352f7d61249c6e80ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2044080000000006000000410000004071008000603880c000100c40200410812030000c0510180000104404006080c402000000e1030010a0110080000000004006088040200010062000002420100d1081038c0c000201c400001000e2010012220100b44c9008c04002000440200410812020008220100a1504204c0c006888040200324042000012202100000c910080400090084001641081303
  | 1 => 0x24409018008101880c0060804402000000a102002006290080041038804004081c4060000006102000000508200000324408000019220000324062010000001080000000084040020804402000000e100000004688100000018410006480440200404c920100024609008001232480400000000040004406203000000308000085304804008498a402000180e201000140710180000100404000000c202002140e201
  | 2 => 0x19220600000c510100000428818000002840c0000182202000000e101000006288180000324404000010a20200000061030000040881800c11048040000188206000000e1020010242901800d100880400648824020000000004
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x64020f1c086011620688002c401182c50812104070c142030008080
  | 4, 1 => 0x223068e
  | 5, 0 => 0x44a13a6489521c3c9119c44850123e78e9c306cc1a3260b962a50992
  | 5, 1 => 0x36d8c3a3271ab970dc92f6cd5a1866c113262c0c1e5eb96ac38ad529
  | 5, 2 => 0x722091338609277c7ce954ea552278d0e182491eb578e0e183061abb
  | 5, 3 => 0x8661aa854d5834308d3a684c9e2d829d00870491178085f9f6a94930
  | 5, 4 => 0x48ca3324e50f273714e353220c1d46e09446478e1240c041a
  | 6, 0 => 0x953a4c899264cd4324ea93ec2649527e392972a4b29074b474ec8f92
  | 6, 1 => 0x3e7e7963f3d49e3eca5149450fce3e7e74e607a6ca5334fc890c9496
  | 6, 2 => 0x80a4a293b3271e6c9cfb26ada54964c8a323ea64298f4194b98c9a94
  | 6, 3 => 0x9ca641f52866949a7d0a9531e6163f45b3299210cc64850ca908641f
  | 6, 4 => 0x3f268944276647647e3b88e7d4b2612091443350ce2d2684942513cc
  | 6, 5 => 0x808639253027476a7e64864c89125321e409526550947e71f3ef1c4a
  | 6, 6 => 0x91f70a639f6a7d94c989d0c0
  | 7, 0 => 0x122448e923a74e92247c91f2448ea95248f9d3a48e92
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 65 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 65 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f00, 3, 11)] (by decide +kernel) (by decide +kernel) low_51

namespace S_63
def pairsG : List (Nat × Nat) := [(16, 0), (32, 0), (3, 1), (17, 1), (33, 1), (3, 2), (6, 2), (18, 2), (34, 2), (3, 11), (3, 35), (6, 4), (7, 5), (6, 38), (7, 15), (7, 39), (24, 8), (40, 8), (25, 9), (41, 9), (14, 10), (26, 10), (42, 10), (14, 12), (14, 15), (14, 46), (16, 20), (17, 21), (19, 27), (19, 51), (22, 20), (23, 21), (22, 54), (23, 31), (23, 55), (24, 28), (25, 27), (25, 29), (26, 27), (30, 28), (30, 31), (30, 62), (32, 36), (33, 35), (33, 37), (34, 35), (34, 38), (40, 44), (41, 43), (41, 45), (42, 43), (42, 46), (48, 52), (49, 51), (49, 53), (50, 51), (50, 54), (56, 60), (57, 59), (57, 61), (58, 59), (58, 62)]
def r1sG : List Nat := [16, 32, 3, 17, 33, 3, 6, 18, 34, 3, 3, 6, 7, 6, 7, 7, 24, 40, 25, 41, 14, 26, 42, 14, 14, 14, 16, 17, 19, 19, 22, 23, 22, 23, 23, 24, 25, 25, 26, 30, 30, 30, 32, 33, 33, 34, 34, 40, 41, 41, 42, 42, 48, 49, 49, 50, 50, 56, 57, 57, 58, 58]
def r2sG : List Nat := [0, 0, 1, 1, 1, 2, 2, 2, 2, 11, 35, 4, 5, 38, 15, 39, 8, 8, 9, 9, 10, 10, 10, 12, 15, 46, 20, 21, 27, 51, 20, 21, 54, 31, 55, 28, 27, 29, 27, 28, 31, 62, 36, 35, 37, 35, 38, 44, 43, 45, 43, 46, 52, 51, 53, 51, 54, 60, 59, 61, 59, 62]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 11
  | 6 => 199
  | 7 => 273
  | 8 => 81
  | 9 => 11
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeebabbeaedaca4a6e1656550e1262e87adf57aeea920a69596d12ce6616d090a356ec7f40c8796d301c6ff47
  | 6, 0 => 0x4b2d809f4a993d914a7d1e8649ab395848f01d7143c7044142acfeb842062ded401fce323ee408dc3e12c7723da1f8eb3d6dd10c3af777873aedc0e83986481f38864a1434ed004433d88edc3399581332e3492232e0bdbc32882cea325ab1442f9aacba2ea3382d2e674ac92b6a58a12ad8b17929a44e1d288818a22611ef1a25da6b1525bce27b255c6f8e23e67dec21a069d02182e1361f5aed031f1bb63a1efdae2c1a852e2a1995b4d717cf673617907293166672711238090c122c712c118df1770e79a70c0de5f08a0d0357fc0ce7f3020cca6a680ca3b5de0a1cfaae09abef45094b076b05e2f96904421e1303e8417902fcfba80161aaee0068a47a
  | 6, 1 => 0xa3fa029ca25516cea1698f59a067b18c9dce171b9c4138ae9852c3d29582e94f94e3193a92ada37d91f0b0b991808a8291547fea8ed17bd68d5a5e888d0741a58d0267688bcc4db38b273341891e1227865858bb84818da082a6868581b37dd2809a43fd7f3db57c7bb75f6d7b5900357ad10991789237ba7757ce8f77040a9973cb755b7393f156737668bc73691e8a7234bb2e71ae9d756d1cef6e6b38251d678b71fa67377d8e641ff8b2600f31c75efac05f5ef6df825ec6add85e5fa9785d84cd0e5ba9e2845b9f76cb5abcde3d5aa179435a92aa805a83f0a9589b9a1a57d680ef57048dac567aed4f56638f4451fba45450bf5ea0501490da4b8932ec
  | 6, 2 => 0xf94590f9f67e384df6768589f660afb3f4f37877f44ca7acf43cc4d0f2e7ec39f23f1a07f12a829bf0ffaaaef068408fed3e1ad9ec2977daebeb02a1e7ef2c23e772a3ede70a3fa9e4a12b03e1e12679e1542e05e094a564e06729bedfaa36fade89bdc2dac0c7e6d8be031fd88b5f8fd3ecaa9fd3e6e38fd3316081d259b566ce9fd492cd8f28a8c6d218f2c345d1f0c122a4cbc0c020cbbf34b63cbf167978be916559b972fd60b8297328b80280cbb57273e1b544f83bb5437567b4e3ed27b202b94db114a422aeb3c580ae3c488dadc8b808acb065c3abbc3a9baa6f4995a8c4b20ca8bcff48a74ebae7a6423e29a52e65f8a4d95959a48593c6a41d1585
  | 6, 3 => 0xffbc3f8efe73667efdcfacabfd73fa5efd453b76fc6d4bc1f975c0dc
  | 7, 0 => 0x373bdb3134dd734d33f9f791339c7f5032681bf43212c2012f1c546a2ad8b17929e3585e27bed2c02611ef1a2525c6f924cb8b55249ccc6f21d7edd521bc88db219f00411ff874121f2a40481d2e7c551d1d56711ba9074c1aba234519c8956c19b08887194a9f681929eff617ec8ed516fac1931696f00a1629dc5715e38e4f15e3898f15465c65124890371227f09d1117f300110d27970e04134f0dfc2c400d8247cf0d1f77070d11308e0cc5da7e0c511b8e0c1f09b30a75aa570a0eeb5709c80e500964659509213d8509109c050741a7a40637c83505ff18740529ce7f047413340414a87703fa650703e84179039a82b7028e48480129179e009978f5
  | 7, 1 => 0x704f3fd16f7dddb36e69ca7f6ca5bfe46c66891b6bbc1cf26ba34c736b58ac7e6b38251d6aefe1a567fcab5667821bad6772bf21676ae4a9670425a966759eef64a6aa8e63bbea6461d9161e61b265a15f83829a5f4ae1ab5f16df6a5db1d1185b791fcb5b3bce105b1a6abd5ad8fd485a0aa1cf59d88ff45943a200589b9a1a57430edf5511610f52e1044352c9a4df505da39b5047ce894ee29ddf4b9779ef4b1aa5954b053a144a993d9147ef23c546e757da46cb38cf464f4da14514e1d54488eff6447f2343446cd0eb42062ded40e617e140811af0406b9d3a3f8bd5363e12c7723dbce0d53c5fea2a394fcac63935d5823899b8e13861526238019ffe
  | 7, 2 => 0xa8a72972a7823956a6afa58da52e65f8a4d48bc9a2abd7d4a27497a3a2592026a214873fa0b68990a0832b20a02b74939f143c8f9c5e759b9b7171549a5fb27f9950b96898f04ae198bec05597e4107297d23c1e97c7f16796c71771967c8c2e9660587195225003950c3c80942d0a4993b6579692c9c288928d162c924276379226572c90d037818f98755c8edfb5628c0f8f5c8be213b68b047cde8ad41a008aa5b41d8aa2abe8883db463883893c986d3631f83ace7fd836650848296f98e7fcc48427ec9c7b37dd49f5e7d6de05e7cc86c177c6007d378ecff3a779b25227736eea375ed3d4f758c4baf73cb755b72df4d3a72ab5f4f7206812870a7275b
  | 7, 3 => 0xee700fd1ed64f8dae96635e5e8822df7e8391ceae7eb30e7e59d96b3e4ae95b3e4809db2e419deb2e16fddd7e162ce29e0b0c46fe08348c9dc993ba3da36c061d9c9159dd8078597d670e276d48ce960d3c95af5d3208338d2a6e32ccf63d030cdb04a42cd996f46cd7fbe86cd36b8c2cd1b53c8ccfdcb2ecb8e259fcb27669fca21b0f2c8705616c4f074e4c472eaebc41f12c6c3a6c390c101672ec0c020cbc0448186c02e6e03be440462bda75b24bbf26904bbaadf54bb67b744bab5d615ba28212eb978f1bfb975a333b91232bfb5c4dd6bb52c4562b526d93db4800872b1918fb0b15de361b14516fdb0ff93c3af470c66af3327ccade4d713abbc3a9b
  | 7, 4 => 0xfe029c7cfcfad091fcecae0dfb369730f975c0dcf9552142f855aad0f75b5b94f6b5bc52f44ca7acf3b571a2f32c91a0f0ffaaaef012a667efe872aaeeb4623aeea663e9
  | 8, 0 => 0xb72db5ffb65b2236b5e0fc76b4800872b35ff266aa9c248fa8fc3611a79e5861a77db8c7a57263d1a3bd12ada2753f319b8d905f9a7f96a99a31aaa69974c4fe97e41072967edfc895a70165935864a692a93537924276378f9730f68dbf9f568c0b847c8ac1d32888a3b6dc7fdfe9056d5d4dc16bbf6b7e679e3ab864d6e24c63d8096f628c80ec59c8b31552fd234e4b36c4a049e5240846e757da44d38feb4488eff63eb72f933e0800243da141243cec2ddc3ce83b323a842e223a1aa6c2376a4f6936209e152ea681922781934224f1d90e21f40ce01f28e87e19b15e6818bc18ae16ed244d141f8fdd12fd05a511c9fc590d60e47c09213d8508012779
  | 8, 1 => 0xfa359d84f911b28ef8350b36f24622c7f02ec572e98254f0e4386609dd44ebefd41e6794d3e57a00cdef810bcd52d7cdc48f09f6c060a091c04a8d0ebc0e880fbb67b744
  | 9, 0 => 0xf92dd199d43a869fba47a138b749d50a8f8b65ae69742fbe62a89ff759e4d22044efaef63e51fe3b3d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcfcfcfcfc3c3c3c3c3c3c3c38888888888888888ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00c8c8c8c8c8c8c8c8b0b0b0b0b0b0b0b0
  | 0, 1 => 0x5555555555555555ababababababababa8a8a8a8a8a8a8a8ffffffffff30ff30b8b8b8b8b8b8b8b8ffffffff30303030ff33ff33ff33ff33f0f0f0f0f0f0f0f0
  | 0, 2 => 0xff44ff44ff44ff44cccccccccccccccc4444444444444444c0c0c0c0c0c0c0c00303030303030303ffffffffffff3030ff03ff03ff03ff03aaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffc0c0ffffc0c0ffff3030ffff3030fff3fff3fff3fff3f030f030f030f030cdcdcdcdcdcdcdcd33333333333333330f0f0f0f0f0f0f0ffffff0f0fffff0f0
  | 0, 4 => 0xf3f3f3f3f3f3f3f330303030303030303737373737373737fcfcfcfcfcfcfcfcfffff8f8fffff8f8545454545454545400000f0f00000f0fbbbbbbbbbbbbbbbb
  | 0, 5 => 0xffffe0e0ffffe0e0ff00ff05ff00ff05ff30ff30ff30ff30fffff030fffff0303232323232323232ff05ff05ff05ff0500bb00bb00bb00bbffffc8c8ffffc8c8
  | 0, 6 => 0x4545454545454545f0f0f3f3f0f0f3f33333373733333737babababababababacc04cc04cc04cc04fbfbfbfbfbfbfbfbff32ff32ff32ff32ff00ff03ff00ff03
  | 0, 7 => 0xff04ff04ff04ff04ff01ff01ff01ff018b8b8b8b8b8b8b8baaaaa8a8aaaaa8a8aaaaababaaaaababff37ff37ff37ff37fafafafafafafafaff11ff11ff11ff11
  | 0, 8 => 0xff54ff54ff54ff54ff15ff15ff15ff155555545455555454ff40ff40ff40ff403333323233333232fa32fa32fa32fa320000373700003737ffffb0b0ffffb0b0
  | 0, 9 => 0xc0c0c0c0c0c0c0c0101010101010101cccccdcdcccccdcdf4f4f4f4f4f4f4f44040404040404040ffff4040ffff4040fffffcfcfffffcfcccccc8c8ccccc8c8
  | 0, 10 => 0xfffffefefffffefeaeaeaeaeaeaeaeaefffff3f3fffff3f3fffffafafffffafa1111111111111111eeeeeeeeeeeeeeee0505050505050505fefefefefefefefe
  | 0, 11 => 0x50500000505eaeaeaeaeaeaeaeaffbbffbbffbbffbbe0e0e0e0e0e0e0e015151515151515150e0e0e0e0e0e0e0ef1f1f1f1f1f1f1f10404040404040404
  | 0, 12 => 0x30300000303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x485021015420322188284060830f5080c1061ca101820c35460a06202a84062440b5140c4880aa0c1080a1d420304182a8406080805
  | 6, 0, 0 => 0x88c10802418203042111a6087c1082c81820312582996140c4882c4182091058821600101820c41421e0420b206087c1080a6982030420b0b608781080a6982033a70b106080c108364182032240d1960860b882c55820304506936
  | 6, 0, 1 => 0x140c1082c81820210590216080d50836418203129c4206140c1080a6982021014d216080c8882c3d82032220b0e6080c4162aa5822804900906080c4a72099820304908256080c1242889821804590196080c124288182180414d196
  | 6, 0, 2 => 0x80c1104a9982035a20b0f6080c1141e4d820304507136080c101204d822c1220b106080c12740998218122101a6080c48f346581821040d07608601082c3982030459119608601082c558218042082b600281821015420304590196
  | 6, 0, 3 => 0x860490346582032220b106080c8882c1582186020b10608601081a6982031220b0d6087c48820698203122101a6080c894204d821e122081a6080c1082c398228042081a608bc108206982030418813608608882c4182185c20b106
  | 6, 0, 4 => 0x8601362c41820304412996087c108406982031214d196140c4882069822804588196082441034858203042069a6087810840698203042059a6086010820d582031220b346080ce9c2069820310599906080c1322c018203622081a6
  | 6, 0, 5 => 0x80c12034658503042101a60808420348582031220b156080c48820ad820304e401a60861c082c4182030421a1a608604882c3d82030421b9a60860120346582035a20b056080c1140a4d820312590196080cb882a69822804048196
  | 6, 0, 6 => 0x87c1082c558203042071a6080c10840ad82037c20b106080c1082cf5821804900906080d6881e6982180421e1a608b0488206982180420b3b6080cb962a6582185420b106080dd08024182180420a9a608a0108209582037420b106
  | 6, 0, 7 => 0x80c1105665860a062081a6080c8a428418240042081a6080c1320069820304903106080c888206982180458a996080c124283982181220b056080cb882c818203122069a6080c1242855820354200906080df882c41821e0420b0f6
  | 6, 0, 8 => 0x80d6882c8182180420b226080e1082c41820210048416080d6880a6982031280d19608601082c81820210588416140c1082c3d820304587196080c4880a99820312200906080c1162a6582021058aa1609001082c8182031221a1a6
  | 6, 0, 9 => 0x80dc082c818203622082b6080e3082c4182030434d196080c4882a6982030420b226080c108028182180420b456080e2082c5582180420843608781082c15820304583106080c1271e998218122079a6080c8962065820304048266
  | 6, 0, 10 => 0x80dc1620658218043cd19608604882c81820312587996086010820958203049c2a6608604880a6982032e2101a6087c1081e69821e042079a6080d50820698203129042060924108904185030420b056080e3882c8982031220a056
  | 6, 0, 11 => 0x80c4a428418503042079a6080c10e34658202103cd216087c4882c4182031220b2060860108364182030454d19609001084069821e1220b106080c108209582030530b4b6080c10868ad824a0420b156080c8882c35890a042081a6
  | 6, 0, 12 => 0x2035a2101a6080dd08209582036220b10608604962065821804226906080e10820698218042101a6
  | 7, 0, 0 => 0x10f821040d30406099082069c004060842034c10c021058090708601082c428b840624b103465c0043c0841034c101824858699708601501058838406092392069c2030420b0d34e002030420d906080c11034667b840608b10324dc203045901032e10182105884e7
  | 7, 0, 1 => 0x8a013910588384300a9162065c004300881a32c101822c429997080c124a4508380080cb882c558249300841034e101821058a997080c13210590380080c496206582030490b141ae10f821148b107080ce891058838406084522c81c2030458a1026e101824e588137
  | 7, 0, 2 => 0x1010820690b0406084161f3dc203045901a32e124d40420b107080c4884040d38406092081e69c2030420090a2e1018210582a6708a01391004838406093882c3dc2030420b0e20e10182a0200907080c13910412b8406084166869c20312e441034e101821058a157
  | 7, 0, 3 => 0x8601241040d38430093882c41c004300841678c101821058a9a7080c10820695b8406252082c41c20304e442034e002180420b156080c139106c838430084161e69c0040608b2032c12a980420b107080c1392069338404229162085c004060829a32c00503042081a6
  | 7, 0, 4 => 0x80c12710588384ae601082c41c203049c4160ae00203122101a6080c488a440d3840609216283dc22f042291620e101824858090700101821058730406092162145c203042079a4ce00203042082b6080c1082c349b8406092161e65c2035420b10a2e10182105ab107
  | 7, 0, 5 => 0x80c1082c565b840609c96204dc2180420b0534e1018910588267080c12410591384060881a324dc203048081a32e1018210588587080c1082c167b8406092082c81c004064441620c101827240d197080c1241040d38406092080a69c2030421a1034e10189107081a7
  | 7, 0, 6 => 0x80c108206a8b8406092160a65c203054041034e002030490a0d6080c1081e68cb840609c8820adc0040608a1026c0021804200906080c1591058838406099084069c254300841034e002031240d196080ce891040d38406084524069c2035a20b1034e00203042069a6
  | 7, 0, 7 => 0x80c4882c3cd38430084169041c00406084054cc1018210587937080c1082c389b8406084164099c2030490b140ae10182489cb107001018210d0d304060a8242841c2030420b10b4e101821014d267080c1082c80ab8406084141e69c203049c40f34e10182100481a7
  | 7, 0, 8 => 0x80c4a41040d384060a8162065c2031220b1420e101894e20b10700101b81058830008601081e6982032220b1026e12a1804224107001018910587b0406244162065c0040608b0d32c002030480d1960954c021040d384060a9103465c2030490b109ee10182105885b7
  | 7, 0, 9 => 0x80c1271014d380087c1082c3d8203042001034e1018210590197080c1272c41338430244162069c00406a841620c10c024820b0d7080c1080a68cb840608b0f333dc004060841534c10c021058813708601082c8083843009c880241c203045809032e10c024e2081a7
  | 7, 0, 10 => 0x10c022c3ccb040608410353dc203049042034e101821058813708601082c429b8406084160a4dc2030420b1440e10182a170b107080c12710590380080c124283d824930084161ee0020304900906080c1082c80038008604882c4182030420a0534e101824e2081a7
  | 7, 0, 11 => 0x101082c3d0b0008601080a6982180491c9620e002030458a99608601082c80d3840608b562065c2030422e1034e002031220b056080c1161e68cb8407744882c41c203122081a4ce101821004825708a01082c04838406084162095c2031220b0534e124980420b3c7
  | 7, 0, 12 => 0x80c1247204838406092142069c203042101a4ce10182489c81a7080c1160a667b8406084202a69c21f0420b1034e10182105901a7080c1242068cb843c084162069c2030420d90a2e101aa7220b107080c1083658838406093962065c00406b441034c002180420b206
  | 7, 0, 13 => 0x80c1241058ab840625c882c41c004062440f34c00218045829960010c021120830406244103465c2030492f1620e002030420b226001018248502b0492601082c15c21804904161ee10c022c40d1970010f8210582b0406099082c41c004060841640c101b810588537
  | 7, 0, 14 => 0x80c12720693380080c101206582180420b10c0e10c02108081a700101082c150b043008416217dc2030458819b4e1018910590107080c124105873843009c882069c203702291620e101822c14d197140c1082c40d3840420b103485c2031220a1034e101894e2081a7
  | 7, 0, 15 => 0x80ee891040d38406244164069c21804904160ae101829820b157080c1241034d384060845e2069c203042081a26e10182105882b7080c1082880d38406093884069c203042100034e101827220b20700101824e413300086048820698203042101a32e101914820b107
  | 7, 1, 0 => 0x80c1241004838406093903465c00430084161ac00218042101a6080c1082c829b8430084522069c2031220e1620e00203043cd19600101891059030008a010802418203122291620e002030420825600101891014d30008a01082c4182030490a1026e1018210587a67
  | 7, 1, 1 => 0x1018272048197
  | 8, 0, 0 => 0x10182105879a7080c1082c40d19800002180420b0f6080c124105881380010182a458819700002030440d196080c1247220b10800101821058a0f70010182105809070010182105885170010182a020b107080c1082c40d2680010182105879970012a180420b1070000203042101a60010182114881a7
  | 8, 0, 1 => 0x10182485881970010182105829a700002180420b0560010c02105881a70010182105884f7080c1241148b1080010182482081a700101821058a05700101824e20b107080c13910580908080c1082c5081a8080c127105881a8001018210582997080c1391058851800002030420b156080c1507220b108
  | 8, 0, 2 => 0x1018210588137001018210590107080c108a458a1080010182722009070010182105081a700101824e2081a7080c1082c8081a8080c108a45881980000203042079a600101821040d197080c139105881a80010c027220b10700002030420090600101824858a10700101821040d267080c1501148b108
  | 8, 0, 3 => 0x203042029a6001018248e4b10700101822c40ccf70010182105901a7080c108a45881a80010c021148b1070000203045879960000218042081a6001018210588537080c108a570b108080c1504820b10800002031220b1060010189105881a700101824820b0d700101821178b10700002030420a056
  | 8, 0, 4 => 0x101824820b057080c108a4588538080c124105881a80000203122081a60010c024820b1070010182108081a70010182722081a700002030458299600002021058821600101824820b0f700101822c40d19700002180458819600002030490a10600124980420b107000021f0420b10600002030420b206
  | 8, 0, 5 => 0x1018272588197
  | 9, 0, 0 => 0x406092082c41c0040608b1032c101821148b10700101821040d3040609c882c41c00406084160ac10182105881a70010c021058830406084162841c00406084161ec1018210588197
  | 10, 0, 0 => 0x2030420b106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffed7fbb4e739fbfcf9ff85b0000001ac0035893ffffc00004a0112ffc00ffff0940227e0f83f803ff000000000e1fce43f99000000068000d000
  | 0, 1 => 0xce739f251fcca70ce739c3ebc0fd63f0000001ac0035893ffffff803ff01120000001ac0035893ffffc00004a0112f9fe7fe03ffc006c0000387c390f840
  | 0, 2 => 0xfe3f8fe50ffca70318c63c7f3f0ffe4c6318f050fc0a7000000387c390f84039ce70e0303c006fffffffffc6f019bf9fe7fe03ffc006cc631836b80cd63c
  | 0, 3 => 0xffc00ffffed7e327ff003fffc250089f9fe7fff3fffe16c000038003900000ce739f3fdfcfff9ce739c380c0f001bfffff1e0f1bc1effff003ffffb5f8c9
  | 0, 4 => 0x39ce7eff3e7fe16c000000000000000fffff1e031bc066f18c63c7f3f0ffe4ffc00ffffed7fbb718c63c143f029c0003ff00001281cd8e739c3ebc0fd63f
  | 0, 5 => 0xffc00ffffed7e327e0fe7f803ff0102f83e0fe00ffc0003ff003ffffb50089318c60c020300063f9fe7f807ff018301c0701af00358ffff003ffffb5feed
  | 0, 6 => 0xce739f251fcca70c0039f87c39af85239fff0e0313c046cc631836b80cd63cc6318f000fc00600e739fbfff9ffe7ff9be6fe02ffc0063e0f9ff803ff0012
  | 0, 7 => 0xfe3f8fe00ffc0603e1f87f807ff000339ce70faf03f58fcc600036b804d62c318e70dae03b58fbffffff80fff019b318c6edfee73f9f3e1f87f807ff0003
  | 0, 8 => 0xfe3f8fe50ffca703f9fe7f807ff0183ce718f251fc4a707e0f83f943ff284039cc60e030340064c631bb00b9c0018003ff0000128044bff003fffc25d089
  | 0, 9 => 0xc6318100c1801e90210840804030003c6339f1fcfcbff9b18c63c7c3f0f9c000000e050e40a103ff003ffffb528c9fff18fffffd7ffb718003c7f3b0fee4
  | 0, 10 => 0xfffdeffffff7fff7def7876b86cd7bcffce7ffffeffe36fff31bffffbdfefd08421020100c000fdef7bf7fbfcfffcce739120118c060fdef7bf7fbfcfffc
  | 0, 11 => 0x33900001080408c631bb7fb9cfe7cf9fe7ffaffff58fc0000387c390f840ce739120118c060fdef7870386c07bc08421e3f1e4fe10f18c604000600180
  | 0, 12 => 0x39c00000a0012
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x54845fd0ffe1084307030fe01f5294a558c4031803ffffe052200a400ffc00ffff0000003e0f83fa13ff4200d6b5ad5ccc039800a5295aecd80d800
  | 0, 1 => 0x8c631a251bcca78dce73976b90fd61f739ce5dae4035803ffffffffffffe007bdef7fbf6037803ffffeadee80bc00f97e5feb7ffd687eb5ad7afcf80f800
  | 0, 2 => 0xfc3f0fec4ffd8f835ad6b573370e7e08421080409c0878210843070300e00000000000003c007fffffffffe80bc00f83e0fe84ffd087dce73976b90cd61c
  | 0, 3 => 0xffe10ffffc038003ff297fffc801800fd7f5fff7fffe87ea5a97aacf805800d6b5ad5ccdcf9f8ca5294a8cc8f181f5294a140c1fc1fffffad7ffff80f800
  | 0, 4 => 0xad6b5ebf3e3fe07ca5294a8cc801800294a52a333fc67ffffffffffff0ffe0fffffffffe03f802318c68946f029e00014a00001fc1ffdef7bdfefd8fde1f
  | 0, 5 => 0xffe94ffffc03c003e0f83fa13ff43e3f97e5feb7ffd6803ffa97ffff805800294a52a332306073e0f83fa13ff43e303c0f013b002707fffd6bffff00e600
  | 0, 6 => 0x8421080409cc878eb5ad7afcf8ff81f294a52a333fc67fdef7bdfefd8cde1cd0340d484dc10f83fffffffff8ffe1ff97e5feb7ffd6873e0f83fa13ff421f
  | 0, 7 => 0xf83e0fe84ffd0f83e0f83fa13ff42035294a558c43f187dce73976b900d600739ce5dae43f587fe5f97fadfff5bfffffffffffe33f873e1f87fa57ff4a03
  | 0, 8 => 0xfc7f1fed5ffdaf83e1f87fa57ff4be38c631a251bc0a783f0fc3fb13ff6200294a52a332306073e5f97fadf8c5a1c000a500003fc67ffff297fffd80d800
  | 0, 9 => 0x5294a140c1c01f80000000000030003d6b5ad5ccdcf9f8eb5ad7afcff0f9e08421080408008003ff843fffe002000ffffffffffc3ff835ad6b573300e600
  | 0, 10 => 0xfffffffffff3fff1ce73976b97cd7fcffeb5ffffe3fe07ffffffffff8cfe1c08421221120c200fdef7b77bb7cf7fc0000000001cc078fffffffffffcfffc
  | 0, 11 => 0x1cc078fdef7b77bb0cf61cfbfefffbffff787e94a53278b00f0000842122113cc278d4a52850307c07fcad6b5ebf3e0fe00c0000000007001e0
  | 0, 12 => 0xf001f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 97 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 97 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 97 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 97 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 37
  | 6 => 877
  | 7 => 1749
  | 8 => 552
  | 9 => 38
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa70a7eaf8ecdb87f36b0a89f076271ce17882d3dec2bbdfda80c3cdd69b2cd9d07dd663c8373744c45ea81dc3710befbb9f236fb5fc227db50e13baa87a45599d9e07859d9c98779bd84cd59ae840919929b0f694a6cad29332507891262c6288a436b7741884096f32e6386ad3b7bd646d0760534e8374471368dc37fcc682315521e8288818a218dc9bf9148f6142079a66fb
  | 6, 0 => 0x1162db2a11391f0010a530650fdd60410fd7ae9a0fa204d60f86f3620f3aec1d0eccb7400eaf12d10e40a22c0e34b3fc0e21137e0e117a380df6d63f0ddf36750dc0f27f0dc001ce0d1f77070cc02ae70c8550860c5c407d0c1061490b9edd970b9b427a0b949eca0ae213d90a4059fa09ec3c7a09e9158509213d8508e602eb084fd76308283f31080a3e6d076aee61070eb49806ef4f1c06c5c158067f29df0566de4405656d51054abf3904c0e2a6047ba51d0404ce9f03fc59b503cc226e03c9f03503a255d4039cd8da0311b03c03000c5202753e3b021284da021246c7017bfb4c014ae29b00e27e5700ca9a31009075660072608e005170730029209b
  | 6, 1 => 0x269ca0da26715f6a25d6b4802598f06f2456e6fa241443de23f5173423e8e63823c2ecdc23c02a1023a8da94238cbb892361a14023444dee22f1165f22931115224f14a5222d15ea2204d48e21f40ce021d7edd521a84b1b219e23d220b3056120684e5220609f9b2039fdd72038a1262004ce781f774ef61f232a691eb2532d1e647ca01dd32fec1d7e9edc1d5632991c96b92b1c75252f1c5a60e21bdbc0901ad0f87719a4c68718af80cd188f0ee91836974e17c5b89817a26e6d17724b5a176d9ffb174c390c1745e3a416ea26571662c22015c8eab715867d361552ae0514c3af7b1451b76d138bb7531351614812c2bacc12a43f09125b14c312110c32
  | 6, 2 => 0x39705ffe3953d5c7394fcac6394cbc663933abbb38e745f7384235b337e262fd37dbc06937aa78443754c4bc3745d36236e2633a36d2090736bd73fd36b6d04d36378776357ecf59352d248a352748e33462fcef345df058345721a53408346e3387c5c43358aa1d32caf5f4327cfa3c3273808a326e875f32674d973210ae2b31d5cab831b461103181ce9331136cea3106e8d930f8df7e309887f3303eb11f30328faf300399c42fd2dc832f6607d92f5ae7372ec94a9c2ea681922e4f53962d299ff62ca6c6fc2c5e54df2c04afda2ba9dc9c2b372c702a5bed1b29c87ee829b0dc7c290e566528ce55602885505f27e213f727ce25d0275b920526db96aa
  | 6, 3 => 0x4cc055554c1e03564b8a7fd54b6882954b6005134b26fffb4b2378404a9c4e3b4a930f0f4a6861fb4a1412d24972eb6848f5616f48dddaca48a1894a4878641c47edb25c47b1a7a84792ca16472222f146505c04460cb9b245cffbb5459f299b4542974f452f1a0b44e4bfc344c6f80a447db8ed441a40894374e7dc4358c8d14348fccb43450ff142de6013420c57da41b05f6c4104f57340b6a224408f48fd408c557d4074df884013c3753fea2dc83fdfc8563f83c2aa3ee0c64e3ec3b8af3e83ea443e7392cb3e1fbaa63d8e42383d6089e83d58ffe73d40fa893ce6ebf93bf5e13b3af775423af0d1923a842e223a4c24373a151ed1398b2fce3970fbad
  | 6, 4 => 0x5fc62c505f77f5955f19c6fe5f16df6a5ebe4dd65e48076f5e2481445df00ec85d95b20d5d0d0fe25cd223d25c96b0465c89fc1b5c1b11015b8ca8745b5e59b55b205ef25ad8fd485ab2f0285a71131f5a629e235a22b35059c8b315584bd17957c8f87f57b7f52d57a5c2bb57814ac6573e46bf5627b54e5602fb7755ae2da6557b785e53ca449d53a781e25353a9bd53206485531ef3925304457a52ac88675206e8f851e57381518a1b89515bdc1550f8e60350e7558850e4481950b248a150af605e50a50dde502ec47c4ff4b7c24fcc0b1b4fc4811a4f79187d4f7123154f6b62c14f2fac8d4e99de3a4e1874894e1347e24dfb8b4a4d461be34cca7c9e
  | 6, 5 => 0x7211665271f08e5371a50fc47195cf5c7142538070a9504a70789216704b17057011161a6fe55b666f9fea706f8e38ce6f41c5f96e92794f6e69ca7f6e4c8daa6d5d4dc16d36bf876d2d168d6cbcbcb06c644f6d6bdd3c0f6b040a426a6ec0046a2eab706a206cae69cb726d69904ec969742fbe691191c068eeb9bb68c9f17768b2b93d6882bb6b687b316a6867567167f8102f676736d7673c1c8e66ad06a566142a8365e0cf06657f3ed965333af36527263c6505bf4d6504cc8864fcf27f64a3ac98648d80af642f1a536380144c630baf4e62fdf1ec623ef7ee6218435861d57158614af086605c41a0604f560d60497a66602b50d260149b045ff5a241
  | 6, 6 => 0x81252cfa811b75d780762ff2803b6cba8036807d803441a58013a9ec7ffa985c7fec8aba7fcf02207fb90db47fa511527f772b8d7f1d09a17eed42a27e520e347e05674d7df837607dece3f97d85a5c67d7c78527cac4d0c7ca423e57c8753ea7c6e6dc27b38b9047b3832d67b371d057b204eb07b0759da7a70c92d7a519b537a1fe50179c2d56779bf63cc7921e27778cf1e30784f0b4a7837e82677fb98d277fb332577534fb8774da2877736eea3770a4f9f76ce4afd7687dba175f1ffcc75ad987475946c027582213275373f107536445574951ceb7486da0c74724626746ae92e741884097402aff973e70d5b73de151272f3ad0c72b8371d72652b3d
  | 6, 7 => 0x906e3c918fc5de1b8f8c011d8f55dcd28ee13fe88ea245cf8e6068c68e4a84d48e1fb3d08dcd49b68da3b4098ced2ddb8cd63a298c7d3ef08c66c0b18c4938178c2975608c0b847c8bbf02258b7e73238b47c8798b27736d8b1286288b0fb8d28ae85dd38ab797c68a8f290e8a818ef88a6b2e278a5a80ff8a3bf8818919457188b0fb8388aa57d3886ab7fd883db46387bc9248872d81d2871c334f86d55aeb85fbbbf485ea5349857c0d9e8576d35a855f2e3f8515176b84bd9508848b8f488441f0f983e1f6b683d66254834f3457833bb76a82f9a4cb82ea089982d62f5382beccb2823a6e188210a7e681f40bea81b9e609816b75ac814eaac681414c05
  | 6, 8 => 0xa1d5a7efa183cadea17d272ea17c40dda0c713e9a006cf689fbed0f49f4667b09ece8b4f9eac4cdc9eaa979e9ea42f679ea165819e395a6a9e15de8f9dd2fca09d7e075b9cc961e29c42c9519c0d0da19b7907de9b0568309aafff8f9a95faa19a2dfcbc9a139aee9a05fda899bbdeed9974c4fe98fca54798fc62ea98e0c2389855d47c9823a0be9806ef0497c16bca977fcca5970d26ab96ce3abb96cb06bb96b0156196640523964e096895a7389d958f9e1b954c50579533af6b94f0b342949f1482942d0a49941873c79410eb3e93ffdf60938981f69358afdc931cd87093013bc392c9c288928c4bcd9285138c91a1ed8b91778ba191440b2790dde6d8
  | 6, 9 => 0xb75eac91b749d50ab72db5ffb650d6b6b642d374b634b7abb5468611b534afeab5149815b45b474db4309ee7b297ea32b1e2f2b3b19518b0b1399a8db11618d1b10c84ccb0d39738b09904ddb07a338baf5b27fdaf322e1daf12b78fae5de8edae4283f3ae24fb59ae1f1fb2adfa9f71ad8897e9ad416f67ad094674acfc31b9acdc178cacd2aebbacc93509ac8da72fac7144b9ac637b96ac4bca26ac2b7f37aa94659ea8fc3611a868bc09a85d3337a7f9b1a4a7e464b0a7b0dceda79e5861a79123cfa7823956a6f8a89ea65df9d9a65a6459a62176c5a5c1ad00a59e9dcba573ccd6a4f7cd00a39f69b3a334fe9fa2941cf5a2753f31a2592026a21f70b0
  | 6, 10 => 0xc95fb967c8ef92b9c88461bdc8772114c85c08eec7c050a8c6af40f4c688a471c5d5c5dec5d23112c5c15a20c52e0e2bc52c3d63c4fa9fa4c4f074e4c4aa221cc48f09f6c450ab40c402f3bbc3e7e4a0c3873d1dc37f98bfc37339adc32e8e88c30be9a1c2a4ae91c2953df6c25f196dc1e87e95c0d5ba30c07ff2a9c07924dec060a091c0448186c025b034bff8bd48bfd0a395bfcaec93bfbf6a52bde55756bde1bc39bdd2414abdca9c5bbdae7d50bd9eb14abd931856bd758fbcbd46e149bd1f0de9bc371945bc0e880fbc0613ebbbe1d2f7bb67b744ba7642f1ba6eb8f0ba0d4870b9d31f25b901aee2b8d99ec3b8926df8b87c6e15b863e7cdb8459233
  | 6, 11 => 0xe0b0c46fe095cd55e08348c9df5b73ccdd48d057dd1e109edc5bcc10dc19ef07dbcd1d99db587927dad7d7dfda383ba1da288db6d9e956edd954186fd9140255d8dc7e50d8c93f13d8a9f0ebd89dbbeed82a3a6ad7ef7eb9d7eb668cd7b278f8d74bc678d727d851d70b3e70d67c617ed5e25cf3d5bd946ad5265a41d5023c19d41e6794d403029ad3e57a00d318b480d2c650edd28846d2d1fb773ad1af4a74d10547c6d07852f3cfd0870ccf6ae6fbcf1bb415cef951f5cee881f9cee0f7f8ceb0534ace85e894ce5ac68dcdb019efcd475e69ccf9ea18cca6c8e3cbdc636ecbbeed8ecb07fd20ca98c28aca81f258c9f2b8f1c9ccc921c978f0fcc96826fc
  | 6, 12 => 0xf158eff4f0e6fc98f0e38ba3f0316722f02ec572f012a667efd8f6f1efcc539fefba9ba1efaec6f4ef35c71eee4b7661ee3c5afaee3860b9ee037fabece6680fecbadfbcec929df6ec575226ebf2fe44ebeb83dbebd9338eebb6d9bdeb9cda82eb9b5661eb03f5d0eb01a236ea6b85c1ea37cc30e9977a78e98e784ae92f85eae903edbce86985d0e8063251e803160be7e9436fe7d617f0e7d03111e7bf83e9e7a08949e75e9919e634dc25e5dd26ffe59f23dce5831d07e534a51ae5219532e4f550a8e49d7ec4e3bca898e39955eee37e4a54e2fee1fbe2a5d0a8e271cd96e263bb06e234479ce1f32a86e1e7b7d0e1b965a1e0fb6464e0deb926e0caaa73
  | 6, 13 => 0xfecf9f12feae66dcfe98112bfe647d15fdbc999afd9e6176fd88f51cfd564d40fcfd9b39fcebb45efcbcff01fcaedbbafca56196fc02cecffbb96527fb7a6f57faefc597faed6ee5facb1233fa8c34fcfa6cbc14fa0ec233f9886093f9689cb0f89df88df86a8a06f84debdff7be2035f7705324f74f5b45f677c30bf5bb619bf5aeb4b4f56a632ef5023cf3f48fa4a9f4722995f3f6d92bf3c7c120f3c000b6f3b571a2f3995297f3497222f2ec4103f25d0c28
  | 7, 0 => 0x9bdaa1609ba7b6609a425d00933dd3c08cc266e08b794fb086df8bb086ce47b084975360828fed707e5086e07d5316f07cf29f407cf1fc307c8d1c207a1618d0795faf907692435076287e4070b6e2706fad7ee0694c235068582340674bcee06233fb405fa841105f6b71805eac08505deb16905dba0bf05ce5a4005adbaa605a7c7630566de44055450540532d2370516df3e05053e5704dbe27c049fe5830498d968047d93b6046a52d904625f89044d2a610437d0d704214273041efcd403d6e65503a255d4039059ac0374ca33033649f60330158a032dcf4702f8c260026419aa021e7fb0021284da01a4b024018e690b0068b586001528ba0013291c
  | 7, 1 => 0x139aee79134ffb8f1332ca0113277ab812f81fb112ed65f812e220cf12ded9d712bac2b212b00a5112a6ab241288b0461280a9ed11ffda5911c9fc5911805889113c00b6113afeb710deced5108e812e108dfb00107616da103688870fe6a8890fb681d20f94167e0f4449ac0f189d910f147ffc0f1120150f06041b0ed4fd100eb15efb0e8ac5720e8944d30e499dbe0e46a8a80e3d32890e1717010df47cab0dc5d9140da4d3740d60e47c0d44c5710d2f75e70cca55010ca917e20c9e3f430c65e41d0c57683c0c3f915d0bf5a6cf0bef8a3a0bbc90370b6fa0600b64c0700b36b2cc0b03609e0ad79ab60a42e9830a3a77c00a3937ce0a175b5c0a05e1bf
  | 7, 2 => 0x1afdd39f1aed17821ad58c451ac9352a1a98b6691a939d131a4bbb151a3e89ee1a28899f19f66a1f19e4b47719b45c241997b92319870eec1982ea3019524f051946ccc4190e7d631909091618e03e2118bc18ae18a80085189ff9a3189eabce18917f941862384b17dc6b6817dadb2a17cd36ca1779933a1769b970175cc03e1749d4141747ce40172babbb16f1fadc16d5dbd116d1054216c4ecbb1697e19f16713e01161b6076161328e01601e6a615e9733415d7393d15c20c2115bf0bfb15bb5a91159b56a615653d68153affef14a63cdc149a4ea1148b2415146dd678142837061425a526141f8fdd1410fe55140370d213fda56313a7d65e139e8f96
  | 7, 3 => 0x2304dae022bf0bd52293a292228cfb9d22806fb62249b416223608c22223c7e6222383cc2217b21a220790d321ddcc2e218a645621770d2e2128826c2125b16721125065210fb62720dc7ec920d9601d20d1d0a420cb052e20810b41201006e31fde5fbe1f9a1a131f2f304f1f1e9cfe1f020d2d1ed7b3701ec8714f1eb4212a1e9561b91e90a2701e7a8eed1e5c74251df73b821dd9276e1daf8ff81d8fd6fd1d7f6e6c1d4a84011d3625b71d2407091d239c6a1d1ff9bc1c9476741c6ef0421c6686f61c3d17101c30cd2f1be6c5da1bd07d241bb8628c1bb678801bb5a1481badd8461ba7fc9f1ba028781b8c8acb1b7184981b401b731b0c122d1b01564c
  | 7, 4 => 0x2c7304992c4235d42c20cee52c05dd8b2c002f4b2b851b512b82d9ac2b58942a2b375a3d2b32a9b92afe6ca92af4c4e42ae3339f2ab68aa92a7d9d152a6bb0532a617e0a2a20277c2a14a16929b42da02984acd32966419d2939bda62935e74629355385291247ce28f3767c28f2496d28e13c0c28c3a7c328c249cc28a95bf5285294d22817f98f27f773d827e213f727c003a9277ffe3e2726dd472718a769270591c126f7b5b526d096f526cd53cb26c65b7f26b8bfe526b7a5be26ab2cfb269862a325fac01625b7586925b376bf2579079a255eaa5024d5ba0324aba4fc246a0b8a2400cca023efb98523dc491b23b3751223aabf7a23aa133923a8da94
  | 7, 5 => 0x359077123582312935747c40355ca943354b54793535fe6c3528134234ea9d8534d143a234aeaf243492eaa1346c0f7e343a85a9342453793403b3df34005fc833f8b6f933c8045833be834033ba9fed33b2c29e33902a3e336ba6b933307d83332b6cf032fc8d5532a42ec7327951d13260b7ac32556f43323a37d932157bdf3196ee713194ba8b315e00dd312ec516311cb5943118e89b311656bb30dffb0730dd2abe30dad88b30d2159f302f8f992f8a59b22f2ef4212f1e9b132ee6a1a12ed0ead62e7fc4b22e7b90e72e2cb24b2e1905b22e143c642df55eaa2de7e42e2dcf806a2d7eac952d6f72d32d5cd03e2d40b1332cd48a3e2cb153e82ca016f2
  | 7, 6 => 0x3d58ffe73d530b143d32797a3d084ce73cfa499c3cec2ddc3ce2044b3cd54ec73cc98e253ca5244a3c8ba8af3c83af333c46429c3bd23dc43bb02c833b8b47f73b74edce3b6671ed3b40c8133add98ba3aa0418d3a842e223a6372fa3a4b34ee3a1fbb533a12271c39f6081139d0bb863973fb91395c83673944bdf93929bb1a3914388f39027ef638f9f1d038f267cf38c12eb938a6e3763890da0d3870fc4e3851a76a3844dc303830cd0838168c59380acf4537f131a537ca2b8337aaf932377fea49377c0b1a376a4f6937221fa73711bbbd36d9930836d2ef5836d0471c36b24fbe36712dbf365626243651a62f364fca7b3628707536083a2135b6e279
  | 7, 7 => 0x4672b40a4663325246624cf64646e00c462698db45cffbb545b5ce9645b2fb61459a7aba458fb92d45361a9f4515936d450f94b944efaef644e3171544d2c58c44cd039244b0b53e448b584243b49f6943b434ec43b3b11743a70ae54374e7dc43544842433b59b64328f2a342fc4e1d42e11d4e42bfc82842bb8ad942b9b12c429bb670428beaf3426867e84266f78e422876e5421efd33421019e541deef1b41b8e990418491fc41814761412418294106038a40f8462740f40ffa40e13d7e40e06b1a40d54bdf4092948d4090fe9340727651403960b73fea2dc83fda13d13fbc80243f7152583f70f8fc3f5b35893e8fb1d63e51fe3b3e0301fa3d7ea329
  | 7, 8 => 0x50806d94506e832d505697ed5047ee3f504183095025993950212f184fe3087e4fcc0b1b4fc4320d4f9537884f7f24054f63ac854f47ef4c4ed5a6954eabf50f4ea46b0e4e93c98c4e2f66ed4e0c25b64d8562b44d39e39d4d297e064ce69ba94cdc74604cd088264cba213e4c9ad3b34c7666ea4c3481e84bf402274bac0adf4ba69ee04b6be3774b431f064b3f93de4b36c4a04b2cafec4ada370e4aa656694a9c4e3b4a3dc64c49da573b497e8ab7496af251495a2b5d493b7e464911807a48bfb0db48bcadee48b7e81148a08ee348948327485d290d4858573a47edb25c47b256cf4788fbd5477294e64747b81b46f3f1d646f2aea746d7d2cb46c6e887
  | 7, 9 => 0x592dd0a358f2dead58cb110658c2ef5958a0de185874c9ef5867f08458659f63585701845808912758039e4a57f2be0f57e5178a57ace74657773057573e46bf5717553757106ce856e6b9a656711b3c56590b95562c126855eaa36555825803557b785e554860d6554258ff5531653155096b6b55073dee54da96b454bb116254a19877548e179a542c8cc6542a9fec53e7606153c3a0ed539837aa53206485530dd6955304457a52fd234e5271f78f5270f6e4524e172752490eca523bf87952369e025231b1b15206b0a25200f47051fe031651db4f1a51d54e5151cea8ce51b78bf1515bdc15511553f85115050e50e99bcb50dee38250a374335080dbd3
  | 7, 10 => 0x631a10f76310a53b62a89ff7628c80ec61db876d61d739d561c7627361afa1a3616dfee3615474ba6145d39d610981d060ed4a4f60d24f0f60ce7e4960a462ac609ba71060771717606b751860659971605dc54a605c2bfe603a302e5fd482d15fd0e0a75fb9609a5f7401d15f66e6445f39deca5f22914b5f00cb7a5ee45f185e71f8f65e455ae35e393cc15e2767d55d9b83545d97f1e35d2a124c5d2418025d0f65485d09429c5ccfae535c876ec45c8704475c37300c5c335d235c211c895c13eed55bae02ec5b9966485b10def85aca5d735a757c235a43bca95a08d32459f9116059e4d22059d8d2e559a6736a59a03a3d5982dca9597460c8594545ac
  | 7, 11 => 0x6c42b8326c2f97ae6be760056b9ca6a46b90e65b6b408f3a6b2e708c6ae8dddb6ad97ffd6ac5e7666a2f57eb69cae70769c6108669c1909169bc6b2669904ec9697bee1b69742fbe69548d246929674869273a416925337d68ec45e968badc8d689eda7668975075687b316a68562498684bb6fd681a1418680435ce67e20fe067d19928679e3ab8677c5e466764fb6a67513f646722ad006700530566f46f4766c9cc5266a1c10c6699c462667cc29c6658320f66312958661bbe8c65f7ba5e657dcd856541ecd66527640a650c780064d9641d64770da46457b6e5643cf689641c23536414995263e3603c63ccaf216397fc726382fcd06354dce76352fe8b
  | 7, 12 => 0x7854aa2578372356780b1c5277d7b99877570b1b770af8d176ec1a8d76bdcda676abcfae76a6eed2766edfd8760850087601dd5b75ec322d75d3bace75526360752744cc751d262c7517258974f44fdf74b13bf6748985367480d2477467e1ec739d8e07736cfd0073033dad724f91bc71d566ee71853a977147cec770c7f62770be61217098f8c170397887702759d9700bae0e6ff4f70f6fbc097b6f81dd546f658ee36f43ea976ef35a186ef105fc6ed73f656ec93c686e74d7686e7474d76e42516e6e2632636e04cb746df384186d8dd8eb6d5d4dc16d4f0de56d412eb66d0d50876cecc31c6cdf4af96cd1684b6c9139b16c7da07b6c7982e66c6b0705
  | 7, 13 => 0x828ac9e3824c8c6882329e6b8210a7e6819c32b281975c23818013a781414c05812efbb8810cd4e8806c43f7806943d1805299318032d81280240ebf800ef584800156d07ff3be1a7fc3c9fa7fbe47d97fa18a4f7f7cb5047f6c93bd7f5dd4017ef25ae07eee8de77eb814087e8b9be07e5eb0787e3008187e151cff7d9429127d8d73d27d7048aa7d4e76df7d4a419d7d0f974d7cf9986b7cbd2ffa7ca027e27c9f7e7c7c3f68397bf497677b98d07a7b8acdea7b3759e07b16567f7afac6a87ac9b1e87ac3e1087a889f547a831aff7a1a3cad79f15f8f79b25cf87976ef1679227995791d7bb7791b7b6a790cff8978b6ebe7788c2ff57862d689785978f0
  | 7, 14 => 0x8b7e5d818b3ffa088b33bd8c8b1cd1a88b19b7c88ae435ad8ac1d3288a9882dd8a862dfd8a58178c8a452ef08a1656d289f3be1789c94855896e5210896a347b885bec3388464985880dbdb587d6b60887b698fb8766ecea87618c5c87377158872009808715f48686cfb2ce86c8bc5286bb989c867ad04f865fd91e86453eb985bf743b85bdeaa785a1f14d8597ada68583b1c4857c0d9e8558e46b855464768539c73b8535915b84fe937784fb284784e76109848eec4d846d0fdb845b963e844071c8843f1833842d361b84135e95840950bc83e520dc83be51f68396fb72836543f083324e8f8321daed82fdb88e82ef84ad82c8057182b6236a829961da
  | 7, 15 => 0x9527d4eb950ffc1c94e8420994e3c21494ad7817948722919476bea793d386a993c6de7093c669ee939c8143938b73e2935864a69353153f93492a3b933c459b9309e29792db058492a935379274a5289244de8391e35b0091e19236919d20cb91710276911c51379119ebe190ca31ab908e3f9c9061903f901bee028fe1fd268f8f1a678f8b65ae8f86862d8f6f46a38f533e868f2f8aec8ee289118ebe64da8eb6e2ca8e92675a8e228ca68dfeff248dd098838da3b4098d9225708d7bbbdb8d10f3898ce5f5868c9b55918c9030668c839dfd8c764e5c8c5fd6378c491a168c3f0db68c3afb688c1f086f8bd60d088bc2f73f8ba1dbf28ba102998b9a922e
  | 7, 16 => 0x9e56811f9e4ff7719e33d4ec9e31fd9a9e28096e9dfea99e9da9a9399d5e72479d3f16bb9d3e8f329d1d32c69d084bf19cf729b79cd5fbe69ca61f269c957b739c6d66999bfc17b69bd4f2099bc5abf79b8d905f9b7907de9b6f9ad19b5baa0a9b20b9ad9b0f88e99afd8f8d9abd02799abb357b9a7e25679a4707359a31aaa69a158b9b9a05fda899e6df9499c9a773995790b798e6362d98dd158298b0bfec98a206619855d47c9804149497fcb4ff97e6f806977eaf29977950e99773f442976de83c9751c9319735be709709918896b479c996a30e8d967edfc89662c0bd964c72dd960c2cff95e66fb995dce18f95c31af895a7389d9553881e95455bba
  | 7, 17 => 0xa7b047b7a76199bca75d781ea759c07ea7432f58a734afd7a7070867a6768364a6375980a6357fcda626c62fa621bb44a5f97e97a58febe1a54213c6a51759b9a50155e6a4f7cd00a4efae00a4b7b929a4ae868da43fad3aa42ac53aa3d7b6f4a39c9fa5a376dba8a3731f65a35426d4a334fe9fa3268cfaa317fe4ba2f38b05a2e072faa2ca453da2b8f1d5a2a447dfa2753f31a241c1d9a22a221fa1f2ad03a1db18b0a1d8129ea191115ba12496a4a0fe9350a0c92e1ba0af3d64a0a58af5a095373aa0731e1ea0230024a01eb416a0086c99a0079d689ff57eba9fe4afa69f8a136f9f5ea7a59f2debc79f1dec7a9f01597b9e6a3a109e5912e49e570234
  | 7, 18 => 0xb11cca9ab0e1a5beb0b523e8aff61f58aff602c5afe9653dafd780a7afca72fdaf90c016af8f0adaaf7fb897af7dc7c1af7c994caf6a54ceaf44da2daf2def3daf2022c0aee08379aed8e7ccae7a07f8ae619d0aae49084eae43e66cadd854edada685f3ada08bd4ad480b68acf83697acbf819aaca9c63aac203c81abfc5aaaabea6f0aabb88a4aab8b7554ab550995ab08f5d1aae33e87aac8eb89aaadf602aa9ee687aa82d705aa820f7faa800584aa6baa8ba980e1fba9744f92a966c67fa93773f7a9374e82a92fbf4ba8e5f55fa8d0e661a86c7320a84a90f6a84315e6a837e8f9a831c8d0a81bc9eea7f0afa5a7f04528a7cdcf4da7c25965a7b0dced
  | 7, 19 => 0xb99bfd76b95bf854b94ea2e4b8fa157bb8e7f6cdb8db78a7b8a2641cb8862f55b8003a7eb7fafb32b7d447e6b75d2cebb749d50ab74139f2b737b8cab735745cb72db5ffb6fad8c9b6e6a261b6c40d75b6c3341cb6b0cc98b6622b8bb657f013b6537e22b650d6b6b63f032bb60faad9b5e0fc76b5d9db1ab5bab460b5aa3aa8b58b1f69b587ede3b57154edb545ff79b525ac07b492a829b4267005b4081b57b3d48ae2b3d1d119b3842a74b379cbebb328f816b2e0ea4bb2d72346b2c3b3c8b292ea5eb274a0a9b26a3914b259a2dbb2069b61b200adb1b1ea3e9eb1caed59b1b90588b1820aa1b177d426b16ffa26b167703cb12e82a8b12d252db128a3d7
  | 7, 20 => 0xc3bb639cc3b29ae3c3ad4d7bc38bd864c35cbd48c3092989c2a89f01c2080b4ec1d008eec16ea460c11b76cfc110bd6ec0c86889c0bcc3eec0678d3dc04a8d0ec025b034c001148dbfea1328bfdde12bbfcca165bfc1787dbf899f73bf654938bf52f044bf2f738abf06a4a6bf06a14bbee4b902bebf8ebabeaad687be3da4c4be3b258ebe196fedbe14a030bddb1889bdca9c5bbda85cfcbd33801dbcecec10bcd904bbbc7ca571bc2dfb18bbefa84bbbecc5edbbe9f6dabbd4e1c7bbbca07bbba81f8dbba3605bbb49c479bb475f2cbb2c7caabb067030bac6d6c8bac6ac71ba47a138ba38a6b4ba2fc850ba15a3b3b9e80fc0b9c6ad7bb9af9df4b9a901a3
  | 7, 21 => 0xcc5b0663cc4f8ac5cc20c4d3cbd0e45ccbb87a08cb8d4fa0cb78ebb5cb69ce5ecb3ae2cbcb349801cb29ceebcad5d49ecac93eebca802be9ca7d110dca5b00bfca57cec8ca4a0ac8ca4926caca38bcfdca148944ca04774ec9f8ee7ac9ef6d5dc9e8e892c9e8e82cc9cde932c9b8c519c9a339fdc98e1198c97228f4c956066fc9184316c90b667ac8de5b5ec8833829c861da35c80f6476c808bf5dc7eb7b10c7e4a5b2c78f981cc756aa88c70a293ac6d9a3e1c69ee660c69e7be3c64be26fc6478a4cc61b1e54c5ee501dc5ce3c97c5c197f6c5ba5ee3c5a46b44c5913fd9c56938b8c53b428bc4cf2a05c476406ac406c3f6c3f570d6c3f4a475c3f04a81
  | 7, 22 => 0xd6ca8d5ed6951e9fd6827ea1d65abd9dd64dbfb4d62b2754d61beed1d580ed1cd520732bd4f0f799d4da1c51d4d98ad4d4cf7ac7d4b0fdb3d4902dd5d43a869fd40826e2d407bc65d3d3e2c2d3bd86edd36d52f2d36c2b26d340dee4d338bdb8d3231c0dd2b65212d2aec811d28c47b6d248728ed2451f34d210ee89d1cce4d6d1bac628d1b3a12fd16ca0bed1598b03d148f7b2d10eeb0ed0c5fdcad0818bb2d06fa9abd062548ed00843b7cfd9eaaccfb93b24cfb6afd6cf8afa0bcf6f8754cf6ae6fbcf65523ecf07a581cef74cf6cee27a34cedd32eacebed128ce4ad0efce2cf911cde9f7c0cd77ce1acd52d7cdcd4ae39fcd1c0604cce6e03eccbf29a0
  | 7, 23 => 0xe0c368d8e0aa1f66e05f7f71e04d6edde01f9294dff6760ddfee082adf831e66df1eac49deef912ddeb97e58dea4ce9ede9849e3de8ede08de83b7ecde4b2999de1706d8de0feae4de0db03bde016f03dde97157dd96d22cdd29ad5edd28cce4dcc2d6ebdc9c0f52dc910527dc8e32f7dc77eb1bdc3efc1ddbcb2692dbb0404fdb9b881cdb73afb5db35421cdb0b96c0daeca480dab1896fda6b5b97da425443da38631bda2fd49dda03323cd9d3059ed9c9b650d9c677fdd98f9349d95b6233d95402cdd8ed43cdd8c624d8d8c2bd57d88ce72fd81c5f2ed7f17e9ad7e1b31dd7bcbfb8d7ad4458d7aaa508d7a100c1d7859a9bd77f99d2d719f753d7120514
  | 7, 24 => 0xea4ae76aea2c176dea18ce6ce9d791d3e9c148f5e9bfc200e9840b59e9200cc7e9060583e8fd4a0ce8f1d507e8e13f4fe89864f9e874bbbce85a7ff3e7f13eace7e5d496e79ed6f4e7729b76e74840b9e70ef770e70d541be6d96460e6d3c175e6b54ee2e689e873e67ec32de66a462de65bb776e64eae2de60e7e17e5e8ddf4e55ad837e5276e7de518fb2ee5116fb3e4a7316be4386609e41f2a5be41c46fee41c4477e3ebbf23e39ff5fae38f2d78e3247725e2e802f5e2bde755e2b96760e2a3a791e291fc44e271cd96e259ea4de244b55ee2385df5e231ba45e22293eee220fcb9e20f9826e2099ef4e1d0d371e1560784e13d2344e12a643fe0dc783c
  | 7, 25 => 0xf4ee3618f4b65ebff4aee1a7f44a4d22f43a7499f42435d0f4081177f3b1fbf5f3733036f35fc0dbf30ca066f2d2cf3cf2b8f010f23c1858f2155286f1dfc445f1c117e3f1c0ad66f1a4b920f1886685f16ad3a3f101fc6ef0d93716f0c49457f08db7a7f083cb7ef076271cf0727816f05e0487f041e202f02ec572f0296f4df00ce813efc51ce8efa703a7ef66b6a7ef127c04eedc3326eed3b2c9eecf7efeeeb6c0aeeeae09e7ee813f2cee7eeecbee28865dedf34286edf00c4cedc1f2daed7dc820ed57df0dece0124eec6e369fec3c81d0ec20b13cec018a65ebf2fe44ebd032e7ebb7756cebaed3bfeb5ab24eeb1daaa6eb03f5d0eafe163cea8a20db
  | 7, 26 => 0xfdd88395fdd0f994fdaefc54fd536d0dfd48911bfd224669fd20b0cdfd05efccfcef1659fcc3aa8ffcbcff01fcbaa702fc926e0dfc91e4b8fc8bca0cfc02cecffbe042c2fb995e04fb91db2efb88fb78fb848611fb2ad608faf40275faf397f8fa9e9b60fa8783c1fa237a67fa197e79f9f779d9f9e348d9f9e090e5f9b5e0ebf9b38880f990e313f98e31daf9611aa0f92dd199f911b28ef90d6246f8677c43f861ac85f8456696f834d345f7b1d95df794c018f7568747f72ec109f713d73ff70569cdf6ed4bdbf6d2d1aff6a9cb55f66f4605f642186cf6141251f6076e1cf5faaeabf5f16f3af5ed84a4f59f4290f56a632ef5373f08f526a8d1f5020498
  | 7, 27 => 0xffcbdc73ffae98eaffaa18f5ff945926ff84739aff58e3f3ff57afedff3f4c87ff3d1588ff213a97ff083ac1fef61445feb74b0afe8c40d3fe7f2f72fe6d87d1fe631067fe236c5afe132202fdf36211fdf0164b
  | 8, 0 => 0x1c02e4e51b9b06e31ae554351a6beff41a52295d1a51558f1a4426601a28899f19e4b47719c2d805196926bf193ae9061877a3171867ad141803566017c02815178866951742223f172371541703b38d16629d121579d6e915571efa14f312d414c25be714755aa7144456111439cce4140ddc3213b478a212a43f0912a036a6128177ed126f593f126ac74e11f546a6116093e110eee49c10dfc44d10bcd6ce10af57190f970d4b0f1c517e0ecd7e060eccb7400e62c7b30de1f81f0d2c2e290cd4669f0bedd9ed0b8bbf6b0ae213d90a4a180909d69a7109bdaa160907828d07695452054abf3904be9b5d0499b2c1020fff7e01c0cf2f00f26ece002f4827
  | 8, 1 => 0x3860df7e382614fb380b1a5e37a8b67b372ddac836aa15773578c84e3544324d34dfdb9934bca48e345721a533c0c90033ac49493387c5c4326a887e31c32ec331b30d7c3138d49f313507a6307f0a6530797d6f307681d730452eee2fd3ed912ee5f83b2ea7d59d2d5cd03e2ccf19132c33b3742bf8d6b72b61f5292b5379482ad2a9b42aa950482a9b23e42a7d9d1529e93d172990644b29517290292e66d928f2496d276f815f26c74c0625e407c6249d63ef2492319723d4986c225227cd2238b79e220a9a9b21a9023c212bd5322039fdd71feab86f1f96edc61f505e561ec41a3a1ebffca51eb180c41eaec2be1d42c60e1d0c61251c75d1aa1c1160c6
  | 8, 2 => 0x567ab1f456713ef9562852a0561e30b35619d07f55bd5567557b785e555e780a54bb116253d94335533d435d532b31af5320648552652dd551646639509f8ca3509cfade5046c4424fc5f4ae4f85907a4f4e6d214f1c75a54ef1c5a04d5602a84c8d80f44c50a0f34c1021324bba97004b43cfa04a258bc54a0c99e0497c382f475675db4749554c4716cec6470ecdb246f3f1d646cd9c5046bd3866467e6c0145d1eda143cfd02243a4cbbe4307780a42a809fe417604ab4140373440fd5c8940f62fdf3ff1a89f3fd89f2f3f643da43f521ef63ed6aa253eca17bc3e8587753da3a9703d9f9c853d084ce73c79d3023c5cd0913bcc4b8e3b6b92a3386dc675
  | 8, 3 => 0x76abcfae764d3db575a337077596bf2d75910ad3759045d874e1c74f748bed82745985b3742c1b037357372d71e3fb217106087970f1504670e422b07011161a6f9675c96f1f7e7a6ee55b736cd46e566b58cb236aeac5db6a866f276a20792e6a0e5a8069904ec96941528868975075685bd80f682054d967af13ba67360e8c6722ad0067108e52655e0be164ede01564bb1a68644d15206438425e6430b85d63ff7f4763716914636f1d96630363cc62a89ff761b0ce8d619f6a4560c081b7608a602b5fecffb25f938c875f8e85275f3eb0565e6214035db7a25f5ce560465b8a9b545b1760205a910ab55a24f22f58bcfd23575dd37856cff38d56a65876
  | 8, 4 => 0x97b3be839790a9e0977c745d976de83c956af0e49542aab19504611494ffe11f94ea21509492ddb294213f9093a06ffc9244de8391360aec90dec3a28fdd4beb8faa1b9f8f95124e8f6f46a38f66a91b8f0950aa8ed4acb68e349d828d4f66ca8cb80d3c8cac4f718c5ba5cf8b9a7c8c895dd9a18911bc2488f2ca4188c8f8608862689087abe572877f470c8646d6de861a5c8185b3ccb1857f377784fccbd184d2c17584d0ab2d848b98f384135e9584013fe783b31a7d8397492683490ab082fc9636824ebd768128f3f381127705807372d07f82a65d7f2d59fd7e67abc27db0481d7c40e7c27c1b05047bd48b577a51c30478e4f5a277afb277779b444e
  | 8, 5 => 0xb5d6d36bb5bdd37bb535655eb3eb29e3b3c7f7b0b275c1e6b19e29acb1869559b1838f47b141b29ab13c8e04b0fdc4c9b01efd54aff87daeaf99e6ccaf359018af0a244eae9fb3e9adf473f8adb8d1c0ad1f9a1caba7945fab8e1314ab75d046ab7128a0aabb0592aa70fe3da99d0106a9536d8da906a98fa8fdcabba8f48ae1a888922ba84de7dba837e8f9a7de7870a7420870a70cc526a690c6e1a64e8b36a61c3eeda45bcc45a4072725a392fab3a31fb0d5a26835d3a1ea2ffda1ad3066a156df12a0c5688aa039bc459f9b20929ee8568d9dc6e8679d3b975e9c08a19f9bea8a5f9bca85189b87d20b9b4c7f429b384ec69a80d3c49a02cdee99f9d8c3
  | 8, 6 => 0xd175aa0ed16516bdd0bc3a17cff609b7cedaf033ce904c00ce16f6e3cde6a237cd869532cccd458fcca5cfb7cc3ce3decb41d630cad7f953ca1e5d15c9904dd3c98e47ffc972257ac8bac5fac88323f1c7b80108c7abb727c6ecb69bc6dc9e7ac66eb0c5c66c1ee5c613a061c58557c3c52d073fc5164b1ec3827a75c3254894c2d474bfc18ac36bc1645d2cc1522335c11b76cfc0d8a1d6c08d2267c083ac48c02126d4c00c52d3bfd6d0e9bfa320febf75efa6be2c3e52bd541193bc00f525bb32f41dbab4727aba322c81ba2b822db9c192a0b96ac126b940c30cb8db3bf4b814d3ffb7ba7b55b7794bf6b75d58fdb6e02c80b6df5327b67e4a96b5f481db
  | 8, 7 => 0xed03ec8bece124ddeccf062fec9f0221ec85e6b5ec663512ec58a0dbec3c81d0eb406b8feb1c83beea982129ea5d0618ea36d74ae9f6ba3be9e3dfc4e9196917e7baf5ffe7311744e72b167be6a45857e66acd38e62388c3e604fcffe5f93c5de5d6a3fde576f742e4ee680be3cc9162e2760958e2182b15e1f09bdde0c63e71e0b0bd65e042b81ddf1b03fddf0b1436de88af93de6748a4ddce86eeddb2f137dc5b1b28db7c6105db27b5cbdb08c38bda5e734eda288db6da067d68da025fd3d9f67adfd8dedc62d7fdd228d753c3f4d7000549d676da41d647465fd6363344d5053b33d4b4a79ed48d31c6d428db12d42445edd3ba0645d358ca24d20f18d0
  | 8, 8 => 0xff89d50dff123350fee14d72fe7f2f72fe7afba7fdf4a2a0fded189ffdb187fafbadfa39fba0a51cfaa3a2ccf9392866f8a8c6b5f7af6be0f7a272fef5fa2ad6f5bb619bf542c7dcf4da989ff4c886ecf4b6683ef45693a4f3c7c120f303e5cdf27fda76f26d989ff1de1c4af1dd36eef1dccc71f198da04ef9984d3ef2e9b0feeeb9e09eeca28f2ee9b0dd6ee18b783edf6a642edbb678dedacebaceda087bd
  | 9, 0 => 0xfe971ab2f9554771f8c4e5c0f61649e1ee12c54deab44034e5f2c308c7c050a8c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec95d017f5155d974724e31041e46d95771448b58423ef2c9303ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0566de44
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b20b0826060042402018c0c0064a8840980001404248530300000488804040006406028c000000200429013641a51081400002880b102600dd610810290003cc210205200055842040640000000000000080000040008809380d28840a0071081058854008e9282000c80085365442050010a0d28840a00724d951081400ec9080b10a807d9018162050023a4a08003200f64840588540064834a2102801d92101621500400000242010125184204064000f1b2a21028000000040018810006a8a001181214c951081400
  | 1 => 0x30144000016002018c0c008488005181800d951081300001aa0100c6020025040018c00000a99203180001802140a301001920100c6000006406028c04000c82c429800019421402301000324a00c6000021484100c0400c2102051800000000000000000000100c404000004001880000c010a051818008515002300002324208060600000c9018800000002203101000001000e204000320b0826000000000018410000000020082800190180a30300000000042040006416104c0400c010a051800000010006202
  | 2 => 0x10a420046000000806028c040000000030830001a51081300000000000c2040061081028c04008480405181800d921002300000004280440400254c9104c00002002c8498180085210023030010aa21026060000015018800008480c05181800d5424063030010aa21026000035402018c0c0000082011010011921002303000b00100c60000000020288040000000200820000005881200001b20b1026060000000000008000008220101000001000620500080030146060000050008808006c82c429818000021440202
  | 3 => 0xb20b1026000032440018c00000000c05100800d925006303001924080c6000016002028c000000000030828001542406303002122a0046060051544204c0000000000208280002058c93000002a6a80c6060000816424c0c0084880031818008450085300000320b10a6060032485204c00002c004051818008405885300001320a80c6000025494018c04006a88003181801403248530000192010146000065081018c0c00000a801100000c921440300000000100c4000060085018c0000c228264980000020180a300
  | 4 => 0x32a2000c60200000410188080084a8840981800845008530300328428046000021484100c00002000c051808008405885303000b20b1026020020415018c000000024429010018450509303001b2420806000036406028c0c000002c0210200015204063000032842804606000008501880800c010a03181800852104030300282429086000000004008810000c82c2098180095250063000032a4080c6000000040028804000a9aa03180800580080a30100300a2a126060006944204c04006c80c05180800d510006301
  | 5 => 0x30a4080c6000021441210c00000d2884098180119510813030010a010146000035441210c00004299203180000c90180a3000032a648826000000085104808000010820100800d915002303003024200c6000046494018c04006c908031800009525006303001b24a00c60000104c9018c0000c099203180001842040a303001282000c6060061081018c0000002884090080040058c9300001b22a0046020032415018c00000c928031818008500806300000004a00c4000065440018c000064880051800000000000007
  | 6 => 0xc0b2126060021016214c0400c29922018000180214063010010a200146000065081018c00004c88205180000d905885301000008090a4040046484018c0c00ca8800318180041058c9300001920b1026000016416204c0c00429020318000000000021040002a4280c6000006416214c0400c090a421800001a15002300000b24a00c6000021440018c0000ca1020318080119250063000000c0b1926000060145324c00000000000003001192500630300192208146000000806028c0c0000080209010018532402300
  | 7 => 0x192428046000036494018c04000d2824218000185324063000010a030146000001816204c00000c8a80518000085210023010010aa21026020000016214800002080c051800008105885300000000000420a0036416204c04000d02a031800005800806301000b00b1026000032540214c00006c82c209808008505881300000820a80c6000032454008c00004292a031800009410006301000324a00c6020010006028c00000000002082000000584120000102030146000021140214c04004092803180000d925041300
  | 8 => 0x420804060000085008804000019201100000001000620100000a210240000000c910480000000040310180000000401020000042804400000000001840000000800510000000214842000000042908402000000602880c0000108011018000000041102000002a014402000008501880c0000212409018000005406203000006a908400000010901880c000002c4090180000000000050000064902400000014420480c000002a031008000025406203000004a88240600000020288000000080031018000000000001
  | 9 => 0x408144000000041018800000022a421018000015002203000004200c40600000d5018804000010a01101800000080a203000008490a406000008520480000000a80510000000354062030000042814400000014142480c000000042080800001040620100000208144060000085018800000028264900000001500220100000429084060000000204404000000042881000004244020300000648144000000084100800000028a649000000042402203000004080c400000004002880c0000128209000000005909203
  | 10 => 0x4288040600000810288040000000050808000021481203000004281440200001412108040000000000018000021440201000004080c4060000095018804000002c4090080000214402000000028804404000010910480c0000082051008000005841203000002a014406000014021480000001020310080000324852000000042814406000010902880c0000108031000000050085203000004a80c400000014121080c000010a0310080000504842000000064880400000001621480c00000040310080000058c9200
  | 11 => 0x102200000000002840000000004088180000000061010000000014206000000021440000000002008000000000411000000000082202000000001840c000010a409008000010484200000000b10a40200000161048040000000428808000050485200000000001c20800000840088000000082031018000021441200000000800c40400000951048000000280429008000025006201000004200440200000951048040000128031018000051481200000004081440600000840188040000082051000000051509203
  | 12 => 0x10440c00000006488000000000851030000000080206000000000840c00000000108000000000841000000000080202000000042440c0000000010808000000084103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xa85010020983c24110803c100e0082c1a08060081601050241007030140803008080200
  | 5, 1 => 0x180583c2e16
  | 6, 0 => 0x118d86a34198c83a31180bc5c2d160ac54291409c4c251208c44211007c3c1d0e06c3419
  | 6, 1 => 0x1088c523c010688e2323114044421908822f200987e3e1e8c078231d878423a1c8e03437
  | 6, 2 => 0x2796426582b868ac5512950a6261b948a23e119409e4e189348a4c259245c4a249204826
  | 6, 3 => 0x249a0ce662a12c262332990264929970c662308f046601797c944f2f114605d26170b65a
  | 6, 4 => 0x3d9e884790d97c7e783b93cec262e1d4e87339160247138124de6e369b0d65931908d469
  | 6, 5 => 0x2920c843a21108727c392089e4f20a05007118914e867369fc5c7e1808cfa5020094f83c
  | 6, 6 => 0xe06d14691c9e8c2052b8acd68934885108715218ea522f1289e0235a14f07a118bd087d
  | 6, 7 => 0x43109322f4c0ac4c894ba58984e1ea5528931388c729248908ae9047a391a8c3a22c547e
  | 6, 8 => 0x232047a94518bc5c9e248f046a2509e4467b50184468f4f8d9189e131713a3c17271369a
  | 6, 9 => 0x2d87cbe26012b89ead20064ae9b562684c57188fd5642552a5505549a9d4ca513919482f
  | 6, 10 => 0x3fa650cb258809582f02924a4b011940041b270c55e4e4e954627f1686ce4a850a8c4861
  | 6, 11 => 0x1393486b90d89970b61fac150b75b0a4841a18a216a362d2d166400d1191c302307c8a1b
  | 6, 12 => 0x1e2397e9539a3978300c8c48e635f0f0d679129157a25159a47c265e1708e3318aed747e
  | 6, 13 => 0x650c4a63c282f49ec96431c38c6632f08c3f629e0785c6208c8a881e30d845c18b04c2c0
  | 6, 14 => 0x429e1a4233434436931cb0824d06794d9c810d2ccc41b301e578cd662085c2f0f15156cb
  | 6, 15 => 0x3f9a478a14f1a446d63f9adaa702e1ac4c7d0e980785529268bc572da6da8c40e34d3495
  | 6, 16 => 0x6a940525b6d1a078516c90962a25a0e5881b13114b8453995d2cd21e0a8c0af491b5b0d7
  | 6, 17 => 0x57a04a28110948fedc5c2a0b22524099b6171b0f06a1d011d8c67d3e1709040013587819
  | 6, 18 => 0x38a48408c12b908ae3121811ae20db8512c72495c46e021b7dbcb16ea888c23178fc5c39
  | 6, 19 => 0x753a5cc7d1526448bc7415c921a738989c7821b7c928e3b88d6ce66431d7025729011e7f
  | 6, 20 => 0x363045e334abacae231d9987ee616b218e6c010e1621a0e8686c363b929783f4aa0d6caf
  | 6, 21 => 0x242b0cc1b728c1d4736d0b80aee02924c61b5c2b0325d6d119da836b13cde260d3b18c4a
  | 6, 22 => 0x733218ecf2013c34f2133c58c2320901e08477908604d37ac09a452eb8c6a23488f52833
  | 6, 23 => 0x131cc54925ea34d2237c15deef6318d5be020115c52f57a3cc4075130bc466113305b495
  | 6, 24 => 0x4018c02260eb5d1afa6804d3850231184a62432f08a9821309f2456d275cabd398086a1d
  | 6, 25 => 0x11a700ad21f88d4c1b52bcd0298181c11c9d7308cae937da10a46c4308c8a690ea7954d0
  | 6, 26 => 0x11939a03a3640124a51687524ff6809066d738924545b6a895fc621c8c1fa3c0dbf1564f
  | 6, 27 => 0x7822a088c05559c1681d11809201b
  | 7, 0 => 0x878c08d0e15418264615406190d861e426498594a14a38494a1107833420a2e8240e0501
  | 7, 1 => 0x8ec720d1b8d43233188bc5047098b4560a5b8a1e4a51380c4a170224c460510293d854e4
  | 7, 2 => 0x8ac42312b1744a0d058e4a6552931ca0605283c9e4d259248e452190096291f8f04e0ed0
  | 7, 3 => 0x9a402670b93c4c26139914a627d29416042a984be5d1a8cc6e5b2c93442252986b5e4e2f
  | 7, 4 => 0x118fe76462316e093a8d8fe0b399347e01389b91a25281747a6c13174c22135881f62c46
  | 7, 5 => 0x92420468693129530b2dc49473f2942c273e2bcf616528c4c6307d3194847069e4520452
  | 7, 6 => 0x8ac524b408fc528b1b9e51230a9a1c48fb09a14624515a0c020ed0a049e46268dc66270c
  | 7, 7 => 0x2949ca5065ace96a65a5c924f3b8941211478c8ba20a988ca695348dc9a927da44d28f46
  | 7, 8 => 0x2dced526331cd27142a74d2593c8984e88861fc987f0c8c4e0b7437b42a9b4c8cca4b613
  | 7, 9 => 0x2908e1430a82d47f2c8a84e810882a1a814f12c0a9348865196b3e91124b6463ed3c551f
  | 7, 10 => 0x8acde812b8fc56a34023462083f82c6ea5410dd263f51a3cf6784299ce05d272488e492e
  | 7, 11 => 0xacc0a2558934e89357ab40a75312d8a9c924aa88e92f626c06a90e8a49e3663a994a7540
  | 7, 12 => 0x9a432824a254ca7f3d1725670237211a1929a7cd0c71a944ea153ca846e9d489a0c28914
  | 7, 13 => 0x250ba163f11c563b1422c28a52e94d060213918fe695cad91a9f083184847529b41ab546
  | 7, 14 => 0x9c54a5359a460541394c52475f2904e3522af3966d3d864721929ac46e5335aec0a7134
  | 7, 15 => 0x8d2d60248b0ca50d278a572b34f09d265702b04088d0c290b8c62a724008a3f9b2a6754a
  | 7, 16 => 0x3ec1e7b189ac1675068643e9c2694d896b4a32c626b18859f63052a64988d1609c70933a
  | 7, 17 => 0x84430a52093c4e97288291a57609d4120330a888e2c2a82ca28114aec94462f8fc063e13
  | 7, 18 => 0x9496c2766b2d28a516118b855398988e453a5acda19648358e24309a94a7b27295493d22
  | 7, 19 => 0x8804a904a9112a413f854aeae2685c40ae528dc08b70c2daa49505231222b18a016cb718
  | 7, 20 => 0x9fc184ce4175550d399d4224d121fc52412509c148d18b345e2b1c54d007f0682cda6712
  | 7, 21 => 0x904287e2e7b08eae7da0cd23505964960d1513462812791d9ca4b58ac16a4a9154a24f1b
  | 7, 22 => 0x2909a46a92918caf1ca24a4a45b3ecf8a524548ba0a13acd3a4d298e2190d05804204722
  | 7, 23 => 0xb434037519688e0a308953603238bce47e3029456323f51c8a410c3ed750d058c4628626
  | 7, 24 => 0x294408b13b1456812911c4a30495a8ba2934884426f3eacc62271818126cb009a08eae3f
  | 7, 25 => 0x8c9e6113a8c44a371f1191a3b4c82c423b3d09920cb639a098fa8e85430a56a9e422d30d
  | 7, 26 => 0x8e08e7f178eb42d5413e88e3f1b0984c4d13119185d658c540545b89c76463f9b9f632a3
  | 7, 27 => 0xab1962a2eb596cb72e9621a1f389b18c7e52a54ea5334834647f299d8fec7042508e835f
  | 7, 28 => 0x8ec7e535486462993786cd244658504e7ed0835b285029a2192a869b516c2269d4328257
  | 7, 29 => 0x5abcead10a35847f2409c50a51986124b7632157e7b34af4321119914d237489fd19a138
  | 7, 30 => 0x8f92026462350447348957a17328c4328a529647e091cb684e5713854e63a3f844663b20
  | 7, 31 => 0xae88ea95f134fa0223a82a45e7d8d91a9f189d4804d1411cca1e6598cb25105a50fe9d34
  | 7, 32 => 0x8c1225b3b9ec16990c81c3230658b9962a3085926da1b8749c46239c4fe68138994a7138
  | 7, 33 => 0x8940a233386462572511c1a745b2308eb3329c52a362a8b12612452dc2a1f0823218c718
  | 7, 34 => 0x95c2a8f5c8b4da9e139452a86489c4327b6a8fc1ab7128608e75204741c26238ac427d64
  | 7, 35 => 0x9308ebb05ae42a7112b704c9509a0496372e9594a311e8350c5f3e254049103119187f1b
  | 7, 36 => 0xa5c6e442e9214a750080d6c47292321a5f3596c72951191d52830009d0c93068dcde390c
  | 7, 37 => 0xb750c276aa912ad91d1194a7a4923536df1888a56183f885a2db1c1fc0a030a814ac9505
  | 7, 38 => 0x295ba212d8dc6e5ea9884ac614c9241636488650627011196cfa303e926c28e914805512
  | 7, 39 => 0x89442a22382da28f20a5566375f1fd0e045211c4a7901a1c304b42131f621059a8aa515d
  | 7, 40 => 0x83d6631241f96ec918b6ce269088cca6370632dc2c3048ed64a56eb0ce4b7168c16e1052
  | 7, 41 => 0x82cb649178cd5047338dc88b62ab094a45712d92152b509d3e0c132dd7679162915e7c13
  | 7, 42 => 0x8ec1274231f91952301348a4065b5464c7088d88c60a39fd3ac13a17128fb1b11aa6a863
  | 7, 43 => 0xaf196451a8dc6e5b0e844bc471bb51263b1d8dc2e59228dc0847141352a313c2955e2b1f
  | 7, 44 => 0x3ec6cfb264351e3f0ca0d9c7f58a784e792911928265b3eca50c46abca6683f8008c4772
  | 7, 45 => 0xb4da8c6655b4a21d0b86464a54e9a0c2743f8fc98c7049751cc66385d0494261315c4c2f
  | 7, 46 => 0xb0dcca486a1ca69f1f94899531497cd07f19b1558b715a212427159ac32c02386c284613
  | 7, 47 => 0x9d49a8f385ad0a862aa6428a446a0dce0b28b841e6b27844720a231188e527d9a49a188e
  | 7, 48 => 0xaf89a21002314a002383c9a690231c625d0ea0d2231152dcea1529a0410270517c9ad35a
  | 7, 49 => 0x96462485b8c418c73a31ca07f103288e976009c8a583080cd675030dc2ec70c09d0c4726
  | 7, 50 => 0x5acd0942a174dc55288c5523701b944ab30c8c50246d0235956a4995c00b734b188e0c13
  | 7, 51 => 0x854d8a56da1a8c7f61814f697298616c5506808ba811b1804e93029342a374799cae2d02
  | 7, 52 => 0x2dc622d127b4427556a2452b72b8d9f689673ec9acb00934b9ec2a29098c7438608e2b3a
  | 7, 53 => 0x8e218b626292a6757517c8c92528641a1e23a55d2384a5ac16571486a1a305b8c46e1105
  | 7, 54 => 0x10599d2c94528a099e7129484c5c2a4ac5ab82e09ce29ed0
  | 8, 0 => 0x11df2bb7cbc602ef16bfdf2fd7e2345af97dbbdf6f646bedf2537bbd5e6f176bc45aef76
  | 8, 1 => 0xbf61aba1398dee2c1309dff0b83bc04cb778bcde2ef84c1c5b05778b5ee2d77bee06ff7a
  | 8, 2 => 0xaee1b0d082de02f61323602bb82c45f62131c008ef63018462e32a235f6fc13be4ab0f7f
  | 8, 3 => 0xc05eaf95dc162a001394c5af37abb0c2fd86bf602fd88bd91afb83aedd82779bc626ff7e
  | 8, 4 => 0x235db117c09de30f76aec5af52abf6071159bd5dae2469560f158211dfefd2ac35daf116
  | 8, 5 => 0xbf11af578bb61c8d7e09dc6f9848b5ec8d78bddeae246c511aed82c2ddb0171bf4aaef8a
  | 8, 6 => 0x11df22d2ac091af900aed76f6138b402ff7ec55fae387c16122d87bedff0300bddea2d7a
  | 8, 7 => 0x1191b0d1009e22ef18bddf7137c94de22d7e8c5662d7d9884c8c46bb8c2f75dbc624b777
  | 8, 8 => 0xc44aafd8ac2deb0b8109dfa525baed742776bedfabb7fbee108d7ac46022d7dbd616f37e
  | 8, 9 => 0xaee2a6213c291af559c0ddafd5d11e0b0383bbd748d84235771023c25f2f1318b5f2e385
  | 8, 10 => 0xbd624277cbd5f3157eb8e26f376c26130989bc61ef731c55fe2d84bb6166385bf5fafd76
  | 8, 11 => 0xc1602f979b8dd82787bde2af389c1dd8265b18576f98a8b5eeed7e8b5da2d5dbe442ff71
  | 8, 12 => 0xc35ef09802dc5af37b8b60f1516c2dfaf983bde188c468b5eef97bc4e131189ace26112a
  | 8, 13 => 0xc25762d71aedc7037fc3574277bbd616fe46bf602fd788c5eef37dbcddf0916c45c6017a
  | 8, 14 => 0xbb9188d762360b117c180c2bb89ace170b7fc05f8617f98e23052abfcc42710c05e30d7b
  | 8, 15 => 0xbf96ebb88bfe148c46c0dfaf246955748d82bdd66ed7fc4cab0846c3e208d16bf4a84784
  | 8, 16 => 0xbe402bb83c3ddabb79c4dfaf11898e246184c1df263768b62af316c10c2ed81c3dfefc13
  | 8, 17 => 0x98c58b716c3df20131
  | 9, 0 => 0xac8c06030800c20100180c20030ac91a0030180c2b359acd648d00185660046800c20030
  | 9, 1 => 0x2b300ac8c2b230
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 3 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 7 => checkCutEntry dom_38 roots_38 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 199 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 199 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_272 : ∀ i, 272 ≤ i → i < 273 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 272 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 273 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272)))))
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
private theorem z8_80 : ∀ i, 80 ≤ i → i < 81 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 80 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 81 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 11 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (17940362862756151095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131939__k11_aux

theorem PEqualNP.Outside.V_meta_131939__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362862756151095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362862756151095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131939__k11_aux.upper, PEqualNP.Outside.V_meta_131939__k11_aux.lower⟩
