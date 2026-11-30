import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95966__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x73757ff57775fff073757ff57775fff073757ff57775fff073757ff57775fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x577757775777577757ff57ff5fff5fff577757775777577757ff57ff5fff5fff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x37377777777777773737ffff7777ffff37377777777777773737ffff7777ffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x737577757775777073757ff57775fff0737577757775777073757ff57775fff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(19, 3), (13, 5), (15, 7), (23, 7), (13, 9), (15, 11), (27, 11), (43, 11), (13, 12), (15, 14), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (54, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (51, 35), (45, 37), (54, 38), (47, 39), (55, 39), (43, 41), (45, 41), (43, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (54, 50), (54, 52), (60, 52), (55, 53), (61, 53), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [19, 13, 15, 23, 13, 15, 27, 43, 13, 15, 19, 19, 23, 29, 23, 54, 27, 29, 27, 29, 60, 31, 62, 43, 51, 45, 54, 47, 55, 43, 45, 43, 45, 60, 47, 62, 51, 51, 54, 54, 60, 55, 61, 60, 59, 61, 59, 62]
def r2sG : List Nat := [3, 5, 7, 7, 9, 11, 11, 11, 12, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 28, 28, 30, 30, 35, 35, 37, 38, 39, 39, 41, 41, 42, 44, 44, 46, 46, 49, 50, 50, 52, 52, 53, 53, 56, 57, 57, 58, 58]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xee12c54db749d50ab03b1c5f69904ec93e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffaaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc5555555555555555
  | 0, 1 => 0xffffffff3333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x43216965432686532167654321665432106
  | 7, 0, 0 => 0x5432166
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5ea8003b67635fbaf7fffffffffd08080fffa157ffc49fd0feaff23f6afcf5e7af33ed2fcbde5deed89ca04508000
  | 0, 1 => 0x2f7f7f2d03421a2112
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8003ff36107b8334ffffffff800000fff0007ffc00f80fe07f03f0078f1e78f30ec06c9de4caedc9ef847ccb00
  | 0, 1 => 0x7fffff3f93621b3512
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(67, 3), (13, 5), (15, 7), (71, 7), (13, 9), (15, 11), (43, 11), (75, 11), (13, 12), (15, 14), (43, 35), (99, 35), (45, 37), (47, 39), (103, 39), (43, 41), (45, 41), (43, 42), (45, 44), (47, 46), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (79, 78), (99, 97), (99, 98), (103, 101), (109, 101), (103, 102), (107, 105), (109, 105), (107, 106), (109, 108), (111, 110)]
def r1sG : List Nat := [67, 13, 15, 71, 13, 15, 43, 75, 13, 15, 43, 99, 45, 47, 103, 43, 45, 43, 45, 47, 67, 67, 71, 77, 71, 75, 77, 75, 77, 79, 99, 99, 103, 109, 103, 107, 109, 107, 109, 111]
def r2sG : List Nat := [3, 5, 7, 7, 9, 11, 11, 11, 12, 14, 35, 35, 37, 39, 39, 41, 41, 42, 44, 46, 65, 66, 69, 69, 70, 73, 73, 74, 76, 78, 97, 98, 101, 101, 102, 105, 105, 106, 108, 110]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [122524394521347]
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
  | 0, 0 => 0xffc00ffc40fa3e8fb7f6d735cd733eadeb7aeeedfffffffffffffff04889
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83f0c731cc730ea4a92a6eed1b46d1fcfffffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_119
def pairsG : List (Nat × Nat) := [(19, 3), (67, 3), (23, 7), (71, 7), (19, 17), (19, 18), (23, 21), (23, 22), (54, 22), (51, 35), (99, 35), (54, 38), (55, 39), (103, 39), (51, 49), (51, 50), (54, 50), (54, 52), (55, 53), (67, 65), (67, 66), (71, 69), (71, 70), (83, 81), (83, 82), (87, 85), (87, 86), (118, 86), (99, 97), (99, 98), (103, 101), (103, 102), (118, 102), (115, 113), (115, 114), (118, 114), (118, 116), (119, 117)]
def r1sG : List Nat := [19, 67, 23, 71, 19, 19, 23, 23, 54, 51, 99, 54, 55, 103, 51, 51, 54, 54, 55, 67, 67, 71, 71, 83, 83, 87, 87, 118, 99, 99, 103, 103, 118, 115, 115, 118, 118, 119]
def r2sG : List Nat := [3, 3, 7, 7, 17, 18, 21, 22, 22, 35, 35, 38, 39, 39, 49, 50, 50, 52, 53, 65, 66, 69, 70, 81, 82, 85, 86, 86, 97, 98, 101, 102, 102, 113, 114, 114, 116, 117]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [131354981499651]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe51ab308
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0ff000000ff000000ff000000ff0000f000f00000000000f000f000000000cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff807ff00e7399ce733f0f87dbf5e7201ce403fffffffff9bdff3dbffffff8240a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ff007fe00c73998e733e0f87c1f0c70018e000dad51bfaf894ab1d97fffff80000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 3), (67, 3), (13, 5), (15, 7), (23, 7), (71, 7), (13, 9), (15, 11), (27, 11), (43, 11), (75, 11), (13, 12), (15, 14), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (54, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (43, 35), (51, 35), (99, 35), (45, 37), (54, 38), (47, 39), (55, 39), (103, 39), (43, 41), (45, 41), (43, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (54, 50), (54, 52), (60, 52), (55, 53), (61, 53), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (67, 65), (67, 66), (71, 69), (77, 69), (71, 70), (75, 73), (77, 73), (75, 74), (77, 76), (79, 78), (83, 81), (83, 82), (87, 85), (93, 85), (87, 86), (118, 86), (91, 89), (93, 89), (91, 90), (93, 92), (124, 92), (95, 94), (126, 94), (99, 97), (99, 98), (103, 101), (109, 101), (103, 102), (118, 102), (107, 105), (109, 105), (107, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (115, 114), (118, 114), (118, 116), (124, 116), (119, 117), (125, 117), (124, 120), (123, 121), (125, 121), (123, 122), (126, 122)]
def r1sG : List Nat := [19, 67, 13, 15, 23, 71, 13, 15, 27, 43, 75, 13, 15, 19, 19, 23, 29, 23, 54, 27, 29, 27, 29, 60, 31, 62, 43, 51, 99, 45, 54, 47, 55, 103, 43, 45, 43, 45, 60, 47, 62, 51, 51, 54, 54, 60, 55, 61, 60, 59, 61, 59, 62, 67, 67, 71, 77, 71, 75, 77, 75, 77, 79, 83, 83, 87, 93, 87, 118, 91, 93, 91, 93, 124, 95, 126, 99, 99, 103, 109, 103, 118, 107, 109, 107, 109, 124, 111, 126, 115, 115, 118, 118, 124, 119, 125, 124, 123, 125, 123, 126]
def r2sG : List Nat := [3, 3, 5, 7, 7, 7, 9, 11, 11, 11, 11, 12, 14, 17, 18, 21, 21, 22, 22, 25, 25, 26, 28, 28, 30, 30, 35, 35, 35, 37, 38, 39, 39, 39, 41, 41, 42, 44, 44, 46, 46, 49, 50, 50, 52, 52, 53, 53, 56, 57, 57, 58, 58, 65, 66, 69, 69, 70, 73, 73, 74, 76, 78, 81, 82, 85, 85, 86, 86, 89, 89, 90, 92, 92, 94, 94, 97, 98, 101, 101, 102, 102, 105, 105, 106, 108, 108, 110, 110, 113, 114, 114, 116, 116, 117, 117, 120, 121, 121, 122, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 15
  | 6 => 253
  | 7 => 1381
  | 8 => 929
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf673a1afe69a716fe359d006e09b8437dc66c135d4b13bf8bd77fee4af27475889581b50762079d24c98929d4200963e34d229fc22ed19ee126dd0ff
  | 6, 0 => 0x40c8e605402456813e0c10933bd60f5b3aa6ae903a9037d03a25694939b9ff53386e5ce6381679b3378053da3752948a3728e7b33706fda135dacff234e0b9633414ee38333bf59b3129fa7b30ea874c30d6b87e30202b702d7e38e62c0753bf2757f59626803cbf2353cc78230460f91e349b7b1cab71d61c3c96c61c0abbec1b56764c182b8c8b17f6bf5a1758a9a516eef7de13797a44131af04a12e4eed3111d9e1510e2eac60fe291cf0fc48cd70e7b121f0d80ad950cc6f2810b990e970b2b52fe0b08b62a0863b3ff07b9df36074e8c0a06b570170670543c05a48911047727b4045ab97403eb20ac02b6e33d01c349c601165b5100f276ca00cd08ad
  | 6, 1 => 0x8560a040846c1dee83cca90383719738835bd5eb82ca96a5826b1b69823fe20a8000d9a17b5fb2877acdfe0c789afcba755abac57499e6cf746c90a5745b6f76727886456f0d254b6e95811f6c32d5bf6bcf9aa56a09862f680906c365dbb60565d0ad6d636591d66258ab71607208f2602576d0601647bb5f9a4c9a5f3e7bea5e28c8235e0cd01e5c8ce8745ac28a855ac05c0f5a679952594b17a5591270ca588b140c56b43f9255f1f0d750b45aea50a9943d504e88f84ffb02534f5f0e344f30967e4c37a7264b0316e44a7b21134a219f0049bbcdc4498012c947d06e14478e3946469bf1b246040b9e45f80cc741b250a2416210854134d57240fe4eea
  | 6, 2 => 0xbe5c4e30bcf39a71bc926b5bba075332b8bc46c2b8b6d456b6f4ad39b680cd97b622ba6cb3f0776ab33d61d2b320ba3db3009db9b2b15729b29835f8b14520c3aea721d5ae717a4dae2b3b16ae06f4c4adf4fb33ad682a8dab882392a8e77996a6d736b4a5616bf2a3d06b28a34ecff6a2f5f860a292009ea1373b57a091ff989fca03639f554d2d9f16c8ff9ebb56019dab9b2e9d4fe2be9bda2ff19b93e9289a32dbde9936fe089785756a973dd180963d65af95515a5294d30aa2932a9111922b505b90c7cc7c909efc75907e80cf907bd10a904fbd328ee26e198e942b6d8e5c0f0e8dd2cdeb8d5b90b08cf978fa8cdb9e198ac8df4487abd8648603c391
  | 6, 3 => 0xfed3f6a6fd584955fbd40522fbc45c8efb40569ff7d0247af70e6765f67ea359f67ca94bf628eacaf532dbbcf338b2bef2ec3759f249bb69f19eeec4f1868883f0d548c9ef0d07f8ed893451ed2c17c2ecf4d4e2ec12a23ee89ecc12e75d4566e725530de704dad0e64da538e5fc3eaae4ab4a0de0361243dfc2b7efdeff8509de955692dcd5121bdc86047eda59805fd55e857dd442bdced36c7476cf5de386cec94ab8ce6d30b2ca18fca6c968b5b9c873d1c0c87059f7c85a78d3c7edb194c71f4f7cc6215894c6154cd7c5fb026ac405e489c3c1bf79c3362aebc26d2838c1922b05c001035dbf18cf2abe74452dbe67bfb3
  | 7, 0 => 0xbfe21200bf902b20b7efc6a0b54e87e0b39e2650b1edaba0b1c73410af3449f0ada0c450aa9374f0a87d6f70a73c99c0a43a2c80a35e04f09a7fe71097f32020975d7d209744d75094abd0609380fd40901d23908ec05ad08c240fe08b20ca808a6c06e087a9d140863fbfc079868840790d9d607750b40072f7f9a071461c206f20f9f06ba589d0679547206702c4b065e0f15064302cb060a6a3f05bbb0bd05af99e505adbcb60536eaec04efe5920484cc9b047eedae04440cb9040341580395eaeb03804ce3037872b202f6ee5302dd72760285c8da025d319402451e7e023fd4bb0220a75201a196cd018456da00ef0bbb00dd8a650086b00b002734cd
  | 7, 1 => 0x185fba4717e67a6017d3959d1776e90c176079911743bd40173e0bcc1720c0661705552616f21d4116d9da461699bfe7168978ae166030cc164c7bca15ff762c150a310714f8265414c0bcb214539d5a1451c209145035bd14445eca143875a7141844ef1417974f13a9910b1399e5af13648ddf12e2719812cb213812c994d312a98643127d755212663008125300e012462bd412373fbc122f385d1224450011b81b0611a581a21132116d10ffd7920f71f5be0eea72820eb93ba60e986e390e8866b00e6fa2b50e470e660e150fb00db22c3a0d7a5c7c0d1cb5990d0c48db0ce1019a0cd661dd0cd142340ccb350e0c7817fe0c7135af0c51f0e90c50b140
  | 7, 2 => 0x2461f7992460eddc241bded523e7ab3f23daaaca2347ba4123283cb82311530a22ee679722b6e41b22b048502290d028227d3eb22277646121fdaa3a21fa3f0920ed1b2620e5525020b904b820a9d5a320858d8a2022f7f52014f6c6200e314c200418631fec59ca1fc5d5bb1fa05fb21f84e77c1f6805141f0c3c231f0ac2481ed7b4ba1ea6debe1e99ebb21e2997161e0e51b91d85e8be1cd9d5571cbc460c1c8dd8af1c5e9a9f1c5b8e121c463f541c2f01eb1c1b4f211bf5e1041bcbd4961b56186d1b2390681abfa9ea1aa5aeb51a63583a1a48036e19dea58d19a37236195bc1fb1935201219160c4e1903508b19011df918ed16f218e33e6c18a455ac
  | 7, 3 => 0x30773b9f3056d59930559abe2fe1f3432fa440a72fa1bc442f89bf642f7bba122f2ce4cc2ea2529b2e2af0ab2df7d7e62d9ef2452d93de222d58501c2d147ac22cfff2c22cc663a72c6d3d172c0bc31d2becf9ce2be8b1b12be719652bb7946e2b8c9e672b18bc0e2ae519a42aaf75172a9d14172a994cca2a26d4ee2a23a6d42a1d15ee29fc97fd29cea10f29aa2f7d2983746e297920bb29689b07292dc61e2920c36128e7c89828e7344628a985ec289b38a4287b3a16286b66a52799272d2763609f26c7c58d26bde4b6269e320a2694b2782682ce26267858ab2650a4c82631db7925de164a258e4f99254d36b0252bac0a252643b42507276a24a340dd
  | 7, 4 => 0x3df16ff83db2c7903dab0aa53da1925e3d6d90453d57ec1e3d1af3bd3cdba6723cc098e13c7aba583c760c233c67488a3c5a87423c58ab683c1464d73bcb07e53b8824803ac20c3b3a98b8af39db945139900e23398c0966395d73d23925a0a0390fc926390c942a38854cdd377d40033720881d367e9fd2366f70bd361e1684360fe99035a6f5cd358211e235001e8d34edfcac347febe2347c9b2f34169700341521d83414ee3833a2557d335a973e333c1dfa32fe15b232f7a62632cf991732a63d72329d53c33287521c328181fc32794d97323c3d3d321fe7e231f8008331bfae3c31a237ba3155d2c0312bd044311bb38730ed730b30e893b330be6335
  | 7, 5 => 0x4b738f9b4b4903c74b3064a84b302ba04ac5b9a74abd17144ab7752c4a9e4dc54a7b21134a5f2ddb4a4e73654991c11b4982a83a4935cbf249312ce248d1af4748ce69e54896ed0a48471d16479cdda9478ebddc471cba9c47131963470b1f8f469bf1b246163cbf45f6743e45c41d5d45569c9145553f88454369484537fad1452b12f5449cab7f44904b14448f6a41446036eb44046dfa43b7b703437aad9d43271bac428ebcaa428bfec1426c37d54224088b420d37044163bf0d41597799413538524131d7c84128b85840cb0ceb4062af3140383abf400fab323fefa2ee3fdd1e233fc732ad3f9b7e3c3f93b6793ef440913e17aa953e06d4c33e02b9c4
  | 7, 6 => 0x56fee7b2568b717455fb8bd955fa805555e5f96d55d7af6755cf86e7557fc666557b9e4f556324d554930cbc54357bce5428944e5425533753fbc78453be1ef95397152b533f520a531b31dc52cd7b6552bede4352313ac051f78f8651b27c0b519206525180ed0e515b7ef15143c95d5116d87550a5edfa50984c775084ad6250833f6350538bb15046531d50146892500991ba50068e5d4fdeef984f746b474f5f0e344f4815b24f3dc68f4eee4c044ee99bcc4edfaee24ebea1d94e93473a4e868bff4e6690584e520b5f4e3b135b4dc826234dbdc9c74da5832d4d9827f34d77ae3e4ce7ac624cafc42b4ca853ad4c761c6b4c30b8a94c04ca274b96cca0
  | 7, 7 => 0x6171610a6145a553612f212e60d8711c607ac5af6062d4eb605eb2c7600bd98f5feac0205fe8db155fbd65735f389fa25f31516a5f2e7e875ec5ffe55e2745f25e2491bb5e1dd2775e1180a65e0f23d95e0501665dfc1d035da43b845d8e78155d710cf35d670cf55d514b225d4e4b2f5d3e28165d1d49095cf2a61f5cde09085c09abb45bd7960f5b8cfa695b73dee65b72c7095b0829275acaf7bb5aa9b1995a85d80d5a7c5bdc5a6aa0d55a56edbf5a25d2055a0651d159df749a59cac03a59b50b9859b2f5d35948325b593f69f95923a62658d6503158990b0c5871e1f6586e969a585a78fd584ff6c558344fd157dd024e57bfedd657acf5a35795859a
  | 7, 8 => 0x6dc9ac696d39e81a6d035f566cd8ee756c8a5b1b6c1de95a6c1b2c206bdbbe3f6b47c2456abb534b6aa783276a6ccfd86a33f91d6a1c891469fa57be69ba955d6983ba1369201d3c691db11f68f7627768b23b0c6884795d686d8b4c67e71fe967daed8f679e922067764c096769073667607f7d670a92a766f34cfd6676947a664245fb65a3f96a65a1aa9e65992272653b971b6524d4b464e7d4c564e4a61b64b2fce3647e4f7464757e52643dc7a9642b931f640b0b216407f08863e67dd563d7187c63d279b56395eb7f639367c063794d07636292ca632d2c4362f9466b62e9a1cf6261d50e61cec2ef61c4ca0961bb2db461b8fef361a56128617e618d
  | 7, 9 => 0x7a31278c79fd4f8379f6d08479d53a6d799459167959983a795538f878273e627821608f7802883377d0a06477cfcc4877be808d779fa388779110357787a42876c4e5a276ba1dcf76b23ea3763c3336760a71ff75fe789e75eb62dc75b65fd37595b231759330d2758401bd7570a549755ad77574e85d6674960087748405527477b3817473effc7442312e73fad5ba73f4cb467318b3507304484972edbd6672e5b64172be5d8772b06053729db50471f0a60171b92bee70e28eb770d0d3c870a4d5f170988420708c04e0705a60a270303bef7014f6927001187e6fcb49d96fc74e8e6f2fc79b6ec311bf6eb8d1a76e295eb96e1219f96df680d76def1a86
  | 7, 10 => 0x856f2fa7856ed5b285516362853763cd85325e868524b87e8505c93884b7257384a3647c848f9194846045eb84601dc684554d6183d55b4e83c1538f83b5fb248395fa128387904d835a6a95834844aa8323c835831cc392830044b182f4d4ae82d82a3882af60f182aa077f82327c368215f32681f99a1681f4ac3381da1edc81d7a2ad81b5bea880b0623380aea1b480761e007f7740317ed3be277e9712007e7d88217e738c597e36f1407e09bf007ddf8e827ddc7ee47dc0c5337d6d98b07d65569f7d5f779a7d4c2e8a7d0a8db37cc6eb497c674eb07c4f2cbd7c43909b7bd4c2487bb1d2817b4e4f277b4e07a07b3f20127af48ec67a7d51517a3f320a
  | 7, 11 => 0x9113a2ba90faa972908a5ba6903329368ff38e718ff1716e8fe67b148f9568fc8f9538d68f156fc48ee398e88eb3d8838e6a9e758e40b9f28e31ceff8df3f5888deb1aab8da15e9c8d1a424e8d003f0a8c8b7f228c83b5408c64859f8c4a86bd8c2609d38c1f03558bfecba98ba7fbe18b85b24d8b7af3948b3524d48af8dd748aea54388a89fb078a572ce18a49a06c89e1cbbf89da4aa789aa108289a8159289693b0d8916932e8903e7df88fc8f4688c88d2d88beec0688a4eff7887a3a6288367220881f9cfd881d97e087ffda0c87fec4f387ed9a8b87e6404787cf0516875cc5a7875bae1687354825868e90528627a000860231e385d32e1385a3ed95
  | 7, 12 => 0x9e58e0729e36c5729e0ff80c9dede79d9de64d9d9d7fe0ee9d68ba619d65f69e9d1ccf2c9d1992669ce06c6b9cc61d6a9cc42ee09c8dd2db9c542b6c9c0371299bfd82819bf03e879b0997579b02a3d69a9a9c9d9a85c86d9a70e3e49a5ced4f9a552cae9a4a44089a3f8c8b99ffa31e99f074099982f66d9954cfb2993a630598df513a98b731ef98aea37a98825a89985ee4589846462f97ed280797b68f5e97ad9c0c97acbdb1972a67f6961813fc95cf48e895ae316295a3c70c955ff46d94b41c9b949cb6d3946e819f944ae957943f0d86943093a293c5aa7593646bf092b5d6cb922b869092165aca91ca146791a05ec59199fc1391560a8891549cab
  | 7, 13 => 0xa960d11da935aa2fa905190aa8d8ef65a8d2b317a8b96270a8984b13a852ecffa80442f3a7a7a77fa7a3524ca74c6600a73b2015a71b6004a70b66daa69eee82a659c14ca6469128a610798ba5c18c38a5b70c88a5b5c75aa592a6daa588fb34a5131d6fa4f658e8a4acc873a458f83ba454e127a450281ba40dcb03a3af0e4da380803ba369c4b1a345b2d6a2d4b0bba292009ea2853630a27a91eba257c8cfa1dd5d1fa1cecdb8a17bd436a15f104fa15a5326a140f655a13bc272a12ecd69a0d8e4b1a0c6a2d0a0aa0458a08deef7a0801229a038e79aa000a7f39fcf6de89f5a37549f554d2d9f1fdab39ef5815a9ec982f99eb96a409e9a6f8f9e64f7ce
  | 7, 14 => 0xb6a008e4b65761bdb5c738d6b5a043ffb57cb43bb55bb435b55554a6b5422f97b4e29900b4cd11d0b45bd9e2b456f3e3b44c6f97b43d0f41b404ef9ab398956eb393fd6bb3669ddeb3540f91b33107d2b2df2d80b2de4f3db2d4fcb7b1c24a7fb17be717b1319ef7b11e3baab11cd10cb0fca786b0b8af4db0b3ed14b0a4bdffb099f784b07fffe4b0121dedaff01394afe18784afdf39f1afa095e0af5c0aa0af489187af44ccefaec08c48ae536968ae46bcf3ae1cc239adc0bf04ad89a750ad87244fad62c5d4ad5428b2acb8afd5ac9d4b7eac52b293ac247027ac013418ab59f991ab5100c9ab1a4f76ab03be5daafa63baaa0b4670a9e6cc51a9d98de9
  | 7, 15 => 0xc2d5e48fc2ac82fec2931cfdc27c6a58c1ef4465c1e4bbe9c1b26e84c18604b2c1609695c1597586c10b3891c107ff9fc0dd8786c0af06f6c0ad0e6bc0a6ba70c07bc497c078fbfbc047c27ec038cd43bfdbd7c6bfc77b96bfba1f23bf9f4a40bf8c0a66bf5a0d45bee675f9be8e421abe642babbe31eb63bdbb3942bda7aab1bda6d551bd962828bd816734bd4bc386bd4ba2e9bd3adb21bcc14c03bc1a0e58bc041709bbc864ccbb5f80babaf17c84ba97fc73ba8442f7ba7e2584ba389469ba15e299b9ff00ceb9caafc8b9af5be2b9a02ccdb99cdd83b96777a6b9344ae2b92198a4b89a4bd5b7ae08a2b7a1f54db76fe95bb7599c14b73af671b7103733
  | 7, 16 => 0xcd0551eeccd5d24dccab5ddbcca3d347cc774720cc439624cc27140fcc1419cbcc057ca9cc026b57cbe02928cba89c1ecb9f11bccb8a6b6ccb77d926cb48cbdbcb214f4fca024c0cc9f6ecd5c9c57a67c95e316cc952a32ec951df9bc94df1b1c9472e35c945605bc92b83a1c9004430c8d006c4c8bc9a67c8a872edc89102e4c873d1c0c861f688c7bf2e41c7a5d554c7846e85c7699c7ac740bcfec72e71cbc6d4cfb4c671ebdfc647bb61c639282cc61e73d1c5d9fc4ec5bcbad1c5786091c56630fac55a2346c53766f3c5321e52c522a6e1c4fb06e9c45af3f8c3e25d53c3c1bf79c3a53f24c3936b41c374aec6c353f05dc31c448ac306fc89c2ed5498
  | 7, 17 => 0xd7a19b35d74b9fccd72631afd70ced4bd70629ebd6e6c563d6d07c34d69e9c4fd62c4745d5f4d95dd54ca8d4d4f474f5d4a25d6ad45b1f47d40d082cd4000d7cd3e51f19d3b13f3bd3adea41d3a10dfcd32dbdead317b4a8d2ce584ed2ccc018d2bf24a6d2b6aafed233209dd17678aed16d7973d16cd05cd157af5fd1154594d0d92e05d0d10c6cd0563805d0457a88d02833bad00e1af0cfc1de9bcfb82fdbcf87cb7fcf81ad46cf272d15cf194fc1cf0cfdf0cf007eb0cef0f6facecab364ceb9b6ddce4a44c1ce2a00c4ce143b7dce0d0bd6cdf675b7cdf4cdc0cdd61c36cdb88d33cd97494dcd88a925cd787ffecd679067cd221a8ccd12eb77cd05974a
  | 7, 18 => 0xe2f3959fe2e37376e2e25028e2b9c69fe289872de243d4c0e208b0c0e1b23c2ee16b748fe1693461e16874dae135bd76e123dac1e0f770d9e08ee820e0466f40e02ea024dff7b3bbdfc27458dfc005fcdf70e45ddf0e1470deea97d0dedfcd84dede61eade8040dbde6b731ade672ca2de61442fde0466f8ddf0bf48ddde13f9dda7b50cdd8c6fafdd568e15dd4a099fdcfb7c4adc9f5b07dc8699b5dc3e8f5edc1057cedc022e61dbe5464adbc9c71cdb6756b3db5596eadb3d6d18dae8fa02dabbe70eda61182cda4d867dda208f12d9ec8cf9d9ab931fd9a4dce0d972d370d969bdaed92f797bd8c02ba6d8bcdf0bd83a4ea8d7d4ee3dd7c3d499d7c03cc0
  | 7, 19 => 0xf003e6a9efe3c371ef52a952ef3eaf65ef03871eeef3e85ceed4f82aee5d2287ee5af4e4ee090659edd6913fedbe51e7edb1d2a7ed9a551bed4b5bdbed1a1a08ecd489f7ecb47623ec5b0c38ec2ea066ebb5356debb37600eb7038a1eac15222eab87239ea86bbddea6f674aea67ecfbe9f04f17e9d2a346e97b99cce963fb27e89fd68fe87bdcd7e86c532be83f0724e825346ae7ff7344e7e12112e7dad2e7e7aefbcee77e5150e759c6e4e74256dbe73c13c8e6cf90ece651a75de6231527e6179b62e6036a68e5f923f7e5f51f3ae55aa006e54b70f1e53bde67e4d4099de4cb9d88e48d0c5be485ba91e3fe676ce3f6a68ee3d9d697e3cd5a8ae3b90755
  | 7, 20 => 0xf9a1b9dbf8d8aad7f8aa079bf88a6de2f85763bff85308cbf81a5c8df7aedcd5f7adaf7bf75f624af75b0d17f7231d4af6d31acff6abdb76f6819ca5f67957f3f6769268f6650233f6393c69f619c097f5f80290f5edb246f5c9ffdaf5b61788f5b5b326f5aa601df574474bf4dc82a0f4cad83af4a99a02f4a87c20f494a606f48dc47df477ebd1f417d57ff3f94533f3e928d1f3d57e77f3bcc0f0f3991c26f360f7fff33ec79ef326be37f2ec0243f2eaf353f2967310f2840f3ff264f621f25253aef209b1aff1fdc921f1b21fbbf19517eaf1910b3ef167fef5f110260ef0efa983f0e783b6f0c94cbff0b3b958f0af8180f0894f13f0759afdf00b8408
  | 7, 21 => 0xfff47b90ffd52eb8ffcfb59fffb02908ffa11d82ff8fe190ff744fa0ff43cbffff369139ff27f417feea95fdfe4105c2fe3c9b84fe3a0db3fdf6a0d1fdefe491fda971a5fd1a809ffcef2995fcb7da38fc7a2c85fc699d43fc5978d2fc3f4841fbf45abefbaa49f4fb7b65c8fb3a3c78fb33ed66facf71a7fa6baccefa64b857fa63eaaefa61d661fa2780ecf9ff19d6f9ac929f
  | 8, 0 => 0xfc3b1df0f0eb80d0f06994d0e6cd5970e249e6c0e0815b50dcb36fc0dadfa5a0d82bce40d3268a60d22c3c10c773f860c5d09e50c54853d0c51f0e90c0d30c80b0609310ab35a530a7b81a90a6e173a0a39349c0a332f510a1fa6d609ec4ea909de22d109d68ccf09bf261d09b19a3509362f25090539cd08f35af2089092cb0833f08107db97c8078c2302074f616d072f7f9a06d3b6a9069910f8068a022605dedabf053879fc04dcbd2404d9263804c0635404802b8e0449746d03b7b653039fa6b5030b9f2e02c61e3b02aad2c5029f3d030262d47702073845012c952501203cb5011ae94c00e34df100ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x20d3f0cc20caa210209f67771f6c42e51f598dcd1f1de2f31dedaf2f1d7b6f651d4ba48b1d29cf891cf51ab41cb620801c4f9d401c429a3b1b7a5e6c1b5837d81b3c53961b23c1681b0398801afe2ed51ac0a6871a7c3e521a69146e1a64ce491a53f0ab1a512f1a1a23b76719adf71319056fde18d249fc180f4c4a17cf33421795e89717200d3a168f19c1166637bb15ecdf7b15dc6f641526407d14e4c638145035bd143b447a13e901b913b9b2991383d228137f559c13741cbf13172ba712d340b412afea60128c14af127e08431240e4c8120d0f3e12034bf411f56dd811f2fca411c0a85811aa665d10cf47f7101f7d6e100673930fd78a7a0fccaf80
  | 8, 2 => 0x30be63352fb62c572fa0f73f2f2a78582f1c316e2ee480802ecb0af82ecb07db2e5ad0f42e4d59812e0e189b2dbc729b2d85324f2c54b4db2c07c3d52b7606152b1fd4852aef8e702adb030f2abe246a2a92cbe42a709c152a6313172a4594b82a4383fa2a2b821e2a134ad929d9da5e29cf964b29cf5f9a29c1469029bd37e2298a64c92946da27292cd5a028e43b1e284eb304281f543527b71d742770017726babd8926404a90263c19f42629e4ba2617efd525b8ea7e254a64ef25050bbd24ebbc02248a766324582c842406283b234f5f792337f35b232dfb7622a83ace224ab559219736712167a449211ed87820ed1b2620e76f1520d8266620d44a15
  | 8, 3 => 0x44bce07c44a1f9124328eb01431145a442cb515e4273a13c4272782d4210a9cf41a5e610416b83fa4129e34b4127055141063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993fe11f963e95daab3dd5d1c13d6e44253d5b38783d4653de3cecc7523c5a87423bfeaee53b6409d33ac240543ab1dd713a93fdb63a5d6d8d3a18cd32394fb8b4392c4c5d38e13390379bce5137839df3375cae673758d8c136c21e2336b8da2f3665029135d682b2357fa90235758c3a356cfdb3353ad8eb351f28e73517af4534f241283415ef4933eafd3e3396ca933320e7c332f7a626321af598320ae77e31cd2cc231a90883316461b03152d1b9311d5e6430f8a768
  | 8, 4 => 0x56f6dacc56e4d518560e573b55ca6f1f557aa3be555817c954faa4b6547a381d53064a7252f4ce4052c743405288adbf5259d3f651b693ab4fd860234fb656414f47666b4f3dc68f4f2f27f34f23b3f54efaa39d4ef8d9b44eee4c044ea4dd984e37e7e94dc826234d8b8bdc4d1f0d0a4d0926484c976bcf4c75e6344c3883bc4c197ce34beff0934bc1e32f4b8bd0864b7de2204b68370a4a3e12424999d4f84982a83a493fdda948f6e8af48dc8e6448c49ed04881287348729a8747aa8650479eb2bf4772ad2b475dbbe84747e7a84729fcca4719203d46e797ba46710d20466ebc01462e36a1460f732745ec0c41455186bb454ab35b44fac76444fa1db3
  | 8, 5 => 0x6905f1de68745794686b79bd685e33e16822534b67fd978d67f4ec4c67c3833566a00faf668492776673a3f365c4115665a3f96a658d4dec6589e6d0650d0185648b31c7640b0b2163edca6b63c0dad363794d0762e4a82462c0d36d6256236e623d59bb61c4ca0961aab76f619d587e61437d3a611f4c9560e2837260de9ed75fe8db155faa0f485f9641625f78e8c65f42f66a5f26e47d5f0070025ec4e5225e76f40d5e48a0085e46c38d5e10b92b5df314645dd1ec855d9313835cf92bd15cd9d4965ccd19515c99a7b05c4f4d0e5c09abb45b642e405b61707b5b104e755abc8ed05a85d80d5a3189ca58e90c7558afec95586cdc5d573356b757071c38
  | 8, 6 => 0x7a7d51517a72d5957a4a86af7a3f320a79eed83c79eac4a4796de2c778cb407b78bbf1df7761408c7703944876f5200b769239d87610422375b4b9f875ae762f75a33844757c98e97579939174b531aa748f851c7487d288744b2fc67433b9e773f5bfea73f2d57473ed845973c806ee739aba4d72f0848b7276fc04724cc6ed723112c271ed8a39716e180b70c409cc70a561d7709f29e0709007b36ffb47d66ffad12e6ff842d26fe334a96fdeeb236f96aa0c6f534a0a6ecbe70b6e9f6f316def1a866ddf9bf86dc9ac696ccba2d86c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916bc50eb06b6945db6aad1ab56aa615616a2af34b69a020e9697b8d36
  | 8, 7 => 0x891d8b73890870db8836d176878f7c00878bfb7786df1b5f86ca8c4986b3f4e8869920c38679d8ee863e8dca85e9baae8552cf1785096e7584a3647c848e733984833e2e847d64f584554d6184515c62841082cd83f51b858379858d8376031f8315e72a82de9adb82912c53826e746481b5bea880f8674380bf2f2980761e00805cdfa18059a252800a23d07fdacc907fd0a08c7f4e6f717f3218677f07cb617eb1fcf27eb028c67e66cd0b7e439ce07e29b6107e29734e7df89e587ddf8e827dc0c5337dbe67387d7af2fe7c64df8a7bf5a68f7bf0e1537be7163e7be224367be06ce07b9511f57b6994847b560a617b4f81ea7b34b1e67b0689127b0410d4
  | 8, 8 => 0x99e605dd99e04af999a889eb9980045f991d9b8b98c4220c98a02c33988a940b983b62c4980b978697e95e7b972a67f6971b78fa971576b396ebd01496d0746a96bfd52d96a4d8cf9684ea8295cf9faa95a5e40295152c9b941f9bb89415222e93ef512a93ed392e93cd976f92e93b1e92e0a5cc925f47ca9250f5f5924c0e449222e7709176e311916cbbed9132947790bdf75290bb5efa90222cbd9016997d8fd5b8278fa7fb968f7e85b78f7e68f48eb3789d8eaf71d78e6174548e158a828dbb17a38d9ed34a8d8d8c8c8d7d2b808d7050208cf9d90f8ca08ee28c564a1f8bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38abc432d8a59084f89a28962
  | 8, 9 => 0xaba938e9ab623f55ab5143c1aaab0016aaa0bd87aa5b6ceaa9dcb0daa920f00ca900583aa8d2b317a8557bcba850758ba8249728a7d6ccb2a7b45779a7a3524ca787170ba7451c10a7325707a707e295a69ea38aa6132c8fa5b90342a5979a20a5131d6fa4219285a4050625a390573ea2dc573ea22ad984a1f93924a1dd5d1fa1a54eb9a1227608a11191f4a0cdf1f5a0580e3aa025d6c4a01ea369a011c4b79fe86e8d9fdffdca9f8059509f7083209f665d639ea809f79e6b37349e2ebeaa9e2240289d99e6009d88b8ae9d7dd3be9d5b548d9d4346a79d31aa1e9d1ccf2c9c2db8489b8539029b0997579af4a6149ac5a49b9a24df759a1ae87b99f35381
  | 8, 10 => 0xbdadf2e6bd501a59bd248dbdbceb6dddbc61b383bb533fbabb22517abaf6b536baf17c84ba7e2584ba6412eaba5dd02cb995bea1b94a176eb9344ae2b917cd8fb8df237ab8c5c946b8a6039ab87c35b6b873dd03b84fe4f7b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db624cd16b5f3d32ab4cd11d0b3a73663b398956eb38bd90ab36f1e86b3294770b2f317fab2eae545b2840b19b270e6dfb1fbc708b1c03c6db1835a13b0ba412eb09a4fd3b07cfb78afe962b7afe6373aafb0ccd5af8570ebaf547629aedf1bd4ae13f666adb40031ad8c860fad3efc7bad2b887fac905a35ac857047ac6a2aeaac0707d9ac040c56ac03c689
  | 8, 11 => 0xd2cc32a8d220727dd2093797d0cad57cd0a04b2ccfb04a49cf7e006acf539ec1cf2bfc21cee4c0d7cdfdc547cd221a8ccd12eb77cd087d4bcc774720cbf8a2e1cbd11ae8cbc2a3a1cb9ed109cb4cccc0cb2b9d74caea6e3dcaa8a944ca5ab8dac95ae30ec9317ce4c88e04d1c7bf2e41c7b2b977c78ef939c78e6c5ac74fc98cc6d9260ec6d80480c6961c3bc665ab70c647bb61c5abd254c56e85b2c4c8dfafc4c3a943c401c7bcc3c94e1ec3acd314c397ce49c35c2706c31a71ffc28895cfc2838668c267a10bc2501cf3c23db30dc1c961a3c1c7c6d9c15f4a0cc01f313fbffa6377bf043721beaa9bedbe9151c1be46a967be3cff8dbe33af47be137c31
  | 8, 12 => 0xe4f1973be4ee52bee48b24f7e474394ae3fb291be2b31bb3e2699555e1daa23be1777f9de1693461e145aa89e04b7191dfb9ecf3df752a01df632782df424ec7df333469df3041e7deea97d0ded08536de410a85de2301cdddcd7784dda70b2cdd836026dd2676c2dd19f566dcdb46dbdcae7700db9cc1d4db78ca7cdb30b50fdb22e5a3db1f1e4fdb1011a3da67937eda3e4308d9d7a6ccd9c165f0d980a4dad9690896d964576dd92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd64c01abd5a17579d57b2f68d56e1b5dd5615f69d5459bb7d46d5c29d4029aa7d3c19d67d3803890d3360f72d303e22ad2ef6187
  | 8, 13 => 0xf5fca222f5d284e5f59ee1c6f589f083f584cf2cf50052a3f4d53b27f4a87c20f4611a7ff4062968f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf2721ab8f2510bcaf1d02b41f1b3c92ff19e7e90f1585dc2f1551f9cf11ca230f110d2ecf0fd7c3cf0c94cbff08bbb4af06e3af4f023cf4befe3c371efced22eef8f5aa1ef56e089ef463ff4ef3c85c6ee9ef714ed407379ec49cb77ec02065ceb9a0147eb6e52dfea52f08fe9c11186e98519f3e970ad47e955a311e93f53c7e8d4bc73e8509b6ce83dbd95e815afe5e7b46f4be7484ecae6c9add1e682d354e646e807e6351d4ae61bc707e6156434e60659a2e5b9d19ce5b3348ae5439b84e54102c5
  | 8, 14 => 0xff369139ff27f417ff1600c5ff12e046fe9a5094fe803dfafe1aa226fdcbb131fdae81a5fcfd74c7fc959272fc481500fbdf11d5fbd7cab9fbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5f9cf5244f98822def96765a9f8df323ff886cad6f8213c27f7e6f7f4f7705476f6e436e7f6b1a46cf605fcfe
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e77085e9baae7c19601d7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d506e1bf94d8b8bdc4772ad2b475dbbe84328eb013dd5d1c13d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe4227957f715d5932112859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccfcccfcccff00ff00f000f000f0f0f0f000000000f0f0f0f000000000ccccccccccccccccccccccccccccccccffffcccc00000000ffffcccc00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc8888cccc8888cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xcccccccccccccccccccc0000cccc0000ffffffff00000000ffffffff00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccc8888cccc8888cccc8888cccc8888aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaaffff0000ffff0000ff00ff00f000f000ff00ff00f000f000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffffaaaacccc8888ffff0000cccc0000cccccccc00000000cccccccc00000000ffffeeee00000000ffffcccc00000000ffffaaaa00000000ffff000000000000cccccccccccc8888cccccccccccc0000ffffaaaa00000000ffffaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00ffff888800000000ffff888800000000
  | 0, 3 => 0xffffffff00000000fffffffffffffffff0f0f0f0fffffffff0f0f0f0ffff000000000000ffff000000000000cccccccccccccccccccccc00cccc0000ff00ff0000000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000fff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000
  | 0, 4 => 0xffffccccffffccccffff0000ffff0000fccc0000fccc0000fccc0000fccc0000a888a888a888a888a888a888a888a888cc33cc33cc33cc33cc33cc33cc33cc330000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000ffffffffffffffffffffff00ffff000055555555555555555555555555555555
  | 0, 5 => 0xffffffffffffffffcccc0000cccc000033333333cccccccc33333333ccccccccffff8888ffff8888ffff0000ffff000033333333333333333333333333333333ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00cccccc88cccccc88cccccc00cccccc00ffffffffffffffffffff0000ffff0000
  | 0, 6 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffaaaaffffaaaaffff2222ffff2222ffeeaaaaffeeaaaaffcc0000ffcc0000ffffffffccccccccffffffffccccccccffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffff00ff000000000000ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffff
  | 0, 7 => 0xffffaaaaffffaaaaffffaaaaffffaaaacccccccccccccccc0000000000000000ff00ff0000ff00ffff00ff0000ff00ffcccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000000055550000555500005555000055550f0f0f0fffffffff0f0f0f0fffffffffaaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 8 => 0xaa55aa55aa55aa55aa55aa55aa55aa55f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffaaaaffffaaaaffffaa00ffff000000005555000055550000ffff0000ffffffffffffffffffffff00ff00f000f000ffffffffff00ff00ffffffffff00ff00aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 0, 9 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fafafafa00000000fafafafa00000000aaaaaaaaaaaaaaaa00000000000000000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0f0f0f000f0f0f000f0f0f000f0f0f000aa88aa88aa88aa88aa88aa88aa88aa880f0f0f0f0fff0fff0f0f0f0f0fff0fffffffccccffffccccffffccccffffcccc
  | 0, 10 => 0xaa00aa00aa00aa00aa00aa00aa00aa0088888888888888888888888888888888ffffaa0000000000ffffaa0000000000ffffaaaaaaaaaaaaffff0000aaaa0000ffff0000cccc0000ffff0000cccc0000ff00ff00a000a000ff00ff00a000a000fff0ff0000000000fff0ff0000000000fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 11 => 0xffaaffaaffaaffaaffaa0000ffaa000055555555555555555555ffff5555ffffffffffaaaaaaaaaaffffff00000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffff0fff0fff0fff0fff0fff0fff0fff0cccccccccccc0000cccccccccccc0000ffccffcc00000000ffccffcc00000000
  | 0, 12 => 0xaaaaaaaa55555555aaaaaaaa55555555aaaa8888aaaa8888aaaa0000aaaa00000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffcfcfcfc00000000fcfcfcfc00000000f00ff00ff00ff00ff00ff00ff00ff00fffffaa88ffffaa88ffff0000ffff0000f0c0f0c0f000f000f0c0f0c0f000f000fc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 13 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f000f000f000f0f0f000f000f000aaaaaaaa00000000aaaaaaaa00000000aaaa0000aaaa0000aaaa0000aaaa0000cccccccc88888888cccccccc88888888f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 0, 14 => 0xcccc3333cccc3333cccc3333cccc3333ffccff0000000000ffccff0000000000f0c0f000f0c0f000f0c0f000f0c0f000fafaaaaafafaaaaafafaaaaafafaaaaafc00fc00f000f000fc00fc00f000f000ffaaffaaffaaffaaffaaffaaffaaffaaffccaa88ffccaa88ffcc0000ffcc0000fa00fa00fa00fa00fa00fa00fa00fa00
  | 0, 15 => 0xfcccfcccfcccfcccfcccfcccfcccfccccccccccccccccccccccccccccccc0000ffff0f0f00000000ffff0f0f00000000fcccfccc00000000fcccfccc00000000ff00ff00aa00aa00ff00ff00aa00aa00ffffeeeeffffeeeeffffccccffffccccffffffaaffffffaaffffff00ffffff00ff00aa00ff00aa00ff000000ff000000
  | 1, 0 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff00ff00ff00ff00ff000000ff000000ffffffffaaaaaaaaffffffffaaaa0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffefeaaaafefeaaaafcfc0000fcfc0000ffffaa00ffffaa00ffffaa00ffffaa00
  | 1, 1 => 0xffcc0000ffcc0000ffcc0000ffcc0000ffccff88ffccff88ffccff00ffccff00ffffa8a8ffffa8a8ffff0000ffff000055555555aaaaaaaa55555555aaaaaaaaffffffffffffaaaaffffffffffff0000ffffafafffffafafffff0000ffff0000ffffff0000000000ffffff0000000000ffffffffffffffffaaaa0000aaaa0000
  | 1, 2 => 0x5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5afa00fa00f000f000fa00fa00f000f000fafaaaaafafaaaaafafa0000fafa0000ffffffff00000000ffff000000000000ffccff00ffccff00ffccff00ffccff00c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c300000000000000000000ffff0000fffff0f0a000f0f0a000f0f0a000f0f0a000
  | 1, 3 => 0xffffaaaaffffffffffff0000ffff0000fafaaaaa00000000fafaaaaa00000000999999999999999999999999999999996666666666666666666666666666666600ff00ff0fff0fff00ff00ff0fff0fffffffffff00000000ffffcccc00000000ffffffffa0a0a0a0ffffffffa0a0a0a0f0f0f0a0f0f0f0a0f0f0f000f0f0f000
  | 1, 4 => 0xffffffffccccccccffff0000cccc0000ffc0ffc000000000ffc0ffc000000000ffffffffaaaa0000ffffffffaaaa0000000f000fffffffff000f000fffffffffffffaaaaffffaaaaffffa000ffffa000ffff8888ffff8888ffff8888ffff8888fafafafafafafafafafafafafafafafacccccccc33333333cccccccc33333333
  | 1, 5 => 0xff0000ffff0000ffff0000ffff0000ffffffffffcccccccc000000000000000000005555ffffffff00005555ffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ffffaaaaaaaaaaaaffff000000000000ff00ff00ff00ff00ff00aa00ff00aa00f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0
  | 1, 6 => 0xaaaa5555aaaa5555aaaa5555aaaa5555fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfca8a8fcfca8a8fcfc0000fcfc0000fafa0000fafa0000fafa0000fafa0000ffffffaa00000000ffffff0000000000ffffaaaaeeeeaaaaffff0000cccc0000fffffafafffffafafffff0f0fffff0f0f0f0a0a0f0f0a0a0f0f00000f0f00000
  | 1, 7 => 0xffff2222ffff2222ffff2222ffff2222fafafafafafafafa0000000000000000ffffffff00000000ffffff0000000000cccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc00bbbbbbbbbbbbbbbb3333333333333333ffffffffffffffff5500550055005500ffccffccffccffcc0000000000000000
  | 1, 8 => 0xffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000ff44ff44ff44ff44ff44ff44ff44ff44ffffff00ff00ff00ffffff00ff00ff00dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffaaffaaffaaffaa0000000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 1, 9 => 0xffccffcc00000000ffccffccfcfcfcfcfcfcfcfc00000000000000000000ffff0000cccc0000ffff0000ccccffffffff0000f0f0ffffffff0000f0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffffffffffffff0f0f00000f0f0000fffffffffffffffff0f00000f0f00000ffffffffffffffff5555555555555555
  | 1, 10 => 0xa8a8a8a8a8a8a8a8000000000000000005050505ffffffff05050505fffffffff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffaaaaaaaa0000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000fffffffff000f000fffffffff000f000ffccffccffccffccffccff00ffccff00
  | 1, 11 => 0xffffffffffffffffffffff0000000000fcfcfcfcccccccccfcfcfcfccccccccc00000000000000000fff0fff0fff0fffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ddccddccddccddccddccddccddccddcc03030303ffffffff03030303fffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 1, 12 => 0xaaaaaaaaaaaaaaaa2222222222222222ffffffcc00000000ffffffcc00000000bbbbbbbbbbbbbbbb0000000000000000fefefefe00000000fefefefe00000000ffffffffffffffff3300330033003300cccccccccccccccccccc8888cccc88880000ffff0000ffff0000000000000000ffaaffaaaaaaaaaaff00ff0000000000
  | 1, 13 => 0xaaaaaaaaaaaaaaaaaa00aa000000000088888888888888888888000088880000ffff0505ffff0505ffff0505ffff0505cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaa00000000000000000000000000000000ccccccccccccccccffff0000ffff0000ffffccccffffcccc
  | 1, 14 => 0xfcfccccc00000000fcfccccc00000000bb00bb00bb00bb00bb00bb00bb00bb000000000000000000ffccffccffccffccaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffffffffffff3333ffff3333dddddddddddddddd5555555555555555ffffffffffffffff3030303030303030ffffffffffffffff3333333333333333
  | 1, 15 => 0xffffffffffffffffffff5555ffff5555fafaaaaafafaaaaaf0f00000f0f0000000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f00000000000000000aaaaaaaaaaaaaaaa0333033303330333033303330333033388888888888888880000000000000000
  | 2, 0 => 0x55550000555500005555000055550000ccccccccddddddddccccccccdddddddd000000005f5f5f5f000000005f5f5f5ff0f00000f0f00000f0f00000f0f00000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0faaafaaafaaafaaaf000f000f000f000ffffffffffffffffffffffff00000000ffffffffffffffffffff000000000000
  | 2, 1 => 0xc8c8c8c8c8c8c8c800000000000000000000000000000000fcfcfcfcfcfcfcfcffffffffaaaaaaaaffffffffa0a0a0a00f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f11111111111111111111111111111111aa88aa88aa88aa880000000000000000ffffffffffffffffccccccccccccccccffff5555ffff5555ffff5555ffff5555
  | 2, 2 => 0xffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafafafa0000fafa0000ffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff1111111111111111ffffffffffffffff3333333300000000
  | 2, 3 => 0xfffffcfc00000000fffffcfc00000000ff55ff5500000000ff55ff5500000000ecececececececececececececececec03030303030303030303030303030303ffffffffffffffffff000000ff000000cccccccccccccccccc00cc00cc00cc00f0faf0faf0faf0faf0faf0faf0faf0faffffffff00aa00aaffffffff00aa00aa
  | 2, 4 => 0xfcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88c8c8c8c888888888c8c8c8c888888888ffffaaaaffff0000ffffaaaaffff0000eeeecccceeeeccccaaaa0000aaaa0000ffffffffffffffff0033003300330033ccccccccccccccccc8c8c8c8c8c8c8c8fffffafa00000000fffffafa00000000
  | 2, 5 => 0xfffffff000000000fffffff000000000eeeeeeeeeeeeeeeeeeee0000eeee0000f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffffffff3333000033330000cccccccccccccccc4444444444444444ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 2, 6 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f0f0f0f000f000f000f000fcccfcccfcccfcccf000f000f000f000dddddddddddddddd00000000000000000000fafa0000fafa0000fafa0000fafafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0000000003333000033330000333300003333
  | 2, 7 => 0x3333000033330000ffff0000ffffcccccccccccccccc888800008888000000000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcffffffffffffffff4444444444444444eeeeeeeeeeeeeeee0000000000000000cccccccccccccccccccccccc88888888fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 2, 8 => 0xf0f0f0f0a000a000f0f0f0f0a000a000ffffffff55555555ffffffff5555555555555555000000005555555500000000ffffffff00000000ffffaaaa00000000ffffffff000f000fffffffff000f000f00000000000000003333ffff3333fffffffffffffffffffff000f000f000f000fffff0f0fffff0f0fffff0f0fffff0f0
  | 2, 9 => 0xffffffffffffffffffffffffffff0000aaaaaaaaaaaaaaaaaaaa0000000000000000000000000000ffffaaaaffffaaaa000000000000000000ff00ffffffffffffeeffee00000000ffeeffee00000000ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300cccccccccccccccccccc000000000000
  | 2, 10 => 0xffffffff03030303ffffffff03030303ffffffffffffffff5555555500000000fffff000fffff000fffff000fffff00055775577557755775577557755775577cccccccccccccccccc000000cc000000ffffccccffff0000ffffccccffff0000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0000ffff000000000000ffff00000000
  | 2, 11 => 0xaaaa0000aaaa0000000000000000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e000000000000000000000cccc0000ccccffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000
  | 2, 12 => 0xfffafffa00000000fffafffa000000000000000000000000ffffffffaaaaaaaa00000000fff0fff000000000fff0fff000000000000000000000aaaa0000aaaaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff55ff00ff55ff00ff55ff00ff55ffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffffff00000000ffff0000
  | 2, 13 => 0xf0f00000f0f00000f0f00000f0f33333333333333333333ffff3333ffff0000000000000000ffaaffaaffaaffaacfcfcfcfcfcfcfcf00000000000000000f0f0f000f0f0f000f0f0f000f0f0f0000fa00fa00fa00fa00fa00fa00fa00fa00ff00aa00ff00aa00ff00aa00ff00aaffccffccff00ff00ffccffccff00ff00
  | 2, 14 => 0xffffffffffffffff0505050505050505333322223333222233332222333322223f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fdddd0000dddd0000dddd0000dddd00000000000000000000ffffccccffffcccccccccc00cccccc00cccccc00cccccc00ffccffccffccffccffcc0000ffcc00000f0f0fff0f0f0fff0f0f0fff0f0f0fff
  | 2, 15 => 0x77777777777777777777777777777777ffff0303ffff0303ffff0303ffff0303ffff0000ffff3333ffff0000ffff333300000000000000008888888888888888fcfcfcfcfcfcfcfcfcfc0000fcfc0000ffffffff33333333ffffffff3333333333333333000000003333333300000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 3, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccc8c8ccccc8c8ccccc8c8ccccc8c8ffffffffffffffffffffccccffffccccf050f050f050f050f050f050f050f0500000ffff0000aaaa0000ffff0000aaaaffffffff0f0f0000ffffffff0f0f0000ffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 3, 1 => 0xffffffffffffe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0fff0f0f0fff0f0f0fff0f0f0ffcccccccccccccccccc00cc0000000000eecceecceecceecceecceecceecceeccff00ff00ff55ff55ff00ff00ff55ff55aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8afafafafafafafafafafafafafafafaf
  | 3, 2 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00f0f0f0f0f000f000f0f0f0f0f000f00003300ff003300ff003300ff003300ff00ff00ff00aa00aa00ff00ff00aa00aaffffffffffffffff222222222222222237373737373737373737373737373737ffffffffffffffffff00ff00ff00ff00eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 3, 3 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffffffffffffffff0000000033333333ffccccccffccccccff000000ff000000ffffffffffffffff5050505050505050ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 3, 4 => 0xaaaaaaaa00000000aaaaaaaadddddddd00000000dddddddd00000000fafafafaaaaaaaaafafafafaaaaaaaaa33337777333377773333777733337777aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a800003333ffffffff00003333ffffffff0000000000000000ffffffffccccccccffccffccccccccccffccffcccccccccc
  | 3, 5 => 0xfaf0faf000000000faf0faf0000000000000f0f00000f0f00000f0f00000f0f000000000fafafafa00000000fafafafa00330033003300330033003300330033ffffeeee00000000ffffeeee00000000aaaa0000ffffffffaaaa0000ffffffff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0caaaaaaaaffffffffaaaaaaaaffffffff
  | 3, 6 => 0xffff0033ffff0033ffff0033ffff0033ffffffffffffffff77777777777777773333333377777777333333337777777732323232323232323232323232323232cccccc88cccccc88cccccc88cccccc88fcfcccccfcfcccccf0f00000f0f0000000ff00ff00f000f000ff00ff00f000f0ffffffffaaaaa0a0ffffffffaaaaa0a0
  | 3, 7 => 0xfffffffffffffffff0f0f000f0f0f000ffffa0a0ffffa0a0ffffa0a0ffffa0a0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffff22222222ffffffff22222222fffcfffc00000000fffcfffc00000000ccccccccccccccccc0c00000c0c000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f00000f0f00000f0f00000f0f0000
  | 3, 8 => 0xffffffff00005555ffffffff00005555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55445544554455445544554455445544ccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ffcccc8888cccc88880000000000000000ccccccccc8c8c8c8ccccccccc8c8c8c8fcccfcccfcccfccc0000000000000000
  | 3, 9 => 0x5555ffff000000005555fffffff0fff0f0f0f0f0fff0fff0f0f0f0f0ccccccccffffffff0000000000000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff00000000000000000000000055555555000000005555555500000000ffffff0000000000ffffff00afafafafafafafaf0000000000000000
  | 3, 10 => 0x55555555ffffffff55555555ffffffffffffffffffffffff00ff000000ff0000f333f333f333f333f333f333f333f333ffffffff05050505ffffffff05050505aaaaaaaaaaaaaaaaaa88aa88aa88aa885f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5fcccccccc888888880000000000000000cccccccccc88cc88cccccccccc88cc88
  | 3, 11 => 0x330033ffffffff00330033ffffffffffffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000faaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffff80808080ffffffff80808080ffffffffffffffff0055005500550055ffffffff00000000fafafafa00000000ffffffffaaaaaaaaffff0000aaaa0000
  | 3, 12 => 0xfafafafafafafafaccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000ff00ff0000000000ffffffff00000000fff0fff000000000ffffffff00000000fcfcfcfc00000000000000ffffffffff000000ffffffffff
  | 3, 13 => 0xc8c88888c8c88888c8c88888c8c88888ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffccffccccccccccff00ff0000000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000aaaaaaaaaaaaaaaaaa000000aa000000000000000000000000ffffff00ffffff
  | 3, 14 => 0x33333333222222223333333322222222ffffffffffffffff5555000055550000ffcccccc00000000ffcccccc00000000aabbaabbaabbaabbaabbaabbaabbaabbaaaaaaaaaaaaaaaaa000a000a000a000f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffffffffffff0000555500005555
  | 3, 15 => 0xffffccccccccccccffffcccccccccccc54545454545454545454545454545454ffffcc0000000000ffffcc0000000000ffffffffffffffff000000005555555500000000ffffaaaa00000000ffffaaaacccc888888888888cccc888888888888ff88ff88ff88ff88ff88ff88ff88ff8800000000000000005555ffff5555ffff
  | 4, 0 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff555500000000333333330000000033333333aaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0
  | 4, 1 => 0xfffffffffffffffffffff000fffff0005f5f5f5f000000005f5f5f5f00000000eeeeaaaaeeeeaaaacccc0000cccc0000ff0fff00ff0fff00ff0fff00ff0fff000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffcf0fcf000000000fcf0fcf0000000000000000000ff00ff0000000000ff00ffabababababababababababababababab
  | 4, 2 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8f8f8f8f800000000f8f8f8f80000000000550055005500550055005500550055a0a0a0a0ffffffffa0a0a0a0ffffffffffffff00ffff0000ffffff00ffff0000ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc000000000000000000f0fffff0f0fffffffffffffffffffff0303030303030303
  | 4, 3 => 0xff03ff03ff03ff03ff03ff03ff03ff03aaaaaaaaaaaaaaaaa0a00000a0a000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffffffffffffff0000333300003333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50000000000000000eeeeeeeeeeeeeeeeffff0000ffff0000ffffaaaaffffaaaa
  | 4, 4 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00fffffffffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c033333333ffffffff33333333ffffffffff00ff00ff0fff0fff00ff00ff0fff0f57575757575757575757575757575757
  | 4, 5 => 0xaaaaaaaaaaaaaaaa8888000088880000ffffccccccccccccffff000000000000ccccccccccccccccc000c000c000c000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffffffffffffffffffff00ffffff00000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 4, 6 => 0xeeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000aaaaaaaaaaaaaaaa8888888888888888ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffff00000000ffffffff00aa00aa00aa00aa00aa00aa00aa00aaff05ff05ff05ff05ff05ff05ff05ff05
  | 4, 7 => 0x5555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00
  | 4, 8 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff000000faaafaaafaaafaaafaaafaaafaaafaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 4, 9 => 0xffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeee
  | 4, 10 => 0xffffffffaa00aa00ffffffffaa00aa00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffcc000000000000000000000000fffffffffffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 4, 11 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefecc88cc88cc88cc88cc88cc88cc88cc88
  | 4, 12 => 0xffffffffffffffffffaaffaaffaaffaaf0f0f0f0f0f00000f0f0f0f0f0f00000a0a0a0a000000000a0a0a0a000000000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00fffff0f0ffff0000fffff0f0ffff0000
  | 4, 13 => 0xf000f000f000f000f000f000f000f0fafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaaffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafa
  | 4, 14 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0fffff0f000000000fffff0f000000000aaaa8888aaaa8888aaaa8888aaaa8888eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00cc
  | 4, 15 => 0xffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff008888888800000000888888880000000080808080808080808080808080808080
  | 5, 0 => 0xff000000ff000000ff000000ff0000ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccffffffffffffffffaa00aa00aa00aa00000000000000000000ff00ff00ff00ffffffffffffffffff8888888888888888ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaa00000000
  | 5, 1 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeec0c0c0c000000000c0c0c0c000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffcc00ffffcc00ffffcc00ffffcc00
  | 5, 2 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfaf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888
  | 5, 3 => 0xffffffffffffffffffffffffccccccccfffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffc0c0c0c0ffffffffc0c0c0c0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x1d00c020700050281b0680500140e0440d0140b5028190600500141700c020580050540300801001412044020140b5050030081300141200c0d0140b5038110080c02d41000c0203c005038030340c02d40a02406014005020070180500140400c02004005
  | 6, 0, 0 => 0xc0080240601400604803008050bc00602003008000b82260382d00c020002c60380a0ac020a80060380a00c020a40060482800c0d0140060382800c0d0142060382700c0d0140060380309802094226038080082400022603803034050000b606c1a0140008c2260841d00c0201400602803008050801f60780a00c06014006
  | 6, 0, 1 => 0x10030083c0003e60382800c0d0002c60203d0080500022602802014000c41f6010030083c0003b602803008000b01f6038030080502c3a602009014000e42260380a00c020143860380a00c020143760383600c020140060383500c020140060540a00c020140060d00a00c020580060cc030c8020140060382d00805000316
  | 6, 0, 2 => 0x380a00c020142060402800c020140060a0080641801400603803034050bc006038080080511c2260380a00c460140060380800c460942260380800c051142260381700c020140060384400c02014006038030080508043602042024060140061040a06c020140060380a00c020144060fc030080502c1f60382803405000316
  | 6, 0, 3 => 0x2051060050002260201b068050004d6038031404f0dc2260281900c020140060280313802014006048280440201400602019060050004d603802014000c443602003014001302260380a00c4b014006038081182a1282260201b014001242260a00806c1a0140060384800c0200400603803008000b04360480a00c02014006
  | 6, 0, 4 => 0x20580082a1282260100a00c020140060482800c050005c60380a008050003160200316c050002260380a1681801400607403008590003e60285800c0201400603808118571582260380a00c020002c60383f00c020300b61542800c020140060385400c020140060380800c0207000614c03008160003e60205201805000226
  | 6, 0, 5 => 0x20091a005000226020030080519c2260383f00c020146660380a00c0d014006038081800203c0060382800c0500065602803190020140060380818c050002260386200c020144a60201b18405000226038081804f0dc2260380817c020145760383f00c020145e61740800c02014006024060140008c2260383f00c020140b6
  | 6, 0, 6 => 0x380a1c8020145760387100c02014006038081c06f1b822602803014001701f60201b068050003e61b40a00c020146b60201b1b005000226020031a0691ac22602019060050003e6038030340c1a822603808044020140b6038280440d0140060380a00c020144a60380a00c021a40060383600c020002c60205800857158226
  | 6, 0, 7 => 0xa008024060140060388000c020140b60380a00c020802c60380a00c7f0080060a01d00c021f80061f42800c050005c6020031f0020942260380a1ec020140060387a00c02004006038791e0020140060380800c0203c3760380300877000226020761d405000226038031d0020140b60380a00c021bc0060207301805000226
  | 6, 0, 8 => 0x380a00c1a0140060201b0680508022604803008050008860380800c0021c2260382d00c0221856603808214020144060380a04402014006038030140017043602009018050004d62100a00c020140060fc1200c020140b60380320c05000226208030080500022602019060050802260380a008050803160380320402014006
  | 6, 0, 9 => 0x74030087e0002260380a00c050005c60383f00c0202c2c60388d00c020143760380800c460dc22602019060000b022602003008052302260380a00c0204c0060380a008000b03160482800c02030006038110080c1a82260382700c0203000622c1400c020140060a003034050001f60388a00c050005c62240a00c02014006
  | 6, 0, 10 => 0x382d00c0203000603803254020140060209400c021f80060380a24c020140060380800c920002260380a1c002014006074030081603c00604803008050009160380801c020140060382800c900140060cc09008050002260201b068000b02260383f0080502c3160482800c020140060388f0082a1282260380a23802014006
  | 6, 0, 11 => 0xa01d024020140060c00806c1a014006020060140026c22602009018050003e60380a024020140062680800c0203c0060c0080641801400603803034050008860100800c0203c0062640a00c020140060383f00c0d0140b60380a00c9801400600c020140010c1f60380800c0525c22602096018050002260388f00857158226
  | 6, 0, 12 => 0x2940a00c020140060382800c740146e60201801400290226020030c868014006038a300c02014006038a200c0203c0060380a00ca10146e602003008a000022602803008050001f6020031900203c00627c03008050001f60a003278020140060380800c022742260382800c0d0300060380800c02270226020031904f0dc226
  | 6, 0, 13 => 0x38ac00c020140b60482800c0201420602009018050802260482700c0201400604803008050000b60380a00c050805c61f42800c02014006048030080503c0062acaa00c02014006038082a4020140b60380a00c0221856603803034050009160382800ca8014006020a700c02058006020a6060050002260382800c0d014006
  | 6, 0, 14 => 0x482800c020002c60207b008691ac22602009018000b02260380a180020140060380a00c000b05c60380a00c02030006038032d402014006038032d06f1b82262cc0a00c02014006038b200c020140060383f044020140b6038b100cb0014006038af008050002262103f00c020140b614c0300816000ae60a00300805000ad6
  | 6, 0, 15 => 0x3803008052dc226020521a005000226020031386f1b8226064180140008c226038030340503c0060383f00c0502c5c60380a00cb613c0062b02800c020146b60380a00c6801400604828008050003160382d00c0201420603828044020300060380a01400170316
  | 7, 0, 0 => 0x2f4280200300805001c0e020020142f000317020031900201420089c0e02003030001702270380800c022f000089c0e02003008bb00022702003008050008807dc0e02003184050002270380800c02014002e9c30038032d0020140070380800c02014202e5c0e2002800c020140070380300805000232e1c0e0a01d00c02014207038031fc2600800089c890200300805000227
  | 7, 0, 1 => 0x38081c00201400135c0e0fc03008050000b70c00e0200311805001c0e0205a060000b02270380800c460144a089c0e02060014001702270380800c0230cc2089c120200303405000227038030080500023305c0e02003008c000022704803008050f000089c0e02003034050802270205800c020002c089c990a00800c02014007038bf00c0201400089c0e00cb400805000be7
  | 7, 0, 2 => 0x380800cc601400089c0e020c500805080227038280200900805001c0800c022185607c2270380800c020802c0f9c0402003008000b02270383f044020146a089c0e00c020300008c2270380800c7f008000f9c0e0fc2700c02014007020580080500031089cc40201b008050002270380824c0201400135c0e0207b008050003e703808008000b031089c0e0b40300805000567
  | 7, 0, 3 => 0x38600080500023089c0e020030606f000227038081800201400339c0e00c02014003342270c0120200300805001ccc00c020140008c227020cb06c0201400089c0e0200301400170ca70380800c02324000b1c0e02003008c80802c70380a0500300805001c3f0482800c020140070380800c021a420089c0e00c000b05c08c2270383f0a00300805081cc70200300805000227
  | 7, 0, 4 => 0x380800805320200c5c300380800c4b0140070200300805000d6089c0e014001703108c2270380800c0201425089c9902003008050004d70380800cd501400089c0800c020140007cd470380800805080310f9cd3224d2008050002273440800c0601400089c0402002014000c422703808340020140f001c0800c020140033c2270380800c050005c089c0e0200300805080be7
  | 7, 0, 5 => 0x200300805000d9089c300383300c020140070383f00c020140b089c0e0cc0300869000227038080240201400135c0e00cb613c0008c2270c0080640300805001c0e02003360050002270380800cb613c00339c0e00c680140008c2270380800c020143735dc3002003138020140070380a00c0201401001cab0380a00c0201400703808008c9014000c5c0e02803008050006b7
  | 7, 0, 6 => 0x380829c0300805001c0e0200338002014007038080641801400089c0e37c0800c02014007020033780205800089c2802003008050001f70384800c020f000135c2807403008050006b70380800c0201400375c0e02011008050003e70380800c02370db089c0e020031b0050002270382807403008000b1c0800c4e00805000be70380800c0236820089c03140020140007c227
  | 7, 0, 7 => 0x2240800c02014000f9ce602003008050002270380800c020002c395c0e02003034000b02270380800c1a014000f9c0e0a01d008050003170382b23c020a800089c0800ce4008050002270380800c020002c38dc0e0280800c020142070380800c0238800089c0e00c020142008ce170382802003284051b9c0800c050805c07c227038032d0021bc00089c0800c64008000b0227
  | 7, 0, 8 => 0x38080340500031089c0e0200300805000ef70380806c1a01400089c0800c02014002441f70380800c02014003b9c0e3b40300805000227020640080500031089c0e020033b0003ac2270380804402014003a9c0e0fc030146a17022702003008053a40007dc0e3a00800c02014007038d3348050005c089c0e028032d8020140070380800c020002c39dc8402003008050000b7
  | 7, 0, 9 => 0x380800c020002c2f9c0e0200300805000f270380800c021bc20089c300205800c020140070205800c020144a089cab07403008050004d70380800c021282c089c0e0202b0a80017022701003008050f000089c0e14c03014001702270380800c020002c3c5c6d0cc03008051ac2270383f0a003008000b1c03008050802307c227078030180500023089c0800c02000f00b01f7
  | 7, 0, 10 => 0x2640800c0201400089c0e02003008053d0227038080080512831089c0e020021a4000c42272640800c6801400089c0e02003014001703b70c00e0205a06005001c0e0fc28008050003172f40800c0201400089c0e0a00800c02218567038f302003008000b1c0800c020140007cb870380800ca10146e135c0e020020002c0c43e70388f00c02014000f9c0e0280300805000437
  | 7, 0, 11 => 0x380800c05000fa171c0800c020140007cc1703803034050006a089c0e02003008003e42270c00e00c050005c08dc0e0200300886158f870200300805000a4089c0800cf7008050002270d00800c160005c089c0e02002014000c4be70380800c0503c00171c300100800c0201400703808008f60002c089c0e0ac020a80008c227038083d40300805001ca502003008050004d7
  | 7, 0, 12 => 0x20030080c0001f089c0e00cb4014001b82271b40800c021ac2c089c08074030c802014007038ff0200300805081c0e02003008fe0140071040806c1a01400089c0e02003014371702270380800c05000c8171c0e00c020140008c3b70200300805000fd089c0e020030146e3f022702003138021bc00089c0e02803008050006e70380800cfb01400089c082980300805000227
  | 7, 0, 13 => 0x380300805000fa08dc0800c02014004142270380800c050005c3a9c0e020031fc46000227038030090401400245c0e0280800c020002c70380800d0301400089c0e020030090201400703803008000b023385c0e02003008861584d7020030002c1701f089c3400c020580008c2274043300c0201400089c0e0210000c050005c7038030080503c0008dc0800c0901805000227
  | 7, 0, 14 => 0x3802014000c423385c08014001703107c227038081ec0201420089c0e00c020143708c2270380300805000c808dc0e020030090903c007038270200301400171c0e420030080541c2270380800c0201437339c0e00c0d0143c000227038b10280300805001c08180020140007c2271b408008051ac31089c0e02003009060002270380800c050000b171c1e020031a005000227
  | 7, 0, 15 => 0x380800d0e00805001c0800c680140007c2270383f0a00303405001c0e00c020140002c2370c00800c6400805001c1e02009018050002270380300805000233a9d0d0200300805000227038081c80215c2c089c03008000b02307c2270380800c050010c089c0e020030085642c2270380800c7f00820089c0e02003008051290a70380a02002014000c5c0e0a00800c050805c7
  | 7, 1, 0 => 0x380800c0201400445c0e02070008050003e70400800c0201400089c02014000c42307c227038031400201400135c0e0fc0800c020140b70380800c0201400441c0800c68014160002270380800c021bc0043dc0e09c0300805000237038d30207f00800089c0e020030080f0a80070c00e0200303405001c0e14c0300805000ae7020032d84f0001f089c0800c020140007c227
  | 7, 1, 1 => 0x380800c050805c135c0800c4e014001b82270380800d1600805001c0e020021bc000c42270383f00c020142f001c0e00c020146a0e8227038331ec0201400089d1502003008160002270380800d1400113089c000380a00c020142061040806c050005c089c0e02003448050002270380824c02014000f9c0e23c020140015c2270380800ca10146e089c0e0a00300805080237
  | 7, 1, 2 => 0x384800c020f0000edc0e0200346c050005c7038080ac0246800089c120201100805000227038084640500031089d1802002014000c42271041b0080500023089c9902003008050003e7038080440201420089c0e020030080545c0b71b4080240201400089c340200300816000ae70380800c3201400171c300380800c020144a70c00e0200300869001c0e02803008050006a7
  | 7, 1, 3 => 0x380802402014000f9c0800c1b1a00500022747c0800c0201400089c3f00c020146a07c22734cd2008050001f089c8902003008050802270380a00c020143c001c0e00c32008050002370211e00c0201420089c0e020030091d1582270388f00c0200056089c0e0200300805080f070380800c0221856089c0e02003068050802270380800c4f0011c089c0e00c020142008c4d7
  | 7, 1, 4 => 0x38032d0050005c089c0e02003008050012270202b0082a0001f089c5300c020140007c2270c06d02003008051adc6d02003008691ac2270388f00c4601400089c0e120030083c0003e7038501800201400089c0e020031a005000d4703828020030002c171c0e02803008050005c7038081ec020002c089c0e0a00800c020300070380800c0248400089d200200300805000227
  | 7, 1, 5 => 0x224080081801400089c0e02003008054982270380800c0249400089c0800c020140007c3b703808008200b031089c0e23c0300805080227038080ac0300837089c0e0a00801400170317404280740300805001d2407403008050002270c00800c050005c07dc5300c02014160002270380800c020140048dc080240201805000227038280206000805001c890200312c05000227
  | 7, 1, 6 => 0x200300805000fa07dc0e020030002c1704d70c003008050002307dc0e0a00800cb613c0070380800c020002c4adc0800c020140f0001f70380800c0203000135c0e0a00800c680140070000e02803008000b180e00cb61404f0002270380a00c0201400159c0e02003008050012a70382800c020002c08dd2900c02014004a02271540800c0201400089c0e00c020140049c227
  | 7, 1, 7 => 0x380800c024b805001c0e00c460140008c22703828020034b405001c0e02003284051b83e70c00e020030086f001c0800c020143707c227074030080516400089c0800c02014003201f70000e02802014000c580e02060008050004d70480800c050005c089c0e020034b0050002270380800c050805c089c0e0a002014000c42372ac1d00c02014000f9c30038081c802014577
  | 7, 1, 8 => 0x380800c02014204d1c0e00c02014004cc22703803008000b023135c0800c020140007cea70380800c0201400245c0e0a003410180140072940800c02014000f9c0002019060050002260380800d324c405001c0840003008050001f7038030083c00130089c0e020030086f000be7038080140017031135d2f0200300805000227038210200300805001c0e02011008000b0227
  | 7, 1, 9 => 0x20034e00601400089c2702003008050001f71b40800c0201537089c0800c4e01400170227048030080500023089c0e020031a0050004d72240800c020002c089c0e020034c9360140070000e0fc030080502d80e2d07000805000227038030080508023089c0e02003008003c02c70380800c024d405001c0e02003068000b02270380800c0201420339c0800c020140002c1f7
  | 7, 1, 10 => 0x806c1a0140008980e00c4b0140008c2270380800c050005c4e9c0e02002014003c0317038080680500031089c0e008050003108c4d70380800c02000ba0b1c0e02003009390002270383300c050005c089c2802003008050801f7078280200301805001c0806403014001702270380a00c0221805001c0e02093008001582270380800cb613c00135c0e0a0082a402014007
  | 7, 1, 11 => 0x64030080500023089c0e23c03008000b02270380a0740300805001c0e00c024100503c00750003410050001f089c0e02003008050013f700c4e0080500023089c0e02003008050013e7020931d80201400089c0e020600144f0002270380800c02218560f9c0800c02014004f422703808008050013c089c0e02003008050013b7038bf00c020002c089c8902002014000c4227
  | 7, 1, 12 => 0x5180800c0201545089c0e0200301400194227510280200300805001d4302003008050002270380800c0201400509c0e00c020140008d3a70c00e0207b00805001c340380a00c02014007038081ec021a400089c0e020030142f0005c70380800c021bc6e089c0e0209300805080227038280202b0082a001c5823c03008050002270380800c0250405081c0e0207000805080227
  | 7, 1, 13 => 0x380800c000b05c089c0e02003008053c8207020030c8020140007dc0e5340800c020140070380832c1801400089c0e02003008050014c70214b00c0201400089c0e0214a008005242270380800c0203000089c0800c020142007c4d70388f0080500031089c1e02003018050004d70c00e02003008200b1c0e02003008055200070380800d4701400089c300380800c7f008007
  | 7, 1, 14 => 0x380314002014000f9c9902003008050802270380800c02014202b9c340a00800c020580070c00e02002014200c5c0e020b61804f0002270380800c0254400089c0e0a0030080500150703803009040140002dd4f0a01d00c020140070383f00c020146a135c0e2b02800c020140070205800c050005c089c0e34cd2008050004d73300800c0201400089c0e02003008050014e7
  | 7, 1, 15 => 0x382802003008050ddc0e02003008000b0ce70380800c0201553001c0e0202b0082a0004d70385300c0201400135d5207403008050002270382800c0241005081c0e02803008050002c7038031400201437089c0e020050005c0c4227038080440d01400089c0e044020143c0002270382700c0241005001c0800d1b008050001f70383f0280300805001c081387000805000227
  | 7, 2, 0 => 0x215800c0201400089d5702003008050002270380800c0201400559c0e02003324050005c70380800c6801400089c0e02003014c80805c7038080ac020a8002e1c5800c020140008c227038080240201420089c6d0207b008051ac227038790280300805001c0e00c020002c08c2270380800c050805c0f9c0e55403410050002270100800c050005c089c0e0200300805550227
  | 7, 2, 1 => 0x38082a80300805001c0e008050003108c22700cb4008050001f089c120a003008050002270c00e0201100805001c0e02002014000c4ce70384800c020f020089c0e168180140008c22703808578020155d089c0e02003570050002270383f0a01100805001c0e02003008050015b72640800c0601400089c0e020032d84f0002270a00800c020002c07dc0e5680300800564227
  | 7, 2, 2 => 0xc0890200300805001c0e5842800c050005c703803008053202008dc0e02009018050002270382800c0203405001c300380800c1a0140070380800c0201420385c2802002014000c41f703803284b40146e089c0e020034b4050002270380300805080230f9c0e0fc030080c1a8227010030080500023089c3402003008160004d702003008050001f581c0e00c020140008d5f7
  | 7, 2, 3 => 0x780800c0601400089c0e0a00800c0201440702003008000b01f135d660380800c02014007020030080500165089c0e0a01d00c050005c70380800c0201400591c0e0200358c05000227038085880201400089c0e02093008000b02270380800c0201438135c0e02003008050dc4d70380800c02504000b1c0e02070008000b022702003118050001f089c0e0482800c02014007
  | 7, 2, 4 => 0x2640800c020002c089c0e02003008000b0ae70c00e020020002c0c5c0e02003014005ac2270c00e23c0300805001c0e23c030080512822703808008050016a089c1e0cc0300805000227038080080500169089c085a01b00805000227104280201b00805001c0800c64014001702272ac1d00c0201420089c0859c0300805000227404082500300805001c0800c020142007c227
  | 7, 2, 5 => 0x380800805000312b9c03190020140008c2270380800c000b05c0f9c0e02003014005c0227020031900201400339c0e00d04014005bc2270380800c02014005b9c0e0216d00c020140070382800c02410000b1c0e020030080c0003e70380800c0201488081ca502003008050802270200312c050001f089c0e02003014001716c702002014000c41f135c0e1200a00c02014007
  | 7, 2, 6 => 0x382800904014000c5c0800ca1138051b8227038030097401420089c0e5cc0800c020140070380818002014000f9c3300c020140007c227038030340500023089d4402003008050002270394000d0401400135c0e020030144a1702270380800c690005c089c0e02009008000b02270380800c025c8000f9c0e0fc2800c050005c7038085c40300805001c9902002014000c4227
  | 7, 2, 7 => 0x380800d7b00805001c0e00c020002c08c3e75e80800c0200179089d4f07403008050002270380800d7801400089c0e02003008050017770380800c0200176089c0e020032d8005d42270380801400170310f9c0e020030080c000ea7038081800201437089c0e020931d4050002271040806c0201400135c3300c02014160002270380800c050005c2f9c0800c020140007d3a7
  | 7, 2, 8 => 0x397e00c0201400089c0e0200300805080d470380300805000232f9c48010030083c00022702003008050bc0007dc0e5f403008050002270380800c020140b15dc0e020032d84f0003e70380800c02014005f1c0e020031a0050003e7038030080512823089c0e120020f0000c4227038030086900023089c0e02003008000b0e170d00800c0205800089c0e020030080503c007
  | 7, 2, 9 => 0x380800c020002c441c0e02003008050000b72ac1d00c020002c089c0e0a00800c4601400702003008000b01f089c6d020030146b170227038080080500031385c0800c7f1f0020002276080800c050005c089d8102003008050002270380800d8001400089c0e020032d84f0dc2270380800c0201437089c0e008050003108c3e70380800c0201400321c0e02003008865fc227
  | 7, 2, 10 => 0x205a060050001f089c0e6140800c0203c0070cc0306c0201400089c0e02003610050002270380800c02218564e9c0e00c50008050802270380800c0201400179c0e02003008050812a70380800cb60080f001c0e020032846e0b022722c0e0280300805001c0e0280800c050005c71f40800c050005c089c0e00c020140060c227264081480201400089c0e00c050005c08ce17
  | 7, 2, 11 => 0x48280200300805001c0e0cc0300805000d47038032d00201400135c0e02003008002202c71b403008051ac23089ca502003008000b0227038086280201400089c1e0380a00c02014007038280200300805081cab07402014000c42270380800c0201589089c300380824c0201400702002014000c41f089c0e020030158861c2270c00e0207000805001c0e0200300986000227
  | 7, 2, 12 => 0x53c082500300805001c0e02003008050018f70380800c0263856089c0800c02324050001f70380800c02014203e1c0e0280300805000237038081c80515c5c089c0800c02014c80801f70380800d8d01400089c03014001702307c2270380800c020158c001c0e020a10146e0c422702003008050801f0f9c1e02003018050003e70380800c0262c56089c0e0207000805000be7
  | 7, 2, 13 => 0x380a00c020140007dc3414c0300816000227078280740300805001c302640800c020140070380800c0200192089c0e020031bc001702270380800c4601400135c0e02003008051002270380800c02014e9081c0e0200201400220317294080080500031089c0e0fc03008051a83e7038d334802014000f9c0e0219111805000227038280200312c05001c0e0200300990158227
  | 7, 2, 14 => 0x380800d9701400089c0e1c8020145708c2270380800c0500196089c0e02002014006542270380a00c0201416001c0e0202b0082a0003e70a0080640300805001c0e02803008b00140070385300c02014000f9c0e02003008203c02c70380800c46014002e1c0e02002014006502270380800c020140064dc0e0a003034050002270a00800c4e00805001c0e0200300805080917
  | 7, 2, 15 => 0xc00e120030083c001c0800c06014006682270a01d00c020140007dc0e0a003008050003a70380800c02014202e1c0e02002218560c42270380800c020002c351c0e00c021bc0008c227020036640601400089c3003808024020140070380800c0201400199c0e028030080513c0070480800c0201400135c0e0fc03008051a8ea7039240a00300805001c0e0200366005000227
  | 7, 3, 0 => 0x380800c0201420305c0800c0d0140007c2270380800c02164000f9da10380800c02014007021a000c0205800089c0800c4e008050004d7038080080500031351c0e0219f060050002270d00800c02058000f9c2807403008050580070380800c0201400679c0e02003674020140070380800c4b01400135c0e02003008050019c70380800c02014204edc0e66c0800c020140b7
  | 7, 3, 1 => 0x380800c7f0005c089c0e020030080069022702003008000b01f0f9c12020030080c0002270a0081600300805001c0e0280306c02014007038081c0021bc00089c0e020030080c080227038081ec050005c089c0e020030080568c2270382802003008000b1c0e02003008050dc3e70200300805001a2089c0e0cc03008050004d703803140020002c089c0806403008050004d7
  | 7, 3, 2 => 0x2003008050001f2f9c0e02003008e90002c70382802002014000c5c0e020600080508022702003008056a1a7089c0e02003008000b0f8702003009a601400089c0800da5008051ac2270c0ab0740300805001c0e0a008168180140070380800c7f00825089c0800c020144a07c22702003008690001f089c0e14002014000c42270fc2800c020140007dc0e020030802c170227
  | 7, 3, 3 => 0x207600c0201400089c0e02003284051b8be70382800c050005c08dc0e020020a8006b02270a01d00c1b00805001c0e02003008000b09170387b0080500023089dab02003008050002270380800c4601400089c0e020050805c0c42270200300805001aa089c040a00800c020140070380800c05001a9089c08008050003107c3e70c00e02003284051b9c081440300805000227
  | 7, 3, 4 => 0x380800c026cc00089c0e02003008050815670380800c6801420089c0e02003009b20140070380800805001b1089db00200300805000227020036bc0201400089c0e02002014e9000317268280200300805001c000380a00c050005c60382800c02014006b9c0e00c020802c08c2270c0a50200300805001c0800c02014006b4227038031fc0200023089c0e02002014000c4f87
  | 7, 3, 5 => 0x380800c02014006d9c410201b008050003e7038081681801400135c0e008050803108c227000120a0030080500180e02002000f00b03170380800c020002c2e1c0e02003008006d42270480800c0201400089c0002009018050002261b40800c3200805001c0e02002014000c49170205800c0201400135c0e50003410050003e70380800cb613c20089c0e02003008006d0227
  | 7, 3, 6 => 0x380800805000312e1c03008050002307ce17021bb00c0201400089c0402003008050004d70c00e0200300886159c0e020032d8460002270380800c02015ba001c0e02803348020140070380800c4b01400089c0e0285a00c020140070380800c9001400089c0e02003014006e42270396100c05001b8089c0e0201101400170227039b700c0201400089c081600300805000b87
  | 7, 3, 7 => 0x380800c021a400351c0e02003009bf014007039be0a00300805001c0e02803008050005770201900c0201400089c0e0cc031a0050002272240800c050005c089c0319050008050002270380800c026f456089c0e02003014003c05c7020031380201400089c0800c1b008690002270380800c020002c305dbc0200300805000227038030140017023135c0a02003008050001f7
  | 7, 3, 8 => 0x38080ac460a800089c0e00c02014003c0237038030680500023089c0e2882800c02014007038d200805001c3089c081c8020145707c2270380800c0203000709c0e02003009c10002270380800c7f00800701c0e0a00800c0d014007038080080500031305c0800c32008060140070780800c0601420089c0e044020140008c227074030080500137089c280200319002014007
  | 7, 3, 9 => 0x37c890200300805001c0e020032846f1b822771c0800c0201400089c0e02003009c61582270380800c0203c00159c0e0200300805714227038080002c17031089c0e02003009c40002270c00e00c5000805001c0e23c03014001702270fc1200c020146a089c8900c020140008c227020030086f0001f089c0e02002030000c4227038d33480201420089c0e02060008000b0227
  | 7, 3, 10 => 0x380800dcc00805001c0800c020140007dcb71b40800c020146b351c0e020031a0000b02270c00e0200301420171c0800c020146b728227020031900201400135c0e34cd212c05000227038080ac020a820089c0e0a003410050006e70385300c0201420089c0800c0201400724227038032d002014000f9c0e0200301400171c87038280200300805129c0e0a00800c021a4007
  | 7, 3, 11 => 0x38080ac025c800089c0e0200300869001d170380800c0274000089c0800c020140073c2270380a00c0241005001c0e008000b03108c2270380800c46014000f9c0873803018050002270380800c02014200edc0816003008050002274a42800c020140007dcab020031a0050002270380800c0d01400135c0800c020140007dcd7020031a0050006b089c0e02003008000b0227
  | 7, 3, 12 => 0x480800c02014000f9c0e0200301400170ce70387a0280300805001c0e02003008051284d70380800c021a400135dd402003008050002270380800c0201401001c0402003008050002270380800c02014fa081c3003803008050802370d00800c0205820089c0e020b613c000c42270380800c020140f081c0e020030080574c2270380800ca1015d2089c0e02068014000c4227
  | 7, 3, 13 => 0x2003008200b01f089c0e34c0a00c020140070780800c060002c089c0800c7f0080007c2270380800c4b014000f9c0e0210000c020142070a00800c050005c07dc081ec020140007c2270380800c020144a2e1c9a0200300805000227038080080500031759c0e02003008053202071b42802003008051adc0e0fc0300805000887038030140017023089c0e0200375402000227
  | 7, 3, 14 => 0x383f00c021a82c089c0e0200361005080227038d3348020002c089c0819060008050002270200313802014000f9c0e0200300805001da7038030080500023339c0800dd900805000227038087600300805001c120200300805000ea70380800c020140b081c0e0200300805080ea70380800c0d03000089c6d020030080575c2270207b0080505800089c080740900805000227
  | 7, 3, 15 => 0x38081c0050005c089c0800c020140077c2277780800c0201400089c2800c020140008c1f70380806005001dd089c6d02003008057702270380a00c0206005001c08008050803107c227078080180500031089c0e0cc03008050003e70201900c02014000f9ddb0200300805000227020032780201400089c0e5842800c020140070380800c7501400089c0e09c0800c02014207
  | 7, 4, 0 => 0xc00e020030002c171c0878803008050002270202b160020a800089c0800de1008050002270200300805001e0089c0e0a00800c021bc0070383f008051a831089c300380800c020300070000a00c020140007d80e14c03008000b02271b40800c020146b135c0e0209301400170227038032d01801400089c0e0fc2800c0203000703828020720080515dc0e02003504050005c7
  | 7, 4, 1 => 0xe0a003034050018410201b008050802270380800c0d01400089c0e020031d0051b8227038530080500031089c0e02003008000b03b70380a00c020142a001c3003808180020140070380800de700805001c0800cb61904f000227020031900201400089c0e500034100508022702003009e6001e5089c0e00c020140079022702003014001701f135d010200378c02014007
  | 7, 4, 2 => 0xc00e00c020002c08dc0e07403008050009170380800c0203c000b1c410380a00c020140072640800c050005c089deb02003014007a82270380800c050005c2b9c0e0200300805001e97038081180500057089c3003808014001703170380800c020140039dc0e02003008050004370380800c02014007a1c08044020140007c22703803009410140008dc0e1c0020140008c227
  | 7, 4, 3 => 0x100800c02014000edc300380800c680140070380800c681a400089c0e0200300805000f170383f0a00300805001c0e020c5008050002270380800dec00805001c0800c02014003c01f702003068050001f089c0e020720080515c4d70380800c3200805081c0e02003008003e82c70382800d0401400171c0e0207b00805000d4700c020140008c1f135c0e02002014000c43b7
  | 7, 4, 4 => 0x380800df2015f1089c0e0a00800c021f800703808024050005c089c3402002058000c42270380800c02014007c1c0e020030086f0004d70380800c027bc00089c0e020020140f0003170380800ca801400089c0e02003008370b0227038087b805001ed089c0e02003008003202c70c00e020032d84f001c0e02003008051282270380800c021a400089c0816003008050003e7
  | 7, 4, 5 => 0x1b40e0280300805001c087d403008050002270380800c02015f4089c0e02803008050003170384800c3c0005c089c0e3cc0800c020140070380840003008000b1c0e0200300805001f370380800805000fa0c5c0e0200346c020142070380a00c7800805001c9900c020140008c2270380300805000232b9c3003802014000c42370380816818014000f9c0e02003008050819c7
  | 7, 4, 6 => 0x38090080500023089c8f00c020140007c2270380800c050005c385c0e02100008050003170382702003008000b1c0e020720080515cc17038280207b00805001c0e0fc03008050009170380800c4600056089c0e00c050005c08c3e7020031381801400089c0e02002014370c42270380800c020000b0b1c0402003008050003e70380800805000c80c5c0e02003008000b0ea7
  | 7, 4, 7 => 0x2003009a601420089c3002003008050801f70c01e0200301805001c0e09c08008050003171b40800c020146b089c0e02003008007dc2270380800c02014207d9c6d020031a0051ac2270380a0ac0300805001c0e00cb40080508022703808008050000b0c5c0e02002014000c4ea70383f00c0d0146a089c0e0a00800c020802c7020020002c0c41f089c0e0a00800c7f008007
  | 7, 4, 8 => 0x3848020030080f001c0e02803008060140070380800c4601420089c300383f00c020146a70c00e34cd200805001c0e0a008340020140071f40800c0201400089c0e02003009fa0002272ac1d00c050005c089c0800c050005c07c2270394000d040002c089c0e021f90080515c2270382802002014200c5c0e02003694051b82270380800c02014007e1c0e02803008050000b7
  | 7, 4, 9 => 0xc00e0202b0082a001c0e0202b0082a1282270380800c020802c135c300385300c020140070380800c7f00800135c0e50104014000c422700c4e2d00201400089c0e02003008057f8227038086447f00800089dfd02003008050002270380817c0300805001c0e0207b008050004d70380800c02014007f1c0800c02014007ec2270380800c020002c64dc410201b008000b0227
  | 7, 4, 10 => 0x20030081600203089c0e02003034050003e71b40800c0201602089c0800e0101400800227038280201100805001c12020030080508022700c020140008c1f089c1e02003014000e42277fc0800c0205800089c0800c64008050003e702003008050001f339c0e020030c8020002c7210280200300805001c0e34c08118050002270380800c0500088171ca50200301400170227
  | 7, 4, 11 => 0x4040800c6801400089c0e02003014001242270380800e0701400089c0e0a00800c1a0140070200301805001dc089c0e0200312c050802270380800d1b008000b1c0e02018016060002278140800c0201400089c0e020030086f00022703a0400c0201400089c0e02002014200c44d703803284051b823089c08160020140015c227039400280300805001c0800c64008050dc227
  | 7, 4, 12 => 0x382802003008bb001c0806403008050802270380800d1901400089d1802003008050002270380800c020144a0f9c0e02003008690003e70380800c0d014003a9c0800c4e008050802270380800c861585c089c0800e0a008050002270201b0080500209089c0e02003008058202270200300805000ad089c300d00800c02058007039be00d0401400089c890a00800c02014007
  | 7, 4, 13 => 0x380800c050005c351c0e00cb4008000b0227038080440201400135c0e0220c014001702270380800c050020b089c0e020031fc4f00022702093008050001f089c0e02003008050813a703808118050a800089c0e4a42800c0201400702003009410140007dc081c0020140007c2270c00e02003008050ddc0e09c03008050f00070383300c0201420089c000380300805000436
  | 7, 4, 14 => 0x380800c460002c089c8902003008050004d7038b40080500031089c0e83c0800c020140070380800c1a01400135c0800c02014008382270380a00c0201400081c0e0a008008000b03170380800c021f800089c0e00c022185608c2270205800c0200056089c0e020036fc4b0140070380800c020160d001c3002003008000b01f703808284700146e089c0e3fc0800c02014007
  | 7, 4, 15 => 0x2640800ca10146e089c0e0a00800c050005c70380a00ca100805001c6d02003008051ac3e7038088481801400089c0e0200300805002117038081ec6801400089c0e00c5001400170227038030080500023351c081600311805000227020190081801400089c0800c020140007cae70c008008050003107dc0e0202b008571582270380800c0201400841c0e02003008050bc207
  | 7, 5, 0 => 0x380800e1a01400089c0800c7c008050002270205800c0201420089c0e0a0031d0020140070480800c020002c089c0e0200300a1901400702003014001701f0f9c0e8600800c020140070380800c0201617089c0800e16008050002270380800c020802c089c0e02046014000c4227038080080515e15089c0800c020140085022784c1d00c0201400089c2800c02410050001f7
  | 7, 5, 1 => 0xc0410201b00805001c0e02003008058802270380887c0201400089c0e02003008050021e7038081681801420089c0806c020680500022703808008000b031135c0e00c5000805000ce70388f00c0201400135c0e02003014008742270382800c020142041dc0e02003008050021c70380800e1b0146e089c08024020140007c227038080440203000089c300394000d04014007
  | 7, 5, 2 => 0x380800c020580f001c0402003008050802270380800c050005c245c0e020d0008050002270383f0a0030080502dc0e288030083c0002272b00800c020146b089c0e0a00800cd80140070388f00c02014002e1c340200300800888227048080080500031089c0e02221008050002270380800c4b0002c089c0e02003014e90005c7038080080508031089c4800c020f00007c227
  | 7, 5, 3 => 0x380800c021bc000f9c0e0cc03008000b02270380812c0500031089c0806403008000b0227022260080500225089c0e02003008c901420702003008050001f385c0e00c050805c08c227038081c802014570f9c0e02003000f00b05c702003138020002c089c03008050002307c3e76f00800c020002c089c0e8900800d310140070380800e2301400089c0e074030080503c007
  | 7, 5, 4 => 0x20190080500031089c1d00c02014008a82270380800c0213c37089c0e00c020140008c9170205a0641801400089c0e020038a4050002270204e0080500031089c0e0200301400170b872100800c0201400089c0e0a00800c0238800703803008053a40008dc0e0200386c4f0002270380800c020002c4e9c0e00d04014008a02270380800e2701400089c3300c02014001ac227
  | 7, 5, 5 => 0x211e00c0201400089c0e02003008050022f70383f00c020140f001c0e0200300805000f070380800c1a01400089c0e0222e00c020140070380800805000314e9c0e02003008058b400704803008050006a089c0e0a0081c0020140070381d00c020140002dc0e0287200c0201400703803008003c02c08dc0e02003008058b0227038330080500031089c0e8ac0821402014007
  | 7, 5, 6 => 0xe0200301400170c1702003284051b81f089c0e0223000805000227038270740300805001c0e020030082f0002c7
  | 8, 0, 0 => 0x1040800c020140007c228038088cc03008050002280380800c02014004c02280380800c02000560b02280d00e02003008050802280380800c020140015c4d80380800c02798050002280380800da5008050002280380800c02014008c822802003008050a80007c2280380800c02014008c42280380800c050002017022803880020030080500022803808074030080508022803808008050005c0c4228000890200300805000227
  | 8, 0, 1 => 0x380852803008000b02280380800c024d8050002280380800c0262c050002280380800c02014dc0002280000e020020002c0c42270000e23c030080500022703803008050002008c2280380800805000560c42280380800c024c4050002280380800c02014008d42280380800c02218050013a80380800c02016340002280380800ca1014001702280786d02003008050002280380800cb60084f0002280380800c021a005000228
  | 8, 0, 2 => 0x380300805000235402281b40800c020140007c22803803284020140008c228000300380800c020142070380800c02014200b02280380800c026400500022802003008050003107c2280780e02003008050003e80380800c7f008050002280380800c02638050002280fc1202003008050002280380800c028dc050002280380800c02014008d82280380800de3008050002280383f02003008050802280380800c0201400794228
  | 8, 0, 3 => 0x380800c02015170802280380300805000238f02280380800c02410050004d80399b0a00800c02014008038d30a00800c020140080780800c02018050002280380800c02218000b02280380800c020163b0002280380800c02015880002280380800c028e8050002280380800c020140008c3e80c00e02003008050006a8038088e403008050002281b40800c02014160002280000e02003014001702270380800c0201638000228
  | 8, 0, 4 => 0x380828470008050002280380807403008000b02280382802003009090140080380864403008050802280382802003008180140080000e00c020140008c22703a3e02003008050002280380800c02000f00b02280380816803008050002280380800c02014160003e80380800886014000c42280380800c02014002442280380800c020140007c3e80202b00c020140007c2288f40e02003008050002280380800c02014005d4228
  | 8, 0, 5 => 0x380800c0201640000228038d302003008050004d80380807402014000c42280380800c02014007482280c00e02003008050005c80200300806014160002280d00e02003008000b02280380800c02014006682280002802003008050001f702003008060140007c2280380800c020144f0003e80380800c02014008fc2280201d00c02014001ac2280380800d99008050002280c00e02003008050f0008038081c80301400170228
  | 8, 0, 6 => 0x380800c02060050004d80380800c02904050002280000e0209300805000227038480200300805080228038085a003008050002280000e02003009410140075000800c020140007c2280000e02070008050002271040e0a00800c020140080380864402060050002281b40e0200300805000d480380800c02014007282280d00e02002014000c42280387200c020140008c2281b40800c1b008050002280382802003008050a8008
  | 8, 0, 7 => 0x382802003008050003180380800c020142a0004d803808008050002c0c42280380800c02015a80002280383f02002014000c42280380800c02014007a82287ac0e02003014001702280380800c1b008050003e80000800c020140007c4d70380800c0201400774228000300380800c020002c70380800e42008050002280c00e02003008050005680380800e1b008050002280383f02003008000b0228038087b80300805000228
  | 8, 0, 8 => 0x380800c02014009142280000e02003014001703e72ac0e02003014001702280380800c050006b1702281040e02003008050004d80395a02003008000b02280000e0a003009040140070380800c02910050002280380800c0245c000b02280200306c02018050002281b40e0a00800c0201400890c0e02003008050002280009902003008050002270380800c02014005e422803828020030080503c008000300380800805000317
  | 8, 0, 9 => 0x380800c020140091c2280394000c024100500022802003284020140007c2280380864402014000c42280382802003008050000b80383f00c02014001a82280000e120030083c0002270c00e0200300886014008038280202b00c020140080380800c180144f000228039550200300805000228038080080545c000c42280380800c02016460002280000e020090080500022702003008050002007c2280380864403008000b0228
  | 8, 0, 10 => 0x380800c020140080c2280382802003008060140080399b02003008050002280380800cd2008050003e8038d3020030080500022802003008050001f69c2281b40e02003008050004d80000e00c020140008c3e70380800c02920050002280380816803008050003e82ac0e00c020140008c2280380800c020146e158228039ff02003008050002280380800c02014000c44d803803008050006b08c2280380800c026f405000228
  | 8, 0, 11 => 0x800c020140007c227038080ac03008050004d80383f02003034050002280380800c02058001582280383f00c020143c0002280780e02003008050802280c0340380800c02014008038080ad91008050002280380800cb6014001702280380800c02014203082280380800c020140015c3e80380800df2008050802280384802003008000b02280c00e0201d00c0201400803808928030080500022803a490200300805000228
  | 8, 0, 12 => 0xc00e0fc0800c020140080380800c020142007c2280780e0200301805000228038032d8020140008c2280380800c02018050004d80380800cb600805000ce81200402003008050002280000e02003284051b82270380800c020142008c228038080ac0300805000b880380800c020140061c2280380800c02718050002280384802002014000c42280380800c0213c00158228039400a00800c02014008000ab0740300805000227
  | 8, 0, 13 => 0x394002003008050004d802003008050001f4a02280380873803008050002280380800c020144f0802280380800c02014005bc2280207200c020140007c2280380800c02014009342280380800c02014009302281040e02003008050002280380800c02014160802280c00e02003008050002c80380800e4b008050002280000e02003008050008870380800c02014000e0228000a502003008050002270380800c02014000dc228
  | 8, 0, 14 => 0x3803008050006e08c2280380800c020002c5642280382802003284020140080380800c02940050002281b40e02003008050002281b40e020031a0050002280380800c02118050002280380800c020140f0002280380800c02016060002280000e020030088615822703828020030080500020803a1302003008050002280380893c03008050002280380800c02410050003e80380800c050006e1702280380800c020164e000228
  | 8, 0, 15 => 0x380800c020140002c2280380800c020002c08c228038080ac0300805000228038084000300805000228038d302003008050003e80380800c1b0080508022840408074030080500022894c0e02003008050002280d00e02003008160002280780e02003008000b02280380800c02014009482280384800c020143c0002280380800c020140036c2280380800cec014001702280380800c02014003202289440e0200300805000228
  | 8, 1, 0 => 0x380800c020002c07c2280000e0a00800c020140070380800c02018050002280380800c02014008a82280c00e1200800c020140080380800c050005c3ac2280380800c02060050003e80380800c020165800022895c0e02003008050002280380895803008050002280380800e55008050002280000e00c50008050002270380800c0212c050002280780e02002014000c42280380800c02014009502280380800c02014000804d8
  | 8, 1, 1 => 0x380800e59008050002280380800d3200805080228038080ac032d8020002280380800c050006a17022803808008050003107c2280380800c0213c000b02280380884803008050002280380800c0230c050002280000e02003014201702270380800c02058000b02280000800c020140007c3e70380800ca1008050004d82ac0800c020140007c22803808008050003108c22802003008050006b07c228038280200300805080228
  | 8, 1, 2 => 0x38080080513c000c42280000e00c020142008c2272640800c02014001b82280380816803008050802281040e02003008050003e89680e02003008050002280000e02003008003c02c70380800c02014003f0228038280207200c020140080000e02003008050009170394002003008050002280380800805058000c42280380800d04060050002280380300805000236b82280380800c020142a0003e80000e02003008053a4007
  | 8, 1, 3 => 0x380816802060050002280205a06403008050002281b40e02003008050003e80380800c02218051582280380800c02014000c43e80380800d1b008050002280380800c1b008000b02280380800805000318c42280380800c02014570802284040e0200301400170228020032d8020140007c2280380800c050f0001702281040e0201b008050002280380800c320080500022896c0e02003008050002280380800cd200805080228
  | 8, 1, 4 => 0x380800c02014005402280380800805000318d8228038ac02003008050002280380800ca1008050002280000e020030002c1702270380800c0500056170228038080ac03008050003e80c01e0380800c0201400803803008050005c08c2280000e020030080c0002270382802003008000b02284040e0219100c020140084040e00c020140008c2280380800c0201400080228038081c803008050004d80380800c02370000b0228
  | 8, 1, 5 => 0xe020050005c0c42270380800c02410050802280380800c02018050003e82ac0e0a00800c020140080380800cde008050002280382802003008050006b802003008050006e07c2289740e02003008050002280380800d32008000b0228038081c80300805000c180c00e02003008050002380382802002014000c42280380800c02014004702280000e02060008050002270380800c020140069c2280380800c0201400970228
  | 8, 1, 6 => 0x3a6002003008050002280000e020032d84f000227038087e403008050002280383f02011008050002280000e020031a0050002270c00e02003008050580080380800c020140075c228038084c802014000c42280380800cd2008000b02280000e00c020002c08c2270380816803008000b02280380800c0297c050002280c00e02003008050001f803803008050005608c2280380800c02014008f02289780e0200300805000228
  | 8, 1, 7 => 0x381202003008050002282ac0e02003008050004d80396102003014001702280380800c02014003c02c80380800c02014001ac4d80380800c0203405000228038032d85000805000228038d302003008050802280380800c020140070c2280380800c86014001702280380800c02014007702280394002003008050003e80000e008050003108c2270380800c02000570b02280380816802014000c42280c00e020030080513c008
  | 8, 1, 8 => 0x800c020142007c2270d00e02003014001702280001e02003018050002270380800c02014006b02280380800e640080500022803803008860140008c2280380800c02424050802280380898c03008050002280380800c0206005080228038d30200312c0500022803808074030140017022803a620200300805000228038081c80300805000228039850a00800c0201400803803008050002398422803828020032d802014008
  | 8, 1, 9 => 0x380800c02410000b02280380800c06060050002280380800c020142a0802280000e0fc03008051a82270380800c02014000803e80380800c020002c5e42280000e34cd20080500022703808064030080500022803808578030080500022802003008050006a07c2280380800c02998050002280380800c0201400994228038d30200206005000228038080ac020140015c2280380800c4e008050002280c00e0200306c02014008
  | 8, 1, 10 => 0x380899c03008050002287ac0e02003008050002280380800c050002c1702280380800c02014008882280390802003008050002280380800ca1008050003e80000e0202b0082a0002270383f02003014001702280380800c020140c0002281040e02003008050802280000e14c03008050002270380800c050005c6e02280d00e00c020140008c2280380800c020142f0002280380800cb6008050004d80380800c0201400320208
  | 8, 1, 11 => 0x3402003008160002270380800c02014200c4228038d302003008000b02280000e020030080503c0070383f00c020140008c2289a80e020030080500022802003008050005c07c228038080ac03008001582280380800c02016690002284040800c020140007c2289a00e020030080500022802003008050f00007c2280380800c02015720002280380800904014000c42280382802003008050006e8000300380800c050005c7
  | 8, 1, 12 => 0xe0200300805000c870380864403014001702280380800cb60144f000228038080ac03118050002280380816003008050002280000e0200300805000fa72ac0e02003008050002280c00e02003348020140080380800c02014008542280380800c02014001ac2280003003803008050002370380800e6b008050002280c00e0205a00c0201400803803008050002c08c2281b40e02003008050802280380800c0545c00170228
  | 8, 1, 13 => 0x38040200300805000228038080ac03008050802280000e0210000c02014007038082d8600080500022802003008050005607c2280222600c020140007c2280c00e02003008050005784540e02003008050002280380800c02424000b02280380800c02014001b84d80380800c02060000b02280380800e6c00805000228038d302002014000c42280380800c02324050002280380800c02014c80802280000e02003008050dc227
  | 8, 1, 14 => 0x380800e6e008050002280380800c020140012822800008008050003107c2270380800c0201400808228038d30202b008050002280380800c020a8000b02280399100c020140008c2280000e09c0800c020140071b40e0cc0300805000228038081c803008050003e80380800909014000c42280d00e0200300805000ae80000e02003008050000b70380300805000239b4228038030080545c0008c2280000800c020002c07c227
  | 8, 1, 15 => 0x3a7302003008050002280000e50003410050002279c80e02003008050002289c40e02003008050002280380800c02014009c02280380800ca1060050002280380800c0230c050802280382807403008050002280398502003008050002281040e02003008000b02280384802003014001702280380800cb6008050002285180e02003008050002280380800c02014009bc2280000e0a00800c020142070380800c0201805080228
  | 8, 2, 0 => 0x38080ac020142a0002280000e02003008050804d71b40e02003008000b02280392402003008050002280380800c64008050002280380800c020002c0c422803a7602003008050002280380800c02014009d42280384800c020140008c2280c00e02003009040140080380800c029d005000228000410201b0080500022702003008860140007c2280394002003008050802281040e02002014000c4228078080740300805000228
  | 8, 2, 1 => 0x380800c02014001b82280201d00c02014160002281b40e02002014000c422803803284b4008050002280380800c020002c36c2283440e02003008050002280382802003008050005c80380800c02014008242280201d00c020140007c2280380800c02014001a84d80380800c02014000e82280383f0a003008050002282ac6d02003008050002280000e020030c8020140071b40800c02014001ac2284040e0a00800c02014008
  | 8, 2, 2 => 0x38080ac02014000c42280380800c020143c0004d80382802003008050005680380800c02014009e42280380800c0201459000228038280209400c020140082ac0e02003008050003e80202b16003008050002280c00e34c0800c020140080d00800c02014160002280380800c02014001ac3e80380800c02014009e0228038080ac03008000b022803a7702003008050002280000e0200346c020140070d00800c020140007c228
  | 8, 2, 3 => 0x2003008050002c07c2280380800c0201400158f880380800c02014007c42280380800ca1008050802280380800c02014001704d80000e00cb4008050002270fc0800c020140007c2280380800c023b0050002282ac0800c02018050002280c00e02003008180140080200300806014001ac2280000e0a00800c020002c79e80e02003008050002280380800c02018000b0228038280200321402014008038081c8020140015c228
  | 8, 2, 4 => 0x380800cb6008050003e80c00e02003008050a80085e80e020030080500022802003008050001f8002280380800c050005c08c2280394002003008000b02280201d00c1b008050002280000e02003118050002270380800c020167d00022803a240a00800c020140080000e0a008008050003170380800806014000c42289f00e02003008050002280780e02003014001702280003002003008050001f7038089ec0300805000228
  | 8, 2, 5 => 0x382802003008860140080394002002014000c42280000e02003008050802270380824c03008050002280380800c050005c07c2280000e02003008000b04d70c0410380800c02014008020032844e008050002280380800cb6008050dc2280780e00c020140008c2280380800c02014001584d8020030080545c0007c2280380800c02068050002280380800c02014003ac2280380800c02014006b82281b40e02003008051ac228
  | 8, 2, 6 => 0x380800c050028117022802003804020140007c2280c06d0380800c020140081b40e02003008690002280c00e020030080500031803803008050002307c2280380800c0201400a002280380800c020167f0002280000e0200312c050002270380800c0513c001702280000e02002014000c44d70380800d140080500022803a7e02003008050002280219100c020140007c2280380800c0505800170228000120200300805000227
  | 8, 2, 7 => 0x380800c0201400a0c2280380800c0201400a082280395202003008050002281200800c020140007c2280380800c02218050004d80380800c02014001b83e8038030080513c0008c2280000e0cc03008050002270d00e0a00800c0201400800008064030080500022753c0e0a00800c02014008039be02003008050002280380800c02000200b0228038081c8030080508022803803008050580008c2280000800c4e00805000227
  | 8, 2, 8 => 0x380828402014000c42280380800c020140042c2280380807403008050004d80383f0a00800c020140080380800c02a14050002280380800c020140044c2280380800c1b014001702280380800c02014571582280380800c0201400a102280380857803008050802280380800c02014001702280c00e0202b00c02014008038080ac03008051282280380800ca1008000b0228038a202003008050002280380800805000200c4228
  | 8, 2, 9 => 0x4a40800c020140007c2280000e02003008000b02270780e02009008050002280380306c020140008c228038c402003008050002280380800c020140015822803828020030140017022803808a1803008050002280380889803008050002280d00e02003008050004d80390802003008050802280380825003008050002280c00e02003008060140080382802003008050002c80380800d04014001b82280000e02003008050bc007
  | 8, 2, 10 => 0x38280219100c020140080380800c020146b0802280382800c020140008c2280380852803008050002280380800c02014000e42280383f02003008050004d803a2402003008050002280000e02002014000c42270380800d32014001702280c00e5000800c020140080380800c02014005142280000e0205a060050002270380832c030080500022803828020030080545c0080380800c0562000170228000081600300805000227
  | 8, 2, 11 => 0x3a8802003008050002281b501020030080500022803808644034c802014008038034c8020140008c228038080080500031a1c2280380800c02014001a83e80000e02003008c90140070380800cd2014001702280000e02003008053202070000e00c050005c08c227038081680301400170228038081c803008000b02280380800c02014000b04d80000e02003008050803e70000402003008050002272ac0e0200300805080228
  | 8, 2, 12 => 0x5180e02003008050802280383f020030080c0002280380800c020143c0003e80380800c02014003c02280c00e020030080500020802003008050002307c228038480a00800c020140080385a00c020140008c2280396102003008050002280380800c02a24050002280380800c02014008a02280780800c020140007c2280380800c0500057170228038081c802014000c42280380800c02474050002280380800c0221805000228
  | 8, 2, 13 => 0x34c8902003008050002284040800c02018050002280380800c0201400a3022802003008050580007c2280000800c64008050002270c00e02003284020140080d00e02003008050002280380800c02014001703e853c0e020030080500022803803008050005708c228038087b803014001702280000e0a01d00c0201400702003008050001f89422803a8b02003008050002280380800cb6008050802280380800c020168a000228
  | 8, 2, 14 => 0xe02003008000b03e70383f02003008050002282ac0e02003008000b02280380800c020006b0b02280380800c02014001583e80380800d040140017022803808a3c03008050002280384802003008050004d80380800c02a38050002281b40e0207b00805000228020030080513c0007c2280000e02003034050002270380800c020168d0002280380800c050005c7a82280380800ca100805000be8038890200300805000228
  | 8, 2, 15 => 0x380800c02014009b42280200306c020140007c2281040e02003068050002280380800e91008050002280380800c02014008002280000e02002014000c43e72ac0e02002014000c42280380800c020146e08022803808008050006b0c422802003009e60140007c22802003008050023207c2280000e02003008051282270000e02003008690002270380800c02014000b02280000e0fc2800c020140070380800c0201400a40228
  | 8, 3, 0 => 0x380800c18014001702280006d02003008051ac2270380800c02014207c42280380800c02218050003e80380800cb6008000b02280d00e14c030080500022802003008050001f7942280380800c06014001b82280780e0a00800c020140080380800d38008050002280c00e0207200c020140080200306c02014160002280395a02003008050002280380800ca1008051b8228038d302003014001702280380800c0201420574228
  | 8, 3, 1 => 0x380800805000319c022803808a500300805000228a4c0e02003008050002280380800e01008050002280380800c050005c61c2280380800ca10086f0002280000e0280800c02014007038082d802014000c42280000e00c020140008ce1703a2b0a00800c020140080000800c050005c07c227038d300c020140008c2280380800805000319bc2280380800d09014001702280a00800c020140007c228a480e0200300805000228
  | 8, 3, 2 => 0x1040e020030140017022803808680030080500022800003008050002307c2270205a00c020140007c2280780e02003008050004d80380800c0201400a542280384802003008050002280d00e02003008050003e80380800c025040500022803803009090140008c22803828020030080505800803803008180140008c2280380800c050a800170228020034c8020140007c2280382802003008050001f80380807403008050003e8
  | 8, 3, 3 => 0xc00e02003008050006b81040e00c020140008c2280380800c050005c7b42280380800c020140007c4d80383f02003008050003e802003008050005707c22803803008050a80008c2280380800c020006e0b02280380800c020140008c4d80000e020030086f0002270380800c0201400a582280380800c020146a0802280380800c020f0001582280000e020720080515c22702003348020140007c22803828020030080513c008
  | 8, 3, 4 => 0x20032d864008050002280380800c020144f0004d82640e02003008050002284040e02003008050802280380800c020143c0802280392902003008050002280380800c02014690002281b40e02003014001702280382800c02410050002280382b23c03008050002280380800c02014160004d803a97020030080500022803808008050006e0c42280380800c050005c0c42280c0ab0380800c020140080380800c02014000b03e8
  | 8, 3, 5 => 0x2003009040140007c2280c00e020032d8020140080000e0207b008050002270380867c03008050002285e80e02003008000b022802003008056a00007c2281b40e00c020140008c228038080ac030140017022803803008050003108c2280380800ca1014001b82280380800c020142017022803808a64030080500022803828020030093101400803808a6003008050002280383f0200300805000ea8038280200306c02014008
  | 8, 3, 6 => 0x3828020034c8020140080380800c1b008050004d80780e02003008050002280384802003008050003b803808a7003008050002280382b00c020140008c2280380800c02014003082280380800c0201400a6c2280380800c74008050002280000e02003008200b02270380800df2008050002280000e020031fc020002270380800c02014560802280000e0a00800c050005c70380800c0601400170228a680e0200300805000228
  | 8, 3, 7 => 0x3940020030140017022803a2b02003008050002280000e0a0030080500023703803008060140008c228038280205a00c020140080380800c020002c5242280380800c02014004dc2280000e02002014200c42270382802003008050009180380800c02014005fc2280380800c02014205142280380800c02218001582280380800d14008000b0228a740e02003008050002280380800c020006a0b02280380800c020142041c228
  | 8, 3, 8 => 0xc00e02003008050006e80380800c02218050802280380800c020146f0002280380800c020151a0002284040e02003008000b02280380800c020f0000b02280380800c02014160002280382802003008050005780000e02003014001704d70380800c02014002202282ac0e07403008050002280380800c020140007c22834c0800c020140007c228000000380a00c0201400603808008050006a0c42280384802003008050003e8
  | 8, 3, 9 => 0xe02003068050002270380800c0201400a042280380800cd2008050004d80000e00c020140008c4d70380816803008050004d84040e02002014000c42280380800c020002c44c22803808008050f0000c4228a780e02003008050002282940e02003008050002280380800c020002c1702280000e020110080500022702003009090140007c2280394000c020140008c2280380800c020144f00022802003008180140007c228
  | 8, 3, 10 => 0xe0200300805000f07
  | 9, 0, 0 => 0x380800c02014000c42281040e02003008050002280380800c020142a0002280000800c020140007c2270380800c02424050002280380800c0206005000228038d302003008050002280380800c02410050002280380800c020140015c2280380800cd2008050002280000e00c020140008c2270380816803008050002280380800d32008050002280000e02003014001702270382802003008050002280380800c1b00805000228
  | 9, 0, 1 => 0xe02003008050802270380800c02014001b82280380800cb6008050002280000e02003008050003e72ac0e02003008050002280380800c02014001ac228038081c803008050002280000e02003008050002270380800ca1008050002280380800c02014000802280000e02003008050004d70394002003008050002280000e0a00800c020140070380800c0201805000228038080ac03008050002281b40e0200300805000228
  | 9, 0, 2 => 0x384802003008050002280380864403008050002280380800c0201517000228000300380800c020140070380800c02014000b02280383f02003008050002280d00e02003008050002280380807403008050002280380800c02218050002280000e02002014000c42270000e02003008000b02270380800c02014001582280380800c02014001702284040e02003008050002280380800c020143c0002280380800c02014001a8228
  | 9, 0, 3 => 0x380800c020144f0002280380800c02014160002280380800c020140007c2280380800c020140008c2280780e0200300805000228
  | 10, 0, 0 => 0xe0200300805000227
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xfffffffffffffd0ff5be88f7757e7af28400057e7af8a1000034bf2ef977adf4bf2fbe5def77fffd77a10001fffd7de840200fd0fe47f23e8fd0fe53fc8fe657e7af3d79ae57e7af8f5e63f34bf2ef977adf4be06b65dca66ec6bdf5efffeec6bfbd7bffff
  | 0, 1 => 0xd2fcbbe5deb7d2f81ad977299ffffffe840007ffffffa100802bf3d79ebcd72bf3d7c7af31f9a5f977cbbd6fa5f97df2ef7bb7635efaf7fff763018cbdf299fffffffffffffffd0d6fff94cff43f91e88d23f43f94fa23599fff420fff801fff414bffe111
  | 0, 2 => 0xfffffff5deb7fffa1add77299e97e5de04000697e5f78100803ffffff420003fffafbd080401ffffffa10001fff435a840000d2fcbbe5deb7d2fcbef977399ffffffe840007ffffffa100803f43f91fc8fa3f43f94ff23f99fffd77a10001fffd7de840200
  | 0, 3 => 0x2f7fff0000000bdfefffffffffd79ae7fffffff5e6bf3ffe841420003ffe8295080001a5f977cbbd6fa5f97df2ee733fd0fe4500000fd0fe5340010057e7af3d51a457e7af8f546333ff3ff9420003ff3ffcd0804015a1e88f446915a1e8a3d118cc
  | 0, 4 => 0xfffebbfffeb7fffa1adfff299fffd083ffe007ffd052fff8445d8d7bebdfffdd8d7f7af7ffffa01940ca0541a0194872817880005ef8003ff0005f5a000f777fffffffffff8000084000108bfffffffffffffffffffffce67139420a100011394042840000
  | 0, 5 => 0xffffffffffffd2f81ad9772999681a21aaf5b9681a086abd6effffaeffffadfffe86b7ffca665a06883442905a06820d10844fffffffffffffffffffffffffe806503281506806521ca05e234bf2ef977adf4bf2fbe5def77fffffffffffffff435bffe533
  | 0, 6 => 0x7635efaf7fff7635fdebdfffffffffffffffffffdadefffb5dfffffffffffffffe86b7ffca67ffffffebbd6ffffffffaef7bbfffa107ffc00fffa0a5fff088fffffffffffffe87fada0018880bc06e03705c0bc06b00dc066000000000001ffffdeffffbdd
  | 0, 7 => 0xfffffffffffffffffffffffffe97e5df2ef5b8000084000108bf43f9141705ff43f94d05c467a5f020cbb801a5f014b2ee111fffebbfffeb700001080002110000000000000000000000000140c286bdfffd40c283af7fffeec6bc85effd0ec6bdad7bffdd
  | 0, 8 => 0x74c5f42fa3e874c5e72be8fe657e7af3d79ae57e7af8f5e63f0981538a9cd709815742a731f9fffffffffffffffffffffe7330000000000000005e52000d667ffffffffffffe87fadf447bbbfffffffe8fa3ffffffffa3f98ec6bdf5efffeec6bfbd7bffff
  | 0, 9 => 0x82cc1a60d21482cc1e183485c7fffffe840007ffffffa100801d8d7bebdfffc0000420000844a0614354e6b8a06141d539afcafcf547af348afcf4f1ebcc6e3b1af7d7bfffbb1afef5effffd40c2861572dd40c283855ce67fffd77fffd6ffffd7dffff7bb
  | 0, 10 => 0x7405e42f23e87405e52bc8fe6291a55d2af5ba91a5e74abdeefffffd1420003ffffbdd080401fffffffffffffff435bffe533fffa1075dc00fffa0a5d77088fe87f23d11a47e87f29f446b33ff3fd1420003ff3fbcd080401fff420fff801fff414bffe111
  | 0, 11 => 0xff3fefff7fffff3a18dfdf299c4e50828400044e7f39a106b33ffffffffffffffffffd080c44a061430a1946a06141c286703afcf5e558ca3afcf5f1563281ffe7ff3ff9fe7fe7ff9ffe7ff34bf2ef9770034bf2fbe5dc623ffffffa10001ffffffe840200
  | 0, 12 => 0x7635ef8000007635fde0001003b1a55d7bf5bbb180c65ef94cd40c28614328d40c283850ce07ffffffa10001ffffffe840200ad3f45fa2f4bad3f45de8bc67fffffffffffffffd0d6fff94cebf3d79ea8d22bf3d7c7aa3199fa1fc8fe47d1fa1fca7f91fcc
  | 0, 13 => 0xd2fcbbe5deb7d2fcbef977bdd9302a71539ae1302ae854e63f3fffffffffffffffffffffffff5f9ea8f546915f9e9e3d518cc7635ef8000007635fde0001003b180017be003b180425ef84474bf2ef977adf4bf2fbe5def775f9ebcf5e6b95f9ebe3d798fc
  | 0, 14 => 0xd2f95465dd48d2f94b59774aafffffa2840007ffff7ba100802bf3d51ebcd22bf3d3c7af31b9ffffffffffffffffffffffffffd0fe47a2348fd0fe53e88d667f9ff7ffbfffff9ffeffefffffffffffffffffffe86b7ffca67fa1fc8fe47d1fa1fca7f91fcc
  | 0, 15 => 0xfffffffffffffffffffffffffe97e5df2ef5be97e5f7cbb9ccfffeac7420003ffeaabd080401ffffffa10001ffffffe840200fd0fe47f23e8fd0fe53fc8fe67fffffffffffffff5f7fffdeefffffffffffffffffffffffffffa1fc8fe47d1fa14003f90500
  | 1, 0 => 0x7d33e59f2deb7d33e1e7cb7a3fb7efff7fffffb7efffdfffffff43f91fc8fa3f428007f20a01fffffffffffffffffffffe733afcab1faf0a3afcaaabebc3097ffd082841fffffd052a1073bbffffffffffffffe86b7ffca67ffffe8ffffd1ffffdefffffdd
  | 1, 1 => 0xfffa107ffc00fffa0a5fff088ffffffffffffffffffffffffffffffffffffffffe86b7ffca67139420ffffff1394043fffdffffffffffffffffffffffff399fffffffffffffffd0d6fff94cfffffd1420003ffffbdd080401fffffffffffeec603197be533
  | 1, 2 => 0xd9fab1d58ca3d9faa2f563381fe87f23d11a47e87f29f446b33ffffffffffffffe86b7ffca67ffffffa10001fff435a840000fffff47fffe8ffffef7ffffeec1660d30690a41660f0c1a42e000000000000000179480035995f9ea8f5e6915f9e9e3d798dc
  | 1, 3 => 0xfffffffffffffffa1adfff299ffffffe840007ffffffa1008016cdaaed57add6cdaf3b55ef774992a8954291499286255084402f01b85dcb702f01ac177299ffffffe840007fff5f7a100803ffffffebcd73fffffffaf35f95f9ebcf5e6b95f9ebe3d798fc
  | 1, 4 => 0xfffffff5deb7fffa1add77299ffe7ff2840007fe7ff9a100803fffffffff003fffffffffc6220060035efffe00600197bfdffffffffffffffffff5fdfffeffffff5dffff5bffff5f7fffdeeffffffffffffffffffffffffffa5f977954291a5f97de550a44
  | 1, 5 => 0xfd0a0bff2017fd0a109fc80917ffffffaef5b80000840001088000000bdfffc0000002f7fbffffffffffffffffffffffffffffffffffffc00ffffffffff188fffffffffffffffd0d6a10108bf43f91fc8fa3f43f94ff23f995f9ebcf5e6b95f9ebe3d798fc
  | 1, 6 => 0x7630002f7c007630084bdf088ffffffffffffffffffffffffffffffffffffffffe86b7ffca67fff420fff801fff414bffe111ffffffd08000fffffff4201007ffffffffffffffd0d6ebb94cffffffffffffffffd7f7fffbff5f9ebcf5e6b95f94343d78030
  | 1, 7 => 0xfffb547ffd48fffb4b5fff4aaffffffffffff8000084000108bffffff420003ffffffd080401a5f977cbbd6fa5f97df2ef7bbd2fcbbe5deb7d2fcbef977bddbf9bf7dfbfff9681a8c344319bfffffffffffe2428425000845fffffffffffe0000210000422
  | 1, 8 => 0xffffffd08000fffffff42010057e7af3d79a457e7af8f5e6373f73fd1fe8fa3f73f9cffa3f99ffffe8ff47d1ffffdeffd1fccdbfebbf5deb7dbfebefd77bddc0640820400040640108100003fcffbffdfffc0000420000845a5f977cbbd6fa5f97df2ef7bb
  | 1, 9 => 0x2f7fff0000000bdfeffffffffffffff800008400010880017be000adc0017d68002d55ffffffa106b9ffffffe841aecffcffe7fa3e8ffcfff3fe8fe67fffffffffffa8180860a1948ffffffffffffebf286a7af0865ffffffffffff1394252840422
  | 1, 10 => 0x7635efaf7fff000010800021100000017bfff80000005eff7febf3d79ebcd72bf3d7c7af31f9fffffffffffe0000210000422fffff47fffe8ffffef7ffffeefe85003f90007e85000fe40403ffffffea8d23fffffffaa3599fffffffffffffffffffffffff
  | 1, 11 => 0xfffffffffffffffffff4203117ffffffaef5bfffffffebbdeec0000000000014bc2a985dc622fe6fdf7efffefe6ffbdfbffff2401440a214824014102884226dff5dfaef5bedff5f7ebbdeec000000bdfffc0000002f7fbff5f9ebcf5e6b95f9ebe3d798fc
  | 1, 12 => 0x7635efaf7fff24015182886337fffffe840007ffffffa100801fcdfbefdfffc0000420000845ffffffa10001ffffffe840200ffffffffffff2d03518688633697e5df2ef5be97e5f7cbbdeec0017be000ffc0000420000845fe7fdffefffffa1feb6800622
  | 1, 13 => 0x7635efaf7fff7405f5a000311291a55d2af5ba9180c64ab94cfffe841fff003ffe8297ffc223a5f977cbbd6fa5f97df2ef7bb5030a1850ca35030a0e143381ffffffffffff800008400010880000000000034bf2b9e5de733fff420fff801fffd5cffff399
  | 1, 14 => 0xfffebbd08000fffebef4201003e83f21f91f43e83f297e47f30000000000003ffffbdffff7baec6bdf5efffeec6bfbd7bfffffffffffffffffffb5bdfff6bbedff5dfaef5bc4e5094a10108bfffffffffffcb40d461a218cdfffffffffffe5a06a30d10c66
  | 1, 15 => 0xfffffffffffffffa1adfff299ffffffffffffd7e50d4f5e10c8000000bdfffc0000002f7fbfe0000000000000000000000000fffffffaf35cfffffffebcd7e0000000000003b1af6b5efef740000000000000000000000000a469574abd6e0000210000422
  | 2, 0 => 0x89ca1050800089ca021420000697e5df2ef5be97e5f7cbbdeec00000014328c000000050ca075f9420f5e0015f94143d78010afcf5e7af35cafcf5f1ebcc7e7f9ff7ffbfffd687aacf4473bbffffffffffffffffffd080c45fffffffffffffff435a840422
  | 2, 1 => 0xd2fcbbe5deb700001080002110000000000007ffff7bfffef77fffffffffffffffffffaf3dfca061430a1946a06141c28670309020010000009020004000003b1af7d7bfff8000084000108bffffffffffff4bf2fbe5def77fff420fff801fff414bffe111
  | 2, 2 => 0xffffffffffff7635fdebdfffffffffffffffffffd0d6fff94cfffffffd77adffffffff5def775f9ebcf5e6b95f9ebe3d798fc2d03441a21482d0341068842257e7af3d79ae57e7af8f5e63f3fffffffffffc2408421000845fffffffffffe5a06a30800422
  | 2, 3 => 0xffffffd08000fffffff4201007ee7fa2840007ee7f39a100803dbf7ffbfffffdbf7ffefffffe0000000000000000000000000fffffffffffffd0a109fc8291697e5df2ef5be8065a5ca05eaabffd7febfd7ebffd7f7aff1ffffffffa1b82fffffffe86e233
  | 2, 4 => 0x5ef8003ff0005f5a000f773b1af7d7bfffbb1afef5efffff4bf2ef977adf4bf2fbe5def77fffffffff801fffffffffe311f6fcbbeffeb7763018cbdf299ffffffffffff8000084000108b4bf2ef977adf4bf2fbe5def77ffffffa10001ffffffe840200
  | 2, 5 => 0xfffffe508000ffffff74201007b7efff7fffffb7c0d6dff94cebf3d79ebcd72bf3d7c7af31f95f9ebcf5e6b95f9ebe3d798fcffffffffffff2d02108688211697e5df2ef5bc064094810108bffe841ffffffffe8297fffbfe0000005ef80000000017be111
  | 2, 6 => 0x7635efaf7c007635fdebdf188d7e7af3d79ae5687aa8f4463b3fffffffffffeb43d567a239ddb7fd77ebbd6e00002100004220005ef8003ff0005f5a000f777fffffffffffd7e7afcf5e73fabf3d79ebcd72bf28687af00600002880002900002820000844
  | 2, 7 => 0x1440001480005e52000d66697e5df2ef5ba9180c64ab94cc000000bdfadc0000002f7eb7605e03701b82e05e035806e033ffffffffffff80c81290202117b7efff7ffff8000084000108b4bf2ef977adf4bf2fbe5def77fffffff5e6b9fffffffd79afc
  | 2, 8 => 0xafcf5e7aa348afcf5f1ea8c667fffffe840007ffffffa1008022728414200022728085080001ffffffa10001ffffffe840200ffffffd08c03fffffff4231018000000000001683f293446b33fffffffffffeb43d567a239ddfffebcfffeb9fffebebfff9fd
  | 2, 9 => 0xffffffffffffffffffffff399bb1af7d7bfffbb180c60001088000000000003ffffbdffff7ba00000000000005e01497ff9ddffffffd08000fffffff4201007e87f23f91f47e87f29fe47f30b40d10688520b40d041a21089a5f977cbbd6fa5f035a040422
  | 2, 10 => 0xffffffd08000fffffff4201007fffffffffffc4e5094a10108bfffd51fffd23fffd3d7fff3bb139420a100011394042840000d2fcbbe5deb7d0081099402917fff5dfffe007fff5f7fff8c474bf2ef977adf4bf2fbe5def76000bdf000000000beb4000200
  | 2, 11 => 0x5ef8003ff00001080002117ee7fa3fd1f47ee7f39ff47f3224280140000224280050000015f9ebcf5e6b95f9ebe3d798fc0000000000000004a420009447ffdaa3ffea47ffda5afffa554b40800688000b408001a20001ffffffa10001ffffffe840200
  | 2, 12 => 0xffffffd08000fffffff4201000000000000007ffff7bfffef74000000bdcff00000002f73bf8000000000000000bca4001accafcf5e7af35cafcf5f1ebcc7e7e87f23f91f47e87f29fe47f33ffeac7fff28fffeaabfffce27fffffffffffe00002117be533
  | 2, 13 => 0xa18000a30000a0a0003011681a20d10a41683f293446b30000000000003fcffb5ff7f7bba5f977cbbd6e00002100004225030a0050ca05030a0614338081780dc06e0b81780d601b80cc0bc06e03705c0bc06b00dc067ffffffff47d1ffffffffd1fcc
  | 2, 14 => 0xffffffffffff00001080002111681a20d10a41681a083442111f4cf967cb7adf4cf879f2de8fb7f420ebb801b7f414baee111000000000000fffeae7fff9cce97e5832ef50697e573cbbde67ffffffffffffffe86b7ffca66a061570a196ea06161c286723
  | 2, 15 => 0xadcb545aa148adcb4316a84227ffd083ffe007ffd052fff8447ffe841fff523ffe8297ffd2aa000000000000a46958d2af399fffffffffffffffa1adfff299ffffffed50a47ffffffb542910b40d10400000b40d0410000015f9ebcf5febf5f9ebe3d7f8ff
  | 3, 0 => 0x5030a1850ca35030a0e143381e97e5df2ef5be97e5f7cbbdeeffffffffffffffffafbfffef775b9ea8f546915b9e8e3d518cc0005ef8003ff0005f5a000f777fffffeac6007ffffffab18c07ffffff42005fffffffd0804455f9ebcf5e6b95f9ebe3d518ec
  | 3, 1 => 0x5e52bdfdeed366af3579ae5366af8d5e63f2bf3d7febcd7ebf3d7e7af31fda5f977cbbd6fa019696000622f6fdffeffffff6fdfffbffffffe87f23f91f47e87f29fe47f31d8d7bebdfffdd8d7f7af7fffeec6bdf5efffeec6bfbd7bffff
  | 3, 2 => 0xafcf5e7af35cafcf5f1ebcc7e281850c2805028185070a01c0000002e00005c000042000004405e03701b82e05e035806e033ffffffffffff24015182886331681a20d10a41681a083442113fffffffffffff43fd6ff23fddedfbffdfffffedfbfff7fffff
  | 3, 3 => 0xffcff47ff3e8ffcfef3ffcfee7fffffffffff8000084144319bfffaeffffadff428427f20a45ffffffffffff1394252840422fffffffffffffffffffffffff80000002865180000000a1940fffffffebcd73fffffffaf35f95f9ebcf5e6b95f9ebe3d798fc
  | 3, 4 => 0x2f7fff0000000bdfeffedff5de840006dff5f7a100803ffffffffffffffffffffffffe5a06883442905a06820d108447635efaf7fff7635fdebdffff8000a217bfff8000a085eff7fc000000000003ffffbdf5de733ffffffebbd6ffffffffaef7bb
  | 3, 5 => 0xffcffe508000ffcfff34201000002a70001ae0002aa800063b0000000bdfffc0000002f7fbfe0000000000000000000000000ffffffd08000fffffff4201003b180017bfffbb180425eff7fd40c28614328d40c283850ce06ec6bdf5efffeec6bfbd7bffff
  | 3, 6 => 0xfffa107ffc00fffa0a5fff088ffffffffffffd6e5a9cb543198b40d10688520b40d041a210885a06883442905a06820d10844d2fcbbe5deb7d2fcbef977bddffff5dffff5bd7e50d4f5e10c80bc06e0340500bc06b00d0061fffffffffeb9ffffffffffbfd
  | 3, 7 => 0xffffffffffffafcf5f9ebce7f7fffaf3fffae7fffafafffe7f7dbf7ffbfffffdbf7ffeffffffffffffb54291ffffffed50a44ffffffd08000fffffff420100697e5df2ef5bc1640d4c1a10c940c28614328d40c283850ce06a060000a1800a060008286101
  | 3, 8 => 0xffffffd08000fffffff4201007b7efff7fffffb7efffdfffffe2728414200022728085080001a5f977cbbd6fa5f97df2ef7bb00000b8000170000108000011697e5df2ef5b8000084000108b4bf2ef977adf4bf2fbe5def77fffffffffffe0000210000422
  | 3, 9 => 0x3ff0000000000e777fe7ff3d79ae7fe7ff9f5e6bf34bf2efbffffc0000420000845fe7fdffefffffa14213f905227635efaf7fff000010800021100000000000000000000000000000000bdffa00000002f7fbbaec6bdf5efffe0000210000422
  | 3, 10 => 0x89ca107fffff89ca021fffeffffffffffffff81780d601b90ceb43d11e88d22b43d147a23199ffffffa10001ffffffe8402007635efaf7fff7635fdebdffffecfd58eac651ecfd517ab19c0f4bf2ef977adc0000420000845a5f977cbbd6fa5f97df2ef7bb
  | 3, 11 => 0x2f7fff0000000bdfeffffffffe840007ffffffa10080000c00600300c00c003000c006ec6bdf54e6b8ec6bfbd539afcfffffff0d214fffffffc3495c7fffffffffff8060094010108bffffff420003ffffffd080401fffffffffffffff435bffe533
  | 3, 12 => 0xffffef7fffdeee97e5df7ffffe97e5f7dfffffc000000957adc000000255eb76000bdf0007fe000beb4001eeeffffffd08000fd0ff5b4001007fffffe840007fe7ffda100803ffffff420003ffffffd0804000000175efffe00002117bfdff
  | 3, 13 => 0xd2fcbbe5deb7d2fcbef977bddfe9ff2ff97f5fe9ff2ffe5ff3d4002801402814002808500e01ffffffebbd6ffa1feb6800622ffffffd58ca3fffffff563381a81850c0000028185070000801d8d7bebdfffdd000422f20a4400000000000005ebdec06fadd
  | 3, 14 => 0x2d03441a21482d034106884227fffffffffffc4e5094a10108bfffaef420003fffafbd080400ec6bdf5efffeec6bfbd7bffff7635efaf7fff2405558a88e7757e7af3d79ae57e7af8f5e63f22728414200022728085080001fffffffffffe0000210000422
  | 3, 15 => 0xfffebbf5deb7fffebefd77bddc4e50828400044e5010a100003fffac1420003fffab9d080401fffffffffffe00002100004220000002f7fff0000000bdfeffe97e5df2ef5be97e5f7cbbdeeffcffbffdfffffcfff7ff7fffe000000000001139fce6841acc
  | 4, 0 => 0xafcf5e7af35cafcf5f1ebcc7e69665d32e95a69665f1cba5ee3ffffff420523ffffffd081489fff420fff801fff414bffe1110000000a214800000002884223b1af7d7bfffbb1afef000188abf3d79fffffebf3d7c7fffbfe00000054e6b800000015398fc
  | 4, 1 => 0xffffffffffffffff5fdfffeffecfd58e840006cfd517a100803dbf7ffbfffff4be06b65dca67fa7fc8fe5fd1fa7fcaff97fcd5030a1850ca35030a0e143381ffe7ff2840007fe7ff9a10080000000001705c000000005c066ec6bdf5efffeec6bfbd7bffff
  | 4, 2 => 0x7635efaf7fff7635fdebdffffffffffe840007ffffffa10080003004002000003000800800004c0a9c5efffe4c0aba17bfdfffffff47ffc00ffffef7fff188ffe7ff3ff9fe7fe7ff9ffe7ff000000000000140d795850f79bfffffffffffe0000210000422
  | 4, 3 => 0xfd0fe47f23e8fd0fe53fc8fe63b1af7d7bfff93000c454e10c940c28614328d40c283850ce07fffffffffffe0002a30000c66fffffffffffffffffffffffffd7e7af3d79ae57e7af8f5e63f0000000000003dbf7bdefff7bbfff420fff801ffffdeffffbdd
  | 4, 4 => 0xafcf5e7af35cafcf5f1ebcc7e7e87f23fbffffe87f29feffffc000000bc8fa00000002f23b99fffffffffffffffebfbfffdffafcf5e7af35cafcf5f1ebcc7e1681a21fbfff9681a087eff7fff43f91fcbfaff43f94ff2ff9f139420a100011394042840000
  | 4, 5 => 0x7635efaf7fff523018c957299ffff5dfaef5bfffd0d6a10108b4bf2ef977ade0030526002954ec6bdf5efffeec6bfbd7bfffffffffffffffffffffffffffff8000000001ff800000000073babf3d79ebcd72bf3d7c7af31f8ec6a9c5efeb8ec6aba97bf9fd
  | 4, 6 => 0xf6fdffc08000f6fdfff02010001780dc0400001780d60100001d8d7bebdfffd48d2f3a55ef77a5f834cbbc29a5f83cb2ef1b9ff3fefff7fffff3ffdffdffffffffffffffff80000845eff7fc08c02e01705c08c063005c067fa1fc8fe47d1fa1fca7f91fcc
  | 4, 7 => 0x89ca0214200007fffffffffffffffffffffffffffffffffffffffffffffffffe000bdf0007fe000beb4001eeeffffffffffffd2fcbef0203117b7e5df7ff5bfb7e5f7dffdeeffffffffffffffffffffffffffa5f977cb0541a5f97df2c1788
  | 4, 8 => 0x7605ee2f73fc7605fd2bdcffe7fffffffffffc1660f4c1a52e9d8d7be957addd8d7f7a55ef775f9c34f5e4295f9c3c3d790b8ffffffffa000ffffffffe81807f9ff7ffbfffff9ffeffeffffebf3d79c34852bf3d7c70d2171a5f977c1a429a5f97df0692b8
  | 4, 9 => 0xfffffffffffffffffffffffffd7e7af3d79ae41660f0c1a42e1d8d7bebdfffdd017d6af23fdc000000000000a06140c286301ffff5e7fff5cffff5f5fffcfeffff5dffff5bffff5f7fffdeeffffffffffffffffffffffffffffffffffffffedfbfff7fffff
  | 4, 10 => 0xffffffffa3e8ffffffffe8fe67fe7af3ff9ae7fe7af8ffe67f3fffffffffffffffffffffffff5f9ebcf5e6b84c0aba15398fcfffffffffffffffffffffffff80000000000000000005efe777ffffffffcff3fffffffff3ff95f9ebcf5e6b95f9ebe2840020
  | 4, 11 => 0xffffffd08000afcf5f94200007fffffffff5bffffffffffdeefffffffffffffffffffffffffe0000000000005a06820d10844fffffffffffffffffffebcf7f7ffffffffffffffffffff47fbbfffffffffffffffffffffffffa47957cabd6fa47979f2af7bb
  | 4, 12 => 0xffffffffffffff3ffdffdffffd7e7af3d780057e7af8f5e00409815380000009815740000001fffd77fffd6ffffd7dffff7bbff3fefff7fffff3ffdffdfffffffffffffffffffffffffffffc001790000fa00017948003d99fffebcfff801fffebebffe111
  | 4, 13 => 0x2c01a00d01402c01a00340187fffaf3fffae7fffafafffe7f40012ae000adc0012d28002d55fffffffffffffffffffffffffffcffe7ff3fcffcfff3ffcffe7fffffffffffffffffffffffffffffff4200034bf2fbc080401fffffffffffffffffffffffff
  | 4, 14 => 0xfffe1a7ffe14fffe1e5fff8dcffffaf2840007fffafaa100001d8d2aebdfaddd8d2f3af7ef77ec7bdfdeffffec7bfbf7bffffffffffffffffffffffffffffffffffffac1507ffffffeb05e23ffffffffffffffffffffffffe05e03701b82e05e035806e033
  | 4, 15 => 0xffffffffffffd00cb4b940bd57fffff3ffffe7fffffbffffff74bf2ef977ade0b307a60d2975fffffff5e001fffffffd78210ffffffffffffffffffffffffffffffffffff47fffffffffff7548d2ae00000148d2f3800040004081440a42804083810290b8
  | 5, 0 => 0x2f01000dc0002f00a4037008ff9ff7ff91f47f9ffeffe47f33dbf7ff977adfdbf7ffe5def77fffffffffffee80beb5791fee00000000000002f00a4037008ffffffffffffa91a5e74abdeeffffffffffffd40c2c3850ce47fffffffffffeec6bfbc000622
  | 5, 1 => 0xffffffffffffffcfffbffcfff7fffffffffffd7e7afca10108b4bf2ef977adf4bf2fbc080c44ec6bdf5efffe4c0abb1539cfefffffffffffffffffffffffffc1660d20400041660f08100002bc3d39e9cd72bc3d747a731f9fffd60fffd41fffd5cffff799
  | 5, 2 => 0xffff5e7af35cffff5f5ebcc7e7fffffffffff9302aec54e73fbffffff420001d8d7f78000401fe7fc8feffd1fe7fdaffbffddfffffff5dc00fffffffd77188ffffffffffffffffffffffffffff3ff9ffcff3ff3ffcfff3ff9a5f977cbbd6ea46979d2af7bb
  | 5, 3 => 0x7ffffffffffffffffffebbdeeffffffffffd73ffffffffff7fbfe7fdfa00001fe7ffbe8002007635efaf23e87635fdebc8fe67ffffff8690a7ffffffe1a4ae3fc3fb9fdcff3fc3ff4ff73ff9fffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf86ff97ccb92f80fe01e00c0003c78f00000003c78f8000000301b265932a4b01b27be4caf77fff932000001fff93dc000000f80fe07f03e0f80fe01fc0fe003c78f3c798e03c78f8f1e60f301800193200301800064c80006c20cd0668da6c20fbc19a7ff
  | 0, 1 => 0xc06c9964ca92c0600019320007fffffc000007ffffff00000001e0019e3c0301e007478f007980c000c9900180c039f2647bb36106683346d36100000cd0007ff8337ffe36fff8000fff8003e03f81e00c03e03f807803001ffe000fff801ffe0003ffe000
  | 0, 2 => 0xfff066e4c800fff000193200060364c80000060364f70000003fff3fe000003fff27b8000001ffe0cd000001ffe0000000000c06c9964c800c06c9ef9320007ff8334000007ff83ef0000003e00181fc0183e001807f00f81ffe000000001ffe039c000000
  | 0, 3 => 0x7fffff0000001fffffffffffffc798e7fffffff1e60f3ffc000000003ffc000000000180d932c9952580d9003264000f80fe0000000f80fe0000000003c78f3c018003c78f8f006003fe3ff8000003fe3ffc0000000001e00f00600001e003c01800
  | 0, 4 => 0xfffc997ffe92fff0001fff0006030003e64006030000f9900000000000000000000738000f778f390dc86d1b8f3902321b784000fff8003ff000fffe000fffffffffffffff80000000000003ffffffffffffffff807ffc00193df32f9972593df043e65800
  | 0, 5 => 0xffffffffffffc0600019320001fc9b37265491fc9b08c995eefffc001fff003ffc0007ffc0007f26cd366ada7f26c20d9a844f86ff97fcbf2f86ffefff2ffde006403201406006400c805e0301b201932a0301b20064caf01ffffffffffffffe0003ffe000
  | 0, 6 => 0x6000600300c06001de00c3dffff8337ffe36fff8308fff8113f9c19bfff1b7e180007fc8001ffffffc99525fffffff2657bbfff000033400fff00000cd0007ffffffffffffc07f0000000001fc07e03f07c1fc07f80fc07e000000000001fffffffffffff
  | 0, 7 => 0xfff066fffc6dfff07dffff3ffe0364cb2654900000000000003e03f8003f07fe03f8000fc07f80c000c9900180c0003264000fffc997ffe9200000000000000007cc8001c90007c100006003e1c387ffffffe1c383ffffffe6c20c00668c06c20c0019a7c0
  | 0, 8 => 0x31e07903c87231e06200f23e000078c3c618800078f0f1860e339821c10e23b3982740438079ffe0cdfff8dbffe0c03ffe000000f99000392000fffe000ffffffffffffffffc07f00f006003fffffffc0f83ffffffff03f806c20cd0668da6c20c0019a7c0
  | 0, 9 => 0xc1860c210000c1e183081c1bcfbf4000001bcfbff0000000d8419a0cd1b40000000000001f0e1c3f1e639f0e1c1fc7983c078f0078f300078f001e3cc0018003001803018003e70601fefe1c3861ff3ffe1c38387fcffffff932fffd25fff93dffff7bb
  | 0, 10 => 0x30006003006030006000c03e000000000000000000e70001eefffc180000003ffc1800000001ffe0cd0668dbffe000019a000fff00064c800fff00019320007c07f00000007c07f000000003fe3f80000003fe3f8000000018fc000f9f0018fc0003e7c000
  | 0, 11 => 0xfe1fe6ff37edfe10001fcd00064f7ccbe65c964f7ffff997fffffff9a0cd1b7ffff800000001f0e1c30e19c7f0e1c1c3867c3078f1e070ce3078f1f01c33e1ffc7ff3ff9fe7fc7ff8ffe7ff301b26593200301b27be4c8001f0dff2000001f0dffdc000000
  | 0, 12 => 0x361066fccb9236107dff32c001b0800019a001b080000668003e1ffe61c3fcfe1ff8b870ff878fdf3e0000018fdf3fc000000007f01f80f03007f00fe03c01fff8303ffe307ff8000fff8000003c61e00c00003c787803001801f00f80701801f003e01f80
  | 0, 13 => 0xc1860c210000c1ef830bdd83000300180603000e800600f3fffffe0cd1b7ffffff8334ffe0f1e00f006000f1e003c0180036106680000036107de0000001b0800019a001b08000066800301b26400000301b27b8000f760f1e3c0060180f1e3e001803c
  | 0, 14 => 0xc06366e4c96dc0636119324227c37f00000007c37f000000000003c01e30c00003c0078c30006f20cdf7e8da6f20fbfdfa7ffc00f80780300c00f801e00c007f0ff37f9bf6ff0ffeffe6ffffe18181ff2183e180007fc8000601ec0f606c0601ec03d81fc0
  | 0, 15 => 0xc06f997ccb92c06f9eff32fdde0364cb2654960364f7c990003ffc386000003ffc383800000180df3200000180df3dc000000f80fe0030060f80fe000c03e07ffe7fffff7ffffe4f7fffdeefffff9bffffb7ffff807ffff81f000c0fe00c1f000003f80000
  | 1, 0 => 0xc7e3871c398ec7e381e70e7c3fb3e7ff3ff7ffb3e7ffcffdfffe03f81fc0f83e000007f00001ffffff0668dbffffffc19a0000780e1f8f0e30780e0fe3c3e1fff8000001fffff80000007fffdfc19bfff1b71f80007cf8001ffe0c0fff8c1ffe0c03ffe7c0
  | 1, 1 => 0xf860007fc800f860001ff20007c37f03fe5f07c37f00ff97f03ffc019fff033ffc0007ffc00193df320668db93df04019a7fffffffffffc6dffffffffff0007ff873fffe77fff8000fff8003ffff80000003ffff800000001fffffffffffe6c2000019a000
  | 1, 2 => 0x319f78fbc771319f62fef1fe19807b03c01801807b00f006000de419befd1b4de40007bf4001ffffff000001ffe0000000000f86fe07fcbe0f86fe01ff2fe01c0e3c71e3389c0e3f0c78c1e0000000000000003fff8003ffe0f0000f1e0000f00003c78000
  | 1, 3 => 0xfff066fffffffff0001fff0001bc8334000001bc83ef0000000260c00600400260c739801f77ecf9ffcffdffecf9c633ff04407f01f87fcff07f01fe1ff3ffffffffc000007ffe4f70000003fffffe00c033ffffff80300780f1e0cf1e6180f1e003c79800
  | 1, 4 => 0xffffffe4ca92fff00019320007c07fc0000007c07ff00000003fffffe0cd003ffffff833400000e003fffffe00e001ffffffffff066fffc6dfff0001fff0007ff8003ffe007ff80e7fff9eecde7dfbefddf4de7dfffbf7fff80d932366adb80d93dcd9a844
  | 1, 5 => 0xf8001fff001ff8001fffc001ffffffff2654900000000000000003e65fffffc003e087ffffffffe0cd0668dbffe0fbc19a7fffffffffffc00ffffffffff0007ff833419a36fff80000000003e03f81fc0f83e001807f00f800f000c0060180f003a001803c
  | 1, 6 => 0x361f99033792361f8200cdc0063f7cfbe7dcf63f7cfff9f7eff1f8019f3e0331f80007cf80006f2000f7e8006f20003dfa000ffffe6800000ffffe000000007ff83373fe36fff8000c990003fffdfbfffdf7fffc7c7fff0780f000cf1e0180f00003c78000
  | 1, 7 => 0xfff066fffc6dfff0611fff0221bcfbf7dfbbe80000000000003fffffe000003ffff80000000180d932c9900180d93df2647bbc06c9964ca92c06c801932bc01fc9b34d9ab69fc9b08366a113ffffffffffff203e007c03001f0dff2ff97e40000000000000
  | 1, 8 => 0xffffff80340dffffffe00d00203c78f3c798003c78f8f1e6003e1bfe5ff2fcbe1bf887fcbf81ffffc0fe07c1ffffc03f81fc0c9ef997ccb92c9ef9eff32fdde0364cb265496036410c994003f87f9bfcdfb40000000000001801930c9852180193df2617bb
  | 1, 9 => 0x7fcbf20000001ff2ffde3f7cfbe7dcf00000000000000003ffe000a48003fff8002f77ffffff000639ffffffc00183cff8ffe7f03e0ff8fff1fc0fe07ffffffffffffc380000e18003fffffffffffc1e000078f0001ffffffffffff93df043e65800
  | 1, 10 => 0x6000600300c0000000000000643040bfffffe430400ffffffc1e3e7de3ce781e3e7c78f3079ffffff0668da0000000000000ffffe07fffe0ffffe01ffffe07c00003f80007c00000fe00003ffffffe00c03fffffff803001f0dff2ff97e5f0dfc03fe5fc0
  | 1, 11 => 0xffffffffffffffffe0000000063f7cfb2654963f7cffc995eec000000000003ffc3ff87fcffe7f26cd366ada7f26fbcd9afff36106683346d36106100cd0226437ccbe65c96437cf7f997eece04183fffffce041807fffffe0f1e3cf1e6380f003a3c7803c
  | 1, 12 => 0x36106683346d36106100cd0227ffffc8000007fffff70000000fe4d9a6cd5b40000000000001efffff000001efffffc000000ffffffffffff38036006c042060364cb2654960300e7c991eec003ffe000ffc0000000000001fc3fcd0668dbf01fc00000000
  | 1, 13 => 0x36106683346d300060000000000000000000000000000000003ffc205fff20bffc2007ffc001f0f9f3cf9de7f0f9fdf3e77fbc06081040882c06080e1023c1fff8337ffe368000000000000000000000000301b27be4caf77ffe000fff801fff93dffff7bb
  | 1, 14 => 0xc7ec99000000c7ec9ee0000001c01b00d80b01c01b003603f00000000000003e1bffbffcbff66c20cd0600c06c20fbc1807fbfffffffffffffff3611fff42264f7ccbe65c964f7c10f996003fffffffffffc1e0c041831009fffffffffffe7f26c20d9a844
  | 1, 15 => 0xffffffffffffffff821fffc001bc8337dfa3683c0000f1e0000000001f3ee780000007cfbf7f90c10208110590c1000204000078f1e78f31c078f1ffe3cc1e0000000000001b083ef0669ffcfe419a0cd1b4fe418403340880000000000000000000000000
  | 2, 0 => 0xc9e0007cc800c9e0001f3200060364cbe65c960364f7f997eec000001ff3fcc0000007fcff860f0000f1e0000f00003c78000078f1e60f21c078f1f183c81e1b0fb37d9bb68007800f006003ffffffffffffffffff8000001ffffffffffffffe0000000000
  | 2, 1 => 0xc1860c210000000000000000000000000063f7cfff9f7efffffffe0cd1b7ffffff8030079ffe1cf0e79dfffe1c3c39e7c7098300180100098300060040018003001803000000000000003ffffffffffff01b27be4caf77ffff32ffff25ffff043fff800
  | 2, 2 => 0xffffffffffff36107de0cd3ff9bcfbf7dfbbe9bc8000f7e8003fffffe000003ffffff8000f767f3efdf7eefa7f3efe3dfb87c07830618310c078301060c40203c7833c798603c78e8f1e60f3fffffffffffc260c001801001fffffffffffe7f26c20000000
  | 2, 3 => 0xffff9f000000ffff9fe0000007cf7fc8000007cf7f10000000319b27d93ea7b19b27fe4faf7e7020c10608c27020c00182040fffffffffffff800001fc000060364cb265496006400c805e001e7c7be3dc741e7c7ff8f707fffffff00681bffffffc01a03f
  | 2, 4 => 0xf9f00039e000f9fe000fdf9b0830019a301b083e70669fec00306000000000307b8000f77ffe0cdfff801ffe0fbfffe000f67c9967fe9236100000cd0007fffffffffff83c8008006801301b265932a4800307be0c2f77fffefd000001fffeffc000000
  | 2, 5 => 0xfffffe000000ffffff00000007b3e7ff3ff7ffb38000cff80001e3c79e3cc701e3c0078f30000f3e3df1ee3a0f3e3e3c7b83cffffffffffff3f900006cd00060364cb265496036410c994003ffc001ffffffffc0007fffffe000000fff8000000003ffe000
  | 2, 6 => 0x36106683340036107de0cd00003c78f3c798e0007800f00600301be65f32e48003c00780300193df32f997240000000000000000f7e80037d000f7fe000fffffffffffffff83c78f8f1e60f01e3c79e3cc701e000078f00000006cd0002da0006c20000844
  | 2, 7 => 0x36680016d000fffe000fffe0364cb2654900000000000000000001fffa480000007ffef760fc03e01f03c0fc03fc07c03fffffffffffffc06c8219328007b3e7ff3ff7f8000000000000301b265932a4b01b27b8000f778fdf3ef1e6398fdf3ffc7983c
  | 2, 8 => 0x78f1e000000078f1f00000007ffffffe65c97fffffff99600327be6400000327be080000001ffffff000001ffe0fbc000000ffffff800c03ffffffe0030018000000000001fcffff366fffffffffffffffc003c007803001fffe3cfffe39fffe3e3fff83c
  | 2, 9 => 0xffffffffffffffffffffff0001b0833419a369b080000000000000000000003ffc1f7fffcffe0000000000000fe03fffffffffe7fff800000fe7fffe0000007fcff37f9bf6ffcff08fe6ff10e00d806c0580e00d801b0108180d932c9952580c0000000000
  | 2, 10 => 0xffffff830461ffffffe0c10207fffffffffffe4f7c100000003fffc01fffc03fffc007fff0019fff3ff9ff3f9fff063e7f804c06c9964ca92c0000019000007ffe4cbffe007ffe4f7fff800321b265932a4b21b27be4caf76001fff000000001fffc000000
  | 2, 11 => 0x6680006d00000000000007cf7fcbfe5f97cf7f10ff97f03203e01f00e03203e007c030000c1e3cf1e6380c1e3e3c7983c000000000000000c9ee000bddfff9b37ffeb6fff9b08fffa110fe40006cd000fe40001b34001ffffff000001f0dffdc000000
  | 2, 12 => 0xff9ffe800000ff9fffe0000000000000000007ffffff0669ffc000001ffcff00000007ff3ff80000000000000000fbc0007ff078f1e78330c078f1f1e0cc1e7c07fcbf81f97c07f10fe07f03ffc387fff38fffc383fffcf87fffffffffffe0000003ffe000
  | 2, 13 => 0xe18000e30000e0e0003e19fc9b34d9ab69fcffff366fffc000000000003f87ff7ff37ffff0f9f3cf9de60000000000000f870e0070ce0f870e001c33e003c80f407a0e83c80ff01e80fc1fc01a03f0341fc07780fc07ff0dff2fe07c1f0dffdff81fc0
  | 2, 14 => 0xffffffffffffc8608001020001fc8334d9a369fc83083668113ffcf9e7cf7bfffcf879f3df8f93c000f9900193c0003e64000000000000000fffc9effffbdde036403265406036400c995e03e1bfe5ff2fcbe180007fc8001f0e1ff0e19fff0e1ffc3867ff
  | 2, 15 => 0xffffffffffffffffe31fffc227ff8307ffe30fff8300fff8103ffc001fff5b7ffc0007ffd088000000000000000039c0007bbc7ef9f7cfb9ec7e0001f3e0007fffffcd9ab6fffffff366a110fe4d9a000000fe4d8400000000f1e3cf1fe3e0f1e3e3c7f83f
  | 3, 0 => 0x301060830461301060e0c13e1e0360c32650860360f7c995eeffffffffffffffff27bfffef76031e30f18620031e043c61800000fff80006d000fffe0003ffffffffc386007ffffff0e18003fffffe00007fffffff800007e0f1e3cf1e6380f1e3e3c01800
  | 3, 1 => 0xffffffffff83060f30790e03060f8c1e40f01e3c7fe3cc7c1e3c7ff8f307f80d932c995258019000000000f06cf967caf2f06cfef9f2bfdfc07f03fe5f97c07f00ff97f00d801980cc1b0d801f78330ffffce1cf0e79dffce1fbc39e7ff
  | 3, 2 => 0x78f1878f310078f1e1e3cc1c7c3870c380707c387070e01f001e407e00d07c1e407f803407e0fe03f00681a0fe03fc01a03fffffffffffff36106100cd0227ff9f3cf9ef7fff9f083e7a113ffffffffffffe03f807f03f81ecf9ff0668dbecf9ffc19a7ff
  | 3, 3 => 0xff8fe07ff3e0ff8fe01ffcfe07fffffffffff8000000366a113e1b265ff2a4be000007f00001fffffffffffe031e043c61800fffffffffffffff07dffff3ff80000003867180000000e19f0cde7dfbe3cc70de7dfff8f30780f183cf1e4380f183e3c7903c
  | 3, 4 => 0x3346d00000000cd3ffe4f7cc80000064f7cf70000000de7dfa0cd1b4de7dff8334ffe7f3fff366ffe7f3fc60d9b84436100603340c36101de0cd3df8001b37fffff8001b08ffffffc000000000003ffffffe4caf77f0dff2c99525f0dffdf2657bb
  | 3, 5 => 0x378f7e000000378f7f000000000078f00018e00078f800060f0000001efddf40000007bf7ffe0f200d00681a0f2002001a004fffcff800000fffcffe0000001b08003fffff9b08000fffffffe183841c238be183838708f866c20cdfffffe6c20fbfffffff
  | 3, 6 => 0xfff006fffc0dfff0011fff0027ffffffffffffffff18fffe110fe4d9bfffffcfe4d847fff0886f26cd366ada6f26c20d9a844c06c8064ca80c06c9cf932bdde3f64cbe7d4903c0000f1e00001fc07e03c0701fc07f80f0079ffffff066819ffffffc19a03c
  | 3, 7 => 0xffffffffffff078f001e3cc007ff8033ffe067ff80e8fff80f0d871fb8fd9f4d871ffe3f6fffffffff0668dbffffffc19a044ffefff000000ffefffe00000060364cb265490000000c180003e1c3860c1187e1c3838304f87f0e0000e1801f0e0000386000
  | 3, 8 => 0xffffff800392ffffffe000c007b383373fe36fb383efcff9fff21be65f32e4b21be087ccb00180df32c9972580df3df265fbb00001f80001f00001fe00001fe030003264000000000000000301b26583084301b27be0c2f7780df32f997240000000000000
  | 3, 9 => 0x7ccbff0000001f32fffffc7ff3c798e7fc7ff8f1e60f301b265fffffc0000000000001fc20cdfe68dbf000003f80000361066ffffff00000000000000000003e65c90000000f996000000001ffff800000007ffff81fce1cf0e79de0000000000000
  | 3, 10 => 0xc9ef997fffffc9ef821ffffffffffffffffff83f800001f8000fe7d9becddb4fe7d847b37089ffffff081105ffffffc20400036106683346d30007ce0c03fdfcfffcffe7f9fcfff17ff9ff0f01b264000000000000000000180d932c8050180d93df2017bb
  | 3, 11 => 0x79006ffffff0790011fffffffffff34000007ffffef000000001c00600300c01c003800c0066c20cd0060186c20fbc01803cffffff800000ffffffe00001c7fffffffffff80f00100190003fffffe000000de7dff8000001ffffff0668dbffe000019a000
  | 3, 12 => 0x379f7ffefdfffe0364cbfffffe0364f7ffffffc000001932a4800000064caf76001ff20007e4001ffdc001ffbffffff800000f80fe000000007fffffc000007fc7ff80000003fffffe0000031fbe7f800000000003ffffffe00003ffffffff
  | 3, 13 => 0x60c00000001cf8303ddfc3ff0ff87f1fc3ff07fe1ff0fe003801c0383e003800700f81f0dff2c99525f01fc00000000ffffff870ce3ffffffe1c33e1fc3870c000007c387070000000d8419a0cd1b4c0000003000000000000000000fffffc07ffff
  | 3, 14 => 0x3f936683346d3f936100cd0227fffffffffffe4f0000f990003e1b264000003e1b27b80000006f20cd0668da6f20fbc19a7ff36106683346d000000000000067f7cfbe7dcf67f7cf8f9f60f0063c61e30c40063c0878c3001fffffffffffe001f040001800
  | 3, 15 => 0xfffc9964ca92fffc9ef932bdde0f7ccbe65c960f7c10f996003fff200000003fff2000000001fffffffffffe0000003e658000000007ffc6d0000001fff3ffe0300000000060300e70001eefe03f81fc0f83e03ff3ff03ff600000000000193dffffe65fff
  | 4, 0 => 0x78f1e78c310078f1f1e30c1c60064c32614860064f0c985ee3fffffe0005b7ffffff8001089ffe000ffff25ffe0003fff8000000001b356d00000006cd4221b0833419a369b083ef00000001e3c79fffffc1e3c7c7fffffe000000f1e6380000003c7983c
  | 4, 1 => 0xffffffffffffffff001fffc007cfffcc000007cfff170000003d9c19b9ff1b701800064c8001f0ffc0fe1fc1f0ffc03f87fc0f870e1ffcff3f870e0fff3fe1e3c7cf00000063c7cf8000000000000003f07c00000000fc07e7c20cd0668da7c20fbc19a7ff
  | 4, 2 => 0x36106680300c36107de00c3df83c78f00000003c78ff000000007806403204807800800c80000c000cfffffe0c003a3ffffffffffe07ffc00ffffe01fff0007c07fc3fe1f87c07ff0ff87fe0000000000003e1ffff870fffffffffffffffe7020c00182040
  | 4, 3 => 0xf81fe0ff07e1f81fe01fc1fe01b0833419a3683000000060003e1c1821c3187e1c183870cf87fffffffffffe0006c20000844078f1e78f31c078f1ffe3cfdf83c78f3e7dcf03c78f8f9f60f0000000000003d9f3ffe7fefffffe000fff801ffe0fbfffe7ff
  | 4, 4 => 0x78f1e78f00c078f1f1e3c01e7c07f03ffffffc07f00ffffffc000001fc0f800000007f03f81fffffffffffffffe3e3fff83c078f1e78f31c000f1e1e30c1c1fc9b37fffff9fc9b08fffffffe03f81fc3f8fe03f807f0ff87f3fff3ff9fe7f3ffc43fe7840
  | 4, 5 => 0x36106683346d00000000000007ffe4cb265497ff8000000000301b265932a4800300060020006c20cd0668da0c003bc0187bfffffffffffffffffe01ffffe00000000001ff80000000007ffc1e3c79e3cc701e3c7c00300786c200c0668186c203a019a03c
  | 4, 6 => 0xf67cff800000f67cffe00000003f80fc0000003f80ff0000000d8419a0cd1b40000738000f7780d830c9942180d83c3265038fe1066ff346dfe107dffcd3ffffffffffffff8000000ffffffc18401a00d034184077803407ff0dfc2fe17c5f0dfc03f85fc0
  | 4, 7 => 0xc9ef821f32c007ffffcbffff97fffff7fffffefffffff9ffbffffffffe7feffe0000cd0000da0000fbc0007ffffffffffffffc06c9ee0000007b3e4cb3ff497b3e4f7cffdeefffbffdffeffbffbffffffbfff80d932c8050180d93df201780
  | 4, 8 => 0x36006603306c36007d00cc3fe7fffffffffff80060f0c1840e0d8419a000000d841f78000f760f1830f1e4200f183c3c79038ffffffff0000ffffffffc00001b0fb37d9bb69b0fbeff66fffc1e3c798308401e3c7c60c207180d932c1842180d93df061038
  | 4, 9 => 0xfe7ffffffffffe7ffffffffff83c78f3c798e00060f0c1840e0d8419a0cd1b4c001800300f80000000000001f0e1c1c3867c3c7ef1e7cfb1cc7ef1f1f3ec1e7c364cbfe5497c364f7ff95eefffff9bffffb7fffff7fffffffffffffffffffecf9fff3ff7ff
  | 4, 10 => 0xffffff830060ffffffe0c03e07fc78f3ff98e7fc78f8ffe60f3fffffffffffcde7dfffbf7ffe0f1e3cf1e6380c003a001803cffffffffcbf2fffffffff2ffd8000000000000000000fffffffffffffffcff3fffffffff3ff80f1e3cf1e6380f1e3e0000000
  | 4, 11 => 0xffffff800000078f1f00000007fffffffff497fffffffffdeeffffffffff1b7fffffffffcffe0000000000007f26c20d9a844fffffffffffffffffffe3cc1e7fffffffffffffffffffe07f03dfffffffffffdffffffffffff801900c80501801939f2017bb
  | 4, 12 => 0xfffffffffffffe1ffdffcdfff83c78f3c780003c78f8f1e000018001800000018007400000018fd932f9f5258fd93dfe7d7bbfe1fe683346dfe1ffde0cd3ffffffcfbfffcf7fffcffffffefc003f80000f80003f800003f81fffe3cfff801fffe3e3ffe000
  | 4, 13 => 0x7801e00f01c07801f003c01e1bcf8f3dfb8e1bcf8f8f7ee0f0003264000a4800327b8002f77ffffffffffff8fdf3ffe7dfbfc78f9e7cf39cc78f9f1f3cfde7fffffff9bf6ffffffffe6fffffffffe00000301b27b8000001fffffff7eefbfffffffdfbfff
  | 4, 14 => 0xfffc187ffe10fffc1e1fff81c7fff8f0000007fff8f80000000d840000cd000d840738334f77ec39cdce6ddbec39fbf39b7ffffff7effff7dffff7fffffffffffffff201407ffffffc805e03ffffffffffffffffff8334ffe00c03201902400c03dc06403b
  | 4, 15 => 0xffffffffffffc00c801900bc07fffff3ffffe7fffff8ffffff301b265932a4800307860c2071fffffff1e001fffffffc78000fffffffffffff86ffefff2ffdfffffffffff07fffffffffff0000000000000000007380000000000000000000000380000038
  | 5, 0 => 0x7f00000fc0007f000003f0007f0ff37f81f07f0ffeffe07f03d9f3ff932a4bd9f3ffe4caf77fffffffffffe6000c001807c000000000000007f01fe03f01fffffffffffff80000e70001eefffffffffffffe1c383870cf87fffffffffffe6c20fbc000000
  | 5, 1 => 0xffffffffffffff8fff1ffcffe7fffffffffff83c78f8000000301b265932a4b01b27b80000006c20cd0668da0c003a001803cfffcfffffefffffcffffffbff80060c00000000060f00000000183c19e0cc30183c747833079fff900fffd01fff9003fff780
  | 5, 2 => 0xffff1e78f31cffff1f1e3cc1e7fffffffffff83000e800600f3fffffe000000d841f78000001fc3fc0fe6fc1fc3fc03f9bfc0ffffffe4c800fffffff9320007ffffffe7dcf7fffffff9f7efcde3df9efcdf0de3dfc7bf3ff980d932c99524000039c0007bb
  | 5, 3 => 0x7ffffffffffffffffffc995eeffffffffffc73ffffffffff079fc3fcd000001fc3ffbc00000036106683006036107de0c03e07ffffff061087ffffffc1840e3f83f99fccfb3f83ff47f33ff9ff3ffdffeffbff3ffffffbfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 671 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 671 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 671 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 671 then wireAt i else 0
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
  | 6 => 14
  | 7 => 400
  | 8 => 336
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf6e436e7f4616d0cda258844b802246bae4e95aea1cecdb8895281377e65ac5f5397152b4fc933394d9827f344c61ccf1cdcd09704338ba2
  | 7, 0 => 0x297ddec9289256b127bd8cfe27b71d742763fe5f274327e32604191425b8ea7e25018efc248a766323aa150623981680232dfb76231151c22194411820e0c95520d44a15201b7f3d1ecc99401ebb6f221deaf3f31d4ba48b1cf51ab41caf01861c9899fd1c885ade1bbc7f2a1b0398801a7c3e521a64ce4919f6988818fed03b17ab9634171fe5ec1710aa98165ad6cc15a56327148a79f0146ac20b137d159a132dedb512f0a6e2120d0f3e118dea881155d4ae113af74d0b48effc0b30cb8d0afc95d40ae567ad0a6e173a09d1cbb00983d0930891d3ec0847990706d3b6a905b2248e0587632c04c274a202d6b59701c0a2e701a834d5019b0ddb00e34541
  | 7, 1 => 0x4deb8f024d2550e94d21f0954d0f6d064cdd8def4c3883bc4bd606374bad496e4ace0da249f3578a49dd75b749432ed84935f30748f6e8af48eba98648a6f855485aadf047bb4e754772ad2b47544eb146ccef2a46516fa545ec0c414519501c4405252043780cde4345d1d1427382b74262d82b42502cdc421dfd19420c42fc40f555e2407d2a90407c8821406ff8b6402ec0493ff10bb73e64f3fa3dbcee893d46296d3c2ee0bc3c2edc523bf15eaf3bdd40a63b00679639818752383f350d368252be357fa902356cfdb33315346130f8a76830c18748305d900f2f3605002e36586b2c9c7e462c5edd722c2388a02ba14e5f2b3cd3fb2a4594b829e34875
  | 7, 2 => 0x77b1e1af771bb92a75f9ddf475f169c575ae762f75904a58748a805b744b2fc673f94fba73ed845973bfa58873b93c3b735622a371e38252715367b170ff8aad70c409cc709007b36e87f4876e13287e6d80e6b96d53d52f6cf2dada6cf2899a6c9a43636bc0c0fd6af397156a5d6d8d694e86156834ef7c6810395f66cad1d96494b5b063e0daa361c56d4a613ae8b1601628c45f57bf115e1597525dd1ec855d81b6995bcfa0de5bc1c96e5b5bdba75a75049159f28e575783654a577f56e1577cac4656b5173b549072755476faa354643dec5455dc545443ce5f5421da3b53e2c5295379397452c2d7205295139752052695506e1bf94ee9b0574eb5e436
  | 7, 3 => 0xab440239aaaa1b96aa1d5a1ca920f00ca8be96eda890d603a76f3fb1a6ee7dbfa4050625a20951b7a11191f4a025d6c49f0023059ee3386b9d7d2b439adddd159a1ae87b98c4220c98053683979656a297332a1495fee26795f34f3593b6f3a19250f5f591853520913362cd9021a2cd8eaf71d78e112fb38d9ed34a8cb2c2948c5bedf68ba4b1028b3519de8b313f37890870db88db1f0e87ef607b85ad787d847892e4840328a083b3d1098376031f815d8ac98159c9f0800a23d07eed86c67ee850bf7ebd748f7e0913087d91a5347cfd474b7c55f4947c19601d7bf0e1537b92d5907b6994847afae88b7aad131c79a807f8791ceecd786f453977dab3ce
  | 7, 4 => 0xd42be58ed3b34fffd3628168d2c583e7d2863bcad27c8f94d225369ed1d9204fd130158dcfd514a5cfb04a49cf1ff9efce860bb7cdd53e1bcd886acdcd3d5fe9cc591d3acbdbb1fdcbd11ae8cb639ac7c94815a8c92fcd1bc91bed65c90f67b6c81bdad2c65cab4dc653f241c53f4ba9c4e86bb0c4529e39c3acd314c2b9eebec10650aac000232dbfa908e1bf842d54bf2e94b3bdf67486bb8f9513bb22517ab9eb58bbb94a176eb84a5fdfb777c4cfb6b87180b678c9cab6595b28b6038571b5ffd66bb5f606e6b5f12616b57f72bdb437547eb2998481b1b9ceebb1a7239cb0f7444bb0b58761b03607c1afe962b7aee6cad0ad2a5e06ac65e7a8ac5bd2c7
  | 7, 5 => 0xf7335d8ef72cb833f6e436e7f63054dcf59ee1c6f55246cef44186f1f33f23e8f2f4103cf2801299f27a2297f17fe4c9f09c7637f0980234f06e3af4ef3c85c6eef8994eee9f484bee9af336ee5c41c7ee587d50ecb0f16cebcdba36eac088c8ea658931ea5f4cd6e8e2c26fe7c71a9ae75f86afe6cb2dc4e69c1567e689154ce668c321e5e7e021e5d3c32de53031e4e52a800ee503930ee3f09fa0e3abdd9de3a95162e399324ee38016cee362e40fe2465c03e0f0d7fce049e7b2df752a01ded9db51de2a1898ddf1c139dcd3cf97dc13efbcdbf4f892dbef145fd9c529f5d9c165f0d9690896d9616ea0d8c49050d633f60ad59032fad5669d3bd4a27a0d
  | 7, 6 => 0xfefe296bfeda9194fe9a5094fe956b08fe3e28e3fbdf11d5fbac7233faa06856fa0f843df9fe96e8f982b92ff905cab7f8fa423df8df323ff893c2a6f8458c3c
  | 8, 0 => 0x316d48f4315793513011811f2efa42272eaf12402e8161812dc2dfc42b6edaf12b61d0852b3cd3fb29dfd536299e18fb28c93b4a2763fe5f26f7bebc2651bd62260db4f02603f20d23c8f7f12301d1c922b25479227957f720e0c9551f54e0291d6cc1251cca14431bfa5e071b87837d1aea0a4d1a8a871e19d9378519cec221194af0fa191da05117beeb92179e925317876dcb1713170e165c071915d5932115c9f8f4155c76d313e03d4013d5d67113753dcd12859ef01203cd3d118dea881133706110fb98ac0ebf39420ebc67fb0dd52f760bfe0a830a944c7d0a7c280e0a79ceff07c4f17b060b2a7f0542e9eb0335e21d02364b0c01dbcf0800e490f2
  | 8, 1 => 0x5eb5aa6d5e9808fb5d220a4f5c746d025ad971495ab1743c5a659f5158d9d4175843cc145783654a5709eed656cab36256bc14ea55eec6f45509264153af9a6d53a138d5536d36bc52d9dbb352c2d72051e8ca485169f3c25146eedb50a5f51e506e1bf94d654bd94d24897f4ace0da24a46c813492793734732c7a1451890474464ac9d43007ac4426ce24241bedf3841579f7d40f5ba42402ec0493ff68f7c3f3c68383f2081f13eaffdf93ea9d6383e8e344a3e70b6583d421e443c82caf53c1a0eb13bef7fd43b7a38d33ab903833958a0f338b59803378e462f3674907336703f89360b2631343d60ba340a2dc33380ffa7326090e231e4c1ee31caa44b
  | 8, 2 => 0x8a80765f8a31c0758955c91a887fc31787d44ae6873abcfc86ac8cc885d2e5c485618e778245fc6c81a96b4a81825f16815d8ac97ed6088b7c5139427c19601d7ba151157b71e4607a915ed17a73dcc57a22dfb979bacece79413ee2789c2ad678684b4e781bbe8877b1e1af775fe21d7656ba3b75df2cbd758352767546e97a7506df3b74b9889f74a6dd507432ac4a73d65445712eded3712464306efb5b9c6db13d6a6d7021b16ce1db266c7230226be59fe46ba28d866992b6f76990f250698745fb696c7d4d68cac957687be4eb670c27f96633c4bb661c891c65a9e554657e3cb1653f837664fe0ced63e0daa3632cf898621093cc615fcb71613a5556
  | 8, 3 => 0xc1da9248c1a17268c1162fb5c0b1d38bbf932072bf203be4bd29a123bc493651bc46379fbbec2fc5bbe65413bb73ec4ebb3c7291bac7e909b94a71c2b91526ddb8d96746b54ee1f2b5416367b359fd8cb1b9b89cb12b8a76aec60e88ace824dbaba72f48ab8343f3aaaa1b96aa8f5ebaaa83b7faaa179779a9167427a854886da6c36e48a68a021da6789a11a54897d8a3bc95ada31aba40a2856c09a02f27be9ee3386b9e7fde839d74f3089cdd70839c702a6a9a6fb15599563c299953801d9856c76d973ed5bb9710f95095f6170295beaa369575775e954bd84392b76c1d92271bc392251e76904481bd8ed83cbc8da96a018cf5db518bfe1f158acae67e
  | 8, 4 => 0xf4ea3e47f0cb414af0ca0198f0974715f09436ceee43f5cfed85d66ced4cb68ceb937f53eacb8008e9b0e5b2e98d012ee90c618ae7919837e6b6c017e54a75efe548998ee3e7eb29e3db6be9e39c45fae1b418c1e052c65fe02ff8c6dffc3c88dff6d8e6dfdc66f4df995cf2df7e4a35df2178c2def13f23dec9a6b6dd4e61d9dbed6b78da3bba91d9ce1a0cd8a178c2d87c10cfd85ec19bd7cba5ecd6f86189d64c5e49d5785759d54d50f2d4950c5cd292fa8ed170931fd12c9509d0a58c92cf1ff9efce88a557cd75390ecd3d5fe9cb56f0a8cad798a1cacc134fc93813c2c8056c20c749d4ecc65b5b62c4fea445c2f82f95c2bc3d74c25b793ec24a4dcb
  | 8, 5 => 0xff4ee851ff42f187fefe296bfea82cddfd6b0a0dfb4c7a98faea3f8cfa6270ccfa15893bf9305a69f7071055f6ba45b7f65a6128f6201f8df6177178f586e753
  | 9, 0 => 0xdec9a6b6904481bd6992b6f73f2081f131caa44b19d9378513753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x308100840800000061020108100840804204021020108100840804204021020108100
  | 7, 0 => 0xb0808000040000400002000010000080000002101000010000040000400001000008000080000400002000008000000420200001000010484040000200002000008000041c2020a101000000000040000406101
  | 7, 1 => 0x10000041c20200002000008584040c20200000000008284040000000002000010000080000200001070808000000000200002090808584040c20202101000000000040000400002000000000000000000002
  | 7, 2 => 0x800008000000000200000800008000020a10100000008404000040000000000000000000040000100000000008000040e10100001038404000020610100001000000000000000200000000004242020e101
  | 7, 3 => 0x4000041210100000800004000040000000000800008000040000100000858404042020000100001000008000020a101000000000000000400001000000484040000000002000010000080420200002
  | 7, 4 => 0x10808000040000200001000008484040000400000000000000080c2020e10100000800000000020000203080800008000040000000001000008042020000200000000008000020e101000010000041420206101
  | 7, 5 => 0x81840404202000020508080000000002000000000100000800004000020b0808000080000400002000010000000000200000000008000000000016101000010584040420200002000010000040000406101
  | 7, 6 => 0x10000080000400000000010000001420200001090808000040000000001000008384040000400000000010284042c20200002000008000080000200001000000484041c20200002000000000080000200000
  | 7, 7 => 0x8000040c202000020000080000014202000000708080000804202061010000000000400002000000b0808000080000202101000010000082420200001000000000000000400002000000000000420200002
  | 7, 8 => 0x3080800008000020a101000010000080000200002000008084040000200000000000000080000400002000000000082420200001000008000040000400002000000000041420200002000008484042c20216101
  | 7, 9 => 0xb0808000021020000000000008084040000400002000008284041c20200001000010000000000200001000010584040c2021210100000800008000041210100000c204000000212101000000000040000400001
  | 7, 10 => 0x10000002420200000000000184042c2020000201080800008000020000000000000000000040000000001000004000000000101080800000242020a101000008484061020000000050808484040000216101
  | 7, 11 => 0x8184040000206101000010000002c2020a101000008000081c20200001000000000000000000000000008000000c20202101000000000040000400002000010000001c20200001000008000080000000001
  | 7, 12 => 0x800004242020000200000800000000021610107080800008000020a101090808284040000400000
  | 8, 0 => 0x82420200001000008000040000400000000008000040000200002000008000001420200001000000000000000200002000008584040000400002000008000040000400000000008000080000400000
  | 8, 1 => 0x1000000184040000200001000008000040000200002000010000040000200002000008000040000000001000008000080000200002000008084040420200001000000000040000200002
  | 8, 2 => 0x80000400004000020000100000000002000000000100000400000000010000084840400000000000000000000400004000010000002840400000000010b0808000040000000001000008384040000400001
  | 8, 3 => 0x8000042c20200001000000000000000200000000010000040420200002000008000080000200002000010000080000000001000010000040000402101000008000000000200001000000000040000200002
  | 8, 4 => 0x80000400001000008000080000402101000008384040000000002000010000080000206101050808000000000400001070808584040000000000000000000000000400001030808000040000000002
  | 8, 5 => 0x10000040000200001000000284040000400002070808000000000006101000008000080420200001000010000080000200000000008000080000000001000010000040000200000000008000080000200001
  | 8, 6 => 0x1080800008000020000000001000008000020000000000800004000020000109080800000000020000100000800004000020000000000000000000020e101000008384040000206101000010484040000400001
  | 8, 7 => 0x8484040000200002000008000041c20200001000010000001420200000000000000000c202000000000000000800004000000000080000400004000010b0808000000000200001000008000080000400001
  | 8, 8 => 0x828404000020000000001000004000020000100000800000000020000100000800008000040000200000800000042020000100001000000000020000109080800008000020610100001000004000020a101
  | 8, 9 => 0x10000040000200001000010000040000212101000000000040000400000000000284042c20200000000008000041c20200000000000584040000206101090808000040000200001000010000000000200001
  | 8, 10 => 0x8000000000216101000008000040000400001000000000000000200000000000000080000400001
  | 9, 0 => 0x40000200001000008000040000200001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 253 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 253 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1381 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1376 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1381 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496)))) (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))) (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672)))))) (range_split (range_split (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split z7_816 (range_split z7_832 z7_848)))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))) (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))))) (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104))) (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split z7_1168 (range_split z7_1184 z7_1200)))) (range_split (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376)))))))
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
private theorem z8_928 : ∀ i, 928 ≤ i → i < 929 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 928 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 929 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448))))) (range_split (range_split (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560))) (range_split (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)) (range_split (range_split z8_640 z8_656) (range_split z8_672 z8_688)))) (range_split (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864)) (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 53 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 53 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (9591946322570154591236581080258011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95966__k11_aux

theorem PEqualNP.Outside.V_meta_95966__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946322570154591236581080258011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9591946322570154591236581080258011135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95966__k11_aux.upper, PEqualNP.Outside.V_meta_95966__k11_aux.lower⟩
