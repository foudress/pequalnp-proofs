import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99383__k11_aux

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

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xfffff000f0000000fffff000f0000000fffff000f0000000fffff000f0000000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffccff00ffccff00f0000000f0000000ffccff00ffccff00f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00ff00ff00fffff000f0000000ffffff00ff00ff00fffff000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffaaffaaff00ff00f000f00000000000ffaaffaaff00ff00f000f00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffaaaacccc0000ffff000000000000ffffaaaacccc0000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffaaffccff00ffff000000000000ffffffaaffccff00ffff000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffaaff00ff00fffff000f0000000ffffffaaff00ff00fffff000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00ffccff00fffff000f0000000ffffff00ffccff00fffff000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffaaffccff00fffff000f0000000ffffffaaffccff00fffff000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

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

namespace S_94
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 28), (12, 76), (14, 30), (14, 78), (18, 82), (20, 28), (22, 30), (22, 86), (24, 28), (24, 88), (26, 30), (26, 90), (64, 72), (66, 74), (66, 82), (68, 76), (70, 78), (70, 86), (80, 82), (80, 88), (84, 86), (84, 92)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 18, 20, 22, 22, 24, 24, 26, 26, 64, 66, 66, 68, 70, 70, 80, 80, 84, 84]
def r2sG : List Nat := [72, 74, 28, 76, 30, 78, 82, 28, 30, 86, 28, 88, 30, 90, 72, 74, 82, 76, 78, 86, 82, 88, 86, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [77026317966408, 24250565150748, 77060539959378]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11111111111111110000000000000000, 8, 72)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_109 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_109 : Lower dom_109 roots_109 goal_109 6 :=
  lower_iso isoMv_109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

def isoMv_115 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 64, 72)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (16, 48), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 48), (33, 49), (33, 97), (36, 44), (36, 52), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (65, 73), (65, 97), (68, 76), (69, 77), (69, 101), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 97), (96, 104), (96, 112), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [8, 9, 12, 12, 12, 13, 13, 13, 16, 17, 20, 20, 21, 21, 24, 24, 24, 25, 25, 25, 32, 33, 33, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 65, 65, 68, 69, 69, 80, 80, 81, 81, 84, 84, 85, 85, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [72, 73, 28, 44, 76, 29, 45, 77, 48, 49, 28, 52, 29, 53, 28, 56, 88, 29, 57, 89, 48, 49, 97, 44, 52, 45, 53, 101, 44, 56, 104, 45, 57, 105, 72, 73, 97, 76, 77, 101, 88, 112, 89, 113, 92, 116, 93, 117, 97, 104, 112, 101, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [27544316031004, 45445676084296, 110312161090864, 40739195596844]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xcfc91526ce189fc08b63455073bf584e20e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888888888888888888883030303030303030303030303030303cccccccc00000000cccccccc000000033330000333300003333000033330000cc88cc88cc88cc88cc88cc88cc88cc8b3003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x3000300030003000300030003000300000000000cccccccc00000000cccccccc0330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x542a7064217906541780654276065432106
  | 7, 0, 0 => 0x5421706
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3336e39b8cb8870f1ff07fc303fc000fffc000000ff00000fff0003336ff9bfcbfc00003f00fc0ffe3c3803e00f3f3ffffc00000000
  | 0, 1 => 0xfc03fff0003fffffffffc0ff03f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x27336e39b8cb8870f1f607d8303feaa4fffd2ad224ff01253fff246f77fffbbfdbfd2556ff28fd4ffe3c3827e09f3f3ffffe48490093
  | 0, 1 => 0x105060928254fc0155b0002d52dedaa900d702b00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x4cabd843
  | 6, 0 => 0xd61221bdc3e03a50aed23dd2ab927ca75ee3a7ef5c549113328aca9e159f1e9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x9416
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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

def isoMv_126 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 75), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 48), (17, 49), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (33, 49), (33, 97), (34, 50), (35, 51), (35, 99), (36, 44), (36, 52), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 72), (65, 73), (65, 97), (66, 74), (66, 82), (67, 75), (67, 83), (67, 99), (68, 76), (69, 77), (69, 101), (70, 78), (70, 86), (71, 79), (71, 87), (71, 103), (80, 82), (80, 88), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 97), (96, 104), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [8, 9, 10, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 65, 65, 66, 66, 67, 67, 67, 68, 69, 69, 70, 70, 71, 71, 71, 80, 80, 80, 81, 81, 81, 84, 84, 84, 85, 85, 85, 96, 96, 96, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [72, 73, 74, 75, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 48, 49, 50, 82, 51, 83, 28, 52, 29, 53, 30, 54, 86, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 49, 97, 50, 51, 99, 44, 52, 45, 53, 101, 46, 54, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 72, 73, 97, 74, 82, 75, 83, 99, 76, 77, 101, 78, 86, 79, 87, 103, 82, 88, 112, 83, 89, 113, 86, 92, 116, 87, 93, 117, 97, 104, 112, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [47395218660400, 78130141338696, 110317432689200, 15831906738504, 47343879335980, 27544349717020, 78233083856993, 112249630961746, 73783634697289, 46291412131120, 112215808100396, 93626449801313, 78164363331666, 25354908609564, 29751962775580, 112266876301394, 14659111244360, 78250669845576, 78233220558945, 25353849678876, 110312194645296, 24628539121968, 93524109445148, 112455383260257, 112318144596065, 42945765716012, 42979991301168, 13555304583752, 93576170129436, 112336301082668]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 13
  | 6 => 237
  | 7 => 956
  | 8 => 466
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xaa686d858c63ec467f0a64686a0d48dd600c16884c01fa6540ca1ea33c161e39324e0a3d2ce99f1a292e07591ad6f12d070c00a7
  | 6, 0 => 0x2128948e1ffef6931e95c18b1da5d55e1cdccd841c478a001b879b301b768d591b09a1551a90d5fc1a0da0cb18c8a44c18c2255b17f6bf5a17e6ffa417c0a664168a07df164b890015d7c7e7148873d912b70b7a12232d6f1116682e10efeb961093fa8c10240eed0fc8e3750f99ff5f0f8cb0250e023a830cf6a6090ce1ac320c00229e0b1dcd5e0a7b086b0a68f0980a4d0ea90a27e45f094abad209110bf5090186f308c8eb0c08c3836408029a9607d328c707af6d1c073f542b0715644e07002cbc06ce70a006ab48c8066ea1120550047c04bb1a54047949ec0446687203de13d50382734503060c650286276a01dccffe01d1c2de011f497a00bf39b2
  | 6, 1 => 0x58db34e958426c775646037054cafbda540c6b0f540ba58153c6665a53552ace52d0678a51b15b8751adb5ec51285e5b507b85384f5f9c644edf1e1b4ec283724e1a6a274d859be34c6a15604a219f00499c2eac484161d9482fdca247a794ce477dc5fa46b77aa546396ec04621e82f4545a4dd439d12e642eb5ae342c89ff5425af3194149f178413dfa133f7388543ecc36153d8f8fb43d35d6633beaa2473a846f6b38b57cd6376aadf7370608643701c37135c7a0e53401303433e0d1682fff8f642ed562e42c7b95dd2c237ef42c070c552acb9da52774d75b2672ca132669ca6d260d3dc7251ff509245c97b5236c6e4b22f5b58f2210c89c21c5bdb8
  | 6, 2 => 0x92a315ae9269bbce918f024e8f55b62b8ec7f8698e6383d38d63680f8cdb9e198c7c6bdd8937de478891b9498546c1048522f230843a06a08435e2c081e5f22080f60b828079a4a2801c12347ef790a57ee341ba7d6d85ff7cb28fc47c3e55c07b7200e878bbe71473e9c78473a993ef708979d46fb22fdc6efe9dfe6e583c636e39172a6ccbbe1e6a93d4286954364566b420ba65ccccb365c65e0d6554e65d649f018564229aa5633eca4161f247f361d6f30d60da4eb86095e5b96085c7cd604f5d7560463cae5edbb2e15e1a99d95de3f8d55c8999365c1bd6555b2ec6e55aef8d5f5adb45d35a735cbe59e6b19c59b6fefe597f0d975920948c58fe034b
  | 6, 3 => 0xf4989adbf114dd9ded92e558ebef3f79e9f8a588e45a75e5e0b5de3ddecb2d2fdca9fd89db69c39ad9100edad891757ad12d4ba0cf7b6191c869808dc61cc5c6c19ef1bdbbf94bd6bb2d8f86ba1adc78b96108cfb89b5960b8794344b39cf469b0e86f75b0a25133ac84055fac47e029abd956a3a9ba720ca77c436aa73c8589a4f88d86a1e0b8d0a0cd0c269fcc06209e205e2f9de1e90d9cdaca17990b88d498ef442198db96b09824da23957323c8954cc2f6
  | 7, 0 => 0x97cf25e097a662109451ef7089a90f10891d3ec08809e4907dca6b806f3af7a067fba65067b72fa0679547206702c4b062b9c97061fa5300608837d05f64e7405f3d59705cd0c7905c8b603059368410575ad68056c0a5805566afd054191a105382aab04f632b004ea104704e9f38404cf500a049e4094047e33be044817e303e2399003daefa103688d650352193f0350ee2d031d1f5b03037fac02f6ee5302e8b61002b3099f02af43b6029be8b602884e5102800ddb027506100217769f01f2ab5901db182601d9bbc601b41d420187ef96016d44580162624001368109011690d800dc2c9a00c6e6fa00b1af680076f4bb003959e7002483ea0016ae53
  | 7, 1 => 0x11212c48110d8600110a1a1b10ff583110d4186210c7b21210820ec2106f59aa0ffd0bac0fb83edd0f951dac0f69e99c0f5e160e0f5ad0bb0f4dab8f0f0c76f70f00e9b30ef3b7fd0ece68190eabc3290e9ae28d0e6fa2b50e61abcb0e617db40e150fb00e0bb6c30de1f6ce0da27b160d943bdc0d71b5260d3bfd930d03cc140cd582ae0c902a490c7fb08e0c7b0d790c5d80320c18f2de0bd4b01b0bb16cc90baad0170ba052fb0ba018d70b6823d50b5267ab0b37d2940b37ca880aec1de60ad0f4b90ab151050aa16e420a4d0ea90a3854170a35e04f0a357d540a227f6c0a0ba1360a03363809e9056909e815d909d4292b09ae548c09928d3a098f4acd
  | 7, 2 => 0x1bbb81c11b906ad61b5f839e1b591b101b3766741b072cbb1affa3c11ae3db291a9649ed19f6e38119e1f3a119e1634019b0793f196137c7190d62d618e5510c188ddd571823ad11181c0ca317c28e8f17701c4217115e6916f78011163d2d17162a77ff15f90cac15c9631715c1443515ac4bf515a62dff158ea45c155b231b153713f21515ef1014e61d5214de0a0414c1350c14604cb21455064214415da4143cdd4213e261ef13bf237713a92fb813a6197213870ab21385109f137b7642133722061300b68012c2987e12b5d2ba12b3e29b123412541218da5a11fd0d5211d316a811cf74ed11afeca811a7f589119491301181aa7711722910115b7150
  | 7, 3 => 0x26e9df68268e3f462634f4c425e3775c25d99be225c889ec25b88f0125b64e9e255ab8c624a7126b249403332490f63623e7ab3f23daaaca23d7e80123bcf6862346bf042337d4dd2310a414229214d42270a70b225700802254bfff2246f04722340cba221f1b6f220beaaf21b89a8621ade749216f5119214d3cad21265a0720d9dab320d6c96220d44a1520a756ea208cfc252040fe802039438d202710942014f6c61ffb186e1faaee2a1f384a711f0aba111f074e8b1eaddc591e502afe1e3fa4491e2d3a7e1e22fe391e142fe71e0eed781d8ba0af1d37d14b1d1df0f71cad04911ca7503e1c8bd1f21c5bf2c51c4fe1fb1c1b4f211bf5e1041bbca634
  | 7, 4 => 0x2f996bda2f56e34b2f1cdf502effaede2ee83a8a2edc79862e7a9d432e5488252e2d98992de920fd2de1a7bd2dd66be52d9ef2452d9254142d8b008d2d7306ce2d36a8552cfc5ec32c9211382c8e4ecd2c4f33532c3280dc2c237ef42c101ab22bf013192bba257a2bb31bf82b7c21eb2b743f682b6f5f9a2b2ee6b12b00135a2afcaf0c2af183542adb17f52abb391d2ab777dc2a84f4352a2556522a23f4e029ffda8d29e3487529e0b7ed29ce02d529930643296ceded2907653628e7344628b48a2f28a0c1f2289969d0287b3a1628727a44284d8d95282aaa3b27ef95a927daf619279c0d672773b8db274f2814274745912738bc49272a958827085b02
  | 7, 5 => 0x399d831b3988666439667585395d73d2390ca17339042787390150a3383e24a838128bbe37fee34e37e488ad37b0ce07377e35a0370cfcf836e7590f36e0fd7736ae2358369a158a364a855435fff72035efee7035d2ac5935a094a8359c24f33593e446358a3eb3357e0f9b357a787a3524f82634fde58b34f7123334dbcbf634d99d8934b1ebf23458f8773435bb9833f944ca33c7430733a88a1d3397714933689a1a3340b74532830653328181fc325058e832385ea9322ea5913193c220318c080431837dcb318250eb30fc9c9530c1874830b1fb2c30ae718d309ef8943099eabe3084f21b300cc5472fff7d9b2ffdb8462fcf205e2fbed9f72fa77c28
  | 7, 6 => 0x449d08ac449786b1446036eb444227264410d9a143f8f180439c06ff4394784743547806434e2aa44311732d42eb5ae342b7951a42870bdb427466a44234e4024213fc7641f812fb417fc0944141bd05411a725e40f8443e4080d4374062e765404f3bbe402c9ed840191d773feaf16c3f9d84e73f8e76613ef727893ebef24e3e8a9b433e8150a83e365d9a3e16d9033de444533dbcd7213d44f6da3d3953f53cc63f523c9cdd8f3c58ab683c10587c3bb7bdcc3b989cbb3b8dcaae3b8db45c3b89fa593b869eb03b581aa43b3596cf3af99c2c3af7f12a3aef7cbf3adc471f3ad32eb03a7944eb3a6728ad3a47717b39f2e42d39f0b0df39caa02339b6d151
  | 7, 7 => 0x52ab4345528bda6c5275ae0b5263eb3151f84f4f50da0ef250c727dd503ee0055025c54b4ff126864ff0fb434f9b58fd4edfaee24ec9c2a14ebfaadc4e7779904e663a524e63858b4e2c18c34e13becf4daf738d4da34dc14d9b1f0e4d00fea84ca8ccdc4c81ea364c6223fa4c37c6724b94d3bc4b8ca2ce4b8650974b6418664b5bdbda4b4b224f4b4903c74ae07b7b4aa167104a2d75e24a28f68d4a07da0049fd1e334991c11b4973d98a496e2537491384b7490501064879812648471d1647fac0d847a0ee0a475054b64745b74947371e8f472ee2034729ca9d470a627b46e0c10946dbfe3246533b7a46250cd245e24c5145b5c21a4546a4104545a4dd
  | 7, 8 => 0x5f80e1005f7e4f5f5f57bf115f4173ee5eeead255ee5f0345e7a7aaf5e1f4b115e0501665dfbb04e5ddd5f045dab64d65d448e255cf866b25cf297f65cc82cfa5c851c6a5c6564045beaa7ec5ba4e5665b8875b95b7117895b7021465af9d14a5a9addfb5a974ec95a3b4e505a2ad2705a1bbdbb59e6eac659ddbbe259cac03a593190ac58ea2ee658a4eb6858426c77582ec09657eebc4c57cfe6d457ba370e57896fd0577b60b0573d22f156ef789f56cf2e8f56996fef568ee5b956522feb56504a1855ca1a5655645e64554b327554f1538154e2d8f7546fb41b5460e1a2543b92aa53da855c53874a47535bbafb533f520a5339be945330904352cde0da
  | 7, 9 => 0x6f4873c36ebf09566e9fc14b6e7d88a06e6c0d696e10f9cd6d71b1516d5c33046cf638bd6cf2899a6c84b2156c64bf5c6c6459e06c5f0b096c11d7556b29c9ad6afa90246ad48a836ab608506a1f7b316a11400c6a0bcbd369fc764669fa57be6963b28868f20d4768afb5526837246668252d816809bf0f67fe436467f8662167ea99d6673ef015672511bd66e9167166e2dce065d1794365a3f96a64e4a61b64d481e564cac7c3648ce1aa648545f6644556d463f6989a63da6966636e1bed62f2ad8e62d1bbfe62a742ef629c5761625362f76200c30661c4648d61b5560761b2090b6176ff936119dcfd5ff310fc5fee74ea5fe289355fc99ec35f8e5290
  | 7, 10 => 0x7f9565377f6a15a97f6643967ef0b9af7ebd748f7deb894c7dd0fff87d57b13f7d31c4957d1b52c67cce3c387cc8de507c4de4f57c37ac1e7c049b887bd4fcb57b6994847b56f62e7b2ffd067b2246947afe81e17acfa6757a75ae2b7a51cadf79cd94e079945916795538f878b2141b788830f1786cfde47782cff676f2570576edbecc76497d337646d89f75d4f87f75be4e0675b4100475ae762f75a999bc758906117567283f748dfad1740736a673803e2a73405c567318b350730026f272f0c8e172b0edcf729d2add726aa55e72397c5b722e46e571f0a601718cdb5071809d01705a60a27043eebd703e3a6a703d20ac6ffacb6a6fcc5e616f656821
  | 7, 11 => 0x91748ace9110daea90fc68cc90dbe1069033c7bb901717e18ec54b3f8e73314b8dde53a18d711fb68d4c72af8d2d98b38cafb00e8c54985a8bdbb1c18bc506f18bb145458b9e6c728b4ea12b8b4a7bf28ac848dd8aaa19238a5d4af889f977a488f9aedb88de689b88856b3a886bb654881f9cfd8815067f880cee8687e2d2c087bb48198775b44a875bae168714eabb86e9adc2864f6fe9860989d7858a4b918562ba0c8515a65e84bc4dc2848f9194847892e4845a8e8b844e15b28447fd4b83e7799383e6050383c2e8cc83bdb7d7837c1bba8362830d833473b682b097ff82433bf581bff5058137f1b280b6abc880945194806297bd8028538a7f9722d9
  | 7, 12 => 0xa8fa0a2da830697da7bee307a71d0a4ba6a17c20a5f962d5a5f12649a5d35ca7a50f9dcfa500c3e0a4cde5cda401d783a3d75291a38526eca36bf4b8a2feb719a2d4b0bba2754b28a0f4b989a0ba5741a03607f4a025aefe9f2cd1209ef5815a9eddb0b79e9673539e5a14da9e5494c79e4b06549e1e2fe69db3b86e9d4c36309d1e86679d1992669cea19409cbc98229c084eca9aff38ec9afabf3e9af693239ab5ef7f9a9081629a552cae9a06c1399971b2cb995eda82994f672a993a630597f1a088971a6f7596bb73419699079e9555e7ed94d7cd7594bf264894b1e5609464037593e5cbe9939971f692a0c6cd926ace639248a434923af09791fd4738
  | 7, 13 => 0xc6e1bd74c65ac91bc5e1a1b0c5bf53d9c537b917c3e1446ec25d4539c22e55eac217ba22c185fb41c17e92afc14075dec13b6b54c100e931bd816734bcb499b3bc387edebbd88bbfbba7e2a8ba7e2584b99cedabb89a4bd5b7f81430b7f16464b7c8b347b7993085b6a0808bb6783b91b63d3effb55bb435b54cfe78b52b6d48b4c8a104b4b86120b48a66c7b3b4a7e4b2df2d80b2d834ffb2ab907ab24ac5edb21a0813b124d52eb11c225ab112c5bab099554eb03b74f8b01c0696afae72acaf750a15af24759caee092f6aed7abe9ae1cc239adc0bf04ad49e388acc561e3acba8340ac9d4b7eac8c4250ab4cffe7ab40f1f2aa99f221aa8b77f5a93de178
  | 7, 14 => 0xffd5c65fff0e5f39fe1bab8efc5978d2fb86f4e9f7cd2e3af64cd157f3d67b3aecd6a87fec0c5124eab159a1e9f8a588e98a8d23e963a711e6bd7ad1e353a926e27f78bfe2690cf4e03b31ccdfebe39fdeea97d0dd5f9754dd17f907dcc7b613dc198727da9c6c3ada3f81b9d9ec8cf9d9c529f5d9a07129d969bdaed95125ffd90c5cb6d73c26e0d72631afd5d00441d5a64993d44b26c6d3a10dfcd227c0c0d1efdd99d16d7dc2d144a0a0d0f9b3c2cf4c4c6acf007eb0cc9c318dcc517cf3cc401f19cc15e770cb8487dacb214f4fc945605bc90df1b9c8b5b458c8a27a5ec87a1696c8341cbfc80eac0ac7548f06
  | 8, 0 => 0x14d876071467593813f1825713e066d313e03d401398ef501363b45d13525e1413172ba71297dbf8127e084312621fea120d0f3e12034bf411afeca811aa665d10cf47f7105fae6e100673930fe2df3e0fd78a7a0f5b4b4d0f4b63b70ebf39420dac57240d7d6c860ce9471e0cd5cba30c96cc030c5d09e50c578abe0c51f0e90b0c56a20b0609310adca4e30abeb7b10a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d609de22d109597507092d7b59085d45d508132e7707e8d250072f7f9a0703f3cf06f8520306e1b52406313f6304c06354048b09aa03adfa42039fa6b5030b9f2e030285c302b2e7c0029f3d030286ed47021425eb009a68d5
  | 8, 1 => 0x2c6d94d32c54b4db2c05ae5b2b7606152b1fd4852adb030f2a92cbe42a23fcd82a134ad929b90324292cd5a028f77bf628e43b1e28a0c1f2283e128926e82b0126e769e8263c19f42629e4ba2603f20d25eb3ab625c7729b258b089324b7414724adcced24582c8422cbe4a52227758f21fceae321f21be5211ed87820d44a151f7a0c981f62a8161f074e8b1ec5cdd51e7a9e281e1f0c7f1de9b2d51d6b14241cad04911ca7503e1c92f1f71c4397801bcad3701b2c93f61afe2ed51afe09451ab0bdc01a897fbd1a69146e1a19358c19dac725198c707319056fde1884162217d0b1b817beeb92177f261c168f19c115ecdf7b155b231b1519c45214e4c638
  | 8, 2 => 0x41cdcf1041bf3ebf416b83fa40cb005240c24e1740bb73744005044c3f9d84e73ef727893ed3e4373eb9d19d3ea9d6383e70b6583e26646d3db6d5af3d5acb853d44f6da3d0801793ceb48163c9cdd8f3b860e3b3b20111c3accaced3ac2405439fd135939d18c6139a231d3394f07933918c5e238bf936638b5980337839df33758d8c136703943360b2631357b37053539ee0d3532c13735099d5034fd8f9434ee810e346df1223458f87733fa8a6f32a3cb59326090e2322fe9df321af5983209bee4316461b030f8a768307e3de230508f672fa4cdee2efb36e42ee480802ecb0af82e33970b2d9c2f0a2d964cd22d5eedfb2d194d4a2c75d4d22c70379f
  | 8, 3 => 0x5bbbe13e5b75e7395b104e755abc8ed05aa362225a7855765a659f515a3189ca5a2ad2705a10bfd659e3bf54598a107858afec95582b812f57f54dac57b36da45759a0dd56dcfc74561caa3e55802c5955229a35546fb41b5448d175535bbafb52f4ce405297923152877815520cb61851b693ab50cbe84550af687a504068654fd860234fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984dc8e0544d8b8bdc4c976bcf4c5ed48b4c197ce34beff0934bc1e32f4bb054c54982a83a488128734875c71447e2139747aa86504763d5124750e8494747e7a84729fcca460f732745c7f05645c4a49d454ab35b451c491b451b37f944542e9c431145a441f8ce14
  | 8, 4 => 0x76ccd57275ae762f75a33844742490e173f2d57473c806ee739aba4d72b08f16709007b36e9f6f316e80cff66e6019a66ddf9bf86ddf391b6dc9ac696db8b9526ccba2d86c3fb0cc6bdfc9916bc50eb06b6945db6b35032c6ad2bbe86aad1ab56a971b296a08f33d69f4777369a020e9698745fb694327da6810f87c67fe436467c38335679d2e7c66ef426166a00faf668492776633c4bb65a3f96a655ad617648b31c7641f14036388f31c632f3cb562f4f7ad62e151656256236e61c4ca096176ff93612176f45fe8db155fcb7c025faa0f485f42f66a5ed814615ed797795ec4e5225e46c38d5e2929975e10b92b5d85382e5d16d8ca5ccd19515c851c6a
  | 8, 5 => 0x9d5b548d9d1eedb49cf57c319bdba5659b47a4ef9a24df75980b9786976cea5a971d1063971b78fa971a6f7596bfd52d95ccbce595a94f0e94bf264893ef512a92251e768f0d1f5a8e70a8f48e158a828d9263128d3fc2168d0962348bd5dd3d8a2e6d018a11f00d891d8b7389162207887fc317875e0a18873abcfc86df1b5f869920c386870b91863e8dca862c0e78860986fd855fe1768379858d80bf2f298059a2528028538a800a23d07edfe1557e64327c7e29b6107e29734e7dbe67387be7163e7b6994847b4f81ea7b0410d47a72d59579fcbc3979eed83c79e8677d794784407922f379790c87ae78dc2667781bbe8877a9b5ef7761408c77180559
  | 8, 6 => 0xdfed4645dfdbee33deea97d0dd836026dcdb46dbda3f81b9d909a4cbd7dd553cd7244ef1d6901927d64c5e49d6069045d54d50f2d5489e97d303e22ad051f780d00e7b05cfa4cb5dcf7e006acd9824e8cd3d5fe9cca371dacba16045caa8a944c954b4f9c5abd254c567de5cc4c3a943c267a10bc217ba22c1a029c6c01f313fbe9151c1bceb6dddbb377dedbb004d94bad4500eba7e2584b9b6b765b917cd8fb777c4cfb7304f88b6b87180b63c66bbb36f1e86b3294770b2c3d893b12b8a76afe6373aac857047ac0707d9abb18747aba938e9aba72f48aaab0016a8adeb37a6b6a45ca69ea38aa676e48fa6132c8fa5131d6fa437b696a2bcd0bb9f708320
  | 8, 7 => 0xffdd1f43f7cd2e3af43ab31cf2d80fa1f1009c85f0c94cbfeffe5403ef56e089ed87fde6e9c11186e8a34a82e7ab06f8e60659a2e5439b84e4ee52bee3db6be9e2079320dff6d8e6
  | 9, 0 => 0xf4ea3e47d54d50f2cd3d5fe9c56e85b2c2f82f95be137c31b777c4cfac905a35a11191f490a7af9c904481bd8e70a8f47be7163e6e80cff66992b6f763e0daa35c4f4d0e4d8b8bdc4328eb013dd5d1c13d421e4431caa44b2efa42272eaf12402a92cbe429b9032425b09a14227957f719d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00f000f000f000f000ffffffffffff0000ffffffffffff0000ffffffffccccccccffffffff00000000ffffaaaaffffaaaaffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xfaaafaaafaaafaaaf000f000f000f00000000000ffffffff00000000ffffffffaaaaaaaaffffffff0000000000000000ffffff00ff00ff00fffff000f000f000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffffaaaacccc8888ffffaaaacccc8888
  | 0, 2 => 0xffffffaaffffffaa0000000000000000ffccffccffccffcc0000000000000000ffeeffaaffccff00ffeeffaaffccff00ffaaffaaff00ff00ffaaffaaff00ff00f000f000f000f000f000f000f000f000ffeeffeeffccffcc0000000000000000ffffffaa00000000ffffffaa00000000ffccff00ffccff00ffccff00ffccff00
  | 0, 3 => 0xffccffccffccffccf0c0f0c0f0c0f0c0aaaaaaaaaaaaaaaa0000000000000000cccc8888cccc8888cccc8888cccc8888ffaaffaaffaaffaafaaafaaafaaafaaa33333333333333333333333333333333ffcc0000ffcc0000ffcc0000ffcc0000ffffffaacccccc88ffffffaacccccc88ffffffaa00000000fffffaaa00000000
  | 0, 4 => 0xcccccccccccccccc0000000000000000cccccc00cccccc00cccccc00cccccc0000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaa00000000aaaaaaaa0000000000ff00ff00ff00ff0fff0fff0fff0fffffffffffffccffcc0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 5 => 0xffeeffaaffeeffaa0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffffaaaaffff0000fafafaaafafafaaaf0f0f000f0f0f000fffffffffffffffff0f0f0f0f0f0f0f0fcccfcccfcccfcccf000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f0000000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0xffaaffaaffaaffaa0000000000000000ffaaffaaf0a0f0a0f0a0f0a0f0a0f0a00000000000000000fffffffffffffffff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a000005555000055550000555500005555ffccffccffccffccffccffccffccffcc33330000333300003333000033330000ffff0000ffcc0000ffff0000ffcc0000
  | 0, 7 => 0xffeeffaaffeeffaaffeeffaaffeeffaa00550055005500550555055505550555ffffaaaaffffaaaaffffa0a0ffffa0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffccccccccffffffffccccccccfffffffffffffffff000f000f000f000ff00ff00ff00ff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 8 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffaaffaaffaaffaaff00ff00ff00ff00aaaaaaaaaaaaaaaaafafafafafafafafffffffffffffffffffff000000000000ff00ff00ff00ff00ff00f000f000f000cccc0000cccc0000cccc0000cccc0000ffffffffffffffffffffffff00000000
  | 0, 9 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffaaffccff88ffffffaaffccff88ffff0000cccc0000ffff0000cccc0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c055555555555555555555555555555555ffeeffaacccc0000ffeeffaacccc0000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 10 => 0xffff0000fccc0000ffff0000fccc0000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffaaffaa00000000ffaaffaa00000000ffffaaaacccc8888ffffaaaa00000000ffffffaaffffffaafffffaaafffffaaafcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000cccccccc00005555000055550000ffff0000ffff
  | 0, 11 => 0xffffccccccccccccffffccccccccccccf055f055f055f055f055f055f055f0550055005500ff00ff0055005500ff00ffcccccc00cccccc00ccccc000ccccc000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffccffccffccffccffc0ffc0ffc0ffc0ffff0000ffff00000000ffff0000fffff555f555f555f555f000f000f000f000
  | 0, 12 => 0xfff0fff0fff0fff0fff0fff0fff0fffffaaffaa00000000faaafaaa00000000faaafaaafaaafaaa0000000000000000ffffffffffffffffffff0000ffff0000fffff000fffff000f000f000f000f000ffaaffaaff00ff00f0a0f0a0f000f000fffff0f0ccccc0c0fffff0f0ccccc0c0f0f00000f0f00000f0f00000f0f00000
  | 0, 13 => 0xf0f0f0f0f000f000f0f0f0f0f000f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fcccc0000cccc0000ffff0000ffff0000ffffffffcccc0000ffffffffcccc0000cccccc88cccccc88cccccc88cccccc88ffffffffcccc8888ffffffffcccc8888ffffaaaa00000000ffffaaaa00000000
  | 0, 14 => 0xccccccccccccccccccc0ccc0ccc0ccc0eeeeaaaacccc0000eeeeaaaacccc0000ffffffffffccffccffffffffffccffccfffffffff000f000fffffffff000f000f0f0f0f0f0f00000f0f0f0f0f0f00000ffccffccffccffccfcccfcccfcccfcccffffaaaaffffaaaafafaaaaafafaaaaa05550555055505550fff0fff0fff0fff
  | 0, 15 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaa00aa00aaaaaaaaaa00aa00dddd5555cccc0000dddd5555cccc0000aaaaaaaaffffffffaaaaaaaaffffffffccccccccccccccccccccccccc0c0c0c0ffccff00ffccff00fcccf000fcccf000ffff000000000000ffff00000000000033333333333333333030303030303030
  | 1, 0 => 0x330033003300330033003300330033aaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0fffff0000ffff0000ffff0000f0f00000ffaaffaaffa0ffa0ffaaffaaffa0ffa0ffccffccffccffccff00ff00ff00ff0000550055005500550f5f0f5f0f5f0f5f00005555333377770000555533337777ffccffccffccffccf000f000f000f000
  | 1, 1 => 0xffffffffffff0000f0f0f0f0f0f00000fcccfcccfcccfcccf0c0f0c0f0c0f0c0ffffffffffccffccf0f0f0f0f0c0f0c0ffff0000fcfc0000ffff0000fcfc0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffff00000000ffffffff00000000fffffffff000f000f000fffff000f000f0000000aaaa0000aaaa0000aaaa0000aaaa
  | 1, 2 => 0xaaaaaaaa33333333aaaaaaaa33333333ffffff00ff00ff00f0f0f000f000f00000000000000000000fff0fff0fff0fffff00ff00ff00ff0000ff00ff00ff00fffffffaaafffffaaaf000f000f000f000fffffffffffffffff0c0f0c0f0c0f0c0ffffffffffff0000f000f000f0000000cfcccfcccfcccfcc0f000f000f000f00
  | 1, 3 => 0x55000000550000005500000055ffffeeeeccccccccffffeeeeccccccccaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffaaff00ff00ffffffaaff00ff00ffffffff00000000f0f0f0f000000000ffffaaaacccc0000ffffaaaacccc0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 4 => 0xcfcfcfcfcccccccccfcfcfcfccccccccaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ccccccccccccccccfcfcfcfcfcfcfcfc0000000000000000f0f0f0f0f0f0f0f0cccccccccccccccc8888888888888888cccccccccccccccccccccccc00000000ffffffff00000000000000000000000000000000000000000f0f0f0f0f0f0f0f
  | 1, 5 => 0xccccffffccccffffccccffffccccffff0f000f000f000f000f000f000f000f00aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb00000000333333330000000033333333ffaaffaaaaaaaaaaffaaffaaaaaaaaaa33333333333333330000000000000000f0c0f0c0f0c0f0c0f000f000f000f000ffffffffffccccccffffffffffcccccc
  | 1, 6 => 0xccccffccccccffccccccffccccccffccfaaafaaaf000f000faaafaaaf000f000fafaaaaafafaaaaafafaaaaafafaaaaa00aa00aa00aa00aa00aa00aa00aa00aaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffffff00ff00ff00ff00aaaaaaaaaaaaaaaaa000a000a000a000
  | 1, 7 => 0x55555555000000005555555500000000f0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff00f000f000f000f0ccccccccccccccccffffffffffffffff33333333333300003333333333330000aaaaaaaa88888888aaaaaaaa88888888aaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000
  | 1, 8 => 0xffffffffffffffff0f0f0f0f0f0f0f0fffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffaaffffffaaffffffaaffffffaaff00aa00ff00aa00ff00aa00ff00aa00cccccccccccccccccc00cc00cc00cc00fffff0f0f0f0f0f0fffff0f0f0f0f0f0ccccccccccccccccccccccccffffffffffccccccffccccccffccccccffcccccc
  | 1, 9 => 0xf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3aaaaaaaa88880000aaaaaaaa88880000ccccffffccccffff0000000000000000ffffffaaffffffaaffff0000ffff0000ffffccccffffccccffffccccffffccccffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaa000a000aaaaaaaaa000a000fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 10 => 0x550055005500550055005500550055faaafaaafaaafaaafaaafaaafaaafaaa0000ffaa0000ffaa0000ffaa0000ffaafffffffffffffffffffff0f0fffff0f0ffff0000ffff0000f0f00000f0f0000000000000cccccccc000000000000000000cc00cc00cc00cc0000000000000000fffffffffffffffff0f0f0f0f0f00000
  | 1, 11 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f00000000055555555444444445555555544444444ffffffffcccccccc0000000000000000fffafffafffafffaf0f0f0f0f0f0f0f0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffaaffffffaaffffff00ffffff00aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 1, 12 => 0xffffffffff00ff00ffffffffff00ff00faaafaaa00000000faaafaaa00000000ffffffffffccffccffccffccffccffcc00cc00cc00cc00cc00cc00cc00cc00ccfffffaaafffffaaafffffaaafffffaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffcccfcccfffffffffcccfcccffccffccffccffccffcc0000ffcc0000
  | 1, 13 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffaaaaaaff000000ffaaaaaaff000000ffccffccffccffccccccccccccccccccffff0000ffff00000000000000000000ffffffccffccffccffffffccffccffccffffff00ff00ff00ffffff00ff00ff00cccccccccccc0000cccccccccccc000003330333033303330333033303330333
  | 1, 14 => 0xffccffccccccccccffccffccccccccccffffaaaaff00aa00ffffaaaaff00aa00003300330033003300ff00ff00ff00fff0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff00000000aaaaaaaaaaaaaaaafffffffffffffffffffffffffffffffffffff0f0f0f0f0f033333030333330303333303033333030
  | 1, 15 => 0xffffaaaaffffaaaa0000000000000000ff00ffaaff00ffaaff00ffaaff00ffaafafaaaaafafaaaaaf0f00000f0f00000ffffffffccccccccccccccccccccccccccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffffffffffccffccffffffffccccccccffffffffff00ff00ffffffff00000000
  | 2, 0 => 0xff00ff55ff00ff55ff00ff55ff00ff55ff00ff0000000000ff00ff0000000000ffffffaaffff0000ffffffaaffff00005555555555555555550055005500550055555555550055005555555555005500aaaaaaaaaaaaaaaaaaaa0000aaaa0000fffffafafffffafafffffafafffffafaf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0fffaaffaacc88cc88ffaaffaacc88cc88fafaaaaaf0f00000fafaaaaaf0f0000000ff00aa00ff00aa00ff00aa00ff00aa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffccff88ffccff88ffccff88ffccff88ccccccccccccccccccccffffccccffffffcceeccffcceeccffcceeccffcceecc
  | 2, 2 => 0xccccffffccccffffccccccccccccccccffffffaaffffff00ffffffaaffffff00000000ff00ff00ff000000ff00ff00fffffff000fffff000fffff000fffff000ffffffaaffffffaaffffaaaaffffaaaa00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaaaaaaaaaaaaffaaffaaffaaffff33ff33ff33ff33ff00ff00ff00ff00
  | 2, 3 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f000f000f0a0f0a0f000f0005555555555555555000000000000000000000f0f0f0f0f0f00000f0f0f0f0f0fff33ff00ff33ff00ff33ff00ff33ff00ffffffffff00ff00ff00ff00ff00ff0000555555005555550055555500555555cccccccccccccccccccc0000cccc0000
  | 2, 4 => 0xf0f0f0f0f0f0f0f00000000000000000ffaa0000ffaa0000ffaa0000ffaa0000ffffff00ffffff00ffff0000ffff0000ffeeffeeffeeffee0000000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffccccccccfcfcccccfcfcccccfcfcccccfcfcfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 2, 5 => 0xffffffffffffffffff00ff00fffffffff000f000ffffffffffffffff0f000f000f000f000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affaaffaaffaa0000ffaaffaaffaa00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cccccddddccccddddccccddddccccddddffccffccffccffccffccffcc00000000
  | 2, 6 => 0xf0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffffffccffccffccffccffffffff33333333ffffffff00000000ccccccffccccccffccccccffccccccffffffffff00cc00ccffffffff00cc00cc
  | 2, 7 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffccccccccffffffffc0c0c0c0f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222aaaaaaaaaaaaaaaa888888888888888833333333333333333333000033330000fffffffffffffffffafafafafafafafaffccffccccccccccff00ff0000000000
  | 2, 8 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaafffffffffffffffff0f0f0f0f000f000ff00ff00ff00ff00fc00fc00fc00fc00ffffffffffff00000000000000000000ffffffaaffffffaaff00ff00ff00ff00ccccccccccccccccc000c000c000c000fffffffffffffffffffffffff0f0f0f0000055550000ffff000055550000ffff
  | 2, 9 => 0xfffffafafffffafaf0f0f0f0f0f0f0f0fafafafafafafafafafafafafafafafafffffffffffffffff0a0f0a0f0a0f0a00000000000000000f000f000f000f000ffffffffffaaffaaffffffffffaaffaa00000000000000000000fffffffffffff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0055ffff0055ffff0055ffff0055
  | 2, 10 => 0xff000000ff000000ff000000ffffffffffffff0000ffff0000ffff0000aaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffffffffffff00ff0000000000ffffaaaaffffaaaaff00aa00ff00aa00f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffccf0c0ffccf0c0ffccf0c0ffccf0c0ffffffffffffffffffffaaaaffffaaaa
  | 2, 11 => 0xaaaaaaaa88888888aaaaaaaa00000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffaaaaffffaaaaffffaaaa000000000000000000ff00ff00000000ffffffff000000003333333300000000ffffffffccccccccccccccccffccffccffccffcc
  | 2, 12 => 0xff00ff00ff00ff0000000000000000f0f0f000f000f000f0f0f000f000f00033333333333333333333333300000000ffffff00ffffff00f0f0f000f0f0f000f0fff0fff0f0f0f0f0fff0fff0f0f0f0ff00ff00ff00ff00ff0fff0fff0fff0f05055555050555550505555505055555ffccaa88ffccaa88ffccaa88ffccaa88
  | 2, 13 => 0xffff000000000000ffff00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaffffffffaaaaaaaaffeeffeeffeeffeeffeeffeeffeeffee000000000000ffff000000000000fffffffffffffffffffffff0fff0fff0fff0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaaaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 2, 14 => 0xffffffffffffffffaaaaaaaaaaaaaaaa000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeefffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffaaaaffffffffffffaaaafffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 15 => 0xfffffffffff0fff0fffffffffff0fff0fffafffafffafffafffafffafffafffafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0000ffffffff000000000000000000000000ffffffff00000000ffffffffff000000ffffffffff000000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 3, 0 => 0xff00ff0000000000ff00ff00000000ffffffffffffffffccccccccccccccccffffffffffffffffffffffffff00ff00050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffffffffffffffffffffffccccccccffccffcc00000000ffccffcc00000000
  | 3, 1 => 0xf0f00000f0f00000f0f00000f0f0000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f000000000000000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000fcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00
  | 3, 2 => 0xfffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffffffffffffffffffffffffffff0000ffffffffffffff00ffffffffffffff000000000000000000ff00ff00ff00ff00ffffffffffffffffffffccccffffccccfffffffffffffffff0f00000f0f00000ffffffffffffffffffaaffaaffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x180381816005000100e1409801400090381816175000240e02078594000903818160d5000240e1509801400090385026125000440e060580140009038401e0050001c0c0b07035400050602c140050002410070300140a040180802006
  | 6, 0, 0 => 0x245a070302c00c000481c042c0580180007010ac160e06b00012021502850006000240e101482800c000481814280009d800110380802260030000807008904a006000240e0b1208c00c000481c42020088980009038840c2000300012070107c001e6000440e020087400c000481c38060d80180009038680c0a00300012190380802006
  | 6, 0, 1 => 0x2460010509400c00048b80e32030018003b0481c740a1cb0001207010e06e276000240e020f82800c000481c043605801800350481c281305b0001207010d016176000240e06058cc00c00048b80e021500180009190181428003000120703028620060002460210100400c000481c020a128898000903840040117b000122e0381800276
  | 6, 0, 2 => 0x240e060591000c000480c0e06058018001103808560b00300012080380826006000240e021d0282cc001701c0c0b07001800090390c840b053000120710818820060010012070302c3cc000480802281b89d8000605828500e00300012071f84026006000240e06058f800c00048f40e0605801800070302c780e0030006a090382c14236
  | 6, 0, 3 => 0x240e022903c00c000481c0c0a288018000901004825000300012070113c16176000240e021a0dc4ec000481c0c4e05001800092681c04010030006a09038700c0b60001c0401058382ec0004930044b050018003b0481c0c4a003000120724808020060002460020089000c0003920020b050018001123918020b00300012072281816006
  | 6, 0, 4 => 0x24ae020982800c0003808020e1b89d8000903850a41300300012070804c14006000240e140302c00c000481c0456100018000719018140e00300008072a8080200600024a8070100400c000480c20020080180007010a8140e00300012070804c001e60001c0c0a070004ec000494c0e06058018000918008020a1130006a0918008020a6
  | 6, 0, 5 => 0x240e023102c00c0004984046005001800092f81c0c0a00300012070117816006000240e130597400c00048200e01128018003b0481c0c24003000122e038183a006000240e062e02800c000481c0456208018000918008b60a00300012072d0181400600024040105828b2c000881c0413058018000903808b00b00300012071081836006
  | 6, 0, 6 => 0x242813058a000c001a8240e210302d8001103808dc0b0030000e023682c14006000d4122e3600802c00359a00e02008018001103808026a003000d2680380802006000240e020f92800c000481c280b33801800351d8240e0605300012073301816006000245c070302c00c000481c043a05995800090302c142800300012640118c160a6
  | 6, 0, 7 => 0x248e1a0982800c000481c042a050018006803808e60b00300012073901848006000ec12070115800c00048b80e0b11801800040481c04011bb0006a090401c04016000240e32030003cc000482c14231400180009039c40c0b00300012070102ce0006000240e02150003cc000481c046f05089800090382c782300300012070a0e816006
  | 6, 0, 8 => 0x1ac12030100400c00048700c0b14001800040100448280030001207031dc14006000240e1f0509400c000481c040a1c089800090380826160f300012070104cec006000440e020086c00c000491c8c010585d80009038c8040f00300012030104c82006000240e210107c00c003a8240e0605001800040380848380031d012070804c14007
  | 6, 0, 9 => 0x240e4c0302800c0003850260b070018000903818167e00300012070804c94006000240e02009f400c0003818167c0700180009038c8281300300012070508c00276000245c070100444c00048b80e06100018000903818f60a00300012073d0181400600014f2060582800c00048c0040a1c00180a040380802000f3800120703028f0006
  | 6, 0, 10 => 0x1c04010503844c0003818400a07001800090302c94280030000e1c0302c1c006000250a060582800c000481d0813058018000903851060100300012070102d04006000240e0200a0400c000481c04130585d80009038700c0013b0006a09038083e0a600024740b050a072c0004818820a140018000903a000c0a00300012070302cfe006
  | 6, 0, 11 => 0x240c0a0d8a000c00048200e021c00180009038091c0a003000120701234140060002518024582800c0003818820a070018003b048b80e0600300114020082c14006000240e100989000c0002a24040b05001800090302c50880030006002008281c006000240e01128583cc000481c0c0a438018000903804ec2500300012070102d0c006
  | 6, 0, 12 => 0xec0e060503800c000481d0602008dd80009038540401003000122e039c80c0060481c04910582800e000481c040a4800180009039c80c3c00300008680380802006000240e024002800c000481c206f05001808090181c040100380012070302cf8006000240e100a00400c00048200401140018000903808544a003000f2024782c14006
  | 6, 0, 13 => 0x240e0200a5c00c000481d2c0b050018001103808680b0030006a0903808540a6000240e0b0525472c00048300e0b050018000901158162800300012070082c14946000240e021509000c00048083e0a140018000903809260b003000120721818160a6000246002008003cc000481c0492050598003504818160a1430001207150284a006
  | 6, 0, 14 => 0x12080380856006000240e0605a7400c000481d380605801800094d81c260b0030001208038080200600214049a0582800c000481c164a118018000901004ec28003000122e0384026006000240e1f0302800c000481c04761c001800094c81c040100300012070102c14986
  | 7, 0, 0 => 0x240e2101005460070001c0206058281c007000240e01510284a007000240e0209828620070002404010521c50007000240e2b030280027700024d00701004360070001c6402158281c00700024c84c0100414007001000e020982c14a17000245c070104c00277000245a070104c16007000d412070102c14a07000240e020082d3e00700024040b1c0a110007000253c2e0380802007
  | 7, 0, 1 => 0x245c07010050e007000240e83012a4140070002410070100416007000240e3201004fe007002a012070100414007000240e32010e814007000240e025382870007000240e020e82870007000245a070100482007000240e020982c66007000240e0105a984a007000ec1202050e05000700014d0070100416007000d4120701295480a700024640209828500070001c040b0519c1c007
  | 7, 0, 2 => 0x240e020982d6000700024c2070100414007000240e14010ac16007000240e021302870007000240e321581814007000240e023702c480070000802af050a01c00700024d0070082c4a007000d412070102c14ae7000ec122e0380870007000240e020090466007000245c640100482007000245c071900826007000240e0200ab558007000240eab0100436007000240e02050e000aa7
  | 7, 0, 3 => 0x240e1a012cc1400700008260b050a01c007000ec120700ae84a007000240e020082d72007000256201058285039700025700701004160070002404015b82850007000240e025b004160070001c04b50082c1c007000d412070082c4ab47000d41207012cc160a7000240eb20982836007000240eb10302c14007000240e010528c4a007000ec120710808560070001c0441050e01c007
  | 7, 0, 4 => 0x240ec001004001e7000ec122e0100450007000240e210104c820070000012070107c140060001c9802008281c00700024040a0d8e050007000ec1207158284a0070001c043a058281c007000240e021582d7e007000240401050a000aa7000240e0200ab0001e7000244202058e050007000240ebe059284a007000240e2b058297a007002f06a090380814387000240e020082976007
  | 7, 0, 5 => 0x240e023982c94007000245c070106c70007000240e32010058c0070001c5606058281c007000245c070100400aa7000258a076200416007000b80e020982c1c007000080241050a01c007000240e0209b0c14007000240e02058e00037700025840719008140070001c420200838a2007000240e02250e0002770000022070100416006000240e0200b0414007000245c075880416397
  | 7, 0, 6 => 0x240401050a000cd70002598070100416007000240e13208284a0070002596070302c14007000d412ca03808020b7000d41207011b8160a7000240e3a0302c14007000240e020982d9200700024160a1c09450007000b80e02009041c007000240e720302c14007000240e21010ac36007000d4760903808021e7000240e1a0100494007000240e32013201400700024040b0531c50007
  | 7, 0, 7 => 0x2464025982850007000240401250a000277001ac12071080802007000240e026802c14007000240e32010042c1e7000240e5a010ac14007000240e02059f070007000245c07058e04a0070002406070104c1600700010120701004001e70001c020a12838a2007000240e320133c14007000245c070102d8e007000240e320112870007002f06a090100414287001ac1207010059c007
  | 7, 0, 8 => 0x240e022904c001e7000240401058a1aa007000240e020302c001e700025a8026982c14007000240e21011581600700024060701004820070001c04010503800d27000440e210100416007000240e010509400d17000240e2b0506c4a007000240e020082958007002f06a091701c04017000240eb10100416377000240e211582c4a007000240e450104c16007000240401058a000377
  | 7, 0, 9 => 0x1ac1207008284a007000246402009285000700024042b058a0001e7000248e070100416177000ec12075f0284a007028240e020082800168000240e0200928620070001c04c8058281c007000240e020086dae00700024c807010ac14277000ec12070104c94007000240e450100482007000240e8301028700070002404d60082c500070001c040105b181c007000245c071900966007
  | 7, 0, 10 => 0x1db4020082c1c007000245c07010a416007000240e0105895ae007000ec1207011cc1400700025b2070100416007000240eb20982c48007000ec1207010ac48007000240401059f050007000245c010589450007000240e0209938140070002404290582850007000258a070100416177000245c07010ac3a007000ec1207010041422700024040105b6050007000d4760903808020a7
  | 7, 0, 11 => 0x245c074180802007000240e020990448007000240e0200ae958007000240e0209928360070002512070102c14007000d4126803808020b700024be07010ac14007000ec120701005ba0070001412030100416007000ec12300100414007000240e210100400dc7000240e210136c16007000240e0209828a20070002506020082850007000d412070082c4a1e7000240e020591140007
  | 7, 0, 12 => 0xec122d0380802007000240ee00100414007000d4120755808020b7000240e021a02c00377000240e010509400dc7000240e21010e000277000240ec0010ac140070001c0413050380027700024042b0582850007000d4120710808020b7000258a070102c700070002442021a02c50007000240e02158295800700008020b250a01c0070037c04de058285000700024040105ae850007
  | 7, 0, 13 => 0x1d4120701004001e700024c807010e8160a7000d412070082c14257000240e020531c00277000240e0105b884a007000ec120701004660070001c04010521c1c0070038412070100414007000d412075904c160a7000d4760903808560a7000240e1a1080802007000240e13059284a007000d476090380802ba7000245c07010ac16007000ec120709828003970037c5c070137816007
  | 7, 0, 14 => 0x244202008a0002770039c08070100414007000240e021504c140070037c12070302c14007000240e2b058904a007000240e027304c16007002f012070104c14007000258a020082c50007000240ee50100414007000101207010ac14007000240e0112095c8007000240e0a1c0940027700025c6070104c16007000240e01209284a007000ec0e02050e01c0070001c6402098281c007
  | 7, 0, 15 => 0x240e020982800167000240e210100462007000d4122e038081638700025d6ea0380414007000245a070100436007000240e060582850007000240e140104c16007001000e210100416a17000d40e02008281c517000240e027482870007000d412070104c820a700008020b142201c007000240e0200829d0007000d412020582870287000240e1a008284a007000240e020f82c14007
  | 7, 1, 0 => 0x1c04010503800aa7001d4120701004140070001c4202058e01c007000240e430102c14387000240e0205bbc70007000240eee01004160070002404017682850007000240e140100482007000240e020086c66007000ec12640100414ec700024020a128a0002770002464210100450007000d4120710808560b70002404be0582850007000240e026b00400277000ec0401050a01c007
  | 7, 1, 1 => 0xd4d60903808020a70039c12071084c16007003c86a090100416287000240e01050c44a00700025e2070102c14007000245c0701005da007000ec1207098284a007000240e0200829e00070001c0401130281c007001000e01058284aa17000240e02009f000277000245c070089400277000245c07012f816007000240e021482800277000240e3201004003770001c040a0d8e01c007
  | 7, 1, 2 => 0x240e010302c001e7000240ebe058904a007000240e32010ac001e7000240e0200829ea007000240ef4058284a007000240e02009057e0070000012070804c140062002406070100416008000d4122e0100416287000240e010589466007000d412f303808020b70002464010509450007000d412071582c14257000240e02388ac16007000240e021002870007000ec12070116c14007
  | 7, 1, 3 => 0x37c0e026f028002770000012030100482006000d412077b808020a7000258a07010d01600700024c8210100416ec700025ec070100416007000240e02120e000277000840401058a01c00700024040105bbc50007000240e3201004f8007000d412070100416d77000245c07190044a007000240e022900494007000240e210104c36007000ec12030380802007000240e020599c001e7
  | 7, 1, 4 => 0x1207010042c1e6000240e025b04c16007000d412fb03808020a7000b80e020086c1c007000240e0105829f4397000240401578a0001e7003e5f007010041400700000120701004ec006000240e1a0100448007000240e2101005860070001c04010583800377000240e21010d000277000240e023982c48007000240e1001028700070001c04012503800277000240e0200828f0007
  | 7, 1, 5 => 0x240e020083c16007000240e01618284a007000240e32010ac14007000240401120a0002770039c120722804160070001c6402009281c007000240e21009044a0070001c042b05838001e7000240e320100574007001d41207010ac14007000240e32010907000700004160a128a01c007001d4120701005740070001c04d60082c1c007000240e0200bf416007000240e0209bf014007
  | 7, 1, 6 => 0x240e020082e08007000240e450100436007000240e020082e06007000d412075f02c14257028240e02008004e1e8000240e0205c08700070002602070140016007000245c070104c3a007000240e4c01004001e70002420020082850007000240e021d02c001e7000240e02058e000ff70002406070100436007000d412070104c164a700025fc020082c50007000b80e01058941c007
  | 7, 1, 7 => 0xd412070d008020a70001c040b120e01c007000240e0203080140070039e0c010582850007000240e02678290e0070002406070082c4a007000d41207011cc160a700024640200890500070001d0602008281c00700025d4071582c14007000245c070800802007000260a070100416007000d412070102870277000240401208a0001e7000ec12070104c48007000240e02058292a007
  | 7, 1, 8 => 0x24042b1002850007000d41207190081438700024c8070302c14007000240401058a000ff70001c0401053901c007000240e0200c241400700024be070104c14007000240e025f02800277000240e21010049c007000240e450082c4a007000245c078400802007000240e0215828f0007000258a071900802007000d4120701294020a7000240e020982c78007000240f070100416007
  | 7, 1, 9 => 0x240e2101004a2007000240e020989036007000240e020082e180070002404d60982c50007000245c07010ac40007000240e020582a16007000240e021d02c14007000d412020082850277000ec1207009284a0070002404130582850007000240e023782c94007000248e070a004160070039c5c07830041600700014f2021582c1400700024040105c0850007000245c078500802007
  | 7, 1, 10 => 0x240e023182c140070001c42020083800277000d412070100416337000d412320100414287001ac80070100414007003140e020082c1c007000d412070100414317000ec12078700802007000240e028680416007000240e140084c160070000012070302c78006000d4760903808260a7000240e2b0302c140070001c042b059f01c007000245c070104c16007000240e026b0e816007
  | 7, 1, 11 => 0x240e55010ac16007000240e01208904a007000240e012506c4a007000240e025a8ac160070002626070100416007000d412025202c14287000d4122e038c804017000258a070113c16007000240e010509624007000240e020082e22007000240f1001004140070000012060582850006000240e0105094a2007003c86a09038c804017000240e02058f140007000240e020582a1e007
  | 7, 1, 12 => 0x240e4c010ac14007000245c070102d40007000240e020310414007000ec1207011bc14007000d4120710808260b7002f0120710808020070002536070100416007000240e4c010057400700025e20721808160a70001c0401768281c007000d4122e03809480b70001c020a1283800277000240e4319008020a70039c0e55010041600700024040b052805000700000122e0381816006
  | 7, 1, 13 => 0x2f01207008284a00700024020b12ad0500070002404b30582850007000240e140100436007000d45c0701004160e70001c6401050941c007000262c07010041600700024040b052b850007000240e010582a2a007000240e026782c1400700024042b2082850007000d4120710808024170001c0401748281c00704c500e020982c001e8000240e02098004e1e7000d4040105828500e7
  | 7, 1, 14 => 0x240e0209c6014007000240e2b058284600700000120701004161760010012070100414dc70002594070102c70007000245c07012cc16007000d4120700904142570039c0f060082800277000ec1207010e0001e7000240e320104c001e7000245c070102d5c0070002404018b82850007000240e0200a1c001e7000240e021a10414007000ec12080380802007000d412070982c14257
  | 7, 1, 15 => 0x240e020582a38007000d4760903808024a7000240f1b0100414007000ec1202008a0001e7000240e02058e110007000240e218d00416007000240e022900448007000d4120722808020b7000240e020082e32007001d5ce078300414007000240e0105094001670001c0401100281c007000240e023782836007000d4120303808020b7000240e140082c4a007000240e0209829d0007
  | 7, 2, 0 => 0x240eda010ac16007000ec12070148014007000245c070147c16007028240e021d02c14008000240e210100416177003e004010582850007000ec12070102870007000240e1401478160070001c2002008281c007000240e0103080140070001c041305838001e7000240e02008290e00700024046e0582850007000240e320100604007001d412070104c14007000240e020982c011d7
  | 7, 2, 1 => 0xd4132303808020b7000240e020528000277000250a021582c14007000001207010a814006000240e022904c9400700025d4070982c14007000240e020982c00657000240e020302c94007000240e0205a987000700488124c0100414007003e05c0701004160070001c6402008901c007000240e020082d5a007000240e210086c4a00700000120703028002760002404019082850007
  | 7, 2, 2 => 0xec122e038080200700025d6070100414007000d40e02008281c277000d4120719009480a700014f2020982c14007000248e070302c14007003c876090380802007000240e020528c70007000240e017e0284a00700000120719018140060001c042b100281c007000ec1202008285000700024d0070102c700070001c04010583800ff700024042b0592850007000d4120701148020a7
  | 7, 2, 3 => 0x240e023782c480070001c0413059f01c00700024042b0582851277000258b260100416007000240e0112ad000277000245d250100416007000240e2b0308014007000ec1207012e870007000d412070082c94257000240e02158290e007000240e320100415247000240e02052b80027700024040105a9850007000240e1c1581816007000240e3201029400070001c04d60982c1c007
  | 7, 2, 4 => 0x2556020082c50007000240e01058f04a007000ec12070101814007000240e320102a5400700024042b058a110007000240e0220828ce007000240e0103104140070001c0401209f01c007000245c07010ac172770002442020082c50007000240e210100558007000d40e3201004140e7000ec1207008904a007000245c07010065200700024be071080802007000240f280100414007
  | 7, 2, 5 => 0x240e4c0104c14007000245c075904c16007000ec122e03808560070001012071080802007000240e023702800277001d41207010049400700024020b05094500070002564130582850007000240e020082daa007000ec12021582850007000240e550104c16007000d412070a008020b7000240e020982cfc00700024be07008284a007000ec120200ae850007000240e8301004001e7
  | 7, 2, 6 => 0x240e020582a5a007000240e3f0800802007000240e320147c140073a0240e021d02c14008001ac12070102870007000240e021d104140070001c020b12ad01c0070001c04b3058281c0070002404132082850007000d476090380414257000240e020582a58007000240e0605829400070001c042b208281c007000240e020982cfe007000245c070082c4a007000240f2b0100416007
  | 7, 2, 7 => 0x240e02058298ea07000245c07010ac36007004c812070100414007000240e021a02836007000240e0200cc414007004c01207008284a007000240e2b058f04a007000258a07010044c007000240e02058e1ae0070001c04010582a5ea17000b80e0200838a200700024042b0506c50007000240e2b0310414007000d4120710808021b7000ec12070112c14007004b812070302c14007
  | 7, 2, 8 => 0x240ec00100448007000240e021582cf8007000240ed30302c14007000240e0205928ce007000245c0700895c8007000240e010302c940070001c046e058281c007001a4122e0380802007000240e01128004e1e7000240e020582a6a00700024560b0509450007000d412071080416257000240e020582a68007000240e026b0ac16007001ac12020082850007000240f330100414167
  | 7, 2, 9 => 0x240f390302c14007000240e022092870007000245c077b80802007000240e83010ac14007000240e029c00414007000d476090380802247000d412070102c143870002404015792850007000240e3200894001e7000240e0205b8870007000ec12070129014007000240e320302c140070001c0537058281c007000240e2101006300070002404600582a6c007000240e105880414007
  | 7, 2, 10 => 0xd412020082c14287000240e022904c48007000248e461582c1400700024040105b8850007000245c070100400dc7000257c0b0509450007000240e021d02c94007004f81207010ac140070002404130592850007000240e029e82c14007000240e020082a78007000240e1a0102870007000240eb20982800277000240e020982e7600700024d0071900802007000240e020082a74007
  | 7, 2, 11 => 0x240e02050c470007000240e021a02dae0070001c04010528c1c007000240e020082e80007001000e020582870a17000240e02098290e0070002404730582850007000ec120701028ce007000240e32010067e007000ec12070081814007000240e2b0302c9400700025d407108041600700024040a1c0a000277001d41207008284a0070002404012092850007000240e0105894011d7
  | 7, 2, 12 => 0x240e2b0509400277000d4120701018160a7000240e321080856007000240e021482dde007000ec0e02158281c0070481c04730582801448000240f430100416007000245c071900870007000240413058a110007000ec1207012d402007000240e021d508140070050412070302c14007000240e02058e06600700014f22101004160070001c42020082c1c007000240e1001004001e7
  | 7, 2, 13 => 0xec12071581814007000269007010041600700008160a1c0a01c007000ec122e0380826007000240e0105d1c4a007000240401058a066007000d412021582c14287000240e02a302c14007000ec1207010e814007000240e02098741400700024260b050a00039700014f201058284a0070010004010582850a17000d4120701148260a7000245a020082c50007000240f451582c14007
  | 7, 2, 14 => 0x2f06a0903808260a7000240e02208298e007000d4120719008021e70039c123001004140070001c42021582c1c007000240e43010ac160a7000240e3201005ae007000d4120701530160a7001d4120701004480070052c0e5501004160070001c020b3e0941c007000245c320100450007000240e020082c154a70001c0413208281c007000240e02a482c1400700024420200abc50007
  | 7, 2, 15 => 0x240e023982800277000240e01059fc4a00700026a0070100416ff7000240e3a058284a00700024260b0509450007000245c070153c16007000ec1207010058c007000240ebe05094002770002406070102c70007000240e020992800277000240e01059f84a007000240f4e0302c14007000240e41050e04a0070002404130506c50007000240e020e0ac16007000240e02a682c14007
  | 7, 3, 0 => 0x245a070100400277000240e020582940007000d412ea03804160a7001d412300100414007000240e025982c001e7000240e0200904f80070000012070302c14006000240e32010ac48007000240e021490414007000240e02a9804160070002406020082c50007000240e020982cf80070002402410509450007000240e02a902c14007000240f510100414007000d4ea0903808020a7
  | 7, 3, 1 => 0x1c3402008281c007000240e0b250e04a007000240e32012481400700014f2023982c14007000240e02059298e0070001c040a1c03800277000240ec8058284a007000240e21010d0820070001c0401209281c0070037c0e026f10414007000d40a7901004160a7000240e020082cba007000240e022089070007000258407058284a007000240e02aa0ac160a7000240e022506c70007
  | 7, 3, 2 => 0x24020b2509450007000d412070110414387000245c07011480200700008020a1403800277002f012070102870007000240e32012cc9400700024040120890500070002404012506c50007000245d560100416007000d412070102c14677000d4120700818160a7000240e023709814007000d40e020082cf80e70001c040105d541c007000240e4c0100448007000240e023702c001e7
  | 7, 3, 3 => 0xd4120715818160a7000d412020090414287000240e2b0589568007000b80e32010041c007000d41207010e8160a7000d412020982c14287002f012020082850007000240e025f10414007028240e020082c00ff80001c0401058cc1c007000240e021482c940070001c0401050c41c007000240e1305094002770000012070582846006000ec0e02098281c007000d41207012d4020b7
  | 7, 3, 4 => 0x240e027e02870007000d412c203808160a7000240e020082ab2007000ec1207010ac001e7000240e010e8284a007000248e460082c94007000d41207ac008020a70001412070302c14007000240e322280802007000248c010582aae007000240e21010044c007000ec12070100400377000240e210100400aa7000240e430104c160a7000240e020087c14007000240e023982cfe007
  | 7, 3, 5 => 0xec12070109070007002f06a09038041425700026b6070100416007000240e02008910e007000d412070102c943873a02628070102c140080001c04010582ab40070000c0e020082c1c0070000012070e0181600604c500e020982c480080001c0241050941c007000258a0701004d4007000240e0209890002770480c0e020084c16008000ec122e038044a007000245c07011bc16007
  | 7, 3, 6 => 0xec12c503808020070002405200582850007000240e01059f04a00700024040b050e050007000d412070104c14277000d412020082c942870039c0f060090414007000240e020982e04007000240e02009f036007000240e020982c00ff7000240e0200d7014007000240e012509400277000240e025f02c9400700024020a0d89450007000258a07011b816007000240e021587c14007
  | 7, 3, 7 => 0xd40e0200904140e7000240e021c0004e1e7000d476091701c0401700010120701006be007000240e020082ebc007000240e0220829400070000012071d02c14396000240f5d1582c14007000240e2b058284a0070000012070310414006003c812020082c50007000240e0215d7014007000240e0200afc00277000240e320a008020070037c0e026f02836007000240e0200a7016007
  | 7, 3, 8 => 0x245c07010d016007000d41201058284a287000240f620082c14007000d4120719009660a7001ac1207010ac14007000240401140004e1e7000245c070114826007000d412020082836287000d412070582870257000240e020082ec20070002404060582850007000240e02208295c007000240e1a01004001e7000d412070102c14c77000240f600100414007000240e0215a7016007
  | 7, 3, 9 => 0x240e020582941277000240e01120940027700014f2020582870007000ec128c0100414007000240e02059295c007000240f621582c14007000d5be0701378160a700025d4070582870007000240e02b202c14007000240e020592940007000240e430082c14257000240e2101004400070000012070302c94006000d4120701004167c7000240f63058284a007000d41207010a4160a7
  | 7, 3, 10 => 0x8560b050a01c007000d412075202c14257000240e3201006d0007000240e130582801677000d412071908404017000d41207012f8160a7000240e024782c1400700024c807010041416700008020b050a01c0070001c040b3e0e01c00700025d407b302c14007000240e21010ac40007000240e020082aca0070002404a40582850007000245c071900802007000d4124723004160a7
  | 7, 3, 11 => 0x240f620582940007000240e01058297a007000006a0903818160a6001e404010582ad6007000240f6a0302c14007000d412070104c160a7000ec12070302c14007000240e790302c14007000240e010d89568007000240f691900802007000240e0b052804a0070000012080380802006
  | 8, 0, 0 => 0x120700828362500380000090380802fc05001c0009038085601058003d000000240e210082c4a007000ec120701006dc0a004000120701538160a1c002000000481c040b1c0003ce00b68240e3201004140080039c0e020082c140e00400012076d008020b05002000000481c42020086c00e00049900e020082c001e8000ec120701004164a0040001207010ac160a070020000903ac4040120828010000481ed8320100414008
  | 8, 0, 1 => 0x122e03808021d00380012020082c1428b7802000400481c040105890010000481c04460082c001e800024054e0082c1428004000126403808020b05002000001a8240e020082c94e00000240401058a0001e7000240eb20100416000f40000e020082c1425070020000903808a40105828010000481c04130582800ec8000240e0200b78140013c00012cb03808260b050020000903808741305828010003a8240e320100414008
  | 8, 0, 2 => 0x240e020082c157400400000092f81c040105001c000719008020b05038010000481c05061582c14008005cc120701004160a004000137203808020a0009e00171048b80e020082c010000481c042b0082c1400800000120701480160a003800120710808036e058020000903808020b120e001000048b80e02a7004160080039c120701004167e0040001207b8008020b05002000001d8240e020089000e00000240e020582870007
  | 8, 0, 3 => 0xec120710808020b00400000091701c040105801c00000481c04011206c00e001d8245c070100414008000d4800903808020b054000800903808020b7100200009b901c64020082801000003c812070100416007000240e210102c1438004000000903b00040105001c000903ac4040105928010000481cf22101004160080000012020082c1428003800137503808020b05002000000481c0401052b000e000481c036e058284a008
  | 8, 0, 4 => 0xec120701006ee0a0040000009038080c0b05001c017203808020b0503801000048b80e020082c01278000001207010ac163c003800122e3401c0401058020003b0481c020b0509401000048b80e0200c00160080000012070082c482500380012020082c14280049e00000020240e020082800e000481cf201058284a008000d4120701004160a1c400000351d8240e0200829c00093201c042b05828010000481c04010582aec008
  | 8, 0, 5 => 0x240e020982c1428004002f23b0481c04010500200000048b80e021582c00e00000240e021a02c140070037c120701004820a004000120701538020a0009e000000481c04010009c3ce001d8240eb101004140080000012021582c142800380000350481c42020082dc000903ac8042b05828010006f8240e020982c14008000001207010041778003800122e03884040105802000096581c04010592801000000240e022904c14007
  | 8, 0, 6 => 0xec1207010041400764000131403808020b050020000903804177705094010001a826f60701004160a8000ec12cb03808020a004000760903808020b120020000903884043405828010000481c42b10100416008000240e0200904140e0040000a0903808160a1c002000092381c0401058003d0000481c6402a700414008000240e210100417770040000009038c8040100079c017a0481c04010582801000000d412070082c14257
  | 8, 0, 7 => 0x14122e03808020b0040006a09039e404010582a0003b0481c040105001b900004b140e020082c14008000240e020082c14ac004000135003808020b05002000092381c04010582801000be0240e020082c140080001412020082c14280040000009038c8040105001c000701538020b05038010000001c040105838001e7000240eb10082c142500400000750481c040105001c00000481c0401058023ae000481c04010982c001e8
  | 8, 0, 8 => 0x240e0283004820a00400012cb03804160a1280200000029e404010582800e000481c64210100414008000001207010ac140013b814120701004160a00512400e70481c0401058003d0006f8240e020082c94008000d4760903808020b054000120710808020b003b2000090380856011002801000000d4120701004162470000012ea03804160a0038001207010acc00b0500200009038840401050004f000000240e025202c14007
  | 8, 0, 9 => 0x240e020082c14a0004000122e0380afa0105802000350481c04015202c150000481c040105894001e80000012070102c1467003800124703808560b05002000093201c04130582801000000240e010302c14007000000e020082cf80e003800120701148260b05002000000481c64021582800e00049900e020082e04008000240e3201004148700400012070082c1425003b2000091701c04c40082c010000481c04010592850008
  | 8, 0, 10 => 0x1207010e8160a003800760903808020a14002000df0481c040105a98010000002404130582850007000240e0215804820a004001be09b901c040b05002000096291c0e020082c010000481ed8020082c140080000012072a808020b003801be3b0481c040105002000000481c04b50082c00e000481c042b0982c140080000012070110414380038001207bf084040105802000350481c040b050e001000038840401058281c008
  | 8, 0, 11 => 0x240e32c0008020a0040000a09038c8040105002000df0481c04010506c010001a8245c070100416008000240e212a808020b004002fe0903808020b05002000091701c0401058cc01000000240e2b0302c1400700000122e03808260b003800000901004820a14001c000903ac8040120828010001a8240eb101004160a8000d412020082c142800400012cb03808020b12002000050481c0401050004f000000240e4c0100414007
  | 8, 0, 12 => 0x5b41207010ac160a0040001207010ac160a12802000093201c04010592801000000240e026402c14007000240e2101004160e004000120701004160ab58020003504b2c0e020082c150000481c05390082c140080000012c203808160a003800137203808020b0007a000df0481c020b05094010000481c051f0082c1400800604760903808020a004000120710808020b14002000090390c040105828010000481c042b0582940008
  | 8, 0, 13 => 0x504120701004160a004000120701118020b250020000004808020b250a000e000481d64020082c9400800614120701004160a004000120701004160ac200200009038c8042b058280100004dc80e020082c140080002404010582851830040001207010ada60b05002000090380b040105828010000481c042b0082c94008000240e32015f4020a004000000903b68040105801c00000481c040b250e000e000481c020b0509450008
  | 8, 0, 14 => 0x248e0701004820a004000760903808560105002000350481c64020082801000028240e020082cfe008000248e070104c160a004000003b0481c040a1c001c00000481c64020982800e00000240e02008290e0070010012070102c143800400076093201c0401050020000903ac4040161828010006f8240e020082c48008000240e02aa004160a004000131403808260b05002000090380a722b0582801000000240e020982800277
  | 8, 0, 15 => 0x1207108081638003800120701004264105002000356f8240e020082c1500004808020b050e050008000ec120701118020a004002820903808560b05002000000481d62010582872e00049900e020082836008000007609010041428003800760903ac8040105002000093201c42020082c010000481c0413c302c140080010012020082c1428004000137203808560b05002001731d8240e020082801000000240401058a110007
  | 8, 1, 0 => 0x122101004162800380000bc1a8240e0200829c00000481c160a1c09400e000481e66320100414008000240e0200980164a004000120701624020b050020000903e2004010582801000000240e02058298e007005c4120701004160a0040006a0903808020b050a20000903884042b0082c01000049900e01058284a008000000e0200904140e003800122e03808020b1c0020000903804160a12e1c01000000ec122e0380802007
  | 8, 1, 1 => 0x248e0701004164a004000000903808520b05001c00090380a9c2b05828010000481c04010582aae008000240e02b702c14380040000e020082c140e0062e0000004804160a128a000e00000240e026b0041600700027140701004160a00400000091701c04010d801c00e70481c04012082801000000240e020082c0037700000120719009660a003800000903808024a0009dc0009038ac020b05094010000002404010506c50007
  | 8, 1, 2 => 0x240e020082c1487004000120200db8160a140020000903808021305928010000491c0e023702c14008000240e790102c1438004000000903a0c040105001c00093201c0401058900100004e380e020082c14008000ec120701004c00a004000120701004820a1280200009038840401058006f00004808020b050a31a008000240e02058287000c64000120710808020b00286000000481c0401059f000e00000245c070082c4a007
  | 8, 1, 3 => 0xec120701004260a00400000350481c040b050e1c000903e40040105828010000481c04016f104140080039c120701004164a00400012070102c1438c78020003b04808020b050a0010001d8248e07010041400800000124723004160a0038006a090380a0c010582a000000481c042b0582800e000481c0401050e000278000ec12070102c1438004001f00903808020b05002000006f81c04de0582800e000481c64020982c14008
  | 8, 1, 4 => 0x14120701004160a004000003504808020b050a1c00350481d64020082c150000481c040bbb82870008000240e020082c94250040001247038840401058020000917008020b050a0010001d8240e020082800398000001207008284a0013b8000009038c8420200801c00000481c04be0582800e00000ec0e02008281c007000d41207010ac020b054001ce092381c020b050020004003808020b05038010001d8240e0200e1814008
  | 8, 1, 5 => 0x27240701004160a0040000a0903808560b05002000096581c040b050e001000738240e21010041600800000120701004480013b800760903808020a128020000958808020b050a00100004808020bbb82850008000240e3201004164a004000000710808020b07001c00000481c86020082c14e00738ec12070100414008000240e21010070c0b004000124703804160a128020000903808039105828010000481d62020582870008
  | 8, 1, 6 => 0x240e01058284a00b3c00000350481c04010509dc00000481c04130582800e0020024c80701004160a8000245c0701004140013c002da0903884040105802000000481c040105801fee001a8240e0200980160a8001d4760903808020a0040000009038c8040112001c00098081c040105828010000481c054e0090414008000d412070164c020b054000000903840040105001c000903808160a1c001d90000481c054e0982c14008
  | 8, 1, 7 => 0x240e0205828702800400000090380416255a001c0009b901c42020082c01000000240e02058295c007000001207010ac820a003801be0903808160a1c002000350481c04010982c150000481c42020090414008000240eb101004140013c003280903808020b05002000000481c040b0528000e000481c6401058284a008000006a0903809480b0538007609b901c04010500200000000240e060582800c001a8248e0701004160a8
  | 8, 1, 8 => 0x240f4e0082c14250040006a09038c804010582a000090380a9c010506c01000000240e021582c94007000240e020082c14fa0040000e020082c140e003b2000cb03808020b0503801000028240e02009041400800001f00701004160a0038006a0903808020b05096000050481c0413058280100004808020b050a01c008000001207011b8160a003800003b0481c040100079c00400481c0401058003d00003808020bbb8281c008
  | 8, 1, 9 => 0x37c0e020082c140e004000120215804160a14002000000481c04132082800e00048b8c8070100416008000d412070104c160a00400000090102c143814001c000903808020a070004f000028240e020082c940080000012070082c14250038001207010ac160a1c002000000481d64130582800e00739000e020082c140080002405060082c142800400012ea03808020b050020003b0481c42020082801000000240e021582c15277
  | 8, 1, 10 => 0xec1207010ac160a004000000903808e60b05001c00050481c020b05094010000481cf2021582c14008000006a0903808020b053800000903af8160a12801c00000481c04130592800e000481ed4020082c140080052c120710808020b0040006a090380a9c010582a000090380856060582801000ca8240e020082c14008000245c07010043a0a0040000009038ac160a12801c0000358240e020082800e0004ac804010582850008
  | 8, 1, 11 => 0x240eb1010ac160a0040001207158040c0b050020000001004160a1403800e000481c04011d02c140080002404010982c142800400000091701c640200801c000903ac404290582801000000d41207010ac160a700000120701004143100380000090384c160a000e5c00002001c04010582942e0004b2c0e020082c001e8000240eb101004160a0040001207b5008560b05002000092381c040b050e001000049900e320100414008
  | 8, 1, 12 => 0x65c120701004160a0040032c0903808020b05002000000481c04012089000e00000240e020092836007000ec12070104c160a0040000e0200980160a0700200009039e4041305828010000481c04010592870008000240e0209db8160a0040000a0903808e60b05002000096101c040105828010001a814120701004160a80039c12020082c14280040006a0903804160a12802000000481c260b0509400e0004808020b050a000398
  | 8, 1, 13 => 0x903ac404130582801000000d412070104c160a7
  | 9, 0, 0 => 0x481c0401058284a0080481c040105828003980481c0401c302c140080481c04010982c140080491c0e020082c14008000240e320100414007000240e0200828002770481c04013002c140080481c04010582800a18000245c07010041600700024040105828500070481d64020082c140080481c042b0082c14008000240e020582870007049900e020082c140080481c05060082c14008
  | 9, 0, 1 => 0x481cf2020082c140080481c0401b702c14008000240e01058284a0070481c04010582870008000240e020082c94007000240e0200904140071a8240e020082c14008000240e020982c14007028240e020082c14008000240e021582c140070481c04010582801278000240e020082c140070481c054e0082c1400804dc80e020082c140080481c64020082c14008b68240e020082c14008
  | 9, 0, 2 => 0x481c040105828500080481d62020082c14008000d4120701004160a71d8240e020082c14008
  | 10, 0, 0 => 0x240e020082c14007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0xfff00000000000fffffff0000000000000000000000000000fff0ffffff0000ffffffffffffff0000fff000f8f8fffffff00000000000000fffe6e60000000fffffff00000000000000fff0000fff0000fffffc0fc0ff00000ffc0000ffc0fff0ffffffffff000000000000000000
  | 0, 1 => 0xe38e6e600000000000000fff0000fffffff0000000fffffffffff000fffffff000000000000000000000000000000000000000000fff0e38000f8f8fc0f838fc0fc3cfc0c000e38e6e6e38e736e38e332e38afff0000000fffffff00000000000000000e0e0e38e736fc0fc3ce008
  | 0, 2 => 0xfffe6e6000000000000000000e38000f8f80000000000000000000000000000fffe736ffffc3cffff0000000000fffe736fff0000ffff000000000000000000000000fff0e38000f8f80000000000000000000000000000fffe736000000000000000000000fff0000ffffc3cffff
  | 0, 3 => 0xe38000f8f8000f800000fc00fff0000e38e6e6000000000000000000000000e0e0e00e030fc0fc3ce008000e38e6e6e38e736e38e332fffa1c7fff070703f07c703f03c303f300000000000000000ffffc3c0000000000e0e0fffe736fc0fc3cfc0c0000000000e38e73600000000000
  | 0, 4 => 0xe38000f8f80000000000000000000000000000fc00000fc0fc3cfc0cffffffffff000ffff000ffff00000000000000e38e73600000000000ffffffffffffffffffffffff000ffff000f8f8000000000000000000000e38e6e6fffe736fffe332ffffe38000f8f8000f800000fc00fc00
  | 0, 5 => 0xe38e6e6000000000000000000000fffe6e6e38e736fffffffe38a000fff0000e38e736fffffff0000000ff8e6e60000000000ffc0fff0ffffffffff000ffc0000ffc0fff0e38000f8f800000000000000fff0fc0fc0ff0000000000000000fff0fff000fffffffffff0000000ffff
  | 0, 6 => 0xe38e6e6000000000000000000000e00e600000e700000e300fff00000000000ffffffffffffffffff000e00e600000e700000e300fff0fff00019191c718c900000001c75e38000f8f8ffff838ffffc3cffff000fff0000000000003f03c3000000000000000000000ffffc3c0000
  | 0, 7 => 0xe38e6e6fffe736fffff3efffffff1c719191c718c91c71ccd0005000fffe6e6000e700fffffffe380000e38e6e6000e700000e300e380fff000f8f8ffffffffc0fc3cfc0cffffffffff00000000000000fff0000000000000000000000000000003f03f00fffff003ffff003f000f
  | 0, 8 => 0xfff0000fff0000fffffffffff00000000000000000fff00000000000e38e6e6fff0000fff0000ffff000e38e6e6fffe73ffffe33fe38fffffffffff000000000000000000000000000000000000000000fff000000000000000000fc0fc3c0000fffffffffffffffff00000000000
  | 0, 9 => 0xfc0e600000e700000ffc0fff0e00000f800000f800fc0fc3cfc00000000e0e0fffe736ffffc3cffff00000000000000000fc0fc3c0000fc0fc0f800000ffc0000ffc0fc00fff1c719191c718c91c71ccd1c750000000000fffe736fc0fc3c0000000ffffffffff0000000ffff0000
  | 0, 10 => 0xfc0fc3c0000000e38e6e6000e700000e300fff00000000000fffe73600000000000000000e0e0e38e73600000000000000fffe6e6e38e736ffffffffffae38000f8f8fc0f838fc0fc3cfffc000000f8f80000000fc0fc3cfc0cfff0001919fffffff0000000ffff
  | 0, 11 => 0xe38000f8f8fc0f838fc0fc3cfc0cfff1c7191900018c90001ccdfff0ffffffffff00018c9000ffff000000000000000000000fc0fc3cfc00fc0000f800000ffc0000fc00fff0e38000f8f8ffff800ffffc00ffff000fff0000fffffff0000000fffffff1c7191900000000000000fff0
  | 0, 12 => 0xffffffffffffffffffffffff000f0000000000e38e73600000000000000e38e6e6000000000000000000ffffffffff0000000fffffff0000000fff000000000000000000fff00000000000000e7000000000fff0fc0000f800000ffc0fc0fc3cfc00000fc000000000000000ffc00000
  | 0, 13 => 0xfc00000000000ffc00000000fff0000fc000000000000000ffc0fff0fc003f00ff000ffc0fff003f000f00000000000000000fffffff0000fff0000000ffffffffc0fc3c0000000000e0e0fc0e030fc0fc3cfc0cfff000e0e0ffffffffc0fc3ce0080000000000e38e73600000000000
  | 0, 14 => 0xe38000f8f8fc0f800fc0fc00fc0c0000000000e38e736fc0fc3c0000fff000f8f8fffffffffffc3cfffffff0000000fffffff0000000fff0fc0fc00000000ffc0000ffc00000e38000f8f8fc0f838fc0fc3cfffc000fffe6e6e38e736e38fff2e38afff1c71919ffffffffffffff000f
  | 0, 15 => 0xe380000e38e736e38e33200000000000000e38e736e380000e38afff00000001c718c9fc0fc3c0000000fffffffe38e736fffffffffffe38000f8f8fc0f838000fc00fc0000000000000000000fc0fc3cfff000000000000000000000000000001c7fff070700007c000003c003f0
  | 1, 0 => 0x1c7fff070700007c700003c30000000e38e6e6fff003ffff003f000f000fff00000000000000ffc00000000e00e600fffe736fffe300ffffe38000f8f8fff0000fff0000fffffff1c71919fff18fffff1cff000fffffff1f1f1c718c903f03c31ff7e38000f8f800000000000000fff0
  | 1, 1 => 0xffffff0000000ffc0000ffc00000e38000f8f8000f800000fc00fff0fff000f8f8000ffc0000fc00fff0000fc000000000000fc0fffc0000fc0000f800000ffc0000fc00fc00000000ffff00000000000000ffff000000000000000000000000fff0000000e6e6e38e7360000000e38a
  | 1, 2 => 0xfff0707e38e73603f03c303f3000000000000000000000000fff00000000000ffffffffffffff000f0000000000000ffff000ffff0000000fffe6e600000000000000fff0ffffffffff000f800000fc00fff0ffffff0000000000000000000000e38000f8f8fff0000fff0000000f
  | 1, 3 => 0xfff000191900018c900000000000e38000f8f8ff8ff3efc0fc3cfc0c000e38e6e6e38e736000e300e380000fffe6e6000e700000ffc0e3800000000000fffe736fff0000fffffff0000000000ffc0000000000000000000000e38e736fc0fc3c0000fc0fc0ff00fff003ffff003f000f
  | 1, 4 => 0xe3f000f8f8ffff83ffc0fc3cfc0c000e00e600e38e736000e300e380e38000f8f8fc0fff8fc0fffcfffc0000000000000ffc0000ffc0fff0e38000f8f8e00e030e00e030e008e38000f8f8fc0f83800000000000fff00000000000000000000000000000000000fff003ffff003f000f
  | 1, 5 => 0xfff000ffffffffffffc0fc3cffff0000000000fff0000fff0000000f000fffe7e7e38e736e3fe3f3e3fb000fff0707000000003f03c303f3000e38e6e6fffe736e38e332e38a1c7fff0707000000000000000000e00000f80000000000000000fff0fff000f8f8fffffffffffc3cfc0c
  | 1, 6 => 0xe38000f8f8ffff838fc0fc3cffff0000000000e38e7360000000fff0000ff8e6e6e38e736e38fff2e38a000e38e6e6000e736000e3320000e00000f800000f800000fc00fff0fc0fc0ff00fffffc0fffffc0fffffffffffffffff0000fff0000ffff000e38e6e600000000000000e380
  | 1, 7 => 0xfff00000001c718c900000000000ffffffffff000ffff000fffffff0ffffffffff000ffc0000ffc00000e38000f8f8ffffffffffffffffff1c7fff000003f07c703f03c30000000000e0e0e38e736e00e030e008000e3fe6ffe38e736fffe33fe38fffffff00001c718c9fffffff0000
  | 1, 8 => 0xfffffffffffff003ffff003f000f000fffe6e6e38e736e38e332e38a000fffe6e6fffe736fffffffffff0000000000e380000fff0000e38ae38000f8f8fc00000fc00000fc0cfc0fc0ff00000ffc0000ffc0fff0e38000f8f8fc0f838fffffffffffe38000f8f8fc0f838ffffc3cfc0c
  | 1, 9 => 0xfc7fffff07000ffc7000ffc3fff00000000000e38e736e00e0300000fff000ffff000000000000000000000fffe6e60000000fffffff0000e38ffff8f8fc0f838ffffffffc0c000e38e6e6e38e736e38e332e38a0000000000e38e7360000000e380fc0fffff00000ffc0000ffc0fff0
  | 1, 10 => 0xfff1c7191900018c90001ccd0000000e38e6e6e38e736e38e332fffa000000e6e6fffe7360000000ffffffffffffff000ffc0ffffffffff0000fff00000000000000ffc00000000000f8f8000000000000000000e38000f8f8000000000000000000ffffffffff000ffc0000ffc00000
  | 1, 11 => 0xffffc0ff00fffffff000ffc0fff0fc00000000000ffc000000000000fff00018181c718c91c01c0c1c04fff000f8f8000000000000000000fc0ff8ffe6000ffc0000ffc0fff0000e38e6e6e38e736fffe332e38a000fffe6e6fff0000fffffffffff000e38e6e6fffe736e38e332ffff
  | 1, 12 => 0xfff0000000ffffffffff0000ffff0000000000e38e73600000000000fff000f8f8ffff838ffffc3cffffe38000f8f8000f838000fc3c0000000fffe6e6e38e736ffffffffffa000e38e6e6e38e73600000000000fff000f8f8ffffffffc0fc3cfffce38000f8f80000000ffffc3c0000
  | 1, 13 => 0xe38e6e6e380000e380000e38a0000000000e38e736fff00000000e38000f8f8fc0f838fc0fc3cfc0c000fff0000000000000000000000e38000f8f8ffff838ffffc3cffff0000000000fff0000fff0000ffffe380000000fc0f838fc0fc3c00001c7fff070703f07c703f03c30003
  | 1, 14 => 0xe38000f8f8ffff838fc0fc3cfc0c0000000000e38e736fff0000e38a1c7fff0707000ffff000ffff0000ffffffffff000ffc0000ffc0fff00000000000fffffff00000000000000e38e6e6ffffffffffffffffffffffffffff000ffc0000ffc0fff01c0fff070000007c003f03c303f0
  | 1, 15 => 0xfffe6e6000000000000000000000000e6e6fffe736fff0000ffff000ff8e6e60000000000ffc00000fff000f8f8fc0f838fc0fc3cfc0ce38000f8f8fc0f838ffffffffc0c0000000000000ffff000ffff0000fff000f8f8ffffffffc0fc3cfc0cfff0000000fffffff00000000000
  | 2, 0 => 0xfff0001919fff18c9fff0000ffff0000000000fff000000000000000000fff0000fffe736fffffff0000fff1c719191c700001c700001c75fff00000001c718c91c700001c75000e38e6e60000000e38e3320000fc0fffffe6e38fff6ffffffffffa000fc0e600000e700000ffc0e380
  | 2, 1 => 0x3f00fffff003ffff003f000f000000e0e0fffe736fc0e030fc0c000fc00000e38e736000ffc00000000fffe6e6000e736000ffff000003f03f0000fff003ffff003f0000000000e0e0fffe030ffffc3cffffe38000f8f8ffffffffc0fc3cffffe38000f8f8ff8f838ffffc3cff8e
  | 2, 2 => 0xfff000fffffc0f838fc0fc3cfc0c000fff0000fffe736fffffffffffffffffffff000ffff000ffff0000000fff00000000000ffffffffff0000fffe6e6e38e736fffffffe38afff000f8f8000ffff000fc3c0000000e38e6e6e38ffffe38ffffe38a1c7fff0707fff0000fff0000ffff
  | 2, 3 => 0xffffc0ff00000ffc0000ffc0fff00000000000000e7000000000fff0fff1c7191900000000000000000003f03f00fffff003ffff003f000f000fff0000fff0000fff03c3fffffff0000000fff0000fff0000fffffff1c719191c718c90001ccd1c75e38000f8f80000000fc0fc3c0000
  | 2, 4 => 0xfc0fc0ff00000000000000000000000e3800000000000fffe3320000000fff00000000000fffffff0000e38e38fefe000000000000000000000e38e6e6e38e736fffffffe38afffffff8f8fffffffffffffffc0cff8000fff8fc0fff8fc0fc3cfffcfc0fc0ff00000ffc0000ffc0fff0
  | 2, 5 => 0xffffffffffffff0000000fffffff0000000fff0fffffffffffff0000fff0000000f00003800e6fff0036fff0032000f000e380000fffe736fffe332000003800000f8fff0038fff003c000ffff000f9f9fc7f8f9fc0fc3cfc7de38000f8f8ffff83800000000000
  | 2, 6 => 0xfc0fffffff000ffc0000ffc0fff003f00000fffff003f0000000000f00003f0000fff0000fff003f000f03f03f00fffff0000fff0000000fffffffffffffff838ffffc3cffffffffff0707fffffff00000000000fff000fffffc0fffffc0fc3cfc0cfff000f8f8fffffff000fc3c0000
  | 2, 7 => 0xe38e6e6e38e030e38e030e38afff000f8f8fffffff000fc00fc00fc0fffffff000ffc0000fffffff0000fff0606038070603f03c30382000e38e6e6e00e030e00e030e0081c7fff0707000000003f03c30000ffffffffffe38fff6e38fff2fffae38000f8f8fff000000000000000
  | 2, 8 => 0xfffe6e6e38e736e38ffffe38affffffffff000ffc00000000fff00000000000fc00000fc00000fffcffffff0000000000000000000000000fffe6e6fff0000fff0000ffffe38000f8f800000000000000fc00fffffffffffffffff000ffc0fff0fff000ffff1c718c90000000ffff
  | 2, 9 => 0xfc0fffffe6000ffc0000ffc0fff0fc0ff8ffe6e38fff6e38fff2fffaffffffffff000e700000e300fff0000000000000000000000000fff0fffe38e6e6ffffffffffe332ffff0000000000fffffffffffffffffffc0fc0ff00000ffff000fffffff0ffffff191900018c9fffffff0000
  | 2, 10 => 0xfff000ffff000ffff00000000000ffffff00000000000fffffff0000000fffe6e6e38e736fffffffe38afffffffffffff000000000000000000fffe6e6e380000fff0000e38afc0fc0ffff000ffc0000ffc0ffffe00000f800000f800ffffc3cfff0ffffffffffe38e736fffffffe38a
  | 2, 11 => 0xe0e0e38e73600000000000000e38ffffe38e736e38e332ffff00000000000000000fff0000fff0e38000f8f8ffff83fffffc3ffc0f000fffe6e6e38e73600000000000000fffffff0000000fffffffffff000fff07070000000fffffffffffe38000f8f8ffff838ffffc3cffff
  | 2, 12 => 0xffffffffff000000000000000000000000000000000000000000fff01c7fff070703f07c700000000000000fff00000000000000ffc0fff0ffffc0ff00000ffff000ffc0fff00000000000fff003ffff003ffffffff00719191c718c91c7000d1c75000000e0e0e38e030ffffc3ce38a
  | 2, 13 => 0xfff0000000fffffff00000000000e38e38fefeff8ff3eff8ff3eff8efffe38e6e6fffffffe38e332e38ae38e38fefefffff3efffff3effff000000ffff00000000000000fffffffffffffffffffc0fffffc0ffff000e38e6e6e38e736fffff3ee38a000000e0e0e38e736e38e030e38a
  | 2, 14 => 0xffffffffffe38e736e38e332e38a00003f00ff0000000fff003f000fe38ffff8f8ffff838fffffffffff0000000000fffffff0000000fffffffe38fefefffffffff8ff3eff8efc0fffff00000ffc0ffffffffff0ffffffe6e6ffffffffffffffe38aff8fc0fff8ffffff8ffffffcffff
  | 2, 15 => 0xffffc0ff00ffffffffffffc0fffffc0ff8ffe6ffffff6ffffff2ffffff8fc0fff8fc0fff8fc0fffcfffcffffff0000fffffff000000000000000000000fffffff00000000000fff0000000ffffffffff00000000ffffc0fff8ffffffffc0fffcfffc000e38e6e6e38e736e38e332e38a
  | 3, 0 => 0xfff0000000000ffff00000000000fffffffffffc0f838fc0fc3cfc0cffffffffffffffffffff0000ffff03f00700191c700091c7000d0005fc0000ff00000ffc00000000fff0ff8ff8fffeff8fffeff8fffefffeffffffffffffffffffc0fc3cfc0ce380000000ffff83800000000000
  | 3, 1 => 0x3f00000000000fff003f0000ff8ffffff8fc0fff8ffffffffffc0000000000fff00000000000ffff03f03f00ff000000000000000000000fffffff000000000000000000fc0fff0000000ffc0fffffff0000ff8000f8f8fc0fff8fc0fc3cfc0c000fff0000fff0000fff0000ffff
  | 3, 2 => 0xffffc0ff00fffffff00000000000ffffffff00fffffffffffffffff0ffffffffffffffffffffffff0000ffffff0000ffffffffffffffffff0000000000fff0000fff0000fffffffffffffffc0f838ffffffffc0cffffffffff0000000000ffc00000fffffffffffffe736fffe332ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x924fff5050492529bfffffff24904924922b2bb6d2940b6d2540ffffffffffd4d4ffffffffffffff6db0fffb6dfcfcfffffffd92dabfd92cb6dffff6f6cb2d6bffffffffa69a4924922b2bfff2940fff2540fffffc0fc0ff00249ffc0249ffc0fff0ffffffffff92484249249028924f
  | 0, 1 => 0x6c9eb8efe6a69ad64a69a560fffa0006db7b7b0000000b6db568b6df249efbffff82084249249028924fdb6db62b2bfff7bdbfff6fd7ffffe38249f8f8fc0f838fc0fc3cfc0c249e38e6e6e38e736e38e332e38afff9248484fffffff4924a974920b6db6df4f4ebaf7bffd2febfe508
  | 0, 2 => 0xffffffffff92484249249028924feba6dbfbfb92480209249028924fefbefbfffffffff7efffff7effff6dbcb2afaffffef76fff6752ffff4804802b0024929402492540fff0efbefbffff92484249249028924ffff9248484fffffff4924a974920cb26db7b7bfff7958ffffd7cffff
  | 0, 3 => 0xeba6dbfbfbb6df960b6dfd68ffff249e38e6e682084248208020820aa28249f0f0e80f038fc0fc3ce4086dbebaefeff7def76f7de772ffff1c7db6070703f07c703f03c303f38206db50504925018ffffd7c2490fffb6dfcfcffffffffd2febffd2cfff9248484fffffff4924a974920
  | 0, 4 => 0xe38249f8f890080209009028900cc302497878fc07818fc0fc3cfc0cb6db6dd4d4000d6bf000dabf00002498208484e38e73641042124100b6db6dd4d4492d6bf492dabf0000ffffffffff92484249249028924f6dbebaefeffffef76fffe772ffffe38249f8f8b40f820b40fc28fc0c
  | 0, 5 => 0xefbefbffff92484249249028924fb6dffff6f6ebaf7bffffffffe79ab6dfffd4d4ebaf7bffffffff6590fc9ff8ffe6a69ffe4a69ffe0fffaffffffffffb6dffe4b6dffe8ffffeb86c9fbf8b49a960b49b568fffcfc0fc0ff00249ad40249b540fff06db000afafb6dad640000000db6f
  | 0, 6 => 0x6dbebaefef92484249248020924f6dbea0ef84b6def64249e740fff000000000006db7bdb6db6fd76db06c0e80ef00249ef40249e740fff04920000909145084000000001865eba6dbfbfbffff978ffffd7cffff104db60000012028303f03c30090924fff5050492529bfffffff2490
  | 0, 7 => 0xefbefbfffffffff7efffff7effff92414510100821089082188d0000b6dffff6f6ebaf7bffffffffe79a249e38e6e6a28e724a28e320e38afffb6dfcfcffffffffd2febffd2cffffffffffb6dad64b6db568ffff4924922b2b92400009240000924f03f03f00ffdb6003fdb6003f000f
  | 0, 8 => 0xdb6fff7b7bfff7bdbfffffffffff00049200004920000fff254024906dbebaefeffffad64fffa560ffff249e38e6e6ebae73febae337e38affffffffffdb6d6bfdb6dabf924f4924922b2bfff2940fff2540ffff82024950504805018fc0fc3c2400fffffffffffffffffdb6dabfdb6f
  | 0, 9 => 0xfc0fc0ff00249ffc0249ffc0fff0e20249f8506c0f818fc0fc3cfc00ffffffffffffffffffffffffffff924b6d5050492529bfd2febf2400fc0fc0fc00249ffc0249ffc0fdb0db61c719191c718c91c71ccd1c75efba69d4d4fffff7efd2fe3e6d204922495050fff294049290284920
  | 0, 10 => 0x924fed5050492529bfdbffff24906dbebaefefb6def64b6de760ffff6db8208484fffef7649242124920b6db6df4f4ebaf7bfd92dabfc108ffffffffffffffffffffffffffffeb86c9fbf8fc9f978fc9fd7cfffc00024978780000000b40b428b40c492000090934d294000000005965
  | 0, 11 => 0xf3cb6df8f8fd2fabbfd2febffc0cda45c53b1024939c92493dcdfff092434d5050000108900098ad0000c302497878fc07818fc0fc3cfc0cfc0fc0ff00249ffc0249ffc0fff0eba6dbfbfbffff960ffffd68ffff924fff5050249294092490284920db65c73b1934d294034d3548fff5
  | 0, 12 => 0xb7fb7fd4ffdb6d6bfdb6dabf000f6db8208484f7def76410421249206c9eb8efe682084248208020924affffffffffdb6d6bffffffffb6dfda4fff7b502492940b6db568fff06dbcb2afafb6def64b6d6740fffffe4b6dfc506dbffdbfd2febffd20900fc050000005280249ffc02490
  | 0, 13 => 0xfc0d80af00249ffc02496fc0fff0d80fc07b002497bc0249ffc0fff0fc091b847b249ffc09244aa8492f8202495050492529bfdbffff2490fffb6dd4d4ffffffffd2febf6d20e38249f8f8fc0f838fc0fc3cfc0cfffb6df4f4ffffffffd2febfed28b6d9248484ebaf7bf4924a974100
  | 0, 14 => 0xe38249f8f8fc0f820fc0fc28fc0ca69a69d4d4eb8f73efd0fe3e6500fffffffffffffffffffffffffffffffda4af84fffffff6db6fd7fff0fc0fc0d400249ffc0249ffc06db0eba6dbfbfbfedf978fedfd7cffffb6dffff6f6e38f7b6f7dfffae79a9361471019596529b5965a9f0005
  | 0, 15 => 0x249e38c4c4e38e736e38e3326180249c30a6a6e38e736e386312e38adb634d50505c758d9fc2fcbd2c20249efbffffe38e736f7df77af7dfe38249f8f8fc0f838fc0fc3cfc0ccb26db7b7bfed7958fedfd7cffff9249240000492529b4924a9700001c7db6070702d07c402d03c003f3
  | 1, 0 => 0x1459240404000068700002830000249e38e6e6cb2843fcb28037820a924fff5050492529bfffffff24906dbeb2efaffffef76fffe752ffffeba6dbfbfbfffa960fffb568ffff9241451010492109b492189f00004924920b0b145084002d01401af7eba6dbfbfbb6da960b6db568ffff
  | 1, 1 => 0xffffffd4d4b6dffe4b6dffe86db0eb86c9fbf8b49f960b49fd68fffcffffffffffb6dffe4b6dffe8ffff924fed5050492529bfdbffff2490fc0b40fc00249ffc0240fe80fd209249242b2b492529b4924a97924fda4da42b006db7bdb6db6fd7fff0249000a6a6a28a5240000000c30a
  | 1, 2 => 0x249cb28787e38e73643d435243d3db6db62b2bb6d7bc0b6d6fc0ffff0000000000492529b4924a9700004924922b2b924529b9244a97924ffedffffff6a69ad64b6db568fffaffffffffffb6dfd64b6dfd68ffffffffffd4d4b6dad64b6db5686db0e3a25bf8fbdb68020db69028900f
  | 1, 3 => 0xf7db6dfcfcffaffbffd2febffd0c249e38e6e6e38e736e38e332e38ab6dffff6f6a28f7a4b6dffe8e79afffdb6afafffffffffff6fd7fffffff9248484b6dffe40004a804920b6db6dd4d4ebaf7bffd2febf6500fc0fc0ff00492841b49290179240
  | 1, 4 => 0xe3f26df8fcff6f83ffd2fc3ffc0c249e20e684e38e736618e312e380e38249f8f8fc9fbf8fc9fffcfdbc00000000002497bc02496fc06db0e38249f8f8f00e030f00f038f00ce38249f8f8fc0f838d80d83cd80cfff92484849248424000000000000000000000492001b49200170000
  | 1, 5 => 0xefb249fffffedfd7cfc0fc3cff6f012012002bdb60000db60000000f249ebae7e7e38e736e3de372e3db0004920303000000002d014002d36dbe38e6e6fffef76ebae332ebaa1c7db60707024040402400000243e806c0fb00249a940249b540fff0fffffffcfcfffffffffffffffdbc
  | 1, 6 => 0xeba249fbfbfedf978fc0fc3cff6f6c9ca0af84e79ef766596752fff0b49ff8f6e6e38f7b6e79fff2e79a249a28c4c4000c636000c2320000e806c0fb00249f940249fd40fff0fd2fd2ff2bfffffc0fffffc0fffffffffffffffffad64fffb568ffff249e38e6e6a28a524a28a120e38a
  | 1, 7 => 0xdb610400001c718c908208850820fedfedffd4249ffff249fffffff0b6db6dd4d4000d6a4000daa80000e38249f8f8fdbfbfbfdbfffffdbc1c7db6040403f07c703f03c301b0249a28e4e4e38e736e10e232e108249e3be6ffe38e736f3ce33ae38fdb6fff50505d75adbfffffff2cb0
  | 1, 8 => 0xffffffffffdb6843fdb6903f924fb6dffff6f6e38e736f3cf33ae38affffffffffffffffffffffffffff0004922222eba2100fff2540e79ae38249f8f8fc0a820fc0b428fc0cfe4fe4ff006dbffdb6dbffd7fff0e38249f8f8fc0f838fc9fd7cfc9ce386dbf8f8fd2f838ffffd7cfc9c
  | 1, 9 => 0xfc5fe4ff04249ffc7249ffc3fff0249a28c4c4e38e736e10e2326100efb249ffff92484249009028924fffffffffffdb6d6bffffffffb6dff3cffff8f8fd2fabbffffffffc9cb6df3ce6e6ebaf7bfebaebb7e38a249c20a684e38e7366186312e380fe4fffff50249ffc0b6dffe8fff0
  | 1, 10 => 0x92414510100001089000188d00006c9eb8efe6e79ef76e79e772fffa6db000afafb6dad640000000db6fffffffffffffffffffffffffffff924fff50500005280b6dffe82490000249787800000009009028900ca28249d0d0000802000090280000ffffffffffb6dffe4b6dffe8ffff
  | 1, 11 => 0xffffe4ff84fffffff6dbffd7fff0fc09008400249ffc00004a804920db614518181c718c91c21c8d1c24fffb6dfcfc92484249009028900cfdbffaffefb6dffe4b6dffe0ffff249ebae6e6ebae736fffe772e79affffffffffffffffffffffffffff6dbe38efeff7def76e38e332fbef
  | 1, 12 => 0xfffdb6afafffffffffff6fd7ffff6c98208484e79ef7641042124920ffffffffffffffd7cffffd7cffffa28249d0d0000d038000d83c0000fedffffff6efbffffffffffffffa249e38e6e6e38e736c30c232c30affffedfffcffffffffdbfffffffceba6dbfbfbdb6d038ffffd7cb6df
  | 1, 13 => 0x249e38e6e6e38a524e38a120e38a249cb28484ebae736fff67526590eba6dbfbfbfe4f838fe4fc3cfe4f924fff5050000000092490280000fbeffffbfbffffbfbfffffffffffdb6db62b2bfff7bdbfff6fd7ffffe38249d0d0fc0f838fc0fc3c6c001479360407036068703602830003
  | 1, 14 => 0xeba249f8f8ffff978fd2fc3cfd2cb6ddb6a6a6ebaf7bffff6fd7e79a1459240404000569f0004a970000fedfedffd4249ffe4249ffe8fff02498208484efbffff4924a974920249e38e6e6efbffffefbeff7efbaffffffffffffffffffffffffffff1c4db6070001b07c303f03c303f0
  | 1, 15 => 0xb6dffff6f682084249249028820a6db492afaffffad64fff2540ffffb49ff8f6e6820d6a4a69ffe0a69afffb6dfcfcfe4fc3cfc0fc3cfc0ce38249f8f8fd2fabbfdbfffffc9c0000000000000529b0004a970000fffffffffffffffffff6febfff6ffffdb6afaffffffffdb64a97db6f
  | 2, 0 => 0x4924922b2bfff2940fff2540ffff4920000000fff294049200004920ffffffd4d4ffffffffffffff6db0db61c719191c708401c714481c75db618609091c718c91c70cc51c75249e38e6e6c30c636e38e332a28afedffffff6efbffffffffffffffab40fc0f600208f780249ffc0e790
  | 2, 1 => 0x1b007b492001bdb6003f000f6dba28ececfffef76fd2e632fd2cb49fe0d484e38f7b6659ffd26590b6db6dd4d4000d6bf000dabf000003f03f00d4db6003fdb6003f0000eba6dbfbfbffff978ffffd7cffffe38249f8f8fc9f978fc0fc3cfd2ce386dbfafaffaf938ffffd7cff9e
  | 2, 2 => 0xefb249fffffe4fc3cfc0fc3cfe4fffffffffffffffffffffffffffff249249d4d4000842400090280000da4fff7b506db7bdbffffffffff0fffffffffffbef7bfffffffff7dfb6db6dd4d4000d6bf000dabf0000249e38e6e6e38f7bfe38ebb7e38a5d7db62f2ffff2d44fff2540ffff
  | 2, 3 => 0xffffe4ff84b6dffe4249ffc0fff06c0c80af00249ef402496740fff0db61c7191910400001041008104501b01b00ff92400249240028000f596db62b2bfff2bc3fff27c3fffffffdb6afaffffad64fff2540ffffdb6145191914518c9000188d1865e38249f8f8d80d038fc0fc3cb40c
  | 2, 4 => 0xfc0fc0ff00000840000090009240000eba40404924212fffe7722490db6fff7b7bdb6529bfffffffb6dfefbefbffff92484249249028924f249e38e6e6ebaf7bfefbeff7e79afffffffcfcfffffffffffffffdbcef8249fff8fc9fd78fc0fc3cff6cfd2fd2ff2bb6dffc0b6dffc0ffff
  | 2, 5 => 0x24925402490fffdb6afafffffffffff6fd7ffffffffffffffdb68424db69028924f01b03a00efdb60036db60032000f6dbebac4c4fffef76fffe7726db003a01b00fbdb60038db6003c000feba249f9f9fc5f878fc0fc3cfc6deba6dbfbfbffff978db6d83cdb6f
  | 2, 6 => 0xfc0fdbff7b249ffc0b6dffe8ffff01b00000af92400240000000000f03603f007bdb6001bdb6003f000f03f03f00ffdb60024db60028000fffffffffffffffd7cffffd7cfffffffdb68787fffffff4b64a974b63e79249fcfcfc0fc3cfc0fc3cfc0cfffb6dd4d4fffffff492dabf4920
  | 2, 7 => 0x249e38e6e6e38e534e38e130e38afffb6dfcfcffffffffd2febffd2cfc0fc9ff50249ffc0249ffe8fff0145db6060603a078703f03c30392249e38e6e6e20e434e20e030e20a1c7db60707036068703f03c302d3fffffffffff7dfff6f7dfffaffffeba249f8f8fffa960d929028d92c
  | 2, 8 => 0xb6df7df6f6e38f7bfe38fbbfe38affffffffffb6dffe4b6dffe8ffff4924922b2bfed2940fed2540ffffffffffd4d4924842492490280000fffffffffffffad64fffb568ffffe38249f8f8b40a820b40b428fc0cffffffffffffffffffffffffffff4920002b2b145084000000009a6f
  | 2, 9 => 0xfedffffff6a69ffe4b6dffe8fffafc9ff8ffe6e79fff6e79fff2fffaffffffffffb6def64b6df768ffff0000000000249294024925406db0ffffbeefefffffffffffeff7ffff0000000000249294024925406db0fc0fc0ff00249ffdb249ffd7fff0924fff5050492529bfffffff2490
  | 2, 10 => 0x2490008484000842400000000000ffffffd4d4db6d6bffffffff2490249efbf6f6e38e736f7df77ae79afffffffffffffad64db69028db6fb6dffff6f6ebaa524fffb568e79afc0fc0ff2b249ffc0249ffc0ffffea06dbfb506dbf958ffffd7cfff0fffffffffffbef7bfffffffff7df
  | 2, 11 => 0x249a28e4e4e38e736c10c232c108249e38efefe38e736e38e332f3cf4924922b2bfff2940fff2540ffffe38249f8f8fd2f83bfd2fc3ffc0cb6dffff6f6ebaf7bfdb6dabfc30a00024950500000000249b56824900004920303000000026d254026d3e38249f8f8fdbf978fdbfd7cfdbc
  | 2, 12 => 0xb6db6dd4d4000842400090280000d80d802b002497bc02496fc0fff01c7db6070703f07c703602830363db6fff7b7bb6d7bc0b6dffe8fffffedfe4ff84249ffff249ffd7fff04924922b2bfff295bfff2557ffff4b600709191c70849186000d1865a286dbf2f2ebaf138ffffd7ce79a
  | 2, 13 => 0x6db0008484b6dad6400000004920e79e79fefeff8ff3eff8ff3eff8effff3ce6e6fffffffebaebb7ebaaefbefbfffffffff7efffff7effff0000002b2b00000000000000924ffffffffffffffffe4fffffe8ffffa69efbf6f6ebaf73efffff7ee79a249e38e6e6e38e736e38e332e38a
  | 2, 14 => 0xfffffffffff3ce736f3cf33af3cf00001b007b00000009240028000ffbeffffbfbffffbfbfffffffffff0000000000249294000000004920ffff7dfefefffffffffaffbfffaefe4fffff506dbffdbffffffffff0fffffff6f6ffffffffffffffefbaffafdbfffbffffff8ffffffcffff
  | 2, 15 => 0xfffff6ffafffffffffffffd7fffffdbffaffefffffff6ffffff2ffffff8fc9fff8fc9fff8fc9fffcfffcffffffd4d4fffffffdb6dabf492000000000006db7bdb4924a974920fffdb68484ffffffffff6fd76db0ffffedfffcffffffffdbfffffffc6dbebaefeff3ce736f3ce332f3cf
  | 3, 0 => 0xb6d9248484000d6bf0004a970000fffffffffffe4fc3cfe4fc3cfe4fffffffffffffffffffffffffffff03600700191860009186000d00056c0000af00249ad400000000db60ff9ff9fffeff9fffeff9fffefffefffffffffffffffffff6febfff6feba0008080ffff97849248144920
  | 3, 1 => 0x2403f0050492001bdb6003f0000ffcffffff8fdbfffbffffffffffc4920002b2bb6d29400000000db6f03f03f00ff92400249240028000f0006db7b7b00000009249028924ffe4fffd4506dbffdbfffffff6db0ff8b49fcf8fc9fff8fc0febcfd2cdb6fff7b7bfff2940fffb568ffff
  | 3, 2 => 0xffffe4ff84fffffff492da97db60ffffffffd4fffffffffffffffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000006db29406db25406db0ffffffffffff6febfffffffffedfffffffffff924d6a4b6dffe8b6dffffffffffffffef76ffff77affff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 408 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 408 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 408 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 408 then wireAt i else 0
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
  | 5 => 11
  | 6 => 144
  | 7 => 895
  | 8 => 480
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xbb4fad91645efeed231f00ba
  | 5, 0 => 0xf8e559fad593d397bf998a117dae44bd7566273c626a53a960352ef038b542c829df89ca168a38b5152d8e32
  | 6, 0 => 0x40191d773dad71da3cb17ee43c5291f23c2bfd573b4c62df3b3eede739f6d89e39cdc03638a15155381906e636039dfc318c0804317aa4282f56e34b2e29a81d2dcd753a2dca688f2d99b7342d385cbc2ae2808726a66c85262b3f3d262acbc323e2d21c234f443322b63222222640b221dee82a21a79864215c9cbe214c86991d6242041cf8a1561b1a371a1ae52fd41a0c038c16bd4c1915b69ed51480d75c14716fd913f508f91338bb241215000411f94d6b11ccf0bc11c7358e11a4c1651103f1250ffbd8340c4252eb0b37d2940881ea6a084cc21507e47590072aa9ee06bf438a0650401106189ec8056fc11305330ef203927a4003380f9501e8dce8
  | 6, 1 => 0xba84daacb9ca7f72b9596cd5b6e7d2a2b4f71c76b21a0813b1de4316aa013f1ea9ca36baa687780aa38526eca1b3fb91a1a25571a061dcaa9de3d38e9abebb4599fb7dda98aaafbf94bf264893fbb3cd93bf9d0a91ffc29991e118ab9044f02a8fd0d8428bc08cd08b6423b2848e3423842d04aa81e74bca7c8ea06a7a473e06711cfa9d706819566f7fe61f6e0285ca6a807d78695d4f6d63ee216f62d3aab36171dc7c5ef6133f5e449bd85a974ec9591c5e2e58dd5ded58cc0e16568ee5b954b4b7a6535595c651fecc164f3abfe34eeaa58a4ec7fe7a4e2c18c3476d901b44d1162d44cfcdfc43ec9e7a43dbff464376279d434bc525410e6ad2402d2efd
  | 6, 2 => 0xfe1bab8ef4ed1f01f04bbfc7ee909c0dd1efdd99cfea997ecd91cf85cb9e026bc25d4539c185fb41c16419f2bfeb6affbf8dbd7cbe3fe1b8bde7add9bd9d034e
  | 7, 0 => 0x8ff05a508d2564308b920dd08b20ca80898c72f0877477e0868d31f085d631f0857419007a8ba9d0797afc7078f1ee8072f7f9a070f91450703f3cf06fa066a06e1b52406da9beb069f90bd06931115064eee3f05f4b6be05e56fe50587632c056a15c80562d82e0551fde50536ccb804c274a204bc783904b784ae04a42a35048b09aa0488472a046c56c704311bd203ccfee403afe778039d8bc8037146330356ee200329e56903133342030285c302f837d302f1115b02d6b59702c36ffb02bd11b10285c8da0264e70101f65bcb01c0a2e70195f83c017a7d8201520e1400e3454100ddacaa00d8554d00bd49f700957acb006816330017399300162e73
  | 7, 1 => 0x12b0971f12a578e81297dbf8129659da124f981e124b489e12373fbc12344f22120d0f3e11a3e92211887d461184775f116c38d11164664f11333a97111cee1b10d0e74110cb24df1092fa651090d49310711859106ecec5105fae6e101631ce101329a20ffd77280fd0eae90fa7f25b0f9d2b490f3ad1d20eb85e880e9bbe830e657e930e56e7f80e3a65150de4d43d0dcbec5d0dc3bf030dac57240da8d0900d8014360d69f8b30cebf57e0cd142340c578abe0c51f0e90c451f2e0c3bfefa0c3670f10b57c2f90b0c56a20aef37990ac65b250a91bd830a8682730a6f5a300a6e173a0a5779500a4627ff0a04f8520975d7d209380fd409339483092260c9
  | 7, 2 => 0x1e7de7211e6a217b1e4bb9171cbc460c1caf01861cadccc41c7804b91c71e4881c5720691c355ec21c2ddfdb1c0f84c21c0d622f1bcad3701b5a390f1b10e6f41afe09451abab8251a897fbd1a7d1fc819f6988819dac72519832d151965e2e019574436195324bb193520121931313f1928436d191619d019011df918fa93691890c27b1874ded017d0b1b8179f56e0177f261c175808f0175132011749637516fee69616db87d516d9da4616c0768316658c1a1650fd7816311527157da31b1557faf4152e33751513d52b150e0c8d14c20e4a149189b6146759381447746a13c0d07813a74aa01399e5af137d159a13525e14132f3bae12e3be4f12dfbd1b
  | 7, 3 => 0x2a79db8b2a666e832a5677f529d8b8d129b9032429b0d3f0294f80612931c0292912a4eb28f77bf628cc5aa928ab0abf28a985ec2899f5ac2889a828283e128926bde4b62690bff9267858ab266ac8c3265d7657261946f325fe02b425fa097c25c1039625b09a14259806bc254d36b024fefc2624d1ae5b24afbffa24a9506023f4142323d66c0123aa1506238c1e28233bb589231151c222cbbd5722776461226f8be6222cbc99220049b521f21be521aef5ac219409bf2116864820e55250209cf25e2057ef31203fc949203dc7d2201c7a39200418631ff036351fdc4e6f1fc6d4f51f4709081f3737081f0ebbb21ef4430f1ec5cdd51ea2922f1e9177aa
  | 7, 4 => 0x3734ec3336b3e981369c324d366830343660c11a3652973f3621359035bd0c753548f0c93539ee0d34fd8f9434f5a8ff34ee810e347febe2343e2e1c343c79b93407e6ab33d4889233a1d4ea338213c5335a973e33444f0032de07dc3293c93d327d376f32607e9c325fc724325712c73254bfcc3245056c320ff4b63171837530f8a76830ea050630e893b330cdbf4d30cc821c3090a26530508f6730166e862f2ce4cc2f01caf22e8bd2fe2e7661542e51cea52e36586b2e17c79a2d964cd22d7556fd2d5eedfb2d4018832d3c4e342cbc7aba2cb0f75e2c8ec7e42c89e7172c70379f2c2916912b71bea22b32fe982b03cfe62aff62512ad0f0352a9d1417
  | 7, 5 => 0x451c67f344b67073449f38c64482dbe744557dd6445389724434ab20443311184405252043c3903843c02be143be2fc14345d1d14345535f42eea78f42d1484941d9e34141d1236f41795f664173eeaf413e9ec74128b85840b38b234062af314019330d3fec9e6d3f9cedd33f61959f3ee4b02f3e7ea2cb3e0c274e3e06d4c33e02b9c43dafcb1d3d79f0be3d6696e63d5acb853d27aa493d1ed8c33d0073ef3c766e513c01a6cb3b3622693ad32c653ac8ab9f3a732c1d3a6cd1d93a67699539fd135939b5888339a231d3399a680e398eef70398ac868397755e63945fdac393e29753918c5e238b7bced38b4604b3846089137ffac0337e4618837dc4387
  | 7, 6 => 0x517586c751664bac515f6346512b010a510967b850f65963504068654fe2b4ad4fbbe0534f85a9594f794c924f3dc68f4f3155844f29e0d14f27baa24f24f7484ee0995c4ed921a54e91e46c4e04f6154d9065bf4d3e1ed84d3882744d21f0954cdeec904cc975b84cc746d64c87408b4c7b23be4bc22b444bb054c54b49022a4b1ddb444add0e754ad8304c4a77870c49ba94ef498803884982a83a495f0b0c493db0844935f30748fb6fdc48e36a4a48d1af4748c6cb284891a86948532fe648279eae4819e61147896f15477d641f4763d51247555d4e471f10cd46b3dec646aed44446a19c1e465aa1c14637ed5d45c7f056459003fa45553f88453b51c8
  | 7, 7 => 0x612176f46105ed1760d4b518608021b66073562c5fe8db155fd8f5d75fd6aac35fbe7b1f5f8d5de55f543a115f4ccf1d5f4875a95ef28c9d5ed797795ec9502f5e21f32a5dbf7c615d9fa41b5d85382e5d81b6995d378f395d1647795d158cab5cb2fe005c8581a55c4423e25bf685265bbbe13e5b5bdba75a659f515a5d21cb5a5319465a3f1ea55a25d2055a25c2f45991bd9f5991b0c8595d752759370c98585f81d5581f726857b36da4579c7c56567f2d7855cf124055c2cce955a56d075584b287555b6abc5540c7ae5504e7825448d1755432c2115427f8db54101a5e53f4d42853d69f4a53c3432c536a91e25357a39c52bede43525c07005258715f
  | 7, 8 => 0x70607915702f31106f61bd9c6f4ed3d16e94f3716e80cff66e3e16d36e3170506e295eb96e2069e96df680d76dc9ac696d8146b86d3548756d0f56f16c8eccdd6c8448876c1996f76bfb4b7e6bec7d266bdbbe3f6bc16c476b9d1d1b6b828e3b6b35032c6afe209f6a8fa54c6a7398016a5d6d8d6a40c5b769f3701269a0eef0699281f0688663cd6810f87c680d4dc5679e9220679d2e7c67690736675ce0b866ea559366cbbb60667c5d7c666906cc65b6965d655ad6176525cd60650594a4647e4f7464320024641f140363e0daa3632f3cb56322d02c631d7978630f399962f4f7ad62a8eff0629bae856220231a6201cc4d61c4ca0961b3cde661434150
  | 7, 9 => 0x7fefb15a7f7740317f1ebabe7f16c98d7eeb25197e8f65687e8830077e77af467e1f40d17dfe23147d595e407d2cd0197d0c44407cf210eb7c51e9927bf5e21c7bda27f47b67c22f7b63ff1f7b2d98fc7af6e92c7ae76db07a6f46367a4dbe1a7a33cbf279a807f8796f7775794784407922f37979166a9a790c87ae78dc266778d5104f7897571878804a33784311967814fb1477f5cd547752afe977210dc97708dc6a768628ac7664c19b764ed88176402316757cb12d746f14e674379a2073fad5ba73f21ba5731dec5972fb49e772f059f3728ec54f725cb801725a3bca72562a0c72378e61721be5d971bb686171153f2870e818fb70b89b57709007b3
  | 7, 10 => 0x9085ce4d8ff1716e8f9cdb348f5a87fa8eb8c6248e7a11f48e70a8f48de5b3888d6196138d391bff8d31ab898d2b7cd68d0962348bef25948b41cc588aa159518a6c67b38a11f00d896d434e894b280288d0d839883f3445880948ff87a8c8a6875e0a188746381b872c744a86a6bff68698f62586974204868e90528596de7f8564670d8550838c85325e86852758b684f56da284a3de6284948c6384677fe9842f58ea8418d0d183b5fb2483ae5f9e83374c6b830c63348303c5de82f8a7a782f8317e82c7909582c4879382af60f182a38e5982a2963682a18ab2828bbd5d82649a2082483f6781b2184081a4018580c77c6a800a23d0800721cb800163fe
  | 7, 11 => 0xa9430d46a7d3d57ba7beda6da7bcc1fba76b286fa75a26aba6d67604a6b6a45ca5d2feb3a59c86faa54d5282a544fc09a5131d6fa454e127a437b696a3b2c1caa3120dc9a20951b7a1e27e3aa14e09a6a11191f49fa729839f0c4dd99e522e459dede79d9d8adec59d56dcac9d3b690a9d1eedb49c8b4a339c6c5b109c542b6c9befbcf09bdba5659b53d81d9b47a4ef9b46677b9b25c3a09b1fd6049a71029c9a5a1d3399d39a8b99ad14ad994f0535993fbe5399238895985fd898981c1dba9805368398018b6697ec0a0897e462b797a95787979656a297457b0a971b8fdd96657f0995ccbce5953cfee2929de29c91a1805b919a97cf90a97c5090a7af9c
  | 7, 12 => 0xc7aebc05c799ca83c601c030c5915941c5001c98c47709d4c45d49c2c45af3f8c4497720c3e25d53c31e5a8dc29391dec2931cfdc1ef4465c1a029c6c1609695c122cd62c0e62d03c047c27ec03691f8c029304abe3c2c7cbe1065d6bd3adb21bbc08fd5bb377dedbb3418a8bace1b3bba28122bb9b84eddb9094b65b89c9b0fb7ae08a2b78e6097b777c4cfb68be1d9b6057e57b5f12616b5cf45d4b5a4d64fb4272e5cb3a760c3b374fb76b2e488ceb2df5fd5b2ab3aa7b26e81a5b24a9abfb15699afb12b8a76b03607c1afbc9eafaf18598aaea89f22ae532b4aacd0f8c9ac735d9aac65e7a8abb18747aafa63baa9d0e423a9ac432ca9873909a975b853
  | 7, 13 => 0xfd3b8b21fcead502fba091d8fb694212fa76bac0fa6c3552f9b23920f905cab7f6b2e08bf6a6a6fdf6819ca5ef728f91ef660c43eef1c7d6ede14a1aed22a832ecfba301eb9028f0e7ff7344e6d02b6de668c321e618b202e5665bbee4cb9d88e49df656e471bdbae3e75bade3d1639fe2134819e2079320e164da7ce0ec539cdec90c15dd6ea5dadd1950dedb8b2296db80ec10db57c61ada208f12d9351350d7dd553cd7244ef1d6901927d670a0d3d64c5e49d5221d85d4a27a0dd43ee6d4d3e96be5d3e17c61d2fd7436d14672add0aad1dccfa4cb5dcd3d5fe9cd0c03edccb9dda5cca371dacba16045cad6874bc99c1c2ac96865f5c8b0bf57
  | 8, 0 => 0x10fb98ac0fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0e0815b50dcb36fc0d82bce40d35e4690c773f860c0d30c80bfe0a830b907baf0b15f2c70ab35a530a944c7d0a7c280e0a7084620a39349c09d68ccf09b19a3509362f25090539cd08f35af2089092cb084ce4640833f081082f42f207db97c807d6e69c07c4f17b069910f8068a0226065071920611f02b060e483705dedabf0542e9eb053879fc04f8aa7204d926380455b2390449746d0428183103b7b6530335e21d033360f9031a46c502c61e3b025d084f02364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a30028e6e600274461000825aa
  | 8, 1 => 0x27b71d742770017727335ae826404a9025b09a14254a64ef24ebbc02247c3e7f24792cd8242898c82417f12f2406283b23d66c0123c8f7f123ba19b023511c7e2337f35b22e94729227957f7224ab55921b1134020d53b2f209f6777207588742073dbac1f6c42e51f233dd11f1de2f31e6c691a1e1533201dedaf2f1d6cc1251d29cf891cca14431c726da01c4f9d401bfa5e071b5837d81b5611741b23c1681aea0a4d1a3c9bce19d9378519cec221194af0fa18f69717185592fa179e92531795e897165c071915d5932115c9f8f4143b447a13d5d67113b9b29913753dcd13741cbf12dcf802121250461203cd3d11f56dd811f2fca41134d98b11337061
  | 8, 2 => 0x3d421e443c82caf53c6a999e3c5a87423c1a0eb13bef7fd43b833cf43b7a38d33a93fdb63a909cad3a5d6d8d39b58883399a377a3958a0f3392c4c5d38e13390375cae6737599ab236b8da2f3674907336650291360eea82353ad8eb3517af4534f24128340a2dc3330fd5ca32f7a62632ebe77731e4c1ee31cd2cc231caa44b3157935130290db42fd2b83c2f6adf782efa42272eaf12402eada9342e8161812e4d59812de250752dbc729b2d85324f2d616a342c76797b2c1b908a2c15bd4a2c07c3d52b745f432b6edaf12b6276682b61d0852a709c152a4383fa2a03bd0c29cf964b29c14690299e18fb298a64c9294fefd228d33cda28c93b4a281f5435
  | 8, 3 => 0x5628883b55ca6f1f54acda40547a381d53f2a6e152d9dbb3526dcb4f5259d3f65214412e51e8ca485169f3c25146eedb4f47666b4f402cf04ddd2f934d654bd94d60ad1d4d1f0d0a4d0926484b8bd0864b1a6c944a558d764988038848f2133348729a87485d335648262bfc47e83f4847b97a1f4732c7a14719203d4674aa7a46710d20455186bb44bce07c4464ac9d4328eb0143007ac442a96605429c681a4273a13c41bedf3841a5e610416d3a764127055140fbaa5140656172404f1c0b404bf199403c12c64004bb263ff68f7c3f96d4a93f6bf1183f4c73e93f3c68383f22939f3e8e344a3e050c1e3dd5d1c13d79f0be3d64d1663d5b38783d4653de
  | 8, 4 => 0x709f29e06ffb47d66ff842d26fefbffa6fe334a96fdeeb236efb5b9c6dbc6b376db13d6a6d9049156ce1db266ba28d866a865dcd6992b6f7696c7d4d687be4eb67d1ec9567226952670c27f965b7cff0658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced64ea79b164551b2863e0daa36379968f632cf898630cd1b0629d57ab61f6fab761ef8f45615fcb71615cecf9611f4c9560c7cc8760b4fdac5ffebdc45f0070025e9179445dfdfb1f5df356535d9313835cd9d4965c5a729c5c4f4d0e5c0969285b9300ff5b642e405ad63cb15ab1743c5a9e160e5a85d80d59e10fc758d9d41758d3deb9586cdc5d57071c3856f6dacc56cab36256bc14ea
  | 8, 5 => 0x96598bf095a5e4029575775e9501a08594228548936e5d7d92e0a5cc92271bc39222e77090a7af9c904481bd8f7b7f1a8f532f108e8a72468dbb17a38d6196138cf5db518ca08ee28c7642ed8c564a1f8a31c075873e45238635074885f394f385618e7785096e7584c7ef068418d0d183a7510f82fcaaae8245fc6c81a96b4a813494a0805cdfa1800163fe7fe33ba27f3218677e1902957d8efbe07d7af2fe7cd1c3137c5b23ec7ba151157b9511f57b71e46078bbf1df789c2ad678684b4e775fe21d76ce8273769239d87610422375835276757c98e97506df3b74a06e04744b2fc67432ac4a726882b6723112c271df6540712eded37124643070c409cc
  | 8, 6 => 0xc749d4ecc5d12534c56e85b2c3c94e1ec2f82f95c188a4c0c1162fb5c0b1d38bbf604b5fbe46a967be137c31bd930d4dbd29a123bd0b56b6bcfc50b1bca76cc7bc493651bbec2fc5bbe65413bb73ec4ebac7e909ba6412eab91526ddb893fc46b6b9fdb8b6ad522db2f317fab2b08fa7b1c03c6db1b9b89cb1209a82afb0ccd5af18598aadeac070adb40031ac905a35ac36fad4ab658904aa8f5ebaaa0ea173a9873909a9167427a787170ba7149313a6cdad9ba6c36e48a624e046a4df4548a31aba40a11191f4a02f27be9f1e214a9f0c4dd99e7fde839e6b37349ddc40279d74f3089c2db8489b2729919ae477109980045f99563c299953801d96c7ac3d
  | 8, 7 => 0xff1600c5f4ea3e47e9b0e5b2e6c9add1e5b3348ae48b24f7e2699555e1b418c1e052c65fe02ff8c6df2178c2dd82e64bdb9620ccda3bba91d9ce1a0cd8a058a1d7202886d702bf77d6d9413cd5785759d4555e61d2ef6187d2ef3c3dd037d80ccf2bfc21cd75390eccaea0ebcb4cccc0caea6e3dcacc134fc93813c2c8b37184
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c2040021040800608810001610400024208000584080005081000141040001c2080000001c0005082000061040010220400210410000000200002104000aa2080040441000090813641420200000004003004132840901000000030000000b94204811302a902260552020000000c00000004000000000040100
  | 1 => 0x8008100002102000aa20400204410000a08100006102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1001001000000040
  | 6, 0 => 0x40048044041040040002087041007181140040103081080
  | 6, 1 => 0x14b00704004104114b042287001200005204101009000102
  | 6, 2 => 0x41247082141040042001040007043080041040082087041
  | 6, 3 => 0x410c010208224108714004304108c00000200100c003082
  | 6, 4 => 0x2142004003080140080008
  | 7, 0 => 0x50b0422872c001405308708204b0420922c305140e08f38d
  | 7, 1 => 0x560431c36824010c16411c1087607057041596387091541
  | 7, 2 => 0x1cd0515830830d64163960ca5487472c70427075d259b0c3
  | 7, 3 => 0x1c70830837d10c10811c204205504369e0c805a440751048
  | 7, 4 => 0x1015412c80874962c71c30c13411c171d456001587041043
  | 7, 5 => 0x2c72200485871c10480820c158709c08f0c2081516083096
  | 7, 6 => 0x58b0870831df0994621c20d159258244785e0c25420520c1
  | 7, 7 => 0x4408b2c108705b0567c805141c08104704208b1d405d081
  | 7, 8 => 0xc33432c38cb40144144321c08304b0c1120582842748055
  | 7, 9 => 0x568820c10814d60811d744308109e58305890b0e349f082
  | 7, 10 => 0x1cf4430c25810480432c10c11d15910c11c20a00410c3081
  | 7, 11 => 0x2932c10451c30822c25821c20c82c858d85c0400470811cb
  | 7, 12 => 0x810c10d15157411d970c04a0811e00c72c55810a50c21cb
  | 7, 13 => 0x54a0cf08d78e5a02d720b0960810831c77c31c78930c8082
  | 7, 14 => 0x870435d45810825c10080a50487c10960414540830821c2
  | 7, 15 => 0x4704738258a28205708858308348d58208b041852095081
  | 7, 16 => 0x411d059628749720305604159675104208308209209f082
  | 7, 17 => 0x410870810c21c21d60584428412d55813c12c21cb0c8081
  | 7, 18 => 0xc10db0814530411c808720258d58160309e0c11c71c81c2
  | 7, 19 => 0x59448b8c11e20db0931c38470893ce20360b1c21d9087087
  | 7, 20 => 0x35c108204220b2c10621c70d00901d30c70427070c3091
  | 7, 21 => 0x4552c18c25874422020654414622050811d62c1055097541
  | 7, 22 => 0xc24a30cf0824870412160010410530415837410870c104b
  | 7, 23 => 0x2cb0410c20427428875963820564834432c164a0c254171c
  | 7, 24 => 0x9020823d70c20514c108b08205650245e4431473c70a3441
  | 7, 25 => 0x8b5820870d51c10c11c22c20030d11cb0873de08144189b
  | 7, 26 => 0x420880d409c1c12c21c705b04b1c108758110209205e081
  | 7, 27 => 0x81c10430965967d608100300705e44308a50294115609f
  | 8, 0 => 0x45756345158244b2c32e35870820d12c70c71cd451507096
  | 8, 1 => 0x912d14515d62d609c2cd0c71cb0e59162071d12cb2cb58b
  | 8, 2 => 0x914dc0560d64581c30814412d64411c30516911d62c204b
  | 8, 3 => 0x2c105e2db45d0417942c22c72c25810c164f04708744f581
  | 8, 4 => 0x960822d644344144b96144b0d208105b0410d70d15830d1
  | 8, 5 => 0x820510812d65035910420a44619116914471c1451443442
  | 8, 6 => 0x2d64412d644a1c32e22d64972ca1d61c20c304149145858b
  | 8, 7 => 0x910956020870435976434421d95944e24536c10422cb80b
  | 8, 8 => 0x2c70880970d11db0423911c24653941c274b9420512d60c1
  | 8, 9 => 0x2c26cb59105121608359655108255640209169160b45140f
  | 8, 10 => 0x8344b70274b70b0d10c76830822c24560822c10832830d1
  | 8, 11 => 0x4b0915812c144b0470532d10c70d104b3c70960cb4d2082
  | 8, 12 => 0x4420967510dd44358b8c148345108b2c25811cb041441042
  | 8, 13 => 0xd62d60cb0432d444f0811c75825020820910c244b441448
  | 8, 14 => 0x5830c70827c26c20d20824425814560d1051541590591041
  | 9, 0 => 0x11451451451
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 5 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 6 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 237 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 237 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 956 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 956 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 466 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 466 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282360186482989830185809508527243264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99383__k11_aux

theorem PEqualNP.Outside.V_meta_99383__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186482989830185809508527243264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360186482989830185809508527243264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99383__k11_aux.upper, PEqualNP.Outside.V_meta_99383__k11_aux.lower⟩
