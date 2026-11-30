import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111102__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffff0f0ffff0000ffff000000000000fffff0f0ffff0000ffff000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xecc0ecc000000000ecc0ecc000000000ecc0ecc000000000ecc0ecc000000000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfff0fff0ffa0ffa0a000a00000000000fff0fff0ffa0ffa0a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffff0f0ffffa0a0ffff000000000000fffff0f0ffffa0a0ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ffffff00ffff000000000000fffffff0ffffff00ffff000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0ffff0000ffffc0c000000000fffff0f0ffff0000ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffecc000000000ffffecc000000000ffffecc000000000ffffecc000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff0fff0ffa0ffa0ecc0ecc000000000fff0fff0ffa0ffa0ecc0ecc000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f0ffffa0a0ffffc0c000000000fffff0f0ffffa0a0ffffc0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffffffa0ffffa00000000000fffffff0ffffffa0ffffa00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffffff00ffffccc000000000fffffff0ffffff00ffffccc000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0ffffffa0ffffecc000000000fffffff0ffffffa0ffffecc000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (20, 52), (20, 84), (32, 48), (36, 52), (36, 100), (64, 80), (68, 84), (68, 100), (96, 100), (96, 112)]
def r1sG : List Nat := [16, 16, 20, 20, 32, 36, 36, 64, 68, 68, 96, 96]
def r2sG : List Nat := [48, 80, 52, 84, 48, 52, 100, 80, 84, 100, 100, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [39669465370672, 74853300580432]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x880088000000000088008800000004400000044000000440000004400020002000200020002000200020002110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7000f36cf80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe759bf76cfca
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (10, 42), (11, 43), (13, 45), (14, 46), (15, 47), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (37, 39), (37, 45), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [6, 7, 10, 11, 13, 14, 15, 34, 34, 35, 35, 36, 37, 37, 40, 41, 41, 44, 44]
def r2sG : List Nat := [38, 39, 42, 43, 45, 46, 47, 38, 42, 39, 43, 38, 39, 45, 42, 43, 45, 45, 46]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [40832944908838, 45230924310058]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ff000000ff00f0f00000f0f0cccc0000ccccaaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f80f98e1cc03f79b65a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffcaf9cebce6ff7bb65a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (36, 100), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (68, 100), (96, 100), (96, 104), (97, 101), (97, 105)]
def r1sG : List Nat := [5, 8, 9, 12, 13, 13, 36, 37, 37, 40, 41, 41, 44, 44, 64, 65, 65, 68, 68, 68, 96, 96, 97, 97]
def r2sG : List Nat := [69, 72, 73, 76, 45, 77, 100, 45, 101, 104, 45, 105, 45, 108, 72, 69, 73, 69, 76, 100, 100, 104, 101, 105]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [106709086192968]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3333000000000000333300000000cc000000cc000000cc000000cc03030000030300000303000003030888800008888000088880000888b333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003e3e0e31f9c18db5ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fd0a57ebe5eb5f9c39db5ffeb6f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 68, 69)] (by decide +kernel) (by decide +kernel) low_116

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11001100110011001100110011001100, 64, 72)] (by decide +kernel) (by decide +kernel) low_116

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_47

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (34, 38), (34, 42), (35, 39), (35, 43), (36, 38), (36, 100), (37, 39), (37, 45), (37, 101), (40, 42), (40, 104), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (44, 108), (64, 72), (65, 69), (65, 73), (66, 74), (67, 71), (67, 75), (68, 69), (68, 76), (68, 100), (70, 71), (70, 78), (70, 102), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 34, 34, 35, 35, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 64, 65, 65, 66, 67, 67, 68, 68, 68, 70, 70, 70, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [69, 38, 39, 71, 72, 73, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 38, 42, 39, 43, 38, 100, 39, 45, 101, 42, 104, 43, 45, 105, 45, 46, 108, 72, 69, 73, 74, 71, 75, 69, 76, 100, 71, 78, 102, 100, 104, 101, 105, 102, 106, 103, 107]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [45505802217002, 77030979618885, 48444115068461, 77124981901412, 40832944908838, 45240553981997]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 1
  | 5 => 10
  | 6 => 68
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x671014c2
  | 5, 0 => 0xf0e79d5fe4515379d8d1556acea3d99cb98393647555a4315dde28d63613b4802418283c03a65836
  | 6, 0 => 0xf0db5112e7ae1ed4e6bb5d6cdffc7207dea63e87d4bb51d0d3ebc1ead2a9f7f4d28dd89ccf9f697ec5c33eadc522ccacc2e8c8d3c0ae6bb0b187ec04b0028674af90dfbeadc8829bad1638eda7de80e09d880c339cc53eab9bce82d49a9053da9a7099868e5fe9698ae7911f887b281587f61f4582a6b87178edba6975e6d6c4716b2c8a704ef00d6bd497416b3a1d10699a93685f0d36725e5363c95c8c93235b2ea9d557fb54d9568801c55619d6d84f1df9b84a9106df4a0926bb49331d9141f785613de918e43d226d7435f5d5c82c92a7902a58a3b71a971b4c185d17731700baa216666a3d154aac4b11ebe7a511d6fcd10f75349508037a6b05052e5e
  | 6, 1 => 0xfd699750fa746c4af64668b1f51cb83f
  | 7, 0 => 0xee17d85bebaa5577c63cd4e3c522ccacc224757bb1606fc2b0028674ad042f43acb924e5a54a46d9a3f1d6579ce335268425b93b825c72ab8166842f7f2c80567ef30aa07974cc85796ac1ab6f7009996bd4974164cd913457a7aa6b552177dd4ec968ed4d5615d9459ad36639b575da36d61ca92c92a79027bad6fd277dd4931a971b4c0ff5fcaa0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fcccc000000000000cccc00000000ffff0000ffff0000000000000000ff000000ff000000ff000000ff00f0f0000000000000f0f000000000ffff0000ffff0000cccc00000000a0a00000a0a00000a0a00000a0a0
  | 0, 1 => 0xffff000000000000cccc00000000fff0000000000000fff000000000cccc0000cccc0000cccc0000cccc555500005555000055550000555500000000ffff000000000000fffff0f00000f0f00000f0f00000f0f000ff000000ff000000ff000000ffffff000000000000ffff00000000
  | 0, 2 => 0xafaf0000afaf0000afaf0000afafffff0000ffff0000cccc0000cccc0000000000000000333300003333ffff0000f0f00000ffff0000f0f0a8a80000a8a80000a8a80000a8a8fcfc000000000000fcfc00000000000000000000000033330000ffffffff0000ffff0000ffff00000000
  | 0, 3 => 0xfff00000fff00000fff00000fff0f0000000f0000000f0000000f0005050000050500000505000005050fafa0000fafa0000fafa0000fafa3333000033330000333300003333aaaa0000aaaa0000a0a00000a0a05f5f00005f5f00005f5f00005f5f0000000000000000ffff0000ffff
  | 0, 4 => 0xff000000ff000000ff0000000000ffff0000aaaa0000ffff0000aaaaaaaa000000000000aaaa00000000ffaa0000ffaa0000ffaa0000ffaaaa000000aa000000aa000000aa00f0f00000f0f00000f0f000000000cccc0000ffff0000cccc0000ffffaaa00000aaa00000aaa00000aaa0
  | 0, 5 => 0xffff0000cccc0000ffff0000ccccaaaa0000aaaa0000aaaa00000000aaaa0000a0a00000aaaa0000a0a0aaaa0000aaaa0000aa000000aa00f0f00000a0a00000f0f00000a0a0ffff0000ff000000ffff0000ff00ff00000000000000ff00000000003333000000000000333300000000
  | 0, 6 => 0xffcc0000ffcc0000ffcc0000ffccffff0000ffff0000f0f00000f0f0eeee0000eeee0000eeee0000eeeeffff0000ffff0000ff000000ff00ffff0000ffff0000aaaa0000aaaafcfc0000fcfc0000fcfc0000fcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x20328745500ca3c7538334011480ca040520328131432811cb50ca0811d482811c9520304719430850045
  | 6, 0, 0 => 0x20328d684620328d64466080cd1c66203357184620a347244620a58724462033471846203587184628d1c92c4620328754462032811c460ca1472c4650308d1c4620328d4c460d228d1c460cd1c62c46
  | 6, 0, 1 => 0x20328d744620a34024460ca3472c4620328500460ca5872c464080ca5876203340184620a1db244620a34c244620370d004620308d0046203285304660828d1c962031db18466080ca147620334c1846
  | 6, 0, 2 => 0xca3402c46203296304622728d1c4698328d94462032a11c4620328d5c460ca1db2c4622428d8c460ca34c2c4660328d1cb60080ca047520388d1c460ca8472c4621f0cd004620328d804621f78d1c46
  | 6, 0, 3 => 0x20328db4466080ca340620328db04620328c6c46203acd1c46aa928d1c466080ca1db620a14724466080ca34c638328d1c4620d1c6244620328d004620329600462031471846203287a04620328d3046
  | 6, 0, 4 => 0x20328f1c460ca0851c4620328db8462032806c46
  | 7, 0, 0 => 0x2320ca34711c00ca3472c4620328d1cb11c80ca3711c4720328d1c611c80dc28d1c4720328234711c80f028d1c472240ca34711c80ca3478c4700828d1c911aa20328d1c470080ca1471180203347184620329e34711ef20328d1c47
  | 7, 0, 1 => 0x80ca34011880ca34700470080ca1db118020328d304620328d1cc11c80f428d1c472032b334711c06080ca347620328d1e511c80ca34724479880ca34711c020328d1c460080ca58711880e928d1c4721f0ca34711d420328d1c47
  | 7, 0, 2 => 0x80ca58d1c474080ca34711c8d4328d1c47
  | 8, 0, 0 => 0x20328d1c46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc0361ce666cb7fc0fc7c1e03f0f0000000780003ffffc0000000000000ff007ffc00000383e00000fffff000780000000000381980d
  | 0, 1 => 0xff00000078000000003ffe00000f0e380007f8f38cff278c6664d200fff00007fffc03f0383e1fc0ffffff00ff8003ffc003fffe0000
  | 0, 2 => 0xff03f1fe7e6ff7ffffc001fe3ce00000fff8070c7fff03fffffc0fc003000e666c37c000383fe000000000fff87ffffffffffffe0000
  | 0, 3 => 0xfc0fff87fffc000038001fc0000fc0e0181900b33fdbf3f9ff2f0f1c7fff8070c7300d80381980dfffffff1f99fc800003ffffffff
  | 0, 4 => 0xff0000003fc0dbffff9b2dcc0001ce600003300dbff99fffd000001c0066c8003f0383e00000f0fff0007ffffc0000073819b2d
  | 0, 5 => 0xffe38fffff8f3b300d873980000cc0001ce666037300d870019b2000000e0f866037fc003fffffff000000ff00000003c003ffe00000
  | 0, 6 => 0xf0e38ff07ffffbfffff83e1fc0ffce3e1ce7fefbfffffffc01fff0fffff1ce666cb7c3fe383ffffcf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc2763ce666cb6a80b45c1403f0f0800452fa851bffffe4a4156b9aa4adff457ffc156403a3eaa806fffffd7bffdffd10948a389980d
  | 0, 1 => 0xff900d7bfa851bfe403fffea946f0e38452ff8f38cf6270c6664d2006ff000055ae557f4ba3ebfc0f55b5200ba8003ffe403fffea946
  | 0, 2 => 0xee27f3fe766ff7fffff5efff7ff00000284002003fff4bfffffd4fc42722ce666c37d6403b7fea94600000284002003fffffffffffff
  | 0, 3 => 0xfffffffffffffc01203a101fc0011d80c0189900b77fdbf3fbff2f0f1c7bad0070c7309d8e3899a2dbbdadd71d99fc800001b5bea946
  | 0, 4 => 0xaa4adff457ffc3feddbffffbb6fcc0003ce622413b9bffff9dfffd880243c4466c8157f4ba3ebfc0ff0eff452ffdfff309d8f3999b2d
  | 0, 5 => 0xfff38fffffaf3b309d8f3999b2dcc2523ce666437309d8f3119b2955b52e8faee03fff6b7fffffff6aa000ff452a5003c402eb400800
  | 0, 6 => 0xfaebdff6fffffbfffffebebfebffce7e7deffefbffffffff55fff9fffffbef677ef7d7febb7ffffcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
  | 5 => 1
  | 6 => 26
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8ae7911f
  | 6, 0 => 0xf86a8d2ce7b38d80e5f9c30fb8d61784b1606fc2a5a6347da3f1d657a1b7d27e9fea3988995f5a8e8166842f7f2c805671347ed76c4e00b04f1066ed4b6feba8468b0630459a9f6644fa0ee93bb6c6f534254caa277dd493180cbea81762f54803679b1702e5249b
  | 7, 0 => 0xfca45aa7e50ac2afd9e66a7cc853e5fac742b86298d72b3f96692c988d034d132e54f183204bc7c71c7fdeee
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x38c5402
  | 7, 0 => 0x325
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 9 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 9 := S_111.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 68, 69)] (by decide +kernel) (by decide +kernel) low_118

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (33, 49), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (68, 69), (68, 76), (68, 84), (68, 100), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [5, 8, 9, 12, 13, 13, 16, 16, 17, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 64, 64, 65, 65, 65, 68, 68, 68, 68, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [69, 72, 73, 76, 45, 77, 48, 80, 49, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 49, 52, 100, 45, 53, 101, 56, 104, 45, 57, 105, 45, 60, 108, 72, 80, 69, 73, 81, 69, 76, 84, 100, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [106829345277256, 74892085912645, 48538570803245, 106777874542672, 74891968472140, 106777872779333, 106778329370672, 106777807237200]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 58
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfae4f6469e1f9d659e02f9de3d620276
  | 6, 0 => 0xfd5160f5fb14f6b9fa09d4bdf56a379cf0dbaac3eca01d7ce27cb78ce269e89ce04a872ddd22299ed7daa985ce189fc0c80ab0f5c57e3c9cbdc46414bcc574f4b5cae217b4cbf2f7ae2f43c7ab927ca7a0e1cb02a0b46b469d952cbd96a2cbdb959baac09245cfde85f13fbb7df7bdbe7d9a8d127d33b5df78a78b3978556012741ca8c273bf584e731db9a2731587a7639886176248cd755b719aa55a72ab85458b199e44bcb20b411262fe401373de3cc3300e3c4984693beb15943b42634e37f8dfdc3661b1592c386e7f2c07dfb32516073020e32ba71fd7840e1a3d0cf509dd871f04958a0f
  | 7, 0 => 0xf36265a2f2c48082f0619e8fd61221bdce189fc0cdd223a0c3e03a50bdf27411bcf88b7eab927ca7aa938d87a916c3b2a3933c6a9b78a8688c6a666b8b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c5d899d49596020a75588ceb150560ced328aca9e1a9e14f3159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc8080cccc8080cccc8080cccc80830303030303030303030303030303030888880808888808088888080888880833333030000000003333303000000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300808080808080808080808080808080833333333333333330000000000000000
  | 0, 1 => 0x444444444444444444444444444444470303030202020203030303020202020ccccccccc0c0c0c0ccccccccc0c0c0c303030300000000030303030000000008888888888888888888888888888888b0303030202020202020202020202020cccccccc00000000cccccccc000000033333300333333003333330033333300
  | 0, 2 => 0xcccccccc0000000000000000000000033333333333333333030303030303030c0c0c0c0c0c0c0c00000000000000003333303033333030333330303333303000cc00cc00cc00cc00cc00cc00cc00cf333222233332222333322223333222200000000cccccccc00000000cccccccc0000000000000003333333333333333
  | 0, 3 => 0x444400004444000044440000444733303033333030333330303333303038c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0003333000033330000333300003333cccccccc8888888888888888888888883030303030303030303030303030303cccccccccccccccccccc0000cccc00033333333333333333333333300000000
  | 0, 4 => 0xcccccccccc00cc00cccccccccc00cc000000033000000330000003300000033c0c0c0c0c0c0c0c080808080808080800000303000003030000030300000303c0c08080c0c08080c0c08080c0c080810101010101010101010101010101010c0c0c0c0c0c0c0c0c0c0c0c0000000030303030303030303000300030003000
  | 0, 5 => 0xcccccccccccccccccc00cc00cc00cc033333333333300003333333333330000cccccccccccccccc888888888888888b3303330333033303330333033303330cccccccc88888888cccccccc8888888b2323232323232323232323232323232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x24308a0149207180510308501440c20405
  | 6, 0, 0 => 0x40950308b62540c204060c218f44062480cb68062430866c062432da4c0624308101565040c22c062486462c066030862d762430962d562540cb4c0648308644064090c218f624308e2c0634308c2c06
  | 6, 0, 1 => 0x2422da70060c22da44062430a12c062430a02c062430867c0625e0c22c0640920318b624308b68062480c604064090c62d3650308b44062470c218064090c22da62430816806243086740624218f7006
  | 6, 0, 2 => 0x2430868c060c218b44062540c23c062520c268064090862dc624218170064030862d160c2181440624308688064090c218b61030862c062540c214062462d3700620318b44060c62d344064090c21816
  | 6, 0, 3 => 0x40948308662480c63c0624308c040624309d680624318b980624308b940624308b900624308f68060862dc44062520c64c06
  | 7, 0, 0 => 0x90c62d301890c218b4407b090c218b01c90c21ab2c070090c22da018d2430862c072430862c05dc90ea0862c0724308630b01c02540c22c066090c218b01e92430862c070090c218f01890c2a062c0700948308601a72430862c07
  | 7, 0, 1 => 0x90ed0862c072520c218b01c96430862c070090862dc01800c218b44062480c218b01c02430862c062430862da01d02430862c070102430862d80243086040624309618b01c95030862c072430862c055c02480c62c06
  | 8, 0, 0 => 0x2430862c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c3ffff103c1c1f3c3c39000001c3333310001c1f00000000000003fffc00001fe03fc03e000001c303031fffe000000000
  | 0, 1 => 0x1fc7c634cccca0001c1f303031ffc1ffffc3c390001c1f000000e03839cb33335000001c303031fc01fffc000000001fe03ffffe
  | 0, 2 => 0xfc00000000000ffffc1f3c3c3903c000000000003c1c1f3ffff9fffe01fc03fc1e03839cbffff503fe0003fffff0001fffffffff
  | 0, 3 => 0x1fc7c6340000afc3e3e0ffffc6fc3e3fcf3f3f7fffffffc0003ffc3839cb33335fc3e3e0c3c3c6fffe0003fffc0fffffffc00000
  | 0, 4 => 0xfc01fffffc03efffe01fc0000103c001c303031fc3e3e0c00006000001c3c3c3103c1c030c0c0803c1c1f00000003c1c003c0038
  | 0, 5 => 0xfffffe03fc03efc01fffffffc0fffe39cb3333503c1fff3ffc3ffc39ffff33335e3f9f9fbf3f3d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb16cdbdfffff127c9c9f3c3c39a06859cb33331b601dbfd555509124929ffffc04893fe43fc03e204849c303031ffff2522aaaaf
  | 0, 1 => 0x1f878634cccca2649c9f343431ffc9ffffd7d792601c9f141410e07879cb33335264949e303031fe01fffd55550d9b7fedfffffe
  | 0, 2 => 0xfe01252000000ffffedf3ebebf27c9012282829b7eddbffffff9b76c01bc03fc1f17cfbdfffff501fe0002aaaaf0000dadd55550
  | 0, 3 => 0xe8304200000ad936b69ffffc6f87e7fcf3f3f76edb6d600003ffe797deb33335d836360c3c3c6ffffb7bffffeffffffffffffff
  | 0, 4 => 0xfe93fffffd57e264801200000127c949e38383948122400000062148c9d3c3c3107818030c0c0827c9c9f3c3c3927c9c963c2839
  | 0, 5 => 0xffffff63feabfff25fffffffd0ffff7debbbbbf6fdbfff3ffc3ffe79ffff77775e7f9f9fbf3f3d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 45
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfa0dd59ef11d51c2eaadc530e9b1ff7ee6ec9396de294ab9d7ca5fdad61221bdcc8fa5d9c3e03a50bff9652cb71e4c67b598b56bab643628ab1f04f5aa938d87a07f801a9e9c4dd896a7afdc954d41448c6a666b8b634550878e24e381c111387e417bfd746d3b2272169887718daef06b920814663b838f5cd058f6596020a746e10234345f24ad328aca9e3178ef1d2cadec1527d1060b2253daa821ea4cc2159f1e9e0b3484ef0656eec8037808f000cc62f9
  | 7, 0 => 0xfe062aa8f0d71c25d19c27b9cccb028590b8d5e99041d7e28bf79fb687b8ef6b62c57de84962669d459f7b623979f2f73012a4f72b929a8119fc30e90fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe082fc1ea88eba06
  | 6, 1 => 0x12bab00
  | 7, 0 => 0x63c0acec
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 2 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 58 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 58 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 36, 38)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (6, 38), (7, 39), (7, 71), (8, 72), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (40, 42), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (44, 45), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 69), (68, 76), (68, 84), (68, 100), (70, 71), (70, 78), (70, 86), (70, 102), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 37, 40, 40, 40, 41, 41, 41, 41, 44, 44, 44, 44, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 68, 68, 68, 68, 70, 70, 70, 70, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [69, 38, 39, 71, 72, 73, 42, 74, 43, 75, 76, 45, 77, 46, 78, 47, 79, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 38, 42, 50, 39, 43, 51, 38, 52, 100, 39, 45, 53, 101, 42, 56, 104, 43, 45, 57, 105, 45, 46, 60, 108, 72, 80, 69, 73, 81, 74, 82, 71, 75, 83, 69, 76, 84, 100, 71, 78, 86, 102, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [45505802217002, 48508541620272, 77125468899397, 107941808909094, 48512834545197, 108985487732816, 48538604357677, 45240553981997, 106777807237200, 107847805718576, 40832944908838, 77125468890693, 77125252558948]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 36
  | 7 => 336
  | 8 => 326
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x50202e424baa6d8b01e8bdd3
  | 6, 0 => 0xf7be7622f391e51eefcc790bdf4548b4d195f372d12d4ba0cfac9dbec430470cb96108cfb2655c17967649b992a5f32a8f3746c78c22bb6b8b72df2384d4681c6f561af2636b8fff635eb2ad5e0cd01e591270ca5910660458efe8175635c7824a219f0049c76fdc4575970f3eff2aec386e5ce62d3fd0162c0753bf29a15a5e17f6bf5a0fc7c8810f672d440005c024
  | 7, 0 => 0x2dcef4e22cdd6e902cc663a72c8965cb2c5b9b5e2c2992942be875e42b51879f2a994cca29e3487528727a4428124cda2757f5d6274327e325c807b9254d36b023d89a072304fb0d226f8be6221de1df2014f6c61f989a2d1f732c101ed15e401df8bd821bbf30c61ad022891aa030a61874ded016954539166030cc15e1007b153e33c31522ccae14e9bf2214bc4ede137d159a133976fa11925abc1101aadf10c2f50510b46cf91066cc86100cd8310ed0b87e0e632d390e51954f0e41ea2f0bda75390bd989630b37ca8809e8b8d7090bc326089a90f107d0f22207bd204807b3f6a5077c0398076ca8b504c274a203afe77802d6b597023b4d23012a1b38
  | 7, 1 => 0x5f7e12cc5e12bb1c5e0501665de5ef405d36b9835c8581a55a9addfb5a531946594ea54057896fd056d087e5563011c754d6228e53fe502252f9014652f40680522f72ed51f7db0251f3d5ae5149e0dc512fad3350ffbcde50163bdf5000f1064f69438b4f27baa24db334394d3320ad4cdeec904bc468224ba9c4c84b526d134b4d97c5496638ed48eba98648d1af4746dbfe3246a3a0ee45744023449dfa5c4434ab2043929960434e2aa4428bfec141972c134062af314058f17e3f61959f3f0ca2f23cdabede3c2e3a94399419c336ae2358365c1b033652973f35fecd0835e429ae34e232f433a2557d31aae3a531400f6730c187483056d5992fcc411e
  | 7, 2 => 0x9a9a9c9d9a44d56399d39a8b97c0d07d97bb0c7997202e20945b611593f6bf29928f374991d10b01911ea9a8910866ae90faa9728f1c361b8d55ab458d5449188ad8f9228abe55c88ab5742a8a9faf5289f3052f88afa992884a06e787e6404787629a4683d55b4e8395fa128338b34d80b9fb457f7740317ebd748f7eb5b3787e9f91a07e61588b7e36f1407e0913087ded75287deab6337bf5e21c7b3cfa3178975718786ac26e760eb67b7567283f7316609d719cff2c719afeef70cca952705096566cf2899a6bdbbe3f6bc734426b34f9f16a38353a69031bbb6861f1276856d1d467f50e076747949566039e5f6566451d642b931f63794d0760c1d931
  | 7, 3 => 0xc945605bc8a88f48c8677298c724ff77c68757acc43be9b6c3d239f0c2af464cc1ef4465c19d0f9bc18604b2c1609695c0e45179c0c99b53bf83f7c1bf3e9b05bcf52ed7bc21c0afbc1796e1bb8b5491baa00935ba700658b9012b50b7fd40e1b7abe818b7103733b61d94e1b57a6253b578de4eb56d9259b2e2f42eb2df2d80b2de4f3db2ab907ab1d82ae6b10fec96b0420868b03607c1af7c2f46af750a15af2ac814ae98a93cad3a037dac65e7a8ac52b293abf2782caafa63baa9be5ca7a82b1c4ca651fbc7a5ecd2b1a586cc79a4dec48ea458f83ba2cdcad7a249654ba0aa0458a0a7792f9e57715f9d805d989d1992669c7cc1539c542b6c9b11dea1
  | 7, 4 => 0xf25253aef20090f0f1ee5b8bf19ff405ee5c41c7edb1d2a7ed0991efecbcfff9ec953893ebfa5a3aeae39d92eab89a10e95de944e8a85c02e825346ae7d97a98e79ea438e6d8984ae603d098e5abbc3ae4b06ecde4a125cde485ba91e42b15fce2f3959fe2e7c585e24d3f82e0d27506e08e32fbe00806dadfc005fcdedfcd84dec6529ade50faa1dc185a64db8b9fa6db8828b0db125583da89dfb6da600f6bd9c529f5d8b711f5d8034276d7d4ee3dd74b9fccd72631afd6cf9d79d69e9c4fd656cd1ed632cc66d6183806d4a27a0dd3e17c61d39cac89d27dc9bcd1b788efd0a2f2eccfaf94a7cd88a925cd2dcdf1ccd5d24dcc88d239cb761153c952a32e
  | 7, 5 => 0xffd52eb8fc821ce0fc6a6169fb7b65c8fb531aaefb3c0fc5fb2c27e1facff10df905cab7f85763bff5cda1f4f5c63c0bf48dc47df3d228a1f2a5904bf256d183
  | 8, 0 => 0x2fed1c872ee480802e5e87332d3e919c2a709c152a657186292cd5a028e43b1e2629e4ba2603f20d254a64ef2406283b23771c9921fceae3216a7a5e20d44a1520413c611f6c42e51f1de2f31e0615001dedaf2f1d29cf891cca14431c92f1f71c4f95081bcad3701b5837d819adf713175364fb15ecdf7b14e4c638143b447a13e03d4013b9b29913b0aa691398ef50137f559c13172ba7127e08431203cd3d0fc3b1df0f3ad1d20ea2ab780e0815b50df8ccb50dac57240d82bce40ab35a530a6e173a0a1fa6d60a165c0409362f25090539cd07db97c807c4f17b072b44210703f3cf04c0635403b7b653039fa6b5012c952501203cb500ddf2a300274461
  | 8, 1 => 0x6589e6d063794d076256236e619d587e61437d3a5fe8db155f4c0a025f0aed525f0070025efc72495e39d9dc5d220a4f5ccd19515c2d37a15b104e755a659f51582c6ced5709eed656f6dacc5627727b5531749d52f4ce4052bb119b5259d3f651b693ab5169f3c24fd860234f23b3f54ef8d9b44ea4dd984c3413564beff0934b9cd3284b7de2204982a83a4979bcf248729a87466ebc01460f7327454ab35b451c491b44fac7644424224d43cc6717438943f44129e34b40bb73743f6bf1183ea9d6383e95daab3d6e44253ceb48163bef7fd43a93fdb6392c4c5d38b59803386f3fd637839df33758d8c136703f89360b26313517af4534f2412832f7a626
  | 8, 2 => 0x9e57715f9e2ebeaa9d7dd3be9d74f3089af4a6149a24df759a1ae87b99a889eb9980045f992615cd980b978692251e76916cbbed90bff9e990bb5efa9016997d8c711cae8b313f378a59084f88d9bf08887fc317878f7c00873a781286f6d09985a5fba685096e75848e7339846c584a84554d61843c7a358338b34d800163fe7f4e6f717f3218677ee6df907dbe67387c9d6db97b4f81ea7b0689127b0410d479fe75a079eac4a4796de2c7781bbe887761408c7703944875ae762f75a33844757c98e973f2d574722f1a606ffb47d66fe72bac6ecdba586ecbe70b6e9f6f316def1a866ddf391b6dc9ac696d7021b1698745fb69214476689a8b936633c4bb
  | 8, 3 => 0xc77f12c8c6d80480c5abd254c3c94e1ec39c7c4bc397ce49c24a4dcbc1c961a3c068b8e9c05ae385be9151c1be46a967be447e4cbdfb7090bd501a59bd29a123bca76cc7bbe65413ba6412eaba193071b873dd03b7304f88b6ec6992b6e1f9a3b6c6f64cb6b87180b6ad522db63c66bbb5f3d32ab574d8fab4bc9425b270e6dfb12b8a76b0ba412eafe6373aaf18598aaea6f46eae5f719fadeac070adb40031ada8e087ad3efc7bacd12ef0aba938e9ab8d39dca990779ba8be96eda854886da7a52599a787170ba7451c10a7325707a6c36e48a6b6a45ca69ea38aa641cd3da5b90342a35d48d6a22ad984a0580e3aa01ea3699f7083209f665d639ed6f20d
  | 8, 4 => 0xf9073b8ff52ca743f4a87c20f43ab31cf3f7ad9df2301733f16dda4defced22eef7f5168eeeb9debec49cb77ec06ed34e9c11186e955a311e89b55bce8975068e86b9dcae815afe5e7b46f4be6b6c017e646e807e5b3348ae4fa4eb6e4f1973be48b24f7e3db6be9e2b31bb3e267e2dce24d3f82e145aa89e079795be05891e7e052c65fdf752a01df333469ded08536de2301cddd836026dbed03a1db9cc1d4da67937eda3e4308da3bba91d92f797bd8a058a1d7202886d70629ebd6d9413cd64c5e49d5f04245d5615f69d4029aa7d3360f72d220727dd0cad57cd0a04b2ccdfdc547cd75390eccf611f9ccaea0ebcb0bf4d2caa8a944c95ae30ec78ef939
  | 8, 5 => 0xff1600c5fea82cddfe9888c1fe1aa226fb8c9ad2fb7f6cb6
  | 9, 0 => 0xf7e6f7f4f1b3c92fdac79d07d54d50f2d292fa8ecd3d5fe9b777c4cfac905a35aa83b7faa11191f49222e770904481bd7b9511f56aa615616992b6f75c4f4d0e586cdc5d475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf124019d9378515d59321158a5a4a13753dcd11f2fca40ebf39420c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffff00000000cccccccc00000000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0a0a0a0a0e0e0e0e0a0a0a0a0ffffffffffffffffcccccccccccccccc
  | 0, 1 => 0xcccccccccccccccccccccccccccccccca0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0ffffffffff00ff00cccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffff00000000ffffffff00000000ffffff00ffffff00ffffcc00ffffcc00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 0, 2 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffff0fff0ff00ff00fff0fff0ff00ff000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f000000000ffffffff33333333ffffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fff0fff0fff0fff0ccc0ccc0ccc0ccc0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00ff00ff00ff00ff000000000000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaa55555555aaaaaaaa55555555f00ff00ff00ff00ff00ff00ff00ff00fff00ff00ff00ff00cc00cc00cc00cc0055555555555555555555555555555555f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 4 => 0xffffffffaaaaaaaacccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff0000ff00ff00ff00ff000000000000000000000000ffffffffff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f000000000f0f0f0f000000000aaaaaaaaaaaaaaaa5555555555555555
  | 0, 5 => 0xff00ff00ff00ff000000000000000000f000f000f000f000f000f000f000f000ffffffffffffffffffccffccffccffccffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffff0000000000000000fffffffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 0, 6 => 0xaaaaaaaaafafafafaaaaaaaaafafafafafafafafafafafafafafafafafafafaf0000000000000000ffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ff00ff00ffffffff00000000ffffffffffffffffffffffffff00ff00ff00ff00
  | 0, 7 => 0xff00ff00ff00ff00ee00ee00ee00ee00cccccccceeeeeeeecccccccceeeeeeee55505550555055505550555055505550ffffffffffffffffccccccccffffffffccccccccccccccccccccccccffffffffaaaaaaaaffaaffaaaaaaaaaaffaaffaaccccccccffffffffccccccccffffffff00000000ffffffff00000000ffffffff
  | 0, 8 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffaaaaaaaaffffffff00000000f0f0f0f0a0a0a0a0f0f0f0f0000000000f0f0f0f0f0f0f0f0f0f0f0f00000000ffff0000ffffff00ffff0000ffffff00ffffffff00000000000000000000000000000000000000003333333333333333aaaaaaaaaaaaaaaaaaaaaaaa88888888
  | 0, 9 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0005050505050505050505050505050505ffccffccffccffcccccccccccccccccc03030303030303033333333333333333fff0fff0fff0fff0fff0fff0fff0fff0fffffffff0f0f0f0fffffffff0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 0, 10 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ff55555555505050505555555550505050fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f0f0f0ccccccccc0c0c0c0ccccccccddddddddccccccccdddddddd
  | 0, 11 => 0xffffffffccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffff00ff0000000000ffffffff00000000aaaaaaaa0000000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa50505050505050505050505050505050
  | 0, 12 => 0xccccccccccffccffccccccccccffccff00000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 0, 13 => 0xafafafafafafafafaaaaaaaaaaaaaaaa00000000ffffffff0000000000000000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaff00ff00ff00ff00ff00ff00cc00cc00ffffffffff00ff00ffffffff00000000fcfcfcfc00000000cccccccc00000000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555
  | 0, 14 => 0xffffffffa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaffffffffa0a0a0a0ffffffffa0a0a0a0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0000f000f000f000f0f0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff0000
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0fffffffff0f0f0f0ffffffff00000000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f000000000
  | 1, 0 => 0xffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accccccccfcfcfcfcccccccccfcfcfcfceeeeeeeeeeeeeeeecccccccccccccccc
  | 1, 1 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fafafafafafafafafafafafafafafafafffffffffffffffffcfcfcfcfcfcfcfcaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa000000000000000033333333000000000f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 1, 2 => 0x5555555500000000555555550000000000ff00ff00000000ffffffff55555555555555555050505050505050aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8afaaafaaafaaafaaafaaafaaafaaafaaffffffffffffffff00000000ffffffffcccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 1, 3 => 0xddddddddddddddddccccccccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffff0f0f0f0fffffffff00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ccccccccffffffffcccccccccccccccc000000005555555500000000ffffffff
  | 1, 4 => 0xfff0fff0fff0fff0fcf0fcf0fcf0fcf0cfcfcfcfcfcfcfcfccccccccccccccccff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 1, 5 => 0xaaaaaaaaffffffff00000000ffffffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f000000000000000000f0f0f0f0f0f0f0ffafafafaaaaaaaaafafafafaaaaaaaaa
  | 1, 6 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5cccfcccfcccfcccfcccfcccfcccfcccfaa00aa00aaaaaaaaaa00aa00aaaaaaaa00ff00ff00ff00ff00ff00ff000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000333333333333333333333333
  | 1, 7 => 0xffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f000ccccccccffccffccccccccccffccffccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa8888888888888888ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
  | 1, 8 => 0xfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000ffffffff0000000055555555555555550000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f000ff00ff0000000000ff00ff00000000
  | 1, 9 => 0xffffffff00000000f0f0f0f000000000ffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 10 => 0xfffffffff000f000fffffffff000f0000000000000000000ff00ff00ff00ff00ffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ff00ff00ff00ff0000f000f000f000f000f000f000f000f0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 1, 11 => 0xfaf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff0fafafafafafafafaf0f0f0f0f0f0f0f055555555000000005555555500000000ffffffffffffffffaa00aa00aa00aa000000000000000000aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaa00ff00ff00ff00ff0000000000000000
  | 1, 12 => 0xfffafffafffafffafffafffafffafffafffffffffffffffff000f000f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa0908070650403020105504030201005
  | 6, 0, 0 => 0xa031b0f07066000a03081a07066000403020c05196000403021805076000302170f07066000403020c0b056000a030201000660a03160200110670003020f0715066000403020c07146000a03020f13066000a030212110660003100c0f07066000a03020f0e066000403020c0d076000403020c0b006
  | 6, 0, 1 => 0x403022900076000a03020f07286000403020c27076000403020507266000a030c0f072560003020c0507246000a03232207066000403020c05116000a03020105066000403022100116000a03020c0f206000403020c051f60004030c05071d60004031e0c05076000a030f0e1d0660003020c0f1c066
  | 6, 0, 2 => 0xa032e1207066000a092d0c07066002c03020c002b60003020c0f072a6
  | 7, 0, 0 => 0xa03020c0f3d067000a03020c3c07067000a03020c3b070670003020c0f3a3806700030c39071d38067000a03020c0f37067000a03020c0036067000a030205072606700350a0302180f077000a03020f3426067000a0302180f1f067000a03330f071d3270003020c0f0731067000a03300f07262f700040a03020c001f7002c03020c0f2b067
  | 7, 0, 1 => 0xa0302180f11067000a030229000706700350a031e0c0f0770043020c0f0738067000403020c0f19427000a03020c2707067000a030007261d067003503020c0f1138700040302180f07427000a03020c00340670003020c07413806700040a03020c00117000a03020c0040067000a09020c0007067000a030c3f00070670003020c3e0738067
  | 7, 0, 2 => 0xa03020c00480670003020c0f3638067000a03024d0726067000a03020c074c06700350a034b2e0f0770003020c001938067004a0302210007067003503020c39073870004031e0c0f0742700000403020c05076000a0302290f49067000a03020f482606700350a03020c0f47700460302450f070670003020f192638067000a03020f0744067
  | 7, 0, 3 => 0xa03020c0f53067000a030252072606700030f07261d38067000a03020c51070670003020c3911380670003020c0507380670003020c0f3438067000a03230c0007067000a03020c50070670004030c0f071d427000a03020f4f26067000a0302330f1132700350a030200072670003300c0f07382f7000a03020c3919067000a03020f114e067
  | 7, 0, 4 => 0x3020c0f4838067005703560c0007067000a030c39071d067002c03020c0f5b067000a03020c0f5a067000a03020c0f5906700350a03020c0f1f700030c00071d38067000a030c0f581d067000a0302001126067005703560f0726067000a03020c004f067005503020c0507067000a030c0f07542f7000302290f0738067000a03020c0007247
  | 7, 0, 5 => 0xa03020c0f68067000a03020c6707067000a03020c0f6665700350a03640c0f6370003020c4d0738067000a0362020f11067000a0302610f11067000a03020c6000067000a03020c5f19067000a03020c0b00067000a03020c0f5e067003503020f072638700040a0302000726700352c03020c0f5d7000a03025c0c00077000403020c0f1f427
  | 7, 0, 6 => 0xa030f36261d06700350a034b020f11700350a03020c390770003020c520738067004603020f07260670003020c0f6d380670003020f112638067000a0302180007067000a036c0c0007067006b03020f0726067000a03020c6a07067000403020c0f114270003020c0f4f38067003503020c000738700350a03020c0f587000a030c69071d067
  | 7, 0, 7 => 0xa03020c3911067000a0302290f6306700350a030c0f191d700030239072638067000a031e0c0007067000a0302330f72327000a030c5f071d067000a03020f07710670003020c001138067000a03020f4726067000a70020f0726067000a03020f6f260670003020c0007386e7000a031e0f0726067000a03020c1207067000a03020c0d07067
  | 7, 0, 8 => 0x7a0302210f070670003020c0f0724427000a0302790f07067000a0302780f07327000302180f0738067000a03020c0f77067000a03020c0076067000a034b2e00070670a0316020c000706800350a03020f36267000a030c0f751d067000403020c0007387000a03020f742606700730302210f07067000a0302290f07067000a03020c0047067
  | 7, 0, 9 => 0xa03020c001f067000a0302800726067000a03027f0f07067000302330f07383270003027e0f1138067000a03020c5f110670003020c0f47380670070020c0f073806700350a03020c0f72700031e0c0f0738067000a03027d0f11067000a03020f1f26067000a03027c0007067000a03210f111d067000a03020c0f7b067000a03020c0714067
  | 7, 0, 10 => 0x30200072638067000a03020f5826067000a03020f078406700040a03020c5f077000a030c0f591d067002c03020c005d067000a03020c0f83067000a03640f632606700350a0302210f117000a03020f368206700034b2e0f0738067000a03020f1126067000a03020c1941067002c03020f5d26067000403020f07264270003020c810738067
  | 7, 0, 11 => 0x3020c0f8b8a067000a034b0200110670003020c0f1f38067000a03020c078906700350a030c0f111d7000a030c07411d067000a03020c00072b7000a03020c0058067000a03020f0788067000a87020c0f07067000a03640c0063067000a0302390726067000302210f0786067000a03020f1185067000a0316020f11067000a03020c0b05067
  | 7, 0, 12 => 0xa0302080007067000a030c00191d067000a03020c9107067000302900f073806700570403020c00077000a03020f078f0670003020c800738067000a0302210f34067000a0302290f19067000a03028e0007067000a0302180f0706700040302210f11067000a030f19261d067000a03020c051906700350a03028d0f117000a03028c2207067
  | 7, 0, 13 => 0x3020c0f5d970670003020c0f0796067000a03020c8107067000a03027e0f11067000a0302003626067000a03020f4926657000a03020c0f95067000a03025f07260670003020c0f5838067000a03020c0094067000a03020f93260670003020c0f07926e70003640c0f6338067002c0403020c00077004a0302210f19067000a030c0f361d067
  | 7, 0, 14 => 0xa03020c0f74067000a03020f752606700350a03020c00197000a0302180f9a0670003020c990738067000a03020c1141067004a0302210f47067000a03020c7800077000a03020f7226067000a03290f071d0670003020c0f0798067000403020c210007700034b020f1138067000a0302210f48067000a030c05071d06700350a03020f19267
  | 7, 0, 15 => 0x350a030f07261d700350a03020c0507700350a03020c0f34700040a03020c07417000a03020c9f19067000a03020f9e26067000a0302290f5d067000a0302002211067000a032e0f079d067000a03020c521906700030c0f191d38067004a03210f071d067000a03020c0072067000a039c0c0f0706700350a03020c0f367009b03020f0726067
  | 7, 1, 0 => 0x40a03020c00197000a03020c0511067000a0302a700070670003020c0f49386570003020c5f073806700040a0302180007700350a030c00071d7000a0302450f07067000a0302a60726067000a0302210011067000a03a50f07a4067000a0302a30f0706700350a0302290f077000a03020c0fa20670003020f36263806700a103020f07a0067
  | 7, 1, 1 => 0x403020c0507067000a03020c0fab0670003020c0f723806700350a03020c0f487000a0302180f1906700730302210f11067000302aa0f0738067000a0302290f11067000a03020f07a93270003020c3c0738067000a030c52071d067000a0302a80f11067003503020c0f1938700354a0302210f077000a030f11261d067002c0302290f5d067
  | 7, 1, 2 => 0x3020c0f07af067000403020c0005077000a031e180f07067000a03020c0fae067004a0302210f11067000a03028d00110670003560c0f07ad067000a03020f361106700040302290f0706700040a03020c05077000a03020c0f5806700040a031e0c000770003020c0f7538067000a030c00111d0670003027e0f07ac067004a03020f0785067
  | 7, 1, 3 => 0xa0302b50f07067000a03a5020f11067000a03180f071d067000a03020cb407067000a0302330f193270035030c0f071d3870003020c0fb33806700040a030c00071d700350a03020f11267000a0302074126067000302210f1138067000a030c0f07b206700350a03020c0f4f70003020c0f9e38067000a03020f07b1067000a03020c07b0067
  | 7, 1, 4 => 0x3028d0f1138067000a032d0c1a070670003020cbd0738067000a0302bc0f07067000a03020c521106700030c0f111d38067000a0302001926067000a03020cbbba067000a03020f07b9b870003b70c0f07b606700350a03020c00117000a03020f11a006700355703560c0f077000a03020f119d0670003020c391938067000a0302210f47067
  | 8, 0, 0 => 0x350a03020c0f19703020c0f071d380680a03020c0007190680a03020c0f07c00680a0302bf0c0f070680a03020cbe0f07068000a03020c0f49657350a03020c0f11068000a03020c5f070670a03028d0f07260680a03020c290f070685703020c0f07380680a0302a80c0f070680a03020c0f07920680a03020f0719260680a030c0f07261d068
  | 8, 0, 1 => 0x35040a03020c0f0780a03020c0f0766068000a03020c0f75067040a03020c0f1f0680a0302c10c0f070680a0364020f07260680a0330020c0f190680a03020f0726063280a03020c0f4919068000a03020c0f720670a03020c0007410684a03020c210f070680a03028d0c0007068000a0302aa0f070670a03020c0f36070682c03020c0f0738068
  | 8, 0, 2 => 0xa034b020c0f480680a03020c0f8b070680a03020c0f07a0068000a0302210f11067a10a03020f07260680a03020c0f079d0680a03020c0f1906c280a034b02330f070680a0364020c0007068000a03020c0f9e0670a03a5020c0f070680a03020c0f07970680a03020c001a07068350a03020c0f072680a03020c0f078606803020c210f0738068
  | 8, 0, 3 => 0xa03028c0c00070684a0a03020c0f19068000a030c0f111d0670a03020c00075d06803020c0f07388a0680a03020c00050706803028d0c0f07380680a03300c0f071d0680a030c0f49071d068350ac303020c0f07803020c0f0719380680a03020f075d260680a03020c0f11260680a0364020c0f49068040a03020c0f1106800350a030c0f071d7
  | 8, 0, 4 => 0x350a0330020c0f0780a03020c180f070682c0a0302290f070684a0a03020c0f47068350a03020c0f490780a03020f0711260680a03c5020c0f07068350a03020f07260682c0a03020c0f630680364020c0f07380680a03020c0f07a906803020c0f073806328350a03020cc40f0780a03020c0f19380684a0a0302210f07068000a03028d0f11067
  | 8, 0, 5 => 0xa032d020c00070680a030c0f071d38068000a03020f19260670a03020c0f491106803020c0f075d38068cb0a03020c0f070680a0302ca0c0f070684a0a030c0f071d0680a0302c90c0f070680a03020c0f07c806800350a03020c0f1170a03020c000711068000a03020c07410670a03020c0f0724068c70a03020c0f070680a03c6020c0f07068
  | 8, 0, 6 => 0xa03020c0fce110680a03020c0f19064280a034b0c2e0f07068000a03020c0f360670a034b02210f07068040a03020f0726068000a03020c0019067570a03560c0f070680a03025c0c0f070680a0302330c0f07328cd0a03020c0f070680a034b020c0f19068cc0a03020c0f070680a03020c0f074e0680a0330020c0f110680a0302330c0f19068
  | 8, 0, 7 => 0xa034b0c0f071d068000a0302290f070670a03330c0f071d0680a03020ccf0f07068350a03020c0f07388000a030f07261d067000a03020c0507067000a03020c0f3406703020c0f071138068730a03020c0f110680a03020c0007260683503020c0f07380680a030c0f071dc0068040a03020c0007068354a0a03020c0f078000a03300c0f072f7
  | 8, 0, 8 => 0xa10a03020c0f07068570a03020c0f19068000a03020c0f480670a0362020c0f07068460a03020c0f070680a03020c0f11380680a0302610c0f07068350a0302560c0f0780003020c0f19380676b0a03020c0f07068004a0302210f070670a030c0f071d064280a03020f072606b88000a030c00071d0674a0a03020c0f1106803020c0f0738066e8
  | 8, 0, 9 => 0x3b7020c0f0738068350a03020c0f0763800350a03020c000770a0330020f07260680a03020c390738068350a034b020c0f0782c0a03020c0f190680a03020f490726068000a03020c4d07067d20a03020c0f0706803020c0f072638068350a0302330c0f0780403020c0f0738068d10a03020c0f0706800350a03020f072670a03d0020c0f07068
  | 8, 0, 10 => 0xa03020c0011067005703560c0f07067570a030c0f071d0680a034b020c0f11068350a0302d60c0f078d50a03020c0f070680a03d4020c0f070680a0330020c00070680a0302330c0f110680a03020c0f07d30680a03020c210f19068000a03020c520706700030c0f071d380670a03020c004907068000a03020f1126067000a03020c0f4f067
  | 8, 0, 11 => 0xa0302180f070672c0a03020c0f5d06803020c0f0738ac068040a03020c0f074280a030c210f071d0684a0a03020f0726068003503020c0f073870a03020c0f07580680a03028d0c0f1906800040a03020c00077350a03020c2e0f0780a030c0f071d06d882c0a030c0f071d0680a03020c0f1106428d70a03020c0f070680a03020c0f07ad068
  | 8, 0, 12 => 0x3020c0f11380670a03020f07b92606803027e0c0f0738068352c0a03020c0f0780a03020c0f1906328006b03020c0f07067350a03020c0f071d80a03020c0fd9070680a03020c0f072b0684a0a03020c00070680330020c0f07380680a03020f07263806835570a03020c0f07803020c0f4907380680a03020c7d0f070680a03020c0f3626068
  | 8, 0, 13 => 0xa0302330f07327350a03020c210f0780a038d0c0f071d068000a03020c0f47067550a03020c0007068000a70020c0f070670a0302aa0c0f070680a0302560f0726068570a03020c0f110680a03020c0f07db0680a0302210f07063280a03020c0f0754068000a031e0c0f070670a03020c000738068004603020c0f07067350a03020c0f07da8
  | 8, 0, 14 => 0xac303020c0f070680a03020f0726066580a034b020f07260680a0302330c0f720680a03020c0f07850680a0302330f07260680a0302560c00070680a03020c0007ba0680a03020c0f07dc068000a034b2e0f070670a0316020c0f07068570403020c0f070680a03020f3607260680003020c3907380672c0a03020c0f110680a03b7020c0f07068
  | 8, 0, 15 => 0xa03020c0007630680403020c210f07068350a03028d0c0f0780a03a5020f07260680a034b020c000706803020c0f0738b60680a03020f072606428350a03020c0f071980a0302330c00070680a0302dd0c0f070684a03020c0f07380680a03020f0763260680a03020c210f11068000a03020007260672c0403020c0f070680a030c0f071d06328
  | 8, 1, 0 => 0x403020c0f07427000a03020c80070670a0302210f0711068350a0364020c0f0780a03028d0c0f110680302560c0f07380680a0302df0c0f070680a03020c0f07ac06803020c0f079238068350a03020c0f19068000a03020c0f1f0670a03020cc40f070680a03020c0f75070680a03de020c0f070680a03020c780f070680a03020f0726a0068
  | 8, 1, 1 => 0x3020c0f073806658000a03640c0f63067570a03020f0726068034b020c0f07380680a03020c0f075b0680a03020ce00f070680a03020cbb00070680302330c0f07380680a03027e0c0f070680a03020f0726820680a03020f0726062f80003020f0726380670a030c0f071dd30680a03022e0f0726068002c03020c0f5d0670a03020c0f1958068
  | 8, 1, 2 => 0x570a03020c0007068730a03020c0f07068040a03020c0f1906803020c0f0738064282c0a03020f07260680a03020f07261d068040a0302180f07068350a03020c0f075d80a03020f0726a4068350a030c0f071d06803020c0f0763380680003020c000738067000a03020c0f580670a03020c0f07ce0680a03020c0f11063280a03020c2e0007068
  | 8, 1, 3 => 0xa03020c2100070682c0a03020c0f49068000a030c0f191d0677a0a03020c0f070680a03020c0f19dc068040a031e0c0f070680a0330020c0f4f0680a0302210f07260682c0a03020c00070680a03020c00071d06803020c0f8b07380680a03020c0022070680a03020c0f19260680a03e1020c0f07068000a034b020f11067000a03020c3907067
  | 8, 1, 4 => 0xa03020c0f07b906803020c0f0738062f8000a03020f3626067040a030c0f071d06803020c2e0f0738068350a03020c0f07118
  | 9, 0, 0 => 0xa03020c0f07190680a03020c210f070682c0a03020c0f070680a03020c0f071d068570a03020c0f070680a03020c0f07062f80003020c0f07380670a03020c2e0f070680a03020c0f07064280a03020c0f0763068000a03020c00070670a03020c0f07066580a034b020c0f070680a0302330c0f07068000a03020f07260670a0302560c0f07068
  | 9, 0, 1 => 0xa03020c0f07380684a0a03020c0f07068000a03020c0f110670a0330020c0f070680a03020c0f490706800350a03020c0f077000a030c0f071d0670a03020c0f0726068040a03020c0f07068000a03020c0f190670a03020c0f0711068350a03020c0f070680a03020c0f075d0680a0364020c0f070680a03020c0f07063280a03028d0c0f07068
  | 10, 0, 0 => 0xa03020c0f07067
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
  | 0, 0 => 0xe3800e703c78e2cccccccccd96fffffffe0000000000000000003ffc000000003f0000000000001fffffffffffffe00000000000000000000000000ffffffff000000000001ffc0007fff80007ffc00000000001e00330033003301bfffffff80001f9e1e1e1e1e3ce
  | 0, 1 => 0xfc0f0f800000fcf0f0f0f0f1e700000000003f806600660066037ffc000000003f3c3c00003c780001fe00780fe01fe01fe01fc0ffff00e703c78fecccccccccd96fff80001ffffff800000000000000000000000003ffffffffc780001fe007800001fe01e001fc0e
  | 0, 2 => 0xfffc07f0000ff00ff01f800000001ffff807fff80007ffc3ffffc000fe03fffc03fc03f81e001ffffffffe07ffffffffffff1c70018c03f81dcc33cc33cc6e8007f8000000007878780078f380000000001e00330033003301a001fffffff00000001fffe000f
  | 0, 3 => 0xe3800e703c78e200000000000000000001ffc0000000000000003fffffff001fffc0003fffc001fc71fe31878f1c46666666664d2fff00fffc000ffff0000fffe00000000000000007878000078f0071ffc63f0e1c74ccccccccc9a4001fe00780fe00000000000000
  | 0, 4 => 0xfff00e700000fcc0c0c0c0c1867ff807fe1fc07f807f807f80fc00000000001fffc0003fffc001e00000000000001ffffffffffff00000003c00000fff00000ffe00007f80000000078007800780380000000f01fc00000000000001c7001ce7870e3a6666666664d2
  | 0, 5 => 0x1e000007f8000007f003fffffffffe03f3ffffc3c3fffdffe01ce7ffffff999999999b2dfffffffc3c78e20000000000007ff800000000007fffffffffffc0000000f01fc0330033003301a001fe0007f01fe01fe01fe03f0
  | 0, 6 => 0xe3800ffc3c78e2ccffccffcdfefff807fe1ffc7fe67fe67fe6ff40000000fffffffffffffffffffffffffffff0ffe67fe67fe67f2ffffffffc07f00ff00ff00fe078007f8000000000000000000000003ffff0000003ffffffffffffffffffffff0001fffe0001fff0
  | 0, 7 => 0x3c0000fcfc0000fdf07e0787f800007e7e7e7e7e7efbc003fc00f0e1c00cccccc00c9a5fffffff80001f9fffffffffffffc0f0f800000fcfffffffffffff1c007381e3c717fffe6667fff7f03ffff00003f3fffffffffffe001ffff8000001ffffffffffff
  | 0, 8 => 0xe38000003c78e2cc00cc00cc06fff80739ffffff80000000000000000000f01fc00000000000001ffe01ff87f01fe00000000000000000000000000fffffffffff87ff8000000000000000000000000000000ffffc0c3c3c3c3c3863c7001ce078f1c581818181830c
  | 0, 9 => 0xe3800e703c0000cccc0000cd900e3800c601c00e8019801980343f03c3e000003f3c3c3c3c3c79c07e000fffffe061e1e1e1e1c31000ff003ffff00ffffff00fffffffff801ffffffff807f807f03ffffffff0f1e38b33333333365a0000000078f001999998019b2d
  | 0, 10 => 0xfff00003ffffffffff0000fff800000001ffc0000000000000003ffffffffffffffc3c3c3c3c79c0000000000fffe0001fffe000f1c7ff003c3871d3300330032017e07ffc000007e7878787878f3bffffc0000003f3c003c003c01df81fff180001f9e7e7e7e7e7de
  | 0, 11 => 0xffff0f800000fcf0f0f0f0f1e771c007381e3fffe6667fffe6cbf8e000000f1e388000000000001ffffffffff0000000000000000fff000003c78e20000000000000e3ff8c7e1c0001999800019343ffc039c0f1ffff33333333365a001fe007800e00660066006402
  | 0, 12 => 0xfc0ffffc0000fcf0f0fffff1e780000001e1c38e999999999934b8e0039c0000000000000000001c7001ce7fff1c5ffff9999fffd000000003c0000cccc0000cd9000000001ffff8000000000000038e00000ff1ff88000000000001c7001ce078f1c5f9f99999fbed
  | 0, 13 => 0xfff00ffc3c78e2cccccccccd968007fffe0000000000000000000000039c001e00333333333365a00000007ff0001e1e00001e3c0fff00003ffffff0000000000007e00000000007e0000000000003fffffff00003f3c3c3c3c3c79c001fe31f870e3a6666666664d2
  | 0, 14 => 0xfff00000007800cc00cc00cc06f1c007381e00706666606066cb3ffc039c0f1e38b33333333365bffe01ce07ff1ff999999999b2dfff00003ffffffcc00cc00cc06f1c00738003c006600660066037ffc03ff0fe03fc03fc03fc07e000000000000001fffffffe0000
  | 0, 15 => 0xff003c07f00ff000000fe000007ffffe03f807fffffffffffc0000000f01fc03fc000003f800001fe00000f001f801f801f80f00000000007800cc00cc00cc06fffff801ffffff80000000000000000000f01fc03fc033003f81bffffffff80fe00000000000000
  | 1, 0 => 0xffffffffffff800007fe000000007f807f80fc3fffffff0fe03ffffffffffffffffe01ff87f01fe01fe01fe03f0fff00ffc3c78ffccccccffcd96f1c007381e00710066006600c83f03ffe000003f3ffc3ffc3ff9fff1e1fe00001f9e1e1e1e1e3ce
  | 1, 1 => 0xfff00e703f80ff00cc00cc01900007f801e03f80780078007803b8e3ff9cff1ff8bff33ff33fe5fffffffff80fff9ffe1ffe1ffcfe38ffffc3c78e2ffffffffffff800007380000006666666666cb40000000ffffc0c000000000001ffe01ff87f01ffffffffffffff
  | 1, 2 => 0xff18c0000003333333332690007fffe0000007fffffffffffc71ffc63f001c00cc00cc00c805c7001ce000f1c1998199819b0de3800e703ff8e2ccffcccccdfefffffffe0000007fffffffffffff03c3ff00003f3c3ffc3ffc7fc001fe00780fe01fffffe01ffff
  | 1, 3 => 0xfc7fff8c0000fcf0f0f0f0f1e771c007381e3c716666666666cb7ffc03ff00003fc000003fc000000000007ff0001fffffffffffffff00fffffffff00000000000000000000003c000000000000003f03ffff00003f3c3c3c3c3c79c001fe318000001ffffffffffff
  | 1, 4 => 0xff003c07f00fff0ff00ffe7ffff87fe00007e7878787878f3bffc03ffffe03fffffc03ffffe0000000007f000001fe000003f0000ff003c07f00ffffffffffff8e3ff8c7e1c38e8000000000003ffc03ffffffffc03fc03fc07e1ffe000007f01fe000000000000
  | 1, 5 => 0xe38ffffc000000fffffffffffff1c007381ffc7fe67fe67fe6ff4003ffff00000000003fffc001e001fe000000001fe01fe01fc0fe3800e703c78e2ffffffffffff8007f801e03f807f807f807f03c00000000fe03fc03fc03fc07e1c7001ce7f8ffc5999999999b2d
  | 1, 6 => 0xfffffff8000ffffffffffff800000000000007fff80007ffc0003fc63f01fc03fccffccff9bffffe1ff80001ffe1e1e1ffe3ce00000e703c0000cccccccccd96fffffffe003fff8000000000003fffffff0fe03fccffccffccfe40001e0fffffe061e1e1e1e1c31
  | 1, 7 => 0xfff00003ff80000000000000000007f801e000007f8000007f003f03c3e000003f3ffffc3c3fffc001fe00780fe0198019801980dfffffffc3c78fefcfcfcfcfdf7f1c007380000706060606060c33fffffff0fe03fc03fc03fc07e1ffe01ff8000000000000000000
  | 1, 8 => 0xfffff003ffffffffffff00ffff8007f801ffc0007fff80007ffc0003fc00ffffc03fc03fc03f81e0000000780fe01fe01fe01fc0f00000003ffffff0000000000000e3ff8c600000000000000000038e3fc00ff1ff8bfc03fc03f81fffe0000000fffe000000000000
  | 1, 9 => 0xfff00003c07f000000000000007ffffffe003c006600660066037fffffffffffffffc03fc03f81ffffffffffffffffffe0001fff0fff00003ffffffcccc0000cd907ffffffffe3ff17fe67fe67fcbfffffc00f01fc03fc03fc03f81e001fe00000f00198019801980d
  | 1, 10 => 0xfff00003ffffffff000000fe0000000001ffc0007fff80007ffc3ffffffffffffff33333333365bffe00007ff0001fffe0001fff0000ff000007f000000ff000007fff80739ffffffffffe6667fff7fffff9cfffffffff33ff33fe5ffffffffffff1c5ffff9999fffd
  | 1, 11 => 0xff003fc7f00ffccff00ff97ffffffffffff807fffff807ffff8e3ff9cf01fc03fc03fc03f81e38e00007870e3a000000000000fffffffc3c0000cccc0000cd90000000001e3c716666666666cb78e3ff9c0f1e38b33333333365bfffffff8000000000000000000
  | 1, 12 => 0x38e3ff9cfffff8bffffff33ffffffffffff800001fe000001fc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3811e707c78e2cccccccccd96ffffffff1122005555555555ae7ffe2000a9b37f141414141428dffffffffffffffffffffffffff92444949112293ffffffff000024911253ffc8247fff80007ffc09266484b21f49370037003701ffffffffd4d9bf9f5f5f5f5f7ff
  | 0, 1 => 0xfc0f0f808489fcf0f0f0f0f1e7124cc908243f9266006e806603fffea929a9b37f3ebe94143efec493fe42790fe49fe01fe01fc0ffff99e72fefdfedcdcdcdcddb7fffc4001ffffffaaaaaaaaaa51b6d99b7bede8b6fffffffffefe0493fe42790ba49fe01f401fc0f
  | 0, 2 => 0x24988defc87f2455aa55aa555b36dd5253ffffb67fffaa807ffdb6d9dc840de036ea956a956aa92000efffab264075f5f5f5f5eb938e1139c4bf839cc33cc33cc6eb6dffb5b5366b67d7d7d007dffc8204484121e08330033003301a924ab6b7ff2090aaab5554a949
  | 0, 3 => 0xe3811e707c78e2cccccccccd96a4911253ffc8247fff80007ffc2db776d6001bedc0003fffc001fc70cc318f8f1c4cccccccccd949242294bc81093ff0000fffe00249112535340247d7d00007dfc071fb863e0e1c74ccccccccc9a4493fe42790fe49fe01fe01fc0f
  | 0, 4 => 0xfff99e72a6cdfcd8d8d8d8d9b7edb006f61bc06d807f807f80fc12488929888aedeaaa95556ad6c00000000000000000000000000492224a7ee9048fffa0000fff8124ff9094026927d007d007d03c9262000f21fc9154015401500dc7023ce343863b33333333326b
  | 0, 5 => 0x492224a6220000aaaa0000ab5800011001e408007f8000007f003ffffffffff77f3ffffebebfffffff33ce7ffffffbbbbbbbbbb6ffffffffe7e7ce2eeeeeeeeefdefffc400111220000000000000009266484f21fc9374037403701e493fe4242b89b754ab54ab5549
  | 0, 6 => 0xe3811ffc7c78e2cceecceecddefdf08ffe3ffc7de67fe67fe6ff40000000776effd55555555528dbefddbdf6f0fbe67fe67fe67f2ffffffffea7f24ffaaffaaff5f924ff9090022005500550055025249dfff8880002aaaaaaaaad73ffffffffffa891ffff5555fff9
  | 0, 7 => 0x492224a6fe9048fefe0000fff87e078ff84244fe7c7c7c7c7cfbc30fb821e0e1c30cccccc00c9a5fffffffd4d9bf9f5f5f5f5f7fffc0f0f808489fcf0f0f0f0f1e771c19f7a3e3c717777666677ef7f03dfff21227f3ebebebebeffe000efff80000015555555556b9
  | 0, 8 => 0xe38112107c78e2cc44cc44cc86fffccf39ffffffeeeeeeeeeedbc9266484f21fc9374037403701fb6c01bd86f01b601fe01fe03f092466ded112293ffffffffab587ffc400111220000000000000000000000564c80c141414141001c7023ce0f8f1c5999999999b2d
  | 0, 9 => 0xe3811e707c5040cccc8888cd948c3000c601c00c8019801980343f4bcbe9a9a27f3ebebc3c3effc06c000daf664060a1e0a1e08306dbff6b7ffff6cffffff00fffffffff909ffffffffaaffaaff53ffffffff9f9f38bbbbbbbbbbf7ac3022c60f8f0c1999998019b2d
  | 0, 10 => 0xfffaa4a7ffffffffff5555fffb24900001ffc8242aaa80002a503fffffffffffffffffffffffffe0000000000576e0000aaaa00061c7ee00383871d3311331132217e4fffc94266fe7d787d787df3fffffc84a9b37f3e943e943ea9ff81edf190913f9e5e5e5e5e7de
  | 0, 11 => 0xffff8f82a6cdfcf0f0f0f0f1e771c08f383e3dfbe6666eeee6cbf8e000001f1e389111111111209ffffffffffa891ffff5555fff9fff880027e7ce24444444444820e3f70c7c1c2041999911119343df6679c1f1ffdf33337777365e083dc007000e08660066006402
  | 0, 12 => 0xfc0f5fd88489fcf0f0fafaf1e780000000c0c18e888888888810b8e0479c0810002222222222453d7467deffff1d5ffff9999fffd410004207c1040cccc0000cd9036dc4001ffffb62aaaaa802a51b9e62000ff1ff9955115511520dd7467dedfdf1d5fdfd9999fffd
  | 0, 13 => 0xfbe11ffc7e78e2cceecceecdde8003bffe0000005555555555ae4820479c121e08332233223345a9244494fff2091fffe0001fff0fffaa4a7ffffffffff5555fffb7e4c40014266fe282828282851bfb7f7f621337f3c3c3ebebc79e000cc31b03063a6666666664d2
  | 0, 14 => 0xfff992126a7c20cc00cc00cc06f1c08f383e2c706666646466cb7ffe679c9f9f38b33333333365bf7c23ce0fff1f799bb99bb9b6dfff99213ffffffdd55dd55dca7f1c08f38343c1066446644668b64900252056036c015403fc0281b6ccdbde664527ffffffff56b0
  | 0, 15 => 0x249ff213c87f24ff00ff00fe07924fffffe43f927fd57fd57fafc926a800f21fc93fc015403f80c493fe42590fa49fc01fc01fc0f24999212487c20cc00cc00cc06fffff909ffffffffaaffaaff53c926ec84f21fc93fc037403f81fffffffffd4fe49ff55ff55febf
  | 1, 0 => 0x92444949112293ffffffff0000000006f60000000055005500ac36d9dfff0de036eabfeabfeaff3b6c45bdc6f01b755fe01ff57f0f3c11f787c78f3ccccccffcd96e18006301a00610066006600c83f03dfe421227f3ebc3ebc3ef9fff1e3fe14993f9f1f1f1f1f3ef
  | 1, 1 => 0xdb600c603780db00dd00dd01b0124ff909e43f927f807f807f03f9e7ff9cff1ff9bff33ff33fe5fffffffffddfff9fff5fff5ffffe3877ffc7c78e2eeeeeeeeefde80008f3800000044444444448a40000000564c80c141414141001b6c01bd86f01b601fe01fe03f0
  | 1, 2 => 0x6618c0000002222222222480002adac000000000055550002471fb863e081c10cc88cc88c925c7023ce0d8f1c1999199919b2deba11ef47ff8eaccffcccccdfeffffffff1122005555555555ae7f03c3fb21227f3c3ebc3ebc7fc493fed6f90fe49ff55fe01febf
  | 1, 3 => 0xfc7fef8e868dfcf2f2f2f2f3ef75d19f7b3f3c717777666677ef64900252000024c000003fc00009244494fff2091fffe0001fff0fff88defffffff55ff55ff55fb10408908243c106600660066037f03dfff21227f3ebebebebeffe000cc318000000444444444490
  | 1, 4 => 0x6dbff6b7eeff6cfffaff00ffffffb787f65344fe787d787d78ffb6d88b7bffe436ffffc03ffffe0924009486f009001fe000003f0249ff213c87f24ff00ff00fe078e3f70c7c1c38e999999999934bffe237bffffffd57fd57fd57edb6c000006f01b600aa00aa0140
  | 1, 5 => 0xe3877ffc204000aaaaaaaaab5cf1c08f383efc7de66ee66ee6db400156d600000000002aaa80012000ee420000001540154015409e3811e707c78e2cccccccccd96b6dffb5bf53f927fd57f807fafc0000000056036c015401540281cf333ce7f8ffcdbb99bb99bb2f
  | 1, 6 => 0x49277fffff9048ffffaaaafffc800112520000005555000055ac0927fce7f21fc93fc8bfc8bf93ffc9e1f910913ffe1e1e1ffe3ce41011e707c1040cccc8888cd94db6eedac0037db80007fff8003f6d99b7b0de036c8bfc8bfc8fe00000e0fab264061e1e1e1e1c31
  | 1, 7 => 0xfff88003ffd4485555000054a0124ff909e42a007f8055007f027f03cbe921227f3ebebc3c3effc493fe42790fe49fe01fe01fc0ffffffffefefdfefefefefefffff1c08f381224706464646464cb7fffffff8df136eabfeabfeaff3b6c01bd84400000154015402b0
  | 1, 8 => 0xfffff6b7ffffffffffff55ffffb6dffb5bffea247fffd5007ffe5b6ffc84ffffdb3fd57fc03fa9e00000003907648aa00aa00a80600000001ddbbff5555555554a30e3f70c701020011111111112439e7fc84ff1ff9bfd13fd13fa1f6db1000000df6e0000aaaa0006
  | 1, 9 => 0xfff88003ea7f245500550054037fffffff353e107755775577af7fffffffffffffffffffffffffffffffffffffffffffffffffffffff88423ffffffdddd5555ddb37fffffffff3ff37ff77ff77feffffffc84fa9fc93fc03fc03f81e493fe42490f841dc01dc01dc0d
  | 1, 10 => 0xfffaa003ffffffff555555fea300000000eec8242aaa80002a503fffffffffffffffffffffffffffff5494fffa891fffe0001fff0249dd210006f240000ff000007fffddf7bffffffffffeeeeffffffffff9cfffffffff77ff77fedffffffffffff9d5ffffddddfffd
  | 1, 11 => 0x659ff633fc7f64ffccff00ff97ffffffffffffb67fffffd57ffff9e7ff9cfa1fc93fe23fe23fc5e38f10007070e3a222222222042fffffffe7e5440eeeeaaaaefdc800000002e1c7122222222224139e7ff9c9f1f38bbb33bb33be5b6dbbb6b0008800000155540009
  | 1, 12 => 0x3befffbdfffffbbffffff33ffffffffffffd4a801ff555555feb9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 226 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 226 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 226 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 226 then wireAt i else 0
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
  | 5 => 1
  | 6 => 17
  | 7 => 675
  | 8 => 679
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x61222d6e
  | 6, 0 => 0xfe14793bd9a806efcc45af5bc9eb6561aec56394a81db30d9a4c27ff84cddad578e34fe26e67a7fa6bad8765652b78b35f3f2fbf5ca6c892463005ed3136f0a91bbf30c6
  | 7, 0 => 0x159a4f2c158a5a4a150382cc14a27132146ac20b13ffcb9c13b0aa69132f3bae1320f996124f981e121b1c331202920311d3ce4311a83f7a11a581a210cb24df106f59aa101329a20fd4a5750fd288970f9bb3750f950e8e0f3ad1d20eda3acc0e150fb00ddda9c50dac57240d783e9d0d69f8b30d576ba70d3721ed0c51f0e90c0f1ef80c09eee00aec1de60a43a2c8093b4bf1092e377c091783d60891d3ec085e96e20821da9d080ed280079d593f0777873807689f950733596006702c4b0650a42c05adbcb60538722e0453a71604311bd202f837d302af43b60247ab310218019b01f65bcb01d9bbc6013e243700e7463600e3454100bd3370008cadbf
  | 7, 1 => 0x2a96d1fd2a84f43529872c712982ed88297ee83428e7344628e171ee282aaa3b27c49a3a278a8ea826cf67d326bde4b62690bff9265d76572634f4c42616ccf42604191425463403252993fe24f5f74b23dc85f723daaaca234f7aa82334d74e22ee04ba228d49a22273fc4020ae554020a9d5a3208cfc25207271d8205b4efb202c095d1fb8a6361fa559511f5c8a321f53d4e01f055ef91e502afe1d9d66c01d0e8a871ce49a8d1cadccc41c84ae481c71e4881c530fd81c1b4f211bf5e1041bcad3701a8ed1bd1a17114719edad7f19a7c30b17edc1b717bbf6e5179f56e0175808f0174d7911173526841733f61516d7da111677a176166259e6165248d9
  | 7, 2 => 0x461207e5460049f444b8afa1448c154e446036eb4410d9a143f9addb42d1484942c9f486421dfd1940383abf3ffb2f713ff1df053f80208d3f4cc78b3e14c40d3c323fe83bb7bdcc3b56b80b3b338adf3a9d51493a6769953a06c17839b52a9d39ac2e7f3976f41c395d73d23853108737b3f1923782deef36c9134d36c2c610366f70bd34f2d6df34dbcbf63433a31b3300750432efd1de32988ce5328181fc32607e9c3204fa4d3203985531cb1f323164e7e83136f0a930fdb59830be63352fce003c2f6d5e252f2ce4cc2e51cea52e2d98992d9f33e42d72c6fd2d62ead42d3c4e342d13142b2c09cb8b2bd42ac92bb9876f2b6264c42b4fb9e82a9d1417
  | 7, 3 => 0x5c13b8715bf9ce315bb1c78d5bac8a5f5b5bdba75b2f385c5a6816945a5ddc5a5a51b0685a25d20559b96e7759b50b985945158258a719bf58602403577cac46573d22f156eacb8856b3e7e0569aa5a05627727b55e5b37355d15a345566d9d95525312454e2d8f7549842355476faa3546c810053da5f27533d8a495283bea751bceae651b27c0b5131396850703bbc5022699e4eddeff44e93eef04e50438c4e04f6154cd704a94cc6422d4ca2adc54c83a5fa4b95ee124b55af064af6c6034add0e754aa1671049ac94624966a7df495d7fa1492d72574925344149180ac04910688248ac8947485aadf048471d1647eb8b9b47a1cc1a47524a6846343317
  | 7, 4 => 0x750cc31e746f70fc742d5f6d73df3df27352e457722f1a6070dfdc7e708c04e070833a4e706079157050e3036fb786d66f61bd9c6eddba5a6e81ef256e290c286dbdcfcb6cdea6076cb680176c27a52b6b828e3b6b7f01cc6aeacc3e6a40920269840b4f6841a67f67828600673ef015672a9d2f65fb578f65a550f965371b5d64e4a61b64d2b61a63e0daa363a10d956370652b6368653462d50a1d62d1bbfe626fbeda61b2090b6143415060fd27c860ad96c660156c6f6008f1465fc5e48b5fc444005f57bf115f4c0a025f2c42f95f153dc55f0aed525ef28c9d5eedaccc5e849fe05d81b6995d6411ef5d448e255d1cf2565cecb17c5cb26b3c5ca274f6
  | 7, 5 => 0x8e8f709d8da787ef8da15e9c8d906a3a8cf58be18cd964bb8b7232308a6a40068a11c34589e3b78289b5f81089187f718824f98287f899fc87f5ddf0875bae1686d2dcde86a577988698f625868e90528676c0da861c2e0f860a47fc85325e86852758b6850bba1984931988847892e48470dbc08422344c841c76e083fff40483fc51d982af60f181c22b928150ff198146080f8114bdd5800163fe7ffcc4f07feaedc87f16c98d7f0181c57ed72b9e7e82ca047e1641fe7d0d2faf7c4788747b2df68d7b2246947b205a2c7acfe91f79d4591d7984b056796f777577d9ce0077cacf207713c9a17708dc6a76e2be9a768628ac76547652758fe13d758401bd
  | 7, 6 => 0xac916bceac013418ab8d39dcaa95e791aa59f037aa1d5a1ca9ff5d3ea8cdcb30a8be96eda8b851efa890d603a877353fa84c7657a8375a8ea7732e94a6b6a45ca6971700a5df2d46a4e4364da4a0d751a460e4d3a3d1e73ea3580502a2d4b0bba29eaac9a11191f4a0451ab5a033a1ce9ff2851e9f93ba689ee8402f9e40d3f99d693aad9d3b690a9d0baa739c5cfa4a9c2759889b875ffd9b0e5f319a63a1d99a3d755e9a018e7999f0740999664168993a6305991dcefd9845fb43980233ce979656a2970f0a4797033c9d96c78a5796c3850396a2bc8f93dbdd1893a2a96793745b2a932af30192ee6171915d62e3909417779079741d8fe80ac78edb3c37
  | 7, 7 => 0xc2ad4645c24e5a2fc1e6d52bc1dcdf04c0e8fbcac0c02312c0659019c05b82abc03691f8bffdfc29bfce775cbfa908e1bf87a256bf7ad17dbf55d6cbbe32d5b9be31eb63bdd2b3b4bda6d551bd816734bd67066dbc7c18cebbd88bbfbb9b624dbae60d6cbae25455bace1b3bb96e7122b9279b05b89a4bd5b78a7264b777c4cfb75b6273b745e89db73af671b72f2cf1b71603e4b6bf8d3bb6a4277fb6960dfbb5f12616b5c738d6b5a4d64fb574d8fab530286ab33107d2b316b22cb30d6536b2c32d25b2a1d77eb28d8c63b1bad7c1b0e010e0afa095e0af48b1b9af2f0684af18598aaed6b252aec2a81daeb14435ae457934acf5c393ace5c93aacc4bd5c
  | 7, 8 => 0xdc2f9540dc203b73db640746db424db0db126aabdb028047daeafa2fdae8fa02dac79d07da0dad99d8c49050d6cee20ad69cffafd685be2cd62b2b33d613055dd5fe0f03d5dd649bd49d8724d4550fcad40d082cd3984e2ad2f06e18d2abcf64d25ed2d9d1b7081dd16579d2d15ac8aad14c61b5cfb91ec9cf007eb0ceb9b6ddce6bcf8ace46616dcdd8a037cdc1954ecd955fcccd745317cd58b47acd3d5fe9ccf611f9ccab5ddbcc32499bcbedf5bbcb82671bcb03894cca6f4a3bc9f72772c9f7080bc96dabebc8c84686c861f688c853277dc5c6048cc5ba0898c56630fac55a2a10c553f016c506b13dc4204b19c40f28ddc3f6020bc396eaf4c36abd8d
  | 7, 9 => 0xf2523cd0f25056e8f22adedaf2132242f1e5d68df1b5788ff1116d86f0e53804f0c4f469f0af8180f05a6807f022ec49effff156ef47096bee9f484bee667abeee630395ee587d50ee4601d1ee0f2c2aedc8dd90ec9982bdec3446d8ebadf43beb9028f0eb7388ebeb1eb0d8ea27aeb4ea267ae4ea03bca9ea010cc7e9d2a346e9a62eb9e8bdf12de8b96856e89b55bce8975068e88cbd65e79e3c28e618b202e5ef4e3ee4d20265e40ffb4ae3e75bade3b56851e3873068e35afae6e2989782e2925dbae270f368e1e899f6e123dac1e07e1902e0183b01dfc27458dfb0ad65df3f092bdedefa8adebad3e1dd85be9cdd23eededd23b78ddc8abbcedc3ecb7b
  | 7, 10 => 0xff7013abfee3085cfee120e7fed42663fed01455fec8e3d7fe9888c1fe172c6afde20363fdb3b671fc792c06fc558119fc50582dfc38c45cfb762a92fb4c067bfb48ea22fb44f4a7fa979d7ffa4d8e88f884a177f87651b8f7aedcd5f7ae3510f78595cbf766e720f75ce064f66e5f27f65c70c6f5ef30d3f4f981c9f494334ef43e127df40fc289f3e928d1
  | 8, 0 => 0x1bfa5e071baf34d31b3c369e1b2c93f61afe2ed51aea0a4d1a8a871e1a69146e1a19358c1a017ca4194af0fa19056fde18d249fc17f479d317beeb921795e89716a9a7d6168f19c1166637bb165c07191634e8be137a925a13741cbf11aa665d1134d98b1133706110fb98ac100673930fd78a7a0f3fa5900e5a47ce0e24f7b50e0fad290e0eabe20dd52f760d7d6c860d0d0f390cd5cba30c7be21b0c773f860c5d09e50c0d30c80bfe0a830b006cfe0a7b81a90a39349c09de22d109cffd8208f35af2089092cb078c2302072f7f9a069910f8068a02260335e21d029f3d0302073845018e46f8011ae94c00e490f200e40cbc00e34df100cfb35b0028e6e6
  | 8, 1 => 0x3842a06a375cae6736b8da2f367490733665029135ca05f6351f28e7351a71ab34fa3e95340a2dc333af252d3380ffa7330faf92329b60fb326090e2321af59831e4c1ee31cd2cc2316461b0315793512ecb0af82e5ad0f42e4d59812de250752dbc729b2dba14ed2d9095e52c54b4db2c1b908a2b7606152b6edaf12b61d0852adb030f2a7f57d22a4383fa29d9da5e29c14690298a64c928c7ba932770017726bb1858263c19f425050bbd24582c842433e4f423c8f7f1237cdf75224ab559223364cd20fe59dd20d53b2f209f67772073dbac1fbbfa2b1f598dcd1f3737ef1f233dd11eb998df1d6cc1251d48f2521cf51ab41cb620801c4f9d401bff427b
  | 8, 2 => 0x52d9dbb352c743405288adbf52307e335184b15050a5f51e4fb656414fa6d10e4f47666b4f3dc68f4eca5aec4eaf31d84d654bd94d625a1e4d3988b54d1f0d0a4c197ce34b8bd0864999d4f84974c04748c49ed048812873485d335648262bfc47e83f4847aa8650479eb2bf4729fcca4719203d46710d20462a81b743ef3faf43007ac442a966054273a13c4210a9cf41ee016441bedf38416b83fa41579f7d41533fe140fbaa5140cb005240c7e707404f1c0b3ff68f7c3f3c68383ef803273e8e344a3e70b6583d421e443cecc7523c82caf53c5548163c1a0eb13b6409d33b44520b3b20111c3ac2405439def1f93958a0f3394fb8b438e1339038ce8fc0
  | 8, 3 => 0x6990f250696c7d4d68cac957687be4eb686b79bd67fe436467c38335670c27f9668492776673a3f3661c891c65bf9eef65a3f96a658d4dec657e3cb1653f8376650d018564fe0ced648b31c763e0daa363457f72632cf89862e4a82462c0d36d61aab76f606bdc575ffebdc45faa0f485f42f66a5f41db0e5f2c42f95ef6a2375ec4e5225e76f40d5e46c38d5e10b92b5dfdfb1f5d9313835d16d8ca5ce185ba5c09abb45b642e405b5f44915b0a368f5ac0cf515abc8ed058d9d41758afec95586cdc5d5863acf85852fa17582b812f56fefd6556bd2aed56bc14ea5671f21655b0691a54faa4b654c439e754b439e8547a381d545cd59953064a7252da9470
  | 8, 4 => 0x7e439ce07e29b6107df89e587dc3de7e7d6c23487cd1c3137c5139427c493b477c29ac4f7be224367be06ce07ba151157b6994847b36ec387a915ed17a73dcc57a72d5957a55ec897a2aab22789c2ad6781b5a2d77cb535677a9b5ef775fe21d76f5200b765248257610422375835276757993917506df3b74a1af3c74a06e04748f851c7433b9e77432ac4a741e585273f1f2d173d6544573ce2ab673c806ee72b23c1772973ea3726fb1a871a5fb01716e180b712eded3706ee5426ffad12e6ff842d26fdeeb236f96aa0c6f3bee466efb5b9c6deb298d6ddf9bf86d2938e66ce1db266ccea5ed6c7230226c2af9786c21c35c6bdfc9916bd100ab6b6945db
  | 8, 5 => 0x924c0e449247594f92271bc3920cf37f913ca0a8913b183990ca03d59073265d904481bd8fd5b8278fac9e2b8f2bc7448e6174548e51afca8e2a5d028e158a828d8d8c8c8d7d2b808d4cfa1f8cf9d90f8cbc55858bfe1f158bf8ef468bd5dd3d8af699a08af104c38abc432d8a80765f8a5c00318a31c0758a1e349e896c6154891d8b7388f3d1a288895147884553b487d44ae6878bfb77874219ae873abcfc86ca8c4986ae66318679d8ee863e8dca85d3cf878584a56f85618e778552cf1784515c628379858d8335bccb8319792382912c538245fc6c81825f16817a4a498160916380bf2f2980761e008059a252802e66107fd0a08c7ebd698d7e66cd0b
  | 8, 6 => 0xaae6729eaaab0016aa8f5ebaaa7a4ec3a8b166afa87d0737a86d7689a850758ba8249728a7da70eca7d6ccb2a707e295a693bdeea6132c8fa5e1048ba5bb94fba595d4a4a4219285a2dc573ea23a47c4a1f93924a1d9244aa1798e48a1227608a02f27be9ff6a0259fdffdca9ea809f79e7fde839e5286c59e3da5289ddc40279dbed3489d99e6009d5b548d9d36e4da9cc887c49c2db8489b27299199f3538199e605dd99601a5b99563c29995474299953801d98a02c33988a940b9856c76d973ed5bb973ed327971b78fa971576b396d0746a96bfd52d961097e395f6170295cf9faa95beaa369575775e93ef512a93bd7363936e5d7d92e93b1e92b76c1d
  | 8, 7 => 0xc01f313fbffa6377bf932072bf45b7d7bf203be4bf043721be3cff8dbe33af47bd343ab3bcfc50b1bceb6dddbcd86f7ebccc0212bc7ca9c1bc61b383bc493651bc25a7b5bc234ea6baf6b536bac7e909ba7e2584ba5dd02cba0fad65ba0d321fb9797ea2b94a71c2b917cd8fb91526ddb8e99161b8d96746b8c5c946b7f3667ab6e81122b64c94f2b6074455b5c96880b54ee1f2b5416367b428e0a8b4125d4eb3a73663b36f1e86b2fefee4b2f97e81b2eae545b295fdaab2840b19b1c03c6db1b9b89caedf1bd4aec60e88ae42d19aae0204a9ad5b52d7ad2b887facf5c393ac905a35ac857047ac0707d9ac03c689aba72f48ab8dad2dab8343f3ab24231e
  | 8, 8 => 0xd76b586dd7575791d744e4e4d5785759d56e1b5dd4f48d21d4a43cbbd422d79ed3261dd9d30a7f3cd303e22ad2ef6187d2ef3c3dd18f0176d170931fd134612bd12c1989cf7e006acf539ec1cf2bfc21cee4c0d7ce88a557cd12eb77cbf8a2e1cb82b72ccb56f0a8cb4cccc0cb22ca65caff024acaea6e3dcad798a1cacc134fcaada87dca5fb61aca247a61ca0f6bfbc9a9074bc93813c2c88e04d1c8056c20c7b2b977c6961c3bc665ab70c65c11b6c610d8dfc5d12534c57e8c6bc51ebd74c50159e2c4c3a943c4724e40c42f1e97c401c7bcc3fbbc62c3b68ee5c3951c46c31a71ffc28895cfc2838668c2797b39c2054b3fc1c7c6d9c1a17268c1162fb5
  | 8, 9 => 0xf08bbb4af023cf4bef602a22ef56e089ef463ff4ee5c5056edc89cd9ed77f201ec02065ceb9a0147eb6e52dfeb6b4fc6ea7dd9e1ea6b2033ea52f08fe9b49d18e98d012ee98519f3e90c618ae7919837e7489cb8e7484ecae6dd75bfe6c9add1e6c5ad87e682d354e5ca1755e5b9d19ce5439b84e4ee52bee37423f2e25122e0e1f929c0e1daa23be18cd7c5e144e1cae0ad28e6e04b7191e02ff8c6dffc3c88dff6d8e6dfdc66f4dfb3e33cdf995cf2df632782df3590d5df3041e7def13f23deea97d0dd4e61d9dcdb46dbdcae7700dc3c4b8bdc11c6f9dbe4cf51db9620ccdb8f2f5ddb22e5a3d9ce1a0cd9b0c9aad980a4dad8a178c2d886ad6cd85ec19b
  | 8, 10 => 0xff42f187ff350b83fe2600bafdae81a5fcfd74c7fcd07d12fc481500fbd7cab9fba678c4fb615ed6fb443382fad91c3efa8ae9a3fa3b72c5f7e6f7f4f7e43a7df7cc7253f7705476f6ba45b7f6b1a46cf5fca222f5d284e5f5cfbdb3f589f083f4e5aef1f3efffe7f2d80fa1f2cdd8a2f29f9c74f29d48ebf27bd459f2721ab8f1585dc2f11ca230f110d2ecf0f52b22f0cb414af0c94cbff0c136c1
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47e0183b01dec9a6b6ddcd7784cd087d4bcbc2a3a1c56e85b2c45d8fa7c2f82f95be137c31b398956eb2f317faad4d2290aa179779a4c8726fa31aba4085e9baae7be7163e63e0daa34d8b8bdc4328eb013f2081f1343d60ba2efa42272a92cbe4227957f71467593812859ef0120d0f3e0a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5c60514300
  | 6, 0 => 0x49152000000c8a10046115154c06308a8aa6031845455301000808a10000180454800000522a4000062115200002280110000184454802308a8aa60200605142008c22a2a980c6115154c0400000000000045514200
  | 7, 0 => 0x18018c454804006a1aa4020000901200002320a10080180454804000000000800350d5201002322a900800122008040082a084000001816200000000000000108424800008c9a84020021484200003088090000000000000008a900402000640a201000000000100000000008000000000a00164d4201000000000280000000008008a8144000000000008000aa0110080054154800008aa28402000480a200
  | 7, 1 => 0x142a90080000000000004c0044020000000005000000000100188404804000000000600000000030000000002000000000080000000006000640a20100000000020009425480400c4202402000380220100014071008000000000c000000000a00460552010003205100801804248040000000008000000000300014071008018045480400000000040046055201000000000180059050804000d1004020001816200
  | 7, 2 => 0x200115450804000000000800164142010023203100001192508000084a10402000000000500000000028000e00880400c022a400000000000300000000018018840480400090044020042508201000000000100184454800000901440200421092000001c2a9008010040480400000000060045416200003008a9000000e15480400649904020045514201000b20a1008000000001000c022a4020004816200
  | 7, 3 => 0x1b24a10000059350804000000000a0032480201000b20910080012018800006098040200164d4201003108a90000000000010000000000800401012000002c011008000000000c000502c40200000000000022a8a10000000000014008a880400004641420000024201000000a05880400090aa4020026002201002324a10000000000010000000000a0045514200002020510000000000014008020240200600c9201
  | 7, 4 => 0x2020b10000059250804000901c40200420802010002c0110000085210800002c928402000480e201000000000000058008800002c82440200600852000001440100800000000000000000000000481620000212011000005505880400409004000000000004003006a9008000000001400c022a4020015055200000000000000055058804000902c400000485520100130011008000000000c00c020a4000000000005
  | 7, 5 => 0x8a0800001a2008040000000000000388020100014011000001935080400808804000000000002001300110080000000010008020240000454552010018260100800190288040000000006000380220100000000028010c43480400828044000042080201000aa401008000000001400090aa4020000000007000240510080000000010008621a4020021440200000b28a10080100404804008aa28402004540a201
  | 7, 6 => 0x20a0510000000000000000a02a4020016514201003004a90080188454804004c9a8402000640620000000000008000000001000000000100000000004003108a90080119050800000b0044020000000005000000000280012058804008a8aa4020002816200003008290000180454800004090040200324802010001c0b1008001405480400000000020004816201000b28a100800c9320804008a8aa402004240a200
  | 7, 7 => 0x3188a90080109058800000000000a0020480200000000000280115048804000000000600068552010002c401008001600880000c622a4020000000004002320a1008018025480400000000060005015200002326a10080119050804008a80c400000388020100032031000000000001c000910040200018122000001c0110080119350804000ca28402000000000200232201000001600880400802024000045514200
  | 7, 8 => 0x19264100800851008000000000000001641220100300849008001945080000000000060000000005000000000000094254804000000000400000000040010a011000000000000c000000000600204802010000000002000942548040000228200000001610000032051008000000001000c00aa4000042080201000b00110000000000008002c9284000060109201000328a1008000a008804000c9a84020062115201
  | 7, 9 => 0x20a2010000000000008000ca2840200204802010001407100800000000100005004400000281620000000000010000000000c0000000008006009520100000000010005500880400050aa40200264d4201002082010000000000014000b0804000002855201000324a10000000000004000b0044020003816201002122010000014054804008282c40000324c8201000320510080059048804000500440200064d4201
  | 7, 10 => 0x280a900000411008000000000000000381620100000000020000000001000000000080006514201000b209100800000000000000000000000000000400210401008000a100800000000000600064d4201000000000200180454804008a82440000064062000000000002000c9200804000000000600001151000001c40100800850288000000000006000000000000000000028008521080000000000080001901200
  | 7, 11 => 0x40011545080400609804020005880201000342a9008008505880000c00aa40000028022010002401100800592508000009014402000281620100014071008000000000c0000000006000480a2010022a8a1008001600880000000000040000000005000b20a1008000000000c000000000a0040101201000000000180016200804000000000a0045514201000342a90080000000010002c8284020000000006
  | 7, 12 => 0x200000000008000502c4000005802200000aa01100800000000180003212400002144020000208201000000000000c008082440000028802010000c01100000590488040000000000000649420000000000028001902880400000000080032480201000b2091008000a200804000b080400001540220100102401008000000000c00090aa4020003855201000242a90080098008804000ca284000003880201
  | 7, 13 => 0x24071008000000000000000000040002840200000aa01100800942548000005004402000000000000000000020011815480400000000080006880201000000000000085100800000000000800000000020020a0310000019018800000000000400058802010031080900800d435480400000000080003802201000aa40100800160088000060980402004605520100034401008001902880400000000080001816200
  | 7, 14 => 0x24011008000000000800000000080000000005000000908000099350804000c8144020002816201000280a9008000000000000000000040000012100000b28a1008018440480000c01924020016412201000140b1000000000001400070aa4020000000004000000000000006028800000000000a0010440200000000000200012008804000d0804000042508201001926410080000048400000002c200000640a201
  | 7, 15 => 0x240b1000000000000800c010a4000006514201003006a9008000e154804000501c4020005840200000000000200000000014002a82c4020000000003000344010080109048800000000000600264d420100000000020001220080400090044000041504200003004a90080180354804004c9a840200600c9201000b26a100800d435480400000000060000000003000000000400016008804002ca284020002816200
  | 7, 16 => 0x240110080109420804002c928402000480e20100000000010000000000c002a9004020001816200000000000200184404800008410040200018852000022a011008010504880000609804020000000002000326a1008018035480400c422a4020000000005000aa0b1008000000001400030044000001816200000000000180059250804000000000a0002880201003188a90080188404804008a8aa40200164d4201
  | 7, 17 => 0x6028800000000000800068402000000000002000120588040000000008004210920000024201000011515480400000000040000000002001284a90000055058804000502c4020005840200003188a90080055200804008621a4020000012100000240510000000000014000308040000600c920100032031000000000000c00050aa4020003816201000000000280180254800000702c4020000000004
  | 7, 18 => 0x2320a1008000000001400c222a4000000000005000000908000012200804008c9a84020000000003000000000200012038804002a9004020000000005000144010080012058804000000000600000000040022a2a90080000000010008a81c4020020480201003006a9008000000000000000000080061101200003108a9008000005840000000000080000000000003004a9008011905080000071004020000000004
  | 7, 19 => 0x2302a90080016200804008c82840200250952010000c0b1000001a154804000910040200000000050022a2a90080000000014000910a40000464d420100300849008000035040400000000040060085200000000000100000000008002c92840200611152000000000001800120288040000000008004310d20100000000028011500880000c802c40000000000040002401100001151548040082a084000004816200
  | 7, 20 => 0x3108a9008018041480000649004020006406200001b24a100000000000000000000000000000000300000000028000000000000c012a400000000000400300649008000000001000c422a4000004816201000000000100180424804008c82840000028022010022a0b1008000000000c00c022a4020004840200002324a1000005904880400c422a4000063115201000000000200000000000000d0aa4020000000005
  | 7, 21 => 0x610080000050aa4020016412201
  | 8, 0 => 0x840808000000001000000000000000081100000000508080000204404000002c200000001610100000428800000000000000000242000000115101000004088080000008400000010820000000401000000001080800000000000000100200000000a100000000108080000028400000000000600000021000000009080000000084040000024200000000000400000070808000000001000001802020000002101
  | 8, 1 => 0x108080000200404000000000600000c110100000010800000000001000000000060000012101000004a080800002004040000000004000000a10000000608808000003840400001282020000000000000000b0808000003840400000000080000000001000006a88080000054404000002c200000000a100000000b080000000000000000000004000001210000000808800000000000000000802000000016101
  | 8, 2 => 0xa88080000100400000002a2000000040100000008008080000000010000000c2000000016100000008a88000000320404000012a200000000a10100000400808000000000800000000000000015100000000b080000001004000000000006000000a100000008a08000000028404000001c202000008010100000000010000035440400000000060000002100000000b08000000000014000002c2000000015101
  | 8, 3 => 0x2a8808000000001000000042000000000004000000b08000000354404000002c202000004010000000200800000000000c00000142000000016101000000a88080000424404000001c202000000210100000000008000000001000000142000000000002000000b080000000184000000004200000000000300000000020000005840400000aa202000001610100000800808000030440400000000020000016101
  | 8, 4 => 0x100000200404000000000a0000109100000000000180000000004000020a2000000000001000000908080000018400000002c202000000000400000400808000000000800000000020000000004000000000180000058404000001420000000000000000000001000001004000000000004000010c1010000040080800004244040000102200000008010100000000010000004840400000042000000012101
  | 8, 5 => 0x508000000048400000000c2000000109101000004a8800000000001000000042020000095101000000508000000008404000002a200000010c1010000000000800000000080000014202000000a10000000208800000002840400000042000000016100000000908080000038404000000000600000161010000000001000000084040000024200000001610000000030800000000000000002182020000040100
  | 8, 6 => 0x8088080000154400000002c202000000e1010000000001000000000100000014202000001410100000030800000001840000001922020000115101000008a0808000002840400000000040000115101000000108000000048404000000000800000951010000020080000003004040000000006000005510100000400808000042040000000aa2020000040100000000000280000050404000000000800000c9101
  | 8, 7 => 0x8a080000000000080000000002000000000400000050808000003840400000042020000000005000000308000000000010000001c202000010c101000000708080000200400000001c2020000000002000000b0800000000000400002102020000000000000008a08080000050400000002c200000000000400000428800000000001400000000060000002101000008208000000300404000002c2000000055101
  | 8, 8 => 0x10808000002840400000000060000012100000000a080800000584040000000008000000a101000006a08080000100400000019220200000121010000001080000000000040000080200000000000400000090808000000001000001902020000095101000000000280000414400000000c2000000055101000000000100000028404000000000200000021000000000002800000000140000100202000000a101
  | 8, 9 => 0x2a8800000003840400000000080000016101000002a8808000000000c00000042000000000002000000000280000058404000000000a0000000001000000b08080000350404000002c200000000000100000000028000045040400000242020000016100000006408080000000010000021a2020000000002000000908000000300404000001c202000000000400000030800000000000800000aa2020000000002
  | 8, 10 => 0x4088080000200404000000c20000001081010000005080000000000000000202202000000a10100000010800000003840400002122000000006100000006a880800000000100000000004000000000400000000020000035440400000000060000015101000000508000000000008000012820000001081000000040080800000544040000024200000000210000000868808000004840000002022020000084100
  | 8, 11 => 0x90800000035040400000000060000080100000006a0808000004840400002102020000055101000000b08000000048404000002820000000c8101000000000200000000004000010a20000001151010000080880000004004040000000008000000a100000000000200000000004000020a2000000016101000002a880000000484000000004202000000000100000000020000000000c00000000060000080101
  | 8, 12 => 0x70808000005840000000142020000081101000000a080800000000000000000006000009510000000090800000020040400000000060000002101000000000180000048404000000c2000000016100000000000180000434404000021a202000010410000000000020000002840000002282000000000002000000000000000000008000000000400000161010000042880000002504000000000000000000a100
  | 8, 13 => 0x42080000000484000000000002000009410100000000028000005840000000242020000080101000000108000000420404000000000a0000101100000002a8808000004840400000802000000081101000000000280000018400000019220200001091010000003080000000084040000100202000000e10100000000010000000001400002122020000000000000000000180000404404000000000a0000054100
  | 8, 14 => 0xb080800000504000000080200000010c101000000000080000000004000000000a00000c110100000090808000043040400001282020000109100000000508080000454400000000000a000000210100000000018000040040000000000020000000000000004a08000000000010000000000800000121000000003080000000584000000082200000000000500000090808000030440400000000040000040100
  | 8, 15 => 0x648808000002840400000000000000095101000000000200000000014000000000a000004010000000010808000000000c000012a202000000a101000004088080000400404000001c2020000000003000002a8808000015440400000142020000000002000000508080000204400000008020000001011000000005080000001504000000004202000000e10100000010808000000000000000000080000095101
  | 8, 16 => 0x1800004504040000000002000009410100000000018000000000c00000242000000114101000000000000000000010000002420000000c0101000002a8808000000000c000021220000000000030000080080800004544040000100202000005510100000600808000005040400000aa2020000104100000000108000000000000000000000800000c9101000000b0808000004840400000282020000000003
  | 8, 17 => 0x308000000048404000020a2000000000002000000908000000454404000000420000000551010000000002800002004040000014202000000000500000000018000021440000000000020000114101000000b080800000384040000000008000000000500000090800000000000800000000000000000000000000000180000000004000020020000000c110100000000028000002840400000000000000000003
  | 8, 18 => 0x108080000100400000000000a000001210100000808800000000840400000000040000016100000006a08080000000008000001c20200000000030000009080800003204040000210200000000000400000090808000000000000001902020000006100000002a88080000400404000010020200000000020000040080800000284000000000002000001610100000050800000000000400000822000000000000
  | 8, 19 => 0x20000000840000000282000000012101000000b08000000404404000001c202000000a101000008088080000018400000001c202000011510100000010808000000001000000000080000000002000000000100000000014000000000400000061000000086880800000084000000102200000001210100000000020000000000000000a82000000000005000000b08080000434404000000000600000d4101
  | 8, 20 => 0x908000000250404000022a2020000002100000000000000000000000000022a20000000121000000084080800004004000000024202000000000200000070808000002840400001aa2020000000000000008408080000454400000022a2020000109101000004008080000200404000000000000000000040000001080800000000140000000000000000000400000400808000000000400000042000000016101
  | 8, 21 => 0x2840000000aa202000000000000000050800000045440000000802000000006100
  | 9, 0 => 0x2000000000000000000008000000000000000000000000000001000000000000000000004000000000200000000000000000000000000000000000000002000000000000000000008000000000400000000000000000001000000000000000000004000000000000000000000000000000000000000000000000002000000000100000000008000000000400000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 6 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 8 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 336 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 326 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 326 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282365732516023996968835360602718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111102__k11_aux

theorem PEqualNP.Outside.V_meta_111102__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516023996968835360602718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516023996968835360602718208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111102__k11_aux.upper, PEqualNP.Outside.V_meta_111102__k11_aux.lower⟩
