import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105498__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000fff0000000000000fffffffff000f000fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfca0fc00fca0fc00eca00000eca00000fca0fc00fca0fc00eca00000eca00000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a0f000fff00000a0a00000fffffffff0a0f000fff00000a0a00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffc00fc00fff00000cc000000fffffffffc00fc00fff00000cc000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffca0fc00fff00000eca00000fffffffffca0fc00fff00000eca00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (24, 56), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 68, 68, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 52, 56, 60, 92, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 96, 76, 100, 76, 104, 112, 92, 116, 92, 120]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [96878091067468]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fe0f8380f6303c74c619b7ff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15affeef83aaf6b4bc75ce39b7ffcab1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (10, 26), (10, 74), (11, 27), (11, 75), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 21), (18, 26), (19, 23), (19, 27), (20, 21), (22, 23), (22, 30), (24, 26), (25, 27), (25, 29), (28, 29), (28, 30), (28, 92), (66, 74), (67, 75), (68, 76), (69, 77), (69, 85), (70, 78), (71, 79), (71, 87), (72, 74), (72, 76), (73, 75), (73, 77), (81, 85), (82, 90), (83, 87), (83, 91), (84, 85), (84, 92), (86, 87), (86, 94), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 20, 22, 22, 24, 25, 25, 28, 28, 28, 66, 67, 68, 69, 69, 70, 71, 71, 72, 72, 73, 73, 81, 82, 83, 83, 84, 84, 86, 86, 88, 88, 89, 89]
def r2sG : List Nat := [21, 23, 26, 74, 27, 75, 76, 29, 77, 30, 78, 31, 79, 21, 26, 23, 27, 21, 23, 30, 26, 27, 29, 29, 30, 92, 74, 75, 76, 77, 85, 78, 79, 87, 74, 76, 75, 77, 85, 90, 87, 91, 85, 92, 87, 94, 90, 92, 91, 93]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [97921434131018]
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
  | 0, 0 => 0xfff000fff8003c03c03f01ffc0f00fce387f0c33838c0dde3ec0dcda186e6cffffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff090fffaa5feabdbff95ffcaf5afcf3aff0d73978d3dde3ec5dcda39ee6cffffffe001568
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 21), (12, 76), (13, 29), (13, 77), (17, 21), (20, 21), (20, 52), (24, 56), (25, 29), (25, 57), (28, 29), (28, 60), (28, 92), (32, 96), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (80, 112), (81, 85), (81, 113), (84, 85), (84, 92), (84, 116), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [5, 12, 13, 13, 17, 20, 20, 24, 25, 25, 28, 28, 28, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 48, 49, 49, 49, 64, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 80, 81, 81, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [21, 76, 29, 77, 21, 21, 52, 56, 29, 57, 29, 60, 92, 96, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 52, 56, 112, 53, 57, 113, 96, 97, 76, 100, 77, 85, 101, 76, 104, 77, 105, 112, 85, 113, 85, 92, 116, 92, 120, 93, 121]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [98050633916492, 98050967429176, 53996751951156, 76060050601056, 52966699373880, 53984606576696, 92570924703796, 44358896989280, 49671717590368, 31169401151564, 76060401623116]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 12
  | 6 => 87
  | 7 => 40
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc367617ede32212d2d03a97c897d527b04a177e901ae0277876f3256e99d7ee6e17243b699628f64a2bc14313b3bce9
  | 6, 0 => 0xae2f43c7ab927ca7ab643628a5bd370ba455e3d3a418ba4da38004c09ff5a5989d952cbd959baac094ba4b7f9444cde99245cfde8c700fe18b63455085f13fbb8562927681c1113881aa9b917df7bdbe7d69107976eb40fe73bf584e7330ab09731587a7721698876fd08d8f6f59a2026b6a8dd4663b838f5b719aa55ae2ed605a72ab8556afb06e554b3152550da7c4458b199e44bcb20b3cc3300e3c5dacc63beb15943b42634e3ab3b60934ca3c1f345f24ad34311f753178ef1d30e16dc22c07dfb32acebefe25160730230fc90722abcf352253daa81b4021d01a3d0cf51835ab3a1818d50e1568abc812cda1630aa630da06a8ad4205e6eda104958a0f
  | 6, 1 => 0xfeaf2b45fa0dd59ef67356c6f56a379cefff03b6e666f252e269e89ce04a872ddc29082cdad52ea2d7ca5fdad61221bdcf57856ece189fc0cc8fa5d9c897d527bdc46414bcc574f4bbf9d0d5b5cae217b4cbf2f7b3e63dffb1657212
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eab927ca7aa938d87a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85d899d495588ceb150560ced4962669d459f7b62328aca9e3012a4f72b929a811a9e14f319fc30e913fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc4444cccc0000cccc4444cccf3333333000000003333333300000000cccc000080800000cccc0000808000033333333000000003333000000000000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030888800008888000088880000888800033333333333333330000000000000000
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cf33300002222000033330000222200000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3300000333000003330000033300000c000c000c000c000c000c000c000c0033000000330000003300000033000000c0c0c000c0c0c000c0c0c000c0c0c0022222222222222222222222222222222
  | 0, 2 => 0xcccc0000cccc0000cccc0000cccc00030303030000000003030303000000000cc00c000cc00c000cc00c000cc00c0030300000303000003030000030300000cccccccc88880000cccccccc88880003333000000000000333300000000000000000000cccccccc00000000cccccccc0000000000000003333333333333333
  | 0, 3 => 0xccccccccc0c0c0c000000000000000011111111111111111111111111111111cccccccccccc0000cccc0000cccc00033333333300030003333333330003000cccccc00cccccc00cccc0000cccc000000033330000333300003333000033338888cccc8888cccc8888cccc8888cccf3333333303030303333333330303030
  | 0, 4 => 0xcccccccc0000000000000000000000033303330330033003330333033003300ccccccccccccccccc0c0c0c0c0c0c0c30303030303030300000000000000000cccccccc88888888cccccccc8888888b3003300300030003300330030003000cccccccccccccccccc00cc00cc00cc033003300330033000000000000000000
  | 0, 5 => 0x88888888000000008888888b3333333222222222222222222222222cc00cc00cc00cc00cc000000cc0000033333030333330303333303033333030cccccccccc00cc0000000000000000033303330333033303330333033303330cccccccc80808080cccccccc808080833333333333333333333333300000000
  | 0, 6 => 0xcccccccccc00cc00cccccccccc00cc033003300000000003300330000000000ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c30303030202020203030303020202020cccccccccccc0000cccccccccccc00020202020202020202020202020202020cccc0000c0c00000cccc0000c0c000023232323232323232323232323232323
  | 0, 7 => 0xcc88cc88cc88cc88888888888888888b3333333330033003300330033003300404040404040404040404040404040433003300330033003300330000000000c8c8c8c888888888c8c8c8c88888888b0303030303030303030000030300000cccccccccccccccccccc0000cccc00000000000111111110000000011111111
  | 0, 8 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3223322222222223322332222222222444400004444000044440000444400033333333000000003300330000000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c33330000333300000000000000000000cccc888888888888cccc88888888888b3333300333333003333330033333300
  | 0, 9 => 0x33223322332233223322332233223322cccc8888cccc8888cccc8888cccc888b3333333333333332222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc54a0800a4c90304014703044402861c0c1005201870304a187021e01430e06340286182c40050c2848800a181820e0143050608028406080805
  | 6, 0, 0 => 0xa0b8304213b000c5d302100180062e0d28848c011862e0c68060018ba2042003000c5d082108180062e0c1083ec008062e0c11e60018e83042003000c0c11934018e062e0c10800e0031b06084006004c317060803000c0c101340180062e0c11900c00c1706584006
  | 6, 0, 1 => 0x18b83643403000cc4182100180062e3818200c011861c0c10060018b8304c003000c0c11e340180170608f1100c00b83044578060018b8304b803000c5c40d1e0180230c5c10f00c003175a0840060019603282003000c5c18210ad80062ea858800c014862e0c1006
  | 6, 0, 2 => 0x8c303046803006e5db02100180062ed418800c00b8310348806008cb83044403000c5c182680180062e0c40d00c011862e0c1006004031704207b000c5c1321e018017080c10800c00317062440060018b95042003006648182100180100c5c1881ac008230c5c1826
  | 6, 0, 3 => 0x18b8304f403002018b83042180062ef010800c0030e060840060018b83023403000c30182100180062e0dd8200c0031706e8400600181081e6803002e0840f22018006240c10100c00339060808060040317060993000c5c182700180062e0840f00c003031034d006
  | 6, 0, 4 => 0xc108344403002018b83040580062e0e18800c00339060844260018182106803000d04b8304018017060841100c0034014084006000030e06080280201818210698006060991a00c00317040478060040b8304208b002e0c132220180062e0c13f00c003177c084006
  | 6, 0, 5 => 0x2e0c101220180062e08f0f00c003178c0c10060018b83603403000c5c1828a018317071010800e0031706786806
  | 7, 0, 0 => 0x8c317060803180c5c1821001c31706084004ee18baa060840070c5c182106803862e0c1161001d4062e0c10800e8c317060840070c5c182100213862e0c1080081c0062e0c11e00c18b836c0840070c5c182282003862e0e3821001c317060858800edc31706084007
  | 7, 0, 1 => 0xd00b83042003862e0c1081e01c0062e0c10800c18b83042068072018b83042003802018b83042180062e0c13200c18b834a0840070cb0b83042003862e0c1080091c317062810800e00317042078060c5c182104403b30c5c1821001c317060a40800e0031706206806
  | 7, 0, 2 => 0xc5e503042003800c5c18202018317420c10800e1a497060840070c5c90304200386725c1821001c006060841a00c00b8304208806
  | 8, 0, 0 => 0x31706084006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e7ff81ffff3bc00001ffffe000000007e000000000001f8000000f03c001fe07e38380f807879c6fc1800700000c43ffffe00000000
  | 0, 1 => 0xfc3ffe01f81c706001f8000310f1fc1fe1e18e43f800000001fe00000001e00703bc000000001f800e00001e0071bb06ce5c666431d
  | 0, 2 => 0xffc007e0007fc00000007878000f000001e007e383800000001c60c18007ffff8c4000001f8000000fffff800007ffc00001ffffffff
  | 0, 3 => 0xe03e000000000f931a3999bce2ffc007e0007fc000001fffffc0efffc07e0007fc000ffe07ffe00fc1bfff1fff8c7c380f9fffffc6f
  | 0, 4 => 0x3c0f0007ff9f8efffff81e1e71bc380f800000000c1b397ffff8c740000007f81c0efffff81fe07e3bc0f0000000000
  | 0, 5 => 0xc1b39000000c7706ce5c666431df03c0000007e03ff0f9ff879ffff03c0000000003f8ff807ff9fef000387ffff8037fffffffffe000
  | 0, 6 => 0xf03c07fffffe380000007f800000e03e01ffe71bc000e00787800dffc007ffffffc0000e00606000d0e0007e0007183c7fe7fe7e639d
  | 0, 7 => 0xf1bf9719990c77c0f0007f81f8e0e00600606718bc0f0007f80000c1b3971f9f0c74380f800001c60ffffffe0007fc0f931a00001ce2
  | 0, 8 => 0xcfb3f71f9f7dff06ce5c7fe431d3e4000e00073800000007f800000e03e01e1e71bfff00000000000c1b397f9990c77fff01fff81ffe
  | 0, 9 => 0x3c6fe5c7fe5f9ffff397f9997ff7fffffc666431d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x143ef81555c02aa5a97ffffeac0ebc107eaaa3fd6a5a97ffffeac0f43ca25fe07e397a5f84f879d7fc3810708881cd7fffff2555700a
  | 0, 1 => 0xbc35da01f81c7af041faaa8ff5a1681ec1e18a03fa040daaa9ff55414a01e00743bd000092a81f845e95a13e0a75ff0ece5c666473d
  | 0, 2 => 0xffc107eaaa7fd4200904f878840f414a25ea07e397a0404a829d75ebeb5fffffbfd6a5001faaa8ac05695a0000054fc00000daaa8ff5
  | 0, 3 => 0xfffffc9555c028f131a3999b8c2ffeb5fffffffd7f5fbfffffffcefffda7ffea7ffc00fbe0555600ac3bfff1ddd9cfffffffffffffff
  | 0, 4 => 0xa96a5c95558003f0fb8dfff9fcefffffdbf5ff5fd7a5f80505100aebfbdfffffbff7d0f2897f81f8efffffedff5fe3bd0f280550100a
  | 0, 5 => 0x429180000014f7afef7e777673df43ca25fe07e3bff5f9ffaf9ffffd7efc9555c02bfaff8dfff9fffebfbdfffffbff7ffffffffffaca
  | 0, 6 => 0xfd7effffffff3a80a0097f80a80febfe37ffe7ffd2a4f04f878d7dffeb5fffffffd50a4e04606053dffc107eaaa7fd78fee7f67e67bd
  | 0, 7 => 0xf7bfb71dd95cfff5fbfb7fd7f8e1c04602606610bd0f2897f81a8acbb3d73f9f3df57a5f84f879d7ffffffffffffffc5010800001002
  | 0, 8 => 0xdfb7f73f9f7dff8eee5d7fe4fbd3c4000e2226302a5a97b7fd6a80fffffdbf5ff5ffff04120001000ebf397fbbb3ff7fff69fffa9fff
  | 0, 9 => 0x3defedd7fe5fbffff397fbbb7ff7fffffe777773f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5dbd7da04c3e03a50c3c59946bff9652cb71e4c67b598b56babdaa921aa938d87a07f801a96a7afdc7e417bfd7831bc0d6643892353a46f2146e10234328aca9e322547562034d4b70b3484ef0656eec8
  | 7, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 40 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 40 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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

namespace S_126
def pairsG : List (Nat × Nat) := [(10, 26), (10, 74), (12, 76), (14, 30), (14, 78), (18, 26), (20, 52), (22, 30), (22, 54), (24, 26), (24, 56), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 96), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (72, 74), (72, 76), (72, 104), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [10, 10, 12, 14, 14, 18, 20, 22, 22, 24, 24, 28, 28, 28, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 50, 50, 50, 64, 66, 66, 68, 68, 70, 70, 72, 72, 72, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88]
def r2sG : List Nat := [26, 74, 76, 30, 78, 26, 52, 30, 54, 26, 56, 30, 60, 92, 96, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 52, 56, 112, 54, 58, 114, 96, 74, 98, 76, 100, 78, 102, 74, 76, 104, 112, 90, 114, 92, 116, 94, 118, 90, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [31156533354572, 96955066496096, 55346429966388, 92548430050400, 77163858244704, 55097285042232]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d1ade52d5477c76deb4900c2cb129a2baa
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab55540001555400015554000155540002aaaaaaa800000002aaaaaaa8000000055555555555555555555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0x5500550055005500550055005500550000aaaa0000aaaa0000aaaa0000aaaa14141414141414141414141414141416aaaaaaaa22222222aaaaaaaa222222200000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5621c065321b065631a069563206632180675632165432106
  | 7, 0, 0 => 0x5632106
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
  | 0, 0 => 0xfffffffffff003f0003fe000000fffff0003ffffff0003fe0e038003fc0f87c781e00f0f39dc19866e333206efffffc00000000
  | 0, 1 => 0x7f1fff00fc1e0003ff03fff007f87e1ff0f0c62319866fffff06efffffc00003fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d5547fa7ff003f5553fe995655fffff5503fffffffffffffeabaa4bfc0fafd785e09f0f39dc398e6e33322eefffffe4aaae016
  | 0, 1 => 0x55156d00fc140003ff02aab005a87a1f60f0c623bdef7fffff7fedaa6a800002abf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c983f0f7ea14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
def pairsG : List (Nat × Nat) := [(5, 21), (7, 23), (10, 26), (10, 74), (11, 27), (11, 75), (12, 76), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (17, 21), (18, 26), (19, 23), (19, 27), (20, 21), (20, 52), (22, 23), (22, 30), (22, 54), (24, 26), (24, 56), (25, 27), (25, 29), (25, 57), (28, 29), (28, 30), (28, 60), (28, 92), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 105), (80, 112), (81, 85), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 17, 18, 19, 19, 20, 20, 22, 22, 22, 24, 24, 25, 25, 25, 28, 28, 28, 28, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 84, 86, 86, 86, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [21, 23, 26, 74, 27, 75, 76, 29, 77, 30, 78, 31, 79, 21, 26, 23, 27, 21, 52, 23, 30, 54, 26, 56, 27, 29, 57, 29, 30, 60, 92, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 96, 97, 74, 98, 75, 99, 76, 100, 77, 85, 101, 78, 102, 79, 87, 103, 74, 76, 104, 75, 77, 105, 112, 85, 113, 90, 114, 87, 91, 115, 85, 92, 116, 87, 94, 118, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [98058873084490, 94778443175220, 98076972507192, 15763726079258, 98059257405516, 31006865757492, 24392316051508, 31169434705996, 80466688088651, 54258796606560, 31092125622348, 94756766029108, 98059590918200, 55157166183706, 94778541498420, 56278149188122, 98162871768396, 78268046401610, 51879704813664, 55345423332448, 90340816860256, 30980791820852, 56260972844314, 98077024459320]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 70
  | 7 => 852
  | 8 => 627
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdc5b074295e9fd83867aa06c
  | 6, 0 => 0xe508611ddf4548b4dc2f9fe8d450a112d1684f4bd12d4ba0d090e2a5cd5993dccca98045cb895ac9c9439cb4bb746f17b96108cfb51a535fb475cb8cb36cc8c7af5f350a99b9ecad9965e93093c5c3a18eccb3f88cf978fa8cdb9e198be4b7da824267937f2d479a7e5740ad7dd4e12875af5fd47435d630704aa40a6bedc2f764dd002d63a2d12960e75f9b60429a1e5b59703c591270ca590af4f3586a3424566cb1f6565e323f4a722e714a219f00441ed615414fcab93e0b39bc3743ce3e3701c37136c237373693eed2341366872cfd780b2b0988762987cb7923e5e1d717f6bf5a15070b29133958aa11cff2360ffba837072114b704d8ea3101fea3ae
  | 6, 1 => 0xfa4af012f5d78a13f408283ced0b9d53ebb8e660e704dad0
  | 7, 0 => 0x110bc7f01101aadf10ffcc9c10e7060f10dc8e7a10d0e741107ee1450fd4a5750f944e600eda3acc0e9ae28d0e6fa2b50e3a65150e150fb00dd76e550d69f8b30d4d708e0c52c6710c4aed7e0c33e2950be4a1d60bda75390b4e36c20ac3c2f00a9bb57a0a91bd830a57795009cbe13e0975d7d2094af26208ff05a508f60d5c08de5eac08b86191089a90f10891d3ec086cb65f085d631f072b8fbc06ee1ec406e6a5af06477c6805b0d54a04c8ed3704c274a20453a71603747a5c034829b8031a44c203121f5603037fac02f837d302f1115b02d6b59702af43b6029be8b6024a68570218019b0217f6ea01f65bcb01c0a2e7018444850135b61100babb9b
  | 7, 1 => 0x27085b02268b5817265d7657254634032457c97323daaaca231151c22304fb0d2303c0fb222f34b6221de1df21f97daf214d3cad214186472113d1dc20cc78452095c482205b4efb2014f6c61f8a97fe1f8a2d9f1e8a09ba1e22fe391e15127d1e01f7391d689b691cc097de1caf01861c1b4f211bf9dfd31bf5e1041bcad3701bc4a2331b93884a1b8667f21aa030a619f6988819574436194dd8bf1939f47c1931313f19011df918fa936918d7ba7018c4be3a1874ded0185335d217bbf6e5175e0d31166030cc15e7beba15a62dff158ea45c153e33c3146ac20b13db80c413cca60e137d159a130fd46b124f981e122445001217d09b11b08d6d1164664f
  | 7, 2 => 0x3b8dcaae3b8d52153af7f12a3a67699539f0f12a39c9e25339c351b3395d73d239170b0e390d6cb5390a1faa37f4cfd037235dc3363e06d335f51fdb35e429ae35d2ac5934ed7fbb349c32e3348dc0ab346259883449995d3429b5c133a2557d338ca333335a973e3315346132988ce5328181fc327dfa053164e7e83144371030c18748308333002f81dc8a2f4f3ae72f30353c2f2bfe132f1cdf502e9e0efa2dcef4e22d9f33e42d8fa4172cf1b2a32cdd6e902cc663a72cbc75032c76e7bc2c6000622c46766c2bf82b272b895bc02b87e9732ae907422a6b02b429e348752970dfbe2839bed828124cda27db75e5279c0d67278b7ca5276fbca3274327e3
  | 7, 3 => 0x4f2f8ef04ee0a3f94ea8df604deb255e4ddd520a4daf738d4d9eef3e4d974eeb4d9065bf4d4045134d3320ad4d0eb2024c5c6bea4c04f3214bf7bf074ba9c4c84b79f9ff4b526d134b4d97c54afb74aa4af7ca634af6c6034aa28d594a80849f49dd75b7496638ed493fe19848fb6fdc48a6f85548471d16483e998a471a17ac46b64bf34603dc3045d8022044c5664a44390ab24434ab2044119b1b43e9dcbf436df6ca428bfec1425cbab84234e40241ee1c4e41e127b141d60724406ff8b6406732c9405830e33f95e1ca3f1870c53f0ca2f23ec585cf3ea6761b3ea0d5ee3e9706b43dff59f23df1af803d6d90453cc63f523ca71c6e3c73143d3c26095c
  | 7, 4 => 0x64e4a61b6403b65763f6989a63e896a26309a56b62f2ad8e62d1bbfe627501436252acaa6212cd8d61b8fef3614187b8611354e8610e0eaf60927ba8602862dc5fe2f2035f57bf115e2af37d5e0501665d81b6995d448e255d378f395cb9cc0e5c8581a55c03a08b5bcef71f5b0364165ae63bb05a9addfb5a3f1ea55a0910cb59a76ea157ec4b7057b3b76857896fd0577b60b05758950457105f8756d087e556ab2ee356650c9956522feb563011c75627727b55e5f96d55d15a34556ef3b35463fdb553d021ab53b74a9a536a91e2533f520a530a146a528bda6c522f72ed517d032a5149e0dc512a4ed8502950cc50163bdf50145d9c4fd24aa64f6d14b6
  | 7, 5 => 0x770960d076ec3a3b769aab27767c4a657678ce5c7635c756760eb67b75ad674974ffc07c7480cfe873fad5ba73ec8ea5737288607321822a7318b35072395a8871f0a601719afeef719899b9715e87d7713c407e70dab2b370abd6ca70607915705a60a2705705596f61bd9c6f4ed3d16f25e08c6e93a4626e6c0d696e3170506e295eb96e13b0096db19ede6cf2dada6cf2899a6bdbbe3f6b40a50a6b12ba756acca3e36ac05b686a5d6d8d6a38353a6931d89668f20d4768cee2c2687bc9d367f50e07679e922067626fc1675cdf696747949567429e4466ca7af866c92d0466496a6c6608295f65f834e665e3813165a071736566451d6546d6d4653df486
  | 7, 6 => 0x8d580b3b8cb878398c41e57f8bc33f108bbf66068ac96ee18abe55c889f3052f894eb3d18896af0c884a06e7883da61f883a1e2887ef607b87bd0df287741d35875cc5a7875bae16874670d28698f6258597b3f0852758b6848f9194847892e484514fa883af0ef98395fa128303c5de82cf0947828287ca82649a2081ab1ba081980c5880e6c360809a22397f570ff07f0b25807ebd748f7e0913087deab6337d13eaf27d0d2faf7cff4c067cc47f257c58bdbc7c104e627bf5e21c7be6b32d7b57b2a27b3cfa317b0c71ee79decae479bc33b47955c19f7929fe9e7911f3f078d828ae78c7fc717897571878804a337856e101780e3b1377919002770b5dba
  | 7, 7 => 0xa20951b7a1805d3ea0a7deefa08d7b9ca06a69f0a010f3e09ffe549f9ff356169ed9d81c9e4535ad9e176ecb9e0341399db3b2ca9d6834e89d577f529d39b84f9d1992669c8214329c00885b9b7673659b69b2ca9a552cae9a3f7dfe9a16eac299a96ef699a7df6a998e81dc9969f8b998d132359886f9ef985e99ff984822e4983e43a297e71a9d97bb0c7997b27a7e979656a2975b89c197332a1496ec295d96c84868963086bf962e593b9537cc96947a2f1c93ff3e4593d7ceca93b4f31693646bf09329b46892cbdb9a929e47d191a06b6c9110daea90faa97290e1406c90c20f4b9079741d8f212ce38ee289038e8f31768e756af48e441ff08dc931fe
  | 7, 8 => 0xb13acbfab050b63ab02dfc91affe681aafc067caafbc9d27af9c5338af7c2f46af750a15af2f93d3af2ac814aecd5a69ae96cd4fae5f719fae3a189dae25113badc1bc9cadc0bf04adbefb81adbe34a5ad3a037dacc4bd5cac9d4b7eac82173dac5bd2c7ac124d99aba21d90aafa63baaa9420a4aa706fdca9f54c86a9f31830a9e134e3a9de97f6a9be5ca7a999d69aa92d2baba92d13a9a8b2df49a825fb50a8069e47a7df69cca7c9bb1ca7a34756a70f22bfa70604ffa6eefa16a6d67604a6572f44a52e01a8a5131d6fa4e4364da48c7509a476667ba454e127a3f43a8ba399762da3596970a2d4b0bba2d128c4a2c6791ca2c66c52a2836283a21406eb
  | 7, 9 => 0xc537b917c506b13dc47e3942c43be9b6c38757b6c1ef4465c1dcdf04c19d0f9bc18604b2c1609695c148890abfdc2143bf83f7c1bf4c849dbf40bc43bea16afebe8be309be3080c9be1f067cbdcc3961bd67066dbcb9d0f1bcb49530bc8f5deebc21c0afbc1730b5bb0557aabace1b3bbac6341eba4cdd92ba2102eeba0d184db94cd0e8b9375b9fb9279b05b908a40ab9012b50b8d73c9cb8d0c4b4b8c18decb8adcae5b89a4bd5b85dd017b7abe818b78e6097b6fda06fb69bac16b64e9fcbb60cddb8b5f18713b5e996d6b5d0ae22b5b8f130b5a4d64fb57b861fb56e394bb530286ab4098ec8b3dd09e5b32dd002b2df2d80b2b0923cb1cfdef2b1c24a7f
  | 7, 10 => 0xd74b9fccd739dc77d72631afd6cf9d79d6be730cd61e9a62d600ba5dd57f5945d4d97a80d4a2d4acd496b3a4d46da0e1d43ee6d4d42cda16d3c5372bd39c51fed3462c4fd3407cefd2ca58bcd2ba8ec5d275bea4d23315a7d230cccfd1b7081dd1b12bfdd17908cbd14c61b5d126340dd11194d4d108534dd0f91e54d0e5aa67cf47edd7cf007eb0cefcf6b9ce16b383cdb1a3c1cd88a925cd2b7e07ccf1fc32cc731093cbc5e90bcbaf31f0cb761153cb56767fcb37e1d1cac3a190ca3cf40bc9f7080bc952a32ec945605bc91f39abc861f688c85e1addc7acca24c6ac3bd8c639282cc6380503c63099c2c603a7a0c5c6048cc5bb06c0c5790247c56d8e55
  | 7, 11 => 0xe8f75c4ae8a85c02e83190e8e7d97a98e7c77049e7962871e78b6509e776ca17e776c717e74bdd42e5eb0704e5dd8716e5d3c32de5abbc3ae575d4bfe4d3fea7e4b06ecde485ba91e4721336e43dce63e2443485e243d4c0e238abade20e9720e20967a4e1db0a1ce13de105e0f8803fe091b76edfff1522df5a293cdf565032df0f2d53dee69a17ddc247c4dd749ccbdd455094dd3a5e15dd29083cdd17d239dc9f5b07dc8abbcedc8733d7dc71d6f2dc4e494fdc185a64dbd2b648dbbbd8b2db8b9fa6db57c61ada706628da50f94bd9ec8cf9d9c529f5d9b38a9fd969bdaed9653f2fd9540efed9521e35d95125ffd92b7bc2d88265d2d866ca3bd8034276
  | 7, 12 => 0xfa6d2ca9f9ceb346f9494da8f93ef24ef905cab7f8d54773f8aa079bf874c9fbf86e9ce7f84907b6f7fd7f57f7e68bdcf7db01daf7bb82e7f7aedcd5f798f85cf78595cbf7361cbcf6be1b59f67d34d1f636bc91f5c805f0f5a8419df55b6da7f4e803e7f4e6690cf4cd8230f4ba3161f48dc47df3ff4328f3e928d1f3667ca4f306711df2f19ae5f264f621f25056e8f2426102f1e4bf45f19ff405efeb3a30efc2e8cbefc10a88eed4678eee5c41c7ee587d50ee4424d3ee42e1c5edc8dd90edb1d2a7edab5e4fed828e9eed7f06a7ed4a3ecaed30e0a1ecdbbd2aeca9b022ec953893ec84cd3dec2c76f0ec1a5c24eba62559eb9028f0eb50b2f4ea5c4ebe
  | 7, 13 => 0xffef333fff3a73d5fed634b2fea42f24fe9888c1fd9c6aa0fd97ee0efd8d0b63fc792c06fc5978d2fbc92630fb9fd784fb7b65c8fb531aaefb3c0fc5fb3a3182fb15e084fb0291e7fa88a085fa7ade33
  | 8, 0 => 0x1f598dcd1f233dd11dedaf2f1d6cc1251d6b14241d29cf891cb620801bfa5e071bcad3701b5837d81ab0bdc01a8a871e1a69146e19cec22119adf713194af0fa191da05118d249fc182316f117beeb92179e92531783eafc168f19c115ecdf7b155b231b14e4c638144d75e413e066d313e03d4013d5d67113b9b29913b0aa6913172ba7127e08431203cd3d11afeca810fb98ac10cf47f7105fae6e100ddd370e0815b50d82bce40c3965cf0b0609310ab35a530a7b81a90a6e173a0a1fa6d607db97c8072b44210703f3cf05dedabf04c0635403c5ab7203b7b653039fa6b50335e21d030b9f2e01dbcf0801701e9d0163536b012c95250028e6e600274461
  | 8, 1 => 0x392c4c5d38b59803379bce5137839df33758d8c136703f89360b2631351f4ba5351f28e73517af4534a6bbf3348ca959346eef69340a2dc333fa8a6f33dd33093380ffa732624d2e326090e2321af59831e4c1ee3158e5f73157935130f8a76830e2f8b830ba657c2eeb9d9e2ee480802e5e87332de250752d8fa4172d5db3a82d137bb42c54b4db2c05ae5b2b7606152b6edaf12b61d0852adb030f2a23fcd82a134ad9299e18fb2946da27292cd5a028e43b1e26e769e826516308263c19f42629e4ba2603f20d25cf8ed224bbdf5924582c8423c8f7f123771c9922e5603922643afd21fceae3216a7a5e211ed87820d53b2f20d44a1520413c611f62a816
  | 8, 2 => 0x4fb656414f3dc68f4f23b3f54ef8d9b44ea4dd984d2c78994d0926484c976bcf4c5c6bea4c3413564beff0934b7de2204ad6c4c94a80849f49d14abc4982a83a48c49ed048812873485d335648262bfc47aa86504747e7a8462e36a1460f732745d30e8d455186bb454ab35b453a4809451c491b451b37f9451304ac44fac76444cc33124464ac9d4424224d431145a443007ac44273a13c41bedf3841579f7d4129e34b40bb73743fa2db913f6bf1183f565a033f3c68383ea9d6383e95daab3e8e344a3e70b6583d0801793ceb48163c82caf53c47a3c83c1a0eb13bef7fd43bc902c33b7a38d33b6409d339def1f939d18c613969f3d63958a0f3394fb8b4
  | 8, 3 => 0x686b79bd67fd978d67c3833566a83bea66a00faf669636966633c4bb661c891c65a3f96a65a071736589e6d0657e3cb1648b31c76341849a6256236e6252acaa61437d3a5fe8db155fdbcaf95faa0f485f9c88fb5f09e6af5ed814615ec4e5225e46c38d5e10b92b5dfdfb1f5d2be6265d220a4f5ccd19515c99a7b05b104e755abc8ed05ab1743c5aa50f235aa362225a659f515a2ad2705a10bfd6595bcad858d9d41758afec9557f54dac5709eed656f6dacc56dcfc7456bc14ea5627727b55b5695755b0691a55802c59555817c9551bf51d546fb41b5464510053af9a6d536d36bc53580fea52f4ce405297923151b693ab5169f3c25148bef54fd86023
  | 8, 4 => 0x7cc8d37b7c493b477c29ac4f7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47a73dcc57a72d59579eed83c79eac4a479e8677d79925e63796de2c778dc2667781bbe887761408c775fe21d7703944876ccd5727656ba3b7610422375ae762f75a33844757c98e97506df3b7433b9e77432ac4a73f2d57473d6544573c806ee733d97b7731551ac72b08f16712eded371246430709007b3702538916fe334a96efb5b9c6ecdba586e9f6f316def1a866ddf391b6dc9ac696d7021b16ce1db266c7230226c3b3fd86c21c35c6be59fe46bdfc9916bd100ab6bc50eb06ba28d866b6945db6a971b2969a020e9698745fb68cac957689a8b93
  | 8, 5 => 0x969dce7695f6170295a94f0e9575775e9430861d93ef512a93b4f3169258643392271bc392251e76916cbbed913ca0a890f3b9b090e1f93d90bff9e990bb5efa9016997d8f7e85b78d3fc2168d217f1f8cf5db518c2c63ac8bfe1f158bd5dd3d8b313f378abc432d8a80765f8a59084f8a31c0758a2e6d018a1e349e896c6154891d8b73890870db88f3d1a288d9bf08887fc31787eccaff878f7c00873abcfc873a781285f394f385a5fba685618e77855fe17685096e75848e7339846c584a84554d618379858d8338b34d8335bccb8245fc6c81a96b4a81609163815e91d780ffc97880bf2f297fc58d287ee8f9c37edfe1557e29b6107e29734e7dbe6738
  | 8, 6 => 0xadeac070adb40031ada8e087aba938e9aba72f48ab8343f3aa57ed2baa2928b5a9167427a8fc6209a8b166afa7a52599a7a34756a787170ba7325707a6c36e48a69ea38aa641cd3da6132c8fa595d4a4a53e5d47a5131d6fa4dddfcfa46d1040a2dc573ea2856c09a22ad984a1b7ccb9a1798e48a1227608a0580e3aa02f27bea01ea3699fdffdca9f7083209f665d639ee876949ed6f20d9e80c2f39e7fde839e6b37349d7dd3be9d5b548d9c8471599c702a6a9c5450049b2729919af4a6149ac5a49b9a6434249a24df759a1ae87b99eba47299d191d8999d40fd99601a5b99563c299953801d98ede31198a02c33980b978697a08bf0973ed5bb971b78fa
  | 8, 7 => 0xc5d12534c5c05a0ac5abd254c520b378c4c3a943c4724e40c404d970c3c94e1ec397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377bf344d4bbf043721bea0b357be9151c1be447e4cbe3cff8dbd29a123bceb6dddbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba193071b9a9397fb917cd8fb91526ddb8a6039ab89cf869b7f3667ab7b74c96b7304f88b6e81122b6b87180b6ad522db68da774b5f3d32ab54ee1f2b4c678f3b428e0a8b36f1e86b359fd8cb3294770b2eae545b2de2e72b2c3d893b2716118b1b9b89cb1b07a29b12b8a76b0ba412eafe6373aaf7b352aae97cbcaae5f719f
  | 8, 8 => 0xe646e807e6351d4ae60659a2e5d309aae5b3348ae548998ee5439b84e4ee52bee48b24f7e3db6be9e28d7487e24d3f82e1b418c1e079795be02ff8c6dff6d8e6df7e4a35df632782df333469deea97d0ded08536dd836026dcdb46dbdb9cc1d4da3bba91da117184d92f797bd8bf007fd8a058a1d86244efd7575791d7202886d64c5e49d5785759d56a2110d4a2d4acd4289873d4029aa7d3261dd9d303e22ad2ef3c3dd2e7ae7fd170931fd134612bd0a58c92d0a04b2ccf7e006acf3c511ccf2a06eace984a8acd75390ecd1d64afccaea0ebcb56f0a8cb0bf4d2caea6e3dcaada87dcaa8a944ca247a61c95ae30ec93813c2c8056c20c78ef939c749d4ec
  | 8, 9 => 0xff958801ff8781e4ff1600c5fea82cddfe9888c1fe1aa226fe02d276fde618fefc53be82fbb7c077fba678c4fb8c9ad2faea3f8cf7e6fda7f7705476f6ba45b7f65a6128f5fca222f5d284e5f589f083f52ca743f4ae1d67f4a87c20f43ab31cf2d80fa1f2cdd8a2f2a17b2cf1714c2bf0fd7c3cf0fa02bdf0cb414aefd70c9eefced22eef56e089ee9ef714ee5c5056ee573222ee4e9137ee43f5cfee40ed3bec02065ceb6e52dfea5ac554e9c11186e9b49d18e98d012ee955a311e92f5526e90c618ae7b46f4be7a23e5e
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c2f82f95b777c4cfac905a35abfe9dd5aa83b7faa11191f4904481bd867a87587be7163e6aa615616992b6f75c4f4d0e4d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fcf0fcf0fff0fff0fcf0fcf0ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffffffffffffffff0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0000ffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff000000000000000000
  | 0, 1 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffa0a0a0a0ffffffffa0a0a0a0ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f000f000f0f0f0f0f000f000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffa0ffa0eca0eca0ffa0ffa0eca0eca0ffffffffff00ff00ffffffffff00ff00
  | 0, 2 => 0xfffffffffffffffffff00000fff00000aaa00000aaa00000aaa00000aaa00000ff00ff0000ff00ffff00ff0000ff00fffffffffffc00fc00ffffffffcc00cc000ff00ff00ff00ff00ff00ff00ff00ff0fffffffff000f000fffffffff000f000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffff00000000ffffffff00000000
  | 0, 3 => 0x55555555555555555555555555555555ff00ff00ff00ff00ff00ff00cc00cc00ffffffffcccccccc0000000000000000ffffffffff00ff00ffffffff00000000ffff0000ffff00000000ffff0000fffffff0fff0ff00ff00fff0fff0ff00ff00ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ffffffffccccccccffffffffcccccccc
  | 0, 4 => 0xffffffff00000000ffff000000000000aaaa0000aaaa0000aaaa0000aaaa0000ff00ff00ff00ff00ff000000ff000000f0f0f000f0f0f000f0f00000f0f00000ffffffffa0a00000ffffffffa0a000000000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 5 => 0xffffffffffffffffffffffffffffffffffff0000ffff0000ffffffffffccffcc0000000000000000ffffffffccccccccffff0000cccc00000000000000ff00ff0000000000ff00fffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0a0a00000f0f0f0f0a0a00000f00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 6 => 0xffff00000000ffffffff00000000fffff0f0f000f0f0f000f0f0f000f0f0f000ff00ff00fc00fc00ff00ff00cc00cc00ffffffffccccccccff00ff00cc00cc00ff00ff00ff00ff000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fff00000fff00000fff00000fff00000fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 7 => 0xffff0000ffff0000ffff0000ffff00ffff0000aaaa0000ffff0000aaaa0000ff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0f0a0f0a0f0f0f0f0a0a0a0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00ff00ff33ff33ff00ff00ff33ff33fff0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 8 => 0xffffffff0000000000000000fffffffff0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffff0fff0ccc0ccc0fff0fff0ccc0ccc0fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000fcfcfcfcfcfcfcfcccccccccccccccccffffffffa0a0a000ffffffffa0a0a000
  | 0, 9 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000000000000ffffffff00000000ffffffff0000ffff0000ffffffff0000ffff0000ffffffffffff0000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000a0a00000ffff0000a0a00000ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 0, 10 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff0000000000ff00ff0000000000ffff0000ffff00000000000000000000ffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00ff00ff00ff00ffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 0, 11 => 0xafafafafafafafafafafafafafafafafafaf0000afaf0000afaf0000afaf0000ffffffffffffff00ffff0000ffff0000cfcfcfcfcccccccccfcfcfcfccccccccffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00ffccffccccccccccffccffccccccccccffffffffffffffffff00ff00ff00ff00
  | 0, 12 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffffccffccffccffccffccffccffccffccffaaaaffffaaaaffffaaaaffffaaaaffffafaaafaaafaaafaaafaaafaaafaaafaafffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000
  | 0, 13 => 0x5550555055505550555055505550555000000000555555550000000055555555ffff000000000000ffff000000000000f0f0f0f0f0f0f000f0f0f0f0f0f0f000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffaaaa0000ffffffffaaaa0000fcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafaf
  | 0, 14 => 0xfffffffff0f0f0f0000000000000000000000000aaaaaaaa00000000aaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffffffffffffffffcfcfcfcfcfcfcfcecececececececec
  | 0, 15 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffff00ffffff00ffffff00ffffff00fcfcfcfcececececfcfcfcfcecececec
  | 1, 0 => 0xfffffffffcfcfcfc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ff000000ff000000ff000000ff000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000000000000000000000ff00ff00ff00ff00ffffff00ffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaaf0f0f0f0f0f0f0f0f0f0f0f000000000
  | 1, 1 => 0xf000f000f000f000f000f000f000f000ccfcccfcccfcccfcccfcccfcccfcccfcf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a00000ffff5555ffff0000ffff5555ffff00000000333333330000000033333333f0f0f0f000000000f0f0f0f000000000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa000ffffff00ffffff00ffffff00ffffff
  | 1, 2 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0afafaaaaafafaaaaafafaaaaafafaaaaf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f003030303030303033333333333333333fffffffffffffffff0f00000f0f00000
  | 1, 3 => 0xaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a055555555505050505555555550505050aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000050505050505050505050505050505050ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0
  | 1, 4 => 0xfffff0f0fffff0f0ffff0000ffff0000fff0ff00fff0ff00fff0ff00fff0ff00fffff000fffff000ffff0000ffff0000fc00fc00cc00cc00fc00fc00cc00cc00ff00cc00cc00cc00ff00cc00cc00cc00ff00ff00f000f000ff00ff00f000f000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0000000000000000000ff00ff00ff00ff
  | 1, 5 => 0xff00ff00aa00aa00ff00ff00aa00aa00f0f00000f0f00000ffff0000ffff0000ccccccccccccccccccccffffccccffff00550055005500555555555555555555000000005f5f5f5f000000005f5f5f5fff0fff0f0f0f0f0fff0fff0f0f0f0f0fa0a0a0a0a0a0a0a0a0a00000a0a00000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8
  | 1, 6 => 0xfffffffffcfcfcfcffffffffccccccccffff0000cccc0000ffff0000cccc0000000000000f0f0f0f0f0f0f0f0f0f0f0fffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000afaf0f0fafaf0f0fafaf0f0fafaf0f0fffaaffaaffaaffaaffaaffaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0a0a0a0a0
  | 1, 7 => 0xa0a0a000a0a0a000a0a0a000a0a0a000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffffaaffaa0000000000000000ffff0000fff00000ffff0000fff0000055550000555500005555000055550000aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0affffffff50505050ffffffff50505050ffffffffcccccccccccccccccccccccc
  | 1, 8 => 0xaaaaaaaaaaaa0000aaaa0000aaaa0000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555000000000000ffff0000ffff0000fffff0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff
  | 1, 9 => 0xffffff00aaaaaa00ffffff00aaaaaa00aaaa00aaaaaa00aaaaaa00aaaaaa00aa0000000000ff00ffffffffffffffffffffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00ffffffccccccccccccffffccccccccccccffff0000aaaa0000aaaa0000aaaa0000ffaaff00aaaa0000ffaaff00aaaa0000
  | 1, 10 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffccccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffff0f0fffff0f0fffff0000ffff0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 11 => 0xffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffff00ff000000ff0000ffff0000ffff0000fffff000fffff000fffff000fffff000ff00ff00cc00cc00cc00cc00cc00cc00f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a00fff0fff0fff0fff0fff0fff0fff0fffa0a00000a0a00000a0a00000a0a00000
  | 1, 12 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffffffffa0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa50500000505000005050000050500000afafafafaaaaaaaaafafafafaaaaaaaa
  | 1, 13 => 0xaaaa0000aaaa0000ffff0000ffff0000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a00000000000000000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000fffffffff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 1, 14 => 0xffffff00ffffff000000000000000000555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0fffccccccccccccccccffffffffcccccccc00000f0f00000f0f00000f0f00000f0ff0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00
  | 1, 15 => 0xffffffffaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00ff00ffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffaaffaaffffffffaaaaaaaa0000fff00000fff00000fff00000fff00033003333333333003300333333333300003333333333330000333333333333ffffffffffffffff0000000000ff00ff
  | 2, 0 => 0xaaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffffaa0000ffaa0000aaaa0000aaaa0000fcfcfcfcccccccccfcfcfcfcccccccccffff0000ffff0000fffffffffffffffffff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 2, 1 => 0xf0f0f0f000000000f0f0f0f00000000a0a0a0a000000000a0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffccffccffffffffffccffccffccffccccccffccccccffccccccffccccaaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 2, 2 => 0xff00ff00fc00fc00ff00ff00fc00fc00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffff0fff00000000000000000ff00ffffff00ffff0000ffff0000fffffffa0000fffa0000fffa0000fffa0000ffaaffaacc88cc88ffaaffaacc88cc88ff00f000ff00f000ff00f000ff00f000
  | 2, 3 => 0xffffffffff000000ffffffffff0000000f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffffffffffffcccccccca0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0000f000f00ff00ff000f000f00ff00ffa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aafafafafaaaaaaaaafafafafaaaaaaaaaffffffffafafafafffffffffafafafaf
  | 2, 4 => 0x505050500000000050505050ffff000fffff000fffff000fffff000fccffccffccccccccccffccffcccccccc000f000f0f0f0f0f000f000f0f0f0f0ffafafafafafafafafafafafafafafafaffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa
  | 2, 5 => 0x5555555555555555505050505050505000000000555500000000000055550000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaa0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 2, 6 => 0xfcfcfcfcfcfcfcfcfcfcfcfcccccccccf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a000000000000000000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffff0000eeee0000ffff0000eeee0000ffffffff55550000ffffffff55550000ffffff00cccccc00ffffff00cccccc00
  | 2, 7 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffaaff00ffaaff00aaaa0000aaaa0000fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffff000000ff000000ff0000ffff0000ffffffaa0000aaaa0000ffaa0000aaaa0000ff00ff00ff00ff00ff00f000ff00f000
  | 2, 8 => 0xaaaaaa00aaaaaa00aaaa0000aaaa0000ffffffffececececffffffffecececec000000005555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555000f000f000f000f000f000f000f000ffffffffffafafafafffffffffafafafaffffffffffffffff0000ffff0000ffff
  | 2, 9 => 0xff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffffaaaa0000aaaa0000aaaa000000550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000fffffffff000f000ffffffff00000000
  | 2, 10 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ccddccddccddccddccddccddccddccddffffffffffffff0000000000000000000000ffff0000fffffffffffffffffffff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff00ff000000ff00000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffc00fc00fc00fc00cc00cc00cc00cc00
  | 2, 11 => 0xffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff00ff00ff000000ffffffffffffffffff000000ff00000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffccffff0000fcfc0000ffff0000fcfc0000afafffffafafffffafafffffafaffffffffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 12 => 0x303030333333333030303033333333300000000333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffffffff0000ff000000ffff0000ff00000000ff00ff0000000000ff00ff0000000055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 13 => 0xfcccfcccfcccfccccccccccccccccccc00000000330033000000000033003300cccfcccfcccfcccfcccfcccfcccfcccfffffffff00ff00ffffffffff00ff00fffafaf0f0aaaa0000fafaf0f0aaaa0000ffffffffffffaaaaffffffffffffaaaa0000000000000000ffffffffff00ff00fffffffffcfcfcfccccccccccccccccc
  | 2, 14 => 0x55555555555555555555000055550000f0f00000a0a00000f0f00000a0a0000055555500555555005555550055555500ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000aaaa0000aaaa0000aaaaaaaaaaaaaaaafafa0000aaaa0000fafa0000aaaa0000fffffffff0f00000fffffffff0f00000
  | 2, 15 => 0x5555555555555555f0f0f0f0f0f0f0f0f000f000f000f000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaccccffffccccccccccccffffcccccccc0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 3, 0 => 0xaaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00ff0000000000ffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffff0000ffffffff00000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 3, 1 => 0xffffffffffffffffffff000000000000f000f000f000f0000000000000000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff0000
  | 3, 2 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffaaaaffffaaaa0000000000000000
  | 3, 3 => 0xf0000000f0000000f0000000f0000000ffffffffffffffffffaaffaaffaaffaaffff0000ffff0000ffff000000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff00
  | 3, 4 => 0xffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaafffafafafafafafafa000000000000000000005555000055550000555500005555fffffafafffffafafffffafafffffafaff00aa00ff00aa00ff00aa00ff00aa0000550055005500550055005500550055fafa0000fafa0000fafa0000fafa0000
  | 3, 5 => 0xffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0fa00fa00fa00fa00fa00fa00fa00fa00fff0fff0fff0fff0000000000000000000000000f0f0f0f000000000f0f0f0f0
  | 3, 6 => 0xffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 3, 7 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaf0f00000f0f000000000000000000000fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00ff000000ff00ff00ff000000fffffffffffffffff000f000f000f000
  | 3, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2006090081541003038180aa040180802005
  | 6, 0, 0 => 0x401a010582836c000400c0401050018000e01868020b02b00010030c80416056000203003038280ac000800c040105001800080200c040102b0402e0d0082c2c0570000c2a01058280ac000a00c1a0105015800100182c141302b00024030684416056000400607030340ac000700c1e01058158000e01834180b02b00010030380814056
  | 6, 0, 1 => 0x400602008285ac00080b01a01130158001201808020a02b00006020082856056000a8060d1482c0ac000800c500b050158002712804162602b00020251202c14056000400609068040ac0011834020b110158001001884020b053000060d1002c140560002006020087c0ac000800c3c01050758001c01808020a02b00030040183402006
  | 6, 0, 2 => 0x200602050e80ac00090600630050158000e01834020b00300010030082872056000200602008980ac0008034700b050158003706804160a02b00020251b02c14056000400635008280ac000400c68010501580010018d0020a19b00010030100464056000203031008280ac00090100630058158002f0400c0401053000462e0680416056
  | 6, 0, 3 => 0x401a0b051200ac0001834020b0511d8281001834020a02b80020252302c4c056000200606010040ac000800c1a0b051158000801910020a02b0004643069081605600040060d089040ac002000c1a3605815800100082c143f02b000203e1280416056000400601058287ac0004008020a110158001001834780b02b0002003068ec160a6
  | 6, 0, 4 => 0x3004018340205003800204d06804160a600038980d0082c0ac00259281a01058158081001808020519b80020490082c14056
  | 7, 0, 0 => 0x40ba0d0082c14007000405c0105898a405700040060d2e0287405700040065b0082cb4057000400659068043e05700040065805828743370004006010595ca405700060200d050e844057000bc20032b034160a70002006550082c6405700010202e068041654700040a60105828a405700040a20105828a0057000101a01058889c057000405c0d0082c9e05700060060d008989c057
  | 7, 0, 1 => 0x40060d010044c05700040060d009a41405700040060d0082cd005700040b001058284433700010200306804c80570004006670082ca4057000401a010599844057000001003010041405600194060d0082c140570000c0264051489c057000bc2003068041663700040060d0082cc405700040066105828a4607000401a010597c4405700040060d0597874057000bc200d0082c4c227
  | 7, 0, 2 => 0x40060d009c01405700040060f0082c1433700040060d009044c0570000c020b131489c057000a8d403068041605700040060d0082cde05700020300300828a405700040060d058e8dc05700040060d0082c640070012cda0d0082c9e0570000c1a010593c9c0570012c203e068041605700040060d3602c14057000404a012102c14057000405c0d0082cd6547001a8202e0680416057
  | 7, 0, 3 => 0x60060d0082856057000bc060d0082c644e7000bc203106804160a700040860d2102c4c057000102003069e00205700040060d3082c14777000401a0105888dc0570004006560682c64057000bc2003068041676700040060d0082cea747000bc207301834020b7000bc2003068d8160a7000bc2003069c8160a700040160a1d1484405700040060d0082872057001c4200306984160a7
  | 7, 0, 4 => 0x34020b318889c0570000c1a0b0f8e89c057000400601058290405700060200306804142d7000401a0105a044405700040060d4002c6405700040067f05828fc0570000c4e0d0082cd6057000401a460582844057001f4060d0082c3e7c70002006550082c4c0570004006580082cf633700040060d3d02c14057001a8060d0082c9c057000483003068041405700040f2250082c14057
  | 7, 0, 5 => 0x40060d3902c6405700040060d0082c4c0070000c1a0b1d138ec05700040060d05a247405700040f201058291005700040065900828a405700060200306804148770000c1a010882c9c05700040060d4302c1405700040f285058287405700040060d0582908057000bc202e06804162670004820031802c14057000bc20030680416577000405c0d0082c14837000bc205306804160a7
  | 7, 0, 6 => 0x40060d4802c14607000401a0105a2444057000bc20031823c160a700040060d00a381405700038060d0082c0a7c700040620d0082c64057000bc200333834020b700010200306a341605700040060d0082d1805700020060d00829160570006020031f03402057000405c0d0082c3e54700034020b0f8889c05700040060d1b02c64057000a81a8a058284405700040060d0082cf6057
  | 7, 0, 7 => 0x601a01050889c05700040060d05a5c7405700258200306a54160a700040a60d0082c6405700040060d05a5074057000bc200d0582874227000401a9305829240570000c1a010597c9c05700040060d009903e05700060081001804a405700040060d0082922057000bc060d0082c4c4e700060060d050e89c05700034020b11138ec057000bc101801834020a70004006560682c4c057
  | 7, 0, 8 => 0x40060d0082d38057000401a0105a5c4405700040620d0082c2c05700040060d058293605700040980d0082c3e05700041340d0082c140570006020030680532057001f4060105828a47c700040060d010287405700040063e0082ca405700040060d3082c64607000413003068041605700060202e06804145470000c4e0d0082c3e0570004006300602c140570000cb001058289c337
  | 7, 0, 9 => 0x40060105829403370004006560682d3e05700040620d0082c4c0570004006252302c140570000c1a0105938dc057000401a020082844057000bc20032c834020a7000203003068046405700040060d0082d3c0570004006304782c640570004006250082c1405700040060d1b02c4c05700040060d20828740570000c160a1d1489c05700040060d3902c4c05700040860d2102d3a057
  | 7, 0, 10 => 0x40060d059ac7405700040060d008a416057000414c850082c14057000414a0d0082c1405700040060d5200414057000102003068051605700040060d518041405700020065505828740570004006305102c1405700040060d5082c14057000405c0105828a4547000401a01208284405700004160a290889c0570000c1a46058289c057000401a0b190e84405700040060f0082c14007
  | 7, 0, 11 => 0x401a01059ac44057000bc20ae06804160a700040060d00ab41405700040060d0082d58057000a82003068441605700040060d0082d560570004006aa0682c1405700020aa01058284405700040060d2302d52057000602003068055005700040060d3082c4c607000bc30040800c1a017000414e0d2102c1405700040a60d0082c4c057000b84e0d0082c4c05700040060105a64a4057
  | 7, 0, 12 => 0xc1a01058296605700040060d05ac874057000203003068044c0570004006b106804160570000c1a0105a249c05700040060d00ac01605700040065b578041605700040060f0082c3e0570004006304782c4c057000bc20031f034020b70000c4e0105828a4057001e50a01058289c0570006020030087ca40570004006590680464057000201c03068041605700040060d0582874007
  | 7, 0, 13 => 0x6020030697c74057000602003068057605700040060d05ae87405700040060d0598c74057002e42003068041605700040060d00ae03e057002dc200306804140570006020b6068044c057000bc08100180416527000bc060d05828744e7000401a0b130e84405700040060d058296a05700040980105828a4057000401a010582844007000405c0d0082d2e05700041680d0082c14057
  | 7, 0, 14 => 0x400606068080205700040060163028a405700040060d0082d8a057000401a0105829880570000c1a0105a5c9c05700040060d0082d860570004006440680414057000401a010598c44057003081a01058298205700040060d00b001405700040060d1b02d7e057000602003068057c05700040060d0082c14bd7000bc1a0105828444e700041780d0082c1405700040ac0d0582844057
  | 7, 0, 15 => 0xbc200306804c80a700040060d0087d1605700040060d058e8ec05700330200357804160570000c1a02008289c05700040e6030682c74057000400659068044c0570004006010582996057000419403068043e05700040060d0082d92057001f4060d0082c647c700038060d00a281605700040060d00844160570004006c8068041605700040980d0082d8e057000bc20030680416997
  | 7, 1, 0 => 0x401a0105888ec057000419e030680416057000bc062706804160a700040e60d0082c44057000401a360582844057000401a720582844057000bc301001834021f700040060b2f8e8a405700040060105aeca40570000c1a01208289c05700040060105b38a405700010200312804160570000c1a0b190e89c05700040620d058287405700334200306804160a7000602003068053a057
  | 7, 1, 1 => 0x41ac3e0680416057000405c0d0589874057000bc204c06804160a700040060d0595c740570035420b6068041405700060200306805a80570004006250082cd605700040a60d058287405700041a60d0582874057000405c0d0082c64547000401a01690284405700040060d05b447405700040060d0082cbe0570010c1a42058289c05700034020b190889c05700040060d0082da0057
  | 7, 1, 2 => 0x40060d00b6816057000401a610582844607001f4060d0082c4c7c7000bc20030082c3e52700040063005829b2057000401a010595c440570004006670682c7405700040060d009906405700040060d3082da860700010200300990a4057000401a0105b604405700040060d0082cbc05700040060105a74a40570004006015c028a40570000c1a01059ac9c05700040060d0082dae057
  | 7, 1, 3 => 0x40608f058284405700040060d0082dbe05700041940300828a405700060200306804f60570001020b4068041605700040ce0d0082c4405700040060105b50a4057000401a0105829bc05700040060d0082cdc05700041ba0d0082c1405700041b80d2102c140570000c4e0d0082c6405700040060d00b6c140570000c1a0b130e89c0570000c1a01058289c0070002030030682874057
  | 7, 1, 4 => 0xbc20030682cbe3a700040060d7182c1405700040060d0082d02057000405c0d0082c4c54700040060105b88a4057000bc20030680416bb70008c060d009081605700034020b130889c05700040a60d0082cf605700040060d0082dc2057000b84e0d0082c1454700020300d008284405700040060d2302c1405700040060d05b8074057000400601051491605700040980d0082c64057
  | 7, 1, 5 => 0x12cda0d0082c3e05700040061a0082c3e05700040060d009904c0570004006ea0082c140570000c1a0105829d27c700040060d7402c140570001020030680416bd700040060d00b9c14057000bc200307804160a70004006250082c3e05700041cc0105829ca05700040060d0082dc80570000c1a010598c9c057000bc30100180414527000405c0d1b02c140570002030030100414057
  | 7, 1, 6 => 0xc1a36058289c05700040060d0082de405700040060d1202c14057000405c0d0082db005700040060d0082de2057000401a851b02c14057000bc200306804169d7000bc200306805700a700040060d05829e005700041de0d0082c14057000400601059eca405700040060d3902ddc05700041da0d0082c4c05700040060d0082dd805700040060d00bac140570004006590682874057
  | 7, 1, 7 => 0x600810018347405700040060d08a3c160570004006013207ca4057000602003008c8a4057000602003030340205700040980d0082c4c05700040060d0602c64057000602003128041405700040060d0082dec057000c41a01058289c05700040060d05829ea05700040b20d0082844057000bde81001834020a700040060147028a4057000401a4205829e60570000c4e0d0082c4c057
  | 7, 1, 8 => 0x401a0105bf4440570014c1a01058289c057000bc200306804148b7003f020030680416057000bc20ca01834020a702040060d0082c0a008000405c250082c4c057000401a0105829f6057000601c10018340205700040060d00829f4057000bc20030680416d4700040060d00829f205700040060f0082c6405700040a6250082c1405700040060d0082c14f87000405c0d0082c14f77
  | 7, 1, 9 => 0x12c1c030680416057003fc200d0082c4405700040060105829fc0570004006580082c1400700040064a0680416057001f4060d05828747c70000c1a61058289c60700040060d00ae06405700040063e0682c74057000bc20030680416e270001020032c004163370006008100680444057000b81a01058989c05700040060706808140570000c1a010595c9c05700040060d0082d28057
  | 7, 1, 10 => 0x40060d8282c1405700034160a1d0889c05700041940306804640570041020032c004160a7000602003068049e057000bc200306804167b70012cda0105828a4057001f41a0105828447c70003820030082ca405700040060d0082e060570000c608f058289c05700040060d810043e057000407c0d0082c44057000102003058e8a40570040420ed06804160a700042000d2102c14057
  | 7, 1, 11 => 0x60d410018340205700020060d0100414057000bc30100183402327004282003068041405700040060d00c241405700040f2850082d2e05700040060d05a647405700040060105c20a405700040060f0082c4c05700040060d008c91605700040060d0082e0e05700010200105948440570001020030691816057000405c0d058287454700040060d0082e0c05700060200300898a4057
  | 7, 1, 12 => 0x4006a64782c1405700010207942804160570000c4e0d058287405700060200d0098c440570006020030687c740570004006010593ca40570000c1a8a0582a1e0570000c1a010593a1c057000bc200306804170d7000401a0105a644405700040060d2302cd605700040060d00ae04c057000421801058284405700010200306ba01605700040060d3202874057000be161001834020b7
  | 7, 1, 13 => 0x419403068044c05700040060d0082d64057000bc20030082c64527000401a010582a260570004006580082c3e33700060200d0087c4405700042240d0082c14057000bc200312804160a700040980d05828740570004007110680414057000401b102102c14057000a820310682c140570006020030680422057000401a01320284405700040060d0082dbe00700040060d0082c14007
  | 7, 1, 14 => 0x40060b0f8e8a40570c0102003068040a3380006020038b80414057000401a0105c584405700040060d0582a2a057000bc966d06804160a7000bc20030d004160a7000bc1c1001834020b700040060d0082c1514700070060d0082c147c700040060d008991605700040070200828a4057001a820030082ca40570009c1a010582844057000405c3e0680416057000bc081001834163a7
  | 7, 1, 15 => 0x40860d0582a3c0570000c7c0d0082c9c057000414e0d0082c4c05700474200306804141d7000407c0d4280416057000401a0105c70440570004006010582a360570004006010882ca40570c040060d008280a00800060200306804be05700040020b3194844057000bc0810068041622700040060105c68a40570004007190082ca40570046020030682c74057000bc30100183402267
  | 7, 2, 0 => 0x40060d05aec7405700040060d0582a4805700040060d1b02c1405700040a6580082c1433700040060d91844160570004006250082c6405700042440d0582a42057000401a0105c804405700010200306808020570002030032c0041405700040020b0f9484405700040060d2302c3e057000bc2003009901452700040060d21104140570006020032c004143370047c30030680414057
  | 7, 2, 1 => 0x40060f058287405700040060d0082e4e0570004006010597ca4057000424c0d0082c1405700040060192828a4057000405c250082c14547000bc20030082c4c52700040060d00b4814057000602003050e8a40570012cda0d0082c6405700040061a0082c6405700040620d0082c1405700060200303834140570001020030680482057000100601059489c057000bc200306804164f7
  | 7, 2, 2 => 0x602001051484405700040f2850082c3e05700040060d0082da2057000602003069181405700040060d0598874057000401a0b2f8e844057000410a010582a5a057004b0200306804172b7000b81a01058289c547000401a0105aec440570001020430690816057000a8060d4502c3e057000401a0105ca84405700060200306804dc0570004252030680416057000401b280582844057
  | 7, 2, 3 => 0x405c0d2302c4c057000400601320c8a40570006021320680414057004c42003068041605700040060d05a74740570004260030680414057000401e01058284405700040060d0082e5e05700040060d5c02874057000bc200306c08020a70000c1a0105a649c05700040060d0082e5c057000bcd41001834020b700040a60d0082c1405700041a60d0082c140570004006190680416057
  | 7, 2, 4 => 0x60060d0087c9c05700040620d0082d1205700040060105948dc057000401a010589a6a057000bc200306804220b70004006010582a69337000401a0105a74440570004006250082c4c057000401a015c028440570000c4e250082c14057000bc200d0082cc6227000bc200306c64020b7000bc20030682c3e3a70000c1a01320289c05700040060d0882c0a60700040f2851b02c14057
  | 7, 2, 5 => 0x40073b0082c1405700040064605828a4057000401a010582a740570004007390680416057000a8060d4502cae0570012cda0d0082c4c057000419403068287405700040061a0082c4c0570006020794280414057000bc200d0082c3e2270e040a60d0082c1405800040060d05b50740570004007380082c1405700040060d9b8041405700040060d00cd8160570001020030680416007
  | 7, 2, 6 => 0x41940d008284405700040060d010043e057000401a010589a80057000bc301001834143a7000401a0105b504405700040060d8100464057000bc080306804164e70004006850082c1400700040060d05b887405700040a60d1202c140570002006550082c14007004fc20039f004160a700040060d0082e7a057000602003068051205700040060d050e91605700040073c0680416057
  | 7, 2, 7 => 0x40060d0082e880570004006304782d1205700040060d0082e8605700040060d059ec74057000bc3010068041422700040068f0582a84057000401a0105b884405700040060d009043e0570000c020b0f9489c057000a8068a05828a405700040060132098a4057000401a010508916057000bc200306804165f700040060d1b02d2e057005042003068441605700040062c0680414057
  | 7, 2, 8 => 0x401a01059ec4405700528060d0582a92057000bc20030582874527000400602008280a3370002006550082c3e05700520060d0082c14057000102003068d8160570000c020b29138ec05700040860d2102c3e057000602003068052e0570805c620d0082c1405800040060200a3c1405700040060105a24a405700040a60d0082e8e057005181c10018340205700040060d0082e8a057
  | 7, 2, 9 => 0x40060d00d4014057000bc200105828a4227000bc200306918160a7000202003010041405700040060d810044c05700040074f0582a9c05700040060d0082dfa05700040060d0082e9a057000600601051489c05700040060d0082e98057000bc200306804166e70000c1a0b2f8e89c057000602003068c87405700040074b06804160570000c1a0105aec9c0570001020310680416057
  | 7, 2, 10 => 0x40ba0d0082c140570004007530082c1405700040860d2102db0057003fc200306804160570004006010582aa405700040620d4782c14057000415c0d0082c1405700040060d309041460700040060105a5ca405700020065906804140570004006580082c64337000602043069081405700060200d008c84405700040060d0082ea2057000102053068041605700040060d0082c3e007
  | 7, 2, 11 => 0xbc060d0082c3e4e700040a6850082c14057000bc540306a28160a700040060b190e8a405700040060d3c004220570004006560682c3e057000400625058287405700060200306804d605700560200306d5c1405700040063e068041605700040060200828a405700040060d00d581405700040060d0082c155570000c1a0105a749c057000102003069841660700550202e06804160a7
  | 7, 2, 12 => 0xbc2003068041689700040075e0082c1405700040075d0082c143370002030040183402057000bc207942804160a700040060d0582ab8607000bc20ef06804160a70012cda0d05828740570056c2003010041405700040061a05828740570001020031823c1605700060215a06804140570003820030682c74057000bc20ed068041626700040060d0082eb205700040060120828a4057
  | 7, 2, 13 => 0x403401058284405700038200d0082c440570006006010514ac405700040060d0082ec205700040060db002c1405700040060d0082ebe057001a8066d068041605700010200d058e84405700040864205828a405700040020b191484405700040060d2302c64057000bc060d0082c9c76700060200306898740570000c1a0105b509c0570006020030680414007000404a010582844057
  | 7, 2, 14 => 0xa8060d4502c640570000caa01058285605700060200306804c605700042c60d0082c4c0570004006580082c4c33700040060d1b02c3e057000bc300306804144e700040060d3902c3e05700060200d0089844057000400664050e8a4057000405c0d2302c14547000400601059aca40570002030034280414057000203003180041405700428200300828a405700040060184828a4057
  | 7, 2, 15 => 0x40060d00da0140570000c1a01059ec9c05700040060d0082ace05700040060d0082acc05700040060b130e8a40570004002640514844057000203003068041400700040f2850082c64057000bc2003068041697700040060105828a400700040060d0593c740570006020030f00414057000401a010582a6a54700040060d0082eca057000401a010582ac805700040620d0082c3e057
  | 7, 3, 0 => 0xbc060105828a44e7001a820030682c7405700040020b131484405700040060d2302c4c05700040060d0082e2c057000602003068d81405700040060db580416057005a8203e0680416057000bc20030682c643a700040065605828a405700048080306804160570000c4e0d2302c14057000401a010593c4405700040a60d0082c3e057005a4200306804160a7000bc200306808020a7
  | 7, 3, 1 => 0x40060d0082adc057000401a0b318e844057000bc204306908160a7000bc200d0082c6422700040060d8c82c7405700040060d0082e3805700040060d00db4140570004006010598ca405700060060d008c89c0570006020310680414057000603803068041405700040060d3082c3e607005b006010582ac405700040060d810287405700040060d3c00414057000bc200306804820a7
  | 7, 3, 2 => 0x40060d0082ceb2b700060200306804ae057000bc200306804166b70006020530680414057005c00803068041605700040060d0082e40057000a8060d4502c4c05700040060d00dbc14057000203003068043e057004602003068041605700040060d0882c740570002020310082c14057000bc10032a804160a7000401b0200828440570004006304782c3e057001a8200d0082c44057
  | 7, 3, 3 => 0xc4a01058289c05700040060105948ec057000602003069841460700040060d1a0041405700040060d0582ae973700040e6030082ca405700040063605828a405700040067205828a405700040f2850082c4c057000bc20030680417727000401b190082c4405700040060d010046405700040060db88041605700040060d00b1814057000401a0b0f8e84405700060202e068044c057
  | 7, 3, 4 => 0x40060d0597c74057000401a010582a817b700038060d0082c9c057000bc20030682c4c3a7005eaf20306804160a7001b41a010582af005700010060d058e89c05700040060d0082eee05700040060d4682c1405700040060d00904640570000c020b191489c05700040620105828a405700040060d00dd81605700040060d0082eea057000401a010882c440570004060314782c14057
  | 7, 3, 5 => 0x40860d2102c64057000401a01be028440570006020031823c1405707040060d0082c0a338
  | 8, 0, 0 => 0x40060d00df8160a02c0005e1001834020b19016000000800c1a015c0280ae000800c1a012302c1405800040060d9182c143a02c000961001834020b1301600010018340211058280b0000400c1a01058289c05800040060d0082c140595c0002003be834020b0501600010068041663050880b00000040060f0082c140570001020030680416052a4000200306c64020b0501600010019b41a010587c0b0000800c020b050e8a4058
  | 8, 0, 1 => 0x40065b0682c143a02c00020032c034020b0f8160001001834160a1d014c100000040060d008291605700020060d2a804160a02c000200306804160a9a8160000008328060d008280ae0015040060d2102c14058000a8060d00a28160a02c000200306804165f05016000101700c1a46058280b00008034020b050898205800010060d0082c144e02c000200d91804160a110160000017840060d0082c3ee0001834020b051489c058
  | 8, 0, 2 => 0x40060d0082c154002c000205b06804160a110160002f0800c1a01058980b00008034020b050880a60800040060d0082c140541c000081001834020b1101600010019b4020b051480b00017840060d0082c143a8000005e180800c1a01053800200306804160a878160002a02040060d0082c0b0000c041ac030680414058000bcfa1001834020b054000960336834020b050160001001834020b055fc0b00000040060d0082dc4057
  | 8, 0, 3 => 0x41ac030082c145202c000200306cf8020b050160014a0800c1a0b050e80b0000800cb001058280a3380006020032c034020a02c000200306804160aa101600010018370001058280b0000800c1a010587c0a54800000200306804167b02b8002003a7834020b05016000180800c1a013a8280b0000800c1a01058280a7480010c060d0082c144e02c000200d49804160a110160001001834020b051b80b0000800c1a7f0082c14058
  | 8, 0, 4 => 0x400601059d4145202c0005e10bc80c1a010582a000040800c1a0105816570000800c1a0105828f83380012c20030682c143a02c000200306804160a9a0160001001834020b190e80b00000060200306804640570002020032c004160a02c00020032d834020b3a8160007d0800c1a01058c80b0008f840060d0082c1405800258200306804160a02c000002f0800c020b05149c0010018c01a0105a240b000ac06020030680414058
  | 8, 0, 5 => 0x10202e01834020b02c0005e10019b41a010582a000180800c1a01050143b00008610060d0082c1405800040060d0082c1405c1c002022f0800c1a010582a00010c100c1a01058280b000c0840060d0082c140580012c200d0082c142202c00020e606804160a1101600010218340242058280b000018364601058289c0580004006580082c145202c000301001834020a02952000040800c1a010882c0b00008370060d0082c14058
  | 8, 0, 6 => 0xbc200376834020b054000fa1001834020b130160001001804160a29014a90000800c1a010587c4405800040078606804160a02c000081001834c2010581600010018370a01058280b0000012cda0d0082c140570000020030d004160a02b800000e0800c1a0105815c000002040060d058e80ae0015040060d0082c3e0580000020030082c645202b802f41001834020b05016000000800c4a01058280ae000800c1a010598c44058
  | 8, 0, 7 => 0x40065606804160a02c0005e1001834160a1d0160001001834020b053cc0b0000196c1a01058289c05800040060d0082c155c02c000060d0082c144e029820002f0800c1a014a82c1500002040060d4280416058000bc20d601834020b054000200306804161f2701600000020401a01058880ae00020400630068041605800040060d0082c4c3a02c0030e2f0800c1a010582a000101700c1a01059ac0b000000602003068044c057
  | 8, 0, 8 => 0x40060d0082c140599c0005e1006804160a11016000180800c1a01050880b00015040060d0082cae05800040063006a3c160a02c000081001834020b370160001001834020b055380b00017840060d0082cea0a80e040060d0082c140519c800200306804160a8f01600010c480c1a01058280b0000800cda0d0082c64058000a8301001834020a02c000001001804c80a29015c001001834020b051680b00001834020b0513b10058
  | 8, 0, 9 => 0x40f20306804169702c000200306804160a02e420000017840060d0082c64e000800f1e0d0082c1405800040060d0082c1405c74000200306954020b0f8160001001834038d058280b0000800c1b8c0082c1405800040060d0082c14e902c003161001834020b050160004b080b81a01058280b0000800f140d0082c140580000020030082c4c5202b8002003b1834020b050160002f0800cb00d0082c150000800c1a014002c14058
  | 8, 0, 10 => 0x12c060d0082c144e02c00020030082c1452110160013f0800c1a01058280b00017840060d0082c14548000405c0306804161f02c000200306804160abc0160001001c001a01058280b0000800c1b920082c1405800000200306c08020a02b8002003068046c0b050160002a0800c020b051480b000001a82003068041605700040060d39004160a02c0023a180800c1a0105016000040800c1a012102c0b0000800c1a010582b22058
  | 8, 0, 11 => 0x40060d42804161f02c000001006804161f11015c0010018c01a010587c0b000ca040060d0082c1405800040060d0082c159302c00008103c80c1a01058160001001834848f058280b00008034020b050892405800000200306804220b02b80020032c034020b190160001001834c2010587c0b0000800c020b051489c05800040066d06804162602c000001006804166311015c00000800c1b190082c0ae0000040060d0587c74057
  | 8, 0, 12 => 0x40603106804160a02c0002003068041632029520004b0800c1a010593c0b0000800c1b5d0082c14058000005e1001834020b13380000180800c1a0a1d015c00040800c1a0105814670000800c1a010598c1405800040f20342804160a02c000000401834020b27015c007d0800c1a0b050e80b0000c0405c03068041405800040060dcb004160a02c000200306984020b05182000040800c1a014782c0b000ca840060d0082c14058
  | 8, 0, 13 => 0x401a0105828742202c000200306c40020b050160001001a14020b05014670000c040060d42804140580000020032c004160a19b800001808034020a11015c00180800c600d008280b00004010200306804160580004006550082c145202c000fa1006804160a11016001970c040060d008280b0000800c1a010587c0a7c800040063000a3c160a02c000301001834c201050160001001834020b050140100000040060d0082cbe057
  | 8, 0, 14 => 0xbc200306804160a27400000100182c143a29015c00040800c1a01059480b0000800c1a012102c3e05800020200342804160a02c0001010018c0020b050160001001e601a01058280b000b5040060d0082c14058000bc200306804160a114000202e01804160a29016001040800c1a01058280b0000800cb00d0082c4c058000bc060d0082c144e02c00020030082c1452b1016000103980c1a01058280b000178a8200306804160a8
  | 8, 0, 15 => 0x4244030682c143a02c000200306807360b05016000103c80c1a010587c0b0000800c1a01058980a54800040060d0082c152d02c000101001834020b050020000306804160a27017350000800d0a0105828a405800000200105828a42202b8000010018348c0b05015c0010018c0020b051480b00008144060d0082c1405800043320306804160a02c0003010018340357050160001001984020b051480b00000040060d0082cdc057
  | 8, 1, 0 => 0x40060105828a4053e400020033f804160a290160001001834020b056200b0000800c1a012102db005800040066706804160a02c000204301834840b050160001001834028f0587c0b0000800c1a01058c84405800040f203068d8160a02c000200306a4c020b0501600010019b41a0b050e80b0000c040060d0090814058000401a010582844e502c00020030682c143a02dce0001001834020b051400b00015040060d0082c64058
  | 8, 1, 1 => 0xbc202e01834020b05400020030682c143a90816000180800c1a010522c0b0000000c1a0105938ec05700060207901834020a02c0002003ce834020b050160001036834020b050880b00000040f2850082c1405700010204301834020b02c000200306807380b050160001001834020b0f814670000800c1a01058c89c058000bc200306954020b054000000306804161f27015c001c0800c1a01058280b000000a8060d4502c14057
  | 8, 1, 2 => 0xc1a0105828744e02c000001801834020a27015c002f0800c1a610082c150003e80c1a01058289c0580004006010582a685202c002821001834020b05016000180800c1a01478280b0000800c1a01058280af780004006012102c145202c000002f0800c1a0b050e9c001001e781a01058280b000a5040060d0082c1405800040060d57804160a02c00020d601834160a1d0160001001834c20b05014c100004040060d0082c3e058
  | 8, 1, 3 => 0x40060d0082c4c2202c000205306804160a028ce0001001834aa01058c80b00017840060d42804160a800040060d0082c15a102c000200306e80020b050160001001b981a01058280b000000bc200d0082c14227000bc200318034020b05400020030682cea0a1d0160001001834039f058280b0000800c1a010587ca405800041ac0d0082c142202c001981001834020b05016000180800c1a01050146700015040060d0082c4c058
  | 8, 1, 4 => 0x60105828a44e02b800205806804160a11016000000800c1a0b190e80ae0017840060d0082c147c80004006014782c145202c000200306e88020b05016000101700c1a01058c80b000b50102003068041605800000200306808020a02b800200d0082cea0a110160001001834020b131380b00002040060d918041605800020301001834020a02c000207901804160a2901600010018340290058280b0000800cb00d0582874058
  | 8, 1, 5 => 0x43460306804160a02c000001021834840b05015c000008034020b190880ae000800c600d0082c64058000bc200306cf8020b054000200306908160a029820012c0800c1a01058280b0000800c1a0b050e80a54800040060f06804160a02c00030040800c1a01050160001001834c201058c80b0000800c020b051480a33800060200306804145202c000200306804160a3f0160001001834028a0587c0b00000040060d0090414057
  | 8, 1, 6 => 0x40060d0082c142b02c000200306804160ad2016000040800cb60d0082c0b0000800c1a550082c4c058000401a010582844052a4000081001834020b0298200010018f81a01058280b00017840060d00908160a80000010032a804160a02b800204301834020b0f81600010018c41a01058280b00004040060105828a4058002585e1001834020b054002b6180800c1a01050160001001834024105014c10000800c1a850082c64058
  | 8, 1, 7 => 0x40060d30804162602c002d81001834020b05016000180810c060d008280b0000800c1a0105e98140580000020030682c4c3a02b8005e103c80c1a010582a000000800c1a010582800e00080b8060d0082c4c05800040060d0082c1405d2c00020030082c145202cce000040800c020b051480b0000814c060d0082c14058000b8062706804160a02c040066d06804160a028ce4001001834020b19014f900009040060d0082c14058
  | 8, 1, 8 => 0x5c0200306804160a02c000200306a14020b130160002a0800c1a0b050e80b000000bc060d0082c144e700000200d0082c4c2202b800200318034020b130160014102040060d0082c0b0000800c1a012102c6405800040060d0082c1405cd4000fa0306804160a029f2000000800cac0d058280ae006b00c1a01058289c058000bc2003068051e0b0540000810018355e01058160017a17840060d0082c15000d3840060d0082c14058
  | 8, 1, 9 => 0xbc101001834020b054000541006804160a1101600003068041675051380b0000800c1a010602c140580006020035b034020a02c000200306804165f1d0160004b02040060d0082c0b0000800c1a01058280ba9800040060d0082c149202c000060d0082c144ed40160001001834160a1d0880b0006601020030680416058000401a01058284405bdc000001001834020b31815c002f0800c1a0105828670000800c028a05828a4058
  | 8, 1, 10 => 0xbc200306804160a29400020030680417ac050160001006804160a111380b0000800c1a014782c6405800000207301834020b02b8000010018346c0b05015c00000800c1a72058280ae000c040060d918041405800043560306804160a02c000202e06804160a02952000032c034020b051380b0000800c1a01058980a7c800040f20306804163202c000204301804160a290160001001834160a1d1380b0000800c1baa0082c14058
  | 8, 1, 11 => 0x40060dd6804160a02c000200306954160a1d016000080800c1a01058c80b0000800c1a0105829400580000c1a01058289c052a4000200306a88020b0501600010018340242058980b000960102003068041605800308200d0082c142202c001aa180800c1a01050160001001834020b19014670000000c1a01058c89c05700000203106804160a02b80020030682c15741d0160002f02040060d0082c150000800c1a010587c0a608
  | 8, 1, 12 => 0x40060d0082c645202c000200d2a804160a1101600010018344a01058280b000086b8060d0082c14058000405c030682c143a02c0005e040800c1a0105816000180800cb60d008280b000081e4060d0082c4c058004fc5e1001834020b054000301001834020a02982000000800c1a6105828c0e0017840060d00a28160a80004007230082c145202c000001017034020b13015c00040800c7c0d0082c0b00000040a60d0082c14057
  | 8, 1, 13 => 0x40060d3080416d402c0002003068041626028ce0004b0800c1a010587c0b00008144060105828a4058000405c0d0082c142202c000000306804162627015c0010d800c1a01058280b000000203003068041405700040060d3082c143a02c0005e102180c1a010582a000000800c608f058280ae000800c340d0082c1405800040060d00a3c162602c00020030682cbe0a1d0160001001834020b056bc0b0000004006670680416057
  | 8, 1, 14 => 0x42440306804160a02c000200306804c80a29016000100183403b2058280b00004040060d0082c4c058000a8060d0082c144e02c000200306805140b19016000100196c020b051480b0000800c020b051480a608000401a610082c142202c00020030082c1452280160001001834020b052200b0000800c1a0105829ca05800040060d4282c143a02c000200306807620b050160000008034160a1d0880ae000800c600d0582874058
  | 8, 1, 15 => 0x1c4200306804160a02c0000010019641a0105015c002f0800c1b230082c150000800c1a0105898a4058006d0200306804160a02c000204301834020b190160004b0c040060d008280b0000800e9e0d05828740580000c1a01058289db302c000202e01834020b051520001001834160a1d014f900080840060d0082c140580000c1a0105828444e02c000200306804160a02dce0001006a14020b050880b000080c01a010582844058
  | 8, 2, 0 => 0x10200306804163a02c000001802040060d00815c002f0800c1a010587c0b000021f42003068041605800040060d00a54160a02c000200306804160a908160001001834020b710280b0000800c1a4205828740580061c200306804160a02c0002003db034020b050160001001bb41a01058280b0000800c1a01da82c1405800040060d0082c14053bc000200d0082c1422029f20001001834160a1d5240b00008034020b0550044058
  | 8, 2, 1 => 0xfa0306804160a3e3800200306804160a6c816000102180c1a01058980b00000040063e0680416057000405c0312804160a02c0005e100196c1a010582a0001001834020b3d8280b000081e4060d0582874058000bc200306804160a304002a81001834020b050160001001edc1a01058280b00008130060d0082c14058000401a012102c142202c000200306804160ad40160004b0800c020b051480b0000800c1a014502c4c058
  | 8, 2, 2 => 0x202e06804160a2a3800060d42804160a27016000080800c1a0b050e80b00000034020b050889c0570000c600d0082c144e02c000200306807700b0501600010068051e0b050880b00001834c201058289c05800040060d05828740519c00000040800c020b29015c000001834160a1d1380ae00081e41a01058284405800040060105828a47e02c0005e180800c1a01050160002e01834020b051380b0000800c1a8f0582874058
  | 8, 2, 3 => 0x1020030682c143a02c000202e06804840b0501600010dd80c1a01058280b00000040060d009901405700040060d05828745202c000200306804160a02eea0002f25840060d0082c15000040401a01058284405800040060d05828754e02c0005e1001804160a29016000180800c1a02008280b00000040060d0082d3205700040060ddc804160a02c00020030680416320298200010019601a01058286700008034020b050880a338
  | 8, 2, 4 => 0x1020d601834020b02c000001026034020b05015c00103c8b81a01058280b0000800c1a01058280b7b8000401a8500908160a02c000081006804160a110160001006804160a290880b0000000c4e0d0082c1405700040060d0082c3e3a02c000200306804167b028ce0016c0800c020b051480b0000800f7a0d0082c1405800000301001834021f02b80020030082f4c0a290160007d0800c1a010587c0b0000800c1bbc0082c14058
  | 8, 2, 5 => 0x401a014502c142202c000081001834020b3a816000180800c1a01050e80b0000004006010587ca405700704200306804160a02c003801001834020b050160004b0800c1a01058c80b0000c1f42003068041405800040060d0082c4c05304000200306efc020b05016000102180c1a0105a740b0000800c1a01058280bbe8000005e040800c1a0105b800200306a28160a1d0160000306804840b051380b0000800d4c0d0082c14058
  | 8, 2, 6 => 0xc1a01058289c0519c000001001834165f1d015c007d0800c020b051480b0000800c1a0105f0c140580000020030680416bb02b800541001834c20b050160001021834020b050880b0000829c060d0082c140580000c1a014782c144e02c001841001834020b05016000040800cb00d0082c0b0003c80c1a01058289c05800040060d0082c15b302c000207906a14020b05016000102180c1a0b050e80b00008708060d0082c14058
  | 8, 2, 7 => 0x180800c020a29015c002a0800c600d058280b0000800c1a010582ae8058
  | 9, 0, 0 => 0x2040060d0082c140580800c1a0105828a405804040060d0082c140580800c1a01058280a3380000c1a01058289c0570800c1a014782c14058081e4060d0082c140580800c1a012102c140580800c1a01058280a7c80800c1a850082c14058000401a0105828440570800c600d0082c140580800c1a610082c1405800040060d0582874057080b8060d0082c140580800c1a550082c14058
  | 9, 0, 1 => 0xbc200306804160a708358060d0082c140580800cda0d0082c1405800040060105828a40570800c1a01058287405800060200306804140573e840060d0082c1405800040060d0082c3e05717840060d0082c14058000102003068041605725840060d0082c140580800cb60d0082c140580800c1a01058280a6080800c1b230082c140580810c060d0082c140580800c1a014502c14058
  | 9, 0, 2 => 0x800c1a01058289c0580800c1a01058284405815040060d0082c1405800040060d0082c4c0570800c1a01058280a54800040060d0082c640570800cb00d0082c140580800c1a01059d414058
  | 10, 0, 0 => 0x40060d0082c14057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0x3f0003ff00003fffffc3c1f0ffff007371ce65c71ffff9941c06feffffffffffff000000000000000001c01cdc73997fffffffff8701b9b3fffff000003ffc0000003ffff00000000000000001fffe000000078f00fc000ffc0000ff00ff0f07c3f87f8001f8000000000000000000000
  | 0, 1 => 0xfc000fc0000003fffc003fe00ffe0000001ce01fffffffffe0000660ff0003f0000000ffff000ff803ff800000000000007f807f878001fc0038f803e0f3f03c3c3c3001cef1f7007371ce65c7199999941c06e6cc000000e700000ffffcc000003f7ff8001f80007fffffffffffc01ffc
  | 0, 2 => 0xffffffffffc0000000003fff00007000000000000000000001c0000000fffc0ffff000ffff000007fc00600000000007fffffffff80001e3cfff00ffff0000003fffc03ff001f80000000001ffffffffffe0007f00000000e700000ff00ff00000330600000000007fffffffff80000000
  | 0, 3 => 0x1ff191c633471ccccccd7c7f23267e0007e0000001fffe000000078f00e3e00f83c000000000000000001f8001f80007fffffffff80000000fffff000000003ffffffc0000ffffe0007e0000001fffffe1ff007ff0000000e700000ffffcc000003306071f007c1e7fffffffff8039de3e
  | 0, 4 => 0x3ffc0000000000000070073000001c7000000001c068003f0003f00000000000000ff80000007e00000000000000000783e000000000000003fffffffffc0000000000007ffffe001ffffffe00007ffc0fffc0ffff000ffff000ff803ff9f81fff801f8007f807f807c1e03c
  | 0, 5 => 0x3ffffffffffffffffffffffffffffffe0000001ffff8003fe3e3ff83c000000000000000000071f007c1e7ff80000000039c00003fff03fffc000000000001ff00181f8001ff81ffffffffffe0f87f0c0000000000000ff00ff000000000001fe0001ffffff80007f801ffc0
  | 0, 6 => 0xffffffffc00000000000fff81f80000000001fe00001e0f87f000000000000000ffff00000003c78071f007c1e0007fff80000001e3cfc000fc0000000000000000000000000001ce0000198019800000660fffc00000000000000000fffc0001ffe01fffe00007fffff87ffe1fff
  | 0, 7 => 0x3ffffc0003ffffffc00001ffffe70073000001ffe00000001c068003f0003f0000fff0000fff007fc00600000073800007f807f800001983fc0fffc00fc003fc03fc3c1f0fe1fe07ffe007fffe01fe01e1f0780f3fffffffffffff0000fffffffc38607e01f801f800007f807f83e003c
  | 0, 8 => 0x3fffffff81f8001ff800000000001e0f800000fc000ffc0fff00ff00f0f83c0780700007c000007fffff800381e3efffff03ff03ffffc03fc3fffffe181f800000000000000001e0f800000ffe00fffcfc0f0f0f0c0073bc7c00000000007fffffffff80001980
  | 0, 9 => 0xe00e60000038e33333328380d0007fffffffffe0000000001fffffffc00003ffffffff0000000ffffc001ffffe000007ff80000007fffe000fffff000003ffffffffffffff00000000000001ffe000000000000003f00000ffff0000000fffff800007f81fe07fe07ffff807f807c1ffc3
  | 0, 10 => 0x39c038e333333280000cc181f8001ff80001fffffe1e0f87f0c0000000000000ffff00000000001ffffe00000000000000000000000ffffffc0003ffc0000003ffff00001fff81ffffffe0001ffe00ff800fffffc0fffffff0000fffffffc00607ffe000007ff8000000003fe000
  | 0, 11 => 0xfc0ffff9cfffff33ff33c3e0fcdffe07f800001ffe00000001f078003ffffff0000fff0000000ffffc000071f007c1e7fff87ff878039de3efc0e6ff9ccb8e3ffff32bfe0dffffe0007e000000199980001c0066c00e3e00f83cfc0fffff0c0073bc7dffffffffff8007fff8007fc01ffc
  | 0, 12 => 0xe00e6e39ccb8e3ffff328380dcd98000071ce640019999994000066cc0000000000ffffffffff00003ffe07ffe07fffffff8787ff803ffe3fe00e6ffffff8e3ffffffc380dffffe0737fce65c7199ff9941f06e6ffffffffffff000ff00ff0f07c3f8607e0007fe0000000000000000000
  | 0, 13 => 0x1ff001c6300000cccccc3c7f03260ff8c8e319a0000000001e3f919300000000000fff00000000000000007e00000000007f807f8783e1fc0e00e6e39ccb8e00000000380d00070073000001fffffffffe1c0680000ffe00f83cfc0f0f0f0c0073bc7df81ffff39ff1c666666507c1f9bf
  | 0, 14 => 0x3f0003ff00000000000000000007007371ce6400000000001c06e6cfffffffffffe38cccccca0e037367f81cdff399000000000000000000e00e6e39ccbfff3333328380dcd981f8001ff80001fe01fe1e0f87f0ff03fff003ffffffffffffffffffe07ff007ffe7e07e787e60039dfbf
  | 0, 15 => 0x3fff03ffffffffc03fffc1fffe181f8001ff800000001fe000f8000fffffffffffffffffffff000000000000000000000000000000000000fc0e6ff9ccb8e33333328380dcd981f8001ff800019801981e0f8660fffffff0000fffffff000fffffff8071f007f9e7e07ff87fe0039dfbf
  | 1, 0 => 0x3ff803fff00000000000000000001f8001ff80001fe01fe1e0f80003f0000000000000000000ff800001f81fff801ffff807f80787c1e03cfffff0000000000000000000000001fff81fffffffffffffe00ffffff8039bfe732e38ffffcca0e037ffe07e0007fe00007f807f800000000
  | 1, 1 => 0x3fc00003c000fe001ffc01fff9f81e1e1ff800ff78fc0fc000ffc0000ff00ff0000033063fe33fffff8007fffffff8fe5ffffc707fc1f0c0000000003fe310e080000000000001fe01fe000000003800038e700000cccccc00e00336607ffffffffffffffffff803fffff
  | 1, 2 => 0xe00e6e000038e33330000380dcd801f8001ff81fffffffffffffffffc0000000000000ff00ff0f07c3f87f81ffc73997ffe66666507c1f9b303f00fffffc003fffffffc1f0fff8000001ff80001fe01fe000007f0ff001ff000303f0f0f0f3ff8c4383ffffffffff8000000000783e0000
  | 1, 3 => 0x39c0000333333000000cc181f8000318038e666666be0f81903803980e700e38cc00cc00e0373063fe3238c668e38019802f8fe464cfc0fffc00ffffc00000003e0f0007ffff8000000000000001fff800000fc00018c00003300330f07c0c8000000073807ffe60066000001983
  | 1, 4 => 0xfffff03ff03ffc0000003ffff0007ff807e0000001fffe001fff87ff3ffffc00000fff0000000ffffc00000000000000007ff800000001e3c00000000000003c3c00000000f1e00000000000001fffe001e0007f000fc000e700000ff00cc0f07c3f8600000000007ff80007ff803fe003
  | 1, 5 => 0xe0000e00000003fffc0003800cd801f80000001ffe0000001ffff80000e3e00f83cfc0fffffff0073bffe07e3200c668e3999999af8fe464cffffffc63fc0000000003ffff33e7e07ffe007fffffffe01e1f0780f0000000e700000000000000000000001c00739871c6666665000199b3
  | 1, 6 => 0x3ff803fff3fffffffffc01cef1f01c7c000001ffe000000000e70003f03fff003ffff00ff00f0f83c079f81cc000007ff80000007fc1a000ffffffffffc0000000003ffff0007e07ffe007fffe01fe01e1f0780f3f039bfe732e38ffffcca0e037367c01cdc73990007f807f800001983
  | 1, 7 => 0x330000000000cc07007301c061c7199999941c06e0cbf039bfe732000000000000000001ffe00000007ff80000007ffe00001ff1900000071c0000003c7f200070073700065c7001980141c0680c00fc00018c0fffffffffff07c0c80071f007c1e7e078787860039de3e
  | 1, 8 => 0xe00e60000038e00000000380d00001fff81fffff81e1e1e1800e778f87fc64718cd1c73333335f1fc8c9800001fffff8007ffffff80001fff00000039c0000330033000000cc1800007ffffffffffffffe00007ffc0000000000000fffffff0000000007ffe07ffffe07878786003ffe3f
  | 1, 9 => 0xe00e6e00003ffffffc000380dcd87007301ce65c7000019941c06800c0fffc0fffffffffffffffffffffff81cdff3997fffffffffffc1bfff03fff03ffffffc0003ffc01ff00181c7c01f079fffe1e1e1800e778fb8039800000e3800000000e034001c01cc0000071c7fff8000701a000
  | 1, 10 => 0xe00e6e39ccb8e33333328380dcd9ffffff1ce65fff9999995ffffe6cfffffc0f83cfffffffffffffffc7dc01cdc7399000660066000001983ffffffc00ffffc0000003ffff00001c7c01fff9f81ffe1ff800e77ffff03fffe73fe38cccccca0e037367c01cdff39ff1c667fe678701b9bf
  | 1, 11 => 0xfc0e6ff9ccb8e33333328380dcd9800007ffffe001ffffffe00007ffc0fffc00000fff0000000ffffc001ffffe000007ffff800007fffffc000000000000003c3c00000000f1e0000001ce00001fe019800000660ffffffffffffff00fffff0fffc07e0000000000000000000000000000
  | 1, 12 => 0x38f803e0f3fffc3c3ffc01fff1ffe0007ffffe001fffffffff007ffc00003f0000000ffff00000003ff8000000738000066006600000198303f0003ff00003fc00003c1f0fe07007371ce65c7199999941c06e6cc0fc00000000000000000f07c0001c01cdc73997ffe67fe678701b9b3
  | 1, 13 => 0xe00e6000003ffc0000003ffff0000000001ce0000198019800000660c0000000000fff0000000ffffc001c01cdc739971c7ffffff8701bfff038f803fffff03c3c3ffc01cef1ffe0007e00000019998001ff0066c000000000000000000000fffffffe00000073800007f807f878001fc3
  | 1, 14 => 0xffffffc0000000000000000000000ff8c80000038e666666be3f90003f03ffffffffff00fffff0f83c07e071f007c1e7fffffffff8039de3e00000fc00fc00003fc03c000001e0000001ce0000198019800000660f8039b8ffffe38ccccfff0e037367f81fff80007ff807f80007c1e03c
  | 1, 15 => 0xe00e6fffffffffffffffc380dfff81fff81ffffffe0001ffe00ff800c00003fffff000fffffff00003ffff81cdff3997fffffffff8701b9b300000ffff00003fffffc00000ffffe383fe0f8607e00001e7ff188707f1c1ff07c30000f0f0f3ff8c4383ffffffffff8000000000003fe003
  | 2, 0 => 0xe00ffe39cfffff333333c380fcd9fe07371ce65c7199999941c06e6cc0fc000ffff000ff00ffff07c3f8607ffe07ffffffffffffffffffffffc0e60000038e00000000380d00001c7c01f079f81ffe1ff800e778fbffffc00000ffffffffffffffffffffe0007fe00007f807f87ffe1fc3
  | 2, 1 => 0xfc0fffc00fc00000000003e0f01e0000001ce0000000000000000660c000000e700e38cccccca0e037367f8001f80000007ffffffffc01ffce00e6e39ccbfffffffffc380dcd981fff81fffffffffffffe00fff8fc0fffc0f83cffff0f0f0c007ffc7dc01cdc73997ffe6667ff8701b9b3
  | 2, 2 => 0x3fffc003c000ffe700737fffffc7199999941c06e6cff03fff003fffffffffff0f83ffffffe01fffe0000000000000000000fc000fffffc003ffffffc0000fffffff3000001c700000001fffe8000003800e030e38ffffcca00033c7df8000000000007f800007fc01fc0
  | 2, 3 => 0xfc000000003fffffffffffe000007e07ffffffffffffffffe1f07ffffffffffffffffffffffff0073bc7c0000007fe00007f807f800001fc303fff03ffffffc000003c01ff0018007301ce65c7198019940006e60f8039b8e732e38ffccffa0e037367f81ffff39fffffffffff87c1f9bf
  | 2, 4 => 0x3f000063000000000003c1f03207ffff80007fffe000001fffff80000e3e00f83cffff0f0fff0073bc7df81fff801ffff800000787c1e03ce3fe6e3ffcb8e3ff33febf9fdff9ffffffe007fffe01fe01fffff80f3f03fc00000fff00000000f83c001c01cdc7ff971c7fe67fd0701bff3
  | 2, 5 => 0x1ff191c6334000cc00cc3c1f03200ff8c8000000000000001e3f90000000000ffff0000000fff00000007ffffffffffffffffffff8701b9b3e00e6e39cc8000000000000000007007371ce65c71ffffffe1c06e6cf803980e700fffff00ff00e03730607e0007fe00007fffffff83e1fc3
  | 2, 6 => 0x3ff803fff3f03ffc3ff001cef1f0000001ce0000198019800000660c0000000000000fffffff00003ffffffffffffffff80007ff803fe00303fff03fffc0000000000000000071c7f000001ffe00000001ce780007fc6400000fffffffffff1fc8000071f0000007ffffff8000039de3c
  | 2, 7 => 0xfc000fc0003fffffffffffffffff80000000000001fffe001ff007ff3f039bf0000e3800000000e034001c0001c73800007fffff8070019b3fc000fc0000003ffffffffe00fff8000001fffe001ffffffe00007fff8039800000e3800000000e034001f8001f80000007f800007fc01fc0
  | 2, 8 => 0xe00e6e000038e00000000380d00001c7c01fe79fffffffffe00e77efc7fc67fffff0000000000f1fcbfffc01cdffffff1c66666650701bfff1ff191c6334000cccccd7c7f23260007f80007fffe000001e000780038ff9b8fff2fffffffffffe7f7fe7ffffffffff8007ffffff80001fff
  | 2, 9 => 0xfc0fffc00ffffffffc03ffe0fffe7e0007e000000001fe0001f0000f38039800000e3800000000e0340003fe3238c668e3800019af8fe464ce00e6e39ccbffc0000000380d0007e07ffe007ffffffffffe1f0780f00000000000fff00ff00f0000000000000000007fffffffff80000000
  | 2, 10 => 0x380003e000003fc03fc001c0f0101ffc81f1fbf8fe1e1e7a00ff78fbffffff000000000000000000000000001fffffffffffffffffffffff03fff03ffffffffc03ffc01ff00181fff81ffffffe000000000ff8003ffffff18fffff00ff00fffffccf80000000000000787800000001e3c
  | 2, 11 => 0xfc000ff9c0000330033000000cc1fe0007e0000001fffe001ff000003ffffffffff0000000000ff80000000000000007ff807f80787c1e03cff8f8ffe0f3ffffffffffffcefff01ffc000001ffe0000001e0ff0003f03fffffffffffffffff0f83fffe07ff007ffe7ffffffffff83fdfff
  | 2, 12 => 0xfc707fc1f0c0fc003c00ffe310e0fe383fe0f8607e1e1e1e7ff1887078039b8e732fffccffccf0f83f37e001fffffffffffffffff8001fffffc000000003ffc0000003fe0000000000000001ffe0001ffe000000007fc64018c01c73300330f1fc8c8007e0007fe00007fffffff83e1fff
  | 2, 13 => 0x38f803e0f3f03c3c3c3001cef1f7e0007e00000000000001ff0007000e3fc0f83fffff0f0f0f0073fc7c07ffe07fffffffffffff803fe003e00e60000038e3fc03fc0380d0007fffff1ce65ffffffffffffffe6cc0000000000ffffffffffff803ff807ff007ffe7e078787860039de3e
  | 2, 14 => 0x1ff191c633471c0000003c7f2000000000000000000000000000000007fc64700001c73333000f1fc8c99fffffffffffff807f80787c1e03cfc0fffc00fc0000000000000000070073000001c7199999941c06e6cf8039800000e3800000000e03400007e00000007ffffffffff83e0000
  | 2, 15 => 0x71ccccccd7c7f232601f8001ff80001fe00001e0007f03f039b8e732e38ccccccaff837366071f007c1e7e07ffffff8039de3e00000fffffc0000000000000000000000000001fffffffffffffffffc0000000000ffffffffff0000000000001fffff800000000000001fff
  | 3, 0 => 0xe00e6e39ccbffffffffffffffffffe073000001c700000001ff068003f0003f0000000ffff00000000001fffffff3997ffffffe657ffffffffc000000000000000000000000007fffffffffffff9999995ffffe6cfffffc00000ffffffffff00000001c01cdc739971c7fe66657f01bff3
  | 3, 1 => 0xfffffffffffffc0000000000000000000000000000000000000000003ffffc000000000000000f07c0001ffffe0000000000000007fc00000fff00ffff03fffffffffffff0ffffff807fff80001fffe001ff007ff3ffffc00000fffffff000ffffc001ffffe0000000000000007fffe000
  | 3, 2 => 0xe38fee3fcfbfffffffffc39cffdfffffffffffe001fffe00000000003fffffffffffffffffffff07c3f87ffffffffffffffffffffffc01ffc1c0191c003471c00cc01406020067ffffffffffc71ff99ff5fcfeffcc0fc000ffc0000cc00cc000003307fffffc7399000000000000000000
  | 3, 3 => 0x3c0000007ffffffffffc71ffff995ff06ffffffffc00000fff00000000000000007e00000000007f807f8783e000003f00039c000033003303c1f0cc1ffffffffffe000000000000000003ffffc00000fffff00ff0ffffc001ffffff80000007fff8007fc01ffc
  | 3, 4 => 0xffffffc0003ffffffffffffffffe71ffff1fffffff9999ffe1cffe6cf8ff9b8fff20000000000000000000000038c66800199999a8000064cfffffe3ffcbfffff33febffffff9fe0007000000019998001ff0066c00fc64018cd1c70000335007c8001c7fcc0000071c00000007f3fa000
  | 3, 5 => 0xfffff0000038e00000000380d0007e0007e0001ffffffe001ff007ff3ffc03fffc0000ff00ff0f07c3f87c7fcdc7ff971c66666650701b9b3fffffffff03ffffffffc3ffffffff0000700000001ff98001fc007fc3ffc03fffc000000000000000000007e0007fe00000000000783e1fc3
  | 3, 6 => 0x3f00000003ffc0000003c1f00007fffffffffe001fffffe1fff87fffffffffffff000ff00ff000000001ffffffffffffffffffffffffe000fc000fc00000000000003fe00ffe0000001ce00001fe01981e0007f0ff0003f0000000ff00000f0003f81fffffffffffffff807f87fffffc3
  | 3, 7 => 0xe3fe6e39ccb8e3333332bf9fdcd981f80000000000000000000000003fff9bffff2e38ffffffaffff7fffffffe07fe00007f807f8783e1fc303f0003ff03ffffc03fc3c1f0fe1fffff81ff80000000000000000003f000000000000ffff000ff800001ffffffffff8007f8000078001fc0
  | 3, 8 => 0xfffffe39ccb8e33333328380dcd9fffffffffffffffffe001fffffff00fc000ffc0ffffffffff00000001ffffe07fe07fffffffffffffffc3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff6affff51b6ffffffc3ffffffffacf77bde6dd75ffff994ff6ffeffffffffffff924aaaaaaf80002ad1e5befe7bddffffffffffafafb9b3fffff010803ffd5555543ffff54bda8245a5028925fffe000d74578f12fc892ffc0249ff00ff0f47d7f87fedbbfdeffc925555557c0001568
  | 0, 1 => 0xff6ddfef7ff6dbfffeabffe8affe696dbe9ef57fffffffffebabae60ff4923f2954492ffff000ffa2bff896c0095ee0124ff807f87a341fc0278f827e0f3f03c3c3c308bcef1f704f371ce65c7199999943c2ee6cfd65abdef1469affffcc07fb7ff7ffedbbfdefffffffffffffff55ffc
  | 0, 2 => 0xfffffffffffffffffffffffffffff04b1008400c3088888803c2ea24e4248a44200492ffff00049154007fedbbfdefffffffffffff5f55f7cb6d6ab75a51b6c03fffc02f7f01fedb4aed7bd7fffffffffffad07f010b4890f780249ff00ff0545d73072492b24a55ffffffffffa4a40000
  | 0, 3 => 0x1f6191c633471ccccccd787a23267e9247e52a8925fffe001d7457df2df3f6dfcbf924aaaaaaf00002851fedbbfdeffffffffffffe4a41568fffff010802490000000200000007fb247f7ba8db7fffffe1ffd57ff34248b4e70069affffcc05d1573076f9fb6fe5fffffffffffb5fdde3e
  | 0, 4 => 0x924959252affffffffffd2520000704f3008401c7088888803c2ea24ff4923f2954492ffff000ffa2bff897e44935a0124ff802a87a3ebfc3d2db7935aaffffffffffd7575441800007f7bfe001555555e000055a00b6dc0d6abdb65555aaf7fa295284c8904ca4a124ff807f82165403c
  | 0, 5 => 0x1b6d5555541ffff54bfffffffffffffffffffffffffffffffbf7ffdff924aaaaaaf80002ad16f9fb6fe5fffffffffffb5fdde3e0092201080000000000000055001edfdbedffd7fffffffffffafaff0d0b4880d680249ff00ff0545d51069252a914b5c927f80007fa101fc0
  | 0, 6 => 0x924956ca553ffd55555412520ab425f9124d680493fe00aa1e8faff0ff4923f2954492ffff000eba2bef96f9fb6fe5fedb7fffd57b5d15e3cfd248fca550002aaa80020000ab42049121ce004119801980282ae60fffda8042006db5555550ffffd52fffed5fffea36dffffff87fffffff
  | 0, 7 => 0x2db7fdad52db6aaa95400175ab5f96fb808401ffeaaaaaa0bebea24ff4923f2954249aaaa550805d6ad697e4497fe0124ff807f86a2ebdc3b40ddb400fedb556a957dd1f5555da06eda007fb6c01fe01e170500f12bedd2d7ebb6d0000fff945d438697e456a11f924aad52affa3eaaab
  | 0, 8 => 0x924959252ae492aaaaabcdadf54ba5f9125ff80493fe01fe1e8faff0d2fc892ffc0492aa55aa08b82aaa96f8d16fe4a36dffffff835fdde3efffff4bff03ffffd57fc3fffffeba5f91008400492aa00aa1e8faaa0dbffe9bfffcfc0faf0faca2f3befda5b6fa7bd5ffffffffffaeaeb983
  | 0, 9 => 0xe09e683188b8e33333328785d449b6db536d6a800000000016d6ffffc00003fbdff6dbfffffff7ffffffffffff26b55ffffffffffffffea97fffff935aafffffffffffffff54be96db808401ffeaaaaaa0babaa20ff4920094ab4925555aafffa29529681ba95ee06db552ad5005c15554
  | 0, 10 => 0xc09a6c39c8b8e333333287055cc1edf916dff80db7fffffe1fafaff0e4000240000492ffff00049000001ffffe02100492000000040000000ffffffdad53ffffffd543fffffff816db81ad576da0001ffe00ba800fffffc0d6abfff5555fffffffd52e05b6e021005b680002a8002ea003
  | 0, 11 => 0xf49fff79cffefb33ff33c7e5fcdffa4ff808401f7c88aa8803f2fa25fffffffffffffffffffffffffffff6f1fb6fc1fffb787ff8795f9de3efdbeeffbddbaebffff32bfedfffffe9247e52a8821dddc0013c0477e2de3e2df83cfd2fffff0c6bf3bc7dffffffffffedb7fffd57ffd15ffc
  | 0, 12 => 0xf09e6f39ccbaebffff3297c5dcd9a049171ce644119911994282ae68e49256494abffffffffff494800004fbfe4ff5fff6f8787ff917ffe3fe09e6ffffff8e3bbbbbbc785defdfa4f77bce6dd7599ff9943f2fe6ffffffffffffb6dffaaffff47d7fd697e4497fe0000550055040001540
  | 0, 13 => 0x1f6081c631030ccccccc387a2326069040610880000000001414119324925400000fff55555504948000097e4497fe0124ff807f87a3ebfc3e09e6e39ccb8e33333328785dcd9f96fbc9ad57fffffffffebebea24dbffe89fa3cfc0f0f0f0ca2f3bc7dc93ddcf39b71c66666650f4bf9bf
  | 0, 14 => 0xdbfb7dbffae492aaaaabe0000aa0304b130c62000000000002c2ee6cffffffffffff3ceeeeeef9e177bf7fb7ddff7bb410555544540001568f2df7e39ccbfff77777697d7dcd9edfdbedffd76dbff55fffe8faff0ed0376d003ffff55ff55f7fffd57edfff4dfffe7e47f787f65b7bffff
  | 0, 15 => 0x4bfb74bffaedb7fc03fffd1f5fe18169101ad004920001fe000ba800fffffffffffffffffffffc9482ad12492b24a55c92555555780000000fdbeeffbddb8e3bbbb32a785defda5f9125ff80493fe01fe1e8faff0fffffff6b54fffffff550fffffffecfbf4cffde7e4fff87fe3b7fffbf
  | 1, 0 => 0xffffffffffe492aaaaabe0000ab425f9125ff80493fe01fe1e8faff0ff4920000004925555000ffa295296c9bb6ca5fedb557fd5785c1403cfffff935aae492aaaaabe0000000016db81ad576da0001ffe00ba800f8279bfef76e38eeeecca1e177bf697e4497fe0124ff807f860241540
  | 1, 1 => 0x4920048a500003fc00003d080fe013efd13fd79f93e1e1ff845fff8fd2fc892ffc0249ff00ff0d45d7b861a411fdeff8005555557d050576c48302480d00000000000250110e081200012900493fe01fe0809000038258b8e710618cccccc01e17736605b6ffffffdb6d5557ff802eb56b
  | 1, 2 => 0xe09e6e18c438e33331100785dcd9a5f9125ff80db7feabfe1ffffff5c00000000002495500550747d5507e93ffc73997df666ee650fcbf9b74bf22fffffc927feabfffd1f5ff580000257b80001540154000005502400164000303f050f0535d0c4103ffffffffffdb6ffd57fffa3ebfeb
  | 1, 3 => 0xc0922c39c0186333333007055cc18db088c319238e666666bc2d01903827990e700e38cc44cc01e1773263a432384268c30019802d0d0464cb40ddb400ff6d803fc03c2e0a01e7ffff808401ffeaaaaaa1ffffaa5c2d800218c00413300330e0680c81a5b6e873807ffeeaaee82eaeb983
  | 1, 4 => 0xfffff4bff03ffffd57fc3fffffebfffb57ed6a8db7fffeaa1ffffffffffffd26b40fffff55550ffffffae4a0904940a2407ff800031515e3cb504824a05124bd7d4001ae8af1e6c9006c5280925fffe001fa407f012fc892ef40249ff00dd0f47d7f86000000000012480002a8002ea003
  | 1, 5 => 0xf0040f0844124bfffc0017c08cd825f91008400db6aaaaaa1ffffaa5c9e3e09f83cfc0f0f0f0c22f3bc7c04822008448e3888899ab0f442042d2482c215000000000028a8a33e5a06eda007fb6dfffe01e970500f1024890e700208cc00cc014157307c13cdc739971c66666650f0bb9b3
  | 1, 6 => 0xfffffffffffffffffffffafeefbf5be7e808001ffeaaaaaa0d7f72858901209001449200550000b828079ffffe021007ffaaaaaa87fffea976db6a6dad500000000002dadfffffa4ffda847ff7c89fe89e3f2fa2fff6fbbfef76ebaffffccadf177bf7e5befe7bdddb6ffd57ffaa2eb9a3
  | 1, 7 => 0x40922418c0082330011005055cc1f04f351cc65c7199999943c2ee2cfffffffffff924aaaaaaf80002ad1ffffe021007ffaaaaaa87fffea971f61900000071c444444387a2102704f3508465c7089988943c2ea2ce6da5669cebffffffffffe9680c816f9fb6fe5fff27d7d7d79179de3e
  | 1, 8 => 0xe09e683188b8e33333328785d44993eff93fd7ffc9e1e1f5e45e778f834820308440c31111110e1e88c9800000d94aa00000000000000156849b224bbd00823b8033025055ee1c924aff7bfffffffffffe929055a000002494ab000aaaaaaf000000004f3f44fd1e7e07878786117bfe3f
  | 1, 9 => 0xf2df7f18c43ffffffd5417d7dcd9f04f3018c45c7088899943c2ea24c02488042006db55555507fffd52fffffffffffffffffffffffffffff0092201080092400015400175001dbe7e93f079fffebebeb8d7f778fbcb7dc04200f3c44444401e175127e13cd2210075d7fffa202f8ba893
  | 1, 10 => 0xe9be6ebbdcb8e3bb3332a785def9ffffff1ce65fffbbbbbb5ffffeedfffffedfebffffffffffffffffd7fc13cdc739951466446650a0ab9a3fffffb508ffffd57fd57fffff55f93c7c37fbf9f81f5e1f5845e77dfbd27ffde73ff3ccceeccf1e177377c13cdef39ff1c66776678f0bb9bb
  | 1, 11 => 0xfffffffffffcf3bbbbbbe785defdc924aff7bff249555555e000055a00b6dc04200fff55555507fffd52fffffe935a07ffffaaaa87fffffd7b5048b4a051203ebe80008a8af1e2049121ce00411fe01980a82ae60edb7fedd6bffff00fffff0bdfc07e812440210010422002200a0aa883
  | 1, 12 => 0x278f827e0f3f27c3c3d708bfff1ffe9247f7bfe925ffff55fff457ff000003f2954000aaaa00000002ad1a5b6fa7bd5d9677557778a0ab9834bf224bff00927fc03fc3d1f5fe1f96fbf9ef77e79dddddde3c2ee6cc2d800000000411100110e0680401e13efe739dfdf667fe678f8bb9b3
  | 1, 13 => 0xe09e6010803bed5555541ffff54be04d361ce454519911994282ae60c00000000006db55555507fffd52fc13cdc739971c66666650f0bb9b3278f827f2fff03c3c3ebc8bcef1f7e9247e52a8925fffe001ff457ff00000000000000000000036b7d52e97e4497fe0124ff807f87a3ebfc3
  | 1, 14 => 0xffffffdad52492aaa80020000ab40fb0c88211238e666666bc3d10812d0376d94bfdb600ffaaf0b8280784f1f04fc1e7edfafafae35fdde3e00000b400fc00002a803c00000142169121ef00411dc01dc0282ae60f8279b8f7bbe38cccceef1e177367681bb6800a6db007f80005c1403c
  | 1, 15 => 0xf2df7fffffffffffffffd7d7defdc96dbc9ad576db5555ffe00ba800d0248bfffff208eeaaeef14157bd7ffffffffffffffffffffefafbdfb00000fef750002aaaaa800000ab424383a40f8605a00001e72818870520c0b607c30000a0a0a394044383ffffffffffc925555557c00ab56b
  | 2, 0 => 0xe09f7e39cefcf3333333c785dcd9fedf771ce65c7199999953c2ee6cd2fc892ffeb249ff00ffff47d7f8605b6e06b55fffaaaafffbfffea97fdbee0108038e11111102785d44993e7c13f979f93ffe1ff8c5f778fbffffc04200fff5555550ffffd52fffed497fe036dffaaff87fffffd7
  | 2, 1 => 0x2404824005000000000000a0a01e2049120c6000000000000282ae60d024890e700618cc44cc01e177327fa491fdeffa497fffd57ffd15ffce09e6e39ccbbef77777697d7dcd9dbeffdbfd7ffffffffffed7fff8fc9f7fc9fa3cfedf0f0f5c22fffc7fc5befc7bddfbee6667ff8f2fb9b3
  | 2, 2 => 0xfd248fca55124bfffc003fe8affe704f37fffffc71dddddde3c2ef7eed0376d003fdb600ff00f0b828079ffffffffffc925555557c0001568fd248fef7fc002aaaaabe0000ab47fff7008401df6aaaaaa1ffffaa5ed63b2dec36ebaffffcca6bb3bc7dfa490914a02497faa8007fd15fd4
  | 2, 3 => 0xff6dd9252afffffffffffffaa54a5a06eff7bffb6d55ff55e170555f3ffffffffffffffffffffebfbbefc8124497fe010477007700a0abdc3009b70108ae490000003c0055001a04d321ce454519801994282ae60f8b79b8f7b2e79ffccffa5e5f7367edbffefbdfffffffffffafeff9bf
  | 2, 4 => 0x9200082100000000000280803207ffff808457ffeaaaaabfffffaa5c9f3f49fcbffedf0f0fff22fbbc7c481ba4801fc9200000078141403cebfe6ebffcb9e7ff33febf9fdff9fffffda847fffeabfeabfffffaafed037400000db600550000b828029c13cdd7ff971c77667750f0bbdf3
  | 2, 5 => 0x1f6191c6334514cc88cd781a03240690400000000000000014141081000000094ab0000000aaf00000001ffffffffffffffffffffefafbdfbf2df7f3deee492aaaaabc0000890704f379ef77c71dddddde3c2ee6cfcb7dd0f780fffff55ff05f5f732697e45b7ff5924ffd57fffa3ebfc3
  | 2, 6 => 0x6fffa6ffff3f27ffc3ff38beefbf2169121ce00493ba01ba0a8bae60c0000000000000000000000000001ffffffffffdb6d5557ffc02eb56b02db7035aae4900002abc00000007beff808401ffeaaaaaa0ffffaa5e7da76494abffffffffffe9e884096f9fb6b40a7ffffffaa835fdde3e
  | 2, 7 => 0xfd248fca551b6ffffd543fffffff80000000000924aaaa000ff452a53f6fbbf6b54e38eeee4409e177bf7e5ac5e7bc836dffffff82fafb9b3fd248fca55124bfffc003fe8affe00000012956000000155e00000003c279804200eba55554405f175127fa491f94aa2497fff8007fd15ffc
  | 2, 8 => 0xe09e6e18c438e33331100785dcd9fbefffbff7ffffffffffefffffefc34821b29540000000000a0a0aed9c13cddf7bb71c66666650f0bbdfb0d2081c6334000888889682823260004a800057248000001e00000003effdfefffbffffffffffff7f7fe7ffffffffffc925555557c0001568
  | 2, 9 => 0xfd2ddfca5ff6dbfffc03ffe8affe5a0245a002892401fe000170500f3cb7de4d6abf3ceeeeeef1e1751261ec3218c668a2800019ad074464cf2df7f3deeffffffffffd7d7dcd9db26edb297ffffffffffe979500f2402564002bdb600ff00f09000001b6d2bb5ef5ffffffffffe4a41540
  | 2, 10 => 0x3c2003f200927fc03fc181e4f0113e7c93f17bf8be1e1e7a45f778fbffffffffff924aaaaaaf80002ad000001fdeffb6dfffffffbfffffff02db7035aaedb7fc03ffd0175001816db81ad576da0001ffe00ba800ef4b76f087fdb600ff00faba28cf8da490d94aa2407d7800051515f7c
  | 2, 11 => 0xfdb6affbd50823baab3025055ef5fe9247e52a8925fffe001ff457ff3ffffffffffdb6ffffaafffa2bff80000000000249002a80005c14014ffefdfff7ffffffffffffffeefff7ffff808401ffeaaaaaa1ffffaa5fd27ffffffffbeeeffeef1f97fbffffffffffffffffffffffffffffff
  | 2, 12 => 0xd8307d80d0c0d8003c00e74110e0a41812406800360a0a0a1ba1887078279b8e732ebaccddcca1f97f36e0012bfdeffc92555555780001568ff6dd000003ffd5555543ffaa54a0124a8129576da0001ffe009000007d864218c01c73311330e1e88c8897e4497fe0124ff807f87a3ebfc3
  | 2, 13 => 0x6faf86fe5f3f03ebc3c328bcefbf241002402800000000001280007009e3f49f83ffe4f0f0f0f22f3bc7d25b6f26b55ffffffffffa4aea003e2de6035a039e7fd13fc1797d449ffffff9ef77ffffffffffffffeedc00000000006db55555507fea9529ffffffffffff27d7d7d7d179df7e
  | 2, 14 => 0x1f6191c633471ccccccd787a232621691008400492aa00aa0a8baa20c7d864708441c73333110e1e88c99ffffffffffedb557fd57c5c1557cb40ddb400fe49002a803c0000014704f3008401c7088888803c2ea24f8b79804200e7955445505e5f5127b7f6f26b55fffffffffffebeaa83
  | 2, 15 => 0x30c444444187a210225f9125ff80001fe01541e8407f03f6fbb8e732ebaddddccaffb7f76e4f1f16fe5ffe07d7d7d79179de3e00000fef7fc002aaaaabc0000ab44924ac92957fffffffffeffffaa5c00000000006db55555504948000000000d94aa000000000000001568
  | 3, 0 => 0xe09e6e39ccbbef7777769ffffddbfedf7008401d74aaaa881ff6faa5ff4923f2954492ffff000c9002ad1fffffff7bb7ffffffeed7ffffffffd248000000000000000200000007ffffffffffffffffffffffffffffffffe4d6abffffffffffc9480001d37cdd77b971c7fe66657f1bbff3
  | 3, 1 => 0xfffffffffffffffffffff2520ab424900245280001540000100005503ffffc04200b6d5500550f47d5507ffffe021006db2aaa8007fd14a94fffffffffffffffffffffffffffffffb57fffa8925ffff541ff457ff3ffffe44200fffffff550ffffd52edb6d40210000000000005b5bea97
  | 3, 2 => 0xf7dfff7fefffffffffffdfffffdffffffffffffb6dffff55f920055a3fffffffffffffffffffffd7d7fd7fffffffffffffffffffffff55ffc1401914003461800cc01406020067ffffffffffefbffddffffcfeffed2fc892ffc0208ee00ee094157b87fffffc7399492444444540001120
  | 3, 3 => 0x492000000000015400003d0805407fffffffffff7dffffddfff6fffffffffc04200fff5555550c948000097e4406b40124ff807f87a3eaa834bf22439c009277403743d1f5dc1b6db536d6a80000000001000055a3ffffc0d680fffff55ff0ffffd52fffffffb5aa6db7fff8007fd15ffc
  | 3, 4 => 0xfffffffffffffffffffffffffffff16fbf1ef77efb9999ffe3cbee6cfaff9bafff2820aa88aaa80002ac00000038c66800111111280000448fffffebffcbfffff77febffffffbfe924704220925bbba001ff456ed00904401089145000033500480001d7fcc0210073caaa22a87f3faa93
  | 3, 5 => 0xfffff010803cf11111102785d449ffb6efe52a9ffffffeaa1ffd57ff3ffdabfffd4249ffaaff0f47d7fd7d7fcdd7ff971c77667754f0bbdf3fffffffff53ffffffffc3ffffffff49207452a0821ff98001fc447fc3ffdabfffd4000aaaaaa080002ad093644935a000000000005a1abfc3
  | 3, 6 => 0xdbfb7010803ffd5555543f5f5541fffffffffffffffffffffffffffffffffffffffb6dffaafffc0482ad1ffffffffffffffffffffffffffff6d2486ca5500000000002da8affe24d9125de80411fe01981e86aff0ff4923f2954000ffaa000f4203fd1ffffffffffffffffffffffffffff
  | 3, 7 => 0xebfe6e39ccb9e7773376bf9fddd9a5f91008400000000000100000003fffbbffff6efbffffffaffffffffffffe97fe05b6ff807f87a3ebfc3dbfb74bff03ffffd57fc3f5f5fe1fffffa5ff81249540154100005503f492240000492ffff000ffa29529ffffffffffc927fd5557fa101fe8
  | 3, 8 => 0xfffffe39ccbcf3333332a785dcd9fffffffffffffffffffffffffffff6fedf6ffebffffffffffc9482a81fffffb7ff5ffffffffffffffffd7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 452 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 452 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 452 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 452 then wireAt i else 0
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
  | 6 => 21
  | 7 => 526
  | 8 => 499
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb353f06e4cf0c2be451d096d7726d4dca38018fc7509e00b1bb3701a831fda4a79e54daa2aed9c4a1fcf7787218856155ca8975500f6b204f51bcdd2f7cea0e1e85173e10fada200c04c10406ee1ec403555a6c
  | 7, 0 => 0x218e6eda200418631fb643921f83d1e61f23ed1d1e7de7211e777df81e6a217b1e4bb9171c9097a41c8d0fad1c71e4881acd78dd19edad7f193f4ae41935201217c643f81749637516ff47ca16d9da4616d5794f16aed34e161547e01536f5a013b0aa6912b0971f12344f22120d0f3e11523d8b10f0ded70fd0eae90f951dac0d3721ed0d1410b50cf472090c51f0e90c19d8830c0893570b4e86960ac65b250a44ae240a35e04f092bffe90854b334080d9ecc07f001d1077c039806702c4b062a64c905adbcb605936841047e33be03b4ae7b03490a240285c8da01dfd2d501701e9d016d22d90139acb000fe0bba00e3454100bde8f6006f467400173993
  | 7, 1 => 0x3fe06fdc3f8ec7693e0eeced3da1925e3b41eb9b3acbca7e3a2551873a1361173a12801f399419c33969f3d63926d0fb391876fc37fc62793757743e375409f436e9b4de3674f5543547af68352a871634b1ebf2347febe233e5cd293366155232f95b2332e4f5e432788886325632be3204fa4d31cb1f3230e2f8b830be633530ba657c3065364c30166e862fce003c2f3605002ea2529b2e51cea52dc2b55f2d3c4e342c9b14692c51623f2be875e42b6264c42a9d14172a01efe629ffda8d29c92c4f299da084296dbe1528e734462792ed33277ca5ed27658a0526041914259602d1255ab8c6254d36b024dbb8c024b64aa3245a8f772409cb522271615e
  | 7, 2 => 0x62ccf2c46279d816624f41de620cfb826107235260c2b5c860ad96c65f0aed525e91c3d35e8fe5905e5e75555c2afb815bffbba95bf9ce315bce6d9b5bca7e095b5bdba75a25d2055a18f8a058ff5b21587d30345801c42a5756bf365613d8ca5476faa353ba1c825392541d53877f18537ca56d5340ee3e5127d968510786b550d842ac4fe2b4ad4fda814b4fbbe0534f9ad1f84f794c924e50438c4d9dd3c94d5727714cc975b84cbfb1264b1d24574aa191504a77870c4a1cc89e49d14abc498de1cf48eba98648d1af47470492d1467018b64634331746168c2a45d1dfad45553f88453a4809446036eb43dcc8b442b7951a421ddd714062af313ff50f15
  | 7, 3 => 0x80980f6f807220478031dae57fbbfeb07f7740317f16c98d7ed72b9e7ea358697e1641fe7d475ee27c23b9497b3c6fc47b1569587a804b167a7f985a7a7bde1f796f777579166a9a7900bbea776d562d775bb9297713c9a176ff402276689af47654765275b65fd374d11cd373dba243731551ac72562a0c721be5d971bb6861716ac3be708c04e06f8996a36f8639d26f70c6886f4173fa6ed9ebf36ec6e9996e6463096da50fba6cd6c8606bb3172d6b828e3b6b71051d6a2a681b69d17f0b69840b4f68f996fa686cbb42681828b067bc2ba96770f194673f4c286667d36466076d5265cb6ba3654c0fd9647651c3646f49c663e0daa363a8c23d63686534
  | 7, 4 => 0x9c542b6c9c1426b59b75d31c9b0e5f319ad50d409abd2e659a63a1d99a53094c9a383f6a99eba47299890587993a63059939ddbc98ede3119791c134966ae86f96673857965daa8995d7360a94f202d493dbdd18929de29c91ef0dee90fe0fbe9063591e901c17b58f9cdb348f4736618f0e14ce8ef38f198eec82708da15e9c8d38fc838d32f1478cd964bb8cd699228bd8affb8bd3b9018b8f72e68a6c67b38a2b5d9889a81592898c180c8985c13e882df267880948ff87e64047868e9052867a87588645f255861c2e0f85325e8685070f14845e76be84518e92842f35f48418d0d183d55b4e8338b34d829bc4ac81a4018580ffc97880b06233809ab383
  | 7, 5 => 0xbbfe3380bb878fc6bb34bab4bb3314debaa2c51eb9042b79b8e1ccfeb85cbcd7b777c4cfb678c9cab5f12616b5e76f9bb5c738d6b58526fbb55bb435b5582c3eb4d2b738b4c678f3b3e0c6e7b2de4f3db2ab3aa7b2a1d77eb20a6775b0b93c27b03607c1afa095e0af7b352aadf88a58adcaebecada2c284ac65e7a8ac52b293abfe9dd5abb50135ab951a5aab5b74a9aa5056b2aa1d5a1ca84c7657a79e54daa728b084a6c3aad8a637c91aa5df2d46a56db6dba543d05ca53e5d47a4dddfcfa4d3afe8a30fcab5a1bba7cca147638ea11191f4a0d8e4b1a0c97d869f73db939ef5815a9ee8402f9e937c8b9e5494c79d693aad9d66ebda9d4cdf899c545004
  | 7, 6 => 0xde2d2b8cdd777b33dd3d3700dca588b8dc3ecb7bdc16dd87db2d59dedae8fa02dac79d07da208f12da1b7230d8c02ba6d8ab8c6dd860e58bd7c9d0fdd7c0e84fd79fc674d5723b89d4a27a0dd40d082cd409145fd3e17c61d34f0269d2f06e18d2b771aad202a09cd1a91410cfdc693acebd5b67ce4da72fce26e2a9cdf784aecd3d5fe9cc478247cbedf5bbcbc0b069cb214f4fcab5d486ca9d48a3ca3cff01c9d6be69c8677298c7778c84c67ed741c56630fac55a2346c47709d4c45af3f8c41ba014c412c2bac403b7dac2cd0c77c1816788c15ab574c11c134cc0b3447cc047c27ec03e47a5c03691f8bf7ad17dbda6d551bd816734bd6812adbc9c0c5f
  | 7, 7 => 0xfb10c087f9deadd5f92eead1f8e60afef8b10098f85763bff75ce064f75b0221f642f83df5e99d22f5c085b6f55246cef4f61812f4cad83af4959a9af22a66b7f116c312f0b3f493f0af8180f0a61e59f05a6807ee573222ed853575ed5c2079ed10be9eecfba301ec93cc24ec0c0acfebbf6fd7eb935a2deb5b6847eab87239ea5ac554e9d2a346e9a35f3de8a59ddce8881260e85a06bfe835be74e7e545a2e7cf96f2e7a703b6e6b13fbde668c321e604cd1ce5d83bd8e5d309aae54b256de500e72fe47c4251e42b15fce3e840e8e36cade1e29286f1e24d3f82e123dac1e10ba643e0c3e70de08e32fbdfc005fcdf6f9a27dedfcd84de97e035de8d753a
  | 7, 8 => 0xffd52eb8ffa51c9eff32eff5fe5521f7fe172c6afde618fefdc0814afdb3b671fd9364acfd0dbf9cfce43c25fc26e643fb762a92fb3647f0
  | 8, 0 => 0x1f6c42e51f3737ef1f1de2f31e4a28f41cf51ab41cca14431c4f9d401c21cf931baa89ce1b7a5e6c1afe2ed51aea0a4d1a80a4a919056fde1795e897165c0719145fd9fd143b447a13741cbf133beb4812afea6012034bf411aa665d1134d98b11337061100673930fd78a7a0fc3b1df0f3fa5900f3ad1d20f0eb80d0dc84fe20d7d6c860c773f860c61d3620c5d09e50c0d30c80bfe0a830b15f2c70a39349c09de22d109cffd8209362f25091c8009090539cd08f35af2089092cb07c4f17b074f5184072f7f9a069910f8068a022604d9263804782a160455b239029f3d0302364b0c0207384501203cb5011ae94c00e490f200e34df100ddf2a300672439
  | 8, 1 => 0x3ef803273d79f0be3d6725923d4653de3d421e443cecc7523c72e43a3c5548163b772aa23ac240543a93fdb63a4ff2593a3de66b38e13390386f3fd6378e462f375cae6736b8da2f36a4a3bc3674907336650291360eea8235758c3a351a71ab34f241283415ef4933c6600132f7a62632d3b4783271372f31f62cad31cd2cc2316461b02ecb0af82e8161812e5ad0f42e4d59812dbc729b2d4e2c012d0125432c07c3d52a7f57d22a709c152a4383fa29cf964b29c14690298a64c9294fefd228d33cda281f543527dc96a027700177254a64ef25050bbd2406283b23d66c0123d4433c237cdf75224ab5592192b39b20fe59dd209f6777207f55312073dbac
  | 8, 2 => 0x611f4c9560e2837260de9ed760800df6606bdc575ffebdc45f42f66a5f0aed525f0070025efc72495e76f40d5df356535d9313835d2251fb5cd9d4965c09abb45b9300ff5b642e405ad63cb15a718fc25a3189ca586cdc5d5843cc14582c6ced57fe302e56d70d6f5628883b54faa4b654e7127f54b439e8547a381d53a138d552d9dbb352c743405288adbf528778155259d3f651e8ca485193eedc5146eedb4f47666b4d654bd94d60ad1d4d4d1ae64d1f0d0a4c197ce34b8bd0864979bcf248729a87479eb2bf47311ff74729fcca4719203d46710d2044bce07c44a1f91243ef3faf42a966054210a9cf416b83fa40fbaa51404f1c0b4004bb263ff68f7c
  | 8, 3 => 0x7e439ce07e1a41d17df89e587cd1c3137c5139427b34b1e67b0689127a915ed17a4a86af79e4cdcf789c2ad678684b4e77cb535676f5200b769239d8758352767579939173f5bfea739aba4d72973ea3723112c2722f1a60716e180b70c409cc706ee5426ffb47d66ff842d26fdeeb236f7703606ecbe70b6e6463096ddf9bf86d097f346c6fb5386c3fb0cc6c2af9786aad1ab569f7689d6990f250696c7d4d6905f1de687be4eb67226952670c27f966d67f93668492776673a3f365c297b665ac0cb8653f8376650d018564fe0ced63e0daa3637cf86f62fdb38362e4a824623d59bb61f6fab761c4ca0961ba2ea661acaf4061aab76f619d587e61705634
  | 8, 4 => 0xa3bc95ada2ac0e11a1f93924a08a9f8f9ea809f79e937c8b9e2ebeaa9ddc40279d99e6009d74f3089d4346a79c2db84899f3538199e605dd9980045f988a940b9856c76d971576b396d0746a96bfd52d95b644f095a5e4029510fdda93bd7363936e5d7d92b76c1d924c0e4491b43b41904481bd8fd5b8278f7b7f1a8e6174548d8d8c8c8d6196138d4cfa1f8cf9d90f8ca08ee28c39ef2c8bf9ac1f8af104c3897f98c887d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca847427a684515c628429fe23838f11738326c83f82af41db82912c5381825f168166b81280f8674380761e008065600a8059a2527fd0a08c7f4e6f717f3218677e66cd0b
  | 8, 5 => 0xc5abd77cc57e8c6bc401c7bcc3b2d527c35c2706c33e8f23c31a71ffc28895cfc2838668c1c961a3c1a17268c1666d39bf932072bf203be4beaa9bedbe46a967bcfc50b1bca76cc7bc493651bc2f8825bc1bf5eebbfe3380bbe65413ba5dd02cba0fad65b94a71c2b8d96746b873dd03b7687b7fb6d8d75bb6074455b4bc9425b3a73663b270e6dfb1c7f7b8b1c03c6db1835a13af18598aaed3962eaec60e88ada2c284ad5b52d7ad2b887fac905a35ac857047ac0707d9ac03c689abd6dc81ab24231eaaab0016aa8f5ebaa9dcb0daa8a06769a8836763a87d0737a854886da7d6ccb2a7b45779a7451c10a637c91aa5e1048ba44f8f04a443ceb6a4219285
  | 8, 6 => 0xe2b31bb3e2699555e18cd7c5e17f6a1ee11b01c6e0ad28e6e052c65fdffc3c88dfdc66f4df752a01df3041e7de2301cdddcd5c28dd4e61d9dd2676c2dcae7700dbe4cf51db22e5a3da67937eda40aaa2da3e4308d9ce1a0cd980a4dad965f631d8a178c2d85ec19bd76b586dd744e4e4d70629ebd6d9413cd6324223d58cc4afd56e1b5dd3360f72d2ef6187d2cc32a8d220727dd18f0176d12c9509d1273473d0c5d5bfcf2bfc21cee4c0d7ce88a557cdfdc547cdf784aeccf7257bccb1442ecbf8a2e1cb9ed109cb078035cacc134fca6f605dc9a9074bc9723d2ac8f9ad78c8df9adec88e04d1c7b2b977c74fc98cc6ff1725c6961c3bc665ab70c5b466f5
  | 8, 7 => 0xff4ee851ff42f187fe4a5a22fdae81a5fcfd74c7fcd07d12fc481500fbd7cab9fb7f6cb6fad91c3efa8ae9a3fa3b72c5f8213c27f7e6f7f4f6b1a46cf4ea3e47f4d53b27f4c26ffbf42ebc7ef3f7ad9df29d48ebf284aa95f2721ab8f1585dc2f1551f9cf110d2ecf0c94cbfefa22a00ef463ff4ef20aaeeedaebc5ded4cb68cecdca221ec49cb77eb9a0147eb387d72ea52f08fe8b74285e8083267e7ab016fe7919837e7484ecae6c9add1e6c5ad87e6b6c017e682d354e5b9d19ce59bb07ae591dc4ae4f1973be42de242
  | 9, 0 => 0xfbb07c3ff98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f1343d60ba2efa42271acd78dd15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2909200002120110032184324c0000ca2124000040508200e418a6218073101354c00000000000200000000000030a84100610c8324c0000c0a10400004240e2000000c8490030118354c0000602124000042440200002100b100210d8214c000084212400dc21484300
  | 7, 0 => 0x708080019018800000000000400008062000013203100000c0058800006481c400000000000000202091000000e01880000000000000030012200000000000080000058404000000c2020021484200000040710000000000000006480c4000060508200002024a900001844048000000000000000000000100000000010001903880000000142020000000001000a82a90000181410800000100c4000000101101
  | 7, 1 => 0x5080800000000080000000000000000000200000808808000000000000000000040000000002000044a9000000e02880000c21aa4000000000002000000000000108424800000d2024000000006101000000000000000000008000002c202000000000000014031000000000000800002022020040509200000000000100000000008000000000200038162000012a4a1000000000000800000000020002812200
  | 7, 2 => 0x8000002840000000000000000909200001a86a9000000e0488000000000002000000000100000000000000605880000010244000000012101000000b08080000028404000c0244000032412200002020510000000000008006c10a40000018122000000080880800c832480000000000020045514200003086a90000016048800000000c202000081220000208829000018c40480000000000040065109200
  | 7, 3 => 0x1c2010000101058800006ca28400000001210100014091000000000000800030804000000000001002306a900000000000080000014200000000000100000000008018c40480000000000020000016101000000000080000000008006c80c4000000000002000144a900000000384040000000002000000000200000000010004004880000000000040003816200000b0011000018021480000000000040000812200
  | 7, 4 => 0x180071000000040440400c2a104000000000002002024090000000000000000c80c4000036002200003006a90000000000008000001c202003000620000328849000001625480000000000020000000002000000000100000058404000002c2020000006101002026a9000000a424800008090a400000000000200000000010000000000400010144000030012200000140910000108424800000002c20200314c4200
  | 7, 5 => 0x8018845480000001aa202002640e200000046a90000000000008000110a40000000000010008009100000d82148000000000002006050c2000030864900001090588000000000004001651420000000050808000205880000000000040000000001000240b100000951008000000000000000000610100000000010000000000800000000040000000000000000000100019038800004ca284000005812200
  | 7, 6 => 0x1c031000000a05880000600244000000101101001806a900000000284040000000004000000000000000050800008521080000000000020060508200000324a10000000048404000702440000320c92000021220100000c025480000000000040015055200000000000080000000000006c10a40000300d5200000800910000000000008006c92840000000000020000c091000000000000000000000000006514200
  | 7, 7 => 0x1020510000119100800000000000000404c920000000030808000000000000000000020040406200000142010000188354800000001c202000000000100000808808000004840400002122000030109200000000000100000000008000000000400028d5200003006490000085028800006002440000000061010010a42100000000000080000000004000000000200000090808000000000800000000040000000002
  | 7, 8 => 0x22a8a10000016354800004282c400000000000000000000000018831480000c62024000000000001000000000100000000004004a80c4000000000000000000000080000000008000000c202000000a1010000000000800000000080000000004000000e101000000b0808010103880000c41aa4000000012100000000000000000018404000000c2020000000000000000000100000420400008621a4000026504200
  | 7, 9 => 0xb0808018440480000000000040001909200000000908080040354800004288040000008c920000032071000000003840400c0a084000000806200000b00110000000000008000302440000350d5200000000000100081058800000702440000464c0200000800b100000000000080000000004004040a200000000000100006048800000000000000038952000001460100000000000080000000002000000e101
  | 7, 10 => 0xc0354800000101440000214c0200002306a9000009525080000000000000000000000000008088080101058800000c02440000064062000000000000800d945080000000000040000000002001800b10000101048800000000000400460d5200000040310000000000000000721240000350d5200000040710000000000004000000000200610c92000000000000800000000040007024400000640e200
  | 7, 11 => 0x9080000000000080000000004000000000200000000000000000000400002022020026514200000140310000000038404000001c2020000000002000000000000019018800000501c40000610d5200001b0011000000000000800000000000000012101000000000000000028404000d20240000028c920000000030808000a01880000001aa202002541220000000000010000000000400000000040000012101
  | 7, 12 => 0x1c0b10000006354800000310a40000000000010001c0b10000099410800000ca284000000000002000000708080000058404000000000400324162000000c0b100000000000080000000004000000a10100000030808000000000400000000020006012200000000000080002058800000000000000624162000019064900000000000080000000002004241220000004091000010441480000000000040000012101
  | 7, 13 => 0x840800000000000800000000040062105200000000000080000000008004081c4000042109200000000000080000058404006c92840000314c42000001c2010000189404800000000000200028162000012a4a100000810188000000024202000281220000192201000000000000800000000040001840200000324a100000d5038800004281c40000000d510100000090808000000000800c22024000000000001
  | 7, 14 => 0x100016048800006001c40000615082000000009080800000000080000000002004310d2000013282100001191008000000202202000000000200000000010010101880000000142000002840200001806490000188354800000000c20200300062000032884900000000000080000000002000000e1010000000001000000000040000000004000000000200000050800000000000800808244000000012100
  | 7, 15 => 0x800b1000008104880000010244000000000002000000708080000000008002002440000360852000018005100000000000080000202202000000a101003028610000184324800002ca28400000000a101001328a100000d5048800000001420200000000000010a091000000000000800c41aa4000000000002000000000100000000008004c024400000640e20000000000008010103880000000000020000000000
  | 7, 16 => 0x242020000000001001806a90000018048800006c92840000000000010000000001000000000000000000002000000000100000000010011930080000000000020000000001
  | 8, 0 => 0x408800000005840400000000020000085100000000000000000048400000000000400000021000000042080000001004000000000004000010110000000000010000000000400000000000000000001000000000080000028400000001c202000000a1000000000000000003144000000000004000000210000000000000000004840000000000040000012100000000000080000000004000000c2020000101100
  | 8, 1 => 0x10000000000400000000040000101100000000b08000000000004000002c20000001011000000000000800003044000000004200000000000100000000010000002840000000000000000000002000000000100000000008000002c20000000411000000086080000003244000000014200000001610000000000000000004840000002022000000000001000000000000000000004000001c20200000c0100
  | 8, 2 => 0x50800000005840000001a82000000006100000000108000000000004000000000400000000000000064080000001004000000024202000001510000000860800000003840400000000020000000002000006a0800000000000400000000040000016100000000908080000254400000000c2020000000000000006488000000000000000002a200000008110000000200800000002840000000a82000000114100
  | 8, 3 => 0x800000000040000202200000000000000000050800000000000000000000040000040100000006008000000204400000000c20200000000020000000001000000084000000000002000000000000000000008000000840000000000020000000001000000b08000000000004000000000200000401000000000001000000384000000102200000000000100000868800000040440000001802000000000001
  | 8, 4 => 0x508000000048400000000c20000000951000000000001000000384000000202200000000e101000000508000000000008000000000400000c0100000000508000000104400000000c2020000000001000000908080000048400000002c20000000161000000003080000000000000000000002000000e1000000020080000000000040000212200000010510000000030800000003840400000000040000000002
  | 8, 5 => 0x708000000000004000021a20000000000010000000000800000000080000208200000000000100000090808000000000400000aa20000001011010000000000800000000000000000004000000610000000808808000001840000000000040000000001000006a88000000008400000001c20000000000010000001080000004044000000000004000010810000000600800000010040000000142020000000001
  | 8, 6 => 0x8088080000310400000001c20000000021000000062880000000000080000228200000000a1010000000001000000000040000000004000000a101000006a8808000001840000000000020000101100000006008000000000004000002c200000000000100000000000000001840000000000020000016100000006408000000000008000001c200000010110000000000008000021440000000000040000115100
  | 8, 7 => 0x2a880000000000040000000002000001610100000010800000003840000000000020000016100000006488000000430400000002c200000000000200000000008000004840000000000000000000001000000308000000000000000001c2000000040100000006208000000000004000000420000000000010000020080000000000080000024202000000000100000000010000000000800000142000000006100
  | 8, 8 => 0x80880000000000040000000002000000a100000000000100000254400000001c2000000012100000000a8800000002840000000000000000002100000006a88000000424400000000c200000000000100000000008000005840000001802000000012100000006088000000028400000012820000000c010000000070800000004840000000000020000002100000000908000000000008000002c2020000084100
  | 8, 9 => 0x708000000300400000000c200000010110100000000000000000000400000000020000054100000000b08000000000008000018a2000000000000000004a8800000004840000000000020000006100000000b080000004104000000000002000000a100000006a0800000000000000001802000000085100000004a0800000002840000000242000000040100000000b0800000000000800000000040000000001
  | 8, 10 => 0x100000000008000000000400000000010000000001000000000040000024200000000000100000000008000000000400000000020000006100000000b080000001044000000014202000000e1000000020080000000484000000000004000000e100000008288000000404400000002c20000000161010000000000800000384000000000004000000000100000200800000000000800001882000000006100
  | 8, 11 => 0x2a88000000424400000001c202000010110100000608800000001840000000042000000000000000000000080000058404000001c20200000d51000000000000000000000040000000002000000610100000000010000000000800000000040000108100000006008000000048400000000c20200000811000000020080000001504000000000000000000000200000000010000030040000000802000000000001
  | 8, 12 => 0x9080000000000040000000002000000000000000000010000021440000000000000000109100000008a08000000028404000002420000000000020000000001000000000040000180200000010110000000000000000043440000001802000000000001000006a880000000000080000190200000000e1000000042880000000484000000000000000000000200000600800000000000400000242000000000001
  | 8, 13 => 0x908080000038400000000000200000c91000000000000000004044000000024202000001610000000000010000000000400002102000000000002000000000080000000000000001c200000000610000000000008000002840000000000040000101101000000308080000000004000001420000000c4100000000000080000000000000000c200000010510000000000008000000000400002022000000101100
  | 8, 14 => 0x800000000000000000002000000000100000000010000003840000000000020000002100000008088000000058400000000000000001091000000007080000000000040000000004000000610000000808808000000000400001282000000101100000000908000000018400000000420000000000020000000000800000000080000000000000000a101000004208000000000008000002c2020000000001
  | 8, 15 => 0x1420000001041000000005080000004544000000080200000000610000000090800000005840400000000000000000000000008a880000000000080000024200000000a1010000007080000000000040000202200000000a100
  | 9, 0 => 0x1000000000080000000000000000000200000000000000000000800000000000000000000000000000000000000000000000000000000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 70 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 70 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_848 : ∀ i, 848 ≤ i → i < 852 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 848 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 852 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))))))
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
private theorem z8_624 : ∀ i, 624 ≤ i → i < 627 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 3 624 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 627 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919895141610023491453468016640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105498__k11_aux

theorem PEqualNP.Outside.V_meta_105498__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919895141610023491453468016640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919895141610023491453468016640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105498__k11_aux.upper, PEqualNP.Outside.V_meta_105498__k11_aux.lower⟩
