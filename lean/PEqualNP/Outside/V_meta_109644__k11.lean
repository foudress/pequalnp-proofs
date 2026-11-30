import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109644__k11_aux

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

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffa0ffa000000000a000a00000000000ffa0ffa000000000a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff0000000000f000000000000000ffffff0000000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa000000000f000a00000000000ffffffa000000000f000a00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00cccc0000f000000000000000ffffff00cccc0000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffa0cccc0000f000a00000000000ffffffa0cccc0000f000a00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_109
def pairsG : List (Nat × Nat) := [(13, 45), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (69, 101), (72, 104), (73, 105), (76, 108), (77, 109), (96, 104), (97, 101), (97, 105), (100, 101), (100, 108)]
def r1sG : List Nat := [13, 37, 37, 40, 41, 41, 44, 44, 69, 72, 73, 76, 77, 96, 97, 97, 100, 100]
def r2sG : List Nat := [45, 45, 101, 104, 45, 105, 45, 108, 101, 104, 105, 108, 109, 104, 101, 105, 101, 108]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [106829348941160]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa846655c
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c2222000022220000222200002222cccc000000000000cccc000000033000000330000003300000033008080000080800000808000008083333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xc671cd537f83f81ef90441fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd675dd577ffffebefb5455fffac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (40, 104), (44, 60), (44, 108), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (72, 104), (76, 108), (80, 112), (84, 116), (88, 120), (92, 124), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 40, 44, 44, 48, 52, 52, 56, 56, 72, 76, 80, 84, 88, 92, 96, 96, 100, 100]
def r2sG : List Nat := [60, 104, 60, 108, 112, 60, 116, 60, 120, 104, 108, 112, 116, 120, 124, 104, 112, 108, 116]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [110141017714792, 110175243233392]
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
  | 0, 0 => 0x781fe0f3e219e3f2a36ffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffaf3eab9ebf2a76fff5a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 45), (28, 60), (29, 61), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 60), (44, 108), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (69, 101), (72, 104), (73, 105), (76, 108), (77, 109), (80, 112), (81, 113), (84, 116), (85, 117), (88, 120), (89, 121), (92, 124), (93, 125), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [13, 28, 29, 37, 37, 40, 41, 41, 44, 44, 44, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 69, 72, 73, 76, 77, 80, 81, 84, 85, 88, 89, 92, 93, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [45, 60, 61, 45, 101, 104, 45, 105, 45, 60, 108, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 101, 104, 105, 108, 109, 112, 113, 116, 117, 120, 121, 124, 125, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [106898333200488, 48624958795836, 110141037161832, 106881003317360, 106881220438117]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe9d59288c529f8c4
  | 6, 0 => 0xeeaae7c2ce189fc0ab927ca78b63455073bf584e5765dfc413568186
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc00000000000000033003300330033003300330033003300c0c0c0c000000000c0c0c0c0000000033330000333300003333000033330000cc00cc0000000000cc00cc000000000303030303030303030303030303030308888888888888888888888888888888b3333333000000000000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000cccccccccccccccc03300330033003300330033003300330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x465105432105
  | 6, 0, 0 => 0x84321764621c76b8462168421a76846197684621068465176
  | 7, 0, 0 => 0x8462176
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
  | 0, 0 => 0xfffff80000003c3de07e7e0000079c6003fc1ff80600000781f83833321e71f1caaae64377fc00000000
  | 0, 1 => 0x3ffe00007000007ffffffc3c21f8181f333786383fc001ffff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffd572c127c3dea7efe4cccaf9d7e4bfc1ffa0649f0f7a9fbf93332be75f3caaae64777fffff55cb0
  | 0, 1 => 0x2a8d3ed83c2158101b333506283ffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd61221bdc3e03a50aed23dd2aa938d876423bffa328aca9e159f1e9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x45
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(18, 82), (22, 86), (26, 90), (28, 60), (30, 62), (30, 94), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (70, 86), (72, 104), (74, 90), (74, 106), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [18, 22, 26, 28, 30, 30, 40, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 72, 74, 74, 76, 78, 78, 80, 80, 84, 84, 88, 88, 92, 92, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [82, 86, 90, 60, 62, 94, 104, 106, 60, 108, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 86, 104, 90, 106, 108, 94, 110, 82, 112, 86, 116, 90, 120, 94, 124, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [112348664459368, 85891531827794, 112546638484080, 59572914508348, 81613747403858, 101387505259120]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf404c77b98711ed2
  | 5, 0 => 0xe4501ae2dabfe077bd99d9ed88bc7239769233776a1b29a2
  | 6, 0 => 0xfb022fcef1c05751ef1d8f74e20f5ce8c9dcc0d1ade52d549eb586be989b570177c76deb777b356654c670e04900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000a0a0a0a00000000111111111111111111111111111111112aaa8000222200002aaa80002222000055555555555555550000000000000000aaaa0000aaaa0000aaaa0000aaaa000154015400000000015401540000000002828282828282828282828282828282855555555444444440000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aaaaaaab414141400000000141414140000000000000000000000002aaaaaaaaaaaaaaad5550000555500005050000050500000aaaaaaaa88888888aaaaaaaa8888888955555554000000015555555400000002a802a802a802a80280028002800280055005500550055005500550055005500
  | 0, 2 => 0x1540154015401540154015401540156800280028002800280028002800280000005555000055550000555500005555aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a014141414141414141414141414141416aaa80002aaa8000000000000000000050500000505000005050000050500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0x1454048aa430c4558c4122a8680815434988a341cc45
  | 6, 0, 0 => 0x28613588c050d1531180a404d423014344cc46028683488c05a868091943404c48b8143440c4600d0133c8c050c4131180a1a1c62301aa1a0266
  | 7, 0, 0 => 0x143404c46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00000f3c0330036f32cb7000000ffc0dffffffc0000000ff00ffc0fc000003c0fc0f0cce20f3cebfc036c00000
  | 0, 1 => 0xffff0000ffc000003cf00000000fffffc03fc003c03aff00dbffffdffc0003fffc000f0fc003ce003c3f3c0ffc
  | 0, 2 => 0x3fc3c0c3f00300c0e0003ce3fc03fc00fc0ffffff0f3ce83ccc77c30c500ff000000000330003c03a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaab4ffff6331576f32cb7aaff4bffd4fffffffeabae7aaff4bffd4fd5682d3d4fd8f0cce25f3cebfffffeabae7
  | 0, 1 => 0x554b00009fc222817cf18000000551462abfd2fff53ffffffffffffffeaad3fffd855f0fcf53ff157c3f3d4ffc
  | 0, 2 => 0x2a83c0c2b00350c0e0553ce15402d000ac0fffffffffffc3ccc76830c5aaff4baac09e8331097c53a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9a2731a4e3134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
def pairsG : List (Nat × Nat) := [(13, 45), (15, 47), (18, 82), (19, 83), (22, 86), (23, 87), (26, 90), (27, 91), (28, 60), (29, 61), (30, 62), (30, 94), (31, 63), (31, 95), (37, 45), (37, 101), (39, 47), (39, 103), (40, 104), (41, 45), (41, 105), (42, 106), (43, 47), (43, 107), (44, 45), (44, 60), (44, 108), (46, 47), (46, 62), (46, 110), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 82), (67, 83), (69, 101), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 108), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 117), (88, 90), (88, 120), (89, 91), (89, 121), (92, 94), (92, 124), (93, 95), (93, 125), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [13, 15, 18, 19, 22, 23, 26, 27, 28, 29, 30, 30, 31, 31, 37, 37, 39, 39, 40, 41, 41, 42, 43, 43, 44, 44, 44, 46, 46, 46, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 77, 78, 78, 79, 79, 80, 80, 81, 81, 84, 84, 85, 85, 88, 88, 89, 89, 92, 92, 93, 93, 96, 96, 97, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [45, 47, 82, 83, 86, 87, 90, 91, 60, 61, 62, 94, 63, 95, 45, 101, 47, 103, 104, 45, 105, 106, 47, 107, 45, 60, 108, 47, 62, 110, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 82, 83, 101, 86, 87, 103, 104, 105, 90, 106, 91, 107, 108, 109, 94, 110, 95, 111, 82, 112, 83, 113, 86, 116, 87, 117, 90, 120, 91, 121, 94, 124, 95, 125, 104, 112, 101, 105, 113, 106, 114, 103, 107, 115, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [50815476000813, 109088867177061, 109105829931120, 109218054695024, 50917360357992, 62901463771693, 50712007234108, 109036995685736, 112387183962213, 109252415148656, 82717554130514, 58674071425648, 50832605540412, 81613494103400, 98110463683952, 87098164859493, 109235234286960, 81613747403858, 108131427495280, 109088867182693, 50712011100732, 65125114597970, 87201713827154, 102491328631408, 109252415345264, 65109076830268, 50815476132397, 109105979937384]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 18
  | 5 => 211
  | 6 => 1117
  | 7 => 2590
  | 8 => 1049
  | 9 => 52
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe2531154dda090fedcd19869c1ecf332c1bfdca0af595bd49c9218cb9a46310c89c4dd657e8164a769bbba1d5c4ca0d04380df7a27e4bee02745145e267d422420560f1f025c349c
  | 5, 0 => 0x4a33d70449d15fff4822f7b747c9a64846cdfba045e7b23f45d70ff8455ed48d4434e9cc3d7b5cc73d0d40443cfbe5c83acb40ac357918a73555bc5133ed14f933992c36334d878f323793b931b4b06c30140f902f5eabb82f5becda2e72e0262e5299c22d3fc6e72d00968e2b9df7e32acb9cfe2a1243932943c78d285c6fe027c27b7227772050264a27f222985b8422412695212dc4041f825fa91e9546461c23b8fc1b32db7d1b0476701ab0ae4a1993ff6b16053ce9154c990914ad23ac1259d4d110349ba00f45aa790eedf07f0e889c900e49767a0c57b0cd0bf26a1008534c9807dd7fbc078ad4d905e1068f0242aa8501483f9100da5d2d001bb94c
  | 5, 1 => 0x988025dc986b8f919811a5f993eff7a58e9c94208e82f6a58bf6198d8b6b0fa788cbf2d78885d3ab88627755863df1dd857eaae184c16b7081a63e9580d1733f7fabe8a37f5e1b3c7d2d0d677b8fa95b7a3b742078a22fbf780ebea5741fe2ce71e15684716881b5705d2af76d50bb8c6cc369606c5897d36c49357f6bbd1cb76b4cbbe86a8fbac56a65241069811abe6911f7ed686435f167b9deb066f5d1fa65221eed64b867ea64aa05bb634156a462ddb6ea623f757d62201f486078ff095f5c65e05f54f7f45c26c8765b87bacf5aea3ac05a978fdd57056dde5599f8d554e6890d5420566752842272523270bc5067fc7f4fa4f91a4d4aaf204bff87b7
  | 5, 2 => 0xdf2ad8b5dc4f31d6db169be9d967f4fed91a101cd88b65e5d5c2dba5d3de2e43d38e972ad33d6ceed20e2110d1e42babd13450e2d00216f6cf8ba080ce9c645fce210900cc45992bcbe6ee0bcb21677ccb0afe81caf1dcdac83c5051c7a3f346c74a1592c6c1c316c5e20657c4d39a0bc4009463c292540fc20723a2c0466c50bd0689f8bcc9388cbc38ef75bb70f0f5b9ed499fb954cb02b7c522eeb7b6c0bfb52c41c0b3f3eaadb3845376b2d44b8bb1d7eaafb14a9addb10a6c95b082c8a3af35ef81af2b243bad333e30aae57e9baa183fb8a9a9cf5ea8ce117ba2b1b41ea0958e2b9fa3536c9f93a4479f1e7a859e3b44319e1dccdd9cc65d9398f46d43
  | 5, 3 => 0xff77676efcb68a62fc786177fc590ac1fc1c1891fbdacc7ffb7c6e0ff7271c00f6c4a4fbf3c1409cf22b3589f1282ec8efcfdd04efcad5a0ef3d3bdde8217587e7ed2e76e55b9c65e1a4065e
  | 6, 0 => 0xd1d17200cf1f24e0cc7b08c0c9e49b80c4eb0900c037bfe0bb430b00ba5e8ac0ba0ff510ba040340b9e7ac00b9b1d660b8e4a390b81095d0b64b9640b4219b90b2d35510afd79a90a36b0770a084163094624470937c2180934003f090a881808849a30086cc881085a0ad20854200d07bc59a407b7a7620770e178071899bb070953dc0700a5b106e8a88606addba506a6be38068b6eee0619c88905d793ab05cdd97705905b5b05512a370509e3ff04e22a77044918fd0440fa9f039605690378e1ea02eeb2c2029db8830271b704026791d9020a774901d3c0e001c6b55201b1e652011a79b4010ad91300fd230100b73fac00ac2594005157010000b916
  | 6, 1 => 0x1bd5b3ab1ba108261b84a8901b7a148a1b3d2ad11b210be31b1a371a1acb61ce1a90d5fc1a7343021a6be9501975e40f18fe1a4818f0a1fd18cb16eb188e4b9e1862c5a81845376e17f6bf5a17da146b17b5d1bc178ce20317821429177d8b2e17710bee17574e6916eb9ff9165864c7160f4ada15f602fc15bf213515820c7c158195bc15628fae14f1b0af14dc72eb14a2d6d9148f918214820ea514200e8813fab6d213be3f7d133958aa13075f6912f8242c1286b0e61279ad82126795491227029f11d85f6e11cc0628117f215b1159b33e10704e251063e3d8103ae4a70f45aa790f4444b60f029a5d0ef2e06d0ed235900e6d73910dc952420da48029
  | 6, 2 => 0x2a0c673e29d1528628b59256286b88f1283093842824f5e727ec9db927e55436275b250e26fbdc8526f3231726c8ba22269bd0e42684f6ec2669ca6d261d3858261bf49025d8422d25ca8d75255f2f9c2540b77c252f06e724fb490c24e8d3fa24b9454f246d2b622435f54a24330eab23c8073623916ad323434f43232f8d6f2308974b22d9c37022a09715226f807c2246973222396908222cff4b2208988a21ff50e021d376c721b7d722216f9557212d22242121600920ff7b0920cc8adc20a199d2201d65b820055ce01ff755851fb82d731f4951721f22d1361e8668951e755ef11dc69a841d9774cb1d4bfe5f1d49efe21cf960a11c55ac571c3a5110
  | 6, 3 => 0x3ad4b8ff3ac0e4263a98d5313a6348743a13d5913a0d14c439ab4afb397f21943944079d391e0f8e387966e7386e5ce6386cbda53866ec01382d9d2937fcf2a737e1ea7f37b4486c3701c3713656b1a234ee2bc334c369a234a756f33416b297338c51a53315410132ecdc4832e09d82323081b231f4f89d31e1b69f314696aa314192cb312b0179310abc0430d8569630c5ec0b309eace830524a5c304295af303904592feedee52f40d9a02f1c21192ec1460c2e8208a72e6407b62e3be4c52e310bf32d51d2d42d371d812cf927352cb82e412c9877b02c83d8772c6b25e32bfb99ab2b9a516d2b8c02742b8b42e72b6cbf772b3cc78f2a82de742a1157ed
  | 6, 4 => 0x4d173fde4d04f6b64ce779a24cd2527d4cc434544cb75a044c62b9ec4c36ae674c266d174bb797624b352c6e4b3432584aaf59714a7f87024a784be84a722e714a219f0049cc231d4958408248ce641c4872d10a48573c7f484161d9483311f84809c5f447a794ce46f7ccf4469df1b04618b035457ec665453e36f1450d039244f2c08544a198c9448a8265442f1a9044169499441104c843f83b0143ac36e242f2dae142e3ecf74239d1c84223f440420348ea41e77834414fcab94149f178410d273940badd654024b60b401f6a133ff1ea173f5ce3d13f5b0dbb3e9a1ac63e5fa2873e04ca943db60d003d8f8fb43c0d3f513b9539c23b90288f3b8f33c4
  | 6, 5 => 0x5b5da3775b07cba45ac5dacf5abc03275a9fcb6e5a4878555a160ee0594dc2d3594311d4591270ca590de88c58c26ea45881a70a585d18a558120fd35810431157dbbcbd57ba96f9576207e856f7f6d656b2ea9d56859cee567686e556369c2555d18354553aae4a5510850054e61ebc54ae427f5476762e5466ff0f54641eee545ef067543253f953c3fab053c3abde53b8e09853aec61e539574ed53552ace5340022b531fc35f52a8605f52868125515ad4dc5121bf1a5102612a50a1ab0c5083e0055002fd174f624fcb4f4402d14f1d40b14f0b84424e9afaee4e8091b24e42930a4e386a314e378bbb4dd6f9264dc2b6b64d6bf0684d5bede64d5bcdd8
  | 6, 6 => 0x6a01ee9269f81c2769f42cf669d7c236692db5af68cbdc3968bbdd4a68b531cc688e50c068813cb5687d77146871925767f947f067c9ce61673e469666e12c4a66b420ba666193506656fdac66470f44662394a8656e9f6364e51a7264dd002d64b7629a648bdc5f64666e42644d78e764276adb63face0463bde3bf638b36cd637b980b6349984063479fab6250de4062259c596211bdc461955794613f39c660a674fb608c5a576068765360394e9c60373c285fd46b905f5e58ad5f0bc4395ee511fa5edf823e5eadba555ea33e0e5e9b053d5e9abd795e7b05fc5e39f0555e0e2c595c711a155c6d7e335c13a78f5bdf13d55bd57d685bbe0abb5ba61642
  | 6, 7 => 0x77d6781777cb294b76fb0c8176b24668769e25d7769bdd6d769b4f5c766837c376561ecc7615524f75ddbdd975d9690b757eeace757c3b80756cf26375692724754d097475026df2749e9eff748fd353747c505b747914a37460a05774195cdd73e63e2773dd708d73b7e9667334d232732758a372aec55d7243633f720c491d71c51bd571bc9234718219f5711d1cd770d3558870c6dec070b3735f708618ce706566886f764dcf6f438bab6f3533fc6f2fb6bf6f1626326ee26eaf6ead503e6e9420496e2332fb6dc6e6656d8965f06c4b38086c31afa36c1df2636c0b924d6bd74b3c6b9b06a26b85b95d6b4f35166b1afb176b14755a6a999d076a5565c8
  | 6, 8 => 0x85dd4657858561938581f48e8541c4128512e74784d4e89f8435e2c083d628bc83b8951283b7813a83618434834b9a9a82cf677e827a9ea5822bfeee8228dc1d822703ba821504678204429281ffd2f181ce011080ebe9d380dcee3380957d9f807883bc8008fa4d7ffd93057fe52eba7fc4e9457fb9c8107f77e0e77f6bd0207f4011497ef4bc1e7ece4bda7e6412f87e57a3dc7e5740ad7e1d490b7dee6e757da7cc797d750a977d1e12f17cbf80507c9dc1c17c6c7ca37c4c91ce7bb354767bb342237b7200e87b6b22467b31b0eb7af20f3a7ae6c4517a5847507a08978979ffde1b79dbecd379d5752679c0691e79b1e7ec7950d1e7782cde3e77f58efe
  | 6, 9 => 0x945c85bd93a5e63492cc8c9b928e005d9269bbce92699ed5925c6dd99258d317924970c391d344dd91c5b57c91878c0b9155df4d914cf72c91445c0691144de09111859890c1a2fd90b7aa54906f65dc8ffa129f8fa671e08f8ff5a18f8b0c388ee508bc8ec7f8698e75bb3e8e644d928ddb19128dc4857a8da590358d9e0afb8d5448078d28d89a8d19cfc88cf978fa8cf60d3e8cdb9e198cb4d2aa8c8bdc988c1e10138befd71f8bab256b8b6da1058b225a318ae7ab308aa338798a7f65e58a41673d896d52aa893f88e08920f37388f7992f88c4b2de88b31ca3886ab2e6883fb0c187e71d4387e010c287b411f7874aaaf2870ab89b86864464867256fd
  | 6, 10 => 0xa1a7b5f2a186f455a186b2bd9f99b6ea9f6f74f09f521f889f430d359f1e7a859f112bdb9ee68e8d9ebd24b09eb18cdc9e83672d9e50a2c29e46439d9e41e7729e2565939e0ef9e99de3f1d09dbc14759da4d1549d5401c39d141cd19cd053b59cb1b7e49bbf8efb9bb4d85d9ba3b4239b8d004d9b60bbf09b5261589af91cc79ace1ac99abd22c59a9305909a51ccdb9a420af599fb7dda99ef59af99682cb999259f9c98fca8d4986da3de984efcf9983882f59824da239819be9697fe404b97da9f8197ae53cd96deb697966c3ea2963e7d5395f57cc595d6854295ce956795b5eb25955c215595581ef1951003ee94f4333894c05a21948531f7947fb058
  | 6, 11 => 0xb20a6c61b13c5df9b0d1d555b04f6e2faff373aeafe1f7beaf92dd97af607babaf2cbf29af206293aee4ef53aecc2e1baeb2d146ae8adecfae1486a8ad5d6b4fad553359ad2de453ad08bc28acd91e7dac6b3c19ac189136abac9838ab268cfcab08465aaadf5859aa96b999aa41ad87a9fa3556a9f3d39ba987e628a95d85b5a8e7722da847694ea80d477ba7e9e9ada7c84c4fa7c5f0dba76bab6ba73f0efda7129246a709f720a6f8943aa6efb87ba6cb2814a698713aa6873e17a6071f31a5b51b63a4fe3e48a48f6e92a46db37fa447fae3a43b5658a43806f8a40523cba3a0b954a33609c6a30d6605a2fbb2b8a2b7faeca257ab6aa229fbb5a2288f96
  | 6, 12 => 0xbe8c8a75be89cc09be806120be5bf01abe32f5ddbdef613dbd1eaa28bcc2567bbc38ef75bbcc01ccbbc8984ebbc57a8cbb60b88dbad68965ba92f946ba2e8ecfb9f032e9b9da5566b9d21d47b9ca7f72b992f616b9918eb4b96108cfb953ca48b93ae009b896f78ab88e6262b8355eb5b7f7600db7f43b08b7e9cffbb7e88fb9b7e46313b7c41d9eb78348fcb737a455b717f047b6d62e1ab63b0dd8b630b77bb5db600fb5b10f35b59d1613b5884302b566fb4eb4dbd828b4c2b68fb4c257fdb49ccf64b445fd24b40533b2b3f3eaadb3e27241b3b32fffb3b288cfb386fd04b3753157b36cc8c7b34609a0b3367c75b31658edb316316ab2cad8a7b2446f33
  | 6, 13 => 0xcd69e31fcd63d28acd57534accf8a1dccce92022ccbea2f0cca1938ccc473419cbcbe275cb79ad91ca48a51cca233118ca0dccd5c9ef78fcc9a55bdac97823e9c962d9d0c948f153c8d5fc1fc842086bc80409c3c7e987fac7e0b6acc7ccd766c7841af8c6f2f92bc695c96fc695555cc677faa5c6418d36c5537c60c527bc6bc524de57c5190421c4f5bc4bc4b40703c4755925c43b7f75c4252ca6c41e0821c40736b5c4022f51c3da21c2c392d3d2c35ce37bc32302a3c255d4aac1e4f5abc1de2c50c1a9e382c1961bd5c18e893ec1744cffc1694ce1c1286115c11cc4b9c109ff58c0ec2816c0d4d7a2c07870e6bfeea174bf5ada45bf4cad09bea7009d
  | 6, 14 => 0xdb19177adaf6f65ddaef8aa4daeccbc6dade9f3bdadd3e9bdabcf390daa93945da79a21dda27ce46da06d504d9e378aed9bae8a8d97f1201d97ab649d929969fd9100edad90587f8d8ea015bd8e10490d8d0a5d3d891757ad88d9669d883713ed87e87e3d81fa24bd7e1a3a3d730e9d7d70aa7d9d6ef3081d6c7ac7dd6c43c3ed66e3f38d6426cc9d5b20becd5a8d752d5086492d488ae3dd44e6a0ad3e669d4d38f15e0d3144097d26ab654d23bf3b3d1ee8e08d1e86fadd1db06ded134cbe6d12d4ba0d036943fcfcc3b54cf7b6191cf5f83f5cf39dc2ecf1e8063cefbdd86cec4ab29cebffd27ce766534ce5754fccdbfcfd8cda9fe2dcd89b8b8cd75a81d
  | 6, 15 => 0xea50486eea378ee2e9f8a588e9ec90eae9c7925ee95a7e73e90c3bb3e8e34046e89e1f30e868dc59e84ea288e7c7b587e7ac0757e791ecfbe78c6b5ce74f12ace704dad0e62a4ff5e61e8820e5d9479fe59abb61e56cabe3e55c9fa8e45b13c0e4384bace3f7b89ae3eba655e36a7f9ee34fe758e34db345e34217c4e33acb5ce320fa4ee2d2b34fe2c973d0e28af75fe2336c3ce18098c9e17d7047e12d79b7e109f793e0e1f70ee0d5293be067136be0530d16e00e4036e000dcf2df71d795df550646df4548b4df2812dddede667bdecb2d2fddfe0100ddb93107dd458f58dd416c6add3238a8dcd1d533dc045433dbe4e4b5dbe2cc9adbd7c590db38a892
  | 6, 16 => 0xf94f98b3f8db8e0cf8d9223df7b270bbf77a6e83f772cbfef759c8b8f6086dbcf5ee9596f5c4b5f0f5b9d8f6f5a32dbcf5661606f5529e7bf5415517f5354a9af510a545f507aab1f490ecd5f432b577f3d35264f3ce4b00f3b9b95af2cdcd64f25eda8cf25617c2f22b3589f222d982f20f6635f1e6d3f0f1d86b7df1c91da4f18a18adf187fa28f1740106f152fea1f12454c5f0f62d85f0c9e57ff0bf6621f09fd842f08d4414f073bd21f020d7d5f01ee659f00f0f96efe61fddef405b9aef36d8aeee99bb51ee5fae43ee3c8b95edcb591ced987d54ed12af0fecfc14b3ec4e52b7ebe2419bebb8e2b1eb59edcbeb52e783eb453df9eaf3dbe7ea756e9c
  | 6, 17 => 0xffb3482effb13553ff79c621ff258766fece91f5feb0d464fe15015efdec135dfda3749dfd7c8126fd58ce12fce63e12fcbec5f3fc5915f1fc1338f3fc066b0efbf8db6bfbf42d31fbae7a01fb73d6aefb437479fb35d806fb223ac2fabfc8b0faad608cfa5f3564fa451e10fa054f3ef9b77950
  | 7, 0 => 0x5d205cc05cd0c79059368410587632c0562d82e055d1652055bfb1b05566afd054191a10538722e05343158051def1404f632b004ea104704dea1bf04c8ed3704c70af904c274a2049e4094048be233046ea5ac045ad5920453a716044817e3044488220439375004311bd203d1490503ac647f03688d65031333420312814e03037fac02f837d302f6ee5302f1115b02eedcf902eeb2c202e8b61002d6b59702c3a51a02bd11b102af43b6029be8b602884e510268c7ad0218019b01fe7fba01db182601d9bbc601c0a2e70162624001337034011690d800ff482d00e3454100bd337000a163ec005a07ef005699690033d29f002483ea0016ae530009e06e
  | 7, 1 => 0xbb16cc90ba5e8ac0b54e87e0b5267ab0b47ee570b4219b90b37ca880b36d09d0b041b110aef4fad0aef37990aec1de60ad4cba10ab860c10ab151050a91bd830a8e0b530a70612a0a5779500a3ba75e0a3974680a3854170a35e04f0a16031a0a15f3e70a03363809e8b8d709928d3a098f4acd0975d7d209451ef7090d595f08fed20308d25643089a90f10891d3ec088fbe7d08809e4907dca6b807b3f6a507a8ba9d0770e178076ca8b50752c6750708e1420706b2c407053bda0703f3cf0700f42e06eb86ba06e007f306cb4f9006931115067fba6506744c5306702c4b064eee3f061fa5300619c88905f64e7405f3e1be05f27b2705eac9b805d95f52
  | 7, 2 => 0x1184775f116fa2cd116c38d1116b71c5115b86231145afce1129b4bb1120786e1116dee6110d86001101aadf10c2f50510820ec2107bd7e21075f95e106f59aa1063e3d81060ebd7105149e0103489f210048b0e0ff44ca10fdcf1730fa231b70f9bb3750f951dac0f4dab8f0f160fd70f14147b0f0c76f70f00e9b30efe9d130eda3acc0eb4685e0e9ae28d0e657e930e56e7f80e361c360e25d8790e150fb00e0bb6c30e0131d90db67b450dac57240d69f8b30d4999a70d22bdcc0d1cb5990cd5dd230cd582ae0cd142340cb37f490c9852580c902a490c8ce0f50c703de10c6102920c5d80320c49e7480c1a8ae60c18f2de0c0c0fe80be626c50bda7539
  | 7, 3 => 0x1759ce86172ac12217291e96171b46a817115e69170de0651706bbbc16db87d516b96edf169ee894169a057a16672ff0166030cc165d42ca163e723d163d2d17162a77ff1615c02c160f4ada160187df15e1007b15cf7b8815c9631715a62dff159beab5159bd4741588fb13156c1f631566f70e155b231b153e33c3153713f21513d52b150382cc14e9bf2214c0bcb214b966e214a27132146ac20b145c0fbc1455064214415da41403919013ffcb9c1385109f137d159a135ca7811354b8f512e3be4f12cf258212c267c912b0971f126ec33a124f981e12456c1d122e67531224450011fafb8011ef46d711c0834111afeca811a7f58911a581a211a2e8ee
  | 7, 4 => 0x1e54eed61e502afe1e3fa4491e21ba521e0eed781df8bd821dbc001b1db97ebd1d79596f1caf01861c748d341c71e4881c6434741c5e9a9f1c5720691c4c32e51c355ec21c1b4f211c035abf1bfb7b761bf9dfd31bf5e1041be5404a1bcad3701bc4a2331bbca6341b84f9731b61b3471b5f839e1b56186d1b072cbb1b0361b61ae3db291ad7126d1abfa9ea1aa030a61a8af6b41a82b8fc1a62c6ea1a5d32e51a303e9419fed26a19f6e38119c309c4198ad64219850b1c197590a21960591019574436194dd8bf193f3be61931313f19011df9188ddd571874ded01873fa8418673850183573b71823ad1117f731ec17c28e8f179f56e0177d8b2e1776e90c
  | 7, 5 => 0x2605cd0d2604191425d99be225b8ea7e25970400258bb77b2567ccd1255ab8c6254bd41925490c782502f06924b2019624a7126b24a50f32249687d62490f636248359c3245979bf2457c97323f4142323daaaca23bdd644239e6b4b235c0837233bb589232627d323171dc4230ff5582308974b2304fb0d22e7075722bcc22e229e6897229ba9a22273fc402233433e22290fc921f916af21e0260021bc965e21b89a8621af3d442174f911216f5119214d3cad212f8dbd212b7e1e20ef212b20d44a1520ae5540208cfc25205b4efb2040fe802014f6c6200418631fd9acda1f771d131f5c86281f545e271f0aba111eced72e1e88c72e1e755ef11e6a217b
  | 7, 6 => 0x2b00135a2afcaf0c2ad287a52ad0f0352abb391d2a90604b2a79db8b2a6b02b42a3660b52a23f4e029ffda8d29e3487529e0b7ed29dbb78d29ce02d529b8cb4329a0a3a42979c183296ceded29689b072962a4fc2953173d29440cf7291d786d29118cb729018c1128e7344628c747de28b48a2f28b46a2128ab0abf2888edac28798b5828727a44286a1f7328676624284d8d9528453d9728124cda27ef409127e9a6bc27db75e527daf619279c0d67277d11c12773b8db2763609f275b250e27480c6d274327e327085b0226eb0ba526dd38d026a40c75267858ab2671e171265d76572650a4c8264aeaf5263cde682634f4c4262a02d8261e37b4261946f3
  | 7, 7 => 0x30d6ab4330c1874830be633530b353c1309ef8943056d5993018180a2fff0f0b2ffe65202ffdb8462fbed9f72fa77c282fa1bc442f996bda2f89382a2f65f83c2f1cdf502edc79862ea7b6542ea2529b2e7a9d432e44bd4a2e3c7fa42e30869a2e2d98992e2c747f2e0e63d32dfeff862dcef4e22db7e2a62da4c5112d9f33e42d993d4d2d85558c2d5edffc2d47a27b2d0bae422ce16d0d2cd3970b2cc663a72cb0f75e2ca68d6a2c76e7bc2c7210212c6dcd1f2c5fa0942c3280dc2c138db52c0bc31d2bfb99ab2bf764412bf013192beec9102bdcebf62bbf38c12bba257a2ba9d5592b7008e12b6bd6b12b5f5dba2b57f9062b46e2812b2f50872b2ee6b1
  | 7, 8 => 0x3734ec33371bbcba36c2c61036b4cd4d36ae235836a54b323652973f364a85543633f71235e429ae35dc151935cc9a9f35a094a8358a09473582d5673547af68351f4d2534fd8f9434f621a834f5a8ff34ee810e34dbcbf634ceb49e34b1ebf2347ab70e3472939a343f147e34398af53435bb983433a31b3407c4b833f2544533dee01d33d4889233cd87bd33cd298a33a2557d3373ce6f335a973e3316dbef3315346132f209ef32e4f5e432cf4bf532bdc416329222e1328181fc327afdbf326cc3e3325f22e732369e6732348153321e40513204fa4d32041ec831df1fd531db9e1631980a4b318250eb3164e7e8311bb38730fc9c9530f2d8ee30ed730b
  | 7, 9 => 0x3e7a741d3e59480b3dffb82a3dfa7dc13dda4faf3dbcd7213db60d003d6d90453d42acdb3d3953f53d2ab8d13d0b30453cc78af23cc63f523cc28df53ca71c6e3c787f283c766e513c763adf3c58ab683c018eec3bf15eaf3bb7bdcc3b4893b73b0369a73af7f12a3aded1123a732c1d3a6dfa2b3a6769953a64419f3a5d83a83a292a323a156c4739f0b0df39e9ddb239c5acda399dcad33998051b398866643975eaa03966a7d5395d73d23912ee54391233eb390d6cb5390150a338fe7c8638b4604b38ad6ba8388cd0873886ec2a38620156386169bc3845b19637e6f41937e546ce378e1405377e35a0377d3bda377d25ba37628943375a48f8373dbb21
  | 7, 10 => 0x452fd3f845233568450872be44fc48b044eacd1044a198c9449786b1448c154e446036eb44376a154434ab2044284db5441b4f5a4410d9a143ed5e4243dfdbe543dadf8a43c3903843ac36e2438a343e4365acc6434e2aa44347cc6b4345535f42e5da0542d3fffa42d1484942b7951a42aa23dc429614b6428bfec1427afdc5426a403242671da641fe401641dca50e41ba6c9041b0fcc641a1d92e417fc094415ec5b0413f7441413e9ec7411a725e40cb0ceb40af391840ace5ed4080d437407c8821404f3bbe401abcaa3fe56ccf3fd7371e3f939def3f7e665d3f6e21d43f66c3a93f61959f3f4384b93f0ca2f23f0028873ef440913e87621b3e7d160c
  | 7, 11 => 0x4c5619084c37c6724c350c634c30b8a94bbd02394ba9c4c84b8ca2ce4b8650974b79d37e4b5bdbda4b49022a4b0b215c4afb42544af6c6034add0e754acce9f94ac391134abd17144ab495234ab3b23d4aaf59714aa167104a8dc97d4a77870c4a6df7934a426bc84a128cd649dc731d49b6447f493bd0c7492e02a54920ffe5491384b748fb6fdc48be5a6148be4be248adea2e48a0f85a4891a86948471d1647fbb06147c2e0ae47a7ff0847a1cc1a47896f154745b749472c79c2472878c5470a627b46cafe8146b64bf3468b8dc146759954463f032446250cd246170da545d30e8d45cebaee45cb87c94598f8e74567e38b45553f88454df6fc453b9521
  | 7, 12 => 0x53fe502253e2c52953da855c539e26675372abb05302960f52ec0ee752e70f8f52bede4352b0354c528bda6c5282debb527fbf77527949cb525c0700522f72ed51f84f4f51da6e8651d60f31510e3f3a50ffbcde50d86383508636e150495e425025c54b5020610a50204d7e50163bdf4ff47d504fdc9dd44fbbe0534f9b58fd4f9602b74f902fbe4f6d14b64f5902df4f3b85ba4f2475f64f2366ae4ee0a3f94edfaee24eddeff44ec417a04e50438c4e4ace9b4e13becf4e0b11554deb8f024dd0c4fe4daf738d4dac8f334d9b1f0e4d9065bf4d76db8b4d752e8a4d7353e94d3320ad4d00fea84cdeec904cb89b3b4ca055284c905d3b4c83a5fa4c6437ef
  | 7, 13 => 0x593190ac5913636a5911a69158f2815858ee558458999b1458990b0c588f44ed5881a70a587d3034583ed241581dde9757e3f66c57e3cfd957beda3057a5d131578fa2d057896fd0577b60b057589504572ffa50572a36625706c12f56d22b9056cf2e8f56be6d8f56b52cfd56b3e7e0567d76b856650c9956522feb563011c75627727b55ef0f1855eca32755e5f96d55d28c7355d15a3455ca1a5655c0e0055596417f5584b287556ef3b355662b08554d3e56554b87375539e7a6550f262354ff352254ee64a154e40c8854d37ec054d1cc6654c5c3a154b07bb554afdd6d5499c13d5497707f548765b65476faa3546fb41b5462dc16545f48fe5410983e
  | 7, 14 => 0x5fcacb4b5fbbd8205f80e1005f57bf115f094b695ece81bf5ec75b615ea710565ea340ce5e84028c5e21f32a5e1f4b115e12b3985e1180a65e0501665dfd2e695da550395d81b6995d745ae15d6411ef5d448e255d1c1ebf5cd78c065cc5e4045cc31b125c8581a55c851c6a5c4483305c13b8715beaa7ec5be9bf4c5be04d1b5b72c7095b2f385c5b255c2c5b0f29b15b07cba45af9d14a5ae670115ae63bb05abd9e155aa5c8a25a9d9cf05a9addfb5a9269665a7d9c7c5a6b9a0a5a6a83db5a659f515a5d21cb5a5319465a51b0685a4cc1585a38e5075a2ad2705a25d2055a1bbdbb5a0910cb59dd02e559c1f92e59b96e7759b2f5d359b0721d596d6263
  | 7, 15 => 0x66efff2b66e391076688366a6672b208665459e06623d8326609cdbe65f1c36365a3f96a6571bb376566451d6546d6d4651e9df9651a5e0d64e4a61b64ce292c64a7e10a647e4f74647c5dd1646f49c6644d78e7642d3372641f414e6412c20e63face0463f6989a63e896a263da696663d7187c62fb8ae562e9a1cf62e09b4262d1bbfe629bae85627e3655623f3de06236c44d6227006461c4648d61b5560761b2090b61a38306616ac4606160324b614341506142d73a612176f461125dfa6105ed1760f4b70060d4b51860c6abd2608021b66078bfb1605336e9603392ad602f78d0602730d0601b9ea3601628c45fee74ea5fe8db155fe289355fd6dc10
  | 7, 16 => 0x6e295eb96e05440d6e026f156dfb91876dd6adb06dc9ac696dbdcfcb6d5cf94d6d3ac26e6d10f6366cf2dada6cf2899a6cec92016ce793366cd839ce6ccfc4c86cba44456c91c6206c84b2156c38bf4e6c1996f76c11d7556bdbbe3f6bcc5de36bc734426bb1d24d6ba0e55a6b9178b06b828e3b6b34f9f16b1610486b12ba756b04a4196ad57c626a9685666a2a681b6a11400c6a09992e69d744bb69944ca76974e50a6937a9b76903158268fe8c8768f7627768f20d4768c8312968afb5526884795d685cccf86810f87c67fe436467f50e0767ed2e8267c9ce61679e9220679d2e7c67886c83675f9fad675ce0b867480a98673ef015672a9d2f6714e3fa
  | 7, 17 => 0x73ec8ea573c7988b738999e373803e2a737a66e673728860734b2377733d870473199b927318b35072fb49e772f8ebd372e9199272ae237d7283d81772720c95725cb801724d8c35722e46e57226a85b721be5d97208d99171f18ee771bf284e71bc9234719cff2c718cdb5071865e39718219f5712f4fe97126117f711d1cd770f0696570eaf74670e33d0a70d4c4cb70b89b5770abd6ca708c04e0706ad8607063380a7060791570509656703d20ac702f2652702ed858700769ee6fe505636fdf303b6fcc5e616f61bd9c6f52aa766f0d31046eeaaa406eb3f09e6eabb4126ea37a076e9fc14b6e9a90b96e7d88a06e6c0d696e4858996e3170506e2d7e21
  | 7, 18 => 0x78c7fc7178ba07ce78b9629278a437e778975718788e60a0788830f1786f60a9786ac26e7845acd6783c078d782cf907781cd23d77e14ea977d8130577c03d9277a16187776eb770776d562d7759e1837728c0cc7708dc6a76ffd32076f2570576b1baf0768628ac7684d747767c4a657664c19b76497d337646d89f763e5acb76382ba3762e75cc76230163761d8de07615524f760eb67b75eb62dc75c2884375be4e0675b65fd375b4100475ae762f75a999bc7591086a758df98c758520db7572f94c7570a5497567283f754296c175213c8c74ffc07c74fe44c974c4509c748714507477b381746f70fc7468dbe8743ee0ce74371f617431651f73fcdb2e
  | 7, 19 => 0x7e92f75d7e8830077e7907387e69d7817e5bbcb07e57a3dc7e36f1407e1641fe7e0913087e01dd267ded75287deab6337dd0fff87dc3de7e7dbf3fd97dbeb6377d9d1b4f7d7fd5b67d7f39fa7d5c7fdc7d4e079d7d1b52c67d0c44407cf4007c7ce0a9cc7ccf0fb37cb92cc77cb06cc97c867c877c674eb07c5e48357c4de4f57c049b887bf5e21c7bf2df207bbd82d77bb75a647b6994847b3c80897b2246947b205a2c7b0c71ee7afe81e17ad4ebb97a9af9cf7a8b82d67a7966027a68497c7a3693af7a12264779f31e1879c0691e79bc33b479a807f879945916796f7775795538f879507ed4791cee0179166a9a790b363d78fac20b78dd57c778dc2667
  | 7, 20 => 0x84c3e64784b54a5f84a63bd98496425a8494ef1284948c6384931988848f91948486c7e0847892e4846ca62a84554d61844e15b283c897e983bdb7d783a8ae4f8395fa12837e504a836bd5b083631c4283420aeb8334e44f8303c5de82ee477482c43cda828bbd5d82649a208259ad8b8251718982483f678246ed6482125c3081d34bb581d05a2781bff50581a811558191f8fd817ed132816145a2815f1644815e4578815d7e598142ead88139b63e812d36fe80dbab6280b868b78099437e80945194802b49f280030a007fefb15a7fb6c9d67f9565377f7890767f6643967f1603c37f1102da7f0d5c5f7ef675757ef0b9af7edf79a77ebd748f7ea82eef
  | 7, 21 => 0x8cff7a538cafb00e8c41e57f8c1c911a8c0fcc978bfcc3db8be421fe8ba7fbe18b8c1a448b313f378af201d28abe55c88ab5742a8ab0e49f89fc154189fa684089e6000689e0e4fd89c9262389b5f810898eedb2898c180c8986d0598973e9a48961623c892ffc6e8928276c891186868900c82c88e8d01d88dc4f8288db1f0e88b094458896af0c88856b3a884a06e7884293a58822531b880cee8687ef607b8793015187629a46875bae16874670d2872c744a86e9adc286e1439686d2dcde8698f6258687d54986815118864f6fe98611d767860a47fc85ef033385c8c27185c8c0fd85ad787d8597b3f0852758b6851b1d078505c93884f4cfc884e0a4b3
  | 7, 22 => 0x93dd62a993dbdd1893da54a193ce17f79393c6f5931b15cd929de29c929788f3928f3749927c3e88926ace639248a4349246830f92165aca91ee700e91de8e7291d10b0191c827d091c5b57c91a06b6c91945fd991748ace91704221915603d99151945191462c029111ef889110daea910c732e90fc68cc90faa97290f1b5b190dc0f1490c20f4b9079741d90402200901e67d38fe0a3e08fae9acb8f9491018f8897868f853a2c8f8444788f8198448f7116658f6c11a78f1c361b8f156fc48eeeccbe8ec54b3f8e7db2588e65e8808e5016ba8dfdb1fa8df3f5888de9c9c48dc6d0338dc0145e8d4c72af8d391bff8d32f1478d2739828d1a424e8d158aa7
  | 7, 23 => 0x9a82171b9a772f7a9a75d4a49a74c3bf9a71029c9a5d01ff9a552cae9a3e72399a1ae87b99f3d26399f2fabf99d39a8b998be164997744559971b2cb9969f8b9996641689965ea74995b9451993a6305991a769d9916efcd9907b8ee98d1cf54987a451c987606ad9848229c981c1dba97f1a08897d5e87897cdb1f897c78bb997bb0c7997ae53cd97ad9c0c979656a29791c134975b89c197558bde9748622597457b0a9725890997014a5796eaccb7967d0def960312b095ef1abf95e272669575994b95738f3a95567c7d9543d0049501797e94d7cd7594c5185d94b7b85c949cb6d39473dc3a94640375945fb2449457c2bf944ae95793eac5e893e5cbe9
  | 7, 24 => 0xa0033c26a001930b9fd130d69fc394639fc3045b9fb7ebb69fa9bde39f6431509f473ef19f2dd7079f2cd1209f2837459f215fbd9f1579969ef5815a9ef1b5419eecf1c19ed2da6d9ed069209ea443139e5a14da9e57715f9e55863e9e522e459e4b06549e4535ad9e36d2649e1e2fe69e0b91d79ddcb58b9dc450069dbfc3e49dbc14759db3b86e9db3b2ca9da4174a9d8085719d694a699d68ba619d59fc909d1992669cc20a7c9cbee8b19cbc98229cb533b19ca0039b9c9face29c8b4a339c8253ef9c1267809c0dd3d39c00885b9bd9a44f9bab27c59b9fee829b9919d19b76fec99b33c62d9b0f2d929aff38ec9afabf3e9af1e59d9ab5ef7f9a908162
  | 7, 25 => 0xa638dc61a62f43d8a62bfb76a61fc95ea616e4bfa5fdff43a5f12649a5eb437ea5e463a3a5df2d46a586cc79a544fc09a50c81cfa5034202a500c3e0a4cde5cda4a93c59a4a026aea48b8775a46a0129a45feeeda458f83ba454e127a450d5f3a44f2b4aa41cfef3a407827ea401d783a3c54633a38d4fcea385af78a36f6966a356fa03a32d1c0ea31d8f34a314a13ba3120dc9a2ff69a9a2feb719a2d4b0bba2836283a2754b28a257ab6aa23591f7a2202828a1ff49c0a1f52c42a1d567b1a1bba7cca1b8e86da1a13cd0a17cfcbda153eff1a1340ca8a12079d3a0c3b027a0ba5741a08d7b9ca0801229a07a6f98a060c9f4a03607f4a0159072a00816c6
  | 7, 26 => 0xac65e7a8ac5bd2c7ac564c50ac3d0480ac2c6002ac262f19ac20b071abe451f8aba64ea0aba17a17ab971039ab8d39dcab7fb32bab790feaab4f7075ab4a57d0ab42b1d2ab3cbb5dab392a54ab2b35feab192b4bab0af419aafa63baaaa4d52daa9dcb49aa8ab377aa85986baa1d5a1caa0a9491a9f833afa9ee4d4ea9e9659da9be5ca7a9b33067a93de178a92d2baba91738cba8e27163a8d2f0c0a89346d5a884c648a86f80e2a84fa4dfa84b7043a8487c74a833ebf6a830697da82e5aaba825fb50a8069e47a7df69cca7dcc229a7bcc1fba7b04a97a75d8bfca7474a8ea73751cba6ff7361a6d67604a6c37a86a6b750cba6a2b598a69833a6a6746854
  | 7, 27 => 0xb2451aecb21ad128b2115aa0b1c5f320b1aaa775b186d092b1556ce9b140e70eb12d927fb12b8a76b11e3baab11c225ab10fec96b10c4537b0cee992b0c05a58b0b93c27b0a24d24b032b5edb032aaa9b02ebbaeb02dfc91b01c0696b0040d53afff8846afe2b6a0afe1f7beafc067caafbdde2cafbc9eafafbc9d27afbaf1aeafae72acafa095e0af7c2f46af750a15af6debc9af5fa4cfaf5c0aa0af2f93d3af2ac814af1f112caee092f6aedf5d53aeb1f0d4ae35986fae1cc239ae1486a8ae09d5d4adf88a58adc1bc9cadc0bf04adbefb81adb20ffaad97e07ead8ac0eaad6f768bad5428b2ad49e388ad3a037dacc4bd5cacaf05f1ac9d4b7eac8755a3
  | 7, 28 => 0xb846c6edb8355eb5b82f124bb8230006b8160f6db7f81430b7f7600db7e65db5b7c8b347b7b5fe2fb7abe818b78e6097b78d3159b78a7264b754e947b72bfc52b7103733b710088cb6fcd834b6b87180b6a0808bb69bac16b684474bb6783b91b6661bcbb615a5c5b60de1c1b60cddb8b60c7992b5e76f9bb5c78f63b5baa69bb5b29e4eb5a4d64fb5a47420b59d1613b5830379b57b861fb56d9259b55bb435b552ebcbb532e75fb530286ab50cda0bb50c82ecb4f05d68b4ca88c3b4c8a104b4b86120b4b03e0ab48a66c7b46dded8b4418de9b42bb93eb3ce7facb3839ff3b37d6ce8b367914fb33107d2b2df2d80b2c4ea93b2789a5bb25f9167b24f4017
  | 7, 29 => 0xbe901873be7db39cbe7605d9be642babbe4a9776be32d5b9be0edd4dbe001364bdde2517bdd2b3b4bdcc3961bda6d551bda3342ebd91d824bd816734bd7512f2bd693e5abd67066dbd1c07fbbd166e26bcf52ed7bcd86f7ebcc57121bcb9d0f1bcb499b3bc9576b3bc85fc39bc62989dbc42ac35bc40f28bbc36cac4bc2fee86bc1a9e60bc1a0e58bc1030f8bc0b478bbbed455bbbd88bbfbba7e2a8bb8b5491bb700a64bb53d56dbb424277bb3418a8bad68965bace1b3bbabe8c3aba83bf59ba7e2584ba4cdd92ba2102eeb9f6a34fb9ef2732b9953234b98bb862b951b987b91d4ddfb9012b50b8d0c4b4b8c36772b8adcae5b8a17599b89a4bd5b84bc6d0
  | 7, 30 => 0xc47709d4c43be9b6c42598aac403e281c3eaac78c3e25d53c3da21c2c3b495f9c3a973c3c3a9469ec38757b6c33fdbf7c33cdb6cc323960dc3031b4ec2d18c7bc2b7086fc2b5efb8c2aac395c2931cfdc27469e5c26c7280c25f657ac25b691bc24e5a2fc2366b3dc21db6f2c1ef4465c18604b2c17a63ddc1609695c13b6b54c1322c55c1275bc5c11e067bc112eb68c10ff2eac1025677c0f7b388c0d6131ac0c99b53c09c8d01c0684832c0637008c05b6139c041c7fec02e5159bff03c62bfeee4c2bfdc2143bfc3e58abfa50e46bf9f4a40bf96f89dbf83f7c1bf74741ebf57f4fcbf3a9d18bf16cc31bed35d5dbebb03bdbeb3c83dbea80c7dbea16afe
  | 7, 31 => 0xc92853b7c90df1b9c8dcdd4bc8d67235c8c84686c8bbf24cc89fa145c861f688c83e3575c81f2730c80aac15c805a4b1c800b15fc7ffeebcc7fd67a1c7f61b65c7d6f5bac7adb006c7a849aac79653a8c793c55ac7846e85c77d6521c74f970ac73b98b8c7272ac9c719b769c715877cc6fd3cd9c6e1bd74c6ce09bdc6aa4da9c67ed741c661a852c65c40bac6423dd7c639282cc61fa058c6095eccc5ff39a1c5fd51b4c5fce653c5fc4864c5e1a1b0c5c6048cc5c51ab3c5c05a0ac5bf53d9c5bade81c5ab5ab7c5964ff1c568fa7dc56630fac55a2346c5464492c537b917c53386e3c5321e52c52bd675c51eeedcc506b13dc4a27a40c48511e2c47e3942
  | 7, 32 => 0xcea14582ce9f144ace973472ce7c4248ce6fb730ce2a00c4ce22d2b9ce229952ce2070d7cde1a6bdcdd53e1bcdb88d33cd8b25c9cd88a925cd886acdcd7b9949cd425d48cd3d5fe9cd3421fbcd2dcdf1cd2b12f3ccf20270cced2969ccd5d24dccc662e4ccc34049ccb2b244ccb0796dcc9c318dcc88d239cc731093cc493475cc478247cc3dd6abcc3a02f7cc32499bcc057ca9cbea12cbcbdca1b1cbdc9702cba5110dcb8998e2cb82671bcb80df74cb7e32e3cb761153cb6c6a60cb56767fcb214f4fcb1e4658caf15b03cac063e4cab00f5dca78034cca6ad993c9f7080bc9da876dc9769057c9577970c952a32ec951df9bc947fef6c945605bc92fbc67
  | 7, 33 => 0xd46bfa92d455c817d44e6a0ad4467142d43ee6d4d42cda16d4279a42d40d082cd3e51f19d3e17c61d3a9dd76d3984e2ad34f0269d34c6c91d32e1f97d323907bd31fd210d30fc504d2f06e18d2d081b0d2c617f7d2bdc401d29b90dad28a48fcd27663d3d24b9753d240b5b8d23f1915d234f3ead233a349d1acd37cd1a54692d19027c3d17678aed16d7dc2d16747ead1645ee0d15ac8aad14c61b5d145ea9ed130158dd126340dd11d97c3d11194d4d0f9b3c2d0f8e240d0e8f49cd0d19668d0aad1dcd0942b99d02cc86ad0298d22d027d800d008803ecfcce651cfcc658bcfa4cb5dcf7c1695cf4c4c6acf407144cf0cfdf0cf007eb0cec838b8ceafdb5a
  | 7, 34 => 0xdb264698dae8fa02dad2c205daa84752da89dfb6da84ad02da7d8061da5224f8da341dfcda053328d9ec8cf9d9c529f5d9bf5e17d9bae8a8d9a07129d969bdaed9653f2fd95125ffd9351350d92f797bd8d03b82d8c49050d8ab8c6dd8a943e7d8702551d8540ed5d8233b4ed8083958d7f90f4ad7f715ffd7f3cddbd7e9df34d7b888aed7a57b10d7a4dddfd7a2fd5ed79fc674d795e953d75e0c44d74b9fccd72631afd715d519d6ecf6dfd6cf9d79d6cee20ad682427ad670a0d3d66f72fcd654ba97d64c5e49d63f6913d61ca357d615db57d6076318d5fe0f03d5c87293d5be59ddd56c63b2d56132d8d55aab20d517a3b0d4fca1f7d4d97a80d47f14ce
  | 7, 35 => 0xe144e1cae10faff6e0e9f8b1e0d22519e0cf0ae9e0958d46e06867e6e05786c3e03d1575e0277a65dfe54eebdfd5d471dfc005fcdf386690df26918edeea97d0dedfcd84dec90c15de9ad121de8d753ade83f0e0de717c6ede50faa1de4dad80de2b43a6de0cddf1ddf4764cddf25f6fddf1c139dde397fcddb44c9dddb33bb8dd9a92e1dd8dea65dd749ccbdd6ea5dadd69221ddd5f9754dd596074dd4a099fdd416c6add3d3700dd3a5e15dd37df99dd2d0bffdcef6347dca870b2dc9f5b07dc8abbcedc8733d7dc68ac89dc3e8f5edc198727dc185a64dc14a0fedbc2816ddba99926db8b9fa6db8828b0db7d4b5cdb57c61adb43e105db3e4505db321b75
  | 7, 36 => 0xe7e1bd1ee7d97a98e7bf7392e788a9efe776ca17e744fa7de73c13c8e6e9c486e6b8f1d6e69c1567e6910547e6753491e618b202e60fb91fe603d098e5eb0704e5dd8716e5d3c32de5cbe1cbe5abbc3ae5a6d58ae5a0b0a4e592816be58bbf71e5840e29e57f5db4e5661d35e53031e4e52f1afde52a800ee512fc49e4d7559fe4b06ecde4ae3a4ae485ba91e45caeaee441dd62e43165f4e3fe676ce3eaa02ee3e115d3e3e10bace3c4c299e37f4679e356e414e3452758e329c42fe31ab5a9e3136f0be2e37376e2e25028e2a40986e29286f1e285fa8fe238abade2269ec9e2134819e1e899f6e1d46842e1a2321ce182e072e17c80c5e165d896e1580fdd
  | 7, 37 => 0xee5c41c7ee587d50ee5747ccee4424d3ee1f48c2ee0f2c2aee0badebedc55d3dedbe51e7edb1d2a7ed5c2079ed10be9eecc85af6ecc5b102ecb0f16cec953893ec581153ec1a55b1ebc47e3debadf6cfeba62559eba35667eb8a2c20eb477ce2eb3c8130eaedc2bdeae39d92ead446bdead19e9beacf18d8eab89a10eaafa8c7eaa59ab9ea91e0d6ea58daf6ea4dbb54ea2c7e8ae9f8a588e9d2a346e9c52779e9b9662de99f4477e99abfefe98604ebe9701cc0e96a736fe9615dc4e95de944e913cc9ce8d515bce8bdf12de8b96856e8a85c02e88dc7cce87cd540e8555ecde8508b08e83f0724e83bfeede8321083e83190e8e825346ae7fe4f96e7f9ecdf
  | 7, 38 => 0xf48dc47df486033af4628877f45aec47f4216b0bf3ff4328f3e928d1f3e0c51df3c3f0e4f3baf121f3aafd0ef3a93316f39a36a0f3667e36f360afccf350c8c7f3471fe4f33ec79ef32ad085f328b74bf2db4fabf2bc04c4f2967310f26e0bccf264f621f26323a3f256d183f25253aef25056e8f2467e6df1ee5b8bf1e4141cf1cece7cf1cc1a80f1b996eaf1a4fc3bf1814993f12f6228f11b92b1f0f07649f0e7b5d2f0b3f493f02e46a4f008d9a9eff34a12efd58197efc2e8cbefb16e3befabf436ef998f0bef7ddd68ef748482ef660c43ef3d15ceef393e75ef189e53eefdf988eed4f82aeecbb1d5eeaa9cb3ee9f484bee83b9cdee8129cbee764cdb
  | 7, 39 => 0xfbdfabc4fbb3eaeffb952075fb7b65c8fb763187fb44f4a7fb3c0fc5fb3400ebfb160008faebec65facdb0a8fab63cc8faaa6026fa824da3fa73d564fa5aba37fa529814fa27a7a1fa0e9511f9ff19d6f9c86aa7f9b12052f9a77e7af98415fcf960a7fbf9573119f9494da8f944ca77f93ef24ef93bfedcf92eead1f90b2011f906bdb1f905cab7f8ecacc4f8d54773f8c01056f8633169f85763bff7c4f1aef7aedcd5f7ae3510f766e720f75ce064f7481018f7361cbcf6ea807df6cd4f05f6be407ff6819ca5f6598d22f64807a8f5ef30d3f5c732fdf5c63c0bf55cc17ef523895df4e91f6ef4dc82a0f4d1d519f4c93604f4c72f4ef4b52652f490b974
  | 7, 40 => 0xfff848eaffef333fffe8da52ffe836c7ffe7bfc0ffdf53e3ff958801ff4ba005ff49bf84ff3cab79ff3a73d5ff27f417ff0e5f39fed634b2fed0e117fec7887bfeb05e48fe9888c1fde4f555fdb433d5fd90dc53fd1e2335fd0886c5fcead502fcdc979dfcb2b799fc792c06fc6ba056fc5978d2fbf8e9a3
  | 8, 0 => 0x10cf47f71081f41a107bd7e21063e3d8105fae6e100673930fd78a7a0f5b4b4d0f4b63b70f011b9a0ebf39420e0815b50dac57240d82bce40d4b7f020ce9471e0ce1d5850cd5cba30c995b070c96cc030c5d09e50c578abe0c51f0e90b15f2c70b0c56a20b0609310adca4e30ab35a530a7b81a90a79ceff0a6e173a0a1fa6d609de22d109c00ece09362f25092d7b59090539cd08acfdab07db97c8078e720007783f850770e178072f7f9a072b44210706b2c40703f3cf0636a78e06313f6305dedabf05576b580542e9eb04c0635403b7b653039fa6b50335e21d030b9f2e029f3d03021425eb020738450151f42a012c952501203cb50028e6e600274461
  | 8, 1 => 0x1f233dd11f1de2f31ec5cdd51e7a9e281e1f0c7f1e0615001dedaf2f1d6cc1251d6b14241d29cf891cf51ab41cb620801c92f1f71bfa5e071bcad3701b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51ab0bdc01a8a871e1a69146e1a19358c19d9378519adf713198c7073194af0fa19056fde18d249fc18a1d522188bc8eb18841622183573b717d0b1b817beeb92179e9253177f261c168f19c11634e8be15ecdf7b15d1728715c9f8f4155b231b14e4c63814a557e014675938143b447a13f1825713e066d313e03d4013b9b2991398ef50137eadc713172ba7127e0843120d0f3e1203cd3d12034bf411f2fca411afeca811aa665d1134d98b10fb98ac
  | 8, 2 => 0x2eaf12402e5e87332e5ad0f42e1d54c32de250752da4c5112d9c2f0a2d964cd22d8ab2772ca68d6a2c75d4d22c6d94d32c54b4db2c05ae5b2b7606152b6276682b61d0852b1fd4852adb030f2a92cbe42a7f57d22a56ef152a4383fa2a23fcd82a134ad9294fefd22946da27292cd5a028e43b1e27e9a6bc2770017726e769e8263c19f42629e4ba261184d22603f20d25eb3ab625c7729b25b8ea7e258b089325050bbd24adcced24582c84242898c823d4433c23c8f7f123771c9923511c7e22e56039224ab55922081eaf21fceae3216a7a5e213adaef211ed878210bef7d20e0c95520d53b2f20d44a152073dbac20413c611f6c42e51f62a8161f598dcd
  | 8, 3 => 0x3e8e344a3e70b6583e26646d3e110dca3db6d5af3d6e44253d5b38783d5acb853d421e443d0801793ceb48163c82caf53c5548163c1a0eb13bef7fd43b860e3b3b6409d33b256fed3ac240543a5d6d8d3a292a3239def1f939d18c6139a40a0839a231d33958a0f3394fb8b4392c4c5d3918c5e238b598033878e26b3828b640379bce5137839df33758d8c13740a3f836c21e2336703f8936703943362d840b360b263135a63ddb3570ed58351f28e73517af4534fd8f9434f2412834ee810e3415ef49340a2dc33380ffa7326090e2322fe9df321af5983209bee431caa44b316461b03157935130f8a76830be63352fff0f0b2fa0f73f2ee480802ecb0af8
  | 8, 4 => 0x4ef8d9b44ea4dd984db846f84d8b8bdc4d625a1e4d60ad1d4c976bcf4c5619084c3413564c197ce34beff0934bb054c54b7de2204a91f7fa4a46c8134982a83a48c49ed048be4be2488161e448812873485d335648262bfc47aa8650479eb2bf4763d512475dbbe84747e7a84729fcca46a7880d46a00c7e462e36a1462a81b7460f732745d30e8d4553225e455186bb454ab35b451c491b451b37f944fac764446b0d1e4464ac9d4424224d431145a443007ac44273a13c4210a9cf41dca50e416b83fa41484fe7412e2e314129e34b40fbaa5140cb005240bb73744005044c4004bb263ff68f7c3f6bf1183f22939f3ed3e4373eb9d19d3ea9d6383e95daab
  | 8, 5 => 0x5cd9d4965ccd19515cc31b125c99a7b05c851c6a5c09abb45be9bf4c5bd7019d5b8e454f5b75e7395b104e755b0a368f5abc8ed05ab1743c5aa362225a7d9c7c5a659f515a3189ca5a2ad2705a10bfd6599a7f12596d879458d9d41758afec95583fe4dd582b812f57f54dac57b36da457a5d1315759a0dd5709eed656fbbfa656f6dacc56dcfc7456bc14ea5627727b55c416e955b0691a55802c59555817c9554b873755432b305531749d54faa4b654c4023054b439e85497707f546fb41b52f4ce4052d9dbb352c7434052979231528778155259d3f65214412e520cb61851fdb13b51b693ab5169f3c250361d054fd860234fb656414f3dc68f4f23b3f5
  | 8, 6 => 0x6a08f33d69a020e96992b6f76990f250698745fb692341af6905f1de68fe8c8768fd01ac68ef120d689a8b93686b79bd6810f87c67fe436467fd978d67c38335679d2e7c6722695266a00faf668492776633c4bb661c891c65b7cff065a9e55465a3f96a659bd6d46589e6d0657e3cb1648b31c7641f140363ce40ab6388f31c63794d076341849a62f571bb62e151656256236e61f6fab761c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155faa0f485f42f66a5ee1b02f5ed814615ec4e5225ec0a0d45e9179445e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d220a4f5d17af7e5d16d8ca5cf92bd1
  | 8, 7 => 0x7703944876ce827376ccd5727656ba3b763302ef7610422375f5044775ae762f75a33844757c98e975091c447506df3b7433b9e77432ac4a742490e173fcdb2e73f2d57473effae773ed845973e2a59b73d6544573c806ee739aba4d733d97b772de8bd972b08f167265fc27724be98d7238ba2071ed8a39709007b36ffb47d66fe334a96f96aa0c6f18262b6efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66e6019a66e4858996def1a866ddf9bf86ddf391b6dd143dd6dc9ac696d7021b16d4e497e6ce1db266ccba2d86caaddd26c9dac1a6c53776b6c3fb0cc6c2af9786c21c35c6bdfc9916bd100ab6b6945db6ad2bbe86aad1ab56a9ca6ba6a971b29
  | 8, 8 => 0x85618e77855fe176852a6cca85096e75848e733984554d618379858d836bd5b08338b34d8335bccb833507758326c83f8319792382d244e082912c53826e74648245fc6c81a96b4a81825f1681609163811449ba80bf2f298080963d80761e008059a2527f7890767f4e6f717edfe1557edf79a77e66cd0b7e439ce07e29b6107e29734e7dc3de7e7dbe67387c29ac4f7bf5a68f7be7163e7be224367be06ce07b6994847b4f81ea7b0410d47ae5581c7a915ed17a72d5957a5260d57a4a86af7a32246e7a00961c79eed83c79eac4a479e8677d796de2c77947844078dc266778bbf1df7845acd6781bbe88781b5a2d77e702e17761408c775fe21d77180559
  | 8, 9 => 0x95f6170295ef1abf95a94f0e9575775e9462b9ff943c37c09422854893ef512a936e5d7d924c0e4492271bc392251e7692239134916cbbed913ca0a89117501e90ca03d590bff9e990bb5efa904481bd9016997d8fd5b8278f7e85b78f7b7f1a8f532f108f0d1f5a8f07ff298e51afca8d9263128d8d8c8c8d7050208cf9d90f8ca08ee28bd5dd3d8b46ae338b313f378af104c38aebb8cd8abc432d8a59084f8a4cadd08a31c0758a2e6d01896c6154891d8b738916220789118686890870db88f3d1a288d9bf08887fc31787b9792f878f7c00873abcfc873a7812869920c38679d8ee866762fa863e8dca863dcb34860986fd85f394f385d3cf8785a5fba6
  | 8, 10 => 0xa71f529ca6c36e48a69ea38aa641cd3da6132c8fa5e1048ba595d4a4a53e5d47a46d1040a381d7eaa2dc573ea2856c09a2816e63a23a47c4a22ad984a1817081a1798e48a1227608a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f8dc5079f7083209f665d639ee876949ed6f20d9e7fde839e6b37349e57715f9ddc40279d9b0b2d9d7dd3be9d74f3089d5b548d9d4346a79c975c789c702a6a9c0081ff9b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199601a5b99563c299953801d98a02c33988a940b9856c76d980b9786977ecc11976cea5a973ed5bb971d1063971b78fa971b0b0c971576b396bfd52d96598bf0
  | 8, 11 => 0xb9b6b765b94a71c2b917cd8fb91526ddb8a6039ab873dd03b7f3667ab777c4cfb7304f88b6e81122b6b87180b6ad522db5f3d32ab5c96880b5ae34cbb428e0a8b3a73663b38bd90ab38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b2c3d893b270e6dfb1b9b89cb1b07a29b1aaa775b1835a13b12b8a76b0ba412eb0a24d24afe6373aadeac070ade48d5aade478c5adb40031ada8e087acd12ef0acb3705eac905a35ac857047ac72f642ac3f656fac0707d9abfe9dd5abdc3790aba938e9aba72f48ab8d39dcab8343f3aaab0016aa83b7faa8fc6209a8b166afa8adeb37a86d7689a7c9a9c0a7b6a8d1a7a52599a787170ba7451c10a7325707
  | 8, 12 => 0xca6f605dca5fb61ac9eba3e0c95ae30ec93813c2c9317ce4c92832a7c8281008c8056c20c7bf2e41c79653a8c78ef939c74fc98cc712a95cc61b6dcdc5d12534c5c05a0ac5abd254c4c3a943c4724e40c404d970c3c94e1ec397ce49c35c2706c31a71ffc3031b4ec2b7086fc2938dd3c2797b39c267a10bc24a4dcbc2054b3fc1c7c6d9c1a029c6c1162fb5c0acaabbc01f313fbffa6377bf45b7d7bf258e37bf043721be9151c1be447e4cbe3cff8dbd29a123bd0b56b6bcfc50b1bceb6dddbcd86f7ebca947c7bca76cc7bc61b383bc493651bc0b478bbbfe3380bb73ec4ebb004d94baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071ba0fad65
  | 8, 13 => 0xdb194a79da67937eda3bba91d9ab3204d980a4dad9572f2ed92f797bd90dbaecd909a4cbd8bf007fd8a058a1d86244efd8233b4ed76b586dd7575791d74a8cf3d744e4e4d7244ef1d7202886d64c5e49d63718a9d621e117d57b2f68d5785759d54d50f2d513ef94d4f48d21d4950c5cd4029aa7d3e62795d3dcceafd3c2bc15d382f9b6d3261dd9d303e22ad2ef3c3dd220727dd2093797d1bae1c4d134612bd0a04b2cd08ef8b3cfe6e6c3cfa4cb5dcf7e006acf304b41cf1e1ca8cee4c0d7ce88a557ce2f4783ce21b05ace077de0cdfdc547cdd866edcd75390ecd3d5fe9ccaea0ebcc498e70cb9ed109cb0bf4d2caea6e3dcaada87dcaa8a944ca78034c
  | 8, 14 => 0xea205b2ae9c11186e9b49d18e98d012ee955a311e92f5526e90c618ae8d515bce7b46f4be7ab06f8e7a23e5ee75a5974e7489cb8e6c9add1e6b6c017e646e807e642a797e60659a2e5b3348ae567925ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e45009ede43e99c8e3e7eb29e3db6be9e39c45fae28d7487e25122e0e24d3f82e1b418c1e1580fdde144e1cae1063b85e079795be02ff8c6dffc3c88dff6d8e6dfdc66f4dfdbee33dfd17d5fdf80c0bcdf7e4a35df632782df3590d5df333469df3041e7deea97d0ded08536de8fe568de2301cddd836026dd2676c2dcdb46dbdc73032bdc400327dbfc84aadba8f6f6db9cc1d4db9620ccdb6181a4
  | 8, 15 => 0xfac7f7bafab63cc8fa615c89fa3b72c5fa0434e2f9ebca26f98415fcf9652d57f921b10ff891dd94f889789af8213c27f7e6f7f4f7e43a7df7c4f1aef7705476f6d70d67f6ba45b7f65f52daf65a6128f5fca222f5d284e5f589f083f4eb2b32f4e5aef1f4ae1d67f4a87c20f43ab31cf412b20ef3af6996f39a63bcf2d80fa1f2cdd8a2f2a17b2cf28e22a6f2301733f1b3c92ff16dda4df1585dc2f1551f9cf1009c85f0fd7c3cf0fa02bdf0f52b22f0e506c5f0c94cbff09d6ea6f07ed1b1efced22eef56e089ef463ff4ef3d15ceef3c85c6ee9ef714ee5c5056ee43f5cfee2ab061edc89cd9edc22ff3ec628b55ec49cb77ec02065ceb9a0147eb6e52df
  | 8, 16 => 0xffa59132ff958801ff87ae4aff6babe3ff59cf87ff42f187ff27f417ff1600c5ff11ddb5fea82cddfe9888c1fe1aa226fe120a71fe02d276fcfd74c7fcd07d12fc481500fc1715cdfbd7cab9fbc218b3fbb7c077fbb254fcfba678c4fb8c9ad2fb741cc7
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35abfe9dd5aa83b7faa71f529ca11191f490a7af9c904481bd85e9baae7f7890767be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000cccc0000ffff0000cccc0000ff00ff0000000000ff00ff0000000000f0f0a0a0c0c00000f0f0a0a0c0c00000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0a0a000000000f0f0a0a000000000ffffffffcccc00000000000000000000
  | 0, 1 => 0xffffa0a000000000ffffa0a000000000ffffa0a0ffff0000f0f0a0a000000000ccccccccccccccccccccccccccccccccfcfcfcfcccccccccf0f0f0f000000000ffffffff000000000000000000000000ffffa0a0ffff0000ffffa0a0ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffcccccccc0000000000000000
  | 0, 2 => 0xffffffffccccccccffffffffccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffff0000ff00ff0000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffa0a0cccc0000ffffa0a0cccc0000f0f0f0f000000000f0f0f0f000000000f0f0a0a0f0f00000f0f0a0a0f0f00000
  | 0, 3 => 0xffffffffcccc0000ffffffffcccc000000ff00ff00ff00ff00ff00ff00ff00fff0f0a0a0c0c08080f0f0a0a0c0c08080ffffffff00000000ffffffff00000000ff00ff00ff00ff00f000f000f000f000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff000000000000ffff000000000000eeeeaaaacccc0000eeeeaaaacccc0000
  | 0, 4 => 0xffffffff00000000f0f0f0f000000000ff00ff00cc00cc00ff00ff00cc00cc000f0f0f0fffffffff0f0f0f0ffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000f0f0a0a0e0e0a0a0f0f0a0a0e0e0a0a0aaaaaaaa00000000aaaaaaaa000000000000ffff3333ffff0000ffff3333ffff000000003333ffffffffffffffffffff
  | 0, 5 => 0xffffaaaa00000000ffffaaaa00000000ffffaaaaffff0000ffffaaaaffff0000fffffffffffffffff0f0f0f000000000ff00ff00ff00ff00ff00ff0000000000ff00ff00fc00fc00f000f000f000f000f0f0f0f0c0c00000f0f0f0f0c0c00000f0f0f0f0f0f00000f0f0f0f0f0f00000cccccccccccccccc0000000000000000
  | 0, 6 => 0xffffaaaacccc0000ffffaaaacccc0000ffff0000cccc0000f0f00000c0c00000ffffa0a0ffffa0a0f0f0a0a0f0f0a0a0cccc0000cccc0000cccc0000cccc0000ff00ff00cc000000ff00ff00cc000000ffff0000cccc0000ffff000000000000ff00ff00cc00cc00ff00ff0000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 0, 7 => 0xa0a0a0a000000000a0a0a0a000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffff0000000000ff00ff0000000000f0f0a0a0f0f08080f0f0a0a0f0f08080aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffa0a0ffff0000f0f0a0a0f0f0000000000000ffffffff00000000ffffffff55555555555555555555555555555555
  | 0, 8 => 0xffffffffcccccc0000000000000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fff00ff00f000f000ff00ff00f000f000fff0fff000000000fff0fff000000000f000f000f000f000f000f000f000f000aaaaaaaa88880000aaaaaaaa88880000ffffffffcccc88880000000000000000ffff0000ffff0000f0f0000000000000
  | 0, 9 => 0xcccc0000cccc0000c0c00000c0c000000000000000000000ffffffffffffffffffffaaaacccc8888ffffaaaa00000000ffffaaaaffffaaaaffffaaaaffffaaaa0000ffff0000ffff0000ffff0000ffffffff0000ffff00000000000000000000f0f0f0f0f000f000f0f0f0f0f000f000fff0fff000000000f0f0f0f000000000
  | 0, 10 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00ff00ff00f000f00000000000fffff0f0ffff0000f0f0f0f0000000000000000033333333ffffffffffffffffffffff00ffffff0000000000000000000f0f5f5f1f1f5f5f0f0f5f5f1f1f5f5f00ff00ffffffffff00ff00ffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 11 => 0xffffffffccccc0c00000000000000000aaaaaaaa88888888aaaaaaaa88888888ffffffffffff00000000000000000000fff0ffa000000000fff0ffa000000000f000a000f000a000f000a000f000a000ffff0000fcfc0000f0f00000f0f00000ffff0000cccc0000fcfc0000cccc0000ffffaaaacccc8888ffffaaaacccc8888
  | 0, 12 => 0xffffa0a0ffff00000000000000000000aaaaaaaa88888888aaaaaaaa00000000ffff0000cccc00000000000000000000f0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ffffa0a0ffffa0a00000000000000000f0f0f0f0f0f0f0f0f000f00000000000ffffff00ffff00000000000000000000
  | 0, 13 => 0xf0f0f0f0c0c0c0c0f0f0f0f000000000ffffa0a0cccc8080ffffa0a0cccc8080ffff0000cccc0000cccc0000cccc0000ffff0000ffff0000f0f00000f0f00000fcfcf0f0cccc0000f0f0f0f000000000ffffeeeeccccccccffffeeeeccccccccf0f00000f0f00000f0f00000f0f00000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa
  | 0, 14 => 0xf0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffff00ffff0000ffffff00ffff0000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff00000000ffff000000000000ffff0000ffff0000ff000000ff000000ffff0000ffff0000ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888ffffffffccccccccffffffff00000000
  | 0, 15 => 0xffffa0a0ececa0a0ffffa0a0ececa0a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa033333333333333330000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 1, 0 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffffffaaaa0000000000000000f0f0a0a0fffffffff0f0a0a0ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffff0000eeee0000ffff0000eeee0000ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f000
  | 1, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff0f0f0a0a0f0f0a0a0f0f0a0a000000000fcfca8a8cccc8888fcfca8a8cccc8888ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffff0f0f0f0fffffffff0f0f0f0fcfcfcfcccccccccfcfcfcfcccccccccff00ff00ff00ff00f000a000f000a000ccccccccccccccccffffffffffffffff
  | 1, 2 => 0xff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaa88aa88aaaaaaaaaa88aa88fcfcececccccccccfcfcececcccccccc0f0f5f5f000000000f0f5f5f00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccccccccccccccccccccccc00000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000
  | 1, 3 => 0xfffff0f000000000f0f0f0f000000000ffffffffffffffffffffffff00000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c000ff00ff00ff00ff0fff0fff0fff0fffff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaff00aa00ff00aa00ffffffff00000000f000f00000000000f0a0a0a0f0000000f0a0a0a0f0000000
  | 1, 4 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fff0ffa0fff0ffa0f0f0a0a0f0f0a0a0ffaaffaa00000000ffaaffaa00000000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffff0000ffff3333ffff0000ffff3333000000003333ffff000000003333fffffff0fff0fcf0fcf0f0f0f0f0f0f0f0f0cccc8080cccc0000cccc8080cccc0000
  | 1, 5 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ffffffffff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000cccc8888cccc8888cccc8888cccc88880f0f0f0f000000000f0f0f0f00000000ffffffff00000000ffffaaaa000000000f0f5f5f0f0fffff0f0f5f5f0f0fffff00ff00ffcccccccc00ff00ffcccccccc
  | 1, 6 => 0xffff0000cccc0000ffff0000ffff000000005f5f0000ffff00005f5f0000ffff00ff00ff0000000000ff00ff0000000000ff00ff00cc00cc00ff00ff00cc00cc33332222333322223333222233332222f0f0f0f0ccccccccf0f0f0f0ccccccccfff0aaa0fff0aaa0f0f0a0a0f0f0a0a0ffffffffffff0000ffffffffffff0000
  | 1, 7 => 0xffffff00cccccc00ff00ff00cc00cc00fffff0f0ffff0000fffff0f0ffff000033333333333333333333333333333333fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ee00ee00ff00ff00ee00ee00ffff0000cccc0000ffcc0000cccc0000ccccccccccccccccc0c0c0c0c0c0c0c00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 1, 8 => 0xf0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000ffffffff0000fcfc0000ffff0000fcfc0000f0f0f0f0fffffffff0f0f0f0ffffffffff00ff0033333333ff00ff0033333333ccccc8c8ccccc8c8ccccc8c8ccccc8c8ffffffffff00ff00ffffffffff00ff00ffffffffcccc0000ffffffff00000000
  | 1, 9 => 0xa0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a0ffffaaaaffff8888ffffaaaaffff8888cccc8888cccc0000cccc8888cccc0000fffffffffffffffff000f000f000f000fffffffffffffffff0f0f0f0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffffffff00000000f0f0a0a000000000
  | 1, 10 => 0xffffffffcccc8888ffffffffcccc888800ff00ff33ff33ff00ff00ff33ff33ffcccccccccccccccccc00cc00cc00cc00fffffffff0f0f0f00000000000000000ff00ff00ff00ff00ff00ff00cc00cc00fffff0f0ccccc0c0fffff0f0ccccc0c0f0f0000000000000f0f0000000000000ff00ff00ccccccccff00ff00cccccccc
  | 1, 11 => 0xfff0ffa0fff0ffa0fff0ffa0fff0ffa0ffffffffcccc0000cccc0000cccc0000afafafafafafafafafafafafafafafafff00ff00fc00fc00ff00ff00fc00fc0000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffaaaaaaaaaaaaffffaaaaaaaaaaaa00005555ffffffff00005555ffffffff
  | 1, 12 => 0xfffff0f0fffff0f00000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0afafafaf00000000afafafaf00000000a0a0a0a080808080a0a0a0a080808080f0f0a0a0f0f0a0a0f000a000f000a000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbcccccc88cccccc88cccccc88cccccc880000aaaa0000aaaa0000aaaa0000aaaa
  | 1, 13 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffccffcc00000000ffccffcc00000000ffff0000ffff0000f0000000f0000000ffffffffeeeeeeee0000000000000000cccc0000cccc00000000000000000000ff00ff00ff00aa00ff00ff00ff00aa00aaaaaaaaa8a8a8a8a0a0a0a0a0a0a0a0
  | 1, 14 => 0xfffffffff0f0a0a0fffffffff0f0a0a0ffffaaaa00000000aaaaaaaa00000000cccccccccccccccc888888888888888800000000ffffffff0f0f0f0ffffffffff0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0ccccddddccccddddccccddddccccddddfffffff0fffffff00000000000000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 15 => 0xaaaaaaaaaa88aa88aa00aa00aa00aa0000000000cccccccc00000000ccccccccffffff00ffffff00ff00ff00ff00ff00ffccffccccccccccffccffccccccccccdddd5555cccc0000dddd5555cccc0000ffffffffccccccccf0f0f0f0c0c0c0c0ffffffffffccffcc0000000000000000ff00ff0000000000f000f00000000000
  | 2, 0 => 0xff00ff00cc00cc000000000000000000ffffffaa00000000ffffffaa00000000fff0ffa0fff0ffa0ff00ff00ff00ff00ffff0000ffff0000ff00000000000000f0a0a0a000000000f0a0a0a000000000f000f00000000000f000f00000000000fcfcfcfc00000000fcfcfcfc00000000ffff0000ffcc0000ffff0000ffcc0000
  | 2, 1 => 0x55553333777700005555333377770f0f5f5f5f5f5f5f0f0f5f5f5f5f5f5fcccccccccccccccccc00cc00000000000f5f5f5f0f5f5f5f0f5f5f5f0f5f5f5f55555555444444445555555544444444ff00ff00aa00aa00ff00ff00aa00aa00ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ffffffffffccffccff00ff00ff00ff00
  | 2, 2 => 0xffffaaaaff00aa00ffffaaaaff00aa00ffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffff0000ffff0000aaaa0000aaaa0000ffffff00ffccff00ff00ff00ff00ff00ffffffffccccccccff00ff00cc00cc00a0a0a0a0ffffffffa0a0a0a0ffffffff0000555511115555000055551111555500005555000055550000555500005555
  | 2, 3 => 0xfffffffffffffffffffffffff0f0f0a0f0f0f0a0f0f0a0a0f0f0a0a0ffffffffffffffff0000000033333333f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c050505050505050505050505050505050fffff0f0ccccc0c0f0f0f0f0c0c0c0c0ff00ff00f000a000ff00ff00f000a000ff00ff00ff00cc00ff00ff00ff00cc00
  | 2, 4 => 0xf0f0f0f0c0c0c0c00000000000000000ffffff0000000000ffffff0000000000fcfcfcfccccccccc0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffffccccffff0000ffff0000ffff0000ffff0000ffffffffffffffff0000000000000000ffffffffcccccccc
  | 2, 5 => 0xffffffffccccccccfcfcfcfcccccccccff00ff00ff33ff33ff00ff00ff33ff33aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffffffccccccccffff0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0a0a0ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0f000a000f0f0a0a0f000a000fffffffffcfcfcfcf0f0f0f0f0f0f0f0
  | 2, 6 => 0x55555555000000005555555500000000ffccffccccccccccff00ff000000000000005f5f00005f5f00005f5f00005f5fffffffffccccccccccccccccccccccccff00ff00f000f000f000f000f000f000fffff0f0fcfcf0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0f0a0a0a0a0a0a0a00f0f0f0fcccccccc0f0f0f0fcccccccc
  | 2, 7 => 0xcccccccccccc8888cccccccccccc88880000ffff0000cccc0000ffff0000ccccffffffffff00ff00000000000000000000000000333333330000000033333333ffffccccccccccccffffccccccccccccf0f0f0f033333333f0f0f0f033333333aaaaaaaaaaaa8888aaaaaaaaaaaa8888ff00aa00ff00aa00ff00aa00ff00aa00
  | 2, 8 => 0xff00ff00ff00ff0000ff00ff00ff00ff0000ffff0000ffff0000000000000000ff00ff00ff00ff00aa00aa00aa00aa00aaaaa0a0a8a8a0a0aaaaa0a0a8a8a0a0f0a0f0a0f0a0f0a0f0a0a0a0f0a0a0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffffffaaffffffaa0000000000000000f0f0f0f0f0c0f0c0f000f000f000f000
  | 2, 9 => 0xf0f0a0a0f0f0a0a00000000000000000fffffffffcfcfcfc0000000000000000cccccccccccccccccccc8888cccc8888ffffaaaa00000000ff00aa0000000000ffffffffcccccc00ffffffffcccccc00ececa0a0cccc0000ececa0a0cccc00000000ffff0000ffff0f0fffff0f0fffffffffaaaacccc8888aaaaaaaa88888888
  | 2, 10 => 0xf0f5f5fffffffff0f0f5f5ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa33333333aaaaaaaa33333333ffffffffffffffffff00ff0000000000ffffaaaaeeeeaaaaaaaaaaaaaaaaaaaafffffffffffffffff0f0a0a0f0f0a0a0
  | 2, 11 => 0xffffffaa00000000ffffaaaa00000000ccccccccccccccccc0c08080c0c08080ffffaaaaffffaaaaffffaaaa00000000cccc5555cccc5555cccc5555cccc5555ffffffff0000000000000000fffffffffafaaaaafafaaaaafafaaaaafafaaaaa000000003333333300000000ffffffffccccccccccccccccc0c0c0c000000000
  | 2, 12 => 0xaaaaaaaaccccccccaaaaaaaaccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaffaaeeaaeeaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaa00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffccffcccccccccc0000000000000000ffffffffffffcccc0000000000000000
  | 2, 13 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000cccc0000ffffffffccccc0c0ffffffffccccc0c0ffffff00cccccc00ffffff00cccccc00fffffff000000000f0f0f0f000000000fffffff000000000fffffff000000000ffff0000ffcc0000ff000000ff000000bbbbaaaa33330000bbbbaaaa33330000
  | 2, 14 => 0xcfcfcfcfcccccccccfcfcfcfccccccccffaaffaaffaaffaaffaaffaaffaaffaaffffffffccccccccffffffffffffffffffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0ffffffffaaaaaaaa0000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ccccffffccccffffccccffffccccffff
  | 2, 15 => 0xffffffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeefafaaaaaaaaaaaaafafaaaaaaaaaaaaa33333333333333332222222222222222cccccc00cccccc00cccccc00cccccc000f0f0f0f0f0fffff0f0f0f0f0f0fffffafaaafaaafaaafaaafaaafaaafaaafaaffffffffffffccccffffffffffffcccc
  | 3, 0 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000f0f0f0f0f0f0f000f0f0f0f0f0f0f000fafafafafafafafafafafafafafafafaaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000ccccffccccccffccccccffccccccffccccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 3, 1 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff000f000fffffffff000f0000000000000000000f0f0f0f0f0f0f0f0ffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ffffffffffffaaaaffffffffffffaaaaccccccccccccccccccccccccffffffffccccccccccccccccffffffffcccccccc
  | 3, 2 => 0xffffafafffffafafffffafafffffafafccccffffccccffff0000000000000000aaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0affffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa000000000000000000000000cccc000000000000cccc000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffff
  | 3, 3 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccc8080cccc8080cccc8080cccc8080ddddddddccccccccddddddddccccccccaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffffffffffffffff000000000000ffffffccff00cccc0000ffccff00cccc0000ffffffaaffffffaaaaaaaaaaaaaaaaaa
  | 3, 4 => 0xafafafafffffffffafafafafffffffffffff5050ffff5050ffff5050ffff5050f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f033330000333300003333000033330000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffffff00000000ffffffffffffffff0f000f000f000f000f000f000f000f00
  | 3, 5 => 0xfffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cca0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000aaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0fffffffff0f00000fffffffff0f000000f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ffffffff0000000000000000
  | 3, 6 => 0xafafaaaaafafaaaaafafaaaaafafaaaaf0a0f0a000000000f0a0f0a00000000050505050000000005050505000000000ffffffff00000000ffffff0000000000fcfc0000cccc0000fcfc0000cccc0000ffff0f0fffff0f0f0f0f0f0f0f0f0f0ff0f0f000f0f0f000f0f0f000f0f0f000fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 3, 7 => 0x33333030333330303333303033333030fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffaaaaaaff000000ffaaaaaaff000000a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccc0000cccccccccccc0000
  | 3, 8 => 0xffffffff33330000ffffffff33330000ffffaaaaffffffffffffaaaaffffffff5555555550505050555555555050505000ff00ff00ffffff00ff00ff00ffffffffffffffccccccccaaaaaaaa8888888803030303333333330303030333333333a0a0a0a0a0a0a0a0a000a000a000a00000000000333333330000000000000000
  | 3, 9 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0cc00cc00cccccccccc00cc00ccccccccffffffff00000000aaaaaaaa00000000ffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffff0000ffffffffffff0000ffffffff33333333333333333030303030303030
  | 3, 10 => 0xffccffccffccffccffccffccffccffccffffffffffccffccffffffffffccffcc0c0c0c0ccccccccc0c0c0c0ccccccccc5555555555555555550055005500550055555555550055005555555555005500fffffafafffffafafffffafafffffafacccc0c0ccccc0c0ccccc0c0ccccc0c0cffffffffaaaaaaaaffffffffaaaaaaaa
  | 3, 11 => 0xaaaaaaaaaaaaaaaaa0a0a0a000000000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e00f0f0f0f0f0f00000f0f0f0f0f0f00000000555500005555555555555555555500ff00ff55ff55ff00ff00ff55ff55ffccccccccccccccccccccffffccccffff00550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfc
  | 3, 12 => 0xfff0fff0fff0fff00000000000000000ffccffccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaa00aa0000000000f0f0f0f0f0000000f0f0f0f0f000000000ff00ff0fff0fff00ff00ff0fff0ffffafaaaaaf0f00000fafaaaaaf0f00000cccccccccccccccccccc0000cccc0000ff00ff00ff00ffffff00ff00ff00ffff
  | 3, 13 => 0xcccccfcfcccccfcfcccccfcfcccccfcfff00ff000f000f00ff00ff000f000f00fffffcfcccccccccfffffcfccccccccc00000000ffff000000000000ffff0000f0f0f0f0f000f000f0f0f0f000000000ffffffaaffffffaaffffaaaaffffaaaaccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 3, 14 => 0xff00ff00ff00f000ff00ff00ff00f000ccccffffccccffffccccccccccccccccf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0aaaaaaaa00000000aa00aa0000000000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ffaaffaaff00ff00aaaaaaaa00000000aaa0aaa0aa00aa00aaa0aaa0aa00aa00fffffff0fffffff0fffffff0fffffff0
  | 3, 15 => 0xaaaaafafaaaaafafaaaaafafaaaaafaffffffffffffffffff0f00000f0f00000fcfca8a8fcfca8a8fcfca8a8fcfca8a833333300333333003333330033333300ffffffffccccccccffccffccccccccccccccffffccccccccccccffffccccccccfff0fff0ff00ff00f0f0f0f00000000000555555005555550055555500555555
  | 4, 0 => 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f000f000f0f0f0f0f000f000f0ffaaffaa00000000aaaaaaaa00000000f0f0f0f000000000f000f00000000000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaccffccffccccccccccffccffcccccccc
  | 4, 1 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffaaaaf0f0a0a0ffffaaaaf0f0a0a00fff0fff0fff0fff0fff0fff0fff0ffffff0fff0ff00ff00fff0fff0ff00ff00a0a0a0a0a000a000a0a0a0a0a000a000000f000f000f000f0f0f0f0f0f0f0f0fcccc0000cccc0000ffffffffffffffff
  | 4, 2 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f000f0f0f000ffff00ffffff00ff00ff00ff00ff00ffafafafafaaaaaaaaafafafafaaaaaaaaffffff00ffccff00ffffff00ffccff00afafafaf0f0f0f0fafafafaf0f0f0f0ff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff00000000ffccffcc00000000
  | 4, 3 => 0xccccccffccccccffccccccffccccccfffcfcfcfccccccccccccccccccccccccc000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0a8a8a8a888888888a8a8a8a888888888ccccccccccccccccccffccffccffccffcccc0000cccccccccccc0000cccccccc
  | 4, 4 => 0xf0f00000f0f00000f0f00000f0f00cc00cccccccccc00cc00ccccccccccfffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00ffffeeeeffffeeeeffffeeeeffffeeee0000ffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000ff00ff0000000000ff00ff00ff00ff00
  | 4, 5 => 0x3333333333333333333300003333000088888888cccccccc88888888cccccccc0000aaaa000000000000aaaa00000000ffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00fffffffffff0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 4, 6 => 0xfcccfcccccccccccfcccfccccccccccccccc0000cccc0000ffff0000ffff0000fffffffffcfcfcfcfffffffffcfcfcfc33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff00330033333333330033003333333333f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
  | 4, 7 => 0xff00ff00000000000000000000000000aaaaaaaa00aa00aaaaaaaaaa00aa00aa0000000000000000ffff0000ffff0000ff00ff00fff0fff0ff00ff00fff0fff0ffffccccffffccccffffccccffffccccfffff0f0fcfcf0f0fffff0f0fcfcf0f0000055550000ffff000055550000fffff0f0f0f0f0f0f0f0f0f0f0f0f000f000
  | 4, 8 => 0xffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcccccc00cccc0000cccccc00cccc0000aaffaaaaaaffaaaaaaffaaaaaaffaaaa00ff00ff00ff00ffffffffffffffffffffffffccccccccccffffffccccccccccff00ff00ff55ff55ff00ff00ff55ff55
  | 4, 9 => 0xfff0aaa0fff0aaa0fff0aaa0fff0aaa0fefefefeccccccccfefefefecccccccc0f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f000ff00ff00aa00aa00ff00ff00aa00aaff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff0fffffff0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0f0fffff0f0f
  | 4, 10 => 0xffffffffffffffffffff0000cccc00000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa
  | 4, 11 => 0xffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00000000ffffffff00000000ff00ff0000005050000050500000505000005050ff00ff00ffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0fff0fff0fff0fff00000f0f00000f0f0f0f0f0f0f0f0f0f
  | 4, 12 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f00000f0f00000f0f00000f0f0000ffffffff00000000fffff0f000000000ffffffffffffffffffffffffcccccccc00ff00ff00f000f000ff00ff00f000f0ffffffffcccccccceeeeeeeecccccccca0a0a0a0a0a00000a0a0a0a0a0a0000000000000ffffffff00000000f0f0f0f0
  | 4, 13 => 0xfcfcf0f0cccc0000fcfcf0f0cccc0000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00000ffff000000000000ffff00000000ffffffffffff0000ffff0000ffff0000ff00ff00ff000000ff00ff0000000000f0f0f0f0fff0fff0f0f0f0f0fff0fff00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0f0fffff0f0fffff0f0fffff0f0f
  | 4, 14 => 0xffaaffaaffaaffaaffaaaaaaffaaaaaa55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa00f000f000f000f0f0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ffffeeffeeccccccccffeeffeeccccccccffffffffffffffff00000000ffffffff0000ffff0000ffff0000f0f00000f0f0
  | 4, 15 => 0xff00ff00ff00ff00fffcfffcccccccccfffcfffcccccccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccdddddddddddddddd
  | 5, 0 => 0xf0f0f0f0f0f00000f0f0f0f000000000f0f0f0f0000000000000000000000000cccccccccccccccc00cc00cc00cc00ccffffaaaaffffaaaaf0f0a0a0f0f0a0a0ff00000000000000ff00000000000000a0a0a0a0a0a0a0a0a0a0a0a0000000000000000000000000ffffffff00000000ff00ff00ff00ff00ffffffffffffffff
  | 5, 1 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaf0f0f0f0f000f000f000f000f000f000ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffffffffccccccccffffcccccccccccc
  | 5, 2 => 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0f05055555050555550505555505055555aaaaaaaa00000000a0a0a0a000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc0000000000005555555555550000555555555555
  | 5, 3 => 0xffffffff00000000ffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000000cccccccc00000000ff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000fcfcccccccccccccfcfcccccccccccccc0c0c0c0ccccccccc0c0c0c0cccccccc
  | 5, 4 => 0xffaaaaaa00000000ffaaaaaa00000000ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffff000000000000000000fcfcececfcfcececfcfcececfcfcececccccccccccccffffccccccccccccfffffafaaaaa00000000fafaaaaa00000000fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0000000ff000000ff00ff00ff00ff00ff
  | 5, 5 => 0x33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ffffff00ffffff00ffff0000ffff000000ff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00f0fff0f0f0fff0f0f0fff0f0f0fff0f0cccc0000cccc0000cccccccccccccccc
  | 5, 6 => 0xfffff0f000000000fffff0f000000000ffccccccccccccccffcccccccccccccc00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f00000f0f0000054545454545454545454545454545454
  | 5, 7 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000ff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff00abababababababababababababababab0f0f0f0f0fff0fff0f0f0f0f0fff0fff
  | 5, 8 => 0xffff0000ffff0000ffff00000000ff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff00000000ff0fff00ff0fff00ff0fff00ff0fff000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000333333333333333333333333ff00ff00f000f000ff00ff0000000000ff00ff00fa00fa00ff00ff00fa00fa00
  | 5, 9 => 0xcccccccccccccccc0c0c0c0c0c0c0c0c0000000000000000ffffffffffff0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaacccccccccccc00000000000000000000
  | 5, 10 => 0xccccc0c0cccc0000ccccc0c0cccc0000aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f000000000000000000000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff
  | 5, 11 => 0xfafafafaaaaaaaaafafafafaaaaaaaaa00ff00ff00ff00ff00f000f000f000f0000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500005555000000000000555500000000ffcc0000cccc0000ffcc0000cccc0000
  | 5, 12 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa00000000555555550000000055555555ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfcccccccccccffffffffccccccccffffffff
  | 5, 13 => 0xf000f000f000f0000000000000000000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffeeeeeeeeeeeeeeeefffff000fffff000fffff000fffff000
  | 5, 14 => 0xffffffffffffffffffffffffff00ff00050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefefff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000
  | 5, 15 => 0xff000000ff000000ff000000ff00ff00ff00ff00ff00cc00cc00cc00cc000303030303030303030303030303030300000000000000003333333333333333ff00f000ff00f000ff00f000ff00f000ffffffffffffffffff000000ff000000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0
  | 6, 0 => 0x550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaafafafafa00000000fafafafa0000000000330033003300330033003300330033ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 6, 1 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 6, 2 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00fafafafafafafafaaaaaaaaaaaaaaaaafa00fa00fa00fa00fa00fa00fa00fa00fcfcfcfcfcfcfcfccccccccccccccccc
  | 6, 3 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffafffff0f0f0f0f0f0fffff0f0f0f0f0f0fc00fc00fc00fc00fc00fc00fc00fc00fcfcfcfcfcfcfcfc0000000000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 6, 4 => 0xfffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c0600404404c020440040480604404401c0604004400c0605000404c0602400400c06004084048060240440280604408400c0604008403c020240040080e0340b4028020300b40280602408401c0601404400c02004004
  | 4, 0, 1 => 0x2802044004054140340b4
  | 5, 0, 0 => 0x1c01c2608c0450000301816094085000070180908804500003008240580050001c00c0208c085000170280604404500006024220840450002000c060241650001f028020440450001c00c020400850001c00c140780850001c01c020740450001c01c1b06804500019018090600450001700c060400450000701809058005
  | 5, 0, 1 => 0x700811058005000320c4090580b500007018300880450001c01c060500450002f00c020240050002e01c060240450000a0082d0340b50001c01c0208c085000030b0090580050001c00c2b068085000070182a0580450000701829058045000030181402c28500003018110680850001c028020440850000300827068085
  | 5, 0, 2 => 0x2000c0204416500003018110580050001c01c020f004500003018090ec0850001c0083a03404500032018090580b500007018110e004500007008230e40450001700c0600404500003018090e00050003700c060240450001c008360680450001c008350d00450001c04802024045000030cc110580050001f00c02004045
  | 5, 0, 3 => 0x70184905804500007008480580450001c00c02050005000030180905847500007018110fc0450001c00c021180850001c04c020240050000311411058085000071104305804500003018091080050003701c060240450002f00c02024415000021000d0fc0b500003018090f80850001c00c020040850002e0f409034045
  | 5, 0, 4 => 0x1c0281b0340450000a0081102c285000030182a0580050004e01c060441650001c01c020400450001c01c1407804500032008110580b5000020040d02c4a500003008110e00050000f018090d004500007018110880450004d00c020240b500003018090880050004c00c06044085000060441612c0850001c008140204a5
  | 5, 0, 5 => 0x3044160780050001c01c02148045000060242212c0850001f03c02024045000070181106804500003044161440850000700827068045000030180906800500003008111080050001c00c26050085000030182214008500007018160940450001c00c02050415000190cc090580050001c0081412c0850001c0083513c045
  | 5, 0, 6 => 0x3201811058045000030080102c2850001c01c0608c0450000315c110580850001c028560340450004e01c06024225000030081108800500032008090880b50004c008550340b50005400c060441650004e070070081450001c04802044045070020503401053600003008110fc00500019018090580050001c04c1b0d0045
  | 5, 0, 7 => 0x30181614000500007114110580450001c0085a068085000190081105800500003008110680050005400c060242250002f054090340450000216427068045000030081609400500007018090f80450001c01c020040450005407003008145000030242214408500007018090ec0450005800c0604404500003008140e4085
  | 5, 0, 8 => 0x1c00c1b06808500007018110580850700205034010626070031840d05860600003008110585f50002f00c0602408500003018111780850004c01c060440450004c00c0602400500007018090585d5070031705b0340460000301811058085000060241612c005000190080910800500032018090880450001c01c02118045
  | 5, 0, 9 => 0x1c00814020655000190082a058005000030180908808500007044161440450001c00c0219008500003024161440050001c01c2605004500007018221400450001c01c230780450001c00c020500850001c00c0218c0850001c00c020740850001c05414034045000030080c0fc0b5000190080908800500003018090fc085
  | 5, 0, 10 => 0x2e00c0602408500007018090880850001c01c020140450006801c0604404500017028060240450004e070070082350004c00c02044005000030182905808500007008110585d5028020440d02c676000020441612c0050000a008270340450001c01c020500850001f00c0605004500032008091980b50001f04c06024045
  | 5, 0, 11 => 0x1c00c020f008500003018110e00850001c1b8021a40450001c008141b40450001c0086c0680850000702422144045000030086b0580b500007008140e4045000030080c0680b500003018300880850001c028020240850006a00c0600404500013008270d00450001c04c021a40850001c00c060500850000715c11058045
  | 5, 0, 12 => 0x7018091080450001c0080e03404500007018111780450001c028020300450000301849058085000030084805808500003018110fc08500007018110580450000311043058085000060500d02c4a50007000c020500b50000604416084045000070cc110580450001f04c02044045000320086f0580b50004c054090340b5
  | 5, 0, 13 => 0x3018110880850002f01c060240450000f008090345d5
  | 6, 0, 0 => 0x1c00c161401e0218000700700816140046000740081103416129800070020246c058086000021b00d06839011800070021cc090580860001c01c02024230118001c82c0240d0580b60001915c090341617580007003008140345d60004e07007008090e18000705800c020c00460001c00c020247102180005c03018110580860006801c02024390118000700205850084046
  | 6, 0, 1 => 0x1c00c021f0160218000001c01c020500450001c00c7b0500d1e980005c1c0081412c0460001c1b01b0341a0118001e403008090580860002f00c060240d01180007007008091e004600003008160940b0a18000705800c060240460001c01c02058770118000707600814034046000030f4090342201180007007008750580460001c00c560343f0118000703201809058046
  | 6, 0, 2 => 0x1c00c0220016021800070021cc140340460000f00c060240d01180000c02050340e404600017070030981401180005c03018221400460001c024160784b0218000707f01c0202404600003008270347e0118000700315c140340460001c00c02050041f5800070260241608404600013008090d039011800070030082a0580060001c00c02024160218001381c01c02044166
  | 6, 0, 3 => 0x1c00c1b0348701180005c03044161440460001c00c0221816021800070070085e1400460002f00c020240d21580007003008840340460004e070030080d1198000700306c0d0680460001c00c0202483021800070820080905808600003008110680b0a180001c060440d0580460001c130030241e02180000c810240d0585360001c008141b00d0118000700709809058046
  | 6, 0, 4 => 0x1c0500d0784b01180000c06024160200b60004e070020500d12980000c02024380e40860008b00c02044160218000700a0088a0240460001c00c020500d01180007003008221400860000001c0602422011400070030081d0340460001c008400343f01180005c060242212c0460001c01c020582501180007007024220780460001c00c142240d0118002204e07003008146
  | 6, 0, 5 => 0x17070030081402180007007008930580460001c01c260245e0118001c0030086f0580b60001c01c020441a011800070020241608408600003008242481602d800070912400905808600003054090341602d8000700a008010340460001c00c0d0588f011800070030088e0340460001c00c022340901180007003008090680060001c008100344b0118000700700809230046
  | 6, 0, 6 => 0x3008990341a01180007003008980340460000325c090341601180007019008090580060000000c020441600140000c02044160e40860001c01c020249601180007007008090580860004e070070241607980007003008950040460005407003008090e1800070030080d2500460001f00c0602416011800070020242212c0860001c00c020247e02180000c060585002c286
  | 6, 0, 7 => 0x1c13003008140218000700a00811280046000030189f03416011800130020440d02c4a6000060241612c0b0a1800070030c4090580860009e00c020241600180000c060500d0100b60001c01c02274160118001c8020240d0880b60001c00c0d0689c0118000700326c140340460001c00c9a0240d1e980007007008230580460001700c02044161758000700309809088086
  | 6, 0, 8 => 0x1c1d8060500d01180005c0315c110580460001c01c0229016011800070a300809058086000740080903422129800008270341a12c0460001f064020585001180007007018161400460001c00c020c01602180005c03018090880860004c00c060240b0a180000c060241628804600003008112481602d8001501c00c020441660001c01c450241601180007003008a1058086
  | 6, 0, 9 => 0x1c00c060241602181c00c020500d0105370001c00c06050ac01180007003008162ac0860001c01c260c0160118002a803008140340460001c00c02034a90118000704c01c020c00460001c00c09058a80118000701300c1b034046000030b0092481602d800070030080929c0860001c01c020245e02180007003008a60340460001c244020503401180001ca500809058046
  | 6, 0, 10 => 0x1f01c060241601180007003008142cc0460001c00c14078040a180005c03008140e404600019018090341617580007032008090e00460001c01c090681e01180000c020181105808600003008b20583901180000809058210e40460001c00c022c40d0118001381c01c02024226000b003c020240d01180007003008092bc0860001c01cae024160118001c8020240d2b40b6
  | 6, 0, 11 => 0x1700c0908851011800070020040d0104a60000701809034220118001381c2dc020241660001c00811034b601180007003008301780860004e070020500d12d80000c090581e0e408600007008090583901180007003024162d40860001c00c09058b4021800070030081a1400860001c1300701809011800070031580d0680460001c13403008090118000700300810010286
  | 6, 0, 12 => 0x1c2f8020500d0118001501c00c090581e60001c160030081101180000c02050bd0e40460001c00c060245e021800070bc008690580860001c008090684b021800070032ec090580860001c00c060500d011800070070241b0580460001c00c0618c0d01180001c02024830e4046000ba008810241601180007032008110580460001c00c1b2e41a01180007003008162e0086
  | 6, 0, 13 => 0x1c00c800341614d80000c020400d0e404600007008091783901180000c140341e0e40460001c01c023101601180030003008090580b60001c01c020243b0118000700330c090580460001c00c02050c2011800070030500d2d40460001c00c02050b90118000700309809068086000c100c06024160218000700700830058086000c000c0202416175800070032fc09058046
  | 6, 0, 14 => 0x209c6c0341631d80030403018140340460001c008090341631980000c090585102c2860001f00c0209016011800070c50080905808600003008090883902180007007008090f80460001c02802044040a180007007018090580860000300827068040a18000bc03018090d00460001c00c020500d21580007003018640340460001c1c80202416021800070021000d068046
  | 6, 0, 15 => 0x1c1c8020500d0118001381c01c020241a60001c338030080902180007002034460104a600054070030080908980007003018300580860001c00c02040cd01180000c02044160200b60001c00ccc0341a1e98000700a008cb03404600007008810241601180000c02034163280460001c00c1b0d01a01180022c0a008110340460001c00c1b034c901180000c02050c8034046
  | 6, 1, 0 => 0x7000c02024161758000700a008d1034046000030080c0441602d80007007008381400460001c008010344b01180000c06024110580860001c01c0905851011800028020440d0e404600007008300583901180000c02024270580860001f00c02044160118000705800c0907804600003340090583901180007032024160780460004e07003008140a18001381c00c0233c0d6
  | 6, 1, 1 => 0x300811058a201180007003008090e00860001c00c090ac1602180000c81024d50587a60000300811058d40a180007003008161400060001c2f0020503401180005c0301811058046000070180905839011800008110584b02c2860000309c1b0341a01180007c030b00905804600003008060242202180007003008240580860001c00cd302416021800070d200869058046
  | 6, 1, 2 => 0x3008da03416011800070020241612c0060002f00c060440d011800070d900c020240860001c01c260243801180007032008090880460001f0bc030080901180000c060240d3600460001c04c061a40d01180035c2f00c0202404600003008270500d01180013803008140343960001c130021540d01180007013008cb0d00460004c00c020440b0a18000700302416358086
  | 6, 1, 3 => 0x1c00c02024e00218000700337c5b03404600019008110341617580000c06024de0580460001c01c02024dd0118000705800c0207404600003110020241602180007003018090600460001c1300300809001800070130086c03404600003008090683902180007007008090585d60001c00c020441602180007007370090580460001c1a007008300118000700336c09034166
  | 6, 1, 4 => 0x1c0080d1184b0118000704c008090204a60000300811034e501180007c030cc110580460001c00c2c024160218000706801c060240460001c00c020c0e402180007007098110580460001c130070081101180007003008e3034046000170bc03018090118000705800c020500460001f01c020441601180007007008093880460001c00c02050e101180005c0301811178046
  | 6, 1, 5 => 0x1c00c020445e02180007003008090500860001c01c020247101180005c1c00c1b0680460001701c06044160118000700a0088a0440460001c00c02004040a18001381c160030080960001f00c06024380118000700306c0d058e760001c00c02024e60218000700715c090580460004e0703200809059800070061b00d0680460001c01c7b024161e98001501c00c020241a6
  | 6, 1, 6 => 0x1c00c022c816011800070023b00d06804600017070030081d0118001c0030c4090580b60001c01c02024163ad80007007058500780460001c04c0602434011800070030088d0440460002f00c06024bd0118000702f00c020240860001700c060243f01180000c020441602cea60001c01c02024380218000bc033a4090340460001c0086c2e41a01180007003008093a0086
  | 6, 1, 7 => 0x1c00c1b068bd01180007003024160780860001c00c020509201180007007008110580860001c00c142b01e011800070033c0430580860001c01c021f01601180007c0301811058046000ef00c020240d059800070033b80d0580460001c0280210c0d01180007003018140d004600017070030081401180000ced00809058086000170700300863011800070030b014034046
  | 6, 1, 8 => 0x1c0c8020241a0118001c003018090580b60001c01c020248301180000c020040d0e40460001c130070241e01181c00c5c0081403404700017070030086401180007007008800580460001c008161404b02180000c020341a3d004600003008f30343901180007003008090fc0860001c00c02050f20118000700310c0d058f1600003008272e41631d80007003008300e0086
  | 6, 1, 9 => 0x1f00c060244201181c00c020500d0106270001c01c0208850011800070021b034068046000030181105804021800070021b00d324046000000700700823011400070020245e0840460001c00c2605850021800028020440d0100b60001c130030085002180007003018090e0086000f700c020040d01180007007008860580460000301809034f601180007003008143d4046
  | 6, 1, 10 => 0x1c00c02024fb011800070260241612c0860001c00c023e81631d80007003018110580860001c130020244b02180007013008430d004600007018090580402d8000700309809058f960001c00c091781e02180001c02024380e40460008b01c020441601180007003008100340460001c00c02118040a1800070030500d0780460001c00cf80341a0118000700318c0d078046
  | 6, 1, 11 => 0x1900809034221758000bc03018140340460001c00c640341e01180000c02404090580860001c400260241601180007007008091f80460001c130030980902180007003008093fc08600017070070081401180000c02050393f80460000300809058390018000702e3f4090340460002f00cfc0180901180007003008090880860001f00c06024160018000704c00c02024416
  | 6, 1, 12 => 0x1c008300582101180007c1c00c0205004600006410090341602d80035c1c00c020500460004e070070081614180005c03018290580460000209c6c0341a011800070070cc090580460001f070130080901180007007098090880460001c00c0240c0d01180007003008140580860001c2f0020400d01180007007024160780860000700811058390118000700a00902034046
  | 6, 1, 13 => 0x1c42402024340118000700a008110340460001c01c020c01601180000c0209c0d0680460001701c060242201181c130020243401053700c060240d0580b181c0007003008092b40860004e07003008142b18001382f00c060240d60001c00d080241641d80000c02034460e40460001c00cd00241601180041803008140340460001c13007008140118000700341414034046
  | 6, 1, 14 => 0x20500d0e4041298001381c00c1b0341a60004e070070980905980005c1c04c021a40460001c01c02024a701180000c02044de0580460004e0704c01c0202580005c1c00c06050046000b000c060241602180007003008110600460001c00c022280101180007003008290580860001c018090582101180005c2e00c060240460001c00cfc00814011800070030c016078086
  | 6, 1, 15 => 0x1c01c020242202180005c03018300880460001c00c02050040218000706801c020440460001c01c02024af01180005c1c028020240460001c00c020350c01180007c03018090880460001c00c020250b02180007007018090580460002f00d0a0240d01180000c02018090580060002f008090340b12980007007008162ac0460001900829034161758000710000809058086
  | 6, 2, 0 => 0x1c00c0202510021800070030080943c0460001c00c020350e011800070070083017804600007024160783901180007c03008110e00460001c00ce90500d01180007007024162d40460001c01c09058b401180007013008290340460001c01c02068500118001381c00c020500d60001c0b803008090218001381c00c0218c0d600003018094341602d80001c0201811058046
  | 6, 2, 1 => 0x30180908804021800070020500d4540460001c00c020c02202180007003450090580860001c00c020241a0218000700344c090587a60001c04c0204434011800064020241628804600017070021b01a0118000706a00c020040460001c01c02058b801180000c02058500e40860001c00cfd0241602180000c020440d4480460001c01c020251101180007003018142f4046
  | 6, 2, 2 => 0x1f00c060a8160118000700a0240d0780460001c16002024041298000700310c0d458046000c101c060241601180030003008110580460001700c060443801180000c020040d0100b60007000c020243802d800070131a40d0780460707600c6103416011c0007003018100340460001c01c060245e0118001381c00c021900d60001c01cbb024160118001381f00c06024166
  | 6, 2, 3 => 0x1c00c020251b021800070030091a0580460001c00c020303f011800070021b01a2f404600003098090583902180013003008090e40860001c00c090601e011800070034641403404600017070030083c01180007003460090580860001c00c060242202180045c03018090340460009e00c020500d02d800008090584b0e40860005407003008161418000700709809068046
  | 6, 2, 4 => 0x540704c00c0202580047c7000c020241660001c00c024780d0118000706c0341a0780460001c00c0232c1a02180000c81024161e82860001c01c020241647580007003008012b00460001f06433024160118001501c008090584b60001c00c020443802180001c02024220e40460001300c0209c0d0118000706801c090780460007000c020441602d800070030091c058086
  | 6, 2, 5 => 0x1c028060440d01180000c020441602d2560001c01c060c016011800070024900d0580460001f00c060241a01180048c020240d05804600003018270341a01180001c02044160100b60001c488020241619580000c020901602c28600121070020500d011800008140344b0e40460001f00c02044420118004801c01c020241660001c01c02024e40118001501c00c26024166
  | 6, 2, 6 => 0x70080909c1601180007003050340780460004e01c02024160e5800070320081614004600003008272e41a01182f00c02204090340470001c00c023cc0d0118004982e008090340460001f00c0204416001800070c5008300580460001c04c090d01e01180007007008090680860001c00cfc0181401181c04c02024340106270001c33807008090118000700300814354046
  | 6, 2, 7 => 0x1c01cd3024160118000712c008090584a60001c00d0a02416021800070030092b0580860001c160030085001180001c06024110580460001c028020500d01180007c03008110fc0460001f064060241601180000c024a80d0e40460001c00c020040d01180007003009290340460001c00c024a01649d80007c0304416078046000c000c090581e01180007003008100d0046
  | 6, 2, 8 => 0x4e0700a0080903580007007008090e00460007000c090581e02d80000c024bc270680460001c0c8020246601180007003008950500460001c00d2e024160218001381c04c021a40d60001700c4410c1601180007003008300680860004e070030181403580001c02018090880460001c01c020901601180007002024380840460001c04c030080902180007003008094b4086
  | 6, 2, 9 => 0x1c00811058210118000705800c260240460001c00c023e81a01180000c273e00d0680460001c028020a40d0118001381c00c020241860001c00c060241a0218000700301931034046000030b0090580b0a180007003008ac1180460001c00c020593001180005c03018110fc0460001c00c090e01e021800070580080912c0460001c01c09058d6011800070021b04f068046
  | 6, 2, 10 => 0x2f018090340412980007c030081108804600003008270d01a01180007007008110580460000300827034c90118000700300932058086000032b809058390218001381c1a0070080960001c00c021a41a02180007003428140340460001700c061241601180007003008143f8046000b000c0204416021800070020500d02c4a60001700c021201601181c028020440d010677
  | 6, 2, 11 => 0x1c01c020c0e401180000c024d8090580b60001c00869035350118000706e00c0202404600007110020241601180007003008110fc0860002f00c020240b0a1800000030181105808500003008140e4040a18001381c0086c0341a60001c04c020503401180000c06045340580460001c0280204434011800070034cc0d0680460001c00c110581e02180001c020241a0e4046
  | 6, 2, 12 => 0x1c01c02024e6011800070320080905808600019018110d01601180007003008094e40860008807003008140118001381c04c0202434600003008550341602d80005c03018110880460007000c020242202d800418034e0090340460001c00c1b0347e01180007003008094dc0860001c00c0212416021800070030080d1180460001c01c2c0241601180007003008dd140086
  | 6, 2, 13 => 0x1c00c0210c1a0218000702f01c020240460013b00c060441601180007007008091080460001c01c0232c1631d800070030080c0680460001c01c020445e01180007007008090500460004e07c0300811059800138c000c020241660001c1600300809021800070030093a0580460002e064060240d01180015003008090583960004e07003008140d180000cae0500d0e4046
  | 6, 2, 14 => 0x1c01cf010c16011800070030cc090580060004e05c0301811059800070190080906004600017070030081001180005c1c00c140780460001c01c0202416001800070090581e0840460001c00c0204422021800070030080932408600003008c40583902180000c060243802c2860001c00c021ac1601180000c06024164f4286000030082d0343f02d80000c06044164f0046
  | 6, 2, 15 => 0x1c00c020500d50580007003008750580860001c00c025001602180000c060441602c2860001c008090d13501180007003008161400860001c2f8020040d01180007003008144fc0460007000c060441601180007007008090fc0460001c008090593e02180007c03008160940460001c01c020c0380118000bc030180d1400460001c01c090581e0118000700301801034046
  | 6, 3, 0 => 0x1f00c020441a0118000bc060240d12c0460001c00c02040bd0118000001c00c020500850001f064020243801180007007098161400460001c00c142f41e01180007003008144d00460001c130070085001180007003009420341660001c01c060243801180047c030180905828600017070030082301180000c06024160100060001c00c020247802180007003008161dc086
  | 6, 3, 1 => 0x1c00c100341e011800070070245e07804600020070030080905980007003018090580060001c00c930354501180016003008090e40460001c01c020254401180007003009430340460001c130150240d01180007003008091980860001c008090584b02181c00c02204140340470702f00c022000d011c000c802024160e4046000021640909c1601180005c0301816094046
  | 6, 3, 2 => 0x1f064020441601180005c1c028020440460001c06c0d0684b01180007003008095200460001c0c8021bc16011800070030085e1400860001c00c090341651d80007007018110580460001700c0209c1a01180000c0209c0d058e7600003018110341602180007003098090580860001c130030080902180000c02024110580060001c00814034045198000700202422084046
  | 6, 3, 3 => 0x1c00c020043401180007003008115280460001f00c060585001180007007008140580460001c00c020513c011800070030180d118046000034d8060241602d800070020341a5240460000000c060242202140000c06025340880460001c130070980901180007003008160940860001c00c090881e02180007007008090880460001700c060441a0118001c003008090680b6
  | 6, 3, 4 => 0x4e05c1c00c0205180006406024340880460001c00c020441a021800204730240d0587a60001c02802044bd011800070020245a0580860001c00c260500d01180300881530090340470001c13002024081958001381c008090582160000300827068bd01180000c02034e50940460001c01c020585002180007003008092300860001c008091784b02180052c0301809058046
  | 6, 3, 5 => 0x1c00c020500b0a1800070070c0160780460001c00c024a80d01180000c270341a0780460001c00c020249602180007c060241612c0460001c01c02024163e580007c19008091080460001c01814034041298001c01c00c020500460004e070070080905980007007008092b40460001c00c020514d01180005c1c01c0208c0460001c00c0224c160218000700309809178086
  | 6, 3, 6 => 0x1c01c020250b01180007003114090580860001c00c025400d53d80007007098090580860001c13007008090218000bc03018090102860001f064020241600180007007008090594e60001c00c02274160218002c007018090580460001f1300301809011800070070082a05804600003018090893c01180007007008290580460001c028110341e0118004ec0301809088046
  | 6, 3, 7 => 0x3018090880b0a180007003008140340860004e070030500d07980007003008a40580860009e01c020241602d8000702e01c020240460001c008300584b0218001c00301809088046000030082d0341a02d80007003018161400860001f064090581e0118001381700c060242260001c00c0202551021800070030092806808600002044400341602d8001381c00c02050bd6
  | 6, 3, 8 => 0x1c00c0203416551800070032b809058086000070081614039011800070030080954c0460002f00c090345101180007003098300580860001c00c020d0460118000704c00c020c00860001c00c020c01653980007007008094400460001c008090682101181c00d520240d0586070000329402024160218001381c00c020400d60004e07007008091798000700306c1a010286
  | 6, 3, 9 => 0x1c01c060242201180005c03018090ec04600072018090341602d80000c060240d0880860000301c06044160118002c0190080905808600003008090583902180000c02050ac0e40460001c13003018090218000700326c090355560001c1b01b0341631d80007003114140340460001c00c090681e02180000c020443802c2860001c01c020c022011800070060241612c086
  | 6, 3, 10 => 0x1c00c0206050011800070030086f0580860001c01c020251b01180000c022100d0e40460001c00c02024380018000703700c020240460001c00c0906c1602180000c1b0341a0e4046000030080920c3902180001c26024160e40460004c01c0202439011800070030080d55c0460001f06402024220118000700a0080d1400460001c0b8025580d0118000700746009058046
  | 6, 3, 11 => 0x4e0700a008110358001d0060240d0584a60001c0c8020241602d80007007008110e00460004e070070083005980047c030081105828600003008110580400180000c02024165640b60004e00c0209c0d069800070060500d12c0460001700c060243e01180005c1c00c02004046000540700300809059800070070091c05804600003008115601602d800070032b814034046
  | 6, 3, 12 => 0x1f00c090585101180000c020240d0595b6000760bc020240d01180007003008110580060001c008090604b01180000c020245e0e40860001c00c023101602180007003008090ec086000030081403439011800070030095a02408600003008630343901180007007008cb0680460001c1a00700850011800070020d46c034046000aa00c020240d5558000bc03008090345d6
  | 6, 3, 13 => 0x70030094c0240d011c000700a0080d0940460001f064020a8160118000bc0315c090340460015f00c020240d011800070030501b0340460001c00c02004bd01180007003008145780460001c00c020243e0218000700300835034046000700c8020241602d8000706800c020240860015d00c020240d02d8001381f064020241660001c00c020255c0118001381c01c06024166
  | 6, 3, 14 => 0x1c5880903416011800070034e009035416000c000c020585001180007007428090580460001c01c024ac1601180000c02204090580860001c00c010341e01180001c02024160e40860001c1a0070980901180000c060241a02c28600003018090580b5858001501c00c020245e60001c04c020d050011800070070080905960600019008090343e17580000c021900d0e4046
  | 6, 3, 15 => 0x1c00c020256502180007003008095900860001c160030080901180005c031141105804600054070070080905980000c020443f02c2860001c00c0202442001800070074b8090580460001c0dc0700809011800070070083006804600003044160780b0a180000c3d0440d058046000030240d059630118000701301c020240460001c01c020252d011800070732000d0587a6
  | 6, 4, 0 => 0x1c00c090581e0018002c0070081105804600003008810500d01180007c4c00c020440460001c00c06050040a180007c19008090680460001c00c020e05002180007007018090680460001c00c090585102180007c020441612c0460007000c020585002d8000bc030180103404600003008300583902180007007024380780460001c00c025581602180005c1c00c02118046
  | 6, 4, 1 => 0x30096b034160118001c003008091980b600070008090584b02d80007007044160780460001700c06024161758005a80310c0d0580460001c00969024160218001501c00c020c01660001c00c020256801180005c1c008140104a60001c1a0070080902180001cae024160e4046000030080959c3901180000003018090580050000301809058390218000700359802024086
  | 6, 4, 2 => 0x3008110880b0a18004844e070020500d600072008240341602d80005c4c00c060440460004c018090340b1298001c04c00c020240b60001c028020b40d011800070020243812c0860001c01c020443f011800070030088a0500460000001c060441601140000c07018090880460001c00c022f4460118000706801c0208c04600017018110584b0118001a82f00c06024046
  | 6, 4, 3 => 0x130086903439011800070020441612c0860000301814034390118005b403008110580460001c01c020253901180007003370090580860001c0086c068040a180007007008094dc0460001c00c0d1181e01180007007008490580460001c5b0900241601180000c06024920580b60001c00c26024380218001501c00c060241660001c00c140345101180007007008dd140046
  | 6, 4, 4 => 0x1c00810034041298000706a00c020500460001c0500d0780412980007003008090880060001c01c0210c1a011800070320c4090580460001c00c2604416021800070020244b3800860001c13003008110218001381c00c020040d6000760bc060240d01180030003008090580860001c00c02024e20218000716e008090580860001c16007008090118000700300809374086
  | 6, 4, 5 => 0x70730240d2bc7a60001c03c02024340118000700315c0905808607003008143200d011c0007013008090345d60000300827058c70a180007007008110880460001c01c02024c901180001c02310160e40460000300809060390118001c8020440d0580b600003008090301602d8000bc03018092b0046
  | 7, 0, 0 => 0x30241b034160e40470001c00c09248160780470001c5c809034165c40470001c0bc03008092f40470001c00c02025700680470001c5bc07008090580470001c00c0632c0d0680470001c00c0232c162f4c770009e1c8020240d0580b70001707003008090fc0470001c00c02024142f40470001c00c020240d4480470001707003008300e00470001c0080d1404b3800470001c1a84c00c020240470001c130090341e0104a7
  | 7, 0, 1 => 0x1c00c025dc161400470001c00d760240d5140470001c00c022b0161400470001c00cfc008090e00470001c00cae3100d0580470000007007008161400460001c0b803008090d00470001c00c7b034161407a70001c008090341612c5d70017507003008090580470001c00c09034e607804700017070020585012c047000b00bc03008090340470001c00d7400809034047000c100c060240d0680470001c00c02024165cc287
  | 7, 0, 2 => 0x1707003018090e00470001c00ccb03416078c770001c00c02024e24f00470001c00c02024100340470017807003008090580870001c00c57034161400470001c00809034dd12c0470001c00c02058500107d70001c00c0232cb90680470001c00c090500d0780470001c00c7b1d40d0587a70004e00c02024270341670000300881024160102870001c16003008090340470009e00c02024340580b70001c4880300809058087
  | 7, 0, 3 => 0x1c130020440d12c0470001c34803008090580470001c00c025ec161400470001c00c020240d0594170001c00c02034165e80470001c00c02024160210770001c01c0232c0905804700002025700584b0e40470001c0bc030240d0780470001c1c8020240d0680470001707003098161400470001c13003008090345d7000170704c00c021400470001c00c02024344400470001f07003008110580470001c00c020240d5e4047
  | 7, 0, 4 => 0x1c00c06025800580470001c0087303416140047000032b8060240d0580470017f070030080903416700003008090343b0e4047000030095a0240d0e40470017e07007008090580470001c00cf010c162f40470007000c02024160100b70001c00c09058f5078047000000bc03018090340460000300834058500e40470004e0700300809068287000031d0060240d0580470001c00c025f4110340470001c00c02024165f0047
  | 7, 0, 5 => 0x1c00cfc008110580470001c00c02610140340470001c00c020240d60c0470001c1ec090341612c7a70001c01cf0008090580470001c60803008090340470001c008096041612c0470004e07003008240341670001c00c02024380100870000007003008090580860001c00c020900d2b40470001c0086c034161400470000007003008142b004600003008c4034160e4047000030080d058250100b70001c00c0202534058047
  | 7, 0, 6 => 0x1c00c09058510102870007007003008090580b700003008090343e0e40470001c008091b00d1e00470001c130030080d1180470000301c02024160e40470001c008162f45012c0470018807003008090580470001c15c090341612c0470001c008090584b0107d70000300809035870e4047000881381c00c020585070001c00c02024166180470001c00c026140d05804700017070030245e0780470001c1d84c00809034047
  | 7, 0, 7 => 0x2024340584b0e4047000000700306c0d0680460001c00809034164f80470001c00c020e0500102870018a07003008140340470000007007098090580460001c00c020258905804700003008c4034830e4047000000704c01c0202404600017070260241612c0470001c00c020240d3d80470001c130031ec090347a70001707003018110580470001c00c06024163f8047000170704c0080912c047000b0064020240d0f8047
  | 7, 0, 8 => 0x3008110341a0100b70001c00c020a40d0e00470018e00c020440d0580470004e070030098d0341a70001c00c06024340880470001c13003008bd1400470001c04c03018090340470001c1300315c090340470001c00c06024382f40470001c13003008090107d7000030080d058252ac0470001c00c090343f0780470001c630034e0090340470001c00cdf008140340470001c00c2c0240d0880470001c00c020240d62c047
  | 7, 0, 9 => 0x1c00c020240d6519370001c00c02034161dc0470004e070d900c020240d70001700c02404090580470000300809058396480470001c00d76008090580870000301809058390102870001c034161401e12c0470004c00c02024340e40470001c00c020341a6440470001c00c02044160100870001c00c021d40d0580470019007003008cb034167000170704c00c260240470001c00c0202416020c770001c00c0263c0d058047
  | 7, 0, 10 => 0x7003008140340460001c00d99018090580470001c130020500d0104a70001c00c020440d2b40470001c00c020240d6600470000007003008630340460001707003008140580470001707007024160780470001c65c030080d1400470000302416078393f8047000881381c008090584b70001c36403008640340470001c00c020243446c0470001f07003008091080470001c008090584b0119670001c00c0203595140047
  | 7, 0, 11 => 0x1c00c0232c0d088c770001707003008161400870001c00c020259c4dc04700003018094d0160100b7000030080909c0d0680470001c00c025580d66c0470001c00c020240d0599a70000007003008091780860001c00c02044340e00470001c008090e04b0102870004e00c020240d0683970009e00c020900d0580b70001c00c02034831400470004e07003008110341670001c01c02024160100b70001c1300303450078047
  | 7, 0, 12 => 0x4e0700300809034e070001f07003008090580070001c00c020341a680047000030088a024160e40470001c00c06044162f40470001c00c7b0240d2307a700003008090359f0e40470001c00c0232c340680470001c00c026780d0580470001c02802024110340470001c00c0232c0d3240470001c01c02024300580470001c00c02024164f0047000881381c130030080970001c0087c0341612c0470001c04c0300809674047
  | 7, 0, 13 => 0x1707003008092b40470001c69803008090340470004e070030b0090341670001c00c4410c0d0580470001c00c061a40d0680470001c00c2c0240d2b40470001c00da5034166900470001c00c02030110580470001c00c020243868c0470000300956034160e40470001c00c026880d0680470001c130030087c0340470000300809035640e40470009e00c020240d0e00b7000880700301809058047001a11380300811034167
  | 7, 0, 14 => 0x1c130090341e12c0470001c00c020500d010c770000007c03018090580460001c00c020345e1400470001c00c02034166a40470004e0704c008090344a70001c008800341612c047000170700300809058f970004e07003018090d0167000030240d058510e40470001c0bc0300814034047000030081103416011a870001c00c02035a70940470004e05c1c00c020241670001c00c020900d0680470001f0700302416078047
  | 7, 0, 15 => 0x1c00c060440d0fc04700017070020241612c0870001c00d76008140340470001c008110584b0102870001c00cf010c0d0880470001c00c060240d6ac0470001c00c02218164f0047001aa00c020440d058047000030180d058500100b70001c00c024080d06804700017070030c0160780470001c00c0202416174287000030080d0e0500e40470000007003008640340460001c00cfd0240d0e00470001c008090348312c047
  | 7, 1, 0 => 0x1c00cfc024160780470001707003008090594e70004e07003009ad0341670001c00c026b00d0580470001c244900341614004700003598020240d0e40470004e0700300809034e67000b005c03018090580470001c00c021b00d0680470001c00c02034160940470001c13003008800340470001c00c02024dd0102870001707003008290580470004e07003008092481670000007007008090580860001c00c02050162f4047
  | 7, 1, 1 => 0x17070030080942c0470001c0080d0885012c0470001c00c061240d0580470001c00c020347e1400470001c00c020240d059af70001c00c096b8160780470001c00c020441668c0470001c00c021200d0580470001c00c06034dd1400470004e07003008090500d70001707100008090580470001707003098090580870009e00c020440d0580b7000170704c00c020240870001c13003008110102870001c0b80300811034047
  | 7, 1, 2 => 0x1c00c7b024161e8287000020240d0e04b0e40470001c00d0a0243405804700003008cb09c0d0680470001c00c026c40d0680470008b008110341612c0470004e0700300809058f570001c00c020240d2300470001c00c026c00d0680470001c008090345e12c0470001c04c03008430340470001c00c020440d4400470001c00c020245e4f00470001c00c14034160780470004e0702f00c020240d70001c00c060240d4dc047
  | 7, 1, 3 => 0x1c00c260240d1780470008b1300300811034047000170702e00c020240470001c00c02024160112570001c00c090581e0100870009e00c2c0240d0580b70001c04c03008090d00470001c00c57024160102870001c1300326c090340470001c5bc020240d0e04a7000060240d0584b0100b70011f27803008090341670001707007008090880470001c01c02034161400470000300809088393f80470001c00cfd0440d058047
  | 7, 1, 4 => 0x4e070030240d0581e70009e00c02024920580b70001c00c09034ad0780470001c008090347e12c0470001707003008094400470004e070033c043034167001b400c020240d0580470001c00c026cc11058047000b007003008090580870001c00c020a4162f40470001c00c02034166c80470004e05c1c00c020245e70004c00c060240d0100b70001c00cfc018090e00470000007003008300580860001727803008090580b7
  | 7, 1, 5 => 0x3018c4034160e40470001c00c06025340580470001c00c2c0240d0680470001c00c020240d6d4047000020440d0584b0e40470001f07003008090880470004e07003008090343f70001c01c02024164f00470001c00c161401e010287000b0064020240d0585d70000300809034160e45d70001c00c090d0380780470001700c02058500e40470001c244070080905804700017070033f4090580470001c00c0610c0d068047
  | 7, 1, 6 => 0x4c00c020440d0e40470001c00c02044d50580470001c00c02035b71400470001c00c022740d0580470004e07002034161404b70001c00c026d80d0580470001c00c02024f24400470001707003008300880470001c00c29034160780470001c00c06024340680470702f00c7b008090340480001c00c060440d0880470000007003018090580860000300809034dd0e40470001c00c060240d3240470001c5bc020440d0584a7
  | 7, 1, 7 => 0x4e07003018090343870009e00c02024162f40b70001c0b803008092f40470001c00c450240d0580470001c01c02025b90580470001c00c020440d46c0470004e05c1c01c020241670004e00c02024160e4fe70001c01c02024430580470001c00c021f0160102870001c2444c008090d00470001c01c260240d0580470001c00c026e0161400470001c1d84c018090340470001c00cfc01811058047000020240d12ce00e4047
  | 7, 1, 8 => 0x3008c4035bb0e4047000031ec09034160e47a700017008090584b0e4047000030240d058512d40470704c00c020240d0105380001c13003018092b0047000c100c061240d0580470001c130020500d12c047001ba070030098d0341670001c00c02034a7140047000032b8090d0160e40470004c2a803008090340470004e0704c00c0203450700003018090341602c4a7000b007013008090340470001c00cfc00809088047
  | 7, 1, 9 => 0x1c06406024340580470001c00c02034af140047000b007003008140340470001c01c02024160107a70001c00dbc008090340470001707003460090580470001c00c0232c0d068c770001707003018090880470001c00c06034161400470001c42403008090340470001c00c02024bd440047000170716f008090584a70001c00c110d0160780470001c024160784b01028700003008092b0160e40470000001c02024160e4046
  | 7, 1, 10 => 0x1700c26024160e40470001c00c026f8090580870001c00c02200160102870001c00c022900d0580470001713003008090e40470700300809034160106080001c00c061d40d0580470001c00c0204416010ea70001c008300341612c047000b0064570240d05804700003008162f4500e40470000315c09034160e40470000300809058390107d70001c00c020c0164f00470001c00c02034166f40470001c00c02044340fc047
  | 7, 1, 11 => 0x17070030091c0580470004e07c1c00c020241670001c00c060240d1e00470001c00c02024220100870001c00c09059a30780470001c00c020240d1780870001c00c0202416011c0700017070030080946c0470001c28c02024164f00470001c00c02024166fc04700003008095ec160e40470009e00c09034160780b70001c00c02024830102870001c13003008092cc0470001c130030241e0102870001c0b8030240d078047
  | 7, 1, 12 => 0x1c00809034a712c0470000007003018140340460001c4ec03018090580470004e0704c008090344b70001c00c02124340580470001c00c0d058502d4047000020246c034160e40470001c00c090341e4400470001c00c260c00d0580470001c00c02044167080470001c13003008300340470001c00c020d0dd140047000021cc09034160e40470001c00c022000d70404700070070030c4090580470001c00c022e416140047
  | 7, 1, 13 => 0x31d0020440d0580470001707003008cb068047000c107007008090580470001c00c06024164f00470001c0080d058ab12c0470001c00c0232c0d058e770001c00c090341671004700003034161401e0e40470001c00c020241670c0470001c00cae0240d0580470001c2f0021a40d3240470000007013008690340460001707003008110e00470004e05c1c00c020c01670001c00c02024344dc0470004e0700301811034167
  | 7, 1, 14 => 0x4e070033f0020241670001c45c03008090340470001c00c020458005804700002024162f44b0e40470001c00c02088500102870001c00c021840d058047001c707003008090580470001c00c020240d0f85d70001c00809034af12c0470001c00c024e0140340470001c71803008090340470008813803008090583970001c00c020240d7140470001f070030082a0580470001c018090341612c0470001c00cf010c0d068047
  | 7, 1, 15 => 0x1c00cae0240d20c0470001c00c09034167287a70000300809034160e40470001c7240202434058047000000700300809060046000030087c034160e404700003018090580402c2870001c13003018090340470001c0246c06c0d0580470001c00c020a40d08804700003008090e0390102870001c00c02024167200470008b00c450440d0580470008b00c02044160102870001c00c06024222f40470001c130030080d2ac047
  | 7, 2, 0 => 0x1c00c026f8140340470001c00c02044163f80470001c00c064080d0680470001c2f84c008090340470001c00c0210c340680470001c00c020251b2f40470001c00c02024010340470001c00c0210c0d3240470001c730020240d0580470001c0240d058b512c0470004e071cb00c020241670001c0080d0685012c0470004e07003008140341670004c00c02024bd0e40470004e05c1c00c060241670001c01c020240d058087
  | 7, 2, 1 => 0x1c01c02024160780470004e070030080905808700003008c40d0160e40470001c00c0603416094047000c100c0603416140047000000706801c020240460001c00c0273c0d0580470007007003018090580470001c5bc09034160784a70001707007008090680470000300809068393f8047000032b809738160e40470001c00c025c01614004700003018090341673404700009034160784b0e40470001c00d0a0440d058047
  | 7, 2, 2 => 0x1c00c0232c1a2f40470001c00c0906c0d05804700003008090441602c2870008807003008090e00470000300809034830e40470004c00c090341e0e40470001707003008090596070001c00c09354160780470000300880034160e4047001d007007008090580470001c00c02044340880470001c00c060241602c2870001c008090884b0102870001c04c03008110340470001c00c02044382f40470001c130030240d2d4047
  | 7, 2, 3 => 0x4e07003008090d038700017070030092b0580470001c1c80203416140047000032b809034380e40470001c00c020240d7500470009e00c020240d0880b70004e0700300809034ad70001c00c020240d74c0470001c13003008090348570001c00c090351b0780470001700c02024160e40870000300811058390102870001c748030081403404700000070021b00d0680460001c00c570240d0f80470001c00c0274416140047
  | 7, 2, 4 => 0x1c00c020240d651557001d607007008090580470004e0700301809058bd70001f0700300809068047000030082d0440d0580b7000031ec810240d0587a70001c00c0209c0d0680470001c00c11034380780470001c00c020c00d058087000030240d058510100b70004e07003008161402870001c00c020242268c0470001c00c02044167540470001c00c060240d2300470001707003428090580470001c0088a0441612c047
  | 7, 2, 5 => 0x1c00c023100d0580470001c13003008140102870004e07003009d80241670001707003008300680470001c01dd7008090580470001c00c060440d0680470001c130030088a044047000030080d088500e40470001c00c090581e010ea70001c00cfd0240d088047000c1018090341612c047000170701300c0202404700003008114d0160100b70001707003008094b40470004e07003008290341670001c00ccb0341a078047
  | 7, 2, 6 => 0x1c00c060240d0580870001c00c020240d77004700002204730240d0580470001c00c021240d0e00470001c00c020500d4400470001c00c090341676c047000c113003018090340470005405c1c00c020241670008807003008110580470001c00c02025da0580470000007013008090d00460001c00c021d43405804700003008090345e0e40470001c00c020240d76404700017070034b8090580470001c00c0624c0d058047
  | 7, 2, 7 => 0x1c13003009de0340470001c00c023100d20c0470001c00c02098090580870001c01c02024110580470001f07019008090580470001c00c02034167740470000007c03008110580460009124009034160e40470004e07003008110d01670004e070020241612c2870000007003008140d00460001c00c020240d61c0470004e0700300814034047000170700302438078047000032b811034160e40470001c00cfc00809068047
  | 7, 2, 8 => 0x1c00c090341678c0470001c00c0278809034047000b005c03008110580470001c00c02024164753c70001c5bc020240d0884a70004e0704c00c020242870004e0702e00c020240d70001c00c06025e10580470001c00de00240d0580470009e00c020240d2b40b7000020240d0884b0e404700003008090347e0e40470001c00c09600160780470001c00d0a024162f40470001c00c020440d77c047000170700301809068047
  | 7, 2, 9 => 0x4e070033f4090341670001c00c060240d7940470001c019040240d05804700003008810240d05804700003008092640d0580470001c00cfc018090880470001700cae024160e40470004e07003008090351070001c00c020241a0100870001707003008690680470001c00c027900d0580470001f27803008090580470000700809034160e40470001c00c02058ab0102870001c04c03008092f40470004e0700300809059a37
  | 7, 2, 10 => 0x701300c020240d0106280001c00c09034162700470000005c03018110580460001c00da50341a0780470012600c020440d0580470001c00c020240d7a0047000001c003008090580b60001c00c4303416011e770000300827034161400470001707003044160780470001c00cf006c0d0580470001c00c090581e3f80470001c00c020440d4dc0470001c00c020240d1180470004e00c02034161403970001c00c02025e6058047
  | 7, 2, 11 => 0x1c00c027ac0d0580470004c00c020500d0e40470001c00c02068500102870001c00c020d0160940470700301809034160106080000007003008090e00860001c00c090d0220780470001c04c030240d0780470001c00c090e0bd07804700003008c4034380e40470001c00c02025340e00470001c2f00700809058047000020440d0584b0100b70001c7a803008090340470001c00de9008090580470001707003008110fc047
  | 7, 2, 12 => 0x1c00c07008091780470001c7b403008090580470001707003008dd1400470001c00c020a40d0680470004c00c020440d0100b70001c2440310c0d0680470000302416078390102870001c00c060241a2f40470001c00c0222809058047000030080909c0d1e00471d80301809034160100b800003008812000d0580470001c00c020240d67c047001c900809034167b0047000030081103416010d470001c00c09058b5010287
  | 7, 2, 13 => 0x3008096e0160e40470001707003008094e40470001c00c020240d7c80470001c00c09034161440470001c008090500d0104a700002024270341612c0470001c00c02024342300470004e008090341612c3970001c2f04c008090d00470000300830034160e40470001c00c020440d7c40470001c7c00310c0d0580470001707003008094dc0470001707003008490580470001c00c02025ef0580470001c00dee0240d058047
  | 7, 2, 14 => 0x1c008090684b0102870000300809034a70e40470004e070033f006024167000031d0020240d0880470000007003008110580860004e13003008090343970001c00c020440d3240470004e07003008093541670001c00c11058bd0780470001c00c02045340580470001c06402024340e00470001c00c061840d0580470001c0bc020240d0104a7000032b809058bd0e40470004e07003018090342270001c00c020040d058047
  | 7, 2, 15 => 0x301809034160e40470001c008097d81612c0470001c00c020240d7d40470016a00c020240d058047000030080d058ab0e40470004e07003008090351b70001c00c0224c34058047000170705800c020240470001c00c020443f2f40470008807003024160780470001c00d764e00903404700003008810240d7d00470004c00c02024270340470001c00c020240d7cc0470001c00c021d40d0e00470001c00c0204434068047
  | 7, 3, 0 => 0x3008110341602c4a70001c364030080d1400470004e07003008110343870004e07003024340581e70001c4ec03008090e00470001c00c430341a0107a70001707003008430680470001c730060240d0580470009e00c020240d0680b7000c100c06024160102870000300809034af0e40470001c00c690341a0780470001c00c570240d0585d7000b0064060240d0580470001c008240341612c0470001c00c060250d058047
  | 7, 3, 1 => 0x1707003008110880470001c1a803008090580470001707003008093240470001c00c110343f0780470004e0700300809058ea70001700c02310160e40470001c00c02025372f40470001c00c02024384f00470001c00c02124162f40470001c13003008240340470004e07003008cb0341a70001c00c02374bd1400470001c13003008112b00470009e07003008090580870001c00c020241a68c0470001c00df70240d058047
  | 7, 3, 2 => 0x1c00c02034503800470001c1305800c020240470001c00c260240d0e00470001c00c02025fa0580470000300809035bb0e40470001c00c027e40d0580470000301809034830e4047000030240d058b50e40470001c00c020240d7e00470001c00c02024161400870001c0640204434058047000030080d068500e40470001c00cfd0240d0680470001c00c091580d0580470008b00c022281105804700003008092e4160e4047
  | 7, 3, 3 => 0x1c00c2c034161400470001c00cdc0240d0580470001c00c0906cb90580470001c4ec03008110580470001707002024164f80470001c00c09035370780470001c01c02610090580470000300809088390102870001c00c49034160780470001c00c7510c0d0580470004e05c1c00c02024387000037ec02204090580470001c00c45024340580470001c00c020440d1e00470001c0b819008090340470001c00c0d37450078047
  | 7, 3, 4 => 0x1c1ec730240d0587a70001c00c02044164f00470001c13002034500104a70001c04c03008140340470001c00c027f80d0680470004e07003008096001670001c00c060d0161400470007007003008090e00470001c02803008110340470001c00c020240d0585d70001c00c027f409034047000c100c09034161440470001707003008161400470001c00c02024167f00470001c00c07008300580470001c018095c01612c047
  | 7, 3, 5 => 0x1c00c020240d374047000030088a044160e40470007900c020240d0580b7000bc00869034160e40470001c00c020243802c287000020240d0684b0e40470001707003008750580470001c00c063100d0580470001c00c02026000580470001c00c02024164f42870001c00c020240d7fc0470001c00c02034380940470001c00c060240d0ec0470001c008110341612c0470001c00c06568090340470001c00c0210c1a2f4047
  | 7, 3, 6 => 0x7002024160840460001c00c02034e61400470017807007008090580470001707003008091e00470001c00c02044222f404700003008095c0160e40470009e07003008140340470001707003008161dc0470001c00c020240d38804700003008c4058bd0e4047000030088180c0d0580470001c00c022481614004700003008c40440d0580470001c5bc020240d0684a70001c008098081612c0470001c00c0203601140047
  | 7, 3, 7 => 0x4e0720600c020240d70001c00c020500d1400470001c00c060240d0f80470001c00c07018090580470001c00c430341a0780470004e05c1c00c020441670004e07003428090341670001c00c028140d0580470000005c1c00c020500460004e0700300809058fe70001c00cfc018090680470008807003008090880470001c00c020240d8100470001c00c260440d05804700003008110580402c2870001c1300300811034047
  | 7, 3, 8 => 0x1c00c7b0240d0587a70004e07003008090d02270001c00c02034168240470004e0701300c020240d700208070030080905804700003008110341673404700017070020241612c0470004e07003008090e0bd70001c0bc030080d1400470001c00c020240d81c047000032b809034220e40470005407003008090580870001c0b0090341612c0470001c00c02034161180470001c00c02025810580470001c00cae02434058047
  | 7, 3, 9 => 0x1c00e0b10c0d0580470007200809034160e40470001c00c090d01a0780470001c00c11034220780470000007003024160780860001c00c02058f51400470001c00c021240d8280470001c00c09034c907804700070070030081105804700003064060440d058047000033100d0581e0e40470001c00c094d0160780470001c00c02025770580470000007007008090580460001c018090d01612c0470001c00c023100d6ec047
  | 7, 3, 10 => 0x301809034162d40470001c00cf00341683004700003204060240d0580470001c00c021d4162f40470001c00809034e612c0470001700c060440d0580470001c00c02228300580470001c13003018090d00470001707003098090580470001c00c0232c0d1e0c77000170704c00c02024047000030080909c160102870001c130030b0090340470004e00c02024160e42870001c00c570240d0580470001c00c020441602c287
  | 7, 3, 11 => 0x1c00814034160104a70004e07003018090341a70001c00c021240d0880470001c008cb0341612cc770001c00c020440d2300470001c008090500d12c0470011f07003008090582870001c00c02024160100070001c13003024ac0780470001c83403008090340470001c00c7b2000d0587a700017070030085e1400470001c00c06025e60580470001c00c020240d0e00870004e070030240d0e01e700003008810240d2bc047
  | 7, 3, 12 => 0xc100c060240d0ec0470001c00c020343f1400470001c00c02024160119670000005c03018090880460012600c020240d0880470001c064090d0160780470001707003008160940470004e0700300811058bd70001c01c0202416010c770001c00c02090160102870000007003008142f40460001c00c020240d058eb70001707003024220780470001c00c0d058500780470001c13003008093c80470001c0bc020240d12c047
  | 7, 3, 13 => 0x1c00c09034780780470001c00c093300d0587a70004e07003008690341a70001c00c060240d5900470001c008732000d0580470001c00c020240d83c0470001c00c0906c3405804700003008090d0830e40470001c13003008cb034c770001c00c020260e0580870001c00c06228090580470001c00c02044160112570001c00c75034160780470001c01d7600809058047000881381c00c020241670001c00c020240d69c047
  | 7, 3, 14 => 0x1c00c02036121400470001c00c028440d0580470001707007008161400470000300816140393f80470000007003008100340460000007007008091780460001c00c020440d0580870004e070030440d0581e700000070030500d0780460001c4ec030241607804700017070030080923004700017070020245e12c04700003840020240d0580470001c00c065580d0580470001c00c450240d0e00470004e00cae0240d058397
  | 7, 3, 15 => 0x1c00c02310340580470001707003008930580470001c00c19008090580870001707003098091780470001c00c09034168540470001707003008110680470001c00c020240d4d40470001c00cae025ce0580470001c0240d0581e12c0470001c00c020440d6d40470001c00c02036141400470001c00c090581e4f00470004e07003008110343f70001c00c06034381400470001c3c0430341612c0470001c84c0700809058047
  | 7, 4, 0 => 0x4e0700300849034167000b01c003008090580470001c00c020240d20c0470001c130030240d0780470004e070030080d3745070001c00c02058bd0940470000007003008090880860001c00c028580d0580470001c00c022000d0580470001c00c09088bd07804700003008c4034220e40470001c00c02025340880470001c00d66018090340470001c130033c0430340470001c65c03008090340470001c00c02045e1058047
  | 7, 4, 1 => 0x1c130020345012c0470001c018090343812c0470001c00c020520e034047000020241612c393f80470001f07003008161400470000300809738160e40470001c00cae0240d0e00470000300809860160e40470000300809068390102870001c00c022180d0580470001707003008092580470001707003008090580870001c00c450440d0580470004e05c1c00c090581e70004e07003008090353770001c00c020341685c047
  | 7, 4, 2 => 0x1c00e0b4080d058047000170704c01c020240470004c00c02024393f80470001c00c090581e02c287001751381c00c0202416700017070030089d0580470001c00c0286c0d0580470001c00c0d058250780470001c00c020b40d058c770001c00c3d0240d0580470001c00c0222809868047000030242706c0d0580470001c00c020248c2f40470000300824034160e40470007007003024160780470001c00c0202619058047
  | 7, 4, 3 => 0xb0064020240d0e00470001c00c021d40d0880470001c00c020261e0580470004c0bc03018090340470001707003114090580470008b00c020440d0580470001c00c020441a2f40470001c00c2c024160102870001c06402024340880470000000c060241602c2860001c00c9b0240d0580470000300809034168740b70001c00c02025b80585d70000300809058398700470001c00c020343f094047000170700709809058047
  | 7, 4, 4 => 0x1c88c03008140340470001f070020241612c0470001c00c090348c0780470001c13003008090580870001c00809034168880470001c13003008142b00470004e07003008430341a70008807003008090680470000300881024340580470022107003008090580470001c00e200240d0580470001c00c0224c162f40470001c00c020261f0580470000301809034160100b70001c00cfc008161400470001c0b8020240d0104a7
  | 7, 4, 5 => 0x1c00c450240d3980470004e07003008090d01a70001c018110341612c0470004e07003008110342270001c4ec03008090880470004e0700300809034c970004e07003024162f41e7000032b8090341a0e40470004e00c023100d0583970004e07003008094d01670022500c020440d0580470001c00c02034168900470001c00c060240d0585d70001c00809035100104a70001707003018161400470001c00cae0440d058047
  | 7, 4, 6 => 0x1c00c93034160780470001700ca5008090580470001c00c0906c0d0e00470001f0704c00c02024047000d900c020240d0e40470001c00c02024224f00470001707003008140340470001c00c060240d374047000000700a008110340460001c00c110341a078047000d70704c00c020240470001707003008a405804700000070070083005804600017070020c01612c0470001c00c02034dd2ac0470000000c0209c0d068046
  | 7, 4, 7 => 0x1c3f0020241612c047000170700309830058047000170704c00c020c00470000300a28034160e40470001c0bc03008090102870004e6201c00c020241670001c018090344b3800470001c13003018110340470010613003008090340470001c008690341689c0470001c00c0232c1631c2870001c00c09058518980470001c00c0205850010087000170700300809178087000b007007008090580470001c00c0202414010287
  | 7, 4, 8 => 0x1c2f84c008110340470001c00c45024162f40470001c00c02034ad1400470001c00c02044010340470001c00c09800162d40470001c00c020240d8ac0470001c00c260240d08804700017070032b8090580470001c00dfb008090580470001c00c09034160780870001c00c09034168a80470004e0704c00c02024ac70001c00c57025b8058047000b0064020440d0580470001c00c028a40d0580470000300811034160e4047
  | 7, 4, 9 => 0x30080905a2e0e40470001c008090344b8b40470001c00c02025940580870001c00c06024ac0580470000007007018090580460001c00c021240d0680470001c008140341612c04700017070060241612c0470001c00c024d809058047000aa00c020240d0580470004e05c1c00c020242270004e070030080d0585070001c008095c03812c0470001c00c025dc162ac0470022c00c060240d0580470001c00c090d016144047
  | 7, 4, 10 => 0x1c00c06058bd1400470001c00c06024160107d70001c00c09784160780470001c00c023100d0e00470001c00d08008090580870004e07003008750341670001c00c028c00d0580470001c00c02024168bc0470000007c19008090580460001c00c7b0240d2bc7a70001c00cfc0980905804700017070030241a0780470000300809034e00e40470001c00c020d0381400470001c130033f0020240470004e07019008090d0167
  | 7, 4, 11 => 0x1c00c02024168c40470001c00c060257b0580470001c00c0280c0d0580470001c008090584b0100870004e07003008090347870001c00c02034220940470001c00cf010c160102870001c00c021540d058047000030b009034160e40470001c13003008140340470001c00c1106c0d0580470000300811034830e4047000170704c00c06024047000030088a044160100b700070070030080908804700003064060240d088047
  | 7, 4, 12 => 0x1700c060240d0880470001c018730240d0580470001c00c02024168d0047000001381c00c020500d60004e0713b00c020241670001c00e330240d0580470001c00c028c80d0580470009e00c02025340580b70001c00c02024162cc0470004c00809034390104a700003018090d0160e4047000b005c19008090580470001707007008090580870001c00c020242202c2870001c00c7b008090580870001700c02024160e4047
  | 7, 4, 13 => 0x1c008090d03812c0470000300809034e60e40470004e070038d8020241670001c00c02034e51400470001c008115c01612c0470004e070020240d0584b70001c00c26024160100870001c00809034ad12c0470000300809248160e40470004e07003008090593c70001c13003008090100870023507003008090580870001c008730240d2bc0470001c00c07008090e00470001c018091b00d058047000030080920e2e0e4047
  | 7, 4, 14 => 0x1c01c020240d17804700003008090500d0e404700003009520240d0580b70001c01809058bd12c0470004e0700300809088bd700017070030241b0580470001700c02024830e40470001c00c020440d0ec0470001c00c02568110340470001c00c0232c0d1f8047000881381c00c060241670001c00c028dc090580470001c01c026f8090580470001c28c020240d0580470001c00cae024162f40470001c008161404b010287
  | 7, 4, 15 => 0x1c0b8030080d1400470002f00c020240d0e40470001c00c06024380102870001c2f00306c0d0580470001c130033a4090340470000007003008090680860001c00c028e00d0580470001c00c09068bd07804700003008cb034160e4c770004e070030980903416700003008c40341a0e40470001c00c02025340680470001c008290341612c0470004e0704c00c020240d70001c00c020b40d0fc0470001c00c060240d83c047
  | 7, 5, 0 => 0x1c00c02034504400470001c13003008290340470001707003008300580870001c00c023300d058c770001c13003018092f40470001c00c02059a31400470001c00c060240d0580470000300809058f50e40470001c00c020500d6500470001c00c061f00d05804700003008810240d0e00470001c8e807008090580470001c00c020240d8e40470001c00c02034162ac0470009e00c02034161400b70001c1300300850010287
  | 7, 5, 1 => 0x1707003008090ec0470001c00c7b0081403404700017070030095a024047000038f009034160e40470004e070030080d0582570001c00cfd034161400470001c1d8900240d0580470001c00c0263c0d4400470001c00c02024340585d70001c8ec03008090580870001c1c8020240d0580b70001c00c020240d0880870004e070030240d0881e70004e1c01c00c020241670001c00c020440d0f80470001c00c0700811058047
  | 7, 5, 2 => 0x33c043034160e40470001c00c026f8300580470001c00c09034162d40470001c00c09034162d00470001c00c090363e0780470001c00c062000d0580470001c00c02228090e00470001c00c02024343740470009100c810240d0580470001700c020245e0e4047001210723d008090341670001c00c02024160204a7001a100c060240d0580470001c00ccb06c0d058c770001707003008c40580470001c008110d01612c047
  | 7, 5, 3 => 0x32b809058393f80470001c00c0906c162f4047000030080920cbd0e40470001707003018090580870001c00c020c00d1780470001c00c025580d0e00470001c00c021d40d068047000b006409034160780470001c00c06044160102870009e008090341612c0b70001c13003008110d0047000030240d0581e0e40470001c0b8020240d12c0470001c06402024340680470001c00c022000d2bc0470001c00c060240d20c047
  | 7, 5, 4 => 0x242070031ec090341670001c1d0020240d0584a70001c00c02034162e00470001c008090344b4400470001c00c450240d0880470001c00c021d40d21c0470001c00c09034381440470001c90403008090580470000300809034163d00470001c00c020240d0588570001707003008090f80470004e07003008090348c700003008810440d0580470001c00e400240d058047000170706800c020240470001c00d520240d05a3f7
  | 7, 5, 5 => 0x1c00c57024340580470001c00c020241a4f0047000030240d20c1e0e40470001c00c020240d9180470001c00c06034221400470004e07003008930341670001c00c029140d0580470001c5bc02034161404a70001c00c06026440580470004e07003008110341a700002034161404b0e40470001c4ec03008090680470001c00c7b024340587a70001c00c09036430780470004e07007008090580470009e13003008090340b7
  | 7, 5, 6 => 0x1c00c020440d5900470001c00c02310162f40470001c00cfc018161400470004c00c02034500e40470001c00c02050160102870001c00c02354161400470000301809034380e40470001c920020240d0580470008b00c060440d0580470001c00c024bc090580470001c00c060240d1780470001c00c02228110580470001c04c020240d0104a70001701c02024160e40470001c91c020240d0580470001c00cbb0240d058047
  | 7, 5, 7 => 0x1c00cae0240d0880470001c00c34058500780470004e05c1c00c020241a70000300a4c034160e40470001c025700581e12c0470001c00c11034161440470002f00c02018090340470001c00c090341692c0470001c00c260240d068047000c100c060240d0580470001c01c020c00d0580470001c00c020351b1400470001c00c02034169280470001c00c029240d0580470000320409034160107a70001700c0220409058047
  | 7, 5, 8 => 0x1c00d66008110340470001707003008095900470001f00c02024160e40470007007003008090680470001c00c0205850010ea70001c018090342212c0470001c00c027780d0580470001c0b803008100340470001c00c060240d1f80470001c00cc4034160780470001c00c090343b0780470001c00d5a0240d0780470004e07003008097841670000300824034160100b70001c00c02034169340470001c00c093e00d058047
  | 7, 5, 9 => 0x1707003024161440470004e07003008090365070001c008090351b12c0470001c00c021f0340580470001c00e4f008090340470001700c020c0160e4047001210704c008090340470000301811034160e40470001c00c020241a02c2870001c01c060240d0580470001c3f0060241612c0470001707003009560580470004c008090344b0e40470001c00c02938090580470001c00c020341a0940470004e0700311409034167
  | 7, 5, 10 => 0x1c950020240d0580470001c00c020240d0e05d70000007003008010340460001707003008381400470000300881024162f40470001c00c020a4160102870001c00c0206c0d0680470001c00d3601809058047000b0064020240d0880470004e070030180d0585070001c00c02026530580870001c00c090343e0780470001c01c02098090580470001c94803008090355570000300811034169440470001c00c0702416078047
  | 7, 5, 11 => 0x1c13003018140340470004e0700300809068bd70001c00c02600161400470001707003598020240470001c008cb0341a12c0470001c00c111580d058047000033f002024160e40470001c00c068c00d0580470001c00c02034169580470001c008110343812c0470001c024340581e12c0470001c00c029540d05804700003008c4058393f80470001c00c020240d0591d70700301809034160105380001c130033f006024047
  | 7, 5, 12 => 0x2024271b00d0580470000320409034160780470001c00c0906c0d0880470008b0700300809058087000170706801c020240470001c00c020243420c0470001c13003024340780470000000c020441602c2860000300814034160e40470001700c06024160e40470001c00c02200340580470001c00c06024168c40470001c95c07008090580470012007003008090341670001c2f8023440d0580470001c00c0226809034047
  | 7, 5, 13 => 0x4e070030240d0681e70000007007008090e00460001c00d0a034161400470001c00c7b0240d0e07a70001c00c02058503f804700017070020243812c0470000300809058390100870000396809034160e40470001c00c02034169640470001c00c02034169600470004e070060240d0584b70001c0bc03008010340470001c00c060c00d0580470004e070032b8090341670000300811034160100b70001c00c0205001034047
  | 7, 5, 14 => 0x1c04c030080d1400470001c00c020440d3740470004e0704c00c060240d70001c00c020e0bd1400470001c00c570240d0e004700003548060240d0580b70001c00c02024380107d70001c008095c02212c0470001c00c020241612c0870001c00c09058bd1440470001c00c068dc090580470009e00c020241602c2870001c0b803008090102870001c00c020440d0585d70001c00c06025b80580470001c00c020240d068087
  | 7, 5, 15 => 0x1c00c023100d0880470001c00c06034162ac0470001c00c02228090fc047000030080909c0d0580470001c00c1b03416010c77000030b009034160100b70004e2c019008090341670001c00c09035640780470004e00c020240d0583970001707003098090e00470001c00c02025100102870000300809034ad0e40470001c00c020240d96c0470001c00c060240d29c0470001c00c020d0221400470001c00c8a02416078047
  | 7, 6, 0 => 0x300829034160e40470001c008091b00d0e00470000301809058bd0e40470001707003370090580470001f00c02018090580470001c008730240d0e00470000007003008090580060001c00c060240d2bc0470001c00c02024160e40870000300811034162ac04700003018090d0160100b70000300816140390102870001c00d56034160780470001c008110344b38004700003008090d0380e40470008b00c0204434058047
  | 7, 6, 1 => 0x7007008110580460001c00c07008090880470001c00c090365d0780470001c00c7b0440d0587a70001c00c025681403404700017070020441612c0470001c428090341612c0470001c1a82f00c020240470001c00c0d0e0500780470005407003008090580470001c00c0210c0d1f8047000b0064020a40d0580470001707003008090585d70000300809034169700470001c00c450240d0680470001c00c0202416011617
  | 7, 6, 2 => 0x170700300809388047000170716e008090580470001c00c060341a1400470001c00c020240d97c0470004e070030241b0341670001c00c020900d0580470001c00c06024b9058047000881381c00c020243870004e00c020240d20c3970001707003008093740470008b070030081403404700003008090365e0e40470001c00c02025f60580470001c008111000d0580470001c00c02044ac0580470001c00cd30240d058047
  | 7, 6, 3 => 0x1c00c020b40d06804700017070030981105804700017070020244b380047000170704c00c020440470001c13003428090340470001c00c02026620580470001c00c020a40d9840470001c130020240d02c4a70001c00d660240d0780470000300809034169800470001c008090d02212c0470001c00c570440d0580470001c04c020240d12c0470001c00c02044160107d70001c008090e0bd12c0470001c00c7b0240d058537
  | 7, 6, 4 => 0x26500c020240d0580470001c008730440d0580470001c00c06024220102870001c00c09034163580470001c16003008090580470001c00c02024920580b70009e070070080905804700003008110d0160e4047000020241612c390102870026407003008090580870001c00c090341698c0470002f00c020240d0100b70001c00c020457b0580470008807003008161400470001c00d2e024164f00470001c2f8021a40d058047
  | 7, 6, 5 => 0x1c00c026340d0680470001c01c020241614004707003008090d0160105380004c00c02024390102870004e07003008090343b70002e00c020240d0e40470004e070030095a0240d70001c0240d0e01e12c04700017070031ec090587a70004e070030083405850700000070030080d11804600003008810240d0880470001c008111b00d0580470001c00c020341a998047000032b80d058500e40470004e07002025700584b7
  | 7, 6, 6 => 0x1c00c06228110580470001c2f0061a40d0580470001c018090341a12c0470001c00c020500d0e4047000881381c00c020441670001c00c02034169a40470001c9a002034169980470001c00c020440d69c0470001c00c02024162f45d70001c00c020251b010287000170700315c090580470000300809059a30e40470001c130030080d99c0470001c00cae0240d0680470004e07003008c40341670707600d520240d058048
  | 7, 6, 7 => 0x1c9b0020240d0584a70001707003008090e00870001c00c02228090880470001c00c02044380102870001c00e6b0240d058047000f7070030081403404700088070020241612c047000033f409034160e40470001c00c06025700580470001c00c02024dd2f40470000300a6a034160e40470001707003008091c40470001c13003008140d00470001c00811058bd12c0470000300809035100e40470001c00c022000d0e0047
  | 7, 6, 8 => 0x1c00c0202602058047000170700305850078047000b0064020240d0680470001c00c02035371400470001c00c025580d088047000ae0240d0584b0e40470001c13003008112f40470001c00c02024142b00470001c00c0232c1a01028700017070020246c0580470004e07003008090343e70001c008090d0169b40470004e0700301c020241670001c00c028a00d05804700017070021cc090580470001c00c020500d118047
  | 7, 6, 9 => 0x1c00c09034dd0780470001c00c06024168980470001c00c020a40d0f80470001c00c09800160780470001c00c09034221440470001c0440d0581e12c0470001c00c02018090580870001c00c02058257540470001c244032000d05804700000070020500d0104a60001c0bc03008092b0047000880704c00c02024047000033c00209c0d058047000170700300809058eb70004e07002024340584b70001c00c09034160785d7
  | 7, 6, 10 => 0x1c00c029bc090580470001c130030440d0780470004e00c02204090341670000301809034160113d7000171e403008090580470001c00c020c00d3900470008b00c020440d0e00470004e07003018090582870001c00cfc024161440470004e0704c00c020243470001c1300300a6e0340470001c00c7b024162f47a70004c00cae0240d0e4047001a100c020440d0580470001c008110343f12c0470001c1c8060240d058047
  | 7, 6, 11 => 0x300809034169c5a870016f00809034160e44a70001c00809034169c00470001707003008110580870001c008cb1b00d058c770001c00e05034160780470001c00c020341a8300470001c00c0906c0d0680470001c00c020d0162ac0470001c00c57024162f404700017070030087c0580470001c00c2c0240d0580470001c0b803008093340470000301809034380100b70001c00c020440d20c0470001c0240d0784b380047
  | 7, 6, 12 => 0x1c5bc03008090580870000300809354160e404700017070090581e12c0470001c244900240d0e00470001c00c020240d8040470001c00c02045580580470001c008090353712c0470001c00c02024838b80470001c00c029d00d0580470001c008490341612c0470004e070037a4020241670001c00c02035791400470001c0080d3745012c0470000301809034220e40470001c24009034169cc0470001c00e7200809058047
  | 7, 6, 13 => 0x1c13003008490340470001c00c162f4500780470001c00c020240d9d80470001c00c024d0161400470001c00c090581e0107d70001c008095c01a12c0470001c00c02024f20580470004e070030088a02416700003008090351b0e40470001c00d66008630340470001c00c02024165640470001c00c02228118680470000300809036750e4047000033f006024160e40470001c00c092b016078047000000700702416078046
  | 7, 6, 14 => 0x1c00c095ec160780470001c00c02024140340470001c00c02024630340470001c00c090d0162d404700017070030080920c047000170708200809058047000170704c00c090780470004e07003008090356470001c00c020d01a1400470001c00c026b40d0580470000007003008161400860001c00c02034c91400470001c00e77008090340470001c00c80034160107a70001c5b00300809058047000170700300880058047
  | 7, 6, 15 => 0x3008cb0341a0e40470004e070030240d0585170001c1cc09034160780470001c00c02018140340470001c0bc03008090340470000301811034160100b70001707003008860580470001c00c020461e0580470000300811034380e40470001c00c0232c0d058c770001c01c020240d0e004700003024340581e0e40470001c00c023100d0680470001c00d0a024160102870001c00c020440d1780470004e0700300956034167
  | 7, 7, 0 => 0x881381c00c090581e70001c01c020260e0580470001c57403008090340470011f00c060240d0580470001c00c07008090680470001c00c023300d0680470001c244900440d0580470001c008430341a12c0470001c13003008ac1400470017e07003008090580870001c00c021f0162f40470004e070030080d0e05070001c04c03008090102870001c0246c034160780470001c00c02026780580470001c00c0232c09058087
  | 7, 7, 1 => 0x4e00c060240d0583970001c00c09034169ea7970001c008110342212c04700000070020241612c0860001c00cf0008090580870001c00809034c912c0470001c00c020440d1f80470001c024162f41e12c0470001c064020d016140047000023100d0584b0e40470001c008094d01612c0470004e07003598020240d70007007032008090580470001c00c020240d0885d70001c00e3c0240d058047000170700300822140047
  | 7, 7, 2 => 0x1c00c7c034160780470001c00c020240d058f170001c5bc03008140340470001c00cf010c0d0580470001c00c020267b0580470001c00c02024640340470001c00ccb06c0d0680470001c00c090e01e0102870001700c06024160100b70001c00c02240090580870001c13003008090354170001700c02024380e4047000030180909c0d0580470008b05c03008110580470001c03c03008090340470001c008090d01a12c047
  | 7, 7, 3 => 0x300809600160e40470000007003098090580860001c00c060241a0102870001c00c06024160116170001c00c020c00d0e0047000c100c0602434058047000000704c00c020240860001c00cae024163f80470001c00c02024832f40470001c13003024bd0780470001c00c02034781400470001c00e7c0240d0580470004c00c023100d0e40470001c13003008094d00470001c00c02200162f40470001c01c020440d058047
  | 7, 7, 4 => 0x1c0080d0585012c0470001707003008091f80470001c00c02058504f00470001c2442e008090340470001c00c060900d0580470700300811034160105380704c00c0220409034048000030080909cb90580470001707002024160840470008b00c020440d3980470001c4ec030081614004700003008810240d0680470001707091240090580470001c00e7e008090580470004e070020240d0e04b70027d00c020240d058047
  | 7, 7, 5 => 0x1700c02044160e40470000342809034160e40470001c00c02034382ac0470001707007008090580470001c130020240d0114670001c008750341612c0470001c00c09034830780470001c00c020900da080470001ca040300809058287000032b809058390102870001c00c0232c140340470001c00c800341607804700000070070080908804600280070039fc090341670001c00c7b0240d0887a700017070020242212c047
  | 7, 7, 6 => 0x1c00c02024160200b70001c008090347812c0470001707003098090880470001c00c26034161400470001c00c020240d8500470001c130030080d14004700c0220409034160104a80001c00c02228090680470001c00c02026840340470001707003024160780870001c00c110581e0102870001c00c02088bd1400470001c00c570240d0880470001c1da830240d0580470001c00c020240d8480470001c00c02024220107d7
  | 7, 7, 7 => 0x70020500d12c0460001c00c020b40d05a8670001c00cf0008140340470001c00c02050ac0580470001c00c025580d0680470001c13003008750340470001c00c090581ea140470000301809058bd0100b700003008090d0220e40470001300c020240d0e40470004e05c1c00c0205850700003008090e0bd0e40470001c130030098f0340470001c00c020443f0102870008b00c02044162f40470002f00c060240d058047
  | 7, 7, 8 => 0x1c00c028dc110580470001c008090584b4f0047000030092f024270580470001c00c090341a1440470000300a8a0240d05804700003a24020240d0580470004e0700300809034dd70001c00c02045b80580470001ca2003008090580470001c008091b00d0880470000300881024d50580470001c008730240d0880470001c00c02a1c0d0580470001c00c02024300580870004e070020440d0584b70001c00d2c00809058047
  | 7, 7, 9 => 0x3009b00440d0580470001c00c090345e0780470001c00c020440d29c0470001c00c020585002c2870004e070020240d12ce070004e0704c00c020440d70001c00c02124160102870001c36403018090340470001c00e8b0240d0580470001c00c09034382d40470001c00c0237450010287000170704c00c020500470001c00c020a40d0585d70001c00c0d08850078047000030080920c393f8047000700700300816140047
  | 7, 7, 10 => 0x1c00c060440d05804700003008110d0160100b70001c130030099e0340470010600c020240d0580470001c00c26024164f00470008b00c020440d0fc0470001c13007008090580470001c00c02a380d0580470028d00c060240d0580470001c13003008094f00470001c00809088bd12c0470001c00c4303416a30047000030240d0e01e0e4047000881381c00c020242270008b00c11034160780470001c00c0202537010287
  | 7, 7, 11 => 0x1d00bc03008090340470001c00c020348c14004700003008090368f0e40470001c00c02025340580870001c00c02024fa0580470004e07003008092b0167000001381c01c020241660000300811058bd0e404700003024273e00d058047002081381c00c020241670004e05c1c008090584b70001c00c020440d2bc04700003018090341a0e40470001c00c0232c0d0fc0470001707003008300580470001c098090341612c047
  | 7, 7, 12 => 0x17070070080917804700070070020241612c0470001c00c021d40d2300470001c00c02310163f80470004e07003008162f450700003a4c020240d0580470004e0700315c090341670001c00c020240da480470004e07003008090587d70000300a910240d0580470001c13003098090340470001c00c060240d3800470001c00cf010c0d1f80470008800c02024160e404700017070a3008090580470001c00c020240da40047
  | 7, 7, 13 => 0x4e07003008095ec1670001c0080d0582512c0470001c00c020500d0100b70001c00c02228110e00470001c2f0021a40d0e00470004e05c1c00c260241670001c00c020246905808700003008690341a0e404700017070030080929c0470001c0240d0881e12c0470001c00c02044b90580470004e05c1c130030080970001c00c090347e0780470001c00c02024160212770001c00cfc00809058047000700700300809198047
  | 7, 7, 14 => 0x4e070021cc090341670001c00c570a40d0580470001c00c094cc0d058047000170700301809058047000030440d0581e0e40470001c01c09034160780470001c00c02025700e00470001c00c0218c0d058047000030080909c340580470001c00c0210c1a010287000030080909c0da500470001c00c0227c0d0580470001707003008162ac0470004e00c02024340583970001c008090584b02c2870001c00c11034162d4047
  | 7, 7, 15 => 0x1c130030080902c2870001c00c020240da540470001c00c020241628804700003008c4058390102870001c1c8020900d0580470001c130030080d09404700003008110343f0e4047000c100c060240d0e00470004e070020246c0341670001707003008092bc0470001c130060240d0104a7000700704c00c020240470001c00c02024163502870001c00cf04080d0580470001c13003008142f40470001c00c022000d088047
  | 7, 8, 0 => 0x4e07002024162f44b70001c00c02090340580470001c00c02540140340470001c00c023440d0fc0470001c00c060240d3980470001c00c02024160100870001c00e5a0240d0580470001c008090348c12c0470001c00c06024920580470001700c02018110580470001707003008090880870029600c02034162ac0470001c00c02034161400870001c00c02044220102870004e07003034161401e70001c01c0202594058047
  | 7, 8, 1 => 0x1c00c02784161400470004e07003008090e02870001c00c06024140340470001c008110341a12c0470000300849034160e40470001c01c7b008090580470001c00c02a64110580470001c130030500d07804700003008c4a60160e40470001707003024162d40470001c1c8020240d0e00470001707003024162d00470001c00c020240d0685d7000030080d374500e40470001c00c020440da5c04700017070030081a140047
  | 7, 8, 2 => 0x1c0bc03018090340470004e07003008090341670000300809035120e40470001c00c02a740d05804700003018090369c0580470001c008930341612c0470001c00c020440d8680470004e070030087c034167000030080905a710e42870001c00c0632c0d058c770001707003008301780470001c04c02024690340470001c00e9b0240d0580470001c00c020240da680470001700c090581e0e40470000300809035370e4047
  | 7, 8, 3 => 0x301809034220100b70001707003008162e00470001c00c02058bd2ac0470001c00c3003416078047000c100c060440d0580470001c00c45034161400470001c24403008090580870008b00c020440d0880470001c00c06024163d40470023507007008090580470001c00ce90240d0580470001c00c021900d0580470001c00c02045700580470001c00e9e034166800470001c00c020240d058f970004e0704c00c02024bd7
  | 7, 8, 4 => 0x1c00c02a88090340470001c00c02760090580470001c00c02a840d0580470001c00c0903416a80047000033f006024160100b70001c00c0232cb9058c770001c00c096e016078047000032b8c4034160e40470001c00c020a40d0580470001c00c021d4160102870001c13003008930340470029f00c020240d0580470001c008090341612c0870004e07009034160784b70001c00c02024ac4400470001c00c02024164f0087
  | 7, 8, 5 => 0x1c1c8020440d0580470001c00c09034a70780470004e07003008090348370001c13003008090340870000007007008090680460004e0704c00c090341e70001c00c7b0240d0687a70001707003018091780470001c00c020240d0594e700017070bc008690580470001c00c020240c05804700017070020241a12c0470004e070030088003416700017070032ec090580470001c244900240d0880470001c064020240d0585d7
  | 7, 8, 6 => 0x300811034380100b70001707007008300580470001c00c02068bd1400470001c00c570240d0680470001c00c020240d42c0470001c00c020241a0107d70001c00c02a90140340470001c00c02025b90580870001c00c0d058ab0780470004e07003008110582870001c00c02026a30580470001c00c020244305808700003008430341a0e40470000007003008140102860001f07007008090580470001c00c260240d058087
  | 7, 8, 7 => 0x3008090d01a0e40470000300811034220e40470000000c02024160e40860001c01c020240d0880470001c00c020240d05aa570000300809034c90e40470001c00c020245e01008700003024162f41e0e40470001c114090341612c04700003008094d0160e40470001707003098090680470001c00c09034af078047000c105c03018090580470001c00c020240d3940470001f070030cc090580470001c00c09058bd2d4047
  | 7, 8, 8 => 0x1c00c092e4160780470009e00c020240d0580b70001c13003114090340470001c00c0224c0d6500470001c0180d0585012c0470004e070030080d0885070001c1c82c0240d0580470001c008091b00d0680470001c00c020341aa980470001c00c020500d0114f70001c008730240d0680470001c00c02024160207a70001c00cae034161400470001c00c021240d0ec047002350700300830058047000700700300809058087
  | 7, 8, 9 => 0x1c00ea903416078047000030080909c0d0e00470004e00c060240d0580b70001707007018090580470001c00c7b024d50587a70000301809058393f80470001c94803008140340470004e00c020240d0e03970004e22c03008110341670001c24403008140340470004e07003008090345e70001c00c0d068500780470001c00d520240d0587a70004e0700300809aa01670001c00ea700809034047000170707200809058047
  | 7, 8, 10 => 0x1d6070030980905804700017070c5008090580470001700c02024220e4047000030080d058500e40470001c00c020241602cea70001c00eaa0240d0580470001c00809068bd12c0470001c00c029a80d0580470001c130030180d1400470001c00c2c024340580470001c00c020240d440047000881381c00c020241a70001c63003008140340470004e07003880090341670001c00c02036142ac0470004c00c02024ac0e4047
  | 7, 8, 11 => 0x1cab00202434058047000c100c06024162f40470001c2b8090341612c0470001c00c0903416aac0470000300875034160e40470001c01c02024160100870001c00dd709809058047000c107003008090580870001707003008090591d70001c00c02058250102870004e07091240090341670001c00c0203416644c7700019008090d0160e4047000001501c00c020241660001c00c090881e010287000b00640203416140047
  | 7, 8, 12 => 0x1c0240d0681e12c0470001c00c02ac40d068047000174801c00c020241670001c00c020240dac00470001c00c0202416abc0470000300809034780e40470011f00c020440d0580470004e070020240d0884b700003ab8060240d0580470004e07003008090347e70001c00c020900d0e00470001c00c02051b90340470001c00ead0240d0580470001c00c020505b0340470001c00c020c00d0880470001c00c0205043034047
  | 7, 8, 13 => 0x1c00c020248c0102870004e0700300a290341670001c00c020240dac80470001c00c1b034161400470001c00c02024140d0047000030080d20c500e40470004e00c020440d0583970004e07007008090341670000000c020500d0e40460013b00c02024160e40470001c00c020240d4580470001f07003018090580470001c130032b8090340470001c2f02e008090340470001c00c8a044160780470001c2f06903416078047
  | 7, 8, 14 => 0x8b00c02034160940470001c00c7506c0d0580470001707003018300580470000300809058394f00470001c00c022000d0680470001c0bc03008090d00470001c00c020240dad00470001c00c020500d0107a70001c130060240d12c0470001700c02044160100b70001f00c02024110580470001c00c0232c34058c770001c00eb310c0d0580470001c00c095c0160780470001c00c02228110fc04700003008270440d058047
  | 7, 8, 15 => 0x4c00c020240d0e4047002b700c060240d0580470001c009700585012c0470001c00c02024160780870000300809088bd0e40470001c00c0224c160102870001c008cb1b00d0680470001c00c0906c0d1e00470001c00eb6018090580470001c00d180240d0580470001707003008090680870001c00c020441a01028700003008c403416ad40470001c00c02034222ac04700017070ce00c02024047000020240d0584b0e4047
  | 7, 9, 0 => 0x1c00c0210c0d0fc0470001c00c0203416ae00470001c00c024700d0580470004e07003024160782870001700c02024270580470700300880034160104a80004e05c03008090583970001c00c020343b1400470001c00c025680d1400470001c1c809034160780470001c00c020240d9d40470004e0704c00c020500d70000309809034160e40470001c00c020c016010087001d007003008090580870001c00cfc01809058047
  | 7, 9, 1 => 0x8b00c020440d068047000030240d0881e0e4047000030180903416aec0470007000c02024160e40470004e07003008300341670001c00eba10c0d0580470001c00c020240dae40470001700c06024110580470001c13003009cf034047000bc00c0209c0d0580470001c00c09034222d40470001c00cf010c340580470001c00c060500d058047000c107003008140340470001c0241b0341612c047000020240d20c4b0e4047
  | 7, 9, 2 => 0x170700334c090580470001c0080903416afc4a70001c00c07008161400470001c00c020240daf80470000300811058bd0100b7001d607003008090580870004e07003008096e01670001c00ebd0240d0580470001c130030241b03404700003008090583902c2870018a0bc03008090340470001c00ebc0240d05804700003018090341a0100b70018e00c060240d058047000030080d058250e40470001c00c02200d5058047
  | 7, 9, 3 => 0x1c008090343b12c0470001c00c0202416b0804700003008cb09c0d058c770001c00c45024160102870001c244900240d0680470001c008340585012c0470004e0700300809034a770001c00ec10240d0580470001c00dd7008090580870001c00ec00240d0580470001700c02018090880470001707003008240580470001c00c0232c0d059e770001c00c06024160100870001c00c2c0900d0580470001c00c020343e140047
  | 7, 9, 4 => 0x70070030086f0580470004e07003018090341670001c00c2c0240d0e00470001c00c020909205804700003008090348c0e40470001c00c060240d2b40470001c36403008110340470001c008c40341612c0470008b07007008090580470001c00ec4034161400470004e070030080d058ab70001c00c150240d0580470001c00c02024167080470001c00c0203416b0c0470000007032008090580460001c00c020a5b8058047
  | 7, 9, 5 => 0x1c00c020257008804700003008110343f0100b7001d00700300814034047000030088103416140047000030080909c162f4047000000705800c020240460004e00c02024162f43970001c00c020500d0780470001c00c06058500102870001c1300300834140047000170700302416358047000030440d0581e0100b70001c00c06024340e00470001c00c02228110880470001c2f0021a40d0880470004e0700300809034af7
  | 7, 9, 6 => 0x1c00c0202416176c870004e07003008092e41670001c00c06a840d058047001a113803018090341670001c008090343e12c0470000300893034160e4047000c100c060240d0880470001c0080903416b1c0470001c00c060a40d0580470001c00c020241105808700003008110341a0e40470001c01c020240d06804700003b1809034160e40470001c1a007008090580470001c00c0903416b140470001c13003008c4034047
  | 7, 9, 7 => 0x1c00c0232c0d0e0c77002ca00c09034162d40470001c00ec9018090340470001c00c02228161400470001c00c07098090580470001c00c02090162f4047000030242703416078047000030180903416011a870000300809034160e40870004e00c090341607839700017070d900c02024047000c100cfc018090580470004e070030240d058b570001c00c020440d3800470001c00c020240d0596070004e070030080d068507
  | 7, 9, 8 => 0x1c00dd7008140340470001c00dee034161400470001c00c06044340580470001c018090584b0102870004e07003008090882870001707003008110580470001c00eb34080d0580470001c00c02035641400470001c00c024ac0d0580470001c00d0a1f00d0580470001c00c2c0440d0580470001c1c8020240d0880470001c00ecb0240d0580470001c01c02024160e40470001c00c029bc110580470001c00cae02416010287
  | 7, 9, 9 => 0x1c13003018090102870001c00c020c00d0680470001c0b803018090340470001707003008093800470001c00c02044920580470001c00c0d058501440470001c2f003008090580870001700c44008090580470001c00c020500d0115570000300809784160e40470001c00c090681e01028700002204090341612c0470001c00c026940d0680470001c00c020240db300470001700c020241a0e40470001c130020440d0104a7
  | 7, 9, 10 => 0x1c00c024a0090580870001c00c020341699c04700054070030080903416700017070030083039004700003008060241602c2870001c00c060241668c0470000311409034160e40470004e070030088a0441670004e070bc008690341670004c00c02204090340470001c00c020440d3980470001c00c02b340d0580470004e070020240d0684b70001c00d2e0240d0580470001c00c24034160780470009e00c060240d0580b7
  | 7, 9, 11 => 0x4e30403018090341670001c00c02050340580470001c00c0205850b3c0470001c00c024080d0fc0470001c00d660080d1400470001c0088a0241612c0470001c00cf010c0d0e00470001c00c02044140340470001c00c020240d3600470001c00c060240d44004700017070030b0090580470004e07003008095c0167002640700700809058047002ce07003008090341670001c00c02024160206570001c00c02024833f8047
  | 7, 9, 12 => 0x30080920c390102870001c00c02b480d0580470001c130030088a0240470000300811034220100b70001c00c2c024920580470001c00c02044163d40470001c00c020341a2ac0470000300809a60160e404700003008090b40d0580b70001c0bc03008110340470001c00ed10240d05804700003008110369c0580470001c00d9900809058047000030180d058500e4047000030080903416b40047000170704c008090104a7
  | 7, 9, 13 => 0x4e0700300809036d570001c00c0203416a9ad470001707003008111780470001c364030240d0780470001707003008090500470001c00c02024de058047000032b80903416b4c0470008807003008090580470001c0080d0e05012c0470004e07072008090341670001c1c8020240d2b40470000300809068bd0e40470001c00c020240da3c0470001707003008093980470001c0240d0585112c0470001c00c0906c16010287
  | 7, 9, 14 => 0x1c00c090341a2d40470001c00c02228160940470001c2f003008140340470001c00c029b80d058047000170702f00c020240470001700c020269c0580470001c1300300801034047000032b809034160e40470001c00c02046d70580470001c00c020240db580470001707003008cb058c770001c130030240d1440470001c00c0244c090580470001707007008090e004700003008090e0393f8047001211381c130020240d7
  | 7, 9, 15 => 0x1c01c02018090580470001c00c02b700d0580470001c04c03008cb0340470001c00c02b6c0d0580470001c00c02b680d0580470001c00c2c024162f4047000030240d0681e0e40470001c00c020240db640470001c5bc060240d0584a7001c600c020240d0e4047000030080909c0d0880470001c00c11034160780470001c00ed801809058047000060240d0584b0e40470004e00c020240d0883970001c00c0700809058087
  | 7, 10, 0 => 0x1f07003008090e00470001c00c02312980580470001c00c020900d0880470001c00c02034dd1400470001c00c060240d46c047000032b809034830e4047001c9008090d0160e40470001c00c090341e3800470001c00c02034161405d70001700ced008090580470004c00c060240d0e40470001c00c06024d5058047001a1a0403008090341670001c00c020a434058047000190080903416b740470001c00c0231016010287
  | 7, 10, 1 => 0x1c00c02228110680470001c2f0021a40d0680470001c00c02024169c4287000030082703416010c770001c00c060440d0e00470001c00c02610090580870001707003024160780470004e00c020440d0580b70001707007008110580470000300811058393f80470001c008097e81612c0470001c00c021240d0580470001c00c0903416b7804700017070033c043058047
  | 8, 0, 0 => 0x1c00c02026b1034160120000001c00c0210c0d0680470001c00c0201809034160120000700300984034161400480001c00c020247c034160120003040300809034160e40480001c00c020240d058045ce00007003598020240d05804800017070030080903438012000070031ec02024340580480001c00c02026e00341601200007003008118380d0580480001c00c02b7c09034160120000700300809034169c40480001c00c190080903438012000070030240d05850078048
  | 8, 0, 1 => 0x1c00c02b8409034160120000700232c091b00d0580480001c00c020240d058b50120000700300809044160102880001c00c02204090341601200005c1c00c020440d0580480001c00c0202480034160120000001c00c020243406804700000070030081103422011c000000007003008090580860000007003024162f41e011c001381c00c020240d0680480000000c023100d05839011c000001c00c02025340580470001c00c19008110341601200005c1c00c020260e058048
  | 8, 0, 2 => 0x7019008090d016011c000704c00c02610090340480001c00c020b411034160120003041c00c020240d0ec0480001c00ee2008090341601200000017070030080908804700000070030080d05850011c0005c1c00c1900809058048000000704c00c02024ac011c00070020240d0584b9b40480009e0700300809034220120007400300809034160e40480001c009840240d0584b0120000716f00c020240d058048000001381c00c020240d0e1c0000c020240d0581e0e4048
  | 8, 0, 3 => 0x1c00c020240d05abf01200007003018090341612c048000001381c00c020440d059c00000000700300814034046000000713b00c0202416011c0000dd700809034160e40480017e070030080903416012000070bc00c02024160102880018a0704c00c020240d0120000704c00c020440d0580480001c00c0232c090341601200022c03008090440d05804800000070030087503416011c000700300809034dd0580480008b070030180903416012000070030080903422140048
  | 8, 0, 4 => 0x700300809088bd011c0005c1c13003008090580480004e2781c00c020240d05a000070030080903416b900480009e0700300809034ad0120000700301809034160e40480001c00d760080d05850012000070031ec020240d0e004800000070020240d0584b011c00070030080d05850010c780001cb8c030080903416012000070033c0020240d0580480000007003008090593c011c00070030260e034160780480008807003008090341601200030403008060240d058048
  | 8, 0, 5 => 0x1c13003008090500d0120000001c00c020341609404700000070030240d0881e011c00070020240d0584b010c780001c00c020240d058041760000007007003008090580470001c00c190240d0581e0120000709100c7b0240d0580480004e0700300809034161420000700300811035940580480001c00c020240d05804b960000004e05c1c00c020241670001c00c020240d05a510120000001c00c260240d058047000000704c00c020240d011c0000c0202411034160e4048
  | 8, 0, 6 => 0x1c00e9e00809034160120000704c00d76008090340480001c00c0202430034160120000723b00c020240d0e004800017070030080965016012000070030080903416011938000bc00c020240d058390120000704c00c020240d010c780001c00c020240d0580402e000070030080903416b980480001c1302f00c020240d01200007003009a50240d05804800017070030240d0581e01200007176008090341612c0480000007003008090580b0a1c00070031ec020440d058048
  | 8, 0, 7 => 0x1c00c029fc09034160120000700300809034162ac04800000070030089303416011c0022c1c00c02024340580480001c00c0261009058040a20000001c00c020440d06804700296070030080d05850012000070031ec09034160107a800017070031ec0202416012000070030080903416a30048000001381c00c02024162f5c000700300ae70240d0580480001c00cf0008cb034160120000700300809034380104a80000007003008090348c011c000704c00c02024162f4048
  | 8, 0, 8 => 0x5c1c00c020241a011c000700300809650162f40480001c00c020440d0580412a000070035d8020240d6500480009e07003008090341a0120000700300809650163d40480022c0700300809034160120000723b00c020440d05804800000070030080903416021c006e81c00c020240d058048000001381c00c0903416079c0007003008094d00d0580480001c00cf0008090347e0120000700300809034830580480023505c1c00c02024160120000704c00c0903416078048
  | 8, 0, 9 => 0x1cba0030080903416012000070030240d650160780480001c5bc0301809034160120001381ca040300809034168000170723b00c020241601200005c1c00c020240d08804800000070031140903416011c00070035d80224c0d0580480001c00c7b00809058bd01200007003008090d0160e4048000b0070030080d058500120002204e07003008090580480001c24403008095ec160120000700300809034169e80480001c00c020240d0685001200007003064020240d088048
  | 8, 0, 10 => 0x1211381c00c020240d05a0000700300809034164f00480001c9480300809034160120000709100c020240d058048000000700300809068bd011c0007003018cb0240d0580480001c00c02026e9034160120001e41c00c020240d058048000b0070020240d0584b012000070030088a024110580480001c2f002024690341601200000c0261009034160e40480001c00c7b0240d0581e0120000001c00c06034161400470004e07003008098380d05a00005c1c00c02024160104a8
  | 8, 0, 11 => 0x1c00c0202443034160120000001c00c090341a0780470001c00c026f80d0585001200007003018900240d058048001a10700300809034160120000001c018090341612c0470001c00c0232c092e4160120000004e07003008090342270001c00cf001809034160120000001c00cae0240d0580470001c00d7600809058040a20002c01c13003008090340480004e07003064020240d05a00005c1c00c02024160100880001c63003008090341601200007003008090580431c288
  | 8, 0, 12 => 0x1c009be0240d0584b012000ba84e07003008090341680004e070038f4020240d05a000070030240d0581e0104a80001c13003009380240d01200007003008090343812c0480001c00c02018090d0160120000700300809034160107a80001c8ec030240d0581e012000070030082c0240d058048000002c0190080903416011c000000300809034160e4047000000704c00c060240d011c000704c00c020500d0580480008b070030080903438012000138170700300809034168
  | 8, 0, 13 => 0x1c00c020240d05a2701200000d7600809034160e40480001c00c020240d059910120000716f00c0202434058048000c107003008090341601200000c020240d05839010c780001c13003009be0240d01200000c0202411034160100b80004e07003008096340d05a000070031ec020240d0880480001c00c060240d0580402e0001381c13003008090341680001c00c020240d0e0390120000001c00c0906c0d0580470008b0700300811034160120000000300809034830e4047
  | 8, 0, 14 => 0x1c1d80300809034160120000700300811034160e40480001c00eec00809034160120000700300809036eb0580480000007003008c403416011c0007003064020240d0680480008b05c1c00c0202416012000071d2130030080903404800000070030095a0240d011c000700300809034165140480000300809034160e5ec01200007003acc020240d05804800000070030083405850011c001381c00c02034161400480000007002025700584b011c0007003008110341612c048
  | 8, 0, 15 => 0x1c00c020240d058049e60001381c008090341612c0480001c8ec03008090342201200007003018091a40d058048000b00700300809058040a20007401c00c021f00d0580480001c00c02025a2034160120000001c00c07008090580470001c00c020240d0581e01200005c1c00c020241612c0480008b0700300809034e6012000070033c00210c0d0580480001707003008090341a0120000700300809034166800480004e07003008090359405a00007003008cb02434058048
  | 8, 1, 0 => 0x8b0700300809058bd0120000001c00c0602416010287000000704c00c0202434011c000700300809034168740480001c00c02bb80d058500120001381c1300300809034048002ed0700300809034160120000704c00c020240d4400480001707003008090583901200007003008094080d0580480001c00eba00809034160120000700300809034220104a80000007002024340584b011c00070033c002024340580480004e070031ec020240d05a00007003008090900d058048
  | 8, 1, 1 => 0x1c00c02bc809034160120000001c00c022280905804700003008cb024270341601200007003008096c40d0580480008b070030240d0581e01200007003009b00240d0580480026405c1c00c0202416012000070030080903416bc40480001c00c02b7c1103416012000070030080903416011558000001381c00c020240d069c0007003bc0020240d0580480001c00c020240d05804bbe00007003008060240d0e0048001d607003008090341601200000003008810240d058047
  | 8, 1, 2 => 0xb000c020240d058390120000001c00c09034161440470001c00c020181103416012000070030240d0581e12c048002800700300809034160120001381c00c020240d0584a80001c5bc0300809034380120000700300809058bd0e404800000070030095603416011c0007003008090440d0580480001c00c020240d05add0120001381c8ec030080903416800000070030080903564011c0007003008090d0160100b80001c00ef300809034160120000709100c060240d058048
  | 8, 1, 3 => 0x2f7070030080903416012000070030080903416bd80480001c5bc030081103416012000070bc00c020240d0580480001c00c060240d058041ea00005c1c00c02018090580480001c008090341612ef50120000000301809034160e40470001c00c7b008090341a0120000700300af40240d0580480001c00c0232c09034380120000001c00d66008090340470001c00c09034160783901200007003018096e40d0580480001c00c0602443034160120000001c00c0203438140047
  | 8, 1, 4 => 0x9e070030080d0585001200007003026f90341607804800003009be0240d0583901200005c1c5bc03008090580480001c00c7b00809354160120003041c00c060240d0580480004e0700300809058040a200022c1c00c020240d0880480001c00c0232c110341601200007003009520240d0580480001c00c0232c090341631e01c00c7b00809034160104a9002f807003008090341601200007003008900240d0e004800000070020240d0e04b011c00070033c0020240d0e0048
  | 8, 1, 5 => 0x1c00cf0024430341601200005c1c00c0232c090580480001c00c020240d058044f60000001c00c020240d3740470001c00c02240110341601200007003008090341a0104a8000b007003008090343e0120000700300afa0240d05804800000070020440d0584b011c0007003008090342212c0480001c00cf000811034160120000700300806024162f40480001c00eb301809034160120000723b00c020240d06804800000070030080903416175c00000170700300816140047
  | 8, 1, 6 => 0x70031ec09034161e9c000716f00c02024162f40480000005c1c008090584b011c0005c1c00cf0008090580480001c00c02044d1034160120007401c00c060240d0580480001c00c060240d0581e0120002781c008090341612c0480001c00c020240d08839012000070bc00c0232c0d0580480017e05c1c00c02024160120000001c008090344b380047000000704c00c020440d011c000709100c02024340580480001c00c020240d0e00402e0000707600c060240d058048
  | 8, 1, 7 => 0x1c00c020240d05a6d012000070030240d0581e2d40480000005c1c00c2602416011c00070d900c020240d0580480000005c1c1300300809011c000001c00c02058bd140047000000700315c0903416011c000001c00c02024160107d70001c00c060250203416012000070030080910c340580480004e22c1c00c020240d05a0002781c13003008090340480001c00809034161404b0120000700300afb0240d05804800017070030089002416012000000000700700809058046
  | 8, 1, 8 => 0x70020246c03416011c00070033f4020240d0580480018a0700300809034160120000700375c060240d0580480001c00c0202434058041ea0000001c008730240d0580470001c00c0232c09058bd0120001381c00c020240d0584b80001c5bc030240d0581e0120009081c00c020240d0580480001c00c020240d05afd01200000003008090d0160e40470004e00c020240d058390120000700300811034160100b80001c130030080903450012000070030080903416bf0048
  | 8, 1, 9 => 0x70030087c03416011c0005c1c00c02024300580480001c00c0602411034160120000001c00c02024380102870001c00ccb0240d0581e01200005c1c00c02024160100b80000007002024162f44b011c00070033c002024162f40480001c00c0202427034160120001381c00c020240d058398000002204e0700300809059c005e01c00c020240d0580480011f0700300809034160120000001c00c0d058500780470001c00c020246903438012000070030088a0240d058048
  | 8, 1, 10 => 0x70030088003416011c00070033f002018090580480001c00c020240d05a730120000700300a0e034161400480000300809034160e4046a20000700324009034160780480001c00c0204469034160120000700300809036fe0580480000007009034160784b011c0007003008060240d0880480001c00cf00240d0581e0120000717200c020240d0580480001c2f80300809034160120000001c13003008092f40470001c130020240d0580412a0003041c00c0202434058048
  | 8, 1, 11 => 0x1c00c02024340581e012000070020240d0584bbfc0480001c00c020240d0580431e0000700300809058bd0100b80001c00c020341614004b52000070bc00c060240d0580480001c0bc0300809034160120000001707003008090580870001c00c06a0c09034160120000001c00c02044160102870008b07003008090341a0120000726800c020341614004800000070030080903483011c000001c130030240d0780470001c00c0202414034160120000709100c020240d0e0048
  | 8, 1, 12 => 0x1c00d5201809034160120000700369409034160780480001c00c020240d05b020120000001c00c0203422140047000b00700300809034161760002781c00c02024160102880001c008098380d0584b01200007003008096e40d0e00480001c00f010080903416012000070030080910c0d0e00480001c00c020240d0684b0120000700306402034161400480001c5bc0300809034220120000730000c020240d058048001d007003008090d01601200005c1c00c0202469058048
  | 8, 1, 13 => 0x1c00c0202429034160120000709100c0910c0d0580480001c00c0232c09034220120000700300809034380107a80001c00c020240d068390120000700300b030240d0580480004e07003008060240d05a0000704c00c020260e0340480001c00c0202416140040a20000000301809034160100b70000000c020240d0e039011c0005c1c00c02034161400480028d0700300809034160120000709100c020440d0580480000022c030081103416011c00070030240d0581e0100b8
  | 8, 1, 14 => 0xc10700300809034380120002c01c00c570240d05804800000070070080903416011c000722313003008090340480004e0716f00c020240d05a000070030080d0585099804800017070020240d0584b01200005c1c00c02024164f00480001c00c02240090342201200005c1c244030080905804800000070020240d0884b011c00070033c0020240d0880480001c00c02045b903416012000070030081110c0d05804800000070912400903416011c0007003110020240d058048
  | 8, 1, 15 => 0x3050700300809034160120000700302443034160107a800017070030080910c1601200007003008090341601053800017070030980903416012000070030246903416078048000170704c00c020240d0120000004e070030080d0585070001c00f040080903416012000a581c00c020240d0580480001c00c020440d058041ea000070030090a0240d0580480001c130030080d0585001200007003008cb03416010c780001c00c02024110d0160120000000300811034160e4047
  | 8, 2, 0 => 0x1c00c020240d0880402e0003041c00c020440d0580480001c130020240d0584b012000c181c00c020240d058048000170700300809058041ea00000c020240d058500e4048000000700302416078040a1c000001700c02024160e40470001c00c020240da70160120000001c13003008140340470004e07003008cb0240d05a000070bc00c0210c0d0580480001c00c0661009034160120002780300809034160e40480001c00c09034169e81e01200005c1c00c02025b9058048
  | 8, 2, 1 => 0x1c00c02025fe034160120000004e0704c00c020240d70001c00c7b0080d0585001200007003008060240d0680480001c00ced00809034160120002c01c00c020240d0580480004e07003008900240d05a000070030080903416c1c048000001381c008090341612dc001381c00cf0008090341680001c00c0203594058500120000001c00c020c00d058047000881381c00c020240d05a0000700300809034380780480001c2f003008090d0160120000709100c02024162f4048
  | 8, 2, 2 => 0x1c00c0910c0d0581e01200007003009380240d0580480001c00c02024162f4041ea0000716f00c020240d068048001d0070030081103416012000070020240d6501612c0480001c00c020440d0581e0120000000300809058bd0e40470001c00dd700809034380120000001c00c060240d058047000032b8020240d0583901200030417070030080905804800000070030080d058ab011c00070030080910c162f40480001c00c02c2009034160120000709100c0903416078048
  | 8, 2, 3 => 0x1c00c0903416078041ea00005c1c00c02024160780480001c00c060240d0580431e0000700300809034166900480001c00c020241103438012000000030240d0581e0e40470001c1ec020240d0584b0120000001c00c09034162d404700000070030080d06850011c001381c00c020240d0580b80001c00c0204502034160120000700300809058393f80480001c13003008090359401200007003008091a40d0880480001c00c096e40d0581e01200005c1c00c020240d058088
  | 8, 2, 4 => 0x70020240d0684b011c00070033c0020240d0680480004e0700300a7f0240d05a00007003c04060240d0580480030a070030080903416012000070030080d058500104a80001c00eae00809034160120000730900c020240d058048000c10700300809058bd0120000700375c020440d0580480001c8ec030080d05850012000070035d8060240d058048000000700300809088040a1c0005dd007003008090580480001c130031ec020240d01200007003008cb0240d068048
  | 8, 2, 5 => 0x1cadc0300809034160120001381c00c0202469034168000170700375c0202416012000000c100c060240d05804700003008098380d058390120000709100c020240d0880480001c2f00300809034380120003041c00c09034160780480000007003008095c016011c006e84e0700300809034168001d605c1c00c020241601200007003008900240d0680480001c74803008090341601200007003009840243405804800000070030088a04416011c000001c2f0021a40d058047
  | 8, 2, 6 => 0x1c2f003008110341601200007003008090341a0100b80018e0700300809034160120001381c00c020240d0580480001c00c020240d05abb01200000c1900809034160e40480001c00c020240d0591001200005c1c00c02024110580480001c00c02025b9034220120000004e07003008090582870001c00c0202443034220120000001c1c8020240d0580470001c1300300809058040a20007401c00c02024162f40480001c00c0240409034160120000700300809058bd078048
  | 8, 2, 7 => 0x2ca0700300809034160120000000300811034160100b700017070bc00c020241601200007003008090370d0580480001c00c0202594058040a20002c01c00c02025b80580480001c00c0210c0d0580431e0001381c24403008090341680001c00c020270c0341601200005c0300809034160e40480001c00c020240d05804c2e000070030240d0581e0127980001c00c020240d088041ea0007401c00c09034160780480001cab00300809034160120000000300809034220e4047
  | 8, 2, 8 => 0x1c00c02024690341a012000070030080903416011a880009e00c020240d0580402e0001300300809034160e40480001c00c02026ee034160120001381c00c02025b90341680004e070030080910c0d05a0002c01c00c060240d0580480001c00d76008090d0160120006844e07003008090341680001c00c7b00809058040a2000c381c00c020240d058048000c10700300809034220120000700300809044162f40480001c00dd70240d0581e01200007003008090d016010c78
  | 8, 2, 9 => 0x1c00c020240d0881e01200000c020240d05839ad40480009e07003008090341602e000070030080d0585012c0480001c2f00300809058bd0120000001c00c020241a0102870001c008090341612c0451a00007003008090440d0fc0480004e0700300809034161ea000070030241103416078048001aa070030080903416012000000030080909c0d0580470001c00c02098090341601200022c1c00c0203416140048000001380300809034160e5c0007003c3c020240d058048
  | 8, 2, 10 => 0x1c24403008090341a012000070bc00c09034160780480001c00c0203416140390120000700300b110240d0580480004e3041c00c020240d05a00007003009be0240d29c0480008b070020240d0584b01200007003009840440d0580480000300809035940583901200007003008091240d058048000170700301c02024160120000700300809034dd1400480001c00c020240d0580479e000070030080903416bd404800000070030082403416011c000700300809c400d058048
  | 8, 2, 11 => 0x70030081103416011c00070030080903438010c780004e07003008090341607a0000700300809037120580480001c008090341612c3901200007003008096e40d0680480001c00c02024430341a0120000001c3640300809034047000170700300984024160120000700375c020240d0880480001c7c00300809034160120000716f00809034160104a80001c00c02228110341601200022c1c1300300809034048000031ec020240d0583901200007003019be0240d058048
  | 8, 2, 12 => 0x1c00c020240d059ca01200000c020240d058390104a800000070030b00903416011c0007003008450240d0580480023b00c020240d058390120002781c00c020240d0580480017805c1c00c020241601200007003008090341a0107a8000b007003008090d0160120000704c00c020240d0e40480001c2f803008110341601200007003008090440d0880480000000c020240d06839011c00070030080d05aa614004800003008c40240d05839012000139d00700300809034168
  | 8, 2, 13 => 0x7003008090500d011c000700361009034160780480001c00c021d40903416012000070035d8020440d0580480001c2f0030080903422012000070030080603416140048000c107003008090341a012000070030081103416010c780700300809034160104a1ea4000700300809034161400480004e0700375c020240d05a0000001c130020240d0104a70000007003018090d016011c000700300984024162f40480000005c1c00c0202416011c001381c00c060240d058048
  | 8, 2, 14 => 0x1c900c020240d0583901200022c1c00c450240d0580480008b0700300809058040a200007002018090341612c0480001c00c02c50090341601200000c7b008810240d0580480001cc4c0300809034160120000716f00c020341614004800017070035d80202416012000070032b8020240d058048002801381c00c020240d05a00005c1c00c0202416010c78000000702f00c020240d011c00070031d0020240d0580480000007003008cb0341631dc001381c00c0202411034168
  | 8, 2, 15 => 0x1c00c02024160e4040a20000700300809058bd010c78000b00700300809034380120000717200c09034160780480001c5bc020240d0584b0120000700300809034160940480001cc540300809034160120000001c00c09034160780470001c00c0232c0d058500120001381c2f0030080903416800000070033c04303416011c000700382c020240d0580480001c00c02034dd058500120000704c00c02018090340480000005c1c00c020245e011c0007003008090341a078048
  | 8, 3, 0 => 0x704c00c0203450011c000001c00c060240d0e00470001ca04030080903416012000070030240d0581e5c40480001c00c020240d05804a1a0000001707007008090580470000000c02024160e4fe011c00070030080903416bfc0480001c1316f00c020240d0120000700300890034161400480001c00c020241b034160120000001c0080d0585012c0470001c00cf00080d05850012000070035d802024162f40480001c00c0232c09034780120000700375c020240d068048
  | 8, 3, 1 => 0x3008090341612c390120000001f07003008090580470001c00c020240d05804b52000070032b809034160e40480001c3c0020240d0584b0120000726800c020240d0580480001c13003008cb0240d0120002c01c00c020440d0580480001c00c02024930341601200022c0300809034160e40480001c00c02024110341a012000070035d809034160780480001c00c09034160780431e0001381c00c02024340580480001c00c02025340580402e0000700232c090341612c048
  | 8, 3, 2 => 0x70033f00202416011c001381c00c026100903416800316070030080903416012000070bc00c020240d068048000b005c1c00c020241601200007003a7802034161400480000300809034160e6d30120000722300c020240d0580480001c00c026f8090343801200000017070030083005804700000070030181103416011c000001c130020240d12c0470001c130033c0020240d0120000704c00c02024ac0580480001c00c02034161400402e0004841c00c020240d058048
  | 8, 3, 3 => 0x1c5bc0300809784160120000704c00c020240d0100b80001c00c020240d0880431e00007003008090b40d0580480001c00c020240d058043520007401c00d0a0240d0580480001c00c026f811034160120000700301809034161400480001c008090341612c0402e0000001c00c020500d0580470000005c1c00c0602416011c00070030080d058502ac0480001c4980300809034160120000700300806024160102880009e0700301809034160120006401c00c020240d058048
  | 8, 3, 4 => 0x1c00c020240d0585101200007003008c4034160e4048000000700300816140040a1c0005c1c00c026f8090580480000300809034169c4390120000001c00c02024340e00470004e0700300809034380120000004e07003008090341670001c00c020258d034160120000716f00c0202416010288000b00700300809058bd0120000700300809037180580480001c00c021a40d05850012000ba81c00c020240d0580480001c00f1700809034160120000001c00c0202416010087
  | 8, 3, 5 => 0x4e07003008110341601200007003008090348c0580480001c244030080d058500120001381c00c020240d058c7800003008060240d058390120003041c00c021240d0580480001c00c020240d0580b12a0000726c00c020240d0580480001c00c020240d05ab501200007003008cb024160102880001c1ec021cc09034160120000001c00c020a40d058047000b0070030240d0581e0120000001c00c06024162f40470001707003008090345e01200000c02026e0034160e4048
  | 8, 3, 6 => 0x2350700300809034160120000001c00c020241668c0470001c00c0210c0d058500120000009e00c020240d0580b7000000704c00c02024040a1c000001c0b80300809034047000170700700809034160120000700300809034168300480001c00c7b0080903416012000070bc00c02025800580480009e0707200809034160120000700300809034160131980004e070035d8020240d05a0000001c00c020443405804700000070020241612c040a1c00070033c00202416010288
  | 8, 3, 7 => 0x1c2444c00c020240d01200007003008c40240d0580480001c00c0203416140041ea00007003018098380d0580480001c00dbe0240d0581e01200007003008090d0161400480000000c020341614039011c000001c00cfd0240d0580470001c00c7b008800341601200007091008090341612c0480001c00c0903416079a401200013817070030080905804800000070030080903510011c0007003009b9034161400480016f00c020240d058390120002781c00c0202434058048
  | 8, 3, 8 => 0xc1070030080d05850012000070033f0020240d05804800000008090341612c39011c0000cf000809034160e40480001c00c1901809034160120000700300809034167340480001c00c02024cc0341601200007002025b90341612c0480001c0080910c0d0584b01200005c1c00c020c00d058048000b00700300809034220120000718c13003008090340480001c00c02024160100b0a200000c0232c09034160e40480001c00c021d40d058041ea000072521300300809034048
  | 8, 3, 9 => 0x7003008090351b011c0007003008570240d05804800000070033f00602416011c000004c00c020240d0e40470001707003018090341601200007003008090341a010c780001c00c7b00809034161ea0001381c00c02024162f40480001c008090341612c041ea0000700300809034160123f80001c00ccb0241b034160120000001c00c060240d0880470001c13003008096e40d0120000001c5bc020240d0584a700003008900240d058390120000704c00c0202443034048
  | 8, 3, 10 => 0x1c00c026f809034220120000731b00c020240d0580480001c00c02034161401e0120000001c00c0232c0d0680470001c00c020240d0580439e000138b007003008090341680009e0700300824034160120003041c008090341612c0480001c00c0203416141a00120000001c00c020440d0e00470000007003024340581e011c000700300809034160100880004e070030240d0581e0120000700300b1a0240d058048000170700300826024160120000704c00c020240d0107a8
  | 8, 3, 11 => 0x1c00c060240d058510120000700300809034381400480001c00c020240d230041ea000b281c00c09034160780480001c00f1c00809034160120000001707003008090e00470001c00c090370d0581e0120000004e07003018090341670009e0700300809034380120002c01c00c020a40d0580480001c00c0255809034160120000704c00c060240d058048000c10704c00c020240d012000071c900c020240d0580480000300809034160e40402e0007401c00c0203416140048
  | 8, 3, 12 => 0x1c00c020440d0585001200000c0202469034160e40480004e07003009be0240d05a00000017070030081105804700000070034280903416011c0007003c74020240d058048001d00704c00c020240d0120000700300809034160114680001c00c060240d650160120000704c00c020240d0780480009e0700300811034160120000709100c0202416010288000030080903483058390120007401c008090341612c0480001c00dd70080d05850012000070020240d0581e12c048
  | 8, 3, 13 => 0xb007003008090341a01200005c9e07003008090580480000000c02024160e4040a1c002781c00c2c0240d0580480008b070030080903416012000070031ec020240d2bc0480001c00ca50080903416012000071d7008090341612c0480000007003008090d022011c00070030095a0240d0580480001c2f00300809034c90120000001c04c03008090340470001c00c7b01809034160120000001c00c02024382f40470004e070030080903422012000070030080910c16010288
  | 8, 3, 14 => 0x700300811058bd011c00070030080903416b4c0480000007003018090341a011c0007091008900240d0580480001c2f0030080d058500120000731f00c020240d0580480001c008090440d0584b0120000704c00c020240d0115580009e07003008092481601200005c1c00c020241614004800000070030240d0e01e011c008941c00c020240d05804800003008060240d0580402e0000704c00dd7008090340480001c00c02024160107a0a2000c781c00c020240d058048
  | 8, 3, 15 => 0x1c00cfc01809034160120000001c00c11034160780470001c00c060240d0580412a0002781c00c02024162f4048000001381c00c0202434059c000700382c020440d0580480000000cae0240d05839011c000723b00c060240d0580480000007003008690341a011c003041c00c02024160102880001c13003008090d0160120002c01c064020240d0580480001c00c020240d058390120000704c00c0202411034048000002201c00c0202416011c002440300809034160e4048
  | 8, 4, 0 => 0x300809034160e4041ea0000001c00c02034dd1400470009e070030240d0581e012000070bc13003008090340480001c00c020240d590160120009901c00c020240d0580480001c00c026f8090341a0120000700300809058bd1400480001c00c020240d20c3901200000c02025b9034160e40480000007003008110343f011c00070bc008090341612c0480001c00c020440d058250120000732000c020240d058048000030080910c0d058390120000700301809034160123f8
  | 8, 4, 1 => 0x7401c00c02024160102880000005c1c00c090581e011c0007003008110341601286800000070030080903537011c0007003008090d1940580480001c00c02026f9034160120000001c00c021240d0580470001c00c020240d05aa601200007003008090581e010288
  | 9, 0, 0 => 0x700300809034160107a80000300809034160e404707003008096e40d058048070030080910c0d0580480709100c020240d0580480001c00c020241601028707003008091a40d0580480700300809034160100b80001c130030080903404707003008900240d0580480001c008090341612c047070033c0020240d05804807003008cb0240d0580480001c00c02034161400470716f00c020240d05804807003008060240d058048
  | 9, 0, 1 => 0x1c00c020240d0e00470001c00c02024340580471381c00c020240d05804807003009be0240d0580480001c00c060240d0580472c01c00c020240d058048070035d8020240d058048070030080903416010c780001c00c020240d05804707003009840240d058048070bc00c020240d05804807003008090440d0580480700375c020240d0580487401c00c020240d0580480700300809034160780483041c00c020240d058048
  | 9, 0, 2 => 0x723b00c020240d0580480001c00c020240d068047070031ec020240d0580480700300809035940580480004e07003008090341670704c00c020240d05804805c1c00c020240d0580480001c00c020240d08804707003064020240d05804807003008098380d0580480001c00c09034160780470001c00c02024162f40470700300809034161400480001707003008090580472781c00c020240d0580480001c00c020440d058047
  | 9, 0, 3 => 0x700300809034160e404807003008090341612c04822c1c00c020240d0580480700300809034160104a8
  | 10, 0, 0 => 0x1c00c020240d058047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
  | 6 => 74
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
  | 0, 0 => 0x3ffffc0003cfc0000000000003fc003ffc0000000000000000003fc0003fc30ffffffffffffc0000000000000000ffff00003ffffc0003ffc0000ff00fff03fc003ffc3fc3000000000000003fc0003c000ffff000000000000000000000
  | 0, 1 => 0x3ffffc003c0000000ffff0000003fc0003c000e3e00000f3cefc3c338e33cfeffe00000f3cec03fc3f03c000ffff0000000000000000000000000ffff00003ffffc003fffcfc00f0f0fc0f003fc3f03ff33ffff0000f3cec000000000000
  | 0, 2 => 0xffff0000f3ceffffffffffcfe039ccccccb2db333280dbf2ab0000ffff00003fc003ffc00000000f0f0c80d003fc0003ff330000ffffc80d3ffffc003ffff0000000000003ffffc003fcfcfc0000000000003fc3f03c0000000f0f00000003fc0003ff30
  | 0, 3 => 0xffff000000003fffffffffcfcffff00ff000fc03ffc003c03c00000000c00c003fc0003fc32ffff000000003ffffffffc0000000ff00fff0000003f003f030000c0c0c80d003300003f2230000000000003ffffc0000000039c000000003f3f380dbfcfc
  | 0, 4 => 0xffff00000000003fc3f03c00000000000f3c03fc003ffc3cc203ffffffffffffc03c0fc3ffffc00f0f0fc0f003fc3f03c0000000c0c0c80d003fc0003fe33039c000000003333280dbc000ffffffffffffc00003fffc3030000fffffffffffffffffffff
  | 0, 5 => 0x39c000000003ffffc0dbc000039cffff00003ffffc0dbfffcffffffffffffc03fc3f03c0000000ff00fff03fc003ffc00000000f000ffc0000003f003f03fc0000000000003fc3f03fc30fc00f0f00000003fc3f03ff30e3e00000f3cec000000000000
  | 0, 6 => 0x39c000000003ffffc0dbfcfc000000000000003fc00003c300000ffffc80d003fc0003ff330000000000003c3c300003cfc0000000000003fc003ffc3cc00000000000003ffffc000000000000000f3c03fc003ffc0000fc000000f00e003fc3f03fc32
  | 0, 7 => 0x3300003c000039ccccc00003333280dbf2a80000000000003fc003ffc00000000f0f0c00c003fc0003ff32039ccc00cb203333280dbf2830000ffff0000003fc0003ff300000ffffffffc000000003ffffc63333334d24cccd7f240d54
  | 0, 8 => 0xffff0000f3c00000000000000ffff0f0f37f2ffc03fffc00cc0000f000fc003fc003ffc3f03fc00000000003fffc3fffc0000000f000fc00000003f003f03039c000000003333280dbf0a8ffff0000c30c80000000000000000ffff0000003fc00000000
  | 0, 9 => 0x3c000003c300000000000003ffffffffffff039c0000c30cbffffc0dbc000039cffffcb2dbffffc0dbffffffff0000ffffc00003fffc0030000ffff00000000000000000fc00f000fc00003fc3f03ff03fc0000000000003fc3f03c000
  | 0, 10 => 0xff0000003fc003ffc3fc00000ff00fff0000003f000000fc00ffff0000003fc3f03c0000000ffff0c313ffffffffffff0000fffffff00000000000000ffff3f3f37f2ffc03fffc01ccffffffffffffc03ffc003ffff03ff0f0f03f0ffc03c0fc00cc
  | 0, 11 => 0xffff0000f00e0000000000000039c0000c30cb333280dbf0aaffffffff000000000000000000000000000003fffc3fffc0000000f000c8000000000003f030000f0f00000003fc00003f300000000000003c3ff00003cfc039c0000c30cbffffc0dbfcfe
  | 0, 12 => 0xffff00000000000000000039c0000c30cb333280dbc00000000000000000000000000000000c0c0c80d003fc0003f2230000f0c0c80d003300003ff230000ffffc80d0000000000000fc00f0f0fc0f000003f0000000000ffff00000000000000000
  | 0, 13 => 0xfc000000f00e003fc3f03c00000000000c00c3ffffc003fcfe0000000000003c3c300003cfc0000ffff0000003fc00003f30fc0000000000003fc3f03c000e3fc0000f3ceffffff8fbfcfe0000f0f00000003fc00003f30039ccccccb2dbffffc0dbfeff
  | 0, 14 => 0x3ffffff0ff1ffc03c0fc03cd0000ffff00003fffffffc3ffcfc00fff0ffff003fc3f03ff33ffff000000003ffffc00000000000ffff00003fc0000003fc00000ffff00003ffffc0000000039ccccccb2db333280dbf0aaffff0000f3cefffffffffc000
  | 0, 15 => 0xc0c0c80d3ffffc003feff0000ccc0cb2d3333000dbf2a31c1fffff0c310000000000000fc00c0c0c80d003fc3f03f223ffffffffffffffc003ffc3fc30000ff00fff00000000000000ffffffff00003ffffffffc000039ccccccb2d803300003f223
  | 1, 0 => 0xccc0cb2d003300003f223fc00fffffc3f003fc3f03ff33ffffffffcb2d80000000000000000ffffffffc03fc0003ffff039cfffffffff333280dbffff0000cccc00003ffffc0003efcffff000000003fc003ffc0000fc00f0f0fc0f000003f003f03
  | 1, 1 => 0xfc000ff003ff3fffc00ffc0f00000f0f0c80d003fc0003c00003800000c30cbc3ff00c3fcfe039cffccfffdb333280dbf2abfffff0f0fc0f3ffffffffff33ffe00000f3cefc3ff3fe3fcfe0000ff00fff00000000003f03e3e00000f3cefffffffffffff
  | 1, 2 => 0xff000fffc003ffc003c039ccc00cb2cb333280dbf2abe3e00000f3cefc3ff38e3fcfeffff000000003fc03fffc00000000f0c0fc0d003303f03ff23e3e00000f3cefc3c338e300000000fffffff03fffffffc3fff0000ff0000003fc0000003fc0
  | 1, 3 => 0xfc0000000000003fc3f03c000fffffffffffffffffffffc000fc00f0f0f00e003fc3f03ff32ffff00ff000ffffffc0ffc0fc0000ff00fff03fc0000d83fc3039cffffcb2dbfc0000d83fc3ffff00000000000003f0000000000f0000000003300003ff00
  | 1, 4 => 0x380c0c0cb0db033200c3f2ab0000fff0fffd003fc0003ff33039c000000003ff32bfffc000fc00c0c0f80f003fc3f03fe330000ffff0c313ffffc0003ffd0000ffffffffc000000000303fc00f0f0ffcf003fc3f03ff330000000000003c3c300033cfc
  | 1, 5 => 0x39ccccccb2db300000d832830000ffffffffffc003ffc3fff039ccccccb2db333280dbc00003800000c30cbc3c300c33cfe03ff000000003fc03c0fc0000ffff000000003ffffc0dbc000ffff0f0fffffffc03fffc00cfffff0000f3cec03ffc003fcfe
  | 1, 6 => 0x3ffffc0003ffcffff0000ffffc00003ffc0003ffff00000000003ffc003c000ffff0000000ec03ffc003c03c001cffff082103c3cc018c301fc000000f3cec03fc3f03fcfe0000fff0cb2d003fc0003ff33ffffffff00003fffffffffffc
  | 1, 7 => 0xf3c03fc003ffc3cc2fc00ffff00003ffffff03fffc1c1fffff0c3103c3cc71cc301fc00fffffc0f3ffffff03ffff0000cc00fbe03fc003ffc3ec30000000000003ffc300003cfce3e00000f3cec03c038033c3203ff000003c0ffc03c0fc00cc
  | 1, 8 => 0xfc00f0f0fc0f00000000000000000ffff0000000003fffc0030000f0f000003ffffc0003ffcfc00ffffffffc03fc3f03ffff0000ffff0c313fc003ffc0301e3800000f30ebc3c338c33cfeffffff00fff03ffffffffffc3ffff000000003ffffffffc000
  | 1, 9 => 0xc0c0c80d003fc0003ff33039cffffc30cbffffc0dbfffe0380000000003c3c300c33cfcffffffffffffc00003f003f03ffffffffffffc03fc3f03ff3303fff0f0fc0f3fc03c0fc3f330000ccccc80d333328003f2abffff00000000003fc0003c000
  | 1, 10 => 0xffff0000c30cbfffffffffcfeffffffff0c3fc03ffc003c33de3e00000f3cefc00038e03cc2fffff0f0fc0f00000000000000000ff00fff03fc003ffc3cc2fc000000f00e3ffffff03fcfe000000000000003fc0000000000000000f3ceffc003ffc3cfe
  | 1, 11 => 0xfff0fffd3fffc3ffffff3ffff000000003c3c300003cfc03ffcfcfcbfdfff33c0fff2ef0000f000ffc03fc003ffc3fc3ffff00ff000fffc003ffc3fc3fc000f0f03f0c03fc3f03c0cc039ccccccb2dbffffc0dbf2abfc63ffffffffc00003f243fff
  | 1, 12 => 0xfc00fffffc0f0000000000000039cc0c0c80d3333280dbf22303ff000000003ff33c0ffc00000000000c00c003300003f0220000f0f0c80d0000000003f03039cffffcf3db333280dbf3ab03800000f3ccbc3c338e33cfe039c0000cb2d8000000dbc003
  | 1, 13 => 0xfffffffffffffffffc00003fff00ffc00c0003ff003f0fe3e0000000003ffc33fff00000000ffff00000000000003f00ffffccccfbefc00000000000000000000000000000000000000000ff00cb203fc003ffc3fc3039cc0c0cb0d803300003f223
  | 1, 14 => 0xfffff0f0c80d3ffffffffff33039c000000003333280dbc000e3e00000f3cef030200c330aa0000ffffffffffc03c0fc3fff0000f0f0fc0f003fc0003ff33ffe30000f7defc3c33fe73cfefc00ffffffff0000000000000fc00fff0ffff3fffc3ffffff3
  | 1, 15 => 0x39ccc00cb2cb300000d8328300000000f3cec000000003cfe0000fffffff03fc003ffc3fc3e3e00000f3cefffc33fff3cfefc63000000003cfcf7f243cfcffff0000f3cec03fc3f03fc32ffffff00fffec000000000000000000000000000003f000000
  | 2, 0 => 0xf3c00000000000000039c000000003ffffffffc0000000fff0fffd3fc003ffc3fc30000ffff00003fc0000000000000000000000003300003c000000000000000000003f000000ffe0000000003c3ff3fe3c0000000ff0000003ffffc0003ffc
  | 2, 1 => 0xfc63ffff3cf3400003f240301ffff3f3f37f2ffc03fffc0ddce3e00000f3cefc00038e00000ffff0f3f37f2ffccffffc00dcfc63000030c24cccd7f240c540000cc00cb203fc003ffc32830000c0c0c80d3ffffc003f223ffffff00fffeffc003ffc3fc3
  | 2, 2 => 0x39cff00cb203ffffc0dbffc30000ffc0fffd003300003f2230000ffff000033332800032a80000ff00fff03fc003ffc3fc3ffff0000f3ceffc003ffc3cc20000ffffffffc03300003fffffc63333334d2400003f240100fc63000034d2400003f240000
  | 2, 3 => 0xfffffffffffffffffffff0000f0f0fc0d003fc0003ff33ffffffffffffc000000000301fc00f000fc0e003fc3f03ff33fc0030303402000cc3f000d10fc000000f00e003fc3f03fc320000f000c8003fc003ffc3f030000ff00f3c03fc003ffc3fc2
  | 2, 4 => 0xfc000000f00e00000000000000000000000003fffffffc0000ffe00000f3cec00000000000003fff0f003f0c03fc00fc3f3000000000fffffffffc0000003fffffffff3cefffffc0003ffc0000ffff00003ffffffffffff0000000000003fffffffffcfe
  | 2, 5 => 0xffff0000f3cefc3ff3fe3fcfe0000fffffff13fc003ffc3fc3039cc0c0cb0db333280dbf2abffff0000f3cefffffc0003cfcfc00f0f0fc0f003fc3f03fc320000ffffcb2d803fc0003ffff0000f000c800003fc0003ff03fffff0f0ffcfc03fc3f03ff33
  | 2, 6 => 0xfc63000000000cccd7f240000e3e00000f3ceffc003ffc0000ffff000037f2c00003ffc0000ffff0000f3cefc3c338e33cfe0000f000fc00000003f003f03fc00f0f0fc0f003fc3f03ff330000c0c0c80d003300003f22303ff0000f3ceffc03c0fc3cfe
  | 2, 7 => 0xe3e00000c30cbc3c338e33cfeffff0000f3cec00003fffc002ffffff00fff000000000000000000ffff0c310000000000301e3e00000f3ceffffff8e33cfefc00ffff0c31003fc3f03c301039cccccc30cb333280dbf2aa0000ff00cb203fc0000d83fc3
  | 2, 8 => 0xff00fff0003ffc003c03cffff0000ffffc0000000000000000ff00fff03300000d832830000c0c0c80d333328003f2ab0000f0c0fc0d003300003ff2303ff0f0f03f0c03fc3f03ff33039cfffffffd8000000000000fc00f000fc0e000003f003f03
  | 2, 9 => 0xf0f0c80d0000000000000fffff0f0ffcfc000000000000e3e00000f3cefc3c300c33cfe039c000000003fc0000d80000ffff0000f3c03fffffffffcfe0000000000003c3f30003fcfcffff0000ffffffc03ffffc0cf039c0000c30cb333280dbf0aa
  | 2, 10 => 0xffffffffffffffc03fffc3ffffc00fffffc0f003fc3f03ff33039cffffcb2d8000000000000fc00f0f0fc0f3fc03c0fc00cc039cffff0c313333280dbc301ffffffffffffffc003ffc0000039ccccccb2db333280dbf2abffffffffffffc03fc0003ff33
  | 2, 11 => 0x39c000000003ffffc0dbc000e3e00000f3cec03c000033c32039cffffcb2dbffffc0dbc000fc63000034d27c3c33f243cfcffff000000000000000003fff039cfcfccb2db33fe80dbffbb0000ffff0c310000000003fffe3e00000f3cec03c038030000
  | 2, 12 => 0x39c0000f3cef333280dbfcfe039cffcccb2dbff3280dbffeb039cccccfbedb333280dbf2ab039cffffcb2db333280dbf2abffffff00fff0003ffc003ffc3ffffff00000fffc000003ffc0e3e00000f3cec000000000000fffffffff3cec000000000000
  | 2, 13 => 0xfffffffffffffffffc0003ffc0000ffff00003ffffc0003cfcffff0000f00e3fffffffffcfe00000000f3c03fffffffc3cfefc0000000000003fc3f03c000fc00000000003ffffffffc0000000ff0000003fc0000003fc0039cffff000033f3ec0dbc300
  | 2, 14 => 0xe3ff0000f3cefffc3f8ff3cfe039cffccfffdbff32bfffffebffff0000f3cefffffffffffff0000ffc0c80d3ff300003ffe3ffffcccccb2d8000000000000ffffffff000ffffffc003fffc000000ff0000003ffc000003cffff0000fffffc3c33ffffcff
  | 2, 15 => 0xfffffffffffffffffffffccccfbefffffffffffeff039ccccccb2db33fe80dbf2ab1c1fffff0c31030308018c20100000000f3c03c3c338e03cfe03ff0f0fffffffc03c0fc00cf039ccfcccbfdbff3280fff2ebfffffffff3ceffffffffffffe
  | 3, 0 => 0x39cffccfffdb333280dbffeb1c1fffff000003c3cc71cc300fc00f0f0fc00003fc3f03ff33ff9cfcfcff2fb33febfdbffbb039ccfcfcbfdf333280dbf2effc63ffff00003ffffff243ffce3e00000fffefc3c33fff3cffe0000000f00e3c3c338033cfe
  | 3, 1 => 0xfc63f0f0fcdf403fc3f27ff33fffff000fc003ffffffffff03000000000000003fc3f03ff33039cfffffffdbfffffffffffffc00333034d20cccc3f240d50ffffffffcb2dbffffffffffffe3e00000f3cefc3c338e33fffe3e00000f3ceffffffffffcfe
  | 3, 2 => 0x3ffffffcbfdfffffc0ffffffffff0000ffffc000000000000039c0c0c0320b333280dbc088fffffffffffff333280dbf2ab039cffccfffd80000000000000000000000000000000003cfc0000000000003fc03c0fc00cc03ff0f0f03f0fffffffffffff
  | 3, 3 => 0xf0f0fc0f003300003ff33fc00f0f0fc0f003fc0003ff3300000000c00c3c3c300033cfeffe30000f3cefcfcf7fe73cfe0000ccccc80d003300003f223ffffffffffffc0000000000030000000000003ffc33ffc3cfc039cfffffffdb333280dbf2ab
  | 3, 4 => 0x3fffffffffffff33c0fffffffc00ffff34023ffffff003ffcfffff0fffc0fc03ffff03ff3ffc0000f0000f003fc0003c0300000ffff000003c3cc0000300e000f000fc0e003c03f033f33ffff000000003ffffffffffff00000f0003f03fc0000fc00c0
  | 3, 5 => 0xfffffffffc0f0000000000000e3e00000000efc3c300033cfc0000c0c0c80d003fc3f03ff33fc00f0f0fc0f003fc3f03ff300000c0c0c80d3333000dbf223fffff0f000003ffffffffff3003ff0f0f03f0ffc03c0fc00000000ffffffffc000000000000
  | 3, 6 => 0x39ccfcfcb2dbff33c0dbf2ef000000000000003303f03c000fc0000000000000cc3f000000ffff000000003fffffffc00000000000000003c3ff00003cfc03ffffff03f0ffc03c0fc00cc0000f0f0fc00003fc3f003f33fffff0f0fc0f003fc3f03ff33
  | 3, 7 => 0x1c00ffff0c0103c3cc700c301ffe0f0f0ffcffc3ff3fe3ffffffff0f3f03f2ffccfc0fc00dc039cff0000003ff3280dbffc00000cccccb2d803300003f2abfc00f0f0fc0f3fffffffffffffffffffffffffc3c338e33cfee3e0000000003c3c338e33cfc
  | 3, 8 => 0xffffffff00003ffffffffc300039cfffffffffffffc0dbfffffc63303034020cccd7f240d10ffff00ffffffc03ffc003c03fffff0000f3cef333280dbf0aa001fffff0c3103c00c01c03010000c0c0c80d00000000032030000ffff0c310000000000000
  | 3, 9 => 0xf0f0fc0d003fc3f03ff3300000000f3cefc00038e03cfeffff000000003333280dbc0000000ffff00003ffffc0003ffce3e00000f3ceffffff8e33ffe000000000000003ffc003c03c0000fffffffffffffc0003fff1c1fffff0c310003c0700c301
  | 3, 10 => 0xe3e0ff00fffefffc33fff3fffffffff00fffefffffffffffff03e00000f3cefc00300e03cfefc63333334d24cc003f240d40fc63330034d00cccd7f240d40ff9cffffff2fbffffffdbffff03e0000003c0fc3c300e03cfcffffcccccb2dbfffffffff2ab
  | 3, 11 => 0x39ccccccb2d803300003c000e000f0f0f80f003fc3803ff3303ff0f0f00003fc03c0fc00ccfc63000034d24cccd7f240d54ffff33ff34dfc03ffc003cd7ce3e00000f3cefc3c33ffffcfffc63003300024cccd7f240d54e3e00000f3cefc3ff3fe3ffff
  | 3, 12 => 0xfc00fff0ffff0000000000000e3e00000f3cefc3c338e33cfe039ccccccb2db300000d80000fc00f0000000003fc3f03ff00ffff0fff03ffc03ffc003c0fc039cf0f00000333fe80dbff30e3e00000f3cefc3c300003cfc0000ff00ffffffc003ffc3fc3
  | 3, 13 => 0xe3ff0000f3fefc3c338ff3cfe00000f0003f03fc003ffc00c0ffe00000f3cefffffffe3fcfe0000ffff00000000000003ffcfc00f000fc00003fc3f03c000039cfffffffdbffffc0dbffffe3e00000f3cefffc33fff3fff039ccccccb2db33ffc0dbf2bf
  | 3, 14 => 0xff00fc003fc003ffc3fc3ffff0000fffffc3c338e33cfe0000f0f0c80d003300003f223039c000000003300000d800000000f0c0fc0d003300003f223039cff00fff03333280dbc0000000cc00cb203333000dbf283fc00ffffffff3ffffffffffff
  | 3, 15 => 0x3ffcccccbfdf333280fff2abffffffffffffc03fc00003f300380f0f0cb0dbc3ff00c3ffff0000ffff0c3003c3cc71c0301ffff0000f3cefffc33fff3cfeffff0000f3cefc3c33ffffcfefc00ff00fff0003fc3f03c000fc63003334d2400cd7f240014
  | 4, 0 => 0x39cfcccff2db333280dbf2ab039ccccccb2dbffffc0dbfffffc0000f0000f003fc3f03c030039c000000003333280dbc000fc0000000000000003f000000ffe00000ffcffc3c33fe3fcff03ffcfcfcbfdf333280dbf2abffff0000f3cefc3fff8e3fcfe
  | 4, 1 => 0x39ccccccb2db333280dbf2abe3fcccccfbefff3f3b8fbfeff039cf0f0c80d3ffffc0dbff33ffff0fff03fffffffc0ffc0fcfc00ff00fff03fffc3fffffc30000c000c800003300003f20303ff000f0000ffc03c0fc00cc0000000000003ffffffffffff
  | 4, 2 => 0x39c0f0c03f0bfc0280fc00c8fc00f0f0fc0f003fc3f003f33ffffffff000fc03ffc003c03c03ffcccccb2dbff33c0fff2ab0000ff00fff03fffffffc3fff03ff0f0f03f0fff33c0ffc0cce000f0c0fc0f003f03f03ff33ffff000000003ffc33fff0000
  | 4, 3 => 0xffff0000f3cffc3c338e3fcfeffe00000f3cefc3c338e33cfe0000000000000000000003fffe3e00000f3cec000000003cfefc00f0c0fc0d003fc3f03ff2303800000c30cb033200c3f0aae3e00000f3cefc3fff8e3fcfe00000000f3cefc3c300003cfe
  | 4, 4 => 0x3ff000003f0c000000fc0000e3e00000f3cec03c300033cfefffff0f0fc0f3ffffffffc00003ff0f0f03f0ffc0000fc00c0e3fcfffffbefffffff8fbffffffff0000ffffc00003ffc0003ffffffff0c313ffffffffc0000000000000003fc003ffc3fc3
  | 4, 5 => 0x1c1fffff0c3103c3cc000030003800000f3cef030200c33cfe039c000000000000000dbc000ffffff0000003ffffffffffc0fc63333300000cccd7f240d54ffff00ff000fc03ffc003fffffc0000000000003fc3f03ff33fc00ffffffffc03fc3f03ff33
  | 4, 6 => 0xe3e00000f3cefc3c33fe33cfe0000000000003ffffc0003ffcfffff0f0ffcffffffffffffff1c1fffff0c3103c00071c03010000ff00fff03c0003fe03fc3fc00f0fffc0fc03fc3f03ff3f1c1fffff0c310003cc000c3010000c0c0c80d003303f03f223
  | 4, 7 => 0x39c00cc000db333280dbc0280000000000003ffffc0003ffc0000fff0ffff3fc003ffc3ff3e3e0fffff3ceffffff8e33ffefc00f0f0fc0f3ffffff03fffffc630000ffffc00003f240003fc00f0f0fc0f003fc3f03ff03
  | 4, 8 => 0xffff00003ffffc003fffc03ffcccfcb2df3333c0dbf2affc00f0f0fc0f003ffff03ff3f0000000000003c3c338e03cfc039cccffcb2db33ffc0dbf2bfffff00ff000ffffffffffffffe3e00000f3cefffffffff3cfe0000ff33fff27fc003ffc3fd7
  | 4, 9 => 0xfff0cb2d3fffc00dbfff3fffc0000f3ceff3ffbffbfcfe03ff0f0003f03fc03c0fc00c0fc00fffffc0f003fc3f03ffffffff00cc000d803ffc003c02803ffff0ffff0ffc03c0fc00ccfc00ffffffff003fc3f03ff330000ffff00003ffffc0fc3ffc
  | 4, 10 => 0xfffffffffffffffffc0003cfc03ff0f0f03f0ffc03c0fc3ffffc00f0f0ffffc03fc3f03ff330000ffff00003ffffc0003fffffffccccfbeff333280dbf2abfffffffffffffffffc0dbffff00000f0f03f0c0000000000cc0000c0c0c80d3333280dbf2ab
  | 4, 11 => 0x39cffff00003333280dbc000039cffffcb2db333280dbffff039cc0ccc80d803328003f22b0000ffffffffc000000003fc3fc0000003402000003f0000000000ffffffffffc003ffc3fc303ff0f0f03f0fffffc0ffc0fc03ff000003f0ffc03c0fc00cc
  | 4, 12 => 0x39c0f0f0320bfc03c0d800cc00000f0f00003fc03c00000ccffff000000003ffffff03c000ffffffffffffffffffffffcfeffff00f0000f003ffc003c030ffff0000f3ceff3f3b8fbfcfe0000c0c00000003300003f2200000ffffffffc000000003f33
  | 4, 13 => 0xfc00000000003c3ff3f03fcfcfc00f0f0c80d003fc3f03ff33ffff00000000000003fffc000ffffffff00003ffffc0003ffc0000ff0000003fc003ffc0000fc00fff0ffff003fc3f03fff303ff0c0c0320bfc03c0fc008803ffffff03f0fffffc0fc3ffc
  | 4, 14 => 0x39cffccfffdbff3280dbffebfc63333334d2400cc3f000d10039cfcfcff2fb333280dbffbbfc0000f0000f003fc3f03ff33ffff0000000fc00000003c000e3fc0000f3ceffff3bffffcfeffffffffffffc000000003fffffff0000ffffc00003f03c003
  | 4, 15 => 0x3fc003ffc3fc3ffe00000f3cefffff3ffffcfeffff000000003ffffffffc03c0000ff00fff03fc003f003fc3e3e00000f3cefffc3f8ff3cfeffffffffffffc03ffc003c03cffff00ff000fc000000000000e3e00000f3cefcfcf7fe73dfe
  | 5, 0 => 0xfc00f0f00000003fc3f03c000fc00000000000000000000000e3e00000f3cec03c30003003c039cffffcb2d803fc0003ff330000000000003fc00000000000000c0c0c80d003300003c0000000000000003ffffffffc0000000ff00fff03ffffffffffff
  | 5, 1 => 0x39cfffffffff333280dbf2abfc00f000fc00000003f003f03ffffff00fff03ffffffffc00003ff000f0000c0003c000000c0000ff00fff03fc003ffc3fffffff00000000333febfdbc000ffff000000003ff32bfffc000ffff0000f3ceffffff8e33cfe
  | 5, 2 => 0xcccc0000333328003f2a8ffff0f0f03f0fffffffffc0ccfc63030334d24cc017f240044039c00000000003300003c000ffff000000003fffc3fffc000039cccccfffff333280dbf2abffff000000003c3ff3fe3c000fc63333334d2400003f240d54
  | 5, 3 => 0xffff000000003ffffffffc0cc03ffff0ffff0ffc03fffc3fcffc00f0f0fc0f003fc3f03ffffffff000000003c3c338e300000000ff00fff03fc03fffc3fcffc63333334d24cccd7f240000e3e00000f3cefc3ff38e33cfee0000000f3cec03c038033cfe
  | 5, 4 => 0x39c000000003ff3280dbc000ffffffffffffffc03c0fc00ccfffffffffff00000000000000e3e0f0f0fbcffc3ff38e3ffffe3e00000fffffc3c338e33cff039c00000000333fe80dbc000fc00f0f0fc0f003fc3f03ff33ffff0000000fc03ffc003c03c
  | 5, 5 => 0x1c1fffff0c3103c3cc71cc000ffffff00fff03fc003ffc3fc30000ff00fff03fc003ffc3fc00000fffffff03ffffc0003ffcffff00ff0000003ffc003c03c0000ff00fff03fc003ffc3283fc00f0fffc0f003ffff03ff3f0000000000003c3c338e33cfe
  | 5, 6 => 0xfc00000000003ffffff03c000e3e00000f3cefffc338e33cfe0000f0f0fc0f0000000003f33039ccccccb2db333280dbfffffc00f0f0fc0f3fffc3fffff33fc00333334020cccd7f000d54fc00f0f0fc0f003fc00003f30fc60303034c24c0cd3f200d54
  | 5, 7 => 0x3fffc003039ccccccb2dbff33c0fff2ef0000f00000003fc003ffc3f000000ff00fff0330003fd83f83000000ff000fc00000000003cfc00fff0ffff3fc003ffc3fc3039fcfcfcb3db3f32c0dff2ab03ff0fff03ffffc03c0fc00fc
  | 5, 8 => 0xffff0000ffffc00003fffc0000000fffffff03fc003ffc3fffffff00ff000fc03ffc003c0000000ff0ffff03fc03fffc3fcf03ff3f3f37f2ffc03c0fc0ddc0000ffff0c3103c3cc71cc3010000f000fc003fc003ffc00000000fc00ff203fc003ffc3f83
  | 5, 9 => 0xe3e00000f3cefc00300e000cc0000000000003fffffffffffcfc00f3f3fcdf403fc3f03ff770000ffffc80d003300003f2230000ff00fff03fc003ffc3f03ffff00ff000ffffffffffc03c039ccccccb2dbff3280dbf2abe3e0000000000000000000000
  | 5, 10 => 0xe000000000003c3c338033cfc039cccffcb2ff333280dbf2bf039c000000003333280dbf2ab03ff0f0f03f0c0000000000000000ff00fff00000000003fc3fc00f0f0fc0f003c03f033f330000ff0ffff0ffc003ffc3fcf0000ffffffffc03ffc003ffff
  | 5, 11 => 0xff9ccccccb2db33febfdbf2abffff00ff000fc03fc0003c03000000000ffffc000000000003fc00f0f0fc0f003303f03ff23fc00f0f0fc0f003fc3f03f223fc63f0f3fc0f403fd7f03ff37fc6300000000000003f2400000000000000003ffc300003cfc
  | 5, 12 => 0x39cfcccff2db3332bfdbffab0000333334d24000000000d54e3e0ff00fffec0000000000000000000000000cccd7f240d54e3e0fffffffefffffffff3fffffe0fff0fffffffff3fffffffe3e0f000ffcefc3c33fe33fffe3e0fffffffffc3c338e33fff
  | 5, 13 => 0xf000fc000000000000000e3ff0f0ff3fefffc3f8ff3cfefffffff0ffff3fffffffffff3e3fcffccffffffff3bffffffffc00f0f0fc0f003c038033c32039ccccccb2dbffffffffffffffffffffffffff3f3b8fbfeff0000fffffc003ffffff003fff
  | 5, 14 => 0xfffffffffffffffffffffffc30063030300d04cc0140240044fc000000fc0f000003f03c003fffcfcfcffefff3ffbffbfffffc00fff0fc0f3fffc3f03fff3fffffffffffff33febfdbffbbfc00f0f0fc0f003300003f223fffffffffffffffffc0000000
  | 5, 15 => 0xfff0000003ffc00030000ff00fff03c00038e03cc2001f0f0f003003c00c01c000000000000000003c3cc71cc3010000ff00fc003fc003f003fc3ffffffffffffffc0000003fc0ffff00fff3cffc3fff8e3fcfefffffffffffffffffffffff33
  | 6, 0 => 0xfc6300330002400cd40000014ffffffccfffdbffffffffffebfffffcfcff2fbffffffffffbbfffffffffffffff32bfffffebff9c00000000333febfdbc0001c1f00ff00010003cc000c000039ccccccb2dbff32bffff2abffe0ffffffcffffffffe3ffff
  | 6, 1 => 0xfffffffffffffffc33fff3ffffffffffffff03ffffffffffffffffccffcb2ff33ffc0dbf2bfe3e0ff00fffefc3c338e33cfeff9cfcfcff2f8000000000000ffffffffffffffffffffff2abffffffffffffffffff8e33ffefffffffffffffc3ff3fe3ffff
  | 6, 2 => 0xffffffffffffffffc3ffffff3ffffffffffffffffffffffffcfffffffffffffffffff03ffff0000ff00fff03fc0000003fc00000ff00fff03fffffffc3fc3ff9cfcfcff2fb333280dbf2ab0000fc00ff20330003fd83f83ffe0f0f0ffcffc3c338e33cfe
  | 6, 3 => 0xffffffffffffffffffffc3ffffffffffffc0f3ffffffffffff0000fff0fff03fffc3ffc3ff3ff9cfffcffffbfffebffffffbfc00f0f0fc0f3ffffff03ff330000f000ffc03c0003fe03fc3ffe0f0f0ffcfc000000000000ffffcccccb2db333280dbf2ab
  | 6, 4 => 0xfc00fffffc0f3ffffc0003ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9252ffff5146fffffd2003ffc4929aa00aeb03fd543ffd5703b484f0f0d80f157fc1b4bff33ffffffffffffeaaabe4b6a8fc9252ffff5146fffffd2003ffc4929ff00fff03fd543ffd7fc3b484a0a08809157fc1b4bd703ffffffffffffeaaabe4b6a8fc
  | 0, 1 => 0xb6d6aaaa88093ffffdb4bd703b6d6ffffd94ffffffdb4bffffe3e05555f3cefc3c338e33cfeffe4f5f5ffcffd7ff3febffffffffaaaaaeb92aaabe4b68000b6d6ffffd94ffffffdb4bfffffc84f0f0fc0f157fc3f4bff33ffffffffffffeaaabe4b6a8fc
  | 0, 2 => 0xfffffffffffffffffffffffff279ccccccb2db333289dbf2abdb7bfffffff6ffffffffd7fffb484f0f0d80f157fc1b4bff33b6d6ffffd94ffffffdb4bffffb6d6ffffd94ffffffdb4bfffffc84a0a0ac09157fc3f4bd703b484f0f0d80f157fc1b4bff33
  | 0, 3 => 0xfffffffffffffffffffffffffb6d600ff000fc02abc002803cb484f0f0d80f157fc1b4bff33ffffaaaaaeb93ffffffffd7034929ff00fff03fd543ffd7fc32484c0c0c80d11330094bf2239252aaaa00003ffffd2001700a7dcdddddb6fff3f399dbfeff
  | 0, 4 => 0xffffaaaaaeb93ffffffffd7034929ff00fff03fd543ffd7fc3037b5f5f53f6ea803c0b428fcfc84f0f0fc0f157fc3f4bff33b484f0f0d80f157fc1b4bff33279c88888a293333289dbd2036dad0000aeb9000002dffc003000000000000155541b495703
  | 0, 5 => 0xb7deaaaa8a293ffffdbdbd703b7deffffdb6ffffffdbdbfffffffffffffffffffffffffffff4929ff00fff03fd543ffd7fc34929ff00fff03fd543ffd7fc3fc84f0f0fc0f157fc3f4bff33fc84f0f0fc0f157fc3f4bff33e3e05555f3cee828320a228fc
  | 0, 6 => 0xb7deffffdb6ffffffdbdbffff9252ffff5146fffffd2003ffcb6d6ffffd94ffffffdb4bffff824055555146fc3c310003cfc4929ff00fff03fd543ffd7fc39252ffff5146fffffd2003ffc4929ff00fff03fd543ffd7fc3fc84f0f0fc0f157fc3f4bff33
  | 0, 7 => 0x24848080880911330094bd203279ccccccb2db333289dbf2abdb7baaaaaeb03fffffffd5703b484f0f0d80f157fc1b4bff33279ccc88cb293333289dbf283b6d6ffffd94ffffffdb4bffff000055555146c0000000028fcd863333334d24cccd76240d54
  | 0, 8 => 0xffffffffffffeaaabe4b6a8fc4b7b0f0f27f0ea803e4b400cc4929fa00feb03fd543ffd7f03fdadaaa0aeb93fffc3fffd7034800f000fc00155543f497f03279ccccccb2db333289dbf2abffffffffffffeaaabe4b6a8fc9252ffff5146fffffd2003ffc
  | 0, 9 => 0x824055555146fc3c310003cfc000000000000155541b495703b7deffffdb6ffffffdbdbffffb7deffffdb6ffffffdbdbffff6dad0000aeb9000002dffc0039252ffff5146eaaabc00028fcfc84f0a0fc09157fc3f4bff03fdadaaa0aeb93fffc3fffd703
  | 0, 10 => 0x4929ff00fff03fd543ffd7fc34929ff00fff03fd543ffd7fc3fed6fffffd4ffffffff4bffff000000000000155541b495703db7bfffffff6eaaabe4b428fc4b7b0f0f27f0ea803e4b400ccb6d655ff514fc02abc002a8fc037b0f0f03f0ea803c0b400cc
  | 0, 11 => 0xffffffffffffeaaabe4b6a8fc279ccccccb2db333289dbf2abffffffffffffeaaabe4b6a8fcfdadaaa0aeb93fffc3fffd7030000f000d800155541b497f039252ffff5146fffffd2003ffc9252ffff5146fffffd2003ffcb7deffffdb6ffffffdbdbffff
  | 0, 12 => 0xb6d6ffffd94feaaabc002a8fc279ccccccb2db333289dbf2ab9252ffff5146eaaabc00028fcb484e0e0c80d157fc1b4bf7232484f0c0d80d157741b4bff23b6d6ffffd94feaaabc002a8fcfc84f0f0fc0f157fc3f4bff33db7bfffffff6eaaabe4b428fc
  | 0, 13 => 0xfc84f0f0fc0f157fc3f4bff33b6d6ffffd94ffffffdb4bffff9252ffff5146febebd0003cfc9252ffff5146fffffd2003ffcfec4f5f5fd4ffd7ff3f4bfffff7fefffffbefffffffbfbffff9000f0f05006157fc12003f30b7deffffdb6ffffffdbdbffff
  | 0, 14 => 0x37b0f0f03f0ea803c0b400ccdb7bfffffff6ffffffffd7ffffdadfff0ffff3fffc3ffffff3ffffaaaaaeb93fffff6b697009252ffff5146fffffd2003ffc9252ffff5146fffffd2003ffc279ccccccb2db333289dbf2abfffffffffffffffffffffffff
  | 0, 15 => 0xb6d6ffffd94ffffffdb4bffff258cccc0cb2d3333009dbf2a31c1faaaa0c3102828c4148000fc84e0e0ec0d157fc3f4bf723fffffffffffffffffffffffff4929ff00fff02a80024b428c0fffffffffffffffffffffffff279ccccccb2db333289dbf2ab
  | 1, 0 => 0x258cccc0cb2d3333009dbf2a3fc84f0f0fc0f157fc3f4bff33ffffffffffffeaaabe4b6a8fcb484f5f5d94fd57fc1b4bffff279cdddddb6ff333289dbfaff9252ffff5146fffffd2003ffcffffaaaaaeb93ffffffffd703fc84f0f0fc0f157fc3f4bff33
  | 1, 1 => 0xb5ad0ff003ff2aaa800b680f0b484f0f0d80f157fc1b4bff33b7c4f5f5db4ffd7ff1bcbffff6fbdffccfffdbbb32adfffaebfffffafafebf3ffffffffff33ffe4f5f5ffcffd7ff3febffff4929ff00fff03fd543ffd7fc3e3e05555f3cefd7d73beb7fff
  | 1, 2 => 0x4929aa55aeb6ffd543ffd573f279ccccccb2db333289dbf2abf7e4f5f5fbcffd7ff3bebffff4b7b0a0a26b02a803e4b400006c84f0c0fc0d157743f4bff23e3e05555f3cefc3c338e33cfedb7bfffffff6ffffffffd7fff0000ff0051403fd5412003fc0
  | 1, 3 => 0xfed6aaaaac093ffffff4bd703ffffffffffffffffffffffffffc84f0f0fc0f157fc3f4bff33b6d600ff000fc02abc002803c4929ff00fff03fd543ffd7fc3b7deffffdb6ffffffdbdbffffffffaaaaaeb93ffffffffd7032484f080d809157741b4bff03
  | 1, 4 => 0x2784c4c4cb0db133209cbf2abfdadfff0ffff3fffc3ffffff36fbdaa88aeb93ff76bfffd703fc84f0f0fc0f157fc3f4bff339252ffff5146fffffd2003ffc0000000000000000000000000fdadfff0ffff3fffc3ffffff3a2c05555d14efc3c318433cfe
  | 1, 5 => 0x279ccccccb2db333289dbf2ab4929ff55fff6ffd543ffd7fff279ccccccb2db333289dbf2aba3c05555d34efc3c318c33cfe037b0a0a02b02a803c0b40000ffffaaaaaeb93ffffffffd7034b7b0f0f27f0ea803e4b400ccb6d655ff514fc02abc002a8fc
  | 1, 6 => 0x9252ffff5146fffffd2003ffc4929000026b00000024b40000b6d600aa0009002abc0028000b6d600ff000fc02abc002803c141eaaaa082103c3cc318c301fc84f5f5fd4fd57fc3f4bffffb58cfff0db6f3fffc1bdbfff3fffffffffffffffffffffffff
  | 1, 7 => 0xdb7bfffffff6ffffffffd7ffffed6fffffd4ffffffff4bffff1c1faaaa0c3103c3cc71cc301fed6fffffd4ffffffff4bffff4929ff00fff03fd543ffd7fc39252ffff5146fffffd2003ffce3e05555f3cefc3c338e33cfe037b0f0f03f0ea803c0b400cc
  | 1, 8 => 0xfc84f0f0fc0f002a82402a8309252ffff5146eaaabc94968ff9252ffff5146fffffd2003ffcfc84f5f5fd4fd57fc3f4bffff4929aa00aeb03fd543ffd5703e3c05555f34efc3c338c33cfeffffffaafff93ffffffffffc3fffffffffffffffffffffffff
  | 1, 9 => 0x2484c0c0c80d157741b4bf723b7deffffdb6ffffffdbdbffffa3c05555d34efc3c318c33cfeffffffffffffffffffffffffffffffffffffffffffffffffff037b5a5a52b62a803c0b428302694ccccc90db3332894bf2abffffaaaaaeb93ffffffffd703
  | 1, 10 => 0xfffffffffffffffffffffffffb6d600ff000fc02abc002803ce3e05555f3cefc3c338e33cfefffffafafebf2aaabe4b6a8304929ff00fff03fd543ffd7fc3fed6fffffd4ffffffff4bffff9000a0a00000157fc120017004929ff55fff6ffd543ffd7fff
  | 1, 11 => 0xfdadfff0ffff3fffc3ffffff3fffffffffffffebebf4b6bcfc27ffcfcfcbfdfbb33c9fff2ef4929ff00fff03fd543ffd7fc3b6d600ff000fd57ffdb4bd73ffc84a5a5ad49d57fc3f4bd7cfb7deeeeecb2dbffffdbdbf7ab4821555575d6c0000242428fc
  | 1, 12 => 0xfed6fffffd4feaaabe402a8fc279cc8c8ca2d3333289dbf22327ff8a8a8ab93bb33c9ffd2032484c0c0c80d11330094bf223b484f0f0d80f157fc1b4bff33279ccccccb2db333289dbf2abe3e05555f3cefc3c338e33cfe258c00008a290000009dbc003
  | 1, 13 => 0x55555146d55541b497fff4a52f00ffc00d5557ff497f0febe9aa00aeb83ffd73fff57039252ffff5146fffffd2003ffcffffffffffffeaaabe4b6a8fc824055555146e8283000028fc4929ff00fff03fd543ffd7fc3279ccccccb2db333289dbf2ab
  | 1, 14 => 0xfffffafafebf3ffffffffff33b7deaaaa8a293bbbbc9dbd203e3e05555f3cef838328e338fe000055555146c0000000028fcb484f0f0d80f157fc1b4bff33ebe15555f7defc3c33ce73cfeffffffffffffeaaabe4b6a8fcfdadfff0ffff3fffc3ffffff3
  | 1, 15 => 0x279ccccccb2db333289dbf2ab000055555146c0000000028fcdb7bfffffff6ffffffffd7fffebe9ff55fffefffd73fff7fffda63777775d6fcfcf76243dfcfffffffffffffffffffffffffffffffffffffeaaabe4b6a8fc4929aa00aeb03fd543ffd5703
  | 2, 0 => 0x4929ff00fff02a80024b428c0ffffaaaaaeb93ffffffffd703fdadfff0ffff3fffc3ffffff39252ffff5146fffffd2003ffc2484a0808809157741b4bd7034800a000ac00155543f495703ffe4a0a0ae893d7ff3febd7039252ffff5146fffffd2003ffc
  | 2, 1 => 0x48210000249000000242400004b7b1f1f37f2ea803e4b408dce3e05555f3cefc3c338e33cfedb7b0f3f27f2ea88be4b400dcd863333334d24cccd76240d544929ee00efb03fd543ffd7783b6d6eaeac80d3ffffdb4bf723fffffffffffffffffffffffff
  | 2, 2 => 0xb7deffaadb693ffffdbdbffc36dadffc0fffd3bb302dfffae39252ffff5146fbbbbc0003afcdb7bfffffff6ffffffffd7ffffffffffffffffffffffffffff2484d5d5d94fd1330094bfaff48210000249000000242400004821000024900000024240000
  | 2, 3 => 0x55555146d55541b497ffffc84f0f0fc0f157fc3f4bff33ffffffffffffeaaabe4b6a8fcfc84f0f0fc0f157fc3f4bff33d80030303402044cc36000d10fed6fffffd4ffffffff4bffff4929fa00feb03fd543ffd7f034929ff00fff03fd543ffd7fc3
  | 2, 4 => 0xfc84f0f0fc0f002a82402a830db7baaaaaeb03fffffffd5703ffe4f5f5ffcfe82ab24a2a8fc9129f0f052b6157fc12b43f309252aaaa00003ffffd2001700ffffffffffffffffff6b6bffc9252ffff5146fffffdb497fff000000000000155541b495703
  | 2, 5 => 0xfffffffffffffffffffffffff4929ff00fff03fd543ffd7fc3279ccccccb2db333289dbf2abffffffffffffffffff6b6bffcfc84f0f0fc0f157fc3f4bff33b484f5f5d94fd57fc1b4bffffb484f0a0d809157fc1b4bff03fffffffffffffffffffffffff
  | 2, 6 => 0xd863222224900cccd76240500ebe9ff55fffefffd73fff7fff4929000026b00000024b40000fffffffffffffebebfcf7bcfe4929fa00feb03fd543ffd7f03fed6fffffd4ffffffff4bffff2484e0c0c80d157741b4bf723037b5f5f53f6ea803c0b428fc
  | 2, 7 => 0xe3e05555f3cefc3c338e33cfe6dad0000aeb9000002dffc003ffffffaafff92aaabe4b6a8c00000000000000000000000000f3f2fffff3ceffffffae33ffefc84a0a0ac09157fc3f4bd703279ccccccb2db333289dbf2ab0108ff00db603fd541bd97fc3
  | 2, 8 => 0x4929ff00fff02a80024b428c06dad0000aeb90000024b680004929ff00fff03b9102dfd7ac32694ccccc90db3332894bf2ab6c84f0c0fc0d157743f4bff23037b0f0f03f0ffd57dbfd57cfffffffffffffeaaabe4b6a8fcfc84f0f0fc0f157fc3f4bff33
  | 2, 9 => 0xb484f0f0d80f002a80002a830ffffffffffffeaaabe4b6a8fce3e05555f3cefc3c338e33cfeb7deaaaa8a293ffffdbdbd703fffffffffffffffffffffffffa6c4d5d5d94ffd3f3194bfeff6dad0000aeb9000002dffc003b7deffffdb6ffbbbbc9dbfaff
  | 2, 10 => 0x4b7b5f5f77f6ea803e4b428fcfed6fffffd4ffffffff4bffffb7deffffdb6feaaabc092a8fcfc84f0f0fc0f002a82402a830279c88888a293333289dbd203fffffffffffffffffffffffffb7deffffdb6ffbbbbc9dbfafffffffffffffffffffffffffff
  | 2, 11 => 0xffffaaaaaeb93ffffffffd703e3e05555f3cefc3c338e33cfeb7deffffdb6ffffffdbdbffffca61555575d6fc3c334243cfcffffaaaaaeb92aaabe4b68000b79cfcfcdb2fb77fe9bdbffbb0000000000000000000000000e3e05555f3cefc3c338e33cfe
  | 2, 12 => 0x279cdddddb6ff333289dbfaff279cffccdb6dbff769bdbffeb6fbdffccfffdbbb32adfffaebb7deffffdb6ffbbbbc9dbfaffb6d655aa5149002abc002a8c02484ff0051493fd541202bfc0ebe9ff55fffeeaa8324b628fcffffffffffffeaaabe4b6a8fc
  | 2, 13 => 0xffffffffffffffffff6b6bffc9252ffff5146fffffd2003ffcfffffffffffffffffffffffffdb7bfffffff6ffffffffd7fffffffaaaaaeb93ffffffffd703ffffaaaaaeb93ffffffffd7039252ffff5146fffffd2003ffc379eaaaa8a2933f3ecbdbd303
  | 2, 14 => 0xe3fb5f5ff3fefebc3f8f73cfe6fbdffccfffdbff76bfffffebfffffffffffffffffffffffff2484ffc0d94d3ff741b4bffe3ffffeeeeefbdaaaabe4b6a0a8b6d6ffff514ffffffd202bffc925200ff0006c02abc000003cefed5555fffffc3c33dfffcff
  | 2, 15 => 0x155541b495703fffffffffffffffffffffffffb79cececcb2db77fe9bdbf7ab1c1faaaa0c3103838c51cc201c3605555f3c6fc3c338e13cfe037b0f0f03f0ea803c0b400cc27bdcfcccbfdbbb3289fff2ebfffffffffffffffffffffffff
  | 3, 0 => 0x279cddccdb6db333289dbfaeb1c1faaaa0c3103c3cc71cc301fc84f0f0fc0f157fc3f4bff33ff9cfcfcff2fb77febfdbffbb279ccdcdcb6df333289dbf2efda73ffff75d6ffffff6243ffcebe95555fffefc3c33dff7cffe2c05555f14efc3c338433cfe
  | 3, 1 => 0xfca5f0f0fc9f157fc3f6fff33fffffaaafeb93ffffffffff03000000000000155541b495703fffffffffffffffffffffffffd821333034d20cccc36240d50fffffffffffffffffffffffffe3e05555f3cefc3c338e33cfee3e05555f3cefd7d73beb7fff
  | 3, 2 => 0xb7ffffffdbfffffffdbffffffefed5555ffffe828324b6a8fc279c8c8c8b29b333289dbd28bfffffffffffffbbbbedfffaff6fbdffccfffdaaa22a4b6a8e8000055555146c0000000028fc0000000000000000000000000037b0f0f03f0ffd57dbfd57cf
  | 3, 3 => 0x2484d0d0d80f11330094bfa33fc84f0f0fc0f157fc3f4bff33a2c05555d14efc3c318433cfefbe37777f7defcfcf7ee73dfe2694ccccc90db3332894bf2abffffffffffffeaaabe4b6a8fccb69ff55fff6fffd73ffd7ffffffffffffffffbbbbedfffaff
  | 3, 4 => 0x27ffdfdfdbfffbb33c9fffaffda52ffff7546ffffff6003ffcfed6f0fffc0fd57ffff4bff3fb48400f0000f002a8000280301012aaaa000003c3cc2000300e880f050fc0e157d43f4b7f33ffffaaaaaeb93ffffffffd70301290f0003f02a80000b400c0
  | 3, 5 => 0xffffffffffffeaaabe4b6a8fca2c05555514efc3c310023cfc2484c0c0c80d157741b4bf723fc84f0f0fc0f157fc3f4bff33258cc8c0ca2d3333009dbf223fffffafafebf3ffffffffff33037b0f0f03f0ea803c0b400cc000055555146c0000000028fc
  | 3, 6 => 0x27decfcfcb6dfbb33c9dbf2ef6c84a080ac09157743f4bd703d80020202400044cc36000500ffffaaaaaeb93ffffffffd7039240f5f55146fd7ff12003ffc937bffff53f6eaaabc0b428fcd800f0f0fc06157fc3f497f33fffffafafebf3ffffffffff33
  | 3, 7 => 0x1c16aaaa0c0103c3cc708c301ffe4f5f5ffcffd7ff3febffff937b0f3f03f2ea88bc0b400dc279cff88db693ff769bdbffc32484c4c4c90d91330094bf2abfc84f0f0fc0f157fc3f4bff33fffffffffffffebebfcf7bcfee3e05555f3cefc3c338e33cfe
  | 3, 8 => 0xffffaaaaaeb93ffffffffd703b7deffffdb6ffffffdbdbffffd863323234920cccd76240d10b6d600ff000fc02abc002803cfffffffffffffbbbbedfffaff001b0a0a003002800c01400002484c0c0c80d11330094bf2230000000000000000000000000
  | 3, 9 => 0xfc84f0f0fc0f157fc3f4bff3341205555f3c6fc14038e13cfeffffaaaaaeb93bbbbedffd203db7bfffffff6ffffff6b43ffce3e05555f3cefd7d73ae33ffe00000000000000000000000009252ffff5146fffffd2003ffc1c1faaaa0c3103c3cc71cc301
  | 3, 10 => 0xebe9ff55fffefffd73fff7ffffffffffffffffffffffffffff0360555553c6e800300a028fcd863333334d24cccd76240d54d863332234d00cccd76240d40ffdeffffff6ffffffffdbffff8360555553c6fc3c310a03cfcffffeeeeefbdbfffffffff7ab
  | 3, 11 => 0x279ccccccb2db333289dbf2abf484f0f0f80f157fc3b4bff33037b0f0f03f0ea803c0b400cc4821000024900444436240500b6d611ff104fc02abc002887ce3e05555f3cefc3c339eb7cff904200330002444cd52000514e3e05555f3cefd7d73beb7fff
  | 3, 12 => 0xfdadfff0ffff2aaa824b6a8f0ebe9ff55fffefebc33cf73cfe279ccccccb2db333289dbf2abfc84f0a0fc09157fc3f4bff03b6d605ff014fc02abc00280fcb79cf8f8da2f377fe9bdbff33e3e05555f3cefc3c330a23cfc4929ff00fff03fd543ffd7fc3
  | 3, 13 => 0xe3e95555f3fefc3c338f73cfe4929af00aff03fd543ffd57c3fff6ffffffcffffffffebffff000055555146c0000000028fcfc84f0a0fc09157fc3f4bff03fffffffffffffffffffffffffe3e05555f3cefd7d73beb7fff279ccccccb2db333289dbf2ab
  | 3, 14 => 0x4929ff00fff03fd543ffd7fc3efed5555fffffc3c33cf7bcfeb484f0f0d80f113b8094bfa33279c88888a293333289dbd2036c84f0c0fc0d113302d4bfa236fbdff88fff93bb32adfffac3258ccc80cb293333009dbf283fffffffffffffffffffffffff
  | 3, 15 => 0x27bdcccccbbdb333289fff2abffffffffffffffffff6b6bffcb7c4f5f5db4ffd7ff1bcbffff181baaaa0c3003c3cc71c4301fffffffffffffffffffffffffefed5555fffffc3c33dfffcfffdadffa0fff93fffc3fffffc3d863003324924008964240014
  | 4, 0 => 0x6f9cfcccff2db3332addbfaab279ccccccb2db77769bdbf7abfc84a0f0ac0f157fc3f4bd7336fbdaa88aeb93bb32adffd203fc84a0a0ac09157fc3f4bd703efe45555ffcffc3c33debfcff27ffcfcfcbfdfbb33c9fff2eff7f655fff3cffc3ebf8e3bcfe
  | 4, 1 => 0x6fbdeeccefbdbbb32adfff2abe7fcddddfbefff3f3b9fbfeffb7defafada2f3ffffdbdbff33b7ff0fff03ffeaaabc0b680fcfdadffa0fff93fffc3fffffc32484c080c80911330094bf2030252000f0000c0003c000000c824055555146fd7d71b497fff
  | 4, 2 => 0x3390f0c03f0aa80280b400c8fc84f0f0fc0f157fc3f4bff33b6d6ffff514feaaabc002a8fc27ffcececbbdbbb33c9fff2abdb7bfffffff6ffffffffd7fff27ff8f8f8bf9fbb33c9ffd2cfec84f0d0fc0f157f43f4bff33ffffaaaaaeb93ffffffffd703
  | 4, 3 => 0xe7e45555f3cffc3c338e3bcfeffe4f5f5ffcffc3eb3ce3bcfe0000000000000000000000000e3e05555f3cee828320a228fcfc84f0e0fc0d157fc3f4bff232784c4c4cb0db133209cbf2abe3e05555f3cefc3c338e33cfe824055555146fc3c310003cfc
  | 4, 4 => 0x129000002b00000000b40000a2c05555514ec0283000228fcfffffafafebf3ffffffffff33037b0f0f03f0ea803c0b400ccf7fefffffbefffffffbfbffff6dad0000aeb9000002dffc003ffffaaaaaeb93ffffffffd7034929aa00aeb03fd543ffd5703
  | 4, 5 => 0x1c1faaaa0c3103c3cc614830023805555d34ef030208c338fe258c00008a290000009dbc003ffffffaafff93ffffffffffc3d863333334d24cccd76240d54b6d600ff000fc02abc002803cfc84a0a0ac09157fc3f4bd703fc84f5f5fd4fd57fc3f4bffff
  | 4, 6 => 0xebe0f555ffcefd7d73feb7fff824055555146fd7d712003ffcfffffffffffffffffffffffff1c1faaaa0c3103c3cc71cc3014929ff00fff03fd543ffd7fc3fc84f0f5fc0fd57fc3f4bff3f141600aa000100028c00080006c84e0c0ec0d157743f4bf723
  | 4, 7 => 0x4929aa00aeb02a80024b40000279c88cc8a2db333289dbd22b00000000000015554120017004929ff50fff63fd543ffd7ff3f3f2fffff3ceffffffae33ffefed6fffffd4ffffffff4bffff4821000024900000024240000fc84f0f0fc0f157fc3f4bff33
  | 4, 8 => 0x9252ffff5146fffffd2003ffc27decccfcb2df3333c9dbf2affc84f0f0fc0f157fc3f4bff33c3605555f3c6fc3c338e13cfeb7deccffcb2ff33bbc9dbf2bfb6d600ff000fd57ffdb4bd73ffbfbfffffffefffffffff7fff4929ff11fff27fd543ffd7fd7
  | 4, 9 => 0xb58cfff0db6f3fffc1bdbfff3fffcfdfdffefff7ffbffbffff037b0f0a03f02a803c0b400c0fc84f5f5fd4fd57fc3f4bffffb6d600ee000d802abc00280284b7bff0ffff0ea803e4b428ccfffffffffffffffffffffffff9252ffff5146fffffd2003ffc
  | 4, 10 => 0xffffffffffffffffff6b6bffc037b0f0f03f0ea803c0b400ccfc84f0f0fc0f157fc3f4bff339252ffff5146fffffd2003ffcfffffffffffffbbbbedfffafffffffffffffffffffffffffff000005050140c0000000000cc2484c0c0c80d11330094bf223
  | 4, 11 => 0xb7deffffdb6ffbbbbc9dbfaff279cdddddb6ff333289dbfaff2694c0ccc80d91332894bf22b000055555146c0000000028fc48000000240000000240000004929ff55fff6ffd543ffd7fff037b0f0f03f0ea803c0b400cc0129000002b00000000b40000
  | 4, 12 => 0x35a0f0f0360ea803c09000cc02520f0f0140ea803c00000ccffffaaaaaeb93ffffffffd703fffffffffffffffffffffffffb6d600fa000f002abc0028030ffffffffffffffbfbfdfffeff2484c0c0c80d11330094bf223000055555146c0000000028fc
  | 4, 13 => 0xfec4f5f5fd4ffd7ff3f4bfffffc84f0f0fc0f157fc3f4bff336dad0000aeb9000002dffc003ffffffffffffffffff6b6bffc4929ff00fff03fd543ffd7fc3fc84f5f0fd4f157fc3f4bfff3037b0e0e03b0aa803c0b40088937bffff53f6fffffd2b43ffc
  | 4, 14 => 0x6fbdffccfffdbff76bfffffebd863333334d24cccd76240d54279cdcdcdb2fb333289dbfabbb48400f0000f157fc1b4bd7332484000000090000000028000effdffddffffffff7bfffffffffffffffffffeaaabe4b6a8fc6dad0000aeb9000002dffc003
  | 4, 15 => 0x155541b495703ffedfff5fffffffff3fffffffffffaaaaaeb93ffffffffd7034929ff00fff03fd543ffd7fc3e3e05555f3cefc3c338e33cfeffffffffffffeaaabe4b6a8fcb6d600ff000fc02abc002803ce3e05555f3cefc7c73ae33dfe
  | 5, 0 => 0xfc84f0f0fc0f157fc3f4bff33fc84a0a0ac09002a824028000e3e05555f3cee828320a228fcb7deffffdb6ffffffdbdbffff0000aa0000003fd54120017002484c0c0c80d11330094bf223000000000000155541b4957034929ff00fff03fd543ffd7fc3
  | 5, 1 => 0x279cdddddb6ff333289dbfafffc84f0a0fc09157fc3f4bff03ffffffaafff93ffffffffffc30252000f0000c0003c000000c4929ff00fff03fd543ffd7fc3ffffaaaaaeb93ffffffffd703ffffaaaaaeb93ffffffffd703ffffffffffffffffffef7bffe
  | 5, 2 => 0x2694ccccc90db3332894bf2abffffafafaff9fffffffffd7cf4863030324d04880164240044279c88888a293333289dbd203ffffaaaaaeb93ffffffffd703279ccccccb2db333289dbf2abffffaaaaaeb93ffffffffd7034821111134d24000024240854
  | 5, 3 => 0xffffaaaaaeb93ffffffffd7034b7bff0ffff0ffd57fffd7fcffc84f0f0fc0f157fc3f4bff33ffffaaaaaeb93ebebfcf794024929ff00fff03fd543ffd7fc3d863333334d24cccd76240d54f3e0f5f5f3cefd7ff3ae33ffee0805555f14ed43c038433cfe
  | 5, 4 => 0x279caa888a293ff769bdbd703ffffffffffffeaaabe4b6a8fcffffffffffffeaaabe4b6a8fcf7e4f5f5fbcffd7ff3bebffffe3e05555f3cefc3c338e33cfeb79ca8a88a29377fe9bdbd703fdadfaf0febf3fffc3fffff332484000000090000000028000
  | 5, 5 => 0x1c1faaaa0c3103c3cc71cc301ffffffaafff93ffffffffffc34929ff00fff03fd543ffd7fc3db7bfffffff6ffffff6b43ffcb6d600ff000fc02abc002803c4929ff00fff03fd543ffd7fc3fed6f0fffc0fd57ffff4bff3f824055555146fc3c318413cfe
  | 5, 6 => 0xfed6aaaaac093ffffff4bd703e3e0ff55f3cefffd73ae33ffe0000505050060000000002830279ccccccb2db333289dbf2abfdadfaf0febf3fffc3fffff33d842333334424cccd76000d54fc84f0f0fc0f157fc3602bf30d860313134c24c4cd36200d54
  | 5, 7 => 0x9494003279ccccccb2db333289dbf2ab4929fa00feb03fd543ffd7f034929ff00fff03fd543ffd7fc3000000550006c00000000003cfdadfff0ffff3fffc3ffffff3279fcececb3db3b32c9dff2ab037b0f5f03f6ea803c0b400fc
  | 5, 8 => 0x6dad0000aeb9000002dffc0034929ff55fff6ffd543ffd7fffb6d600ff000fc02abc002803c4b7bff0ffff0ffd57fffd7fcf037b1f1f13f2ea803c0b408dc00000000000001414030843014929fa00feb03fd543ffd7f034929fe00ffb03fd543ffd7f83
  | 5, 9 => 0xe3e05555f3cee828320a228fc000000000000155541b495703fc84f1f1fc4f557fc3f4bff77b6d6ffffd94ffbbbbc94bfaff4929ff00fff03fd543ffd7fc3ffffaaffaebffffffffffd73f279ceecccb2dbff769bdbf7abe3e05555f3cee828320a228fc
  | 5, 10 => 0xe2c05555f14efc3c338433cfe279cccddcb2ff333289dbf2bf279c88888a293333289dbd203037b0f0f03f0ea803c0b400cc00005500514000000000028c0fc84f0f0fc0f157fc3f4bff334929ff05fff0ffd543ffd7fcf000055555146c0000000028fc
  | 5, 11 => 0xff9cececef2db77febfdbf7abb6d600ff000fc02abc002803c0000000000000000000000000fc84f0f0fc0f157fc3f4bff33fc84f0f0fc0f157fc3f4bff33fcc6f0f3fc0f557fd7f4bff3748210000249000000242400008240ff555146fffd712003ffc
  | 5, 12 => 0x6f9cfcccff2db7776bfdbffab0000111110424000000000854ebe9ff55fffeeaa8324b628fc0000000000000444412000500fbfbfffffffefffffffff7fffffedfff5fffffffff3fffffffebe0f555ffcefd7d73feb7fffe3e05555f3cefc3c338e33cfe
  | 5, 13 => 0x4800f000fc000000024002800e3fb5f5ff3fefebc3f8f73cfefffffffaffff3fffffffffff3effdffddffffffff7bffffffffc84f0f0fc0f143e83c43bc32279ccccccb2db77769bdbf7abffffffffffffffbfbfdfffeffda52fffffd46fffffff497fff
  | 5, 14 => 0xfffffffffffffffffffffffff0063030300d048801402400446c840000ac09000002d4bc003fffcfdfdffefff7ffbffbfffffc84fff0fd4f3fffc3f4bfff3ffffffffffffffffffffffffffc84f0f0fc0f113b82d4bfa33ffffffffffffffffff6b6bffc
  | 5, 15 => 0x49290000aeb0000002dfd40034929ff00fff03e9403cf53cc2001b0a0a003002800c014000000000000000001414030843014800ff00fd403fd543f497fc3ffffffffffffffffff6b6bffcf7f655fff3cffc3ebf8e3bcfefffffffffffffffffffffffff
  | 6, 0 => 0x9042003300024008940000014ffffffeefffdbffffffffffebfffffefeffbfbffffffffffbbfffffffffffffffffffffffffff9ca8a8ae29377febfdbd703141600aa000100028c00080006fbdeeccefbdbff76bffff7abfff6ffffffcffffffffebffff
  | 6, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffb7deccffcb2ff33bbc9dbf2bfebe9ff55fffefebc33cf73cfeff9cfcfcff2fa22aaa492a8b8fffffffffffffffffffffffffffffffffffffffffffef7bffefffffffffffffffffffffffff
  | 6, 2 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff4929ff00fff03fd5436b43fc0db7bffaafff03fffffffd7fc3ff9cfcfcff2fb33baaddbfabb4908fc00ff20375543fd97f83ffe4f5f5ffcffc3eb3ce3bcfe
  | 6, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffd929fff0fff63fffc3ffd7ff3ffbdfffcffffbfffebffffffbfed6fafafc0f3ffffff4bff334920f500ffc03d5543fe97fc3ffe4f5f5ffcfe82ab24a2a8fcffffeeeeefbdbbbbbedfff2ab
  | 6, 4 => 0xfed6fffffd4fffffff602bffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 801 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 801 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 801 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 801 then wireAt i else 0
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
  | 5 => 20
  | 6 => 170
  | 7 => 892
  | 8 => 524
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf6716bf1f00f0f96ec898fd5a364b0ed959b9f7c948158cb7f099fc9619557945ea75de85a9b4d29428ee4782bfce4c52334c42517b5d1bc0cfa04a30700a5b106910e7a0412ac05038f83a700069b46
  | 6, 0 => 0x5055d7dd4f5667af4f2a97d54ef58fd94ed9208a4d70f50c4d1fcded47f26d4a4655561c4572f0fd453a3b244347cc6b432417c3424d169e3e0096eb3dad71da3d4449e63d2ab8d13cbb219a3aded11238dbf67237967d7537156499358a09473373ce6f32a8b6293111a1a430b31131309bda063085d4c3303ef3ac2e7e1a3b2d3f5c962c79c4042c7210212c21d6a92b5266962a6da6b329d6479c299467ff28b9055a2738398527005a86266d1d9b24e86a2e23415dc720ce38fb20708d8e1d9c612b1d1310e8192e0ced165d42ca145410a113460cfa1120786e0ff44ca10e47d33e0b99b5e90b041b1109a55b30081621650708e142040a10a6029af427
  | 6, 1 => 0xbe901873be20813cbd9d034ebbd88afcb9cd5992b964debab80f3d94b78190aab53515ddb3d0fc8cae68dfd4a86f80e2a7ffe9aba7cd3f5ca67ddac3a2024adda1cf8953a023fae29f83a1949f147e4c9c8d88ab9bdb1f209b9fee829884ce2b97ec47909647a35894b7b85c926209a9901621ea8fe938f78fdace848edc6d968c01536a8885219f86b4123183a75826830530d6805fd7e47e2ecd737caf134f7c29caec7a9630c078ed941876b1baf0739439de6d10f6366a3f4053673226f66614fd95642d337262757d3261e2ee4b60c6abd260c44188601b9ea35fac076c5f54a00b5a7d9c7c599829f25938e51a584fe878578fa2d055a7af2b54f59ecb
  | 6, 2 => 0xfe61b354fc1ddcd1f8273badf5606d22f4fd7b97f39a72b6f1874ac7efbe72e8ee41cf92ecf4126dec24a08ceb56ed6ce9ddd4bae961ec5fe7fe4f96e71ca0d5e64602e8e4fbeba0e168327bdd7bb09ddd6b6a5edb3aceaada45e8f9d82d023bd687acfbd611ebdad53655dbd422023ad233a349d1c40c12d1645ee0d08aa122d0597536cfaa7cc5cda2ebc4cd3da889cbf3b090ca569680c6a0f4e2c4897765c248bde9bf0f03ab
  | 7, 0 => 0x122291eb1218da5a120d0f3e115fd6b310e435f110cb24df10b3a9d91090d49310711859105fae6e105286ac101631ce0ffd77280fd0eae90fc21ad20f9d2b490f682ec40f4f3f2a0f3ad1d20f00ef090e9bbe830da8d0900d8014360d3721ed0cebf57e0c7254fa0c578abe0c51f0e90c451f2e0c3bfefa0b4e86960b0c56a20ac65b250a6e173a0a11ffa609380fd409339483092260c908b20ca80877477e083b5b85077c039807783f85074f5184072f7f9a069f90bd05f4b6be05d48fe505576b580551fde50531513304efe5920469870f043c606d03ccfee4039d8bc802dd727602a5da070285c8da0176b64701520e1400ddacaa0072b2ac00173993
  | 7, 1 => 0x231f235d231151c2230fb7c522ee679722e5603922b3a1fa22776461220049b5219fd68b2116864820e5525020e0c95520daacc320cdd00120b16fa02078c91f206c5824204a2fe51f3c79491f2518ca1f23ed1d1ec5cdd51e8773b91e7de7211e77574a1e4bb9171e0615001d9db5ae1d63285b1cf51ab41cbc460c1cb7cc3f1cadccc41bd03fd31b887ddb1b5a390f1a44a1e419f6988819a3723619832d15195f3bea19352012191619d018a1d5221821f63b1815c0da17d0b1b8177f261c175808f016d9da461650fd78163115271557faf414e1804714c20e4a14a557e0149189b61467593813b00445129659da1268610c124b489e12373fbc12344f22
  | 7, 2 => 0x3416267d33fed9d133e5cd2933444f003293c93d327d376f32607e9c325fc7243245056c30f8a76830ea050630e893b330cdbf4d30cc821c30166e862fab20bf2f3605002f2ce4cc2e8bd2fe2e711c132e5e87332e51cea52e17c79a2dc2b55f2d964cd22d3c4e342cbc7aba2c89e7172c6d3d172c51623f2be875e42b6264c42b41ce8e2b03cfe62ae907422ada22932a9d14172a6230c02a5c92ff29d8b8d128c575b728a985ec2899f5ac287f38ec2878674028181b2a27d81af02792ed33278a8ea827658a0526cf67d326bde4b62690bff926668a4325e8860825b09a14254d36b0252993fe2520698c24d1ae5b247402ee23d66c01235ca74e234eb8fc
  | 7, 3 => 0x493db08448eba98648e36a4a48d96bda48d1af47487a7262485aadf048532fe64763d512471f10cd46aac11546a7880d466d6ad04637ed5d45744023453b51c8443311184424224d43c02be1434ed3474264aa9e424ae69e4238d4a841d1236f41795f664173eeaf416c2cd941484fe7412e2e314128b8584062af313ed82e5f3ea5f0a53e06d4c33da1925e3d79f0be3d6446dd3d5acb853d49fa513cb5178d3c1464d73c01a6cb3b6bad703ad32c653ac8ab9f3a6cd1d93a13611739b5888339a231d3398eef703918c5e2390698d9388af8173878e26b377d400336e9b4de3660c11a35bd43ca35b2ee4534fe19b3349f4f66348bc674347febe2343c79b9
  | 7, 4 => 0x5c4607b05c09abb45bf685265bd7019d5bc1c96e5b5bdba75ab41cee5a9e3d9259a76ea15991bd9f598ee9f9585f81d55801c42a57f23d1557b36da4577cac4657070c4f56b5173b569aa0ae56831ecf566cd1dc55cf124055a56d075540c7ae54ab2a7e544eb8ef53f4d42853d69f4a536a91e2532dee8451b27c0b51664bac515f6346511c35dd50f6596350216f3b4fe2b4ad4f9dc3754f9572af4f85a9594f7997d74f794c924f3dc68f4f29e0d14f099e364e8f5bf94e3f58294e04f6154da79e4e4ce3b64c4bf172314bd606374bc22b444bb054c54b0369744ad8304c4a797b8f4a1cc89e49dd75b74982a83a495f0b0c495a9597494dc8ea494aa0a1
  | 7, 5 => 0x6d0f56f16caaddd26c3342826bfb4b7e6b7f01cc6b606f4e6af5956d6af397156a77f3216a7398016a5d6d8d6a40c5b769d17f0b69aae2a56920dddf68ef120d6810395f67bc2ba96770f19467690736670e1cb866afd555668d86cd667c5d7c666906cc662772626623482a66076d5265a550f96526cf0a64e7d4c5645d12ab641f14036412283563e0daa363794d07630f399962ccf2c46261d50e625000bf6219265d61c4ca09617c70066107235260b4ef9f5fc444005fbe7b1f5f76212f5f24a6265f16acb45f0aed525ef28c9d5ee1b02f5ec9c80b5ec9502f5ea905645e7a70745e5e75555dbf7c615d85382e5d2738d75d2251fb5cc5c2d85c6f0635
  | 7, 6 => 0x83ecc9d683d55b4e83b5fb2483b3d1098338b34d82f8317e82bdd06b82af60f182a18ab28159c9f08114bdd581123de180b0623380761e00800163fe7fa2c0f47f98ff3b7f7740317f34ac6f7f1ebabe7f16c98d7f03fa247e1f40d17e09bf007dbea5f77dbaa2b47d65015a7c35fc257b4e07a07b1569587ae5581c7aa2a3257a53602b7a4dbe1a798b8680794846d77947844078d5104f78804a33787729be7843119677848f7c76d780d676d5b56a7542fefd742aaa0b73f21ba5736e5d067265fc2772562a0c7231d3ce722f1a60718fe5f47186a607710157bd70ff8aad70e818fb70988420709007b36f7b38ca6e42b5b36def1a866d3548756d25bd34
  | 7, 7 => 0x90a7af9c9085ce4d9004c8ca8ff5f0b18ff1716e8faa386b8f9cdb348f4736618f297f5a8f0d1f5a8ed7b53c8ec5d16a8e51afca8e24fbd48e1bccad8e1b7a948da15e9c8d44168d8d31ab898cd699228c5bbf9f8bd1c24b8bb8ea5b8ba885288b4cafeb8b41cc588b41456d8aa6c8a88a89fb078a6c67b38a5080b98a4cadd08a11c34589aeb17089a81592899abba3899439818985c13e896d434e8959ec9e89260e28890870db88f3d1a288bfa949882df26788100a5d87e6404787aacd868739ef8786974204868e90528680de1385ab29b38561294c8550838c85325e86847a429d84634d44846045eb842f58ea842f35f4842ce8478422344c8418d0d1
  | 7, 8 => 0xa317f3aca249654ba20951b7a16d477ca14e09a6a144e972a13bc272a11191f4a0d8e4b1a0b45952a0ab992ea0aa0458a090fe0ba00a0aa49fb086a49fa729839f73db939f6208409f4083149ef5ef599ee8402f9e9ddfd89e3937269dede79d9dbd96649d8adec59d693aad9d56dcac9d4cdf899d2c109c9d1829b39cb6c4159c542b6c9c115c8e9befbcf09b6fb6219b680f909add7a5d9abd2e659a9a9c9d9a5a1d339a53094c9a3a2cdd99b77c19999572f698d5e95c97acbdb1971b8fdd96657f09965f42d896150724960e62e595ac9039956f33f7940b350f940676a0937bc7e491a1805b9181ceca913362cd912d4e199117501e9113a2ba90c31ddf
  | 7, 9 => 0xb89c9b0fb883a0bab7ae08a2b7a1f54db789a7bfb777c4cfb7599c14b70544a2b6223002b5f12616b5cf45d4b5ae34cbb5a40fa5b590f1f0b40281c5b398956eb363f10bb2de4f3db2bc8906b2ab3aa7b2a1d77eb1d6f7a8b17be717b0471829b03607c1af18598aaec2a81dae996afaae532b4aae42d19aae322b3fae27a039acc838f7ac72f642ac52b293ac3f656fabfe9dd5ab658904aa7b3ef3aa1f6845a98fd9d3a9873909a95aa311a9430d46a8d35f4ba84df81ca8338574a7d3d57ba7ac2d15a7a52599a7776998a76d6ab2a76b286fa74de5aaa728b084a71f529ca60b2c13a5d2feb3a5b70c88a53e5d47a4d55030a4a9a228a3f4557ba378b4b9
  | 7, 10 => 0xcadb7e9fca9d12e7ca00c76cc994b0ecc91f10f5c87bc2d7c86f33eac8677298c8024131c7bf2e41c7a5d554c76058dbc75748cac6fd3ed7c6ebced0c65511a7c61e73d1c463f80ac45d49c2c45af3f8c439c78cc412c2bac3d239f0c3a53f24c30144a4c3013315c2e1893ec2ac48e6c2a5a972c2938dd3c2589c56c251f13ec244f79fc22a08b0c1e6d52bc1a029c6c155e733c1498822c11c134cc0e62d03c07bc497c047c27ec03691f8bff84702bfee87bcbf9f569dbf6134c6bf08a825be8be309bdbbc94abd7b3ee4bd68541abd343ab3bd0f724abce877c6bca947c7bbfe3380bb1884c3baf17080b994f16eb966b376b96599f6b9388b3db8e1ccfe
  | 7, 11 => 0xdc2439d2dc1e7956dbef145fdbdf2e83dbb49797db640746db38df51db126aabdb125583daf1cd85dad63e3adac79d07da600f6bda208f12d9bf8822d939cb3bd90dbaecd8cbf086d8c02ba6d8b3a6c1d82c5dfdd825779ad7d4ee3dd7cd678fd7c9d0fdd7afbafdd7244ef1d6ddb4c2d69e9c4fd6751751d63718a9d633f60ad621e117d5e7c505d566688fd4a41cafd4a27a0dd4a25d6ad46a395dd45cea96d41b568dd409145fd3e62795d3dcceafd3a750bdd39c51fed2053240d202a09cd1d9204fd1adceddd13bc578d124e644d10a9143d02833bacff31f13cfb91ec9cf304b41cefc612cce860bb7ce21b05ace143b7dcdd59e19cd679067ccf611f9
  | 7, 12 => 0xeea400fdede14a1aeda63b9ded755617ed489653ed438186ed046031ece553b0ec95637bec3446d8ebcdba36eba38b26eb870020eb7388ebeb693e5beb5b6847eb31f22aeab87239ea86bbddea530b0ce9fb0face92f5526e8ff6100e7ce666ee668c321e619fd63e6054f28e567925ae54a75b3e51f57ffe4cb9d88e489a12de471bdbae45009ede43e99c8e42b15fce3d9d697e3d1af63e3bbf1cfe3756059e316bd54e30f56ece2b088c6e2a5312be24d3f82e17f25fde123dac1e11b01c6e0f0d7fce0c069efe02ea024e01c9ac7dfd17d5fdf7e4a35df5e8ecfdf358e02df12aa53de495e59de096a95dda7b50cdd777b33dc9b34e1dc8ee90edc3ecb7b
  | 7, 13 => 0xffd52eb8ff8e117aff6babe3ff49b02ffefc7330fed01455fd9c6aa0fd5d2f32fd3b8b21fcef2995fc2ab10dfbfce332fbc218b3fba17b77fb8547f4fb762a92fb71f144fb48ea22fb1d43cffaff9335faab7d3ffaa06856fa0434e2f9dc8960f9bce6f2f9a492cff95093e6f900f0f7f870220ef83e27e8f7ea53a7f6d70d67f6bc1152f6a6a6fdf65f52daf59009adf55246cef4f61812f4d3bca8f4c76597f4a87c20f494a606f43eadc1f3834c36f35e7998f31cbe89f2c866d9f29ddfbef28e22a6f24d3e18f16413b5f0f52b22f0efa983f0eb88a8f0af8180f0771b39f024e4b7ef5a62ccef3c85c6ef20aaee
  | 8, 0 => 0x1cca14431c4f9d401b5611741aea0a4d1a3c9bce19cec221191da0511795e89717483212165c071915d593211526407d151fd8b113d5d67113753dcd13741cbf12dcf80212afea6012859ef011f56dd8113370611046f5440fc3b1df0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0dcb36fc0c773f860c0d30c80bfe0a830b907baf0a944c7d0a7c280e0a7084620a39349c09d68ccf09cffd8209b19a3508f35af2089092cb084ce4640833f081082f42f207d6e69c07c4f17b074f5184069910f8068a02260611f02b05c70dc8053879fc04f8aa7204d926380455b2390449746d02c61e3b02364b0c01dbcf08011ae94c00e490f200e34df100ddf2a3
  | 8, 1 => 0x3c5a87423b833cf43b7a38d33ab903833a93fdb63a909cad39b5888338e13390378e462f375cae6736b8da2f3681c020367490733665029135758c3a353ad8eb351a71ab34fa3e95343d60ba32f7a62632ebe7773211bcff31e4c1ee31cd2cc2316d48f42f0cf3a02efd20052efa42272e8161812e4d59812dc2dfc42dbc729b2d85324f2d616a342ccb26342c1b908a2c15bd4a2c07c3d52b6edaf12a709c1529cf964b29c14690299e18fb298a64c928d33cda28c93b4a281f543527b71d742651bd6225b09a14254a64ef24ebbc02247c3e7f2406283b23d66c0123ba19b02337f35b22a83ace227957f721b1134020fe59dd209f67771f3737ef1e6c691a
  | 8, 2 => 0x5b9300ff5b642e405b03cc9f5ab837c45a9e160e5a85d80d59e10fc759140b1a586cdc5d5843cc14582c6ced57071c3856cab36256b3b5c655ca6f1f547a381d53f686ff53f2a6e153af9a6d53a138d5536d36bc5288adbf51e8ca485146eedb4fd5168d4f47666b4f402cf04d654bd94d1f0d0a4b8bd0864979bcf2487a726248729a8747b97a1f4732c7a14719203d4674aa7a46710d2044bce07c44a1f91243ef3faf43ce3f714328eb0142a96605429c681a426ce24241bedf3841a5e61041579f7d41270551404f1c0b404bf199403c12c63f4c73e93f3c68383f2081f13ef803273eeef4383dd5d1c13d79f0be3d64d1663d4653de3cecc7523cc69ad7
  | 8, 3 => 0x76f5200b769239d87583527675799391744b2fc67404923073f5bfea73d84285737eae2a72973ea3723112c2722f1a6071df6540716e180b712eded37124643070c409cc709f29e0706ee5426ff842d26fefbffa6fdeeb236f7703606db13d6a6d9071996d097f346c7230226c6fb5386be59fe46ba28d866aa61561696c7d4d68cac957687be4eb670c27f96673a3f3658d4dec653f8376650d018564fe0ced64ea79b164551b28640b0b2163e0daa36379968f632cf89862e4a824629d57ab623d59bb615fcb71611f4c9560e2837260c7cc87606bdc575f0aed525f0070025efc72495e6fdd7c5df356535d9313835d2251fb5c4f4d0e5c0969285bc11720
  | 8, 4 => 0x9bab54569a2e810c99e605dd9980045f972cc7c896d0746a95a5e40294964da393ed392e92e0a5cc92b76c1d9222e77090bdf75290a7af9c8f50254b8e6174548e53f6198dbb17a38d4cfa1f8cf5db518c564a1f8bfe1f158bf9ac1f8a80765f87d44ae6878bfb77873e452386ca8c4985e9baae8533b15684c7ef06847d64f584515c628418d0d182bdd06b825ef9ea8162dfe380f86743805cdfa1800163fe7fe33ba27fd0a08c7f3218677eb1fcf27df89e587ddf8e827d8efbe07d7af2fe7cd1c3137c5b23ec7c5139427c35fc257ba151157b9511f57b71e4607b42f7367b34b1e67b0689127a7d51517a73dcc5789c2ad678684b4e77cb5356777bd8b3
  | 8, 5 => 0xbeaa9bedbe46a967be137c31bd343ab3bcb2b5c1bca839f7bbec2fc5bbe65413ba84f501b8d96746b883a0bab6b9fdb8b6074455b54ee1f2b4bc9425b398956eb31d631cb2f317fab2b08fa7b288bb04b1c03c6db07cfb78afb0ccd5af18598aaec60e88ae42d19aadba9d43ad5b52d7ad2b887fac36fad4ac03c689ab658904ab24231eaa913bfaaa8f5ebaaa179779aa0ea173a9dcb0daa9873909a9167427a87d0737a85be6eea854886da8249728a7d6ccb2a7b45779a7149313a570bcdca4219285a3bc95ada31aba40a1f93924a11191f4a0996627a08a9f8f9fb759849f9d36f59f796eda9f1e214a9ea809f79e2ebeaa9d99e6009cc2dcc39c2db848
  | 8, 6 => 0xd7a55292d70629ebd6d9413cd5a17579d56e1b5dd5615f69d544fd3ed4555e61d3770f2dd3360f72d2ffd68cd2ef6187d2e7ae7fd2cc32a8d292fa8ed170931fd12c9509d0a58c92d037d80ccfe18f39cfa4eee7cf2bfc21ce8acdcdcd94c6eecd087d4bccf611f9cbf8a2e1cbc2a3a1cb56f0a8cb4cccc0caff024acacc134fca247a61c8d4d1d4c88e04d1c7b2b977c749d4ecc6961c3bc665ab70c65c11b6c5af4d4cc56e85b2c4fea445c439c78cc401c7bcc3fbbc62c3b2d527c319c056c30c1d85c2f82f95c28895cfc2838668c25b793ec24ca125c1c961a3c1a17268c1905420c11ea7c2c0b1d38bbf932072bf203be4bee9bc69bed389eebeb27013
  | 8, 7 => 0xfa15893bf98822def9305a69f83aaf27f6b1a46cf6318ff3f6288c93f5c820e0f54c801ef50052a3f4ea3e47f4d53b27f3f7ad9df3b5d1abf3481209f2d2750bf2becd6af2721ab8f2355aabf110d2ecf0cb414af0ca0198efbf048eefa70086ef20aaeeedd61869ed560f72ed4cb68ced407379eb693e5beb387d72eada512aea52f08fe9b0e5b2e8a0331ee7919837e7484ecae6c5ad87e682d354e6593239e5df0074e5b9d19ce4f1973be4c3df4fe4491768e2b31bb3e2699555e1daa23be18cd7c5e11b01c6e052c65fdf752a01dec9a6b6ddcd7784dd4e61d9dcae7700dbe4cf51db22e5a3dac79d07da40aaa2da3e4308d9ce1a0cd8a178c2d85ec19b
  | 8, 8 => 0xff4ee851fdf36a02fdcbb131fdae81a5fbb07c3ffb7f6cb6fb443382fb10db2cfaea3f8cfad91c3efa8ae9a3fa551912
  | 9, 0 => 0xfbb07c3ff98822decd087d4bb2f317faaa179779a31aba409222e7707b9511f5586cdc5d3f2081f1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xe620284180001144208080000080203d44050830084318809800000001040610c6202600000004010100000020808000001040728842026010865101300000000208080114410808000000820200000041010000002080800000104079880a106000000004101
  | 6, 0 => 0x2288410100000000004000018820000000000010000020080800000104040000080202006310120000000020808000000000400c2182404000000000300000000008000000000c00c21824040000004101000000208080000010404008a20840400000401010032880900000d815480000ca20240000000401010000002080801843048080000000002000000410100000000008018430480800000000020065101200
  | 6, 1 => 0x328809000000000000400c62024000065101200002302a900000000000040000080202004050820000318809000000010040400c218240400001141020000002080800000000040000000002000000000200000000008000010040400000082020000000003000000000080194404800000000000200360552000000000000801843048080000080202000000000100308609010000000000400000000020000000000
  | 6, 2 => 0x208080000100404008a2104040000004101003288090000000010404000000000200000000010000020080801944048000000008202000010c102ea20284180001144208080000008202006310120000000020808018c40480000000000020065101200002028410000194404800000008020200000041010031880900000000000040000000002000004010100318809000000000000400c62024000000000001
  | 6, 3 => 0x200808000001040400000000060026055200001b02a900000000104040000000002004510420200000020808018c4048000000008202000004010100000020808000010040400000000020063101200003086090100000000004006c880404000000410100000020808000000000400002282040000000001000000208080118154800008222840400610c1202001b22010100098154800008a2104040000114102
  | 6, 4 => 0x8000001040400000082020026055200000000000080108404800000018820000000041010032880900000000104040000000002000010c10200308609010000001040400ca20240000631012000000002080800000104040000080202000000410100318809000010840480000000082020000000001003188090000184304808008a2104040000000001e6202841800000001040400c21824040000000001
  | 6, 5 => 0xc6202400006510120000000020808011815480000c2182404004111420200228841010000010040400000802020045104202
  | 7, 0 => 0x10000005840000c620240000000121000000000000800000000040000000002000000000100000010800000001840000002082000000000000000000508100000050400000001c2000000000001000004208000000404400000010820000000c4100000000000000000410408000018020000000000020000000001000003044080000000004000010810200000000008000000000000002082000000101100
  | 7, 1 => 0x20080800000484080000000002000010810000000840810000002840000000000000000000001000000b0810000000000400002102040000000003000000b08100000000000000000000200000c1102000000000080000100404000000000000000000010000000001800000000040000000002000000e10000000010800018c40480000002022000000006102000000000080000300400000000000200000c1102
  | 7, 2 => 0x18000000000400c62024000000000001000008208000000000004000000c2040000000001000004208000000018400000000000200001141020020284100000000000040000014200000000000200000000018000000000800000000020000000001000000908100000000004000002c200000010810200000608810000000000000000000000000000001000000000000000000004000001c2040000000000
  | 7, 3 => 0x8000000000400000042040000006102000008088000000410400000001c204000000000000000000008000000000400000000000000114102000000a08000000000000000000000200610c1202000000000080000000004000022820400651012000000080880000002104000000228204000000000200000820810000000000c000020820000610c1202000000000080000058408000000c2040000055100
  | 7, 4 => 0x84081000003044080000000002000010c1020000005080000000000040000000002000000000200000000008000003840800000000060000000002002302a900000003104000000000002000010110000000000000000000000000000000000000002100000000b080000000000040000080202000000000200000030800000000000c000000000400000c11020000000000800000000080000210200000010c102
  | 7, 5 => 0x18000000000c00000000000000000001000000a080000000084080000000004000000000100000070810000000000400000000020000012102000000000080000000008000000000400000000000000000000800000084000000000000000000000100000050800000000000000000000060000000000000000b080000000000080000000002000000610200000840800000000000c00000242000000016100
  | 7, 6 => 0x6208000000000008000002420000000000000000082081000000000040000000002000010410200000030810000000000c0000228204000000000100000000010000000000400000000000000000000000000000080000000004000000c20400001041000000082081000000000040000228204000000000000000000008000043040800ca2024000000000002000006088100000300400000001c2000000000001
  | 7, 7 => 0x608810000005840000000142040000040101000000b08000000000008000000000200000c010000000000008000000000800ca202400000000000100000000008000040040800002082000000000002000000000080000058400000000000400001081020000000000800001004040000000000000000000300000000010000000000c00002102040000108102000006088100000048408000002c2000000000001
  | 7, 8 => 0x800001004040000024204000000000100000808800000031040000002102000000006102000000000180000000008000001c200000000000200318809000000042040000000000020000000001000008a0810000000000400000000040000000001000000000180000000004000020820000000000010000000000800000000000000000002000000610000000050800000042040800000000020000000001
  | 7, 9 => 0x840810000001840800001082000000000002000000b081000000284000000188200000000000100000000008000003840000000000020000000001000000000180000420400000001c200000000210000000000018000000000400c21824040065101200000000a0800000000000c0000200204000000e1020000000000800d910080800000000000000006100000000000080000000004000000000400000c0100
  | 7, 10 => 0x6088100000420408000000000000001041000000000000800000000000000210200000000000300000860810000003840800000000020000000003000000000080000000000000018020000000c4100000000b0800000000000800000000000000000003000000000080000000004000000000200000161020000000000800000000000000000002000001210200000000000000000000800000802040000000001
  | 7, 11 => 0x1840000000802040000000002000000000080000038400000020820400000021020000000001000000000080000000002000000000300000000008000015440000001802000000104102000000000080000000000000000000400000c0100000000000080000038400000000000000000000030000000000800004204000000210200000000000300000030800000000000400000042040000108102
  | 7, 12 => 0x18000000000800c2182404006310120000000050810000000000400000000020000000001000000908000000450408000010820000001001020000001080000000000040000024204000000000100000070800000000000400c62024000000000000000000000080000430408000020820400000000010000000001800004504080000000002000000410100000000008000004840000000282000000000002
  | 7, 13 => 0x82081000000184000000000004000000a10200000030800000000000400000000040000002100000000000080000028408000000000000000000010000000000800000484080000000000000010810200000820800000001840000000000040000084100000000000100000050400000000000200000401020000000000800004104000000188200000000000200000050810000040440000002082040000108100
  | 7, 14 => 0x9080000000000000000000000000008410000000000008000000000800000000060000000001000000000080000000004000001c2000063101200000000000000000400408000000c2000000000001000000000080000038400000001420000451082020000001081000000484000000000002000000e1000000000000800000000040000000000000000000300000090810000040040800000000000000000002
  | 7, 15 => 0x1000000000000000000002000000000100000050800000000000000000000040000000001003288090000000058408000000000600000000030000000000800000000040000200204000000000200000070800000000000400000000060000000002000008408000000300400000020820400000000010000002080800000000000000000002000000000300000860810000000000000000082020000000001
  | 7, 16 => 0xb080000000284080000000002000000e1000000000000800000000040000000006000001210000000420800000000000c000000000000631012000000000000800000504000000000000000000000100000608810000000000400002102040000000002000004208000000000000000001c204000000000000000000008000000000400002082040000000001000002008080000048400000002c2040000000000
  | 7, 17 => 0x800004104000000000002000000410100000000008000005040000000042040000000000000000000100000430408000020220000001041000000000000800000000080000210204000000000100000000008000000000400002282040000000003000000000000000100408000000c200000000a1020000003081000003004000000000000000000000100000000008000000000800002282040000000002
  | 7, 18 => 0x18000000000400000242000000108102000000000100000000000000000000400000401020031880900000000000000000000004000000000200000800810000000000400c218240400000000020000082081000000484000000000000000000000100000000008000010040400002022000000104102003086090100000304408000002c2000000000001000000000080000100408000001c200000000e102
  | 7, 19 => 0x9080000000000000000004204000000a10200000820810000002840800000000000065101200000000000100000038400000000000200001011000000000001000004104000000208200000000000200000000008000004840000000242040000000002000000508000000058408000000420400001041000000003080000000000000000004200000000000100000000000000000000800000000020045104202
  | 7, 20 => 0x800000484080000000006000000000200000000008000000840800000000040000000001000000108000000000004000000000000000c41000000000001800000000000000080204000000410100000000008000041040800000000060000000001000000000000000000000000021820400001081000000009081000000000040000080202000000000100000000018019440480000000000020000101100
  | 7, 21 => 0x80000410408000020820000000141000000000001801944048000000000002000001610000000000000000031040000001882000000000001000008208100000420400000000000400000000020000009081000004004080000000002000000a1000000000000000000000000000208200000010c1020000000000800981548000000000002000010810200000090800000000000400001882000000000001
  | 7, 22 => 0x4000000000200001001020000009080000003104000000000002000000000100000840800000000000c0000208204000000e10200000000008000000000400000000020000000001000000000080000000004000021020400000000010000000001800000184080000000002000000000300000840810000010040400000000020000006102000000508100000000008000002c2040000000000
  | 7, 23 => 0x8088000000000000000001c20400000000030000000000800000000000000000004000000000000000820800000010040800002002040000000000000008208000000058400000008020400000000010000000000800004204000000000002000000000100000600800000000000400002082000000114102000000000000000028408000000000400000c410000000820800000042040800001822040000006102
  | 7, 24 => 0x800810000041040000000142040000006100000000b081000000000000000000002000001210200000000018000000000800002282040000000001000000000000000000004000001c200000000000200000840800018430480800000242040000016102000008408000000000004000000000400000000010000000000800003044080000000002000001610200000000008000000000400000000060000000000
  | 7, 25 => 0x8208000000000004000001c204000001610200000840810000000000000000802020036055200000000000100000000000000000000200610c120200000000008000000000c00000000040000000000000002008100000000008000001c20000001041020000060080000004044000000000002000000000100000000008000000000400002102000000055100000006008000000048408000000c2000000000000
  | 7, 26 => 0x800000484080000000002000010410200000000008000003840800002102000000000001000000508000000000004000000000200000141000000005080000000484080000000004000010110000000420800000000000c00000000020000108100000000908100000430408000008020400000000000000000000000000184080000014200000004010100000860810000000000400002102000000000002
  | 7, 27 => 0x9080000000000040000000000000000000300000050800000000000c00000000020000000002000000000180000000000000000000200651012000000082080000000000080000000006000000000000000000008000000000000000042000000040102000000508100000048408000002c204000000000100000000018000000000c000008020200000c1102
  | 8, 0 => 0x800000000080000000002000010010200000010810000000000c00000000000000000003000000000000000000008000000000400000000020000000001000000000080000000000000000000000000070800000002840000000000000000104102000000000000000000008000000000400000000010000000001000000000040000000004000000000100000090810000000000000000000000000006100
  | 8, 1 => 0x5840000000000020000000000000000a0800000000000400000000020000000002000008408100000000004000000000000000000020000084081000000000040000000000000001610200000000000000000000400000000020000000002000000000100000410408000000000000000000020000000000000000000000000000000000000e10000000000010000005840000000000040000012102
  | 8, 2 => 0x1000004004080000210204000000000000000000010000000000400000000020000012100000000000080000038400000000000200000000000000000000800000000040000000000000000000200000860810000000000800000242000000000000000006088100000018400000000000400000000020000000001000000000040000000002000000000100000200810000002840800000000000000000000
  | 8, 3 => 0x80000000002000000000100000030800000000000400000000000000002102000000000100000000000000000420400001081000000000000000000584080000000000000000000000000000000000000000000000000040000000000000000000000000450408000000000200000000000000084080000004204000000000004000000000200000000008000000000000000000040000000000
  | 8, 4 => 0x90800000000000800000000040000006102000000000100000000008000000000000000000010000020081000000000080000000004000000000000000600800000000000c00000000020000000002000000000080000000008000001c20000000000020000060080000000000040000000002000000000200000000000000041040800000000000000000000000000a0800000000000800000000040000104102
  | 8, 5 => 0x80880000000184000000000002000010810200000608810000000000800002002040000104100000000000000000038408000000000000000000020000000000800004104000000000000000000a100000000000080000050400000000000200000000000000000000800000184080000000002000000e1000000084081000000284080000000002000000000100000050810000001840000000000000000000002
  | 8, 6 => 0x8000000000000000142000000000000000000108000000000000000002c2040000000000000000a0800000000000800000000040000000000000000000000000008400000002c204000000000200000000008000000000c000001c2000000000000000000000080000000000000000000000000121000000000000000000000080000202200000000000000000000010000000000000002002040000000002
  | 8, 7 => 0x908100000000008000000000000000061020000000001000004204000000000004000000000000000000008000010040800000000020000000000000006008000000008408000000000200000000010000000000000000000080000080204000001210000000000010000000000000000000020000000003000000000000000404400000000000200000000010000000000800000000040000000000000000a100
  | 8, 8 => 0x80000000004000010410200000000010000003840800000000020000000000000000000100000048400000002c200000000000200000000000000000000000001822040000000002000000b08000000000008000000420400000000020000000000800000000000000000002000000000000000070810000000000000000000040000000001000000b0810000000000400000000000000104102
  | 8, 9 => 0x82080000000000080000024204000000000000000840800000000000000000000040000100102000000000100000000008000001420400000000000000001080000000000080000000002000000000000000000008000000000800000000000000000001000000000000000000004000000000200000000010000005081000000000080000000004000000000000000000010000030040000000000020000000000
  | 8, 10 => 0x20081000000000040000000002000000000200000608810000003840800000000000000000001000000b08100000300400000002c20000000021000000000000000000384080000000004000000000100000030810000000000400000000000000006102000000000000000000004000020220000000000020000000001000004004080000000004000000000200000000000000005840800000aa2000000000002
  | 8, 11 => 0x184000000000000000000000000000420800000000000000000000020000006100000000000080000000008000000000000000000010000020081000000000040000000000000000000200000820800000000000000000000040000000002000000000000000310400000000000600000000000000000000000000000080000210200000000000000000000000000030440800000142000000000000
  | 8, 12 => 0x800000000000000024204000000000200000000008000000000000000242040000000000000008408100000000008000000000400000000000000007080000000000000000202200000000000000000000008000000000400000000040000000000000000000080000000004000002c200000000e1000000000000800000000080000000002000000000200000000000000030040000002082000000108100
  | 8, 13 => 0xa0800000000000000000000000000000002000000908100000410400000002820000000000010000000001000000000000000000002000000000000000000008000000000800000000000000000001000000000100000000004000000000000000c0100000000a08000000028400000021020000000000020000000001000000000000000000004000000000000000000008000000840000000000000000000000
  | 8, 14 => 0x40000210204000000610200000010810000000000000000000040000104100000000000100000028400000002c20000000c1102000000000080000048400000001c204000000210000000000000000000000800000242000000000000000000000080000000008000000000400000061020000000000000000284080000000000000010110000000030800000000000000000000000000000002
  | 8, 15 => 0x1000000000080000000002000000000100000050800000041040000000000000000000000000000000100000000008000000000200000000000000000000000000000000000000004000000210000000000010000000000000000000040000000000000000000080000000008000000000200000c11020000000001000000000000000208204000000e10200000000010000000000800002022000000000002
  | 8, 16 => 0x1000000000080000000004000000a1020000000001000000584000000000000000010110000000000008000000000800000000040000000001
  | 9, 0 => 0x2000000000100000000008000000000000000000020000000000000000000000000000000000000000000000000010000000000800000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_208 : ∀ i, 208 ≤ i → i < 211 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 211 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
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
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1104 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1117 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672))) (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))))) (range_split (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))))))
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
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2590 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 2576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2590 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624)))))) (range_split (range_split (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784)))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))))) (range_split (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))) (range_split (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520))) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 (range_split z7_1584 z7_1600))))) (range_split (range_split (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 (range_split z7_1664 z7_1680))) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 (range_split z7_1744 z7_1760)))) (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840))) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 (range_split z7_1904 z7_1920)))))) (range_split (range_split (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))) (range_split (range_split z7_2016 z7_2032) (range_split z7_2048 (range_split z7_2064 z7_2080)))) (range_split (range_split (range_split z7_2096 z7_2112) (range_split z7_2128 (range_split z7_2144 z7_2160))) (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))))) (range_split (range_split (range_split (range_split z7_2256 z7_2272) (range_split z7_2288 (range_split z7_2304 z7_2320))) (range_split (range_split z7_2336 z7_2352) (range_split z7_2368 (range_split z7_2384 z7_2400)))) (range_split (range_split (range_split z7_2416 z7_2432) (range_split z7_2448 (range_split z7_2464 z7_2480))) (range_split (range_split z7_2496 (range_split z7_2512 z7_2528)) (range_split z7_2544 (range_split z7_2560 z7_2576))))))))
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
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1049 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 1040 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1049 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))) (range_split (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))) (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960)) (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 52 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 52 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282359378416424982047975314007523328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [14, 10]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109644__k11_aux

theorem PEqualNP.Outside.V_meta_109644__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359378416424982047975314007523328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359378416424982047975314007523328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109644__k11_aux.upper, PEqualNP.Outside.V_meta_109644__k11_aux.lower⟩
