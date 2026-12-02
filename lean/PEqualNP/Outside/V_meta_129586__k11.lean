import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129586__k11_aux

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
def goal_22 : Nat := 0x303c3c30303c3c30303c3c30303c3c30303c3c30303c3c30303c3c30303c3c3
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x3030303c3c3c3c303030303c3c3c3c303030303c3c3c3c303030303c3c3c3c3
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xababc3c3ababc3c3ababc3c3ababc3c3ababc3c3ababc3c3ababc3c3ababc3c3
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa3a3a3a3c3c3c3c3a3a3a3a3c3c3c3c3a3a3a3a3c3c3c3c3a3a3a3a3c3c3c3c3
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x30303030303c3c3030303030303c3c3030303030303c3c3030303030303c3c3
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xababa3a3ababc3c3ababa3a3ababc3c3ababa3a3ababc3c3ababa3a3ababc3c3
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff03f303ff03c3c3ff03f303ff03c3c3ff03f303ff03c3c3ff03f303ff03c3c3
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffabf3a3ffabc3c3ffabf3a3ffabc3c3ffabf3a3ffabc3c3ffabf3a3ffabc3c3
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (2, 6), (4, 6), (22, 6), (18, 16), (20, 16)]
def r1sG : List Nat := [2, 4, 2, 4, 22, 18, 20]
def r2sG : List Nat := [0, 0, 6, 6, 6, 16, 16]
def mpG : Nat := 0x7f
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee46287e8ce118cf1ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2ad00000a000a154000220022050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x669b84d326883
  | 4, 0, 0 => 0x993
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
  | 0, 0 => 0x7d0b5c1aa5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf803980e63
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_38 : Lower dom_38 roots_38 goal_38 5 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22

namespace S_23
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (3, 1), (5, 1), (2, 6), (3, 7), (3, 19), (4, 6), (5, 7), (5, 21), (22, 6), (18, 16), (20, 16), (18, 19), (20, 21), (22, 23)]
def r1sG : List Nat := [2, 4, 3, 5, 2, 3, 3, 4, 5, 5, 22, 18, 20, 18, 20, 22]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 19, 6, 7, 21, 6, 16, 16, 19, 21, 23]
def mpG : Nat := 0xffff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 8
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaaabb7fe8c38632f785844d076e506364ba2125c17eb0134160259fc13e0678d
  | 5, 0 => 0xbe8db99a9907ccfb8a1670c089d416e16de027f764332150435130c2155da402
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00fcc000c0f000f0aa00ffcc00ccaa00aa0f000f0000ff
  | 0, 1 => 0xf00000fc00cc330033fc0000ff00cccc0000ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x8d5248534482c14b5324a5924876245340432104
  | 5, 0, 0 => 0x87532585321508321485e325853205a85325053204853625
  | 6, 0, 0 => 0x85324
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff8400d78a03ffac75036c287503ff
  | 0, 1 => 0xd400fc75538afc00fc75ac00fc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7f085b0c7b0e7ffa5f0e36c384f05bf
  | 0, 1 => 0xc200e7f05a0fe240fff0a040fa40
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 8
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb95ffa1d7d361aab98739f570738e5f5885da27425b3f9f1789ee8b11c09a29
  | 5, 0 => 0xfe4b2921b98739f5b9049c2f87f6a35c71cc08d46874ab80521f5dd51475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100841000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3fa4
  | 5, 0 => 0xffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (3, 1), (5, 1), (2, 6), (3, 7), (4, 6), (5, 7), (5, 37), (38, 6), (34, 32), (36, 32), (35, 33), (35, 39), (36, 37), (38, 39)]
def r1sG : List Nat := [2, 4, 3, 5, 2, 3, 4, 5, 5, 38, 34, 36, 35, 35, 36, 38]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 6, 7, 37, 6, 32, 32, 33, 39, 37, 39]
def mpG : Nat := 0xffff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 19
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfad95aa6eaf54d3ae7213d63d8a9a924c7fb9ddebcff9b00bb4da4f5aa1ca37587ebf7b47ea6ce1f791be4ff70a0ee8d6fd3505d6ec2c0b36d592d156a0cfd4b480b2d21378479d71e5b4ca9
  | 5, 0 => 0xc4a547d2bac9b47cba6e77ceb6f5a4a5a7717904a7119739a58940fe92bf07eb708f5669661cc8033e9727f5385d57c42b3eec7d
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaf000000af0f000000ffaa000000ff00000000fffc00000000f0000000f0cc000000ccaa000000aa
  | 0, 1 => 0xff0000000f0f0000000ffc000000cc00000000f03300000033fc000000fcc0000000c0ff00000000
  | 0, 2 => 0xff000000f0f000000000ff000000cccc00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x9c82047840e468a40488a004404ee4788204081c444344041040c4408254101644429204408274104064104a44188204
  | 4, 0, 1 => 0x9040e41480b44016e4
  | 5, 0, 0 => 0x810520500a41022142081408081c88148205020405a4502081502081cb3408205408205a80410111020c00a8104045
  | 6, 0, 0 => 0x408204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x35bd35ff31ff01fffe00cbcab63531ac
  | 0, 1 => 0xfe353435fe3501ca49caffff8200fe00
  | 0, 2 => 0xffcaca00fe35b600
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfdaf1efff3ff02ffe100e3f0a2f0f1ac
  | 0, 1 => 0xfd0f1c0fe3f002f05d0fe3f0a2f0fd00
  | 0, 2 => 0xfff0e100fff0a000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 4 => 19
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6d857b6f30447dfeb2e697ee3203a73df3f491adb6b3943cb872bd7b96977bfb2a037c2aecc27eb9ee81a7f7aa5cb2f76e5fe7b630cbc93438c1682366dab3b2f121f7f222e0d12192ff349
  | 5, 0 => 0xb2f4a1b5a25e47989b5b93198fe2317a8ac538fc76e5fe7b6ebc81c15e2627a43bfcf2ea2b6625b4195b4b5b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x610002100801000a1008410000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x6886c06c413440
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (2, 6), (4, 6), (22, 6), (38, 6), (18, 16), (20, 16), (34, 32), (36, 32), (50, 48), (52, 48)]
def r1sG : List Nat := [2, 4, 2, 4, 22, 38, 18, 20, 34, 36, 50, 52]
def r2sG : List Nat := [0, 0, 6, 6, 6, 6, 16, 16, 32, 32, 48, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [24284114190336]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 2 => 2
  | 3 => 14
  | 4 => 13
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x5329e6cf13158b0a
  | 3, 0 => 0x984bd14283df160b6a7546b55d67be7953dddf3745c1000139c114032717886b263841a9218394cc1e4d85b517ed4f980e203ed10610e796
  | 4, 0 => 0xd7889763a3d5e3928191a9d6778489ad6a82cb73378c4db83429256221decff820a5c55f15e9732b15a6ad6d128372380427ee8e
  | 5, 0 => 0xe8206d5c9f7c71e1359d7af4165a03e5094c210f
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa154015401540112200220022000011001100110055a000a000a000a0100010001001122802280228002c4004400440044
  | 0, 1 => 0xa000a000a0000150015001500142a002a002a00005500550055000022002200220023540154015400142800280028002d5005500550011
  | 0, 2 => 0xaa00aa0022002354001401540016a802a8000000055000000550000a800a800a800a900010001000100000000000002ac0004000400000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x1888202
  | 3, 0, 0 => 0x193918131318206c700c0549bc093700a6d180d8b49a809340c06301ccc3298c043
  | 4, 0, 0 => 0xde03ad169460c09403009360c124bd060460c11464c604ad8094ad272400c11333060460c054
  | 5, 0, 0 => 0x15a0c125ad2630282b41ad2b41816a0030603
  | 6, 0, 0 => 0xad0604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaff5570a8faba545575575
  | 0, 1 => 0xab0ffaff0ff0a8aff5545ffa
  | 0, 2 => 0xfaadd5f20cd0fff03000f030
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cffc000fff03c03cfc303c
  | 0, 1 => 0x3c000fc0fc3fc3fc3fc3
  | 0, 2 => 0xfc3fc3f00cc003c03c03f000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 3 => 1
  | 4 => 7
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x94c210f
  | 4, 0 => 0x86e9c2f84d9cb56540b6416b3fcfae592d33b6432107902d1df271aa
  | 5, 0 => 0xd27dd8cda56c3aed9f5e47599ac8fd7986e9c2f81198c2390ee9ea8c0784a33b05db203b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100000384050800000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 15 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x1c8d1
  | 5, 0 => 0x6c0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 5 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 2 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 14 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (3, 1), (5, 1), (2, 6), (3, 7), (3, 19), (4, 6), (5, 7), (5, 21), (5, 37), (22, 6), (38, 6), (18, 16), (20, 16), (18, 19), (20, 21), (22, 23), (34, 32), (36, 32), (35, 33), (35, 39), (35, 51), (36, 37), (38, 39), (50, 48), (52, 48), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [2, 4, 3, 5, 2, 3, 3, 4, 5, 5, 5, 22, 38, 18, 20, 18, 20, 22, 34, 36, 35, 35, 35, 36, 38, 50, 52, 50, 52, 54]
def r2sG : List Nat := [0, 0, 1, 1, 6, 7, 19, 6, 7, 21, 37, 6, 6, 16, 16, 19, 21, 23, 32, 32, 33, 39, 51, 37, 39, 48, 48, 51, 53, 55]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 2 => 1
  | 3 => 11
  | 4 => 313
  | 5 => 1141
  | 6 => 1319
  | 7 => 292
  | 8 => 21
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6a739b73
  | 3, 0 => 0xe2851fd1c7767350bb806244b9540aa9b6a421859fc1e3de7adcd8b26cfe41e958ed01c941dbd39f36326e48
  | 4, 0 => 0x3033dcc82fef13072f39bd912f0710cd2ea528762e54929e2d1c021e2c0495f42af0c9622a4ec90a2a45de4427cbb6ec27a77e082796b67426f88cd426cf45242662a5fd2514dd23246766d723267c9222d4cda822b89fae2225964a2188cbe220bf98c91fd83bae1ed516fa1cca775c1c8420de1b4730491ac009e01abe1f5b18ceb79d1820bffa16131ab9156bd78f154c104414ea9e9c1235e1ff114bcb781059d8e41004a6d50ff5e40f0ee47fa40d5e5ac80d41dee30d0579760be977370b2fbc8d09bb22a1097caffa0941d07b092ace2d08fc815108e36e41082edf4207794b9a05bfd58604c98f2d04626ccb0438699f033c3be7022e952800714cd6
  | 4, 1 => 0x69721ca668ed1c1b68d09c8c6881576a66d53d426674ac1d6508d50f631e57a2604149166039c26b5f9f58a55e5e67b55df21f2c5dd415dd5b2da33f5b2cf9855b09ff1a5ad699c45aa00a2959812512588caaca5862b160585aa36156f0938c565c0ff355b07a9a55905b3c54eea3db54ac14b953f0189b53b9256650beb5de50ba6a5f4f6189fb4ea02c034c6388154c51befb4c240cff4acdb78b4acd1c3c4aa4eec54984610046b53b0146539c8a4596bcbf4333c2eb42168cd7420f08bc416e9adf40e1c1e73f76d1f03eb152f13e854e623c8d607a3c57b50a3b39c23d3ab205c43a6a15ca39769ba6383d571737e3c2df334dc9d3327ceb2e315911d1
  | 4, 2 => 0x9fcc66039e7ca09f9bfc8ee49a941a4d9a074a75984b88a198249faf97038be096c9aeb3966d54ff95dce35d954332c394430604937bbfd8926c0f6f91e8185691d11db290e0ca0b8cfc63f68ba713da8b3b410288dccbb58859d416881066cc87250ef28670d7878528dac685230ead850cbfbc8491586784610e6b83f76b5e834a1a1682f3ac0381ecb15b8199dc8b800d673c7e715e197dc0c74a7d677f287d3355b87b03ca2d798778da797d031a797442f778db2f60778ec715769f510575fb69fe75b4a0c57531e44574a0624c741ced3d73bff48971965fe670bd0b0c701200416f51d99c6f0f380d6ec7d1e76e14c3766b6ac7b86b2bf9046a36c682
  | 4, 3 => 0xcc2a9499cbd1add8ca8164cac82b644ec6384860c43f7f91c3b9a9d1c162da44c0316771bf63d1a2becd707abe00644abdd70fd9bd32a4a7bbf7ea92bbaf098ebb5749f1ba2974a2ba0b7b44b9c35497b92ec7fbb87997dcb870873fb861b2dfb650b334b548d366b40808bcb33049c0b264ce77b2144fb1b11ae3e6b10bc3b3b0ef9582b0edb12cb0599648afef0a4daf765d49af51b285aee1512aae46e528ae27bec4adb690b4ad2ef732ac4680d0ab920ae1aadf3a18aadbb675aa1d3978a8cf709ea771fbe1a71de3dda67f6d44a67ec42aa60c6546a5e029c5a59c3802a4f89e79a47da55fa45372b1a420b465a3ecea8da2bb7b25a248c278a0399e97
  | 4, 4 => 0xfffb59ecfff2e0a8ff80f2a4ff391888fe63a76cfc70137afbf88932fb495dfafa4ace16f9f2c981f935a600f8d7beedf7a1ee0ff6e453e2f56c0e4df522d358f4a31826f48c5f2bf4705eaaf4264efbf3ed4c82f260004ef24857eef22aa6dcf2077a69f04f4f78ef95b829ef5a6ba4edd02dfbec19330debc2a019ea956260e75af4e6e629857ee4f4fe4de408044be2662d33e2398f0ce000327cdfe73fdfdf5b6b7fdde5aaaedd6e5139dc7f2ef0da4b547ed691869fd4108d41d3c73e7ad3b01571d315de9ad128de3ed0a82194cff2e2c1cfdb1564cfb1c0f3ccebce8bcc571561
  | 5, 0 => 0xc2fa8a40c2035820bdef8210bd437990bc6b37d0b8727c70b2c704f0ab01e550a3fab630a050d4f0a03796009d075c909bb22a1099ad5b709539c6908f96f7a08c5d7e908a7d91a08905de40870166208539a28083b91310837116107dfc7eb07d53aa407c33b48076cd21907237de70715798106ff718106ef1b7206e9c71106d23a2a05b5f28605745acb056c23c5054f96c005350b1105013c6f04af0375048bdaad04626ccb0461dcd10447a92c0440840b040c2a1d03c80fa803a85d8703a3764d0318091302b58cc402860062020b991a01cb0e80016b1c13015986f300fad15800b283d000a512ed008bb38a0071f3c20040e9410030e82e00033561
  | 5, 1 => 0x1bc7f6901a7bf63719c3b4e6197947501976643c1974815319499c4c1921e4e318faff2a18cd5b781833898a1812584417b724371790a3a0174a512d1749090b17246fb0171b5f131664013215eebc1815b1e6f2158c81851571dced1559750f15215ce714ae7ef713fe822d13d9563e1334380d12e47f5a120e592911ad466811ad06191192ca6e116b8cdc114f71d211391d80110ef2a911058c0f10a014101021a24b1000559f0fe7e5200fcac0b70f8ccc2c0f48118b0f4583ce0f2ddde60f109d2b0edb9b700ed6159d0ebe7b7c0e99e2210e483a6e0e27e8830e00311a0de726be0d684e010d556aae0d2b9bea0d081d9c0cf1bcfc0c99dc120c32eb16
  | 5, 2 => 0x2d46cf052d17ef9b2ce4afb52cd91a922cbbb29a2c77c88b2c750c392c0d9d6f2be22ec32bd209512a257fc529c463832948f8d72916ba9028dd039b28ba09ed28383c9e27b88c0e277d24ab2767329f2734262926dcea7526d503bf2662a5fd262e2c3b261753cd261324352607af772574933e254bd9d02506da9224fcc0ca24b03cc02412e8ae236d2b7b23463df623152e932313ce9a22a5ecc121f29849215b8723214b9fef2119c26220ee893620da19c520109f011fc389c41fa83d4c1fa4c5c81fa106331f802c6d1ec9c70f1e37cf551e350de51dcc26681daea6641d81dfcf1cd257541ca40f991c83aeae1c508e2e1c4f67f71c40ad951bf52763
  | 5, 3 => 0x3b991cfc3b97de4e3b2f6bf03b2afd4b3b2a06c43b101aff3af499a43ad363473ab806493a34b3c0392d9769392c209738fa446c38f62f223851249f383d571738375a6c3808dd5537edd54f37e8699437d6e06d37ce35ef374ccf91373442e937268aea370902b13708b4e7367dc42c35f0555c35e397f135951e2f358ceb6034da291534bb87ac348a0b21342f2d9133dede7b3399d0ba33816597332651093326145532f4737c32e63fb832da3fd732b2d37b32a9363b3270d2fd3227f568321f584c32034b0031c1d25d30fd888730c5bf243041c5643027849e2fdc70932fc3a3322fbbfd702fb83e9b2f9bebc92ef654832eecadea2e75c3c82e722fce
  | 5, 4 => 0x4acab38c4aa11fbe4a9e088f49fbfede49a8e70949993ff048fea660488a72014881684e484d001e48256728480b338347c04a5047b983f847a0fbfd47679c7a474d68d547090b8746bc01d246b4da2f46ab9417467c755145f6b5d3453857c844cacafc44be330944b12fec4464b83a441da19643f2139443ddfc1a439c83774382cabe436a4aa642a9daa842a260984215a36141f790de4148808b411e4b7540e466e040d3b6c140d1059d40b6d1f83fd327113fb68ee23fb4fb983efdf69f3ed012c83ec0a9173e030a7f3df72b913dc468b33dacba6b3d9286c63d69304a3d46464d3ce97fba3cc66ca43c9c485e3c9082823c8d8ee23c2bb50c3bc9fadc
  | 5, 5 => 0x57bac96f577c674d56fcc65d56b2d181563f695455dd581655ccc4ae556b5ab0554a326054e23398540c8dac53f0547b53e4762e53d620d653d0c410539e99ae537e4cc4534510d552a6d7f2527d2b9d5250d0d452277c6351d9527051d0866551bd65db51b429a9515ea6bd50f330f650b2523d509259ee505cfbf35016acca4facbb7c4f6189fb4f510d674f43e1644f2955fe4f2047eb4ed4d2a74ec430d44e6810cc4e32f9ff4e1e28ae4e0421504da6604c4d98cc6c4d9304534d728f684d5d28624d585e014d57c2b24d387ebf4d1ec8fb4cfd245b4cf33af94c83f2234c7419874c6a334b4c675ce34c0a8a824c065a894bb272ed4b8b1e674b886eb3
  | 5, 6 => 0x671b1253670474316701ee7d66c30a4266b4484f664785ae663c73ce662424a265794ac86558fdde65198cac64d8da4f64bf88b163d40a78638edac363692b30630b6fa6628ddb276272d321626d0b086252d763624f2d2761e53a3861ab88bc612eb856610a6d77609d0856608dd3dc606b055d60348eff5fe9e6145fc3fc4c5f8fb7a45f8753ec5f780f445f12637a5f0a42c05ef68eb55ee371fa5e7f16b85e6cb3505e41cb7f5dc76fbb5db79ffb5d79e4bf5d533a195d32b2085bea7dbe5b3435455ad9577a5abf23d55a5c196859e5e49d59e48f20599fc5db591a3f4558f5a5ea58f0461e587d4c285862b160582f873d5823705e57d7760357c150c3
  | 5, 7 => 0x779d0ff6779444347790d81f7783cb0f775f472576559392758cd4a6752a0ab274b2c62c74a902f0749d43387440f18e73fde46a739da6fc739b053e7366b71a73591d6d7347b1827322af637316c589729f8b07725ffb177255c0cb719560fc711bb73b707aadf7700a4b26700315e26ff755dd6ff017816fe928376fd473026eea519f6eb1bb716e70bbcf6e44e9586df65fbb6db74e196d54640a6d0837336ccf9e4f6cad5af96bf513366b89305e6b3efe306b21e8f46af128ac6ad6f5076ad53cf86aa230826a57f60869a3d4516935b6646932c8c768ce289c68b50ccd6865fa756828c28b67b06b7967937b85677079be675646196753bbf76725ee6b
  | 5, 8 => 0x8319194382ebb79282e6002182d46e2e82536cc581cac89b8190cfaa817fa57c80c502b9804b6ce9802e545c80205f427fd110d57f88e9b47f2f15247ee5ceea7e880c137e5c7e117e4e4a187e3cc8607e3b20da7e0abe557d9a42f87d288d637cf9d0a77ce5968a7cc11ce87cb1a6217cafe5f97ca7bc3c7c6f2dd47c565c307c4fa7867c49ac2f7be339dd7bab61707b9d1dba7b6accc27b4192c67b2ef8b27b26855a7ad48b437a88985e7985768c7974e125797442f7795f142c7930f733792e6d11792b1e1278d59a6778b3f57b788005b5787138137848d345782236c8780a95a17808032377ffcb6777fed5bc77f4e05077f1521877a3c6cd779dfeb4
  | 5, 9 => 0x93a39e939361e399930f9c2b92f35f6292d04af5928e5383927c1be6927b5cec924743db920905769202879c91639ace9161c1ff914bd10d9114a779907c0040905fec5e901200db8fb03b878f5e318c8f2fb7938f0f97828e826d568e6b58fe8e61eadf8e2a58a08da22bbf8cb3feec8c74927b8c2aa9dd8bf192f78bbe257b8bb602dd8b89ddf38b6565148adfaf3e8aacccd18a80cce18a4af61489e4a15b89aa7a12898b34f1897e77e7895e7c298952e9e588dccbb588d71dc5888a11198859bdb88853a30f87aae970879766328666816685dddeb885b10d5e85a7f31985785816856c8d8f852bc2578520b8ea84e84f0b8416935c841448f183e0d783
  | 5, 10 => 0xa3ef57fba3b36ae3a391f407a3836d0fa37cdb48a33c7319a2e75358a23a9d78a18aeca1a16fc549a15b9d89a1588a26a13f827fa10e6439a0f0d7bfa0a85ebda011b2f8a002be219fcd64ab9f974dc69f8e71f19f7cdcd99f69cf919f641e039f20f6599ed5a7cb9eb1b2f39e0811719d33dacb9ccce9ba9c91f0eb9c47f43a9c4758eb9bef514f9bd98b619bc9b8249bbf52759bb6f7929b9db4099a4751389a2e54299a2cdfa79a08f12c99c0fcb999973b7e9914088a98275c0197f490359714fffa96fec5e3960c5d0895f12ccb95bebd0595bdce1a95bb889d95b52651958482919562af749548cb559493071493da3aab93bdd23893aa88aa93a9ed5b
  | 5, 11 => 0xb1979774b16bf7a0b1578f39b14eef66b11ae3e6b0e7eb3eb0d41b38b0c7181bb0b2653ab0b058e5b0304317affb5b1cafe2c28bafb7d463afb20e61afacae5aaf6bd88caf325e34af3073e1adf8c333adf7c2e6adc43f8cad04258cace99ef0acce96eaacc8280aac477276ac074c85abe11718ab6555c0ab321a6faaeeb9a4aacee4d3aac71e29aa9ba292aa6ef445aa55d5baaa1d3978aa0d13c0a9ffc238a9a7de23a90a13baa8a3b4aaa89c8f89a89704a9a86ad03ba853d22fa82f38d4a7727c3aa730c440a6444e7da5c2399fa5b4ebc5a59c3802a5971deaa57e4fada55e92fda530d574a4911841a456cd00a43c995ba421f4f5a41c9461a40a745e
  | 5, 12 => 0xbee49a3fbecd707abe873fabbe6e4fdabdef3a9fbdb202dcbd9bc3e7bd458144bd2dd8e4bd093f89bd00d261bcc62578bc8e0348bc883b2fbbfd9401bbf7ea92bbd27b79bac70246bab68f35bab52ef3baaf4359ba8f2a0aba7b391fba602fbdba42c01fb9f35431b9df154ab999dc2bb96b1ef6b95eb434b930d123b86518c5b8338599b7b5edffb786b4eab73ab1ddb6e09bbbb6b3155cb6a6cb27b5e52578b5d4a247b4d8796fb4c93edab4c71bbbb4c06b49b4b3e014b4b3bbf9b49cab27b45ef0c9b3ada195b3997bafb38b1e04b389e964b37d3963b37a99ecb3364ea3b3172ff0b313155cb264ce77b24eedc5b231b8e0b217baefb1b57cb4b1ad6dab
  | 5, 13 => 0xc9f477dbc9f15ef5c9dd57eac9cd882ac994cf12c97ec6f7c88dc676c8817c41c750d844c74e2f38c74c5137c72c2f3ec71a4ad3c6f42f42c6d90971c69ceb4cc6445047c639d33dc639a1e3c614b691c6058114c5fa82ecc5abea2ec5a97e5bc4ff9988c4e9c005c46c0f6bc43f7f91c41c9f2ec408ab25c3f9d35cc3f7a977c36a5ce5c3577d57c3376f7fc32a9f88c3017ac4c2c29c58c2ac59d3c2a868b3c26558f6c25fdb99c248e281c237dbb5c23747bbc2271b32c1ff8a96c1eefccac1d4c925c1c92f76c1bd9dfac1b8007fc16d0d52c162d841c1366487c0fceeb0c0a5ca6bc02275dbc01fad50bfd27400bfbde2bcbf9fe7f1bf8f6730bf22286e
  | 5, 14 => 0xd3c1d3d2d3af7a3fd3aeadaed3a0a6b3d392b199d3882107d3742fddd36bce6dd369a426d3643654d362b168d348568fd28c683ad25ecc90d23a3335d1b99cd4d1a52524d1606566d128de3ed0fd55f5d0c15806d0b43097d051ffa9d04900f4d01c007dd008bfc3d007702dcf767501cf34abd2cf1983c1ceabc93ace8411d1ce73801ace51bad2ce23bb90ce1c9e7ece15bf41cdfec09dcdd8451bcd7e03f3cd744d94cd52dc91cd3ddf8accd89ce9ccbf9b4acc91404fcc770caacc50169bcc2bc6edcc167b7dcbf2bdc4cb9d3c1bcb79fa0ecb7446b7cb5774b8cb36e762cb257a5fcb161924cb0b823dcb0af157caf95a29ca9b2298ca680a22ca0532f9
  | 5, 15 => 0xe4c19a2fe414e44fe40defa8e3d1ca3ee3b79699e3b33b75e3a4798fe3a473c6e38028e7e23ffffae227cddee1ee9244e199ce44e175c5ede16fa8fce0eec6cfe0c8ae5be044b45fe0398f09dfdd1bf3dfa86d78dfa67fd2de9b53c0de35e20dde1c2a45dda5e596dd9ab4f5dd4ef7d1dcd6d66fdcd13989dc75d3b2dc6210c9dc6077c1dbcc100fdab21fd5daa40914da903cc0da5f774dda25e20cda1ae08cd9f9f717d9270251d90ef3e3d90e9cb4d8f3a2b5d86e0e20d84ed00bd8148457d7fa50b2d7869b48d7364b55d725cfc0d66dd4fcd6660febd64d1ab2d646c085d6444a11d54a28d9d50c2e79d489ba5bd468dce3d4158debd3da3bb0d3c73e7a
  | 5, 16 => 0xf409511af405adc8f399a9b1f385b93df35a7ce6f3593bddf34d1df1f34187bcf30608adf3053f44f2b137e2f2872bb7f2800696f2582b2bf23073c2f17a0c40f141aa86f097e281f084fedaf04ecd00f03aea48ef7e0fc9ef5c3e63ef33f3acef100e3eeeb18789ee9753e4ee663827ee3cc1e3ee1b790dee0f2eacedb030bbed74e27ced40b2a8ed3043d0ec7e939cec69064fec3a2867ebec0e8eebe3cd0eeba97453eb2843f4ea73947bea544c11ea298125e8d8f94ce8c942c0e8952a00e81fd3f3e819fc0de7badbe1e7b29fbee74e95bfe74cb130e6e6df93e69d628de66cde3ee62cb13fe5f03f05e58e374ce5445540e52307a9e512dd76e4e2c678
  | 5, 17 => 0xffc95ef9ffb81954ff760b86fedf417cfe5944b6fe58f54dfe3f1111fe27bc76fe25a485fdd8274bfd7f15d0fd6d6071fcfba05dfc792f15fc3a9930fc15b452fbd18f0dfb93bf27fb3e9408fabf2af8fa74912cfa6fdb1afa55a775fa53fb55fa13ba24f9eb3734f9e894d2f9c9fb53f98d50d8f925f563f91ed042f8d56d3bf8b1f1b3f8969645f8966575f82a5c35f7f9a9f3f7be2249f7ba9cebf7ad79cef79fc622f72b7ce0f677f2f8f660e017f63f3f30f5fb7ca3f5fa898af57f24e0f548cccdf5182cd3f50e0f9ff4264efbf41ab114
  | 6, 0 => 0xad5a4de0a9982c90a3a35b20a206b180a03fb3909e8288809bd7391097ce5e00962b23b08f96f7a08e20f0808cb67c808b04bf5086023b80845f01307ee138607abed9a07658a980747675d0719d3fa06d081a106b4daa40680466a067aa3ab05db9c1405c00f7b05b1f2c4055869790547c13e0536c5c3051c921e0507489e04bbf4cb0469dff1045ab7b00446e7ab0440840b03d23f4403c11eb903608970033bf015031cdb6202f39b3e02d38adc02d0255002cefd8702c1285902bc616302b4c9e202b28bc7022e44e3021182490210372501ebfa6701d0fbc601a4d09401992b3701922b2c018699b00176ab71011056b800fdc7830074a252003d8cb5
  | 6, 1 => 0x15bb4e961587f0601517936a1508980c14f34c9c1497127d147ec0e61456cb2d145421f714405d7b13de89a113da184813d9563e139b967e1371d00613665c52135d2ee513403cda12e6967e12a3f503129ab9811286722a1271a0311247691e1221a5af11b41ea61127919310f1d9f410e61e5710d7a64f10c292c310b4326310a0141010710c5010094b840fd06be30fa530fa0f93b32e0f79bc6b0f797f890f73058b0f4777890f0db8c10ef8dc560ef334090edb1aeb0ece4eb90ea697500ea632f00de625890ddb20840dd5e3160dc7bc530dc691240d556aae0cdeae3c0ccb26cc0c8ccfdc0c4bebe70bf433570bee6b3e0bd437990b6b61cb0b3cacb8
  | 6, 2 => 0x21546d85215430a32143995821223d392112385520b2ff572092b5ff20430dda202fb35620161bc6200db0151fddea591fdcb9211fb5d19e1e4426c01e350de51e2da31e1e2a91cb1dcd00421d7dda2b1d01d7181cf088851cda7da31cb70ccf1cb2f15d1ca40f991c8b7ecd1c882dde1c719a5f1c507f9e1c497f741c0ef2ae1bd2705f1bcb32001bc2d9a21b9699041b87f9fe1b48b2641adfc7791a9d17711a7115d51a0e171619c12acf194d91c2192ed0c8192327d0191c954218523885183ddef7183a9025181705e41815f6ca17f654e0172002561701ef7216eecb76169c3aa41696a5e5167c724016511eb316338da815f3cbc215c096f515bdcfe5
  | 6, 3 => 0x2dc853b52d6b83d12d6475142d46ea762cf679262cf32cbf2cce93642be8c8302be7b34c2b5eb6ea2b0037c52afaee6f2a613c952a4d94e22a48871629ff020229ea2ade2919a3ff28f09db828dca08c28c26ce728923e7628780ad1283f0ffc282aa73528178a2a280e3ec228025d7a27f40b1d27e2f7c327387e2e26cc8870265ee132261b0e952609a86125f3866f25b93abb25a4359a259f0716257b850624fd2c8924f5cf3024eed28524d278ea24b058e824a0cd31249a29d424325861242d345e2400a81123de2f3423cc422f239821502306d6c222b2576922a2814b229ac82a2275b3f7225873b4220830c522082c8c21f2984921ebc50221e568b1
  | 6, 4 => 0x3d0473553c780cbf3c2338303c1dc45d3bd9b31c3bb9b4d63b4ab1973b004c913ad370763aa73b443aa3c6ac3a2728723a1514cd3a13723839fd607639f8035d39d8079f39b45b9239057f5f38b29cd7387e545b3877a812385ae0e8381706aa37d8bb4437cf828337ce378937688db2370771ef36fd3f8036c6ced13657f3fc360acc0b35ce07a035c3a9ab35ac0a1334b936863464adce33dede7b33c7362333672c743350659a3323789c33211d1132587dfb3251e721323d7bf33222fe163103416d30efdd1b30c4f85f30b8edaa301f9a88300055672f95c6212f8be73b2f40f3b82f250e2f2ed8a2292ebe6e842e311c4b2df2fc7d2ddf83a62dd3f22a
  | 6, 5 => 0x49576645494ec4e148a0e777488a7201484d69e947f4e78747c0091547b42ffd47a69dde479e5ac54784272046fbbec446de753746b9204046b53b0146a001fc465be6ef4577363445613a254538756a453857c8451f143f44f0889744ee119c44e82dfe44a48c88448b57074464b83a43c27db743910b5e438cc62f436c720343580891433c23f0429568c0428290ec4269999d42482f70420c8e5b4149da364139688041190b9240f4355040d45cfa40a17a71402be21b3f8dbd3e3f73862f3f3c73cd3f2d99763f2af5043f219b903f1c104f3f1aa6e93f0576bc3ea3e4163e6da6023e683b3e3e4d612e3e2d32783dd4e7e83d7cca673d3f326e3d24fec9
  | 6, 6 => 0x57f54b3b575cc9875756b25c5751e74e572e21c057226b93564ff720563f6954562d80d85616622356086d0955b7b7ce55b33f72556777495527753854df96f054d17ba054c5634b547019da5463f8e65463f8dd54386adb5430503d53f0547b539e99ae5337137652b428ee5206933551ec5f9051ec3071519dc4f8516ce15b516850a3510f05c3510aa6c8510302ff50db4b9650a00c6750520e85504e008b5024e4144ff6684f4f6a970a4f577b814effafe34eed4b4d4e67560a4dd713ec4dbdef234d8bd4944d813dad4d7224184c991b384c5b088f4c38ddeb4be931384b484f8b4afefb4c4af737b14ade4da94aa7df9f49d7a277498b725249841e57
  | 6, 7 => 0x6694e0be668a9fbf665eb0ee66479476664785ae6633f6ab660c3f4265794ac8653bc339652c39166512118d6511c49064aa030f6476d77064366dde63fe805e62ec7f2c6283f106626d0b08626527af6253355b61fa80f061e2ae81616ac4b0612482d960ef296360b7cda66078db065fc233085f923b0f5f70d1165f6685ae5f4f10655e41cb7f5dfe2e065df51d215dae20ab5d628fba5d179ab65cf2e9f65cbf78c15c051cbc5be846495b9cbdc15b991b255aed57d65aeb2a485ad8c8525a82c2c75a3e96fb5a3b399e5a35cd425a12fd7859fc56b859d5803459b24dbc5943879a592c1901592a99f658d0eeea58902213586c49c8582254ed58031bdf
  | 6, 8 => 0x74f8192774a5fc7f7491a27e7461500274519b5d733c27ce73397fa7732bcdb173151e0e7236588e721dff19719ce422719707dd7122a7ce7069985170561bff704f0840702e1428700bdeea6fde63d86fb9ca7d6f6a38ad6f32c3916eb5a9a06e7e90fd6de4b9b46db6c6a56d9dff646d7604856d263ee76ce9b0126cb9fda96c45d4c16bcd7daf6bb0314e6b75fff96b3efe306b38a7066b2551fe6aebf4b46addc2ea6ad777f86ace227d6ab3eed86a94b9196a93e0096a67f3ca6a509f886937e3ab692e3a6f690ee1556865fa7568645bea6845ad8b6819da5567fe743d67f1133d67bd52d96783373667046a8266efac1a66ebaf6266d5817766af391a
  | 6, 9 => 0x7f99610a7f8193347f7038d77f5605327f00f0017ee6bc5c7ee490217ee32e967eb7a0947e2085db7de7ea307dac29637d67265e7ce5968a7cc9b6c57cc6a5ce7cac72297c9afdaa7c7c21697c597e387c355e2e7c209fc67c1ca8d77c0675237c030c487bfb40777bbb19297b8fa49a7b8edbec7b26855a7b04c6877ab17d097aa86fcc7a9c5efd7a98e1947a8ce3ae7a189c437a00701c79f48b6f79e8b27b79da57ca79479c0b78a1597e783689b2780ea7c577fa506d77f4e05077f4742077e6f05c77ccbcb7779dfeb4775294e7774f7b087723ed0676f1a2aa76edd1ec76c1ada476906c84768e4207767c90a37651888a760da77475d176d17571133e
  | 6, 10 => 0x8baf03478b9fcdad8b4e7ca58a4af61489d80328899ceb2b8977d418895e7c2989199d9588f127dc889e160d880026be87ea163b87ce24e9879d8a7b87847fcc877ac576875a1ed18710070f86a139d286748fcd85ffa6368544b8f7853e63e684e6031b84a6cbfb846ff4d18453c72684507ccc841a3229840c3d0f83e69d4c83e0d78383d77f9683bb0f4a834bc6748333e61582ff2f4d82d427da82b6a4b1826b5c4e826706e28229b95a82137956820f85b58205104881f4476381f4248181e2467b81d3b81481c6e487812df5be811fdb7681117c4180cf002680caa66e80b7ab8b80a78464805645aa7fdc93b07fcd1dba7fc4d3b57fc2600b7fbdfa65
  | 6, 11 => 0x9555077894b3092094b2c878948e6fc5946a1b47945ca8439406fbad93fb6a3193a784ab93a195a1935ddbe09326790f92fa8c9092c6e9dc92aa94f69276110f924627539230f6c49215b9f292096e9e91d583bf91c167c2919f84cf9191178c917d255f9130b64c912266769070db0e9025f7a99010b6ba8fcf40fb8f3e63368f1cbef18f0f97828ea467df8e7062e78e6e7b068e6426ae8e46c39d8e1534ce8e100f488e01ad318dfb50e08df5dba38de1263d8de11d3b8dc6f2988d7e17158d71db538d6a55b48d324eec8d25d9c58d181b478ceb45028cb01c8e8c7ac8bf8c79b6a98c655f7b8c459b858c332f018bf2a1508bdb21368bcf563f8bc0ed91
  | 6, 12 => 0xa0e88304a0bb5ff3a09c5871a0863d7ca068c9fca028835a9ffd8ab59fdf346b9fcaea4a9f7cdcd99f5d15779f58c82f9f3e948a9ef2cc619ebfbcaf9e825a5d9e482bcf9e1cfa8f9dfdb56e9dcd526a9db31ec59d5582e99c21e1f49bf66cb79bf11e219bd98b619bc66e799bb4d83c9bb1d3f89b98809d9b813c059b6d1b029b2825a99b03021a9afbd0309ac611f19a9a33dd9a8cc1549a8c1ba89a3ee2869a065f109931d90f98ff6fff98a8384a98898c9b9858100d97f73cbf97ec6c1497e7985d9745630396fbfc7396abab5c963c66f196352f20963493d195fb9a1a95f4e34395d8781095d00c1895bb889d95a71ac19595c064957b8cbf9560c342
  | 6, 13 => 0xac7656afac246742ac080036ab1cd5a9aab972bdaab19eeaaa7818eaaa20f1beaa0d13c0a9c24977a9a9e199a971f7dca9639bf7a94abf2fa93f29f6a901ab3ba8d2894da8cfe690a8a6d6b2a8865c76a8607612a82b803ca81e58cda819f10aa7fff23aa7b6c8dca7b3292aa7aabd32a790a964a7879b28a772e7f9a710d560a701bacea6e9b777a6bd2373a697d5a8a5d61b4ba5bbf966a5bbe7a6a5a1cebaa5898a0aa5274d25a4b54dc7a4943c8aa46fe289a45b2421a440f97ea3e41fb8a3df3056a3c988d1a397f8a9a392222da357d679a33da2d4a2ea9ca4a253a5c9a23af477a21828dda1d03d5aa192ee9da1892c92a13f827fa127951ea11b9356
  | 6, 14 => 0xb880877bb831edecb82e0b3cb81caeb9b816f6d0b813d797b8027d3ab7624c2fb72842dbb71c8749b6c94e04b6181962b601eca2b5ed8aa6b5b89b70b5a15a81b59c0c79b583895db56cd347b5597706b5591571b5033c0eb4e11ff4b47c5e3db42d25abb3fcfd5fb3b19c74b379efe3b36f9c8bb364f025b352387ab34dee3bb32ea91ab2dd6c68b2c338c3b2c1e847b2bac326b2b6e83bb29555f8b2828096b2128783b20b8191b110cd9bb0d41b38b0c206e9b0ba74b7b0a01c0db07811f1b033f5c6b00867c4afcb2789af991eeeaf87fcdfaeed83fbaeb8b4c8ada1a0acad8a99f7ad5ed4bbad1d5fc0ad02d6c3acf223ceace8a31eacd132e9acaef924
  | 6, 15 => 0xc550e95cc5408225c50e6bb0c4ddcc32c4af1030c4808260c4426da5c439c48ec3a4deb1c392bb7dc38ec702c362aa04c3290eb3c30edb0ec2ebaf5ac2436907c233ca6fc22c4a52c21996cac1f4733bc1e318dec1dd144ec1c8e539c1b26b86c1ad7842c1a5d8a3c17b322cc124c026c0eb23b1c079e115c03bc4bec02275dbbff2d5e4bf9c4780bf51e56abf50a44fbef810dabe937fcdbe7e79e0be5107c9be329ee7be2579c7bdca7dd9bda81d01bd3b319cbcdab589bcb53994bcb044d5bc8c5004bc78e1afbc735023bc721c5fbc35ee8cbc2927cdbc2482a1bb070ef7baecdb52bab31287ba6390bfba5e2504ba4e76b4b98bcdf9b93c8a41b8dfe701
  | 6, 16 => 0xd252530fd22fbb04d1fe8986d1ec1174d1b99cd4d166e238d139ec44d12c9684d11262dfd0bfeb3ed04ccf5cd00d5001cfe84ad8cfa52ef3cf94846bcf8afb4ecf435285cf2585cbcf0ace5fcec8df76ce8dde7dce65d4aece658157ce15dd14cdfd8a09cde21b2ecddc5315cdc88e4ecd9e7363cd80acdfccc78c6ccc4ae32fcc38d61ecc286e7ccc274cf7cc1ea279cbd81b37cb7efe93ca9b2298ca46aaa6ca141635ca0b0550c9dd57eac97375c8c96698fec95430a7c93d3fa9c9342cacc84ec59fc83077e3c7af0354c773e526c764dd32c7394f30c7342820c7034005c7011277c6f41a55c6e517d3c653b78ac6123ee7c5f0af16c5eb6863c5c4934f
  | 6, 17 => 0xdf62835fdf4f67d6de91f770de5e01b9de421236de401f50de2b20fdddb2cc51dda7d2cfdd4f12eadcf15401dcd1d4d8dc75d3b2dc5ba00ddbe219bbdbc358c1db887296db10caf9dae5d695d9ccaed4d988e1f4d96ab83ad9389a88d91e8b63d8c3af29d8939db0d8756ed8d86e0e20d842801ed80687e8d7fab2eed7d9d4add7c6197dd79d4208d796471ad74e8f35d72b9a76d71166d1d6f3ab19d6bbeb17d6b6569cd6a9c838d67ddbf9d66e4a38d6660febd653b16ed63baff3d5e14284d5a7f562d561ce60d542988cd524c984d4fb6545d4be74cbd4bc7406d406fb6cd3f85e69d3f447e4d38d5a10d35d9e00d2a8bc3ed2a0fb75d28dfbe7d25b4906
  | 6, 18 => 0xec5c8e22ec425a7dec0cc5e1ebdabbe4eba3f5dfeb9f3de4eb98503deb8c2726eb7c7417eb71f381eb6ca39feb456954eb1f6a4feab08377ea9e6043ea964fd2ea92c20cea72d241ea6e4ecae9e6352ee975e829e8c63a29e8bd4fe6e8880e68e86760c5e81efda9e734e8ede6d90888e6969534e67da5bde6049633e59b5ebbe5812b16e5526874e51c0967e4e2c678e479f0aae45be532e41f254ee3e08020e3be3b3be396c85ae3759b55e3419352e3236463e31e7148e2a6dd2de271411ae2516ddbe23b871ae23956eae16f3585e164cdb0e1547ef2e143a783e1299c58e0bdc49fe0b4aa5ae0a7ac9de090e36de076afc8e0012ed3dff1d119dfd84b2a
  | 6, 19 => 0xfa74912cfa62bf82fa48c8bffa488bddfa13ba24f9bc4fe7f9aae456f9675e1af8f24c13f8bb8196f8b3c900f7cc570df79fc622f7931619f77ee9b5f75bdc30f74f6123f6f0b6aef6e4e298f6d1e09bf685729ef5ecb87df5c7a7f0f5c0ce42f5b5561df5a18921f4b734dcf465a6ddf43c1d24f3c13da0f3ac6ee3f397ec04f3711021f36cdd5df3341342f332952df2df53c1f2cbd76ff2800696f25160e2f23e0790f20acc41f1e6e4d9f19e3736f141aa86f1130d67f1107970f0f44c6df06f66b5f0558296f01ad06af0009cc5ef311113ef214c6deefb59eaee25516fee1b48b2edc0be9ceda3dad9ed8b6db7ed66e41cecce13b1eca20b46ec9e1a07
  | 6, 20 => 0xffbd6cdaff9dbde6ff9baf93ff9b6fb6ff6b5c3fff419536ff276191ff0f69cffead95f5fea8c4cbfe8e9126fe54db47fe2e9a6afe1d0b97fdd74ff1fdb56cfefda3ecdafd985471fd79eefefd5fbb59fd572531fd4754b9fd3cf18cfd3bc33dfd243c4afd218f98fc792f15fc5e6debfc533f81fc41e524fbfb31fcfbe1d87efbc0e648fba6b2a3facc4f0efac60ed2fa924dd3fa846335fa81412d
  | 7, 0 => 0x2afc17e62aa13bac2a4c06a42a28e49a2a2078a22932dee32911a7e1284bd6bb27486ede2659db2825cd91e9246f6b23236d2b7b23415b6d22166f9821ce839f2182bb76216887d120430dda1fe4139a1e286fb21cd880781c3177671c29bcc41bd8c2d119b1e6cb198658c9186a9eb3183709d6180b7bd416d8e31016ad550e161751111570480014a6b2341415403f13d1ffbe13c0a56113a671bc11d6054511927a61110cd5c31085cab810710c501065ccb21056e1ad0fe011240fa80a5c0e7be9980e50dca60bee6b3e0a5e13fe09fa3b3c08922b2d04e4426f049f74ca02524f200211824901e5f4470176ab710138461700f014380096414b00340466
  | 7, 1 => 0x6beba39968111a2b65e65ebd65b74ec263e4f0f5635fadec63069edd62b8a4db602887c15d7bdf545c49ea615a3bd4ed59a155e65970e6a6584fd6aa582448a8568436f9566a0354551d2ee954e58f1d53a251f452830b7152442b2e521aea634f577b814f3d47dc49a9e39047bdbdb2479e5ac5477f15a4459eca2344b1e24244a985df448462504458d44e441b9413439cd63642e8a93f4241a02e42191045416dcc4a40c6c339400fa5843f689c733f020b743d7cca673d22f5d73c7becc63c701abe3c505ec43aa3c6ac39f23b4437fe1d8c37e28eb7355327d83368b7d333531ba12f7892332f0d06222e5c7c902d73b74a2c3804e72c2660292b4844bd
  | 7, 2 => 0x9519b07394777ece93bb1ec893679564927f06f492096e9e91e8c0fb90cdd5ea904b9e868f1cbef18f028b4c8e6426ae8dfb50e08d4a33348bf2a1508b4123388ad5df28895fdb3b87e8588e87ac813386d0732086b568b98672ae1485a24718856379f18544b8f784c6a3698399aa59838c081b82112b26811e803b80b3046080acfaac8092c7078086db77802b286e7fefaa6e7fcce0a17fbd10297fb17ead7f3410367ee32e967e36a1b87dc654b37cd87af27afb57727aa7035f79ebcb4579d197a077e734e477cdffa475a9ceb27594339674e14ff774c71c5272908bda7171fa216ed249926e01e2966dc599e96dbb24c46d263ee76d141bb36ce40a3a
  | 7, 3 => 0xd70f8264d6e5d54ad6949a0bd47c4ea5d3e29ccbd3806238d1cdf8fbd1cd36f1d18f9ef8d1756b53cfe2c6ecca141635c978fa51c94d6c4fc8eec21bc7af0354c5095a34c24c3ed9c220b0d7c1bbf05bc1975700bfb4eddebe98f3a0be4f6e8cbdae4142bd1cf6b4bd073831bc67f6b4bac38cb1ba931e1dba43f2f9b7ee5f6eb757434cb14e5d99b12f08fdb017b92fafec2b2daf70b01eaf45221caecf7acfae5e83a0ad08d041ace6fe9cab525bfcab07f9e6aa83fa32a9a9d320a890ca05a82ef62ba6bd2373a6a2efcea60ddcc0a57c9232a542467ea52812d9a3e41fb8a3ca28f5a3c9ec13a39305d2a0dd3c669e389512990c6155970ccded9661eed3
  | 7, 4 => 0xff3c613efea4568cfd51f139fc6a46dffadd1be6fa846335fa5cabccf8c743faf64c3086f4129f92f3a1be04f3763002f3078017f2afbcc5f208b3b4f0bb180bee25ecbeed43ddedece08e9deb83014deb20c6baeadbf83cea66ceade91abde0e847c2ffe7ef0638e7d6134fe55b1352e2a34922e1dc411edf4f67d6dacab1a6daa6184bd7dd32b9d7a7b4ebd7555260
  | 8, 0 => 0xfc6186b5f7570b67d8f9f269d1cd36f1bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d167d0cec254055a6839ccfebc2932dee327b801ee2659db28236d2b7b2352f7d611927a610322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003c003300ccf000f000f000f0cc00c300cc0033ff00f000ff0000c300c300c300c3aa00aa00aa00aafc00fc00fc00ccaa00a000aa00f0
  | 0, 1 => 0xcf00cf00cf000f55005500550000aa00a000aa0000300030003000f0ff00f000ff00f0aa00aa00aa00fff000f000f00000cc00cc00cc00cc
  | 0, 2 => 0xaa00aa00aa00003300330033003300000f0000000f540054005400540f000f000f00ff0c000c000c00ccf300f300f300333c003c003c003c
  | 0, 3 => 0xfc00fc00fc00f0ff00ff00ff000055005500550055ff000000ff0000f000f000f0000fff00ff00ff000faa00af00aa00ff00000f000000ff
  | 0, 4 => 0xaa00aa00aa000a0f000f000f000fab00ab00ab00abfc00fc00fc00fcc000c000c000c0ff00f300ff0003ff00fc00ff00cccc00c000cc0000
  | 0, 5 => 0xaa00a000aa00a0ff00f300ff000000000c000000fcc000c000c00000fa00fa00fa0000a800a800a80088ff00f300ff003333003000330000
  | 0, 6 => 0xffff00ff00f000f0ee00e000ee0000ff00c000ff00c055005000550050ea00e000ea0000aa00aa00aa00a0ff00ff00000000
  | 0, 7 => 0xcc00c000cc00c0fc00f000fc0000fc00fc00fc0000f000f000f000c0330033003300ccff003300ff0033f300f300f30000aa00a000aa00ff
  | 0, 8 => 0xfc00fc000000000f0000000f00f0fe00f000ee0000aa00ae00aa00eeff00fc00ff00fcf000f000000000a800a800a800a8ff00fc00ff0000
  | 0, 9 => 0xfa00f000ea000000003f0000003f000000000000f0fe00fc00fe00ccaa00af00aa00afff000000ff00f0f300f300f300f330003000300030
  | 0, 10 => 0xa000000faf000ff00f0000fff00f000ff00c000000c000000cca800a800a800000f000f000f00f0ff00ff00ff00aacc00cc00cc0033
  | 0, 11 => 0xfc000000fc0000ff00c000ff0000cc00cc00cc0000fc00f000fc00f0a800a000a800a0aa00aa00aa0088fe00f000fe000000000300000033
  | 0, 12 => 0xaa00a800aa00880000ff000000ff11001f001100ffff00ff00ff00f033003f003300ff03000300030033aa00a200aa00a2050005000500ff
  | 0, 13 => 0xf000c000f000c0ff00e000ff0000030003000300ffff00cc00ff00ccff00f500ff00050300030003000305000f000500ff00000000ff00ff
  | 0, 14 => 0xfe00fe00fe0000ff00f000cc00c0aa00aa00aa00faff00ff00030003ff00f000ff0010ff000300ff0003aa00a800aa00a8aa00a200aa0022
  | 0, 15 => 0xfe00f000fe00f055005400550044aa00a200aa0000fa00fa00fa00aa03000f0003000fff00ff00cc00ccfa00f000fa000000000c000000ff
  | 1, 0 => 0xff00ff00ff00cc3f003f003f003fee00ee00ee000001000f001100fffc003c00fc003c00000e000000eeff00f100ff001155005000550000
  | 1, 1 => 0xf000e000f00000aa00aa00aa00ccaa00ab00aa00bba800a000a80000cf00cf00cf00cf0c000c000c000c03000f000300ff33003f0033003f
  | 1, 2 => 0xee000000ee0000fb000000fb000000000000fe00fe00000000f000f0ff00ff000f000fcc000c00cc000cff003300ff0000cc00cf00cc00ff
  | 1, 3 => 0xfe000000fe0000fa00fa00000000af00af00af00afff00fa00ff0000fa000000fa0000ff000000fc0000ff000f00ff000f110011001100ff
  | 1, 4 => 0xff000000ff00ee00000000ff00f0ff00ff00ff0005ff000500ff0005ea000000ea0000ff00ff0000000f0000ee000000ee0000ee00000000
  | 1, 5 => 0xee00ee000e000ecc00cc00cc00880f000f000f0000ff00ff00150015000000000000eeff00ff00cc000cff00ff00010001f000f000c000c0
  | 1, 6 => 0x33003300330000aa00aa00aa00af5500550055005055005400550054000000003300330000fc000000fcff000000ff0003ff00ff00ff000c
  | 1, 7 => 0xff00f0000f0000ff00fc00000000ff00ff00cf00cfcc00cc000c000caa00aa00a800a800000000fa00faee00ee00000000f500f500050005
  | 1, 8 => 0x330033003300ffef00ef000f000ffe00fe00000000ff00ff000c000c00000000e000e0aa00aa00aa00eefc00fc000c000caa00aa00aa00bb
  | 1, 9 => 0xf0003000f00030aa00aa00aa002200000000f300f3ff00f000000000fa00fa00fa00facc00cc00cc00ffff00ff00aa00aaff00ff00050005
  | 1, 10 => 0xfa000000faff001500ff0015ff00ee00ff0000ff00fa00ff00faff00ff00ff0011ff001000ff0010bb00bb00bb00bbff00fa00000000
  | 1, 11 => 0xff00ff00110011ef000000ef00000000fa00000000f300f300000000ee00ee00ee00ee55005500550044ff00fe00ff00eee000e000e000e0
  | 1, 12 => 0xc800c800c800c8000000000000fc000000000f000fff000000ff0005ff003f00ff003f00000000ea00eaff003000ff0030000000000000fa
  | 1, 13 => 0xaa00ae00aa00aeff00ff000e000eff00f300ff00f3ff000000ff00fcff00ff00ff0033ff00f300000000f000f000c0000000000500000055
  | 1, 14 => 0xcc000000fc0000e000e000e00000ff00ff008c008cf100f1001100110000fc0000000005000500050005f000ff0000000faa00ab00aa00ab
  | 1, 15 => 0xff00fcf000f000f000a0ff00ee00ff00eeaa000000fa0000aa00aa00ab00abef00ef00000000ff00ff001f001fff00ff000f000c
  | 2, 0 => 0xf000f000300030ff000400ff0004ff00ff00000005ff00e000ff00e0110011001100110000ff0000000fff001100ff0011ff00ff0000000c
  | 2, 1 => 0x33ff000000fa0000ff00ff00000011ff00aa00ff00aaee00e000ee00e0ff00ff00330033e000e00000000000000000fc00fc
  | 2, 2 => 0xff00fa00ff00aaff00ff000000030000ff000000fc0f003f000f003f0f000f003f003fff000000ff000f0000000000000fea00ea00000000
  | 2, 3 => 0xff000000ff00fa00000000ff00eefb00fb0000000000000000ee00eeea00ea00ea00eaff00ee00000000ff00ff00ff0003ff000100ff0001
  | 2, 4 => 0xccf000f000f000ffff00ff00040004fe00fe00fe00feff000000ff0011ff000000ff00cccc00c800cc0088f300f300030003
  | 2, 5 => 0xea00ea00ea0000ee00ea00ee00aaff000000ee0000cc00cc00fc00fc00000000c000c00000fe000000fe000033000000330f000f000c000c
  | 2, 6 => 0xff000000ff0033ff00ff00100010550055005400540000ff000000fa0000ea000000ea00000000ff00fa0000ff000000eef000f000100010
  | 2, 7 => 0xff00cc00ff00c0cc00cc00cc00c0ff00ff00fa00fafa00fa00ea00eaff00ff00c800c8ff00cc00f000c0cc00cc00c000c000000c0000000c
  | 2, 8 => 0xff00ff00f000c0ff00ff00ff00fa330033003f003ffb00fb00fb00fbff00c800ff00c8ff00ff00ff00fc33003300300030ff00ff00f300f3
  | 2, 9 => 0xaa00bb00aa00bbff000c00ff000c0f000c000f000cf000f300f000f3ff00ff00bb00bbb000b000b000b000000000050005ff00ff00af00af
  | 2, 10 => 0xff00ff00ff00c0ff00ff00fc00fc000000003f003fff00ff003000300e000e000e000eff00ff00c000c0f000e000f000e0aa00aa00bb00bb
  | 2, 11 => 0xff00bb00ff00bbcd00cd00cd00cd000005000000058c008c008c008cbf00bf00bf00bfff00ff00ff00eeae00ae00ae00ae10001000100010
  | 2, 12 => 0x15001500150015ee00ee00ee00aa00000000300030ff00ea00ff00eaff00cf00ff00cf0000000003000332003200320032ff00ff00e000e0
  | 2, 13 => 0x110000001100003000000030ff00ff00ea00eaef00ef00ef00efcc00c800cc00c8ff00ff003f003fff00ff00ee00eeee00ee00e000e0
  | 2, 14 => 0xba00ba00ba00baff00ff00fe00fe33003000330030ee00ea00ee00eaff00af00ff00afee00ee00ea00eaff00fe00ff00fe00000000000055
  | 2, 15 => 0x1f001f001f001f000000001100113700370037003704000400040004f000f000f300f3f100f100f100f1fa00c800fa00c8fa00ea00fa00ea
  | 3, 0 => 0x300000003ff00ff00cc00c0cc00cc00cf00cfff00ff0000003301000100010001f000f000e000e0cc00cf00cc00cfaa00aa00af00af
  | 3, 1 => 0xfa00fa00c800c8000000000c000caa00aa00fa00facc00cc00c800c8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x606848c220606981004103078201a60b00838c100d06182c020a304820006060101cc0c0501181006023
  | 4, 0, 0 => 0xf02c101440209046024110181002410818400d40207c100240f02c02174030742c1840e06c10024048082c1540d018100d405844120240302032184020182e16400824041540201810144030201a134
  | 4, 0, 1 => 0x5824103141807006254020202e264058205e134170183a1640f02c1025403020042d40201832164008184002403020580d4158200415405804122a40f070041041481804284020204e2640201810254
  | 4, 0, 2 => 0x20181a1641f018100d41e818102f4020203226402090780240e018043b4020040c0d41d0e40c024030207037405824041241b024102f4030d4041640f0d0481d40582410334030c810024040744c184
  | 4, 0, 3 => 0x400826464010584c1841d0f40c02422818041641a820042640f0181038400818120d402020040c403020881840302000374058203a134218247e024020742c2640e108041041807006414200907e024
  | 4, 0, 4 => 0x21300c0242282004264058082c134108186a02402018104b40209046414170082c26405804041340f0907e4142502410024058f410174020201a2640f0181000402124044840e11c04104030241a164
  | 4, 0, 5 => 0x2882c02024020040c0240e018a0024048202e15427818100240f090044e40580404374058045802418070061d40f0907e2f40302004184058245e1640203c10024048201a26405804122f4030201a4d4
  | 4, 0, 6 => 0x148181a16405824105a4058082612403020401742c818100240f02c020242b0200415405804121d40308004584030200457405958100240f15448024030201a544058f410534020440c0240e02004524
  | 4, 0, 7 => 0x5824046240f018c216405820046041208c041840f02c022a41817c060242f0040c024020d0480241d018ba17402090461d402170105b40f0907e1d41a0907a024020040c2a4058243a1640f00404154
  | 4, 0, 8 => 0xe00c046840f0bc2c26425020041340d018102f4120f84602410818406741800c0466405804ba024030642c184030205e134030200465402018041241a0901202432024100d410818046340201810334
  | 4, 0, 9 => 0xd0201a26402170101d4040644c18402090de024370180416405820046d436018400d405824100a43581810024109704002403020821840f0d0046a41807004104058ac0416403020046940f0d048174
  | 4, 0, 10 => 0x181c84625402018ce16410818401d41e820041542e02004184058f410024030205e1840f0700602405824107140201882164030342c1841f018104140f0040c0d402018e0164058202e13403020ce184
  | 4, 0, 11 => 0x120f47e024171240448400818122f4030082c7840f02c022f402020822640217004164040344c184059dc100240f1d8480240201810754020185e1640e0440c1743a0700602439818100243702004264
  | 4, 0, 12 => 0x1f018101d405824102a4020205e26405804f80242b0241002402020047b4020040c1d40201810194020907e02405820044643d02c7a024261e40c024020342c26402020ce2640e10806024030245e164
  | 4, 0, 13 => 0x30205e4d40302100184030201a634120247e0242b018100240e0182e1240f02c021d40f090462f400818041840f07c102f40e11c0602418070821043f8d41002402018107e417018fa164020183a164
  | 4, 0, 14 => 0xf0fc046a4408181002410810b8024008f80c02405824100e40f0907e1741a0900437402018046243c81804164058242e1641088004264360186a024030082c184048205e264030d4100240580412174
  | 4, 0, 15 => 0x2018104440582410414058f4102f43c82004264181c806024040084c1840e0040c0a40f02c046242e020400d4030200482417018041641f0180416402019001640208c046a4020203a264058f410414
  | 4, 1, 0 => 0x209004864048205e15402090460d432024102f404008261541d0190a024058200413403020048441807106024020082c2641702004264180703a1041f020042640202100264020040426402018100a4
  | 4, 1, 1 => 0x58047a02405824104b414818100d41f018108c40222c048a41817c04104030bc2c374030801a1640302040674200d0480240302004894021fc100240f090048844382c7a024108f80c024058f4101d4
  | 4, 1, 2 => 0x5a3c10024040801a2640f0d0484140e018108e418008206640482004464320100202403020ea184058f40416402018108d418070060240f0040c2f40482096154048203a1540d0205e2642a81048024
  | 4, 1, 3 => 0x20040c17403240045440e0040c0e402170100d40302004464040bc4c37443818ba2f40e00820684120fc04374
  | 5, 0, 0 => 0x2018103f0128703e090400940c080c80830a0403024101750e01812080728c016080104d4605f010584ca1c031085e1650f02cf808012a4cbe06040094c8040302004a300e22c3a8a50002c0209012070101d130dd4601c45a4804a1e4881804165
  | 5, 0, 1 => 0x438700c0807297c0c020b1a148497040084ca1e1d018101d50f1280c080128c12c060105943806040092aa0005824041640e0f40c0820a8000c080c86103842041044ca0621020826650302004664a291cbe060410540806040082aa1c1202446025
  | 5, 0, 2 => 0x302004a15028c01609040bd53e9e0302004a1c030201a1851826c0c084eaa703808010995269b040084ca000f0907e02418070100a132a1c1609040094c81c0482062a304d020042650226410021328700c080126146c1c0400826a0b030202e375
  | 5, 0, 3 => 0xe018107526a8100c8b0400943c720302004a93030200466518070100301287816090405d4341c010584ca2102020042650f0700c023128003c08178990086c0308004aa552018100250001048230120c048a3118094601c1208c5eaa20e01810025
  | 5, 0, 4 => 0xf07046023528700c080b9355541c040084ca06048200415503024103f012aa4380604009460242f8090ca301217d500254f8188408012a9c3806040094601c0081804a00058ac100241d01804161ba8780c08118bd43808010994ca1e0e09046175
  | 5, 0, 5 => 0x1807022060128c0380838899408060105830a1e020040c0250f02c0c2f0b287048421f8095581c0302004a1c0302014375020186a0801287012080b899438060400956a1e030205e1650d01010021328708e082089941624040086ea470302082665
  | 5, 0, 6 => 0xf018103f0ba8d00c08010dd4601c1f808d4a04360900c0253d0700cae012878080601059438020b0986ea040e0181a1650f02d16080128700c09041054380604174b4a0412018100250e108102f13281812081000943c0b040095aa1e1d1240c025
  | 5, 0, 7 => 0x1807002061529d03823011a9460b10302004a00030201a184058241023012ac03806040094602401218cca30122a0046650d0701208012a7c8e0604009438065782004a0b008241002518264102f13297c1002131a14e8720302004a1e030202e155
  | 5, 0, 8 => 0xf09010020aa8c03806042d543c24040fc04a1e0e004042653d0700c5d0ba8783806040294601c0302168a1c120090c6851802c12080ea97c0c4204075438060400826a3052018041650e018ba0259a82c120801059460241180964a1c1211c7e025
  | 5, 0, 9 => 0x2018120806a8c0382411aed4601c040084ca04040084c1854d81810025d287816081789946c1c048203aa1a0e0181002502090102301281972970105943847030742ca1e058907e0250e2e00c080128c03824018094603a030096ea1e0e01810b65
  | 5, 0, 10 => 0xe0f40c080ea91cbe06040754608b01228cca1e020200426502070100d1328c038060430150e1c2e8084ca00020181a1640f0c00c2f0b29c80c420400943c0b030742cabf0e01810025108700c2001287838061885957c1c1208c04abd0e2f004265
  | 5, 0, 11 => 0x18018104159281810020c1355881c030203aa0b03020ba175180700c02092878740801099400042e0200481c0302004c350e22c048a3428c038060a05940c420400942a4a03020044d50e10846023528c038060430950e1c1e81804a1c6081810025
  | 5, 0, 12 => 0xe019940805297c0c42010594601c030382ca7223818100256487002060128788606040bd5909b0302004a7a0e01804c750f07048024328718c080109943839030082ca1e0e091500250e3140c020b28100c080e8994600b0082404a740e0082c265
  | 5, 0, 13 => 0x680700c020b28c038496780940006048205e81c2388c046a5640700c080128d838010480943c1c033382cab94b820042650e018100266a8708e080e8995981c1208c04a47030203a6651802c12020b2a900c08011a14605f0302028a9c05b2c10025
  | 5, 0, 14 => 0x3207012080ba87860081789943c0b040744ca1c4f0082c2651b07012020b2a780c020b1994603a0305c2ca06040084c1850f0701031132878740668809596060400830a001081840024498700c0813a87860241f80958a5f0302004a300e0184a165
  | 5, 0, 15 => 0x4f81972080128c00c020b35d4600b1582004a306b0181002502018102306a82daa0604009596790302004ad4020181002505818100a1bab4c38060400945c49030082ca1c008f40c0250f0d048060128c1a4060400943c7a0589004a00020201a264
  | 5, 1, 0 => 0x642900c08012a4c38082089940806040342ca1e0e22c048a505824100209a8c038080a0994600604050cca1c1e8180416518070480244291cbe06010594860b0482004a040302004635020181002432a4c3808012b54605f030204aa400589010025
  | 5, 1, 1 => 0x20181002242b6408060400943806040289aa0b02018102f5620700c020b28700c080a1a1408066c02004a040e018108050f01810024428780c08178dd438c5040084cac5030200466549a5c10021328c038170b09940c0801060a8a930e01810175
  | 5, 1, 2 => 0x180181025332868380813899416060400826ad00e02004265020900c0820a878682411809438496e00890a740e018100250336c10020c287948060400943c1c03021b4a300e018821650201804161328119606010594be42040084ca300e0201c265
  | 5, 1, 3 => 0xf02c7a08012800f206040091441c030205ea1c12108048654f020042633280016090405d038060e85928adf0e018100250e0182e161ba87816060402943847010584ca47030082c66518070921d2428c1bc080109940c080135dbaa300e0204a265
  | 5, 1, 4 => 0x1838c382401282c1208010dd41609040b004a303908c046a50f02c04161328700c080138943c0b658082ca1e05820044850217010200128100c084e80943806040386ea1a0581810025020e80c080128700c08129a143ce10302004a1c0302004e05
  | 5, 1, 5 => 0xf02c480820a8000801030090601c01218d4a1c1e820042651807150023528700c080139943406040082aa472f820042650e024100272a8c1c80604009442060408004a1c1208c043750e0440c0901282c0c09040bd5261c040bc4ca30040084cd75
  | 5, 1, 6 => 0x1801946020b2944160904009438067482004a0403020048a5000f80c0801200008060420103c1c008182ea040302004e850302004d73428100cdb0105950e1c032b804a30030203ab252a8100c08012a4c38060e859408060439c04a1a0e0202e265
  | 5, 1, 7 => 0x758700c080ba82c080604075474060482004a870201810025180701041132ba8380601059408cb040084ca1e058213a0250e024100226a87048470121943c1c0302028ac40e02004265180d0382420ab100c08011994601c03020eaa000201804164
  | 5, 1, 8 => 0x23a6c0c08012870101d1325140c080e99928a1c0405c4c375238200426332a1c38062e85d5489e0302004a06040082a375030207e021ba879da06010595d81c0302004a000f02c020240e1091602452810d8060407540cb90400942a1c00818122a5
  | 5, 1, 9 => 0x510700c0825a87874060405d5441c030203aa1c78818100250e01810411baa900c420400943c1c0409c4ca1e05890102f50201810200ea8700c080113543c1c030204aa1e0482004155180700c087828c03806043bd5dc1c040084ca04030082c285
  | 5, 1, 10 => 0x180742c263328c00c09040bd41606048203aa930e0203a26549818101d332810920604009438067b02004a1c0302410315181c80416132bd4380801099438f40302004a060400964f353601810020c28100c08013c944204030201aa0b0302004185
  | 5, 1, 11 => 0x180700c030129d0382411809408010302004a1e03020ba2f50302040020c2871b806010594600b0e02028a30030082cb250001010021320c14608010995f21c0302004af80e0200426503021ee024a28c0380103075408db040084ca040302032185
  | 5, 1, 12 => 0xf01810200128700c081003540824030203aa0651820046850f02c10027929d03806040954601c03021f6a1c03024041250201810230128c03806258595981c0302096a5e03024100250e0742c263428183a16331a143c1c031682ca1c7d02004265
  | 5, 1, 13 => 0x5f0700c020b28c0920224199438062e85c2ca1c0310810145180700cbb0b29b80cd8040094086c030082ca047e8181002518090be2320a82c08060105940c08013f128a870e01804c750201810020b2a1c38062e969438b9010584ca065c8082c665
  | 5, 1, 14 => 0xf02c48080ea82c12082e809438060407426a1c24808906851201810020c28c03824379054380604009fea1e1d018ba0250f0e80c1d0b2870489e11809438020b09928a1e05804100251802c380812a8180416332515261c5402004a04033f810025
  | 5, 1, 15 => 0x1802c12080ba87a080604009460340e0903aa93030082c66502018100281a8c0380601189438060400a04a3080820042650f070483c012a883806010594601c0188c04b000e018100254387816240128100c2001059442040336c04a0b0081812025
  | 5, 2, 0 => 0xf070105a1328708e060405143c0b7f02004a9e0302004d7502018100d0c28683806040754601c1208c2ea1c6e020042653a0700c0820ab700c080119943806210204aa30040084cb25181c80c080128c048232099941606048082ca930e0082c265
  | 5, 2, 1 => 0xe01814161ba8181002591a14f41c5e0084ca0003020400d4148100c080128c0384983809461060302004a1e1a018101d518070460235287848061f8094801c1208c04a1e0e0742c265808181002342800601c0104120a1c0302004a080e898cc685
  | 5, 2, 2 => 0x5810100213282c08cb04009438060412cd0a932f82004265120f80c0801281884080135d408064802004ac54f818100250f018102f1328700c080142146c1c048202eab9040084c665020900c23012b543806010595be064b82004a1c1208c82685
  | 5, 2, 3 => 0x4d81810024a28192f090400943847030204aa4005818100250e0f40c080ba8200426332514609f1208c04a04030f0100255f0701002132870105d0b89943c0b0305c2ca0b15818100251807010bb1328104806010594086c040084ca00030205e374
  | 5, 2, 4 => 0x5818100226a8700c020b04d408060434404a1e03024100d50f0c016010128c136084e89943c0b1208c04a1e0342c10025020204002132a4c38090400943c1c2480890a1e0587c10025850700c080ba87002060104d43c0b030201ca302f81804165
  | 5, 2, 5 => 0x218100c0801287a0206040094609b010584ca300e0040426549a6c0c08012878163c040094601c0302014a1e0e018141650222c100213281132060400941609040084ca93040084c66505b2c1208012800163d040090941c030203aa1e0589004165
  | 5, 2, 6 => 0xf0d00c020b28701002099355360601058d0a7a0e018100a5868700c080128700c08012995aa1c040084ca1e0e09046415010584c66342870100a130dd4341c030082ca040302004135180d218240128700c080e8615a7010302004a300e01810b65
  | 5, 2, 7 => 0x31083a16332b303806040cd438090400a22a1c1244046025238192e08012a4c388b01229438060105974a1c03174050f5184380c020b287816080b899434040302004a041202004265180700c310b2aa83806040094601c0400820a301217c461d5
  | 5, 2, 8 => 0x5825b608012ac03808010994601c121bc3aa062128c1002518070483f20a8715e08010994605f040084ca1e0582004135108100c2001287874066d80943d120302004a040e01810195180700c330b2870841d0b09943801030086ea1c0081858025
  | 5, 2, 9 => 0x2018102c0128c0e406040954601c120090ca0004820041540f070100a1329d03806040754602411874ccadf80818100250e02004131328c13206040bd4601c1200a26a30390904602528870020601281038060e85943c3a010584ca0b030205e375
  | 5, 2, 10 => 0xe0186a0801287048230e9a143801030243aa300e0199c165640700c020b28683808010994085c0302004a1c24908044851807046253528700c020b335438241180a10a4a0e0180416500018101d0c20707a060414d43c0b048205ea040302004375
  | 5, 2, 11 => 0x201810190128700c090416957e1c040084ca1c122e4460250e01804130928c03808188994681c12008d0a1e1a020042654d8200426342884082403009438060105830a3a03020043750f0700206012c300c08010614601c1200a28a0b0321410025
  | 5, 2, 12 => 0x5e8700cbc0128c0382401139438c1040084cb01031081002518070103313280008060406503c1c0881804a42040744c6651807048020829903c06040bd4601c120fc5ea1c040084cba50302004665d28c21c0801099460060400a2aa1c030243a165
  | 5, 2, 13 => 0xf01810022728c0e40604105438062102096ac40e0203a2658b0700c0801280008060e8590601c4580914a1c0302066685021e40c0801282cf80904009438242108c82a1c1208c049450310810025928100c090407543c06040bc2aa1e030207e2f5
  | 5, 2, 14 => 0xe01810c21ba8100c020b12140cdb1a82004a300e08c826a5024300c020b28b83806010594080604008b0a30030205e37505818101d1ba8c230060400962e060400830a1c0302062375758700c025ba8c134241180940806040344ca040e0203a265
  | 5, 2, 15 => 0x58100c080ba8781609040754083e0302004ac80302004665000186a080121d0380601059460a40302004a300e01810da50302410020c28701002133355261c1208c04a302a870480252507010021328700c0820c2143c1c0081854b193901810025
  | 5, 3, 0 => 0x8d0700c020b28787406012dd43c550302004a1e0e01810b550e0908e2320a91c0c08012c95261c0409c4ca1c040084c185180704a1613281a20a30400940006010583081c03024046250e0198c080128783824118754c80b0482004a1c0302004605
  | 5, 3, 1 => 0xf02c04162428107406010594e85f0302004a1e70818041651802c7a080128c0be062085953c9b030082ca1c048203a26518070482338a82c1208010555380b0302004a0b120f4100250e018101d26a82c12081f80940c970400a38a040346c10025
  | 5, 3, 2 => 0x1217c460234287838060430143806848082ca064b82004945210082c26332c7c38060400943c0b0302096a1c03020051e50e4740c020b282c0824040094601c24a2c04a1c00818ba02518070483f0ea81002060480962e04030082ca1e12018102f5
  | 5, 3, 3 => 0x201810230ea8005c0601059008060448404acc0e0185e1651807002060ba87240060400940806048082ca1e03020961550f018101d0aa8780c081f87543c1c0302184a1c6e0183a1650581812080baa4c38080b89953606210082ca00020203a264
  | 5, 3, 4 => 0x18018821633281068060400940806040742ca1c158180416522819b608012870486f011a15261c0302082a5f4f018100250f0700c020928c03806040514081c010584ca0486020042659101810021bab1038020b09958a9b0302004ac90e09150025
  | 5, 3, 5 => 0x758700c170b28008a060400903c3a1201804a0492018100251825c04161329d038080109947406048082ca74030200466532070100209a878160104809526064b82004a30360700c14502018105d0128c246060400941606010586ea300e1042c265
  | 5, 3, 6 => 0xe01812080528700c410b1a16341c040084cadf0e0200426500078682401237c0c080119943c1c030382ca0003024100d40e018101763a82c4809040094801c030082ca00040084c1843d0700c5d0ea8707206040094601c031842ca301226c46025
  | 5, 3, 7 => 0x20213a021328700c020b1354601c030204aa3004820041550d02c100213286838060409d4605f041044ca9e4d820042650201810023528700c08011b540c9701058d0a060408c04185928700c080128904602331a143801048084ca1e0582404165
  | 5, 3, 8 => 0xf02e48080129e81609040094606c0e0184aa301d0181017505c9810021ba8c13e060105943c0b0081804a1e1d0182e1653d0700c0807287012020b09962e04040084ca870e018100a51807010271328708e06010594420403020cea06040082c185
  | 5, 3, 9 => 0x181c80c080ea8100c08011355981c120fc04a930e0742c26518070048608281092060105953642040084ca2e24818100250f02c48080ba87a440604009438060405c26a5f03020826851a018120801287212080109940d0904008cca1c12108461d5
  | 5, 3, 10 => 0x18070461d352b1010021319940004010584c81c030202f275180705e161328700c0817a9943c0b04008d4acc0e0205e2650d070100256aa4c3806040bd408080109914a0404820042651a0704842012878162b040094601c121050ca300e09150415
  | 5, 3, 11 => 0x58100c0806a8c0104113199416cb040086ea1e0e05c2c2650e0ac10021328c03803011a9602065c82004a1c93020044d5180700c5a0b28700c080ec2150e0b0317404acc0e0183a1650d0700c080ba8780c020b05543c061f8082ca1c1e81810025
  | 5, 3, 12 => 0x30208266342878380807099438242388c3aa0403020052951701810020b2b10380604009438062102066a400e0200426549870100294287868060405d4380617858d0a301a070046a5021b00c0806a8100c230105941608010986ea000582004134
  | 5, 3, 13 => 0x324010020c287010021313540806040801aa0005824102f46207116024528c0be060e85943806041d46ea340e0908e0250e01a580295aa5c1002131a143c0b9302004b0a0e01804b751801810029528100c080109943c1c031042ca1c041044c685
  | 5, 3, 14 => 0x18070483c0128100c6f04009438069782004a93040744c665770700c08012870ee0604009438066500a4ea04034b8100253207012080ea8786824040096321c0302004a304f820042650e01a20020b28700c081605d43847040084ca309681804165
  | 5, 3, 15 => 0xe0907e02342878103f0109943ccb040082aa1c6e0082c2656e01804163328700c08014c944204030203aa3039018041657a8700c080128700c8501059460060400a62a300e090461454f81810023428700d30040094601c0112114a040302004545
  | 5, 4, 0 => 0x1217c8423012810d8066d80943c1c03020eaa30030082ca157c0700c080128a40806010594380817898d0a0412018100d518018100299a8781606040cd40808118084ca1c030203aa6518070105a132b3038080e899438c51208c04a930e018101d5
  | 5, 4, 1 => 0x1817c4602352879da06040094f41c1e81804a1c030082d1c5180700c020828c0be080e899442060400830ad4058241002518070482312a9e8385d010995920b0482004a300e018113550f07010411328c00c08014d140808010584ca1c030082d085
  | 5, 4, 2 => 0x180709202242c2838060b8594be0604074d0a1c03024102a5020181002142800160904075038013e01804a5f030200508532070020901287220080109940d1004008cca1c030742c375184b41002132cd838060400943806041686ea1c12108de025
  | 5, 4, 3 => 0xf0c0682401297c0cb90400940c424b8082ca1c120f44602502019a2020b28700c080c8614c81c048082ca242108c046651211cbe230128c0386f011a943c43030fc04a1c03108821650e01804164a28c038240ea194601c122a03aa303b07048025
  | 5, 4, 4 => 0xf07002060ea9280c08010dd4c8040482004a308081810025628192e080128780c09040bd5381c030082ca3605824100250d070101d1328c038060505946072040084ca304d018041650f1d80c08012a4c041613199400300e00c0481c4282004265
  | 5, 4, 5 => 0xe02004268428181002334215981c010584ca930e0180416518070460208287002060485d4e40604008d0a30040084ca152f818840820a97c0c080125144204030082ca040e090460251808c046a3328704847378094001e030bc2c8043e01810025
  | 5, 4, 6 => 0x3d0700cbc0128181002334714484711808cca1c030242e1650302004a134282d962b0400943847031042ca1c11808d4685180700c0825a8100c080e86143d370302004a0b1e81810025180912e23012a1c3c06040bd43806010594ca300302004b25
  | 5, 4, 7 => 0x870e018ba1d5180700c710b28780c08014e154a1c0302004a1c040084d1c5
  | 6, 0, 0 => 0x180181002351998861c23818100260e0197208118098601c030082c2660e0199408010dd83d0a0e01804166180700c089c875800043601810025660700c08010998681c03020046860e018101d0b1a18601c03020044860f0700c020b1218000b0201810025182643824040098c8300e018102f6
  | 6, 0, 1 => 0x9e8c0380601059988300e01810026000701002132514601c9e0181002600018100233251676300e01810026184e83806040098601c030205e156180700c081f8bd8c81e0e018101760e4900c08011a18600604008cce56020704806040098601c040084c6a6000700c082e85d43c360e01804166
  | 6, 0, 2 => 0xf10c1606040098f50a0e018100260e0181023012518380604008d46867e8700cb9040098606c0e0900c4160e018105d010dd83c1c0346c10026180700c08011398613f0e01810026180900c9704009860084e8084c666180700c089f0098601c040084cb36180181002332cd838065c82004166
  | 6, 0, 3 => 0x180700c080b8dd8609b03021ce026180e80c08014a583806040082c94649871b608010998601c031bc041660e0213a02131a18601c248082c266181240c020b199800a20e018100251807092080112183cc90e020042661817c0c08010998382423820042661211c0c0801199800040302040025
  | 6, 0, 4 => 0x18154380604009a84300e01810026000c13606010594001e0e0203a2650e1240c020b1a1838240302410026000c03801030094f4300325c10026180700c020b50580030010584c665a00c03806010598000b03024100250024c3808010994009303020046651802004264519983c1c0081812026
  | 6, 0, 5 => 0x700c08050dd4601c03020048a61832d3608010998380801099146860f0700cca040098601c118082c2660f0700c090105986006118082c6660f0c016080109983c3005b2c100266a8700cdb040098601c0408c044860e018100a010dd9261c0302046026180704806012198601c1201950026
  | 6, 0, 6 => 0x1850c3806040098600b0e0082c486498c03806040758601c040084d2960e01810021b9358606c0e018048a60d0700c0801099860e10e01804166180704808119059261c03020041660e01972080140d8001c010584c685180700c085e0098000601058cc6850f0700c08118758f4c90e0900c026
  | 6, 0, 7 => 0x180700c08015158600b0e018104b6320c038060407583c1c92018100263d0700c090400983c360e020042660007816060405d43926030200437665a6c0c08011a190e1e0e018041660e01846020b1a183c0403024100260001048060400943c1c030203a166180704806040bd8601ca201804166
  | 6, 0, 8 => 0xf02c0c08010dd8601c030203a156a424c3808010998601c030207e1d60f070560604009838cb0302004ba6180700d3901059838060400a52686850c0382403009a7a300e020042669e8c00c080119983c1c1201810176000700c420e85968e300e0181002618070480601121a8c1e0e01810026
  | 6, 0, 9 => 0xf070109d010998601c030229402618070de080109983c1c0302004b361826438080e89983806210082c486498701002132518001e1d018041651826c0c08013c9a181c03108041669e8c21c060400983c1c0302004e560f0700c08011a9992300e09046026180700c08015258601c0302096156
  | 6, 0, 10 => 0xc03824118754a21e0581810026648700ca80400983c7a0e01810176180700c8b0122997c6c0e018100260007816240400943806040084c376180729806040098001c03020041350e32c0c08010dd83c1c0302014026a58c03806010598601c1208c048665f02c3806040099a8d00e01810026
  | 6, 0, 11 => 0xf07012080109986008118084c666180700c08a78098614e0e02004266000c0681c12009438062146c10026180700c8b040758601c24818100260f0700c08011358f4300e0900c4160e018de08011a18601c040084d4d60f070920601059800304d82004265180e83824030098001e0e018100a5
  | 6, 0, 12 => 0x180200416131998009b0302004685180700d51040098741c0310804166181b038db010998001e0e0082c265000200426331a14609b0302046026180704806738098601c03022a0026181b03849030099440b0e01810026184303824118098001a0e018100250f0724c060400983c1c040084c8a6
  | 6, 0, 13 => 0x180900c08012c990e1e0e020042660587048420400983c1c0308c041660e0204602131a19266c0e02004266030204602331a18609b03020041664982c3808010998601c00818100261b0c03824118099441c0302004156000786806040096a4300e0900c0263a0700c08011a99901c6581810026
  | 6, 0, 14 => 0xe4913c0604009860a40302004f26438c03824030098601c044e4042661801811390119983808010584c686030200416331a18601c030215c026000c03806040cd526300e018041660007084080e8994601c040084d5360001884080e9994d81c0336c046861802c3924040098001c0302004ba5
  | 6, 0, 15 => 0x180700cfe040098601c030082c156000103806040754601c030fc041660f4f43806040099981c0302004156660700c081f809a181c21020042663d0c03806012298600b0e020046a6aa0c03806010598380621020461d6181b0382403075838066d82004376320c038060105983c300e0183a166
  | 6, 1, 0 => 0x180700c08015558161c1211c10026180700c082e85d860990e0082c26649871160801099926990e01810026a40c038080109983c7a0e018ba0260e4900c420400997c1c120181002618071a2020b09986006688082c666180704806042ed8601c030082cb761a0700c420400983806210203a166
  | 6, 1, 1 => 0xe108109d010998601c12020461d6180700c8b010598001c0302004185181b0740604009aae300e01810026003203806040096a4c90e018100260e0188408011a99921c03024100260e019a2020b1a1860064bb6010026001283806040096ac300e090460260f0e80c0801059aa4300e09046026
  | 6, 1, 2 => 0x498c00c0801199ab4300e018100261826438084e809860340e090100260f0700c8504009834930e01810026000700c090407550ec90e0181002649870480801099860430e018107160f0701023010998606c0e018050361b0c00c9704009944300e01810026180701159010998601c0302005586
  | 6, 1, 3 => 0x66070480604009a2e040e01810026320c038080109983842040084c8a60f0c038080e8998f4300e1240c02665a79360604009861244f81810026180700c08ad80983c1c040082c266180704806118098392423818100260e1240c42010598601c0f81810026000c0485f118094600b0302410026
  | 6, 1, 4 => 0xf0700c089c8098389e0302004266180700c08015718601c040fc042661b0700c09040098601c65820041563d24c3808010998601c0302014376000000806040750c8300e018103160e11c0c08011a983c0b03020ba0260e01a3710040098601c12018041660007084020b09940006210082c665
  | 6, 1, 5 => 0xab0c03806041058380621020052960001038060105943c300581810176180700c080131d800048601810025180700c08015758941c03020049461802c3806040cd834990e02004266620700c08012299d6300e0180416665a6c0c4204009838062108c04166000c03824378094601c030f010026
  | 6, 1, 6 => 0xe32c560604009800300325c04165180700cdb0434583c1c0334404166001d0380604009400301208c04665180700ccf040098c81c03020043761807048490105983c1c030203a376180701002132b5800300e018821653d0c038240307583806040082a68618019b6970105983806040fc04686
  | 6, 1, 7 => 0x180700c020b5858001c00818120250f0c0740601059800df0e01810025183b4380604009ac0300e018100261857c3806040098606c0e019a20260f0d838060405d8601c4582004266180191608011998601c030202e2664c8701002131a18601c0357810026000000c08010611be1c0336c10026
  | 6, 1, 8 => 0x1810c38061f8098001c03024041650045c0806040094601c030090c8a6180700c080158983806211bc100260f0c03806040298380645820046863d0c0be06040098601c1208c041660027936060400943c300589010026180700c080104d83c1c3e01810026320783809040098001c1208c04685
  | 6, 1, 9 => 0x180700d66040098601c03020056560f0c038020b0998601c030203a866180700ca80407590e1c03024100260f24c3806040098009b0310810025181d8380604009834300e018100260e11c0c08010998601c120200426600108100213199461640e01810026180700c080149d861630e02004266
  | 6, 1, 10 => 0x180700c080159d80c42040082c6660001038080109943c1c03024101760f02c0c080109983c0b6581810026360700c426d809800c40e0200426500000080601059000300e0185e1650f0c0680604009838420408c042660310810230119980004030241002518090be08118098606c0e09004266
  | 6, 1, 11 => 0x180700c080e9218081c0302046026181c80c08011a9800304b8200426518070486f04009861370e018100260002c0c08010dd400300e020822650f0700c08012dd8001e0e0182e165000705606040094d81c1201804686b48c00c9704009860db4b82004266180700d680400983842040082c266
  | 6, 1, 12 => 0x180700c08014e1860064b82046026180700c08160098081c0302004166180700d6c040098001e0e018100e50f0700c020b0dd80cdb4b82004686181b03824378098601c03020464164387838060405da14300e018101d6180700c1d0b0998601c03022d60260e0900c08010ddad4300e01810026
  | 6, 1, 13 => 0x3d0700c08010dd8001c03020044d50f0700c8b0400983c1c0302005116180700c08015b9992930e02004266180192e080105983924032e410026180901023011998601c030208216618070488b01099800064b82004685000783824118094001e05824100250f0700c08012b5ada300e01810026
  | 6, 1, 14 => 0xc038241f8094601c03020056f60024c38080e8996346c0e018100260e01812081180983c0b0336c10026640c03806040098341e0e020042660e0901023011a1838010302410026180700c08014a18603a0e018101d6288783806010598f4301217c0c0260e01884d1010598001c0482004265
  | 6, 1, 15 => 0x180700c08490098001e030207e025180700c09040759270c0e0200426600071b806010594601c030090c166180700ca801059800000202004264289e8380604009838060482004166850c0384903009800300e0205e2650f0700c08015c1860d40e01804166180709206011219a8cc0e01810026
  | 6, 2, 0 => 0x180192e080140d86c930e0200426675878380604009800040302046025360713c06040098600651820460263d3243806010598601c03020462f60007838080b8994161c4f018100261807248d804009aac300e018101d6180700c080ea29860720e01810026a90c03806040758001e0302004155
  | 6, 2, 1 => 0x1802c380617859816cc0e018102f60f0701002130dd860430e09046026000100c080105950e1e0e018ba026438c03806040758601c03360041660f0700c081185d8601c030205e1663d0c03824010998f43012018046665ea4c38060400983c1c03020ba1d64387838060416986006040744c666
  | 6, 2, 2 => 0x180704806208598600b0e22c10026180700d72040098380621020041560e01884081f809861710e01810026320c038060405d83806040744c686180700416131a99261c0302004e560f0700c080b8598007a0e018ba025180704806119058601c030082c486ab0c03806042ed8603a0e1240c026
  | 6, 2, 3 => 0xe125b80604009838066da14100261807092020b121860990302004156180700c08015d58e8300e018100260f0704808118099321c21020042663d428380601059838065c82004266180700d74040098a21e0e020042661802d3206040098e81c120181002649870109d01099861730e02004266
  | 6, 2, 4 => 0x180715008010998600654020046660024c38020b0994601c00818120260e018100213251838cb03020049464987010bc01099860242f81810416180709206040758001c03214100256f8c03806040099261c040084c8a6183503808010998601c03274041660007048421180946c302f81810026
  | 6, 2, 5 => 0x1807046020b1219a81c03020046860e0913c06040098601c120207e02618019b608012858601c0339c041663d3243808010998601c658213a2663d3240c08011998601c0308c048a6360708e0604009838062122c10026180701002430998161c2381810026000c0e4060400946006040090c666
  | 6, 2, 6 => 0x18019b008011998c81e05818100261810c38060410583806040090c686ab0c03806010598601c030082c8a610810380604009aa4300e01804166000c00c08012854600b0e0907e026180700cca040098601c0302404166180700cdb014a5800300e08c046a54e0719606040098601c1202004156
  | 6, 2, 7 => 0xf02c0c081f80986006010584c6661807196020b099860cb030082c666180701002240998600604008906660e019b608014719261c0302004266498719606040098600b0e0205e2660e3700c08010599921c0302004376184913606040098001c0302005085003303806010594601c6c02004266
  | 6, 2, 8 => 0x360700cdb5c809a8c300e01810026181b038060e85983c7a0e0900c0261802c38060e859838066c02004686000700c080147143c1c030203a26600070484711809416cc0e018101d6438c0380601059a14300e02004266bb0c038060400983c1c0317404166850c00c080119983c0b0302004156
  | 6, 2, 9 => 0xc0be060105946c3087018100260e32c0c020b1a1838060400890686181b03924030098601cbc01810026ab0c0be06040098001c030203a375058700c08179a18601c12018101761807048082089997a300e01810026180900c08209998d81c1201884026180700c08bb809988300e02004266
  | 6, 2, 10 => 0x180700d4a010598606c0e018046a6184040c080140d8380604820041360e0900c08209a180c426da5c10026180700c08011a98f41c03020ba0260e019b608012518801c120181002618072f206040098600b0302004376180700c084ebc983c300e0182e1661807056060400983806010584c686
  | 6, 2, 11 => 0x1827c4806040098601c0341c100261810c3806040bd800300e018100a5180700c020b3c983c300e090460261b0700c08010dd80093040084c6651807092061180983c300582410026180700c080500983c300e018100e600018849704009460060427404666001903809040094603a0e02004266
  | 6, 2, 12 => 0xe0908408118098601c048200426618071b6020b09980021020181002518019b6020b1998d81c1211c0c026180709208011a9800000f018102f4498700cdb040099261c0408c04266180700c0801135838060427404686180709206010598601c0439c042661d0700c08011a1860060439c04666
  | 6, 2, 13 => 0xc038020b0994001c0302004a65003303808010994601c042f0042660f0700c0801219800930e018100250f0700ca80400983c360e02410026ab0c03808010998601c930181002618070100213229aac300302004666a90c0380801099860060400914666a90c00c0801199ad2300e01804166
  | 6, 2, 14 => 0xe0181002451a190e300e02004266180e83806688098601c0308c04166180700c8b011a983c1c03020050f60f070105d010999981c03020460260e019b6020b1a1860cb040084c66618070480611875926300e0203a2660e01810e7011a18606c0e0084c8a60f02c4806040099261c040082c266
  | 6, 2, 15 => 0x9e8c136060400983c300302004156020700c080106183c30030207e026660700c08010598601c1246c46026180d03824030098601c120183a1660f0707a06040098606c0e0203a2663d0c0161c1200983c1c03360100261802c38080e8998601c0408c046a61826c0c08010998001c0302410175
  | 6, 3, 0 => 0x700c020b0dd4161c030203a6860f1e8160604009860fd0e018041660f4283806040098380604820043760e01812081600983c1c030082c2660f0c038080b899816cc0e018041660f071960601059800302f82004265030200426331a1838cb040084c686658181002331a183c1c0302004486
  | 6, 3, 1 => 0x3d0c038060e85983806210203a266438700c08010dd8161c032e41002618090be0604075a90930e01810026180711602132298601cbd818100260017c0c08011a143c1c030227c026000001609040090605f03020460260f07048060410583824238204602618072f406040098d81c030203a686
  | 6, 3, 2 => 0xf0700c084e8098601c458203a266182643806040758601c2482004266181240c08011999261c0302004946288700c09040098601c1201804b36180700c0801221800300e09004865180700c08015f58601c03020057c6000c03824540094600604009e46661817c0c08010598d81c032e410026
  | 6, 3, 3 => 0x439443806040098f4300e018046a6a00c03806040098d81c0302004946181b0740601059860430e018101d60e0181002791a18161c0302004946182903806040098001a0e02004265180700c08015f9ad2300e02004266b48c00c0801199860db040084c6660f0700c080b8dd839246281810026
  | 6, 3, 4 => 0x181c84806040098f43096818100261853838060400983c1c0336c041660e36c1002131a180cdb04008cc686180724824118098601c03020054d60f0700c0873809838490302004686a10783806040099a81c4f01810026180d03824118098001e0e0040c025182919606040098601c0302005416
  | 6, 3, 5 => 0x21af83806040099a81c03108100261807010020b099860e10e018100261807048080e899800040302004185180900c080e999926300e0082c266000781606040bd43c3403020460260e01a5808012518601c03214100260f55838060400983c1c03020048a60f5483806040098601c0408c04266
  | 6, 3, 6 => 0x181b038020b0998382403020050860e018840801219860fd0e020042660e019b109040098600b0e0082c266058700c08012999266c0e018100261802c38cb010598601ca20181002605b3038080109983c1c65820042661802c380801121816cc0e32c100264982c3806040098601c1208c046a6
  | 6, 3, 7 => 0x58700c020b1a19901c0302004f261838c3806040099921c0302004b361802c382404105838cb4f01804166180700c080154d83824030203a686000c0388b012294001c040084c375000103806040354f4300e0084c8a6180704806014a5800870e018ba025180700c08129a98c81e0e018101d6
  | 6, 3, 8 => 0xe01884020b099838cb031080416618090be06010598380621020044860e01810020b0dd8001e1d01810025058700c42040bd83824032e41002649a64380801099838062136010026360700c020b1a18f4300e0203a26618090be06118098f430030203a6667e8700c08011a1838060408c04376
  | 6, 3, 9 => 0x182643806010598601c0400a06266180181002819998382403108104160e0900c08012518601c03020057f6498700c8b040098601c12018de0260f0700c08013c9a90300e01810026180700cdb68859800305201810025a58c03806040098601c030203a376180700ccf010598600b0e0213a026
  | 6, 3, 10 => 0x197297040094609a12018100260f071b60801099860430e018041660f324160604009861240325c1002621b30380604009860068da8c100260f070920604009860ed0e018041660336d7297040098601c12020048661857c3806010598601c03023000261807048a8040098601c458082c266
  | 6, 3, 11 => 0xe01884084e8098601c1236010026180704823010998741c0310810026180700c08209a9860240308c046661807048cb1180992630040084c6660e0181002819a18389e03021ce0260f350160604009a141c0302004b360d24c3808010998601c3e018100260f5a43806040098c8300e02410026
  | 6, 3, 12 => 0xe32d3c0801099838240308c046860e0188408738099969e03020046660f07048060407583c1c030215c0260e01812082e8098601c120082c266180900c020b1998000002018100d4000781606040754001c4f01804165498704806040098600b0e090102f6180700c08ac80983c1c0081810026
  | 6, 3, 13 => 0x180704806041c58601c1201a720260e0900c020b1a1aa8300e01810026360701002131a18380621020048a6620701002132298161c040084c686320783806010598161c65820046860e01884db01059838242381810416180700d810400990e1e0e0900c026180701002ae0998f4304d01810026
  | 6, 3, 14 => 0x3d0c038020b099800300e0182e1653d0c00c020b19980c42040084c6660e32c84080109983c1c030082cb766581884080119983c1c033f81002618071160801229860242f820042663d24c38060400983c360581810026438700c082e8098601c03024101761832c0c080135d800300e01810145
  | 6, 3, 15 => 0x1b0c038060e85990e300e018101761822c100213199860990e32c100260f0700c082e85da14300e0183a1661802c3808013c98d81c03108101d6180700c1d0b1218161c03108101d60d26438060400983c7a0e018101d61807010d1010998600604344046660f02c0806040098601c0302004b76
  | 6, 4, 0 => 0xab8783806040098601c030204a026000c0382411809438060434404686020700c08010998081c65818100261810c380801099800300582410025180700c08012b58389e0302004f26620700c08010998005f0310810025000c03806040394485f0302004686180700c020b0dd8601c1236c46026
  | 6, 4, 1 => 0x713c08010994603a0e0183a166000d83809040094009e0302004665288c03806010598861c0302004686000708e0601059460064b82004266180700c8b040098601c0302005116000c03806040954388b040084c686180704808012299321c03020046860f0700c080140d8601c0302082266
  | 6, 4, 2 => 0xf0c03801030098389e03020460261810c386f040098f4300e091500260f0704806118098600b0e090101d60e1240c4204009860244d818100260f0703e060400983c0b03024100260f24c3808010999fb1a0e01810026ad078380604009834300e0200426618090100213199838062102004f26
  | 6, 4, 3 => 0x320783806040c5838cb03024100260e2780c08010598601c92019ce026000707a060400943c1c12018041660011cbe060400943824040084c686120181002331a18601c03020057061858c3806040098c81e0e02004266000c00c080135d438426d820042660007816060105940c426d82004666
  | 6, 4, 4 => 0x180700c080160d9261c030203a2663d0c13606040099d6300e01810026020700cdb040099d61e0e018041660e01810021bc9d800300e0202e265180700d82040098f430040084c6660f0c01606040bd83c1c030f01002643878160604009861040e018100260f0700c08050dd838060482004266
  | 6, 4, 5 => 0x180701002130dd8601cb6020042661807116081180990e300e018ba0261b0c038080e89986c30030203a666180700c081185d8601c03021a3036c20c03806040098601c03020ba1d6438c03806041698382403108101d60031038060400943c1c0302004c76180d03806040758601c120187e026
  | 6, 4, 6 => 0xf071160801099838065cb60100260f0700c080b8998601c030202e1660f0700c08688098d81c0310804166180704849040099fa1c0310810026058700c420105983c7a0e018041660f0701002132b5800040302004265000119606040094601c030205e2666f8700c080140d8601c0361410026
  | 6, 4, 7 => 0xe11c0c08118098601c12020460260f0700c080104d8601c1201916026180701002134a18601c0346c04166180700c080eacd8a2300e02004266180700c08015858001c030203a9450f0c07406040098001c030202e375000708e0801099400470302004665180700c080eb958601c030203a6a6
  | 6, 4, 8 => 0xf0700c080149d8384703020041666802c3806040098001e0582004265181b03824118098382423818101d60007816cb040096181c03020049461802c3824118098601c0342c100260e125b80601059992300e0082c266648c00c020b1998601c030082d7560e01812db04009992930e01810026
  | 6, 4, 9 => 0xc00c1d0b19943c1c035981002605871969e04009800930e018101d518070101d1322983c0b0302046026180701092010998341e0e018100261807004860b0998600b0e090041660e01884080140d83c1c120200426618070100243121816cc0e090100260e01810024a4ad8601c248183a166
  | 6, 4, 10 => 0x498700c020b0998161c65908100260f1e83808010998001c030742c6851843038020b09983824031084602649c303806040098601c0308c3a1660f0c016060407597a930e020042660f02c0c080105986c304d01810026184043806040098a21c0302004376000100cdb04009400300e0742c265
  | 6, 4, 11 => 0x1b0c038020b09986c30030082c666180704806040518601c03174041661b24c380604009838240310804166180700c080eca5a14300e0082c2660e019b6b901059a1430030082c666180d03806010598d81c2102004266180d21806040098601c010589026605870840801099860060105890666
  | 6, 4, 12 => 0x180e838066d809861120e0181002618072360801099860068d820046660e3144806040098600b4c820042660e0180416241a183c1c0302058026180700c23011a9a181c030082c686180700d770105983c360e018101d6000700cb9010594601c9201804166c30c0380604009ad2309681810026
  | 6, 4, 13 => 0xe018118901251861242f81810026180e838020b0998601c0302310026498700c084e809861730e01810026000700c020b25159230040084c6661217c0c4204009aac300e2a0100260e1f00c0904009838068802046026000c03849011214601c030082ce56180700c080161d8601c030082c6a6
  | 6, 4, 14 => 0x180700d070105983cc90e01804166020700c08100098601c118084c8a60e0908e06010598601c03020058a618070480604095838424582004266184040cdb040099321c0310810026180700c6f04075838068d82004686ab0c13406040098380621021a20260e0908e06118098601c4e8082c266
  | 6, 4, 15 => 0xc00c08012c94601c0408c3a2660f0700c0904075860060408c3a6660024c3806010594161c1202004686180700416132299261c0302178026498700c0801229860990e22c10026180700c080144d8861c0310810026000c20206040094605f03020046a61d0700c020b1a180030040744c665
  | 6, 5, 0 => 0x18070101d0b099848472f8181002618018101d0b199800300e018104b51807196060427592606040084c666498719608010998001e0e0183a165180731606040098001c040744c68500018101d331a14601c03020960263d0c03824118098c81c0302410026180700c0801219800300e09046415
  | 6, 5, 1 => 0x43878380604075838060408c3a68618072480801099861240302004666ab0c038069c809860cb4d818041661b0c01002131998601c03020050f618070105d01099838241e818100260f0c016060105983824210200426612018840801199838db5c82004266180d038080109980cdb5c82004666
  | 6, 5, 2 => 0x601c1e818100265e8c03808010998601c0302005146860701002131a186c304d8181002600071720801099400065c82004665
  | 7, 0, 0 => 0x18071960604009e4e00180700c087380980000498701002132800601c030213a026000c0741c0302004c36180700c089c809cf4300e0900c08013800601c120181041600428601c0302004c00180700c020b099800300e32c0c020b3000601c03020044861b0c038066d82004e300e018100213229c0030058700c0817b0c0681c0302046027
  | 7, 0, 1 => 0xc0d81c030203ac001802c38060407580087180700c080130003c1c03020ba026000c00c0801098ccc0018071960801099800306581810023330c1a80b0e0181002700000601c030082cac9181b0380604009c0156180700c08013000601c03020048a6648c0161c0302004e00a90c0380604009800300e0181208013000601c0336c04166
  | 7, 0, 2 => 0xc038db040084cc0018019b60801199800300e1240c080135a4601c0336c10027000c0380604009e4c36181b0380604009c6c30058700c08013878601c0302004377320d8601c0302004e300e01810020b099c601c6581810020b38003c300e01810176000700c0801098d0c000e32c0c08011a18601c0302046021338c038cb0302046027
  | 7, 0, 3 => 0xc1fa1c0302004c001802c3806010598001e0e018100213300016cc0e018100260007838cb0302004c00180700c0801059860fd0e019b608013800601c12018101d6180700cdb040082ce00180700c08118098001c0336c10023430c038066d8204602700000601c040084cac918070480604009ca21e180700c08013802d2300e01810026
  | 7, 0, 4 => 0xab0c038240302004e001802c38cb04009800300e0900c2301300126300e02004266182643806040084ce000f0700cdb04009800300e018100281b0c038066d820050373d0c2181c0302004e003d0c038060407586c300e0900c08013a1c606c0e018100273d0c038065402004e00000700c08010dd4610c0e0900c08013800606c0e01804166
  | 7, 0, 5 => 0x1e8601c030082cc000e0188408010998001c65818840801300060242f81810026ab1e8601c0302004e30360700c0801059c600b0e01810020b3878601c03020ba027001b0380604008d0c00058700c08011a18606c0e01810230138c0161c030204602700071969e0302004c001807048060105980030360701002133000600b0e02004266
  | 7, 0, 6 => 0x1e8601c040084cc003d0c00c08011998601c1201810020b3da4f4300e0181002700070480604008d0c00320783806040098601c12018102301380038062136c10026000c03824040084cc00180900c080119980030218700c0801321cf4300e01810027000c0388b040084cc0018264380604009800300e01810d10130c1fa6c0e01810027
  | 7, 0, 7 => 0xc2181c030082cc00000c038060e85943c300e019b6080138003c1c1201810026000003c0b0302004a30219b0380604009c00c9180700c020b30c0860b0e0181002700144601c0302004c3618430380604009cf4300e01810020b3800601c0302004376000d8601c030203ac7a180700c0811809c3c300e0181002133878601c6581810027
  | 7, 0, 8 => 0x600604074cca001802c382404009992300e0181023013800603a0e018041661810c38240302004e00648c0380801099800c9180181002333000601c0346c100261807248cb0302004e001b0c03806010598010a180700c020b35586c300e01810027001b038062102004c00180700c020b1218000b0e01884080130003c7a0e01810026
  | 7, 0, 9 => 0xd8601c040084cc001b0c00c08011998c81e180700c08013800601c03020ba0260007048062102004c000e019b6b904009800301a0700c08013000601c030203a1661807248066d82004e00498700c0801099800000e018101d342800610c0e02004266000c038060408c3ac300e018102301219d92300e01810020b380000300e0203a265
  | 7, 0, 10 => 0x7048470302004d3d18071960604009c00300e0213a02133000601c0302004b360000038060400928a300e32c0c0801099c6c300e01810020b3c28601c0302004167000c0380604009cac00180700c08011a98601c0302004162438d8601c0302046027184303806040082ce00860700c08011a1800300e4900c080130c2181c0302046027
  | 7, 0, 11 => 0xc038060400a52c300e019b60801099c3c300e0900c08013800001c030082c685000c1969b0302004c00180700c23010598001e1802c0c08013548601c0302046027000003c1c030203aa00000c038020b0994000018018041633280000930e01810025000c038080109914c301d0700c0801059c00300e1240c020b30003cc90e01810026
  | 7, 0, 12 => 0x700c0811808d0c001807010020b09980030030200416333000606c0e019b6026000003c1c030082ca00000701002131a140000030200466342800601c0408c042660007838060482004c00180181023011998601c2481810020b38000030040084c665000c038063782004c009e8c03806040098001e1b0700c08013000601c0302004266
  | 7, 0, 13 => 0x3c1c040084ca00180700cd1010598601c1201810023538c0d81c0302004267181b038cb0302004e30058700c0801099c600b0e32c0c080138c0d81c03020052970043038062102004c300e490480604009d26300e0181002133800601c0302272026000700c0801058d0c00000700c42040754601c0302046020b38010e1e0e01810026
  | 7, 0, 14 => 0xc1321c040084cc300e0900c0801099c601c1232c0c08013800601c0302004156000c03806040fc04c00000700c420105940064180700c080130003c300e018101d6181b038066d82004e000f0700c08010598600b0e019b60801380126300e018100263d0c038060400966e300e019160801099c001e0e01810230130c0d81c031bc10027
  | 7, 0, 15 => 0x3d0c038066d82004e000001038060400950e1e180700c0801380038062102046026000c0d81c1201804c000f0c038060105983c300e0181208013800601c1201810026000003842040084ca00000188408011994601c12019b608013800601c0322c100263d0c03806040084ce7a18071960604009c601c03021a2020b380000300e09046025
  | 7, 1, 0 => 0xf0c03806040082ce3005870480604009c00000f0700c080ba8c1a81c65818100270f0c038060408c04e0000000080604009192300e01810021338003c300e020042661b0c0380604009cae00000700c0904009400300e09010230130c0161c03020041571802c3806040fc04e0018019b697040098c830058700c0801380038062102004166
  | 7, 1, 1 => 0x180700c084e8084ce00180700c0801219800300e019500801300060d40e018100269e8d8601c0302004e002887838060400986c300e01810021338d8601c6581810027180700d1b0408c04e7a181b0380604009cf430058700c080138c2181c0302004267000783806040086ec003d0c0382403009800300e018101d1330c0d81c1201810027
  | 7, 1, 2 => 0xc038066c02004c300e32c0c0873809c601c0336db008013800f4c90e01810026
  | 8, 0, 0 => 0x1802c380604009800300e01810025180700cdb040098601c03020042661807196060400983c300e01810026000700c42040094001e0e01810025180700c08010598001c0302004685180700c0811809800300e02004265000c00c0801199400300e018041651b0c03806040098610c0e01810026
  | 8, 0, 1 => 0x300e018101d5648c03806040098f4300e01810026180704806040098606c0e01810026
  | 9, 0, 0 => 0x300e01810025
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x53f501d758b5f8aac0afe2bf8bf80084086000070076cffffe1d4000078a
  | 0, 1 => 0xaddae1d7f8ff80000000001489478afe2ffe2807007ffd62d6002b76b875
  | 0, 2 => 0x1c00001489478a01d001d7f8ff89329d29ffca74a075d62d7e29efde7ff
  | 0, 3 => 0xfffffe2bffff800fe3fe24fe03e800d62d61d7ffff87501d01ffc07407ff
  | 0, 4 => 0x1c00190a74a07501c01db3fffffff84086003f8bf800ffffe1d6b02b800
  | 0, 5 => 0x1c23f8bf80001d01ffe1021800d7ed60000700064fe2ffe294894000
  | 0, 6 => 0x1ffffff5f8aac0ae003f03f800fe2fe20a102180001c01c23ffc1000
  | 0, 7 => 0xac0ae003f8bf800ffffe00358b5800522501d7e8bef8ad62d600000007ff
  | 0, 8 => 0xfff04000a00a78afe2ae000074077dffffffff588100001c01db3ffff800
  | 0, 9 => 0xd62860000fc07ff00001e2bffff87501d01df7e03ef8ad62d7e29489478a
  | 0, 10 => 0x1c01fbb5ff5875fe2fe000074007501c00000a74a78afffffdb2b76bf8a
  | 0, 11 => 0xf80fa003f03f800addae003f8bff8a00001c200700064fe2fe000000078a
  | 0, 12 => 0x1c001901fc17ff53f51ffffffff8a53f51ffc000078a00001c20a04a7ff
  | 0, 13 => 0xd40d6003f03f80000001ffff77f875fe3fe044000000029d29ffc003efff
  | 0, 14 => 0xffffe003f8ab80001c01fbbffc1000fe2fe20be03e80001c01db00000708
  | 0, 15 => 0xfe2ffe2bf8ff811000000035fb5f6c01d001d7ffeb875d62d600007407ff
  | 1, 0 => 0xffffe1d5efde7ffaddae00007547fffbffbffc074077dfe2fe20bf8bf800
  | 1, 1 => 0xd40d6000070007501c01fb80000000addae1d4a74a07501d01ffd4fd47ff
  | 1, 2 => 0xa80aa0034034800000fbffc0034f8afff2c1d6a76a875fa2fa002b76bfff
  | 1, 3 => 0xf80fa0035f8100029d29df7ffbf800d00d2003e03e800f9dfa1d548947ff
  | 1, 4 => 0xf80fbdf4003ef8affffe047e07e81180082003ffc107505d05df41741000
  | 1, 5 => 0xadd2c1d6b76b86429d28003ffdf09300001df7ffeb875fff0400358a1800
  | 1, 6 => 0x52250000070077dfe3fe20bf8ff89300051e281fc17fff80fa003ffff875
  | 1, 7 => 0xfe22c003ffc1000fffae1d6b74b07501c01db00034feeadd04003f8cb011
  | 1, 8 => 0x52251ffeb74b075fff04003ffcb07500083c20070077dfff2c1d407007ee
  | 1, 9 => 0xd22d3e280700708000d3e2bf881000d7ed7fbab76bffffff05db3ffcb011
  | 1, 10 => 0x7e05fbbe8fe893fddfe003ffbffeeffffe20be8be88253e51fbbff81000
  | 1, 11 => 0xfff5420aa02a80007e040035881000addafdf7f8ff811fffffdf61021f08
  | 1, 12 => 0x85c8619000007ff000281d7e03e811fbffbffc0020f6cfa2fbe2800007ee
  | 1, 13 => 0x1d01df7ffcb075fe2ffe2be03effffffffe2bf881000d62860000040093
  | 1, 14 => 0xa80fa0021021800fff2c1d7589508207f04000a04a011d7f041d4070076c
  | 1, 15 => 0xfbfff58b5f08fddffdf4003480001c01db2b741000fff7c3dfffcb075
  | 2, 0 => 0xd6255e2be07e811fff04047f03ff08522502081fc1075fa2fa20bffc1075
  | 2, 1 => 0x1e2be034800fff0420be73ef6cac0afc23ffd578a84004000003efff
  | 2, 2 => 0xffeffdb3ffc100007f05ffcafca7ff29d79fffe03e875000001d61701000
  | 2, 3 => 0xf80fbfb8003ef7dd7e04000002af7d85c87db3f741000ffffe003e03e800
  | 2, 4 => 0x1d758b5ffffff2c047ffffffff80fa20be03e875adcae1935881000
  | 2, 5 => 0x85c86002b72bf6cf80aa002b77ffff000820001fc17ff02201e28a74a075
  | 2, 6 => 0xf80fbe2bffd5082fe3fe24c1fc17ee05c05db0003efee07f05df75895082
  | 2, 7 => 0xfddfe002b76b800fffd7fbb5fa1f6cfff86193f775800add860000740075
  | 2, 8 => 0xfffd6003fffffee52279fff5fb5feefdcfe193fffffff52251e2bfff5f8a
  | 2, 9 => 0x3e01fbbe77e87529d281d758b5f8afff55fb9489478a00028047ffcb77d
  | 2, 10 => 0xffffe003fffffff00079fffffd578a29d281d7ffe1800d40d7c2007147ee
  | 2, 11 => 0xfbefbfbab76b87500100044a74a0757bf79ffffffff7d29d29df54894082
  | 2, 12 => 0x7a37824eb76bf6c00051e2bf73ff6cfddfe1d4000000052251e2bffe1f08
  | 2, 13 => 0x2200208088078afff87db2b76bf7dadcae193ffdf7fffffafdf6b761f08
  | 2, 14 => 0x53e51fbbfffffff52251e2ab72bf6cf9dfbdf6b761f6cfffffffc0000093
  | 2, 15 => 0x7bf783dc00140827a379e6ca04a011d62d7e2b58b5f8ad5cd61935735f6c
  | 3, 0 => 0x3ffeb800addae1d7ffc178a0000000358a1f08addae1d4070a77d
  | 3, 1 => 0xd7e86190000a07501cd3fbab761864
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5a05fec31a31fb0a5fa013ffe3e6409cf9e6ff9f3876ce78e7fc39e39ff0
  | 0, 1 => 0xbdfb813c60c6000e78e19010811fb0ff8fffc39f39fffc68c180296299f0
  | 0, 2 => 0xe7ce190169d660f0070003c00018903973e7fc84099f0defd983d8c18640
  | 0, 3 => 0xe78e7fc3fffe6401831e24fe43e240c68c183ffffe64fe7fe7ffc01c19bf
  | 0, 4 => 0xe7ce1930e5ce04fffff9dbf9e39ff0848866c3fffe64fff8fffc29628040
  | 0, 5 => 0xe78e1d83fffe640000066c21220000e7ce19039e38760ffff993d6816600
  | 0, 6 => 0x66fffff1fb0e78e1903f63fbf01801e2439e38640e7ce1d83ffc0400
  | 0, 7 => 0xa58a67c39e38640e78e19031a31fb05a75fec3edfe64fdefd98039e39fff
  | 0, 8 => 0xe7801000e40f9f0e78e19039f39ffcff8fffc31a00400e78e1d83fe3e640
  | 0, 9 => 0xe78e190009c040f000066c39e39ff0e7fe1dbfe43fbf0defdfefd0810600
  | 0, 10 => 0x4066f31bf060fff8fffc000019b0e78e1900e5cf9f0ffff9db2962804f
  | 0, 11 => 0xe10e0903f63e240a58a01039e39ff0e78e1d839f38760e78e190001c000f
  | 0, 12 => 0xe78e1d801bc1dbf1871e6ffffffff05a75fefc61c600fe7ce1db060c79bf
  | 0, 13 => 0xc48c6ec3fe3e6401871e6fff63fbf0ffbf990c61c600f1871e6fc003fbff
  | 0, 14 => 0xe7ce1903fe29df0e7ce7ff3ffc640fff8f9903e5fe24fe78e1d839f3864c
  | 0, 15 => 0xe78e7fc06007890e7ce19039f3876c1871803fffe9df0e78e190000019bf
  | 1, 0 => 0xffffffc1edde64fe7ce190061c79bfe30e190001019bcffbf990c6006000
  | 1, 1 => 0xc68c18039f39ff0e7fe1dbf9e38640bdfbe7fc84080401871e6fd69d660f
  | 1, 2 => 0xe10e0903e43e240000e6ff00031bb0fff3913e8428040fb7f990297e99ff
  | 1, 3 => 0xe10e09039f00400ffff9dbfff3e640e10e0903e438240f97f893c60c79bf
  | 1, 4 => 0xf90feff0003fbf0ffff990fe4fe243e10e0903ffc040f06c076f01b00400
  | 1, 5 => 0xe7c21132962816039738103ffc6403000066f3ffe8440fff1900f1a21db0
  | 1, 6 => 0x5a7598039f3876f1831e24060078900005883c1a01db0f90f893ffffe640
  | 1, 7 => 0xff839103fe00400fffbf7fe9608040e7ce1d800039bfce7c010037ac6403
  | 1, 8 => 0x5a75feffffce44fe7c01003ffc8440000c6ec39f39ffce78211039f3876f
  | 1, 9 => 0xc20c18039f3864c000deefffe00400e7ce7ff296299fffffe1db3ffc6403
  | 1, 10 => 0x6c076f3e4fe243ffcf9903ff3fffcffff990fe43e240ffff9dbfff00400
  | 1, 11 => 0xfff1900fe43e24006c010037bc0400e7ce7ff060c7890ffcffff31a31fb0
  | 1, 12 => 0xa58a67c000019b00003813fe43e243fb7f993c0039bfcfb0f990000019bc
  | 1, 13 => 0xe7ce1db3ffc844cffffffffe43fbf0ffff993fffc0400c688100000c1893
  | 1, 14 => 0xa10e09031a30600fffa15837ac64030680100060c6003c6f0103f9ff876f
  | 1, 15 => 0xfefc31a30720ffcffff38438240e7cf9dbfffc0400fff3913fffce440
  | 2, 0 => 0xc6841803e43e240fff0100ffe3fff01831800c1bc040ff93f890fffc0400
  | 2, 1 => 0x3fe438240fff0100fff3e76ce78e7fc3ffd660fc68010000039bf0
  | 2, 2 => 0xffcf9db3ffc040f06f076c0edce44f3977893fe43e24f0000003f9f00400
  | 2, 3 => 0xf90feff0003fbfcfff010000039bfce7ce7ff3ff00400ffff993fe4fe243
  | 2, 4 => 0x66c31a31fbffff010039f39ffcf90f890fe43fbf0a58a05837bc640f
  | 2, 5 => 0xe7ce19039f3876cf90e09029639bf0000866c01b01dbc0270103ce5c8040
  | 2, 6 => 0xf90f893fffc0400183062401bc1dbc06c076f0003fbfc06f076f31a00400
  | 2, 7 => 0xfd8fefc296299f0fffe7ff39f39ffcfffa77c3f631bb0a58866c00000000
  | 2, 8 => 0xfffc7ec3ffffffc5a77993fffffffffd8fefc3ffffff05a741803fff7fbf
  | 2, 9 => 0xe7fe1dbfe43e240390381031bf1fbfffff9dbf1a307200001800ffffe76f
  | 2, 10 => 0xffffffc3fff9ff00007893fffd060021420133ffe1db0c68c7ec39f3e76f
  | 2, 11 => 0xffff9dbef6ef9f30030000e9628160ffff9dbfffffffce7ce1db00000000
  | 2, 12 => 0x1831800f9f3876c00040803ff3fffcfdffeffc000600f42441833fff1fb0
  | 2, 13 => 0x30000c0800400fffe7ff3fffffffa58a67c3ffde64ffffe7ff39f31fb0
  | 2, 14 => 0xe7ce1db3fff9ffc5a0598039f39ffcffff9dbf9f39ffcffcffff00001893
  | 2, 15 => 0x3973813c00060035a75983c0000000c68dfeff7af7fb3e58e6fc39f39ffc
  | 3, 0 => 0x70003fffe9df0a58be7ffffc040f1831800f1a31fb0a5fa67ff9f3e76f
  | 3, 1 => 0xe7ca77c00008040e7ce7ff296299f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 396 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 396 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 396 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 396 then wireAt i else 0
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
  | 4 => 159
  | 5 => 1309
  | 6 => 1895
  | 7 => 437
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x539e99ae531ddd045250d0d452277c6351f32ff7516d62e24ed034ff4e3f69e94aa11fbe49993ff04960170945c490c5454d56a54513281843bcf1013ff6059c3ec8d0273e6da60239ac95d4378c2053376b780d36f059e8367dc42c35f495a535323bb132448d953072bf572f7b5a222e8a72132e0317432cee1f0d2c750c392a2c366a29aa5e342748d3c32614ed9a230cab6f21750bb61d652c0d1b1952a41ac144111aadde7d1a5879f71a37a61a19d61d211979475018e1c4f117aca5e515d9f1d21479a4d8145dd3c6134da69211b0648d100542240dc47fd00d2b9bea0ba6620e0b71a593081e5e3407dfc7eb079983b0066447e504af03750071f3c2
  | 4, 1 => 0xc5a97e5bc58dd44fc22e7384bdcea452bdc56bdbbada9adbbab31287b542038bb2947ef0b1e8c1afae4bb2e4ae30213dab6a45f8a9c62ffda8b6370ca6f255dba370c3b5a11fbf88a096efff9da2f30e9bc9b8249b24808998ff6fff96d6d6d5961b89a69451adff91cb8e2e91ad74428f7b34e68f5c35ab8ecdf5f88ebc3ee58c7ac8bf8949cf6f88a57e2485857a4183def035836e635f81d2e03881c73bd67f26ab837e4f190e7e01327a7e007c167b065f77758912c373b82461731df53c6bd0cf7f6bc37c4e6bb6f7dd6896620567be4dd66781828165794ac863aa3bb463a5f2c9617b8af0614344225abdcd3259c5618856dc2a2b546636ae53fc9e8c
  | 4, 2 => 0xfdf1190afd3d88a5fc448578fb0bc921f86acec7f715e20bf661921af593b0acf57b87eef0bb1db1efa6b972ef7e0fc9ec90a33ee7feb6d7e7ef0638e5dad575e5155ccae404fa58e391c0ece1364280e0aba266dfd072a1dd5f16a4dbab912ddaa40914d614a52bd4da06cdd100cec0d05a5d9bc93e3687c71cf6b8
  | 5, 0 => 0xc1aac430c1478ca0bfd64cb0bf433570bee6b3e0b3415f80ad9bd8b0acf2eb40aca911d0a94271c0a5b0b7f0a505fdb09e1607409d97f4d09b8132309101f3d08582d48082c9f4607bb06ff07b28e5807a6edcf079f5dc00752bb02074ab3d2071ffc0f0717d0a706a23cfa0656e3000654166d063908a80620a0ca05deb13405dc4b3205c9dced05c2178d05c17e60050d9b6604e04ba204d68e33049f2a59049c9524046f0bf6045ab7b0044627860425f09f03f74ff003ce6b8903c308c103b76bfa03a11741038bbe2202e077720299fba80250f903023e4f750226232f01f351630198bbed00ed7131007e998100698a1a005b8dd9003a81fe0026b59c
  | 5, 1 => 0x17e559b017cc674917caef5417b9423b175d455a174c7d34170fc9e016dfc610164d578f160e993415dda0e115c0fcf115bff2451589b9441557a948150c3bbf14eca90814c9e1ca14a30283144597ff142805a7140ff3ad1404284613f5c00813e1290e13ce027d13ae8bd5138ddfa113332ee61308aa0b12c8224b1267695912411fa6123f16f612067c8012037a8111e2c9cf11927a61114f0cab111a234f1114ffa91109f32210f828c610f1d9f410eba8a610dcc4ce1098d3bb1083ac7f106578060fe621fa0fa25e360f855f130ef3d68b0ea271f70db1e1310d8d69e50cd679e50c99e0970c8ccfdc0c7fa86d0c7142810c2de1a90c2bace90c201117
  | 5, 2 => 0x244a18412429421723cf3cdb23bd7ae923b5093623a5130b2384568e2345f0a1230cab6f2306d6c222ef809922e8409822cd97f422b775e8229d4243226a1a452206b8ad21f30e5f215857bb21548503214f80532112c2532112385520988044204549fc1f2a2ef31eaf936a1ea309831e6fd74e1e2e7ce01e2da31e1e070a7d1dd7749d1d9a3bf91d86eefb1d8351281d640c201d3b2ac51d17b1d81d0ee6a31cecedc41bdd35381b82faba1b6bdb4b1b3ab3f11b0611b61afad0991ac144111a9d17711a92d6741a783b5b19ff7d2219f03d4819e1100719ce4e4519c6296219819ee919780e4b19676b4419179fb41914640a18fff754189515f81831440d
  | 5, 3 => 0x2f0f76d12ecd18682ec11fe82eb292952e985ef02e97b35e2e7714572e5e5fc82e30eb002e305c052e1c0cfb2e12d5812db893ee2db7e6522d6475142d4fda512cd581b32ccdbc532c7d70e02c63b3522c599ef42c40bd8c2c3804e72c240a292c0d86012bbab1f62ba68dda2b9a21522b79a4ce2af435c42a80cf0d29fad57629ee0b3a29a5a06e29939f4d29827e642914c4e8289e0c282880ab0a282aa735281576b02814aa25280ec881280e3ec227e6bf4627700aa227325a62272a3c75271e36862719f28426f1138e26cc887026c7634126bad01a2666eaa2263e928d26240c7f25bc1aba25b5d52925b3d59a259b4c5d2597e0192531369524b5c5f6
  | 5, 4 => 0x3d3f326e3d3901203cc0c5fb3c8335fd3c5b80273c42f9c13c373c4a3bb859a73b9992233a990c643a8fdbde3a47260f39fd60763997eed039828b6c39632ab4395b1e1e394894093926998d38ddecbb38900f0238838a91386d6991385ae0e8384abd4537e2384637dd4f5337c2474d37c1303f379b0df13783050f377d18f637311a2a3704956c36a8fd4436907710368aaf513686cf78362631663615a4df360cfc0235f4626735e094f335de68e4358b69ba343b34cf341a6e9733e7ba50336da53d335c947b332a316d32dd2b1a32a6234332587dfb323a7c69321fb80831f1b0a431d366d8313846c8312fa730307dba9d306eaaec301bc4032fd968e9
  | 5, 5 => 0x485b2519483fd61e483f8a9e482ed55047ec5fe947e759ea4759807246dd8dde46d8af6e46c0699546227e694578ba8f455841884548565745383de7452ed569451f143f44df573e44dce4994480d45d445d0a1b4456728d4407f9f64401655543ec612843e583e643895c3c43824fd242a1e18e429568c0428c6c73422af95b41fecfaf41c160b241864bcd41479fe640f05afd40e78cb640cc3c1640c49d9e40bf6f3d407be8154073100a4022140b40205d033fee5d2f3f9d29453f9c5b3d3f8dbd3e3f66f5eb3f4d6da23f3415803f2a8b6b3f1efee63f1057c63ec4cdb83e6da6023e58590d3e5821fa3e53004f3e5066413e25e0c33e176e443e013b01
  | 5, 6 => 0x5355eb295251132c521beb07520a8fe851ec307151c09170517bed9051770c57517394705159d494513de37051169202510ec69a50f9b00050cff18a50a067ed504e008b500091dd4fe65e384fc0cf8a4fa0937a4f29adbf4f06fbbf4effafe34eae918e4e932ca94e9078b44e8356524e6e1b224e6135eb4e1e65ec4e1dd1764e1446a34e132fc34ddfb7ef4d8bd4944d813dad4d6f15994d6274824d2c34134d18e7c04d12006e4d112e154d1030314cbf7a604cb3f8bb4ca546bb4c00850c4be651674bb4ce464b9e0bff4b55bd074b0fd3264b014aa74ae440b04a7e681349d4477549975de249841e57494ec4e14934326c48d85b0848cf6ace487ac62b
  | 5, 7 => 0x5f37e78a5ef3f3e75eecb1885eeb8f225e8ea9d55e7943c55e103a325df6068d5db2239b5d9eede75d91f5075d28b2145cefa2775cd1add15cb52bcf5c9d0fb15c9ce36f5bf384545bc526255ba829985b991b255aed57d65a76da335a76be005a41e5c35a37114259fc56b859d5dd2259b95df359674d2858bc7bf558a6f76e5878d24c5871f12d584a3fe657976f53578baec5577a4fb25732f2a25718befd56cd064a56bd5265567cb6dc56438df556188062561662235613e4bc5611d01b56086d0955dc166f55c0350055bf479255a6015b55a2ed8855a029505598b93a5588b9e355736b7d54ce1cf154ba7c2f547019da542a9e4054055a6853f80958
  | 5, 8 => 0x6d16d3416d0f093d6d0b3bf06cf22bba6c92e4de6c8bd7016c7176086c6db57d6c64895d6c3e07ef6c3757a86c191d906bec380f6b1c80b66af3a47e6a7d04fb6a7a90496a4ca2476a30989d6a01e9a169cc29df69c9c4ab697359ea6968d01569665fdf690451096882ba0868111a2b67f1133d67b7ea566744d6f8669217c6668a9fbf667a195465fcb38365c5004565b822ab652e3ad965288377651df9a2650e4fd264a833dc648bec4a6465615f6459c04e63e4f0f563c48714634f599863453a4f6314773962ec7f2c6243048961da191b61c6e334619b80a4617184f4613e0b89610de03c6093ce116048cc3c603e5ac7601cc0ba5fce7d565f6685ae
  | 5, 9 => 0x7b6ab07a7b5cbb607b43812f7b03dd077aabcd167a7f47db7a0373a579ff5c8b79fe816979ebcb4579ea0ea179e9400079d197a079bcdff6796b42e77965c954795d7662791aceca78bfb79c78a5d25e77f336ab77e3600777d39ac777c3fc047753ea3776b9559e76906c847634716875d176d175c7cda0759f382e7590f3ea75891b4b7541225d753ce9e97525b3827505b7c4750408ce74fb376774b4580b749ecb52749529677434b2647402834473fabcdd7397322b7335e43e727d4c9172544b86723522147167ad5b70f8813870f633d170c549b170b060f470a3cb077088d7f470872a217053f4df704ebdcf6e73e8e86e4cc0146db1ba8f6db13652
  | 5, 10 => 0x88127e9f87bbf567879d8a7b877fa53b87467c5486f9f2c486d0732086c432ad8688194e8683b40a866980658658edac86437cfb8616d2b185c01bd185be7876858d8c7b8480cd5684093b618368d5b1836880718330c37d82e0322b82c85e2082613d3682296ee981f7b6bb81f0460281eea01981e542a581d6125d81b750a681a269b48180cf67816d69d3816ceb938142b60880ed697c80cf002680b7ab8b803139447fb6dd307fa3c7d07f87880a7f7d95f37f5eb50d7f50a50f7e69577a7e36a1b87dcf439f7d88f7867d655a017d4b283a7d38eee37cfea0217cce42a57cbc59cb7c854a6c7c5942237c030c487bedebf47bb8d11f7b93c46c7b8856b8
  | 5, 11 => 0x9529532694d1a01994cc62dc94ab0c0594a7c5f29453a1eb9430ef1993d267d5937d1ace9367956493609577932de74892f7dcd592dda9309296f11a92748a9f923ce8289222c94491dd7774919e3536918a35cf9183ed03918326b290d03caf906346e690532aa3904b9e869047605d8f7660e88f5c35ab8f2a85b18f1cbef18f028b4c8ed9513b8ecc50a08eb8e93b8e9437b28e6426ae8e1024fb8db19c618d4561948d25d9c58c8bb3418bfcb5068b9791108b95e1148b8eb9ce8b7f76988b45f4018b2a65268ac57b998ab14ca18a9b45828a9058ba8a5d7e458a45c9fd89ff7c1589db3445896c3a868956500888ce526c88c9d1dd88aec418888cc99c
  | 5, 12 => 0x9f62a9349f0c27f19f0911cb9e8743b49e8662099e8249409df51a199db03e059dafe53e9d0208349c1bc4ea9c047c6f9bf75a599bf5d5fe9bedc9bb9be4badb9bb1d3f89ba51ed09ba247e89b955af29b8b79209b86fac49b0ba8fb9b0ad1689ab297129aad9b8d9a9a188e9a677ab69a4a34019a14208499fe8ecc998e5d3e9985779b98ff6fff98c6cf3a988b60699888d6299884b022984fad4298303f5798257821981e2e15980aca3297d0ee77979f523d9798f01c977ebc77977a81d8976264789740fcf89729384496f78fa796b72ece96a2cd3b969f410b969ddf3f9694e22e967876e39643bded9630e41695e17daf95c0b26495b6288f95434fb4
  | 5, 13 => 0xaad485ffaab5f397aa83fa32aa752857aa0293c5a9d28a77a966349aa957b016a94abf2fa944f686a8eb85eda8e3bffca8a7dc5da899c7efa8705971a86af6f6a8644863a85327fda8384f28a80af308a8006d2ca79e131ca790d9a9a73b825ea6f93c26a6cca055a644f84ba637671ba6333659a612a882a5e2e6eba5c58412a5bbf966a59ab820a57c9232a542467ea52812d9a4dfd5b5a4251f98a421c3faa3ffdd77a3ba92d5a3719523a364e6e9a306ae18a234a70ea22b8d0ea21dab99a1c53855a175d77ba15f35eca1511202a1488fe1a136de5da11e9f9ba0ec23cca0dd3c66a0a49b9aa0a43850a0902837a076e7ada05a0de69fb8fb4a9f7dc0da
  | 5, 14 => 0xb511af12b4fc5026b4ad90d8b4a04d6db4898e7fb45572cdb43a0577b4111408b3f51e77b3c8302eb39fe96fb395fd08b37cc765b36f68a1b338e395b31c1afeb2f3760db28d2154b27f2c3ab2577707b21b5d8bb1dc1a60b1dae4f5b1da0d15b169230bb15e07c4b1284e05b11d9bd5b0e6d90bb09ec363b08890f1b061f4ceb05e53a0b0355aa9b015c377b0133374aff011c4afeb9c71afc88ee6afa73b85afa23c40af88089baf7e1bf7af7d6753aefe4b07aef77216aeed83fbae06b6c9add08718ad7cf902ad516b00ad4f21c1ad3bbddead3ab699ad3473f7acf1d8d2ac870cd3ac1b5bdeabd05faeaba35a0cab3c8d71ab10a5c0ab068c6daad50fe7
  | 5, 15 => 0xc2be0d8cc281578ac1a046dbc16ce2cac158cfd0c13e8b97c12493eec1158a25c0f30386c0912a16c00579abbfd8b1e5bfb70f65bfb4eddebfabf46bbf91d43dbf91ab90bf843923bf703f52bf2046cbbf052fbbbed13b97bea71c71be8a613dbe5680a6bde8ecfebd77b42dbd6005b1bd3be6b4bcfdce29bcc119afbc909a32bc6b7730bc4ffb63bc4f1248bc14bf06bbe4ea4dbbdd44dfbbb20692bb9d2203bb77de2bbb4f747cbb4685b1bab88ab0ba81c836ba4b0a8bba3da97fba10c961b9a2b0f9b985642eb8c8a282b8265bf0b80fda56b7d77a99b7ca5f66b7c717b1b7b17253b757434cb709fa24b67315e9b64f9347b5ffd0b2b5caf1d3b5872e0f
  | 5, 16 => 0xd03b7fc0d01d72f2d0119395d0039e7bcfe84ad8cf1697cecefa861fcea36511ce9f0d86ce6b4b4cce2aac7dcdf297ffcde77847cdcb7877cd21186acd0f0c4ecc872be3cbeb7a7bcb51e0cbcb30c45ecb260f64cb0ad917cafbe57fcab821bbca2f3f68ca1aa604c8cb13fec8750c35c86bf323c8691d64c866dd84c848f854c82a4461c81044b7c7d1d221c7be11c7c7af0354c7870606c75b05acc757bd0ec6f68fcdc6f13dfdc6bed5ccc693d0d6c68ca62fc6780586c65e12e5c653b78ac612e03ac6123ee7c5ef8835c5dbb5b8c5c50125c56c746ec467d26ec45822acc42bbf96c42865c2c3fc9e54c372a8a2c35be9bbc349f653c302ff1fc2e8cb7a
  | 5, 17 => 0xdcd69699dcd1d4d8dcc2c6c3dc98abf1dc92d2d5dc1821cddbc7424ddbb1dc6ada3362c4d9f00b22d9c7a2bed9a8ae12d9891658d961b720d9614e05d9326e28d90de9bbd90d3357d9092c10d8f7290dd8cbef17d8b524c4d877f050d842801ed83cfcf1d76c67a3d75ffc9dd74d9ff0d6e5d54ad6a6a9b3d67c423fd5e8e337d5e170bad5e02c13d5944c97d5795821d53adc4ed504799fd5025bc4d4fdcae7d4ea6553d47e76f9d3fe508ed3cf02aed386730ed3787df4d377d50fd34f521ed3498c22d32e7b6dd3072bb5d281ac12d1e4cdd9d1e02ac5d19fc93ed18f9ef8d18b5db3d1756b53d1649fa7d0e0d5e8d0d2f86fd0b52559d0a72461d095ca04
  | 5, 18 => 0xe9ba97f0e99ba9dbe91e897be9090700e8855aa6e85589dbe7ef0638e7c50d0be7bc21d4e7badd2de79e3ee7e79930d6e7878000e754093be739d596e7212b47e6bc515fe6bb5191e68bc8bce633083ce6049633e5fd1eb1e5e16624e5aa411ee59c9ec8e59b5ebbe5612428e55c982be4397daae41c5c56e4181f8ce41449ace3b43893e371802fe32b6c27e2febe19e2baadbce281d57be21630dae1efa5efe1ec44afe1dc411ee1b76c4be1b2e10ce1755372e1592d6ae1031e39e085f5a2e0612402e05c9017e04375b1e017d921dffecaffdfcd4919df5f25cedf46c5a1df2d63e2deed99b7de8c6511de74dedbde68b605de24e741ddeeed3bdd4f12ea
  | 5, 19 => 0xf7ec7aaef7dbe99df7d24709f795a6d9f7774fe2f774c795f7472486f70deb2bf6e4279af6d696fdf6b64827f67d7c2ef670784df667fe7ef618fee6f593b0acf55e4cc6f53966b3f50aff41f4e43a9bf47b33def45e578ef423d7b7f4007d6ff3fbe180f3aecb12f3a5d287f391132af34749b6f2fce591f2c9b04ff2755ba9f1605d1cf12ce0bef11d7fd9f112c9e5f11135a4f0c028cef0a5f529f08b9df6f02efeeef001f34befd1f53befc7a913ef68c2d4eeecd040eddbcd3fedd12fc2ecf04bb9ecd9a618ecd8456fecc25db7ecb09340ec5a8cacebfe2d78eb818724eb7a0c79eb3bff1feb0fece0eb0e104feacc9fb2ea66ceadea2dc4a0e9eecded
  | 5, 20 => 0xffefdb15ffd56ee8ff3fc242ff069887fefb05dcfeb45732fe7d7af6fe0523e4fdb641b0fd6b814ffd174d7bfcc39815fca2fd40fc226afcfbf39c0afbce40b9fb870d9ffaee234afac9f7a5fac62119fa97f238fa81412dfa39c7b0f9569313f8fbdc61f8eb190bf8970279f814f39ef8062e64
  | 6, 0 => 0x7705f1f073e02a9073894f40728131f06dd16ef069b9d2b068ec322061d5d0105e4ac1705c2aad8058d58cb053c54aa052c7e41051a40990507893604e9a55004dd236a04a6aa76049f74ca048c76d1046601720451adc704356f8b041c990903f2196303c71d9703b8717803aeef77038d27750377ae3703758ff8033f8c74033abe290322b61c02faf5b502edbe8102c4d18f02b9216b02849bf102831699028215af0267e20a026299ec025a554802524f200246cc45024021a3023ef8540200e5dc0200437101f3516301e5f44701ce0a4801c994f501733b76016d9d35015ba87a014cd4d70114485200dc438b00c943e90099ec3e0040e826003c1023
  | 6, 1 => 0x109c79651093e5501085cab81056e1ad101e6653100861690fbb1d040fb2b18e0fa80a5c0f8070a30f79717f0f663cfe0f2fb34a0f08354b0eaca0b00e89c5a80e6e92b60e50dca60e4afb3e0e3447020e0d4c800e0315ab0de13c5e0dbfd07f0dbbaf710d8586aa0d34f3cb0d07383c0d04092e0ce9d5890cdbe6c00c29030f0c22dc7b0bd14cb50bcc30420b227c210b1153dc0ac680e60aaf61a90a9519820a79a3b80a5f70130a5e13fe0a14032d09fa3b3c09d6d6580993e683098ab89709819c36093d78f9090554db08b134230893e08408932caa0884bdf3085e486a08384a23082d8bcb0811f40a07f3401707ccfd6307c3c96307b89c180790ff9c
  | 6, 2 => 0x1979198d1967bf301966ede9191b49bd18fd642b1869743c184f4097183709d6183175cc1831440d17ea053417dee74117b9423b1760dd5a16eb2a4b16eada2f16bab22a168b92fe16533cf21646d4081635af2f162aa619160c623415f3423f15f2d63e15bdd65d158e7f77156d9845151d80a2150df7d614f4359e14c26b9d14a6b23414a4c4931486ada1147cded81464d7531415403f1410f65613d1ffbe13ce027d13c0a56113bddbfe13a727fa139d0120137a3b15134adb4e131c91971311a6fa1301263412f7772312d1e0df129b6c741289c15e12150c1a11e3722f11d05d1d11b06c8411a9267b11927a61112b33e11129125a1107ff5f10c257b2
  | 6, 3 => 0x2352f7d62303c37422eca31d22e98fcf22d6976a228bfb772265e7772253638d22526ec02226e0be2219ed6b21ce839f2182bb7621801965216b3176213a39e020d976f9204943d0203988a71fe6b5b11f804df41f77c3a41ee983841ebbac431e99ac8a1e719cb11e6e72f31e6dcb371e0dac9b1de934fa1dd0f9471dc55a671dc420561d83bc4a1d6e3bd41d6589f91cfd2d3b1cfc4fc41cf6de961cf4bd0f1cdd36261cb1a2c91c80c3171c2456131c0665f41c01f0a11bb21d201ba8a5fd1b6ab4221b58d5fa1b149f371ae3feaa1ae17c581ac62dbd1a9e8b7e1a93e9851a6cb3971a5d71ed1a46a9e71a0eab8c1a083ce519e51adb1993b5e519934d32
  | 6, 4 => 0x2b5bf8922b4844bd2b43082f2b2d3f422b02e9f02afc17e62aee4bc92aa13bac2a5ffced2a5dcdf62a4c06a42a2949402a06951929dfef5829d0300429c4b64e29b01c5229aa82a929a7f8872995caff2994f0432932dee32903c84428f42f8828de736828a6ee62289bc23e2859b512284bd6bb280eff9627f4cbf127c316dc27b801ee278a0ff927566753271c0dcb26f831bc269d1cb72697b0652682e91226691ec526615ebb2659db2826472b162600daf025dd97ca25daa25925c4d8fc25be35cc25b22e89259976df2571b4e2250c73f124f8a6862485f87924054e8223ff43a423ea71c923e5580c23c6cd7223be2349237dedab236d2b7b2363dc6f
  | 6, 5 => 0x346e0546345f4c8434409891343f246b3415e3513385ed6e336b10d4335c947b330e4dfc32d7b03e32798afa325e87b63222ace33217f7b031e70e6931c166cb31af100e31a73326317f27453179e0ab315274be3142d1e931400558313efe82313e8e2f30ee27fb30a7eb2f30a103d830965d5d3082f97a306b17a930595bfc2ff721692ff2b4722fe8f6d32fc4dd312fa2c17e2f9ed1702f89b3aa2f849dcb2f0197892ee013912ecf6e292ec9477d2eb53a842ea3e0272e5bd2832e4d9beb2d9a67e82d8034432d7a4ba42d49cf612d45653c2d2b31972d2776ff2d0dfcc72ce1cfa52cbe81932c7156e82c238c7f2c1bcddb2bce948b2bb7950d2b66a2db
  | 6, 6 => 0x3d22f5d73cfceff83cfaa5c03cf994a23cc0c5fb3cbf984d3c7c076b3c7becc63c6dcde03c65f63c3c4f2ad53c356a563c111c863c09048b3bdaf3293bbf7f773b973c6f3b707c193b6ddb433b3ad8373b1cc0ab3aff7c4b3a8d079f3a819f7c3a6bdd0f3a537ce239fa50f839f7f49139f79c8639f23b4439ee06c339e241bd39cf7d0b39ccfebc3996cee3396af5ab39698e9638fba47c38dcc86a389904e738758c2237f33d3e37b848e437b403e4379f8a16379323e637861774374c65fc373c5a13373b4be53718282636ae00e13615a4df35fa54da35f7c27735f4f3f535d45cf035d155d235cef4b035cc347535761ae2355dd7c33551818734c75437
  | 6, 7 => 0x4578ba8f4546c63244fb852e44c74f3144a985df448d3ab7448c3df84484625044608fe24458d44e445293054440e88144375dae44312ecd441b94134406ffff43fa3b2943bfdb5243a5387d438e4a8a434cb547431d83034307075d42c8d91542b7d8334287af7d42796b1f41d80bf841d1d283419f8e4b418c2a684157e84b411a505241001cad40e2ff8340b6f85f40832250406e0ea34062441f402e03a24024898f400b34783fd7d5ce3f5ae55d3f4634eb3f44cf9d3f36bb893f2c01463f0767eb3f048ba63ef5a9fa3ee8828b3ee03dd33edb76553ec0efd43e6ed2d73e53004f3e3d11b73e3823683e1db5973df67ef53dc764fd3dbeed0a3d5804fd
  | 6, 8 => 0x4f0f0eaa4f08f1d64f06fbbf4ef2d06d4ebb82534e9be9574e6135eb4e43211b4e0dbc164dff5d574da67fce4d7b93aa4d1c8bba4d17c8464cda2d654cd4210f4ccf06594cc417924cbff9c04c6993d84bf6dd5f4b9682884b8931344b0381e64ae228234adeac7c4ace41a24aa5547e4a9fffd14a9cabef4a938cd34a913f5c49e47ad249e426e849cdb59c49b85c3249a9e3904956a1df48f7da3448cda31c48af5d534884a3c3486d09e148458b01482dc50a47ac06ec4791d34747839132477f15a447685976476541b3472ed4d24713af8846e003ba46dd8dde46d030c246c4ed4e46c295dd4648b6604630f9ed45f286e445edcf43459eca234599d24e
  | 6, 9 => 0x56ddd8f056d68f2e56cdaeaa56a2c2385692bc1a568436f9562535af561b999b56120ec8560165f655f7db2355e3307255d4ec4355bb010855a6082c559afae655816ed15558d2bb55557d3b5554ff6c551d18f75492894d549246d7547855a8547163f55469821c5455e63554055a6853f2197853a251f45358cf3152e8e6a952d6de0e52bebc6452b83929529df5e052852dc852830b7151f63a5951d3d41f51a7f7de518c533e518a336f515a5ae55159c67a5152adb6511b706f511544f25111dc5d50f0732350e106bc50b6276f50895ec3506b0407504983f15032b08650182d274fa054fb4f87eb1f4f7e47e84f74c6f94f45e3c44f3f09084f3d47dc
  | 6, 10 => 0x5ea031945e9ec8ac5e877bda5e6edcae5e5c63d95e4444f25e2a114d5e0bda2d5dda433c5dd006335dbdb6de5da6b2e95d9831195d796c975d7133a25d68cb145d5db0445d56fffd5d36dd0e5d011f1d5d0008a45cf08ee25cee8f9a5cd051f45ca889a15c134cd35bd772905bc391225ba866b65ba829985ba630ee5b8e33115aedabc05aa854365a8e20915a8a3fc75a7e8f6a5a70b92d5a184e0b59bf59a75996289b59852fc0598100db597d56445974cf795928ac5658f3720558dd5fc058bab4d458a0812f5878d24c58676d62586494115806309d58016ae757b8a329579060a9575f278c575bf981575b5a7b574126d6571d500c570672f656ea3325
  | 6, 11 => 0x67d6df9867d0cec267ccb49c67ba10b067afbafc67aa494b6798c319678df1d667302e5566f7ca1166dd966c66db712966d39dfe66795c2866643a2466443336662cac4b6626aa26660d30a965b9d90b65b74ec265aa275b6546e45064ee17b564e6368e64cf7c70648bec4a6462001f643343a3641974e563a47331637e0c0a6364e489633a00a66339568763069edd62e99f1f62cb243d628e47cb626de09561bc73e461bc0a1561aedb27610874d860dcb3c860db804460c02b0160a143f960769a71605c66cc60589484601ba6245fe86d305fc4b3415fa94c655f869b765f8130e85f5644c45f4c52095f2e84eb5f088e455ef32aa95eeb8f225ee0d3b9
  | 6, 12 => 0x6f18f8f06edab9be6ed249926ec80d4e6eafe3d76e9f64d76e98fec86e8a1b9e6e59f2806e515aa26e2182756e0dd1046e01e2966dd982e26dbb2dbc6db1ba8f6d80e2086d66ae636d40bfbf6d141bb36cbb671d6cb3a3c46c9f3c956c8104156c7b6cdc6c71e2096c6329846c56d0556c2fe09c6c21b6ea6beba3996bc74a8a6b95fda96b70d9b56b4302746b42a0846b28cecf6af25c8e6ad684bd6acbee926a8a6a316a592c6b6a3f452b6a3ab6476a31dd446a25118669e75d2669e3424769af293869a5688969935443695c9b0369428e05693ad1dd691bd7f068c866b268691f81686675b868211e3068111a2b67eee85b67e92cd567e494e967d8fdf3
  | 6, 13 => 0x78402b4b783eeb3e7824b799781d9ddc78015b4077e734e477e7279b77d759c877a5932a7787ee5d76e0e54d76d66db276b3a45a76b32d59763754e575ed9ceb75a9ceb2753af60b75312fac74fcf48974e15de474e14ff774e06bc274a70f7c74a4183374506bd2744373fa743bb321742b5d2273d106e373b5b1f073a32292736108027335e43e7332d73f72dbea2872d7a69572908bda728e1042728a6d457260bd9472593475721e3a54720e8a7271be67f0718904377182b07d717fcd9371630a95712742f9711d71657112412d7108277770f484ce70f01f9870b27d53708bff70704b57ba6ff960496ff958516fe503016fa1acd96f7eb70a6f524f40
  | 6, 14 => 0x7fbd10297fb17ead7fa384477f95ded67f9023447f8b47dd7f6a07897f60c37d7e7381b17e6c312f7e5bb52f7e41818a7e3954d47e0a91b67e0652367df95a5e7df4f7d97dc654b37dc32fa37db465c37da826697d76d1867d579d527d0acbc57d037fe97d011d587cfc66f87cd87af27ca69fac7c9b17cc7c89c1b17c7b11aa7c6505f17c5eeb5c7c5c37947c4c31b37c4215b07c33dd857c31c6cf7c19a9e07baa4fd47b0cbde97ace81c37a847ae57a62361e79fc9abe79ed0b5279ebcb4579c3ddef79bcdff6797f7b04797c8e8f793b342178fb07b778e6e9d878e42bde78b39ca4789968ff789008697886a01978554b3b78514ee2784d2369784435d9
  | 6, 15 => 0x876a4c27871c65e686ef5b9c86d7984186d0732086c7693786c2c5d586a7f616869f6fdc869737d386912e1f867ca252864d2bb9864426f9861e25148600ed05853a8cff852ab83a85208b2584e6003384c2d98484b257af84276a2383f8eb6e83f56cae83deb7c9838e6bfb835a7ead83590f52834713e683404b08833529ff8321616682f1fdba82cf35e8826cac618255682982408e48822dddfb82092a6e8202ddc981f9508681c59d0c81ac4a3181a2d5b5817c5df3817ab7b0816fdb0c81622a4e81596099811e803b8118f0138109c4aa80f1761f80ed3c3280d0ba9e80c28c6a80acfaac809f186c809c91f88059ea15800f29897ff000777fefaa6e
  | 6, 16 => 0x8fdcac138fd40b788f79c49e8f64edee8f4f58648f36f7998f136fe58f028b4c8ee8fe808e9ebe7f8e8440bd8e71dd088e612e818e36e8ae8e1071b18e09628f8db0d2218d8500ee8d50220f8d4e91888d27fdf38cef5f288cd92be78cbf682a8cb15bcb8c5f2bff8c2c90108bd1c7a28bbd515a8b9791108b4083238b0b9d198ad648c08ad5df288acde8b88ab9d66d8aae05938a917ccc8a2849c88a1d5ead89db429689abf99e8999395789883cf18963fdcf895a997389334fc0892f9395892a728788fd2e2288e477a488b299b588aec41888a19a14889b986c888e5574887b69c1885206a28843c1e187f63f1187f3896887e8588e87bf03ee878a2821
  | 6, 17 => 0x96b27d66968f64de9685af1d967bcd379661eed39643bded963660d1961ae8a395daaf9e95b414b195a9f37d959c931f9580ab3e955d53479553dd50952a056b94cf060b94bf93e894bb88709499093e9491b8bc9480591c94594de8944b55b4941ee1eb940885de93fd137693b0ee00938761fc938503d9937d86cf936795649339a36f92e058eb92cefe8e92cde78092c7ed4c92adb9a792a7c5329293b0c69265d025925ba5d7925ae5bb922bfcb0921f99c39216c31f92029aa091ef2cef91e9daa391cfa6fe91ca21e691c540df91bdccfb91b52c279185512a915d447890c9310890809c1d904e32cb9046e24990358bef90177f6f9010ecf48fed9ede
  | 6, 18 => 0xa3ca28f5a3c9ec13a3a39ea2a3a2d0b4a367dc5aa2af4417a258f19fa2103d09a1f60964a1f11ea0a1e4af07a1c8ae4aa1884e85a102bb4ea0dd3c66a0973221a00937389ff26b249fd1e3c79f2b12ff9f2942a29f2470d49f0f0efd9ef576069e5b66339e3895129de48b7b9de4530d9de30f219cd4da779c7df8559c764aa59c1d69ed9bf75a599bcc267e9bb58a959bb2b4429ba1cf6a9b66516a9b122af09aefce899ad774189ad11c2e9aa30c9b9a58beaf9a40ccc19a3fb9b69a38d3ed99ce3a8299b406dd9999b508996aad239964d93b990c615598dc7bc098d3bd2198ca0cb698afd91198a98f79989ee4e49835ad4a97f6f82797dc3134978ff8fe
  | 6, 19 => 0xabe89f2fabdca8cbabbfa781ab525bfcab07f9e6aaf06b9aaadbff88aacd86cbaa84bb06aa8483f1aa6c1435aa1adca8aa0168e2a9fff9b7a9dcee0fa9bc9208a9a815d2a96ded2ca95a5fd1a957c0e9a927c08da9108defa8f34a0ea8d71a2ba8cd4cbfa8c598eda8b855a8a89a13eca8998a2da890ca05a88d2e80a87f1f49a872fadba86f2bc3a86c28d1a8660624a836089ba82ef62ba81d6156a8114c97a7fd0192a7ce71a2a7bc178fa798f585a790898da6cc5421a6a2efcea65b137ca64c8624a644f84ba6333659a5e2e6eba57c9232a542467ea4e0abe3a4ac6f83a496bbefa492db8ba4473816a41baa14a3f876e6a3f5d4d5a3dcaa03a3d546d7
  | 6, 20 => 0xb6176c05b5fa0f17b59fecddb57d81ceb56a2eecb5529fa2b54a869cb5235ed0b4d44326b4ce5c24b4a80779b49451a3b4911a5bb480edc0b468c3a1b433a2b9b4196f14b40f13aab3f0be14b3e385a8b39a3af3b3835d26b37ea86eb2ea1914b2917f73b24a5b15b2148ce0b1f3c0c1b1ddc029b178269cb14e5d99b14dad36b1284e05b074c29db05fb39eb036174db02da1c2b0102358b00a894baff00714afc4ac7caf9d0848af5dab68af4b3d23af4377c3aefb2d1aaef9caa2aece167baebb7b91aea2c0a3ae26139fae23c967adbf038cadbe503aad421112ad3ece99ad174729acd804f3ac88a4d1ac668bd5ac3a71beac1b7ddbac1b5bdeabee60bf
  | 6, 21 => 0xbfb4eddebf98b147bf6b3dd6bf325c8ebef1a836beed01c1bee62fb7bedddd35bec75a7ebea83e35be98f3a0be8b537dbe79552abe4b4200be36d424be0284a1bdf68c99bde55ccdbdcc9f60bd1cf6b4bcc24789bcb645d6bca837e5bc67f6b4bc5f6c20bc411a1bbc2b5e53bc1a977dbbf840b2bbe1576abbced012bbc75647bbc0772cbb5a1db0bb3a4e59bb2af523bae2498dba9306c2ba7e98c5ba700d75ba43f2f9b9ebfdb1b9c85841b9c7af9bb9c06fafb99c465ab99791ddb9853ea7b97e0f85b944b85ab9268461b9063280b8d1b8beb8b6b0b8b8b12a81b870104ab860bf69b811e7cab7ef6653b757434cb6f53a3bb6b2941eb6a7278bb655d6a8
  | 6, 22 => 0xca724c08ca31faebca31e3f5c9a42ffbc98e72efc95ac96bc94157b6c92a959fc927dccfc91e774cc90f2ba4c9089eaac8e6da34c8d35419c8c8b287c771409ec719f47bc6fe0feac6e3dc45c6dd3ed3c6c9f784c6c902f8c68d1230c67ea0e2c5efaeccc5595988c52a458cc5095a34c4ef268fc4478df3c43a4e4dc3e4ab3fc3acbcdac346c10dc302ff1fc2ec775dc2e8cb7ac2d2d611c2c925b1c281578ac27b511cc26a4363c2663a82c22e0df3c22ad9b6c224e873c1ead472c1a59bbdc1a05e39c1975700c17a4716c16b656ac15c5108c1282dc1c0e661b8c0df1136c0cddd6ac0912a16c07f6a4bc06c3a65c05025cec030bb56bfd688c9bfc19d01
  | 6, 23 => 0xd444f47dd437065fd42d06c8d3e29ccbd3d01655d3cdd285d3b39ee0d384820ad3806238d36f6b70d3461684d32be2dfd2b5907fd2a86bf6d2a75d87d28d29e2d2764d4dd275f440d263e949d25a1b65d25459b4d24a663ed23e0163d22f2aa9d220f27ed206bed9d1cd36f1d18f9ef8d11b23bdd10d0da8d09dab2bd0660497d049a12ad03a7695cffb3457cff31c5ccff0f71ccfe2b0facfd13db3cfa1ef83cf7bb6f5cf3535d0ced4215acea3e96ccdf50f7ccde5185ccdcb7877cd3761bacd242b7bcc7e3ce3cc7d14fdcc262de7cc17f295cbeb7a7bcbdd550fcba260b5cb6d95a4cb5fefc1cb45bc1ccb16f860cad3d7aacad0e089cac213c4cab5adde
  | 6, 24 => 0xdb4eb082db38a8c2db24f4d1daba4893da8a4d34da23b933da1f2be4d9f29893d9f00b22d9d1b4f1d9d115ebd99d9163d99385edd98f109ad9255d6dd9252b6cd923f0cdd908778ad8f9f269d8f05335d8b524c4d8a1bf30d88fcaf0d86d1c1ad85951fcd84aa7b3d83f1e57d818a8f8d815588dd805abe4d803c9bdd7e0be15d7daf9e6d7d31f0fd7be3e0dd7abe5d8d79d2005d78be3cbd7555260d7206d2bd70844bdd7063986d6f4df29d6f233fad6e5d54ad6cab4bfd6c58860d6ba8232d6a57379d68a8424d66bc8f1d667d4e8d658cf6bd64b806bd5f1b1f2d592d5bdd5602175d54c997ed51aa539d47c4ea5d477fa28d463244dd4498f8fd448c851
  | 6, 25 => 0xe3a3bce3e39fdc7fe36dfef2e335e671e3275fade31d2a35e2ec55e1e2be87ace271450be1fda2c4e1dc411ee1bfc302e17ca09de1626cf8e156680fe111a7a5e1046545e0e79b51e0ce463ae085f5a2e00c7c53dfcfc096dfb58cf1dfb28034df984150df6cfee0df337580def71fd7def5c108ded523a7decb1dfdde724b62de66f858dde6ab5cddcb1417dda49083dd9b05b0dd9898acdd93fb61dd7ab17cdd617b6edd4747c9dd45d61edd240b06dccb1ef7dcab91a3dc9ecd0ddc9cc4dedc7ecfbfdc33cf5adc2f9535dc10eff0dbfaeb30dbfa20bddbf9213edbdd0898dbb92cc9dba232e3db9018d5db7670e9db6b7f7adb6b439edb692d75db5cbef0
  | 6, 26 => 0xebabc705eba15f6beb72fefdeb6e3707eb69c1b4eb540362eb4f8e0feb3adb53eb2b35afeb19990dea9d81b5ea842c9eea68ececea623ca5ea541b25ea359206ea2da5c6e9d907e1e9c44732e9816cb9e96d8581e963f939e95bb484e91e897be90730c8e8fda6bee8e0eaa0e8be53a2e8b55c9ee880c5bfe87c5ea8e869ec45e865353ee861f50ae8395527e814aec1e7f9d399e7ef0638e7ceb94ee7b7e269e7a01660e79e3ee7e793b512e7425405e6df3bace6d59a52e652ab42e615b0bbe5f86468e5f15ee0e5e6d50be5b3cee2e59d0ffbe56bdcf9e55b1352e537b481e4dbb9e0e4d440d0e4a7b7a5e469504ae4322f54e4113c14e3ee7eb4e3d44b0f
  | 6, 27 => 0xf3773ab0f35c14a9f3375a94f337531df3261c64f319df9df2fc981ff2d66409f2ce1ae3f2cbf95cf2873919f26f1bb9f26aef20f24f0352f231540cf22072bdf1ec6c7df1cdb88af1c3e60ff1906fa4f1793c5df152e2e5f150752ef14a9113f1152047f0ed9ce9f0ea2075f0afd4c1f0a76495f09b9fa6f07fa42ef052778cf04cfc7cf0447a19f04223b2f032c8d7efff99c1eff49695efd6fd99efc273a4efb90d7aefb49827efa50024ef8b011fef7a5bc8eecefbf4eec746bdee94fa1cee25ecbeede69525edd59c4aedb8bde4ed8141e0ed80406ced691ff7ed45f4b8ed43ddeded2bc113ed1a66b6ece08e9decc25db7ecb00bb1ec8fddf3ebb96c76
  | 6, 28 => 0xfb920b7afb839eeefb36659efb295814fafeebdafafc5b89faeb0269facb06abfaaf5443fa97f238fa609082fa5cabccfa4e51f5fa3ca624fa2b1cfdfa2659e0fa22727ffa140641f9fa93e5f9f9d29cf9f7487af9ef4a81f96e662cf95d6ee6f93c2df5f8d4b08ff8d46126f8c743faf89ef29ef8265a24f80ebf75f7c18625f795a6d9f7815b18f7570b67f7562732f72e65a5f6b66afaf6a81424f69c3755f685dc36f63d012bf6275e87f6188efdf5f18875f5aefc29f558e162f55745cff551a598f50fea1df4ee1cc4f4ee13def4e43a9bf4c72bf4f4c6081ff4c59815f4c285dcf476a071f460b242f4129f92f3a5d57ef3838d1ef37d6d1af377e17b
  | 6, 29 => 0xffec8cf6ffd5bb6affce7561ff936efeff813c11ff5af186ff59d8fdff3ea369ff3dbc4aff3c613eff368ec1ff341994ff2f6384fee3a529feb1ec16fe8c5468fe6c08f7fe60c666fdc3ecf8fdb93c9ffda5bf89fda2ed5afd9b3959fd2d2114fd1ffd5ffcd7319afcd1ef96fcc4ba1dfcb98c0bfcb27e83fc8c7c8afc6186b5fc5b15d9fc5995e8fc0e1f9ffc0c5c98fbb0ef91fbaad590fba42881
  | 7, 0 => 0x246780ac2352f7d62249aae021a2a1cf219efe1220fda0a31d3ac5341c43f5f21c0f70781bda94ab1b3fc82619f1da7f19d0e52b194ad16e1831440d17a9b9cb176dd38516bdbeac15f3423f15ef63bb153da8bc1505006114872d8c146a710a145f9613141b4aa413c367f912c9bc9612c3ee3b12bc9db91249c6e8111a234f10aca41e105f56e30ffabc5e0ed4e76f0e0d4c800cea776a0ba228d00b063f8a0b0410e40a5f36790893e084079c5f810728131f06f5567006a9707f066ea6de064e77b905d03a1d055922660544f158046f0bf603f219630322b61c02f294c302c8ced0029d40ce02801eab020b9a4600d1709f00c30f6700804d26003c1023
  | 7, 1 => 0x5246f9235245951b51b0349f4eae918e4e90445f4e181c254dd5ab314c28cb2a4ba99e664b2664564973cb5a483fbe5d47cf14f8463ad9dc460f4bda4578ba8f4560d26644608fe243f7124542c499aa42761fdd41ebf2ed3f5ab9a13f1df3553ed527903e5066413e3416ee3d7dfc4c3d08c2323ceab78b3c61b9213baaec023abf37753aa4f89139ccfebc37f33d3e37b848e436a95e293639c19a34df97ca34b409c8347e308a3312632532abd2bd31d366d831c0a473300f6a4c2f542f782f28a1762e91394b2dcbb22c2bff91442b5888332b02e9f02a6e16e52a057987288ab1cb27e3a8ba27b801ee26f831bc269ef6b425dd97ca24b9db402485f879
  | 7, 2 => 0x6fbbb0286f8996196f719c506edab9be6eca933f6e5d89626e2182756de3f2776ddf7d246d05db7a6cf22bba6cbd7d796ca2f0206c5436476c3712706c14b6a06b70d9b56b56a6106b454bb36adaf0ae6abf7796692e10a768c866b267d0cec266643a2465d3afb563f25c0d63cc237f63bdeb6462ed09bc62457c0660769a7160490beb5fd736de5f214d135f12804e5eeb8f225ea08a5d5e74fc5b5e165a3e5d6f512d5d0008a45ad9765e5acf0d6c5a0805005996289b588af1ec582cb4a057f475df57e3e8db56baafed567cb6dc56438df555bbd1f4551d18f7550dcfe654cfd6d55496da985496adee54055a6853d161ef5382c91853206d3252dbc007
  | 7, 3 => 0x9224df6791f62c1391225c2090aa027290494c0c8ffb421a8fd40b788f79c49e8f4bdbac8e9ebe7f8d251d198cef5f288c5f2bff8be3d87c8a68fb87890ad4c188d2dd7287d74cd1873043c0871c65e6863cd907861e25148555411e853a8cff84f7d11f84d010b884690da082092a6e81d0acf681b750a681a621fa8186991e8175d60680df900d801eba6980055dc77e049ea67df95a5e7dac210e7cb261947c89c1b17c1bec2b7be4219c7b2b9aeb7a847ae57a374195792c266a791a63dc783eeb3e7824b79977779b6074a06d26744373fa7342a81b7325903172c2b7ec72883256727d77ed725ca45471ec330e71c7696b71368d1d704b57ba704adfe8
  | 7, 4 => 0xba81b0f9ba2e0454ba154586b9c2216cb944f33eb8d9af2eb86a317bb843944fb73d0fa7b6b65401b52035ecb437223bb3c8302eb33e5d05b30c18cdb2fba125b2148ce0b19cac3db1452999b014fb2cb0102358afd47cfcafbb20acaeadde77adf37a74add0b0a7ac3a71beab79de2daaad0c3caa84bb06aa817e3aa96ded2ca912d827a8d71a2ba72ff670a633deb9a5e2e6eba5797ee4a3f876e6a2beff40a22b8d0ea2103d09a1a05f13a1388df39f72e8ab9eb9b91a9c7df8559c14f6c19c0908a29bbef4ca9b17ebb99ae7da409adf2fac9a0bd27b99ecf514992e50c89643bded963660d195d4b45e9599bee0944bf0cc942627f4941ee1eb92c0bb25
  | 7, 5 => 0xe114841ce0ba0062e096023fdfe6ef12df48f99fde659d0dde3a0f0bde1e2226dd1e0fa6dc6253a6dbfaeb30db307044d9d115ebd9c7a2bed90bc9ecd8f9f269d8b524c4d8a77292d891550bd887ca38d84aa7b3d70844bdd632c631d437aebfd3e3ceb0d37d4eead36b5dc9d3461684d33cc59fd32be2dfd2bf3f61d0c2cf46cf4fe8d5cb6151a6ca81c85bca21c25cc8be71d0c87aabadc7b087dac6d401cbc5933e73c53e9485c5109df3c4d7841fc4478df3c41549bbc3900bc2c229f7fac2251f88c1ead472c1d0a0cdc16b656ac06c3a65bfb70f65bf98b147bf95a6f1bf4c1bcdbef1a836be254cb7bde63789bcf75aecbca28e85bc5f6c20bc45387b
  | 7, 6 => 0xff936efeff793b59ff53ef57ff286155ff1c5b1cfee96144fea998f5fe51a01efc6186b5fc39995ffb295814fab4a6aefa86fca3fa7716b0f912e86cf8e75a6af8ca36a9f7570b67f56c9b62f39b4fb2f365db08f1717a6df150752ef08f8a09eff69d78ef660529ee9876b2ede69525edb8bde4ed450fd2ed2c5104ecb5009bec090fb3ebfc2520ebabc705eb919360eb33ae96eb082094ea8085d1e9a5e9c5e96d8581e8b9eea6e7aa854de7878000e618545ae5da9ff9e540dfade2ec55e1e25e28a0e1f6ec58e1cf7d16e1cc0034e1a3ef14
  | 8, 0 => 0xfab4a6aef150752eede69525ba2e045482092a6e6e21827555bbd1f444608fe23ed527901249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x429226218000085320808000301c40200320c0202001902410100000000008004218040400414c82010018a62100d00c9214c01024898860091324023000020864101000c8210808006810a4054432485300a21226218045480310c012a6200c60000000000014a9880118054484310c010a0919260085410c9300a0922621800000020040c00000000060021484202a01226218005891310c00006400c40400414c8202
  | 1 => 0x403100800d1018800000101c4040000000004001080310132412214c00004099040400320022020010801101504c9214c012a6210a60000320802020010840101000c43008050a801926000040085202001902090124485310c0000640144048532406300001006410110491310c00004201c404c9214413004299201180544c4200c01924280c60000400c82024aa08649800000a0388052a6010a600c921402300
  | 2 => 0x64081000d0214800000000c200001040e202001220710080011038808004000c40000244062000019201100000c53208080068814404000080a2010000407100800c5310808006499040400104c92000018860101000000284040009192400002000a2020010a649000000a03880800821924000000006103001002090000085038808004280440400244c42000018007101000c401880a0a821926000021406202
  | 3 => 0x40510100084310800006480440400310412000021824900800060388080008814404002140e200000a0071000000002840c0024890404003100a202001086290000085028808006210840002048c93000000403100000000000000068082404000180a2010010807100000c4008800006298040400300852010019242900000853108000068082402000180a2020012007101000851208040060100400002000e200
  | 4 => 0x10203100800c90188080008014400002040e200000220310100091018804004280c402002040e2020010203100001003248000068102402001400a2000008203101000d0028808008019240206048c930080a0064980000c401880000620144000043085201000040310100108018804006000c4049132440300001000110050504324c00000000c2040032406200000822010000000018405aa4880c60091104c4300
  | 5 => 0x62a0864980000410188040000004206003000a2010018001100000d0008808000010820800240022020010a01100000c10188080040814402002040e2010019205101000c83108080060804400000380a201000a00510080000320404006480440200244022000002207100800c4200800006499040200200c1200001800310080012320808000801c400003000a2020010a4210080000324400006810a402003440a201
  | 6 => 0x900110100080214808002081440400204c420000108011000000a0188080020814402001040e2010018003100000c0028800000301c40000210412000001407100000d0204808006281c40400344062020000c05100000c1028808006080c400003040a2000019203100800d1018804000101440091204c43000010a0510080085038806a064882600002040a2020009224100800c4214800008010a4020034002201
  | 7 => 0x1a201100000c4038808006010840200204c0200000900710100081008800006001c40200320852020010007101000c80188040024014404000000e101001826410100091018808004898840200000021000019260101254c4100c00004000c4040032002201001a00310080048008804004200c4000000084102001a024901000c90288059248804600002040620200014031008000e0188040042980404000080e200
  | 8 => 0x10a03100000d0018808008418240000314062020018042901510c9008c000064180402003040e202001804290000000028408004898040000430812010000042881000c5008809928010a60000300412000019207101000d02048000028814404c9008063000010a24101544c9018c00008418a40016410c93000019260100800c80288040024014402001200e20100120209000000031440400401884000010041200
  | 9 => 0x10808000020440800001822000000002102000006288100000104400000000c20800000c0102000006208000000104408000019220200000c4101000004008100085200808008400c4040043041201001a0209000010132480000280144040030081200002080510100041018801828019260000404c82020018a05101510c9018c00a809192600003240e2010008201100104c9100c0000620044040021402201
  | 10 => 0x4208000050008800004800c40400210022010008207100000002344040020814400000440a2010018a0110080010018800000010a2000032440200000006008000000200400000001c2000000002104000002408100000204404000019220400000c41020019262900000002144040000108202000000a100000002008000000304404000001c20400000811000000020880800003144000000182204000000a104
  | 11 => 0x2881440200044062010018205100800c4100800006080c40200414c9200001080510100040038800002000c400001000a200000002488100051008800000009a20200000491010008001100000c5018800006281440000324c12000000060080800110188000020988400002100a2010010807100800c500880000628144020021006201001922090000000120404004800c4020031406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x482c2208010401e050282c0408070080a0206820180b050240408038180a04018080200
  | 4, 1 => 0xe830260501800100d04070101b0d034201906808300a098342e160a80c28020983c1612
  | 4, 2 => 0x48803e2b018a804290a0144a280189c4c250489046030282044081080c401f068203c08
  | 4, 3 => 0x8008602f04020040b07820220502814102e138281a10168945a1e07028580302868160b
  | 4, 4 => 0xc78091d87804051d00072081c054122d1b880060f1b0101035078d00a0f198c86203
  | 5, 0 => 0x2a0e0a652289409e1c0d0689c4d2612c9404249208e4622868884321104803f060147c3d
  | 5, 1 => 0x308b4c05f271343c5e17974b85b0d12c0a381612cb4591f910b0442b95892302a928481a
  | 5, 2 => 0x2494ce244381bc182d029b8da6c359a8b02d17870d2680119ccc652591cc86324910c45a
  | 5, 3 => 0x6008805d3f1f4a87c3c8300a2f089ecf4443c914f06702920ee763a9d0c60039998e404
  | 5, 4 => 0xd19cc41a120c092112a82d0e1343030020542910041a4201106822a204a679401fc7c1a
  | 5, 5 => 0x45878d8900e9100e8f22190344b2aa391a7f46110d44445a28080c221100089441550601
  | 5, 6 => 0x299c80a1e4c945303c2792d2e541707494960d0912c054a9492893490f1223f371540a0b
  | 5, 7 => 0x8830886c0ea894258320452aa016834709f168893c9d4e1b0949b198689e0c0599d3440
  | 5, 8 => 0x3b8fcce0d181554c1a0296872a133aa00a6e2b84cfe085398cbe79040314ca55222c5aa3
  | 5, 9 => 0x361f88844579b95c04332555a1a020e5460c5610cae0c0e1255638551c4964b25990a6a9
  | 5, 10 => 0x5c255341e330dc94a133a5844b72324cfe890226930b65a875683e0280166b2062c4dab0
  | 5, 11 => 0x32304780c04300004f3912d7e0c5f2117a0c02014dabc0292822a702aecb4ba460057205
  | 5, 12 => 0x2a134ee01221b9946f183240ac8360743ac763314966462211860c5194546000f2a58444
  | 5, 13 => 0x26b48183c2f910cea468b419e0567088966e38b3598cb3d04418224683006042b8695848
  | 5, 14 => 0x2722cdc916db69b2d826a88dc6e1d95cb8c924af1ae3e6b35424d4698f8c86216800185f
  | 5, 15 => 0x278319e1111391c6e22e18cce6e0d1ddc20c26964f44d0217dc00521b7d44de02b7422dc
  | 5, 16 => 0x74138c24b32954de6f649007a3e6d86880ac36124081a0d39dcc1a04394de8430171462d
  | 5, 17 => 0x2d3b9da6e1a15dd81e0d0a5a6eb751b894832a9fcdcc400031c0e0748b5a4e042211460d
  | 5, 18 => 0x8bc4345f11031386e4c0f1809616869e00867995de1a371152e2d2415588a72c260346b
  | 5, 19 => 0x44b49aaf22d1acf21201b548c79699e9166732a98226d4b160226708b552ce951a68e485
  | 5, 20 => 0x7b1f0d4387a8100aa3278f00061323d174556986008183b82596674b290703c00869e657
  | 5, 21 => 0xa84a21c22348c66a7e954aafc1f81496837dbe9f26f7c3dc7c6e17af1c88e24a2d1ad6
  | 5, 22 => 0x3d39834021f154b40c5240a03002528c0aac3f9b800d22699c7cff178e0223842155fc57
  | 5, 23 => 0x678e009073883088c4831e8088d82c12066724a9896f900b74746e3cb089a1a58868306c
  | 5, 24 => 0xd17c881202a34884d2c1507a7284950a6840d0b416941e11210012224c343c0d1a8d4d2
  | 5, 25 => 0x2a805fe01230108883474308d0b2a21e146d5196816d236809a46e41a88728400298fcd5
  | 5, 26 => 0x7a2e0f44a251fd16a122264222d47014d64d721c40acd6e33070392518c3405320689265
  | 5, 27 => 0x1c19d1a6d00a0d4c0c29434926341868161a37374aa3d561111c6d221f9041e2698cdc00
  | 5, 28 => 0x24910da6d22110c6026bb58690e221510a042c834886c3d3498251248683484063a08896
  | 5, 29 => 0x88810b024881b9fe5572135881e1c8021ea627a25a4013042c36041f24cd81116a84182d
  | 5, 30 => 0x1e2dc7cb84b0b404000030626630d034c264028f088e4022ac38a13692808ba009fc7112
  | 5, 31 => 0x5345818238a9110a720013802950d004880522031460c8a030862225254221a3d42c220b
  | 5, 32 => 0x16868786e51c69e65727bb400008cc3430a11e0f2308e062ad4838021b046bb8ba189c22
  | 5, 33 => 0x1f978ae491e129f80c290363e93022163c9625a480a648e844031c0d26236058807880b9
  | 5, 34 => 0x2bc8e44990245888d46d99d2c1144b4a16111f0e4da9d060b4aa2d908b4352062111dab7
  | 5, 35 => 0x169347a4d93a84ce6356214c00c00c9926848f9b80808261b8fe0592ae94ca5530124822
  | 5, 36 => 0x1e0722cd242930a83e420b5460c060f010820d010da3c27b74ce9b1e8c08c3880ca0ce05
  | 5, 37 => 0x28322c4e96110192b424a9e1293731d8ced211e0dc2f028f1461a2b9bd48638b034b851
  | 5, 38 => 0x2ba4603c691bd92960d030184000070ee082ab2e3f215099cb00516b74d65206134192d
  | 5, 39 => 0x639198c4e42194d8110d010ce20168e65e670a135c05d0d1e8886d97068027226954345a
  | 5, 40 => 0x1322c01478a4732dcbc00784c47f306915572441f28db60c41805064c7f9d0345f
  | 6, 0 => 0x6030184e8b4de6c1a273d26a4e411b9e8bd2fcd10af051289e805998312ca2429b8be6e
  | 6, 1 => 0x511b89c1a0d4f87ee8029ba7aa29e20a765f9b93a74f49bc343538064e4346e3706a706a
  | 6, 2 => 0xa1c4c0a01371ba2ca263b18bb42429b90b3f4106819410d4fc78f42ea16804a784fcd41a
  | 6, 3 => 0x644a954937032708378174ab480283188822bd1e8cd5a286a266f9e458703e360768884
  | 6, 4 => 0x9dd10d54d9fd326f168b1766ae84151492040d28930679f2141885a2c589482a0a0a96a2
  | 6, 5 => 0x46cde826e9b950a64e510687e6e2e9b878387420a263c9e530ba5f064dc340c324ee74bd
  | 6, 6 => 0x41068346e16d369a823717506829bcdcbf4f5f06a6ea2a74f00b3f06214353f8b17d0a8e
  | 6, 7 => 0xd1390af4744b8025f27538dd3d2ec58185f06210aae06795c8882410328c01a6d189c49
  | 6, 8 => 0xa28687d458b12034769f23a928d9da14bf1c519b89d500d504dc6e899b9aa6e8b4d89c0c
  | 6, 9 => 0xa8a14940c37510be85024d62c6e9b9266a540614c7882412090a049b1a819379d1bd9345
  | 6, 10 => 0x4291286828993a94f49aa889d3f7a53aa53436074ba5f6cb62920c2752834670097c8885
  | 6, 11 => 0x49ae45b540213a825f37069164ea7d4c34d59fb4e754e423c0345f063c2868327516a713
  | 6, 12 => 0x67868be54a61ba793e9e06a2ce893cf277390d458ae490d2109c059c3c1054e8b015d116
  | 6, 13 => 0x8b0143502220328f163750e7c5fa2d35453ca01383485373c10a8eaaa6c6136a5139a53b
  | 6, 14 => 0x273d0be1aa2cd692e89fcd488228b0e69b1674160d9358b07478572f93a2c5f16a16701a
  | 6, 15 => 0x65165a054117e924e064de9ebd1f83227494152419432f9750a5d91cf22d4e8b13a8b4a
  | 6, 16 => 0x9e17d055389c0c9cf006030781a9d176906e8b545054ea8a0a706e02975bb130d515e14d
  | 6, 17 => 0x3b9b8181a0d1b0345f428690a5702ce0baa241a1690f0a8bc2043c9a83093502fd14b8a2
  | 6, 18 => 0xac016ae1a41536765d1fd156f563744d0a1a2f2148822a09b9088e1e45835439f5540b13
  | 6, 19 => 0x9ea5a703e2e93878482a1d8a7412751e2d3c74069054c784a8dd592e95cbe5f1f529453d
  | 6, 20 => 0x9e1769005aed70dc04781928aa2a4a8a2d5b273d09c3c7840a8e8516cd4aa6f6498eb405
  | 6, 21 => 0x645a6a3e5117690a21e1ea9445a3938bb4c0d5226c05428300a5f0d458923827289c0f4
  | 6, 22 => 0x8fa88dcf0a2c5818e82ad469af02e8687c832708a6d428b06834058b210bf020d5441936
  | 6, 23 => 0x9c06a266e3c1b80b5f271bd9313064f1e08451bc0dc1a89d790a1a3751e7ea2a28683513
  | 6, 24 => 0xa2974d8e00ed8ec485272c4bb4a51522c40caa8f22c059e57d9f48b0d149af037581725d
  | 6, 25 => 0xa5459043c1e1543551061b8dca24117cae1a6ab4dfe5f9a83078bd02cfcba5fa8015e136
  | 6, 26 => 0x9bbc2764e2051e781a0d1f5e04d9fbc28282a503276e8510062c1aa6068f34442d901955
  | 6, 27 => 0x37176913f2ec4e914da2a8c5e0c7d0327c6e42d15045d9c1747c5d514cd0a4d0628a6e6e
  | 6, 28 => 0xd51517519eb36c4cc4286892f00644cdc5db2a08dc6e2aa54341a3607434482a8327b37
  | 6, 29 => 0x743c09a84a2832be6e42b24907642ce66685aa9741885a21fcae0c11556ab478b51ea33e
  | 6, 30 => 0x370145a0ca0532740c37458181a415a2883cb3832746e26d16cd4948939453d571a95d4a
  | 6, 31 => 0x4283104050606a2d44374fa8a4eb15162d550d5a604e8271c9045d56522924e511b9e937
  | 6, 32 => 0x78528ce1a2e8faa40124a8835360d4f5e4829e11ad737a2c4ed497a94fea25f351750a9e
  | 6, 33 => 0x9d45818a27817d0485a2a8a9237511fd2d37a4458be829f83139489f1768cf01e13a6f13
  | 6, 34 => 0x42cf2aa6eb75b4c96c511ba95499dcec185547236880c02aba98822497e2ccf37d365e83
  | 6, 35 => 0xb78140b0227068dd3a9c5280aad9bbd0344d9f9b80b4569cce6c9aa29b8cc0c9e1b89c82
  | 6, 36 => 0x784fcdc1a2ecd2941a2c4dc0a3c512dad735472362c0c59d0a745f273d28d45512bc186a
  | 6, 37 => 0x2fba2863b32155045d67c4cdd522fbc22d719ecfe8c0c27111e8a042ba28a852f97c3570
  | 6, 38 => 0xba32a6c0cb9d26e485224ea2c5f9f3fd0ad5a52089a6e429387ca29e1b508a237458cea3
  | 6, 39 => 0x33d5435494103018cb781b89c499e208181aa286a7937a586a9537250f50a6e9bceeeb49
  | 6, 40 => 0x4120819162220a7c6e0d51c9c5f7a4f69aa251ae40b3ba18f0345f1e5daaad0a8b38340c
  | 6, 41 => 0x1e17e797702cd83c8206030ee4e9bd169c4e7a13a754e02d09160c2fd24194e51459e13f
  | 6, 42 => 0x7a12434a28b4580b457445852859f0f28cf002815b8443399c18840644ef1162a515453f
  | 6, 43 => 0x4106818850d5526d45a4d2a9a85a486a8a5f3d20a6c8542c59cc4e2ed1c18ac89868184e
  | 6, 44 => 0x740309c6e7a4fe05160d3c28b13a19b89d43413a0b08202c4cbe8d0d138ae5fa3046aac1
  | 6, 45 => 0x37508be3da54ee7e0ca397e8e6e42cd9041a89939e83c45d26d682a49fc9b168b06a88a2
  | 6, 46 => 0xd4fa8b4da19b894f0bca08ee1a784ed0a0c415e22c6c3745835162717690a20d21516f4
  | 6, 47 => 0x2e9347d1337176901a42bd09d45a1238dec93745a04849b4f8c73d2ed22944e0d4590b16
  | 6, 48 => 0x3750687459d015046f37325e0e02f9b83547a73c2a23e0d54e7282a38305b4945cf4ba82
  | 6, 49 => 0x9f8309aa232288353642955e116783c2f551a11b818ff373c2a34d27531e9518b44d040c
  | 6, 50 => 0x2e88a04059fd06261a273d205359f45a6a7fa93a2bf45428107c1a9e1de2d3f743822d44
  | 6, 51 => 0x9e196403e89cf818a242d18bea22ed22f6a2060f4be829b176916374176880c1e1e94482
  | 6, 52 => 0x2ea7dc04e0283035411e3c1e0f0b6208fe121fbc1e0f0372162c5d4106ac5472a830dec9
  | 6, 53 => 0x2ec4de05d2ed22917c2fa587a5f0d522771351069e863372150b162bd7d9e0ca42894536
  | 6, 54 => 0x271b9e0f4a517d0477a8d455942a506aa24ea29b8c882aa95e8ed5a534ea25d9e544dc6e
  | 6, 55 => 0x74208ba6337216781a9da08ba1a1e3c0ba7aa8190788537530340c2a8310a4a4117d0533
  | 6, 56 => 0x273c0dc3e0613a26f4783c0be7a1c33cdd13064fa8b162e8328e1a9f1349ca242d34343e
  | 6, 57 => 0x2f9922c8278014be55a783295492bad55c965a354dcd397458bb478121507554ca08de5d
  | 6, 58 => 0x782868f167828afb38271ba9c1aa8bc2874c744d4cee4a783279443751dc14fa88690a3c
  | 6, 59 => 0x1fd0a7a27515086e
  | 7, 0 => 0x9e4d8346e061ba821a3706835440d5566c6e06031045f0d030193a8b4fa92a202a88786e
  | 7, 1 => 0x9d868341a064f627370d068181a9d068340ca6a8819023717435449b8f2aa820d520340c
  | 7, 2 => 0x9d3a0341a8b030184ea744e261a064f5445d3706a7a1a0d1b81805a255419169d216886e
  | 7, 3 => 0xa2814dc0ca6868dc6e0d508186e9e13a9c0c9d8301941a1cf4dc0c3703226850d1b8353b
  | 7, 4 => 0x37030353c06174dd029aa14780ca0bc28935a1554dc6e37031e06e37030dc0ca1868781a
  | 7, 5 => 0xa8d3605169ad1cdc6e37538dcf00d030dd422ed20dc6e9d1ba781a78534dc0ca0868dc4e
  | 7, 6 => 0x9f06a874178214340ca8868dd47781b8194d2ed201885428168a0c2750a9d3d743c0354a
  | 7, 7 => 0x781b835513706a2c0ca3a88340c2ea168ae806512aa0c1e458781a06032920c51032941a
  | 7, 8 => 0x2cdc181a37030dca20d174193d2fd1835429bc0a6a0c9fcea2c6e0d1b818853706a8ae8
  | 7, 9 => 0x1e068343c06529d1360d17c195151068180c06014194641288181aa550e7f478b3c27c1a
  | 7, 10 => 0x37508346e0d1b90536371b819490d030181a78139e8822f868346ea386a8c0c9ba88bb48
  | 7, 11 => 0xd1b8786e06174dc0c375190a0c78069040c370680b3f061ba921a0d0309c4e0d3d144a2
  | 7, 12 => 0x78068dd519b51cdc829dcecdc1a37176905d37014186e511b8dd1337068181a0d459453e
  | 7, 13 => 0x4e7a174dc1aaa9b8dc6e06208dc053745a7c6e371b90a1a
  | 8, 0 => 0x37068dc1a061b8180c37068dc1a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 3 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 11 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 313 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 304 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 313 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144)))) (range_split (range_split (range_split z4_160 z4_176) (range_split z4_192 (range_split z4_208 z4_224))) (range_split (range_split z4_240 z4_256) (range_split z4_272 (range_split z4_288 z4_304)))))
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
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1141 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 1136 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1141 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560)))))) (range_split (range_split (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))))) (range_split (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992)))) (range_split (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)) (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136)))))))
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
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1319 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1319 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976))))) (range_split (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056))) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312)))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 292 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 292 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 21 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 21 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 18, 19)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (18423086586383811523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129586__k11_aux

theorem PEqualNP.Outside.V_meta_129586__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423086586383811523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18423086586383811523 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129586__k11_aux.upper, PEqualNP.Outside.V_meta_129586__k11_aux.lower⟩
