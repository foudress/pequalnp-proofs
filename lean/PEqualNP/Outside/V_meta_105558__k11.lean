import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105558__k11_aux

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
def goal_122 : Nat := 0xffffffffcccc0000ff00000000000000ffffffffcccc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff0f00000ff00000000000000fffffffff0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfcfc8800fcfc8800a0000000a0000000fcfc8800fcfc8800a0000000a0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffcccc8800ff00000000000000ffffffffcccc8800ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0f00000ff000000a0000000fffffffff0f00000ff000000a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcfc0000ff00000000000000fffffffffcfc0000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcfc8800ff000000a0000000fffffffffcfc8800ff000000a0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (26, 58), (26, 90), (32, 96), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (48, 112), (50, 58), (50, 114), (64, 96), (66, 82), (66, 98), (72, 104), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120)]
def r1sG : List Nat := [18, 24, 26, 26, 32, 34, 40, 40, 42, 42, 48, 48, 50, 50, 64, 66, 66, 72, 74, 74, 80, 80, 88, 88]
def r2sG : List Nat := [82, 56, 58, 90, 96, 98, 56, 104, 58, 106, 56, 112, 58, 114, 96, 82, 98, 104, 90, 106, 82, 112, 90, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [81544690677856, 46292404428856, 81476237942866]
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
  | 0, 0 => 0x3ff0f03c0fce03ce0db32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab7ff6f4bd4fce17ce5db32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_95
def pairsG : List (Nat × Nat) := [(11, 75), (13, 29), (15, 31), (15, 79), (18, 82), (19, 83), (20, 84), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (25, 29), (26, 90), (27, 31), (27, 91), (28, 29), (28, 92), (30, 31), (30, 94), (66, 82), (67, 75), (67, 83), (68, 84), (69, 85), (70, 86), (71, 79), (71, 87), (73, 75), (74, 75), (74, 90), (76, 92), (77, 79), (77, 93), (78, 79), (78, 94), (80, 82), (80, 84), (81, 83), (81, 85), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [11, 13, 15, 15, 18, 19, 20, 21, 21, 22, 23, 23, 25, 26, 27, 27, 28, 28, 30, 30, 66, 67, 67, 68, 69, 70, 71, 71, 73, 74, 74, 76, 77, 77, 78, 78, 80, 80, 81, 81, 88, 88, 89, 89]
def r2sG : List Nat := [75, 29, 31, 79, 82, 83, 84, 29, 85, 86, 31, 87, 29, 90, 31, 91, 29, 92, 31, 94, 82, 75, 83, 84, 85, 86, 79, 87, 75, 75, 90, 92, 79, 93, 79, 94, 82, 84, 83, 85, 90, 92, 91, 93]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [98162774332498, 97955774026324]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4c1067db
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00aaaaaaaa00000000aaaaaaaaffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaa00aa0000000000aa00aa00ffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x266a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xf0ff00ff00fcc31d60ddafff0000ffff000f8f8f0fce00c6e7cee3dc031000d00fffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ff42ff48fcc73d65ddafffacbdffff6aaf8f8f5fce55d7e7cee3dc073425d48fffffffaab79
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 75), (18, 82), (19, 83), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 96), (65, 97), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (72, 104), (73, 75), (73, 105), (74, 75), (74, 90), (74, 106), (80, 82), (80, 112), (81, 83), (81, 113), (88, 90), (88, 120), (89, 91), (89, 121)]
def r1sG : List Nat := [11, 18, 19, 24, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 66, 67, 67, 67, 72, 73, 73, 74, 74, 74, 80, 80, 81, 81, 88, 88, 89, 89]
def r2sG : List Nat := [75, 82, 83, 56, 57, 58, 90, 59, 91, 96, 97, 98, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 96, 97, 82, 98, 75, 83, 99, 104, 75, 105, 75, 90, 106, 82, 112, 83, 113, 90, 120, 91, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [47396093583416, 81544706996576, 56260905620024, 73784102510667, 45462685635168, 73783968292946]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeb22fc13d4c18fe0847dbaec75ad10a2
  | 6, 0 => 0xe8ecd955d717d1f4cd1a0691c71ce7d4c2852d10739f5dad569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000a000f000a000f000a000f000a00f000f000a000a000f000f000a000a00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c08080c0c08080c0c08080c0c0808f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0000000000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a00000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000f3030303030303030303030303030303a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0c0c0c0c0000000000000000
  | 0, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20c494290672814833140a4188205
  | 6, 0, 0 => 0x244189206890622a58822a600620c4903d88e188a06690622818622a580620ca9581883125406
  | 7, 0, 0 => 0x83115206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0180006607e70060001fe19100e3e7878679c00001ffffe00ff0007f8007fbc3f0001fe1f9000387860479fffffe0000000
  | 0, 1 => 0xe3e00000003fc6e5ff995ffcc1b97ffffe57ffffe00001ff0f03fff80781bfc7061e1e618cc1b966665654038f80000000
  | 0, 2 => 0x38f9fffffe7000007ffffffc03ffe01ffe01
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf07882aee87e782f20abfe1b955ebe7878679eaa597ffffeb8ff4127faa87fbc3f20abfe1f9556ba7868479ffffff5555f47
  | 0, 1 => 0x55ebe5050651ffdeedffbb5ffeebfdfffffef555a6800001470f037d500781aa85061e1e618cc3b966665657fffff5555f47
  | 0, 2 => 0x3ffffffffffff000002aaa82e002fb60155e01
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdf0605d7bfe114ee7dacd9be60d528e8595bf14b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 28, 29)] (by decide +kernel) (by decide +kernel) low_124

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 80, 82)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 75), (13, 29), (15, 31), (15, 79), (18, 82), (19, 83), (20, 84), (21, 29), (21, 85), (22, 86), (23, 31), (23, 87), (24, 56), (25, 29), (25, 57), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 96), (65, 97), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 84), (68, 100), (69, 85), (69, 101), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 104), (73, 75), (73, 105), (74, 75), (74, 90), (74, 106), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (78, 79), (78, 94), (78, 110), (80, 82), (80, 84), (80, 112), (81, 83), (81, 85), (81, 113), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [11, 13, 15, 15, 18, 19, 20, 21, 21, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 30, 30, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71, 71, 72, 73, 73, 74, 74, 74, 76, 76, 77, 77, 77, 78, 78, 78, 80, 80, 80, 81, 81, 81, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [75, 29, 31, 79, 82, 83, 84, 29, 85, 86, 31, 87, 56, 29, 57, 58, 90, 31, 59, 91, 29, 60, 92, 31, 62, 94, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 97, 82, 98, 75, 83, 99, 84, 100, 85, 101, 86, 102, 79, 87, 103, 104, 75, 105, 75, 90, 106, 92, 108, 79, 93, 109, 79, 94, 110, 82, 84, 112, 83, 85, 113, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [98162774332498, 96886330170708, 60676199109176, 81544756352096, 78268113707083, 33188525855261, 84856126782048, 98085364260920, 98093266909280, 98051006026296, 98084623176276, 77198200092768, 33188506067000, 78302344132690, 59572393036600, 33222768156728, 56260905620024, 98239577398624, 98093215980884, 83752319142752, 78302339227732, 84993902665824, 29889974788152, 98058907170920, 98192839103570, 78302057609312, 89366681310290, 29889991434296, 33188710998072, 29889974181176, 58468585919032, 81544706996576]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 21
  | 6 => 272
  | 7 => 1610
  | 8 => 970
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d0864802f945e9110d3812b
  | 5, 0 => 0xeba1b07bea6790aac92ec6bbc919c5cfc70249feb58b3be57e2daa8c7de7205c7333026070bb8c905f6ccd265d1271ca5716c2155413e03353fdf6c74f7cca7c4df1aea6384161bc382326ea120ae38e075f074a
  | 6, 0 => 0x34ded4b234660d3d33e5e0d1333a4d7732c248e1327ad12e31d078973122b2b530d6b87e300a0c6e2fd762572f909cc32e8a85c52e8638c72e2b332a2d072a8c2a206e88287014d5277a770325ea56ce25b2dcc52318d7f723013fdf20cf87b720083ef41f8354b01c7ad31c1c5b0eaa1b9521e31b6748461a3c22a3180b0ed617f6bf5a17f60dea17c812b617b8e2d6168247c715dd05c8159b95f91392437d134344e811b7366911b2202f0be04582095b2f3f08fe149408842f72075f074a0739069b0734189b068b6eee0663747905328a8d0528fa0b04678400042487e003fbb53003eb20ac03e2adf403bd640f02132b2d01dca6b401c3407e00e168b9
  | 6, 1 => 0x6f3d45116f1946906e70be3e6e1b49356e0e06ee6d4d492d69843af2677e24e46599a58a64d7ee49641a975d630d801462f87f2860a42f895f1ccff45ea43aa85e913d855e0cd01e5dcf7bb75b93fdd75a3bd20459add9375819318b5812f43d57d284f0577445cb56be3125566a323c56500f76563b4f6555f85345559e4c6f549b8b3854767eba546f6d4251739cd85083ac374f69f53e4ed766a84d90b98f4d6f88404cdf17f24cd41c9e4a722e7149aed6e9498fca784953b4ad48a6bda64665d3b74569472a453ebb0944f403db410d27393ca60a5a3c014ab53b9d8f363b690aea39a0d22d3900dca537e13b5d3701c37135ce4f5b35c52ac33521d7ae
  | 6, 2 => 0xae84c4dfae594a87ad2fda35ababbdc5a9e6bfa2a99cc20ea98f3d71a7dd2f69a7c82e7da5f30a30a5b00e10a552521da4802db7a4403eeea3e6342ca3a52c17a2f0284ea2221114a20d1028a13dc0a3a03c5d07a0270da6a01170819f6484f49f2ba79f9e7864069e5912979e1616779c8afaa19c6531169bbf8efb9519448591e6f97991aec747903098858ed245e38e7e863e8da78b0b8d2960bf8cdb9e198c4f117e8bf3a8f28b72df23890e09fe8798f62886bc72e586891bbe855f4ae184961446844444e0824332548125aaa67fc765b07bba9b5a7b89285279137e2978bcbed2789afcba787b791f76c4483476536779752d7b6874bc2934722a9986
  | 6, 3 => 0xedf2998ceb9ef30deb7f86d6eafacdc8ea8d62a6e95b83d5e8dffbfae745800ee744e28ee71776f3e704dad0e6fcf209e60d6ff8e5b04d62e451d096e4061119e2822864e153fe68e05251a3df4548b4de242b59dbd89dc3dba9baecdacce8dcd705d8edd6ddd330d505cdb6d44dcf11d4388bead3a1f538d3498514d1f18e57cf7bc682ce879c09cdff7a90ccb3d778cc806c57cbc55268c9439cb4c883443fc751f35bc6dbe3fcc68e8360c405e489c3438b98c1cc4e5bc18e893ec179a1d2c0de0a54bf97d4abbf56d4f4bf54d88bbeba51b3be5b260ebb6bb953bb2e9928ba680d87b96108cfb51b6280b37eaaefb3149fb2b2eaf88ab1c02771b1454f7f
  | 6, 4 => 0xff18e816fed3f6a6fec97ce0fd9d254bfd7da9cefbb77e2efa0712c8f9b0facef99bf9e2f7d6ccbbf5d78a13f2e97e2df2af167ef1a3991cf0f57b6ef05f9828
  | 7, 0 => 0xa6e173a0a606dbb0a448bfe0a35e04f0a03363809ff173d09928d3a09380fd40935c21c08ff05a508ff049108c240fe08b4d95c08b20ca80894db8b0891d3ec0877477e086f3aa9085d631f083dc17407a8ba9d0797afc70789692e072f7f9a072b8fbc06eb86ba06e6a5af06931115064eee3f061fa53005d95f5205cb050505c9580405b5f86d05936841053317930513ab5c04bec3ef047e33be044f8bc2044817e303b4ae7b03ac647f03ab2eb503652a720313303702faa2e102f6ee5302f1115b02efa85b02d6b59702bd11b1029be8b6024a68570217f6ea020f2afd01d9bbc601c8edaf01c0a2e7019d61e401844485010419830017399300162e73
  | 7, 1 => 0x1381e76c137d159a13451f54133811941320e2ab13029028123800681218da5a12189431120d0f3e11dcad8f11d6327b11afeca8116af14111427efe113ef7131139a35a112796b7110d860010e836ae10d0e741107ee1450ffd77280ff491300fdcf1730fa5401f0f951dac0f944e600f4dab8f0f3ec5f50f2360c70e9ae28d0e977a600e7231730e6fa2b50e68cf550e3a65150e3120a60e18e35e0e150fb00e05841f0de6ddd30dde8d690dcd9cad0d9699ce0d7abef60d634f9d0d539dae0d1cb5990d07549a0cb1462a0ca67d530c495abd0c3a54940bec25030bda75390b5267ab0b4e86960b37ca880af91c830ac3c2f00ac27edd0a9cbbfd0a899ff4
  | 7, 2 => 0x1f60509a1f5c86281f459c611efb0e661e78be8a1e22fe391e15127d1e0eed781def9c091d74b63d1d20e8041d18c2e81cf51ab41cbc460c1caf01861c98c68b1c355ec21c2ddfdb1c1b4f211be5404a1bd7173a1baa94c31b8667f21b6db82a1b5765041b56186d1b2429571b1bdf051ad32a771a6f1cbb1a5e9e631a3925dd19f6988819574436194dd8bf19011df918ec568a185335d217c28e8f179f56e0179e9253178e88c9177f261c1776e90c17294bbb16f9ee2416672ff0166030cc165ad6cc163e723d161f05b6161547e0160fd86c15e7beba15c96317155b231b1557faf4154ba2b4153fddbe152a79fa1527cf5b13db80c413cca60e1385109f
  | 7, 3 => 0x283e33262829122c28182ffd27d81af0279c0d672792ed33278b7ca52773b8db277030e42763609f275bfc03274a0dc3274327e327085b0227081a18268122ff267a268c266ebc602637f0272604191425ec2acf25b1f571259602d1258993a225771f2b2575c09d255e07d7255ab8c62557a55d252dcab1250731e924226c1b23daaaca233bb589230182f322ee679722d2918722a1d944228314d122776461223b4133222f34b621fca9e321b89a862192358f218e6eda218bec96216d20eb214d3cad21418647212b7e1e20d44a1520b904b820ae55402086e9f020784d89205b4efb20525893204a2fe51ff503dc1fca32a51fa8382e1f951b0b1f72cf5a
  | 7, 4 => 0x320abe7131fa49f931b11721318250eb313229d3311bb38730ea050630c1874830bb44653096061d304fadc830304683300a00b02fc5c9d62fbed9f72fa77c282f4f3ae72f3605002f30353c2f1cdf502efe3e0c2eb9c2762ea2529b2e2d98992e1b1a982dfeff862dd1e7c02d8fa4172cc91d662cc663a72cb0f75e2c89e7172c6d3d172c46766c2c0bc31d2bcb97e82b92157d2b895bc02b87e9732b6264c42b57f9062b57d14a2b4b5aef2b00915b2ae907422a9d14172a79db8b2a71b0ff2a5c92ff29ffda8d29ef0c8229e3487529c92c4f296ceded28fb3b4428f4c9af28e7344628c82b4228c575b728b48a2f28a985ec2891e9e2284b8a6b28453d97
  | 7, 5 => 0x3be1bdfc3bdd40a63b997b553b8dcaae3b6018463b4f2ebc3af7f12a3a9548e33a7021c33a383f083a18d2d13a12801f395d73d2390fc926390d6cb5390150a338b4604b386169bc38552e7237ffac0337f4cfd037e13b5d37b7f2a037b0ead2378487de377e35a037737a39375a48f8375409f4373c43c536ae2358367e9fd236761c5d364a8554360ef7a235f8a65b35decc0935d93a243580e82b3535c06534f5a8ff34e5111d34ceb49e34c0a98034b1ebf234a6bbf33489fd6b347febe2347ab70e34646c673449995d343c0d4d33d4889233b5372333abf1fe33a2557d338ca3333352c3963315346132c545dc328181fc327dfa05325fc7243245056c
  | 7, 6 => 0x46a7880d467018b6466de1674640145346250cd246189aea4611317c4598f8e744b5fb63446036eb443990f34434ab2043fcd50743ed5e42439b6892436df6ca434e2aa4432daa8d431e5fe642b7951a42a4fe81428bfec14286ca78426a40324234e40242308009420dede241ee1c4e4193f4d44183e57e41774a6941665d3f4128b8584119e2ab406732c94062af3140615e6b40438986402224163f8ec7693f4904683f2e5e1d3f0ca2f23ef440913ec585cf3ea6761b3ea41c313ea0d5ee3e5784fc3e466f023e0eeced3df1af803dbcd7213da1925e3d6d90453d3fa6333d3953f53d2edc593cd24bcf3cc63f523c766e513c763adf3c7613233bf15eaf
  | 7, 7 => 0x500b2b294fe776f84fe731ea4fe2b4ad4f9b58fd4f594f494f52bb704f475a144f3dc68f4f0922304ee0a3f94eb5fc344e8a9fb74e1e257b4e13becf4e04f6154deb255e4dd8b96b4db234114daf738d4d974eeb4d9065bf4d4ed7674d00fea84cf7253d4cdeec904cafc42b4c1cf3cc4c0ef5b44c0ecdf84be9b81f4b96cca04b5bdbda4b4d97c54b0bb0284b03f5024afb74aa4af7ca634abd17144ab6d73b4a99d2974a77870c4a50ca294a3ef61a4a1c659249dd75b749b1e552496b86dd4924730148fb6fdc48eba98648d1af4748c46ed5485aadf0484a46c948471d16481a5d4d47fa249147bfe51347bf57b047839bf64776b23b471a17ac46ccef2a
  | 7, 8 => 0x5af9d14a5abda2825a9eb6445a9addfb5a82492a5a659f515a3f1ea55a2ad2705a25d20559f3f5ad59ea1b6859a76ea1594ce2995913de8958990b0c587d303457b3b768577b60b0575c89275758950457105f8756b3e7e056a319c956832d6156706fb2563b4f6555f8534555d252965542dcad54ff352254ff0d6654f92f2554c4408554afdd6d54ab2a7e549072755463fdb55462dc1654323c2253e2c52953d021ab53cbd68853b74a9a536a91e2533f520a53387eaa530a146a5300cffb52fbda2752e892b352ab4345528bda6c51ea0e22519b33e65127d96850f6596350e3310950d6549e508fed595075d6a550705f92505c8c79503aa5cf502950cc
  | 7, 9 => 0x669befb8668c1d89665b3665665459e066277262661cab1865f834e665a3f96a655ca04e6546d6d4653b971b6526cf0a65019c15646f49c66444e27763f6989a63e3c0956368653462fb621c62f2ad8e62d1bbfe62b8b0a9628ff35b627501436261d50e62551a036252acaa6236c44d61dfb50661c4ca09618ded46612176f46105ed1760fa863460b4ef9f60ae44c560a4d645606b45c560508264603d677f6036b9165ffe7fcf5fc39fa05fbd65735fbc55855e8b0b645e7a70745e588f0c5e248cf35e21f32a5e0501665dfd2e695d378f395d2a089a5c6f06355c5e381e5bf0fa2a5beaa7ec5bd7019d5bc1c96e5bbae5095b8fdcba5b839fc65b5bdba7
  | 7, 10 => 0x708c04e070607915705a60a2705255ab7047e444703d20ac6fc74e8e6fb3b7ec6fb1d58c6f3fcb016f0d31046eaed9536e9fc14b6e93a4626e6c0d696e62e1246e4afb076e3170506e295eb96e0aa3406e0704176dff6f096def1a866d97da976d95e93e6cf2dada6cf2899a6c80a4fe6c1996f76c11d7556bd7c96d6baec7116b7f01cc6b7413c26b47c2456b2975c86b1610486b141f176b12ba756af45aa56acca3e36ac05b686a7750716a5d6d8d6a37df896a2a681b69d17f0b69bc5eab694cec216903158268fe19c468f20d4768d99ab16876799a685cccf868493ead67dfa94067479495670e1cb866e2dce066dc098066d4866a66ad9f4066a45ad1
  | 7, 11 => 0x7b7c66037b6994847b4e4f277b4e07a07b32b7c17b2cdee67b205a2c7b0f8c157b0c71ee7af61b537ad042277ab58e727a9af9cf7a3115a57a0183e779f31e1879ceda5379bc33b4799058d5795538f8794fed057947844078dfec1578d5104f78c7fc7178bfb35978a437e7789757187884e67878804a3377dab3ce776d562d771b1afa770960d076f2570576963864768628ac761b00327603029975fda0f175eb62dc75be4e0675ad674975a0e3a974e938d074a65cec744c28c07429c6ea7415c86473ec8ea573e0f2557375947c73728860736600f473364a8e72e9199271f0a60171e9d2a171b223f271ad56117199e6aa713c407e7131f8f0709007b3
  | 7, 12 => 0x842f35f483fe0d7283f8cc0c83bda70983bb23a983b3d10983779b3f8362830d834e727a8327345182f8a7a782f8317e828287ca82649a208259ad8b81d34bb5817ed1328168d1ec8159c9f0813b656d81141d2980e9e49e80dbab6280b0623380acc0b2809a223980761e00803e2e718021e164801ede1180199cab7ffefe8f7fbbfeb07f7b8afc7f7b54437f6653577f6643967f570ff07f0d5c5f7eeebb767ec7e80d7ebd748f7eaf71887ea358697e8418b47e70ae527e17f8337e0543c57dd44e6d7dd0fff87d475ee27d1f84c27d0d2faf7cff4c067cfc958b7cd4847c7cc47f257ca7f6d87ca1a49a7c4de4f57c23b9497c09507f7bfef9227b92d590
  | 7, 13 => 0x8f0d1f5a8eea1bbb8edeed6e8ec54b3f8eb62a0d8ea617348e8f31768e1e958b8e112fb38dc931fe8da15e9c8d4c72af8d44168d8d33e3ab8d32f1478c8f94688c7cc56f8c492e8e8c4661908ba7fbe18b245c928ac96ee18aa4cf7d8a891d648a36db318a30ebad89f3052f89a68d6f898eedb2898c180c88dc4f8288db1f0e88ca1326884a06e7883da61f883a1e28880cee8687ef607b87c5dd0987bd0df287af6dbb8798f628875cc5a7875bae168754b3908739ef8786f378b486e9adc286d4761386cf900d8698f625868b433b85fcbcd385caad4c85ad787d85325e86852666f08505c93884c913ff84961446848f9194847892e4845e76be84554d61
  | 7, 14 => 0x996ee66c995eda82993a63059907b8ee98d7655998980c919886f9ef986c1293984822e49841accc981c1dba97e1972497ad9c0c97a19848979656a29791c134975b89c197558bde974009a197363a6f96ec295d96e4dc7b96c84868965f42d895ffada995bc18de957fab2195774b2a95738f3a94b4569094b35c5a949cb6d3948bb7a094750ca2946084ed944734e5942c912a9402932593f2527193a5851b938aa135938751269329b46892cbdb9a92a543ce9275fb82926503fb9248a43492479861923a28c49213dceb91eef7d391c014fc91a80fb191a06b6c91945fd991748ace916f65b4913362cd9113a2ba90f27a008ff1716e8f4736618f137198
  | 7, 15 => 0xa2d4b0bba2af6169a2836283a278a8dda272e4d9a214e9d2a1d88848a1b1b3b8a153eff1a14e09a6a13dc0a3a12d1aaea108de05a0ba5741a0a291f7a08d7b9ca03607f4a0331f3ea02cd5eda01d40449fe9ec669fc3045b9fa5b8249f774de49f73db939f6208409ef5815a9ef1b5419ed032089e6d2d9b9e5494c79e522e459e0341399dede79d9d8b78239d68ba619d4cdf899d1992669cc20a7c9cbc98229ca0039b9c952b279c8b4a339c8253ef9c2a058a9c115c8e9c00885b9be130f59bd756da9bc688c39bab27c59b0d9c679aff38ec9adddd159add7a5d9ad50d409a8eaf199a552cae9a3e72399a1ae87b99ffa31e99d4205d99c3a88c99be6726
  | 7, 16 => 0xadc0bf04adbe34a5ad6d85a0ad673362ad49e388acabc3d2ac9d4b7eac82173dac5bd2c7ac52b293ac2a84c5ab915a7fab74cbc3ab6b9f0dab40e85fab401a12ab392a54ab192b4baaf7b587aa9420a4aa706fdcaa5056b2aa1d5a1caa0b4670a9f31830a9e6bfa2a9e134e3a98b533fa94db1aca92d2baba92d13a9a90c9d16a8b36feaa881cff4a8472532a8069e47a79f75eda6f4aca9a6eefa16a6b3d68ea6b27d86a6a8f0bfa699e0a7a69833a6a6980beaa6935b48a66ecf14a668c145a626a7f1a5f12649a5eb437ea5b70c88a5aec798a5577d20a52e01a8a50c4a0fa5037e37a4d55030a4711767a450281ba3b43106a322030ea3120dc9a30fcab5
  | 7, 17 => 0xb78e6097b777c4cfb754e947b6c11026b6abb9aeb6a0808bb697a195b678c9cab6783b91b659775cb626b41db60cddb8b5f12616b5e996d6b5a4d64fb595369fb56b533eb55bb435b5582c3eb530286ab5179399b4ec0e2bb4b86120b4098ec8b378ead8b335e757b3121ee2b2df2d80b2de4f3db2ca0770b25f9167b2115aa0b21132e4b20a6775b1d7143db1d6f7a8b1cdd83eb1c24a7fb1a6cc0fb10c4537b0f7444bb0b93c27b096b845b026f193b0040d53afdf39f1afbc9d27afbaf1aeafa095e0af9c5338af7c2f46af78afc3af750a15af6debc9af5c0aa0af24759caee092f6ae41a896ae322b3fae1cc239adf88a58ade2d942adcb1738adc1bc9c
  | 7, 18 => 0xc1dcdf04c1ae50e5c1ae1c07c18604b2c17153efc1065cbbc082a4b8c059c81fc047c27ec0026716bff03c62bfdc2143bf6b2baebf16cc31bf0f29e3bec49acdbea16afebe8be309be642babbe4758f3be3fb74cbe0edd4dbdcc3961bdaed146bdab94d2bda6d551bd67066dbcc4201ebcb49530bc9c0c5fbc7dc022bc56fac0bc53f60abc346a2ebc2492bebc21c0afbc1a0e58bbe8989fbbd46856bb8c09eebb83c426bb3418a8bad1e529bace1b3bbab69fccba8d4357ba83340eba4cdd92ba4748c1ba2102eeba0d184db986a9a2b94cd0e8b9375b9fb9113bbdb8e1ccfeb8d0c4b4b8adcae5b89a4bd5b874fc83b859b78db84bc6d0b80c888cb7eddc70
  | 7, 19 => 0xcbaf31f0cbaeb235cb64243acb37e1d1cb214f4fca8794b4ca78034cca272c69c9c9b956c94813a0c945605bc93dc6ddc8ea9f01c8bc9a67c8bb1e6fc861f688c85513e3c83d4718c825cba5c81f2730c813aa97c800b15fc7d6f5bac7d6cdfec7acca24c7a5f6c4c764c3e1c7568cb5c7560acdc6d7d67cc6ac3bd8c6a2402cc685a84bc67ed741c6380503c5fd924fc5fd51b4c5c6048cc5b429e9c5ab5ab7c59b4121c56630fac53386e3c5117161c4ffd09cc4f21ff2c4ecb374c4a27a40c47e3942c45e17b7c45af3f8c4198dc8c3eaac78c3e25d53c3c6c763c398714fc38757b6c356a77fc33fde0ec31dbbbfc2cd0c77c28f84f6c244f79fc2346079
  | 7, 20 => 0xd58069dad57f5945d528abd2d52267b9d4c0b5d8d4a27a0dd46a395dd43ee6d4d4309aa7d40d082cd3dcceafd3c8e790d3a750bdd3a72901d3a5f1ecd39c51fed3984e2ad387fbd7d3498514d3208cfbd28a48fcd275bea4d2218c4dd202a09cd1e59b74d1b12bfdd17678aed174ff90d14ba1afd144a0a0d130158dd0f9b3c2d0f8e240d0e5cc5ed0e2cf0cd0dc7e4fd06b46ecd0563805d0298d22d02833bad024ef3bcf8088dccf7276c2cf007eb0cefcf6b9ceaf8706cead288fce860bb7ce763cc4ce143b7dcdd53e1bcd3d5fe9cd274301cd12cf75cd09af41cc9ce5a2cc8c178bcc7f1d10cc731093cc5c9d4fcc478247cc3dd6abcbf7e50dcbc5e90b
  | 7, 21 => 0xde842ec3de7a2fb9de635fcdde5dd1ffde1a2cf5de02e232dda7b50cdd99ddf7dd6b91dedd4c2fc8dd455094dd191330dd18b4c9dd17d239dcd10b06dcc2863adc9d7196dc71d6f2dc3e8f5edc33cd8bdc198727dc185a64dc05a8dadbef145fdbbbd8b2dbb49797db8b9fa6db57c61adb2135bedae8fa02dac56bb6da7d8061da706628da655b93da584788da222d67da208f12da17b84ada117184d9ec8cf9d98405e5d96e51c4d969bdaed9653f2fd95125ffd944bbf7d90dbaecd8c49050d7afbafdd79fc674d74b9fccd739dc77d73642d7d73134cad70c6e5bd6c3da66d6b70195d654ba97d633f60ad6324223d61e9a62d600bbaed600ba5dd5c22955
  | 7, 22 => 0xe92f5526e9061e23e8f0a037e8d21754e8a59ddce84acca2e7e1bd1ee7d97a98e776c717e7759e87e73c13c8e734feb3e69c1567e685ffaae630e206e60d6ff8e5f35d5ee5d3c32de5abbc3ae56cbd64e55976eee4fa7372e4f43369e4d7559fe485ba91e4802607e45caeaee44924d3e41a6e12e3fe676ce3d9d697e3d7eb34e38292ace36e83d1e2ecde1be2bf99fce2aa5bc4e2a5312be2a40986e27e3ee7e25b2778e23d0160e238abade2279065e20e9720e1843e2ce164da7ce13de105e0f8803fe0f0d7fce0a8e96ce05251a3e02ea024e0277a65e022a7e6e01c9ac7dfdd4bbcdf7e4a35df5e5e6edeea97d0decb2c63deb3bb0dde8e167bde8d753a
  | 7, 23 => 0xf4737d4cf3f424f1f380d692f3643e79f33ec79ef301e944f2f00546f2cf0fadf2c866d9f28e22a6f28d7bd8f2840f3ff25e5fc3f254c6eff23e7812f236e2b7f231a151f0eb88a8f0d78ce2f0bb5d0ff0b3f493f0b138d6f0af8180f0980234f06eead0f040f900f008d9a9efd70c9eef5f6388ef3c85c6ef189e53ee9f484bee587d50edfdd0efedb1d2a7edae57cdedaa811fed853575ed755617ed30e0a1ed2a0d41ed2790bbed11b001ecf25e92ece846cdecda214aecc41e8aecb0f16ceca9b022ec84cd3dec1a5c24ec1a55b1ebf3bc49ebc656c8eb345697eac536a7ea86bbddea724ce4ea58daf6ea4dbb54e9d5f3dbe9d2a346e9739715e95de944
  | 7, 24 => 0xfe0fb265fdd85e3dfd9c6aa0fd4ed7b7fd44abd8fcf69d4efccf5712fcbd73d5fc792c06fc7440fdfc6db308fc5978d2fc098cb2fbdf11d5fbc92630fba767a1fb9fd784fb5e3d05fb48fb2efb0291e7faa06856fa6d2ca9fa3b0293fa2ef616fa1b706cf9ceb346f9b0facef99bf9e2f9573119f93ef24ef92eead1f8d54773f8aa079bf874c9fbf86ff6def86b858cf8534844f8489a2df8029c7af7f60feef7d8d887f7c4f1aef7aedcd5f79672f5f78595cbf767cef4f6be1b59f6a6a6fdf6787feaf6767b64f55976bbf55246cef520a964f4f61812f4d3bca8f4cad83af4c404daf4a87c20f4a67251f4959a9af494a606f48dc47df48c562bf47418e3
  | 7, 25 => 0xffa1947eff958801ff797c13ff7515ceff6ab7bbff4471e8ff3a73d5fecbb93dfe932c9efe8e9fb3
  | 8, 0 => 0x120d0f3e12034bf411d6327b11afeca811aa665d11a74fbc1134d98b10fb98ac10cf47f7105fae6e100673930fd78a7a0fc3b1df0f5b4b4d0f3ad1d20f0eb80d0dadfa5a0d1f0d050ca67d530c96cc030c8c6ab90c773f860c5d09e50c3965cf0bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d60958a757091c800908f35af2084ce46407c4f17b072f7f9a0703f3cf06eb5efe069910f8068a022606313f63052a6dd705133d1404f8aa72039fa6b5036a18610335e21d030b9f2e02c61e3b029f3d0302794b7801dbcf080177affb01701e9d0163536b011ae94c0109c30d00cfb35b006724390028e6e6001a2430
  | 8, 1 => 0x224ab55921d1e5fa213adaef211ed87820d53b2f20d44a15209f67772073dbac204a082920413c611fdf7d941f62a8161f5f298b1f598dcd1f233dd11e52e8751e1f0c7f1d6cc1251d6b14241d29cf891cf51ab41cca14431c8ec7671c4f9d401bfa5e071b7a5e6c1afe2ed51ac0a6871ab0bdc01a8a871e1a69146e19cec22119adf713194af0fa191da05119056fde18d249fc1827512417e236e6179e92531783eafc177f261c168f19c116410bfc1634e8be15c9f8f4155b231b1526407d14e4c6381472a59a144d75e413e066d313e03d4013d5d67113b9b29913b0aa6913741cbf136e7e0313451f541344524f13172ba712afea6012859ef0127e0843
  | 8, 2 => 0x306723462fa4cdee2fa0f73f2efa42272eeb9d9e2ee480802ecb0af82e8161812e4ff8b42de250752dc2dfc42d9c2f0a2d8fa4172d85324f2d137bb42cb507312c75d4d22c6412602c54b4db2c07c3d52c05ae5b2b7606152b6edaf12b6a57012b61d0852b57d14a2b1fd4852b18875c2adb030f2ad6a3842a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c14690299e18fb2993b03c292cd5a028e43b1e28d3e30728d33cda28c93b4a27b71d742795f4ba2770017726e769e82629e4ba2603f20d25eb3ab625cf8ed225b09a14254a64ef252c39f925050bbd24582c842456a363242898c823d66c0123d4433c23c8f7f1239cfdf322643afd
  | 8, 3 => 0x3f3c68383eaffdf93ea9d6383e8e344a3e70b6583dd5d1c13dc259163db6d5af3d6ce5633d421e443d0801793cd658e83c5a87423c47a3c83bef7fd43b6409d33b20111c3ac240543ab9038339d18c6139b588833958a0f3394fb8b4392c4c5d38b59803386f3fd638334b8d37e13b5d37db8c59379bce5137839df33758d8c136c21e2336650291360eea8235d682b2351f4ba5351f28e73517af4534a6bbf3348ca959342ef2dd3415ef49340a2dc333fa8a6f3380ffa73338a5e13271372f326090e2321af59831e4c1ee31caa44b31b11721316d48f4316461b0315b8c383158e5f731579351313229d330f8a76830ef0df930dfb2f830be633530bd7041
  | 8, 4 => 0x51b693ab5193eedc51755fe35146eedb5024b8534fd860234fb656414f3dc68f4f23b3f54f18773d4ef8d9b44ee79c974d54562f4d2c78994d1f0d0a4c197ce34c0ecdf84beff0934b7de2204a1c659249e3d24e4982a83a48ecdfec48c49ed048812873487a7262485d3356484a46c948262bfc4824f9f147b97a1f47aeab8247aa8650479eb2bf4747e7a84729fcca46a7880d467d24f34674aa7a466ebc01462e36a1460f73274601619d45c7f056454ab35b451c491b451b37f944cc331244a1f9124464ac9d440aae1c4328eb01431145a44273a13c4210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b41082a1640bb7374404bf1993fa2db91
  | 8, 5 => 0x5ec4e5225e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df356535df314645d7a95f95d2251fb5d220a4f5d17cb925cf92bd15ccd19515c99a7b05c6d87de5c2fe5c95c09abb45bd7019d5b9c324c5b9300ff5b104e755ab1743c5aa50f235aa362225a85d80d5a659f515a3189ca5a2ad2705a10bfd6595bcad858d9d41758afec955843cc14583a9aa157f54dac5709eed656dcfc7456d70d6f56cab36256bc14ea555817c9551c322b54faa4b6547a381d546fb41b546451005408293353f686ff53af9a6d53a138d5536d36bc53580fea52f4ce4052d9dbb352d7e4e852c7434052979231529774c25288adbf528778155214412e51e8ca48
  | 8, 6 => 0x7124643070c409cc709f29e0709007b3702538916ff842d26fe72bac6efb5b9c6e9f6f316def1a866ddf9bf86ddf391b6d7021b16d097f346ce1db266ccba2d86c7230226c53776b6c3fb0cc6c2af9786c21c35c6bc50eb06ba28d866b6945db6aad1ab56aa615616a49ed7c69a020e96990f250697b9b7e696c7d4d68cac95767c38335670c27f966a00faf668492776633c4bb661c891c65c297b665a9e55465a3f96a6589e6d0657e3cb1653f83766498198863edca6b63c0dad362e4a82462e151656256236e6252acaa623d59bb61c4ca0961ba2ea661aab76f6182ff0961437d3a612176f4611f4c9560de9ed75fe8db155fdbcaf95f9c88fb5ed81461
  | 8, 7 => 0x7ee8f9c37edfe1557eb1fcf27e439ce07e29b6107e1a41d17ddf8e827dd906fd7dbe67387cd45cc07cd1c3137c5b23ec7be7163e7be224367be06ce07b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af7a11fe8b79eed83c79eac4a479e8677d799058d57947844078dc2667789c2ad6781bbe887761408c775fe21d771805597703944876f5200b768084537656ba3b75ae762f75a33844757993917546e97a7506df3b74a65cec744b2fc67433b9e7740f0c9873f2d57473d65445739aba4d737e3fee736600f47340ec50733d97b7731551ac72f0848b72b08f16722f1a607168e670712eded3
  | 8, 8 => 0x90af3f809089b001904481bd9016997d8f7e85b78f1371988f0d1f5a8ea617348d9263128d8d8c8c8d7d2b808d6196138d3fc2168cf9d90f8cf5db518bfe1f158bf9ac1f8b46ae338b313f378af104c38addefd28abc432d8a80765f8a59084f8a31c0758a2e6d01891d8b7389002969887fc3178836d17687d44ae6878f7c008754b390873e4523873abcfc873a7812869920c3867a87588679d8ee863e8dca85f394f385618e77855fe17684c7ef0684a4eb0984554d618418d0d18379858d8335bccb8319792382bdd06b82912c5381a96b4a81825f16815e91d780f8674380bf2f29808328c380761e008059a252800163fe7fd0a08c7f3218677f07cb61
  | 8, 9 => 0xa2dc573ea2856c09a22ad984a1f93924a12d1aaea1227608a11191f4a0cdf1f5a0996627a08a9f8fa0879d3aa0580e3aa01ea3699fe86e8d9fdffdca9f9d36f59f7083209ee876949e80c2f39e7fde839e3da5289d99e6009d5b548d9d4346a79cc887c49c8471599c702a6a9b2729919a6fb1559a412a469a1ae87b99f3538199e605dd999d40fd9993231599563c299953801d9917c93398ede31198a02c339856c76d98183d3a97ac1cb997a08bf0973ed5bb971d1063971b78fa96bfd52d95f6170295beaa3695a94f0e9575775e956f33f794c203989462b9ff93ef512a936e5d7d92e0a5cc92b76c1d924c0e4492251e76916cbbed913ca0a890f3b9b0
  | 8, 10 => 0xb54ee1f2b5416367b4c678f3b398956eb38388a0b36f1e86b359fd8cb3491b5db3294770b3030af2b2eae545b2de2e72b2c3d893b288bb04b2840b19b21132e4b1b9b89cafe6373aae9e95c5ae97cbcaae42d19aae320383adeac070adb40031ad3efc7bac857047ac6a2aeaac0707d9ac040c56ac03c689abfe9dd5aba938e9aba80171aba72f48ab8343f3ab623f55ab5143c1aaab0016aa913bfaaa83b7faaa2928b5a9167427a8fc6209a8836763a87d0737a854886da7d86a90a7d6ccb2a7b45779a7325707a69ea38aa6980beaa637c91aa6132c8fa5b90342a5979a20a54897d8a53e5d47a51d260fa50c4a0fa4dddfcfa4d49b60a46d1040a3bc95ad
  | 8, 11 => 0xc93813c2c9317ce4c8ddcc02c871ab81c8056c20c7d6cdfec749d4ecc712a95cc65c11b6c5c05a0ac5b466f5c5abd254c56e85b2c4fea445c4d96a24c4c3a943c404d970c401c7bcc397ce49c35c2706c31a71ffc2e1d632c267a10bc25b793ec24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1905420c0b1d38bc0277fcec01f313fc007f3c7bf6ba5fcbf05185fbe9151c1be3cff8dbdadf2e6bdab94d2bd919daabceb6dddbc61b383bbfe3380bbec2fc5bb73ec4ebaf6b536bad1e529bac7e909ba9d028bba7e2584ba5dd02cba193071b9b6b765b95728e1b917cd8fb91526ddb8a6039ab7f3667ab77b7096b777c4cfb6e81122b6cc9902b6b9fdb8
  | 8, 12 => 0xd96314cbd92f797bd90dbaecd909a4cbd8bf007fd866e599d86244efd76b586dd7575791d744e4e4d70629ebd64c5e49d6324223d5d1d8d7d5a17579d58cc4afd56e1b5dd54d50f2d4faffb6d4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3770f2dd3261dd9d303e22ad2ef6187d2e7ae7fd292fa8ed1f2a976d170931fd134612bd08ef8b3cfe6e6c3cfe6bf07cf7e006acf2bfc21ce984a8ace21b05ace077de0cdf784aecd75390ecd3d5fe9cd2c68a3cd221a8ccd1d64afccb1442ecc5e2bf6cc498e70cbc2a3a1cb9ed109cb64243acb61fcc4cb0bf4d2cacc134fcaada87dcaa8a944ca78034cca6f605dca58b1ddca247a61
  | 8, 13 => 0xeb9773f1eb6e52dfeb629153eb387d72ea5ac554ea1cb7a9e9b0e5b2e98d012ee955a311e92f5526e90c618ae8083267e7b46f4be7ab06f8e7a23e5ee7919837e6666fb2e646e807e60659a2e5b3348ae548998ee5439b84e4f1973be4ee52bee3e7eb29e3db6be9e3c899bae39c45fae2b31bb3e28d7487e27ec387e2699555e1b418c1e152439de11b01c6e0ad28e6e06c94e1e052c65fe02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde1a2cf5ddcd7784dd2676c2dcae7700dc6d9039dba8f6f6db9cc1d4db22e5a3db1f1e4fdb1011a3da3bba91da117184d980a4da
  | 8, 14 => 0xfdae81a5fd3f6a72fd23babefcfd74c7fc959272fc566e63fc53be82fc278b8cfbdf11d5fbd7cab9fbb7c077fb692170fb10db2cfaea3f8cfa873b4ffa3b72c5fa15893bf9305a69f891dd94f886cad6f80e543ff7e6fda7f7c4f1aef7705476f6ba45b7f6b1a46cf65a6128f5d284e5f52ca743f50052a3f4ea3e47f4e5aef1f4a87c20f3f7ad9df3a764faf39a63bcf2d80fa1f2becd6af2a17b2cf28e22a6f2806609f2721ab8f2355aabf16dda4df1551f9cf0ed0e96f0ca0198f0c94cbff09436ceefd70c9eefa22a00ef83ac5cef463ff4ef3c85c6ef20aaeeee5c5056ee573222ee43f5cfed529dd5ed4cb68cec628b55ec4d3744ec02065ceb9a0147
  | 8, 15 => 0xffdc5800ffa59132ffa1947eff958801ff8781e4ff42f187ff11ddb5fea82cddfe1aa226fe02d276
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faabfe9dd5aa83b7faaa179779a31aba40a11191f4904481bd867a875885e9baae823aeeab7be7163e7b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d51755fe34d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffffccccfcfcccccffff0000f0f00000ffffffffffffffff0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff0000ffff0000ffff0000ff00ff00aa00aa00ff00ff00aa00aa00ffffffffffff00000000000000000000cccccccccccccccc0000000000000000
  | 0, 1 => 0xf0fffff000000000f0fffffff00cc00ff00cc00ff000000ff000000fcfc0000fcfc0000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ccccccccccccccccccccccccccccccccfffffffff0f00000fffffffff0f00000fffffffffcfccccc0000000000000000
  | 0, 2 => 0xff00ff00ff00ff00ff00ff00ff00ff00fffffffffcfcccccfffffffffcfccccc3333333333333333333333333333333300ff00ff55ff55ff00ff00ff55ff55ffffffffffaa00aa00ffffffffaa00aa00ffccffccccccccccff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffccccccccffffffffcccccccc
  | 0, 3 => 0xffffffffffffffffccccccccccccccccfffffffffcfcccccfffffffff0f00000ff00aa00aa00aa00ff00aa00aa00aa000000ffff0000ffff0000ffff0000fffffcfcccccfcfcccccf0f00000f0f00000ffff0000f0f00000ffff0000f0f000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 4 => 0xff000000aa000000ff000000aa000000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ff000000ff000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffff0000ffff0000ffaa0000ffaa0000aa00aa00aa00aa00aa00aa00aa00aa00ff00ff0000000000ff00ff0000000000f0f00000f0f00000f0f00000f0f00000
  | 0, 5 => 0x55ff55ff0000000055ff55ffffff000000000000ffff000000000000ffffffffff00ff000000000000000000fffffffff0f0f0f0ff00ff00f000f000ffffffffffff0000ffffffff00000000ffffffffcccccccc0000000000000000ffffffff00000000ff00ff0000000000ffffff00ffffaa00ffffff00ffffaa00
  | 0, 6 => 0xff00ff0000ff00ffff00ff0000ff00ffffffffffccccccccffffffff00000000ffff0000fcfc0000ffff0000f0f00000ffffccccccccccccffff000000000000ffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000ffffff00aaaaaa00ff00ff00aa00aa00cccccc00cccc8800cccccc00cccc8800
  | 0, 7 => 0xffccffcceecceeccffccffcceecceecccc00cc0088008800cc00cc0088008800ff00ff00ff00aa00ff00ff00aa00aa003333333333333333ffffffffffffffffffff0000ffff0000ffff0000aaaa0000fffffffffcfc0000fffffffff0f00000ff000000ff000000ff000000ff000000ffffffffffffff000000000000000000
  | 0, 8 => 0xa8a88888a8a88888a0a00000a0a0000000ff55ff55ff55ff00ff55ff55ff55ffcccc8888cccc8888cccc8888cccc8888ff00aa00ff00aa00ff00aa00aa00aa000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccc00cccccc00cc00cc00cc00cc00cccccccccccccccccccccccc8888888800000000ffffffff00000000ffffffff
  | 0, 9 => 0xccccccccccccccccffffffffffffffffffff0000ffff0000ff000000aa000000ffffffff00000000ffaaffaa00000000cccccccccccccccccc00cc00cc00cc0000000000555555550000000055555555cccccc00cccccc00cccccc00cccccc00aa55aa55aa55aa55aa55aa55aa55aa5533333333333333330000000000000000
  | 0, 10 => 0xf0f00000f0f00000f0000000f0000000ff00cc00ff00cc00ff00cc00ff00cc00fcfc0000fcfc0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff00000000ffff0000ffffffffffffaa00aa00ff00ff00aa00aa00
  | 0, 11 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00ffffaa00ffffaa00aa00aa00aa00aa00ffffff00ffffaa00ff00ff00aa00aa00f0f0fffff0f0fffff0f0fffff0f0ffffff00ff00a800a800ff00ff00a800a80000ff00ff00ff00ffff00ff00ff00ff00000000000f0f0f0f000000000f0f0f0ffffffffff0f0f0f0fff0fff0f0f0f0f0
  | 0, 12 => 0xffff0000ffff0000ffff000000000000ffffffff33333333ffffffff333333330000ffff0000ffff00ffffff00ffffffccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffcc0000ffcc0000ffcc0000ffcc0000cc00cc00cc00cc00cc00cc00cc00cc00fcfcccccfcfcccccfcfcccccf0f00000
  | 0, 13 => 0xffffccccffffccccffff0000ffff0000ffffffffffffffffff00000000000000ffffffffccccccccff00ff00cc00cc00ffffffffaaaaaaaa000000000000000000000000ffffffff00ff00ffffffffffffffffff00000000ff00000000000000fcfcccccfcfcccccf0f0c0c0f0f0c0c0aaaaaaaa55555555aaaaaaaa55555555
  | 0, 14 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaacccccccccccccccccccccccc0000000003033333030333330f0fffff0f0fffff55ff55ff55ff55ff55ff55ff55ff55fff0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0cccc3333cccc3333cccc3333cccc3333ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 0, 15 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaaffff00000000ffffffff00000000fffff0f0f0f0f0f0f0f0f000f000a000a000aaaaaaaaaaaaaaaa5555555555555555ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000cccccccccccccccc8888888888888888ff00aa00ff00aa00ff00aa00ff00aa00
  | 1, 0 => 0xff00ff00ff00ff00ff00ff00ff00fffffffffffcfcccccf0f00000f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffaaaaaaaaffff0000aaaa0000fcfcfcfcfcfcccccf0f0f0f0f0f00000ffffffffffffffffff000000ff000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 1, 1 => 0xff00ff00ff00ff000000000000000000ff00ff00aa00aa00ff00ff00aa000000ff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000cccccccccccccccc3333333333333333ff00cc00aa008800ff00cc00aa008800ff00ff00aa00aa00ff00ff00a000a000
  | 1, 2 => 0xcccccccccccc8888cccccccccccc8888ff00ff00aa00aa00ff000000aa000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000ffff0000ffff0000ffff0000ffff00cccccccccccccccccc00cc0088008800ffffffffccccccccffccffcccccccccccccccccc33333333cccccccc33333333
  | 1, 3 => 0xff0000ffff0000ffff0000ffff0000ff00000000333333330000000033333333f0f0f000f0f0a000f0f0f000f0f0a000ffffffff0000000000000000fffffffff0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0cccc8888cccc88888888888888888888cccc0000cccc0000cccc0000cccc0000ffffffffffff0000ffff0000ffff0000
  | 1, 4 => 0xffff0000ffffffff0000ffff0000aaaaaa00aaaaaa00aaaaaa00aaaaaa00aa00aa00aa00aa00ff00ff00aa00aa00ffffffffffffffffff00ff00aa00aa00ff00ff00aa00aa000000000000000000ffffffff00000000aaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaa000055555555555555555555555555555555
  | 1, 5 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffffffeeeeeeeeffffffffeeeeeeeeaaaaaaaa88888888aaaaaaaa888888880f0f00000f0f00000f0f00000f0f0000aaaa5555aaaa5555aaaa5555aaaa5555ffffccccffffccccffffccccffffccccff00ff00aa008800ff00ff00aa008800cccccccccccccccccccc0000cccc0000
  | 1, 6 => 0xff00ff00aa00aa00aa00aa00aa00aa00ffccffccccccccccffccffccccccccccffffffffffffffffff00ff00ff00ff00ffffffffccccccccfffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffcccccccccccccccccccccccc
  | 1, 7 => 0xa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000ffffffffffff00000000000000000000000033333333333333332222222222222222ffffffffaaffaaffffffffffaaffaaff00000000550055000000000055005500ffffcc00ffffcc00ffffcc00ffffcc000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 1, 8 => 0xff00ff00fa00fa00ff00ff00fa00fa00ffffffffaaa0aaa0ffffffffaaa0aaa0ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffff88888888ffffffff88888888eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 9 => 0x55505550555055505550555055505550ccccccccccccccccccccccccffffffffffffccccccccccccffffccccccccccccffffffffff00ff00ffffffffff00ff00ffffffffaaaaaaaaffffffffaaaa0000aaffaaffaaffaaffaaffaaffaaffaaff8888888888888888aaaaaaaaaaaaaaaa88888888888888888888888888888888
  | 1, 10 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f000000000f0f0000000000000f0f00000ff00ff00f000f000ff00ff00f000f000cc00cc00cc00cc00ff00ff00ff00ff0000000000cccccccc00000000ccccccccf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffccccfcfcccccffffccccfcfcccccffffffffaa00aa00aa00aa00aa00aa00
  | 1, 11 => 0xffffffffffffffffaaaaaaaaaaaaaaaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0fffffffff0f0fffffffffffff0f0fffffffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f0000000000000000000000000aaaaaaaa00000000aaaaaaaaff00ff00cc00cc00ff00ff00cc00cc00f0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 1, 12 => 0xcccc0000cccc0000cccc0000ccccffffff00ffffff00ff00ff00ff00ff00ffffffff55555555ffffffff55555555fffffffffcfcfcfcf0f0f0f0f0f0f0f000ff00ff00ff00ff00ffffff00ffffffaa88aa88aa88aa88aa88aa88aa88aa88ffffffffffffffffffffffff0000000000000000cccccccc0000000000000000
  | 1, 13 => 0xaaaa8888aaaa8888aaaa8888aaaa8888fcfcfcfcfcfcfcfc0000000000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ffffff00ffffff00ffffff00fffffffffffffffcfcfcfc0000000000000000ffffff00ffffff00ffffff00ffffff00ffccffccffccffccffccffccffccffccccccffffccccffffccccffffccccffff
  | 1, 14 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ff00ff00ff00ff00ff00cc00ff00cc00000000000000000000ff00ff00ff00ffaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ccccccccccccccccccccccccc0c0c0c0ffffffffff00ff00ff00ff00ff00ff00f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
  | 1, 15 => 0x55554444555544445555444455554444ff33ff33ff33ff33ff00ff00ff00ff00000000000f0f0000000000000f0f0000ffffffffaaaa0000ffffffffaaaa0000cccccccc00000000cccccccc00000000fffffffffafafafafffffffffafafafaaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0fffff0f0fffff0f0fffff0f0fffff0f0
  | 2, 0 => 0xf0f000f0f0f000f0f0f000f0f0f000f0aa00aa00aa00aa00aaaaaaaaaaaaaaaa030303030f0f0f0f030303030f0f0f0faa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ff00cc00ff00ff00ff00cc00ffaaffaaffaaffaaffaaffaaffaaffaafffffffff0f0f0f0ffff0000f0f0000055005500550055005500550055005500
  | 2, 1 => 0xffffffffccccccccaaaaaaaa88888888a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000aaaaaaaa00000000aaaaaaaa0000000000000000333333330000000000000000
  | 2, 2 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffaaaaffffffffffffaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaccccccccccccccccffffccccffffccccfafafafafafafafafafafafafafafafa33333333333333333030303030303030aaaaaaaaaaaaaaaaaa00aa00aa00aa000000ffff0f0fffff0000ffff0f0fffff
  | 2, 3 => 0x5555555555555555550055005500550055555555550055005555555555005500ffffffffffffcccc0000000000000000fcfc0000f0f00000fcfc0000f0f0000000005555000055550000555500005555ffffffffccccccccffffffff88888888ffffffffffffaaaaffffffffaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff0
  | 2, 4 => 0x5555000055555555555555555555ff00fa00ff00fa00ff00fa00ff00fa00ffff0000ffff0000ffff0000f0f00000ccccccccccccccccccccffffccccffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffaaaaffffaaaa0000000000000000ffffff00f0f0f000ffffff00f0f0f000
  | 2, 5 => 0xffffffffa8a8a8a8ffffffffa8a8a8a8ff00ff00fc00fc00ff00ff00fc00fc00ffffaa00ffffaa00ffffaa00ffffaa0000000000ffffffff00000000ffff0000ffffffffaaaaaaaaffffffffa0a0a0a0ffffffffaaaaaaaaf0f0f0f0a0a0a0a00f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 2, 6 => 0xffffffff55005500ffffffff55005500ccccccccccccccccffccffccffccffcceeeeeeeecccccccceeeeeeeeccccccccaaaaaaaaaaaaaaaaaaffaaffaaffaaffafafaaaaafafaaaaafafaaaaafafaaaabbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f03030303030303030f0f0f0f0f0f0f0f
  | 2, 7 => 0x555555555555555555555555fff0ff00f0f00000fff0ff00f0f00000000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000aaaaaaaaaaaa8888aaaaaaaaaaaa888800000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000
  | 2, 8 => 0xf0f0f0f0f0f00000f0f0f0f0f0ffffffffffffffffffffffffff0f0f0f0f0f0c0c0f0f0c0c0f0f00000f0f00000f0f0fafaf0f0fafaf0f0fafaf0f0fafaffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00ffffffccccf0f0c0c0ffffccccf0f0c0c000003333000033330000333300003333
  | 2, 9 => 0xffffffffffffccccffffffffffffccccffff0000cccc0000ffff0000cccc0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00ff00ff000000ff00ff00ff000000fffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffffff00aaaaaa00ffffff00aaaaaa00f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0
  | 2, 10 => 0xffffffff0000ffff0000ffff0000fffffffffffffff0fff0fffffffffff0fff0ffffffffccccccccffffffffcccc0000ffccccccffccccccffccccccffcccccc00000000000000003333333333333333ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00aa00aa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 2, 11 => 0xffffffffcccccc00ffffffffcccccc00aaaaaaaaaa88aa88aaaaaaaaaa88aa88fffffffff0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffff00ffffff00ff00ff00ff00ff00ffffaaffaa00000000ffaaffaa000000000000ff000000ff00ff00ff00ff00ff00ffffcccccccccccc0000000000000000
  | 2, 12 => 0xffffffffaaaaaa00ffffffffaaaaaa00f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 2, 13 => 0xffffffffccccccccffffffffc0c0c0c00000ffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff
  | 2, 14 => 0xaa00aa0000000000aa00aa00ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0aa00aa00aa00aa00aa000000aa000000ccccccccccccccccffffffffccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa
  | 2, 15 => 0xffffffffaaaaaaaaff00ff00aa00aa00ff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300333322223333222233332222333322220033003333333333003300333333333300003333333333330000333333333333ffaaaaaaffaaaaaaffaaaaaaffaaaaaa33333333333333333333000033330000
  | 3, 0 => 0xffffffffaaaa8888ffffffffaaaa8888ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffff00ff00ff00ff00ff00ff00ffffffffffccccccccffffffffcc00cc00ffff0000fcfc0000ffff0000fcfc000000ff00ff0000000000ff00ff00000000ffffaaaaffffaaaaffffaaaaaaaaaaaa
  | 3, 1 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0fffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff55ff55ff00ff00ff55ff55
  | 3, 2 => 0xaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa000ff00ff00aa00aa00ff00ff00aa00aaff55ff55ff55ff55ff00ff00ff00ff00ffffffffaa88aa88ffffffffaa88aa88aaffaaffaaaaaaaaaaffaaffaaaaaaaaffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaf
  | 3, 3 => 0xfffffffffcfcfcfcfffffffff0f0f0f00000000000000000ff00ff00ff00ff00ff00ff0055005500ff00ff0055005500f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffccffccaa88aa88ffccffccaa88aa88ff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 3, 4 => 0x3300330033003300330033003300330000000033333333ffffffffffffffff00000000ffffffff00000000ff00ff00ffccffcccccccccc0000000000000000ffffffffffffffff00ff00ff00ff00ffcccccccccccccccceeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f00000f0f00000f0f0f0f0f0f0f0f0
  | 3, 5 => 0xffaa0000ffaa0000ffaa0000ffaa0000ffffaa00aa00aa00ffffaa00aa00aa00ff00ff00ff00ff00ff00ff0000000000000f000f0f0f0f0f000f000f0f0f0f0fffffccccaaaa8888ffffccccaaaa8888ffffaaaacccc8888ffffaaaacccc8888ffffffffffffffffffffffffccccccccffffff00ffffff000000000000000000
  | 3, 6 => 0xccccddddccccddddccccddddccccdddd000000003333333300000000fffffffffffffffff0f0f0f0aaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffcccccccc
  | 3, 7 => 0xaaaa0000aaaa0000aaaa0000aaaaff00aa00ff00aa00ff000000ff00000000ff00ff00ff00ff0000000000000000ddddddddccccccccddddddddccccccccccccccccccccccccdddddddddddddddd55445544554455445544554455445544ffffff00cccccc00ffffff00cccccc0055555555555555555050505050505050
  | 3, 8 => 0xfff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccfff0fff0faf0faf0fff0fff0faf0faf0ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfaaaaffffaaaaffffaaaaffffaaaaffff
  | 3, 9 => 0xffffffffccccccccffff0000cccc0000ffff0000f0f00000f0f00000f0f00000fcfcccccf0f00000fcfcccccf0f00000cccccccccccccccc00cc00cc00cc00ccff008800ff008800ff008800ff008800bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00ff00ff00ff00ffffffffffffffffcccccccc88888888cccccccc88888888
  | 3, 10 => 0xffff00ffffff0000ffff00ffffff000000550055555555550055005555555555ffffffffffffffffff00ff000000000000005555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff33ffffffffccccccccf0f0f0f0c0c0c0c0ff00000000000000ff00000000000000ffffffffcccc8888ffffffffcccc8888
  | 3, 11 => 0xfffffffffcfcfcfcfffffffffcfcfcfcccccccccc0c0c0c0ccccccccc0c0c0c0f0fff0fff0f0f0f0f0fff0fff0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabb000000ff000000ff00ff00ff00ff00ffff00f000ff00f000ff00f000ff00f000ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00
  | 3, 12 => 0xff00ff00ff00ff00ff00ff00ff000000ffffffffffccffccffffffffffccffccff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000ffffffffaaaaaaaaffffffffaa00aa000000ffff0000fffffffffffffffffffffff00000f0f00000fff00000f0f0000000ff00ff00ff00ff00ff000000ff0000
  | 3, 13 => 0xccccccccccccccccfffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffffffff00ffffffffffffff0054545454545454545454545454545454ff00ff00ff00ff00ff00ff00f000f00033333333333333333333333300000000
  | 3, 14 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ffaa008800aa008800aa008800aa008800abababababababababababababababab00ff00cc00ff00cc00ff00cc00ff00ccf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
  | 3, 15 => 0x55005500550055005500550055005500ff55ff00ff55ff00ff55ff00ff55ffffffffff00ff00ffffffffff00ff00ff00ff33ff00ff33ff00ff33ff00ff33ffffffffffffffffffffaaffaaffaaffaaf0f0f000f0f0f000f000f000f000f00000000000333333333333333333333333f0f0f0f0f0f00000f0f00000f0f00000
  | 4, 0 => 0xffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcffffffff333333330000000000000000
  | 4, 1 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ccccffffccccccccccccffffccccccccffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff0f0f0000ffffffff0f0f0000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 4, 2 => 0xffccffccff00ff00ffccffccff00ff00ffaaffaaffaaffaa0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ffffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000
  | 4, 3 => 0xff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000f0f0f0f0f0f0f0f0ffffffffffffffff000f000f000f000f000f000f000f000f55555555555555550000000000000000
  | 4, 4 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ff00ff00ff00ff00aa00aa00aa00aa0000000000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffaaffffffaaffffffaaffffffaa
  | 4, 5 => 0xffccffccffccffccff00ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafaffffffffffffffffffff000000000000ffff0000ffff0000f0f00000f0f0000033330000333300003333000033330000ffff0000ff000000ffff0000ff000000ffffff00ffff0000ffffff00ffff0000
  | 4, 6 => 0xffffffffff00ff00ffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ff88ff88ff88ff88ff88ff88ff88ff8803030303030303030303030303030303ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe
  | 4, 7 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffcccc0000cccc000033333333000000003333333300000000ffffffffaaaaaaaaffffffff00000000
  | 4, 8 => 0xffccff00ffccff00ffccff00ffccff00fff0fff0fff0fff00000000000000000ffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffccffccffccffccccccccccccccccccffffaaaaffff0000ffffaaaaffff0000fff00000fff00000fff00000fff00000
  | 4, 9 => 0xffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffffffffffffffaa00aa00aa00aa00ffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0
  | 4, 10 => 0xff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 11 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 4, 12 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff0055555555000000005555555500000000fffafffafffafffafffafffafffafffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x240300808401c030180201540400c02004005
  | 5, 0, 0 => 0x90080a0700550600700c0605c0560000700c0206c0550000b0680202805500019024030080a50101800c1700400600016024030080550000900c020540550000900c0a0500550001300c120440550000904003008055000030080a03c055000070380d03005502c0400c02014006010030080a0140160000900c02028055
  | 5, 0, 1 => 0x90600305c08501c03008110040060000900c020140050000900c1d02805501c0306802014006
  | 6, 0, 0 => 0x700c020900500180001c030b00a0880560002b00c170440c0a980000c29044220540560000700c1a0080a01580001c2809c1102805600007008200281c0158000241805c0a0700560100700c1703001001c0001c03044260300560001301c250440a01580001c03038240300560000708c110282201580004c03084200280560000700c020441f0018000780700c17030056
  | 6, 0, 1 => 0x30dc110280c01580001c0307420028056000090600305c050018000d8070d4170300560000b0d0170440c01580000c020a4110280560600700c1a05c05001c0001c3305c110283260001901c0305c1b03180b01c03008110140070000700c310440a01580001c03008110c005600003084110282f01580700c2e05c1b03005700007094110280c0b58000000900c02028055
  | 6, 0, 2 => 0x700c440440a0158000400700c0210c05600007094111080c01580001c3505c0c0140060000700c020444101580000c020800a10005600007094110881501580001c030fc110f80560001900c290440a08980001c030f4110280560003c01c030081101580001c3b008110280560e80700c1703005001c000400709411088056000070e4110280c0e180001c0300820014006
  | 6, 0, 3 => 0x70084e0440a01580000c4d0440a088056000030a4111302201580004c0308411054056000070440a0501c01580001c02094110280560000900c170284b01580001c03008111280560000700c110284901580001c030081510c0560000700c020440512180001c0305c1b11c0560000700c110284601580001c03008111140560001001c020441c01580001c0302843050056
  | 6, 0, 4 => 0x700c110500500180001c030082402805600003160290282201580001c2515c0a0880560003600c170440c005800064070941102822600007158550440c01580001c03008540280560000714c110280c00580001c03008520280560600700c1704401001c0001c03008110280560000705c110280c14580000c500a41102805600007008110541c01580013c1901c03008116
  | 6, 0, 5 => 0x7094110285f01580000c0204415100056000070e4110285e01580000c110281410005600007094111302201580006407008110281c60000700c5d0440a01580001c021700a0700560002b068170280c0158000641300c210440a60000700c5b0440a01580001c03168110280c60001901c030080a10d800024030840a0880560000700c1d0441501580001c030080a164056
  | 6, 0, 6 => 0x904c0305c0a01580000c170440a1a00560000919c170280c01580001c030181703005601c030842008805001c0001c03008110283260006601c030081101580001c1706c0c0700560000700c500440a01580001c11028221940560000700c020446401580001c030086302805600007188201840c01580001c0300820028056000090600305c0a01580001c0305c60030056
  | 6, 0, 7 => 0x4c0700c1708005001c0001c6f05c0d0300560000700c6e0440a08980006403008110284060000700c6d0442201580001c3b05c110286c6000030440a0886b01580001c0315824030056000031a811028220158000a41102822070056000070d4170280c0158000640700c020440060001901c03074110298040600305c0a014017000030a40a0884301580001c0305c69030056
  | 6, 0, 8 => 0x700c1102814015800024031dc170280560000700c020447601580001c0305c0c1d4056000030a4110287401580001c250282210c056000130d80305c1101580001c03008730280560000700c020287201580001c1704471030056000030a4110880500180000c1706c0c1000560000b010030080a0158000100700c02054056000091c00305c0a0158000100700c0a050056
  | 6, 0, 9 => 0x30a4110288001580004c210440a0700560000901c0305c0c0218000640401c030080a6000070080a10c1c01580700c170447f0040070000900c170080a0158001f8170440a0300560000700c021f40a01580004c030840a10c0560000700c170440a1f18001ec530440a0307a60000700c020441501580b0101800c170140070000700c020447901580001c031e00a1c8056
  | 6, 0, 10 => 0x700c200281401580001c03008430140060000700c1d028430158000640700c020440a600007210170440a1e980009411028221000560000700c1720c0c01580001c030085c0280560000720811028221e980001c03008110142a60001001c0300820015800024100600305c0560001800c170280f01580001c250440a1d00560000700c022040a01580001c2504422014006
  | 6, 0, 11 => 0x7094110288001580001c0322411028056000030080a10c40015800058090600305c0560000700c1706c0c01580001c032201102805600009060030288701580001c020441c01400600007074110281c01580001c0300820054056000090600305c1501580004c03084110140060000700c1706c22015800010030a40a0880560000700c172180c01580001c0300885028056
  | 6, 0, 12 => 0x401c25028220158000640700c020800a60000700c8e0440a015800064090600305c0a60000900c020280c01580000c7b008110280560000700c1d0440500180700c170440c0042a7000030a4540282201580001c030440a0308d60000700c020444c01580001c8c008110287a6000071e0110288b015800008110281c1000560000700c170440c2298000a4250440a088056
  | 6, 0, 13 => 0x700c022540a0158000240700c020280560000700c022500a0158000400700c110500560001801c0305c1b01580013c0700c02044056000070440a0309301580001c030081124805600003244290442201580700c3405c2003005700003008111000500180000c17044900300560d80700c0e0440c015c0002c180681702805600029094110280c23d80001c390804a030056
  | 6, 0, 14 => 0x700c022740a0158000241800c020280560000700c020284301580000c170440a0309c60000700c1726c9a01580001c5618c9903005600007158202640c0158000d89805c1103005600007094540282201580001c030081125c056000030a4200282201580001c03044150500560000700c960440a015800010070080a07005600007094110282201580001c250444a030056
  | 6, 0, 15 => 0x1901c030440a05180700c020440a0140170003601c030081101580000c020440a2880560000700c12044220158000641001c030081160007b05c11028a11e98000100700c020140060001300c290440a01580001c0305c1b2800560000727c110280c0158000243600c1703005600007008110281c01580001c0300811278056000070e4731280c01580001c0305c451c8056
  | 6, 1, 0 => 0x700c02028ac01580001c170440a2ac0560001000c29044220158000101004c0305c0560000700c1b0308701580001caa008112640560000700ca90440a01580001c03008110140060000700c1d0440a01580001c03008112a00560000729c170440a03180001c250440a2980560001901c032941102980001c250800a0880560001901c030081105580001c0329011028a36
  | 7, 0, 0 => 0x700cb605c11280057000190101001c0305c0c70000700cb50280c10c8f7000b401c0305c110300570001001c17030430700570001901c032cc170280c70001801c8c05c110287a7000070a003008110280570000700c111d80c21c0570000700c110881521c057000072c8110280c2c40570000700c17044b00880570001805c110281c1000570000705c112bc0a070057000ae01c0305c112b40570000305c2403040014007
  | 7, 0, 1 => 0x1001c0305c02044057000bb01c0305c110280570000700c171280c10c0570100700c170280c014018000040d80700c170300570000000c020440a1000560000700c7705c110540570000700c170440a2e80570000700c17030430144870001801c0305c111300570000305c290440c014007000072e4390440a0300570000700c170280c2e00570000700c170440a2dc0570000700c020441f0280570000700c171140c10c057
  | 7, 0, 2 => 0x700c17044c3014007000c201c0305c113040570000700c770440a21c0570000700c020440a1840570000700c17044a00142a7000073000305c0c0140070001001c0305c202800570000700c110301521c0570000705c11028bf0700570000705c250280c10c057000be00c170440a0300570000305c11028801000570003600c170440c014bd70000700c110307921c0570000700c170440c2f00570000700c020440a0148f7
  | 7, 0, 3 => 0x1901c0305c11028a070000700c170440a0500570000700c11028ca0880570000705c0c054430700570000705c110301c0144870004f0640700c17044c970004f0640700c170304370000305c11304c81000570001801c0331c1102805700007230170440a2847a7000c601c0305c1102805700007314780440a310057000031ec170800a0300570000705c111140c0700570000700c171700a280057000072d4110280c0708f7
  | 7, 0, 4 => 0x700c173480a0300570000401cd100c1703005700007260170800a0300570000705c11028220700570000700c17044222780570000700c170440a3400570000700cb5044220140070000700c170440a33c0570000700c17280430140070000705c111280c0700570000700c17044ce030057000073340305c110880570000700c170284312c057000cc01c0300811028057000cb01c0305c11028057000190100700c17030157
  | 7, 0, 5 => 0x705cd80280c0700570000700c170440a1780570001901c0305c730280c7000190100700c0a0308770001901c0305cd70280c7000190600700c170800a70001901c0305c0a030727000070280c10c870700570000305c0a030403580570000401c033540a0880570000401c0305c220140070001901c03350110280c70000700c020800a0300570000700c170800c34c0570000700c1700811054057000090600305c0a030057
  | 7, 0, 6 => 0x700ca400811028057000dd01c170280c0700570000705c112801c0140070000305c20030400140070000700c173700a030db70000705c110281c12c0570004f01c0305c11030007000190400700c170442270001001c0305c810300570000700c0e0440a030057000030440c21c4034c0570001901c0305c11028da70004f0640705c110301c70000700cd90440a0880570000700c17080a00540570001901c7000c170440a7
  | 7, 0, 7 => 0x1001c0305c5c030057000e100c170440a280bd70000401c0305c0c0140070000700cb50440a1d00570000700c020440a0140070000700c20028a021c05701c0305c11028220140180000305c1103040014e070003601c0305c110880570000705c110280c0700570000700c170444537c0570001801c03008110280570000700c170440c2780570000401c0305ca80300570000700c020440a21c0570000700c173780a030057
  | 7, 0, 8 => 0x705c113a00c39c0570000700ce60440a2800570004f01c0305c20030057000103940700c170440570000700c173900c0142a70000700c110280c38c0570000705c540280c070057000190400700c170440c70003c00c170440c1000570000401caa05c990300570001001c0305c113880570000401c0305c0a1d00570001800c1704440014007000031ec170440a2840570000705c520280c0700570000305c11028c3100057
  | 7, 0, 9 => 0x73a8110280c3b00570000700cb60440c21c0570001001c0305c11030eb7000073a8390280c10c0570000400c170282210005700007230170440a0300170001001c0305c850300570001901c0305c111d80c701c0305c110280c0140180001901c0305c110881570003601c0305c110300570000700c172040c0540570000700ce900811028057000032d411028221000570000700c170440c0040070000305c0a28043100057
  | 7, 0, 10 => 0x700cb50440c23c0070000700c173700a030ee7000170440a2801c1000570001901c0305c110307970000700c560280c10c0570000700c11028ed21c0570000305c0a10c403680570001901c030440a0888770000401c0305c1f0300070000700c810280c21c0570000401c0314c0a0300570000700c171700c0540570000700c62044610300570001301c03008110280570004f0600700c170440570000700c780800a030057
  | 7, 0, 11 => 0x70e411028220147a70000700c172140c0540570000401c03028ca21c0570000700c5c0280c21c0570001801c031e0110280570001901c031dc170440a70001801c0305c950280570000700c11030870142a70001001c030800c21c0570000700c173c011028057000090600700c170280570001001c0305c113bc0570001901c0305c110301570000700ce91840c10c05700007230170440a2807a70001801c0305c94028057
  | 7, 0, 12 => 0x1000c1703043100057000170440a070403680570001001c03398110300570001901c030440a0308770000700c11028e221c057000e100c1704476030bd70000700cf60440a0300570000700c11028223d40570000705c11028f40700570000700cd50440a0880570000705c250440c0140070000401c0305cf30300570000700cf20800a0300570000700c173c40c0540570000705c240280c070057000073440305c11030057
  | 7, 0, 13 => 0x1901c170280c10c1c70000700c850280c21c057000043f00305c0a0300570001000c173ec0c10c0570000705c0a0301c1640570000700c3f008110280570000700c210282210c057000073a4111840c070057000040600705c0a070057000100600700c1121c057000fa01c0305c0a3e40570000700c0c10c8701400700007158110280c070057000e501c030440a21c057000073e003008110280570000705cf70280c070057
  | 7, 0, 14 => 0x700c170440a3fc0570000700cfe0440c0540570001001c0305c11328057000e100c170440c054bd70000700c170280c3f40570000700c17028222b00570000700c17148a80300570000700c200301521c0570001801c0305c1125c057000000100700c020280560000700c17080b00300570001900c170440c100d370000700cb50440a20005700007188170800a0300570003601c0305c240300570000700c170444b014007
  | 7, 0, 15 => 0x708411028220700570000700c530440a088057000032d4290440a0880570000700ce6044420300570001001c8c05c110307a70001001c0340811088057000031ec170440a280057000070440c21c1c0140070000700c171480c0140070000305c111140c1000570000700d0105c0a0300570000401c0305c0a200057000032d4110280c1008f70001005c110301c1000570001901c0305c020440a70001001c0305c11400057
  | 7, 1, 0 => 0x705c820440a0307a70000305c111280c1000570000401c0305cc1320057000e100c110280c21cbd70001801c030441521c0570000700c171500c0140070001901c0305c110290670000700c170280c4140570000305c0c054431000570001901c0305c20028a070000700ce60440c0540570000305c11030400144870001005c113ec0c0700570000700c11028ef21c0570000700d040440a0300570001001c0340c11030057
  | 7, 1, 1 => 0x700c020440a2800570000705c11028a60700570000705c110290e0700570000700c1a05c0a0880570000b0b8170440a0880570000700c170280c43405700007260170440a2800570010c01c0305c110290b700017094110280c1000570000305c110282210005702c0401c0305c0c0140080000705c200282207005700007428170440a0300570001800c110290921c0570000700c170440c0150870000700d070280c21c057
  | 7, 1, 2 => 0x700c531480a03005700007230170440c0547a70000305c110284012c0570001901c032d8170440c70000700c0209c11028057000073340305c20030057000170440c0541c1000570000705c11029110700570000700c17045000540570004f0640305c110304070000700c17044ca0540570000700c530440a0300570000700c170280c440057000030280c10c871000570000700c170440c43c0570006601c0305c0c10c057
  | 7, 1, 3 => 0x700c170800a4540570000700c110290021c0570000700c11028ca21c0570001901d1400c170440c70000700c1a05c0a0300570001901c0305c810280c70000705c111900c0700570000700c110280c3d48f70000700c11028223b00570000705c630280c0700570000700c0244c110280570001801c03008200280570000700c170800c2780570000700c390282210c0570000305c11280400140070000700c170440c448057
  | 7, 1, 4 => 0x305c540280c1000570011a01c0305c110300570001801c0305c112780570000401c0305c0a30c0570001901c0305c110302a7000190400700c170800c70011901c0305c11028057000cc00c210280c10c0570000700d183540a0300570000700c170440a45c05700007230110280c21c7a70011601c0300811028057000110280c21c1c1000570000305c520280c100057000073a8390440c0140070006601c170440c070057
  | 7, 1, 5 => 0x700c17030590140070000700c170440a4780570003c0100700c1703005701c0305c200280c014018000040600700c170140070003601c0305c20030057000070e411028220700570000700c560440c0140070004f01c0305c112800570000305c11100da0140070001001c0305c110311d70001901c0305c5c0280c70000700c111300c21c0570001801c170440a0700570000700c174700a0300570000705c11028c446c057
  | 7, 1, 6 => 0x700c170440a37d217000032d4290440a0308f70004f01c0335011030057000073e01a05c0a030057000190401801c0305c1170000001c03008110280560000901c0305c0a2800570000401c032d40a0880570001301c0305c0a10c0570001901c0305c0c10c007000074800305c0a0300570001001c0300811030057000193940700c170440a7000072a856044990300570000700c170440a47c0570001901c0305c11028e27
  | 7, 1, 7 => 0x700c21044220140070000700d260440a0300570000401d2505c0a0300570000705c11028a10700570000705c5c0301c0140070001901c0305c200301570000700c1704524030057000071bc0305c240300570000305c0a2804048c0570600700c170440a014018000180d80700c17044057000031ec170440c054057000cc084110280c0700570000700c780440a2800570001001c0305c114880570001901c0305c850280c7
  | 7, 1, 8 => 0x1901c0305c11028ef70000305c240280c10005700007260170440c054057000031ec110280c21c0570000700c170280c4a4057000c505c11028c4100057000ea0e4110280c1000570001301c170440a0700570001901c170440c0700070000700c170280c4a00570000401c17028a00700570001001c03044a021c0570000700c170440a49c057000170a4250440a0300570000305c290440a0880570000700c110280c050057
  | 7, 1, 9 => 0x33a4111840c1000570000700c170280c03c0570000305c110280c4b0057000190600305c11029097000073000305c0a08805700003158110280c1000570000700c7700811028057000190600700c170441570012b01c0305c110280570001901c030800a0308770000305c11028f41000570000700c020440c0540570000700c170452a0280570000700d02008110280570000700c17080220140070000700cf20440a280057
  | 7, 1, 10 => 0x700c170440a4d00570000700c210440a1d00570000700c17029332b00570000700c110308734c057000090400700c170300570001900c170280c10c4070000700c17045320540570001901c03398110280c70000700c170280c4c40570000700c17080a80300570000700c170313001400700007260110280c21c0570012f01c0305c110280570000305c0a030401640570000401c034b80a030057000074b4390440a088057
  | 7, 1, 11 => 0x700c170440a30c0570001801c0305c112a0057000171700a0301c100057000072a81718c99030057000030440c21c400140070000700c17028c326c057000072a817080990300570000305c291500a030057000072d4250440a0880570000700c112801521c0570000700c1718c0c0140070000700c17044b02800570001001c031e0110300570000700d3605c110300570000705c114d40c070057000190600700c11028877
  | 7, 1, 12 => 0x700c39044220140070001001c0305c114e80570000700c170440a4e53870001901c03408110282270000700cb50444a030057000070ec170440a0300570001801c0305c110140070001905c110280c0704070000401c0305c450300570000401c032d40a0308f70001901c0305c11029007000040400705c0c0700570013701c0305c110280570001901c0305c11028ca7000072cc170280c070057000074b4390440a030057
  | 7, 1, 13 => 0x4f01c030440c21c0570000700c170440a4fc0570000700d3e05c0a030057000fa01c03008110280570000705c110280c4f40570000305c11028a61000570000305c110290e1000570000401c0305c4a0300570000700c170340c0140070001901c0305c111300c70001801caa05c112640570000901c0305c0c0540570000700cb50440a0880570013c05c110280c4ec0570000305c20028221000570000401c0305c0c014487
  | 7, 1, 14 => 0x14301c03008110280570000700cb51500a0880570001801c0305c0a2b0057000071c00305c0a10c0570000700c110280c508057000073340305c11280057000075040305c0a030057000cc00c210440c0140070000305c0c0544048c0570000305c11029111000570000705c112640c5000570000700c170801f0300070000401c170940a0300570000401c0305c0a0880570000700c530800a0300570000700c780440c054057
  | 7, 1, 15 => 0x700c20028ca21c0570000b01c03008110280570000401c0305c0a12c0570001001c0305c1137d3870000305c111900c1000570000401c17030150700570000b0b8170800a0300570000305c630280c1000570000705c11028a00700570001001c0305c2210c0570000700c17044a02780570004f0640401c0305c0c70000705d440280c0700570000901c030280c21c057000e101c0305c110302a700007494170440a030057
  | 7, 2, 0 => 0x700c175200a2800570000705c0a030720700570000700c170280c51c057000190400700c17044a070014601c0305c0a030db70000700c175140c0140070000700cf20440c0540570006600c170440c1000570001301c0305c11014007000030280c21c4048c057000040ac0305c0a0300570000401c0305ca00140070000700c390440a1d00570001801c0305c1107c007000160240700c170300570001801c0314c11028057
  | 7, 2, 1 => 0x1001c17044220700570003601c0305c1128005700007230e60440a0307a70000752c170440a0300570000705c110281c3680570000700c170440c528057000030e411028221000570000700d2e0440a030057000075240305c110280570001801c03068170280570001900c7b05c110280c7000071c0170440a0700570000705c730280c0700570000401c0a030870700570000705cd70280c0700570001801c170800a070057
  | 7, 2, 2 => 0x1901c9805c110280c70014f01d4e05c110300570001001c03364110880570001001c0305c115340570000700c530440a2840570000700c171d80c10c0570000700c170881510c0570000700d4c0440a0880570000700c17044220144870000001c0300820028056000000241800c170280560001801c0305c24014007000073140305c0a1c8057000072d4250440a0308f70000700cb50440a0888f70000700ce60440a17c057
  | 7, 2, 3 => 0x700c170307910c0570000700cb305c0c0140070000700cf20440a5440570000700c112c00c21c0570000700c0a0884321c0570000700cb50440a0308f70000305c11028a11000570001001c170440c0700570001901c0305c11280157000100600700c020440570000700c0254011028057000073143305c11028057000bb01c030440a21c0570000705c250440a0880570001901c03008110280c70001901c0305c11030d37
  | 7, 2, 4 => 0x401cea0e40a0300570000700cb51500a0308f70001901c030440a2808770000305c290440a4440570000700c7705c0a10c0570000700d54044610300570000705c111d80c0700570000705c11088150700570001300c170440a1000570001900c170440c1000070000700c170440c0144870000700c170440c54c0070004f0640700c170442270015201c03008110280570000400c17028a01000570000700c11028df21d387
  | 7, 2, 5 => 0xcc00c210440a2000570000401c031580a0300570000705c11030790700570015501c0305c110300570000700c020440a0f80570000700c173600a03005702c1801c0305c11014008000070440a088870700570000305c290800a0300570000700c33008110280570000401c0305c0a3d00570000700c782040a0300570400700c170440c0140180001801c030440a0500570000705c250440a0300570000401cc505c0a310057
  | 7, 2, 6 => 0x190240700c170280c70000700c1704515054057000dd01c0305c0a030057000071dc170440a0700570000700c110294d21c0570000b01c530440a0300570000700c390440a2000570000705c110280c55c0570001800c020440a4240570015601c033540a0300570000700c170440a12c0570000705c251500a0300570000401c033a4610300570000705c11030150700570001801c03008110540570004f0640700c170440c7
  | 7, 2, 7 => 0x1900c170280c1012370000700c17030720140070000b01c1a05c0a0300570000700c110280c56c0570000700d5a0440a0880570000700c170080a10c0570008c1ec170440a0307a7000070440a030870700570000700d590440a0300570000700c11030872780570001901c031e0110280c70000700c170440c0155870000700c170800a30c0570000305c0c10c4034c0570001901c030081102805700007334030440c21c057
  | 7, 2, 8 => 0x1300c17084110280570001001c0305c11578057000190100705c0a0301c7000190400700c110308770000700c175740a0300570000700cb50800a0880570000b0d80305c110300570000700c17028a02b0057000195700700c170280c70000700c110291521c057000071c00305c110140070000700c171cc0c0140070000401c03030870140070003c01c0305c200300570000700c1735c0c0140070001801c0305c20014007
  | 7, 2, 9 => 0x7594170440a0300570000401c0305c0a4380570000700d640440a030057000073a8390440a0880570003601c030440c21c0570003c0600700c170440570000700c17045630300570001801c3b05c110280570001901c033c8110280c70000700c530440a2800570000700c110296221c05700007584110280c5800570015f01c0305c11030057000170440c0704034c057000073a8390444a0300570000700cb50440a298057
  | 7, 2, 10 => 0x1c035a8110280c0140180000700cb605c0c10c0570000b0b8170440a2800570000400c1703015100057000030a4110280c0880570000700c560440a0880570000305c11028a01000570000705c20028a00700570000401c0305c0a4440570000700d690440a0300570000305c110280c5a0bd70016701c0305c11028057000b40640700c170440c70001001c0305d660300570000705c020440a0700570000401c0305c0a298057
  | 7, 2, 11 => 0x1901c030440c0548770001901c0305c112c00c70000700c170280c5c80570000401c0305c640300570001901c0305c0a0884370000700c170280c5c40570000700c110280c5c00570001001c0305c111d00570016f01c0305c110300570000700c17028221640570000705c110280c5b80570000705c5c028bf0700570016d01c0305c110300570000700c170440a5b00570000700c170456b0300570000700c1a05c0a280057
  | 7, 2, 12 => 0x700c530440a5d4057000072d8170440c0700570000700c11088870140070001000c1704422100057000195d00700c170440c70000700c560440a0300570001001c0305c0c2b00570000700c17030430142a70000305c730280c1000570000400c0a030871000570001800c170800a100057000041980700c170300570000305c0a030721000570000700c170440a5cc0570000700c17080af028057000073a8390440a030057
  | 7, 2, 13 => 0x700c020440a310057000100600700c1710c0570000700c170440c5e00570000700c7705c110140070000700cb50440a4448f70001901c0305c11028c970001901c170440a0881c70000305c11028405dc0570000705c810280c0700570000700c17048110300570001001c0314c11030057000075d80305c0a0300570000401c030e40a0880570000700c170280c1640570001801c0305c111040570000705c5c02822070057
  | 7, 2, 14 => 0x1001c03044ca21c0570001901ccd00c170440c70000705c5c0280c0700570000700c170440c5f00570001001c03068170300570000700c11030870140070000700c17080450300570000700c17044c32680570000700c170440c5ec0570000700cb50800a0308f70000705c110301c0142a70001901c0305c110294d70001001c170800c0700570000700c170440c5e80570000700d790440a0880570000700c112a00c21c057
  | 7, 2, 15 => 0x700c170804a0300570001901c170440a0301c70000705c11028e2070057000072a8112640c21c057000190600700c020440a70000700c110287421c0570000305c111d80c1000570000305c11088151000570001901c0305c110309e70000401c0305c0a2840570000700c17030152b00570001301c032d4110280570000705c250440a4440570000700c170800c014487000093840305c0a0300570000700c170440c5f4057
  | 7, 3, 0 => 0x700c290440a0880570000705c850280c0700570000700c530440c0540570001801c0305c111140570001901c0305c110291570001801c032d4110288f7000076000305c110280570000705c250800a030057000100600705c110700570000404c0700c17028057000190100700c170300070000705c0c10c1c014007000e501c170440a0700570000700c175fc110280570000700c56540110300570000700d7e0440a030057
  | 7, 3, 1 => 0x1801c0305c111280570004f0640700c170800c70000700c17008110140070000700c17074110280570000305c11030791000570000700cb50440a0302d70000305c290440a280057000030440a088871000570000401d8205c0a030057000e100c170280c10cbd70000700c0a030ac21c0570001801c0305c1510c057000e101c03008110280570001801c0305c110144870000700c020440a2640570000700c1102822604057
  | 7, 3, 2 => 0x700ce60280c10c0570000700c113281521c0570000700c1107c0c21c0070000700c17080a00140070001801c17094110280570000700c1a05c0c054057000190d80700c170440c70000b0b8170440c0540570000700c170800a12c0570000700c110280c6100570000305c11030151000570000700c170280c4c00570018301c0305c110300570000705c20030150700570000700c170301548c057000000400700c02044056
  | 7, 3, 3 => 0x6600c170440c278057000070800a030870700570000700c0a0308748c0570000700c780440a3100570004f0641801c0305c1170000700c116280c6240570000700d880440a12c05701c0305c850280c0140180018701c0305c110280570000705c11028ef070057000073000305c0a28005700007314170440a22c0570001801c030284321c0570018601d8505c110280c70000700c170440c0a87a70001001c0305c11200057
  | 7, 3, 4 => 0x700c170290010c0570000700c24030870140070018b01c032d4110280c70000700c17028ca10c0570000700c390444a030057000cc00c210440a0880570000700c170440a0303270001805c11029090700570000700c1706c0c0140070000700d880440a0300570000700c1a0280c21c0570000001c030440a0500560000b0b8110280c21c057000e105c110280c070bd70001801c1704415070057000030440a03087100057
  | 7, 3, 5 => 0x700c170340a0300570000700c170440a6400570001801c11028870700570001801c0305c520280570000700c1763c0a03005700007230170280c10c7a70000700d8e0280c21c0570000700c170440a634057000190100305c0a0304070000001c03008110540560000700c176300a030057000170280c10c1c1000570000700c390440a08805700007398110280c0700570000700c020440a3200570000700c110291721c057
  | 7, 3, 6 => 0x401c0305c0a65c0570000305c20028a01000570000705c11028ca0700570000700c110280c6580570000700d950440a030057000073a8390440a29805700007094110280c0880570000305c020440a1000570001801c0305c540280570019401c0305c110280570000700c110299321c0570001901c0305c110880070000700c172040c0140070000700c171300c10c05700007648170440a0300570000700d910440a030057
  | 7, 3, 7 => 0x1901c0305c11030007000073a8390800a03005701c0305c110287f0140180001001c0305c1130c0570000700d9b05c110280570000401c0305c0a28005700007668110280c070057000ae01c0305c113200570000700d990440a030057000196600700c170440a70000740811028220700570000700c110288021c0570000708c170440a0300570000700c171700c0140070001901c0305c112a00c70000705c1102900070057
  | 7, 3, 8 => 0x7538170800a0300570001001c032d4110880570000700c02044c10280570000700c5618c0a0300570000700c560800a0300570001901c03410110280c70001001c0305ca010c0570000305c290440c0540570000700c172140c0140070000305c200284036805700007608170440a0300570001901caa05c112640c70001901c0305c110287470000700c11304c821c0570000705c111300c0700570001301c0305c11028057
  | 7, 3, 9 => 0x706817028990300570001901c0305c0a030ac70001901c0305da00280c70019f0d80700c17030057000040400700c170880570001801c0305c240280570000700d9e0440a0880570000700c176741102805701c0305c11030bd1e80080000700cb305c0a0880570001801cea0e411028057000031ec170280c10c0570000700ce9080610300570000900c2e05c0a0300570000700c170b00a0300570000700c176700a030057
  | 7, 3, 10 => 0x1001c17044a00700570000305c11030400142a70001801c0305c0a1640570001000c170800c1000570001901c0314c110280c70001801c033a41118405700007260170280c10c0570000700c17044c30540570001801c03158110280570000700c020440a050057000073000305c0c0540570001300c210440a088057000030a4110280c21c0570001900c170440a0884070000700c176840a0300570000305c810280c100057
  | 7, 3, 11 => 0x1001c030081102805700007300030280c21c0570000700c172801510c0570000700c17044a00144870001000c17080fb0300570000700c110282268c0570007b05c110280c0700570000700c210800a088057000190600700c170284370000305c5c0280c100057000e100c170440c2f40070001901c0305c116880c70000700c020280c10c0570000700c20030870140070000700cb50440a2808f70000700c170304334c057
  | 7, 3, 12 => 0x401c0305c760300570000401c0305c220540570000705c250440a2800570001901c030440a3288770000305c0c10c400140070001300c210440a0300570000700ce60440c014007000e500c170440a1000570001901c03068170280c70001902c2e05c110280c70000700c11028c321c0570001900c170440a0304070000305c11028e21000570000700cb5044220540570001901c170800a0301c70001901c0305c0a031237
  | 7, 3, 13 => 0x190600705c110281c70000700c111840c69c0570001901c0305d8e0280c700007008110280c0700570000705c110301c34c0570000700c0a2804321c057001a601c0305c110300570000b0b8172140a0300570000305c110280c6940570001901c0305c240300070000700c170440c015a470000305c850280c1000570001801c171700a0700570003c01c030440c21c0570001001c034b8110300570001801c0304487014007
  | 7, 3, 14 => 0x4f01c0305c0c10c0570000700c17045000140070000700c56044990300570000401c0305c0c1e40570000700c17044ca0140070000731403008110280570000401c030282221c0570000700c1735c0a0880570000723017044a80307a7000073a8250440a0300570000705c11280150700570000700cb50440a031a870000305c20030151000570000758411028220700570000700c171cc4a0300570004f0640700c17044a07
  | 7, 3, 15 => 0x70440a28087070057000030800a030871000570001001c032d4110308f70019f01c0305c0c0140070006601c0305c2003005701c9805c110280c0140180000305c11028ef1000570004f0640700cd40440c7000076a80305c1103005700007230170440c1e8007000000640700c020440a60000401c0305c0c0540570000700c020440a054057000170440c070400140070004f01c0305c11324057001a901c0305c110302a7
  | 7, 4, 0 => 0x700dad0440a0880570004f01c170440c07005700003398110280c1000570001901c0305c11304c870000700c390800a0880570001801c0305c111900570000700c170280c6b00570000401c030280c21c0570001801c0305c6302805700007398390440a0300570000700cd40440a0300570000700c780280c10c057000076ac0305c1102805701c030b8170800c0140080001901c0305c110288070001800c1704415100057
  | 7, 4, 1 => 0x901c170280c0700570000700c3405c110300570001801c0305c110283270001001c030304321c0570001801c03620110280570000700c390440a2980570001800c11028871000570000700daf0440a088057000181980700c17044057000076b80305c1102805700007094110280c0148f70001001c17094110300570001001c0305c110880570000700c020440a37c0570000700c112bc0a21c057000072a81715411030057
  | 7, 4, 2 => 0x1900c170a4110280c7000100ac0305c110300570000305c11028ca1000570000705c11029b20700570001001c0305c1112c057000031ec17044a80300570000700cb50440c0548f7000071e0110280c0700570000705db10280c0700570000001c0305c1b0300560000700cf20280c10c057000cc00c210800a0300570000700cb5008110280570000700c116c00c21c05700007230530440a0307a7000070941102861030057
  | 7, 4, 3 => 0x73a8390440a2800570001001c0305c520300570001301c0305c200280570001901c0305c200300070001901c034d8170440c70000719c170800a030057000070e4110280c6cc0570015201c0305c110286c70008c05c110280c1007a7000034081102822100057000031ec170440c014007000cc01c250440a0300570001801c0364411028057000170280c0704048c0570000305c11029001000570000401c0305c02028057
  | 7, 4, 4 => 0x700c0c0544321c057000073c8110280c0700570000700c170440a6e00570000700c173900a0300570000700c172c00c10c0570000700c11030870144870000700c17045b70300570001901cc000c170280c70000700c170440c6d80570001801c030440a6580570000705c250440c0540570000700c111140c21c0570000305c111300c1000570000700c170280c6d40570000401c0305c0a6d00570001001c1103087070057
  | 7, 4, 5 => 0x700c110282221c0570000700c170441512c0570000700c17028a01640570003c0640700c170440c7000072a80300811028057000073a8391cc0a030057000190600700c170440070000700c020440c0140070000700c1d0440a0300570000700c111280c21c0570000700c560440a28005700007260170440c0140070001901c0305c11028c370000700c170440a6e8057000076e40305c110300570001001c0305c54030057
  | 7, 4, 6 => 0x190100700c17028227000070440c054870700570000700c171480c0540570000705c112c00c0700570000705c0a088430700570000700c170440a0bc0570004f0640700c11030877000031ec530440a0300570001901c032d4110282270000700c780440a37c0570000700c17045bc2800570001901c0305c0a2804370000305c110290912c0570000700c020440a0147a70000700c17045bb03005700007094110280c21c057
  | 7, 4, 7 => 0x700dc20440a0300570000700c110280c21c0570000700c171500c0540570000705c5c028a00700570000000c290440a0880560000700c17045c10300570000305c110884034c0570000705c11029c06fc0570000700c11280870140070000700dbe0440a0300570000700c250440a0880570001000c17044a01000570000705c11028df0713870000700c110288712c0570000700c110280c68dbd70000401c0305c0c36c007
  | 7, 4, 8 => 0x1801c030080a10c0570000700c17030432780570000700dc705c110280570001001c0305c240300570000700dc60440a0300570000700c520280c21c0570000705c110301c7140570001001cc505c11310057000073340305c0c10c0570001001cea0e4110300570001901c170440a2801c70001900c170800a0304070000700dc400811028057001c300c170440a0300570000401c0305c0c0142a70001301c030e411028057
  | 7, 4, 9 => 0x70e4110280c015a870001901c0305c112bc0a70000700dcb0440a0300570000700c170291510c05700003008110280c1000570000700c17045ca0540570000700ce60440a30c057000043940700c170280570001001c03158110300570000700c540280c21c057000190100700c170280c7001c901c03678110280c70000401c0305c0a3880570000700d6a0440a0300570000700c020440a7200570001001c0305c113d0057
  | 7, 4, 10 => 0x700dcf05c1103005700007334170440c0700570000700c17204450300570000700c177380a0300570000700c177340a0300570000700c1103087730057000190400700c170304370000700c780440c0140070000700c17008110280570000305c11280151000570000705c110294d0700570001001c0305c0c164057000190600305c11028407000e500c170440a12c0570000b01c390440a0880570000901c0305c0c014007
  | 7, 4, 11 => 0x705c1102915070057000ae01c0305c117200570001001c171700c070057000030440a280871000570000401c170301c014007001d001c0305c110300570000700c171700a2fc0570000700cb605c11088057000073a8390440c0540570001801c020440a0700570003601c0305c0c10c0570000705c110301c2780570000705cde0280c0700570000305c290444c0300570000305c0c101230140070000401c0305c0a030eb7
  | 7, 4, 12 => 0x700c170440a7500570000700c17030151640570000731411028c421c0570000700dd30440a0300570000700c17045d20300570001901c0305c111140c7000040600700c17054057000071c00305c20028057000190400705c110301c70000700c1706c0a0300570000700cf20440c0140070000700c560440c0540570000305c11054403680570000401c0305c0a3bc05700007230170440a30c7a70000700dd10440a088057
  | 7, 4, 13 => 0x700dd50440a0880570001901c0305c111280c70001001c0305c112980570000700c171700a0880570001001c0305c114380570000700c11028f421c0570000401c03008110280570003601c170440c0700570000714c110280c0147a70001901c0305c0c0544370001901c0305c110304870000700c17044220142a70000700c240280c21c0570001001c0305c200880570000b0101800c170280570004f00c170440c100057
  | 7, 4, 14 => 0x700d950440a2800570000700c0a03087164057000074500305c110300570001001c0305c114440570000700c170440a3b40570000700c170440c36c0070001901c17094110280c70001901c0305c110282270001801c0305c73028057000040600700c0a21c0570000900c170280c1000570000700cb50444c0880570001801c0305c0a1c80570000700cf70280c21c057000030440a21c403680570000401c033980a030057
  | 7, 4, 15 => 0x1901c0305c110284b70000401c0305c0a3280570000700c171700a0300570000700c8405c110280570001901c170440c0541c70001001c0305c630300570000700c170440c0142a70000700c820440a0880570000700c21044220540570000705c5c030150700570001901c030280c10c87700007068170280c0147a70000700c020440a070057000031e0110280c1000570000700c1708843014007000cc00c210440a280057
  | 7, 5, 0 => 0x705c110881c0140070001000c113ec0c21c0570000700dd80440a0300570001901c0305c110280c7000071700a030870700570000401c8c05c0a0307a70000401c034080a0880570000700c17080760300570000700c17080220540570000405c0a0301c1000570001000c11030871000570000775c110280c21c0570000700c172a00c10c0570001901c0305c112800070000401c0305c0a4000570000700c170440a758057
  | 7, 5, 1 => 0x1001c0364411030057000e100c170440a088bd70000700c170800c1e40570001801c0305c111d80570000700c200282221c0570000700c170440a7700570000700c110280c76c057000072a8172640c10c0570000705c2515c0a0300570000700dda0440a0880570001001c030e4110880570001901c110280c21c1c70001901c0305c520280c70000401c0305c4c0300570000700cfe0440c01448700007764170440a030057
  | 7, 5, 2 => 0x700c110291121c0570000700de105c0a0300570000001c250440a0880560000700c7705c200280570000700c170441f0302a70000700c110280c7800570000700c1718c0c0540570000705c112a00c070057000072a80305c240300570000700c11028a621c0570000700c110290e21c0570000700c0e0440c014007001df01c0305dde0300570000700ddd0280c21c0570000700c170440a030eb70001901c0305c540280c7
  | 7, 5, 3 => 0x700c17045150140070001001c0305c11284057001e301c0305c110280570001801c0305c111e40570000900c170840a0300570000305c11028df101387000072a94e05c110300570000700c170440a0303870000401c0331c0a030057000030440c054871000570000705c110301c0140070000305c0a0884310005700007398250440a0300570000700ce60440a0880570001801c0300811014007001e201c8c05c110280c7
  | 7, 5, 4 => 0x6601c030440c21c0570000700cb50444c0308f70001900c170440a28040700007790390440a0300570000700c020440a0146c70001004c0700c170440570000700c3904422054057000040400700c172800570000700cfe0440a0300570000700c111900c21c0570000700c1707c0c10c0070001801c0305c110540570000700cb305c0a2800570000700c630280c21c0570000700c530280c10c0570000705c1102874070057
  | 7, 5, 5 => 0x700c820440a0308f70001001d4e05c200300570000305c200304034c0570000700c0a3284321c0570001901cc505c11028c4700007230170440a0887a70001801c030440a21c0570001901cea0e4110280c7000170440a0881c10005701c0305c11030050040080000b0b8170280c10c057001e601c03364110300570001001d8205c110300570000705c0a030ac0700570000700ce60440a0300570000700de50440a030057
  | 7, 5, 6 => 0x1901c0305cf70280c70001900c170440a100da70000700c170440a7a80570000401c037a40a0300570000700c170440c7a00570000305c110294d1000570000700c17008200280570000705c1107c0c0700070000714c110280c0700570000705c250444c0300570001901c0305c11028f470000700de70440a0300570000700c170440a1fc057000cc00c210440c0540570001901c0305c240280c70000700ce936411030057
  | 7, 5, 7 => 0x401c0305c0a4880570000723003008110280570000700c170440a4000570000401c0305ca00540570000700c170440a3280570001901c0305c0a0305970001901c033a4111840c70000700c11028222c4057000190101801c0305c0a7001ee01c1a05c0a0300570000700c177b40a0300570000705c11029ec070057001eb01c390440a0300570001801c17028430700570000401c030080a0300570001901c03158110280c7
  | 7, 5, 8 => 0x700c11028a121c0570000700c770440a0880570019f01c0305c0a0300570000001c030080a10c0560000305c113ec0c2780570000700d030440a0300570000400c17030400140070004f01c0305c117bc0c7000070440a3288707005700007230170440a0307a700007068170280c070057000170440a0301c1000570001301c0305c110540570001800c020440a1000570000705c0a0301c48c0570000305c1103040278057
  | 7, 5, 9 => 0x4c03084110280560001901c03084110282270001901c171700a0301c70000700c02370110280570001301c030440a21c0570000705c110280c1940570001901c030440c21c00702c0700c170440c0142a80000705d8e0280c0700570000401c03028a021c057000190400305c110304070000700c110280c7c40570000700c1735c0a2800570000700df00280c21c0570000705c240301c01400700007230171480a0307a7
  | 7, 5, 10 => 0x700d18008110280570000705c110280c7dc7a70000700c170440a7d805701c0305c210800c0140080004f0100700c170300570000700c170440a7d4057000031ec170440a0880570000700c171504c03005700003084110280c7d00570000700c560440a3bc0570003600c170440c1000570000700c560440a7cc0570000700cb605c200300570000700c170440a7c8057000190400305c113ec0c7000ae01c0300811028057
  | 7, 5, 11 => 0x1001c0305c112800570000700c114d40c21c05700007260170440a0880570000700c170800c0142a70000700cb305c0c0540570000700ce67e80a0300570000705c11028800700570000700c170440c7e40570001901c0305c11028a670000700c020440a0153870001901c0305c110290e700007260177e00a0300570000700cc70440a0300570000700c020e4110280570001901c0305c200282270000001c020440a070056
  | 7, 5, 12 => 0x11601c3305c110280570000700cb30280c21c057000031ec171480a0300570001901c0305c111900c70ac0700c170440c0140080001901c0305c630280c70000700c020440a014a370000700c17045320144870000705c11304c80700570000700dfb0440a0880570001801c0305c810280570000305c290280c10c0570000700c020440a0880570001900c170440c0544070000401c031e00a0300570001901c0305c11029117
  | 7, 5, 13 => 0x1fd00c110280c6040570001801c0305c5c0280570001900c110280c21c4070000700c020440a12c0570000700c110280c7f00570000700c53044a8030057000191980700c170440c70001001c0305c73030057000040400700c0c21c0570000305c11088400140070001801c0305c110142a7000100600700c170800570000700c17030ac0140070001001c0305c0c1c80570000734403068170300570000700c170440a0311d7
  | 7, 5, 14 => 0x700c17031230140070003c01c0305c0c10c0570000700c170440c0160070001801c0305c430140070000305c112a00c1000570001901c030e4110282270000700c11028227fc0570000700c110280c7f80570001801c03760110280570000700d610440a088057000170a4110280c070057000190600700c170440a70000700c530440c0140070000700c020440a0300570000700c17028c310c0570000700de90440a030057
  | 7, 5, 15 => 0x305c110287410005700007300170280c0700570000700c11328870140070000700c17030721e40570000700c170280c8080570000700c1a05c0c0140070000705e010280c0700570000700c170440a4c80570000b0b8170440c0140070000305c11030400140070000700cb50282210c0570000700c78044450300570004f01c0305c11088057000071c003074110280570001801c0305c850280570000705c200301c014007
  | 7, 6, 0 => 0x700c780440a0880570001801c170441c0140070000401c0305c0a37d3870000700c11028ca80c0570000901c0305c0a088057000071c00305c110540570000705c11028c30700570000700c171cc0c0540570000401c030301521c0570000700c11028a021c057000e100c170800a030bd70000700c1735c0c054057000aa05c112640c1000570001933003084110280c70001801c0305c200540570000700c1703072054057
  | 7, 6, 1 => 0x700c730280c21c0570000700cd70280c21c0570001904c0700c170440a70001801c030800a21c0570000700c0a0307221c057000072d41102822070057000190100700c17028a070000305c0a030ac1000570000305c0a0884048c0570004f01c0305c110300570000705c0a280430700570001001c0305ce40300570000700c170440a37c6c70000700ce60800a0300570001901c0305c11028a170003c01c170440c070057
  | 7, 6, 2 => 0x700c170440a8180570001801c03794110280570000700c172bc0a10c0570000700c170440a8140570000305c1107c0c1000070000314c110280c1000570000401c17028220700570001001c030442221c0570d8071bc0305c110300580000700c11028873680570000001c03008110140060000001c03074110280560000700c170440a8100570000700c171b4110300570000305c112804034c057000071c0030440a21c057
  | 7, 6, 3 => 0x3068170280c10005700007230170800a0307a70000705c110280c8360c70001901c0367811028227000170800a0301c1000570020b01c0305c0a0300570000401c0305c0a5340570000700c170800a4000570020a8240305c110280c70000700c170800a3280570000700c170440a8200570002e05c110280c81c0570000700cf20440a0880570000700c780440a0300570001800c17028431000570001801c0339811028057
  | 7, 6, 4 => 0x401c170280c0700570001001c030440c21c0570000700c1783c0a0300570000700c170804c030057000040600700c020280570000401c0305c0c2780570000705c118380c0700570001901c0305c114d40c7000073a80300811028057000030440a32887100057
  | 8, 0, 0 => 0x401c0305c0a0302201600001c0305c110280c0146c80000700d7905c110280c01600001c0305c110280c5000580001001c0305c11028a00160000100700c170280c1640580000705c11029c00301c01600001c032d4110280c0880580000001c033c8110280c015c000600700c170440a0147a80000305c1102861030400160000100700c170280c015388000074b40305c110280c016000060072a80305c110280580000700c2e05c11028a00160000100700c170e40a030058
  | 8, 0, 1 => 0x305c110280c21c4001600001c0305cdc0440a0880580001801c0305c11029c801600001cc500c170440a280058000071bc0305c11030050020000000700c170440a37d3870000001c030440c05487015c000000700c17044b00300570000001c0305c0a08843015c0001c170440a030a00700580000700c110280c320870160000400700c17044c10300580000401c0305c0a7780c01600001c8c00c170440a0880580000700ce905c11030050020003300305c110280c100058
  | 8, 0, 2 => 0x700c170440a8480c01600001c0305c390440a0880580000001c170440a0881c015c003300700c170440a2000580000700d1805c11028220160000640700c170440a030c480000700e1105c110280c01600001c8c00c171480a0300580000305c110280c1000500200001c170440a0301c4ec0580001800c170440a0304001600001caa00c17044990300580000700c170440a8400c01600001c1744c110280c070058000072300305c110280c0160000001901c0305c11028a07
  | 8, 0, 3 => 0x1c170440a0301c015c0001e1300c170440a030058000000600700c020440a015c000000700c170440c2780570000700c113040a0308701600001c0305c240440a0300580004f01c0305c110280c0160003300305c210440a0300580000700c170440a031f7016000000073340305c11030057000033a4170440a030400160002b80700c170440a0300580000700c170440a37ca001600001cf800c170440c0140080000001c0305c110294d015c0001c170440a0301c6fc058
  | 8, 0, 4 => 0x700c170440a0305901600001c0305c1102822014bd8000040600700c170440a016000040073140305c11030058000193840700c170440a03200002c030b8170440a0300580000700c170440a031390160000000700c170440a4540570001901c0305c110289903200001c0305c0a37c0c1c8058000000100700c1703005001c0001c0305c200280c0700580000700d0205c0a0304301600001c030b8170440c0540580000700c170e4110280c01600001c032d4170440a280058
  | 8, 0, 5 => 0x700c170440a0304b01600001c0305e150440a0300580000700c170440a0320d0160000400700c110280c21c05800007408170440a0301c016000010073a80305c0a0300580000700c170800a3ec0c01600001c0305c110280c0140180001801c0305c110281c0160000003601c0305c110300570000700c2e0440a0308701600001c0305c200280c100058000073a8032d4110280c01600001c0305c110280c016148000000641001c0305c11031c000400700c170440c054058
  | 8, 0, 6 => 0x700c1744c110300500200001c032d4110280c0148f80001001c032d4170440c01600001c0305c110280c864058000000640700c170440c055c0001c0305c11028a00161880000401c0305c1f0280c0160000640700c170440a030c880000700c170440a280051ea00001cc500c170440c054058000072a80305c11028a001600001c0385c170440a0300580001001c0305c1137c0c01600001c0305c110280c016168000f800c170440a0304001600001c17170110280c070058
  | 8, 0, 7 => 0x700c17044df030150160000100700c17028610300580000700c17044df0307901600086c0700c170440a0300580021a01c0305c110280c0160000001901c030440a0308770000700c110280c0548701600001c0305c112c00a0300580000001c0305c1108805001c0001c03460170440a3d00580000700cb50440a1840c01600077c1001c0305c110300580000401c0305c0a0300523e00001cc500c110280c21c0580000700c17678110280c0160000000400c170280c100057
  | 8, 0, 8 => 0x700c11028df03087016000064078240305c110280c80001001caa00c170440c0160000600700c170440a0146c80000001c0305c1103005001c0000c170440a030a0100058000073a80305c110282201600001c032d4170440c0540580000b01c0305c0a030430160003300401c0305c0a0300580004f0640700c170440c0160000000700c17044a8030057000073a80305c111280c01600001c0305c110280c68c0580000700c17084200280c0160003300700cb50440a030058
  | 8, 0, 9 => 0x700c170461d0280c0160000ac0700c170440a0300580000b01c170440a0301c01600001ccd00c170440a0300580000705c110280c4241c01600001d6105c110280c0700580000700c170441f0282201600000c1744c110280c1000580000700cb50440a0308701600001c8c00c170800a0300580000700c170461c0280c01600001c0305c550440a0300580000001caa05c112640c015c000000700c170440a1d00570001901c0305c113040a0320000400700c170440c0147a8
  | 8, 0, 10 => 0x700d0205c110300500200001c0305c11028220148f80001901c030b8170440a03200001c03550170440a0300580001001c0305c11030050aa00001e2000c170440a0300580000700c170440a0300587e0000101801c0305c0a030058001860640700c170440a0320000000305c11028221000570000700c170440a0309e0160000000700c170280c2b0057000078780305c110280c0160000100700c170280c21c058000073a80305c110280c01600000c170440a03040368058
  | 8, 0, 11 => 0x1c170800a0301c015c0b01c0305c110280c014019000073140305c810280c01600001c0305c1107c0a030058000000600700c1702843015c000100700c170440a280058000190400700c170440a03200001c0305c11030150147a8001560100700c170280c0160008280700c170440a0300580000001c0305c1107c0c001c0001c0305cdc044640300580000001c0314c110280c015c0001caa00c170440c0540580001801c8c00c170440a0160000100700c170280c014008
  | 8, 0, 12 => 0x700c110280c21c051ea00001c0305c11028a00700580000700daf05c110280c01600001c0305c110280c0148f80000001c030440a32887015c0001c03084110280c088058000072a8030440a030870160003300700c170440a0880580001801c0305cdc0440a01600001c0305dad0440a0300580000001c03068170280c015c000000b0b8170440a0300570003601c0305c110280c01600001c0305c390800a0300580000000c170440a03040015c000100700ce905c0a030058
  | 8, 0, 13 => 0xcc01c0305c110280c0160000640700c170440a0301580001801c0305c11028054e200001c0305e210440a0300580001801c0305c390440a016000064073140305c110280c80000700c170440a280400160000001801c170440a0700570001801c03460170440a0160000000700c176380a0300570000705d500440a0301c0160004301901c0305c110280c8000072300305c11028a10160000640700d8505c110280c80000001c0305c2403005001c002b81801c0305c11028058
  | 8, 0, 14 => 0x401cf800c170280c01600001c0389c170440a0300580000700c170440a0300589a0000101001c0305c110300580000001c0305c1102880015c0001c0305c110280c8940580000305c110280c1022401600001c032cc170440a0300580001901c0305c0a030430160000600700c170440a0880580000700c170800a030052f60000000001c03008110280560000700c170440a0888701600001c0305c110280c88c05800003408170440a0304001600001c0305c110280c888058
  | 8, 0, 15 => 0x700e2905c110280c01600001c030e4110280c0880580001901c032d4170440a03200001c0305c110280c015bd80001901c170440a0301c0160000600700c170440a0300580000700ce905c110282201600002c0700c170440c014008001460100700c170280c01600001c0305c110280c21c0580001001c0305c110301c01600001c0305d50044610300580000001c0305c11304c8015c000600700c170440a12c0580001901c0305c11028df03200001e2800c170440a030058
  | 8, 1, 0 => 0x700c170440c0541c01600001c0305c110280c0152180000001c0305c2003005001c0001c033a4170440a0300580000700e2c05c110280c01600001c0305c210440a280058001e601c0305c110280c0160000000305c290440a0300570000700c170462b0280c0160000100700c170440c0540580000700c17094110280c01600001c0305c110280c5a00580001301c0305c11028220160005580700c170440a0300580000700c170440c0562a01600002c07230170440a030058
  | 8, 1, 1 => 0x72300305c11028a001600001c0305c11030151000580000700c170440a03207016000064072a80305c110280c80000001c0305c11028c3015c0001c6f00c170440a0300580000700e2f05c110300500200004c0700c170440a0300580000700e2e05c110280c01600001c0305e2d0440a0300580000401c0305c0a030a0016000000073000305c0a0300570000401c030440a0308701600001c0305cd70440a030058001a90400700c170440c01600001cea00c170440a298058
  | 8, 1, 2 => 0x100700c1702822015c0001c0305cdc0440a2800580000700c110280c21c400160000000700cb50440a0880570000401c0305d130280c0160000000700c17028a010c057000073a80305c200280c01600002c0305c110280c1000580000700c110280c21c1c0160000003c01c0305c11030057001c901c0305c110280c0160000001801c0305c110140070001901c0305c110280c1ea00001cf800c170440a0880580000700c17540110300500200002c0705c390440a030058
  | 8, 1, 3 => 0x700c17754110280c0160000600700c170441f028058000000100700c170280c015c0001c170440a030c40700580000700c170800a0300523e0005180700c170440a0300580000700c170e411028a00160000000705c11028a00700570000700d1805c11028a00160000000305c200280c1000570023101c0305c110280c01600001caa00c170440a3bc0580000700c170801f0280c016000060073a80305c110280580000700c11028fb0308701600001c0305e300440a030058
  | 8, 1, 4 => 0x401c0305c0a030f901600001c03398110280c0147a80000700c170440a7000c01600001cc500c170440a310058000073a8030e4110280c0160000001800c170440a100057000e101c0305c0a0304301600001c030458a0280c21c0580000001c0305c112bc0a015c0000c17540110280c1000580001001c8c00c170440c01600001c0305c20028610300580000700c17028990304301600001c032d4170444c0300580001901c0305c110300500200001c17044e80280c070058
  | 8, 1, 5 => 0x700c210440a030870160003840705c110280c0700580000705c11028990301c0160000100700d0205c0a030058000ae0400700c170440c01600001c0305c11028a0014bd80001001c0305cdc0440c0160000600700c170440a1840580000700d4e05c110280c01600001c0305c110280c0142d80000700c17208110280c0160003300700c170800a0300580000700c17084110301501600001c030440a0308780c058000000400700c1703043015c000600700c170440a0148f8
  | 8, 1, 6 => 0x700c171700a0301c0160000600700c170800a0300580000001c0305c0c05443015c000000700c170440c0144870000700c170800a030870160000400700c170440c015388000190100700c170440a03200001c0305dda0440a0300580000700c390440a0300523e0000400700c170e4110300580000001c0305c111140c015c000000700cb50440a0308f7000072300305c11030150160000001001c170440c0700570001001c03460170440c0160003301801c0305c11028058
  | 8, 1, 7 => 0x11601c0305c110280c0160000000705c250440a0300570000001c0305c1102822015c0001c0305cdc0440c0540580001901c0305c110280c07200001c8c00c110280c21c0580018b01c0305c110280c0160000400700c170440c0880580000700c170440a0323201600001c0305c200280c0140080000001c0305c111280c015c000640305c110280c1000580000700c390440a1840c01600001c0305c110280c54c0580000700c110280c21d8101600001c7000c170440a030058
  | 8, 1, 8 => 0x1c0305c1128005001c0001c03370110280c21c0580000001c0305c110284b015c0001c0305c390440c0540580000001c170440c0541c015c000600700c170440a0140080000700d1805c110301501600001c033a4170800a0300580001901c0305c110280c1020000004f0640700c170440c70000705c110280c3201c01600053c0700c170440a0300580000001c030280c10c87015c000600700c170440a21c058000cc01c030e4110280c01600001c03398170440a030058
  | 8, 1, 9 => 0x73a80305c11028a001600001c030440a030870153880000700c170440a031b301600001c0305cc10280c10c0580000305c110280c100058d600001c030e4110280c21c0580001801c033a4170440a01600001c0305c1102a340300580000001c110280c21c1c015c0001c03460110280c21c058000072c80305c110280c01600001c03408170440a088058000fa0100700c170280c01600001c038cc170440a03005800007314031e0110280c0160000640700c170440a3ec0c8
  | 8, 1, 10 => 0x700c170440a032240160003840700c170440c0140080000705c113040a0301c01600001c0305c1107c0a2800580000700c7705c110280c01600001cea00c171cc0a0300580000700c17170110280c01600001c030b8170280c10c058000078d80305c110280c01600001c03408170440a0300580000700c170440a37cc801600001c170440a0301c5800580000700c170440c054052f600002c0401c0305c0a0300580000700c110280c0888701600001c0305c110280c2c4058
  | 8, 1, 11 => 0x70b8170440a0301c01600000007314170440a3100570000700c170440c05639016000000073a8390440a0300570001801cf800c170440a01600000c170440a030c41000580023801c0305c110280c01600001c0305c11028a00148f80001901c0305c210440a0320000000305c11028a01000570001001c0305c0a030430160008dc0700c170440a0300580000700c110280c21c052f60000400700c170440c2b40580000700e150440a0308701600001c0305c110280c69c058
  | 8, 1, 12 => 0x1c033a4111840c015c0001cc500c170280c10c058000000101801c0305c0a015c003300700c170440a2800580001901c8c00c170440a0320000400705c110280c0700580000401c0305d500280c0160000000700c560440a0300570000001c0305cf70280c015c000400700c170440c2780580000000c170440a100da015c0001c0305c1102a3a0300580001001cea00c170440c0160000000700c170440a3d00570000001c0305c240280c015c0001c0319c170440a030058
  | 8, 1, 13 => 0x400305c1103040015c000640700c170440a7bc0c80001901c0305cdc0440a0320003840305c110280c1000580000700c110280c68c870160000400700c170441f030058000fa01c0305c110280c01600000c170440a2640c1000580000b01c0305c110282201600001c0305c110280c015a88000000640700c170280c10dc0001c037ec170440a0300580000700c170280c0544301600001c0305c110280c0144880000700c17008110280c0160000000700c170280c164057
  | 8, 1, 14 => 0x640705c110280c071c0001c0305e3b0440a0300580001901c03460170440a03200001c170440a030150700580001801c0305c11028a001600001c0305c0a37c0c10c0580004f0640700c170440a0320000001000c17044fb0300570000700c170440a2808701600001cea00c170440c0540580000001c030841102822015c0001cc505c110280c0700580014301c0305c110280c0160000400700c170440c0148f80000001c171700a0301c015c000000700c1103087014007
  | 8, 1, 15 => 0x1801c0305d130440a0160003301001c0305c110300580000700c170441f0301501600001c0305e3c0440a030058000073a8030440a030870160000000700c170440a2980570000001c0305c110290e015c000640401c0305c0a0300580000700cb505c0a030430160000000700c170800a0880570001901c0305c110280c4e20000400700c17044610300580000b01c0305c110280c0160000640700c170e4110280c80000700c170440a031ff01600001c03584170440a030058
  | 8, 2, 0 => 0x1901c0305c110280c2f600001cc500c170440a37c0580000001c0305c111900c015c0001c030441f0280c21c0580000700c171e0110280c01600001c0305c11030150148f8001160600700c170440a01600001c170440a0301c39c0580000705c11028df0301c01600001c0305d500440a0880580000000c170440c05440015c0001c033a4170440a2800580000001c0305c1102911015c0000c170440a030c81000580001901c0305c110280c08a0003080700c170440a030058
  | 8, 2, 1 => 0x1c030e41102822015c000400700c170440c0140080000700c170280c10c051ea00001c033c8170440a030058000078f40305c110280c0160000001801c0305c11028057000cc01c0305c110301501600001caa00c170280c10c058000100600700c170440c01600001c030440a030870148f80001001c0305c110308701600001c030b8170440c0140080000700e2f05c110280c016000000030440a03087100057000001980700c170440c015c0001cb505c110280c070058
  | 8, 2, 2 => 0x72a8170440a0301c0160000400700ce905c110300580000033003084110280c015c0000c17044c10280c1000580001901c0305c110282201600001cf800c170440a2800580000700e4005c110280c0160003300700c110280c21c0580021a0640700c170440a0320007981001c0305c11030058000078fc0305c110280c01600001c03408170800a0300580001901c0305d9e0440a0320008f80700c170440a0300580000700c1102861030870160005480700c170440a030058
  | 8, 2, 3 => 0x401c0305c0a030c401600001c0305d503700a0300580001901c0305c110280c01600001c0305c110280c7d00580000700c170440a0311b0160000001301c0305c11028057000000640700c170440c001c000000401c0305c0a280057000073140305c11030050020000600700c170440c054058000079040305c110280c0160000000700c170440a2840570001801c03408170440a01600001c0305c110301521c0580000705c110280c070051ea00001c030cc170440a030058
  | 8, 2, 4 => 0x1fd01c0305c110280c01600001c0305c110280c4000580001001cf800c170440c01600001c0305c11028ca0300580000001c0305c114d40c015c0700c170440a030052f47a90000700c17044df03005002000064073a80305c110280c80000700c17046420280c01600001c033a4170440c0540580000700c110280c21c050020000400305c110280c1000580000700c110280c21c056f60000600700c110280c21c058000077900305c110280c016000230031ec170440a030058
  | 8, 2, 5 => 0x305c110280c054400160003e81801c0305c11028058000000101001c0305c0c015c0001c0305c110280c016358000e100c170440a030052f60000100700c173540a0300580000001c032cc170280c015c003140305c110280c1000580001901c0305c1107c0a032000010e101c0305c0a0300580000401c0305c0a2640c0160000600700c17008110280580020a0640700c170440a03200001c032d4170440c014008001eb01c0305c110280c01600001c033a4110280c21c058
  | 8, 2, 6 => 0x305c11028df030400160000400700d4e05c110300580000b0600700c170440a01600001c0305c110280c0164680000700e4505c110280c0160000640700c170440a1840c80000700c170280c10c1c01600001cf800c170440c054058000079100305c110280c01600050c1801c0305c110280580000705c110280c070058320000640700c170440a0308f80000700c17364110280c01600002c0700c170800a030058000000640305c110280c101c0001c0390c170440a030058
  | 8, 2, 7 => 0x79200305c110280c01600001c8c05c110280c0147a8000032d4170440a0304001600001c0305c0a3ec0c10c058000000100700c1703015015c0001cf800c110280c21c0580000001c0305c11028a0015c0001c0391c170440a0300580000700c170440c0147a0020000400700c170440c2800580000401c0305c0a030c801600001c0305c0a03043100058000193300700c170440a03200001c0305d500440a4380580000401c170440a0301c01600001caa00c170440c014008
  | 8, 2, 8 => 0x705c11028fb0301c0160000641801c0305c110280c80001901c0305c110280c21e0000001001c0305c110880570000001c0305c11028da015c0001c170440a0301c1000580000700c170440a0324b01600001c0305c1102a4a0300580000700c170440a03249016000000071c00305c11028057000e101c0305c11028220160000000401c030280c21c0570000001c0305cd70280c015c000001801c0305c200280570001001c0305d130440c01600001c0305c113a00a030058
  | 8, 2, 9 => 0x401c0305cc10280c01600000c170440a030400147a80000700c17354110280c01600001c0305c110280c938058000079340305c110280c0160002a80305c110280c1000580000705c390440a030051ea0003840700c170440a030058001520600700c170440a0160004f00705c110280c0700580014f0400700c170440c0160000600700c17540110280580001901c0305c110280c0020000640700c170440a0310b80000700c170440a9302201600001c03408170440a280058
  | 8, 2, 10 => 0x1c90640700c170440a03200001c0344c110280c21c0580001901c0305c200280c0160000600700c3305c110280580000001c0305c111d80c015c000000700c17044220540570000700c17940110280c01600001c0305c210280c10c0580000700c170440a0324c0160000640700ce905c110280c80000700ce905c11028e201600001c0305d130440c0540580000793c0305c110280c01600001c030440a030a021c058000000400700c170440c015c0001c0305c110280c3d4058
  | 8, 2, 11 => 0x700c170440a0308b01600001c0305c110280c94c0580000001c031dc170440a015c000000700c170440c0540570000401c0305c110300500200001c17084110280c0700580000700c1714c110280c01600000cb505c290440a030058000079480305c110280c0160000101001c0305c0a030058000072300305c0a030430160000641801c0305c110280580001001c03408170440c0160000000700c170440c1e40570000700e5105c110280c0160000000700c110282221c057
  | 8, 2, 12 => 0x700c17046550280c0160000100700c170280c0540580000001c170280c10c1c015c0001c03408170440c0540580000700c17370110294d01600001c0305c11030400140080000401cc500c170280c01600002c0700c170440a280058000072c8030440a0308701600001c8c05c110280c070058000079500305c110280c01600001c0305c11028ca21c0580000001c030440a03087015c00064073e00305c110280c80000401c0305c0a0300536e00001c0305c110301c014008
  | 8, 2, 13 => 0x7460170440a0301c0160000400700c170440a0880580000001c0305c20028a0015c000100700c1a05c0a0300580000400c170440a0304001600001c03408110280c21c058000072e40305c110280c0160000000700c17008110280570000700c2e05c110282201600001c17370110280c0700580000700c110280c21cb10160000000305c110304034c0570000700c170440a030ec01600001c0305c110280c5800580000700c170e40a03043016000000190100700c170280c7
  | 8, 2, 14 => 0xb0400700c170440c01600001c170440a030220700580000305c110280c1025701600001e5600c170440a0300580000700c1754011028a00160000100700cb505c0a030058000073140305c111140c01600001c8c00c170440a0307a80000700c170280c10c052f60006180700c170440a0300580001901c0305c110280c28200000c170440a0301c1000580000705c110280c070054e200001c0305c11028c30147a80000705c390440a0301c0160000100700c17028df030058
  | 8, 2, 15 => 0x700c170440a0300536e0000600700c020440a030058000e101c0305c200280c01600001c0305c20028990300580000705c110280c070052f60000001901c0305c110282270000705c110280c8341c01600001c0305c210440c014008000073140305c11028220160000000700cb605c110300570001801c0305c11028c40160000640700c1744c110280c80001001c0305c110280c01600001c0305c1103015014488001df0100700c170280c0160009600700c170440a030058
  | 8, 3, 0 => 0x183840700c170440a0160000600700c170440a2640580000401c0305c0a030051ea00001c8c00c170440c014008000073140305c110280c01600002c0700c170440c0540580000001c0305c5c0280c015c00010072a80305c0a0300580000700c170440a4540c01600001c0305c11028df0153880010c01c0305c110280c01600001c03964170440a0300580000001c0305c11030050a9c0001c8c00c17044a8030058000000400700c170800c015c0001c03614170440a030058
  | 8, 3, 1 => 0x1c0305c2003015015c0001c03068170440a030058000072600305c110280c01600001c0305cdc0440c014008000072d417094110280c01600001c032d4170440a0880580000b01c030440a0308701600001c030440a0310921c058000000401801c0305c11015c000000700c17030430140070001001c0305d500440c016000000e501c0305c110280570001901c0305c11028a00160000001901c0305c110280c70000700c170440a37c220160000000700c170440a388057
  | 8, 3, 2 => 0x305c110280c100d301600001c032d4170440a0300580000001c0305c11028ef015c0001c0305c110280c014ee80000700c17638110280c01600001c0305c390440c014008000072300314c110280c0160000640700d0205c110280c80000001c170440c07005001c0001c03460170440c0140080000700c17090110300500200001c0305c1102a5a030058000073a80305c0a0304301600001c0305c11028a0400058001e201c0305c110280c01600001c0305c11028df030058
  | 8, 3, 3 => 0x700c170440a088051ea0000000305c0a030431000570000001c03398110280c015c0001c032d4171500a030058000073a8170440a0301c01600001caa00c170440a088058000190400700c170440c01600001c0305c1f0280c10c0580008c00c170440a0304001600077c0700c170440a030058000000600305c1102909015c00000e100c170440a030bd7000000600700c1704415015c000000700c200280c21c0570000700c1754011030150160000600700c170440a320058
  | 8, 3, 4 => 0x3460170440a0304001600001c0305c110280c0147a80000001c0305c1102900015c000000700c170440a328057000072a80305c110280c01600001c170441f0280c0700580000700c17028610304301600001c0305c203040a0300580000700c170440c014bd00200000c17370110280c1000580000700c110280c21d8901600001c03970170440a0300580025b01c0305c110280c01600001c0305c0a030430148f8000000600700c1102887015c0001c03540110280c21c058
  | 8, 3, 5 => 0x700c17530110280c01600001c030b8170800a0300580000001c0305c111300c015c000600700c17044c1028058001ee0100700c170280c01600000c170440a030400153880000700cb505c110280c23e0000640700c170440c0540580000705c110280c0700523e00001c0305c110280c0161880000001c8c05c110280c1e9c000000700d020440a0880570000305c390440a030400160003300700c170280c10c0580000700cb605c110280c016000000170440a0301c100057
  | 8, 3, 6 => 0x72a80305d500440c0160000600700c170280c10c058000073000305c110280c01600001c0305c0a0304321c0580000700c170440a0300597a0000640b01c0305c110280c80001901c0305c110280c4260003300705c110280c0700580000700c170440a030050aa0000640700c110280c21c0580001001c0305c200280c01600001c0305e5d0440a0300580000305c110280c088400160000400700c17364110300580000401c0305c0a0301c01600001c170440a1840c070058
  | 8, 3, 7 => 0x640700c170800a031c0001c170440a030870700580000700c170800a030150160000400700c170440c3100580000000c7b05c110280c015c0001cc500c170800a0300580000700c6205c110280c0160007f40700c110280c21c0580000700e6005c110280c0160000001001c0305c112800570000700c11028ca030870160000401801c0305c11028058000e101c0305c11028a001600002c0700c172140a0300580000700c1797c110280c01600001c0305c0a03043014008
  | 8, 3, 8 => 0x700c170440a0322a016000000190600700c170440a70001801c0305c110281501600001c0305c11028220700580001901c0305d500440a0320000000700c020440a0300570000001c0305c11030d3015c00060073140305c110280580000001c9805c110280c015c0001c0305c110280c0160c8000072a803158110280c01600001c170440a0301c014008000073a80305c11030050020000100700c170440a0880580001801c170440a0301c01600001c033a4170280c10c058
  | 8, 3, 9 => 0x1c030440a28087015c0001c0305c11028a09840580000700cb505c200280c01600001c0305c110300523c008001ee01c0305c110280c0160000d80700c170440c014008000103840700c170440c0160000000305c11030400140070000700c170440a0884001600001c0305c11028a094c0580001001c0305c112640c01600001c032d4170440a444058000073a4170440a0301c01600001c0305c20028df0300580000700c170441f030050020000000700c17044a0054057
  | 8, 3, 10 => 0x700ce905c111840c01600001c0305c560440a030058000cc01c0305c110300500200001c0305c110280c98c0580000401c8c00c170280c0160000600700cb505c110280580000013c0700c170440c015c003a80305c110280c1000580000700c170440a0325701600001c030440a030c421c058000073a8170e4110280c01600001e6200c170440a0300580001801c0305c11028df01600001c0305c11030159240580000700c170440a0301c0160003840700c1704476030058
  | 8, 3, 11 => 0x700c1102899030870160000000305c0a0304048c0570000700c170800a030051ea0006a40700c170440a030058000fc01c0305c110280c01600001caa00c1718c0a0300580000401c0305cdc0280c01600001caa00c170800a0300580000001c031e0110280c015c0000c170441f0280c100058000073e0170440a0301c01600001d2d00c170440a0880580001001c0305c11030c80160004f00700c170440a030058000000240700c170280c015c003840700c170440c054058
  | 8, 3, 12 => 0x700c1708411028220160000600700c170440c014008000000100705c0a0301c015c000001001c030440c21c0570000401c03460170280c01600001c0305c116280a0300580000700c170440c21c0500200000c170440a030400148f8000e101c030440a0308701600001c0305c11028c3030058
  | 9, 0, 0 => 0x1c0305c110286103005801c0305c110280c0148f80000305c110280c10005701c0305c1107c0a03005801cea00c170440a0300580000700c170440c01400701c0305c110280c014bd801c0305c110280c08805801c0305c110280c01538801c0305c390440a0300580000705c110280c07005701c03460170440a03005801c0305cdc0440a0300580000700c170280c10c05701c8c00c170440a03005801c0305c210440a030058
  | 9, 0, 1 => 0x1c0305d500440a0300580000700c170800a03005702c0700c170440a03005801c0305c110280c42405801c03408170440a0300580000700c170440a0300570000700c170440a08805701c0305d130440a03005801c0305c110280c2800580000401c0305c0a03005701cf800c170440a03005801c033a4170440a03005801c0305c110280c0140080600700c170440a03005801c0305c110280c21c0583300700c170440a030058
  | 9, 0, 2 => 0x1901c0305c110280c701c0305c110280c05405801cc500c170440a0300580400700c170440a03005801c030b8170440a03005801c0305c113040a0300580000700c110280c21c0570000700c170440c05405701c0305c110280c3200580001001c0305c110300573840700c170440a03005801c0305c110289903005801c0305c110280c3100580000700c170440a2800570640700c170440a0300580001801c0305c11028057
  | 9, 0, 3 => 0x1c0305c11028fb03005801c0305c110280c10005801c0305c110280c0700580100700c170440a03005801c0305c110280c0147a801caa00c170440a03005801c032d4170440a03005801c0305c11028df030058
  | 10, 0, 0 => 0x700c170440a030057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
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
  | 0, 0 => 0x3fffffffffc000000000e0e3e1f3fffc000003f00fc0ffffffffffc0000000000000000000ff03fe03fffffffffff00fcefff00000003fffc000003fffff0e001c1800000003fffc000e600ffff000000000000000000000000000e0e3e1f00000000000000000
  | 0, 1 => 0xffffffffffc00000000000ff03ffc0e0e000000000000003fff00000000000003fc00000003f00fc0e381c1b99cb33333332a80e6daffff00000003fffffffffffffff0000e0e3e1f3c3c3c3c3338f8e3d00000000003fffffffffff00fc0000e0e3e1f00000000000000000
  | 0, 2 => 0xfc0fffc00000003fffc03fff00f000e0e3e1f3ffffffffffff8ffdfff1f1c1e0c3c3c3c3ccc7071c21ffe3e7fffffffc0003fff19ff0e001c180003fffffffffc0e600f000e0e3e1f00003fffc00000000000ff03fe03fc03fc03c3f00fce000e0e3e1f3ffffffffff8f8e3d
  | 0, 3 => 0xfffffffffffc3c3c3c3338f8e3d000e0e3e1f3fffffffffff00fc0e001c18000000033330000e600f000fffffffc0003fffffc00000f000e0e3e1f3fc00000003f00fc000000000003fffc000003f00fc000000000003ffffffffffffffffe381c1b99cbfffffffffc0e6daf
  | 0, 4 => 0xe000000000000000000000e600003fe0e01e0c3c3fc3c0cf8f81cdfff000000000000000003fff000000ffe3fff3fc03fc03c3f00fcefff000000033330000003fffda0e001c18000000033330000e600f000000000000003fffc0000000000000000003fc00000003f00fc0
  | 0, 5 => 0x1ffe3e7fffc0000000003f19ff000000000003fffc000000000000fc0fffc00000000000000000000000ff03fe000003fffc03f0000efff00000003fffffffffc000000000e0e3e1f00000000000000000000000000000003fffc00000000fff1c180003fffffffc03ffffff
  | 0, 6 => 0x3f0003fffc0003fffc00000ff0000e0e3e1f3fffffffffc00000000000000003fffc000003f00fc0000e0e3e1f3fffc000000000000e3800000003fffc0000000e6da0fff1c1b99c80000000000000000e381c1800000003fffc000e600f00000000003c3c3c3c0038f8e3d
  | 0, 7 => 0xe00fcfbe1f3c3c3ffff338fee3f000000000000003c3c0000e000dfc01c1800000003fffc000e600ffff1f1c1e0ffffffffffffffffffff00000003fffc0000000e6da000000000003fffffffffff00fc0fc0000000000000000003fff000ffffffc00000000000000000000
  | 0, 8 => 0x381c33000000000000d801ffe3e7fffffffccccffff19ff0000000381c3c3c30302238f8e3dfc01c18000000033330000e600ffff00fc01fc03fc03fc3c0ff031000e0e000000003c3c0038f800d000e0e3e1f3c3c3c3c3300e0c2dffffffffffc0000000003ffffff
  | 0, 9 => 0xe0e3e1f3fffffffffffffffffff0000000000000000000e6000000000000033333fffea8000000000e0e3e1f00003c3c0038f800d1c7e3e466340000000003f19250000e0e00003c3c3c3c0038f8e3de071c186634cccf3331540e625ffff1f1c1e0c0000000000000000
  | 0, 10 => 0x3f00000fc0e0e000000003c3c003fff00d00000000003ffc0000003ff8ff0000ff03fe000003fc0003f0000efc0fffc00000000000003fff000000ff03fe03fc00000003f00fc0fff000000000003fffffc00000fe001c1800000003fffc000e600f
  | 0, 11 => 0xe381c18000000033330000e600ffff1c18000000033330000e600ffff1c1800000003fffc000e600f000fffffffffc03fffffff00fcf0001c0000000003fffc000e000f03f0003fffc0003fffc03fff00ffff00fc01fc00000000000ff031000ff03fe03fc03ffffc3f00fce
  | 0, 12 => 0xfff00000003fffc000000000000fff1f1c1e0ffffffffffc7071c2000fffffffffffffffffc000fff000e0e3e1f3c003c00303800e0c000e003e003fc03c00303f00fccfc000000003c3c0000003fffe30000e0e000000003c3c0038f800d000e0e3e1f3ffc3c3c333f00fc0
  | 0, 13 => 0xfffe0e3e1f3fffc000003fffff0ffffffffffc0000000000000000000e0e3e1f00003fffc038f800de381c1b99c80000000000000000ffffffffffffffc0003ffffffff000000000000000000000000000000e0e3e1f3fc03c00303f00fcc1c7e3e4663733333332abf19250
  | 0, 14 => 0xe381c1b99cb3333fffea80e6daf000e0e3e1f3c3c3c3c330000000fff1f1c1e0c03fffffffc0ff03f1ffe3e7fffffffccccffff19ff0000ff000003fc03fc0003f00fce000ff03fe033003300280000d8e0001f1c1e0fc3c03c3ccf8f8e32e381c1b99cbffff3332a80e6daf
  | 0, 15 => 0xfff1c1b99cb33333332a80e6daf000fffffffffffc00000000000f000ff03fe000003fc000000000ee381c1b99c8cccccccd57f1925000000000003fffc000000000000fff000000000000000000000000000e0e3e1f303030302200e0c2dfc01c1800000003333003fff00f
  | 1, 0 => 0x3f0003fffffffc0003fc000ff0000e0e3e1f3fc00000003f00fc000000000003fc03fc03c3f00fc0e381c1b99cbfffc0000000e6da0000e0e3e1f3fc03fc03c3f00fc0ffffffffffc0000000003fff0000001c039803fc03300283f00fcee001c18000333333332a80e600f
  | 1, 1 => 0xfc0fffc00000000000000000000e001c1800000003fffc000e6000fc0fffc0003fffc0003fc000ff0ffffffffffffffc000003fffff0fff0000000333300000000e6da0000e0e3e1f03c3c3c3ccc7071c2e00000000000003c3c0000e600de001c1800000003fffc0000000e
  | 1, 2 => 0x381c3c3c3c3c3338f8e3de001c18000000000000000e6000000ff03fe03fc03fc03c0000d8e0001c039803fc03fc03c3f00fce03ffffc0003fffffffc00000fff000e0e3e1f00003c3c0000e000d000e0e3e1f3c3c3ffff338f8e3dfff1f1c1e0fc3c3c3c3307071c2
  | 1, 3 => 0xfc00003fffc00000003fffff000fff1f1c1e0c00000000007071c20001c000003fc03fc0003f00fce000000000000000000003ffffff0001c0398033003300280000d8e000000381c303030302200e0c2d00000000003c3c00000038f8e30fff00000003fffc000003fffff0
  | 1, 4 => 0xfffffffffffc000003fffff0e381c18000333333330000e6dafe001c1800000003fffc000e600fffffffffffc0003fffc000e600fe001c18000000000000000000000000000000333333332a8000000e381c1b99cb33300000000e6da01c7e3e46634cccccccd57f19250
  | 1, 5 => 0xe381c1b99cbf3f3f3f3b80e6dafe38fcfbf9fbffffffffff8fefbf000000381c333333332a80e0c2dfff0000000003fc0000000ff030e38e3e466373330cccd540e6da0fffe0e3e1f3ffffc3c333fffffde00000000000003fffc000e600d000e0e3e1f3c3c00000038f8e30
  | 1, 6 => 0xe001c18000000033330000e600f000e0e3e1f3c3c3ffff338f8e3dffffffffffc0003fffc03fff00f000e0e3e1f3ffffffffffffffff000ff03fe03fc03ffffc3f00fcefff0003fffffffc0003fffffff003f00000003fffc000000000ff0000e0e3e1f3c3c3c3c3338f8e3d
  | 1, 7 => 0x1c1b99cb30033332a8000d8f00000000003fffffffffc00000f000000000000000000000000000fff1f1c1e0c3030303088006182e3f1c1bfffffffffffffc0e6fff1c0e3e400000000000003f19000fffe0e00003ffffc3c003fffffdfff00fc01fc03300330280e6021
  | 1, 8 => 0xe00ff1800000003fffc03fe600fe001c1b9803fffffffffc0e6d8ffff1c1b99cbffff3332abffffffe380000000333300000000e6da0fff1c1b99cb33333332a80e6daf000000381c3fffffffffc0e0c2de38fcfbf9fbf3f3f3f3bb8fefbf000ff03fe03fffffc03c3f00fce
  | 1, 9 => 0x1c0e3e46600cc00cccd43f19240000e0e3e1f3c3c3c3c333ffffff000e0e3e1f3ffffc3c3338f8e3dfc0fffc0003fffffffffffff00fe381c1b99cbfffffffffc0e6da0e3f1c1bffffffff3333fc0e6fff000000381c333333332a80e6daf000000381c303030302200e0c2d
  | 1, 10 => 0xff03fe03fc03fc03c3f00fce000000000000000000003f00fc0000ff0000000003fffc03f0000e000e0e000000003fffc03fff00f000e0e3e1f000000000038f8e3d000ffe7fe37fc03fccfd7f00fce000e0e3e1f3ffffc3c333ff8ffde001c18000000033330000e600f
  | 1, 11 => 0xfffffffffff33333332a80e6daf000fffffffffc03fc03c3f00fce000fffffffffffffffffff00fcfffffffffffffc03fc03c3f00fce000ff03fe000000000000000000e381c1b99c800000000000e6daf000e0e000000003fffc038f800d000fffffe03fc03ffffc3f00fcf
  | 1, 12 => 0xe0e3e1f00003c3c33000000dffffffc00000003fffc03fff00f1c7e3e46637fffffffffff19250000ffe3fff3fc03fc03c3f00fce03f0003fffffffffffffc000fffe001c1b81c303033332200e6c2fffffffffffffffffffffc000000000e0e3e1f00000000000000000
  | 1, 13 => 0xe38000381c333330302200e6dad000ffe3fff00000000000000000e3f1c1bffff33333332a80e6daf03ffffffffffffffffffc000fff000ffe3fff00000000000000000ffffffc0003fffffffc03fffffffc0ffffe1f3c3c3ffff33fffe3f000ffffffffc3c3ffffff8f8e3f
  | 1, 14 => 0xff03fe03ff33ff33ebf00fcefc0fffc00000003c3c003fff00d00000000003fffc0003fc000ff0e001c1b980330033332800e6d8f000e0e3e1f3c3c3c3c333800e0cfc0fffc00000003fffc03fff00f000ff03fe03fc3ffc3fcff00fce0001c0399c3ffc3ffc3f00e0daf
  | 1, 15 => 0x1c7e0e06030ccccc0c113f19250ffffffc1e0c0003fffc03fff00ffff0000000000000000000ff030e3800000003fffffffffc0e6da000000000003c3c3c3c330000000e38ff1bffcbfffffffffffe6fef0001c03980333333332a8000d8efffff03fe03fffffc03c3fffffe
  | 2, 0 => 0x3fe03fc000003c3f00fc0e001c18000333333332a80e6daffff00fc01fc003c003c0c0ff031e001c1800000003fffc03fff00ffc0e0e000000003fffc03fff00dff8ffff99cb3333fffeabfffdaf000ff03fe03fffc000003f00fc01c0e3e400000000cccc03f19000
  | 2, 1 => 0xe0e3e1f333333332a80e0c2d0001c0399c333033302a00e0daffff00fc01fc03fc0000000ff030e381c1b99cbffffffffffffffff0000000000333333332a80e6daffff00000003fc00000003ffffc00000000000333333332a8000000fff1f1c1e0c0000000000000000
  | 2, 2 => 0xe3f1c1b99cbffff3332a80e6ffffff1c1b99cbffffffffffffffffe381c1b99cb33333332a80e6daf000e0e3e1f3ffffc3c333fffffde38ff1bffcbff33ff33ebfe6feffff1f1c1e0c3c003c00c07001c2e381c1b99c800033330000e600fffffffffffc0003fffffc0ff03f
  | 2, 3 => 0x1c7e3e466340000cccc03f190001c0e3e40000cccccccd57f19000fffe0e3e1f0000000000000000000000000003ffc0000003f00fc0000e3e466340000cccd54000000000e0e3e1f3fffffffffc0e0c2dfff1c1b99cbfffffffffc0e6daffc0fffffe03fc03ffffc3ffffcf
  | 2, 4 => 0xe3e46634cccccccd57f19250fc0ff1800000003ff3003fff00ffff00000003fffc000003f00fc0000e0e3e1f3c3c3ffffff8f8e3f000ff03fe000000000003f00fce0001c0399c333333332a80e0daffff1c1b99c80000000000000000000ff000003fffffffc03f00fce
  | 2, 5 => 0x1c0399c3fffffffffc0e0daf000ffe000000003fffc03ff800ffff1c180003ffff333003ffffffffffffffffc0000000003fffff0e381c1b99cbfffffffffc000d8ee381c1b99cbfc03fc03c0000d8efff0000000003fc03fc3c0ff030fff00e001f003fc03c0300ff031
  | 2, 6 => 0x1c0e3e40003fffffffffff19000000e0e3e1f3c3c3ffff33fffe3f000e0e3e1f3f3f3f3f3bb8f8e3de381c1b99cbffff3333fc0e6ffffff1c1b99cb33ff3332a80ffdbffff1f1f9fcf33333332a80e6daffff00fc01fc03fc03fc3c0ff031fff001c000c03fc03fc3c0ff031
  | 2, 7 => 0x1c7e3e46634cccccccd57f1925000000000003fc03fffc03f00fc0000fffffffc0003fffffc00000f000fffffffffffffffffc00000f000000000000003fffffc000000e38000381c333333332a80e6dad00000000000cccccccd57f19250e381c1b99c80000000000000000
  | 2, 8 => 0xfff00fc01fc000003fc3c0ff031ffffffffffffffffffffff00fce000e003e003fc00000003f00fc0000ff1bffcbfc03ff33ebf00fcfff8ffff99cbfffffffffffffdaf03f0003fffffffc0003fc000ff0000e003e003ffffc3c333f00fcc0001f1c1e0c00003c3ccc000002
  | 2, 9 => 0xfffe0e3e1f3fffffffffffffffd00000000003fffc0000038f8e30e381c1b99cb3003300280000d8efc0000000000003fffc03fff000fc000000003ffc0000003fffff0fff1f1c00003c3c3c3c007071c2e381c180003fffffffc000e6daf000ff03fe03fccffccfd7f00fce
  | 2, 10 => 0xfffffffc0003fffffc00000ffc0fffffe03ffffffffffffffcf000e0e3e1f3ffffffffff8f8e30fc0e0e3e1f3c3c3c3c333fffe3d000000000003c3c3c3ccc7071c2ffffffffffffffffffffc0e6dafe001c18000000033330000e600f000ffe3fff3ffc3ffc3f3ff8fff
  | 2, 11 => 0xe0e00003ffffffffff8f8e3de001c1b81c333333332a80e6c2f00000000003fc00000003f00fc0000ff03fe03fffffffffff00fcefff0003fffffffc0003fc000ff0000000000033333fffea8000000000fffc00000003fffc03fff00f000e0e3e1f00000000000000000
  | 2, 12 => 0xe381c180003fffffffffc0e6daf000e003e003fc03fc03c3f00fccfff00000003fffc000003fff000fc0fffc66340003fffd57fff00f000e0e3e1f3ffffc3c3ff8f8ffde381c1bf9fbf3f33333b80e6fbffc0fffffffc0003fffffffff00f000fffc00000003fffc0000000f
  | 2, 13 => 0xe0e3e1f3ffffffffff800e0c000fffffffc0003fffc0000000ffff1f1c1e0ffffffffffc000000e381c1b99cb3333fffffc0e6daf000e0e3ffffc3c3c3c3ff8f8e3dffffffc00000003fffc03fff00ffc0fffc00000003333003fff00f000000000000000000003ffffff
  | 2, 14 => 0xe001c18000000000000000e600f0001c039803ffff3332abf00fcee001c18000000000000000e6000000e0e3e1f3ffffffffff8f8e3de381c1bffff33333333fc0e6daffff00fc000003fc03fc000ff031fff00fc01fc000003fc000ff00103f000399cbfffc0002a8000ff0
  | 2, 15 => 0xe381c1b99c80003fffc000e600ffc0fcf800000003f3f003fff00ffff1f1c1e0c00003c3c00707002fff1c1818083c3c3030887071c2fff1f1c1e0c3c3c0000cc7071c2fff1f1c1e0c00003c3ccc7071c2ff81c1b99cb33333332abfffdaffff1f1c1e0c3c3c0000007071c0
  | 3, 0 => 0xe38000381c3fffffffffc0e6dadfff00000003ffffffffffffffff00000000003fffc000003fffff003f0003fffffffc0003fc000ff0000e0e3e1f3ffffffffff8f800d00000000003fffc000003ff8ff000000000003fffc0003fc000000fff1c1b99cbffff3332a80e6daf
  | 3, 1 => 0xff03fe03fffffc03fff00ffe000ff03fe03ffc3ffc3f3f00fceff81c1b99cb33333332a80e6daf000ff03fffffc03fc03fff00fce03f0003ffffffffffffffffffff03fe0e3ffffffffc3c3ff8f8ffd0000003e1f3c3c0000330000e30fc7fffc66340003fffc03fff25f
  | 3, 2 => 0xe001c1b980333333332a80e6d8f038000399cbfffc0003fc000da0fc7fffc66340003fffc03fff00fe001c1b81c3fffffffffc0e6c2fe381c1b99cbffff3333fc0e6daffff00000003fffc0003fffffff0e00fcf800000003fffc038fe00fe3f1c1b99ff33ff3332bc0e6dbf
  | 3, 3 => 0xffe3fff3fffffffffff00fce000000000000003fffc03fff00f1c0e3e400000003fffc03f19000000fffffffffc03fc03c3f00fcfe001c1b81c3c3c3ffff300e6c2ffc0fffc00000003fffffffff00ffc0ffe000000003ffc003fff00fe381c1b99cbfffffffffc0e6daf
  | 3, 4 => 0x3f00001e0c3c3c0000cc0001c0fff1f1c1e0fffffffffffffffffffffffffffc0000000003fff00f000e0e3e1f00000000000000000ffffffffffffffc0003fc000ff0000e0e3e1f3f3f3f3f3bb8fefbf000ff03fe03fccffccfd7f19fde00000000003fc03fc03c3f00fce
  | 3, 5 => 0xff8000000033330000003fffda0e001c180003ffff3330000e600ffc0fffc00000003fffc00000000fff00fc01fc03fc00003c0ff031e38000381c3ffffc3c3300e6dad000000381c3ffff3332ab8f8e3dfffffffffffffffffffff8f8e3dffffffc00000000000000000000
  | 3, 6 => 0xe3e7e7f7c3c3cfcf778f8e3dfff1f1c1e0c0000000003ffffff000ff03fe0333333332a8000d8ee381c1b99cb33333332a8000d8e0000003fffc00000003fc000000e381c1b99cb3333fffffc0e6daf000ff03fe03fc03fffffff00fce000e0e3e1f3ffffc3c3ff8f8e3d
  | 3, 7 => 0x1c1b99c800033332a800000ffc01c1800000000000003fff00003f0003fffc0000000000000000000e0e3e1f3cfcfcfcf778f8e3d000e0e3e1f3cfcfcfcf77ff9e7d1c0e3e46030c0c0cccd13f19210000e0e00003fffffffc038f8e3d1c7e3e46634cc00cc0143f00240
  | 3, 8 => 0xe001c1b9803fc03ffffc00e6d8ffc0fffc00000003fffffffff00f000e0e3e1f00003c3c33000000de00ff1bfe03fc03ffffc3fe6fcf00000000003fffffffffc000ff0fc0fffc00000003fc0003fff00e000e0e3e1f3c3ffc3ff3f8ffe3de38ffffffff3333fffffc0e6daf
  | 3, 9 => 0xe0e3e1f3fffc0000038f8e3000000000003fc00000003f00fc000000000003ffc3c3c333f00fc0000e0e3e1f3c3c0000330000e30fc0000000000003030003fff00de381c1b99cb3f3f3f3eec0e6daffc0fffc0003ffffffffffffffff000000381c3c3c3c3c3300e0c2d
  | 3, 10 => 0xfff00000003fffc0003fffffff01c7e3e46634cccc000157f19250ffffffffffc0003fffc000000001c7e3e466340000cccd57f19250fc0fffc1e0c0003fffccffff00f000e0e3e1f3fc03fc03c3800e0c000000000000000000000000000000000381c3ffffffffff8f8e3d
  | 3, 11 => 0xffe3fff3ffffffffffff8fff000e003e003c3c3c3c333800e0c000ff03fe03fffffc03fff00fcee3f1c1b9fcf3f3f3332ec0e6def0000003fffffffc0003fc000ff0fc0ff0000000003fc0003fff00efff00000003c3c0000003fffe30fc01c1800000003fffc03fff00f
  | 3, 12 => 0xfc0fffc00000003fffc03fff000fc0ffffe1f3fffffffffffffe3ffc0fffc00000003fffc000e600fffffffc0003fffc000003fffff0e381c1b99cbfffffffffc0e600f000ffffffffffffffffffffffff00000000003fc00000003f00fc003f0003fffffffc000000000ff0
  | 3, 13 => 0x3c3c3c3c3338f8e3dfffff03fe03fffffffffffffffe000ff03fe03fc03fffffff00fcfe001c1b99c800033332a80e600fffffffc0003ffffffffffffffff000e3e06630ccc0ccc153f18250fc0fffc00000003fffc03f0000efff1f1c1e0c3c3c3c3ccc000000
  | 3, 14 => 0x3fffffc00000fe381c1b99cb33ff33febc0ffdbffc01c18000000033330000e600f03f0003fffc0000000000000ff0e000000000000030300000e600dfff1c1f99cf333f333eac0e7daf03f0003e1f3fffc000330000ff0000ff03fff3ffc3fc03f3f00ffe
  | 3, 15 => 0x700006634cccc00015400025003fe3e7fffffffccccffc000ff003f0003fffffffffffffc000ff003f1f1ffffffffc3c3ffc000ff2fffffffffff3333fffeabfffdaf000ff0000000003fc0003f0000efff1f1c1e0c3c3c3c3ccc7071c200000000003fc00000003f00fc0
  | 4, 0 => 0xfffffffc000000000000000f1c7e3e46634cccc000003f192501c7e3e40000cccccccc03f19250e3f1c1bffff33333332a80e6fff038000399cb33300002a8000da0fff001801c803fc0330280ff031000ffe3fff3fc03ffc3f3f00fcffff1f1c1e0c0000000000000000
  | 4, 1 => 0xff1ffe0ffc03fc3fcff00fce000e0e3e1f3c3c3ffffff8f8e3dffffffffffc0003fffffc00000f000fffffffc0000000000000000fff00000003fffffffffc0ff03000000000003ffffffffffffffff00000000003fffffffffc000000e381f1f9fcf33333f3eec0e6daf
  | 4, 2 => 0xfc0fffc0003c3c3ffff33fff00fff8ffff99c8000000000000000003fff03fffffffffc03fff00ffefc0ffffe1f00000000000000000fffffffe1f3ffffffff33fffffffffffffffffc3c3c3c330000000fc0fffffff3ffc3fffff3fffffffff00000003c3c00000038f8e30
  | 4, 3 => 0xfc0000000000000000000000000fffffffffffffff3332abffffffffffffffffff3f3f3f3bb8fefbffffe0e3e1f3c3c3c3c3338f8e3dfc000000003fffffffffffff000000ff03fe03ffffffffffffffff03f000001fc03fc00003c0000301c7e3e466340000000000000000
  | 4, 4 => 0xff8fffff9fbf3f3ffffbbffffbffffe0e3e1f00000000000000000fc0fffc000000033330000e600ffff000000000000000003fffff000000fc01fc000003fc3c0000010000000000003fc03fc3c0ff031000ff03fe03ffc3fc03c3ff8ffefffffff99cbfffffffeabffffff
  | 4, 5 => 0xfc0ffffe1f00003fffc03fff00ffc0ff03fe03fc03fc03c3ffffcefffffffffffff33ff33ebfe6fefffffffffffffffc000000000000fff00000003fc00000003f00fc0fff000000003c3c0000007071c0fc000000003fffc000003fff000fff00000003fffffffc03fffff0
  | 4, 6 => 0xfc0fffc0003fffffffffc000000fffffe3fff3ffffffc3f3ffffffffffffffffc0000000000000000fc0fffc00000003c3c0038f800dfc0ffff81c30303fffe23fffc2ffff001c000c003c003c0c007000ffffffffffffffffffffffff00fe38fffbfffbfff3fff3fbffefff
  | 4, 7 => 0xfffff1bffcbffffff33ebffffff000e0e00003ffffffffff8f800dfffffffffffffffc3c333fffffdfffffffffffffc3ffc3f3ff8fff000ffe3fe03fc03ffc3c3ff8fcffffffffffffc3c00000038f8e30000000000003c3c3c3ccc000000e381c1b99cbfffffffffc000000
  | 4, 8 => 0xfc0fffc0003c3c3fffc03fffe3ffc0fffffe000000000000000000ff8ffff99c80003fffc03fff00ffff1c1b99cbfffc000003fffff0fffffffffffc3c3ffff33fffe3ffc0ffffe1f3c3c3c3c3338f8e3dfff00000003ffff3332abfffff0fc000000003fc00000003ffffc0
  | 4, 9 => 0xfff000381c3ffff030223fffffdfffffffffff03030302200e0c2dfff00000003ffffc3c333fffff0ffffffffffc00033330000e600ffffffffffff33333332a8000000ffffffffffc0003c3c0038f800dfc01f1c000000003c3c00707002ffffffffe03ffffffffc3ffffff
  | 4, 10 => 0xfc0fffc00000000000003fff00fffffcfbf9fbfffff3f3bbfffffffc0fffc00000003fc0003f0000effffffffffffffffc03c3fffffe1c700000000cccc000003f19250fc0fffc0003fffffffc03fff00ffc0fffc00033333fffeabfff00ffc0fffffe03fc03fc03c3f00fce
  | 4, 11 => 0xfffff03fe03fc03fc03c3f00fcefffff03fe000000000000000000000ffe000000003ffc003ff800fff8fffc00033333fffc03fffdaf00000000003ffffffffff8f8e30ff8ffff99cb33333332a80e6dafffffffffffffc03ffffc3ffffcfffffffffffffffffffffffffff0
  | 4, 12 => 0xfffffffffff33300000000e6da0ffffffffffffffffffc03ffffff00000000000cccccccd54000000ff8ffffffcbff33ffffebffffef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9249296552ffffffffffd24d000fffedebebf3ffffd7d733ffffffffffffffffeaaaaaaabfe490b79db6ff97ff2ffffffffffff6ffcefff49412a93fffd555403fffff6f00bebc80415557fffc01bef48ffffdbd77fbeaaaaaaabfe490b70249e4ebe1f28282828332090a39
  | 0, 1 => 0x249246880d00000000000090039fc0ede880415557d7d403fff48f6db49412a93fe81540003fb2ff6e383c3b99cb33333332a89e6daffffdbd77fbffffffffffffffff6249e4ebe1f3c3c3c3c3338f8e3ddb6db977f2ffffffffffff6ffc6ffffffffffeaaaaaaabfe490b79
  | 0, 2 => 0xfc0fffc80415557fffc03fff48ffffffffffffffffffffffffffffdb61b141e0c3c3c3c3ccc7071c20ff41437fbeaaa80003fe410b70f24bebed56ffffffffffdbef48fb49f6ffe1f3d7d7ffff332dda39492ff03fe03fc03fc03c3f22fceb6df6fff5ffffffffffffafde3d
  | 0, 3 => 0xfffffffffffebebebebffcf8f7dffffffffffffffffffffffffffff003c3880415557777401bef48f000b6bed56c0002aaabfc0000096dbedebebf3fe83d68333fb2fffdb649012a03fffd555403f6ffc6000000000015555555401b6f486f3cbebfddeffffffffffdbefdaf
  | 0, 4 => 0xf00080000015555555401bef486276e4e89e4d696bc3c0cf8f854dfff49412a93fffd555403fffff66dbffebfff3fe83fe83f3fb2ffffff49412a93fffd555403fffff6e003c38804111133330009e648f900929400015557fffc0124d00049249012a03fc01540003f22fc6
  | 0, 5 => 0xdb41412a900000000002410b7092400000003fffd55540124d000fe4fffed56eaaaaaaabfe490009db6ff97ff2ffffffffffff6ffcefffdbd77fbfffffffffff6ddb70b6df6fff5feaaaaaaabfe090a399249296552ffffffffffd24d000ffffffdaad3fffffffc03ffffff
  | 0, 6 => 0x91b92952a915557fffc0124db70b6df6fff5ffffffffffff2dda39fff49412a93fffd555403fffff6b6de4ebe1f3ffffd7d7332dda39f3c08010883fffd555401befda6ffffffffffeaaaaaaabfe490b79f3cbebd88c3fffffffc01befdaf249e4e9a0d3c3c3c3c0038f8e3d
  | 0, 7 => 0xf49feffe1f3d7d7ffff33bffebf200a4a880414143c3c0018e840dfc0fffc80415557fffc03fff48fdb61b141e0d7d7d7d7ccdf6f5c6fff49412a93fffd555403fffff6fffdbd77fbffffffffffffffff6fc0494000015555555403fff486ffffffffffeaaaaaaabfe490b79
  | 0, 8 => 0x6182c2b89c332031202209a2daf0ffc3c77fbeaaa8888bfe410b70249646ba1d3c3c34342238f8e3dfc07d7880415557777403fff48fb6d00fc01fc03fc03fc3c0dd031249e4e9a0d3c3c3c3c0038f8e3d249e4ebe1f3c3c3c3c3338f8e3d6db6d69aad00000000002db2fff
  | 0, 9 => 0x249e4ebe1f3d7d7d7d733bffebffff49412a93fffd555403fffff69249296552ffffffffffd24d000249e4ebe1f3c3c3c3c3338f8e3d0c3414022100000000002410250249e4e9a0d3c3c3c3c0038f8e3de073c38e675999b3331549e66dfdb61b141e0c28282828cc400140
  | 0, 10 => 0x49249012a03fc01540003f22fc6fc0ede880415557d7d403fff48f6db49412a93ffc1554003ffaff6492ff03fe03fc03fc03c3f22fcefc0fffc80415557fffc03fff48f492ff03fe03fc03fc03c3f22fcefff49412a92aaa8000002490b70f24bebed56ffffffffffdbef48f
  | 0, 11 => 0xe383c3988c333333330009e6daffff7d79aad3bbbb333002df6fffffffffdaad3fffffffc03ffffff492ffbfff6ffc03feabfff22fcff00bebc80415557fffc01bef48f03f00037fbffffd5557fdb6fff6249006800d00000000000090031db6ff97ff2ffffffffffff6ffce
  | 0, 12 => 0xfff49412a93fffd5554036ddb70db69b965f2ffffffffffd74f1c2000b6bed56c0002aaabfc000009249e4ebe1f3c283c283338b0e3d492ed03ea03fc03d40303f22fcefc949412093d7d5555403fffeb6240e4e880414143c3c0038f840d6dbedebebf3ffc3d7c333ffafff
  | 0, 13 => 0xfffedebebf3ffffd7d733fffffffffffffffffffffffffff6ddb79b6df6fff5ffffffffffffafde3df3cbebfddeeaaaaaaabfc0809296db6d69aad00000000002db2fff9249296552ffffffffffd24d0006dbedebebf3fe83d68333fb2fff8e35152331b33333332aa454250
  | 0, 14 => 0xf38bebf99cb7777fffea9befdaf249e4ebe1f3c3c3c3c3330d8a399241214140c017c297ccc04d0001ffc3c77fbeeeeccccfff619b70492ff01aa03fc03fc0003f22fce492ff03fe03b803b803c2d22fce2495255349fc3c16968cf8f8e34f3c3c3b99cbffff7776a9befdaf
  | 0, 15 => 0xfffffffffffbbbbbbbbfedf6fff92424288043fffd55540124d009492ff03fe03fc03fc03c3f22fcee383c3b99ca66666666a92899299249296552ffffffffffd24d000fff49412a92aaa8000002490b70249e4ebe1f383838383328f0e3dfc07d7880415557777403fff48f
  | 1, 0 => 0x3f00037fbeaaa80003fc000b70ffffffffffffeabfeabfffb2fff492db037e03fc03fc03c3f22fc6f3cbebfddeffffffffffdbefdaf6dbffebfff3fe83fe83f3fb2ffffffffffffffffffffffffffffff4927d03ba03fc03740283f22fcee203c3a914b33333332a89e648f
  | 1, 1 => 0xfc0fffc80400002aaa802490009f00bebc80415557fffc01bef48ffc0fffc80400002aaa802490009ffffffffffffffffffffffffffffff49412a93bbb9111002df6ff6249e4ebe1f29696969732397abbf00aca880415557d7d401bef48ff00bebc80415557fffc01bef48f
  | 1, 2 => 0x249e4ebe1f3c3c3c3c3338f8e3df00bebc80415557fffc01bef48f492ff03fe03fc03fc03c3f22fce492ff03fe03fc03fc03c3f22fce03fb6bdaad2aaaaaaa800000b79249e4ebe1f3c3c3c3c3338f8e3db6df6fff5ffffffffffffafde3d49289824b23c3c3c3c33154a1c2
  | 1, 3 => 0xfc04942552d55555557fffff48649209000a0000000000005021c2492ff01aa03fc03fc0003f22fce9249296552eaaaaaaabfc9224864927d03ba03b803300282d22fce249646ba1d383830302228f0e3d24940412093c3c14140038f8e34fffdbd77fbffffffffffffffff6
  | 1, 4 => 0xb6bed56d5557fffffdb6f48fe383c3988c333333330009e6dafe003c3880415557777401bef48fffffffffffffffffffffffffffff00bebc80400002aaa8000800099249296552fbbbbbbbbfc044000e383c3b99cb33333332a89e6daf1c7c3c46634cccccccd57619250
  | 1, 5 => 0xe38bcbbd9ebf3f3f3f3b99eedaff7dfefffdffffffffffffbfffbfa28343b91cb33333332a88e4c2db6d0040009003fc0154000dd030e388a854ca733319999549e6da6fffedebebf3ffffd7d733fffffff00bebc80415557fffc01bef48f249e4ebe1f3c3c3c3c3338f8e3d
  | 1, 6 => 0xf00bebc80411113bbb8009e648fb49f6ffe1f3d7d7ffff33afde3dfffffffffffffffffffffffffffb6df6fff5ffffffffffffbffebfd92ff97fe03fd57ffffc3f6ffcefff49437fbffffd5557fffffff603f00012a92aaa8000000000b70b6df6fff5ffebebebebff8f8e3d
  | 1, 7 => 0x4103c3b994b30033222a8922d8f9249296552ffffffffffd24d0009249296552eaaaaaaabfc000000db61b141e0c38383838cc5061c2f3fbebffffffffffffffdbeffff0c0414000000000000002410000fffede9aad3ffffd7d403ffffffb6d00fc01fc03b803b83c0d4031
  | 1, 8 => 0xf80ffbc80415557fffc03fef48ff34bebfdd6ffffffffffdbefd8ffff7d7bbbdbffff7776abffffffe380801088333311110009e6da6fff7d7bbbdbbbbb3332aadf6fffb2cb6bfd5effffffffffdaedc2de79fcfbf9fbf3f3f3f3bb9fefbfdb6ff03fe03fffffd57c3f6ffce
  | 1, 9 => 0x1c2c3c46600cc44cccd43619240249e4ebe1f3c3c3c3c3339faebfb6de4ebe1f3ffffd7d733afde3dfe4fffed56ffffffffffffff48ff3cbebfddeffffffffffdbefdafe3f3c3bffffbbbb3333fc9e6fff208242b81c313131312209e6caf208242b81c303030302208e0c2d
  | 1, 10 => 0xdb6ff97ff2ffeabfeabfff22fce49249012a000000000002d22fc6d80ff9480015557fffc03f6f48e240e4e880415557d7d403bff48f2496469a0d000000000028b0e3d492ff87fe27fc03fc8bd7f22fcefffedebebf3ffffd7d733fffffff24bebed56fbbbbbbbbfc9e648f
  | 1, 11 => 0xfffffffffffbbbbbbbbfedf6fff492ffbfff6ffc03feabfff22fcfdb6ffbfff6ffffffffffff6ffcfffffffffffffeabfeabfffb2fffdb6ff97ff2eaaaaaaabfe400b486182c2988c000000000009a2dafb40f6fc80415557fffc03afd40d492ffbffe43fc03feabc3f22fcf
  | 1, 12 => 0xa4aac1600002828330000009ffffffdaad3fffffffc03ffffff9e7d3d6773fffffffffff65d250ffffffffffffeabfeabfffb2fff03f00037fbeaaa80003fc000b70e083c3b81c313133332209e6caffffffffffffffffffffff6ddb792496469a0d00000000002090a39
  | 1, 13 => 0xe382c2b89c333331312209e6daf6dbffebfff2aa82aa83f2490b79e3f3c3bffffbbbb3333fc9e6fff03fb6bffffeaaaaaaabfc000b79ffffffffffeaaaaaaabfe490b79ffffffdaad3fffffffc03fffffffc9ffffe1f3d7d7ffff33fffebf249f6fff5ffc3c3ebebff8f8e3d
  | 1, 14 => 0xcb2ff13ff0bff33ff33ebf66fcefc0fffc80415557fffc03fff48f000000000000000000000000000e103c3b984331133332809e6d8f249e4ebe1f3c3c3c3c3338f8e3dfe4fffed56ffffffffffffff48fdb6ff17fe0ffc3ffc3fcff27fce618beabdde3ffc3ffc3f1beadaf
  | 1, 15 => 0x1c7c1c06230ccccc4c513619250ff6fffc9e4d7d7ffffccffff5cf249004000900000000000090030f3c9a975daffffffffffdbefda600080824123c3c3c3c331048000fbeffbfffeffffffffffffeffefc303c13990b33333332a8966d8efffff43fe93fffffd57c3fffffe
  | 2, 0 => 0x49249037e03fc015403c3f22fc6e003c38804111133330009e648fb6d007c00dc003c003c0c095031e003c3880415557777401bef48ffc0fffc80415557fffc03fff48fff8ffff99cb7777fffeabfffdafdb6ff97ff2ffffffffffff6ffce1c0c3c400004444cccc03619000
  | 2, 1 => 0xb6df6fff5ffbbbbbbbbfe8f4e3d6183c2b99c333033302a09e2dafb6d00fc01fc03fc03fc3c0dd031e383c3b99cb77777776a9befdaf000000000011111111000966486fff49412a93fffd555403fffff68201012110b33333332a804400049209000a000000000000400140
  | 2, 2 => 0xe3f3c3bbbdbbbbb3332a89e6fffffffffffffffffffffffffffffff3cbebfddefbbbbbbbbfc9e6daf249e4ebe1f3d7d7d7d733bffebfebaff3bffcbff33ff33ebfe6fefdb61b141e0c3c283c28cc7021c2e383c3b99cb33333332a89e6daf249b6fed5fc0002aaabfc090039
  | 2, 3 => 0x1c7c3c46634cccccccd576192501c4c3c44424cccccccd57619000ffffffffffeaaaaaaabfe490b7949249012a03ffc1554003f6afc6000828444240000888954000000b6df6fff5ffffffffffffafde3dffffffffffffffffffffffffffffd2fffffe43fd57ffffc3ffffcf
  | 2, 4 => 0x828444244444cccd55209000fc0ff7880415557ff7403fff48ffff49412a93fffd555403fffff6249e4ebe1f3c3c3c3c3338f8e3d4926d01aa000000000002d22fcee383c3b99cb33333332a89e6daffff7d7bbbdaaaaa2222aa490b79db6ff95aa03fffffffc03f6ffce
  | 2, 5 => 0xf3cbebfddeffffffffffdbefdaffc0fffc80415557fffc03fff48ffff7d79aad3ffff777403ffffff6db6d69aad00000000002db2ffff3cbebfddeffffffffffdbefdaff3cbebfddeffeabfeabfdba2dafb6d00d401bc03fc03fc3c0dd030b6d00e801f003fc03d4300dd031
  | 2, 6 => 0x9e4d3d6552fffffffffff65d000249e4ebe1f3d7d7d7d733bffebfa69f4fbf1fbf3f3f3f3bb8fce3de383c3b99cb33333332a89e6daff7d3c7b99db33ff3376a89ffdbffbe3f3f9fcf3b3b3b3aecde6def249006800d001540154000dd0319240014000c017c017c0c04d000
  | 2, 7 => 0xc3414022104444444403619250d92db952a03fd57fffc03f6ffc6000242880400000000000000009924b6bed56ffffffffffd24d0090009296552c0002aaabfc000000e383c3b99cb33333332a89e6daf000000000004444444401209000e383c3b99ca22222222a8080929
  | 2, 8 => 0x24900fc01fc000002a83c090031fffffffffffffffffffffffffff492ed03ea03fc03d40303f22fce492ff3bff4bfc03fe23ebf22fcfffcffffddeffffffffffffffdaf01b00012a900000000000000b70db6ed83eb23ffffd7d733f6ffce0001214140c00002828cc000000
  | 2, 9 => 0xfffffffffffffffffffffffffffb6d40412093fffd555403afde34e383c3b99cb32233222a89a2daffc0dbd400015557fffc03fff486fdb49412a93ffd5555403fffff6db61b140a003c3c3c3c007071c2f3cbebd88c3fffffffc01befdaf596ff87fe27fccffccfd7f2bfce
  | 2, 10 => 0x924b6bed56eaaaaaaabfc000009ff6ffffff6fffffffffffffffcfb6df6fff5ffffffffffffafde3dfc9edebe1f3d7d7d7d733fffebf000000000001414141400307082fffffffffffffffffffffffffffe203c3a914b33333332a89e648f6dbffebfff3ffc3ffc3f3ffafff
  | 2, 11 => 0xb6df6fff5ffffffffffffafde3de283c3b91cb33333332a89e6cafdb6db977f2ffeabfeabfff22fc6492ff03fe03fd57fd57c3f6ffcefff49437fbeaaa80003fe490b709209296110b7777fffea924d000000b6bc80415557fffc01b6f48fb6de4ebe1f2aaaa828332090a39
  | 2, 12 => 0xf3cbebfddeffffffffffdbefdaf492ff03fe03fc03fc03c3f22fcefff49412a93fffd555403fffff6fc0fffcc4655557fffd57fff48f249e4ebe1f3c3c3c3c3338f8e3de393c3bf9fbb3b33333b89e6fbffc0fffed56d5557fffffffff48f000b6bc80400002aaa800000009
  | 2, 13 => 0xb6df6fff5ffffffffffffafde3d000b6bed56c0002aaabfc000009db69b965f2ffffffffffd64d140e383c3b99cb33333332a89e6daf249e4ebf5ffc3c3c3c3ff8f8e3dffffffffffffffffffffffffffffc0fffc80415557fffc03fff48f000000000000000000000922486
  | 2, 14 => 0x6002c28804000000000009a248fdb67d13bb0bffff7776abf6ffcee003c38804111133330009e648f249e4ebe1f3d7d7d7d733afde3de383c3bddef33333333fc9e6dafb6d00fc00d003fc03fc000dd031b6d00fc01fc03fc03fc3c0dd03103f00033b9aaaa80002a8000b70
  | 2, 15 => 0xf3cbebfddeffffffffffdbefdaffc0fdf880415557f7f403fff48fdb61b141e0c3c3c3c3ccc7071c2db619101a083c3c3434887071c24b609001e0c28280000cc5021c24921b141e0c00002828cc5021c2ff87d7b99cb77777776abfffdafdb61b141e0c3c3c3c3ccc7071c2
  | 3, 0 => 0xf3cbebfddeffffffffffdbefdaffff49412a93fffd555403fffff6000000000015555555401b6f48693f92977fbeaaaaaaabfc000b70b6df6fff5ffffffffffffafde3dfff49412a93fffd555403fffff60240002552eaaa80003fc000000fff7d7bbbdbffff7776abffffff
  | 3, 1 => 0x492ff03fe03fc03fc03c3f22fce492ff83ff23ffc3ffc3f3f6afceff87d7b99cb33333332aadf6daf492ff03ff2ffc03fc03fff22fce03f00037fbffffd5557fdb6fff627fe4ebffffebebc3c3ff8f8f7d009000361b28280000330000a30fc3fffca2515557fffc03fff6df
  | 3, 2 => 0xe303c3b994b33333332a89e6d8f03c00035daeaaa80003fc000920fc7fffce675dddffffd57fff6dff2cbebfd5effffffffffdbefcafe3c3c3bddefbbbb3333fc9e6daffff49412a93fffd555403fffff6f40fefc80415557fffc03bff48fe3d3c3b99ff33bb3332bc9e6dbf
  | 3, 3 => 0xfffffffffffffffffffffffffff000000000015555555401b6f4869c0d3d400015557fffc0365d000492ff2bfe43fc03fc03c3f22fcff08bebfc1e3d7d7ffff31befcaffc0fffed56d5557fffffffff48ffc0ffe880415557ffd403fff48fe383c3b99cb77777776a9befdaf
  | 3, 4 => 0x3600001e0c28280000cc00014049209000a015555555401f6f5c66db6d69aad00000000002db2fffb49f6ffe1f28282aaab32090a39ffffffffffeaaaaaaabfe490b79249e4ebe1f3d3d3d3d3339feebf492ff03fe03fc47fc47c3f2bfce49249012a03fc01540003f22fc6
  | 3, 5 => 0xff8494108837775555403fffda6f243c388043ffff777401bef48ffc0fffc80415557fffc036dd00926d006801fc02a800003c090031f3cacabc9e3ffffd7d731befdafb6d747bb1dbffff7776abafde3dfffffffffffffffffffffefdf7dffffffdaad2aaaaaaa802490b79
  | 3, 6 => 0x249e6efe5f7c3c3cbcb778f8e3d49209000a000000000000d225c6db6ff97ff2fbbbbbbbbfed66fcee383c3b99cb33333332a89e6daf0000002552c00000003fc000000e38bebfddef3333bbbbfc9e6daf492ff97ff2ffc03feabfff22fce26de4ebf5ffebebc3c3ff8f8e3d
  | 3, 7 => 0x343a914800022222a8000009fc07d7880415557777403fff48f03f00037fbeaaa80003fc000b7034de6efe5f7cfcfcfcf77af9e3d249e4ebe1f3c7c7c7c733af9e3d1c1c3c46030c4c4cccd13619210b6df6fda0d3fffffffc03afde3d1c7c3c46634cc88cc8957610250
  | 3, 8 => 0xf10bebfdc43fd57ffffc1befd8ffc0fffc80415557fffc03fff48f249e4ebe1f28282828332090a39f92ffbffe43fd57ffffc3feffcf9249296552ffffffffffd24d000fc0fffc80415557fffc03fff48f249e4ebe1f3c3d7c3d7338fde3de38bebfddef3333bbbbfc9e6daf
  | 3, 9 => 0xb6df6fff5ffffffffffffafde3ddb649012a03fea9540003f22fc6492c9836b23ffc3d7c333f6afc6249e4ebe1f28282828332090a39fc06d6880415557575403fff48ff3c3e3f9dcf3f3f3f3eecbe7daffc0fffc80415557fffc03fff48f208a4abc1e3c3c3c3c3318e8c2d
  | 3, 10 => 0xfff49437fbffffd5557fffffff60c7414066348888000156410250fffffffffffffffffffff6ddb790c3c3c466340000888956410250fc0fffc944d5557fffccffff48fb6df6fff5fffeabfeabffab0e3d90000000001555555540124d000b6df6fff5ffffffffffffafde3d
  | 3, 11 => 0xfffffffffffffffffffffffffff000e483e123c3c3c3c333868e0c4b6ff03ff2ffeabfc03fff22fcee3e3c3b9fcf3b3b3332ec9e6def0000002552c00000003fc000000fc0ff4080015557fd5403fff48efff49412a93fffd555403fffff6fc0fffc80415557fffc03fff48f
  | 3, 12 => 0xfc0fffc80415557fffc03fff48ffedfffff5fffffffffffffffebffc0fffc80415557fffc03fff48fffffffdaad3fffffffc03fffffff3cbebfddeffffffffffdbefdaf000b6bed56d5557fffffdb6f48fd9249012a03fd55555403f6ffc603f00037fbeaaa80003fc000b70
  | 3, 13 => 0x14141414001868404fffffd7ffbffffffffffffffffe492ff03fe03fc03fc03c3f22fcee003c3a914911133332a89e648ffffffffffffffffffffffffffff0c3c3c06630ccc0ccc153618250fc0fffc80415557fffc03fff48fdb61b141e0c3c3c3c3ccc605140
  | 3, 14 => 0xe383c3b99cb33773376a89efdaffc07d7880411113333002df648f01b00012a900000000000000b70e002c28804111131310009e648ff3c3c3f99cf333f333eac9e7daf03f00036bb2aaa8000330000b7049bff03ffb3fe83fc03f3f22ffe
  | 3, 15 => 0x700006634888800015400025003f82877fbeaaa8888bfc000b7093f92977fbffffffffffd24db7003f12177fbeaaa8282bfc000b70fffffffffffffffffffffffffff492ff01aa03fc03fc0003f22fce49209000a0014141414007071c2492db037e03fc03fc03c3f22fc6
  | 4, 0 => 0x2428804000000000000000091c7c3c46634cccccccd576192501c7c3c42210cccccccc03619250e3b3c3bbbdb33333332a89e6fff0380003198a22200002a8000920b6d007801d803fc0374280dd031492ffabff63fc03fe83f3f22fcfdb69b965f2eaaaaaaabfc400140
  | 4, 1 => 0x492ff17fe0ffc03fc2bcff22fce249f6fff5ffc3c3ebebff8f8e3dffffffffffeaaaaaaabfe490b79000b6bed56c0002aaabfc000009b6d92d655bffffffffffd2dd0309249296552ffffffffffdb6f48600000000001555555540124d000e383e3f9dcf33333b3aec9e6daf
  | 4, 2 => 0xfc0fffec163d7d7ffff33fff48fff8ffff99ca2222aaaaaa4909294bfff03ffbffeabfc03fff22ffefc9ffffe1f28282aaab32490a39fffffffebf3ffffffff33fffffffffffffffffebebebebff4d8b79fdbfffffff3ffd7fffff3fffffffff49412a93ebe9414003cf8f74
  | 4, 3 => 0xfc0494000000000000002490000fffffffffffffffffffffffffffffffffffffffbfbfbfbffdfeffffffedebebf3ebebc3c333cf8f7dfe4dbd6552ffffffffffffff486492ff03fe03fd57fd57c3f6ffce02d000001bc02a800003c0000301c7c3c466348888888956410250
  | 4, 4 => 0xff9fffff9fbf7f7ffffbbffffbffffedebebf2aaaa828332490b79fc0fffc80411113bbb802df648f6db49412a900000000002db2ff600000bc016c000002a83c00000100000000000015401540004d0006dbff43fe93ffc3fd43c3ffaffefffffffbbdbfffffffeabffffff
  | 4, 5 => 0xfc9ffffe1f3d7d7ffff33fffebffd2ff43fe03fd57fd57c3ffffcefffffffffffffbbffbbffff6ffffffffffffffffffffffff6ddb79fff49412a93fea9540003fb2ff6db609000a003c3c1414007071c2fe449400003fffd555403fff486fffdbd52a93fffffffc03fffff6
  | 4, 6 => 0xfe4fffed56fffffffffff6dd009fffffebfff3ffffffd7f3ffffff6db6d69aad00000000002490b79fc0fffc80414143ebe803cf840dfc8ffff81c35757fffe23fffcaf9240014000c003c003c0c005000fffffffffffffffffffffffffffefbfffbfffbfff3fff3fbffefff
  | 4, 7 => 0xfffff7bffdbffffff77ebffffffb64f6fed56fffffffffffafd40dffffffffffffffffffffffffffffffffffffffffebffebffffafff6d2ffebfe43fd43ffc3c3ffafcffffffffffffebebebebffcf8f7d9241214140c3c3c3c3ccc205000f3cbebfddeffffffffffd2cd929
  | 4, 8 => 0xfc9fffda0d3d7d7fffc03fffebffd2fffffe42a802aaabc2490b49ff8ffff99cb7777fffeabfffdaffff7d7bbbdbffff7776abffffffffffffffffffffffffffffffffffc9ffffe1f3c3c3ebeb33cf8e3dfff59533b9bffff7776abfffff6fd249412a03fd55555403ffffc6
  | 4, 9 => 0xfff6d6babd3ffff575623fffffffffffffffffababababfecf0f7dfffc9c36bb3ffffd7d733fffff6fffffffffffbbbbbbbbfedf6ffffffffffffffbbbbbbbbfe4d4b79fffffffffffebebebebffcf8f7dd801b14000014143c3c00707082ffffffffed3ffffffffc3ffffff
  | 4, 10 => 0x6c06d6880400000000002db248fffffdfbfbfbfffff7f7bbfffffffc0fffc80415403fea803fb248ffffffffffffffffffffffffffff1c741402210cccc444403619250fe4fffc8043fffffffc03fff48ffe0fffe914b7777fffeabfff48ffd2fffffe43fc03feabc3fb2fcf
  | 4, 11 => 0xfffff43fe93feabfc03c3fb2ffefffff43fe92aaaaa803c2490b786c0ffe880415543ffc003ffa48fff8fffd88c37777fffc03fffdafb6dd2d775bfffffffffffafde34ff8ffff99cb3333bbbaaadf6dafffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 12 => 0xfffffffffffbbbbbbbbfedf6ffffffffffffffffffffffffffffff10482844424cccccccd55209000ffaffffffcbff77ffffebffffef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 612 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 612 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 612 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 612 then wireAt i else 0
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
  | 6 => 36
  | 7 => 766
  | 8 => 501
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf253492ff24e4e9ae7307f22e38292acd13fcb2cd11717ecc91323a6c6798274c5f7849ec19b1eb9b6abb9aeacc84e18aa4cbf03a93e90578ffe943a8ea79443852beb307ffefe8f6f3c30416d9383cf60a975a85d08d1954e7db20b4cdc872145621213455a421d41ca0d2341b9bd14380b6bdb2ba055de2575c09d188f9b1a1540e340144588c004f9082204bec3ef
  | 7, 0 => 0x1ba8c3501b5e1ca21b265ac11aa030a6193520121931313f18fa93691749637516d9da4614a7a4591490d099146ac20b13b0aa69130cb9c812dfbd1b12a578e8126ee6ee12373fbc12344f221224450011ed677b11ba57a310f0ded7105fae6e0e657e930d22bdcc0cf472090cd582ae0cbe7aec0c7697f70c51f0e90bfbc44d0ae507220ac65b250a8dbed60975d7d20894833f07c4f17b079798d6074862a90703f3cf06eb5efe06702c4b05ea760e0508f76c04f27c6e04efe59204c274a204bc7839049854cd0488472a039d8bc802dd727602af72fa0285c8da01ed536601c1d4af01701e9d01520e1401452fa9013bf452010c7b6f00e3454100ddacaa
  | 7, 1 => 0x2eeb9d9e2ec860f22e17c79a2df7d7e62dd213f62dc2dfc42db8c1c32d94e5da2d3c4e342c51623f2bb7946e2ba14e5f2b2ee6b12b18875c2b03ffa72afb4ff5299da08428d519c928727a44285c4dd9285584aa27b71d742795f4ba27531fb9273ffb7f26bde4b6268b5817265d76572650a4c8261f058325b09a1424f5ea6824b2ba812409cb5223f4142323d66c0123981680231151c2228d49a222508b892133f62820e5525020cdd001208cecac204a08292014f6c6200418631fd917271fb56d7a1f8615fe1f83d1e61f23ed1d1e8d2ca81e7de7211e6fda161e6a217b1e52e8751e4bb9171daf3f791d5bf2cf1cd9d5571c9b82401c71e4881bf5e104
  | 7, 2 => 0x455d2da445553f88453b51c8449cab7f447f0811440aae1c4357b9f74313e07742b550e6421dfd1941dca50e41d1236f41c9edef4127fb8d411cef8640ec952a406c6a28401e74e23fea01423faf4df33f9658e93f6c34e13f341a963f0d88523e9ab4e33e3769f53e06d4c33de04a3d3db5a0413d9317b13c7351063c1464d73b4aeb9139c351b339b58883399419c336fff84636e9b4de3674f55435d2ac59352a87163510abc134fe19b3342ef2dd33fed9d1335a973e3338a5e132f95b233293c93d3278888632607e9c31e4291430f8a76830e893b330cc821c30be6335306723463061e1e030166e862f996bda2f712a4e2f3b37e52f2ce4cc2eecde95
  | 7, 3 => 0x5ef28c9d5ea479365e7a48b85d2251fb5d0b8ef85cbea7345c8581a55c5f2fc45c09abb45bce6d9b5ab49b4a5aa9b1995a85d80d5a18f8a059b50b985908c12d58ff5b21580f9c8b57bbc010577cac4656c89f92566cd1dc56027e2f55e5f96d554d3e56551f4622548979ee5476faa3546fb41b5392541d53580fea52ffcd5b52d7e4e85282debb51fa356a51b27c0b51755fe351057281508cb8124fee32ef4f9572af4f794c924f3155844f18773d4ea8df604dcababa4dabed604d5727714cc975b84ad8304c4acb698b49d14abc498de1cf4982a83a4968042248a074f0487a726246ef871d466083eb45f008c245d30e8d45d2f3dc45d1dfad45c7f056
  | 7, 4 => 0x72562a0c721be5d971ca9ab871bb686171b92228719899b97168e670715faa2e70c409cc70c3ad0570695d326fea429c6ee49ddb6ed9ebf36dda5a656d9299316c0254856bf34f786b3372766af397156a77f32169745b9668e1c6ae687f3cf668631a7e68619d0b681958196811d6916807888b67a683cb679e9220679d2e7c6770f194676907366670aba76623482a65cb6ba365a071736522b22b64e7d4c564e4a61b64b2fce3647651c363e67dd563e0daa363d7187c63c01e076351ed8062feb19d62e1516562ded4bb62ccf2c4624cbc8962369c91617e618d610723526101f15c60fd27c860c2b5c860a9d6ec6039df885fe8db155f57bf115f16acb4
  | 7, 5 => 0x83b5fb2483a1def08395fa12837e504a836a64388303b93782bdd06b82af60f18269d182823aeeab81a401858090baef808cba0e80174aec800163fe7ff077797f7740317f16c98d7ef40c837ed72b9e7eb23ee67e36f1407e1a41d17e09bf007e0913087d7f39fa7d6d98b07d6c15fc7d573e807d033f977cd45cc07c4cb60f7b694c667b3c6fc47b1569587ab75ba97a7d51517a11fe8b79f6d084796f777579166a9a78dc266778c5c477788830f1783dceec775bb929774daf8576689af475b65fd375ae762f759330d27516bf6674d11cd374ae44da744b2fc6740f8717740f0c9873dba2437340ec50731dec597318b350731551ac72fb49e772c5d439
  | 7, 6 => 0x98d5e95c98d1428798b731ef97b68f5e97acbdb1973c8cc7970def0e96f8904f96d95f6596cabf2796673857960e62e595da990595d53d9c956f33f79537d78c93f38e1893cc4e5a92d2e287929de29c91d5fadc9105489190faa97290892e689066cae39063591e9045dc389008a20c8fcb74758fc7441f8f9cdb348f212ce38f1e1dd48ef38f198ef1d9fd8eac1c1c8df3f5888deb1aab8de5b3888d6196138c5bedf68b313f378b02c9b08aa6c8a88a6c67b389fa684089a815928985c13e896d434e8955c375887f3abd880948ff87e6404786a4b7d6868e9052867a87588645f255861c2e0f85f34bf985ab29b3846045eb8418d0d183e6ada883bdb7d7
  | 7, 7 => 0xae8a98b4ae532b4aae42d19aae320383adcaebecad222919ac65e7a8abfe9dd5abc4f88babbbaa1baba21d90aafa63baaaab276baa66fef0aa2adcf2a992b8c0a920185fa8dc3fafa890d603a71f7285a70b3beaa637c91aa5d11986a53e5d47a5131d6fa4dddfcfa4d49b60a4cde5cda4bc5e18a4acc873a48c7509a46037bda2d128c4a28f9fb3a25afe33a21bb82fa1f05e96a1bba7cca144e972a13bc272a117e473a11191f4a0d8e4b19fac8b849f55cc2d9f4636889ee8402f9ec525f09e5b78069d693aad9d16fe069cf576d99c7455d99c542b6c9c39a28a9be8896a9b75d31c9b3bcf879af5a81a9a9a9c9d9a8f70539a53094c9993231598ede311
  | 7, 8 => 0xc3e0e389c2f8a71bc2589c56c22fc1bdc1ef4465c1e6d52bc16ce0f6c1609695c1498822c120a13bc11c134cc0b3ed53c07bc497c03e47a5c03691f8bfee87bcbf9eb5febf9a88d3bf96f89dbf6ba5fcbf4c849dbf40bc43bf198673be31eb63bdd57c3cbd816734bd3559e1bd0f724abc2ccfcabbfe3380bbc864ccbb878fc6bb5eaf82bb43bf1abb34bab4bb3314deba7e2584b9042b79b808e0acb7ae08a2b7abe818b7a1f54db7599c14b5e76f9bb5c72fceb5a40fa5b5663557b4c678f3b3dc40a1b3c947ffb3ab4462b398956eb354df4ab30c7f63b2ab3aa7b288bb04b17be717b151df95b14e9730b071a3a1b03607c1affadb47af1f06f9ae999dc1
  | 7, 9 => 0xd86c86d8d7ef4a94d7ee592bd7b8170dd72631afd70629ebd6dac6d3d64c5e49d5d1d8d7d58b596ad53e2f9dd53a5323d4faffb6d4f9c91cd4d97a80d4c3fe82d4a25d6ad3e17c61d3c5372bd3a96ad8d34f0269d29feb48d1f2a976d1f036bad16c9a71d126340dd10a9143d06fa669d008803ed0070b00cfd79db2cfb91ec9cfb0dcf9cfa4cb5dcf1008b0ce984a8ace4da72fce21b05acdf784aecdd1fc9ccd97494dcd888398cd679067cd221a8ccc76e58bcbe758aeca58b1ddca3e3972ca3cff01c9c41893c994b0ecc7bf2e41c7778c84c639282cc61f94d5c61e73d1c5c05a0ac55a2346c506b13dc4f0cb8fc49aaf2bc491dd22c47709d4c412c2ba
  | 7, 10 => 0xed5c2079ed10be9eecfba301ec95637bec5198b6eb9773f1eb7c2e94eb7388ebeaf38a52eab87239ea5ac554e9ba1903e965b42be8d49d57e85a06bfe772088ce668c321e6663b98e5fdd998e59e1bbbe4cb9d88e35992b9e2989782e270f368e2646d41e243d4c0e2269ec9e1ed1569e13c4d92e123dac1e11b01c6e10ba643e0c3e70de08e32fbdfcc4edcdf9f142bdf752a01df6be908debad3e1de97e035dd93f7e4dd8c6fafdd777b33dd3d3700dd1950dedcb5302edc9f5b07dc3ecb7bdc16dd87dbf17df2dbebb762dbb46fdbdba99926db57d808db4e918ddb2c0f0edb126aabdab666a9d9c529f5d9521e35d9434aa5d92f797bd8c02ba6d8bcdf0b
  | 7, 11 => 0xffd52eb8ff17005dfef5b678fed634b2fe5521f7fdf433aefdcf3e09fd3f6a72fd3b8b21fd0dbf9cfcef2995fcead502fce43c25fbb3eaeffb8547f4fb7b65c8fa873b4ff9ff19d6f9b23920f9b12052f973ffa9f9494da8f8e60afef85763bff838a23cf7d7dc52f72cb833f70c3badf6819ca5f679b8b1f5feb24ef5ef83e5f5edb246f5aa601df5603df3f51d45bdf4c76597f4b52652f498790ff477ebd1f473714bf41d8411f3f755c9f3e928d1f3d4b6c2f3b3e885f383f695f35513bef287106df264f621f0efa983f0ca90eaf0c94cbfefc8a02fefb97255ef20aaeeef04a3ddeed2b9b3ee5c41c7ee573222ee558c4cedd9983f
  | 8, 0 => 0x1b23c1681aea0a4d1a80a4a91a3c9bce19d9378517beeb921795e897165c071915ecdf7b15d5932115837862143b447a13ed5e2f137f559c13753dcd11f56dd811f2fca411337061100ddd370f5790440f3fa5900f2555520ebf39420ebc67fb0e0eabe20e0815b50dd52f760dcb36fc0d3268a60cf90b1c0c51f0e90c0d30c80b15f2c70a39349c0a332f5109d68ccf09b19a3509362f25092d7b59090539cd089092cb0833f081082f42f207db97c8078c2302076dbcc5074f616d05dedabf0542e9eb053879fc04d9263804c063540455b2390449746d03b7b65302aad2c502364b0c022591170207384501203cb500e490f200e34df100ddf2a300274461
  | 8, 1 => 0x40c7e707404f1c0b4004bb263ff68f7c3f2081f13ef803273e95daab3d64d1663d5b38783d4653de3cecc7523c82caf53c72e43a3ad1ad2e3a5d6d8d3a4ff2593a3de66b39b9f00638e13390378e462f375cae6736b8da2f3674907336703f89360b263135758c3a353ad8eb34f2412834b61b21343d60ba342fa72932f7a62631cf51d531a908833061e1e0304d10ac2ed6cecf2eaf12402e5ad0f42e4d59812dbc729b2d194d4a2b62766829d9da5e298a64c9294880552946da27281f543527dc96a02651630824ebbc022406283b23ba19b02337f35b22a83ace227957f720e76f151f6c42e51e4a28f41dedaf2f1d12c60c1c4397801c429a3b1c21cf93
  | 8, 2 => 0x6341849a632cf89862c0d36d61f6fab761ea5a3f619d587e615fcb71610435b360e283725ffebdc45faa0f485f0070025d9313835cd9d4965c4f4d0e5b642e405ad63cb15abc8ed059d44cdb586cdc5d57273c3757071c3856f6dacc56e8bb235628883b55eec6f455ca6f1f53f2a6e153064a725259d3f65169f3c25148bef550a5f51e4f47666b4ea4dd984d8b8bdc4d654bd94d60ad1d4ca88dbe4c976bcf4b8bd0864b68370a4999d4f8493fdda948729a87475dbbe84732c7a14719203d46710d20465f8381455186bb45189047451304ac44fac76444bce07c43ce3f7143007ac442a96605426ce24241f729fd41a5e6104127055141063c8740fbaa51
  | 8, 3 => 0x805cdfa17fe33ba27fb76cb07f4e6f717e66cd0b7df89e587d7af2fe7c5139427bf5a68f7ba151157b9511f57aa961167a73dcc5796de2c778bbf1df78684b4e76ccd57276c6f065769239d8762e800a761042237583527674c2d76b74b531aa748f851c7432ac4a73f5bfea73c806ee723112c2716e180b7159e163701cc08b6ffb47d66ffad12e6fe334a96fdeeb236f7703606ecbe70b6e6019a66dc9ac696db13d6a6be756ea6be59fe46bdfc9916a971b2969f7689d6992b6f7698745fb692997356905f1de687be4eb686b79bd67fd978d679d2e7c672269526673a3f365a07173658d4dec650d018564fe0ced64ea79b1642c250c640b0b2163e0daa3
  | 8, 4 => 0xa390573ea31aba40a02f27be9f665d639f1e214a9e6b37349e2ebeaa9db428559d88b8ae9d7dd3be9d74f3089c8387569c2db8489b53d3019b3bcf879af4a6149a2e810c9a24df7599ef25fd99a889eb9980045f98cdf0cd980b9786971576b396d0746a95cf9faa95a5e40293ed392e92e93b1e92271bc39222e77090bdf7528fd5b8278f7b7f1a8ed83cbc8e6174548dbb17a38d7050208cbc55858ca08ee28c564a1f8c2c63ac8bd5dd3d8b44b64e8af523a28ac9c9408a5c0031890870db878bfb7786ca8c4985e9baae8552cf1785096e75848e733984833e2e847d64f584515c6283f51b85835820f58326c83f8269d1828245fc6c823aeeab8162dfe3
  | 8, 5 => 0xc23db30dc174ce48c11ea7c2c05ae385bf932072bf203be4bf043721beaa9bedbe46a967be137c31bd803bb0bd29a123bcfc50b1bca76cc7bc493651bbe65413bb8c1028bb57e24fba6412eab94a71c2b91fb8a3b8d96746b8c5c946b8acea46b87c35b6b7687b7fb7304f88b6c6f64cb6b87180b5f3d32ab4bc9425b3a73663b2f317fab270e6dfb1c7f7b8b1c03c6db1b07a29b1835a13b12b8a76b0ba412eb08cb4d5b07988ffafb0ccd5aedf1bd4aec60e88ae13f666ad8c860fad2b887fad236b49ac905a35aa8f5ebaaa179779a9dcb0daa8249728a787170ba7451c10a729c84aa6c36e48a5131d6fa4df4548a4bc5e18a4b1058ea44f8f04a443ceb6
  | 8, 6 => 0xe57b7d34e48b24f7e4491768e1daa23be04b7191dfdc66f4dfb9ecf3def13f23de2301cddd4e61d9dcdb46dbda67937eda40aaa2da3e4308d9ce1a0cd98aad38d8a178c2d8a058a1d85ec19bd7a55292d6d9413cd544fd3ed53e2f9dd3803890d33ae6d7d3360f72d2ef3c3dd2cc32a8d220727dd14d2c02d12c9509d0cad57cd0a58c92d0a04b2ccfa4eee7cfa4cb5dcf539ec1cf2a06eacee4c0d7ce88a557cdfdc547cd087d4bccaea0ebcbf8a2e1cb644391cb4cccc0cad798a1c9d63b18c9a9074bc88e04d1c7bf2e41c7b2b977c7a1eb60c78ef939c74fc98cc6961c3bc665ab70c57106b6c467ff31c3c94e1ec3b2d527c2f82f95c28895cfc2838668
  | 8, 7 => 0xff4ee851fdcbb131fc481500fbb07c3ffb8c9ad2fb7f6cb6fb7dff07fb443382fad91c3efa8ae9a3f9cf5244f98822def8213c27f7e6f7f4f649ea54f60d202bf5fca222f589f083f4d53b27f4ae1d67f42190f3f412b20ef4062968f3b5d1abf3481209f2d76f2bf2d2750bf1b3c92ff1585dc2f11ca230f110d2ecf0cb414af08bbb4af07ed1b1f023cf4bef86a911ef602a22ef56e089ed407379ec49cb77eb937f53ea6b2033ea52f08fe9c11186e945017fe87f2d23e7484ecae71ca81ee6c9add1e6b6c017e682d354e5b9d19ce591dc4a
  | 9, 0 => 0xfbb07c3fac905a359222e7706992b6f7475dbbe82eaf1240227957f7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x182000030040000000010000c100c4202403884048040060080000c01000001820188404804000608000000002c42024020030040310809008000c100001802018840480400060800000c100001802018840480710809008000c100c4202402003004000006080000c010000180200000304000006080000c0100
  | 6, 1 => 0x182000030040000060800000c100
  | 7, 0 => 0x60000000c00000020000000100000008000000100000001800000040000000000200404000308080000000000000060000001000000028000a1010000000800058404000000180000003000000078840480400000018000000300000004000000000000000000000000000000400000000000308080000004
  | 7, 1 => 0x3884048040000002800801010000000a00000004000000080000000000000060000000c00808808000a1010000000000000010000000000000000000042020003840400000020000000100000006000000000000000000000000000000194414804000000000000005000000080000000c000000080006101
  | 7, 2 => 0x4000000000000000800000030000000800038404000000200000002000000020000001000000020000000100000004000584040000000000000000000000000038404000000000000000000000000000000c0000001000000000000000000000008000000100105101000000040000000c00000000000e101
  | 7, 3 => 0x20220200000008000000100000002000000040000000c000000200140101000000060000000800000020000000300288202000000040000000800000050000000000028404000000280000002000000060000000c00000020000000400180200000000080000002800161010008020200000014000000180006101
  | 7, 4 => 0x600000004000000200000000000000080000001000000000000000500000000000000080000001800000030000000400000004000000180000000000000040000000000000018000000400000000000484040000001800000000001c20200000004000000180054101000000000000000c000000100000004
  | 7, 5 => 0x180000004000000080015040400600800000000200000002000000100000000000000020000000800000004000000180000000000000000000000000000010000000200000000000000080000002000000050002c202000484040000001800000050000000388404804000000280006101
  | 7, 6 => 0x6000000000000000800000030000000200000010000000180000004000182000000000c0000001000121010000000a00000010008088080000002000000000015040400000018000000100000000000084040007080800000050000000600300400000000080000005000000020000000c000000000000000
  | 7, 7 => 0x400200404000000200000003000a82020000000400a0080800000020000c2020000000000000028000000300000006000000000000002000000010000000800000014000000100000002000000000000000800000018001210100180200000000080000002000000000020a20200000000000000000000001
  | 7, 8 => 0x60000000800000006210120100000000000000040000000000000020001c202000000100000000000000030000000200000000002a080800000010000000600000008000000000000004000000000000001400000020000000200000002000000100000000000000000000000a00028404000708080000003
  | 7, 9 => 0x1000000000000000600000004000000180000002000000080000001000000010000000300000004000000000000002000000050000000400200404000000180000002000000060000000c00600800005410100100202000000000009080800000000000000400300400000000080000001
  | 7, 10 => 0x6000000100082880800000020000000600300400000000180000000000000000000000000000000005410100000004000000080000001000000050000000000058404000000280000002000000000050040400000018000000300000000000000000000002000000010001c20200000000002a080e20c1201
  | 7, 11 => 0x6002004040009080800000010001c20200000000002a08080006101000000020000000400000006210120100000004000000080000002000000030000000a0000000c000000200000004000000040000000400000020004010100024202000000000000002000000050000000400000014004008080000000
  | 7, 12 => 0xa0000000000000010000000400000002000000040000000000000040000000600000000000000080000000000000080000000000000020000000300000004000000100000000000000000000000a004044040005080800000000000000000000000000000180000002000000080000000c000000180000005
  | 7, 13 => 0x400000008000000180000002000000080000000c002a0808000c100000000060000000800000000000000300000000002004040000002000000000020220200000000000000000000000000000040000000800090808008010100000006004044040000001800000040000000200000008000000180000005
  | 7, 14 => 0xa0000000c000000000012101000000020000000000000010000210100288202000000100000001800000050000000a000000140000002000000040000000a000000100000000000000050000000a0005840400200808000000100000000000000040000000000000000000000800000008000000000000000
  | 7, 15 => 0x420200000010000000180000002000000000000000800000000000000000100202000000140080880800021010018020000000010000000180000000000000080000000800000020000e101000000060000001000000020000000000000002000000000080880800000050000000200000004000000080000003
  | 7, 16 => 0x80000000000000000001c202000000100000000000000020028020200028404000000200105101000000060000000c0082880800000000000000000000014000000180006101000000000000000000000018000000300000004002004040000002000000040000000a00000010006008000000002
  | 7, 17 => 0x80000002800c0100000142020000000800000008000a101000000040000000c000000180000002000000040000000000000020000000200000008000000140000000000021010000000a0040440400090808000000400202202000184040000001800000040000000000000000000000000000000
  | 7, 18 => 0xc42024020000000400000008000000000000000001504040000002000000020000000400030400000b08080000004000a820200030400008288080000005000000000000000c0000001000000010000000000008404000000100000000000000000000000000400808000a1010000000000000014000000000000004
  | 7, 19 => 0x4202000000000082880e21012010002c20200000010000000080000000000142020000000400000008000000300000008000000100082880800000040000000a000000000080880800000040000000000000010000308080000003c2182402004144040000001000000000028820200000014004008080000002
  | 7, 20 => 0x80000000000000020000000400000008000000000000002000000000000000a000000080000000000000000000000400000000000508080000004000000000030040000000000000000200000000000000100000002000000010000000800058404000b080801011010001820000048404000308080000004
  | 7, 21 => 0x30000000a000584040000002800000020000c2020000000c000000000000002000000040000000400000000000000300000000000000100000001800000030000000a0041440400000020000000400000004000000140000002800000050000000800038404000000180000000
  | 7, 22 => 0x6000000080000001800000030000000a00000004002a0808000000000000000000000100000002000c010000000006000084040000002800000020000000a000000171080900800161010000000800000000000000100054101000000040000000c00000000000a101000042020000000000000000000c100
  | 7, 23 => 0x90808000000300000008004144040000000000000000000000a00048404000000100000004000000080000000000000000000000100000004000000040000000800000010000000200000000000000100105101000000000000000000000000010110100000006000000040000000e2101201
  | 8, 0 => 0x80000001000000010000000000000000002a08080000000000000060000000c0000001000000010000000400000000000000180000001000000000000001000000018000000100000000000000040000000800000030000000600000008000000000000000000000020000001000000028000a101
  | 8, 1 => 0x20000001000000000000000200000000000384040000001800000010002c202000000100000002000121010000000200000014000000200000003000000020000000c000000080000001000000060000000400000008000000300000008000000040000002000000020000000400000004000000080000003
  | 8, 2 => 0xa0000000800000008000000100000004000000040000000800000020000000800000004002a0808004010100000008002004040000000800000040000000000404404000000200000005000000060000000c00000008000000100000000000000000080880800000010010020200000004000000280000000
  | 8, 3 => 0x8000384040000000000000010000000600000010000000080000002000000020000000c0000001800000010000000000000010000000080000000000000000000000800010808000000300000008000000080000000800121010002c20200000010000000200000001000000020000000c000000280000001
  | 8, 4 => 0x800028404000000280000001000000000000000000000018000e1010000000a000184040000002000000030000000000000004000000180000001000000060000000800000008000000400202202000000040000002001051010000000200304404000000100080101000000000000000c000000200000001
  | 8, 5 => 0x20a202000000080000002000000000000000600000000000000100000003000000080000000000010808001210100000008000000000000000800000050000000000038404000000080000004000000020000000c00000008000000500000000000000100000001800541010000000800000000000000080101101
  | 8, 6 => 0x100000000800000010000000000000000002a08080000001000000040000000c0000000800021010020a20200404404000000080000001000000000000000000000020000000100000002000000040000000000000040000000200000008000b080800000010000000400200404000000080000001
  | 8, 7 => 0x80000000800000000000c20200000010000000080000002000000000000001400000020000000100000002000484040000000000000000020a20200000014000000180000004000142020000001000000018000000300000008000000040000001800000010000c20200000008000000080000004
  | 8, 8 => 0x41440400000018000000400000006000000000040080800000000000000800404404000b080800000020000000800000004000a0808000000100000006000000100000000800000040000000200008404000000280000004000000080000000c0000000800000000000000200028404000000080000003
  | 8, 9 => 0x60000001000000028000000100000006000000040000000000000040000000600048404000000000000001000000060000001000000008000a101000a8202000000040000002800000010000000a00000004000b0808000610100000008000000100000001800000030000000200000014000000080000002
  | 8, 10 => 0x8000000000000000000000040020a202000000000000000800161010000000000000004000000100000002000000080000000400000020000000400000008000000040000000000000030001c2020000000800000008000000000100202000084040000000800000000000000200000008000000000000001
  | 8, 11 => 0x60000001400000018000000500000006000000100000000800000040000000a00000008002a0808000a10100000000000000000000000800000050000000a0000000c000000080006101000000020000000400000020000000200000006000000000000000800000000000000200000004008088080000000
  | 8, 12 => 0x1c202000000040000001800000010000420200404404000000000000000000000000000000c0000000800000030000000a000000080000002000000030000000000048404000000080000003000000040000000400000000000000400000000000000100000000000000010000000000000000000000080000004
  | 8, 13 => 0x4002a080800061010000000800000000000000180000004000000000000000c0007080800000000020a20200000004000000200000004000000080002840400000008000000200004202000000080000000800000030000000800000004000b080800000030000000000000014000000080000005
  | 8, 14 => 0x1000000020000000300000000000000080000000800000000000000600000010000000080000004000a820200000010000000080000002000242020000000c00000000000000300000008000000040001080800000010000000600000008000000000000000000000000000000c000508080000000
  | 8, 15 => 0x30000c202000184040000000800121010002c20200200404000000100000003000000060000000c00000018000000000000000002004040000001800000010001c20200000010008288080000002
  | 9, 0 => 0x40000000800000010000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 272 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1610 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 1600 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1610 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)))))) (range_split (range_split (range_split (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 (range_split z7_1104 z7_1120)) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184))))) (range_split (range_split (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280))) (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392)))) (range_split (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split z7_1456 (range_split z7_1472 z7_1488))) (range_split (range_split z7_1504 (range_split z7_1520 z7_1536)) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)))))))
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
private theorem z8_960 : ∀ i, 960 ≤ i → i < 970 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 960 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 970 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896)) (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920005814990848470463000084480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105558__k11_aux

theorem PEqualNP.Outside.V_meta_105558__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920005814990848470463000084480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920005814990848470463000084480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105558__k11_aux.upper, PEqualNP.Outside.V_meta_105558__k11_aux.lower⟩
