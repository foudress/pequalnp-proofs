import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111074__k11_aux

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

def dom_102 : Nat := 0x55000000550000005500000055
def goal_102 : Nat := 0xf0f0f0f0c0c0c0c0c0c0c0c000000000f0f0f0f0c0c0c0c0c0c0c0c000000000
def roots_102 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfff0fff0ff00ff00f000f00000000000fff0fff0ff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfff0fff0ffc0ffc0f0c0f0c000000000fff0fff0ffc0ffc0f0c0f0c000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffff0f0aaaa0000ffff000000000000fffff0f0aaaa0000ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffff0f0ccccc0c0ffffc0c000000000fffff0f0ccccc0c0ffffc0c000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ff00ff00fffff00000000000fffffff0ff00ff00fffff00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f0eeeec0c0ffffc0c000000000fffff0f0eeeec0c0ffffc0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffaaff00fffff00000000000fffffff0ffaaff00fffff00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffccffc0fffff0c000000000fffffff0ffccffc0fffff0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0ffeeffc0fffff0c000000000fffffff0ffeeffc0fffff0c000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_102
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (34, 38), (36, 38), (36, 100), (66, 70), (68, 70), (68, 100), (96, 100), (98, 102)]
def r1sG : List Nat := [6, 6, 34, 36, 36, 66, 68, 68, 96, 98]
def r2sG : List Nat := [38, 70, 38, 38, 100, 70, 70, 100, 100, 102]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [39609335825958]
def xsM : List Nat := roots_102.map (· &&& dom_102)
def goalM : Nat := goal_102 &&& dom_102
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc61fef19
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00000000000000aa0000000140000001400000014000000142200000022000000220000002255000000550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 103 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc70db89fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe77ff9bff2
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_102 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_102 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_102 == dom_102) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_102 goalM u ys) : RunD dom_102 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_102 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_102 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_102 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_102 roots_102 goal_102 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_102 goal_102 := by
    have h0 : isConstB dom_102 goal_102 = false := by decide +kernel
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

end S_102

theorem low_102 : Lower dom_102 roots_102 goal_102 5 := S_102.noCircuit

namespace S_108
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (36, 44), (36, 100), (40, 44), (40, 104), (64, 72), (68, 76), (68, 100), (96, 100), (96, 104)]
def r1sG : List Nat := [8, 12, 12, 36, 36, 40, 40, 64, 68, 68, 96, 96]
def r2sG : List Nat := [72, 44, 76, 44, 100, 44, 104, 72, 76, 100, 100, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818940841032]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65b34d30
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000000000001111000000008080000080800000808000008084400000044000000440000004402020000000000000202000000001111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (34, 38), (36, 38), (36, 44), (36, 100), (40, 44), (40, 104), (42, 46), (42, 106), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76), (68, 100), (96, 100), (96, 104), (98, 102), (98, 106)]
def r1sG : List Nat := [6, 6, 8, 10, 12, 12, 14, 14, 34, 36, 36, 36, 40, 40, 42, 42, 64, 66, 66, 68, 68, 68, 96, 96, 98, 98]
def r2sG : List Nat := [38, 70, 72, 74, 44, 76, 46, 78, 38, 38, 44, 100, 44, 104, 46, 106, 72, 70, 74, 70, 76, 100, 100, 104, 102, 106]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [39643695564326, 107933138693192, 107812976216134]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa59fed9b7d4fda035b7c8c2505ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a000000001414000014140000141400001414000000002aaa8000000000002aaad555000000000000555500000000aa000000aa000000aa000000aa011110000111100001111000011110282800002828000028280000282d555000055550000000000000000
  | 0, 1 => 0x555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x843625367205362505432105
  | 6, 0, 0 => 0x436205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3800380ef30fc03ffc0ff00003c3f306c1cbf1fc433ff0000
  | 0, 1 => 0xffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5817d457a5ff307c02bbe0ff51a57d3f30ec3cba168033ffa8ae
  | 0, 1 => 0x5751
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 1
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2eee6fea
  | 5, 0 => 0xf4e039d6938520e780fe883179f1257239eefc3e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x180100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x2a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_102 roots_102 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (17, 81), (20, 52), (21, 53), (21, 85), (32, 48), (33, 49), (36, 52), (36, 100), (37, 53), (37, 101), (65, 81), (68, 100), (69, 85), (69, 101), (80, 81), (80, 112), (84, 85), (84, 116), (96, 100), (96, 112), (97, 101), (97, 113)]
def r1sG : List Nat := [16, 17, 17, 20, 21, 21, 32, 33, 36, 36, 37, 37, 65, 68, 69, 69, 80, 80, 84, 84, 96, 96, 97, 97]
def r2sG : List Nat := [48, 49, 81, 52, 53, 85, 48, 49, 52, 100, 53, 101, 81, 100, 85, 101, 81, 112, 85, 116, 100, 112, 101, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [40773288743216, 76025573748836, 75957123952721]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00f003f0cef38c0dcb6fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaafdbaf55ff5cef38c5dcb6fffa24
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500000055000000550000, 32, 48)] (by decide +kernel) (by decide +kernel) low_102

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11110000111100001111000011110000, 32, 48)] (by decide +kernel) (by decide +kernel) low_108

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (7, 39), (7, 71), (16, 48), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (65, 81), (66, 70), (66, 82), (67, 71), (67, 83), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 116), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115)]
def r1sG : List Nat := [6, 6, 7, 7, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [38, 70, 39, 71, 48, 49, 81, 50, 82, 51, 83, 52, 53, 85, 54, 86, 55, 87, 48, 49, 38, 50, 39, 51, 38, 52, 100, 39, 53, 101, 81, 70, 82, 71, 83, 70, 100, 71, 85, 101, 81, 82, 112, 85, 86, 116, 100, 112, 101, 113, 102, 114, 103, 115]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [40781878674982, 108951062720593, 107847793070384, 40782128361510, 92785342697776, 76025606582372]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5eda32f29d3ddc9707751cc36
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ffaa00aa00aa00aa00aa00aa00aa00aaff00ff00aa00aa00ff00ff00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4316906321680674321665432106
  | 7, 0, 0 => 0x4321606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffff300e678cb366cff0399fffcd9b3fc0003ffc000000fc00000fffc0038f83f03f80ff0001e03cf1e3ffffffc0000000
  | 0, 1 => 0xff1c1f03f01fc003fffc003ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6ff56ad7309e678cb366cffb7d9fffdfbf7fe4903ffd5ab5aafd154abfffc1578fabf53f80ff048be27cf1e3ffffffe402a54a
  | 0, 1 => 0xaa1c1502b01fc001b6fc002a54a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe1bfe3c0cf173baaa42f7bfe66c2c4d164980b2960f6a6644c026c321c990bba
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x6119
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 48), (17, 49), (17, 81), (20, 52), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (33, 49), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (65, 73), (65, 81), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (80, 81), (80, 88), (80, 112), (84, 85), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 65, 65, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [72, 73, 44, 76, 45, 77, 48, 49, 81, 52, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 49, 44, 52, 100, 45, 53, 101, 44, 56, 104, 45, 57, 105, 72, 73, 81, 76, 100, 77, 85, 101, 81, 88, 112, 85, 92, 116, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [75991483690056, 39703841952048, 40807898296364, 45188514145328, 92519054725424, 76025707376740, 106777809267784]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0ab927ca773bf584e7330ab0913568186
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc88888888cccccccc8888888b0303030303030303030303030303030cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030300000000030303030000000008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000cccccccccccccccc3030303030303030303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4361a069543616543180675436065432106
  | 7, 0, 0 => 0x5436106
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
  | 0, 0 => 0xfc0e6ffff336c80e3e00fcf0e3cfc000fffc000000fc00000fffc000000fc03fc0fc000000fc00000e00e6e38b336cbffffc00000000
  | 0, 1 => 0xfffc000fffff00000ffffffffff1c1ff030f1c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfedf6ffff77fd89e3e09fcf0e3cfe490fffd55b524fd1124bfffc04922bfc93fc0fc982409fc50614e09e6e38b336cbffffe490aa92b
  | 0, 1 => 0x6dbc000aa92b000006dbd55b5361c1f6030f1c3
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
  | 5, 0 => 0xc897d527
  | 6, 0 => 0xf476c5d5d61221bdc3e03a508b6345505c549113596020a7328aca9e20e0c8c4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x4646
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (18, 82), (20, 52), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 38), (34, 50), (36, 38), (36, 44), (36, 52), (36, 100), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (64, 72), (66, 70), (66, 74), (66, 82), (68, 70), (68, 76), (68, 100), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114)]
def r1sG : List Nat := [6, 6, 8, 10, 12, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 36, 36, 36, 40, 40, 40, 42, 42, 42, 64, 66, 66, 66, 68, 68, 68, 80, 80, 80, 84, 84, 84, 96, 96, 96, 98, 98, 98]
def r2sG : List Nat := [38, 70, 72, 74, 44, 76, 46, 78, 48, 50, 82, 52, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 38, 50, 38, 44, 52, 100, 44, 56, 104, 46, 58, 106, 72, 70, 74, 82, 70, 76, 100, 82, 88, 112, 86, 92, 116, 100, 104, 112, 102, 106, 114]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [39712681505830, 40004032546916, 107881599086674, 39764453902380, 107881695692870, 92488436296776, 108113523257426, 39712681635884]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 23
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfdfd1678f77c9c79ede55015cf097fc5bf1ea4f5b9965a73b87564baaffe837babe7c39296aea7f18bcd310f8870eb768329b9df6806fd8b5de930953ffaa2fb3fbeb21a365b98902f2285752cc3c1980794ed700726689d0114de3f
  | 7, 0 => 0xffa47019fb022fced37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a389f0900429ea5623e9629d1cc8afe4f4e8a8e20287d93125077c76deb743552234900c2cb44996c483b20f4e134e3af23183a16db17d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaa0a0aaaaa0a0aaaa0000aaaa000155555555555555540000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555000000000000000000000000
  | 0, 1 => 0xaa88aa88aa88aa88aa88aa88aa88aa880044004400440044004400440044004402a802a802a802a802a802a802a802a8505050505050505050505050505050500000000aaaaaaaa00000000aaaaaaaa000000000000000155555555555555548888888888888888888888888888888d5555555000000005555555500000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a141414141414141400000000000000002aa82aa82aa82aa82aa82aa82aa82aa855445544554455440000000000000000a0a0a0a080808080a0a0a0a08080808155555555414141415555555541414142828282800000000282828280000000050505050505050505050505000000000
  | 0, 3 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555555555555500550055005500aaaaaaaaaa00aa00aaaaaaaaaa00aa0151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255555555444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2081634cc0510620ad90478c46a381041cc266020834b0cc09107109980820e013300820b56660208f1b0cc0410627198041892b3301482082d60106162ccc05208312580838c413300a4188206
  | 6, 0, 1 => 0x520830b180820c5833008f18966602083b86cc05208f1898082092d330104abc466
  | 7, 0, 0 => 0x52083104ce820c41301d04e0c4133ed0418826792083104ce0411e311990418a2133a083104d67010620accc825462099c0a410620b2083d08267ca083104ce541062099d0478c4133a083b88267
  | 7, 0, 1 => 0x1041882c338104105a6602083124cc820c5d099d041882b338104185866
  | 8, 0, 0 => 0x104188266
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 39
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fe0000fffc03ffff800000000ffffffff0000000fc00003fff0000001f80ff03f00e3801e3c38f3e001dc06ccdb2ff000000000000
  | 0, 1 => 0xe001df86ffdbfc7ff881e400900ffffe07f00fc0ff1c7fe1c3c70c03ffe000fffffc00007ffffffff1ffe23f93324d3f0007ffc00000
  | 0, 2 => 0xffffe078f0e3cc0e38000000000038e1ff8ffe3ff800700000000000000078c0c30ffe387fffc38f3000000780000000e3801e000000
  | 0, 3 => 0xfffffc06ccdb2ffffffe03fc0fcfc001fffff03f38e3f71fbf3efbfc01dfffccdb2ff007701b336cb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7ff4965fffe8bffffc902aa4aefffffffffffffe4fc42497fff004924bf90ff03f09e3913ebc38f3e093dc0eccdb2ff920490000000
  | 0, 1 => 0xe9b7ff9effdbfc5920018400900b6db406f00fc0f61c6ec143c70c01b7e000aa92b8000036fd55b511f6c23f13324d3f9207ffd55b51
  | 0, 2 => 0xfffff6fafaf3fc9e390102820a26faefffaffe3ffa6dfc802aa4ae268a44fad0e34fff397fffd7bf3260804fa5061449e3913ebc38f3
  | 0, 3 => 0xfffffe4eeedbbfffffff43fe4feff6cbfffff6ff79e7f73fbf3efbfedbdfffddff6ffb6f793b336cb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 30 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 30 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 30 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 30 then wireAt i else 0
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
  | 6 => 31
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf6298d17f0d81135e0379701d53f521ece9bf512cbfa0de6af7eb4a8ae5a0ed7adb1ba19ac59e2bfa79d8168a61d5513a419e32197485f95907d6bac8625ac9778a8109f74da41bc72eecb34718be26f712011f8653b719e556cd20e5204903b47d0e34d44282014321fc6b1233de51b1f376cbd14e06d240bd32a63
  | 7, 0 => 0xef1d8f74dd5a9d66ce630649be7047f6a95904f9a6db65159eb586be91edaff88ed503766b3ea21163fab46e635d6ed160b05f565f44859745cf79b5407e18382faee1db2ebb9d352cdfff612788069914e06d24112cbf771007ca6d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa100021000610081100000010e100121000000200000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8148741171546465443015431212100
  | 7, 0 => 0x1000010044004411040
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 38), (6, 70), (7, 39), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (36, 38), (36, 44), (36, 52), (36, 100), (37, 39), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 72), (65, 73), (65, 81), (66, 70), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (80, 81), (80, 82), (80, 88), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [6, 6, 7, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 36, 36, 36, 37, 37, 37, 37, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 69, 80, 80, 80, 80, 84, 84, 84, 84, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [38, 70, 39, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 48, 49, 81, 50, 82, 51, 83, 52, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 38, 50, 39, 51, 38, 44, 52, 100, 39, 45, 53, 101, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 72, 73, 81, 70, 74, 82, 71, 75, 83, 70, 76, 100, 71, 77, 85, 101, 81, 82, 88, 112, 85, 86, 92, 116, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [40713159198246, 40868281607212, 108985521287250, 92519054725428, 76000073623111, 108985519065158, 92479863205192, 92647902496338, 76025607303268, 39712681504806, 108985422458961, 41107855919204, 107847793070384, 40868277274668, 39678072145702, 108968242588744, 108985521287249, 107881615928648, 39703841952048, 76025472362084, 92540529627440, 40816238413869, 92784801755218]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 80
  | 7 => 567
  | 8 => 442
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x236ee6f8
  | 5, 0 => 0xd7731c25bf615bbfbddabcb2bd808734bbc2087fb8768dccb19e0f8eab8278b190b043946e1696df6486f0495a364da75293e94251eb59171d39e4f31225de85015dca42
  | 6, 0 => 0xcf578d60c7b96c6fc41e00eec307b12abc589b28bb3ff649b7d44225b36cc8c7ab2daa71aa793673a54d76aca442dc7ea3324df99e0d3c669aa18842913f46f29096b6c78afd911c83be44477ea898437d927788799b693d7868bec0763caf5a74070af972ec533b6e1696df6a062aeb5f86adde594311d45926053c57c14818552ef6f15393a6cb50d5b99d50d13c354a72c3d34a219f0045ee4e6b459418ed44d1be1d43d59a38408a1f853a8c391a39b1a147386e5ce6372084f6353f2b9e32c6d3542f5b1f302adda69b279f043a2626810e215ae9dc1f880df91a11743c18c3d54d161e79d5161a65f1135981e40e55002b0518e21501f9d4200058debb
  | 6, 1 => 0xfc9e1105fc2be4e4fad26babf71dd798f3e0f054f3c96089f16f24baf0b5cf1ceffc58a4e95a8b67e249df60e03a6b0ddf4548b4d9feead0d12d4ba0cf5ba144
  | 7, 0 => 0x18197f5f179f56e01779615f16aed34e166a9abb161ca6fe15fca23615e1007b152fb4ee14e9bf2214e1ea78143cdd42132f3bae1311b1361247350612429a0511b2c035113a18fa10c2f50510a1038e1099bed0107ee1450fa9733d0fa5fd120eb4685e0e262e370e150fb00e02eb100d77f2150d69f8b30bfbc2280ba052fb0b37ca880ac3c2f00a35e04f0a34b8e909ecdd2d09e815d9093deaba087b508f07f0224907b3f6a50703f3cf06a874ac05549b7a052e909a04c274a20377120703037fac02c0323a01db182601b30eda0187ef96018444850173efe300ed565700e3454100bd337000b9ea4b00957acb007c5079007add300078e0bf002d004b
  | 7, 1 => 0x2ed47f692ea7b6542ea2529b2e6cd2dd2e5c60432e5488252de1a7bd2ce16d0d2cc663a72c6000622c566e372bebff812bd80c312b2ee6b12aeb6d2b2adb17f52a77c53e2a23f4e029e3487529c92c4f299da08429118cb728e73446289969d0282ad52b272ca48626897c5b265d76572604191425fe02b425b64e9e256155802559c8a3251ff9a0246cacb823f4142323daaaca237db97122340cba21f2035320ae55402039438d1fb8a6361fb278471f9e8a101ee5c8bd1ede54421e5468921e40eba91e15127d1e0400751df8bd821d0202471ca890f01c71e4881bf5e1041a3cd7d119c335571931313f1930386b190ee44f18b8204618aa48801885cd54
  | 7, 2 => 0x56b3e7e0566de4245667b522556ef3b354c5c3a15452cfc05402e19b53fe502253ba1c825374d844523ac7af515c6a36509bc78750703bbc50447e7d4f9b58fd4d7ce0cc4d6c88044d005ddb4c83a5fa4c6ecdb04c30b8a94c0247bc4bec6c984b4d97c5498c6bec48471d1647c2e0ae472c79c243ea1d8f43d79814436df6ca434e2aa4428bfec142870bdb4255a6e04141bd05412ec88440bd809d4002d3a33f8ec7693ec585cf3ea2494b3e6a8d593dab0aa53cf23fa03b869eb03a34bc2a3943548b37c37a0f377e238236c2c61036269e4a35ecdf8f3504a78034126f5e33f93bed33ad0e6933a1d4ea328181fc31932a86317deec5300cc5472fa77c28
  | 7, 3 => 0x7186e6f8716e1d2071483d0f70bbaed6708c04e070607915705096566ff9f4c36f80bd8a6f73b4f66f25ea806e93a4626e026f156e0268fc6df680d76de910696cf638bd6cf2899a6c5f0b096bc734426bc2002f6b34f9f16b0090816a4092026989366f698741c96937a9b7684f51486747949566f63d1d66e94840666162a16613982b6566451d649f9cbd643aed9764350d72642f99e06403b65763686534630a18df627b2c3c61b207b25ff310fc5f57bf115ec709475e9bfcdb5e4e32655dff6d5a5d8ee80a5d557ca95d379e955d358d865d1cf2565cbea6015cab9ecd5ca274f65ca0c1035b2f385c5ac17ba85a9addfb5a92696657973c49576f32fd
  | 7, 4 => 0x9162ab0990faa9729098c1af9063591e8f6d02cd8f5a87fa8ebddac68dc931fe8d3a47a58d289ce68cadea3e8c7a539a8b5022a48a26b63889187f7188eb7e15886c7074886b0262883da61f875bae168717529286815118867e3c67861c2e0f847892e4845e76be843f769d83337b93828287ca82483f6781c1eef580564e057f79c0247efe8b0a7ebd748f7ea358697e36f1407e0913087d0d2faf7c2e1b827c09507f7c06d0a07bf4820d7ba383877b32273d7b205a2c7abc8ee47aa90424796f77757923b56e789264d878756459786ac26e7840c7567703b2f775f567b0754e146e7501708f749a786574871450744c28c073ea894e73903ccd7352e457
  | 7, 5 => 0xacc1f48fac82173dac65e7a8ac132a3dabbef497ab739c09aa3945d7a9f54c86a9db4af4a94cbc5ba8ba78a9a6eefa16a6a14fc2a5f3afe8a56f79faa5577d20a4c2c051a497090fa3e62296a3bb63e1a3b10deea30fcab5a2c9a55ca1e887fea1bba7cca0c698b2a05b11ed9f7181e09f07a1fc9edb3ba09e5a14da9e57715f9e320b8e9e0341399d7f04d19d6834e89cc802e89cc457d79ca3790a9c2486ca9b92527f9b6d139d9b6abb3c99890587996de2db994f0535984822e497f37a94966ca5c8966891e495bef7c6959d00969596f3559546dfa1953f43a9944352c793da54a193cbe0d293c680bd933d92a992ab6659928f374991e919b991d10b01
  | 7, 6 => 0xc8c84686c61b2b47c56630fac537b917c5330afec5186684c44e8db7c3aba13ac39c7124c3246cf4c2c43e82c2935150c1dcdf04c1d8c557c17e92afc1609695c10feb56c0f11e14c0c99b53bf57f4fcbf40bc43be2daaedbd816734bd3de92cbd339cbebcf52ed7bcb84041bcb49530bc59c526bc21c0afbbe8538dbbc3745abb5d50f6bacbd0f8b9f711bab980fefbb8f8f515b846c6edb7ee2817b77241e9b710088cb6d3c395b6a0808bb5e996d6b5af351fb55bb435b5371cfab530286ab49193e0b430c5d5b3bb917db32dd002b30c7f63b2f389b6b2e6f780b29ba3b2b20a6775b1bb9935b12eba5eafa095e0af750a15af39fd97adb915aead166f31
  | 7, 7 => 0xe59422ace441dd62e4205b86e3e3aaefe3b08f7ce3873068e2ea264ae2e25028e0d99f93e08e32fbe02fe6a6dfc005fcdedfcd84de8dad8fde50faa1de38ced3dd6ea5dadd17d239dc81d057dc198727dba73884d9c529f5d988d2ead92a8695d72631afd6159a45d545c405d4bc6a91d40d082cd3fd2036d3e17c61d3c5372bd39f0defd34bb2d8d28a48fcd12fb3d4d0dc7e4fd0916c12d045cd86d008803ecfe00e55cf765337cf007eb0ce7c4248ce26e691cdc3ffb0cdc1954ecd2dcdf1ccfe52ceccd33dd8cc9c318dcc8bc1fbcc669e25cc3ff22ccbaf31f0cb37e1d1cb214f4fcad384d9ca631999ca4f4871c9e265edc9949b77c952a32ec945605b
  | 7, 8 => 0xff0e5f39fcec1601fc792c06fbccd141fbc92630fb5e3d05faffe4f4fa7ee474fa7e6a0efa71e1f6fa6b5027fa157eacfa06cc4ff9b12052f905cab7f8f48485f8e60afef7fd7f57f7ae3510f76b5307f6bb2139f6819ca5f62a2898f55cc17ef4d822d5f4c3c61ff44badfaf3619473f2b90448f2426102f1ee5b8bf1c787a8f1b034b2eefdf988ee0f2c2aedc161b4edb1d2a7ecc37b31ec9982bdec1a55b1eb477ce2eb27efb9eaf44f31eab89a10ea9f9bb1e9d2a346e984d8d0e8b96856e811a6d8e7d97a98e7151fd0e6c7555ae618b202e603d098e5abbc3a
  | 8, 0 => 0x2d3767d92d137bb42b61d0852b1fd485265163082603f20d25eb3ab625cf8ed225050bbd24582c8420d53b2f20d44a152073dbac1fbbfa2b1f1de2f31ebe6d631eb998df1dedaf2f1d29cf891cf51ab41ca7503e1c92f1f71b5837d81b23c1681a80a4a91a69146e19056fde17beeb92179e925316a9a7d615ecdf7b14e4c63814d87607144d75e4143b447a13e03d4013b0aa691363b45d13525e141203cd3d12034bf41134d98b10cf47f7100673930ee442100edacd9f0e0815b50d35e4690c6a0e1c0c5d09e5090539cd07e8d25007db97c8072f7f9a0703f3cf05dedabf039fa6b5030285c302073845015fae6701203cb500e40cbc0067243900274461
  | 8, 1 => 0x502479b54fd860234f67b15a4ef8d9b44d5b0f1f4d2c78994c52afd94bda97b44bc1e32f4b7de22049d14abc493f1e6c48c49ed0485d3356479eb2bf4750e8494747e7a84729fcca454ab35b451c491b44e8ce4a445c90684210a9cf41bf3ebf416b83fa41533fe14129e34b411db98440fbaa5140bb73743fb6052e3f6bf1183ea9d6383e95daab3e70b6583c72e43a3c47a3c83c44578e3b20111c3a5d6d8d38bf936638b59803379bce513758d8c136703f89360b263134f2412834d5864834a6bbf3348ca9593415ef49331bd8e23271372f316461b031604e143158e5f72f6adf782eeb9d9e2ecb0af82eb4e17b2e5ad0f42de250752d9c2f0a2d4e2c01
  | 8, 2 => 0x726882b6705be07b702538917014b70e6ffb47d66fe334a96ddf9bf86dc9ac696d7021b16b70b38d6aad1ab56aa09af069f7689d6990f250698745fb694327da686b79bd6734e6cc6633c4bb65c297b665a3f96a648b31c763457f72632f3cb56256236e6252acaa61c4ca0961aab76f619d587e6176ff9361437d3a60de9ed75ffebdc45fe8db155fcb7c025f42f66a5e76f40d5e2929975e10b92b5df314645d220a4f5cf92bd15c09abb45bbbe13e5b5f44915b104e755abc8ed05a4f1bf45a3189ca59e3bf54595bcad858afec95587c4011582b812f56bc14ea561caa3e5531749d535bbafb53580fea52f4ce4052c743405200cbb05193eedc5169f3c2
  | 8, 3 => 0x9953801d988a940b9856c76d975d6505973ed5bb971b78fa971576b396c7ac3d9570bdbb948b205493ef512a9315886a924c0e449121e4c890ca03d59016997d8e158a828d7050208ca08ee28c9532ee8c2c63ac8b46ae338a31c0758a2c30a9873a7812869920c38679d8ee863e8dca84554d61841082cd8379858d8366f5eb8335bccb82912c53815e91d78108163e80761e00802e66108028538a7f4e6f717e64327c7e439ce07dbe67387caee35a7b6994847b4f81ea7ae5581c7a915ed17a4a86af7a2aab22796de2c778bbf1df78668a147824a817781bbe8877a9b5ef7761408c7718055975ae762f757c98e97432ac4a73d65445739aba4d73254b11
  | 8, 4 => 0xbc493651ba7e2584ba6412eaba09eb20b94a71c2b8fca74cb873dd03b7f3667ab78bf1b0b7304f88b6e81122b6ad522db655f301b63c66bbb4e46663b4ca53c9b41962a2b3a73663b2fefee4b2eae545b2de2e72b2aee19fb270e6dfb1b9b89cb1969067b1835a13b12b8a76b0ba412eaf29480eaf22ab5cad512624acd12ef0ac857047aba938e9aaab0016aa2928b5a8836763a787170ba7451c10a6132c8fa3a5a005a2dc573ea22ad984a1227608a0580e3aa01ea3699fdffdca9f665d639e80c2f39e7fde839e57715f9ddc40279d7dd3be9d74f3089d4346a79cf57c319c8471599af4a6149abe4f199a24df759a1ae87b99f35381999d40fd99563c29
  | 8, 5 => 0xd9b0c9aad9997548d980a4dad92f797bd7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d6324223d60cd6cfd553ab03d513ef94d4f48d21d49761c3d4950c5cd395ba5ad303e22ad2ef3c3dd2353266d22a196ad134612bd0a04b2cd051f780cfe6cf45cf7e006acf56029bcf2a06eacee4c0d7cdfdc547cd6a2309cd1d64afcd1adb1fccaea0ebcc905a49cb9ed109cb510693caa8a944c9a9074bc95ae30ec954b4f9c93813c2c8056c20c78ef939c5d12534c577fa23c50d2899c4c3a943c4852277c3c94e1ec28f7a3bc24a4dcbc2054b3fc1162fb5c01f313fbffa6377be9151c1bdbf2075bd29a123bcfc50b1bceb6dddbcb08eaabca76cc7
  | 8, 6 => 0xff1600c5fe1aa226fd04dd5bfcfd74c7fcb712e5fc481500fbfa4a8afbd7cab9fba678c4fa3b72c5f9eda84ff855826cf7e6fda7f7705476f6968bb6f5fca222f5d284e5f589f083f4e5aef1f4d26aa8f43ab31cf43262c4f3efffe7f2d80fa1f2301733f1551f9cf062e301efd70c9eefced22eef463ff4eef0d408ee4e9137ec489f2beb9a0147ea35130de8083267e6c9add1e6b6c017e548998ee5439b84e4fa4eb6e4ee52bee49af9b4e3e7eb29e3db6be9dffc3c88dfdbee33dfb16006dfae7212df333469deea97d0ded08536dd999779dd2676c2dc73032bdb9cc1d4da67937eda117184
  | 9, 0 => 0xf7e6f7f4f1b3c92fddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eb34acaf8ad4d2290ac905a35aa83b7fa904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb0136c21e2330be63352efa42272a92cbe429b9032419d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000fffff0f0eeeee0e0fffff0f0eeeee0e0ffffccccffffccccffffccccffffccccff00ff00ff00ff00ff00ff00ff00ff00ffffffc0ffffffc0ffffffc0ffffffc0fffff0f000000000fffff0f000000000ffeeffeaffeeffeaffeeffeaffeeffeaffffffffffffffff0000000000000000
  | 0, 1 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0fffff0f0aaaaa0a0fffff0f0aaaaa0a0ffffff00ffffff00ffffff00ffffff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0033003f0033003f0033003f0033003ffffffafaaaaaaaaafffffafaaaaaaaaaffff0000ffff0000ffff0000ffff0000ffccffc0ffccffc0ffccffc0ffccffc0
  | 0, 2 => 0xffffffffffffffffffccffccffccffccffccffccffccffccfffffff0fffffff00000000000000000ffccf0c0ffccf0c0ffccf0c0ffccf0c0fffff0f0fffff0f0fffff0f0fffff0f0ffffffffaaaaaaaaffffffffaaaaaaaa00000f0fffffffff00000f0fffffffffffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 3 => 0xffff0000eeee0000ffff0000eeee0000ccccccccccccccccccccccccccccccccfff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccc0c0ccccccccccccc0c0ffffffccffffffccffffffccffffffcceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 4 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0f00000f0f00000f0f00000f0f00000f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffeeffeeffeeffeeffeeffeeffeeffee00000000ffffffff00000000fffffffffffffffffffffffff0f0f0f0f0f0f0f0fff0fff0fff0fff00000000000000000ffffffffeeeeeeeeffffffffeeeeeeee
  | 0, 5 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f033333333333333333333333333333333fffffff0fffffff0fffffff0fffffff0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffffffffffaaffaaffffffffffaaffaa00000000ffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffeeffee0000000000000000
  | 0, 6 => 0xffff0000ffff0000ffff0000fffffffff0f0ccccc0c0fffff0f0ccccc0c000330033003300330033003300330033ccccccc0ccccccc0ccccccc0ccccccc0f0f0f0f000000000f0f0f0f000000000ffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 0, 7 => 0xff00ff00ff00ff00f000f000f000f000ffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000f0f0f0f0f0f0f0f00000000000000000ffffffff00000f0fffffffff00000f0ffffff0f0ffff0000ffff0000ffff0000
  | 0, 8 => 0xccccccccccccccccccccccccffffffff00000000555555550000000055555555eeeeeeeeeeeeeeee0000000000000000ffeeffeeffeeffeeff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffccccccccccccccccccccccccfafafafaaaaaaaaa0000000000000000cfcfcfcfcccccccccfcfcfcfcccccccc
  | 0, 9 => 0xffffffffaaaaaaaa0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffff0f0fffff0f0fffff0f0fffff0f0ffafafafaaaaaaaaafafafafaaaaaaaaa0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3f0000000055555555ffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffffffaaffaaffaaffaa0000000000000000
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000cccccccccccccccccccccccc00000000ffffffffeeeeeeeecccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000ff00ff00ff00ff00ff00ff000000000000550055005500550055005500550055ffffffffff00ff000000000000000000ffffffffccccccccffffffffcccccccc
  | 0, 11 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffffccffccffccffccffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fafafafaeaeaeaeafafafafaeaeaeaea00000000ffffffffffffffffffffffffffffffffaaaaaaaaffaaffaaaaaaaaaafefefefeeeeeeeeefefefefeeeeeeeee
  | 0, 12 => 0x11001100110011001100110011001133333030333330303333303033333030f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 0, 13 => 0xffffffffffff0000ffff0000ffff0000ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffff0000000033333333333333333030303030303030ffffffffffffffffffff0000ffff0000fffff0f0fffff0f0000000000000000005050505555555550505050555555555ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 14 => 0x1111111111111111111111111111111100000000555555555555555555555555cccccfcfcccccfcfcccccfcfcccccfcf00000000fffff0f000000000fffff0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeefffffffffffffffffffffcfc00000000fffffcfc00000000
  | 0, 15 => 0xffffffffffccffcc0000000000000000aaaaafafaaaaafafaaaaafafaaaaafafffffffffffaaffaa0000000000000000ff00ff00ff55ff55ff00ff00ff55ff5500000000111111110000000011111111ffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaafffffff000000000fffffff000000000
  | 1, 0 => 0xffffffffeeeeeeee0000000000000000ffeeffeeffeeffee0000000000000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3afafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000fffffffffaaaaaaaaaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0ffff0000
  | 1, 1 => 0xfffafffaffaaffaafffafffaffaaffaafffffffff0f0f0f0ffffffff0000000011111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffcfcfcfcccccccccccccccccccccccccffffffff00000000ffff000000000000000000000000000000000000fffffffffffffffffffffffff0f0f0f000000000
  | 1, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cfff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffaaaaaaaaff00ff00aa00aa00fffafffaaaaaaaaafffafffaaaaaaaaaffffffffaaaaaaaacccccccc88888888ffffffffccccccccffccffcccccccccccccccccccccccccccccccccc88888888
  | 1, 3 => 0xffffffffffaaffaaffaaffaaffaaffaa0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0f00000000ffaaffaa00000000ffaaffaaccccccccddddddddccccccccddddddddff00ff00ff00ff00ffffffffffffffff
  | 1, 4 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c00000000055555555000000000000000000000000005500550000000000550055fefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000ffffffffcccccccc000000000000000000550055005500550000000000000000fff0fff0ff00ff00ff00ff00ff00ff00
  | 1, 5 => 0xfffff0f0ffffc0c0fffff0f0ffffc0c0fffffffffffff0f0fffffffffffff0f0ffeeffeeffeeffeeccccccccccccccccffffffffffaaffaaffffffff00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000fafafafafaaafaaafafafafafaaafaaa
  | 1, 6 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffffccccccccffffccccccccccccfffffffffafafafafffffffffafafafaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffaaffaaff00ff00ff00ff00f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcf
  | 1, 7 => 0xff00ff00ff00ff00ff0fff0fff0fff0fffffffffaaaaaaaaffff0000aaaa0000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff00000000eeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffeeffeeffffffffffeeffee
  | 1, 8 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffff00ff00ffffffffff00ff003333333333333333333333330000000000000000000000000f0f0f0f0f0f0f0ffffffffffffffffffffff0f0fffff0f0ffffffffaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 9 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafaffffff0f0fffff0f0fffff0f000000000f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffff
  | 1, 10 => 0xff00ff00ff00ff00ff00ff00aa00aa00fafafafaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000cccccccc00000000ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000fff0fff0ff00ff00fff0fff0ff00ff00c0c0c0c0ccccccccc0c0c0c0ccccccccf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0
  | 1, 11 => 0xffffffff00000000ff00ff0000000000ffffffffffccffccffffffffffccffccf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000ccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 1, 12 => 0x333333330000000033333333ffffffffffff0000ffffffffffff0000ffffffffffffffffff00ff00ff00ff00ff0fff0fff0fff0fff0fff0fff0fff0fffffffffffff00000000000000000000ccccccccccccccccffffffffffffffff00000000000000000000ffff0000fffffffcfffcfffcfffcfffcfffcfffcfffc
  | 1, 13 => 0xffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffafffafffafffafffafffafffafffafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000ffffffffffffffff
  | 1, 14 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffffffffccffccffccffccfcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0
  | 1, 15 => 0xffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaaff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcfff0fff000000000fff0fff000000000f0f0f0f0f0f00000f0f0f0f0f0f00000fffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 0 => 0xf0f0f0f0000000000000000000000000ffff0000ffffffffffff0000ffffffff000000000000000000ff00ff00ff00fff0f0f0f0f000f000f0f0f0f0f000f000fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffcfcfcfc00000000fcfcfcfc00000000
  | 2, 1 => 0xfefefefefefefefefefefefefefefefefffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000
  | 2, 2 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x3824280c0aa808120104001404090404000a030102018005010242c0c0aa83404140600140e030980400a12010241000501024100c002824100c0880141a020803c00a07070241000506808100c002808120c05801414020482000a070301408005
  | 5, 0, 1 => 0x1701024100c5
  | 6, 0, 0 => 0x684c0416060018260202810320060383426240f00181a130807846006038242c220608580e1302864300061001c26050200182e070f810381e60901c26090400182e02048101e0c60b81c12080e031804090e8581800601024101c06001804090206c180060386826040c801804090783030006
  | 6, 0, 1 => 0x3824100c14801804090a01018006038242c040e0a181402048101e0060384c0a24020018120413878180060384c12010400180e13048202000603834201e1300180e0309820180060384c12160605582e070684c2c0c603834261406001812040f0304a0060b81c26050206580e020482018006
  | 6, 0, 2 => 0x6808080f0600180e09020703c2860381812040f00180e1a09890080060f810381e11801812080e0304600601024081e0605580e1f020b03c0060383426160c80181a02080703c00600008120806001456070684c3c0060b81c26090403185409020703c0c60387c081e14801826020482018006
  | 6, 0, 3 => 0x901c12080e00180e1f020c03c0060b81c1a13080798260904030460060684c04100f00180e0d0b0304c0060381408191300180e09020bc3c0c6038b412140600180e0d098405c0060384c120c0580185a020485818006048101e0c0880181a130b030460060981408191180180e0e048101e006
  | 6, 0, 4 => 0x38d80a040600180409080101e00603834260c1a80180e090b0701815601024100406001824070684c2c0060102408340600180e0d098902c0060382410330600181a020b070180060383426100780180e09040304c00604810381e060c980e0d098201800603824081e060c582402048101e006
  | 7, 0, 0 => 0x1c120420030520070001c12190f0a43000700024383f0f030460070004c120407830460070001c081c060d46e00700048081c0f0dc460070001c12040e0f83c007000800e0902078520070001c1204110305c3a7000f478040e078183b70005c0e0902078182670001c1210020883c3a70001c26090207818157000e412040f0304c0070001c70040e078180070001c3a160e0306e007
  | 7, 0, 1 => 0x1c12040e11c180070001c12040f0a48c0070001c080c170a46e0070001c26050b010180070001c121c0f060004570001c20040f0a46e0070001c1244020703c0070001c38190f0606e0070001c1409020703c0070005c0e090210c3c0c70001c12040e10818007000800e040e0786e0070004c12040f030220070001c12040e078004170001c12220f030303a7000ac0e0d048703c007
  | 7, 0, 2 => 0x1c121602070004f70004c0a040f03046007000f4120421878183b7001381204198643c0070001c9a040f0304c0070001c081c0f0dc8c0070001c121602130380070001c0a0902064520070001c12040f03096007001280e09020703c0070001c3c0c148606e007000480e09020701e0070001c1a090b07032007001240e09020883c0c7000ac0e13048103c0070001c12040f0a400487
  | 7, 0, 3 => 0x1c340912010380070005c0e0902070ac0c70001c12040e1543c00700024084c0e07846007000e42609020781800700024481602070460070001c26090b010320070001c12040f030a80070000812040e0305c0070005c0e09298703c0c7000081210020703c0070001c12040e0b8a4007000f412040e078185170001c1a090b03052007000ac0e09020705c007001400e1f020703c007
  | 7, 0, 4 => 0x5c0e040e0643c377000480e09021703c007000800e09020b03c007000f412530e078183b70004c12040c878460070001c12042d8703c007001687a09020703c0c70013808330f0306e0070001c1259020703c0070001c12042c0703c0070001c12042b87818007000481216020704600700008121c0f0303000700024081c0f08c004f70001c1a130203c180070005c0e09020643c297
  | 7, 0, 5 => 0x8012040e07846007001842e07048103c297001800e09020703c0070001c12042f878180070005c0e040f03052377000480e1304878300070001c125e02070180070001c12040e064ba007000f412040e158183b700024081c060d446007000f4260902078183b70005c0e09020703c457000480e13048105c0070001c1204078304c007000243a160e03046007000800e090b01038007
  | 7, 0, 6 => 0x1c121602070ce0070001c12040e030cc007000f4121c0f030303b7000480e090e0b830007000480e0902070840070001c08300f0306e00700024080c170a4460070002420040f0a4460070001c1216020708c0070002438190f060460070001c264d0207818007001940e09021903c0c7000f412040e0305c3b70018c0e09020703c007000f41210020703c3b70001c1204310703c007
  | 7, 0, 7 => 0x5c0409020703c0c70001c12041983c1800700010380c170dc460070001c0a040f0304c0070001c1a6b0b0701800700040081c0f0dc460070005c0e09020703c5270001c120411078186a7000243c0c14860460070001c12040e078d20070001c5a1304858180070005c560704810381e70001c122402078520070001c120434030520070000812040f030003a7001842e07020703c377
  | 7, 0, 8 => 0x5c240709824081e70001c266f02078180070003412160e030460070001c78040f030520070001c12040e078dc0070005c0e090b01038197001b40e09020703c0070001412040e064460070001c1a13020643c0070001c12042d8c03c007001381216020cc18007000703c0c0c0dc460070001c48040e0786e007000482602048103c00700024081c0f08c004870001c12040e030d8007
  | 7, 0, 9 => 0x1c12040e078e60070005c12040f03052237001842e0704858081c7000480e4d048103c0070005c0e1602070183770001c1204218643c0070001c1216020c0180070004c121602030460070005c240704810382e70001c12040e1c83c007001c42e0704810381e70001c34130b01018007001c012040e078180070005c12040e0643c2370005c0e090b010182970001c12040c8784c007
  | 7, 0, 10 => 0x1e82e0704810381e70001c12043c8703c0070000812040e03c180070001c08430f0306e0070001c2609080105c007001e012040e07818007000480e09020b03c0070001c121c0f1dc300070001c12040e078ec007001842e09020703c2370005c081c0f0306e2370002408300f030460070001c12040e1d4180070001c1a09080705c0070004c12040f030e80070005c2407048703c187
  | 7, 0, 11 => 0x1c12042b030520070001c12100207084007038242c040e030007f80001c12040e078fc0070005c0e09020701e0c70001c12040e078007d70001c1204110643c3a70001c12530f03052007001381204260cc3c0070001c127c020703c0070001c12040e078f60070001c1413048103c0070001c2609060b8300070001c260902108180070002448040e0784600700024081c3403046007
  | 7, 0, 12 => 0x3426040f030460070005c0e0d04840381e70001c08190f0a46e0070001c12160e031040070001c1216020304c0070001c26090207902007001840e13048103c007000800e1f020703c0070001d000902078180070001c121d0b08818007000f0081c0f03046007000000e0d098403c0060001c121c21030300070001c12040e10018007000480e090e0fc3c007000480e13048101e007
  | 7, 0, 13 => 0x5c0e1304840081e70001c12040f210520070001c12040e078ce00700024081e0609846007000b4040902078180070001c12160210c180070001c12040e079060070001c12040e2045c007001840e09020705c0070004c04090f030300070005c0e09020703c7770005c121602070182370001c08220f0306e3a70001c12040f0a4004570004c0409020305c0070004c0409080103c007
  | 7, 0, 14 => 0x1c12040f0a4a400700024081c0f031123b70005c0e0908010382e70001c120444078183a70001c12040e078008770002408430f03046007000ac0e0902078520070005c0e1304878181870001c12160207000867000280409020703c0070001c120442878180070000812040e0643c0070001c121c0f20430007000480e13028103c007001840e090e078300070005c0e1304810182e7
  | 7, 0, 15 => 0x1c121d12058380070001c1a130b070180070001c128f020703c007000ac0e040e0786e0070005c0e090e0305c1870005c0e0902070840c700238120419878180070001c12040e078008d7000800e09020c03c0070001c9a09020305c0070001c9a09080103c0070001c12040e079180070001c12040e22c180070001c26050207032007000f4128a020703c0c70000812040f03052007
  | 7, 1, 0 => 0xf412040e108183b7000f412040e0643c3b70001c341302078180070001c1293020703c00700024a61c0f030460070005c2602048103c0c70001c121602088183a7000480e09020706a0070001c12040e079240070001c12160206452007000480e090e858380070001c12910207018007000480e0902071200070001c04090203c180070001c260902030cc0070001c9a090f03030007
  | 7, 1, 1 => 0x1c12164b070180070001c6c090207818007000f412040f030523b7000480e09020b8520070001c12044a878180070002408220f030463a70005c0e09020703c8170001c121602070004570001c12044a0703c0070002408190f0a4460070001c260904010180070001c121d0e0306a0070001c1a040f0304c00700024081c2b030460070001c2c040e0646e0070001c12043a8304c007
  | 7, 1, 2 => 0x1c26090783030007002600e090b07018007000480e1c0f0606e007000103c0c148dc46007001c0260902078180070001c12040f0312e007000f412040e10818007000f412040e079023b7000f4081c0f0306e3b7000480e040e0b86e0070001c2609080101e00700024081c0f08c00457000480e090f0a4300070001c12221f878183a70001038190f0dc460070001c2c04060a46e007
  | 7, 1, 3 => 0x24081c0f148460070002408330f031360070001c2609021d418007001382409020cc3c007000ac12040e078460070018c2e0704810381e70005c0e0902188381e70005cc00704810381e7000480e0d048583800700024081c0f08d340070001c12040e2643c007001400e13028101800700008121602070180070001c1a0912058380070005c0e4d048103c0c70001c12040f1f84c007
  | 7, 1, 4 => 0x4c04090203c180070001c26090407018007000480e130485808007001e0260902078180070001c12a00e078180070001c260902078004f70001c121d0b0cc180070001c1a090e0306a0070001c120407830520070001c129f020703c0070001c2605080103c0070001c2609021303c0070001c260912058080070001c12040f0313c0070001c12040e2743c0070001d38040e07818007
  | 7, 1, 5 => 0x5c0e13048101e0c70005c2407020703c377000480e09020c03c0070001c124c0e078300070001c2609020306a00700048260902078460070001c1a090807852007000f4121602070183b70001c12040e0b8004f70001c26090e858180070001c340902070320070001c1204260705c007000242c040e064460070001c12040e07800a170005c2407048103c2970001c26050f03030007
  | 7, 1, 6 => 0x58081c060dc460070001c12040e0f8840070001c12040e0794a0070001c26090c878300070001c12040e078008670004812040e0b8460070001c1204520703c007000800e13048103c0070028c12040e078180070001c12040f1dc52007000f412040e07818a270001c121c0f060004f7000242c04060a4460070001c260902078fc0070005c0e090e0fc3c0c70001c12042187818007
  | 7, 1, 7 => 0x4090203c18006002ac0e09020703c4f700024081c0f03154a97000800e090e078300070001c2609020788c0070001c1210020b8520070001c1204540703c0070001c1c09020703c0070001c12040e064840070003404040e078180070001c12160229c1800700048121c0f060460070000812040f030006a70004c040502078180070001c12040e07800a67000480e0902070d0007
  | 7, 1, 8 => 0x1d5e090207818007002b804090207818007000480e0d098103c0070005c0e0902130381e70013804090207818007000282602048103c0070001c12040e0b8004870005c0e0912058081c70001c12040e0b88c0070004c0409020643c0070001c20040e0b86e0070001c120c170a4300070001c120421030520070001c12040e2b43c0070005c0e13028103c0c7002b00e09020703c007
  | 7, 1, 9 => 0x5c0e090e858380c70001c0a090e06430007000480e09020784c0070005c0e1304810321e7000800e05048103800700024081c07830460070001c1a6b080703c0070001c12040e2c4180070001c12040e078181570001c12040e109020070001c12040e2c0180070001c121c0f0608c0070005c240704858081c70001c380c170606e0070005c0e09020703c4f70001c081c210306e007
  | 7, 1, 10 => 0x3412100e07846007000480e090210c3c0070001c12b70e078180070001d6c090207018007002d40e09022d03c0070001c121602070ee007001381204198305c0070001c12b3020703c007001381210020cc3c0070001c12040e079080070005c0e0902070183570005c2409020703c2370001c1216022c8180070001c12040f2045200700024081c0f03022007001840e090207852007
  | 7, 1, 11 => 0x1c78042187818007001842e0709824081e70005c0e09020305c2970001c12040e0797600700024081c0f1dc460070005c0e09080103c2970001c1a09120703c0070005c0e090e0643c18700024081c0f08d740070001c12040e07972007002e00e090b010380070001c9a09020643c0070001c081c0f2046e0070005c400704810381e7001840e040e0786e0070013812330f03030007
  | 7, 1, 12 => 0xe412040e078180070001c2609120103c0070001c12bf0e078180070005c0e09020703c487001842e0704810382e70001c1204160643c0070005c0e09020703c4670001c12be020703c0070005c0e040e0305c3770005c0e10020703c3770001c12040c974520070001c1210020c03c0070004c1204060b8460070004c12100207846007002f412040f031780070005c0e090f03052187
  | 7, 1, 13 => 0x1d8409020703c00700008121d02078180070001c12040e30418a27000000e0d0985818006000480e0902070ac0070005c0e050481038197001842e07048703c1870001c1204111a0183a70002420040e0b846007000f40e09020703c4f70005c0e1c0f030303770001c12300f03030007000480e09298703c007000000e1302810320060004c121e06060460070001c12046007818007
  | 7, 1, 14 => 0x1c123f0f03052007000480e040f0a46e0070005c0e1304858080c70001c12040e0318a0070001c26090a010180070001c12040f031883a70001c12160207102007001840e090b010380070005c9c09020cc3c0c70001d860902078186a7001c40e09020703c0070004c04090b0101800700024380c17060460070005c0e0d04858380c700024081c2103046007000480e09020883c3a7
  | 7, 1, 15 => 0x1c9a090b010180070005c0e09020c03c0c7001e80e09020703c0070001c0a0912010380070001d960902078180070005c260902078182370001c5a090b070180070001c120453878180070001c1a13020305c00700024081c0f204460070018412040e078460070002408ca0f031920070013812040f031900070001c12160e030002170001c12040e0798e007003180e0d0987818007
  | 7, 2, 0 => 0x5c0e0902070d00c70001c081c0f0319e0070004d460902078180070001c121e060604c0070001c121c0f0319c0070001c1a130b078180070005c12040e0305c2370005c1210020703c2370001c12042195818007000480409020703c0070001c12040e0319a0070001c1204060b84c0070001c1210020784c0070001c120411078182170001c125321878180070001c12040e07998007
  | 7, 2, 1 => 0x24081c68830460070001c121d0b07032007000480e090b010520070001c12040f0a4004f70001c260e048103c00700034260202078180070001c120426078520070001c12430f03030007002602e0704858380c70001c12240b010520070001c120468078180070001c1204218305c0070001c12100210c3c0070005c121c0f030302370005c0e0912010381e70013412040f03046007
  | 7, 2, 2 => 0x480e16020706e0070005c0e0d098103c0c70001c121d0b0305200700024081c0f030e80070001c12040e079ac0070001c081c0f0dc004f70014012040e354180070001c12040f031a8d370000812040f0304c007000487a09020703c3b70001c084c0e0786e0070005c0e3c020703c0c70001c4816020706e0070001c12d20b070180070001c12045907818007000000e130482018006
  | 7, 2, 3 => 0x1c121c0f031b4007002e00e09020703c00700365b009020703c0c70001c1204060a46a0070004812040f0a446007000480e096b8703c0070001c1a13080703c007
  | 8, 0, 0 => 0x3824081c0c878003a803825c0040e078180080382408df0e078180086f01c1216020701800803824081c6e878180080001c121c060b8300070001c12040e1081800703824081c6e0781800863024081c0f030460080001c1210020705c00703824081c6d8781800803b0c2609020781800803824081c0f031540080001c26090f030300070901c0a09020703c00803824381e060a430008
  | 8, 0, 1 => 0x2801c1210020703c008270480e09020703c0080481038330f030460080b8f40e09020703c0c80001c12040e079020070384c12160207018008001840e09020703c00703824081e060a4003a80386812040e078180087101c12040e0781800803824081c0f031c200804858081c0f030460080004c040902078180072801c2609020781800827024081c1987818008038242c040e0cc18008
  | 8, 0, 2 => 0x384c12e502078180085e81c12040f0305200803824081c0f031040080005c0e0902070182e70005c0e0908010381e7038243a04110781800803825c8040e0781800803824081c18078180080901c12040e0784600809824081c0f030460082801c121c0f0303000803810381e060dc003a803824081c0f03000e380005c0e13048103c0c70b81c12040e0781829803824081c0f03136008
  | 8, 0, 3 => 0x38141210020703c0080901cd609020703c0087405c0e09020703c0c803824081c0f031ce0080901c12040e2d03c0080b81db009020703c0c82801c0a0902070180080901c12040e078004f803825ca040e0305c0087301c12040f030520083281c12040e078180080005c0e090e0781818703824081c21078180080001c9a09020781800703824081c0f031780087301c12040e0643c008
  | 8, 0, 4 => 0x480e040e0786e0070901c121d020703c00803811d21c0f0306e0080b81c12040e0643c008100480e09020703c00803814121c0f030300080383426040e078180080901c1204110703c008038242c040e030003a8000480e0902078520070b9400e09020703c0c80384c12040f030006a80382408e90f030520086c81c12040e078180080382408220e1a01800803824084c0e0cc3c008
  | 8, 0, 5 => 0xb81c12e5020703c0c803824081c21878180080b81c081c0f0306e0080901c12040e078003b80901c12040e0788c0085701c260902078180082701c2609020781800803824081c0f3ac1800803825d410020703c0080b81c12040f0305200803824081c0f0304c00803824081c0f0318800804810381e0608c003a80b81c12040e1903c0c82701c120419878180080001c26090203c18007
  | 8, 0, 6 => 0x3824081c0f031dc0080b81c0a09020703c0c82701c121c0f030300080382408ed0e07818008280f412040e078180080001c260502078180076f01c12040e078180087301c121602070180082701c12040e0305c0080384c12040f0304600803824081c0f031120082701c1210020703c00803824085d0f030520087601c12040e078180083085c0e09020703c008038252c040e07818008
  | 8, 0, 7 => 0x1c2609020643c0077801c12040e0781800803824081c0c878520087781c12040e078180081e81c12040e0643c0080901c1a09020703c008000480e090b010380070001c12040e078004f7038242c04748701800803824381e06060460080001c1204260703c0070001c12240b0103800773024081c0f030460084c01c12040e0781800803824081c060b8460080382420040e07846008
  | 8, 0, 8 => 0x39ac12040e0305c008039ac1210020703c008630480e09020703c0081e81c081c0f0306e008000800e09020703c0070384c1204110781800803824081c0f030005180b81c12160207018008038243a0419878180080001c12040e0306a0070004812040e078460071e81c12040f0305200804811d21c0f030460080001c121d0b070180070901c12040e3043c0080382408220e078183a8
  | 8, 0, 9 => 0x2d01c12040e078180080001c121e060a43000703825e81602070180080382408f30e078180080382408220e0305c008038242004110703c008039ac121c0f0303000803824081c0f031e40080b824081c0f0304600803824081c0f031e20080001c1204060b8520070001c121002078520070384c121d02078180080b9380e09020703c0c803810381e060a46e0080001c121c0c87830007
  | 8, 0, 10 => 0x393412040f030520080001c0a09020703200704810381e0608c00a980901c1216020703c0080001c381e060606e00703bdc12040e078180080384c12040f030003b80001c12040e0780048703824441c0f030300080001c12040e0788c0070001c081c060b86e007038243a040e0305c00803824081c7b078180080001c20040e0786e0070b81c12040e078182387a81c12040e07818008
  | 8, 0, 11 => 0x38242c040e030520081e81c121602070180080901c2609020703c0080005c0e0902070321e703825f4040e0781800803824081c7c878180082801c12040f03052008001381204198781800703824381e06060003b8038243a160e0781800803be012040e078180080001c1a090b070180070901c12040e0cc3c00803824081c060b8003b803824081e060a400d380382420040e078003b8
  | 8, 0, 12 => 0x383412040e0305c0080004c12040f0304600704810381e060a44600803824081c0f354180080384c1204608781800803825ca040e0643c0080b81c1204110703c0c86301c1a090e078180081e824081c0f030460082801c12040e304180080005c0e0902078182975e81c12040e078180080382408220f030003a80b81cd609020703c0c82801c081c0f0306e0080001c26090b01018007
  | 8, 0, 13 => 0xb81c12040e078183b80382438c10f030300087e8480e09020703c0080384c12040f0304c00800024081c060b8460076301c260902078180080002420040e0784600704bf0081c0f030460080382420040e3043c0080382408fb0e0781800803825ca040f03052008001842e0704810381e70005c0e040e078183770b81c121d020703c0c80001c120418078180077105c0e09020703c0c8
  | 8, 0, 14 => 0x1e81cd609020703c0c80382409000e078180080380812040e078180080384c121602078180080901c12040e078003a82801c121602070180083285c0e09020703c0c8038244810020703c00803825fe040e0781800803bf812040e078180086301c12040e0305c0080381412040f0305200800024381e06060460070383412160e0781800803b94081c0f0306e0080001c1224020703c007
  | 8, 0, 15 => 0x1e824081c0f030003b803824081c2e878180080b81c12040e3043c0c80001c12040f0304c0076c85c0e09020703c0c88101c12040e0781800803824081c198305c0080382420040e0cc3c00815b180e09020703c0082701c12040e0643c0080b81c1a09020703c0c80005c0e090b010380c728024081c0f030460080001c1a1302078180070384c1204198781800803824081c0f03202008
  | 8, 1, 0 => 0x730480e09020703c00803824081c0f030002180001c1204218781800703824081c818781800804810381e0608d920081e81c12040e078183b80384c12040e0305c0080384c1210020703c008158480e09020703c0080382438330f0303000803824081c0c878460082701c12040f030520080005c12040e0781823703825e8040e078180085a8480e09020703c00803824081c0f03000a98
  | 8, 1, 1 => 0xb81c1216020703c0c803824081c0f0320a00802824081c0f03046008558480e09020703c0080901c1204748703c00803824081e063505200804811941c0f0304600803810381e060dc460080381412160207018008038b412040e0781800804b94081c0f030460080384c121c0f0303000803824081e060a4460080bb180e09020703c0c82701c081c0f0306e00803824081c8207818008
  | 8, 1, 2 => 0x3be02609020781800883024081c0f030460080384c12040f030003a8039ac12040f030520080b8480e09020703c0081001c12040e0643c00803825f8040e078180084c05c0e09020703c0c80382408220e0643c0080382514040e078180080001c120411078183a70b81c12040e0cc3c0c80001c12040c878520070980812040e07818008039ac12040e0643c0080382408330f030003a8
  | 8, 1, 3 => 0x3824081c0f030010780001c081e060a46e007038243a040f03052008101400e09020703c00803824081c060b8003a80382420040e078003a803824081c0f0319000803b0c12040e078180082701c121602070180080382408220f030520080b81c2609020703c0c803825a4040e078180080001c12040e07800457630f412040e078180080001c081c0c8786e007038243a040e0643c008
  | 8, 1, 4 => 0x8401c12040e078180080001c12040e078a400703825c8040f03052008000ac0e09020703c00703824081e060a4003b87401c12040e0781800803824081c0f03000d3803874081c0f0306e0080393412040e0781800827024081c0f03046008038242c040e0304600803824381e06060003a803824081c21030003b803810441c0f0306e00803824081c0c878003b803b6012040e07818008
  | 8, 1, 5 => 0x90f40e09020703c00803824081c860643c00803824081c32078180080001c121602070320077301c12040e0305c0087301c1210020703c0080382616040e0781800803824081c0f204003b803824081c44078180081581c1210020703c00803824081c0f030010a803810381e060dc003b803824081e060a5780082481c12040e078180080000812040e07818007038261210020703c008
  | 8, 1, 6 => 0x3824081c0f030010d800024081c0c878460070383412040f030520080b81c12040e078183a803825c01602070180080001c12160203052007039bc12040e0781800803824081c0f03192008039ac12160207018008000480e13048103c0077301c121c0f030300080384c120474878180080901c12040e078520080481038db0f0304600804810381e062a8460080383412040e0643c008
  | 8, 1, 7 => 0xb81c260902078180086301c12040e0643c00803825d21c0f0303000800024081e060a4460070001c2c040e0306e00703868121602070180080382408c10f0305200835824081c0f030460088701c12040e07818008000f412040e078183b7000480e09020705c0070384c04090207818008038242004748703c0080384c12040e03c180081e81c78040e07818008038242c041107018008
  | 8, 1, 8 => 0x384c0a040e0781800803824081c0f03000a280b81c121c0f030300080b81c12040e0305c00803824441c1f87818008038242c040e030003b80b81c1210020703c0086301c12040f0305200800010381e060dc4600704874081c0f030460080382448040e0643c0080381038c10f0306e0082801c1204180781800804810441c0f030460080382408ca0e07818008000480e090e07830007
  | 8, 1, 9 => 0x384c12040e0643c0080005c240704810381e70382408330f030520080b81c1204748703c0c803824090f0e0643c00803834d6040e07818008038b426090207818008038242c040f0305200803824081c198643c008280480e09020703c00803c1812040e0781800804810381e0608c003b803824081c0f030006a80bb980e09020703c0c81e81c120421878180086301c081c0f0306e008
  | 8, 1, 10 => 0x1e81c1210020703c0080001c12040e078ee0070901c12e5020703c00806824081c0f03046008000242c040e030460070384c12040f0305200803c4012040e078180080381038330f0306e0081e81c12040e15818008038242c040e304180084701c12040e078180080001c1a09080703c0071e81c260902078180085701c12040e078180081e81c12530e0781800803858081c0f0306e008
  | 8, 1, 11 => 0x3824081c0f031a80081e81c121c0f030300080001c2609020305c0078901c12040e078180080001c2609080103c00703824081c060b8520080382420040e078520080481038c10f0304600803c4412040e078180081e81c12040e0305c008
  | 9, 0, 0 => 0x3824081c0f030003a80384c12040e0781800803824081c1987818008038242c040e078180086301c12040e0781800800024081c0f0304600703824081c60878180080383412040e078180080001c1216020701800703824081c0f030003b80001c081c0f0306e007038243a040e078180080382408220e078180080001c12040f03052007039ac12040e078180080001c12040e0643c007
  | 9, 0, 1 => 0x3824081c0f030460082701c12040e078180080381412040e0781800803825ca040e078180080005c0e09020703c0c72801c12040e078180080001c121c0f030300070001c12040e0305c0070001c1210020703c0070001c2609020781800703824081c0f030520081e81c12040e078180080b81c12040e07818008000480e09020703c0070382408e90e078180087301c12040e07818008
  | 10, 0, 0 => 0x1c12040e07818007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0xfff000000ffffffc0000000000000000f000000ff03f3f3f7efc0ffc0ff01f8fc000f3ffffffff0cf000000000fff0003fffc000fff0000ff0000fff0003fffffffffff000000000000ff0000000000000e3800f1c6ffff0cbfffff7efffffffffffff000000000000000000
  | 0, 1 => 0x3c3c3c78f00f00000f000000ff033333366cc0c000ff0000fff0003ffffffffff0e3800f1c6e38f0cb3333366ccacfffffffff000fffc00003870000e3800f1c6e38ffcb3333366ccac000ff00000000003fffffff0000000000000fff0003ffffc78ffff
  | 0, 2 => 0xfffffffffffffffffffc00001f8fff00f3ffffc78ffff000fffe000000000000000000000000000000000003ffffc78ff0f000fffe00000ff03fffffffff0ffff00f1c6fffffff3333366ccacffffffffffff00fffffffffffffe3800f1c6ffff0cbffff366fffc
  | 0, 3 => 0x3f3f3f7e0000fc00001f8fc000f3c3c3c78f0cf000f0fe00fffff03fffff80ffff000f0fe00000ff03fc03f80ff0ffc0000000fc000f3c3c3c78f00ffc0ff01f8fff00f3fffffffffffff800f1feff8f0fbf3f3f7efceffffffffff000fffc0003fff000f
  | 0, 4 => 0xf01ff000ff0003fc07f00f0fff0001fffff00fc000000000f0ffff0fe00fff00fffc03f80ff0fff800f1feffff0fbfffff7effff000ffffff0000003ffffffffffffffffffff000ff03fc03f80ff0f000f0fe00000000000000000000fff00f1feffffffff3f3f7efcef
  | 0, 5 => 0xfff0f01ff000ff03fc03f80ff0f03ffffe0703fff0c3c3c3870f30000fffe00fffff03fffffffffff00000f000000ff03f003f00fc0ffff00f1c6fffffffffff366fffc000ffffffffffffc00000000000fff0f01fffff00fc03fc07f00f0fff00f1fe000000000000000000
  | 0, 6 => 0xfff00ffffffffffc0000000ffff000000000000ff03c3c3c78f00f03ffffe07000ff0c00003870000000000000fc00003c3c3c78f0cf000000000000ff0000000000000fff0000000000003fffffffffff000f0fe00fff00fc03fc07f00f0000000000000ff03c003c00f00f
  | 0, 7 => 0x3fc00000ff00fff00f1feff8f0fbf3f3f7efceffffffffffffffffc00000000000000ff0000000000000000000000fff000000000000000000000000000f0fe00000000000000000000fff0001ffffffffc000000000f0000ff00000000003fffffff0000
  | 0, 8 => 0xfc00001f8fc000f3fffffffffff000ff0e390000000ccccc993353ff800f1fe000000000000000000ff800f1fefff0003fffc000fff0000f0fe00000ff0000000000000fff0001f8fc000f3c3c3c78f0cfe3800f1c6000000000000000000fff0001f8fff00ffc3c3c78f0cf
  | 0, 9 => 0xfff00f1c6000000000000000000ffff0fe00ffffffffc03f80ff0ffffff01fffff00fffffffff00f0e3800f1c6e38ffcb3333366ccacffffffffffff00fc3ffc3ff0ff0000ff0e39fffffffffffffffffffff0f01ffffffffffffffffffffe3800f1c6000000000000000000
  | 0, 10 => 0xf0fe00000ff03fc03f800000fc00001f8fc000f000000000000fff00f1fefc000f3c3c3c78f0cffff0f01fffff00fc00000000000000000000fff0000000000000001c7ff0e390000f340000c990003fff000000000000000000000000fff0001f8fffffffc3c3c78f0cf
  | 0, 11 => 0xf00000000ff03fc03f80f00ffff0001f8fff00f3ffffc78fffffff0f01fffff00ffc3ffc7ff0ff000f0fe00000ff033003300cc0ce3800f1c6e38ffcbf333f66fcaf000fffffffffffffffffffffffffff00f1c6ffff0cb3333366ccacff800f1feff8fffbf3f3f7efcef
  | 0, 12 => 0x7ff0e010000f0400000810000000fffe00000ff003c3c3870f00000f0fe00ffffffffffffffffff000000000000ff03fc03f80ff0fe3800f1c6ffffffffffffffffffe3800f1c6e38ffcbff33fe6ffafe3800f1c6ffffffffffffffffffe3800f1c6fffffff3333366ccac
  | 0, 13 => 0xfffff00000000003fffffff0000fff00f1fee38f0cb3333366ccacfff00f1feffffffc0000000000003ffffe07000ff003c003800f00fffffffff0000003fffffff0000000fffe000000000000000000001c7ff0e391c70034ccccc993353fc00001f80000003c003c00f00f
  | 0, 14 => 0x7ff0e010070f040c0c0810310000ff0e391c70f34ccccc993353fff0001fffff00ffc3c3c78f0ff000fffe000000003fffffffff0fe3800f1c6e38ffff3333fffccaffff00f1c6000ff033003300cc0cff800f1fefffffffffffffffffffc0000000fc0fff000000000000
  | 0, 15 => 0xfff0001f8000000000000000000fff00f1ffffff0ff3333366ccfcfff00f1c6000000000000000000000ff0e39fff0003fffcc99fff3000ff0e0100000000c0c0810310fff00f1c6fffffffffffffffffffff00f1c6e38ffcb3333366ccac000000000fffff0000000000000
  | 1, 0 => 0xfff00f1fe000000000000000000ff800f1fe000000000000000000000fffe07000ff03fc3ff87ff3ffff00f1c6ffff0ff3333366ccacfff00f1c6e38f0cb3333366ccacfff0f01ff00000fc000007f0000fff00f1c6e38f0cb3333366ccac000fffe00000ff03fffffff0000
  | 1, 1 => 0xe3800f1c6fffffcbffff366fffcffff0fe00ffffffc00000000000007ff0e01000000000000000000e3800f1c6fffffff3333366fffffc00001f8fc000f3c3c3c78f0cffff0000000000000000000000000000000000000003ffffffffffffffffffff000ff0000000000000
  | 1, 2 => 0xfff0001f8fff00fc03c007800c0000f0fe00fff0003fffc000fff0000f0fe00000ff03fc00000ff00fff00f1c6fff00033330000cca0e3800f1c6fffffcb3333366ccacfff00f1c6fc000f30303060c08cfff0001f8fff00f3c3c3c78f0cffc00001f8fc000f30303060c08c
  | 1, 3 => 0xfff00f1c6ffff0cbffff366fffcfff0f01fffff00ffffffffffffffff00f1c6ff8f0fb3333366ccac000ff00000000003fffffffffff0000f01ff000000003fc07f00f000000f1c60000003ffff366fffcfc0ff0ff9fc000f3cfcfcf9f3df000000000ffffffffffffffffff
  | 1, 4 => 0xff03fc03c00ff0f000ff0e39000000000000000000000ff0e3900000000000c990003ff800f1c6ff8fffb3333366ccacfff000000000ff0000000000000fff0001f80000000000000000001c7ff0e39000000000000000000000000000fff0003fffc000fff0
  | 1, 5 => 0xff0000000ff03ffffffff00fffffffe00ffffffffffffffff0fff800f1fefc000f3c3c3c78f0cffff00f1c6ffffffc00000000000ffffffffffffffff3333366ccacfffffffff0000003fffffffffff000ffffff000000000000000000e3800f1c6e38ffcbff33366ffac
  | 1, 6 => 0xfff0003ffffffffffffff0001f8fc000f3c3c3c78f0cfffff0ffc6fffffffff33fe6ffaf00000f000000ff033003300cc0cfff00f1c6fff0003fffc000fff0000f0fe000000003fc03c00ff0ffff0001f8fc000f3c3c3c78f0cffc00001f8fff00ffc3ffc7ff0ff
  | 1, 7 => 0xfff00fffffc07ffff0fff00f1c6000000333333660000fff0f01ffffffffc03fc07f00f0fff000000fff00fc00000000000e3800ffffe38f0cb3333366ffff00000f1fe0000003f3f3f7efcefe3800f1c6e3fffcf3f3f3e7cfbcfff00f1feffffffffffff7effff
  | 1, 8 => 0xe3800f1c6e38f0cbffffffffffffff000000ffffffffffc000fff003ffffe0703fff0c00000000000000000000fff00fc03fc07f00f0fffffffff000ff03fffffffff0ffff00f1c6e38f0cb3333366ccacffffffffffc000f3c3c3c78f0cf000f0fe00000ff03fffffffffff
  | 1, 9 => 0xfff00ffffffffffc00000000000fffffffff000fffc00000000000000fffe0703fff0c3c3c3870f30e3800f1c6ffff0ff33ff37fccfc000fffe00000ff0000000000000000ffffff000ff03fffffffffff000f0fe000000003fc03f80ff0fffffffffffff00fffffffffffff
  | 1, 10 => 0xfff00033330000cca0e3800f1c6e38f0cb3333366ccacfff000000fc000f000000000000ffffffffffff00fc03fc07f00f0fff0f01ff000000000000000000000000000fffff03fffc000fff00000001f80000003c3c3c78f0cf000f0fe00000ff03c003c00f00f
  | 1, 11 => 0xfff000000fff000000000000000fff0001f8fffffffffffc78ffff000f0fe000000003fc00000ff00000f0fe000000003fc03f800000fc0fffffffc000f3ffffffffffffffffffff000ff000003f80000ffff000000ffffffffffffffffff000000000ffffffc00000000000
  | 1, 12 => 0xfffe0700000003c3c3870f30fffff0000ffffffffffffff0000ffffffffffff0003fffc000fff0fff0f01fffff00fffffc07ffff0fffff0000000000000000000000fc00001f8ffffffffffffffffff000000000ffffffc0000000fffffc0f0fff8ffffff3ffffff8ffff
  | 1, 13 => 0xfffffffffffffffffffc000fff000000ffff00000000000000ffffffff0fe00000ff03fc03f80ff0fffff0fe00ffffffffffff80ffff000f0fe000000003c003c00f00fe38f0ffc6fffffcbfffffe6fffffc0f0fff8fc0fff3ffc3ff8ffcf000ff0000ffffffffffffffffff
  | 1, 14 => 0xff0000000ff03fffffff0000fff000000000ff0000000000000fffff01f8fffffffffffffff0cfffffffffffff00f3ffffc78fffffc00001f8fc0fff3c3c3c78f0cf03f0f000703f000c003c007003000000000003fff0c3c3c3870f30fffffffffffffffffc03f80ff0f
  | 1, 15 => 0xfff000000fff0003fffc000fff0ffffffffffc000f3ffffffff0cfffffff1c6ffffffffffffffccac000fffffffff0003fffffffffffffffffffffc0fff3ffc3ff8ffcf000000000fffff0000000000000000f00000000ff03fc03f800000fc0fffff8fc0fff3fffffffffcf
  | 2, 0 => 0xffffff0000003fffffffffff000000000000fffc0003fff000f000000000000ff03fc00000ff00fc0f0fff8fc000f3c3c3c78f0cffffff0000fffffffffffffffff0000ffffff00000000003fff000ffc0000000fc0fff000000000000
  | 2, 1 => 0xff8f0fffeff8fffbfff3ffeffefffff0fff8fffffffffc3ff8ffcffc0f0fff8000000000000000000fffffffffff8f0fbf3f3f7efcefffffffffffffff03fffff80ffffffff0fe00000000000000000000fffffffffffff0cbffff366fffcfffffffffffffffffffffff0000
  | 2, 2 => 0xffffffffffffffffc3c3c78f0cf000fffe000000003fffffff0000ffffffffffff0003ffffffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff888800ffffffd55555ab5505b6dbbfb6c6dbfffff7f7ffffd0ffe4ff53fcfd255ffffffffff0cf492442493fff2203fffc000fff0ff6ff77fffff77fffffffffffffb6d8888006dbfffd55555ab5505ffa77f7ffffff3fbfffff7efffffffffffff9248802aaaaa54aafa
  | 0, 1 => 0xb402213686c011f3c3c3c78f00fb6d99f9446dbffff77777efdd0ddb6ff65b7fff66afffffffffff0e3811f1c6e38f0cb3333366ccac02d99c804000cc0c00003870000f7d99f9c6efbffff77777efddad924ff412449244affffffff0000fd26637fbfff33f3ffffc78ffff
  | 0, 2 => 0x6db77fd55555ab5505fd26637fbfff33f3ffffc78fffffffffffff9248802aaaaa54aafab406637686db33f3ffffc78ff0fb6dffff6c6dbfffffffffffff0ffff99f9c6fffffff77777efddad4927777ff9240002aaaaa54aafaeba55f5d7ffff2cbffff366fffc
  | 0, 3 => 0x924bb412449244aff7f7fff0000fc02213f8fc011f3c3c3c78f0cf6dbf4fedbfffff53fffff80ffff249f0fe48249ff53fc03f80ff0ffc0221368fc011f3c3c3c78f00fff6ff77fffff77fffffffffffffff833f3feff8f1fbf3f3f7efcefb6dbbdb6c000ddfc0003fff000f
  | 0, 4 => 0x2498789b7249ff5156a95d455f54920000939240000000000000f0db6787648db600aea956a2baa0affa77f7ffffff3fbfffff7effff0007777ff0000002aaaaa54aafafffffffffb6dff53feabfd4ffff6dbf4fedb9248802aaaaa00aafafffbbfbfeffffffff7f7ffffdef
  | 0, 5 => 0xdb60f01b7b6d775156a95d455f503fddec0703fee0c3c3c3870f30fffffffffffffffffffffffffff249b0fa48249ff53f403f80fd0ffffddfdd7fffffffffff7effffd0007777ff6db77fffffffffffffdb60f01b7db600ac03fc07f00f0fffffffff9248802aaaaa54aafa
  | 0, 6 => 0x6db00bedbb6dbb500000000ffffb6daa9b686dbffffd7d7dfbf50f02d99c804000cc0c00003870000fc02213f8fc011f3c3c3c78f0cf249808800249ff5154015805505fff888800924880000000000000249f0fe4849288aea956a2baa0a249a09a48249ff53d403d80f50f
  | 0, 7 => 0x492442493b6d2203fea8000fff0fffbbfbfeffcf9fbf3f3f7efceffffffffffffffffffffffffffff924ff412449244affffffff0000fff888800924880000000000000249f0fe480008802a802a00aa0afff888893ffffffd55555ab55f5b6dffc924492ccaffffffff0000
  | 0, 8 => 0xfc02213f8fc011f3c3c3c78f0cf000660639000000088888102252ff833f3fe9208002a2a2a54a8eaffa77f7fffffa203fffea54fffa249f0fe48249ff53fc03f80ff0ffffaa9bf8fe499f3c3c3c78f0cfe7991f9c68208802222224488a8ff62a13f8ff611ffc3d7c7bf0cf
  | 0, 9 => 0xfff99f9c69248802222224488a8ffff8fe48ffffffffd57fabff0fdb6ff41b7db644affffffff00f0e7991f9c6e79ffdb77337e6ddaddb65f65b7db600ac2bfc27f0af00006606396db77fddddddbb7757db60f01b7fff77fd57fd5ff55f5eba55f5d79248002aaaa244aaf8
  | 0, 10 => 0x249f0fe48249ff53fc03f80ff0ffc02213f8fc011f3c3c3c78f0cffffbbfbfefe499f3e3e3e7cf8efdb60f01b7db600ac03fc07f00f0492442493fff2203fffc000fff0145aa0a280000d340000c990003fffccac939248802aaa8000aaf0fffaa9bf8fffffffd7d7dfbf5cf
  | 0, 11 => 0x249f0da48249ff53fc03f80f50ffffeebffbfffbbf3ffffc78ffffff62f13ffff611ffc3ffc7ff0ff249f0fe48249ff53fc03f80ff0fe79b1fbcee79ffdbf733fe6fdaf0007777ff6db77ffffffffffffffff99f9c6ffffacb7777366ddacff9b3fbfeff9fffbf7f3ffefdef
  | 0, 12 => 0x58808000000c040000081000002dddec0401bee0c3c3c3870f00249f0fe486dbfffffd57fabff0f000000000249775154015805505eba55f5d7ffff7ffffff7effffde3811f1c6e79f7db77337e6ddade3811f1c6efbf7ff77777efddade3811f1c6efbf7ff77777efddad
  | 0, 13 => 0xfffffc924db6ccaffffffff0000fffbbfbfef3cf8cbb3b3b76eceefffbbfbfeffffffff7f7ffffdef03fddec0702dee003c283840f30fffffffffdb6ccaffffffffaafab6dffff6c0008802aaaaa54aa0a1866e0639186002488cc8192252fc02213f8b401153c283c50f0cf
  | 0, 14 => 0x7cc0c010070e040c0c08103100006606390c30734ccccc993353fd22213fbfe411f3c3c3c78f0ff00077776c0000002aaaaa54aa0ae3811f1c6e38f5ff33337efccadfff99f9c6b6dff5376237c4ddadff833f3feffbf7fff7f7ffffdeffed888800fdbfffd55555ab5505
  | 0, 15 => 0xfffeebffb9248802aaaa850aafaeba11f1d7f3cf0cb3333366ccfcfffddfdd79248802aaaa244aaf84926626bbfff2203fffc810fff2000440401000000008080000210fff99f9c6fffffff77777efddadfff99f9c6f7dffdb77337e6ddadfff888800ffffffd55555ab5505
  | 1, 0 => 0xfffbbfbfe9248802a2a2a54a8eaffa77f7ff9248002aaaaa54aafa249f5fe4f249ff53fc2bf84ff3ffbe19f1c6fbef0ef337736fccacfffddfdd7f3cf8cbbbbb366eefc9240b012400000ac000007f0000fff99f9c6f3cf8cb3333366ccacb6dffff6c6dbfffffffffffff0f
  | 1, 1 => 0xefbd5fdd7fffffdbffff7e6fffdffff8fe48ffffffffd57fabff0f007cc0c01004080008080000210e3811f1c6e79f3db3333366ddadfc9a29bf8fc099f3c3c3c78f0cffff888800db6ccad55555ab0000000000000000000000000000000fffffffffb6dff53feabfd4ffff
  | 1, 2 => 0xdb60a01b0db600ac03d407b00c06dbf4fedbfffaa03fffea00fffa249f0fe48249ff53fc03f80ff0ffff99f9c6fffaa037776244dda8efb91f9c6fffffdb77777e6ddadfff99f9c6fe499f3636366cd8adfffaa9bf8fffbbf3d7d7c78f5cffc02213f8fc011f3c3c3c78f0cf
  | 1, 3 => 0xfffddfdd7ffffacbffff366fffcdb60f01b7db600ac03fc07f00f0fff99f9c6ffcf9fb737376edcad924ff412449244affffffff00000000701b7000000002a805400f00005575d70000002aaaa244aaf8fc06617f9fc011f3cbcbc78f2df492442493fff77fffffd5abfff5
  | 1, 4 => 0x249e0be48249ff53fc03d80ff0f000660639000000088888102252000220228000000000008100002ff991f9c6ff9fffb77737eeddadfff888800ffffffd55555ab5505fffaa9bf892488028282850a0ca145aa0a280000800000081000026dbc4ac93fffaa03fffc000fff0
  | 1, 5 => 0xb6dffdb6c6dbffffffffffff50ffffffff6cffffffffffffffff0fffa77f7fffe491f3ebebe7cfafffffddfdd7fffffffffff7effffdffffffffffffffffffffffffffffffffffff9248802aaaaa54aafa0007777ff0000002aaaaa54aafae79d1fdc6e79ffdbff337e6ffad
  | 1, 6 => 0x492442493fff2203fffc000fff0fffaa9bf8ff6ddffd7d7dfbf0cfffff9ffcefffffffff77fefffaf24990f840249ff537403780dd0dfffddfdd7fffaa03fffe244fff8249f0fe48249bb53fc03e00ff0ffffeebffbfe499f3ebebc78fafffc02213f8fd211ffc3d7c7bf0cf
  | 1, 7 => 0x492442493fff22affffc02bfff0fff99f9c6db6ccaf77777ef88a8fff8f89b7ffffffd57fd5ff55f5db6080000db600ac015402b0000e3811f7dfe38f0cb3333366eefe0003373fe0000002a2a2a54a8eae3811f1c6e3bf6cf37373e7cdacfffffffffffffffffffffffffff
  | 1, 8 => 0xe3811f1c6e38f0cb3333366ccacfffccac93ffffffffffd5abfff503fddec0703fee0c3c3c3870f3000000000049200ac015402b0000ffffffffffffffffffffffffffffff99f9c6fbefcef77777efccacffffffffffe499f3ebebe7cfaff249f0fe48249ff53fc03f80ff0f
  | 1, 9 => 0x6db00bedbb6dbb500000000ffffb6dbbdb6c000ddfc0003fff000f00055640701b660c3c3c3870f30e3811f1c6ebaf0ef337736fccacb6dffff6c6dbfffffffffffff0f249f7ffff249ff53feabfd4ffff0007076480000002a802a00aa0adb67f77ffdb600aeabfea7faafa
  | 1, 10 => 0x492442493fff2203fffc000fff0e7991f9c6e38f8cb3333366ccacfff888800fe499f141414285005fffffffffdb688aeabfea7faafadb60f01b7924000002a805400f06dbc4ac93fffff53fffd580fff52402213f82401153c283c50f0cf249f0fe48249ff53fc03f80ff0f
  | 1, 11 => 0xfff888800fffaa0155540005500fffeebffbfffffffffffdfbffff249f0fe48249aa03fc02a00ff0a249f0fe48000cc03fc03f80aa0afc07777fffc011f3ebebe7cfaffb6dbbdb6c000dd500003fd4000ffff888800ffffffd55555ab55050000000006db77fd55555ab5505
  | 1, 12 => 0x556407000000028282040a30fffffc924ffffffffffffff5505ffffffffffffaa03fffea54fffadb64f25b7fff22affffc07ffff0fffffc9249248802aaaaa540000fc02213f8fdb77ffd7d7dfbf5cf000000000249335000000005505fdbf6fffbffffff3ffffff8ffff
  | 1, 13 => 0xfffffffffffffffffffffffffff0000036db00000000000000aafaffff8fe48b6dff53fc03f80ff0fffffcfedbffffffffffffabffff249f0fe482409953e803e00fa0fefbf5ffdffffffdbfffffe6fffffc9f2fff8fc9fff3ffc3ff8ffcf924ff41246db77fffffffff5505
  | 1, 14 => 0xb6dffc9246dbfffffffffff5505fff888800b6dff5154015805505fffffdbfcfffffffffffffff5cfffffffffffffbbf3ffffe7cfffffc9a29bf8fc9fff3d7c3df8f5cf0360d0007036000c003c007003000000000001b660c14141830500fffffffffffffffffffffffffff
  | 1, 15 => 0xfffccac93fffaa03fffc000fff0fffffffffff6ddffffffffffaffffffff9e6ffffffffffffffddad4927777fffff2203fffea54fffaffffffffffedfff3ffebffcffff6db808800fffff5155555805505249f0c800249ff53fc03f805505fedfffffcfdbfffffffffffffcf
  | 2, 0 => 0x249808800000880000000000000924ff77ff49244affffffffaafa00000000000055fc00015ab0005249c0ac00249ff53fc01580ff05fc9f2fff8fc099f3ebc3e78facffffffedb7fffffffffffffffff500033536c00000000002a54000afc9808800fc9fff155415a85505
  | 2, 1 => 0xff9f3fffeff9fffbfff3ffeffefffffafff8fffffffffd7ffbffcffc9f2fff89008802aa82a50aacafffffffffffcf9fbfbfbf7efeffffffffffffffff53fffffd4ffffffff8fe489248802a802a00aa0afffffffffffffacbffffb76fffefffffffffffffffffffffffffff
  | 2, 2 => 0xfffffffffffffffffffffffffffb6dffff6c492ccaffffffffaa0affffffffffffeeafffffffffffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 275 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 275 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 275 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 275 then wireAt i else 0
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
  | 4 => 1
  | 5 => 12
  | 6 => 111
  | 7 => 811
  | 8 => 639
  | 9 => 32
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfbfb61df
  | 5, 0 => 0xfa423e3df5f52c13d0288cf2ab474e30840ef398664fafa05a8770093aa6bf8f3aa2abab25a742301c42cb7a11850dc0
  | 6, 0 => 0x8bc8bc6c8ae9a85b8255cff68104f68e7e08bdcc7d61c0e9794e095b77612cc2768d1777749e2ab5720da31a70dacef56c6130bb6bfbd3276bc488236ad703036999740e65cf0402644e8bfc5e6a1abe5c4808005aee292a51a0e4ed503f77bf50306b70502c578c4f994bb44ecc07004ea771444ddb28154dba26304670a1bb466a90b7459b867843d1626741f0658e3f03dae33b31ed9038e9880934a089c3340d56a9335adfe93294d7352f5c65a0284b9b132542300524f505111ce2ec251a444fd714ba7d46129ec2fa1131a3fa0f0ee2740e606b250d3cf79f0aa5ed650a4349ea0944bef2080f76220755ffb706d32fd2044bd922026802dd010a1611
  | 6, 1 => 0xfb269130fa2136e3f88565f0f86332adf62a2898f3f85725f2bca667f045595aee6d40abee634159edb1353ceb691b02ea4b2698e9f2abe0e4d84ca6db9173f8d58ea666d280f63ad1e576e3cb7acb23cb3a8496ca89ec38c9fc4619c968cc95c75165a4c2ba5148bf615054ba5f3a8fb7192cc6b122341ab0234f19adbad3e9acbde0ababd12954a807bc35a5c3bba6a57168daa4fb0d50a48e72d6a4565d33a1699c799cc90d1099989f799948af8196cebf738ffe208c8ec8d7bc
  | 7, 0 => 0x14a2713213b55814137d159a13675ed813525e1412f79db51297dbf812373fbc12344f22121cc611120d0f3e119491301164664f115b71501090d493105fae6e1058ad200f944e600f5ad0bb0ee442100ee2c0970df16a640dac57240d9376f60d2eb4f20c51f0e90c33e2950b1f45b30ae790840a885b390a8682730a74d4000a5fd68b0a57795009cbe13e08b11dd40891d3ec0868d31f0854b334076ca8b5071d5ad106b831c8067b72fa06702c4b062c4fd9060dadcc0573648d056cba4305356f3f04bc7839049c212e046c56c70352193f02d6b59702c3ed5002a8b174022824ec0217f6ea0209405601d9bbc601c6afaa01520e1400faa88400ddacaa
  | 7, 1 => 0x283e12892839bed8274f2814274327e3268b58172636069325c134f625c10396259527902498f403245a8f7723aa1506234d752522fa8dcb22f0cc6722ee679722cef4d622776461222cbc9921f97daf219409bf21811b9d215c413a21517fac21418647208cfc25202c095d202744752014f6c62004a7f21fbbfa2b1f3bfa391e0f1c991dbcaf411d9922031cbc460c1cadccc41c1b4f211b8667f21b4ae3291b0398801af41d9e1abab8251a49899d19a37236199cc2f1190d62d619011df918cccf8b181c0ca317f512ec175e0d31175808f016d2a8051693c1f2166259e6166030cc1626646715b587c915611b67152e33751526e4ae1515ef1014afca7c
  | 7, 2 => 0x3d9eaab13d6d90453d6446dd3c95a9293c6736603c1464d73b31ed903ad32eb03acbdbe63a3594ac395d73d2393e2975390a1faa38ed7a2d3804dfb937ffac0337535db637246ae436e9b4de36823e5536633b5d3652973f35d2ac5934fe19b334c7b03434b5acc034905ba933c7430733a2557d3382ae1f33442022333fb7c93315346132607e9c312906ef30ea050630e893b330c1874830be6335303fa68f301b4dee30166e862f3605002f30353c2ee83a8a2e2d98992e17c79a2e08965c2d8901cd2d5eedfb2d3c4e342d0e9f092cf997152c2916912bdfc8002b7c21eb2b0f830c29b903242907653628a985ec2891e9e2287f38ec28727a442856dfbd
  | 7, 3 => 0x50ffbcde50e9c05a505c8c79504dfd114fdc9dd44f3059a84ee0995c4ea8df604e6491014e04f6154deb255e4d568f574d4045134d3e1ed84d3882744cdeec904c87408b4c14f9614bda97b44b94d3bc4b4b224f4af7ca634ad4bf8d4a50ca294a39e4714a2d75e2493f1e6c48a7e7ea480d3d3747bb4e75477d641f476700174763d512461875a546007c0b45d8022045c7f056459003fa458999a045553f88453a4809449cab7f446036eb4444f1a24434ab204417dafc43c02be143716be3435f33b6435eeaeb4316f3cd42d1484942bf322f42281bed41c1ca594128b858405a00c33f61959f3f0028873eb5fbe93e60d2653e5784fc3e14c40d3dff59f2
  | 7, 4 => 0x6b7f01cc6b5e63d26af45aa56a7398016a24140c69fc764669c6793a6955371f68e6710467f8662167506bad6602c52a64e4a61b64ab6bb2648a54eb6482279c63e0daa362e3bf6262d9b3b162d1bbfe62ccf2c4610e0eaf5f8e52905ef28c9d5e2af37d5e0501665ddd122b5d89450c5d2738d75cecb17c5c8581a55c6f06355c19f3645bc1c96e5ae63bb05a3f1ea55a25d2055a08ae9e59fde2ca59b96e77598fc8a559420b6258d2377058a719bf587c40115821f3d657ef206b571f670657070c4f56fa0d4956b5173b56996fef55e5f96d5463fdb55442c4755429d84b53da855c53da5f2753d021ab5392541d5339be9451f7152151f57419511a28bf
  | 7, 5 => 0x81d3c32f818d47b98159c9f080e6c36080b062338076c466806297bd8055fccb800a23d07f16c98d7e7520ea7e69d7817e1303e07d870b357d6c15fc7d31c4957d2cd0197d13eaf27cff4c067cfa965e7caee35a7c8e66227c27ddbd7b4e07a07b2246947ae5581c79fe75a079a807f8798cf91f7982b67379368b1578af36c178975718772f27b177210dc9770b5dba76b53c2b7567283f73a42ebe73a42e1673a2ad45731e70dd7318b350731551ac72e1d64372b157127263c3e372312b0472063d9971e382527165625d70abd6ca706c88ad703e3a6a6fdf32616f6568216f18b6bf6de78ef06da1d0876d33b51a6cd6c8606c0ff19b6bf1dd566be9d66b
  | 7, 6 => 0x96e4dc7b96c2d7449699d7ee96908a20959819669472200c94144b3393921dff9329b46892ce3a7a9254013c923e8a8f923af097919a97cf9181ceca915e8e9f9113a2ba9110daea90f3924a908c724c8f967dc68f58542e8f3183018f0e14ce8eec82708ee289038ed7b53c8e9086588e4095808d31ab898d2c73ce8ce6217b8ccb32d88c2d8d838b4ea12b8b4205528b3cc0398aa9e6148a6c67b38a5d4af88a4be14e89a81592895afd89893753b288de689b88c2a1f088b31da28867a2bc882df26787ef607b878ee18486a4b7d6867a8758851f4a1984e3728f84da021e84b54a5f848f919484677fe98422344c8395fa128278ac3382649a208255a15a
  | 7, 7 => 0xa8b2df49a84df81ca833fadca7d15241a7beda6da79a8f5fa75f0fd6a6f2a527a6db0a7da6d67604a6b6a45ca6addebba681b707a640357ba637c91aa5efcd55a5b7b460a5b5c75aa55672b6a4d3afe8a4beb52fa454e127a452839da416d481a3d1e73ea3b43106a2d4b0bba2c5ab50a25e975fa1d88848a1805d3ea17419bfa0fd57dfa0a7deefa073543c9fe99a059fdc34809fd19a899f0c4dd99ef5815a9e883d0a9e176ecb9df97a719dbfc3e49d693aad9d66ebda9d46d0fb9d1992669d16fe069cd608989bd8e9f99b86401d9b7b2b2e9ad328379abc16a09a7afd2d9a757b5a9a552cae9a383f6a99d39a8b993a630597acbdb1974977809722742d
  | 7, 8 => 0xb9042b79b8bbdcffb89f86c5b89a4bd5b88be143b87796e4b8160f6db7abe818b7a1f54db78e6097b777c4cfb75b6273b7599c14b745e89db739b4d9b6c626e1b6a008e4b6648947b653d341b5c9bb84b576b57bb50de9bfb40ce2ddb3dd09e5b398956eb374fb76b34acaf8b2df2d80b2b73e45b252b8f1b1ea7882b0eb5c7fb0b4eef6b0a12eb9b0560262afc067caaf8218c1af52cb6aaf104157aecd5a69ae5f719fadcaebecadadf519ad4d2290ac9b84a2ac5bd2c7ac3a708aac393ab1ac2d1129ac0faa16abe09f9faba21d90ab5b4bf6ab3111f6aafffa6caafa63baaae34780aa8b77f5aa7b3ef3aa1d5a1caa06d6bfa9adeff5a964a337a8c8c70f
  | 7, 9 => 0xcdf784aecde82ec6cdd1fc9ccd88a925cd679067cd3d5fe9cd2f2893cd277a05cc2a1858cbe4f420ca9d12e7ca63322bca413250c9e741a6c96dabebc8566380c7176c9cc6db6c58c6c2a7c0c6bc353dc6ac3bd8c654369ac631dc6cc61e73d1c5c05a0ac577fa23c57678aac56497b8c4d5dc71c49e94e4c473b8cdc465a25dc3f5bf72c3e9993ec2cd0c77c28f7a3bc28f3b66c1ef4465c1ae50e5c1a5fa8ec18604b2c1816788c11c134cc0ad224fc04b1454c047c27ec03691f8bfcc71d9bf0d2c90be6838b1bdb777b3bdb112e4bda6d551bd67066dbd1076abbd093273bcb41b7cbc9c0c5fbc819999bb710f51bb44bb44bace1b3bba181eb7b9b17a84
  | 7, 10 => 0xe05786c3e02ea024e01c9ac7df591b06dea88205de096a95ddbba01fdda7b50cdd1950dedc9f5b07dc71d6f2dc185a64dbef145fdb8828b0db7056dcdb57c61adb3a502fdb34f89ddb126aabdae8fa02da7d8061d9ec8cf9d9df60e4d969bdaed9521e35d94154fbd8c02ba6d8b3a6c1d8aed5b3d893e048d8726130d843fd29d7d4e6b9d7bdf7b7d7acdd6dd74b9fccd723b091d6fde017d6dbf9d0d654ba97d633f60ad5fe0f03d512fa53d4ae4d3fd49d8724d48e1c56d47ddfc6d46a395dd42cda16d3cffe8dd3bf3db6d31eb0b6d2f411f7d227c0c0d168923cd0463fbbd02833bad01e5080cfb91ec9cef2af38ce85770ace843374ce529c19ce143b7d
  | 7, 11 => 0xf5a8419df53df61cf4f981c9f494a606f48dc47df46e1d1ff3cf99bdf367cc98f2f19ae5f27f3024f264f621f2350efcf10f8f43f06e3af4efa41107eecfa477ee9f484bee763e2eee7470cdee5ea42fee5c41c7ed0991efecdf4bdaecd6a87feca9b022eb8e4cddeb5b6847eab87239ea9f905bea993233e9f30323e9dfdecfe95de944e87895c6e7cb0749e7c77049e7911db5e776c717e733e78de6e25abfe6dac0d9e6d02b6de6af0601e6ac7296e68b35a1e6422b07e5eb0704e5d3c32de4b8cef4e485ba91e44caa7be3e840e8e3e5fccbe3d9d697e329c42fe301bae3e2bad37ce27f78bfe1e899f6e119059ee0f8803fe0dbc101e0c3e70de08bd51d
  | 7, 12 => 0xffefecafffdf9f6affc23aeeff68985bff3d0c90fee102d9fe50ae50fe2ccde8fdacc1effd8d0b63fd3cf676fcef2995fcead502fc5978d2fc10bd4efc09642efbc2f2d8fb48ea22fb44f4a7fb1b8d44fb03e045faf72a31fad5b815faa06856f9fde3c6f9ceb346f91d257df8ee60aef85763bff84907b6f7efff24f7db01daf7af1987f7aedcd5f766e720f6d0cfe9f6bee892f6be1b59f64e45d9f6331220f5ef83e5f5ef30d3f5c285e8
  | 8, 0 => 0x152eeb8e1526407d13d5d6711398ef5013741cbf13172ba712afea60127e084312621fea1212504611f56dd811aa665d10fb98ac1088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760dc84fe20d82bce40c773f860c6477820c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6091c8009089092cb0833f0810816e3da077fc41e074f518406f8520306e1b524069910f8068a0226053879fc04f8aa7204d9263804c06354048b09aa0449746d0437229603c5ab7203adfa42033360f9031a46c502c61e3b02b2e7c0029f3d0301dbcf080163536b012c9525011ae94c00ddf2a3009a68d5
  | 8, 1 => 0x30f8a768307e3de22efb36e42ee480802e8161812e33970b2dc2dfc42d85324f2c54b4db2b7606152adb030f2a709c152a4383fa2a134ad929c14690299e18fb298a64c92946da27292cd5a028f77bf628e43b1e28c93b4a28c111d32835eea327dc96a027b71d74277001772739bf7127335ae82629e4ba254a64ef24ebbc0224b741472406283b2337f35b22cbe4a522a83ace224ab5592227758f21f21be5209f67771f6c42e51f598dcd1f233dd11e9031351e4a28f41e4504de1d6cc1251c726da01c4f9d401c21cf931bff427b1b7a5e6c1afe2ed519cec22118f6971718d249fc182316f11795e8971783eafc168f19c11674c538165c071915c9f8f4
  | 8, 2 => 0x4719203d460f732745c4a49d455186bb451cc42c451304ac44cc331244bce07c44a1f91244542e9c43ce3f7143007ac442f46acb41cdcf1041bedf3841a5e610416d3a7641579f7d4127055140c24e17404f1c0b404bf1993ff68f7c3f96d4a93f565a033f3c68383ef803273eeef4383e5686343d79f0be3d5b38783d4653de3d421e443cecc7523c82caf53c1a0eb13bef7fd43b772aa23b6203c23ac240543ab903833a93fdb63a3de66b394fb8b437839df3375cae67367490733665029135758c3a353ad8eb352bb7c4351f4ba5351f28e73517af4534fd8f94346eef69340a2dc333fa8a6f3380ffa732a3cb5932624d2e326090e231cd2cc231579351
  | 8, 3 => 0x61cbcfb861ba2ea6615cecf9611f4c955fdbcaf95f41db0e5f0070025ec4e5225e46c38d5d9313835d2be6265ce185ba5ccd19515bf1e6dd5b79572b5b642e405ab1743c5a659f5157fb0ff15709eed657071c3856f6dacc56d70d6f56cab362566fec9355802c59551bf51d54faa4b654acda40547a381d5464510053e616ec536d36bc52d9dbb35288adbf528823fa5259d3f651e8ca485148bef550bb99714f47666b4f3dc68f4f23b3f54ee79c974eaf31d84e456e254ddd2f934d4d1ae64d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934b8bd0864b1a6c944a80849f4a558d764982a83a48f213334881287348729a8748262bfc47aa86504732c7a1
  | 8, 4 => 0x7922f37978cb407b789c2ad6781b5a2d775fe21d7703944876f5200b769239d87656ba3b7610422375a3384475799391744b2fc67433b9e774202eff73ff13d173f2d57473c806ee731551ac72b23c17723112c271e3484c71d87357712eded3709f29e0709007b36ff842d26fefbffa6fdfd4706fdeeb236e9f6f316def1a866ce1db266ccba2d86c7230226c3fb0cc6c2af9786be59fe46b6945db69f4777369a020e968f2e2c1687be4eb6845dcd767c38335670c27f966e9ba7566a00faf668492776673a3f366337e2b65cf86ba65ac0cb865a9e554658d4dec6589e6d0650d0185640b0b2163e0daa3632cf89862e4a82462af0649623d59bb61ef8f45
  | 8, 5 => 0x8cf9d90f8cac0e998c564a1f8bf9ac1f8bd5dd3d8b485b348b313f378b1197d98af104c38abc432d8a80765f8a59084f891d8b73890870db88d05816888cc9de887fc317887d9a7e878f7c00874219ae873abcfc86ae6631862c0e788517eb87848e7339847d64f584515c6283eba4b283a7510f82bdd06b81a0fddb81825f16814eb243813494a080f8674380bf2f2980a4cea9805cdfa18059a252800163fe7fd0a08c7fc58d287f3218677eb1fcf27e66cd0b7e29b6107e22d36f7e1a41d17e1902957da9a8a77d7af2fe7d4fed507cd1c3137bf5a68f7be224367b36ec387b34b1e67b0410d47adff66a7a8977857a7d515179fcbc3979eac4a479925e63
  | 8, 6 => 0xa87d0737a854886da8249728a81a4110a7b45779a7325707a6ccf1cda6c36e48a69ea38aa641cd3da637c91aa5bb94fba5863b51a4c972f6a4a1cf37a4219285a41dbc29a2bcd0bba2856c09a1f93924a1d9244aa1b7ccb99f9d36f59f7083209f0c4dd99ea809f79e87d3649d99e6009d5b548d9d1eedb49c702a6a9c5f7a039c2db8489b2729919b2579739a6fb15599e605dd99d191d898a02c33986b230f980b978697c1956c97a08bf096bfd52d969dce7695dafd7595a5e4029430861d93ed392e92e0a5cc92b76c1d9292db569258643392251e76919acc22916cbbed90bdf752904481bd8fd5b8278e8a72468e51afca8dbb17a38d8d8c8c8d619613
  | 8, 7 => 0xc6961c3bc665ab70c5abd254c57678aac5535e2bc550af1cc50159e2c4fea445c401c7bcc397ce49c35c2706c31a71ffc28895cfc25b793ec1c961a3c1c7c6d9c1b2fdc6c1a17268c188a4c0bf604b5fbeaa9bedbea0b357be46a967bda79e73bc61b383bbe65413baf6b536bac7e909bac266c8ba5dd02cba193071b917cd8fb91526ddb8a6039ab89cf869b6d8d75bb6b87180b5f3d32ab55cf615b4125d4eb36f1e86b359fd8cb2716118b1979858afe6373aafb0dd90af890e33ae97cbcaae42d19aadb40031acade3f4ac905a35ac88f15aac590283ac0707d9ac03c689abd1ae2faba72f48ab8dad2dab8d39dcab8343f3aa8f5ebaa9dcb0daa9167427
  | 8, 8 => 0xe2b31bb3e2699555e1f7d916e1daa23be1b418c1e052c65fe02ff8c6e0197569dff6d8e6dfdc66f4df7e4a35df632782df4c7c1bdd4e61d9dcdb46dbdcae7700dbadbba2dba22175db8f2f5ddb22e5a3da3e4308da3bba91d962ace9d94d664ed8bf007fd8a058a1d85ec19bd85dc771d7cb2525d7202886d714b7dfd6069045d5a17579d56e1b5dd56a2110d4faffb6d4a2d4acd4a1fb70d4029aa7d289d360d220727dd1d1994cd1866965d170931fcf3c511ccf2bfc21cd8669b3cd75390ecd087d4bccf611f9ccb1442ecb56f0a8cb4cccc0cb4a5d35cb1b126ccb0bf4d2cb078035caea6e3dcaada87dca247a61c88e04d1c7b2b977c74fc98cc749d4ec
  | 8, 9 => 0xfea82cddfdcbb131fdae81a5fc9a46a4fc5f5fe7fbb7c077fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf98187cef9305a69f8213c27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65a6128f50052a3f4ea3e47f4d53b27f4a87c20f4873ac1f383df66f3481209f2d2750bf1714c2bf16dda4df110d2ecf0fa02bdf0cb414af0ca0198f0c94cbff06af465f02010b5efa22a00ef56e089ed4cb68ced407379ec87022dec49cb77ec02065ceb6e52dfeb693e5bea7dd9e1e9ece1f0e9c11186e9b0e5b2e98d012ee955a311e90c618ae8518078e7b46f4be7919837e646e807e6004226e5b9d19ce5b3348ae591dc4ae5443967e4f1973be48b24f7e39c45fa
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47ebbf6fd7dec9a6b6d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x31440c00000004010000000c90488040000000000070000000028400000036481201000000000001800003240620100000000484000000000000030046180314c04009d600c5301000000000840000000000610000000c530480400000000000500000000000040081314c9301000000000000800003041220100000000384000000058c9201000000000002000000000000400000002044000000460c5203000000000000000003104020000000951008000000000801029d46180315004009531040300
  | 1 => 0x58404000003812201000000005041800000581220100000810188040000314162010000006048804000002812201000010d04880400000000e106000000005840c000000812201000018445480400000580a2010000000018418000000014103000000010441800000000e103000008143480400000000a10600001844048040000460c52010000000324418000031412201000000020440c00003240220100000c10188040000314c9201000018c40480c0000058c1201000000031040000003040a201
  | 2 => 0xd50188040000464c5201000000004840400002540e20100001801548040000600c520100000020288040000204122010000095018804000000012106000000004840c000031402201000000002840c00004540a20100000000584180000068c5201000000041040c0000454022010000016204804000005412201000000001840c00000000a10100000d90188040000601152010000081314804000031515201000000040441800000580220100000810388040000621152010000081054804000045514201
  | 3 => 0x115038804000005855201000000000840c000045406201000001603880400000580620100001054108040000000c9101000008132480400001540a20100000550088040000354122010000002038804000031455201000000040440400000080620100000163148040000204d520100000590488040000254122010000000450404000006881201000000a0388040000001011030000081214804000000081101000000000840400000180a201000001945080400003140a2010000055150804000005915201
  | 4 => 0xd502880400002605520100000d500880400001541220100000811548040000650c5201000009500880400003149520100000d9048804000000109101000001904880400001540e2010000055018804000005815201000000030440400000180e20100000c50188040000654c5201000001643480400000540a20100000d915080400006501220100000c120480400004541220100000c5054804000020515201000010d02880400004340220100000810588040000000021060000189314804000065481201
  | 5 => 0x54101000000041440400000001510100000004544040000000951010000000104404000000085101000000031440400000005510100000004344040000000d51010000000038404000000104101000000001840400000540e201000018d058804000063115201000001635480400000540620100001950488040000264122010000195018804000005895201000010d0188040000604c5201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 50 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x60105010301050403020001
  | 6, 0 => 0x18090617060516150614100713120611100f0d05060e08080d0c0b0a09080507
  | 6, 1 => 0x5131f12140d1e1c080e17060508171d051c1c051b040708151406101a161906
  | 6, 2 => 0x50b0503102410050e231e0d080812080d160502220b1517030721140608201b
  | 6, 3 => 0x50507060d050d101914260e051525
  | 7, 0 => 0x2e370505363534332a0f32311f302f08170f2e102d2c2b2a29052810270d080f
  | 7, 1 => 0x4241402f3f0f192e0f243e3d19081e05073c3b2a3a0819070f393829050d091a
  | 7, 2 => 0x54f284b4e3e391c164d4c2c4b21322c074a490b480d4746394517054405432f
  | 7, 3 => 0xf1b365618331c2c162c13195512294b542e533c2c0f1f073e520f2f51361250
  | 7, 4 => 0x1b16050d55513e080d16135d055c5b2f4b05165a5910053651583d2e2016570b
  | 7, 5 => 0x5564f110f4b05105054361961580f051c1c0f0927605f165e3024582c122e36
  | 7, 6 => 0x50556490564120b0f0f592f631c161007190519440f0d551c4010561c226217
  | 7, 7 => 0x6d076829190507391005452a05082e6c272a6b6a691d4a686756661665054b0b
  | 7, 8 => 0xf356274443b73082f490d7271640b1c542905310b3e7008106f08056e1f5516
  | 7, 9 => 0x54705162c38160d2a0905793678530d0f0577760f3910754032696a0f49610d
  | 7, 10 => 0x7e1f27087d7c21297b2b125d100828075a05196f05513610687a05160f580555
  | 7, 11 => 0x70115305131f05810516580805052580271245163f3819537f4f1919100d0b34
  | 7, 12 => 0x290d830f10050f82160f240d096268450f1273680f115477101b190f56161705
  | 7, 13 => 0x682a0f3316451f0545863c0f103f4f2f35850f6a500567590f635a5616840d1c
  | 7, 14 => 0x168b54451f8a16736f1b0f190f0f0564682f0507318905071c171388700f871f
  | 7, 15 => 0x32056877094921311f8d19080d340f19191007440f126208290d6931050c0b8c
  | 7, 16 => 0x505478f162c1b0519454528080b0f8e090d0805241305790510163153366109
  | 7, 17 => 0xf190f7b0f052b93531938280f19923d160891051136071734270f7a902a0905
  | 7, 18 => 0x51f3496292c6868380f169509310f351c301f2a349421065a5d280529516f1c
  | 7, 19 => 0xf12262c353c08470d1f4f3b1327984f1f9710293816065519213f1017651609
  | 7, 20 => 0x10051f3c3e2f68104b089b9a29500505280556270f10394d4b439905401f2453
  | 7, 21 => 0x9e5535051b0d05359d1b3c9c2e3305196a510f31195167124529130d5305055a
  | 7, 22 => 0xa21f1164090a1f0f070f1c516209a117295645701735081e195108a09f160f29
  | 7, 23 => 0x7954085551170f191277170805192858192735a561a4095905050f1621a30545
  | 7, 24 => 0xf100b13aa050f102f471919550f38621f56a90f050d90a8071ca7a610341009
  | 7, 25 => 0x1b3f0d59634b0505107a2f
  | 8, 0 => 0xb256681616b1b10fb019ad4a0f1616abab162faf6610190dae71ad05ac55ab66
  | 8, 1 => 0xb11605b535ab13b4056b164a191c71160fad09b3ab3f051655055d1605ad3fad
  | 8, 2 => 0x19ab16780d656666535d4a1991686619273f68b1659105b6ad3f16051b1f0510
  | 8, 3 => 0x56696b7130516161778ae5db605ad050f055d5d1905160545163f05b64a5d0f
  | 8, 4 => 0x4a1619193f6566660dab5d0b5d0f0f350f0fb1453f5d19ab3fae1710b51b0f19
  | 8, 5 => 0x4bb0b1081f05780f130516191f10051666051609ad1619ac4a050f4f050f1016
  | 8, 6 => 0x19194b1c190545b153adb291291f0f71531605b3b0ab270566ab271b5d17ae16
  | 8, 7 => 0xb86819ad45b15daf170fb4b1192905ab1919666b6519680516af3f31194a4505
  | 8, 8 => 0x191005adb605120936660f16784a6608ab0f0d059119651935160f6535103119
  | 8, 9 => 0x1966352919b75516081bb44b16abaf0596125d191305190516195d16160f515d
  | 8, 10 => 0x5192ead160d660f5d5d3f163119b30f191f16193f1051292eab0805161996b7
  | 8, 11 => 0x31190f05171919055db10519b105071f513fb5b112291916ac0f0f6627160531
  | 8, 12 => 0x1651191955b25d6651054519b02716ab16165319ae19664a653f0b270516650f
  | 8, 13 => 0x353f652f2e3f05b851b80fb1b1ab074b29b5054bb16b165d16161635124a0516
  | 8, 14 => 0x19055db619ab2fb1361978664a4a0705162c1cab1c05654a650b781919052e05
  | 8, 15 => 0xf553f3f0505b116ad5691b316053f0b19ad16160f96ab7119ab2c190765b0af
  | 8, 16 => 0x1655b10f052f3fb156162f05ac4ab43f650f68056509196b66123f0555160805
  | 8, 17 => 0x5d2e1665195d192f361905562116364b6610b153ab2c656605191619192c1691
  | 8, 18 => 0x1665195d680b2e16b15dad3616b1b7ab0519b24a07b54bab164a2c05053f2c19
  | 8, 19 => 0x56165319b105563f16162719055d19194a1916ad0f4a191f1665b8b40fb105
  | 9, 0 => 0x1616050f050f160f050f0f160f0f0f0f0f0f0f0f0f160f19161919050f0f1919
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_102 roots_102 5 s ws hint
  | 5 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 7 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 8 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_102 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 80 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 567 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 567 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8_432 : ∀ i, 432 ≤ i → i < 442 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 432 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 442 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732495472848331201421384876032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 10]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111074__k11_aux

theorem PEqualNP.Outside.V_meta_111074__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732495472848331201421384876032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732495472848331201421384876032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111074__k11_aux.upper, PEqualNP.Outside.V_meta_111074__k11_aux.lower⟩
