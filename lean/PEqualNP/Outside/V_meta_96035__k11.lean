import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96035__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x575f777f575f777f575f777f575f777f575f777f575f777f575f777f575f777f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x377f377f777f777f377f377f777f777f377f377f777f777f377f377f777f777f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x135f377f575f777f135f377f575f777f135f377f575f777f135f377f575f777f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x135f337f575f777f135f377f575f777f135f337f575f777f135f377f575f777f
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [7, 11, 7, 21, 7, 11, 11, 15, 29, 15, 21, 23, 27, 21, 23, 27, 29, 27, 29, 31]
def r2sG : List Nat := [3, 3, 5, 5, 6, 9, 10, 13, 13, 14, 17, 19, 19, 20, 22, 25, 25, 26, 28, 30]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd08f93e2d6f9dadaf7fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f83e0c639ca5a5319daf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (15, 14), (46, 14), (39, 35), (43, 35), (39, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (46, 44), (47, 45)]
def r1sG : List Nat := [7, 11, 7, 7, 11, 11, 15, 15, 46, 39, 43, 39, 39, 46, 43, 43, 46, 46, 47]
def r2sG : List Nat := [3, 3, 5, 6, 9, 10, 13, 14, 14, 35, 35, 37, 38, 38, 41, 42, 42, 44, 45]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [51879698694915]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 5
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd8ab7aee9d0217f47ea862857899b8b73df9d63e
  | 5, 0 => 0xd975ad84cec1e1d5c60785d28dc9fe8e86a435237bde9db2499cf9b33b576e792db83c57058fe465
  | 6, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00f0f00000f0f0cccc00000000888800008888ffff00000000cc000000cc00c0c00000c0c0aaaa0000aaaa
  | 0, 1 => 0xf0f00000f0fffff0000aaaaf0f000000000333300003333555500005555cccc00008888f0f00000a0a0cccc0000cccc
  | 0, 2 => 0xffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1984443994043a5004398a44188204
  | 5, 0, 0 => 0xe64020a33a00f571cc8028cc81014e66a00a33980c519cc8228ce64014e64140a33990b5
  | 6, 0, 0 => 0x3399005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcbe5cef37ff804deffffe01f97cb9de6cdeff
  | 0, 1 => 0x18865fffff9d800000064201fffff9de6fffff
  | 0, 2 => 0xff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e18e730db0000603ffc006068018c444e57
  | 0, 1 => 0x38c67ff95f1c0064854763506d80f1c221b7ab
  | 0, 2 => 0x1ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 7 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 := S_47.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(7, 3), (11, 3), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (46, 14), (21, 17), (23, 19), (27, 19), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (31, 30), (62, 30), (39, 35), (43, 35), (39, 37), (53, 37), (39, 38), (46, 38), (43, 41), (43, 42), (46, 42), (58, 42), (46, 44), (47, 45), (61, 45), (53, 49), (58, 50), (55, 51), (59, 51), (53, 52), (55, 54), (62, 54), (58, 56), (59, 57), (61, 57), (61, 60), (62, 60)]
def r1sG : List Nat := [7, 11, 7, 21, 7, 11, 11, 15, 29, 15, 46, 21, 23, 27, 21, 23, 27, 29, 27, 58, 29, 31, 62, 39, 43, 39, 53, 39, 46, 43, 43, 46, 58, 46, 47, 61, 53, 58, 55, 59, 53, 55, 62, 58, 59, 61, 61, 62]
def r2sG : List Nat := [3, 3, 5, 5, 6, 9, 10, 13, 13, 14, 14, 17, 19, 19, 20, 22, 25, 25, 26, 26, 28, 30, 30, 35, 35, 37, 37, 38, 38, 41, 42, 42, 42, 44, 45, 45, 49, 50, 51, 51, 52, 54, 54, 56, 57, 57, 60, 60]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 1
  | 4 => 28
  | 5 => 463
  | 6 => 1388
  | 7 => 702
  | 8 => 41
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdfbe27e2
  | 4, 0 => 0xf61d95abf5e7348cf31c1143ed2a0727e9d6effce3d0368bb4f1ee12b19cfef7b14f49d4a2ad1ae7955600ae85af89b776f311c970c4cf87689f4ec965ffef7658abf43451febc6c4fb23ff543a86e31360a89622dd550fd29bc5a3a23dcc79d133b73cf10a4ddc2078d97f002da2bc4
  | 5, 0 => 0x2c7c249a2c679c7c2bd724552bd2a8b62b1081842ad530072accc6482ac6ee6a2a7704df2a4c3bb428055b7c2606354625b251da24ce69422445090223c6775c230a82a3215e5ef32109f6ae1fc957861fbef01f1f94418c1efd07ca1ea3992f1dec60f31ddc38a31dd65f851b1d53591a077bf21967acfe190d99bb17bfce1d1764b2e1173837f9173084731715d362151bd6bf15184c8814a5e5ef14922950148f4d1a145a24a81213071210b07709106e178f0f78d5b10eb8e0ea0ea3060b0ca3b5de0c9a845009d7ea410933f488087d68c707e7a39607e5c35c06c7842a068aa97f05aa968c04f62ed90368d21103502cfb012ebf6101247443010031a4
  | 5, 1 => 0x4b6be0e64b1d78694ae7b3814ae18bf44a9404a34a21ba6e498c556c48d1de63484ba2fc48227b2647ee1e4147d2a5e547c5e19c479d9f5046cc3e6e45ed0680457a831344fa0ed544bae89143b3395a42f30b2142d838d942a3036f4290b77241c55b5d417e015840db35ae401381ea3fe1ad353f9875363f810f9e3f1cbd993eeb49503ea6a7f03e5983f03d9da5603c48af953b4370403a3bc10938598ee83814e9ae37b9bc98377c4b0136e8d49436c6a6e33605fe503420ed1032a9cc70325b1706323e870331d914b731d2980831286f3e3108c3212faf60082ec91d612e84259c2e5ebb032e5b997f2ddbf1de2d78e4292d5cd4ee2cf7ebc42cded38c
  | 5, 2 => 0x6deb724c6d504e646d13bca56ce531596cbc51e66ca44c5b6c5d1f706b5f8d466b4636fd6b3ce4656b3a52156985e68d686d9fcd6808f28b6779166b66e1e287658190af652e8e8b64b0418763acca7b63a4928a6397df766385937962d49e93628a48936182995c618095e6614077646108859a60d6893c60a778866075eba560690f28605f6e835fdba23b5fd8f5785e9281675e8c8e4c5e06353e5db3967f5d9c50395d6d547e5d6b04065d2f54be5bece3775b3a1ab05a55c7ea5a35522a59ec57d559df37c55909c5b558b4d59658190cda5777f4b1554ba8f454e03ce152ae95b4502357f04f19a5434ec3060b4e1a85924d9a803a4d8af3194bd0b576
  | 5, 3 => 0x92b0ab7e920ca7ea91e3c817918c598a905c89b0904e97678f3f27708f3c56028f1f68ee8eeb1b098ee5e0de8e8662148cc0e9ea8c54694d8bbb52ab8b10f3458aacf4f98a9255548a02f780895abaee894dd10588d920b68845f1d5872b34058573a2b8853528a38514cd8f84d7322a83d1839d83afbf9a837f249a82777563827571ed8147fc0f7f3984f07ec85b737e01281a7db415207d4f84c87d3534107cf54e4f7b4aa3f17b31aaa77af7feca7a230d87794a90a979136565770f060475ec841c7594aabb75882ae8751c8aba74ea541c74e4d4e5743d5db57321675371f14b8870385f63702dbfb96ff869aa6f4f1f006ed500de6e5f4d286e49c937
  | 5, 4 => 0xb58bc3cab5685f9db434601db3be8a3bb3671f7cb30183f1b1dd5938b1bfdc9fb1384156b0bfafcdb09f8979b08e24d4b065dc95b0215703af9756aeadd43381adb5c5f1ad95287cad347534acba7b0bac864c9dac80c583aba1d100ab9a8647ab397913ab23472daafdaa09aa87ba7daa862d7daa42ad0ca951adeba9343535a6d42135a6866fd1a551b867a54f29d5a4bde303a227ec52a16c7fd1a1154832a0c1550e9faad0e69f36a4059cdb97d59c5890729c0c59cc9bf257009a3f6cb09a177e3a99bd0b2a9940a873993395a4990ed2c298aed81496f99b7796c773a49684878b964a76bb96274bf995ba629d9537c52994de660694c4371b92eb774e
  | 5, 5 => 0xd7f8cb99d7bdf47bd767870cd76689bcd5f2ccefd595e89fd4e4ba46d47285c3d36bb780d35f6a0ecf57b195cdd6019bcdaf5712cd7131e7cc8f624ecc326310cc1e704ecbf97baccba75787cba49ca0cb64fec0ca9f7391ca85da11ca5f1aa2c9c9a620c9576b6bc91b2ebfc841630ec8373744c71eb99dc6b0a158c53f94c1c51af847c3a038cfc34ca1fbc32cc431c31cc859c2e51e9bc01cb694beff8914beebb049bed62625beb65dc7be875995be0f02e2bdee5ad7bdb9d39abc63bcfebc160dc4bbd35b95bb0c5a41bacd42e6ba75d827ba35847aba346190ba24316cb8eeca83b88a7b23b84701f9b7757503b73f52c2b6e32cf9b600fac9b5a82bdc
  | 5, 6 => 0xf87a2c5af872d0f7f803f55bf7db404cf71c1030f4bad5e7f4b4896af4609387f3a593d5f39d4d49f36548a1f220c9bdf209ac92f1f0eb8ff1d56bdbf06eb0a2f01dda8eeff5b543ee9a175aee1a4b02ed76329ced3afeafec9c338eec7eb3eeec60f829ec59dac7e97da716e950fc8ce8eb5c3ce7888cc0e747521ae6b81b6fe5d87257e5966d21e595cd78e4c75004e4b5ba85e4ac0865e498c4b8e37102e5e22d262ae1b93ddae18d1b1be0a87012e0603738e02f983cdf3b8de0dee0cf1fddc3585bdd2f5521dd1ba9c6dd1a5b1cdcd07800dca4a14adc7c3506dc48f09ddbbe5c0edb944203db821f62db6f04b1dae29739da7a702bd9c2965ad9503af5
  | 5, 7 => 0xff6e6ef1fe241c2bfd79c7c7fcfe962bfcf784ecfb185822fb14176bfac62663fa74014cfa3a4bc4f99552dff96b7108f95f2b6ef92057f0f8eda7a0
  | 6, 0 => 0xc76b2fc0b97aadc0b8c45ec0ae213d90a9c82320a5c79050a3edfed0a2922f60a18d2fd0a07784409ea47b109c80e5009c4cc42098255a8097f42550979a5d30962d24b095e84ee0933dd3c08e1ea7108c0717608b036a708aa3eb6089a0a28088de29608497536083a0ceb082053ad07e630a30784074c0767954a07292a59071ebcc6070b6e2706e4120e067c58150641e1930630c5f605f5746905c0475b05a60b0805810d2f0567fa510566de440524aa2c04a75ff3043d2f150438fa7d042c3d30032dcf4702d338cd02a69759029f926c027b432e026aed28023e5948022ed1c201c7ab9e01a9052f018fecda0188baf800cc52f7007eb3880010041b
  | 6, 1 => 0x196a0dfb18e348b818b1b33e18917f94188d8bba1841966d17da74f317d0e5d91788ef501765f31f173fcca616e32dc416838c39167b58e8164c076e15ade2b3152a6c9e14f69f6b148f4d1a146dd678145e7f4913f21a2c13e889c513c0ad1d13b13c8e13a7d65e138dc3781383dc83137eabf9131d12f7131b153c12ded9d712c9ec5b12a8bcce128bc30012600cad1223cd301212edd912126c6c11e48b0611a2fa931182c6e9115c8d2b10fafe6d108dfb0010886d16105d603110576f450f9408920f856abc0f4a04650f39231c0ef6aa630ef4e94e0eccb7400ea810f30ea239150e3c34370df534660d8687440d1f77070c991db30c86d19d0c831038
  | 6, 2 => 0x23760ef3236d967623508b5b230a61d322a816392296ccdb226fc5be226dd0f1225a76ca21f40ce021f0c94721d6d25821bc88db216d63b3212acd6b210a657020d3d93220d35b4c20c3fe2c2067d12a2039fdd72014b8841fe205301fc129df1fbf11151faf4e611f9c44651f9748ee1f1ebaeb1ee8be851ed2190f1ec054711ea3992f1e586d1a1e170bb41df14c881df000af1de8a87b1d7550671d62fcac1d5946d41d3ed48e1ceeaed11cdca4e31cc96ab41cb356241cabe4ef1c70b31c1c34d9931c1beac11c01e3b01bdc203c1bbefd001bb968751b972a501b5deaba1b4bbe1f1b1e05691b1873b51aaa505f1a5a4c231a2bcba219f58fc019b77579
  | 6, 3 => 0x2ffd292b2fbbe86b2f97151c2f8a205c2f748e8a2f5852db2f472b912f16dd022f11be422ef8c3142e90eeae2e70df342e6f4f4e2e346ced2d7eac952d67a0172d4599c22d3917e72cfd4cb22ceb468f2cbb12112c9221e72c05dd8b2c03ea872be59ae32baf016a2b7ac2912b57acd92a9c52822a8591002a82788c2a7c4f21298caa252967649129282edc28b01e08285bf08c28561fd3285367de27feb51427e213f726f7b5b526d983b326b8bfe526a601992675e936266a5768264570c026057a5825f8b47825da1d6025c57df725b251da2575f2e524ec15a824ebf29024da37ac241a1c8a2412110a23eecc9523b5113223a8da9423a42b1a23946e73
  | 6, 4 => 0x3c73557f3bd37f5f3bcc4b8e3bc9815f3bc2caa43b97b0ca3b8728983b5ae4283b3a508c3af2cabf3a98bcf63a75cc833a19683d39df606639b5118939aa4f6c39a6d15b3926f39f392535693839ba7d382dd9cf37c160c6376bb664371c7d3737062fe036e6415536d9930836a8270e364134b435e23bea35bd9f7035a264d3359c705f35823129357152763567738435389f9735031cd034f34ca034bb21593456a4b4341c8277340c055d33eeb11b33bf6f82339944133387c5c433809f07336ab0ed332ff08232998b1f329818b03251693232008a2931f8aa9c31f5d03d31be316231ab0b2d312d2bf330d26da530d1266330bf5dbd309887f3303ee06c
  | 6, 5 => 0x47610a6f4760de244717e5ee465d31f04656c44345f52ae245eb319d45d63c9845ba5e48458e39c24567b558453591d24516d08944ed04c244e3171544d2c58c44b1d3e7447765e3445136504421a80f441e71a94415fc2d43cfd02243cbdc4843a5743a4364a1c5433fa33f433f457e430e3baa4303f2f442ed00d242e2380a42d567a842a3036f4281a7ff426dcc12426d97334263cefb41f44f3541e3527841c6c275417c5d42417ae7e741730c3040d19f5740b605e64090fe93405380cd40429616402302083fa021c53f9875363f4b285f3efa4ee53eebff8f3ebf5c103e26d9273e12c7723e109cd53e0a297c3d658f233d0743823ce510603c8cf5fa
  | 6, 6 => 0x51b439c451a7fdc351a3b229518ce16f5172d85e514d96cf50fcb6f250c3a09350c083ea50069a494fd63c634f8a3cb44f85cab54f5a6fd74ed88a534ed591294ecd1a174eb45f814eb232304e9bbcc24e64a8444e2f66ed4e2ee3624de1bf624d8edfa44d6131384d0203e74ce69ba94cad02654ca2cc974ca1d2c24c9e5ede4c78e36f4c4ad1124be7f4694be198184bd0eb074b7a6d074b3060ba4b2d2a544aed9eef4ae18bf44ada94f34abd2d324ab096b74a993d914a7573514a70c6a14a2d7e3749abdc5a49a4fa0f49473550492e513d490afc4f489483274881c4db4856c310485681cd482ae52948034d1847a969a647732a21476d00b647623978
  | 6, 7 => 0x5fc4a3aa5fae7b465f8d1be85f25ee9c5f16df6a5ee642cf5eab043a5e68b93c5df3516a5dde93985dc250ec5d9e8de65d915def5d22bbac5d1909a35d132e8b5d03b9ec5cfc81f05c37300c5c1e25285bfa05395bdf984a5bbb23a85ba056165aea50af5ad8fd485a85e4375a1c401559c7cec759af2fc2591cbd04591490de58dbfe4c58d7e68458c2049758c01f9058bcfd23589b9a1a5883ea505818a86057e5178a57d8b51657d3de6e57d2593e57aab698577e281556c1f2db56662e7d563267f6562b742b55e828a7559b0952558acbc4557784d6553bc60054f14f5d54d7e45d549d984f545b3fd853b79f14532064855260e634524f0b2d52352cbc
  | 6, 8 => 0x6a0126386997d47e698d9ae06974934769627b62694eed636948c3f8689eda766821124f681ddbe9681298fa67fcde3967d47eb367cb468867c8afcb67c1f60667a1484c67964e69676ecbc2675d9f52675a6f456700302366e4cb6d66cebc78667b89e26652c00e6650bc98664ba43665d282e16582fc596572767065033ab064ef0a7e64ebaa8a6452eb0d6412729763be7c9d6397df7663885b0463877279636768f462f05efb62d8cb5d627d93c66261cfa96242053b6226436762263d7e6218058a61f0cf7061c5104061b265a161ae76a96186cf60617feb5d6130f73c6106adc260c36cc160c081b76073fe74602b50d2600a66675fdba23b5fd2e99f
  | 6, 9 => 0x75f302cf75d3fbe3758c4baf7566949a756326af75501bdf7543c5ee75300ff774c30ad374c266f174b13bf67452eaad74391d8f73c55ce372fab39972d87a3472c5acef723ff34272241ef571fe05ed71a877d9718e49e4715db15b712d46227086eda0706fc19e705a73bd70592c397045843b70385f63702fb3f870259ab47011161a6ff14a9a6fa51e8b6ee8d5556e7d846d6e3412e76e13b8366df384186db94d9f6db1357f6d91c27e6d55df3e6d3049b76d19a2926d13bca56cff97826cf58ff06cef22496cd3af3b6cbc51e66c5e9d666c55d0e46c11f35b6ba2e3c56b7b81816b0bb80b6b02f9706ae3ca936aca05646a962b246a4ef8b06a145e33
  | 6, 10 => 0x81eccf5781aeace18182b759817986fa81414c058103242c80ffe5d980f382ad7fd150b07f9e142e7f5b88137f41e43a7eed42a27ee6b2347eda54067e78e3fe7e6c2e5c7e1ab75b7de7889a7dd824b97dd204a97daa935a7d9e80da7d73adbe7d45896e7cd889d67cc86c177c4862047c2a65757c12411a7bdfce387badea667ba061757b61a87e7b5f19c27b4f3f5e7aff326e7acc2fde7abcaace7a98c0657a32935a7a2269da7a11990b79b4fb977976ef16790e21ff78b9b0b178b294d978b146c5789f81c67899585b7891b1e4787346327846c68b77b733fd77ad4d08779a8f9a776a2b537736eea3772d50a8770f060476575983764d3db5760b20f2
  | 6, 11 => 0x8e8f081c8e4e62f08e26e5f78e2455478e1df7b78e150a0a8df473898dc899218d7ea7078d5a4cea8d0191d98cc0e9ea8c833b648c1bec3a8c179b898c0b847c8b6e36028b02f4388af4dc708ae435ad8ac8737d8a7de23e8a7a9db88a58178c8a0a542789f99f2b89f2d53c89e9d6fb89e954c889aec08a89a709ca897d0b8e88fcfe5588b1ba0b888b2a70888a453687e5acca87d1a38f87c3da95879289638786dcb98779fbe087347efa872b340586c03d60862eae4f857ae7078577d8858573a2b885679d5f8534d079849fcae68498c64f8492bb1f843161b5840206a983c1141782e41c9182e2710482833fe7827719248232c4c082290e9782055ac2
  | 6, 12 => 0x99cb321b99ae8cb899a770e0994a338e99428cac992c9f8b99179fc898f79e2d98cd9ff198b5e8a798afad87985f075a985e0cf497680ef196e7d77e96dcce9c96dc14bf9684878b95fd127f95d47bb295cbfc5595826379957f42b2952cb06295225003951f3ae594e7b02b94c4371b945f6d9c94104a84940c7cb493fca1ae9372a159936a0d2693529b0c934f2dc4934e65a6934c35989347c003933b2ec79309a0c392f9ae4292d67fed9294202a9292f1b0923305679191109c913a60429129b39190ff414490d0378190bd79359081cf048fd91ed38fb4e8f18f8cf8c18f811d5e8f7d1bab8f648a5d8f40cfbb8f14c3be8eeea8918eeb1b098ed8ce4f
  | 6, 13 => 0xa3f8013fa3f6d802a3f1d7d4a3e292d5a3aa8a42a3a81e18a3a74f86a37ee83ca31bb4eaa2dee76ea2dae39ea2baa189a2a33140a296fa28a27c6a53a2753f31a26b989ca215ee3aa1ea4d8da1de28c2a1d495a1a14b3eada133f4d3a0fdb8f1a0bf9eaaa059fd58a011ab5a9fb9dc6f9fad54a69f6861d19f67cab99f2eb7e69eeb47399ee7a4ec9edd8d249e6e1c509e6c38869e5b2f2f9e31fd9a9e10cf259dccd3d09d47d3639d1ecbc39ccf3b6a9c7f14889c7675b69c6f54319c24f22d9c224ca49b6f6d719b6995939b57be799b52b2589b3c76da9b27dcd09b1a9d6d9ae36f199adf26369aafff8f9a992eb79a4ac63a9a3c86029a1501529a14c594
  | 6, 14 => 0xaebd7528aeb1faadae7a07f8ae651889ade4d713adbfcf38adb5c5f1adae2acaad818e10ad75e7d7ad5b4600ad40cc1bad245454acba7b0bac864c9dac638bfaac637b96ac4429e2ac207a85ac111203ac0d8531abe61769ab81ec76ab70c9b7aafa0448aaf860f8aade6832aac31883aab60831aaa346bbaa9e82cdaa4ba25eaa0cd030a9629ffba91adf6ca9167547a8fc3611a8f642f2a8cc5a0fa8c67f96a8b13832a8a01706a89a1b07a83bc052a8371386a826a19ea8120302a76b4f4da768b603a72733eaa6f81304a6e386d1a6c06946a6b8a354a681d6e9a6768364a63d7091a5da4240a54674b0a4bc745ba478f6c5a44c728da40d8ab2a402fa5b
  | 6, 15 => 0xbb874919bb36abccbb286430bad45c55bab30febba39020eba2efc95ba24316cba0e68efb9e9ea08b9b6ab6ab9a1b450b9859354b906c6e1b8feb566b8b3345eb8a2345fb80a3c48b7958c7bb792a617b75e26bbb749d50ab70873a4b6bbe3b0b6a18bcdb6608407b6187b80b5681dccb541d441b53b688ab525fe44b4be85ccb4aede80b44e9c26b40a363cb3ed0442b3d88913b3ce98b6b387cdb7b3582bc6b2f3d512b2c52d47b2a179deb2a00218b25935b8b22f7bd1b2295fe2b18aa1bdb1847852b153004db100fc19b0b62913b0b3b2e4b06aacf9b0499080b02a2632b0167aacaff9baf9aff5a17bafedb434afecda51afa33976af5aa227af2c52b9
  | 6, 16 => 0xc7d9c888c746d24cc71eb80ec6fa342cc6d99631c6d2eae4c6aebb1ec67fbef9c6590807c5ee501dc5da4ec9c5be59adc582e40ac576664ec52d6e65c512954ac4f09b0fc4f074e4c4ecdd46c48883b3c484c5f5c4596798c406c3f6c36f2174c36aab86c3409628c33ab815c3358b05c32e2226c3248b03c2d474bfc2d14f6bc1438dfbc13b630dc10cd7c1c0eb8503c0c07cc8c0c020cbc0aefa8cc072144bc060a091c047eb3fc01cb694bfee1807bfb9dd08bf7aba95bf4a4f5cbebd2cbbbe620193be3bf042be3ad37fbdca9c5bbd6f3cb2bd542918bd31a824bcf80b4bbcbcb0a6bc9980eebc5e719abc43d74abc0e880fbbfbc9c3bbc01f92bb9554cd
  | 6, 17 => 0xd3e71d49d3ca8f6fd2b65212d2659ac6d256e015d23889ebd2355385d228ce82d217c42fd1e2be24d1c8a31cd1adc1ced1a2bfbed1793065d1111cc7d1085540d094225ed0930e8bd0777e39d0352572d000bef7cfd59828cfa8f22ecf89ee0ccf6ae6fbcef2dcfbcef25eaeceb96c1ace766a17ce6a62a9ce5e6197ce502207ce152e9acdaf5712cd9720e3cd769649cd56adafcd029b64cc724561cc65a5becc43ba15cc3dbb03cbfdef38cbebf870cb9e4936cb69fc21cb65d138cb5b9707cb1e255ecb01ac37cad7f953caa044d6ca7e7a80ca77f1c2c9ea613bc9ac6cdec91ee96ac8bf4a13c886ac61c885fd88c87d0e7ec85246a6c803b5f7c7e9128d
  | 6, 18 => 0xdf53b4e0df4a96dddeda826fdec3fd5bdeb9fbbcde8060e7de3eef08de3a34dcde29ad41de1c5adddd978646dd8e5cf5dd8b140bdd580b4fdd1ba9c6dcf96d59dcd06569dccce8b7dcc2c8e0dcc2a8eedc7f4948dba5c180db81b71edb47ae8ddb2c04c2daf593efda5fee47da383ba1da288db6da1c7354d9e5fc5dd96a2915d963bbd2d9368b2ad8ec7b58d8bdf00cd85bd01cd83bde32d80fde76d7f8cb99d7eecd68d7d35212d7c8ad1bd7a2db09d7328f67d6d828a2d67cc18dd636b048d62437d8d5ca8787d5ba5b61d5b44c55d59bfc3bd55324bed500d448d4d98ad4d4a0f089d47285c3d44d07cdd43a869fd4283aa2d403029ad3f92539d3e8b119
  | 6, 19 => 0xec5ed828ec58b372ebed4b1aebd12c0feb813c55eb6474eceb1a9bc8eaf74023eaa2ced5ea72c138ea65f42aea3b5d21ea04d650e9c4d5cfe9bd95f2e99a86a9e991f997e985e137e9827d08e96cba81e95e0499e9200cc7e7d82b47e7b1ad2de68f2b45e6812e24e6352adae6344e52e6163fdce6040db2e5a19da1e5877c0ee57896c4e55dcb60e54da7b3e542f83be504e0b8e4ffbeeee4ec07f4e47e070fe42f6ec6e3f184ece3dba162e3c6f487e3676c3be34e74c9e349b99ce330b0c0e2ae087ce2616bd3e1c1513be17ef874e164f719e14c5bb8e112c699e0f4b508e0b0c46fe08e82c0e0524614e04da66be017b384dff1c629dfddf97bdf9bd708
  | 6, 20 => 0xf94426f2f9156a32f8eda7a0f8d39dbaf8d3116bf879b5d9f86d73fbf839bb09f8356f53f7ca0dcff7b797d3f7b627c5f77c0b91f760f6a9f751fd83f740740ff6cffb88f6b5bc52f65c75ecf64056e1f61649e1f5ece40cf5ad2c0ef58eb032f585bf3df585ad9ef541dda4f528b1c9f4fbad49f4e0ba2bf4938c9ef46fc605f421cbc3f3fd0e68f389f601f31a1c8cf30425ecf2ab5983f2962ebaf2942b95f21f4530f205f8cef1b18780f16b30a6f12b025ef0d41a31f0c1c55bf09f3fd3f02ec572efe872aaefe7b902efc142ddefa703a7ef6847e7ef4b19afef07fd09ee5322d1ee138399ed8ac93fed6ed504ed575de8ed4b93cded14e65eec9c2465
  | 6, 21 => 0xfff6ec14ffc21017ffaeeb31ff99db15ff7df0b5ff6a265dff4ea4d4ff4427feff2ee50eff0d80a2fec4a47ffe6faf54fe3b97bafe2c1ca4fdfbf995fdf3e27efdeac2f9fde5669dfdaefc54fda96cb5fda28674fd93ab53fd795453fd73a413fd5cace3fd42f7a9fd03f230fce313c2fc697111fc3bb189fc02cecffba0428cfb964055fb2f6e18fad792e2fad3ffe0facfb439fac83e9afac0f34cfa99b34efa5897d9fa1b5c1bf9aa5a48f96ffadd
  | 7, 0 => 0x18bc18ae18b98c2017c2485d175be9b216ed244d169ad4dc1658ec56159b56a615303b8814c25be71444561114352eb4141f8fdd141a2b17140ddc3213ec0a3313c64d7e13b478a213a260fd11c9fc59108cbea2106602d20f88aeee0ecd7e060eccb7400e62c7b30de1f81f0db6ae630db3a33c0d359d660d31a8270c11c00d0b8bbf6b0b5d6d290ae213d90a5133e10a4a18090a18d2fd09d69a7109c8d28f0801277907852a5a076fb91e07540f0806e4120e06c8af810626d8910566de440544cdf60499b2c1046cf47e0451cc9a0402104d0306fda902fbbdeb02f5fddb02c4093002b51b8801dd076b01c0cf2f0199277100f8abef00f26ece002f4827
  | 7, 1 => 0x2dadaeb82d8044ba2d6782ad2cfda1512ceb381e2cc710002c9d909e2b61f5292b5379482ad2a9b42aa950482a82788c292e66d928f2496d28dc699928a5bcb42862de56273fec7026c74c0626b609292538d78524f1d90e24c4815c24915091241a19e723a42b1a237a559e2373bfe1235a193a2315feea22f2b39022d42c94225227cd2232fccd2222d26421f40ce02140d9ce212bd53220c3fe2c20bd10b42039fdd71ed943511eb180c41e586d1a1e1b1b781db36f6a1d7d6fd81d0c61251cdca4e31c1160c61c02e4e51b9b06e31b92f38f1ae554351a2efa081a28899f1a01f53119e4b47719b15e681983ef5b19728323196939d2196926bf194d07b4
  | 7, 2 => 0x43cfd02243a4bde94303f2f442a809fe41ba41a0417604ab4133469f409f8ab4408d4406405648194027bccd3ff9d5ab3fd89f2f3eca17bc3e51fe3b3e22f7d83d99f5103d084ce73cc117773cb817103ca49d893c5cd0913c394efb3bcc4b8e3ba453603b8c25f93a9cdd1a3a4179283a3b4fbd3a2919be39c373523913ae5c3889bf72386dc6753849566837c160c6376a4f693661bf2535db2393358f846f35895b043567738435031cd034bd92e333e1e4f433ac49493387c5c43361156031dfadd331c32ec331b30d7c317904b9315f0dca313507a630bf5dbd30a941483092a0e2308358cd300da5172ff00c9c2f6a8dbe2f55b7b22f474c872f108687
  | 7, 3 => 0x5a0f56b159af2fc2592b668a58bcfd235883ea5057f3a3ab57c4634856713ef95656782a563a3637561e30b3560409b2555e780a54bb11625391b86c538ed0be532064855310cae852c780f052b2351452652dd551b439c45164663951529dc4509f8ca3509cfade50429db54fddd8694f85907a4f2308104f1c75a54e828a574def43ed4d2f3c8a4cae6cf64c8d80f44c50a0f34c11abda4c1021324b36c4a04b0d465449d837ae49c137dd49a1a3af493d4cfb492e513d48a30f484864ec2d481af57147e5621747c0936847732a21477294e646f3f1d646e757da46cd9c504656c44345d1eda14541e848452bb7f644efaef644aae862448b58424488eff6
  | 7, 4 => 0x764d3db575a337077515aaed72c1bc447278be2071e3fb2171cfbe3471cfa26f711403f870f15046704ba8337011161a6fb5b6716f7a8d556f36b6b86ee55b736e4243826e160c566e13b8366d7b8cdc6cb455396c96dad26c66751b6bf88c416bbf6b7e6afb3f026a75398c69da4585694eed6369415288690b0d3968f8c50e686021f667e36ec2679e3ab8679b211f675a94b06722ad0067103ec5664a2e4d6640f86d6608c413644d152063d8096f62df652162a89ff762a0b64a62615f4b62125aeb61b3740a618d5a7e60c081b7608a602b6013f4555fecffb25faaa4325f3a646d5ed2ab605dece3b65db7a25f5d017f515cfc81f05bff01595b176020
  | 7, 5 => 0x8fe353b78f8b65ae8f0950aa8eda536f8ed4acb68ec5c3078e9d72eb8d8425078cac4f718ca1ca418c0b847c8b9a7c8c8b8c33598b3625d88b1d15ca8b02f4388ae474e18ac1d32889e954c8895dd9a188c8f8608863d05b87b4a88f878389bf87263362868acfaf861a5c8185b3ccb1857f377784fccbd184d2c17584135e9583b31a7d83490ab08302b3d682adecd8824f20f68201726981c952838130b34b80b185228077f7197f2d59fd7e0ce9f17db0481d7d82bb8b7c7dc63b7c3a52057ac3e1087a98c0657a5ac63379ff8fe9795af53879200ff078e4f5a278ba6f2e789f81c67831aaa377fd2b0377cbd18277b733fd773a3b4c770282c076abcfae
  | 7, 6 => 0xa3f8013fa3ac4ce7a32c9765a312e913a2753f31a1f4e361a0c6aa12a039bc45a022680c9f33e81a9f1d56679eb318869e60f45a9deb9d439de491ff9ce2885c9ca6bdbc9c31e4e49c0a3ca09bea8a5f9bca85189b8d905f9b4c7f429b0e75849aa7bad89a7f96a99a6daa2d9a31aaa699d4553f9972845b993e76f198e90a5598d247e09839f57d97e4107297942172976de83c97631862967edfc8966e67f096221b2195d47bb2956af0e495546bd09504611494ea215094dbd1b494acc9529492ddb2943d5a679437159c941af6919353153f93494f89933b2ec792a935379298bfd39291ef969244de83924276379191109c90dec3a290943691902d5b0c
  | 7, 7 => 0xbbfbc9c3bbc01f92bb5f66ffbab4727aba47a138ba427f45ba2b822dba11faf3b9653685b8db3bf4b8b93da7b8285278b7f96484b7c3fbc4b7794bf6b749d50ab60aa1c8b5e0fc76b53fb63ab4ed1118b40748eeb2c52d47b275c1e6b22b6cb2b19e29acb18aa1bdb1838f47b158ad0fb14a7c74b0bd8805b0b62913b0b06ff8b040f069af99e6ccaf359018af0a244eaedcf6e2ae08364cadf62d26adf473f8ad7136f2acf9e6a8aba7945fab7128a0aabb0592aa8034c8aa7319c3aa6baa8ba99d0106a9536d8da9167547a8fc3611a8d53ae9a8aceb64a888922ba837e8f9a77db8c7a768b603a64e8b36a5ef21d7a5cfa42ba5157678a4a77657a44c728d
  | 7, 8 => 0xd2598addd1e2be24d175aa0ed16613ead111535ad0bc3a17d07dc621d03a22d3cff609b7cdef810bcd52d7cdcc724561cc3c097fcbfdef38cbd6d1cbcbbcb7cecb78c448cb3cc489caf82cfdcad7f953c9d81675c9ad816cc9ac6cdec98e47ffc972257ac93ee6dcc90dcec6c8d430ccc8357a45c82a4e78c7abb727c68acfd0c66c1ee5c629c73fc5ee501dc5ca4838c58557c3c5825014c55b362bc4ecdd46c4da6697c4cca2acc47d69b0c3753fb4c3254894c2d474bfc28c98a4c2157f87c18ac36bc169a7a0c13b630dc11b76cfc0cf08e9c0a94172c0701b3dc060a091c026c9e4c001045bbf75efa6bef995f1bebd2cbbbe769f18be620e8cbc0e880f
  | 7, 9 => 0xe9e3dfc4e9877a69e7baf5ffe78c552be72b167be666e665e6527f1ce604fcffe5f93c5de5f2c308e4e004dee45de151e4386609e3f184ece2afe6ece2760958e1f09bdde1edd638e1df1b87e183f5d5e0c63e71e061e7bde010dfbadf1b03fdde53bb01de33e284dd44ebefdccedae9dcc8f24bdcc2c8e0dc851221dc5b1b28dc06615adb7c6105db2c04c2db27b5cbdae1e332dac958abdabcacbbdab6ff36da288db6da067d68d982c8fbd8ec7b58d8dedc62d80e38fad7fdd228d7f8cb99d7c3a15ed7b87841d77ae2dbd65b2656d6363344d5f72ec6d5e14379d4b5a9d7d4a0f089d43a869fd3c303add35f5289d358ca24d2c7c583d2925225d271ba71
  | 7, 10 => 0xff123350ff0a3806fee73185fee14d72febb539efe7f2f72fdf4a2a0fddfc652fd76da79fd73a413fd210eb2fd1304b1fcf71076fcd4c3e5fcbe9363fc4e4806fbadfa39fac83e9afab21684fa5ed6e4fa359d84f9a8b337f92dd199f8eda7a0f8ec2452f8d80eccf8037aa5f7f3cd67f77c0b91f75ba0adf65c75ecf63b5758f61649e1f542c7dcf528b1c9f46969daf303c3f4f1dccc71f0a9d6b2f0457ffef02ec572efb5a3deef6634edef2e9b0feeca28f2ee9b0dd6ee12c54dedacebacece046c1ec58a0dbec4ae460ec01c0ebebed4b1aeb5f51f7eb047504eac36ef1eab44034eaacf0eceaa4b7c1ea5d0618ea57a2c0ea079399
  | 8, 0 => 0xfe971ab2f92dd199f61649e1ee12c54deab44034e5f2c308dcc8f24bd43a869fc708d5a6c68acfd0c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187959437159c8f8b65ae8302b3d677cbd1826e42438269904ec962a89ff75d017f514e31041e481af57146d9577144efaef6448b58423ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf0566de44
  | 9, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0c0c0f0f0c0c0cc00cc00cc00cc00ffffffff00000000eca0eca0eca0eca0aaaaaaaaaaaaaaaaffffc0c0ffffc0c0cc00cc0000000000a8a0a8a0a8a0a8a0
  | 0, 1 => 0xf0f0f0f0f0f0f0f0eeee0000aaaa0000ee00ee00aa00aa008888888888888888ffff0000ffff0000f0f0c0c0f0f08080cc00cc0088008800ffffc0c000000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0f8f0f8f0f8f0f8f0eeaaeeaaaaaaaaaaccccccccccccccccffff8888ffff8888cc80cc8088808880ff00ff00ff00ff00e0e0e0e0a0a0a0a0
  | 0, 3 => 0xaaa0aaa0aaa0aaa0ffffc0c0aaaa8080aaaa8888aaaa8888ccccc8c888888888c0c0c0c0c0c0c0c0fffff0f000000000fcf0fcf0fcf0fcf0ff00fa00aa00aa00
  | 0, 4 => 0xcccccccc88888888ffffcccc00000000fcf0c0c0fcf0c0c0f0a0f0a0a0a0a0a0ffffc0c0ffff8080ffaa0000aaaa0000aa00aa00aa00aa00cc88cc8888888888
  | 0, 5 => 0xfafafafafafafafaccc8ccc888888888fff0fff0aaa0aaa0f000f000f000f000ff00ff00aa00aa000f0f0f0f5f5f5f5f0f0f0f0f0f0f0f0fffff0000ffaa0000
  | 0, 6 => 0xf0f0f0f0f5f5f5f5cccccccc00000000ffff0000aaaa0000f0f0f0f0a0a0a0a000ff00ff00ff00fffc00fc00f800f8000000ffff0000fffff0f0f0f0e0e0e0e0
  | 0, 7 => 0xccccccccddddddddccc0ccc0ccc0ccc0ff00ff00a800a800ff00ff000a000a00ff00ff00ff00aa00ccccccccc8c8c8c8c3c3c3c3c3c3c3c3fcf00000fcf00000
  | 0, 8 => 0xff00ff00000000005a5a5a5a5a5a5a5aececececa0a0a0a033ff33ff77ff77fffc00fc00a800a8000f0f0f0f0a0a0a0a33333333777777775555555555555555
  | 0, 9 => 0x333333333333333300ff00ff55ff55ff33ff33ff33ff33ffffffffffaaaaaaaae0e0e0e0e0e0e0e0ffff0000ffff5555fcfc0000f8f80000fff00000fff00000
  | 0, 10 => 0xfe00fe00aa00aa00ff00ff00fa00fa00ff00ff0088008800eeeeeeeeeeeeeeeeffffccccffffcccccccccccc00cc00cccc80cc80cc80cc80fff00000faf00000
  | 0, 11 => 0xc8c8c8c8c8c8c8c8fcfc0000fcfc0000ff33ff33ff33ff3300ff00ffffffffff00000000ffffffffccc0ccc0c8c0c8c0fcfcfcfcfcfcfcfcffa0ffa0a0a0a0a0
  | 0, 12 => 0xf0f3f3f0f0f3f3fa8a8a8a8a8a8a8a8cc33cc33cc33cc33eeeeeeeeaaaaaaaa7777777777777777cccccccc88cc88ccff33ff3333333333eeee0000eeee0000
  | 0, 13 => 0xeeaa0000eeaa0000ffffaaaaffffaaaa00cc00cc00880088fff0fff0fff0fff0f0f0f0f0f0f0a0a0ffaa0000ffaa0000ffaaffaaaaaaaaaa55ff55ff55ff55ff
  | 0, 14 => 0xff33ff33bb33bb33ffffccccaaaa8888ccccc0c0ccccc0c0cccccccccc88cc88f0a0f0a0f0a0f0a0faf0faf0faf0faf0ffff0000eeee0000f0f0f0f00f0f0f0f
  | 0, 15 => 0xcc88cc88cc88cc88ffffffff8888888800cc00cc00cc00ccffff0000a0a00000ffff0000f0f00000ffaaffaaffaaffaaffa0ffa0ffa0ffa000ff00ff77ff77ff
  | 1, 0 => 0xfc00fc00fc00fc00ffaaffaa00000000eeeeeeee00000000ff00ff00aa00880000cc00cccccccccce0a0e0a0e0a0e0a0fffff0f0fffff0f0a5a5a5a5a5a5a5a5
  | 1, 1 => 0xffff00ccffff00ccff33ff33ff77ff773377337777777777ee00ee00ee00ee008800880088008800ffccffccffccffccff00ff00bb00bb00f0f0f0c0f0f0f0c0
  | 1, 2 => 0xffa0ffa0aaa0aaa00ff00ff00ff00ff011ff11ff55ff55ffcccccccc88808880ffccffcceecceeccffccffccff88ff88ff00cc00ff00cc00ffa0ffa000000000
  | 1, 3 => 0xff00ff00aa00aaaaaaaaaaa0a0a0a0fff0fff0000000000055005555555555ccc0ccc088808880ff00cc00aa008800fcfcfcfcf8f8f8f8c0c0c0c080808080
  | 1, 4 => 0xffff0000fafa0000cccccc8888888888ffffffffaaaa888800cc00cc44cc44ccaaaaaaaa00000000cccc8888cccc8888ff00ee00aa00aa00cccccccccccc8888
  | 1, 5 => 0xf00ff00ff00ff00f5555777755557777fcfcfcfc000000000000ffff0000aaaaffff8080ffff808033cc33cc33cc33ccf0f0f0f0f0a0f0a0aaaaaaaa55555555
  | 1, 6 => 0x55aa55aa55aa55aa00007777000077779999999999999999ff00ff00cc00cc00ffffccccffff888888888888ccccccccff33ff33aa22aa22ff00ff00ee00ee00
  | 1, 7 => 0x3c3c3c3c3c3c3c3cff00ff00ff55ff55aaaaaaaaaaaa0000cccccccc80808080aaaaaa88aaaaaa88ff00ff0000ff00fffffffafaaaaaaaaaffa00000ffa00000
  | 1, 8 => 0xfa00fa00fa00fa006666666666666666ff00cc00ff008800333f333f333f333f1111111155555555ff88ff8888888888aa55aa55aa55aa55cc80cc8000000000
  | 1, 9 => 0xffccffccaa88aa88337f337f337f337ffff0fff0faf0faf0f000f000a000a000555f555f555f555fcccccccc333333333333333322222222ffffc8c8ffffc8c8
  | 1, 10 => 0x33333333fffffffffffffffff0f0f0f0f0f0f0f000000000ffffffffa0a0a0a0aaaaaaaaaaa0aaa0fcfcfcfca8a8a8a800003f3f00003f3fccccccccccc0ccc0
  | 1, 11 => 0xeecceeccaa00aa00ff33ff3300000000f0c0f0c0f0c0f0c033ff33ffffffffffffffffffaaa0aaa0aaa8aaa8aaa8aaa8ffffffff33333333ffff000033330000
  | 1, 12 => 0xf0fff0fff0fff0ffaaaaaaaaffffffffaaaaaaaaeeeeeeee3030303030303030ffff000fffff000fffffffff00cc00ccff00ff0033003300cccccc88cccccc88
  | 1, 13 => 0xffffffff22222222000000005555555500f000f000f000f0ffffffff00ff00ffffffff00ffffff00ffffeeeeaaaaaaaaffffffffaa00aa00f0f0f0a0f0f0f0a0
  | 1, 14 => 0x22222222222222225555555500000000cfcfcfcf00000000ffff5050ffff505000000000ffccffcc1f1f1f1f1f1f1f1fcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c
  | 1, 15 => 0xffccffcccccccccceeaaeeaaeeaaeeaaffffffffccccccccff330000ff330000ffffffffffaaffaa3330333033303330ff00ff000f000f00ccffccff00ff00ff
  | 2, 0 => 0xffffffff11111111ffffffff55555555ff00fa00ff00fa00dd00dd00dd00dd00ffffffff808080805555444455554444ff00ee00ff00ee00ff88ff88ff88ff88
  | 2, 1 => 0xff22ff22ff22ff223f3f3f3f3f3f3f3fff55ff55ff55ff55ffff8800ffff8800ffffffff33ff33ffffffffffff00ff00ffffffff303030300f000f000f000f00
  | 2, 2 => 0xf8f8f8f8f8f8f8f83377337733773377fe00fe00fe00fe0000000000cc00cc00ffffffffffff0000ccc8ccc8ccc8ccc8ffccffcc00000000ec00ec00ec00ec00
  | 2, 3 => 0xffffffffa8a8a8a8ffffffff88008800ffffffffaaaaaa00aaaaaaaaaa00aa00ffffffffbbbbbbbb0000000044444444ffc0ffc0ffc0ffc00000ffaa0000ffaa
  | 2, 4 => 0xff0fff0fff0fff0fffffffffaaaaa0a000ff00ff00000000ababababababababccc0ccc00000000000000000ff00ff00ff33ff33ff00ff00ffffffff00550055
  | 2, 5 => 0xcccccccc8800880000000000ccccccccaaaaa8a8aaaaa8a8ff00cc0000000000aa00aa00ff00ff00aaffaaffaaffaaff00aa00aa00aa00aa0055005500550055
  | 2, 6 => 0xff03ff03ff03ff0333003300ff00ff000000eeee0000eeeeff00aa00ff00aa00f5f5f5f5f5f5f5f55050505050505050aaaaaaaa88888888cccfcccfcccfcccf
  | 2, 7 => 0xffff0000ffffccccffffffffaa88aa88ffffffff00aa00aaffffff0000000000ff00ff00a000a000f0e0f0e0f0e0f0e0f5f50000f5f50000f0f5f0f5f0f5f0f5
  | 2, 8 => 0x3030303030303030000333300003333ffffffff03030303ffffffffaaffaaffececececececececeecceecceecceeccaa88aa88aa88aa88ffff0a0affff0a0a
  | 2, 9 => 0xffffffff0a0a0a0affff1111ffff1111fffffffffafafafa0000000000ff00ffcf00cf00cf00cf00ffffffff00f000f00000000055005500ff30ff30ff30ff30
  | 2, 10 => 0xffffcc0000000000fffafffaaaaaaaaaffffffffcc00cc00ddddddddddddddddfefefefeaaaaaaaaf0f0f3f3f0f0f3f3ccffccffccffccfffcf0fcf000000000
  | 2, 11 => 0xff00ff33ff00ff33ffffffff00003333aaaaaaaaaaaa8888ff00ff00ff00cc00ffffffff00330033ffff0303ffff0303ffffffff000000ff000000000f0f0f0f
  | 2, 12 => 0xaaaaaaaaffaaffaa0000fff00000fff0ff00ff00fff0fff0ffffc000ffffc000eaeaeaeaeaeaeaea5757575757575757aaaaaaaaa8a8a8a8ff11ff11ff11ff11
  | 2, 13 => 0xfff00000f0f00000fcccfcccfcccfccc005f005f005f005faaafaaafaaafaaaf00000000fcfcfcfc3322332233223322cccccccccc00cc00ffffffff000f000f
  | 2, 14 => 0x77777777ee00ee00000000000f0f0c0c0f0f0c0c00000000fffff0f0ffffffff00000f0fffeeffeeaaaaaaaa0000fcfc0000fcfc000f000f000f000f
  | 2, 15 => 0x5f5f5f5f5f5f5f5ff0f0e0e0f0f0e0e05f005f005f005f00eeaaeeaa00000000ff80ff80ff80ff80ffff3333ffff333300000000ffffff00000000005f5f5f5f
  | 3, 0 => 0xffffff00aaaaaa00330033003300330011ff11ff11ff11ffffffffff33003300ff00ff00ff33ff3300ee00ee00ee00eeffffffaaaaaaaaaaf5f5f5f500000000
  | 3, 1 => 0x3ff03ff03ff03fffffff0f0aaaaa0a000ff00ff33ff33ffffffffffa000a000ffff0055ffff00555500550055005500ff00fc00ff00fc00fcfc0000f0f00000
  | 3, 2 => 0x444444440000000000ff00cc00ff00cc0fff0fff0fff0fffafafafafafafafaf0a0a0a0a0a0a0a0accccccc0ccccccc05454545454545454ffff0000ffff0f0f
  | 3, 3 => 0xccffccff0000000000000000ffffccccccccc8c8ccccc8c84444444444444444bbbbbbbbbbbbbbbbffffffffeeeeeeee0000ffff0000f0f0afaf0000afaf0000
  | 3, 4 => 0xfc00fc0000000000fffffffffff0fff000330033003300338080808080808080ffffffccffffffccffff55550000000000fc00fc00fc00fcffffffffffffaaaa
  | 3, 5 => 0xff00ff00fc00fc00cc88cc8800000000ffffff00ffffaa00c000c000c000c000ccddccddccddccdd00ff00ff00cc00cc5550555055505550f3f3f3f3f3f3f3f3
  | 3, 6 => 0xfafafafaaaaaaaaa0f0a0f0a0f0a0f0adddddddd0000000000ff33ff00ff33ffee00ee00cc00cc000000000055ff55fffaaafaaafaaafaaaff0fff0f00000000
  | 3, 7 => 0xfff0fff05500550000000000fc00fc00cc00cc00aaaabbbbaaaabbbbf0f0f0f0f0f0c0c0a0ffa0ffa0ffa0ff0f5f0f5f0f5f0f5ff1f1f1f1f1f1f1f1
  | 3, 8 => 0xccccccccc0c0c0c0ffffffff0f0f0f0f0f0f0f0f000000000000000033333333aaaaaaa0aaaaaaa01111111111111111333333330000000000000000ffaaffaa
  | 3, 9 => 0xcccccc00cccccc00fffff000fffff000ff00f000ff00f000aaaaaa00aaaaaa000e0e0e0e0e0e0e0e00000000eeeeeeeeff55ff55000000000505050505050505
  | 3, 10 => 0xffffaa00ffffaa00ffccffccff00ff00ffffcc00ffffcc00fffffafafffffafaffffaaaaffff0000fefefefefefefefefcfcfcfccccccccc00000000aaaaaaaa
  | 3, 11 => 0xffffffffc0c0c0c0cccccccccccc0000fcfcfcfcf0f0f0f0ffffa0a0ffffa0a0ffff0f0fffff0f0fffff5555ffff5555ffffffffffffff0000000f0f00000f0f
  | 3, 12 => 0xffaaffaaff00ff00fffffffff000f000ffff00ffffff00ff00000000f0f0f0f0fffafffafffafffaf0f0f000f0f0f000ffffffaaffffffaaffeeffeeffeeffee
  | 3, 13 => 0xfafafafaf0f0f0f0f0f0f0f0f000f000fff0fff0ff00ff00aaaaa0a0aaaaa0a0ffffffffffffccccfff0fff0f0f0f0f0f0f0a0a0f0f0a0a0ffffccccffff0000
  | 3, 14 => 0xfffffff0fffffff0fffffffffcfcfcfc000000000000ffffa000a000a000a000fffcfffcfffcfffcffffff00ffff0000ff00ff00ff000000eeeeeeeecccccccc
  | 3, 15 => 0xf0f0f0f0c0c0c0c0fffff0f0ffff0000f0f0f0f0f0f00000000000ff000000ffffffffffffccffccfffffcfcfffffcfcffffeeeeffffeeeefffffffffffff0f0
  | 4, 0 => 0x555500005555ff00ff00f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x2c0f0241d402c1107017402c0106c004068070180340081900403402c1805017402c1605414404c0f0240340080f02403402c0d0400c402c0f0480340440e0400c403c0e0340c402c0a0240340200701803401402010034
  | 4, 0, 1 => 0x14250180340140201800402c0702403404c0f0540640680f0181d402c0f0481f40882405021402c2408021408c0f0240340880f08021402c0f0801f40780f018034
  | 5, 0, 0 => 0x140b0443900d4050e00606c03502c2b0dc1400d40b044100d80c502c1101c2700d4350d01400c33502c3203c2700d42b03c2700c31502c110c02700d40b0442f09c17502c1103c2e00d40b0b42c05003502c2b050030a940b0442000c2950a01103c2700d42602c07018035
  | 5, 0, 1 => 0x2c2b050400a54350d01401803501402018030a54080440705003502c0f09c0311140b10c0f05003502c0f0800900d40b0442700c42502c1103c0310541103c2710031502c2b03c3f00d40b03c3e00403502c3d03c1400d40b0f00f05003502c3b03c2700d40b044340e8035
  | 5, 0, 2 => 0x2c0f080030cd40b11c1605003502c2b03c3a00d40502c0f0744d51300203c0600d4220440f08003502c1112c3603142b03c1400c3151281103c2700d4111240f09c035014480b01407d44703c3e00c3150140b044141194350442700c2950140b03c0403140b0440f1140c5
  | 5, 0, 3 => 0x2c5603c2700d40b1540f1500c502c3409c0900d41a14c0f01803502c0f1480600d40b03c0313c4e502c110dc2700d40b0ac2700c2950082b03c1400d40502c0f1441f51402b03c1400d40b0440a09c03502c2b03c0313d40504c0600c29502c1109c030a940f05003138315
  | 5, 0, 4 => 0x2c0f0800600d4051780606c035088110901400d40b1740f09c03502c0f0f80317140203c0600c5b502c2b03c5a00d40b0ac5906c03502c110902000d40b03c060041d51204703c1407d40b1600f05021502c5703c1400d44c04c0f01803502c0f0500311143503c27024035
  | 5, 0, 5 => 0x2c6903c141a141303c0600c5b50140b01c0610142b1780f0500350140b0180319d43503c2700c33502c3409c030cd40b0442710029504c2b03c1400d4050445e06c6650140b03c6500d40b0440f19063502c1103c6200d40b1840f018035014111804b03140b0443617c175
  | 5, 0, 6 => 0x2c111c01400d40502c0f1444050d40f0500900d40b0d01402403502c6903c3e00d40503c6f0180c502c2b050030a54350ac340500350146e03c0607540b03c0d05040502c0f09c031b540b1b02c09c03502c2b1ac1400d41103c2700c3151a82b03c1400d40b11c3e00c295
  | 5, 0, 7 => 0x81103c2700d40b1e40f09c0350440f0382700d40b0440f1900c50d40f09c0600d40b03c1400c78502c3409c0600d40b1dc0f00c4f51d80b03c0600d40b01c360180350141103c7507540b0ac0f1d003502c1400c291394051a87305021502c471c81405d4710ac0f050035
  | 5, 0, 8 => 0x148101c0600d40502c1105080504c1103c2700d4051a80f1fc2150140b0181d0a547e04c0f01803502c0f09c031f540b03c0d09c0351f0110d01400d435044340504051ec110d01400d40b03c3614403502c7a03c2708540503c600180c50141303c0607540b03c27024405
  | 5, 0, 9 => 0x140b2200600d4051788706c03502c6903c1408540b2180f0f80350445e03c2700d41103c851800c502c8403c1407540b0ac0f08003502c160500100d40b03c0600c83502c0f1480313540502c820180c502c5503c1410141103c0310431502c2b12c1400d40b03c27100335
  | 5, 0, 10 => 0x2c110402700d40b11c0f05000502c8a03c0900d40b03c140244050140b1cc5100d40b0442700c2950d4110d02700d40b2240f0500350d42b03c1410140b0ac340504051ec2b03c1400d40b11c2c0501f50882b03c1400d40b0446b09c0351300b03c0607546a0440f09c035
  | 5, 0, 11 => 0x140b0181b19940523c0f01803502c4703c1407d40502c0f1fc1f502c0f0341400d40b2380f09c0350ac0f00c4f0c540b0ac0f0501d502c1103c2010140b0600f05003502c1103c0323540b03c270184050140f1808c03140b03c150180c502c0f0541422d4710440f09c035
  | 5, 0, 12 => 0xd42b03c2700d40b24c0f0240350681101c1400d40b2480f02403502c4703c5100d40b0ac3409c03502c9103c2700d40b2400f0501f502c0f0181d16d40502c0f14403502c861cc1408540b0ac2405003502c5503c2700d40500819018035014020180305d40b11c07018035
  | 5, 0, 13 => 0x1ec1103c2700d4050080f01840502c1100c410a540502c0606c0050140b0b03e07d40b25c0f0501f50140b0500325940b0ac0f1500c50140b0bc5105d40b0444b09c03502c0f0500325540b2400f14403502c3c050030a540b0ac0f05066502c1103c9407d40b03c27024035
  | 5, 0, 14 => 0x2c2b03c1427940b2742c0501f502c1103c1c00d40b11c240502150ac1400c290c540b03c140849c502c8e03c0310540b1540f05003502c0f09c030cd4051202c0f803502c1103c9b00d42602c0f0181d502c9a03c1400d40b044992600350d41103c2710140b0443409c405
  | 5, 0, 15 => 0x2c0f0240310540b0ac0f0501f502c340500313941103c6403031502c2b00c4f0a541103c600d80c502ca103c1400d40b0ac0f28003502c0f09c0327d40b03c140240350141303c0610140b11c0f0f81f502c2b0d01400d40b0440f09c1d50140b0101b00d40203c36018035
  | 5, 1, 0 => 0x2c2b2a41400d40b0440f050a851202b03c1400d4a70443405003502c1103ca600d41303c360180352940b03c0607540b03c1400ca4502c1103c2000d40b0ac34050a350141101ca200d44811c0f0f80350781103c1400d40b0ac0f09c40502c0f09c0600d43503c1400c4e5
  | 5, 1, 1 => 0x2c0f1900d03146903c1408431502c0f0249800d40b11c1906c03502c112b41b19942b03c1400cac502c0f0500100140b03c03104335014ab03c0600d40523c0f00c4d50140b03c032a941103c640380c502c0f0340303140502c8706c6650140b01c0313540b0440f09c665
  | 5, 1, 2 => 0x2c110d02700d40b1a40f0844f502c0f018032c940b0ac0f0504050140203c0600d40b2c40f05003502c1103c272794a70ac0f05003502cb003c2700d40502caf05003504c1103c6403140b01c060040350140b03c062b941109c030a431502c0f0500107d40b11c0f0f8405
  | 5, 1, 3 => 0x2c111900c0a540503c0600cb650140b0440f2d544703c1407c31503c0d050030c540b0440f09c1f502c0f0504013940b0f40f0506650084703c0600d4020200f01803502c110d81b19940b2240f00c4f502c0f0180310540b2d00f09c03502c0f2302700d4b302c0f024035
  | 5, 1, 4 => 0x140201c0600d40502c0f018bb502c112a42700d40b11c0f07c4f502c0f0340313d4480440f09c03502cba03c1400d40504c0f01803514c0b03c0900d4b902c110501750d41103c2728d40b044640400c502c110d02728d40503c5100c315014b803c5100d40502c0f050b75
  | 5, 1, 5 => 0x2cbe03c2700d40b25c0f05003502c0f188030cd40502c730f80350440f09c032b140b21c0f09c03502c2b03c2700d40b0440f25003502c0f0241b00d41311c0f01803503c0e0341400d40b03c0900c0c502c1103c272f54051b80701803503c27024030c540b03cbc018035
  | 5, 1, 6 => 0x3c2700c330c540b03c360181d50ac0f1801400d40502c0f050c1502c2b1cc1400d40b2100f05003502c69050210a54350440f00c41502c0f0501f17140b0443400c4150d4110d00313d40b03c513000350140b044032fd40b03c2700c4d508c1103c2700d40b03c2700c4e5
  | 5, 1, 7 => 0x2c2b03c1400d40b11c1407c29502c0f1900c0cd40b0341400c29502c4703c0331140f0500900c31502c5503c0313d40b11c0f0f80350ac34050030c540b0440f030c350440e0401400d45503c1400c31502c1103c2710140b3080f01803529c1103c2700d40b0440f0540c5
  | 5, 1, 8 => 0x148103c0607541103c2000c31502c0f0500313940502c1103cc651300b01c0600d40b03c0900c4f502c2b03c7f00d40502c4b0180c502c2b03c0310540b1a40f0501f50d42b03c0313d40f09c0600c3150140b144030a540b0ac3400c4f502cc503c2700d40b03410050035
  | 5, 1, 9 => 0x2ccd3301400d40b1a40f08021502c2b0c01400d40b11c7305021502c2b0bc1405d40b11c0f050cb50140b1cc7f08544c02c0f14403502c1103cca00d40b09c0900c29502c190041b00d40b0ac0f00cc95014c803c0600d4280ac0f05003502c4731c1405d4050080f00c4d5
  | 5, 1, 10 => 0x2c2700c290cd40502c0617c1750440f0383603140b01c0600c5b50080f0180100d40b0448512c0c50440f1802700d40504c0f00c4d50140b03c0333940b0447309c03502c6c03c2000d40b0440f1004151a42203c1408540b0ac0705003504c5503c1400d40b03c640180c5
  | 5, 1, 11 => 0x2c8603c1407d4350ac1400c29502c113481b00d40b1a4240502150140b2304b03140b03c5100c5b502c0f080030854110d02700c3150140f0180334540b0ac1400c4250ac0f050400c540b11c0f0181d502c4703cd000d4350441400c2a502c55050030a540b33c0f018035
  | 5, 1, 12 => 0xb09c0600c2953500b03c5100d40b11c0f050d350140b01c0607544a0ac0f05003502c7703c1400d41303c0600403502c0f0541408540b0ac0f1004f502cb103c0313d40b0500900c29502c2b03c3e00d41a0440f0501d502c560d01400d40b0440f09c035
  | 6, 0, 0 => 0x145302c0f0184060141103c1400cd160140b0bc1405c3360444703c0313c31602c2b03c1400c1760141103c541800c60147903c1400c31602c9d0441400c29602c1103c140d81f61304a0440f05003602c1111c0f0501d60140b04424050036014792e00f05003602c110500335c29602c110d80313c296358113541400c316
  | 6, 0, 1 => 0x3580b044d500c4f6014111641b00c3161f80b0440f0500360140b0443409c03602c1111c2405003602cad21c0f05003636c0b0440f0501f602c1103c1400c9c60140b01c1400c3360140b0ac0f0504060147a03c140843160140b03c140180360140b0440f050da6364d80440f05003602c0f0d8030303363500b0442f050176
  | 6, 0, 2 => 0x1201103c140d80360148f03c1400c3360140b03c0617c03602c113840f00c4f60140b0440f38003602c0f0500100c2160140b2081401803602c1103cdf05003602c5d3780f00c4f60140b21c0f0504060140b03cdd0180361300b0441400c2a61b04703c1400c316014350440f09c03602c0f0500600cdc602c6c0440f09c036
  | 6, 0, 3 => 0x140b1e80f0844f61301103c2700c31602c0f050063980360140b0440f05066602c1103c143940360140b03c0600ce46014e30440f0500360140b03c0606c40602c4703c140180360440f214600500360140b03c7f018036014020440f00c4f60140b03c060304063880b03c1400c7d60440f050400c45b60140b1e40f00c4f6
  | 6, 0, 4 => 0x2c1111c0f05066602c1103c3e00c5b602c2b03c140d80360140b044e805003602c110502700c29602c6c11c0f00c4f60140b0440f1500c61300b044370500361300b0ac1400c29602c4739c0f05003614c0b03c360180360140b2280f00c4d60140b1741400c2960140f050031f43160140b044070501d60140b03c141004d6
  | 6, 0, 5 => 0x140202c0f0180363b01103c1400c3163ac0b0ac0f05003602c1103c2700c2160140b0bc140181763640b0440313c29602c8703c140d80363a80b0440f0500360440f050031703160140f050400cc31602c2b03c1402403602c112b40f05040602c1103c4013c5b60980b044070500363a40b0ac0f0500361300b1580f050036
  | 6, 0, 6 => 0x2c110500100c2960140b01c140180360000b0440f00c4150140b044f100cf063bc0b0440f05003602c0f0d80606c0360140f1808c05003602c11050030a4ee60140b39c1400ced60140b03c0313c7d602c0f0d80600c0c602c0f0541401803602c1111c0f1500c611c0f050030843162940b0440f050036014020445906c036
  | 6, 0, 7 => 0x140b03c0600cf760140b0ac0f09c03602c1103c0313c5c60140b03c4013c3360440f050403d831602c113d41400c296014f40440f0500360140b0442c0501f60140b03c3e00c336014130440f00c4f602c1103c1400cf361300b0440f0fc03602c1103c3409c0360140b0441400cf2602c0f0503600c4d61300b1740f050036
  | 6, 0, 8 => 0x1300b0441410029602c8a03c0600403602c4703c140841760140b2c00f0500360140b0440f0500060140b0440f00cfa60140b03c141440360140b3e41400c29603c140d8030cc31602c690440f05021602c0f0500600440602c0f3e01400c33602c1903c1400403602c4703c030844f60680b0440f00c4f63b00b0440f00c4f6
  | 6, 0, 9 => 0x2b03c1400c3150140b044340500361300b0d01400c33602c6c03c1400c5c63a40b0440f0504060140b0440f0510260140b4040f0500360140b4000f0180360140b03cfe0180c60140b3fc0f018036014111780f00c4f602c1103c140d84060140b03cfe0508b63f40b03c3600c3360145d3f00f00c4f63ec0b0ac0f050036
  | 6, 0, 10 => 0x140b0440f2800360140f050061003160140b2d00f0500360141302c0f0180360140b03c8c0500364180b0440f050f660140b4140f05003602c2b03c1400c3360148114c0f0180360140b03d0405040602c1103c403d84f604447050030a43161303503c1400c33602c110bc0f09c0360146a0440f00c4f640c0b0440f050036
  | 6, 0, 11 => 0x2d0d11c0f0504061a41103c1400c3160150c03c1401803602c1111c3405003602c0f0500335c33642c0b03c140180364280b0ac0f05003602c0f0502702403602c0f0d80313c3360140b0440313c29602cff11c0f0180360148a03c0600c3164240b0440f00c4f602c4703c1400d08641c0b0440f0500360140b03c0600c636
  | 6, 0, 12 => 0x14111645e06c03602c1103c6400c0c61300b0440f0e80360140b03d100500360000b0ac0f00c4f502cb411c0f0500360140b43c0f00c4f602c4703c8c0500360140b0440701803602c9d03c1400c3360d41111c0f0500361300b1b02c0500363500b044d50500360140b0445900d0e60140b0440f0501f602c1103c2700c176
  | 6, 0, 13 => 0x140b0440f4480360140b1e81408429602c0f050030845c602c2b03c540500363b00b03c1400c7d602c1111c0f0501f602d110440f05040602c1103c0d0500360140b03c061004f602c5d03c1400c5b60140b03c3e018036014020441400c29602c1111c0313c2960140b0440f09c4060140b1e41400c2960147a1a80f050216
  | 6, 0, 14 => 0x3b00b03c141003360140b11c0f0f80361301103c1428c31602c1103c14398ee60140b03c2c0f80360140b0440f00d1660140b4540f0500363f40b03c3601803602c6c11c1400c2960140b044a90500360140b0440f14403602c0f0500600d14603c140d80600c31644c0b0ac0f0500361300b0440f00c4f602c690440f00c4f6
  | 6, 0, 15 => 0x2c1103c1400d1a602c6c1a40f0500361300b0442700c2961201111c0f05003602d1911c0f0500361ec1103cd5050036130020440f0500360141103c1400d18602c2b03c140180361300b1e40f0500362040b0ac0f0500363640b0440f0504061303503c140180360140b0451705017602c11050400a45b61300b0d014018036
  | 6, 1, 0 => 0x2c9d03c140180361300b0440f0511c60140b2440f00c4f60141112c1400c31602c1103c270240360141103c6005040602c0f0500600cd761300b1e80f0502160140b0447305040602c0f0d80600c4f646c0b0440f05003602c0f0502700c33602c113480f0500360140b0ac0f0500360140b050030a47d602c1103c270d8036
  | 6, 1, 1 => 0x2c0f050030ccee60140b050400a433602c2b11c0f0500360140b03c0606c03602c6c0b01400c5b60140b03c0600c0c602c2b03c2c0500364740b0440f050036014130441400c29614c0b11c0f0180361300b0440f28c4f63640b03c0313c3360141103c1400cac61300b0445906c0360140b21c0f0500363ac0b0440f09c036
  | 6, 1, 2 => 0x140b0444b00c4f61300b03c1400c7d602c4703c1400c8b602c4721c0f05003647c0b0440f0506660140b03c1400c4d60140b03cf101803602c470500308429602c0f0500100c3360680b0441400c2960145d03c0313c3163b00b0441400c2964780b0440f0500360140b03c1400c4e60140b2f80f05003602c11050030a45c6
  | 6, 1, 3 => 0x2c4703c1400c4d60440f050030c522602c1103c0313c5b60440f180140d80360146a0441400c2960140b4840f00c4f602c111cc140d8036068530440f0500364800b0440f05003602c6903c1400c21602c1103c141480360140b1e80f0501f602c4703c0606c036014111781400c29602c4703c0600c0c63880b03c1400c336
  | 6, 1, 4 => 0x2c7903c1400c5b602c0f050270180360140b49c1400d0860001103c2700c31502c140d8030a43360145302c070180364980b0440f0500363b00b03c1400d2563501103c1400c3160140b0440f0512461300b03c1410033602c1103c3e48c0363ec0b0440f09c0360440f1901400c316130130440f05003602c11050403d8296
  | 6, 1, 5 => 0x140b0440f1fc4060000b0ac1400c29502c914b00f050036130111780f05003602c111540f05003602c1103c1400d2b63580b0443405003602c1103c14080036014111781406c0360140b03c144a92960140b03c1408528611c0f050030cc3160147b0440f00c4f602c1103c2700c3360081103c1400c5b62181103c1400c316
  | 6, 1, 6 => 0x1300b0446b05003602c1103c143984061306a0440f0500364284703c1400c3160440f050030c52e602c1103c6400c4f60140b03c0313c3360440f050033d83160140b0440f0512d64280b0440f09c03602c7a03c140845b63640b03c0600c4f61300b03c2702403602c1111c0f0504063587b044d505003602c1103c0313d226
  | 6, 1, 7 => 0x3f40b2d00f0d8036130350443405003602c1103c3600d3160140b0440f4c003602c0f0500600403602c1103c8500c0c63580b3541400c3360140b2280600c29602c1103c144bc03602c610440f0500360143803c140180363500b0440f00c4f60140b0440f0f81f602c0f0500600cee602c111641b00c5b60140b05006100296
  | 6, 1, 8 => 0x2c1103c140240363500b1e40f05003602c1103c5409c0360141103c1400d3563a40b0440f0500360d4110ac0f0500360140203c1400c33602c4703c0313c33602c474d00f0500360440f1900e05003602c4703c1400c1f602c110ac340500360140b045330513261300b0441400c29602c690441400c29602c860440f00c4f6
  | 6, 1, 9 => 0x2c1103c36030406014480440f0f803602c1103c3617c03636c0b0440f0500360140b0441400c67644c0b0440f09c0364280b11c0f00c4f602c1103c0313d2e60140b03d040500360000b0440f1900c502c1103c033d84f6130710440f0500360140b0440f0744f60140b4dc0f05003602c1103c1400d36602c0f050031f45b6
  | 6, 1, 10 => 0x140b0453a05003602d0d11c0f0500360980b0440f00c4f602c140d80600c2961300b2280f0180360140b1740f01803604c1103c1400c5b60140b044070504061f81103c1400c3161300b03c14018406014114e40f0504060140b1641b00c3360140b045380500361300b0440f1d003602c6c2180f05003602c1103c361fc036
  | 6, 1, 11 => 0x140b0440f09c03602c9d0440f0501f64f40b0440f0500360141103c141983161300b03c2700c3360146e0440f0501d61300b0441428c29611c0f0500600c3164f00b0440f00c4f602c1103c270180360140b03c8c00c0c60140b2441400c2962040b0440f09c03602c0f050400cc5b602c114ec0f05003602c7a2180f050216
  | 6, 1, 12 => 0x141303c1400c336015400441400c29602c1103c2c09c0361a81103c1400c5b64fc1103c1400c5b60141103c540303163580b3541401803642c0b03c1400c4d602c110bc140d81761f80b0440f00c4f63580b0ac0f0500360445e03c1400c5b60140b03c0600c4f6364d80440f00c4f602c0f1900d0500364f80b0440f050036
  | 6, 1, 13 => 0x274480440f0500360140b03d420180360680b03c1400c3361300b0ac3405003602c11050030a45b60140b0440f1984f63b00b03c1400c3361300b2440f0500360140203c1401803602c8603c1400c2161d80b0440f05003602c4703c0600c4f602c1101c140d803602c0f050031703360140b03c0600d41602c1111c0f09c036
  | 6, 1, 14 => 0x440f2141400c3160140b044730500360140b1640606c03602c1103c3600cf76014530440f2880360140b0441906c0360145e03c1400c3360d41103cd50500361300b03c140240360140b1740313c2960140b0454306c0360d41103c1409c036130350ac0f0500363640b0440f05003602c8a0ac0f05003602c110d01409c036
  | 6, 1, 15 => 0x140b0440f0f840602c8a03c0600c5b602c2b03c1400c4e61300b0444b0500360140b0441b00d4760d41103c1400cee602c0f050061005b602c0f050403d83360140b03c0600d46602c110d01400cee60147b0441400c2960146a03c1400c3365140b0440f0500360141103c600500c65100b03c1400c336014130440f0501d6
  | 6, 2, 0 => 0x3bc0b0440f00c4f60444703c600500360145302c0f00c4d60140b0445906c66602c1111c730500365280b03c1400c3360140b044731fc0362186a0440f05003602c111901400c2961300b03c270180360140b050030a433602c1103c1400d4960140b5200f05003602c471c80f0500360000b1a40f05021502c11050030a5226
  | 6, 2, 1 => 0x3f40b0440f0d84064fc1103c1400d2e602c860441400c29602c1103c8500c4f602c1103c3600c6360000b0442700c2950140b21c0f06c0360440f050361003161300b1740f00c4f602c111901005003602c4703c1400d4c602c690440f0800360140b52c1400c296014d80440f00c4f63500b0441400c29602c5503c1400c0c6
  | 6, 2, 2 => 0x140b0441407429602c2b1640f050036014b403c1400c3160140b03c030304d6130350440f0504061f8130440f0500360140f2301400c31602c0f0500600c5c60154e0440f0500361300b044340504061307b0440f0500365340b044340500361a4220440f0500360141303c1401803602c47050030a4336014110d01400c316
  | 6, 2, 3 => 0x2c930ac0f0500360000502c0701803502c1103c360f8036014810440705003602c9103c1400c5b61300b03c1400c33602c6903c1400c3360141100c4f0a43164280b11c1400c29602c11050030a52e60680b03c1401803602c110ac0f0504063b00b03c1401803602c11050033d8296014020440f0180360140b03c1b00c4d6
  | 6, 2, 4 => 0x2c1103c1400c8360146a03c140180360140b044820500360000b03c0d0500350140b03d5100c7d602c9d0440f0504060140b0443400c4f60980b0441400c29602c2b03c1409c0360145e03c1401803602d5003c1401803602c1103c14100d760140b1b02c0501f602c1103c361004f60141103c1407c31653c0b0441400c296
  | 6, 2, 5 => 0x140b0500600c2960140b044880500360140b03d54018406014130440f1500c60140b2d00f00c4f63b00b11c0f0500360140b0440f1fc0360140b03c8c00c4f602c0f05006100f664f00b0441400c29602c1154c0f0500360140b0440f00c4160140b04552050036014350440f00c4f60000b11c0f0501f502c2b03cd5050036
  | 6, 2, 6 => 0x2c1111c0f1fc0360140b0440f00cc9655c0b03c140180360146c1202c0500360140b03c0600c7d61f80b0441400c2960140b0440f07c4f61301103c0313c316014111780f05066602c1112c1400c5b614c0b03c0600403602d560440f05003602c2b03c1400cee60000502c0f1440351300b0440f0501d65540b11c0f050036
  | 6, 2, 7 => 0x2c0f0180100c0c60140b1e40f0501f60140b04414198296014130440f01803602c0f0500100c8b63580b0440f09c03602cbe03c1400cee60155a0440f05003602c470500600c29602c690442405003602c5d03c0313c5b65640b0440f05003602c113541400d5860140b058140180361300b03c1400c9f61300b03c1428c336
  | 6, 2, 8 => 0x2c0f0500100c4d61300b03c1401803602c6903c14018036014480440f00c4f60140b12c1400c3360140b2440f0501d602c1103c3600c0c602c1103c150500361ec1103c1400c5b60142b03c1400c3160140b1740f0504060140b044300500360000b03c2702403502c0f0180106c0360140b0442f05017656c0b0440f050036
  | 6, 2, 9 => 0x5780b0440f050036000350443405003502c110ac0f09c03602c6c11c0f0501f602c1111c2f0501760140b0440f0515d6130350440f09c03602c0f050030cc5b60148703c1400c3160140b5700f05003602c8a0440f09c0361300b0443409c0360140b0445403029602c1103c1409c4061300b0ac0f0504065340b0ac0f050036
  | 6, 2, 10 => 0x140f050031343161300b0440f050666014020441400c17602c1103c14100ee602c1111c070500360140b1e40f1440360140b0440f0516160140b0441406c6661f80b1540f0500360148f0440f0500360140b5800f0500360980b2440f0500363640b0440f1004f60140f0181b00c3160140b57c0f0500360140f01803030316
  | 6, 2, 11 => 0x156403c1401803602c0f050030cd2260140b0440f3f80c602c1103c140745b60140b21c0f00c4f602c112141400c29602c5d03c140d80360140b0456305017602c4703c140f80360147b03c1400c3360140b0ec0f05003602c1103c140044060140b0440f05162646c0b0440f00c4f602c1103c1400cc360140b0ac0f00c4f6
  | 6, 2, 12 => 0xb03c2700c33502c1103c1459c0360140b0441400c4260141103c1400d6663507c0440f0500360140b03c0605c0c602d6503c1400c5b63500b03c1400c336014531b80f018036044ad03c1400c31602c0f1901400c3361b04811c0f0500360440f00c4f0c45b602c1103c640d80c61300b03c14018a361300b0440f1500c6
  | 6, 2, 13 => 0x2c1103c1400d6b60140b03ca201803602c111640f09c0360140b0440f00d6a60140203c0606c03602c2b03c1400c4060140b12c1401803602c4703c145a403602c11050361002960150c0440f0500365a00b0440f0500360000b1540f05003542c0b0440f05003602c8603c1400c3360140b03c031344f60140b1b02c050406
  | 6, 2, 14 => 0x140b2d01400c2960140b0440f0f80360140b03c1400d6d60140b2301400c2960140b0440f0516c602c920440f09c0360140f00c4f0cc3160140b1648706c036014350441400c29602c0f050030cd2e602c112b40f00c4f6014530440f1d403602c0f0500600c5b60444703c1410031602c0f050033d83360140b03c14074336
  | 6, 2, 15 => 0x144a0440f0500360140b0441407c2963580b044d505040602c1103cf805003613011050030a43160680b0441400c17602c1103cd509c036000350ac0f0500350980b03c1400c3360140b5b80f01803603c140180100c3160000b0ac340500350140b0440f00cc461300b0ac0f09c03602c47050030a50860140b0440f1004f6
  | 6, 3, 0 => 0x140b0445412c0c602c0f0500600d226014020440f05040602c1111c0f1004f60140b1e40f0504063a41103c1400c31602c1111c0f0f80364f00b03c1400c33602c1103c1400d1461300b0440f0509e602c1103c141985b602c6c0b0140d80361300b2c00f0500360147b03c140180360000b03c140240355bc1111c0f050036
  | 6, 3, 1 => 0x1300b03c8c0500361f80b03c1400c3363500b03c1401803602c1103c540305b602d720440f0500360141103c1400d71602c610440f00c4f602c110ac0f05003602c11164ad06c0360140b0b01400d7061f80b0440f0d80363640b1740f0500361b80b0ac0f05003602c0f190140180361300b0443405003602c1103c2700cee6
  | 6, 3, 2 => 0x47c0b0440f0500360000b0440f08003502c6c11c0f05040602c1103c3600c4f60140b044c7050176014480441400c29602c8603c140180361300b0440313c2960140b0445906c4060141303c0600c0c60140b0441400c2a60000b03c270180350980b0440f0501d602c0f0180100c4f61300b0440f2800361300b2d00f050036
  | 6, 3, 3 => 0x140f0180313c3161300b0440f09c4065340b0440f09c03602c0f0500600d2e602c1103c1400d7460145e21c0f0500365cc0b0440f05003602c0f0500600cf660140b03c140181d602c112144b0500360140b03c0600d0e60141103c2700c31602c1103c1400c4e60140b03c141983363a40b0440f00c4f61300b0440f0501f6
  | 6, 3, 4 => 0x130350440f050a360140b044370500360140b0ac1400c2960140b044730502160140b03c540303360140b0440f050cb60140b0441400d7561300b04434050a360140b03d540180360140b03c5100c1760140b03c141007d60081103c140d803602c7903c140d80364441103c1400c3160440f038140d80360145302c0600c296
  | 6, 3, 5 => 0x2c111643606c0361300b044a90500364f00b03c14018036014130440f0504060157a02c0f0180363a40b1e80f0502160140b21c1400c296130480440f0500360140b1e80f05068602c7a03c140d82160140b1580f0500360980b03c1401803602c1103c1400d79602c1103c1400d78602c1103c1400d77602c0f23176050036
  | 6, 3, 6 => 0x140b050031342960140b3c40600c2961300b0440f050bd6044ad1780f0500360140b1e80f0f803602d110440f00c4f602c4703c140844060680b0440f0504063b00b0440f0504063641103c1400c3160140b0181b00c29602c1103c141005c60140b018030302960140b5ec0f0500360441400c290c45b63b00f050030cc316
  | 6, 3, 7 => 0x1300b0ac0f050036014111780f05040602c690ac0f0500360d41103c1400c5b60140b0440f0fc0360140b0440f1900c6014111cc1400c31602c4703c1400d7060140b03c1400d7d602c0f2141400c33602c110d01400c5b61f80b03c140180361305302c0f0180360140b2304b05003602c0f5f0140180360140b1740f050036
  | 6, 3, 8 => 0x3640b0440f00c4f602c5d11c0f0500361301103c1400cac602c112b41400c2961300b21c0f0500360140b03c140186662940b0440f0501d602c1100c4f0a45b63b00b03c0313c3360146a0440f05040602cb403c1400c5b602c0f2301400c5b602c0f0503600c7d602c1103c1409c03602c0f034140d80360140b03c031347d6
  | 6, 3, 9 => 0x2c7a0ac0f05003602c0f050361003361300b03c1400c4e602c1103c1400cee60140b044141002961300b2f80f0500360140b0457e05003602c1103c2700c4060140b0440f0181d61300b03c0606c0360140b0440f3400361300b03c0600c0c604c1103c140d803602c1103c1407c5b602c1103c2700c4160141400c290cc316
  | 6, 3, 10 => 0x140b03c1400d8263500b044340500361f80b0440f1500c66040b0440f0500361300b0440f0513160143503c1400c33602c4703c1400c68602c2b03c1400c2961300b03c1400c4d60141103c6000c4f60140b0d01400c33602c580440f0500360140b0447300c4f60140b03c540180c602c116000f0504060140b0442f0517f6
  | 6, 3, 11 => 0x350440f09c0350140b1740f00d8660140b00c4f0a43360140b03c1400d8560140b5200f00c4f60445e03c140d80360000b0443409c03502c1111c141002961300b0ac0f050a366100b0440f05003614c0b0ac0f0500360140b60c0f0500363880b0440f0500360000b0ac0f050405000050080f0180355540b03c14004036
  | 6, 3, 12 => 0x2c690440f05040602c4703c1400d29602c140180100c2960140b1b02c0500360140b3e40f050036130a70440f050036014ab0440f0500360140b03c1407c3360140b03cfe0502161300f050030cc3160140b1b0730500360140b2280f0184060140b1e42c0500361a81103c140d80361201103c1400c5b60140b1e473050036
  | 6, 3, 13 => 0x2c11040140d803661c0b0440f0500360140b0440f050d3614c0b03c0600c5b63a40b0441400c29602c2b03ccc0500361b80b0440f09c03602c2b03c1406c03602c2b03c1400c0c602c110503600c2960140b0440f0e803602c1103c1428cee602c1103d540d840602c0f214140180360140b1e8730502161300b0440f050406
  | 6, 3, 14 => 0x140b1a40f05021602c8703c1400c5b60140b03c140180060158b0440f0500360144803c1400c3360140b0440f00c4f61300b03c0313c33601414018030a43160140b03c750180360440f050e600c3160140b4340f0518a602c6c11c2c05003602c2b03c1400c5b60140b6240f0500360458803c140d80360141103c7f00c316
  | 6, 3, 15 => 0x6380b0440f0500360143503c1401803602c113840f05003602c5d3780f05003602c1103c272600360140b03c1400d8d60140b0d0140180360000504c0f0180350140b0440f050ae602c0f0181b00c5b602c8a03c360180360140b2440f05040602c0f018030305b602c9d0440f0f80366300b0440f05003602c0f05036018406
  | 6, 4, 0 => 0x440f0d80303031602d110441400c29602c112640f09c0360140b0180313c29602c1103ce600c4f602c6911c0f0502160140b03c1400d8f6014110bc1405c31602c1103c1400cb2602c2b03c1400ca360140b0442700c29602c0f050031345b6014020440f05003602c1111c0f00c4f60140b1e40f05003602c1103c542140c6
  | 6, 4, 1 => 0x3c1400c330c45b602c6c11c0f0500360140b1b00f1fc0360140b0440f6480360081111c0f0500360140b0440f0519160140b0444b05040602c7911c0f0500360140b0445906c036008080440f0500360000b0ac0f09c03502c1103c1400c416015900440f0500360140b03c140181f61300f0500600c3160140b1e80f050216
  | 6, 4, 2 => 0x141103c1400cb660140b1740f1004f61300b0440f09c0360140b03c040500360146a044730500363640b0441400c2960140b0442f05c4f602c7a11c0f05021602c9103c140d80360140b1e80f1fc21602c1103c450500362cc0b0440f09c0363b00b050030a43360140b0441465193602c1103c141005b60145302c0f0181d6
  | 6, 4, 3 => 0x147b0440f05040602c1103c3605c0c602c0f0505200c3360140b1b01400d9560140b0440700c4f614c2602c0f0180360144803c1401803602c792400f0500361300b03c0600c4f60140b03c1400c7d60140b11c0f0501f602c1103c03030d760140b03c0d0500360140b03c542300c602c8a4440f01803602c1111c5906c036
  | 6, 4, 4 => 0x2c1103c6405040602c7a0440f09c0360140b03c1410033602c4703c1400c7d602c2d0440f05003602c1112c140d803602c1103c14101226014130440f050036014110519800c29602cad03c1400c33602c1103c141019760140b03c0600c1d60140b1e42f05017602c0f00c4f0cc5b60140b03c1400d966014111801400c296
  | 6, 4, 5 => 0x1281103c1400cee60000b0440f09c4050140b0642c0500360146e044070500360141103c1400d99602c0f2148c05003602c4703c1400c21602c1103c2700c2960140b03c7f00c2163500b0440f0504063b00b0440f05003602c1103c142f003601402044070500363f40b0ac0f05003602c1103c362880360140b0440f050bb6
  | 6, 4, 6 => 0x3c14018030c45b65100b0440f0500361301103c600500361300b044730500360140b0440f5519c60140b03c2702403602cde0440f00c4f602c4703c141003360140b0440f66cf766680b0ac0f0500360145d3f00f05003602c5d03c3600c4f61300b0440f09ca3602c860440f05040604c1111c0f05003614c0b0440f09c036
  | 6, 4, 7 => 0x44471780f0500360140b0440f6740360141103c4013c3160140b03c070180361f80b03c0600c0c64280b11c0f05040602c1103c141012e60140b1b02c0f80364780b03c1401803602c1103c14100f662e40b0440f0500360141103c3e00c3161ec1103c140d80360140b0446b05003602c2b03c1400c4f60153f0440f050036
  | 6, 4, 8 => 0x140b044100500361a81111c0f0500360980b0440f0504063a40b03c1400c3360146a0440f1fc03602c1103c1400d9e65280b0440f0500360140b21c0f05066602c0f0503600c3360000b11c0f0f803502c1103c2706c0360140b0441400c29601435044340500364240b0440f0500361300b050030a433602c1103c2700c0c6
  | 6, 4, 9 => 0x6800b0ac0f0500360148f03c1400c7d602c1111c1400c2960140b0447f00c29602c0f67c1400c336130110d01400c31602cad03c140180360000b0ac0f0500350140b0441605003604c1103c3600c0c64f00b0440f05040602c0f0180313c5b60140b43c0f0500363f41103c3600c3160140b4640f01803602c1103c2700c5b6
  | 6, 4, 10 => 0x140b03c0600da460440f0500335c31602c690440f050036015a302c0f0180360440f0d80313c3161f80b0440f05040602c1103c140d81d66880b0440f0504060140b2280f01803602c110dc1400cee602c11050e600c2960140b03c1400da160140b03c1401840602c1103c0100c0c60442b03c1400c3160140b0440f1d0036
  | 6, 4, 11 => 0x2c8769c0f0500361300b0443400c4f602c4703c140184066980b11c0f05003602c6c2742c05003602c1103c6409c0362741103c1400c3160140b03c2700c3364f40b03c1400c33602c470640f05003602c1103d540d803602c1103c2700ca3602c112b40f0506660140b03c0600da560000b03c1400c4e502cc20440f050036
  | 6, 4, 12 => 0x2c6c11c0f0f803602c110d8030302960440f1801400c5b602c111cc1400c5b60140b03c1400daa61300b0440f1fc0360140b0440f051a9602c110ac0f00c4f60140b045a800ce461300b0440f00c416130350440f00c4f63640b1740f00c4f602d1103c1400c3360140b1540f05003602c8a11c0f018036014111804b050036
  | 6, 4, 13 => 0x1300b0440f00cc966b40b0ac0f05003602c9d0440f00c4f602c1400c290cc5b63a40b03c14018036130280440f050036014480440f0501f602c4703c1400d1c60d41103c3405003602c0f0503601803602c1103c0335c4f6014fc0440f00c4f60140b064146b00360140b0440f6ac0361300b0500600c29602c1103c3f00cee6
  | 6, 4, 14 => 0x2c472440f0500361300b0442f0501760140b1cc1400c33602c1103c140d86660140b6bc0f0500360145d03c1400c3160140b0440f50c0c60140b03c14024036014350ac0f05003602c1103c7f6b80363640b03c1400c33602c6c0ac0f050036015640440f05003602c0f050060240363640b0440f0d80360140b0ac34050036
  | 6, 4, 15 => 0x3f40b0440f09c0361300b044070500360140b0444b0500360140b0444b0500c6015400440f0500363a40b11c0f05003602c1103c850504060440f0502700c3161302b03c1400c3160140b03c1400db461300b044300500360140b03db305003602c1103c1400db260140f1801400c3360140b045b105017602db00441400c296
  | 6, 5, 0 => 0x140b1740f00c4f6014c80440f0500366680b0440f09c0360440f050030c4ee601411050400a431602d1103c140180360140b0440f0800361f80b0440f09c0360140f1bc140180363641103c0313c3160140b03c270180360000502c0f0181d502c1103c540d80c6014810440f0501d602c8604473050036014f40440f050406
  | 6, 5, 1 => 0x14350440f05040602c1111c0f0800360140b03c1400dba60140b044340504060140b0441400db960140b045b805003602c1103c7f00c5b61300b0ec0f0500360140b045b705017602c1103c2700c4f61300b0ac0f00c4f602c2b03c1400c2160440f0500100c3160140b0441400db6602c1103db505040602c1111c4b050036
  | 6, 5, 2 => 0x2c1103c0313cee60140b0444013c29602c1103c6405003602c1103c640500c60140b03c1400c3360140b045bb0500360140b0443e00c29602c2b03c340500363640b03c140180360140b2d00f05040602ccd0ac0f05003602c1103c1400d2260140b03c8c05040602c5d11c0f00c4f602c14018030a45b60140b24407050036
  | 6, 5, 3 => 0x140b6f40f0500360140f180140180360000b0440f09c0350140b0440f051bc60140b1cc1401803602c4731c0f0500361300b0441400c42602c1103c0100c4f61301103c141003161ec1111c0f0500360140b03d4b0500360140b0640606c0363500b0440f0500360146c0b01400c3160881111c0f0500360140b0181b00c176
  | 6, 5, 4 => 0x140b0440f051c3602c0f050e600c3360140b0440f031c263640b0440f00dc1602c1103c1400dc066100b0440f00c4f63f40b0443600c2960140b0440f15063602c110bc1405c5b602c4703c1400c33602c1103c1400dbf60140b03c7f00c3366800b0440f09c0360140b1e40f05021602c1103c14101be6044140d8030a4316
  | 6, 5, 5 => 0x1300b0440f0f803602c860440f1fc03602dc90440f05040602c2b0bc0f0500360d41103c140d803602c110ac1400c2960140b0441405dc860140b03dc701803602c1101c1400c5b67180b0441400dc5602c6c03c1400403602c1103c1400d2e60140b04472050176130350441400c29602c1103c3600dc4602c110d0140d8036
  | 6, 5, 6 => 0x2ccf0440f0500360140b03c1400c9f60140b5940f050036014480440f0504060140b0441417c17653c0b0440f05003602cb403c140d80361300b0440f1004f60140b0441400dcb602c1103c1400dca602c0f230140d80360140b1b02c00c4f6
  | 7, 0, 0 => 0x140b4341103c1400dc0502c1103c0313dc17015ce02c1103c1400dc0502c6c03c1400c3370140b045cd03c1400dc004f00b0440f0500360140b045b103c1400dc0502c1103c1400dcc71300b0442f03c1400dc6e02c1103c140d80370140b0440f050033b9d0a0140b0440f00c4f702c1103c140180100dc000980b0440f0500360141103c54050030c5cd90140b0440f00c4f7
  | 7, 0, 1 => 0x140b044140d8030a5c0502c116dc0f0500370000502c1103c1419984c0140b0440f0504075340502c1103c1400dc0002c4703c1401803644c0502c1103c0313dc0502c1103c1400cbd70140b0440f1500313dc0b0440f050030845b71300b0440f0500305dc050440f0500600c3170007e02c1103c1400d80502c110501b00c1770140b0440f051cf00dc000140b03c14018036
  | 7, 0, 2 => 0x3b00b0440f050030cdc0514c0b0440f0504070140b1b00f0500600dc0502c1103c141002970140b045d103c1400dc0502c7a0440f0504070140b03c1400c210cdc053ac0b0441400c2970000502c1103c5403180502c1103c0600c4f70148102c1103c0313dc0502c0f050030cc7d70141111c0f050030c5c050440f0b01400c3170140b0440f051c700dc0502c1103c1400dd07
  | 7, 0, 3 => 0x140b0440f0505f00dc0b0440f0500305c5b70140b0440f3741400dc4c3ac0b0440f0500370140b0440f05003721c0502c111c80f0500370000b0440f2141400d80502c1103c1400d9c7015d302c1103c1400dc0502c1111c0f00c4f70140b0440f0b00313dcfd0140b2d00f0500370140b045d203c1400dc4c02c1103c140d803702c110bc0f0500316dc0502c1103c1400d317
  | 7, 0, 4 => 0xb0440f0503610180502c2f03c1400c3370140b0441400c290cdc0502c1103c141005b702c1103c140d8030a5c0001411050030a431602c7a0440f0503600dc0502c1103c146500370140b1b04703c1400dc0502c1103c1400ce470140b0440f0501b101c0502c6c03c2c0500370140b0440f0507f00dc0502c1103c1400d4c70140b0440f05003101c0502c1103c14030407
  | 7, 0, 5 => 0x140202c1103c1400dcd602c1103cd50500373500b0440f0500305dc000140b0440313c2963ec4c02c1103c1400dc0502c1103c1400d8670000502cb403c1400d80502c0f0500305c3370000502c0f2301400d80502c0f0500600c2174280502c11050030a5c000140b0443405003602c1111c0f05003101c4c0140b0440f09c03714c0b0440f0503600dc057500b0440f050037
  | 7, 0, 6 => 0x2dd60440f0503600dd0a1300b0440f05003744c0502c11050030a5d550140b0440f0500370140b11c0f05003085c0502c111501400c2973b00502c1103c1400dc4c02c1103c1400c3370140b03c1400c33495c000140b0440f0501f602c1103c140d81b00dc001301103c1400c316015d502c0f0500600dc0b0440f0503600c0c70140b0440f050a3101c810680b0440f050037
  | 7, 0, 7 => 0x2c1103c640503600dc4c02c1103c540500370140b03c140d8030cdc0502c1103cfe0500370140b4001103c1400dc0502cff0440f050037358050440f050030c5c0502c2f03c140180370140b04414018030a5c052040b0441400c2970140b0440f050403d9c001300b0440f00c4f60140b0445903c1b00dc0502c1103c1400cf771b80b0444703c1400dceb02c1103c1400c5b7
  | 7, 0, 8 => 0x140b1b01103c1407dcfd0140b0440f0504070140b04447050030a5c0b3fc1111c0f0500370148a0440f050030c5c0502c110b01400c2970000502c2b03c1400d8053ac0b03c1400c3370140b0440f0500318dc0502c1903c140180370140b03c140180305dc0504c0b0440f0500370000514c0b03c0600d9131300b0440f0500370148114c1103c1400dc0502c7a04473050037
  | 7, 0, 9 => 0x4280b0440f0500316dc0502c8a0440f00c4f7015d702c1103c1400dc000140b03c1400c4d60140b0440f0504013dc0502c1103c140f803702c1103c1400c3316dc4c0140b0440f0500370140b1a41103c1400dc000140b03c0606c0360000502c0f018030318000440f050030c45b61300b0440f0500600dcd60140b0440f00c4f70000502c8703c1400d84c2040b0440f050037
  | 7, 0, 10 => 0x3ad3c02c1103c1400dc0502c1103c1400c2970000503c1400c330c580502c0f050360180370140b0445412c1400dd060140b0440f0504070000b044ad03c1400d80002c1103c0313c5b60140b1e81103c1400dcfd02c1103c140d80377640502c1103c1400dc4c02c1111c0f05003702c690444703c1400dc0502c1103c1400dd871300b0440f0b01400dc051b0480440f050037
  | 7, 0, 11 => 0x502c0f00c4f0cd85302c1111c0f0500370000b0444703c1410180502c11050030a508702c1111c0f050030a5c057680b0440f05040702c1103c140d80313dd1302c1103c1400c5b74280502c0f050030cdc0b1e81111c0f0500370140b1e81103c7f00dc053ac0b03c14018037014111640f050030c5c0b0440f1501400c5b70000502c1103c1410180502c1103c145a4037
  | 7, 0, 12 => 0xb0440f0503600d80502c0f5441400c337015dc02c1103c1400dc001300b0441400c2960140b0451703c1400dc0502c1103cf10500370140b0445903c0313dc0502c0f1501400c3370000b03c140180100d80576c0b0441400c2970141103cd5050030c5c0b0440f0500600c5b70140b0440f0501b00dc8102c1103c1400c5b70140b0440f05003031c0502c116a00f050037
  | 7, 0, 13 => 0x140b0440f05003489c0502c0f0500600c3370148102c0f050030cdc0502c6c0440f0504070140b0440f3540313dc000140f0500600c31677c0502c1103c1400dc0502c1103c1400cf0702c1103c2c0500316dc0502dd60440f0500370140b0440f051de00dc0b0444703c1406c03702c1111c0f05003031c003a40b0440f05003644c0502c0f050030cdc0b045dd03c140d8037
  | 7, 0, 14 => 0x502c0f0180313d80502c0f0b01400c3373640b0440f0500313dc057840b0440f0500377180502c11050030a5c000140b0440f09c0360140b0442f0500305dc0502ce703c1400c3370140b7801103c1400dcd60140b0441400c2973500502c1103c1400dd0a0140b03c140180370140b0453303c14101c0502c1103c640500370140b0440f050404c9c0514c0b04407050037
  | 7, 0, 15 => 0x140b0440f050035c1c003640b0440f0500363584c02c1103c1400dc0002c11050030a45b6000ec02c0f050030cd9130140b03c140180370140b0440f05021101c0502c1103c1400d93702c6c0440f0503600dc0502c1103c1400d2e70140b03c540500600dc0502c1103de20500370140b22811050030a5c0502c1103c4b0500370000b4441103c1400d80502c4703c1400c337
  | 7, 1, 0 => 0x140b0440f050031a1cfd02c1111c0f05003702c1103c140d803085c000140b050030a43366680502c1103c1400dc050440f050031003170140b49c11050030a5c7e0140b0440f0500371300b0442b03c1400dc05044591780f0500371300b2281103c1400dc0502c5d0440f0500373f40502c1103c1400dc000140b044730500360148102c0f0500600dc0502de30440f050037
  | 7, 1, 1 => 0x140b0440f5081400dc0502c1103c1400d2970140b0440f00c4f391d060140b0440f05003702c1111c0f0500313dc0502c1103c031004f702c1103c542141400dc0502c1103c1400d4170140b0440f05003791c0502c0f0512a00c3370140b0442f03c14101c0502c111641400c2970140b11c0f0500600dc0502c1103c1400c4f73a40b0440f05003085c0502c0f0b014018037
  | 7, 1, 2 => 0xb0444703c1400d80b0442f03c140d80370000502c1103c7f00d80502c1103c1400d467015da02c1103c1400dc057940b03c1400c3371300b0445903c1400dc0502c6c0442c0500370140b044590501b00dda00140b0440f0500373580b0440f0500316dc0502c117740f0500370004c02c0f050030cd80502c113541400c2970140b03c1400c333b5c0502c1103c1405c407
  | 7, 1, 3 => 0x502c110bc1405d80502c1103c140d84071300b0440f050033b9c0b0440f0503600c1773580502c0f050030cdc051b80b0440f00c4f71300b0440f3541400dc0502de70440f0500377980502c1103c1400dc0502c0f1508c0500371300b0440f0502700dc000140b0500600c2960000b0440f050e600d8d60147b0440f05003702c8a0440f0500316dc0502c1103c0313d867
  | 7, 1, 4 => 0x140b0453303c1400dc0002c0f050030cc5b60140b0440f050034c9c0502c7a0440f0502170140b7a81103c1400dc000140b04407050036014eb02c1103c14101c0502c1103de90500370004c02c0f0500600d80502c0f050066b00377a00b0440f0503600dc0502c6c0440f0500370000b0440f0d80303180502c8a03c1400c3370140b1e41103c1400dc0502c1103c0313cf77
  | 7, 1, 5 => 0x141103c1400c290c5c4c0140b0440f00c4f70140b0440f05003085ceb02c1103c140d80370147a0440f050030c5c052040b0441400c1773580502c0f0500600dc0502c1103c1400c7d70140b0440f050037b1deb0140b0440f0500370140b0440f55014101c0b7a81111c0f05003702c111640f0500316dd4d1300b0440f05003702c6c0444703c1400dc4c0141103c1400c317
  | 7, 1, 6 => 0x140b7b41103c1400dc0502c1103c0313c2970000b03c140180316d80502c7a0440f00c4f74280502c1103c14101c0502c110b01400c17702c1111c0f05003085c057540b0440f0500370140b0440f0d01400dc0502c8a03c140180370140b0440f050400cdc0502c5903c1400c3370140b0440f05040629c000141103c141003160140b04414650030a5c0502c1105003100297
  | 7, 1, 7 => 0x2c1103c140d8030cdc0502c110bc0f0500370140b0440f15014101c0502c0f0500600c4d70146e02c11050030a5c000440f0503600c3160140b1b07a03c1400dc050440f050030c45b70145302c1103c0313dc4c02c1103c1400c4070000502c1103c4013d8050440f0501b00c3170140b03c140180322dc050440f050030303170140b03cd5050030cdc000140b0440f0f8036
  | 7, 1, 8 => 0x140b0440f00c4f16dc0b044470bc0f0500370140b0440f0500305dc0502c1103c1405c0c70140b0440f50c1400dc0514c6e0440f0500370000b0442b03c1400d80502c1103c1b00c4f70004c0d41103c1400d90a02c1103c140d80370140b0440f00c0c13dc0502c116a00f00c4f70004c02c110d01400d9130140b0440f05040702c1103c1400c5b741c003f40b0440f0d8036
  | 7, 1, 9 => 0x2c1103c540503600dc0502c1103c142880370140b0440f0500351dc0002c9d0440f050036014020440f0501b00dc4c1b80b0440f0500370140b0440f0519b00dc0502c8a0440f0180370000b0440f0500335d80002c1103c3600c4f60140b0440f05006101da60140b0440f0500370140b1640f0500600dc052040b0440f0504070141103c1400ca30c5c0502c110640f050037
  | 7, 1, 10 => 0x140b0440f7c01400dc0502c117bc0f0500370140b0440f7b81400dc0502c1103c0328c4f70140b0444703c14101c0502c5d03c1400c4f70140b0440f0b014101c0502c1103c1400d1c744c0b0440f0503600dc0502c111640f0506670140b03cd50500600dc0502c1103d630500370140b1e80f05003085c057a00b0440f0500370140b1b01103c3e00dc0b0444703c1400c177
  | 7, 1, 11 => 0x4c02c2b03c1400d8fd0141103c1400c3170147a1a81103c1400ddf202c1111c0f0500370000502c5d03c1400d8e90140b0440f0500370140b0440f05003561c4c0140b0441400c2970140b0449103c1400dc0b0440f050360180370140b03c140180100dc8102c1103c140d8037015f202c1103c1400dc0b0440f050031005b70140b045f103c1400dc0502c115b80f050037
  | 7, 1, 12 => 0x145302c11050030a5c050440f0500313c3170000b0440f050033b98000140b044141002963ac0b0444703c1400dc6e02c1103c1400c5b70140b7cc1103c1400dc0502c1103c1400d0e70140b0440f05003709c003640b0440f00c4f60140b1e811050030a5c0502c0f0500310033702c6c2741103c1400dc0b0440f0b0140d8037014130440f05003031c0002c1103c1409c036
  | 7, 1, 13 => 0x1300b0440f050030a5c0502c110501b00c2970140b0441400c0c0a5c0502c1131c0f0500371300b1e81103c1400dcfb0140b0440f0500370141103c541801400dc055e80b0440f0500370140b0440f050037d5c0b0440f05003100f670140b0441400c29715c0502c5d0440f00c4f73f40502c1103c0313dc0002c1103c140040360140b0440f050037d1c0502c1103d54050037
  | 7, 1, 14 => 0x2c1111c0f050030cdc0502c11050030a4f070140b03c1401803101c000444703c1400c3164280502c1103c1400dc0002c110503600c2963640502c1103c1400dc4c14c0b0440f0500370140b044f1050030a5c001300b0440f0504060140b0441400c2916dc0502c1103c1400c3373b00502c0f050030cdc0502c1103c1400d8a70000502c6c0b01400d8051b80b03c1400c337
  | 7, 1, 15 => 0xb0444703c0313d8000140b1e40f0500360140b0440f5441400dcd60140b0440f0504070140b0440f1501400dc0514c0b2440f0500370140b0440f15014031c4c02c1103c1400c5b7000d602c113541400d80502c110500328c2974280b0444703c1400dc4c02c1103c1406c037015f702c1103c1400dc4c02c1103c1400c0c77d80502c1103c1400dc000140b0440f00c4f6
  | 7, 2, 0 => 0x2c1103c1400c2916dc4c02c1103c1400ca370000b1b04703c1400d80502c11050030a593744c0b0444703c1400dc0502c1103c140180370140b044d50500305dc000140b0445906c03602c7a0440f0500316dc051b80b03c140180370140b2281103c14101c0b0444703c540500370000502c7a03c140858051b01103c1400c3170140b0440f050034a1c00014020440f050036
  | 7, 2, 1 => 0x15f902c1103c1400dc0502c1103c141d40370000502c0f050031f580502c1103c730500370140b1b01103c0313ddf80140b0440f05003702c1111c0f0500600dc001300b0440f09c0362040b0444703c1400dc0502c1139c0f0500373580b0440f0503600dc5302c1103c1400c5b70140b1648703c1400dc0002c1103c141005b65540502c0f0500600dc4c0140b03c1400c337
  | 7, 2, 2 => 0x145302c0f050030cdc0b0444703c2c0500370000b0440f050031718000140b03c141003360140b0440f05003711c050440f050030843170000504c1103c1400d80502c0f050030a433702c1103c1406c0316dc0b2281103c140d803702c1103c1400c0c16dc0502c0f3f8140180370140b0440f050035fdc0502c7a03c1400c3373f40502c11050030a5c0502c1103c2c050037
  | 7, 2, 3 => 0x145302c1103c14075c0002c1103c14100f660140b03c1406c030cdc4c0140b03c140180370140b03c1400c0c0cdc0502c1103c030844f70140b0440f0d803031cfd1300b0440f050037015fa02c1103c1400dc0502c111640f0504070140b0441400c4f0a5c0002c4703c1400c2160001a02c1103c1400d8003b00b0440f05003602c11164ad03c1400dc0b1e8860440f050037
  | 7, 2, 4 => 0x140b0440f7f41400dc0b0445903c140d80370140b1e80f0500600dc530980b0440f050037014110bc0f050030c5c0502c1103c1400dfc71300b0440f0500313dc0b229110440f0500370000b03c140d8030cd8000140b0441400c2966684c02c1103c1400dc0502c0f050030cc5b70140b0440f35414101dfb0140b0440f0500370140b0440f0502105dc0b0440f0500316d227
  | 7, 2, 5 => 0x140b044b403c1400dc0502c1103c8c0500370000502c8a03c0600d80576c0b0440f0500370141103c1400c170c5c0514c0b03c1401803702c1103c1400c5b4b9c0502c0f0500328c3370000502c0f0500610180502d0d0440f0504070140b0440f0512a00dc0002c1111c1400c2960140b03c14018030a5c0502c1103c1400c1d70140b0440f05003421c000000b0ac0f050035
  | 7, 2, 6 => 0x140b0440f00c1713dc0502c1103c070500371f80b0440f05003031cfd02c1103c1400c5b70140b03c140181b00dc0502c0f0500600c0c7015e502c1103c1400dc0502c110bc0f050177015fe02c1103c1400dda01300b0440f0500370140b0442f03c0313dc0502c1103c1400d9570004c02c1103c1400d80002c690440f0500360140b0440f050033b5c0502c1103c146b0037
  | 7, 2, 7 => 0x140b0440f15003031cfd0140b03c1400c3377180502c1103c1400dc050440f0503600c31702c1103c1400c4f16dc0502c7903c1400c1770004c02c1103c1428d80502d190440f0500370140b0440f05003199cd60140b0440f0500370000502c9103c1400d80502c1103dff0500370140b0440f66c0313dc0002c0f050360180360140b03c140180316dc0502c6c0441400c297
  | 7, 2, 8 => 0xb0440f0500316d80502c11050030842970140b0440f05003695c0502c1103c1400da47015a302c1103c1400dc0502c110ac0f0500370000502c1112c1400d84c014350440f0500371300b1b01103c1400dc0b0440f0500316de470140b2281103c1400dc0514c0b0440f0180373580b0444703c1400dc0502c1103c141019c71300502c110d01400dc0502c0f0500600ca37
  | 7, 2, 9 => 0xb0440f1901400d84c02c1103c1400c2170000502c0f050030cd80502d270440f0500370000b0440f0500348980502c0f050030cd2970140b0440f05003135c053ac0b0440f00c4f70140b0440f0181b00dc0502c1103c0600c0c70000502c5d03c0313d80502c1103c1400c8b702c8a0444703c1400dc0502c0f0500313c3370140b0448703c1400dc0502c1103c3600c4f7
  | 7, 2, 10 => 0x1300502c2b03c1400dc0b1b01103c1400c5b70157a02c1103c0313dc0002c4703c1400c336428050440f050030c5c4c02c1103c340500370140b0442f050030a5c0002c860440f0500360140b0445903c1400dc000000b0440f09c0350146e02c1103c14101cfd0140b03c140180370141103c1400c330c5c0b0440f0503600c407000d402c1103c1400d80502c1103c1400c9e7
  | 7, 2, 11 => 0x140b0440f00c4f0cdc0502c1103c1400e0170140b0453403c1400dc0502c110500305c2970140b0440f0500307dc0502c0f0500600c4f7000050440f00c4f0c580b044471640f0500370010a02c4703c1400d80002c1103c1400d2e60000b0440f050033d980502c1103c1409c0370000502c1103c1407580502c118000f050037
  | 8, 0, 0 => 0x502c1103c1400d80502c1103c1400c4f73f40502c1103c1400dc0502c1103c1400ca370000b0440f0503600d80502c1103c1400c5b70140b0440f0501b00dc0502c1103c1400c0c70145302c1103c1400dc000140b0440f0504060140b0440f050030a5c0502c7a0440f0500371300502c1103c1400dc051b80b0440f0500370140b0440f05003101c000140b03c14018036
  | 8, 0, 1 => 0x140b0440f0b01400dc0502c1103c140180370148102c1103c1400dd130140b0440f0500370140b0440f1501400dc000140b0440f00c4f64280502c1103c1400dc0502c1103c1400c337000050440f050030c58053ac0b0440f0500370140b0440f0503600dc0502c1103c1400c1770140b0442f03c1400dc0502c1103c1400c2170140b1b01103c1400dc0002c1111c0f050036
  | 8, 0, 2 => 0x502c1103cd50500370140b0445903c1400dc000140b03c1400c3360000b0440f0500316d80502c8a0440f0500373580502c1103c1400dc001300b0440f0500360000502c11050030a580502c1111c0f050037
  | 9, 0, 0 => 0x140b0440f050036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 74
  | 9 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe75e9ef2df9d9ca7f16d26e2ffffffc80400ffffffffffff73dc6fb7fbffffff9effff9d9ca7f148040073dc6fb7fbff
  | 0, 1 => 0xe75e9ef2df9dfff9047ff908fcaff17f27e212c46ba5b2f7fff9047ff908e75e9ef2df9d9ca7f16d26e2ffff9ec80400
  | 0, 2 => 0x635c0eb2db9df7defff7ffffffffffffffff9ee7fbedb6f7fffd6ffffbff9ee7fbedb6f7fcaff17f27e2e75e9ef2df9d
  | 0, 3 => 0x73dc6fb7fbffffff9effff9d73dc6fb7fbff9ee7fbedb6f786469ae09695ffff9ec80400fffffffffffffcaff17f27e2
  | 0, 4 => 0x9ee7fbedb6f7ffffffc80400ffff9effff9de75e9ef2df9dffff9effff9dfff9047ff908708c613723e29ee7fbedb6f7
  | 0, 5 => 0xf7defff7ffff9ee7fbedb6f7ffffffffffffe40e90720780fcaff17f27e218a1610d206218a1610d2062fff9047ff908
  | 0, 6 => 0xe75e9ef2df9d9ee7fbc80400fff9047ff908e75e9ef2df9d03500e80d81dfcaff17f27e20006fb8006f7e75e9ef2df9d
  | 0, 7 => 0x9ee7fbedb6f79ee7fbedb6f7fcaff17f27e2fcaff14d2462fcaff17f27e29ee7fbedb6f786469ae09695fff9047ff908
  | 0, 8 => 0xfcaff14804009482f1452462fffffffadf9d63580e92d91dfcaff17f27e218a1610d20626118041249088c2390480400
  | 0, 9 => 0x61180412490803500e80d81d63580e92d91dffffffffffffe75e9ef2df9dfff9047ff908fff9047ff908fff9047ff908
  | 0, 10 => 0xfcaff17f27e2fcaff17f27e2fcaff16d26e2ffffffffffffffffffffffff9ee7fbc894159ee7fbedb6f7fff9047ff908
  | 0, 11 => 0x96c6fbe5b6f7fff9047ff908fdbff57f6fea03500eb7fbff00000037fbff9ee7fbedb6f7fffffffffffffffffffadf9d
  | 0, 12 => 0x18a1610d206273dc6fb7fbff9db7f56d6eeaffffffffffffed3b945a4d089ee7fbedb6f7fdbff55a4d08fff9047ff908
  | 0, 13 => 0xfff9047ff908fffd6ffffbff02400a809015ffffffffffffe75e9ef2df9dfff9047ff908ffffffffffff8f739ec8dc1d
  | 0, 14 => 0xfdbff57f6feaffffffffffff9ee79aedb6959ee7fbedb6f7e75e9ef2df9df7defff7fffffff9047ff908e75e9ec52462
  | 0, 15 => 0x9ee7fbedb6f7ffffffedb6f702400a809015fff9047ad908fff9047ad908ffffffffffffffffffffffff03500e92d91d
  | 1, 0 => 0xfcaff17f27e2ffffffc80400ffffffc80400fcaff17f27e202400aa5b2f7e75e9ef2df9dffff9effff9d6b7d0ebadb9d
  | 1, 1 => 0xfff90efff91dfdbff57f6fea611804124908fcaff17f27e21084612522e2feeffbffb7f7fcaff17f27e2e75e9ef2df9d
  | 1, 2 => 0xffffffffffff1bf16f8df87f03500e80d81d9ee7fbedb6f7feeffbffb7f7feeffbffb7f7fcaff17f27e2ffffffc80400
  | 1, 3 => 0x3500e80d81d73dc6fb2db9dffffffc804000000000000009ee7fbedb6f7fcaff17f27e2ffffffffffff86469ae09695
  | 1, 4 => 0xfff9047ff9089ee7fbedb6f7ffffffffffff02400a80901573dc6f8000009ee56bedb2f7fcaff17f27e29ee7fbedb6f7
  | 1, 5 => 0xe40e907207808c2390480400ffffffc804000006fb8006f7fffd0efffb9d62480a929115e75e9ef2df9d73dc6f800000
  | 1, 6 => 0x8f739ec8dc1d00029000040012c46ba5b2f7fcaff16d26e2ffffffffffff12c46ba5b2f7fdbff57f6feafcaff17f27e2
  | 1, 7 => 0x79b9651f696afcaff17f27e273dc6fb7f9089ee7fbe8969573dc6fb7fbfffcaff148dc1dfffffffffffffff9047ff908
  | 1, 8 => 0xf48ef17727e2ed3b945a4d08fcaff17f27e2611804124908000000000000feeffbedb6f7708c613723e29ee7fbc80400
  | 1, 9 => 0xfeeffbffb7f7611804124908ffffffffffffe40e907207808c23904804009ee7fbda4d08611804124908ffffffffffff
  | 1, 10 => 0x61180437fbfffffffffadf9de75e9ec00400fffffffadf9d73dc6fb7fbffffffffffffff0000610000629ee7fbedb6f7
  | 1, 11 => 0xfeeffbff27e2fdbff5480400e64e9af2979563580eb7fbffffffffffffff73dc6fb7fbffffffffda4d08fff9045a4908
  | 1, 12 => 0xe75e9ef2df9d73dc6fb7fbff73dc6fb7fbff611804124908fff9047ff908ffffffc89415fcaff15a05009ee7fbedb6f7
  | 1, 13 => 0xffffffda4d0800000000000003500e80d81dffffffc8dc1dfffff57fffeaffffffffffffffffffff27e2e75e9ef2df9d
  | 1, 14 => 0x6118041249088c23904804009ee7fbc80400fffb947ffd0800000037b3f718a1610d20629ee7fbedb6f718a1610d2062
  | 1, 15 => 0xfeeffbedb6f7ffffffffffffffffffedb6f7fdb9047f6908ffffffffffff611804124908fcaff14d24629ff7ffc8dc1d
  | 2, 0 => 0xffffffc80400ffffffc80400fcaff17f27e29ca7f16d26e2ffffffe896958c2390480400fcaff17f27e2feeffbffb7f7
  | 2, 1 => 0xfdbff57f6fea79b9651f696afcaff17f27e2fffd657ffbeaffffffdadd1dffffffff27e2ffffffda4d0818a1610d2062
  | 2, 2 => 0xf7defff7ffff611804124908fcaff17f27e20000002522e2fffffffffd089ee7fbedb6f7feeffbc80400fcaff17f27e2
  | 2, 3 => 0xffffffffffffffffffed26e2ffffffffffea73dc6fb723e2ffffffffffff000000000000feeffbffb7f70006fb8006f7
  | 2, 4 => 0xfcaff17f27e2ffffffffff9d03500e80000073dc6fb7fbff9ee7fbc804000000003723e2fdbff57f27e2ffffffc80400
  | 2, 5 => 0x9ee7fbed26e200000025b2f773dc6fb7fbfffcaff1480400708c613723e273dc6fb7fbff03500e80d81d000000000000
  | 2, 6 => 0xfcaff17f27e26008003723e20006fb8006f7fcad617f23e2ef7f9efadf9d84029040040073dc6fa5b2f79ee7fbedb6f7
  | 2, 7 => 0xfff9047ffbffffffffffb7f7ffffffc8dc1dfffff5480400fcaff17a0780e75e9ef2df9def79047ad908e75e9ef2df9d
  | 2, 8 => 0xffffffc80400fffffffffffffffffffffffffeeffbffb7f772cc6bb7b3f7fff9657ff96a
  | 2, 9 => 0xffffffcd2462fff9047ff908ffffffffffff00000000d81d9ca7f16d26e2ffffffc8dc1d000000000000fdbff57f6fea
  | 2, 10 => 0xfffff5480400ffffffffffffffffffed26e29ee7fbedb6f7ffffffffffffe75e9ef2df9d9ff7ffedfeffffffffc80400
  | 2, 11 => 0xfcaff17f27e2ffffffc8040073dc6fb7fbfffcaff17f27e2ffffffc84c08fff9047ff908ffffffc80415000000052062
  | 2, 12 => 0x73dc6fb7fbff0006fb8006f7fcaff17fffffffff947fff88f7defff7ffff8c239048040073dc6fb7fbfffcaff17f27e2
  | 2, 13 => 0xfff9047ad908feeffbffb7f700000000000073dc6fb7fbff00000037fbff6118041249089ee7fbed26e2ffffffc80400
  | 2, 14 => 0x124908fcaff148040018a1610d206200000037fb9dffffffc80462ffffffffffff0006fb8006f7000000000000
  | 2, 15 => 0x9ca3f14d2462e75e9ef2df9d9ca3f14d2462ffffffc80400feeffbffb7f7fff9047ff90800000037fbea000000052062
  | 3, 0 => 0xfffff57fffea60080012010003500e80d81dffffffda0500fcaff17f6fea03500e80d81dffffffffffffef7f9ec80400
  | 3, 1 => 0x3500e80d81dffff9effff9d03500e92d91dfffffffa0780fff9047ff9088c2390480400fcaff17f27e2fff9047ad908
  | 3, 2 => 0x8c239048040003500e80d81d1bf16f8df87f7bfd6fbffbff1080610520629ee7fbedb6f78c2390480400fff9047ff96a
  | 3, 3 => 0x9ff7ffc8040000000037fbff9ee7fbedb6f78c239048040073dc6fb7fbffffffffffffff0006fb8006957bf9043ff908
  | 3, 4 => 0xfcaff1480400ffffffffffff01100400480802440aa09295fffffffffffffffb9448040003500e80d81dffffffffffff
  | 3, 5 => 0xfcaff17f27e29ee7fbc80400fffff57fffea8406906006809ee7fbedb6f703500e8090158c2390480400e75e9ef2df9d
  | 3, 6 => 0xf7defff7ffff18a1610d20629ee7fbc8040003500e80d81dfcaff16d26e200000000d81df7defff7fffffcaff1480400
  | 3, 7 => 0x37fbff8c2390480400fcaff16d26e273dc6fb7fbffe75e9ef2df9d635c0eb2db9d18a1610d2062e75e9ef2df9d
  | 3, 8 => 0x9ee7fbe89695ffffffcd246218a16108000000000012490873dc6fb7fbff00000000000061180400000000000037fbff
  | 3, 9 => 0x9ee7f16db6e2ffff947fff88fcaf907f278073dc6537fbea18a1610d206200000037fbfffcaff1480400082100080000
  | 3, 10 => 0xfffd657ffbeafeeffbff27e2fffff57fffeafffffffffffffffd6ffff908ffffffffffffffffffedb6f700000037fbff
  | 3, 11 => 0xffffffe896959ee7fbedb400fffffffadf9dfffd0efffb9dfff9657ff96afffb947ffd08ffffffffffea000061000062
  | 3, 12 => 0xffffffff27e2fffffffa0780fff90efff91d00000032db9dffffffffffffe75e9472df88ffffffffffffffffffffffff
  | 3, 13 => 0xf7defff2df9de75e9ef20780ffffffff27e273dc0eb7fb9dfffffffffffffffffffadf9de75c0ef2db9dfffffffffd08
  | 3, 14 => 0xffffffffffffffffffffffff0000000002f7600c00320380fffffffffffffffff57ffd08fcaff17f2500ffffffedb6f7
  | 3, 15 => 0xe75e9ee09695ffff9efffd08e75e9ef2dd0800000a800015ffffffffb7f7ffffffffffffffffffffffffffffffffff9d
  | 4, 0 => 0x290000400fcaff17a0780
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc7001870c6100001c06c0640ffffff800000000dc66c07cc30dc278339affff0187ffe100001c0000000000c0600018c
  | 0, 1 => 0xc70e1e70c79c36f000033800300de00301a000c001803003fff0007ff800c7001870c0000001c0000000fff018000000
  | 0, 2 => 0xc0600018cc70e1e70c79c30dde78339af06e1d9ecb653fff001fff8030001c0000000f80fe07f07e0060c1e00018c
  | 0, 3 => 0x300c260301acfff01803380030d00183380306e019803003060018608610fffe1e000000c70fde7cc7dcf80e200301a0
  | 0, 4 => 0x6e1d9803003fff1d9800000c700187cc610c00e0600018cfff0187ff800f8d000033800300c200301a000c1c1803003
  | 0, 5 => 0xf7de3ff3ffbf06c1d9803003ff0ffe0301acc00e00700780f80fe00301a038f1e1fffe7338f1e18f3863fff0007f3800
  | 0, 6 => 0xc70e1e7cc7dc06e1d9800000fff000033800c70e1e00018c07f01f80f81fc00fc0700780000fff8007ffc70e1e60879c
  | 0, 7 => 0x6e1d9fcf6530601d86c8650f80fe0000180f80fe0030020f80fe07f01a006e1d9e0b6133e1038638e30c700007cc000
  | 0, 8 => 0xf80fe0000000f7d239f3fe3306eddf80018cfffe3fffffffc00fc000018038f1e1833823f91e267fcffccf23d87cc650
  | 0, 9 => 0xf91e261349ac07f01ffcfe5ffffe3f93f9bfffffff8339af060c1e60879cfff0007ffe50c7e00070f000ff00007fc000
  | 0, 10 => 0xf00fe00301a0f80fe07307a0f80fe000000036fdffefbffffff1d9fffe5306e1d980b0130001c06c0640ff000073c000
  | 0, 11 => 0x6c019e0b613c7e0007cf000f91fe67f4fec07f01fffffff0000007fffff0601d8608610c7efdffcf7dff80fe600018c
  | 0, 12 => 0x38ffe78f39ef00cc0780318f0111c66c4e4c36fdff8339afff3ffe7fcffc06e1d980b013f91fe61349ac36f0006fb800
  | 0, 13 => 0x30d0006f3800fffc27fff9af06e019803003ff0ffe7fc7fcc70e1e70c18cf8d0007f3800f8dfe78339afcff3dffcfe5f
  | 0, 14 => 0xf91fe61349acfff1d983380306e0186cb61006e1d9ec3643c00e0670078cf70e3e73c7bcfff0006fb800c70e1e0f3863
  | 0, 15 => 0xc1c1ec3643ffffff80300306e01980b013fff000000000fff00070c000f8dfe7ff3feff80fe67f07ec07f01fffffff
  | 1, 0 => 0xc00fc07c07c0f8dfe780000036fdff800000f80fe003000006e019ecb653000c0660078cfffe1e7fff9c082dc60c01cc
  | 1, 1 => 0xfff019fff813f91fe67fcffcff3e3e7fcffc300de06f07e0000000000000feeff9ffb7f3f80fe01301a0c70e1870c790
  | 1, 2 => 0xf80fe60301ac3f01fe0fc07ccff21ffcfe5f06e1d9800000feeff9efb7f3feeff9ff37e3f801c07f0640f80fe6000000
  | 1, 3 => 0x7f01f80380f30dc2780018cff0ffe0000000720187cc6500601d8000000f801c0030000c7efdff0f79f060018000000
  | 1, 4 => 0xfff00073f80006e1c1803003ffffff83380306e019ecb65330dc2780000006e001ecb003f80de00301a006e1d9ecb003
  | 1, 5 => 0xc0fe01f03f83cf2ffe7cc7fcc7efdf800000000fff8001affff0007ff800feee3993b1b3c70e1e70078c30dc27fcc650
  | 1, 6 => 0xc8d3c7fc3e4f000ffe0007fcc9c201907003f80fe06c0640fff1d9fff80300c001ecb653f91fe60309acf80fe06f07e0
  | 1, 7 => 0xc1efc79c71cff80fe07fc7f030dc2783380006e1d980000030dc218339a3f80fe000f81ffffe3f8339aff800007f0000
  | 1, 8 => 0xf00e207307a0363dfe6f8ffcf801c07f0000f9fe279379afc902007cc650f8cfe1803003372c3803c1b00001c0000000
  | 1, 9 => 0xfeeff98331a3fffe3f93f9bfff0ffe73c7bcc00e00000180cff3d9fcfe5306e1d99349acf91e260309acfff019fffe13
  | 1, 10 => 0xf91e267ffffffffffff0c79cc70e1e000000ffffff80018c30dc278301acc7efdf80318f000fe78001ef06e1d9ec8650
  | 1, 11 => 0x36edf98301a0f91fe6000000c60e18708790fffe3fffffffffffff8301ac30cc278331afffffff9349acfff000134800
  | 1, 12 => 0xc7fe1ff0ff9f30dc27ffffff30dc27efbfffc10e0610418cfff001fff803ffffff80b013f80fe01301a006e1c1ecb643
  | 1, 13 => 0xffffff8309ac0000007cc65007001e00c01cffffff80f81fffffe07fffe0fffdff8339afffffff8301a0c70e0670c78c
  | 1, 14 => 0x301c260309accf23d80000003ef1f9800000fff2187ffe100000007fb7f3f9f3e19f78633ef1f9efbe7300e1c18c3043
  | 1, 15 => 0xfeeff9ecb65330dde7ef3fefffffffecb653f910007f4800ffffffff3feff90e261341acf80fe00f006007f1df80f81f
  | 2, 0 => 0xffffff904000fffffffcc650f80e207f07a0c803c07c0640ffffff800000cf21d87cc650f80de07f07e0f8cfe1ff37e3
  | 2, 1 => 0xf81fe67f0fecf9ffe79f79efff2ff87fc7f0fff0007ff800ffffff93f9bfffffffff07e0ffffff90418c3801e00f0060
  | 2, 2 => 0xc7ce1ff0f79fff3e3e13c9bcf00fe07f07e00000006c0640fffffffff80006c1d9ecb653feeff9800000000dc06c07c0
  | 2, 3 => 0xffffff80318fffffff800000ffffff8339a030dc278301a0ffffff9379af0000006c8650fe0ff87f87f0000fe78007ef
  | 2, 4 => 0xf8ffe1ff3fe3ffffff83398c07f01f80000038dc278339af0601d80000000000007f07e0f91fe67f07e0ffffff80c010
  | 2, 5 => 0x6e1d98000000000006cb65330dc0783398ff801c0000000300c207f07e037fc3f83f9bf00d00780380f07201800c010
  | 2, 6 => 0xf81fe07f0fe0f80e207f07e0000dff8007fff80c207f01a0cf2fde7cc7dcc7021870c61030dc2780300306f1d9ecbe53
  | 2, 7 => 0xfff0007ffe53ffffff8331a3ffffff80380fffffe0000000f80fe0000180c60e1e70879ccf20007cc000c72e1e70c79c
  | 2, 8 => 0x381020030820000e260001acffffff830820ffffff83f9bf06eddfecb7df36edf9efb7f330cc218331a3fff021fff823
  | 2, 9 => 0xffffff833823fff2007ff800fffffff3ffbf00000000f81f3801e06f0660ffffff80c01c0000007c0640f90fe67f47ec
  | 2, 10 => 0xfff1c0000000ffdfff8339afffffffec0640cfe3d9fcf653f7ffff8339afc70e3e70c7bc07f1dfecfe5fc70fde000000
  | 2, 11 => 0xf80fe67f07ecffffff8001ac30dc27833803f80fe07f0640ffffff80480cfff0207ff820ffffff80001f0000000f3863
  | 2, 12 => 0x30dc27ff3fef000ffe0007fcf80fe07fc7fcfff0007ffe0036dc3fe3bfbfff33f87fce7030dc2780318ff90fe07f47e0
  | 2, 13 => 0xff000070c000c6efd9fcb7d307f01980f81330fc278339af0000007cf7dff81e261309ac06e1d9ec0640ffffff803803
  | 2, 14 => 0x7fcffc300de000000038f1c18f38430000007fff9cffffff800063feffff8339af000fdf8007df00f001803803
  | 2, 15 => 0xfff3f9fffe73c70c1e70c79cf803e07f066030dde7800000f80fe07f07e0fffe267ff9ac0000007fffe00000007ffe73
  | 3, 0 => 0xffffe00339a0f80e201301a0cff21f90f81fffffff9301a0f80fe07f4fec06f01f80b81fffffe78339afcf2fde000000
  | 3, 1 => 0x3ff03f83f83ffffe1e03398c07f01f93f9bfffffff800180fff0187ff810c803c07c0640f80fc07f07c0c7e00070c000
  | 3, 2 => 0x621d800000007f01980f8133ff1ff8ff87f38fde78f39ef30d02183382306e1d86cb650c723d87cc650fff0007ff863
  | 3, 3 => 0x7f1df8000000000007ffe5306e019ecb6130621d86c8650f9de279379afffffffefbfff000fff80079c38f0000f3800
  | 3, 4 => 0xc00fc0000000ffffffffc7fc01100600480c000000000000fffff9fffff3fff3d800000007e01f80f01ffffffffff9af
  | 3, 5 => 0xf80fe07c07c000c1c1800000ffffe07ff9a000000060060007e1d9ecf65307f01f80b013cf03d87cc650ff1e3e73cfbc
  | 3, 6 => 0xf7de3f8339af38d1e18f3863cfe3d980000007fe3f80f9bf300de06c06400000007cfe5ff0de27f33faff8ffe1800000
  | 3, 7 => 0x7fc7fcc803c0000000c00fc06c064030de278339afc70e1e70c61007fc1f80f99f3ff1f98ff873cf0e1e70c79c
  | 3, 8 => 0x6e1d9e08610ffffff8f386338f1e18000000000001349ac30dc260339acc90200104000f91e260000000000007f3fef
  | 3, 9 => 0x6e1c06cb640fffe007fff80f80e007f078030dc200339a030f1e18f38630000006fbfffff2ff80000000821c00c0040
  | 3, 10 => 0xfffc207ff9a0feeff9ff07e0fff1c07ffe40fffe3fffffbffffc27fff800f7ffffffffffc7efdfecb6530000000339af
  | 3, 11 => 0xffffffe0861006e1d9ecb000c7efdff0c79cfffc067ff98cfff1e1fff863fff3d87ffe50ffffffffffe00001e1800063
  | 3, 12 => 0xf8dfe7ff07e0fffffff00780fff01ffff81f00000070c79cffdfffffffffc70e0070c780ffffe7ffffeffeffffffbfff
  | 3, 13 => 0xf7de3ff0c79cc70e1e700780ff0ffe7f07e030dc0603398cfffffffffe53ff0ffe70c79cc70c0670c18cfff1d9fff800
  | 3, 14 => 0xfffffe7ffffcfffffffcf7df0000000007ff000c00000180ffeffffff7ffffffe07ff800f80fe07f000036fdffecb653
  | 3, 15 => 0xc70e1e608610fffe1e7ff800c70e1e70c00000001f80001fffffffffb7f3ffffdfffffdffffdffffffffffffffffff9c
  | 4, 0 => 0x3d8000650f80fe0700780
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 514 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 514 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 514 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 514 then wireAt i else 0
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
  | 5 => 42
  | 6 => 266
  | 7 => 204
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf6695488ed6ed504e4b67a92dc64c377d6496a5ad5f66c6bccd87711c00ed2f2b31aee08b1686b97b042a214aebd7528abe39b0aaa65c2f3a6dd80dca202636598f7b73d93192d688dc899218aa95f9a8970e6ec85e8a4d57ddd14967b61a87e7709f649729254026a21a2826997d47e59a4451b4761435e40dcd01139b87a8436f1ee8e353f6c1d3419a29a2e826bc92b7dd3fd1cceb7c316f02dee12deff401281fb990df941f4
  | 6, 0 => 0x422d12f34197cdb140d79020405b72513e51fe3b3d4cb9023d3209773cc117773c394efb3b2a790d39b4cbbf395f96ae38650d42371fff3135636ed434bd92e332a43d35316c6b9a304dfaaf2f6a8dbe2da362162bf0eb492b8ad2742ad82ba3293a4a2327bf8f0326786960253f8be524e8aad62373bfe122b155771fbbaa661f601c511f56c3cd1e8569621d817d661c9e8abb1c97840d1c321cbe1c05c4e21c0015e91ae5543519264f941914119e185ae1601783d36c1658ec56155c3de5150114e614887efa1411bdaa12e6d7150f3c20c30ce919930c5be19806b6b95906a5dad80685ff1b05eb793805c7dc9b0573298d0306fda901766d8100f8abef
  | 6, 1 => 0x84fccbd184e738ed8341e6cc81ef6bed819b4b087ef04ed37e6b005c7a2be2bb79e2078079a9ddf479200ff078eda74878b94480784054757751c4e1773b24d776155b547558943e744fee30736c3eab71c71b6c713237626ff442ca6fb5b6716e4243826dc9b1f96b9105cf69904ec967bdc441660234196539ae4664f83f6464dc58746416efc7628562b1609dc3935ff2ebbb5eca707d5e74b1945d3edab75a2cc3f458ebe6a8547db4535399193c5391b86c527c9356509b8e21507c18da4ccd68b54c11abda4bfbcd8a4bd5d50449b1cb3f499b52454940b5f648b02b11481af57147a3798547989971467a2a0045701e2244c7a78f43b89a5d43a1de0c
  | 6, 2 => 0xc1c74be6c0f0a709c0a3db5dbfcadd86bbf07120bb8a5aaabb3f33fab9695cedb9653685b95247afb62fce1db574c2ceb533f09fb4ed1118b49765e8b356b780b18a9ed7b0b3c1bcb03b1c5faf58ea2fad975e97ad81abe0ad227b27ab94a992aa8034c8a99125dda8b460e8a8255610a70aed3fa701de77a5dc14f4a406231da3ea1d9da2a168da9ed629319e2dbe589c029e899b9ffdd59b5bb1f197942172975ed57896221b21960d6e469570bdb994efa0aa9347c9399298bfd391d7069f9180cfe5902d5b0c8f1d7bc08ec5c3078e410d9e8ce6acb38c6185ee8b34a47b8ab8cb878a2f0bc18a26d996896611f288b2a04887bf84e186b551a7860d0270
  | 6, 3 => 0xf9963cc4f943fd5ff74b7d15f705f1c8f6ad0987f60aceadf414bef3f40c38dff3c4fceff3181916f302c969f2a008caef8bcdfbef6b2279ee12c54dee091bd4ec41d777eb9e1ad9e83f8ab9e6527f1ce64c55b1e57b431fe55e5784e4e004dee4db98e8e23c68c0e2295a12e1fdc4b7e1a5483cde3480bcdcc9e4eedcc8f24bdafa46d9d951adb5d78489b0d76d37a2d69b579cd64d8f7ad5dcd35bd454066cd11892cecfd29977cf85ba7fcf352890cf2c69f5cf104267ce46ef54cca51854cc7cf22ecc3c097fcb7a0fdfcaf82cfdca2828fbca011952c89d7b8fc88028c4c869cefbc8047a66c802f5cdc731f1eac2f3e102c2a3297ac2582b12c1fd94be
  | 6, 4 => 0xffe602bdfeff5658fe61e7c6fdf4a2a0fd76da79fd210eb2fcf71076fba10950fa9321d7f9a8b337
  | 7, 0 => 0x58871ddb563d6c9d55fdc57d55e7a0d6559741d652e2f8d7526f455b50c1bb7d4e31041e4cfebf194b8b4c2a48be36e9479295b9470ecdb246d957714433319840fd5c893f1911403ef2c9303d7b1e3a3c05e1c63b9517d9377463e7375c328c3578c84e30b17a1b2ee5f83b2cbbaac62bcffa712ad82ba32870b3da2563fe1925029ba3242a74e023bebf212358f6eb1f601c511e08fcca1dbf2e791c91f0b51c7f660e1c567a591b30b0d619570811189246be186b8f5c17a485a017802805167ebc1d161ad833147be17a147387c8131d3b54122bc8a911f546a607f8bba506d33f7405a02dba03490f6b0346c6ec03320e7802c7e1c6028b04db0122554d
  | 7, 1 => 0xa3dc3944a3bebdf8a304b735a2c6670da0e187959f1f0e929dd97e959cee05e09c26fc249b0a60c19b0132a198fd6fd797941ecf96f519d9952bd6ec94ffe11f94ab5faf91ffdd07911bcb618ff96af68c8fab938add292289b75f9f8875e2ba86c3604985db428985cf5b4385a3bc0f859d96c684013fe783199136824ebd768128f3f3804dee4d7dd7bdf57dc3c7c37b7c8fb079fc07f6739f2b396f1f7e7a6e84119e6c8deaf36bee9c076ad5427669904ec96874221a67108e52655e0be164bb1a686438425e6430b85d63ff7f47639e21dd61b0ce8d60124fe05eec2d245e4e7aea5d3edab75bcd8fcd5ab5abb15a910ab55a24f22f59bf3e13595bb8d4
  | 7, 2 => 0xf29bf981f071128bf05ab396eee8ad45ee18b783ed6973f8ec663512ebf3dd49eb406b8feace13c6eaac3b0be8f3ed30e7311744e50d18f3e44ff14fe3412cc1e1d16d94de7c5035ddc8da88ddb2f137dd21c15adb4ac3adda5e734ed916e5cfd7dfee19d2b37aa2d11892cecf46f35bcf352890cedaf033ce16f6e3cd7353edca94fea2c8edb51ec87c4895c708d5a6c43bc065c41fa15ac3827a75c3101f35c09467eac08ae272c088584ac02871debfb0bb14bd15572dbc1d1430b8e919f6b6e02c80b52d978cb49043bcb37b151bb2554b98b03b1c5fb0316723afe37ca7acd99b96ac584a90a7de7870a6ea9da8a5dd0329a5937c4ea42a80b8a4234630
  | 7, 3 => 0xff33d146fe971ab2fe073c2afba0a51cfb1c975dfaa3a2ccf9554771f8dc5f91f7e1aeb9f62f2c48f50962c5f3181916
  | 8, 0 => 0xf9554771c43bc0658ff96af61957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2418840144404802988090051101200a2202400043108009062100120c4200a620240048100802988090053101200a22024014840480290809001204c20062108400c4210802082010053101200a6202400c41008018820100100c420062080401484048029880900310402006208040148404802082010031084200
  | 5, 1 => 0x982010013040200820084014c404802888090051101200a2202401444048009062100120c4200
  | 6, 0 => 0x144404800000000080084100000000020000000400860800010410000000002000284000000000000000010000420000028400000000080000001a220240000000000006208000108100002082000000000000000008000a10000000002000000040000000d11012000000420000430400000000080104100
  | 6, 1 => 0x2182000004840000000008010c100000042000000000400000000000e100000000020000000000000008000e1000009820000000004008608000012100a6202400004104000080880000c4100000000020000000400260800000000000000002000284000020080000000000000000200404402988090000000001
  | 6, 2 => 0x200310400000708000000001000000020031040000000000000000000000002003104000082080511012000000000200000000000000080040100000000020031040000000008000000100218200000384000020080000c410000208200004104000001080000401000000000200100400000000080040100
  | 6, 3 => 0x42014c404800000000000000001000042000000000400030800010810000000002002104000042080000c410000000002000000000000000000c4100001882014840480000000008000000100000000000000040000000800000010000000200000004000000080000000a620240000000004000308000000001
  | 6, 4 => 0x20220000120400000000080012100000242000041040000050800000000100000002000000040000000000000000000000200000004008088000002100000142000000000400860800010410000202200000184000084080000061000020220000410400000000000000001a22024014c4048000000000d3101200
  | 6, 5 => 0x218200001204000084080000481000000000200000000000000080000001000000020000000400000008000000000024200004304018820100000c410000008200004044000000000000000000000000200038400000000080000001000000020000000288809000000a100000000034440480288809000000e100
  | 6, 6 => 0x2003104000000000000000010000000000000004000000080000001000000000000000400000008000000000000002004204000000000800481000000000200420400000000000000001002182000003840000000000010810000000002004044000000000000000010000000000120400000000080012100
  | 6, 7 => 0x20000000608201000000000100000000004104000000000d310120000000002000000018842100000000000000000200000004000908000000001000042000001840000000000000000100000002000000040000000800c41000000000200000000000000000000001a420240000000004000000080101100
  | 6, 8 => 0x80000001a6202400000184000000000800000010008020000310400000308000000001
  | 7, 0 => 0x20000000000000008000000000000000004304000000000000000010001c2000043040000860800000000000000000000000000000000000000000000000000000000000908000000000000000000000000400030800000000100000000000000000000000800000010020220000000000004208000000001
  | 7, 1 => 0x4000000000000001002102000000000400000008000e100000000020000000400000008001210000000002000184000000000800000010000000200000004000000000000000000000020000000000808800000000000000000000000000005080000000010018820000000000000000080000001
  | 7, 2 => 0x1420000000000000908000000000000000000000000000000000000000100208200004044000000000800000000000000000000000000308000006100000042000001840000000000000a100000000020000000000620800000000100000000000000000000000800000000000420000000000000000080000000
  | 7, 3 => 0x708000104100000000020041040000090800001210000024200003104000009080000021000000000200000000006208000000001002182000000000000000000000000000202200004044000080880000000000000000000038400000000000000000000000000002840000000008000a100
  | 7, 4 => 0x43040000000008000000100000000001004000000000000000010000000000000000000000080000000000000020000000000000000000000100000002003104000000000000c4100001882000000000000000000000000100000000000000040003080000000000001c20000000004000708000000000
  | 7, 5 => 0x400000008000000100004200000000000001080000000000000420000000000000000000000001000000020003840000000000000000100000002000000000000000800061000000000200000004000000080000001002082000000000400000000010c1000000000000028400000108000000001
  | 7, 6 => 0x400860800000000000000002000284000000000001011000020820000410400008208000000000
  | 8, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 463 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 463 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1388 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1376 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1388 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496)))) (range_split (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))) (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672)))))) (range_split (range_split (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split z6_816 (range_split z6_832 z6_848)))) (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 (range_split z6_912 z6_928))) (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split z6_992 (range_split z6_1008 z6_1024))))) (range_split (range_split (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104))) (range_split (range_split z6_1120 (range_split z6_1136 z6_1152)) (range_split z6_1168 (range_split z6_1184 z6_1200)))) (range_split (range_split (range_split z6_1216 z6_1232) (range_split z6_1248 (range_split z6_1264 z6_1280))) (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376)))))))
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
private theorem z7_688 : ∀ i, 688 ≤ i → i < 702 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 702 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 41 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 41 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 10 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 10 := S_63.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffffffffffff0000000000000000, 42, 106)] (by decide +kernel) (by decide +kernel) low_63

def target (x : Fin 7 → Bool) : Bool := (25749644613381243869709492015620650879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96035__k11_aux

theorem PEqualNP.Outside.V_meta_96035__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25749644613381243869709492015620650879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25749644613381243869709492015620650879 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96035__k11_aux.upper, PEqualNP.Outside.V_meta_96035__k11_aux.lower⟩
