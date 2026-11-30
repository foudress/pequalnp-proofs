import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102618__k11_aux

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

def dom_78 : Nat := 0x55550000000000005555
def goal_78 : Nat := 0xffc0ffc0ffc0ffc0c000c000c000c000ffc0ffc0ffc0ffc0c000c000c000c000
def roots_78 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xffff8080c0c00000ffff8080c0c00000ffff8080c0c00000ffff8080c0c00000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0ffc0ffc0ffc0c0c0c000c0c0c000ffc0ffc0ffc0ffc0c0c0c000c0c0c000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xf0f0f0f0c0c0c0c08080808000000000f0f0f0f0c0c0c0c08080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfff0fff0ffc0ffc0c000c000c000c000fff0fff0ffc0ffc0c000c000c000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffc080c0c0c000ffffc080c0c0c000ffffc080c0c0c000ffffc080c0c0c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff0fff0ffc0ffc0c080c080c000c000fff0fff0ffc0ffc0c080c080c000c000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f0c0c0c0c0ffff8080c0c00000fffff0f0c0c0c0c0ffff8080c0c00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffff0ffc0ffc0ffffc000c0c0c000fffffff0ffc0ffc0ffffc000c0c0c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0ffc0ffc0ffffc080c0c0c000fffffff0ffc0ffc0ffffc080c0c0c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_78
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 64, 66, 66, 68, 68]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 72, 70, 74, 70, 76]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72610822360648]
def xsM : List Nat := roots_78.map (· &&& dom_78)
def goalM : Nat := goal_78 &&& dom_78
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3d96df3c
  | 4, 0 => 0xb8cb76a6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000050508888000000000000888954000000000000015402020000000000000202055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 79 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_78 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_78 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_78 == dom_78) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_78 goalM u ys) : RunD dom_78 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_78 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_78 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_78 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_78 roots_78 goal_78 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_78 goal_78 := by
    have h0 : isConstB dom_78 goal_78 = false := by decide +kernel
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

end S_78

theorem low_78 : Lower dom_78 roots_78 goal_78 5 := S_78.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(6, 22), (7, 23), (7, 39), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (32, 48), (33, 49), (34, 50), (35, 39), (35, 51), (36, 52), (37, 39), (37, 53), (38, 39), (38, 54)]
def r1sG : List Nat := [6, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 32, 33, 34, 35, 35, 36, 37, 37, 38, 38]
def r2sG : List Nat := [22, 23, 39, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 48, 49, 50, 39, 51, 52, 39, 53, 39, 54]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38564631352880, 20921375469590]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9bc4b34e
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f0cc00cc00cc00ccff00ff00000000ff000000ff0000c000c000c000c0aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7ffc000007fe3000039b5996
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7ffeab95bffef48553bb5996
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 6 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 6 := S_55.noCircuit

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x555500000000000055550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_78

namespace S_103
def pairsG : List (Nat × Nat) := [(6, 70), (7, 39), (7, 71), (35, 39), (36, 100), (37, 39), (37, 101), (38, 39), (38, 102), (66, 70), (67, 71), (68, 70), (68, 100), (69, 71), (69, 101), (96, 100), (97, 101), (98, 102), (99, 103)]
def r1sG : List Nat := [6, 7, 7, 35, 36, 37, 37, 38, 38, 66, 67, 68, 68, 69, 69, 96, 97, 98, 99]
def r2sG : List Nat := [70, 39, 71, 39, 100, 39, 101, 39, 102, 70, 71, 70, 100, 71, 101, 100, 101, 102, 103]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [75896990426182, 76025336120932]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000f0000000f0000000f0000000f0cc000000cc000000cc000000ccaa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 104 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x781f80f3ef81e3eb2377fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff8bebeb2777ff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_103 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_103 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_103 roots_103 goal_103 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_103 goal_103 := by
    have h0 : isConstB dom_103 goal_103 = false := by decide +kernel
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

end S_103

theorem low_103 : Lower dom_103 roots_103 goal_103 6 := S_103.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76), (68, 100), (96, 100), (96, 104), (98, 102), (98, 106)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 36, 38, 38, 40, 42, 42, 44, 44, 64, 66, 66, 68, 68, 68, 96, 96, 98, 98]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 100, 46, 102, 104, 46, 106, 46, 108, 72, 70, 74, 70, 76, 100, 100, 104, 102, 106]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [107933170273864, 48542865836046, 107941823662180, 74930744200774, 46344345896974, 72611357680712]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaa1fe52a
  | 5, 0 => 0xa59fed9b938520e780fe883179f1257272ad58472433290d05ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aa000000aaaa0000aa014140000141400001414000014142aaa8000000000002aaa800000000505000005050000050500000505aa000000aa000000aa000000aa0141400001010000014140000101022220000222200002222000022225555000055550000000000000000
  | 0, 1 => 0x5555000055558080000080800000808000008080444400004444000044440000444402a8000002a8000002a8000002ad555000044440000555500004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc53615536b05536a05561905836105736105531405
  | 6, 0, 0 => 0x536105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0xf03ffe0718f8fc0ff01e39c1c003e3e0018e0f063637ff8000
  | 0, 1 => 0x7fff0001819f39393ff0707e37f9b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd7ffeaf5afafe0ff01429414a57ebead5aeaf0e7677ffd6d6
  | 0, 1 => 0x29294295959e313116a0505f77fbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2eee6fea
  | 5, 0 => 0xf4e039d6ae0ec7a37d4fda035b7c8c25
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_78 roots_78 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 6, 14)] (by decide +kernel) (by decide +kernel) low_55

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (7, 15), (7, 39), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 77), (35, 39), (36, 100), (37, 39), (37, 101), (38, 39), (38, 46), (38, 102), (40, 104), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (44, 108), (45, 47), (45, 109), (64, 72), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
def r1sG : List Nat := [6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 35, 36, 37, 37, 38, 38, 38, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [14, 70, 15, 39, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 77, 39, 100, 39, 101, 39, 46, 102, 104, 105, 46, 106, 47, 107, 46, 108, 47, 109, 72, 73, 70, 74, 71, 75, 70, 76, 100, 71, 77, 101, 100, 104, 101, 105, 102, 106, 103, 107]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [75897128619590, 7882930538510, 7891019122215, 109036978835016, 76029631088228, 107933170273864, 7882928506894, 109045647034468, 109036456775240, 7891017156622, 41967790999566]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 22
  | 6 => 76
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2d785d0d
  | 4, 0 => 0x88d7519c3f06aedb
  | 5, 0 => 0xff64bb35f6d042c6e17286a4e10121bed9cb9c4dd926f526d28083e0d1516129cf05957ab70f2fbaa1678b6086a8d1fd7e67bfad65cee9f05860508548b08ff042277cd03e1622923c7c8534251d1a6b22b2be4e0cc2a358
  | 6, 0 => 0xb6d2e491b04454caa498d34a9cc53eab9bce82d4995f5a8e951095cd8e9527448e5fe9698a9fed2f8a46832884aa63cb84570779820ae9c27d3153c47a14b3d5782715b476e86e0e72eb32f67149eb606cadb89e6c4e00b06baf237366f8800f645ef13d610589aa60af9a595f3f1f335ebbc89d5c8c93235354f889514d2f324f1df9b84b6feba84b3cee674a9106df49064b7e451414ae3d226d743bb6c6f53b145b7d3afa8176398a49cd38e5260335f5d5c835d4fe5d34254caa2d9c9953275ed4d92721e01d26e999bf26253dc82086a0381c4e4f8b19dec49d1762f5481700baa20faa64c20c16249908015a77075ed34405d224fd05052e5e0071c7a9
  | 6, 1 => 0xff893f47f3d698b9f08cb4a5ed8db303e9921e3ee8da52a5d818a50dd5e46428d3ebc1eacb2e5a20c7f27427c5c33ead
  | 7, 0 => 0xfca45aa7ee17d85bebaa5577e50ac2afc853e5fac63cd4e3b1606fc2acb924e5a3f1d6578db902a27974cc85796ac1ab6f7009996bd497415aa6019c552177dd545d1be6459ad3663cb3cd0b2ec1dd0a2e54f1832c92a79027bad6fd204bc7c71a971b4c0bb7c113
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaafff00000ff000000fff00000ff00ffaa0000ffaa0000ffaa0000ffaaff000000ff000000ff000000ff00f0f0000000000000a0a000000000fff00000ff000000ffa00000ff00c0c00000c0c00000c0c00000c0c0ffff0000ffff0000000000000000
  | 0, 1 => 0xffff000000000000ffff00000000fff00000fff00000000000000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccffff0000ff000000aaaa0000aa00f0f0000000000000f0f0000000003f3f00003f3f00003f3f00003f3ff0f00000f0000000f0f00000f000
  | 0, 2 => 0xff000000ff000000ff000000ff0f0f00000f0f00000f0f00000f0ffff0000000000000fff000000000bbbb000000000000bbbb00000000f0f00000f0f00000f0a00000f0a033330000333300003333000033330000000000000000ffff0000ffffffff000000000000aaaa00000000
  | 0, 3 => 0xffff0000ff000000ffff0000ff0000000000ffff000000000000ffffcccc0000cccc0000c0c00000c0c0ffff0000ffff0000aaaa0000aaaacccc0000cccc0000cc880000cc88fcfc000000000000fcfc00000000f0f00000f0f00000a0a00000a0a0ffff0000ff000000ffaa0000ff00
  | 0, 4 => 0xfafa0000fafa0000aaaa0000aaaaafaf0000afaf0000afaf0000afafccc00000ccc00000ccc00000ccc0f0f00000c0c00000f0f00000c0c0bbbb0000bbbb0000bbbb0000bbbbcc880000cc880000cc880000cc880000000000000000555500005555fcfc0000fcfc0000fcfc0000fcfc
  | 0, 5 => 0xcccc0000cccc0000888800008888ffff00000f0f0000ffff00000f0fffff0000ffff0000ffaa0000ffaaffff0000ffff0000f0f00000f0f0f0f00000f0f00000000000000000fff00000fff00000fff00000fff0ffff0000ffff0000cccc0000cccccccc0000cccc0000000000000000
  | 0, 6 => 0xff00000000000000ffcccc0000c0c00000cccc0000c0c0eeee0000eeee0000aaaa0000aaaaf0f00000f0f00000c0c00000c0c0cfcf0000cfcf0000cfcf0000cfcff0a00000f0a00000f0a00000f0a0ffff0000cccc0000ffff000000003030000030300000303000003030
  | 0, 7 => 0xffff0000ffff0000ffff00000000ffcc0000ffcc0000ffcc0000ffccffff0000f0f00000ffff0000f0f0ffff0000ffff0000ff000000ff00ffff0000cccc0000ffff0000cccc00000000f0f0000000000000f0f00055000000550000005500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x18504041010c04
  | 5, 0, 0 => 0x60434c014a0475c0510c416014614d3005544047014435448053c44cc0144350480544434c415110a047510d050014f1011ce510d30b01461011c0510a1c901442011c05
  | 5, 0, 1 => 0x10a05c014f10d6c05144281014d3105c0511a047014f1016405
  | 6, 0, 0 => 0x3c490c1c0614434c78063c404758060042811c053c436348063c434c88063c434c84063c48011c0634c1d7780614434a300610d31c40067c434c70063c434c64063cd31c5c0610c1d678063c435d1c06
  | 6, 0, 1 => 0x44f34c1d763c4b0c1eb63ea1011c063c41d258063c510d040610d31c780644f10c1d663c43691e867c43411c0610d20c1c063c434c9c063cd0475c063c4326580600434c40053c43651c0610d28c7006
  | 6, 0, 2 => 0x10d047780644434a3076c4434c1c063c4347c0063c510d48063c434c1ce63c434cbc063c43417006b8430758063ed10d300610d2811c0644f14434c67c434748063cd1d25c0618434c1c0645f10d3076
  | 6, 0, 3 => 0x3c404702b644f10d047610d307dc063c434c980610d1d278063c43761c0610a3011c063c434cd40644434c1de63c435c48063c434724063c43341c0610d28748063c4cc7580644f10d31c63c43723006
  | 6, 0, 4 => 0x34a3075c063c431c58063c434c8c0610a307580610d307e4063c43731c063c434ce0063c510c580644f10d1d26b8434c1c067c430758063cc1d65c06
  | 7, 0, 0 => 0x3ea10d30701fc3c434c1c073fb10d30701c010d307780600f10d31c018f10d307580700434a307018f12034c1c0700f14434c01807c434c1c0644f10d30701c03cd3075c067cf10d30701cf10d307480700f10c1d601ba3c434c1c07
  | 7, 0, 1 => 0x3c434c04701cf10da4c1c07f8f10d30701cf10d30702b73c434c1c0a1cff4434c1c0700f10d1d2018f12c34c1c070113c434c1d803c43411c06
  | 8, 0, 0 => 0x3c434c1c06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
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
  | 0, 0 => 0xcce32cc86e65c00000ffff7fe0cce32ffc6fffc00000ffc07fe000000c006000000000ffc67fe0000000038001ffffff00000000
  | 0, 1 => 0xff000ffff800000fc00000000000fc0f03f781ff003c0f38879fff000cc86e64000000f03f0000fffffffc7ffe000000f03f7800
  | 0, 2 => 0xfffff003f801fff03f0fc087e000000ffff0000cf000fcc7800000fc0f006781c0ffc3f0c7786000000ffffffffff000cc868000
  | 0, 3 => 0xff000ffffffe000fff00007ffff003c0038001ffffffcc86e65cf003c0f00879cf0000ff3f800000fc0c006601cff000ffc6ffe0
  | 0, 4 => 0xccff2cc86e65cffe3fcfc6e7fc000000f38079f00000f03f001fcfff3fcc7fe7cc00300f00879c00000337919a3f0ffcff3fff9f
  | 0, 5 => 0xf003c0c00861cff03fffff87e0fffffffc6fffcffffff03f781f00fc00000000000fc0ffff7ffffffff0f38879ff003c00000000
  | 0, 6 => 0xfff0000001ff00000f38801ffce3ecc86e65c00fc00038001fff03f0ff887ff00e00f006781cff03cffff800000fc0f0077800
  | 0, 7 => 0xfffffffff8000f003cfff8fffffffc0fffff81ffffffffc07fe0ff03cffff879f00fc00000781f331cd00390003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcce32cc8ee65cffdabffffffedeeebbffdefffdaa4abffd07fe555900e42f8008ffdabffffffed50254553aaa9ffffffaae55572
  | 0, 1 => 0xff900ffff8008fffffaae5557255fd4f53ffa9ff027c5f3aaf9fffdabeeeff76c55900f53f8008afdabaac5556055d80f53ffa8d
  | 0, 2 => 0x55b54002f801aaa02b0ac00560ff900ffff8008cf900eccf800855fd4f53ffa9f0fd83a0c5506000000551aaa8dff900eeef8008
  | 0, 3 => 0xffdabffffffed006ff00007ff7f027c5f3aaf9ffffffeeeff77ef027c5f3aaf9ff5900ff3f800855fd4e42ff21effdabffffffed
  | 0, 4 => 0xddff6ecaff65eeee3bcecee77cf027c5f3aaf9f55b54f53faa9fcffb3eccff67ce02385f1aaf9d0000011100881f5ffcff3fff9f
  | 0, 5 => 0xf027c4e2aa71eff92bffff8568ffffffffffffffffffffffffff55fd4a0255012fffffffffffffffffffffffffff027c0a200512
  | 0, 6 => 0x25400000012f02545f3aaa9ffce7eceaee75e55fd4f53ffa9ffa27f5ffaafff44e90f51efa9dffb7cffff851a05d80a0055000
  | 0, 7 => 0xfffffffffd57afa6fffffafffffffd4fffffa9fffffffff57ff7ffb7cffffaf9f006d400007a971114400210002
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 5 => 14
  | 6 => 71
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf180d12ae3f22bffd47d2b4a6d3e8cf969e1864556aee66a5503323d54c1400d4ce0e30e3dfb209334c05ddd31cb95b41f320d3b199c89c9
  | 6, 0 => 0xe7ae1ed4e5f9c30fdffc7207d9ee006bd4bb51d0d3b75f92d28dd89cd1754b1fcfdb77eacf9f697ecaaef334c26cde7fbffb8fd7bc5504e7b8d61784b28cf66caf90dfbeac340acaa33a2b6f9faaf40b9c5422b79a7099869819646382f91e2b8166842f806f17c27a6fb75678edba6975e6d6c4735bf562727e25877231a0d9704ef00d6c32feb162f83bfb60be04c85e5363c95e249b865d5ddf4f5b2ea9d5551bab094fa64eb14d3ce5324b85f0d94b0dafb849331d91459a9f6641f785613f3372663d5cfd1f3b2dc7a5391223743139cf482ecdf8502d0d18b029323b612249e4aa1fb8af481f1e37bb11d6fcd10f75349508037a6b06e92cdc03679b17
  | 6, 1 => 0xf64668b1f51cb83ff430fc97f24f9b30f0db5112ea0f25e6e7dff06c
  | 7, 0 => 0xd9e66a7cc742b862c522ccacc224757bb0028674ad042f43a54a46d99fe18c579ce3352698d72b3f96692c989001a4448d034d138425b93b825c72ab8166842f7ef30aa064cd913457a7aa6b4ec968ed4d5615d939b575da36d61ca91c7fdeee0ff5fcaa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8062100900c4201000082000000000080621008000000000000000403108068860900800401002018840200100400000000000000000
  | 6, 0 => 0x14202000000000062080800000020000c2020000000000648808000a101000000040000000400648808004010100014202000184040000001000000010000000200324404000508080006101001822020000000000000000000610100000000003104040020080000000000000000200000000000000080000000
  | 6, 1 => 0x24202000000080001080800000020000000400000000000908080040101000042020000000000000010001210100004202001004040000000000121010001c202001004040000000800c910100080202000384040062080800c410100000002000000040007080800000010000000400000000006488080012101
  | 6, 2 => 0x400010808000a1010000000200000004000000100000002
  | 7, 0 => 0x2000000040000000400000008000000100000002000000040000000800000010000000200000000000000080000001000000040000000400000008000000200000000000000040000000800000000000000200000004000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 2 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 22), (6, 70), (7, 23), (7, 39), (7, 71), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (32, 48), (33, 49), (34, 50), (35, 39), (35, 51), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 54), (38, 102), (66, 70), (67, 71), (68, 70), (68, 100), (69, 71), (69, 101), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115)]
def r1sG : List Nat := [6, 6, 7, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 32, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 66, 67, 68, 68, 69, 69, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [22, 70, 23, 39, 71, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 48, 49, 50, 39, 51, 52, 100, 39, 53, 101, 39, 54, 102, 70, 71, 70, 100, 71, 101, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117, 100, 112, 101, 113, 102, 114, 103, 115]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [8062276953158, 109208253437488, 109218117333092, 90323282237232]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfee325e5eda32f29e1bfe3c0623d3b8f4c026c32467828751b195de414650098
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a0aa00aa0000000000aa00aa00000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00cc880088008800880088008800880088ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff550055005500550055005500550055c000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aa330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5429d064329c065432b06543a9065439806543270654326065432106
  | 7, 0, 0 => 0x5432906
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
  | 0, 0 => 0xc0301c0601ccc00001cd0000ff0000fff800000ffc00007fe000f03cff0781ff00f03e0e079fc00c0200c061cffffff0000000
  | 0, 1 => 0xff0fc300f87e000ffff0007fff33334de3299a3000000e00001fccccb21cd665c0ff0fc1f1f860
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x44c4323c4621ccc88a03cd4448ffaae8fffd568aaffc049bffe555f53fff47a9ff05f17e4e2f9fc04c1224c261cffffff9200012
  | 0, 1 => 0xaa0ac000b85600055170002a9733334dc3299a3505517e442a9fccccb23cd665c0fa0e81b1d060
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x15926547
  | 6, 0 => 0xff3818ebd3ddc9708074a8a066c2c4d164980b295b711ee33b40825b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100
  | 6, 0 => 0x100001000010000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55550000555500005555000055550000, 6, 22)] (by decide +kernel) (by decide +kernel) low_110

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 14), (6, 22), (6, 70), (7, 15), (7, 23), (7, 39), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 77), (16, 48), (17, 49), (18, 22), (18, 50), (19, 23), (19, 51), (20, 22), (20, 52), (21, 23), (21, 53), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (33, 49), (34, 50), (35, 39), (35, 51), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [6, 6, 6, 7, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 38, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [14, 22, 70, 15, 23, 39, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 77, 48, 49, 22, 50, 23, 51, 22, 52, 23, 53, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 48, 49, 50, 39, 51, 52, 100, 39, 53, 101, 39, 46, 54, 102, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 73, 70, 74, 71, 75, 70, 76, 100, 71, 77, 101, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [7821891350550, 91375547663944, 46291277518640, 109218117333092, 7822562969614, 8053521518150, 93652219605092, 7882928506894, 107864450797128, 42146634090084, 8054727192598, 48498890708784, 8054729224214, 7881718902823, 90323282237232, 90340984229448, 93583164444232, 7821892988950, 41899069491214, 109045378599012, 8122505513030, 47395084113712]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 63
  | 7 => 786
  | 8 => 488
  | 9 => 37
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf3f376aecb1799bac8e6c0e898a3af99
  | 6, 0 => 0xfd6272c9f6cac473f61a8d8cf16d6802ecf64947df4548b4d51d52b4d12d4ba0cdb64063cb5dee62c7e84cdfc7870dcfc405e489c3c822c0c2b85a45bf57b79ab387edaeb1c02771adf4fb33a5415c559bcd3ea2907e80cf8ea18d1c8caa58538a5b0f31867795b47fdd00af74b1fe5770a082c06e97b0406dd15c926bed65f66bc0cd6e6ae96d6d620ae0bd5e6e39805c844f7f58b976ee57438717522642575151001050649d5d4ab66b134a219f003c0e5eb4389e5600373a8b9b341b517f3186e020316b9a393147233431435dd73080cf862fa1e3be2e0579b81b85b07d19f2fa0b19b02e2415d2263b0c3e09770b06cd6f05fff00d0191d9af
  | 7, 0 => 0x187aa23a1874ded0182d10ee17bf34b4173fb09716d19f1c166030cc161db57d160187df15ef0548149d587814918ffc143cdd4213608136134c178f129c4b0a12456c1d118e29a21184775f1105c6a51101aadf10820ec2105a820b0f7709dd0efe9d130eb4685e0dffa8a60d757c760d65691d0d63f2d70d51ac950c3f7a660c1a8ae60bff36ba0bda75390b8ad0ed0b6f40850b2abbb60a8682730a797a7b09085715089a90f1085b4148080ed280071f6c8a069ee05905fc727d05adbcb604d0967d04cf7e7604b3b9c504308058037b898703037fac02f3ef2a02b5072002af43b6025ec0ba01db182601b36e5001986d0c01574ffd00e34541005fcfe3
  | 7, 1 => 0x30e893b330d324b6300dcf042fa77c282f9746aa2f97392e2f8b44352e17c79a2de1a7bd2dcef4e22d7813492d4504682d3c4e342d054bb12cc663a72c8ed7c32c5b01772b30777a2b2ee6b12af239c129689b07293bf0c228e73446289969d028124cda27de9f9a278bc27426cb33062650a4c82604df582604191425305469252081eb24e08d7224974fb82370893c231c17d72304fb0d22ee679722689d96208cfc25202fec441f49f7551f4122561e7eb14c1e40051e1dc56f2a1d3f06c81d1043301cd9d5571cd19f961cb72b1e1cadccc41c76082a1c0c404f1b61e0a31aa030a61a74c35919d25a4c19a37236195e111b191fe15718a97400187ebe00
  | 7, 2 => 0x4ae07b7b4ac5b9a749f3b1cf495d7fa148e27d64481ce81547c2e0ae479ddf1846e3fac846d50fe245c6b7f84567e38b44b37bcb446036eb43beafb742e4dc36428bfec14286ca78424d1e514208802a41f4a3054195e45940b0f8cf403878c83e9e3d9f3e1573a43e06d4c33d64600a3d6446dd3d1524cf3ca7a79a3c338dad3c1464d73c0ba7ee3bd1a9983bac22e33b56b80b3a14a5ed3a0ea200399b3f9c3988666437ccf382379516193786d8fd37754f5e367e9fd2367181b03652973f364a85543610934135e429ae35001e8d34fe19b3341521d8338d7ef4328d461d32607e9c323c2d9e320b3f6d3204fa4d31d5f72f31d426d331d1db6931cb1f32
  | 7, 3 => 0x5fd12aa25fb94ce95ef28c9d5e7eeda35e3f459e5e0501665dff45cf5ded0e415da43b845d637a325c8581a55c5e68305bf34b495be1c1aa5bd03aab5bc1c96e5b50d13e5a7d058d5a25d20559e968a859d8766e5982fb385970d25d59193b2858bac26e5890981758603fab57ba3e1f578f333a57896fd05760a78356cf2e8f56c64e4356b5b48c563011c75627727b55fa010c556012295517ad0b5503964854ac180853da855c5302960f525f7f13522f72ed51bceae65175d9c35171bdfd506d3a0050163bdf4ff417044f9b58fd4f2366ae4e50438c4e1c98494d8ff10f4cbe08404c999c884c87408b4bfae40b4bf834c04ba9c4c84b81d44b4b55cbb8
  | 7, 4 => 0x7387e253732faf9d730835df72d5e8077266aeab72434cea722e46e57161440671168137710571fe70e66c69708c04e0706e71056f58f7c36f41c2ea6e1286a16e09ddb56d9e99316d463c936d438a076cfe579d6cf638bd6cf2899a6cd6f5af6cbd72986c951aa06c895a616c5f0b096bc0cd6e6ba53ddb6b91a0936af397156937a9b768c8312968810486683442a467f50e0767c1632967ac2f2367886c836782860066fc8cd366fb0f7b66f2a25166dbb40166b904216674f27666028f3c6566451d64bc79c564a7e10a648545f664551343640109626368653462d1bbfe61824b9e6181971b6148733a60ad96c660acf941604d690f5ff72cc25fd8f5d7
  | 7, 5 => 0x8744ca7f86e56b8786815118862d5a758608a6778530b54b84e4bebb84b54a5f84a63bd98494ef12841b593183e9d2f583e9904a83d5cc5e834dc40282bdd06b81e18a55812d36fe80b74aea804ce90d7f40b9957ebd748f7e1cc0b37e1641fe7e09bf007e0913087df9ddbe7dcb65a27d87add67d814a4c7d4e079d7cf842807c674eb07bfd909a7bbd82d77b873a9a7b35c2547b22aca07b1a1ca07ae5581c7a5ea19079f6d08479a21aeb79887a6f79700894792236a47915f68778ea442b78c3b6787897571878273e6277967ecd7743dcf076feaf8876f5b2c976abe47e767f722f759330d27567283f7549626c750cc31e74e8fcb074a825d47404f1e4
  | 7, 6 => 0x9b14c1819b0709fd9ab2a5309a63a1d99a1f04419a06c13999c89875996a544a993a630598c009e3985687f6983f724e97bb0c799757991a9729037a96cecf1f96c5f82596306b7795dcf3a895567c7d94cea2a094a40e8993dbdd189346e56692fd12379210642891bbdcff9181ceca9162ab0990faa97290e847ba9091892090864efd90243caa8fd751e68fb00c1f8edb91a18ec594d28e1bccad8e13ba918d9f7cfb8d9a8b918d5841f38d1c1ad58cd964bb8c3546d98c19c0bc8b25766d8abe55c88ab1aaa889e1cbbf89da4aa789b4ce2489791292896d434e8951777288de689b88cdd0f988bfb2cb88856b3a8850a225884a06e787e4af5d87cb4005
  | 7, 7 => 0xb0803ca9b01a02feaff5525cafdf39f1afa095e0af7c2f46af750a15af2ac814af153b88aeb1f0d4ae46bcf3adb39d25ad8494a0acbe40f2acbd1471ac39bebeac2d1129ac1622fbac0fcd90ac013418abf60691abe451f8ab739c09ab0af419a9be5ca7a8564541a84c7657a84a19dfa80cf453a7dcc229a76b2299a70ff54ba6971700a641fffca5fc1a78a5ecd2b1a5df2d46a5277123a4a9a228a49e2640a399d6f6a38b0130a359989fa31ddd0da3120dc9a1d49452a17419bfa13bc272a12ecd69a1237ddaa0517a1aa020cf0b9f3780289f3403d49ee672889ecddde99e7284d89e4b06549d94ea5e9d45d37e9d1992669c780b329bcd3ea29b8654d0
  | 7, 8 => 0xc463f80ac42598aac34a2fbac33a5035c3246cf4c283dc0cc1e6d52bc19019f2c18604b2c16ce0f6c1609695c13a6001c1275bc5c0e47d7ec0db97f3c041c7febfee87bcbf83f7c1bf611d7cbf42b562be9ac9cebe86551cbe1ecd1cbdd6c696bda6d551bd816734bd5007a4bd482c64bd339cbebd0e6ebebcf1d5a9bc62989dbc4b637fbc36cac4bc21c0afbbe8989fbbc40b66bba7e2a8bb623642bb3b416bbb33d263b99a0d22b9509c4ab88b3d03b85ccd18b8211186b8160f6db8154242b7c8b347b7abe818b7a1f54db739b4d9b6a0808bb57cd63cb53d267fb4ac0da2b374fb76b35d4953b34e3acdb2df2d80b2b65ccfb28eac9cb18dea06b0898949
  | 7, 9 => 0xd6076318d53a5323d4872c3ad486754ad44bf036d40d082cd3dcf19fd3162454d309f4ffd2f06e18d2c617f7d2b1965ad25b7666d227c0c0d1d4c5dad17678aed16d7dc2d0a2f2ecd0563805d008803ecfe00e55cfd87c68cf8fac33cf38cdaace849c83ce7c4248ce6cd0a9ce53d0c3ce143b7dcdb5eb8acd97494dcd8e717ccd679067ccb48282cc9c318dcc88d239cc3ce952cbedf5bbcb761153cb735301cb03894ccad67017ca9d12e7ca4f4871ca0183f6c9e741a6c9dbe0cfc952a32ec94af57dc945605bc8a5f2a2c8a1fef6c8a1028ac8844109c8064942c7e261f9c6b66a53c646d81fc5baed76c579d2b2c56630fac5186684c46b04dbc465a25d
  | 7, 10 => 0xe5abbc3ae5a6d24de4ae3a4ae49709d2e441dd62e40dfedee3fe676ce3d9d697e3540c96e316bd54e2e25028e2d72b5fe26e299fe23cc773e2326e0de2269ec9e1d46842e17ae10ae1366727e0cf0ae9e0cbc117e05786c3e02ea024df9f8c10df739917df6afa58dee297f6decd7d82debbf3e3de50faa1de4894d4dd7de9dadd6ea5dadd5f9754dd5737c6dcd5e1dddc53b523dc3e8f5edbb82133db8b9fa6db3e4505dafe5c63daf1cd85dad3b4f7dabe21efda9ae5d0da72ed59da5b08afda1b9afdd9c529f5d84cc917d7547389d74fbb92d74b9fccd73385e9d72631afd71006a7d6fc854ad6ecf6dfd6cf9d79d65b3f0fd654ba97d653f979d633f60a
  | 7, 11 => 0xf9a492cff979884bf9573119f94511dbf905cab7f8b68fc1f8b26794f87247fdf8652d4af8452433f79fce03f75ce064f72cb833f6fc0241f6ea9a2ef6e9a8adf6c7e8b2f6819ca5f65cc7a3f64e45d9f6016e92f55daa45f4fcfb72f4694b06f40e2feef3e65ab9f3c09ea2f342bbfbf1e2f5d1f1cc1a80f19ff405f08ed41ff05a6807efc8a02feefdf988ee5c41c7ee232b98edb5ee6dedb1d2a7ed8889f2ed3c9defed2e5410ecdf4bdaec953893ec7bd2e2ec4ed445ec296628ec1a55b1ebf02b58eb0a9791ea7e5a58ea04f79ae9f3e171e9d6bf0ce9d2a346e9c6fc6ce988f496e984d8d0e8773174e83af8b5e7d97a98e73c13c8e670b23be5cf861a
  | 7, 12 => 0xff0e5f39ff07581cfed01455fe9edf05fe880d49fe628cd4fe2600bafe0093cffd3f3366fc4a3acdfc3f4841fbc7885bfbc1fe0ffb4b1ffcfb3c0fc5faa06856fa77f12afa73d564
  | 8, 0 => 0x1cf51ab41ca7503e1c92f1f71c726da01b5837d81b23c1681ac0a68719056fde18f6971718c949bb17d0b1b81795e89715ecdf7b1526407d14e4c63814d87607149d587813f1825713e03d4013b9b29913b0aa6913a622901398ef5013172ba7127e08431203cd3d11f56dd811aa665d11a74fbc100673930fd78a7a0fccaf800f3fa5900ea43b7c0e6e27760e0815b50dcb36fc0dadfa5a0d82bce40d7d6c860ce9471e0c96cc030c5d09e50c0d30c80bfe0a830adca4e30a6e173a0a39349c09d68ccf098434f4089092cb0833f08107a8ecb8074f616d072f7f9a072b44210703f3cf04c063540449746d039fa6b5030285c3029f3d030149a9e500274461
  | 8, 1 => 0x3d4090303cecc7523ceb48163c7335f03c5548163bef7fd43ac240543a5d6d8d39fd135939c157c738e1339038bf936638b5980337839df33758d8c136703f8936650291360b263135d77e8e35a63ddb34ee810e3229cf8a31aa84b730ef0df92ee480802ecb0af82e5e87332e5ad0f42dc2dfc42d9c2f0a2d964cd22d616a342cfa0dc62b1fd4852af013f42a7f57d22a4383fa29ea602029bd37e2292cd5a028e371b927fb74ab278bc2742770017726c7b7642629e4ba2617efd52603f20d25c7729b257f0c5b25050bbd237cdf7523771c99224ab55921fceae3216a7a5e20d44a15209f67772073dbac20413c611f714bb31dedaf2f1da0ad9c1d29cf89
  | 8, 2 => 0x5c09abb45c0969285bbbe13e5b104e7559edaa74592756c657071c3856be7b5a5627727b53ad0ab152f4ce4052c74340520cb6185169f3c250f2b44d4ff417044fd860234f47666b4f2eb7bd4f23b3f54ef8d9b44ea4dd984d1f0d0a4c3413564c197ce34beff0934b9d19a84b7de2204b68370a4b4f885c4b1a6c944a3e12424982a83a493fdda948f2133347b4076a479eb2bf4750e8494732c7a14719203d46710d20465f8381460f7327454ab35b451c491b44fac76444474d234424224d43ef3faf43ce3f714299814b423aaae84210a9cf416b83fa4129e34b411db98440fbaa5140e84f8e40c24e1740bb73743eeef4383ee651823e95daab3d5b3878
  | 8, 3 => 0x7be06ce07b4f81ea7b0410d47ae5581c7a7d515179f7875079eac4a4796de2c7789c2ad6781bbe8877e7dc9d7761408c77180559770394487646b1b375ae762f75a33844757c98e975799391756a51b373f2d574735d925172973ea3724be98d709f29e0701382ee6f18262b6ece9a516def1a866def14606ddf9bf86dc9ac696d0443e06ccba2d86caaddd26c2af9786aef6af06990f250698745fb689a8b936810f87c668492776633c4bb65386bc5650d018564f452d764bf7039640b0b2163e72fb762e4a8246256236e61da8d7c61aab76f61437d3a6123ef475fe8db155f42f66a5e76f40d5e2929975df314645d2578a05d220a4f5cf92bd15c5e6830
  | 8, 4 => 0x9d88b8ae9d7dd3be9c2db8489af4a6149a24df759a1f04419a1ae87b99f3538199e605dd999769e4988a940b9856c76d9838f144971b0b0c971576b396c7ac3d95dafd759579d74f94a40e8993ed392e93676f2d92e0a5cc924c0e44916cbbed9117501e9052b6639016997d8f532f108f15c2b78f0439188ed83cbc8e2c693f8d9f7cfb8d8d8c8c8d3fc2168d1ef3018bf8ef468af104c38ab1aaa88a2c30a9898adeb0896abc1d88d9bf08878f7c008679d8ee85a5fba68494356b845f52cd84554d61834f78638338b34d82bdd06b82912c5380761e008059a2528028538a7f1aac2e7eb1fcf27e64327c7e439ce07dbe67387d7af2fe7cc55b347c513942
  | 8, 5 => 0xc23db30dc188a4c0bf043721be9151c1be47eddbbd803bb0bc358b80ba6412eaba5dd02cba193071ba0fad65b94a71c2b91bb9acb87c35b6b7304f88b6ad522db63c66bbb6074455b5f3d32ab521d7e2b30751c1b12b8a76b0def860b0ba412eafe6373aafb0ccd5af3dcd76af1e1cf4ae13f666ada8e087ad59fbe6ac928002ac857047ac6a2aeaac0707d9abb93d63aaf8f363a9a9ef92a90a9eb1a81cf1a1a7a52599a787170ba7325707a6c36e48a6762c30a641cd3da5e1048ba477a994a4219285a408e3d7a390573ea381d7eaa22ad984a1f93924a0580e3aa01ea3699fe86e8d9fabd1cf9f796eda9f7083209f665d639ed6f20d9ea809f79ddc4027
  | 8, 6 => 0xe905cf20e81538b7e7f270b6e7b46f4be7919837e65117a9e646e807e642a797e24d3f82e19a597ce1693461e079795bdffc3c88dfdbee33df333469ded08536dc73032bdb9cc1d4db78bcafdadfddefdaaf06cdd9d7a6ccd980a4dad92f797bd76b586dd744e4e4d6d774dfd64c5e49d5a17579d56e1b5dd553ab03d46d5c29d4029aa7d18f0176d0a04b2ccf1e1ca8ce791111cd75390eccaea0ebcbf8a2e1cb4a5d35cb10881bcaa8a944c9eba3e0c95ae30ec954b4f9c949d226c89dcc01c88e04d1c8755623c7ca2bc0c7b2b977c78ef939c6b13515c6160ec4c5bd75a7c5abd254c50d2899c4fea445c4852277c3c94e1ec3a8c66bc31a71ffc24a4dcb
  | 8, 7 => 0xff6babe3ff1600c5feb4916afe9888c1fe2600bafe1aa226fdcbb131fd6648a9fcfd74c7fcd07d12fc519ce6fc481500fbfa4a8afbd7cab9fb28c0b0fad91c3efa7fc083fa3b72c5f9eda84ff65cc7a3f52ca743f4d26aa8f4a87c20f43ab31cf406f4ecf3481209f0f93e04f0c94cbff09d6ea6f0144d17efced22eef8f5aa1ef463ff4eee682d4ee5db8d9ee18f3a5ed407379eb9a0147e9c11186e955a311
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f1b3c92fe2409462dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bc56e85b2c439c78cbe137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faa11191f4904481bd85e9baae6aa615616992b6f75c4f4d0e475dbbe84328eb013f2081f13dd5d1c136c21e2330be63352efa42271b37b02519d9378511f2fca40ebf39420c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff8080808080808080ffffffffc0c0c0c0ffffffffc0c0c0c0ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffaaaaaaaa00000000
  | 0, 1 => 0xf0f00000f0f0000ffff0000fffffff0fff0fff0fff0fff0fff0fff0fff0fffffafa00000000ffffaaaa00000000ffffffffffffffff0000000000000000ffaaffaaff00ff00ffaaffaaff00ff00fff0fff0fff0fff00000000000000000ffffffff00000000ffffffff00000000fffff0f0fffff0f0ffff0000ffff0000
  | 0, 2 => 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0aaaaaaaa00000000aaaaaaaa00000000f0f0f0f0f0f0f0f00000000000000000ccccccccccccccccccccccccccccccccccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3faaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 3 => 0xffffffff00000000fffffffffff0fff0fff0fff0ffa0ffa0ffa0ffa055555555555555555555555555555555f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc888888888888888880808080808080808080808080808080a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0a0f0a0f000f000f0a0f0a0f000f000
  | 0, 4 => 0xbfbfbfbf00000000bfbfbfbf00000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e08f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f88888888888888888888888888888888f0f0f0f0f0f0f0f08080808080808080ffffffffffffffffa0a0a0a0a0a0a0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 0, 5 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cc88cc88cc88cc88cc88cc88cc88cc88f0f0f0f0f0f0f0f0a0a0a0a000000000ffc0ffc0ffc0ffc0ff00ff00ff00ff00c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f8f8f8f8f8f8f8f88888888888888888fff0fff0ff00ff00fff0fff0ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a000ff00ff00ff00ff00ff00ff00ff00fffffcfffcfffcfffc0000000000000000cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c30f0f0f0f3f3f3f3f3f3f3f3f3f3f3f3ff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 0, 7 => 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffff0000000000000000ffffffff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5faaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ccccccccccccccccc8c8c8c8c8c8c8c8cccccccc33333333cccccccc33333333
  | 0, 8 => 0xff00ff00ff00ff00f000f000f000f000337733773377337733773377337733770f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000055005500550055fffffffffffffffff0f0f0f0f0f0f0f03333333333333333333333333333333388888888888888888080808080808080fffffafafffffafaffffaaaaffffaaaa
  | 0, 9 => 0x444444444444444444444444444444440000000000000000aaaaaaaaaaaaaaaaccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000000000005555555555555555e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0cfcfcfcfcccccccccfcfcfcfccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 0, 10 => 0xffaaffaaffaaffaacc88cc88cc88cc88c0c0c0c0c0c0c0c08080808080808080bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa00000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 0, 11 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffffffffff8888888888888888cccccccccccccccc0000000000000000a0a0a0a000000000a0a0a0a000000000555055505550555055505550555055503030303030303030303030303030303088888888cccccccc88888888cccccccc00000000000000005f5f5f5f5f5f5f5f
  | 0, 12 => 0xff88ff88ff88ff88ff88ff88ff88ff8800550055005500550055005500550055a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5faaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffffffffffffffffaaffaaffaaffaa
  | 0, 13 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffafafafaf0f0f0f0aaaaaaaa00000000ffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaa8888888888888888cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfff00ff00ff00ff00cc00cc00cc00cc00aaaaaaaa88888888aaaaaaaa88888888
  | 0, 14 => 0x55555555ffffffffff00ff00ff00ff00ff55ff55ff55ff55babababababababababababababababaaa88aa88aa88aa88aa88aa88aa88aa88f0f0f0f0f0f0f0f0f0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcafafafafafafafafafafafafafafafaf
  | 0, 15 => 0xffffffff000000000000000000000000ffccffccffccffccff88ff88ff88ff88ffffffffffffffffffaaffaa00000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc000000008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ccccccccccccccccc8888888800000000cccccccccccccccc8080808080808080
  | 1, 0 => 0x3333333333333333303030303030303000440044004400440044004400440044aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a055555555505050505555555550505050ccccccccccccccccccc0ccc0ccc0ccc0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffffffffffffffffffffffff00000000
  | 1, 1 => 0x55555555550055005555555555005500ffffffff333333333333333333333333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffafffafffafffafffafffafffafffafccccccccccccccccccccccccc0c0c0c08888888800000000888888880000000050505050505050505050505050505050ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 2 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffff0000ffff0f0fffff0000ffff0f0f88808880888088808880888088808880fafafafafafafafaaaaaaaaaaaaaaaaafcfcfcfcccccccccfcfcfcfccccccccc03030303030303030303030303030303fca8fca8fca8fca8fca8fca8fca8fca8eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xafafafafafafafafaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee55555555000000005555555500000000fff0fff000000000fff0fff000000000ffffffffffffffff000f000f000f000f88888888808080808888888880808080ffeeffeeffeeffeeffeeffeeffeeffeeffffffffc0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 4 => 0xaaaaaaaa22222222aaaaaaaa22222222aaaaaaaaaaaaaaaa8080808080808080ff00ff00ff00ff00c000c000c000c000bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbf00000000000000004444444444444444ffffffffccccccccccccccccccccccccf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 5 => 0xffffffffffffffffffaaffaaff00ff008a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8affccffccffccffccffccffccffccffccfafafafafafafafafafafafafafafafaffffffffffffffff4444444444444444c080c080c080c080c080c080c080c080cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd00000000000000003333333333333333
  | 1, 6 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ececececececececa0a0a0a0a0a0a0a0ccccccccc0c0c0c0c0c0c0c0c0c0c0c055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaafafafaf0f0f0f0fafafafaf0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbb00000000bbbbbbbb00000000
  | 1, 7 => 0xffffffffffffffffcc88cc88cc88cc8811111111111111115555555555555555ffffffffffffffff5555555500000000ff50ff50ff50ff50ff50ff50ff50ff50c0c0c0c000000000c0c0c0c000000000aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffffcfcfcfc00000000fcfcfcfc00000000
  | 1, 8 => 0x33333333000000003333333300000000ffffffffffffffffbbbbbbbbbbbbbbbbbbbbbbbb33333333bbbbbbbb33333333ffffffff00000000aaaaaaaa0000000040404040404040404040404040404040fffffffffffffffff0a0f0a0f0a0f0a000000000000000007777777777777777c8c8c8c8c8c8c8c88888888888888888
  | 1, 9 => 0xff00ff00ff00ff00ff33ff33ff33ff33f0f0f0f0f000f000f0f0f0f0f000f000ffff0000ffff3333ffff0000ffff3333fcfcfcfcfcfcfcfcccccccccccccccccafafafaf00000000afafafaf00000000ffffc0c0ffffc0c0ffff0000ffff000000770077007700770077007700770077ffffffff33333333ffffffff33333333
  | 1, 10 => 0xffffffffffaaffaaffffffffffaaffaaffaaffaa00000000ffaaffaa00000000aaafaaafaaafaaafaaafaaafaaafaaafb3b3b3b3b3b3b3b3b3b3b3b3b3b3b3b30f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffffffffffffffffaaaaaaaaffffffffff00ff00ffffffffff00ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 1, 11 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a005050505050505055555555555555555000000000f0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa8888888837373737373737373737373737373737aaaaaaaaaa00aa00aaaaaaaaaa00aa00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 1, 12 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c32323232323232323232323232323232aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae0f0f0f0f0f0f0f0f0000000000000000ffffffffffffffff5050505050505050ff44ff44ff44ff44ff44ff44ff44ff440055005500ff00ff0055005500ff00ffffffffffc0c0c0c0ffffffff00000000
  | 1, 13 => 0xaaaaaaaafafafafaaaaaaaaafafafafaffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffbbffbbffbbffbbffbbffbbffbbffbbccccccccc8c8c8c8ccccccccc8c8c8c8a0a0a0a080808080a0a0a0a080808080ccccccccccc0ccc0ccccccccccc0ccc0ffffffffffffffffafafafafafafafafcccccccccfcfcfcfcccccccccfcfcfcf
  | 1, 14 => 0xffff0000ffffffffffff0000ffff0000cccccccccccccccccfcfcfcfcfcfcfcffcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0cccccccccccccccccc88cc88cc88cc8855445544554455445544554455445544555555555555555550505050505050500000000000000000fff0fff0fff0fff0
  | 1, 15 => 0xffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffffffffeeeeeeeeeeeeeeeecc88cc88cc00cc00cc88cc88cc00cc00c0c0c0c0c0c0c0c0000000000000000000000000000000005050505050505050bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 2, 0 => 0xffffffffffffffff0055005500550055aaaaaaaa80808080aaaaaaaa80808080ffffffffffffffffff88ff88ff88ff88ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffa0ffa0ffa0ffa0aa80aa80aa80aa80aa80aa80aa80aa80a0a0a0a0a0a0a0a08080808080808080
  | 2, 1 => 0x55555555444444445555555544444444cfcfcfcfcfcfcfcfccccccccccccccccaabbaabbaabbaabbaabbaabbaabbaabbfffffffffffffffffafafafafafafafaff55ff55ff00ff00ff55ff55ff00ff00333333333f3f3f3f333333333f3f3f3fff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000
  | 2, 2 => 0xf080f080f080f080f080f080f080f0805454545454545454545454545454545400000000000000000f0f0f0f0f0f0f0f00ff00ff00ff00ff00cc00cc00cc00ccffccffccffccffccaa88aa88aa88aa88ff80ff80ff80ff80ff80ff80ff80ff8033333333333333333f3f3f3f3f3f3f3fffffffffff00ff00ffaaffaaff00ff00
  | 2, 3 => 0xaaaaaaaaaaaaaaaaafafafafafafafafababababababababababababababababf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c000500050005000500050005000500050a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a200000000333333330000000033333333aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333337777777777777777
  | 2, 4 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0333f333f333f333f333f333f333f333f33303330333033303330333033303330fffafffafffafffafffafffafffafffafffcfffcfffcfffcfffcfffcfffcfffccc80cc80cc80cc80cc80cc80cc80cc8000000000333333333333333333333333
  | 2, 5 => 0x33333333303030303333333330303030ffaaffaacc88cc88ffaaffaacc88cc88ffffffffffffffff333333333333333333333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0005f005f005f005f005f005f005f005fcccfcccfcccfcccfcccfcccfcccfcccf
  | 2, 6 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000000000cccccccc00000000ccccccccff33ff33ff33ff33ff33ff33ff33ff3300ff00ff00ff00ff00f000f000f000f0000f000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0faaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 7 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea0000000000000000ffffffff00000000ffccffccff00ff00ffccffccff00ff00ffffffffffffffffff00ff00ff00ff00ffffffffeeeeeeeeffffffffeeeeeeee0000000000000000ccccccccccccccccffffffffffffffffcccccccc00000000cccccccccc00cc00cccccccccc00cc00
  | 2, 8 => 0xfefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000000000000f0f0f0f0f0f0f0f0ffffffffccccccccffffffff00000000
  | 2, 9 => 0xffffffffaaaaaaaaffffffffaaaaaaaafffffffffffffffffcfcfcfcfcfcfcfcfffffffffafafafafffffffffafafafa0033003300330033003300330033003300000000ffffffff0000000000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505
  | 2, 10 => 0xfffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000cccccccccccccccccccccccc000000001111111111111111111111111111111100000000f0f0f0f000000000f0f0f0f0ffffffffffffffffffccffccffccffcc0000000000ff00ff0000000000ff00ff
  | 2, 11 => 0xffffffffffffffffffffffffccccccccfffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x34100303831400090202c0e0a50002410030381940a040180802006
  | 6, 0, 0 => 0x2410030387418c050200c04010b031c00090200c381b06300012040181c340a60281006020380018e000481006070c829800090200c2e11063000120407060280c60002408030385c18c000481006070b029800090200c0e060ab0001a0801808280c60002408030984818c0004820061008831800090181c200f06300012040702c0e0c6
  | 6, 0, 1 => 0x481006020081c00e0004810060709031800090200c561206300012040181c540c60002408291401c18c000200c040713831800090200c4c1b06300012080181c2c0c60002408030389418c0004810060712029800090200c0e2306300012040181c441560001006210a04018c0004810060710031800040181c241f06300012040f00c0e0c6
  | 6, 0, 2 => 0x240807090d818c00048100607080d5800090200c04101a30001204018cc200c6000240803080c818c0004810063108031800090200c203006300012080181c480c6000240803178b818c0004810060716831800040181c201f053000120401848220c600024082c0100420c000200c042708831800090400c0e1a06300012080181c320c6
  | 6, 0, 3 => 0x4900100303831800090200c0e1d0530001208018040e106000240803038fc18c000481016020a029800040180828101f30007a090200c0e1260002408030a04078c0004810061008829800090200c0e3b06300012040181c740a60002408031c84818c000200c043808031800080181c201f0630001204018dc0e0c6
  | 7, 0, 0 => 0x481006020081c2c0c80002408030a1308a0c700024080301050960c700024080e01840220c7000f412040185038107000240803250408a0c7000f41204018080e497000100407080d83e0c70002408020a1206c0c7000240803038688a0c70001004470a0403e0c7000240803010508c0c7000240803038648a0c700024080301050880c700024080321840841570002408030104c820c7
  | 7, 0, 1 => 0x2408020a1706c0c70002408030101c240c700024080301050b60c700024080301064b40c700024080301050b20c700024080301050b00c700024080301050ae0c70002408030101cac0c7000f4120401808aa42700024080301050a80c700024080301050a60c700148080328940200c70001408030101c2c0c70001006020a13c3e0c70002408030101c9c0c700024080301134200c7
  | 7, 0, 2 => 0x1006020a1943e0c700024080301050c80c7000240803218502c1570002408030a070320c7000f4080301050321f70002408030a18c8a0c70002410030a01c200c7000100602038583e0c70002408030a1888a0c70002408030a040c20c700024086001808840c7000240803010b80e0c7000f4120401850484570002408030101cbe0c700024082c0101c200c700024080301050bc5d7
  | 7, 0, 3 => 0xf408030101c201f7000f412040180828487000100602121083e0c7000240803011b0d65d7000240814249146c0c7000240803011a8480c70001006140e9143e0c700024081434870200c70002408030a1a08a0c7000f412043380c0414700024080301050360c70001006070807c1815700024080301108cc0c7000240803249088a0c7000240803010507e0c700024080317850480c7
  | 7, 0, 4 => 0x2408020a1a43a0c7000240803011d0840c70001006020a1543e0c70002408033981c200c7000240803011c8840c70002408030a0948a0c7000100414120d83e0c70002408033881c920c70002408030a0e88a0c70002408030104c480c7000240803351c08a0c700024080335040de0c70002408030a040dc0c700024080301050da0c7000240803010503a0a70002408030e01c200c7
  | 7, 0, 5 => 0x148080328850920c700024080301004205d700024087d01808280c700024080e05808280c700024080303840240c70001006020a1c03e0c7001f008033d8408a0c7000240803038908a0c70002408020a1c86c0c700024080301050f40c700024080301050f20c700024800801808280c700024080301050f00c700024080301050ee0c700024087601808280c7000240803011d4b40c7
  | 7, 0, 6 => 0x24080301090b40c700024080301040840a7000240803098408a0c7000240867018080e0c700024080341050200c70001006020a1303e0c7000100610211143e0c70001050030a1143e0c700024080321850321570002406020a0401e0c7000240803350408a0c7000100602038683e0c70002408030a2048a0c7000100602038643e0c700200080301040847f700024087e01808280c7
  | 7, 0, 7 => 0x100671038403e0c700024082801808560c70002408030a1388a0c7000240803010410e0c700024080234840840c7000240803010510c0c70002408032181c201570002408030104d0a0c7000f41204018082866700024080301051080c70002408030101c900c700024080e0181c3a0c70002408030120c200c7000f412040185092457000102810228d83e0c7000240803179b0200c7
  | 7, 0, 8 => 0x240803010511e0c70002408030a0488a0c70002408020a2246c0c7000240802158406c0c7000240803010411c0c700024080346840b40c700024080301074220c700024088c01808280c70002408030122c200c700024080317850920c70002408020a2286c0c700024080301224840c70002408030a070480c7001f00803011ec920c7000f4080301050481f700024080301220740c7
  | 7, 0, 9 => 0x24080303841240c7000240803010c4200c7000240803010502c0a7000100414248d83e0c7000240803011403a0c70002408030104c920c700024080348808280c700024080328840220c70001006140b1143e0c7000100602249083e0c70002408030101d200c70002408030a0b88a0c70002408030a17c8a0c7000f412040180828747000240803011a8920c7000f412040180828727
  | 7, 0, 10 => 0xf408030a0408a1f70002408030125c840c7000252c0301050200c7000240803039248a0c70002408020a0006c0c7000240803012212a0c7000f41204018089c4270002408020a1a42c0c700024080301250840c700024080301000840c7000240803010e4200c7000240803010502e0c70002408034981c200c7000240803081688a0c7000240860018080e0c7000240803011d4840c7
  | 7, 0, 11 => 0x24080b01808840c7000f412040180856107000240802080446c0c700024080301140900c700024080321850481570002408032a9088a0c700010062f0a0403e0c70002408020a1786c0c70002408030081c20157000100602038903e0c700024082801808220c700024080301050ca0c700024080301260200c70002408020e9086c0c700024080301178840c70002408030101ccc0c7
  | 7, 0, 12 => 0x24080e0181c2c0c70001006140c9143e0c700024080301050aa0c7000100602098403e0c700024080301274840c7000240803381088a0c700024089c0181c200c700024082801808a00c700024080301050209b700024080301141340c7000240899018085c0c700024080301124b40c7000100602350403e0c7000f4120401808288970002408030101ce80c70002408030101ce40c7
  | 7, 0, 13 => 0x2408020a1a4320c700024080301058220c70002408030a27c8a0c700024080301050e00c7000241003010503a0c700024080301278360c7000240828018089a0c7000240867018508a0c70020008030101c207f70002408022384c200c70002408020a2746c0c700024080301050320a7000240814381146c0c7000240802280406c0c70002408030a070920c7000f4080301050921f7
  | 7, 0, 14 => 0x2408030129c840c70001006020a0483e0c7000f41204018083a4270002408030101d4c0c70002408030101c200a700024080203a94200c7000f412040700c0e10700024081e01808280c70002408030101d480c700024080301051460c7000240803510c4200c7000f412040180828007000100607081143e0c70002408030a1208a0c700024080301284840c700024080301051400c7
  | 7, 0, 15 => 0x24080301051560c7000f41204018082011700024080301214840c7000240803011402c0c70002408023481c200c7000f41204010503a3670002408030101d540c700024080301050400c7000240803012a4200c7000f4120401808285e7000240803218510a15700024080301050980c70001006020a0b83e0c70001006020a17c3e0c7000240803080441815700024080301041505d7
  | 7, 1, 0 => 0x2408030a2cc8a0c7000240803350748a0c70002408030a2c88a0c7000f412040580c041470002408030106c840c700024080336070205d7000240803012c4840c70002408020a2146c0c7000240803012c0840c7000100602081683e0c70002408af01808280c7000240803012203a0c70002408030101d120c70002408030a2b88a0c70002408ad01870200c700024080356284280c7
  | 7, 1, 1 => 0x2408035b850200c7000f4120401808289d700024100301040840c70002408020a06c6c0c7000f4120401850e045700024080e0181c340c700024080e0181c200a70002408020b1086c0c7000f4120401808a01070001006140e0403e0c700024080e0181c320c7000240803010516c0c7000240803012d4200c7000240860018508a0c7000100602039243e0c700024080301051680c7
  | 7, 1, 2 => 0x24080301068220c7000140803012ec200c70002408030101d280c700024080301064220c70001006020a2e83e0c70002408030a114cc0c70001006020a041727f700024080301290220c70002408030101c000c700024080301050441570001006022a9083e0c7000f412041400c044270000012040181c240c600014080328850200c70002408035c01c200c7000240803011b03a5d7
  | 7, 1, 3 => 0x24080301051820c700024080301050480a7000240802038746c0c700024080301051800c70002408030101cbc0c700024080301050460c7000240802238503a0c7000240803011a8e00c7000240803010517e0c7000f412040180942147000100614121143e0c7000f412040104084367000240803010517c0c7000f41204018080e4e7000240803010517a0c70002408bc01808280c7
  | 7, 1, 4 => 0x24080313050920c7000f41204018082885700024080338840220c70002408020a1a4480c70002408030101c0c0c7000240803010518a0c7000240828019a88a0c70002408033501c200c700024080301310840c70002408030a1d08a0c70002408030a1c88a0c70002408030101d860c700024080301140320c7000240828019440e0c700024080301308280c7000240803010504a0c7
  | 7, 1, 5 => 0x259a0301050200c70002408036601c200c70002408030a32c8a0c7000240803352b88a0c70002594030101c200c700024086a081146c0c700024080301051920c700024080317850200c70002408020a3106c0c7003200803010418e0c700024080301088840c700024080b018080e0c700010ce03010503e0c7000241003010502c0c7000240851038406c0c7000240803010518c0c7
  | 7, 1, 6 => 0x2408d001808840c7000f41204010502c36700024080301154b40c700024082914008280c700344120468008280c70020008030a0408a7f70002408cf01050200c70002408020c9086c0c70002408033881d020c70001006430a0403e157000f4120401808281b70002408030101d3a0c70002408036701c200c70002408020a0886c0c7000f41204018082c427000240803039c08a0c7
  | 7, 1, 7 => 0x24080301051a80c70002408030a2288a0c70002408030a041a60c70481006020a01c000c8000240803012840e0c70002408030a01c240c7000240803038741815700024080223840840c7000100602319083e0c700024080317850d00c70002408030a070d60c70002408030a0408a0a700024080301050540c7000240803012202c0c700348080301051880c70002408030104c200c7
  | 7, 1, 8 => 0x2408030a2248a0c7000240803038408a0c700024080301041b40c7000240803158408a0c70002408d601808840c70002408030113c840c700024080301364840c70002408036c050200c70035c08d601808280c7000f41204018080e1d7000140803010502c0c7000100414318d83e0c7000240814348408a0c700024080301051aa0c7000240803350588a0c700024080e0181c480c7
  | 7, 1, 9 => 0x100614249143e0c7000f412040180828c4700024080301051b80c700024100301050320c7000f41204019440e10700024080301051b60c7000240803011b02c5d700024080301090220c700024080301050240c70002408030101d0a0c70002408020a13c6c0c70002408030105c840c7000f41204018091010700024080303840b40c700024080301050ac0c700010c003010503e0c7
  | 7, 1, 10 => 0x24080301051be0c7000240802038586c0c700024080301140480c7000240802238502c0c70002408290181c200c700024080301040b40c7000f412040180832427000f4120401808282270002408030101c360c70002408030101d620c700024080301051bc0c7001f00803179ec200c70001006020a1983e0c70001006510a041ba0c7000f41204019a82045700024080e0184c200c7
  | 7, 1, 11 => 0x24080301220200a7000f412041400c040770002408e201808280c700024080301220320c70002408030a070200c700024080301051c20c70038008030101c200c7000f41204018509c4570002408030e9088a0c7000240803010ac920c702824080301004200c800024080321850240c7000f4120401050323670002408030a2508a0c70002410030101c200c70002408030a0008a0c7
  | 7, 1, 12 => 0x24080301041cc0c70002408030a3948a0c700024080308044b40c700024080301051740c70002408030384018e47000f412040101c20367000240802121086c0c7000240803080448a0c7000240803350648a0c7000f4080301050c61f7000240803011ac840c700024080301051c60c70002408140e9146c0c70002408030a1788a0c7000001204018c4200c6000f412046800c04147
  | 7, 1, 13 => 0x240803280408a0c700200080301051880c700024080301060280c7000240803013a0200c7000240803011c0840c70002408030101d880c7000240803011b0325d7000140803011ec200c700024080b018508a0c70002408020a1546c0c7000f412046b00c04147000f4120401808284f7000f412040180828d970002408030a041ce0c70002408020a1ac6c0c70002408033881c3a0c7
  | 7, 1, 14 => 0x240803013b8280c700024080301130840c70002408ed01808280c7000240803013b0200c7000f41204018080e16700024080223850320c7000240828019088a0c700024080317851d60c70002408020a1c06c0c70001006020a0403e0a7000240803013a8200c70002408030101c440c700024080303858181570002408030a2748a0c700024080e0181c920c70002408030a3a48a0c7
  | 7, 1, 15 => 0x24100301050480c7000240803508508a0c70002408020a1306c0c700024080301051e40c7000240810211146c0c700024080301051e20c7000240803510408a0c70001006020a2243e0c70002408f001808281070001006020a3bc3e0c7000100602158403e0c700024080301124220c7000240802038686c0c7000240802038646c0c7000100414348403e0c7000240803010505a0c7
  | 7, 2, 0 => 0x2408030118c840c70002408030a2148a0c7000240871038406c0c7000f4120401808286b7000240803013d8200c700024080301140920c70002408030a0c4200c7000f412040180848427000240828019c40e0c70002408022381c200c70001006020398c3e0c7000f41204018503a4570002408030384018f570002408037a01c200c700024080301051e60c70002408d0018080e0c7
  | 7, 2, 1 => 0x240803011a83a0c700024080301051640c70002408030a2c48a0c7000240803013e0840c70001006020a2503e0c70002408020a18c6c0c7003dc06020a0403e0c70001006020a0003e0c700024080301220480c70000012040181c200a6000f412040180828557000f4120401050483670002408d6018080e0c70002408030101c9e0c7000240803178503a0c70002408030101db20c7
  | 7, 2, 2 => 0x2408030104c3a0c7000f4120401808287070002408030386818157000240803350908a0c70002408030386418157000240802249086c0c70002408030100420fa7000f40803010509c1f70001006020e9083e0c700148080328840840c700024080301051f20c7000240803011a0840c700148082801944280c70002408030a06c8a0c7000101c03038403e0c70002408030b1088a0c7
  | 7, 2, 3 => 0x2408033881c2c0c70001006020a3f83e0c7000f41204018080e1a7000100602080443e0c700024080301051fa0c7000f41204018080e197000240803010e8840c7000240803013f0360c70001004140e8d83e0c700024080313050200c70014808510a0406c0c70002410030a0408a0c70002408020a1a06c0c70001006020a1783e0c700024080301051f60c70002408140b1146c0c7
  | 7, 2, 4 => 0x24090201808280c7000f412040a0408a3670002408030101e020c700024080301318840c70002408030a1e88a0c70002408030a00420157000101603010503e0c7000240803038748a0c700024080301314840c7000240803011b0360c7000f4120401808284c7000240803011b0485d7000f412040184084457000f412041400c284570002408030a072000c70002408ff01808280c7
  | 7, 2, 5 => 0xf41204019c40e10700024080223850480c700024090901050200c700024080301052100c70002408030101cd60c7000240803440408a0c7000100614381143e0c7000240803010520e0c7000100602280403e0c70002408030101e0c0c700024080317840840c7000240828018bc280c700024090501808280c7001f0082801808f60c70002408020a1a4d60c70041008030a042060c7
  | 7, 2, 6 => 0xf412040180828637000240803870408a0c7000240803010521a0c70002408032184c20157000105003011083e0c7000240803012785c0c700024080386050240c70002408030a3108a0c700024082801808d40c700024082f0a0406c0c700024090b01808280c70002408030101caa0c7001f008023d8406c0c700024080301042140c700024080301204840c7000240802038906c0c7
  | 7, 2, 7 => 0xf41204018502c45700024080301042220c70002408030101ce00c7000100602508503e0c7000f412040180892427000100410210d83e0c700024091001808280c7000240803011a95c0c70002408030a01c200a70002408030c9088a0c7000240803010521e0c7000240802350406c0c70002408030a0888a0c700024082801808260c700024080301074b40c70002408020a2046c0c7
  | 7, 2, 8 => 0x2408280181c8a0c70002408030a0422a1570001006020a1643e0c700024080301138840c70002408030a0703a0c7000f40803010503a1f7001f01204018085c0c7000f4a40401944281070002408020a042280c700024080301350840c7000f4120401808286870002408140c9146c0c700024080301052260c7000240802098406c0c7000240912018080e0c7000240803360408a5d7
  | 7, 2, 9 => 0x2408470a0408a0c7000100614319143e0c700024080301048840c70002408032881c920c70002408030145c280c7000240803010522c0c70002408033881c340c7000f4120401808283a7000240803178502c0c700024088c018508a0c70002408033881c320c700024080301220920c70002408030101c980c70002408d0018508a0c700024080303924240c700024080301051480c7
  | 7, 2, 10 => 0x24080301051de0c70001006020a06c3e0c70002408020a0486c0c70001006020b1083e0c70002408030146c840c7000240802238510a0c70001006023d842340c700024080301051540c7000240803011a82c0c70002408030389018157000240803351248a0c7000240803010b8840c70002408030117c840c700024080301052320c7000240807081146c0c700024080301052300c7
  | 7, 2, 11 => 0x240803010523e0c70002006020a0403e0c70001004140b0d83e0c7000240803010dc280c7000f41204018bc2810700024082801808b40c7000240803010523c0c7000f4f80401808f6107000f41204018080e2470002408030104c2c0c70002408038e850200c700024080301052380c70002408d6018508a0c7001f0120401870200c70002408030a13c8a0c70002408030a3648a0c7
  | 7, 2, 12 => 0x2408030101cd00c7000240803038588a0c70002409220181c200c70001408032881c200c700024080301052420c70002408030e040840c7000f4080301040841f700024080301050740a700024082801850380c7000f4082801808281f7000f4120401808d4107000240802081686c0c700024080301042400c7000f4120401808288170002408030101cc60c700024080356050240c7
  | 7, 2, 13 => 0x100602440403e0c70002408039381c200c700024080393050200c7000240803218503a157000240803010424a0c70002408140e0406c0c7000f408020a0406c1f700024080301042480c700024080301050760c7000240802039246c0c700024092301a84280c7000f41204018503245700024080301050ea0c7000100602038743e0c70014808032881c200c7000f412040180826107
  | 7, 2, 14 => 0x1006020a0883e0c700024080395850200c700024080301040220c70002408030a1ac8a0c7000240803011a8320c7000240803010e4920c700024080301058b40c700010066a081143e0c7000f412040181c2045700024092a01808280c7000240803121088a0c70002408022a9086c0c700024080301052520c700024080317850320c7000240803014a0200c70002408030101c740c7
  | 7, 2, 15 => 0x2408030104c320c70002409320181c200c700024080301052620c70002408031781c200c70002408030a04260e47000240803010425e0c700024080301051ca0c7000f4120401808282e70002408030a1548a0c700024092e01808280c7000240814121146c0c70001006020c9083e0c7000240803010425b2c7000f4120401808281270000012080181c200c600024080301051860c7
  | 7, 3, 0 => 0x24080301120840c700024080301051d20c70001050030101c3e0c700024080e0181c740c700024080301140200c7000f4120401808205a700024080303842060c700024086701808840c70002408030101d020c70002408ed01808840c70002408033881c480c700024080303842660c70001004140c8d83e0c7000100602360403e5d70002408030a0702c0c7000f40803010502c1f7
  | 7, 3, 1 => 0x2408020a042680c700011a003010503e0c7
  | 8, 0, 0 => 0x481006029b850200c8048101c030a01c200c80481006020a0426c0c8048126a0301040840c800024080301284280c70481006020a154200c8000240802081086c0c71e824080301050320c800024080301288200c70481006ac0a0408a0c80481006710101c200c86881006020a0403e0c800024082801808840c73e0240803010503a0c80481006020a09018158048100414081146c0c8
  | 8, 0, 1 => 0x481006020a4e8200c81e82408030101c200c804810500301284280c829010060228850200c80481006024f040840c80481006020a4e4200c80481006020a1c0200c804810500301278280c80481006020a0588a0c868824080301051b20c804812440301050200c80481006020a4e0200c80200c04140807c185d8400240803010502c0c8000f4120401808281d70481006020a074840c8
  | 8, 0, 2 => 0x24080301050360c700024080301058840c71ea00120401808281080481006020a040980c800024080301051620c70481006ac01050920c840024080301050e40c80481050030a0408a0c8048127803010503a0c80481006140811418158048100602084b4840c804810049e0a0406c0c804810072701050200c8022b406020a0403e0c89d824080301050200c80481006020a040220c8
  | 8, 0, 3 => 0xf412040180820427000f412041400c04147048101c0321850200c804810500301050840c804812640301050200c804810060217850200c8048127a0301050200c83e02408020a0406c0c804810060236050d60c800024100301050200c70002408020a0586c0c70481006020a140200c81e824080301050204583e024080301040840c80481006020a041ba0c83e024082801808280c8
  | 8, 0, 4 => 0x3e0240803010502c0c80002408032881c200c704812780301040840c800024080301220200c70481006020a0648a0c804810060224840840c804810500301050920c840024080301050320c8000f412040105020367048100414081086c0c804810060251050200c8048101c0301050740c80002408030101c3a0c78202408030a0408a0c804810067101050480c80481006020a042660c8
  | 8, 0, 5 => 0x4810c00301050920c80481006020a042340c8048100602038408a0c800024080301064840c70481006027e050200c800024080301050440c70481006029f850200c80200d58020a0403e0c84002408030101c200c81e824080301050480c8000240803350408a0c71e8240803012782810800024080301051880c7048100414248406c0c80481006020a004200c81e8267c040180828108
  | 8, 0, 6 => 0x1e824080301050204281e82408030150428108000240802038406c0c7048127803010502c0c80001006020a18c3e0c70002408d001808280c7000240828018080e0c7a0024080301050200c8290240803010503a0c81e9f0120401808281080002408020a0646c0c70481006710a0408a0c8000240803011b0205d70481006430104c200c8000f4120401808281670481006020a058840c8
  | 8, 0, 7 => 0x4810067101050920c80481006020a220200c829024080301050900c80481006024f01c200c83e024080301050320c81e8240803010509210804811320301050200c80481006020a070200c80002408d601808280c7000240803010509e0c70481006020a01c3a0c804812462801808280c81e82408030a0408a0c8020a006020a0403e0c80481006020a0422a0c80200c04140807c18158
  | 8, 0, 8 => 0x481006020a064840c83e02408030101c200c80002408030101c2c0c740024080301050480c8a2024080301050200c829024080301040840c80481006020a041720c829024082801808280c804810066a0a0408a0c804810060203aec200c80481050d601808280c8a1824080301050200c80481006510a01c200c869024080301050920c804810060239850200c8048100602a1050200c8
  | 8, 0, 9 => 0x2408030a0748a0c70481006023d840840c804810500301050f60c80002408030384018157048100602081083e0c8048105003010503e0c804810060236050205d804810061408114de0c80481006020a0b8200c80481006020a17c200c804810070c01050200c82902408020a0406c0c804810074501050200c80481006020a040240c80481006020a0908a0c8000f412040180828197
  | 8, 0, 10 => 0xa5024080301050200c8048100414038406c0c80002408020a0906c0c7048101c03010503a0c8a4824080301050200c80481006020a042900c80481004143d8406c0c804812780301050320c804810074701050200c8048100643010503a0c8000f41204018080e107048100414080d83e0c804810060203840840c800024080301090840c7048105003010500e0c8048128c0301050200c8
  | 8, 0, 11 => 0x240803081088a0c70481006020a01c2c0c8000240828018508a0c71e948120401808281080002408030101c340c70002408030101c320c70481006022a840840c80481006020384018fa800024080301050e00c70481278030101c200c84002408030a0408a0c80200ce2020a0403e0c8290240803010502c0c8048100643010502015804810060203924200c800024080301050aa0c7
  | 8, 0, 12 => 0x481006020a1248a0c81e824080301050f61080481086020a0406c0c840024080301050920c8048101c0301040840c81e824080301050201f80481006140384018158000240814081146c0c704810069301050200c804810064301040840c804810500321808280c80481006020a041240c83e024080301050480c81e81006020a0403e0c80481006020a041500c800024080301050980c7
  | 8, 0, 13 => 0x4812780301050480c80481006020a042980c80002408030a0588a0c7048100602360503a0c800024080301124840c704810060208108187f80481006140811418e4829024080301050320c800024080301050c60c704810069e0a0408a0c80200c04140807c194b804810066c0a070200c81e8240803010500e108000f4120401808282470481006020a090840c80002408033881c200c7
  | 8, 0, 14 => 0x4810c00301050200c882024080301050200c8048100614081088a0c80481006024f050920c8688240803010503a0c80481006020a01c340c80481006020a01c320c8048101c03010502c0c8048100602081098e0c82902408030101c200c8048100643010502c0c80002408020a1246c0c70001006020a0743e0c70282408030101c200c83e02408030a0408a0c800148080328850200c7
  | 8, 0, 15 => 0x481006020a040cc0c81e824080e0180828108048100614248408a0c800024080317850200c7001f00803011ec200c70002408030101c480c76b824080301050200c80200c0414081143e0c81e824080301052741081e824080321808281080481006023d81c200c84001006020a0403e0c83e0240803011b0200c8a6824080301050200c8048100602038403e0c8000f412040185020457
  | 8, 1, 0 => 0x100414080d83e0c70481006020a124360c80002408030a0648a0c70002408030104c200c704810046c0a0406c0c8000100602081083e0c7048115a03010503a0c8000105003010503e0c7000240803011a8200c704810060236040840c8048105003011b0280c804810074e01050200c80481278030a0408a0c80481006710a01c200c83e024080301050920c80481006020a074185d8
  | 8, 1, 1 => 0x24080301050240c7a7824080301040840c8a7824082801808280c80481006430101c200c829024080301140200c80200c049e0a0403e0c8000240803038408a0c704811322801808280c8048101c0301050200a829024080301050480c8048101c0301050320c869024080301050200c868824080301040840c804810064301050320c8000f4120401808284970481006020a124840c8
  | 8, 1, 2 => 0x48105003010505c0c80481006020a125880c800024080301040b40c73e01006020a1ec200c80481006020a01c480c8048115a0301040840c83e01006020a0403e0c8a782408020a0406c0c80001006020a0583e0c7048101c030101c200c80481006020a042a00c8048100602360502c0c8000240803010505c0c700024080301050be0c704810060208108185d804810060203840220c8
  | 8, 1, 3 => 0x64024080301050200c80200c04140807ea40c80481006020a04c200c80481004510a0406c0c82902408030a0408a0c80002408030a070200c7000f4080301050201f704812a20301050200c80200c0414081083e0c80002408030101c920c704810060235050200c81e8240803011b02810804810060203840187f8688240803010502c0c804810060228840840c804810500301144280c8
  | 8, 1, 4 => 0x48100614038408a0c80002408030a0908a0c704810068d01050200c8048115a03010502c0c8024f006020a0403e0c80481006143d8408a0c8048100614081143e0c81eb441204018082810804810067101051020c800024080301154840c70481006020a058185d80200c0414248403e0c804810060267050200c80481006020a1c08a0c80481006020a040de0c804810060266050200c8
  | 8, 1, 5 => 0x1e82408ad0180828108048115a0301050e80c80481006ac01040840c804810500356008280c804810046c0a1a4200c8048101c0301050480c829024080301050920c80481006029f81c200c80001006020a0643e0c7048100614084c08a0c81ed3c120401808281080481006020a0741815804810064301050480c80481006020a250200c804810060236050320c80481006020081c200c8
  | 8, 1, 6 => 0x68a00080301050200c80481006020a064185d8048100614380408a0c86882408030101c200c80481006020a01c920c800024080321850201570481006020a1ec920c81e824080301144281080481158020a0406c0c80481006020a042a60c80481006020a1243e0c8000100602038403e0c70481006020a040b40c868824080301050320c80481006023601c200c800024086701808280c7
  | 8, 1, 7 => 0x481006020a0425a0c8048115a030101c200c804810060250850200c82901006020a0403e0c800024086001808280c704810060203840185d8a782408030101c200c8048101c030a0408a0c804810500301040840c8048100643010510a0c8048115a0301050320c804810060208108181580481006020a154840c8048126a0301050200c80481006430a0408a0c804810520301050200c8
  | 8, 1, 8 => 0x200c0414038403e0c80001006020a0903e0c7048100602350408a0c80481006020a550200c804810061408116060c804810060236050480c804810064301050920c80481006022881c200c81e8240803560082810804810c02801808280c804810060208108192c800024080301050cc0c70481264030a0408a0c80002408030a1248a0c7048100671010503a0c804810061408114187f8
  | 8, 1, 9 => 0x1e82408280180828108048101c0301220200c80481006020a042a40c83e024080301050d00c868824080301050480c81e8240803010503a0c8048100602a0850200c80481006020a040360c804810500301050cc0c80481006020a124980c804812ac0301050200c80481006020a05818158048100602aa850200c86b824082801808280c8048101c0301050920c8048128c030101c200c8
  | 8, 1, 10 => 0x3e024080317850200c80200c86020a0403e0c800024080301050200a7048115a0301050480c80481006ac0101c200c80481006ac010ac200c804810e2020a0406c0c8000100614081143e0c704810066c0a0408a0c8ab824080301050200c80481006020a090185d800200080301050207f704810067101040840c80200c04140807e6c0c804810500338808280c80481006f401050200c8
  | 8, 1, 11 => 0x481050030101c200c80001006020a1243e0c70481006020384018158400240803010503a0c804810061408114185d804810060236050920c8a782408030a0408a0c8048100671010502c0c800024080301051120c70481006027e050920c8000240803010ac200c70481006020a064181581e824080301040840c804810860223850200c86882408030a0408a0c80203806020a0403e0c8
  | 8, 1, 12 => 0x24080301050bc0c704810068d01040840c8000f4120401808284e700024080301074840c71e8240803010502c0c800024080e0181c200c70481006510a0408a0c802824080301050200c81e8240803388082810800024080301051280c700024080301050000c768824080301050920c864024080301040840c8048115a030a0408a0c80481006020a0748a0c804812460301050200c8
  | 8, 1, 13 => 0xac824080301050200c804810067101050320c80481006020a124240c8048100602081088a0c8048105003010508a0c80200c046c0a0403e0c800024080b01808280c70481006020a0ac200c8048115a0301050920c840024080301040840c840024082801808280c800024080301040220c7a7824080301050920c8048115a03011b0200c80002408020a0746c0c7ac024080301050200c8
  | 8, 1, 14 => 0x240803010513a0c70481006020a042600c804810060228850920c80002408030a1c08a0c700024080301140200c74002408020a0406c0c804810060208108b40c804810070c01050920c8
  | 9, 0, 0 => 0x4810067101050200c804810500301050200c80481006020a040181580481006ac01050200c804810060228850200c8048115a0301050200c80481006020a040185d8a7824080301050200c868824080301050200c80001006020a0403e0c704810060236050200c800024080301050920c70481006020a040187f8048101c0301050200c804810064301050200c80002408030a0408a0c7
  | 9, 0, 1 => 0x2408030101c200c700024080301050320c704812780301050200c80481006020a124200c8000f4120401808281070481006020a040840c83e024080301050200c8000240803010502c0c70481006024f050200c80002408020a0406c0c700024080301040840c700024082801808280c70481006020a0408a0c840024080301050200c8000240803010503a0c71e824080301050200c8
  | 9, 0, 2 => 0x481006020a01c200c800024080301050480c70481006020a1ec200c80481006020a0403e0c829024080301050200c8
  | 10, 0, 0 => 0x24080301050200c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0xf000000000003fffffffffff80000000000000001e3ffc0000003fffffff000000000fe001fffe00000000007fffffe00000000000000ffff0003fffc00ffc00007e007e07e007fc1f801e0781fffffffffffc0003c00000000000ffffffffffffc7181cd00000000000
  | 0, 1 => 0xfff000003ffffffffc000000ffff8007e007e07fffffc1ffffe07ffff8e000000038e3039a00000000001fffffffffe000000000000000000e380000000ffff0e6bfffc00ffc00007e007e00000000000000000003ffc0000003fffffff00000000000001fffff8000000007fffffe0000
  | 0, 2 => 0xfc00fc0fc000f83f003c0f03c71c000000071c6073400000000000003f003f00000000000000000001f8007e007807e1e0e01f80781e7ffc003f003c0000f000000000003f8007e007e070000701c00180601e3fffffffffffffc3fffffffffff01c71c719c65c7181cd71c66659978
  | 0, 3 => 0xfffffff00000003ffffffffff8007e007e07fff8701ffff807ffe071c71cc73471cfc651c73334cd0e001f801f800001e000000000007ffc003f003c038000600e00300c3c000000000000000000000000001e000380038038000380e000c0300f00000000001f8001c07e00001e000
  | 0, 4 => 0xfff0000000ffff0ffc00000000000007e007e070007f01c00180601ffffc0ffc0fc0ffc01f03ff0fc3ff1c000700060070000c01c00601878000fc00fc000000000000000003c7ffffffffff0000701c00180601e00000ffc0fff003fe003ff0fc3f01f81ffe1ff9c7001cc71c06619878
  | 0, 5 => 0xfc00ff80000000003ff0001c001801f8003007e018079e0003f003f038000380000000000000000000001fffe0007fff801ff80e0003800300380f0600e00300c3ff007fc07f801c00030070018061e00000000003fffffe0ffff003ff01c71c719c65fffe1cd7fffe65fff8
  | 0, 6 => 0xfc00fc0fc000e03f00300f03c7fffffffff80007ffe0001ff801fff03ffc3ff0000000000000000001f8007e0079f81e1f1fe07f87e18003f000f003000ff00c003c0300ffffffffffffffff87ffffffffffe0000000000000003c00000000000fff81ffe1ff9ffe01fe7ff87f9fe00
  | 0, 7 => 0xfc00fc0e38c0e038e3300ccbc7ff800000000000001ffffffffffc0000000003fffffffffffffffffe001f801f8007fe00f81ff87e1f80fff03ff03f1ffff1fc7ffcff3fc3800700070071c60701c71980665e3f000fc00f00e03c1803800c030fff81f81ff8607e1e0e7e07f87e180
  | 0, 8 => 0xfc000003f00000f0000fffe3ffe7fe07ffcff81fe7f861fffc0ffc0fc0ffc01f03ff0fc3f0000000000000001e32800019a0007fffffffffffc00ff83f003c0f03f81ffe07fe1fe0787c7f81fe1f86038000e000c00000000000000000f1c71fffffe5c7181cd7ffffff9978
  | 0, 9 => 0x1c0007000c0070f01001c00c0303800000000071c60735c71999665e38000e000c00fc3c1803f00c03cfe000000000038e7e328e3999a6687000e000e00e0000e03800300c03c7ff81f801e01fff83e07e01e079ffffffffffff8e3039ae38cccb32f1c71c001c01c7181cd70006018078
  | 0, 10 => 0xe38e38ce3203f000600fc0300f3c000000000000000000000000001e38fffe3ffcffe3c3fbff8ffcff3f1c71c7ffc7fc7181cd71ffe7f9ff8ff803f003ce38c0e6800000000007fffe007e07ffffffff801e0781fc0000000003f003fe000000000001f80000000007e1e0e0000000007f
  | 0, 11 => 0xff8e3fce3ee38c0e6b8e3332ccbc7fffffffff81c00030070018061e3f000fc00f00000000000000000000000000001c0001c0000000000000001c001c01c73f18071ccc033438007e007e07e0007c1f801e0780038000fc00f00e0001803f00f03cfe00000000003fffe3f8fff9fe7f87
  | 0, 12 => 0xe000380030ffff0063fffc30fffc0e38e398e6800078ca0000668001c003f003f038000380fc00f03c0ffffe3ffe3fe07ffe3f81ff9fe1f87e38fffffffe38c0e6bfffffffffff1c01c601971c6073407181906403fffffffffc0ffc01ffffffffff01fffffffffffffe1cd7fffe65fff8
  | 0, 13 => 0xfc003f003c03f000700fc03c0f007ff81ff81fffff87ffffffffffe038e3f003f038e3039a00000000001fffffffffe07e1e0e01f80781e7fe38e38ce32038000600e00300c3c7ff81ff81f81fff83e07fe1f87ffc00000000000fc000003f00003c01c700700061c7181cd01c00601878
  | 0, 14 => 0x1c73f197ffffffffff80000000007ffff8cbfffe66ffe1f8e3fe33fcbfe303faff8cfcbf2f1c000700061c71800c71c60619978000fc00fc0fc00ff80000000000071c71c671971c6073400000000003f03ffc3ff3ffc3ffcfff0ff3fcfffffc7ffc7fc7fe1cff1ffe7f9ff8
  | 0, 15 => 0xfff00000000000000000000000007e001f801e7fff8031fffe187ffe3fffffffffffffc39a00000000001ffe07e0079fffffff81f80781e7ffc0000000003f0f07000000000007e001f801e01f8003807e01e079e3f000fc00f00e0001800000000001f8007e0078000000000000000078
  | 1, 0 => 0x3ffc0ffc3fc000f83f003c0f0000e00038006000078080000060001f8e38e338cb8000380e000c0300f038e380038038e7e328e001806007fc003f003c03f0f0000fc0000f3f80070007007e007fc1c00180601ff8038e038c38e00398e380cc330f1fffffffffffffffff80000000000
  | 1, 1 => 0x1c700000001c73f19471cc0033407fffe07fe1fe0787c7f81fe1f86000fff03ff0ff03ffe3fc0ff0fc3fffffc7ffc7ffffe1cfffffe7ffff8fc003f003c03f0f070000000003ff00000000001c000300000000000000070007007003c601c00300c00e000000000007e1e0001f80001e7f
  | 1, 2 => 0xe3fff8fff3e38c0e6b8e3332ccbc0007fff81f80000001ffffff87e0000000000000e00000038000030f1c71ff19fe5c7181cd71c66659978fc003f003cfff0fff00fc03c0f3f81f800780180078006001e01806038038e038c3ffc0398fff0cc3fcf1c71c719c65c7181cd71c66659978
  | 1, 3 => 0xfffe3ffe3fe38c0e6b8e3332ccbc7fc71fe71f71fe7f3dc7f99f67dfc71c000000071cfc65000000000000000000001ffffff000000000000ffffffffff0000007c00003f0000700000000001c00030000000001e3fe38ff38fbfffff9effffcfbffffffe00000000001e000000000007f
  | 1, 4 => 0xe38e00ce02e38c0e6b803302c08071c71c671900000000000000001e00000000000000000000000000001fffffffffffffe1ffffffffffff800000000000070f01001c00c0303fff81f801e01f8783807e01e079fc0038003803f000380fc00c03c0f1c71ff1ffe7c7181cd7fc7fe7f9f8
  | 1, 5 => 0xffffffffffffff0e6bfffc00ffc071c01c601901c60034071819065e3f000fc00f3ffffc1cffff0f3ffffc71ff19fe5ff19ffd7fc67e5f97fffffffffff0070f01001c00c0303800000000000000000000000001e3f1c0fcc0f40fcfc1d03f30f43dfe0000000001f81e1f1fe07f87e180
  | 1, 6 => 0xfc0ffc3fc00ff83f03fc3f0fffe071f871e70000701c00180601e3f0000000000003c00000000000fe38e38e639a00e1e0200380180607fffe38ce32e3ff0e7f8e3332ccbc7ff81ff81ff1ff873e07fe1f87e03fff8e338cb8e3039ae38cccb32f1c7e0000001ff1e1fd80000000000
  | 1, 7 => 0xffffffffff03f000600fc0300f3c0038e018e08e39f8ca38e66699a1ffffffffffc71cfc65000000000000003800381ffffe307fff981ff8700000000000000f000000000000071c71fe71f71c60735c7f99f67dfc00000000000000000ffffffffffff800000001ffe1ffe00000000000
  | 1, 8 => 0x3f0000000fc0f0f8c00000000007fffffffffffc787f7ff1ff9fe7e38fff03ff0ffe3c3fbfc0ff0fc301ffe0000001c7181cd0000000000000000000000000f0000000000003fffffffffffe000701f80180781e00000000003f1fffe7fc7ff3fcf0fc000700060070000c01c00601878
  | 1, 9 => 0xffff0f8fffffc3ffc000000000007e007fc1f8000078000003fffff0c0000000fffffffc301f81ffe1ff807e1e0e01f80781e7ffff0000000e3ff0e7c00000000000007fff80000000001ffffff800007fff1fff3c0003fe70000f3c000fffff81ff87ffffffffe07f87e180
  | 1, 10 => 0xfffe38ce32ffffffffffff32fffc71c00000007fff873400000000003fff8fff8ff8e3039fe38ccff32f007ff81ff87f81e1f1fe07f87e1f8fff03f003c03ff007c0fc03c0f007fffffffffffffffffc71999665e3ffc0000003fffffffffff003ff00001c001c01fffe1c07fffe01fff8
  | 1, 11 => 0xffffc00fc0e38c0e6b800300c03c0e380398068e39f8ca38e66699a1c0000ffc0fc000000003ff0fc3f01ffe0000001c7181cd71c60019900fff03f003ce38c0e680e00300c3c0fffe3ffe7fe3f87cff8ffe7f9e038e000000038e3039ae38c0033200001f801f81f81fff1fe07f87e1ff
  | 1, 12 => 0xfff03ff03f03f000700fc03c0f0001c7e067e17e0607c5f819e178403fe38ff38fb8ff039ee3fccfb3ef1ffe07fe07e000000000000000000ffffffffff1c00f1807000c030038e000380067ffff809fffe067fe1c71fffffffc0003c650000ffc00ffffe0000001fffffff80000000000
  | 1, 13 => 0xe38ff8cff2e38c0e6bfe33f2fcbff1c71c67197e000701f80180781e38fffe3ffcffffc3fbfffffcffff1f80070006007e1e0e01c0060187f0000000000e0000e00000000003c7e0000000001f8783807e000079ffffffffffff8ffc39fe3ffcff3ff1f8007fe07e07e1e0e01ff87e1fff
  | 1, 14 => 0xfffffff00000003ffffff00007e001f801e01fff83e07fe1f87ffff03ffc3ff0000000000000000001f81f801f81ffe1ffe7e00781e07ffc003f003c03f000600fc0300f3c0e000380060e39f80838e60619a1c71c71cc7347003c601c00300c00e0000000001ffffff07ffff81ffff
  | 1, 15 => 0xe38e38ce32ffff0e68000000000071c7fffffff1c60735c71999665e38e38e338cbfe3c3fbff8ffcff3f1ffffffffffc7f9fcf71fe67d9f7fe00000000003f000600fc0000f000000000000000000000000000000000000000007003c601c00300c00fc7fc719c65ff1e1fdf1c66659978
  | 2, 0 => 0xffffffffff0000f1940000cd0003f1c000000071c60734000000001e3fffffffffffffc018ffff0c3fff1ffe07fe07ffffffff81ff87e1f80fff000000003ff007c00000000007fffffffffffff8701ffff807ffe000000000038e30000e38c00332f0001c001c00000000000000000078
  | 2, 1 => 0x1c7007000c1c73f19401c00c0303fff81ff81f81f8783807e01e079ff8fffe3ffcf8e303fbe38cfcf32f1ffffffffffff19ffd7fc67e5f97f1c70000000fffff197fffc00ffc001fffffffffe0787c7ffffffffe000000000003fffc01fffff0ffff0038e38e639a38e7e3280000000000
  | 2, 2 => 0xfc000003f00000f03c0e00e380e60e3878c838e0661981c00000000000ffc01f03ff0fc3f01fffffffffe0001e0e0000078007ffc003f003ce38c00638e3030ccbc00000000007fff8001fffe007ffe00fff03ff0ffffc3fffffffffff01ffe0000001fffe1cd7fff801ff80
  | 2, 3 => 0xe38e38ce32e3ff0e7f8fff3fcffc71ff1c7f19f1c78737c71f99e67e00000000003f003fe0fc00003c0fe00038003800001e3000001800007038e00ce02e00c0e0b803302c0bc0007e07fe180000001f81fe1f86038e38e338cb8e3039affffffffffe07ff81ff87f8ffff3fe3ff9fe787
  | 2, 4 => 0xfc0fff0ffcfc00ff83f003c0f03f8007e007e07e007fc0000000001fffffffffffff03c3fffc0ffffc300001f801f81f81e1f07e07f81e180e38ff8cff2ffffffebfffff2fffffe07ff87fe7ffffff9fffffe7fffc00000000000fc000003f00003cf0001f81ff87f81e1f1fe07f87e180
  | 2, 5 => 0x3ffc00fc0fc0f0f8ff003c0f00071c01c00187fff873407e018079e3fffffffffff03c3e3fc0ff0fc30007ff81ff86000000000000000000000fc00fc0fc00f003f00000f03ff1c70007007fff8735f80180781e3ffc7ffc7fc0003c7f00003fc000fffe07fe07e07e1e0f81f807e1e7f
  | 2, 6 => 0xe000e00e000fe03800300c03f80001f801e0000000007e01e079fc0fff03ff0ffffc3e3fffff0fff01fffffffffe0001ff00000780007ffff03ff03f0000007c00003f00007ff81ff81fffff803ffffe1fffe038e3fffffff8e3039ae38cfff32fffffffffffe07fe00f81ff87e1f80
  | 2, 7 => 0xe38e38ce32e38cfe6b8e3332ccbf80000000007ffffffe00000000003f000000003ffffc1cffff003ff01fffffffffffffe0007fff801ff80fffe3fce3effffffff8ff33ecfbf800000000001f8783807e01e079fffffffffffc0fc3c1c00000000001f80000000007e1e0e01f80001e00
  | 2, 8 => 0xff8fffcffefffcfffbfff3feffbf80000000007ffff801fffe007ffffffff003f03f003fe0fc00f03c0ffffe07e0079fffffffffff879ffffffffc00fc0ffffffffffffc0ffff80000000007e007801f80000781fc0000000003f003fe0fc00f03c0ffffe07e0079fffffff80000000000
  | 2, 9 => 0xfffe38ce32ffffffff8e3332ccbc7ffffffffffff87ff9ffe1fe7f9ffffffe33fcbfffffffff8cfcbf2fe07ff81ff8600001f180007860000000fffffff0000000000000000007ffffffffffffffffff801e0781fffffffffffffffffffffff003ff0038e00e601a00e6002803981a0680
  | 2, 10 => 0xffffff0ffcffffffffffc3fcff3fffffffffffffffffc1ffffe07fffffffffffffff003fe000000000001f8007e007807e1e0e000000000000071c031c11c030184700cc130400007e007e000000001f801e0781ffffffffffffffffc1cffff0f3fffe001ffffffe000000000007fe007f
  | 2, 11 => 0x3fffffffffffffffff03f00f03cffffff801f81fffffff80000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24024902542490f220924154553fffffffffffd9654d91659488777f3ffedb6ad53fffffff6db5ffd54ff249fffe000924a89bffffffe001249249254abffff2003fffc00ffc4924fe487ea7e487fd1f921ea7a9fffffffffffedb6bec8b6da553ffffffffffffffe79d3ed69a744555e4
  | 0, 1 => 0x492000002b26da32200000005fd4b6dfedafffffffffd1ffffea7ffffdf6492a403eeb77ff4925aac0041ffffffffff2495120492500155c4ebacb2dcabffff3e6bfffe22ffd4b6dfedafffc925448124940055713ffe492a403fffffff4925aac00416dbfffffa9b24b9bbfffffff4056
  | 0, 2 => 0x209f880f90f8801fa3e20390e43c71c410440071c60f3482091100080927f243f52400224090000028089f804fe04f84fe1e4e13f82f8be7ffc027f027c26d0f2209b41545f3f924fe487ea78404f91e10188721f36ff6dbf6af6dbc377db6faaeab01c71c719c65c7183cd71c66659978
  | 0, 3 => 0x6db56ff00000002db6954ffefb6dfedafffffffdf91ffff887fff471c71cc73471cf8651c73334cd0e493f921fa96921f645a482a9ea7ffc027f027c23c092608f01304e3e100104010810400910410088221e082382038438200788e080c4310f04119001901f9207c47e48401ea29
  | 0, 4 => 0xfbf924a900fbef1ffd2496ab0010124fe487ea7a487f91e921aa7a9ffed88fbc8ec8fbc49f23ef4ed3bf1c004700460470024c11c02609878249fc90fd4b0809b22c20110e43e7ffffffffff9654f91e59588777f092644964aff243fe84a4aa002b41f93ffe1ff9e7813ec79e0661dc7c
  | 0, 5 => 0x249b490b54fc90ffa1b243d4553ff4011d011c13f819304fe0982f9e4927f243f53c2027c8d00080280c8da4db6adffffff4007fff801ffcde4027902742790f2609e41745d3ff24ffc87fa59c04db1670098761f1b6f64976affffffe8ffffa03ff53d75d75bd77fffe7cd7fffe65fff9
  | 0, 6 => 0x249fc90fd4fc90bf23f24310f53edb6db6d5aa00006ffe0001ff801dbf6fffd7ffe492a240924a002ab89f804fe04f8948b091a522d061444276249f257249ff22c927d5755ffedb25b7a55a5b7826fb6df55d5600926d242d52d243ec8249055154ffb13b6c1b51b6c01ba6db05515400
  | 0, 7 => 0x6dbfdb5ffff3ce9f23cf3b10eefe7ffc925480492544804920aa2a86c0000000001b6d5dbf6db5ffd5476493f921fa9224b12bc8928574044db6036f02b0f7f60dc3dfcef1bc1b0c70c271971c60f11c71988665e3f009fc09f09f43c9827d05d17cfff80948a9064fe1e4e489505141a0
  | 0, 8 => 0x49249254abfeda2003fb6800ffc48bfee2fee3ec07e6cfb01f67d061b6d80dbc0ac0dbc017036f0ac2b0000000000000000812800019a0002fffffffffffedaffa3fb6bd4ffff81fec07ec1ec0786c7b01f41d06038008e008c08a00488228044130f1efbfffffedf75bbfffffffffd97e
  | 0, 9 => 0x1c0047004c0470e01011c04c1303800000000030c20b34c30999220e3b009ec09f09fc3c9827f05d17cfe00000000001862c12861899a2203248e490e54e0809e23820310c43e7fb13fd13e13fff93e4feabfaf9ffffffffffffcf3a7daf3ceccbbbf9c71c511c21c7183cd70c26658878
  | 0, 10 => 0xebaebadebbb7fa3a62dfe930fffc920124812a10404910410088221f38ffee3fecfee3c7fbfb8fecfb3f1c71c75bc77c7183cd71e76659df8ff8a7f8a7ce3cc9e690d12220a327ffff6d7ea7ffffffffb6bfffa9fc9264002403f243fe84800a000041f804da04a84fe1e4e12d82f8aa7f
  | 0, 11 => 0xff8e7fce7ee3cc9e6b8f3332cebe7fffffffffd9e54db1679498777f3f009fc09f00902000024000028884110001001c1003c4200040000200c31c311cd1c73e18071ccc43343804ec006c06c0006c1b00140500038009ec09f08e0049827d05d17cfe00000000001a6ac1b869a9de2203
  | 0, 12 => 0xe926ba56bbffff3263fffd30fffc8a28a290a2000060ca00006680018823b243b538200788f490d53d4ffbee2efe2de06df83b81b79de1586e38efbdeffe38c1e6bdf7b76fffff1c418641171c60f34861911044836d92dbd2ac0dbc017936f0aeab01ffffffffffffff7ed7fffe65fffd
  | 0, 13 => 0xd800360028036000500d80280a006db01b7815a5b7826e96df55856039e7fa63f53ce327dad10488a80c9ffffffffff6ff5f6e5bfd2f9ffffe38e38ce32a3881a628e2130ccbc7fb13ff93f93fff93e4ffebfafffd24924952aedfe8800b7fa003ff13c714711461c7183cd31c26649878
  | 0, 14 => 0xc316094b2c5dd550da492492a55ffffb04bfffe66ffe2f8e7ee33ecbee307fafb8cecbb2f1c20c708c65c71824c71c62619978249fc90fd4fc90ffa3600280a03271c71c671971c60f3586191144583f27ffc3ff3ffc3ffcfff0ff3fcfff7dc7dfc77c7de3cff1f7e779df8
  | 0, 15 => 0xfff924a900924a890000000000007e937fab7fffffd931fffe987fff7fffffffffffffefdadb6f88aabc9fff6ff56f9fffffffb7faffebe7ffc0024000027f0f27004802800107c011f011c11f0093847c09c271e3f009fc09f08f02498034008028c9f804fe04f8458124411602209c7c
  | 1, 0 => 0x3fd80fd83d80a0d83602a80a0c00a00228022000060080000260001b8e38e338cb8a20788e288c4332f038e38a438838e7c328e1899a6207fc027f027c27f0f2209fc1545f3f924fa487aa7e487fd1d921ea6a9ff8238e038c38e00798e380cc330f1fffffffffffffffffedb7d5755e4
  | 1, 1 => 0x1c718631891c73e19471cc893340fffed27ec1ed27c6c7b01f41d06009fff27ff5ff27ffebfc9ff5fd7fff7dd7dfd77fffe7cfffffe77fff9fc027f027c27f0f2709fc17c5f3ff00010000011c0093002001000080104704071070438601c10310c40ed804b604f84fe1e4413f82a8be7f
  | 1, 2 => 0xe3ffb8ffb3f38e1f6bce3b32ecfc4927fff815a492a26fffffff8564980086008c08e00488238044130f1cf3ff39fede7193ed79c6665d97cfc9b7f0b7cfff0fff1bfc3fc5f3f81b000780180078006001e0180603a23ae83ae3ffc0f98fff0cc3fcf3cf1cf39cedc7193cd71c6665997c
  | 1, 3 => 0xfbee3efe3be3ce1e6b8f3b32cefc7fc73fe73f73fe7f3dcff9bf6fdfc71c410840071cf86508212240000db72001201ffffff42492d000020ffffffffff924a895e49282baae2700114010811c00930430098221e3febbff7bfffffff9effffdfbfffffff6db56a96db5f6412482a8aa7f
  | 1, 4 => 0xe38c20cc02e38c1e6b043222809071c71c671951440d11451088665e124924952aedb68800b6da003ff13f7ff7dff77f7de3fffdf7f77ddf800000000000430601010c04c1101fffdbfd5be5bfd7db84fe0be2f9fc823a203a43f240f88fc90c43d4f3c71d71bd67c7183cd79c7665d9f8
  | 1, 5 => 0xffffffffffffffbf6bfffe22fff6f1811c611911c60934471899265e3f49bfd5bffffffc9cffff5f3ffffcf3ff39fedff39ffd7fce7edfb7fffffffffff967ae91259e84cbbe39001040108124819104920882a9e7f189fcc9f49fcfc9d27f35f57dfe0000000000900a091a402d060000
  | 1, 6 => 0x249fc95fd7fc90ffa3f26bd4f5fffe473f873e71604f11c58188671f3f009b409509b43c88249055154fe38e38e639a28e5c220a390986687fbee3cee32e3ef1e7f8eb73bccbc7df41b7c15f1f78f3e86df1585683fffcf3bccbcf3a7dae38cccb32f1c7f2415201f71e3fda482d460020
  | 1, 7 => 0xffffffffffb7fabb62dfe930fffe8038c018c08e19b0ca38666698a0ffffffffffe79efa659a6b226ab889a6ba6abdfffffc307fff989ff8f24000000002490f220000000001071c73de73f71c60f35cfb9bb6fdfc0000000000000000024905515437f932481201ffe1ffe24905500020
  | 1, 8 => 0x3f900a900d80f0d8d20168300007ffffffffffde7cff7f79fd9f77f38ff683f60fee3c7fbd90fa8e8341fff2495201e79d3ed2082444002004004100440410e0001040441103ffffffffffff6d5f91fdb5887fff4000000000130d59274c35b3c4407c804f204e8470124c11c0260987c
  | 1, 9 => 0x49249254abffff248ffffe83ffc4924ec006c07e487fd1f921407a8a6493fffd20d2495137ffffffe8325f93ffe1ff96fe1f6e5bf82f9fe7ffbe824a800e3ef1e7d04962b00105b27fff92a2492e26fffffff801585b6516a51000033670000b3c000dfffb49fb07fffffffec97d5741a0
  | 1, 10 => 0xffffbeffbbffffffffffffbbfffcf5d41044007fff9f34924b1100083cf38f3b8cb8e3079fe38ccef32f047ff11ff27f11e3f5fc47f27c9f8db6036a028036f005c0d942b0a007ffffffffffffffffff7dfddf77f3fff6dbf6affffffffffffaafff52d35d34bd77fffe7c47fffe21fff9
  | 1, 11 => 0xffffedafd4f3ce9f6bc61332e43e0c300318048639b04a18e66689a0c00004940ac0000000024a0002b01fffb6dfb57e79d3ed79e7445dda8fffb7fab7cf3ce9f698f13324e3e0dfec37ec5ec3786cfb0df45d16038e30c3308b8e3079ae38c88b3250493f921fa9f92bff5fe4afafea7f
  | 1, 12 => 0xdb6036f02b036a00500da8280ac001cec066c16c0606c5b0194150403ee38fb38eb8fb079ee3ecceb3af1b6c06de056049400001250001580ffffffffff9e5ae9827968c4bbe3ae926baa77fffff009fffe267fe3c514d348d500003065000077400adfff6db56a9fffffffa492d560064
  | 1, 13 => 0xe38ef9cef6e38c1e6bde7376fdbff5d75d6f5dff6d1f11fdb5887ffe7affeebfeeffffcffbffffecffff3f804fa04e84fe1e4e13d82f8ba7f208a080a10e0801e21820310443c7e013f813e13f879384fe0be2f9ffffffffffffcfbe7dff3efcefbbf9f804fea4fe4fe1e4e13fd2f8bfff
  | 1, 14 => 0x924ffff6ff492544dfffffffaaeb7e013f813e13faf93e4feabfaf9fff27ffc3ff249022409240002a889f93fda1fa9ffe1ffe7ed87f9ea7ffc027f027c27f0b2609fc1305f3e8e106388668e39f00838e62619a1c71c71cc734714b8601c52310cd0e0000000000db6aed436dafa8aa3b
  | 1, 15 => 0xebaebadebbffff3e6b6dbe22aaf071c77def7ff1c60f35e79d99777f38e38e338cbae347bbeb8decf32f1ffffffffffeffdfef7bff6fdffffe80032002827f032609fc0205f14920124812a0000400000000000110000000000030418200c103104407c7fe71de65f71e3fdf5c6f679978
  | 2, 0 => 0xffffffffff924ac9964928cdaae371c514450871c60f34c30999221e3fffffffffffffeed8ffff4c3fffbfff26df257fffffffa5b7d5615a0db6024a000036f005c04942b00007fffffffffffffdf91ffff887fff584186118cb8e30488e38c44332f0411c101c21410034450402218878
  | 2, 1 => 0x1c7147214c1c73e19431c4cd1303ffb13ff93f93fd79384ff4be2ffff8f7ce3bccb8e307fbe38cecf32f1ffffffffffffbdffd7fef7edffff5d759675abffffe197fffc89ffc481fec97ed5ec0786c7b49f41d560124924952affffc817ffff0afff1238e38e639a38e7c328c319124484
  | 2, 2 => 0x2006880690fc903223f24110f53c8e08e380e60e3870c838e0661981c0000000000049401701250ac00016db6db56a80001b6e00002f80076fd26ff56fff3ce9263cf3930eefe34934d2b5dffff9911fffe887ffe40ff603f60f64bc377d92faae8301fffb6dfb57ffff7ed7fffc45ffa9
  | 2, 3 => 0xe38e38ce32e3ad1e7f8eb73bccbc71f71c7f19f1c78f37c71f99e67e0927f243f53f243fe8fc90f53d4fe0822820288000183000001880006238e08ce12e08c1e2b823312c4bc0002402a4180000001201400506038e38e338cb8e3079ae79cddb76f607fb01fb07b87edb3ee1fd9f6383
  | 2, 4 => 0xfc9fff0ffcfed0ffa3fb43d4ff3f924fe487ea7e487fd1f921ea7a9fe4ff693f60f603c377d80faae8300037b00bb07b01e1b06c07d014180efbffbdfffffffffebfffff6fffffedfffaffffffffff9fffffe7fffda0086808e09fc0c8827f04417cf2000900a906900a091ec07d074180
  | 2, 5 => 0x3fd80ad80d80f0d8f601683a00075d51d451c7fff9f34dfeb992f9e7ffffffffff693e363da4fa0eab8807fb01fb07201412048050014180249fc90fd4fc90fb23f24154f53ff5d75447487fff9f35fb6b997a9e65945968510000307700003bc000dfc84ff44f84fe1e4f93f82febe7f
  | 2, 6 => 0x248e490e54e490fe23924354d53f80012d813e000000004da0aa2f97d2ff64bf6affffcb63ffffa0fff136db6db56a80001bf400007a80076924024a0000000005c00002b00006db25b7a55ffff902ffffe15ffe278e39e739db8e3079ae38cddb32fdffffffffff26df12bc9b785755c4
  | 2, 7 => 0xe78e79ce76e79cfe6b9e7376ddbf800000000036dabb7e924b5580083f492d952afffffc9cffff0a3ff53ffffffffffffff5207fff801ffcdffff7fef7effffffffbff7ffdfbf800000000012d839384b60be2a8effffffffffedfebedc936a0a2abc9f8006c00504fe1e4e13f8050be29
  | 2, 8 => 0xff9fffcffefffcfffbfff3feffbfb6936dab7ffffff911fffeaa7ffffffffb6bf53fb6bfe8fc90f53d4ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff920364836a7e487911f920aa7a9fc0000000001b241da86c90f515477fff6ff56f9fffffffa5b2d561464
  | 2, 9 => 0xffff3cef32ffffffffaeb7bbccbc7ffffffffffffd7ff9fff5fe7fffffffff7bfdbfffffffffbdffff6fe05b201520000001b1800050600000006db56ff00000002492800aae27fffffffffffffffffffffffffffffffffffffffffffffffffaafffda30c00c601200c600280318120480
  | 2, 10 => 0xffffffaffcffffffffffd7ffff3fffffffffffffffffd1ffffea7fffffffffffffffb6bfe8da4aa02abc9f804fe04f84fe1e4e01b00501464007180318118030184600c812040000364836a000000016920aa7a97fffffffffffffffedcffff5f3fffe00049204a8000000000002a80056
  | 2, 11 => 0x3ffffffffffffffffffffffffffffffffdb5fa9fffffffec92d574064
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 346 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 346 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 346 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 346 then wireAt i else 0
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
  | 5 => 1
  | 6 => 46
  | 7 => 736
  | 8 => 699
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xab25df30
  | 6, 0 => 0xfe9deb4afc262b8bfbef4c6cf646d690f630c0bef2a76c06ef6428ceeb372ef7e909010fde2495c0d8fdf5f3c60e03a9b99a0d22ae416fb0a5e0e33f7c95b31f7ae1e11b756c35dd70f0e2a46f9118e16aee25846a208bb768aac73467c641bd60471f745ee2de365a17492b5794eba955c99a87532414244fbc4f624c53bd374a81845a49f9733d46548a834000cd713fda365d3384319019ed020914e6531a12b401060d30f74e0903fd770529c3e804ee6d6701cd4202
  | 7, 0 => 0x157ca56d150382cc14e84c7414c20e4a149189b614861b9313feeb2a13f42cec13b0aa6913a9910b137d159a132f3bae132087721268610c12373fbc1234443f1221086011ded80711ca90d310cb24df106f59aa0f9bb3750eda3acc0e150fb00df55ab60dac57240d69f8b30cebf57e0ca0f5270c902a490c51f0e90c0222b40ba477470b9916730ae7b09c0a8a9ccb0a35e04f09e815d90990f8f60988679109380fd408809e4908574190083b5b850819df0f07cc565d07a8ecb8077c039807538b610703f3cf06da9beb06931115067b72fa06702c4b05809f5704c274a2046c56c70469870f0453a71602f837d302d6b5970218019b00957acb00296a2e
  | 7, 1 => 0x2b45ab802b4459db2b03cfe62aff62512ae2ad042a9d14172a52b62929ea602029e3487529c542c329b8cb4329118cb728a985ec2823bbeb27effef427a4732127780b05274327e326c7b76426bde4b62690bff9265d76572634f4c425d99be225b64e9e254d36b023daaaca23abf18f237cdf7522e832252233433e21fc0c0b21e0260021aef5ac20e55250207c9ad72014f6c61f019b191ebb6f221e99ebb21e502afe1dd37b561d8d418b1d5ce7251d5aa8681cfaceec1cbc460c1c8bd1f21c71e4881c5e9a9f1c50aa661c1b4f211bf5e1041bf0ceec1bcad3701b7ea7731b37b0251ad7126d1abab825191b9f8b181c0ca317115e6916c07683163d2d17
  | 7, 2 => 0x3f61959f3f4384b93f0ca2f23ea6761b3e4b1ee13dfd546b3d7fd1de3d41f7523d306db33caadeff3c3132a73c10587c3bcbb1963b93f4723b38293d3a6dfa2b39fd135939cae2fd39c157c7399a680e399419c338dddf4337b0ce0736ff408436e35a7936a54b32359441ce35182b3f35179ab534ee810e34dbcbf633a2557d3347b6d533444f0032c06a06328181fc3229cf8a31e4291431ddb2e43164e7e830fc9c9530ea050630be63353083e3a12fa973ae2fa12ac32f497c342f2ce4cc2f24dae12f0fa6db2ea2529b2e5488252e51cea52e50538c2e2c100c2e0e63d32df7d7e62d9f33e42d46e0c92c8f927f2be875e42bc41b672ba205482b6bd6b1
  | 7, 3 => 0x535f21fc5296af3e5235187251e16e52517586c7508cb8124eec50ff4ebfaadc4e6f646e4e04f6154dd8066a4d3320ad4cc975b84c76b6584b4f885c4b4d97c54afd6da54ad4bf8d4ac1297b4abd17144aa582d64aa167104a4638e34a28f68d493c112548eba98648d1af4748ce6b28484b38dc48471d16483fac19483e998a47d0da8747c39e7f479248a745b5c21a459003fa452a8d1e44ea75fb44902830448c154e44607cb84434ab2043ab3743434830e342eea78f42d1484942d0432442ac823a428814b9427d6d00422a4e4241c2214a416478b34128b85840f8443e40cb0ceb40ace5ed4088dc534062af31405d41383fc90f903f7e665d3f7e3d6c
  | 7, 4 => 0x68dd93a068825ff8685310e868333a106810f87c6810395f678cc44f678a2830676ab943675ce0b867479495672a9d2f668d86cd661882bf6613f98e65a550f9657a267a655ad61763e0daa363abe7b762afc3ac6200f11861b2090b61109d0b6105ed1760f4b7006090e5c35fc444005fa49b895f57bf115f21d5aa5f0aed525e4d2a625e0547335dd4e3c05d4a518f5d2738d75cd40f005ca815a85beec3b25b5bdba75b3fd6e45abeb49d5aa9b1995a9addfb5a51b06859edaa7458e63e39584ff6c5584611ff5843081a57efe95c577cac4656b5173b56996fef566de424564a253055d15a345565e3aa54edeb3854d16d1a54819ad6547a415053d69f4a
  | 7, 5 => 0x84677fe9846045eb842ce84783ff06fb83d55b4e8395fa128338b34d82af60f182483f678225cf0181f9df878159c9f08114bdd580fda7b180c18dc3806c44227ffcc4f07f7740317f43c67b7f1aac2e7e92f75d7deab6337ddc08ac7d9d1b4f7d2cd0197d0d2faf7cfd474b7cd451587ca12ef67bf5e21c7b6057077b16cca47a21d27279fe75a079a807f879739b36796f77757920274f7843119677a84a14772dadb27713c9a176a18abe76547652763e52c073087bac72e6cfca72b1571271d4fb06719afeef7060791570426b72703e3a6a6f54e4e16e0f47026e0351376cf31dd56cc13a4b6c7422766c6033e76bb449926a58b33e69fc764669cebe9e
  | 7, 6 => 0x98a1d40c979656a297366161971df7bf97047a5c96952d7696416d5295096195940676a093cbe0d292cf9231921add9c91efb2f6913362cd9126458f9114064c90c31ddf90a5c8249085ce4d9079741d9041c92b8ff1716e8f9568fc8f15c2b78f0439188e2cdb3d8da333cb8d93fd858cd57b3f8cccd5118c6299ca8c05c9388bff3b448bc23f968af201d28a89fb078a11c34589b5f81089aeb17089a4f14a896c9c9e88d88a2d881d97e087fa661787e64047879cb8be878099b38775b44a875bae1686d2dcde868e90528676cf71864a57048624ab3a861c2e0f85d7f94485c0b9b685966c7e857d0f5785666c838561294c8544393085416ee3847892e4
  | 7, 7 => 0xb07fffe4b03607c1af52cb6aaec2a81daeac7f4fad97e07eacc4bd5cac928002ac65e7a8ac52b293ac523555ab51ddd3ab3d98d1aafa63baaa5ff9dcaa1d5a1ca9c19100a954f54ba86b7947a80442f3a6e34638a6b6a45ca6076445a5ea3998a5b7b460a5b70c88a57dbc0da488fc3ea3f275a7a359f261a2ff69a9a2d4b0bba2939eb3a2332987a11191f4a09acbac9fe3b1b99fabd1cf9f25729f9ef5815a9ee8402f9ebae6bd9e7462ac9e5a14da9e4081b29e1bb3ea9dede79d9dbfc3e49d693aad9d3f32d69d2c226d9d19d8339d12b76f9c89ed749c8707669c65cebf9c542b6c9b4af1969a6a86c499ffa31e99d39a8b99a96ef69966416898dce247
  | 7, 8 => 0xcad384d9c8677298c861f688c7846e85c716a2d2c660c04bc62dc337c61e73d1c5fce653c506b13dc439c78cc3d27677c3a53f24c363cf3dc35774aec3377371c2c98d13c26c7280c21db6f2c1ef4465c1dcdf04c1864a7fc03691f8bf9f569dbeb67797be5ac951be47eddbbdd2b3b4bd6dcc8ebd3a3532bd35ff49bb70eca8bb0a98bebae4bf4cbabe8c3ab9012b50b89f86c5b89c9b0fb89a4bd5b888e3f1b7dc52c9b7b5fe2fb7ae08a2b78a7264b777c4cfb7599c14b745e89db6c1a914b690892eb5d52153b55bb435b530286ab4c678f3b398956eb34acaf8b2a1d77eb2547671b1ea7882b17be717b1575fe5b149b9efb12eba5eb11e3baab1108cb0
  | 7, 9 => 0xde495e59dda7b50cdd8c6fafdd7740f2dd6aa711dd4a099fdd0386cadcdc3decdc8abbcedc185a64dbef145fdbc2816ddb8df0b5db89aee9db620d20db4e918ddb234179db126aabdae8fa02dad63e3adac79d07d9c7c937d9245769d8c55910d8ab8c6dd82b1f97d81694bbd8124109d72c570dd6058af0d5b7f70fd5669d3bd4f3ebffd4a41cafd4a27a0dd4467142d4035e0ad3e96be5d3e17c61d3bf3db6d3ab40f6d34c6c91d2b9af9bd28a48fcd1ef8b61d1d9204fd1a91410d15ac8aad14c61b5d0201f3dcf6442f3cf007eb0ce229952ce135fd6cd9d804ecd88a925cd886acdcd7b9949cd3d5fe9cd3421fbcce75154cc6737a0cc493475cb214f4f
  | 7, 10 => 0xf5e03c05f5aa601df510cbeff510b050f48dc47df406f4ecf3e928d1f3a53ff6f2c921e4f27a756bf25c94edf25056e8f24d3e18f21c923ff1df7265f16413b5f0f93e04f0efa983f0dd1ef9f0c5b5e6f0af8180f01e2c64f0144d17eee682d4ee9f484bee5db8d9ecd6a87fec546516eb8a2c20eb31f22aead446bde888e5d8e8314373e82947f4e7f61a17e7ed8c62e65dfd23e618b202e5fce83be53031e4e51bf545e519b546e4cb9d88e4b06ecde485ba91e42b15fce403b329e31ab5a9e303b1d1e2acace3e29b2344e24d3f82e2409462e1d906c6e182da1be1693461e14ef3e7e0a2eb0ae08e32fbe0560425e01c9ac7dfd6b952dfc005fcdedfcd84
  | 7, 11 => 0xfffc5d93ffd52eb8ff6babe3ff0adcecfefc7330fef68ba2fecbfde1fe9888c1fe204b9ffd5aec58fcef2995fcd4e632fc9c7682fc792c06fc23983dfb97cd91fb48ea22fb28c0b0fb1d43cffaebec65fa82cad5f9c94e43f9b12052f97bbcf7f88a64e1f87c35dcf860be5ef83a85fff7aedcd5f78595cbf724aca4f71cb87a
  | 8, 0 => 0x1d6cc1251cca14431c4f9d401bfa5e071b7a5e6c1b2c93f61afe2ed51a8a871e1a69146e1a19358c19adf71318d249fc17beeb9216bebe4f168f19c1165c071915c9f8f4143b447a139e092c13741cbf12dcf80212afea6012621fea12034bf41148f4dd1134d98b1133706110fb98ac10bf01891082a12f0fc3b1df0f3ad1d20f3808bd0f1efb710dd52f760cd5cba30c773f860ab35a530a7c280e0a7b81a90a7084620a332f510a1fa6d609cffd8209b19a35090539cd07db97c807c4f17b06e1b524068a02260611f02b053879fc04e2615e03b7b6530335e21d02aad2c5025d084f02364b0c02073845012c952501203cb5011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x3739210536b8da2f3674907336703943353ad8eb351f28e7351a71ab3517af4534fd8f9434fa3e9534f241283415ef49340a2dc33380ffa7333debc032f7a62632ebe777326090e2321af59831e4c1ee31cd2cc2316461b0315793513152d1b92fb4642a2e8161812e4d59812e33970b2de250752dbc729b2d8692982d85324f2d3767d92c54b4db2bacdc4f2b7606152b61d0852adb030f2aa02e0c2a709c15298a64c928e43b1e28c93b4a2877513825eb3ab6254a64ef24ebbc0224b7414724582c842406283b23511c7e2337f35b217a73ff20fe59dd20e98c7920e76f1520d53b2f1f6c42e51f598dcd1f3737ef1f233dd11f1de2f31e7b260f1e6c691a
  | 8, 2 => 0x56cab36256bc14ea55ca6f1f55b0691a55432b3054faa4b654b439e854acda40547a381d52d9dbb35288adbf5259d3f64fb656414f8c4ec84f3dc68f4ddd2f934b8bd0864a225d604979bcf248c49ed04881287348729a87485d335648262bfc47aa8650479b573f4729fcca467d24f3451cc42c44a1f91244542e9c43baff444319324343007ac44273a13c426ce24241ce8a6741bedf3841a5e6104157e95441579f7d41063c8740cb0052404bf1993ff68f7c3f6bf1183f3c68383f22939f3ef803273ea9d6383e70b6583e26646d3d421e443caadeff3c82caf53c5a87423c1a0eb13b20111c3a93fdb639def1f939b588833958a0f3394fb8b4375cae67
  | 8, 3 => 0x6b6945db6ad2bbe86aad1ab56a49ed7c6a43e06669f47773694327da687be4eb686b79bd67fe436467c38335670c27f96673a3f365a9e55465a3f96a659bd6d4658d4dec6589e6d0653f8376648b31c7641f140363e0daa3632cf89862df2e22628e8b8f623d59bb61ef8f4561ea5a3f61c4ca09619d587e6176ff93616e6cfb615fcb71615cecf960de9ed7606bdc575ffebdc45faa0f485f0aed525f0070025efc72495ec4e5225e46c38d5e10b92b5d9313835d2960755d16d8ca5ccd19515c2d31435b642e405b0a368f5abc8ed05aaf22835a718fc25a659f515a3189ca59e3bf5459e10fc758afec95586cdc5d583fe4dd582c6ced5709eed656f6dacc
  | 8, 4 => 0x7bf5a68f7be224367ba151157b6994847b42f7367b34b1e67b0689127adff66a7a915ed17a72d5957a4f05177a4a86af7a32246e79fcbc3978bbf1df77cb535677a9b5ef775fe21d76f5200b768099a47610422375f5044775846a727546e97a7506df3b74b531aa74755ecb744b2fc67433b9e77432ac4a741b9d7c741abbac73ed845973d8428573d6544573c806ee739aba4d737fb8a67349f80672de8bd97265fc27723112c2722f1a6071e3484c716e180b712eded3706ee5426ffb47d66ff842d26fdeeb236efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66db13d6a6d9071996d7021b16ce1db266ca5b7746c7230226c3fb0cc6bdfc9916bd100ab
  | 8, 5 => 0x8fd5b8278f9deae28f07ff298e8a72468e6174548e158a828dbb17a38d7050208d4cfa1f8cf9d90f8cac0e998ca426748ca131358bfe1f158bd5dd3d8bbd1c568b313f378aebb8cd8abc432d8a80765f8a59084f8a31c075896c9c9e896c6154891d8b7388f3d1a288d988be887fc317879cb8be873abcfc873a781286ca8c49869920c3863e8dca862c0e7885d3cf8784a4eb09848e7339847d64f584515c6283f51b8583a7510f83a2a3aa8379858d8335bccb8319792382d244e081825f1681609163814eb243813494a080bf2f297fd0a08c7f4e6f717f3218677e66cd0b7e1902957df89e587ddf8e827dc3de7e7d8efbe07cd1c3137c6652a27c29ac4f
  | 8, 6 => 0xa854886da8249728a7d6ccb2a7b6a8d1a7b45779a7451c10a69ea38aa6132c8fa595d4a4a58c2264a54897d8a2dc573ea249709ba23a47c4a230c1eda1798e48a1227608a0d911b6a02f27be9fdffdca9e7fde839e2ebeaa9d9b0b2d9d99e6009d74f3089d5b548d9d4346a79d1eedb49cf9dcd99cf57c319c0081ff9b2729919a6fb1559980045f99601a5b99563c299953801d98a02c33980b9786973ed5bb971b78fa96d0746a96bfd52d96207c3895cf9faa95244d0694964da394354ce093ef512a92e93b1e92c712f792b76c1d9292db56925f47ca92271bc392251e769223913491d4f78c913f15cc90e558af90bff9e990bdf752906cc8fd904481bd
  | 8, 7 => 0xbd29a123bcfc50b1bceb6dddbcd86f7ebca839f7bca76cc7bc99bf6dbc61b383bc493651bbe65413bba1d803baf6b536bac7e909ba7e2584ba304ae5b917cd8fb91526ddb8fca74cb8d96746b89f86c5b883a0bab873dd03b7f3667ab6e81122b6b87180b54ee1f2b4bc9425b428e0a8b4005fd8b3f98d29b3a73663b2eae545b29d1a79b270e6dfb1c03c6db1b9b89cb1902a73b02a5e0aaf18598aade478c5adb40031ad5b52d7ad2b887fad0ecbffac905a35ac4113c9ac36fad4ac03c689aba938e9aba72f48ab8343f3ab658904ab5143c1ab24231eaaab0016aa8f5ebaaa3c91deaa0ea173a9dcb0daa9c4022ca8f285a3a8b166afa87d0737a86d7689
  | 8, 8 => 0xd2ef6187d2ef3c3dd220727dd170931fd134612bd1300d07d12c9509d037d80ccf7e006acf2bfc21cee4c0d7ceb0de56cdfdc547cd2c68a3cd221a8ccd087d4bccf611f9cbf453a8cbeb459bcb9ed109cb56f0a8cb510693cb4cccc0cb0bf4d2caff024acaea6e3dcacc134fcaada87dca5fb61aca247a61c9dc7472c9a9074bc9819739c963e4c0c93813c2c8d4d1d4c8056c20c6961c3bc666052ec665ab70c5d12534c4c3a943c4724e40c397ce49c35c2706c319c056c28895cfc2838668c2797b39c249bed2c2054b3fc1d0a481c1c961a3c1c7c6d9c1162fb5c01f313fbffa6377bf932072bf45b7d7bf203be4be46a967be447e4cbe3cff8dbd343ab3
  | 8, 9 => 0xe90c618ae7489cb8e7484ecae6c9add1e6c5ad87e6b6c017e682d354e605e7c2e5b9d19ce5b3348ae5439b84e5427ecae4f1973be4ee52bee48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e231d891e1e9a166e1daa23be18cd7c5e144e1cae052c65fe02ff8c6dfdf8bdfdfdc66f4dfae7212df80c0bcdf752a01df632782df4c7c1bdf14aed6deea97d0de745541de2301cddd4e61d9dd2676c2dccf8335dcae7700dc400327dbe4cf51db8df0b5db22e5a3da67937eda3e4308da3bba91d9d02d79d8a058a1d85ec19bd7575791d7202886d70629ebd6d9413cd6cc961cd621e117d58cc4afd57b2f68d4f91132d4950c5cd3803890d3360f72d303e22a
  | 8, 10 => 0xff4ee851fea82cddfdae81a5fc1715cdfba678c4fba4bd59fb8c9ad2fb7f6cb6fb443382fa8ae9a3fa46cffdfa15893bf9f4cbb4f9cf5244f98187cef7e6f7f4f7e43a7df7705476f6ba45b7f6b1a46cf6775773f6288c93f5fca222f5d284e5f589f083f50052a3f4a8c1edf498f3c6f4985f28f4063ffcf3f7ad9df3b5d1abf3af6996f2d80fa1f2d2750bf2cdd8a2f284aa95f2721ab8f1585dc2f1551f9cf110d2ecf0f52b22f0cb414af0ca0198f0af7675f09436ceefa70086ef56e089ee936416ee5c5056edd61869ed4cb68cec49cb77ec02065ceb94363cea52f08fe9b0e5b2e98d012ee92179cd
  | 9, 0 => 0xf4ea3e47dec9a6b6ddcd7784cbc2a3a1c2f82f95b2f317faaa179779a31aba409222e7707be7163e7b9511f563e0daa3586cdc5d4d8b8bdc3d421e44343d60ba31caa44b2eaf12402a92cbe4227957f715d593211467593813753dcd12859ef0120d0f3e0a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84100
  | 6, 0 => 0x20081000002104023a422106020000040102000004208000000210401304202a60394210c9301000002008165084324c040000108206000008410000000420800000010040800001082000000084103000002008127059450c0400001082009c16514301000004208072105410c04004a10840800000401024c1080a980800002104000000080204002508420400128421020000021040f0884212602d921094304
  | 6, 1 => 0x4212840800000401020000042080000002104000000000004000008410000000420800000021040210422126020000000002000002008100000000014004a1084080000084103
  | 7, 0 => 0x20a20100800000000140084212402000681520100014031008000a30480400001082080000012105000000908280118008804000000420a00000021050030042100800001004140000100208000000610500108401008000000000c00000000040000000002000000b0820000001841000000000040000000000000000000180000000014000c814402000000000400000050820000020041000000000000000040104
  | 7, 1 => 0x408200098008804000000000400000161050010a421008000000000c0000000000000640620100000000018000000841400000000040000000003000800b10080000000014004290840200000000020000000002800000544100000000004000080e2010001407100800190288040000000006000280e201000000a882000000000100000000006000180220100000000010000a018804000500c4020000040104
  | 7, 2 => 0xb08280000000008000000000a0000094104000000b082000001004140000000002000004010500210849008000000001400001082000000000005002300a90080015038804000001420800028c1201000000000180105028804000000000a0004802201002108490080015028804000000000800000841040002a031008000a4008040000000004000540620100000010820000040041000002002080006412201
  | 7, 3 => 0x1082801050548040082a084020000000004000004a08200000028414000000000a0000000005000000000000000100414008001c40200621052010020a8210080084100804006c880402000000000000000000010000004841000000000040000002105000040b1008000000000c000502c4020001900201000000000000000018414000502c402003649420400000420820000010041000000000040000016105
  | 7, 4 => 0x280184254804000a82c402000480e201000000000280000000014000000c20a002000a2010002403100801842548040005024402000000000000000200828005902880400000000080000002105000000508280000250410000900c4020030412201000000000280000250410000000420a0006412201000000108280000200410002c8144020006815201000000908280109008804000002a2080062105201
  | 7, 5 => 0x100012400804000000000400000000040021203100800c1424804000000000a00610c1201000322a1008000000001400000000060036500201001300a9008008400880400420144020000000002000008008200180424804000000000a0000000005000000000100084028804008c1824020000040105000002008280000000008000002a2080000084104000000000280000000008000901c402000000a104
  | 7, 6 => 0xb0828008405480400c22124020000100104000000508200098018804000002c20a000000000000100071008000610080400000000040000084104000008008200000000008000000000800260062010010884100800000544100000000000004240e201000002008280000100408000002420800304122010020a0910080080018804000002c20a00000161050002a091008001a210804008002c4020000084104
  | 7, 7 => 0x32a40100800842508100005080402003648020100000050828000000000c0084a004020000100104000002008200000000004000c80c4020000000002000000000100000000014000000420a0000000002000000000100000028414000001420a0000000002001302a90080012058804000000000a0036500201000000000000000058414000002c20a0021484201001302a90080012058804002001c4020000000001
  | 7, 8 => 0x40058804000008020a002101220100000000028000010041400000000080000084103000000508280000020410006c8804020000006104000000000000080058804000008020a000000000300000200828018430480400000000060042416201000000108280000000004000000c2080000000000000000908280080048804000008020a000000410400000000010008440080400000000040000006105
  | 7, 9 => 0x108011008000000000c00001082060000000000000000000100000000004002c00440200064542010000000001000000000080000000000000640a201000000000280180058804000000000600028022010021240100800000000100000000002000640620100000200810000000000c004a92840200000061050000080082000000184140000000004000000000500108091008009525080400ca8804020000000005
  | 7, 10 => 0x200810000000001000000000080000000002000000000180000100414000002420a000000000000000400820000021041000200244020000084104000000b08280084100804000010820800068c12010002a051008000000000800000000060000000002000000b08200084200804000002a208000000000200108849008000000000800ca982402000000000000300421008001925080400000242080000000004
  | 7, 11 => 0x20000000001400000000040000006105000000308280000048410000000c20a000000210500000000000000000000c000000000a000000000000000000028008432480400000000060000000001000328a10080000018414004201c402001640a2010001480100800000000080000000004006010520100000000000000000000c0000000006000000a105000004208000000000008000010820800210c1201
  | 7, 12 => 0x328649008000000000800c420a402004150420100024011008000a048804000000000a00650c9201000000000280184424804000008020a0000040105000000308280180058804000000000a00068c1201000140910080115450804000001420a000000000300212201008000010041400000000060000040102000004008200000008414000002420a000004010200000090828000025041000001082080045514201
  | 7, 13 => 0x28000000841000000000000000084100002120510080000100408000a824402002101620100000000028000000000000000000060000040105003084090080000000004000000000a0000000005000000000280058054804000000000a002600220100000050828000002841400c2102402000004010400000000018000000001400000000060000100104000000000280098054804000000420a0021100201
  | 7, 14 => 0x1084010080195100804000102c40200210c920100000000010001901880400c002c402000180220100000000028000000000800000000060000000000001086490080084028804000000c208000000000400000000028000000001400000802040002840201000324a1008019540080400000000000000040102000000b082800002104000000080204000000000200000000010000000000c00400144020000000002
  | 7, 15 => 0x200828000001841400000142080000002105003088490080118008804000c814402000000000500000000010000004841400c22124020000012105000000000100000000008000000000a00000061040000000000000d9400804000002420a0000040105000344210080000000010000002c20a000550920100000000020000005841400c418240200068842010000042081801802108040009200402000080e201
  | 7, 16 => 0x200828000000000800002002080000000002000000000280000048414000102c40200000401020000000002800060388040000000004001651420100024071008000000001400000000080000084104000000000100188304804000301c402001651420100000000020000a018804006080c402000000a105000000000280000000000000000420800000401050000000002800c101880400828044020000084103
  | 7, 17 => 0x1820b100800000584140000004208004140e2010002a0710080000000008000000000a0000000002002000710080000200410000520040200304062010020a031008008410080400829824020005406201000b00a900800000000080003200402000000a104000328a10080040048804000000000a0000000005002300a9008000000000c000002a208002001220100108841008000000000800000802040004909201
  | 7, 18 => 0x2300a90080000400410000002420a004150020100308649008000000001000000000040000012104001088410080000000008000010820600000000030032a801008000000000400c2192402000580e20100000400820000000000c0000000004000580e2010000000001000000000000042004402000000a104000000000180006058804000102c40200000000020032a609008000000000000000000040001816201
  | 7, 19 => 0xa82a9008000005841000000802080030416201000002008280105058804000001420a0005416201001000710080000000008002a0aa402004001620100000000028000000001400c420a4020000000005000000000200000000014000000c2080000000002000000000280084250804000000420a000008410400100031008000000000000ca900402001640a201000000000280084420804002c8144020000000003
  | 7, 20 => 0x42081801183048040000000000001600220100108071008000000000c0000108200000000000400000030828000000000c000000c20a0000000002000000908200000018414004201c4020006412201001080a9008000001041000000000000000000005001080110080000100408000000000a00000401050000000001000000000080000000004003648020100000000018008430480400000000040000000002
  | 7, 21 => 0x1084a1008000000000800000000040065500201000000b0820000000001400000042080000000002000000b08280084304804000008020400200162010020a4210080000100410004202a4020000000002000000b08280000000014000002c20a002110020100000050828000000001400001082080000000003000000000200000000014000000c208000000000000000800820000020041000829004020000000005
  | 7, 22 => 0x4208200000048414000000000a000008410300000050828000021040c008c908402000640a201000320310080040038804000000000a000000000500000420818000000000c004202c4020000000005000000000280000000014000000420a0006412201000000b08280084058804000000000400018402010010809100801084248040000000006002109420100014011008000000000c00000802080000004102
  | 8, 0 => 0x280000400404000000000a0000081101000000b08080000000008000000000200000811010000080080800000000080000024208000000000500000000010000000000800000000000000000005000000000200000028414000000000a0000000005000000a880800000000080000000006000000210500000000028000000000400000000040000000002000000000100000048410000000c20a0000002101
  | 8, 1 => 0x200000000014000002c20a000000210100000030808000030440400000042020000000003000000908080000250404000000000400000c1101000004a08080000000014000001c202000000000100000000018000000000800000802020000016101000000000280000018404000018220200000c510100000200828000000000c00000000080000000004000004208080000100414000000000a0000000005
  | 8, 2 => 0x6088080000058404000010820200000c1101000000b08080000054404000000000a000001210500000000028000000001000000000020000084101000008288080000048414000000000a00000000040000005080800000184140000200202000000610100000420808000020040400000000060000000002000000000180000000008000001c202000008010100000000020000000000800000000060000000005
  | 8, 3 => 0x4208200000000008000000000a0000085101000000000280000058404000000000a000000000200000000020000000001400000000040000085101000000000180000058404000002a20200000000050000000002800000384040000004202000000000100000000028000003840400000000080000040105000000000000000018404000000000a00000c1101000000000180000000014000000000a0000006101
  | 8, 4 => 0x2800000000100000004208000000000100000200808000000000400000000040000084101000000000080000000014000002c202000000610100000000020000000000000000000020000100101000000000280000000000000002c202000010010100000070808000000001400000000080000000005000000000200000424404000000c20a000008010100000000028000000001000000242020000000005
  | 8, 5 => 0x8000000000c000000000a0000080101000008008080000018410000010020200000000040000005082800000000100000014202000000000400000010808000021040400000042020000000005000000508080000210404000000000a00000121010000007080800000484140000000006000001610100000010808000000000c000002c202000005410100000420808000001840400001822020000040101
  | 8, 6 => 0x200000000010000020a2020000000005000000000180000008404000000000a0000012105000000000280000404404000002c202000000e10100000000028000021040400000142020000000004000004208080000018414000022a202000000a10100000200808000005440400000000080000006101000006088080000000008000022a202000000210100000000010000000001400000000040000000004
  | 8, 7 => 0x508080000400404000010a2020000000005000000000180000000000000000000000000000050000005080800000384040000004202000000a105000000000280000000010000001c2020000100104000000108280000000010000000000a0000108101000000308080000000004000000420a00000000050000000002800000184040000182202000000000300000030808000000000800001822020000015101
  | 8, 8 => 0x80000000014000002c202000000a10100000828808000005440400001082020000100101000008008080000018404000000000a00000c11010000001082000000000040000000004000000000200000090808000000001400000042080000000002000000000100000058410000008220200000000030000000002800000000000000000008000001510100000000008000010440400000042080000080101
  | 8, 9 => 0x10000005840400000000020000016101000000000280000018404000000000a00000c1101000000000180000008410000002a20200000061010000000001000003044040000000004000000000500000868808000000001000000242020000040101000000708080000414404000008020200000000030000000002000000000080000128208000000000400000050808000000000c000000000400000c1101
  | 8, 10 => 0x2a88080000028404000000000800000d5101000000000000000000008000000000a0000000005000000308200000000010000010820800000d51010000000001800000544040000200202000000610400000400808000030440400000000080000015101000000908280000000008000002c20a0000006104000000000200000000014000000000a000001610100000030808000005841400002122020000080104
  | 8, 11 => 0x908080000000008000020020800000000000000000002800004544040000000008000000000200000000028000001841000000000080000000000000002008080000000004000002c20200000000050000000002000004004040000004202000000000100000000020000000000c000000000a00000801010000040880800002004040000108202000001610400000000028000002840400000000000000000005
  | 8, 12 => 0x20000000001400001002020000000003000000000180000048404000002c20800000000030000086880800000000140000000008000001510100000000028000005440400002002080000040105000000b0808000000001400001082020000000000000000000200000210404000000000600000000040000080082000001004140000000004000008410100000000010000000841400001082020000016101
  | 8, 13 => 0xb08280000008414000000000a0000000002000008208080000000008000002c2080000012101000004008200000000014000000000800000c9101000004208080000424404000008020200000801010000007080800002104040000000008000010910100000000018000000001400002002080000016104000000000100000028404000000c202000000000400000200820000030440400000000040000016104
  | 8, 14 => 0x420820000000000800000042020000000003000000000100000210410000000000a0000100101000000508200000000014000000000a00000841040000005080800000544040000108202000000a10500000000000000004840400000000080000000005000008208080000200410000002420200000000010000020080800004104040000108202000004010100000420808000020041000000000060000012101
  | 8, 15 => 0xc000012a202000000a101000000000280000000008000002a208000000e1010000000001800000184140000108208000000a1010000000002000000284040000080202000000210100000070808000000000000000000080000000005000000000280000000008000012a2020000016101000000000200000000004000000000a00000801040000000001800000000140000024202000000a101
  | 8, 16 => 0x200820000005440400000000060000000005000008a08080000000014000008020800000000020000000001800004544040000100202000001210400000208808000000001400000000040000000005000006488080000100404000002c2020000015101000000b08280000048404000000000600000c9101000000508080000000010000012a202000000000500000030828000000000800000000080000002101
  | 8, 17 => 0x28000000000c00000242080000000001000008a0808000000000c000000000200000000050000007080800000284140000000004000010d101000000000100000000014000000000a000000610100000000028000010041000001082020000006101000000000080000304404000000420a0000000002000000000280000028404000000000a0000000003000008a08080000000004000002a2020000000003
  | 8, 18 => 0x84080800000000080000024202000000000500000000010000000000c00000aa202000004010100000050820000040040400001002020000000005000000000200000000008000000c20a000000a104000000a8808000000001000000000060000012101000000508200000000014000000000a0000040105000008008080000000014000020a2020000040104000000000180000018404000000000a000000a101
  | 8, 19 => 0x2000004344040000004202000001210100000000028000000000800000000040000015104000000508280000028410000002c2020000040101000000b0828000043440400000142080000000003000000000000000000010000002420a0000015101000000a88080000008414000000000a000001210100000090828000000001000000000080000000004000000000000000154404000000000a0000012101
  | 8, 20 => 0xa8820000000000c000000000a00000000050000000002800003144040000212202000000610100000400808000030440400000042020000000002000006288080000000014000010020200000000010000000001800000544100000000002000005410100000090808000000000400002022020000100101000002a080800000000080000202202000001510400000000028000000000400000000080000015104
  | 8, 21 => 0x40000024208000000e101000000000100000250404000000000a0000012104000000b0828000000001400000000000000084101000000000200000100414000000c20200000c11010000009080800004204040000024202000000000400000070808000000000c000000000a000000a101000006a88080000420404000000c2080000040101
  | 9, 0 => 0x400000000020000000001000000000080000000004000000000a00000000010000000000800000000140000000002000000000500000000008000000001400000000020000000004000000000200000000010000000000800000000010000000000800000000140000000002000000000500000000008000000000400000000020000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 9 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 63 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 63 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_784 : ∀ i, 784 ≤ i → i < 786 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 784 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 786 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))))) (range_split (range_split (range_split (range_split z7_400 (range_split z7_416 z7_432)) (range_split z7_448 (range_split z7_464 z7_480))) (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split z7_544 (range_split z7_560 z7_576)))) (range_split (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672))) (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))))))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 488 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 488 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 37 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 37 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732439862260628875431146209280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102618__k11_aux

theorem PEqualNP.Outside.V_meta_102618__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732439862260628875431146209280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732439862260628875431146209280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102618__k11_aux.upper, PEqualNP.Outside.V_meta_102618__k11_aux.lower⟩
