import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101089__k11_aux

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
def goal_124 : Nat := 0xfff0ff00f0f00000ff00000000000000fff0ff00f0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffccffcc88000000ff00000000000000ffccffcc88000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcffccf0f00000ff00000000000000fffcffccf0f00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcffccf8f00000ff00000000000000fffcffccf8f00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (28, 60), (28, 92), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 84), (72, 104), (76, 92), (76, 108), (80, 84), (88, 92), (88, 120), (96, 104), (100, 108), (100, 116), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 24, 28, 28, 40, 40, 44, 44, 48, 52, 52, 68, 72, 76, 76, 80, 88, 88, 96, 100, 100, 112, 112]
def r2sG : List Nat := [84, 56, 60, 92, 56, 104, 60, 108, 56, 60, 116, 84, 104, 92, 108, 84, 92, 120, 104, 108, 116, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48500052612152, 83752337553512, 57365267764280]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x21e0e213
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000001100110011001100110011001100110088880000888800008888000088880004400440000000000440044000000000202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3e03f80370fec70e1e0003c0c3766fff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2bfb4f73fee75ebf394fd9cf766fffca9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (26, 58), (27, 59), (27, 91), (34, 98), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (66, 98), (67, 99), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (82, 114), (83, 91), (83, 115), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 98), (96, 104), (97, 99), (97, 105), (112, 114), (112, 120), (113, 115), (113, 121)]
def r1sG : List Nat := [24, 25, 26, 27, 27, 34, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 66, 67, 72, 73, 74, 75, 75, 82, 83, 83, 88, 89, 89, 90, 90, 96, 96, 97, 97, 112, 112, 113, 113]
def r2sG : List Nat := [56, 57, 58, 59, 91, 98, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 57, 58, 114, 59, 115, 98, 99, 104, 105, 106, 91, 107, 114, 91, 115, 120, 91, 121, 91, 122, 98, 104, 99, 105, 114, 120, 115, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [47396228393016, 98214919419995, 82648514639970, 82580064057435, 46567299703608]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 2
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x847dbaec2d4fcf5f
  | 6, 0 => 0xc71ce7d4b25c85777dacd9be739f5dad60d528e8595bf14b569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303030303030303030303030303f0f00000f0f00000f0f00000f0f0000f000f000a000a000f000f000a000a00f0f0f0f000000000f0f0f0f00000000f0f00000a0a00000f0f00000a0a0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0000000000000000a0a00000a0a00000a0a00000a0a00005050505050505050505050505050505f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aa000a000a000a000a000a000a000a0000000000f0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x465105432105
  | 6, 0, 0 => 0x46280f64621e064621d06c46210646218064621b066218a0646189064628706
  | 7, 0, 0 => 0x4621806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff381818783f0ff01f801f0030d007f9aff0001fffe0f03601f801a00f8f807f9f00c7e7e787cfffffe00000
  | 0, 1 => 0xc7e600000c036019001a33c92a699a5ff36d5ffffa0030d00661a00fffe0001fff0707f8060cc36d59665a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa281818783f0ff41faa9faafaf8bff9fffadbffffeff0ff41faa9faafaf8bff9f55d7e7e787cffffff45570
  | 0, 1 => 0x55d7e745070c076419221a33892a699a5fffffffffff8872d09661a0052400001055050740060cc76d59665a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 86), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (96, 104), (100, 102), (100, 108), (100, 116), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 72, 74, 76, 76, 78, 78, 80, 82, 82, 88, 88, 90, 90, 96, 96, 100, 100, 100, 112, 112, 112]
def r2sG : List Nat := [84, 86, 56, 58, 60, 92, 62, 94, 98, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 58, 114, 60, 116, 62, 118, 98, 84, 86, 102, 104, 106, 92, 108, 94, 110, 84, 86, 114, 92, 120, 94, 122, 98, 104, 102, 108, 116, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [110149643679848, 85959984298088, 48500084990520, 85891534174292, 59572880954424, 85994344036450, 46567350752312]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe275b629
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d1989b57018afe4f4e77c76deb777b35664900c2cb47cb6308
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000111111111111111111111111111111112828282828282828000000000000000055550000555500005555000055550000aa88aa8800000000aa88aa880000000154015401540154015401540154015402828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa000155540001555400015554000155542828282828282828282828282828282d0500000505000005050000050500000aa88aa88aa88aa88aa88aa88aa88aa8800000001555555540000000155555556a802a80000000002a802a800000000000000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7416f067216e067426d06742c60674b21064216a06749160687421667426056
  | 7, 0, 0 => 0x7421606
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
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
  | 0, 0 => 0xff00007fffc0003365b9b33ca1c01e7000000383f801fc00ff00000066ffc0003c7e003fcfc1c01e778f0bcffffffe000000
  | 0, 1 => 0xff0e07ff00c0c7c07fe03ff00e3fe18870f430000001e000f300fdfee6ffff803fffe0000ff00000000ff000000001ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffa95cffffd7097365b9b33ca5c57e750a0a8fc3fa8dfd54ffafa95cefffd722bc7e0affcfc5c57e778f0bcfffffff52aba3
  | 0, 1 => 0x750e07d400c0c3c057202ab00a3a818870f431415a8de140f3affdfeefffff8015a8c0000a38aa1582bff170000000ad545c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb1348241
  | 6, 0 => 0xd37497c9a2731a4ea17fd5a814e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc4100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (82, 114), (83, 87), (83, 91), (83, 115), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 98), (96, 104), (97, 99), (97, 105), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [20, 21, 22, 23, 24, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 83, 88, 88, 89, 89, 89, 90, 90, 90, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [84, 85, 86, 87, 56, 57, 58, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 85, 86, 102, 87, 103, 104, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 114, 87, 91, 115, 92, 120, 91, 93, 121, 91, 94, 122, 98, 104, 99, 105, 102, 108, 116, 103, 109, 117, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [51811521882168, 111408655853666, 111253467052136, 86995357809748, 55363526943544, 98197538231387, 91393537357915, 87063807670376, 57365284607288, 86995357546587, 98214718497371, 124447605667944, 110287669389666, 87098167408738, 91600468857947, 86995357939796, 124568435648610, 91393404057691, 111438720612450, 49603908692536, 60607682015800, 97991379801179, 46567366812472, 98058923948136, 111184613357653, 85891551017300, 58400068821560, 111408655841378, 56261478208568, 110149659605352]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 37
  | 6 => 650
  | 7 => 2360
  | 8 => 1060
  | 9 => 53
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbe85acc2ba0180f7
  | 5, 0 => 0xfa03c8cbf7c00a84e93adf91de62727fdda96263bb7fc814b73dbe3cab1241b8ab02de85aa40223c9d903423976b6cb8935fa1448ff8bae78e1ab6d38c3ecd188a3d9c927d36a76379fb14f5713606f56e3493126bf11c84687974bd65d3951465925fe34b290b92473ff95446f0b86a4275e2284233a19234df94852964e3bd257bd17f16d98eba151d1a9a0976e12300269a54
  | 6, 0 => 0x18b9105b18a5ed3b188f9b1a180b0ed617f6bf5a177abfd5177737de1635d0fb15dd05c81484cce013daa5601392437d12f62ab611cc76e711bfa18011385e011052256b105136df101fb9ab0f23844d0f16fb550dc085b70db140450d26d29b0c3ec9090c3c65bc0af992d80ac74b810a6fd1770a54a2140a2f024c09d210e409a901a909976c81095b2f3f0956926e093dc05d0889034a086b5339082f539706b133ab0686bf39066e36ea062d3ccc05d05d280528fa0b04f9082204bec3ef047c4d1004678400045df0c904496a9d04426fbe03eb20ac02c2dc6c02146de901e21a6a01dca6b401c6b55201c3407e01b1e65200ef3da80072688c003fdc58
  | 6, 1 => 0x344097ed343dad4b34294e673411b51633dcda25338d46a2333a4d7733141ce13310a8c532c248e1327ad12e326d984e309eb654300a0c6e2fd762572f2796872f1d73d62d405aef2d3bc3902d072a8c2c6866752c42ae5e2b8cb48f2b69f9332b671f402ae781322a17a9e1295748b12953a6e0292fe42a2897d139280315b127853c9a27458afa272e7a4127027e9726ff8d7826aa19b325c745e925b2dcc5252c62dd24d2b392232f8d6f232d7dfd2318d7f72282afc52266ce1e2202e4a921fe232b20cf87b7206e0105205faeac1fc6469f1fb9fc2f1f8dc9211d7b59ca1ce117df1c7ad31c1c76351e1c5b0eaa1b84ce9d1973f4e71932d25b192461a7
  | 6, 2 => 0x49c7fa9a49aed6e9498462774952e1bc48f605b448ec213a483cd3db48089ca84793156a47672ce4473dd5be46fd14e246d9b8fa4665d3b7465e23e245dfce3845d2b7ec459f9f024569cf7e456212134560f42443f4dc66437b918641f8eb4d41ddd31441a5d81440f38e0f40b2543e4028763540189f643f4582c03f2118233ef79b673e9368923e39be113dfea3b33d7ec24c3d0b26143d0805a23cc953333c86c25d3bb248d73b9d8f363b8999d33b0931a23ad205173ab1e5793a0aeec539a0d22d392213d638967e5138415d7f3819da1637843ee83701c37136dc8fa3367d5539362c13cc35ce7b7e35c52ac33521d7ae34ded4b234819b06347aa6c6
  | 6, 3 => 0x5fd774765f928c455f246dd65e026ef55dc6a3485dbb547f5d89965d5d6400475d3febd55bee87b95b9e83835ab14da35a3aedca59add937597edc38597a0dc1597348425960bc74594311d4586a01e5585bed0c5798673c5778f9bc5716337856e9e3da56be312556932483568bc85c566a323c563b4f6555a3f941555713525497329d54767eba545903ac522f309251f681f051d1490751739cd8516e30e9516e0114506ff16e50365cdf502e37ca4f69f53e4f4bdbdb4f3f80cc4e96d5f94e7db20b4d9787324d90b98f4cdf17f24c7c47d04c3b639b4c21a7304bf5caac4bf1aee64b80e3004b62c99d4b06844d4ac4a97c4abc29ab4a722e714a473620
  | 6, 4 => 0x7c19726d7bea158a7bcd63687ba3a8107b2b14167afa212579a2940b799b9cfb7995f4ac797c3ef17951ca7f79137e29790245a678bcbed278bbfedb789afcba7889620277e0581a7761247376582989757f733b756cf2637456181e742ba3ac7257d219722539c571ec3d3470a7d5e7706d05e07009635a6f1c74b16e6fefcf6e1f64fb6e1b49356df0d4c36d626c4b6d4d492d6d26e2846cee43cb6cd9123f6c54ebef6b4cc2f86a7b230b6a4fb5046a3236f769ea25df69a616b4694e8b3a67e2c25467d056d06796dfc1676024b966a3d83b65667e07644dd36c63b6a3d7630d801462a6305d628b6c5f6252108461d3528360cce5f660a975a860729c99
  | 6, 5 => 0x941b8b30941383c0936d94ac932055d592f82aa39268fa2291cbb4bc91aec747918796dd915510a09108ebf790c15e3b90a210408f16e5758e7e863e8e606cdb8e2291118d2143c68cdb9e198cb8fe028c9852738c4f117e8bf3a8f28b063fe68a9b56bb89e13a4389c79990896a1809895bc720890e09fe88cd728a88b44727886772bc882324b4881f920187e3e4d687a89f428798f628873bdab68730f33686b1080586ab070d86891bbe861be3b584e153e384961446843d21508390349c8243325481dad569817b91c8812efffb81229925805a8623800194d27fd0c8e67fac04867f54d1e87f1426547ef885c97df1358a7d3aeaa57c866a6e7c1fb714
  | 6, 6 => 0xad2fda35ad2f344cacd3e508acc84e18ac7fdd07ac0b3de5abd5e041abb77940ab51d177ab28479aab17a117aae7261daa4cbf03a8f51b0ba8bdc5bda7f6a02ca7dd2f69a5f30a30a5c31147a5627e44a552521da50cc0e9a4d4b37fa3a52c17a2f0284ea2d21e4aa2221114a169a27da15ff497a13dc0a3a1134c31a0d9c6d0a08c2960a03c5d079fc7505e9f6484f49e98b8de9e5410939e5013359d6e3a5c9d54ae659cc9ddf19c731d839c70a2279c639f229c318bbf9bca1d949bbf8efb9b7b64ce9b15609f9a26c2a799c0bac49928b301989d504498878fe99872dbd29854dd2698168c4e97f2084f96d51bef95c8a7cb954e3bd594f379a4946ba452
  | 6, 7 => 0xc69da9a5c68e8360c67c1e4bc5cf0c20c463debec45a67aac405e489c3e3d5a9c34a0c9cc289b0abc224615dc18e893ec1837241c1229f1bc11ed75ac11182b6c0085e77bfd86ed2bf97d4abbf6d6039bf5f408abf446e33bf3a48bcbf191d62be5b260ebe28b754bdf3b7e3bbdce0babb24717abb1c93a7baf70ee5bae746eeba1a5619b9f8ae9fb9d0f8b7b96108cfb925c773b914be73b8d8169eb8ab96dcb7da06f8b798594bb717df84b55bddd2b51b6280b4b3c42eb422bbd3b37eaaefb37d4853b36aa91eb3444b07b2eaf88ab2536edab21a17efb1c02771b0927f6bb068ef45b016a859afd64d15af807e2eadca4d7dadc8396cadb63f87ad522c33
  | 6, 8 => 0xe2822864e27c3b7fe23de9b1e234567ae22ebf9fe1f8ed3fe1cc864ce1afcd10e18c7c1ce140517ce0f44f64e05251a3dff41b2edf666a82df4548b4df2a8fc8df1f77e8dec35cedde71a2feddb95492dd6cff99dcfd423ddcef4dc7dce21512dcb402cedc068f6edb853327db2f4f35daca562fd8a0ecc4d8746a21d7d71b6ad755cef8d7300179d6ddd330d571bf95d44dcf11d4388bead2ae8cd4d2ab1080d1ef791cd0d1bb59d0bca9ffd092358dd05236c3cfb6a140cf7bc682ceeaff33cec1fe42cdff7a90ccc95249cc992fd2cbc55268cb78c11acabceb9acab14746ca7cc346ca51d827c9aef955c9439cb4c93cede5c9397407c8ba0071c883443f
  | 6, 9 => 0xfc7cdb1bfc1e5390fbbd806afbb77e2efb3c1ad3fb2d7e1bfa31745bfa09fe97f9b0facef8bf57faf7d6ccbbf7613781f74b0d6af6b9ea7ef5d78a13f5389e9af4d82723f490ecd5f4858909f423138cf3cec7c3f3b36b79f2d0d840f2bbcfdcf210cc6df208b4d6f1864492f12c9683f12b7a0df1108a6ff0f57b6ef0eb1e4af05f9828ef7d8045ee46e8e8edf2998cedc8251aedc4807eed8d7512ed76d2aced0c6930ec4dd034eb725283eafacdc8ea8f5354ea8d62a6ea28a88bea1b5f7dea09874ee9403c0ae8dffbfae80e3787e7d256bde7ac0757e704dad0e617d1dde60d6ff8e5806296e4c351bfe487995ce38292ace34217c4e2cf6dd3e29529a0
  | 6, 10 => 0xffd94a5aff44c4e2ff28d048ff252d11ff18e816fee36b8bfe99ad84fe50707efd82576dfc8ff7db
  | 7, 0 => 0x7392e7e072f7f9a070a077a0704105306eb86ba06e6a5af06d5343206d3820c06cb4f9006a7373d06a58873069ee05906931115061fa530061c45b505d95f5205cb050505b5f86d05b0d54a05433d8905356f3f051f44d704bec3ef0484cc9b047e33be046b9328045ad592044f8bc2044817e303fae0d103e9481203d7999b03bc41f303b4ae7b03ac647f037b8987036ac18803652a72034829b80313303702faa2e102f1115b02ebf61a02e3c52702d6b59702c3a51a024a6857023088800217f6ea020f2afd01d9bbc601cb171101c8edaf01c7c30c01c0a2e701844485016eee0901261974010c7b6f0104198300bd337000a6187500a4a32e0026efe0
  | 7, 1 => 0xd634f9d0d1cb5990d1c85c60cf472090cde70a10cd582ae0cd3c1610cb1462a0c8d03de0c774c3c0c7135af0c5044100c3a54940c33e2950c22cb6f0bda75390bb538790bab3c220b9a2f320b802fe30b67d7a50b5267ab0b37ca880b0bcbd80af992d80af567840ac3c2f00ac27edd0ab1d04f0a91bd830a61ec200a606dbb0a5779500a4866b60a35e04f0a16031a0a15f3e70a03363809ff173d09cbe13e09a901a909928d3a098f4acd097f32020955fa560935c21c0908571508ff05a508b4d95c0894db8b0891d3ec087567170863fbfc085d631f0854b3340846faa108439c0e083dc17407f0224907dca6b807c8a35407c812d807b3f6a5076ca8b5
  | 7, 2 => 0x13db80c413cca60e13b644a213b0aa6913a5768b137d159a13525e14133f340b1320e2ab132087721313846d130fd46b1302a2501302902812a19c30126cc616125c2d3f12468c381217d09b11d6327b11b5688e11474bc31145213711427efe113ef7131139a35a1129b4bb110d86001100ace410ffcc9c10fe772e10f75cf310e836ae10c2f505109bab8d1092fa65107ee145105b5a67105286ac101fb9ab0ffd77280fd243600fb004e60f944e600f6004aa0f4dab8f0f3ec5f50f3775340f2360c70f1eccfe0ee0f71e0e9ae28d0e977a600e6fa2b50e34febe0e3120a60e262e370e2613790e18e35e0e150fb00e06ac340daa57250d9699ce0d65691d
  | 7, 3 => 0x1a6f1cbb1a5e9e631a4084d81a3cd7d11a39ebfb1a20c47019f6988819edad7f19a027c11979665919574436195637951910df2a190d62d619011df918c2ec0818b82046184dc4d1182d10ee1815c0da17fc2e0c17f82e6017e67a6017dcf0d8179f56e0178e88c91784a5ec1776e90c17643bc3175f864b175e0d3117294bbb16ebb48e16ac913716a86d3f16a7009316a5f85a16672ff0166030cc165ad6cc163044fe161f05b6160187df15efc27f15e7beba15e1007b15c9631715b7a10e158ea45c1557faf41536f5a0152e33751527cf5b152450981506e03e14eff6b114e9bf2214cf928c14c07eb114a557e014a27132147ae8ee13fdc17713fbf5b4
  | 7, 4 => 0x20a9d5a320a3fdbf20917237208cfc252086e9f0207ba2a3205b4efb20525893204a2fe520404435200418631ffdbfd21fb56d7a1f5c86281efb0e661ec773911ebb6f221e9b53ed1e54eed61e2997161e22fe391e15127d1e106b711e0e51b91e01f7391dff544b1df8bd821db97ebd1d74b63d1d6a60901cf51ab41ced1ce61cdfae901cdf080d1cd19f961cbc460c1caf01861c98c68b1c7cdbcc1c71e4881c546d421c402d061c355ec21c2ac9171c1fbec51c1b4f211c0c404f1be5404a1bd8fca61bd616b41bbca6341baa94c31b9301401b8667f21b71347e1b6db82a1b56186d1b436b241b1bdf051ae187861ae00c811abab8251a8af6b41a82b8fc
  | 7, 5 => 0x2829122c27e6ad5c27e586f327af3d69278b7ca52773b8db277030e427458afa274327e3273ffb7f27240e7a27081a1826e3691a26dda5a626c4124826b70f43268b5817267a268c26668a4326566d8426360693262083962608a2b82604191425fb628a25c8bcd825b1f571259602d1258993a225771f2b252dcab1251ff9a024a7126b246cacb8245a8f7724226c1b2415a74623daaaca23aa1506237f6d082351a01d233bb589231f07da22ee679722e8322522db000a22cbbd5722a1d944228314d122776461222e29c821fd997521f97daf21e8668921b89a8621af3d44218bec962174f9112141864720d44a1520cc784520beddf120b904b820ae5540
  | 7, 6 => 0x2e30869a2e2d98992e1d54c32e1b1a982dfeff862df55b692de8c92b2dd1e7c02dbddca92da28bf22d8fa4172d4a41062d1ff4002cfe0c6a2cf1b2a32cd3970b2cc663a72c46766c2c2442da2c0bc31d2bf82b272bc18b0f2ba56a5f2b92157d2b895bc02b6ded562b57f9062b41ce8e2b33cd122b067f2b2b00915b2ae9ebb22ae907422adb17f52acc7b582abf78532a994cca2a838c252a71b0ff2a6230c02a5c92ff2a23f1f72a1bc42929e3487529c92c4f296ceded2931c029290b1ed12904cf2529018c1128fb3b4428f4c9af28e7344628da5ab328c82b4228c747de28b6c2d828b48a2f28a985ec28a03c072891e9e228727a44283e33262839bed8
  | 7, 7 => 0x34f5a8ff34e5111d34c0a98034b1ebf234a6bbf33489fd6b347ab70e3411b51633b070ed33a2557d33a14aa8338ca33333754981336bcf1033689a1a3352c3963315346133141ce132ff6be832ccb9a232c545dc32958d9432865e7f328181fc327dfa0532698501325fc724320abe7131fa49f931db9e1631d5f72f31d1db6931c4d86431b1172131ac721c318250eb311bb3873109063e30f8a76830ea050630de91cc30c1874830be633530a4d5ff3096061d305d900f304fadc830304683300855542fbed9f72fa77c282f81dc8a2f4f3ae72f40cafe2f3605002f3496002f30353c2f1cdf502efe3e0c2ee22eff2ec3067e2ea2529b2e7d5f9a2e62bb86
  | 7, 8 => 0x3df1af803dd4e5803dbcd7213d8a41553d6d90453d3fa6333d3953f53d2edc593cca105d3caba7043c763adf3c7613233c6ac7813c43c6dd3c09677a3bf15eaf3be97a793be1bdfc3bdc04213bbfd1513ba5b52b3b8dcaae3b6018463b4f2ebc3af7f12a3a6e72be3a6dfa2b3a1647b43a15bdcf3a12801f39ab11f4399419c33966426b3960c47f395d73d2395041b73927368d390150a338d819b0388b9820386169bc37ed4d1737e13b5d37c08119378487de377e35a0373f049536c2c61036ae235836a3b886369d1aea3684790b367e9fd2366f70bd365c1b03365aa9d43652973f364a85543642a918360e644d35d2ac593582d567352a8716350740e6
  | 7, 9 => 0x46401453463b9cb04634331746250cd24611317c4598f8e7457ec83c4575c7ca45553f8844f1bd3d44c5664a44acb681446036eb445e0ad8443990f3442e6dcc442856a043ed5e4243e3e15643d6d2d543b7b703438d9ffd4371731e436df6ca4357b9f7434e2aa443442cca43438258430dda22428bfec14286ca78427afdc542669154426384a3425cbab842482ee842308009421b482841dca50e41551bd7412de94d4128b85840d2088b40b572d740802c95406732c9402224163f8ec7693f84e48c3f66c3a93f61959f3f6140773f5a3a443f2e5e1d3f0ca2f23ef440913ec585cf3ea6761b3ea41c313e80882b3e7ea2cb3e5784fc3e47ef593dff59f2
  | 7, 10 => 0x4d745a754d6c88044d4045134d32f97f4d2bcbe84d00fea84cdeec904cd089404cc975b84cafc42b4ca055284c8404be4c83a5fa4c7768cb4c1cf3cc4c04f3214bea8d404be9b81f4be803844bda97b44b64531b4b5bdbda4b582f4a4b4d97c54b0bb0284b03f5024af7ca634abd17144a8b9c8d4a80849f4a77870c4a50ca294a3d53c249dd75b749b1e552498c6bec496638ed494dc8ea494aa0a1491384b7489bf204485b9b8f485aadf0484b38dc484a46c948471d164842a79c483e998a481ce81547ea3dfe47bfe513478b049c47839bf64776b23b47518ffe471a17ac470c69ff46ef871d46eb99b44699e12446982691468e74ce467018b6466de167
  | 7, 11 => 0x55200b3454ff352254ff0d6654aff8ce5497707f549072755476faa35463fdb55442c475543b8d5a5422d80d5410e65d54101a5e53fe502253e2c52953d021ab53b93c0053b74a9a539ee2765392541d536a91e253580fea5342b96e533f520a5300cffb52f73cc452e892b3529eb812527bd512523518725230629b5208a87851d60f3151bb169f519b33e6517d032a512a4ed850ffbcde50e3310950b70178505c8c79502950cc50216f3b501cef11500b2b294fe776f84fce385c4f9b58fd4f7e7cf44f52bb704f475a144f30de944ea8df604e04f6154deb8f024deb255e4dd8066a4dd2f6ac4db234114daf738d4d9eef3e4d9dd3c94d819cf34d7ce0cc
  | 7, 12 => 0x5be9bf4c5bd7019d5bd404c65bc1c96e5bbb63e35bbae5095b8fdcba5b2f385c5af9d14a5ae63bb05acaf7bb5abda2825a82492a5a6ab3525a659f515a3f1ea55a25d2055a1bef285a18f8a05a0cd13059fde2ca59ea1b6859d13eaa59c2aa3759b96e7759b0721d59a76ea15969f0b4595a8fb5594ce299593190ac591952a05913de8959091d7258da27b558b753e758990b0c586e969a5821f3d6581b6bcf5810bbf3580f9c8b580195ae5783609157542c3157105f8756cf2e8f56c89f9256b5173b56b3e7e056b3893556a319c956832d6156706fb2563cbfc7563b4f655600458e55eca32755b87fe2556ef3b35561a41a554d3e56554a7fa6553f8e7b
  | 7, 13 => 0x6368653463598c06632a5d31631b1728630a18df62f9466b62f2ad8e62d1bbfe6252acaa624e87096236c44d62369c916227006461e7721761c4ca09618ded46612176f4610e0eaf6105ed1760fcf78960b4ef9f60a5d59c60a4d645607c51dc606b45c5603d677f6039df886036b916602730d060171ebd5ffe7fcf5fd8ab745fd6473d5fce97245fa1511e5eab79985e8b0b645e7a70745e2af37d5e240f755e21f32a5e087dba5e0842b65e0501665dfd2e695ddd122b5dd98a345dce0d965db06e0b5d774cf85d3e28165d3864b65d378f395cf3b5ca5cdf973d5c9683485c8b7c2c5c6f06355c5e381e5c5a7e655bf9ce315bf0fa2a5beec3b25beaa7ec
  | 7, 14 => 0x6bb9b00a6b93c19d6b7f01cc6b34f9f16b2975c86b141f176b12ba756af45aa56ac05b686a9942516a7750716a5d6d8d6a34abbc69e10c5869cebe9e69a99c64699a39c269837526697306c7694e8b3a694e60a8694cec216931d896692ad355692745de68e1c6ae68da98a768ca457668c9207468b734a468493ead67dfa94067626fc1676024b9675cdf69675bbe4b6747949567429e4467133864670e1cb866fc8cd366e9484066e2dce066d4866a66c92d0466b815de66a45ad1668c1d896620dbfc661cab1866028f3c65f834e665d8a34865cb6ba365a815f465a3f96a64e99403647651c3645d12ab6444e27764271bc16401096263d7187c63945c11
  | 7, 15 => 0x721be5d97219f05b720bcf6a71f0a60171ee1d6671d1ec5d71c9719671c4e78171b223f27199e6aa71809d017170b811713c407e7131f8f070e66c6970dab2b370abd6ca709c30a4709007b3708f8134708c04e0705a60a27047e444703d20ac701d973e6feb46966fe36aab6fe18a426fb99b076f9c2aad6f307cc56f2fc79b6f0d31046ed9ebf36ed607c66eb5dfa46ea2cc196e93a4626e843f0f6e4e2b0c6e3170506e295eb96e0351376de78ef06dd47e7a6da1d0876d97da976d88cbc56d61a6ed6d5cf94d6d06753f6cf2dada6cf2899a6cec92016ce793366cae71b66ca2f2a26c895a616c37439b6c30ddd46c0ef7276be08eaa6bd7c96d6bbc6e26
  | 7, 16 => 0x78c5d11c78bfb35978af36c178ab144578a679a978975718787d85aa78756459786ac26e77f5cd547791050e776d562d7749a58377454c1d77353d2377311d3476f2570576a18abe769cd14176963864768628ac7684d7477671f94a761b00327609b9cf7604e3f47603029975fda0f175eb62dc75d8b59375be4e0675b65fd3759330d2758df98c758401bd756ed0747567283f754e146e75421adf75336791751f57d874ffc07c74ea0b1f74dd188574cef6007480cfe8746f70fc746eb095744c28c0743ee0ce7429c6ea7415c86473ec8ea573e0f25573a2ad45737609257372886072f1848772bb0887728b6a4472723b47725c1e6272562a0c72395a88
  | 7, 17 => 0x7e836c017e70ae527e2c17d27e17f8337e15482a7e09ce287e0543c57e01dd267dd76e347dd0fff87dbd17867d996a0c7d7f39fa7d6c15fc7d475ee27d2177ed7d13eaf27d0d2faf7d033f977cff4c067cd4847c7cbb4c977caee35a7c8e66227c4de4f57c09507f7bf147427bd4fcb57b6994847b6690d07b643d287b5428607b4e4f277b4e07a07b3f20127b32b7c17b303ff87b2b14167b2246947b205a2c7b0f8c157b08434f7ad042277ab94d377aa2ea437a9af9cf7a82de5e7a6cb7da7a5ba0b47a43d3547a33cbf27a3115a57a18cae879f31e1879cd9e2c799058d579478440792cbe2479241d717911f3f0790245a678efc14078cfeaa478c7fc71
  | 7, 18 => 0x85ad787d857a9b80856969d58505c93884961446848f9194847892e48469c0f9845e76be84554d61841b5931840328a083fe0d7283bdb7d783bb23a983b3d10983779b3f836a57f883631c42835d25dd834e66df8327345182efcd1082cf094782cc105982be7317828287ca8278d83b82688dbc8266625e82649a20821844638211b84281aa4a1781a629c481a40185817809508168d1ec816145a28159c9f08142ead8813b656d81141d2980e6c36080b0623380acc0b28096d1e380761e00804e4356801ede117fa386e27f7b8afc7f7b54437f6653577f6643967f19fcc57f1426547f0d5c5f7f02f3137eeebb767ebd748f7eaf71887ea358697e8418b4
  | 7, 19 => 0x8d33e3ab8d32f1478d2a907c8c8f94688c85d2718c492e8e8c4661908c24ff4b8bea85a18bc9a4fc8ba7fbe18b333b408b313f378b05909f8ac96ee18a891d648a4515948a36db318a3541e58a344baf89fc154189f3052f89d827e989a68d6f898eedb2898d9a64898c180c897c4069895177728949df0988f805f588eb1ddf88dc4f8288db1f0e88816c49884a06e7883da61f883a1e28880cee868801cbff87ef607b87c5dd098798f62887895217875cc5a7875bae168746381b8724175d86e9adc286d4761386cc72ee8698f625868b433b868ac88b8687d5498676cf7186543c5d8653a9c88647bd1d8645f255861c2e0f8615c61d85caad4c85bd7b31
  | 7, 20 => 0x94e1a58794b8725694b4569094b35c5a949cb6d3949afbf3948a098a94750ca2946084ed943f0d86941104059390c7cb93875126937bc7e4933652cc9330eba19329b4689303171f92cbdb9a92a543ce929de29c92581d029254013c9248a434924798619213dceb91e919b991d10b0191c827d0919a97cf91945fd991748ace916f65b4913362cd9126fbd291238f3e9113a2ba9110daea90dcb83e90cb445290c3ec4d90a06d21900d9bf08ffcd42a8fa43def8f7be49c8f4736618f212ce38f0e14ce8f0d1f5a8ef7b3368eea1bbb8eb62a0d8e6aeefe8e51afca8e4d7ea48dc931fe8dc6d0338db185918d84a9798d5d65388d5841f38d4c72af8d44168d
  | 7, 21 => 0x9b92527f9b78c7539b7673659b3a01d29b0e5f319b0d9c679b08f7629aff38ec9a90102d9a8db0ae9a5d01ff9a552cae9a383f6a9a1ae87b9a1a2efb9a057c5799ffa31e99f0740999d39a8b99c3a88c99a96ef6998c3f89996ee66c9964da9a993a6305991a769d9907b8ee9907b19898f0df7498ede31198d7655998d132359886f9ef98840e31986c1293984822e49841accc981f8bc4981dae72981c1dba97ad9c0c97a19848979656a297332a1497248a299714bc01970011f096f8904f96ec295d96e4dc7b96908a209672941d966c1a7096673857962941f79621f4229606b4f095c8a7cb95bc18de95aa988195738f3a9537cc9694f202d494e31450
  | 7, 22 => 0xa14e09a6a13dc0a3a13492f3a1134c31a108de05a0fb21b0a0ea9daaa0c97d86a0ba5741a0a291f7a03607f4a0331f3e9fe9ec669fdc60179fd19a899fc3045b9fac8b849f8d98769f73db939f7181e09f34cacf9f2e7a269f28fb8b9ef5815a9ee672889ed032089ecfa8da9e6b8d929e5b78069e522e459e176ecb9e103f359e0341399dede79d9dd8ccc79dbfc3e49dba3eba9d8b78239d833d0d9d68ba619d54ae659d4c36309d487c209d1992669d16fe069cfce74e9cf785229cea299f9cda5ec39cbd756f9cbc98229ca0039b9c9b90cb9c8b4a339c83ed149c8253ef9c7455d99c5f67f29c5450049c2a058a9c115c8e9be130f59bd8e9f99bab27c5
  | 7, 23 => 0xa8b2df49a868787fa8472532a82e5aaba7a959eca79f75eda7803ad8a75ba966a7501816a736751fa71f4004a6eefa16a6d67604a6c104b2a6b7216ca6a8f0bfa699e0a7a6935b48a66ecf14a668c145a6572f44a638dc61a626a7f1a616e4bfa610798ba5f12649a5a23351a56f79faa5577d20a53e5d47a52e01a8a5037e37a4d55030a4d3afe8a4cde5cda4c9cd0ba44f2b4aa3eec838a3ca4d55a3c6529da3b43106a3a292e9a38b0130a38a8f9aa3307e98a31ddd0da3120dc9a30fcab5a2ed63c6a2d7f20ba2d4b0bba2d128c4a2c9a55ca2af6169a23cb56ba23c6f93a2349ef6a1d88848a1d49452a1bba7cca1996e1ba1805d3ea17cfcbda17419bf
  | 7, 24 => 0xafdf39f1afa095e0af7c2f46af6debc9af667fe5af1f06f9aecd5a69ae96cd4fae86b496ae41a896ae322b3fadf88a58adede56aadcaebecadc0bf04adbdb9d1adbbb5eead6d85a0ad673362ad49e388ad17eb54ad0fe46fad062a91acda571baccf9843acabc3d2ac9d4b7eac82173dac65e7a8ac5c4aceac5bd2c7ac2a84c5ac124d99abf45c4dabc3169aabbbaa1baba17a17ab8d39dcab7b9327ab74cbc3ab40e85fab392a54ab2b35feaaf7b587aaadbb11aaab276baaa39cc6aa9420a4aa6a355faa5056b2aa4ecee6aa1d5a1caa10cf39a9f54c86a9f31830a9bdbe5fa999d69aa98b533fa94db1aca93de178a92d13a9a92cf8e1a8f88e46a8b65b9d
  | 7, 25 => 0xb78e6097b777c4cfb75f0935b754e947b739b4d9b72bcdb7b719b056b6d0dfbbb6c11026b6a0808bb6783b91b5fbe9f7b5f18713b5e996d6b5b165e7b5a4d64fb599ab0eb57b861fb56e394bb5678a0cb55e57c8b55bb435b5582c3eb54488cab53e23dab5371cfab5179399b50ca888b50b2473b4ec0e2bb4cd11d0b4c678f3b4b86120b4b13997b4acccbbb4ac0da2b4a22ac5b49f0a9db47ea17ab4098ec8b3dd09e5b3dc40a1b350a29bb2f71c90b2df2d80b2ca0770b2b73e45b25f9167b2115aa0b20a6775b2050e1db203ce36b1d6f7a8b1cdd83eb1c24a7fb1a6cc0fb1a32fb5b14e0abcb10c4537b0eb5c7fb0c2fb64b08d884baffe681aaff3f7a7
  | 7, 26 => 0xbf5f408abf4c849dbf16cc31bf0ab204be3fb74cbe3316a8be28b754be0edd4dbe05e5d7bdf972cbbdc78934bdab94d2bda6d551bd67066dbd6609febd492427bd166e26bd13b98abcb8b0f6bcb49530bc8cd5b6bc8a20bebc7cbc86bc53f60abc50956abc346a2ebc21c0afbc1a0e58bbfa41b6bbed647ebbe8989fbbc864ccbbc3745abb907953bb878fc6bb3418a8bb222c0dbace1b3bbaae640cbaa380d7ba8f6825ba83340eba5aac42ba4748c1ba1a5619ba0d184dba0ae387b9509c4ab94cd0e8b9375b9fb9113bbdb908a40ab8d73c9cb8cb82f2b89a4bd5b88eb957b88b3d03b87e39feb874fc83b859b78db84bc6d0b84b57f0b845b87ab8364a28
  | 7, 27 => 0xc5c05a0ac5b429e9c59b4121c56d8e55c5687563c56630fac55a2346c5532315c5469705c5464492c537b917c53766f3c53386e3c53154c8c4f17584c4a55fa2c4a27a40c491dd22c47e3942c47709d4c45c655bc41bf71ac3ede37cc3e3d5a9c3c9c30fc39d3cfbc398714fc33afd29c3246cf4c2d18c7bc2cf7a4ac2cd0c77c2ac82fec24e5a2fc248e519c1dcdf04c1b77b09c1ae50e5c1a9f9e5c1a882d3c1894602c18604b2c17e92afc15d3254c14a74a5c13f4979c1384c06c1275bc5c0f11e14c0c99b53c0babac4c0ad224fc095ffadc05b6139c059c81fc047c27ec03e47a5c0026716bfd91259bfb5d86fbf9a88d3bf96f89dbf7ad17dbf6b2bae
  | 7, 28 => 0xcbe94350cbe758aecbc5e90bcbaffdf0cbaf31f0cb84bd7ecb82671bcb66181bcb64243acb48f4f9cb37e1d1cb308965cb214f4fcb176c72caf61bb6cacf588dcac3a190ca67c5dfca3e3972ca3cff01ca3cf40bca2bc237c9e74de4c9c9b956c9bb3a42c9b4237fc96a27d9c94813a0c945605bc8ea9f01c8c84686c8bb1e6fc8af9a56c8ab8a9fc861f688c854c46dc83be006c825cba5c81e1634c813aa97c800b15fc7dde41ec7d6f5bac7c61fb2c7adb006c7acca24c7a59af4c79bbfaec77b0414c7560acdc745f76dc7383d11c6db6c58c6ac3bd8c694e9fcc675d919c65ac91bc628f1cdc61e73d1c5fd924fc5eadf37c5d810bac5d447b1c5c6048c
  | 7, 29 => 0xd2ba8ec5d295f810d275bea4d2514c02d240b5b8d2218c4dd202a09cd1b12bfdd1a23c66d17678aed168923cd130158dd0f9b3c2d0e5cc5ed0e2cf0cd0dc7e4fd0d19668d0af28cfd09f043ed06b46ecd0563805d04e8caed045cd86d02cc86ad02833bad024ef3bd020475ccfcce651cf7d6142cf765337cf64d7cccf03fb04cf007eb0cefcf6b9cebd5b67ce9ae0cdce860bb7ce85770ace763cc4ce43d518ce26e691ce143b7dce0af198cdd54932cdd53e1bcdbd0c68cd888398cd69eea3cd3d5fe9cd2dcdf1cd274301ccf1fc32ccd6c374ccb0237dcc9ce5a2cc8c178bcc88d239cc669e25cc478247cc446739cc432170cc3dd6abcc2a4790cc15e770
  | 7, 30 => 0xd944bbf7d9434aa5d8c49050d8b3a6c1d888c4b4d860e58bd8465216d7b762f6d79fc674d7989f31d786c149d7835ce7d766be85d74fbb92d74b9fccd739dc77d73642d7d723b091d6f70c71d6ecf6dfd6e6c563d6e5f54bd6cee20ad6751751d66a4724d654ba97d64c5e49d633f60ad6324223d61e9a62d6037abbd600bbaed600ba5dd600adfed5fe0f03d5e11923d5dd21aed5a4643dd58069dad5669d3bd52267b9d5221d85d515bb5fd4a2d4acd43ee6d4d42dbc0fd42cda16d40d082cd3dcceafd3c8e790d3c7b23dd3aea0ced3a5f1ecd39f0defd39c51fed3984e2ad387fbd7d3628d8ed32725d8d3208cfbd31ed56bd303e4a1d2c617f7d2bf91f9
  | 7, 31 => 0xe0277a65e01c9ac7dff65c76dff0c459dfdd4bbcdfca0a1adf857193df7e4a35df358e02deea97d0decb2c63debaf748deb647f1deb3bb0ddea0d563de7a2fb9de50faa1de1a2cf5de096a95dda7b50cdda77ca8dd749ccbdd53bd86dd455094dd42a0f7dd29083cdd191330dd17d239dca5f28adc7605b3dc71d6f2dc69924fdc4cb768dc3e8f5edc198727dc185a64dc16dd87dc05a8dadbf17df2dbef145fdbc1a10adbbbd8b2dbb49797dba99926db8b9fa6db8828b0db57c61adb3f4a84db357291db2e107ddae8fa02daa84752da7d8061da706628da222d67da17b84ada117184da010b13d9ec8cf9d9bea2ced99397fcd98405e5d969bdaed95476b9
  | 7, 32 => 0xe603d098e5f35d5ee5ef5695e5eb0704e5e99108e5d3c32de5b976dde5abbc3ae592816be575d4bfe574d706e56cbd64e5272d10e4f43369e4d7559fe4d3fea7e4ca4778e48cc53ee485ba91e4205b86e41a6e12e3fe676ce3e840e8e3d9d697e3d7eb34e3d08cb2e3c85480e3b596d1e3a16ab6e38db4d9e38292ace36e83d1e2ecde1be2bf99fce2aa5bc4e2a785dae2a5312be2a40986e29529a0e293de15e28e07fae25b2778e2443485e243d4c0e2326e0de22c6feae2269ec9e2225662e1e899f6e1a96f2de193e6c9e182e072e13de105e12bb335e11eb030e0f8803fe0eab0dae0dd078ce0d10892e08e32fbe059d6cae05251a3e02fe6a6e02ea024
  | 7, 33 => 0xeca9b022eca061deec8630b2ec84cd3dec581153ec4e636dec1a5c24ec1a55b1ec0c0acfebfa8e0cebc656c8eba62559eb82a879eb7c2e94eb6cff7feb600aeeeb502601eb477ce2eb345697eb12ade9eafc7e66eae07d5beac73b67eac536a7eab89a10ea5ac554ea58daf6ea4dbb54ea4a60eaea14b0c9ea0dd1fae9f35729e9d6bf0ce9d38161e9d2a346e9c8c069e9a35f3de95de944e93d17c1e9000c28e8eb90d0e8bdf12de8b96856e8a59ddce898e48ee87e4c4ee85a06bfe83f33b2e7f9ecdfe7ed8c62e7e1bd1ee7c77049e776c717e73c13c8e7014dfae6cf6a2be69c1567e685ffaae668c321e65905a8e64d13a5e630e206e60d6ff8e6069500
  | 7, 34 => 0xf33ec79ef2fce8b4f2f19ae5f2f00546f2d5091bf2cf0fadf2c866d9f294f227f28e22a6f28a515ff25e5fc3f2467e6df23e7812f236e2b7f21c923ff1fdc921f1ee5b8bf1aa0670f11a2739f0ec4dbef0eb88a8f0ca90eaf0bb5d0ff0b3f493f0a4b23ff0934123f06eead0f008d9a9effe0a6fefed1434efeb3a30efd70c9eefd50b66efac982cef7bc3b0ef5f6388ef55f99cef505835ef18e4afeefe3d26ee9f484bee9ac4e2ee5ea42fee587d50ee46e8e8ee0f2c2aedfdd0efedd9983fedb5ee6dedb54efbedb1d2a7edae57cdedab5e4fed853575ed828e9eed7f06a7ed4a3ecaed2790bbed145c1aed10be9eed0991efecf101e3ece846cdecb0f16c
  | 7, 35 => 0xf8d54773f8aa079bf86ff6def86e9ce7f86b858cf8652d4af85763bff8534844f84907b6f838a23cf800df15f7f60feef7c4f1aef7aedcd5f7ae3510f79fce03f78595cbf76914c4f766e720f75b0221f719cb24f6f0d14df6be1b59f6ba9977f6a6a6fdf6767b64f64e45d9f6316362f5ef30d3f5e039d2f54ef452f5331345f51b9b1bf4ffb16cf4f61812f4cad83af4c4b163f4b52652f4a67251f4a5e9aff49dd205f496d472f494a606f4920bdcf48dc47df48c562bf486e4a0f4809262f47418e3f44badfaf41d8411f3c522d2f3c09ea2f3a0b23af39be306f39b116df38df48bf383f695f380d692f3667e36f3667ca4f3643e79f35513bef342bbfb
  | 7, 36 => 0xffba6adbff8e5b83ff797c13ff7515ceff68985bff625247ff5f177aff54216afeeafb53fe932c9efe8e9fb3fe8323fafe6a0aaffe204b9ffdd85e3dfd9c6aa0fd8d0b63fd5aec58fd576461fd44abd8fd0886c5fcead502fcbd73d5fc792c06fc7440fdfc6db308fc67ec09fc5978d2fc09642efc05117dfbc92630fbc6e395fb9fd784fb5e3d05fb48fb2efb44f4a7fb3a3182fb0291e7facd6278faa06856fa6d2ca9fa3cb1a0fa06cc4ff9f6ba5df9f3480af9ceb346f9b0facef9a1a99ef990f41cf9807218f97bbcf7f9573119f928661ef8e60afef8e4b3acf8d869e2
  | 8, 0 => 0x1134d98b10fb98ac10cf47f7100673930ff72b020fd78a7a0f8b0a810f5b4b4d0e5087eb0e1ba54d0dc84fe20dadfa5a0d1f0d050cd5cba30ca67d530c96cc030c8c6ab90c5d09e50c3965cf0bfe0a830b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d60a1983df0958a75709362f25091c8009090539cd08ff991c084ce464072f7f9a06f8520306eb5efe068504fc0681adb40542e9eb05133d1404f8aa72048b09aa0455b239040b579703c5ab72039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d0302211b0c0207384501dbcf080163536b01203cb5011ae94c006724390028e6e6
  | 8, 1 => 0x1f233dd11ee09f861e1f0c7f1de9b2d51da0ad9c1d6cc1251d29cf891cf51ab41ceb37d71c21cf931bfa5e071b7a5e6c1afe2ed51ac0a6871a8a871e1a80a4a91a69146e19f1e19919d9378519cec22119adf713196f8b13194af0fa191da051190c087619056fde18f6971718d249fc1849a47e182316f117e236e6179e92531783eafc168f19c1166078f416410bfc15c9f8f415b7a10e1526407d14e4c63814a557e01472a59a144d75e413e03d4013d5d67113b9b29913b0aa6913a62290139e092c1398ef5013741cbf136e7e0313525e141344524f13172ba712afea6012859ef0127e084312125046120d0f3e12034bf411d6327b11aa665d11a74fbc
  | 8, 2 => 0x2d85324f2d5db3a82d137bb42c75d4d22c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852b18875c2ae1f8ba2adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad92a03bd0c29cf964b299e18fb2993b03c292cd5a028f77bf628e43b1e28d3e30728d33cda28c93b4a286ba29d283e128927fb74ab27dc96a027b71d742770017727335ae82629e4ba2603f20d25cf8ed225b09a14252c39f925050bbd24582c84242898c823d66c0123c8f7f1239cfdf32386ef3922cbe4a5224ab559213adaef211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac204a082920413c611fdcceb81f6c42e51f598dcd
  | 8, 3 => 0x3a9b4ae03a4ff2593a3de66b39c157c73958a0f3394fb8b4392c4c5d38fa1ff638b5980338334b8d38066d9637e13b5d37db8c59379bce5137839df33758d8c136c21e233665029135fd664935d682b2357b3705351f4ba5351f28e73517af4534a6bbf3348ca959342ef2dd3415ef49340a2dc333fa8a6f3380ffa732b0d2f1327bf0533271372f32624d2e326090e2321af59831e4c1ee31caa44b31b11721316461b0315b8c383158e5f731579351313616a930f8a76830ef0df930dfb2f830be6335306723462fa0f73f2f2788eb2efb36e42efa42272eeb9d9e2ee480802ecb0af82e8161812e1d54c32de250752dc2dfc42d9c2f0a2d8fa4172d8ab277
  | 8, 4 => 0x4ad6c4c94a80849f4982a83a48ecdfec48c49ed048812873487a7262485d3356484a46c948262bfc4824f9f147b97a1f47aa8650479eb2bf4747e7a84729fcca467d24f34674aa7a465611ed462e36a1460f732745c4a49d454ab35b453a4809451c491b44cc331244a1f9124464ac9d443d19be440aae1c437dd1d54340ea8c4328eb01431145a44273a13c423aaae84210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b40bb7374404bf1993fb6052e3f565a033f3c68383ea9d6383e8e344a3e70b6583dc259163db6d5af3d421e443c72e43a3c47a3c83bef7fd43bec44403b772aa23b6409d33b6203c23ac240543ac0c3fa3ab90383
  | 8, 5 => 0x5a5db14f5a3189ca595bcad858d9d41758afec955843cc145709eed656d70d6f56cab36256bc14ea5628883b55b5695755802c59555817c9551c322b551bf51d54faa4b65497707f5464510053af9a6d5398c6f2536d36bc53580fea5320374052f4ce4052d9dbb352d7e4e852c74340529774c25288adbf528778155259d3f65214412e51e8ca4851b693ab5193eedc5132e2df5024b8534ff417044fd860234fd5168d4fb656414f3dc68f4f2eb7bd4f23b3f54f18773d4ef8d9b44ee79c974ea4dd984e0283ef4d7b386b4d654bd94d625a1e4d54562f4d4d1ae64d2c78994d1f0d0a4c197ce34beff0934bda97b44bc1e32f4b8cf7014b7de2204b4f885c
  | 8, 6 => 0x6722695266c3c21666a83bea66a00faf668492776633c4bb661c891c65c297b665ac0cb865a9e55465a3f96a6589e6d0657e3cb165386bc564f452d764e74fd262e4a82462e151656256236e6252acaa623d59bb61c4ca0961ba2ea661aab76f619d587e6182ff0961437d3a612176f4610b409960de9ed75ffebdc45fe8db155fdbcaf95efb95e65ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d7a95f95d5a6afc5d2be6265d2578a05d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c6d87de5c2fe5c95c09abb45be9bf4c5bd7019d5b9c324c5b104e755b03cc9f5aec5f875ab1743c5aaf22835aa50f235a659f51
  | 8, 7 => 0x7761408c775fe21d7703944876f5200b768099a4768084537656ba3b763302ef75ae762f75a3384475846a7275799391755088bc7546e97a7506df3b744b2fc67433b9e774202eff73f2d57473effae773d65445739aba4d737e3fee731551ac72f0848b72ddcc4d71d18b37712eded371246430709f29e0709007b370253891700d6a296ffb47d66fefbffa6fed42076efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6d7021b16d0443e06ce1db266ccba2d86c9dac1a6c7230226c53776b6c3fb0cc6c2af9786c21c35c6c0355d96bc50eb06ba5f3e66ba28d866b6945db6ab65cf36aad1ab569a020e96990f2506905f1de68cac95767c38335
  | 8, 8 => 0x84c7ef0684a4eb0984554d61843c13038379858d8335bccb82bdd06b82912c5381a96b4a81825f16815e91d780f8674380bf2f298096d1e3808328c380761e00805cdfa18059a2528033a9f3802bb5fe7fc58d287f4e6f717f4caa8d7ee8f9c37eb1fcf27e5546467e439ce07e29b6107e22d36f7dbe67387cd45cc07cc8d37b7caee35a7c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a74076c7a72d5957a4a86af7a11fe8b79eed83c79eac4a479925e63799058d57947844078bbf1df789c2ad678684b4e781bbe8877f911f877d5462577cf2def77808246
  | 8, 9 => 0x9462b9ff943c37c09430861d9415222e93ef512a936e5d7d92e0a5cc92b76c1d92586433924c0e4492271bc392251e76916cbbed913ca0a890f3b9b0904481bd9016997d90063eec8fd5b8278fb8059a8f9deae28f7e85b78f1371988f0d1f5a8e51afca8d9263128d8d8c8c8d7050208d3fc2168d2ca4e58d217f1f8cf9d90f8cf5db518ca131358ca08ee28c11d1b58bfe1f158bf9ac1f8b46ae338b313f378b240d1c8af104c38addefd28abc432d8a80765f8a59084f8a31c075896abc1d891d8b7389002969887fc317887d9a7e8836d17687d44ae6878f7c00873e4523873abcfc873a781287229b29869920c3867a87588679d8ee863e8dca85618e77
  | 8, 10 => 0xa4d49b60a493f4f9a408e3d7a3bc95ada34944c9a2dc573ea2bcd0bba2b5914ca2856c09a230c1eda22ad984a1f93924a1b7ccb9a1227608a0cdf1f5a0996627a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9fabd1cf9f9d36f59f7083209e80c2f39e7fde839d99e6009d74f3089d5b9bb69d5b548d9d4346a79cf9dcd99c8471599c702a6a9c5450049c35912b9b2729919a6fb1559a6434249a412a469a1ae87b99f3538199eba47299e605dd99d191d899b0d3c2999d40fd99563c299953801d98ede31198a02c339856c76d97a08bf09749932f973ed5bb973e1753971d1063971b78fa96bfd52d969dce769631d63d95f617029575775e946db52f
  | 8, 11 => 0xb4c678f3b3e7ae38b3a73663b398956eb38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b2de2e72b288bb04b2716118b270e6dfb21132e4b1c7f7b8b1b9b89cb1902a73b1835a13afe6373aafdf0f0dafb0dd90ae9e95c5ae97cbcaae42d19aae320383adeac070adb40031ad8f2f48acfa78fdac857047ac6a2aeaac0707d9abd1ae2fabb93d63aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaab0016aa913bfaaa8f5ebaaa83b7faaa3c91deaa2928b5a9c4022ca9a9ef92a9167427a89c5e09a8836763a87d0737a7b45779a7a34756a7451c10a7325707a707e295a69ea38aa6762c30a6132c8fa5979a20a54897d8a53e5d47a51d260f
  | 8, 12 => 0xc665ab70c5c05a0ac5abd254c57e8c6bc57678aac56e85b2c520b378c4fea445c4c3a943c44606acc3edbbc0c397ce49c35c2706c31a71ffc2f82f95c25b793ec24a4dcbc249bed2c2054b3fc1c7c6d9c18d666cc16ff612c0b1d38bc01f313fc007f3c7bfa849dfbf6ba5fcbea0b357be9151c1be3cff8dbdadf2e6bdab94d2bda79e73bd919daabd678d02bcfa3e40bceb6dddbcb47917bca76cc7bc61b383bbec2fc5bb73ec4ebb314856baf6b536bac7e909ba7e2584ba5dd02cba193071b9b6b765b9a9397fb917cd8fb91526ddb8a6039ab89cf869b88be143b816bc4ab7f3667ab77b7096b777c4cfb6e81122b6d8d75bb6b9fdb8b54ee1f2b4cd11d0
  | 8, 13 => 0xd4950c5cd46d5c29d4555e61d4289873d4029aa7d3dcceafd3c2bc15d3c19d67d3770f2dd33a43c5d3261dd9d303e22ad2e7ae7fd220727dd1f2a976d1bae1c4d170931fd157a9bfd134612bd08ef8b3d0198869cfeaf2a6cfe6e6c3cfe6bf07cf7e006acf1e1ca8cee4c0d7ce88a557ce791111ce21b05acdfdc547cd8669b3cd75390ecd3d5fe9cd27f3c5cd1d64afcd12eb77ccb1442ecc498e70cb9ed109cb75a411cb64243acb0bf4d2cb078035caada87dcaa8a944ca6f605dca30b375ca247a61c9a9074bc9819739c93813c2c9317ce4c8ddcc02c87dfbd2c8755623c871ab81c8056c20c7d6cdfec7ac80f8c74fc98cc749d4ecc712a95cc6b13515
  | 8, 14 => 0xe5439b84e5427ecae4fa4eb6e4ee52bee3e7eb29e3db6be9e3c899bae39c45fae2699555e1b418c1e15a8946e152439de1424fc0e11b01c6e0ad28e6e02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd2676c2dcc6191bdcae7700dc6d9039dba8f6f6db9cc1d4db22e5a3db1011a3dadfddefdacbd15ada67937eda3bba91da117184d980a4dad96314cbd92f797bd909a4cbd8bf007fd866e599d76b586dd7575791d744e4e4d702bf77d64c5e49d6324223d6069045d5d1d8d7d5a17579d56e1b5dd56a2110d54d50f2d4f91132d4f48d21d4a2d4ac
  | 8, 15 => 0xf4e5aef1f4abbd70f4a87c20f412b20ef3a764faf39a63bcf2d80fa1f2becd6af29d48ebf28e22a6f2806609f2301733f16dda4df1585dc2f1551f9cf0fa02bdf0ed0e96f0ca0198f0c94cbff09436cef02010b5efd70c9eefac982cefa22a00ef83ac5cef463ff4ef3c85c6ee5c5056ee43f5cfed4cb68ced235708ec628b55ec4d3744ec49cb77ec02065cebedfa60eb9a0147eb9773f1eb96dffceb6e52dfeb629153eb2abf7bea5ac554ea1cb7a9e9f35729e9ece1f0e9b0e5b2e98d012ee955a311e90c618ae8d3dd55e8083267e7b46f4be7ab06f8e7a23e5ee7919837e6c9add1e6b6c017e6666fb2e646e807e60659a2e5b3348ae591dc4ae548998e
  | 8, 16 => 0xffdc5800ffa59132ff8781e4ff42f187ff26a433ff11ddb5fea82cddfe1aa226fe02d276fde618fefdae81a5fd7c02acfd23babefcfd74c7fc566e63fc278b8cfbd7cab9fbb7c077faea3f8cfa3b72c5fa15893bf9305a69f891dd94f88aecd1f8213c27f7e6fda7f7e6f7f4f7c4f1aef7705476f6ba45b7f65a6128f5d284e5f5b7f4c5f52ca743f50052a3f4ea3e47
  | 9, 0 => 0xfb97cd91f98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faaa179779a4f402a5a11191f4904481bd867a875885e9baae823aeeab7be7163e6aa6156163e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc88008800cccccccc88008800fff00000f8f00000fff00000f8f00000ff00ff0088008800ff00ff0088008800cccccccc00000000cccccccc00000000ffff0000ffff0000ffff0000ffff0000ff00ff0000000000ff00ff0000000000fcfcccccf8f08800fcfcccccf8f08800ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccc88888888cccc888888888888ffff0000ffff00000000000000000000ffffffff00000000ffffffff00000000ccccccccccccccccccccccccccccccccf0f00000f0f00000f0f00000f0f00000
  | 0, 2 => 0xffffffff000000000000000000000000ff00ff00aa00aa00ff00aa00aa00aa00ffccffcc00000000ffccffcc00000000ffffffffaa00aa00000000000000000000ff00ff77ff77ff00ff00ff77ff77ff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f00000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 0, 3 => 0xff00ff00aa00aa00ff00ff0000000000f8f8f8f8f8f0f8f0f8f8f8f8f8f0f8f0cccccccccc00cc00cccccccccc00cc000000ffff0000ffff0000ffff0000ffffffff0000ffff0000ffff000000000000cccccccc88888888cccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000fafa0000ffff000000000000
  | 0, 4 => 0xffccffcc88008800ffccffcc8800880000ff00ffffffffff00ff00ffffffffffcccccccc880088008800880088008800ccccccccc800c800ccccccccc800c800ff000000ff000000ff000000ff00000088888888888888888888888888888888ff00ff00aa00aa00ff00ff00aa00aa00fff0fff0f8f0f8f0fff0fff0f8f0f8f0
  | 0, 5 => 0xfafafafafafafafafafafafafafafafa00000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacccccccc888888888888888888888888f8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0fffffffffafa00000000000000000000ffff000000000000ffff000000000000ffffffffffff00000000000000000000
  | 0, 6 => 0xcccccccccc000000cccccccccc000000aaaaaaaaaaaaaaaa0000000000000000ffffffffaa00aa00ffffffffaa00aa00ff00ff00ff00ff00ff00ff0000000000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ff00ff00ff000000ff00ff00ff00000000000000ffffffff00000000ffffffff
  | 0, 7 => 0xff000000aa000000ff000000aa000000ffffffffffff0000ffffffffffff0000cccccccccccccccccccccccc00000000fffffffffafafafa0000000000000000cc00cc00cc00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00cc33cc33cc33cc33cc33cc33cc33cc33ffff0000aa000000ffff0000aa000000
  | 0, 8 => 0xffffffffaaaaaaaaffffffffaaaaaaaafff00000fff00000fff00000fff00000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffff00000000ff00ff0000000000cccccccc88888888cc88cc8888888888fffcfffcf0f0f0f0fffcfffcf0f0f0f0ffffff00ffffaa00ffffff00ffffaa00
  | 0, 9 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ff00ff00cc00cc00ff00ff00cc00cc0000000000ffffffff0000ffffffffffff33333333333333333333333333333333cccccccc88888888cccccccccccccccc0000000055ff55ff0000000055ff55ff33333333777777773333333377777777
  | 0, 10 => 0xffffffffffffaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f00000000088cc88cc88cc88cc00cc00cc00cc00ccffff0000ffff0000ff000000ff000000ffff0000aaaa0000ffff0000aaaa000000ff00ff55ffffff00ff00ff55ffffff00ff00ff00ff00ff00ff00ff00ff00ffcccccccc888888880000000000000000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0fffffffffffffffffafa0000fafa0000ffff0000ffff0000ffffffffaaaa0000ffffffffaaaa0000ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffffffffffff00000000cccccccc88888888ffffffffaaaaaaaa
  | 0, 12 => 0xff00ff00fa00fa00ff00ff00f000f000f0f0f0f0f0f0f0f0c0c0c0c080808080ff00ff00fa00f000ff00ff00fa00f000aaaaaaaaaa00aa00aaaaaaaaaa00aa003333333333333333ffffffffffffffffffccffcc88888888ffccffcc88888888ffff0000ffff0000ffff0000aaaa0000cccccccc88888888ffffffffffffffff
  | 0, 13 => 0xffff0000f8f80000ffff0000f8f80000ffffff00ffffff00ffffff00ffffff00cccccccccccc0000cccccccccccc0000ffccffcceecceeccffccffcceecceecccc00cc0088008800cc00cc0088008800f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000cccccccc88888888cccccccc00000000
  | 0, 14 => 0xaa000000aa000000aa000000aa000000fffffffff8f8f8f80000000000000000ffccffccffccffccffccffccffccffcccccccccccccccccccccccccc88888888ffffffff88888888ffffffff88888888aaaaaaaaaaaaaaaaaaaaaaaa00000000f0f00000f0f00000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 15 => 0xffffffffaaaaaaaaffffaaaaaaaaaaaaff00ff0088008800ff00ff000000000000ff00ff55ff55ff00ff00ff55ff55ff00ff00ff55ff55ff00ff00fffffffffff0f0fffff0f0fffff0f0fffff0f0ffffffccffccccccccccffccffccccccccccffff0000fafa0000ffff0000fafa000088cc88cc88cc88cc88cc88cc88cc88cc
  | 1, 0 => 0xffccffccffccffcc0000000000000000ccccccccccccccccffffffffffffffffffff0000ffff0000ff000000aa000000fafafafafafafafa0000000000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0cccccccc88880000cccccccc88880000cccccccccc00cc00cccccccc0000000033333333333333330000000000000000
  | 1, 1 => 0xff00ff00f000f000ff00ff00f000f000faf0faf0faf0faf0faf0faf0faf0faf0ff00ff00ee00ee00ff00ff00ee00ee0077337733773377337733773377337733faf0faf0f8f0f8f0faf0faf0f8f0f8f0fffa0000fafa0000fffa0000fafa0000ffff0000ffff00000000ffff0000ffffff00ff00ff55ff55ff00ff00ff55ff55
  | 1, 2 => 0x330033ffffffff00330033ffffffffaaaa0000aaaa0000ffff0000ffff0000fff00000faf00000fff00000faf00000ffccffcccccccccc0000000000000000ff00ff00aa000000ff00ff00aa00000000ff00ff00aa00aa00ff00ff00aa00aaffffffffff00ff00ffffffffff00ff00fcfcccccf0f00000fcfcccccf0f00000
  | 1, 3 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8cccccccccc00cc000000000000000000ccccccccc8c8c8c80000000000000000ff00ff00ff000000ff000000ff00000055555555555555555555555555555555f8f0f8f0f8f0f8f0880088008800880088ff88ff88ff88ff88ff88ff88ff88ff00cc00cc00cc00cc00cc00cc00cc00cc
  | 1, 4 => 0xffffffffccccccccffffffffccccccccffffffffff00ff000000000000000000ff00ff00aa00ff00ff00ff00aa00ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff00ffffffffaaaaaaaaffffffff00000000fafa0000fafa0000fafa0000fafa0000
  | 1, 5 => 0xffffffffffffffff00000000ffff0000aaaa0000ffff000000000000f0f0f000f0f0f000f0f0f000f0f0f000ccccccccccccccccc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000ff00ff33ff33ff00ff00ff33ff33fff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff0000ffff0000ff00000000000000
  | 1, 6 => 0xffffffffaa00aa00aa00aa00aa00aa00ff00ff00c800c800ff00ff00c800c800ffff000088880000ffff000088880000ff00ff00fa000000ff00ff00fa000000f0f0f0f0f0f00000f0f0f0f0f0f00000333333337777777700000000000000000000ffff5555ffff0000ffff5555ffffffff0000fafa0000ffff0000f0f00000
  | 1, 7 => 0xfff00000f0f00000fff00000f0f00000f0f00000f0f0000000000000000000000000ffffffff00000000ffffffff0000fcf0fcf0f8f0f8f0fcf0fcf0f8f0f8f0fffffffffafa0000fffffffffafa0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaff00ff00fa00fa00ff00ff00fa00fa00cccccccccccccccccc00cc00cc00cc00
  | 1, 8 => 0xff00ff00ff00aa00ff00ff00ff00aa00cccccccccccccccccccc0000cccc0000aaaa0000aaaa0000000000000000000088cc88cc88cc88cc000000000000000088888888880088008888888888008800c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aaaa0000aaaa0000aaaa000000000000cccc3333cccc3333cccc3333cccc3333
  | 1, 9 => 0x5050505ffffffffffffffffff00ff00ff00ff00ff000000ff000000ff00ff00aa00aa00ff00ff00ff00ff00f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000777777770000000077777777cccccccccccccccc888888888888888888cc00cc88cc00cc88cc00cc88cc00ccf0f0f0f0f0f000000000000000000000
  | 1, 10 => 0xffffffffffffffffffff0000ffff0000fff0ff00f0f00000fff0ff00f0f00000ffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000f0f0f0f0f0f0f0f0f000f000a000a000ff00ff00ff00ff00ff00ff00aa00aa00ffccffcc00000000ff00ff0000000000cccccccccc88cc88cccccccccc88cc88
  | 1, 11 => 0xf0f0fffff0f0ffff0000000000000000fa00fa00fa00fa00fa00fa00fa00fa00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaaa88aa8888888888aa88aa8888888888fc00fc00fc00fc00fc00fc00fc00fc00f0f00000f0f00000f0f00000000000003333333333ff33ff3333333333ff33ffc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8cc
  | 1, 12 => 0xaaaaaaaa88888888aaaaaaaa88888888cccccccccccc00000000000000000000ffff0000faf00000ffff0000faf00000ffffffffaaaaaaaaffff0000aaaa0000ffccffccccccccccff00ff0000000000fffffffffafafafaffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0f800f800f800f800f800f800f800f800
  | 1, 13 => 0xffff0000ffffffffffffffffffffcccccccccccccccc33333333333333330000000055555555fffffffffffffffffffffffffaf0faf000000000000000000000ffff0505ffff0000ffff0505ffff33333333222222223333333322222222cccccccccc00cc00cc00cc00cc00cc00ff00ff00f800f800ff00ff00f800f800
  | 1, 14 => 0xffccffccaa88aa88ffccffccaa88aa880000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff000000000000ffffffffffffffffffffffffff00ffffff000000000000000000ff00ff00ff00ff0000ff00ff00ff00ffffffffff888888880000000000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
  | 1, 15 => 0xff00ff00aa00aa00ff000000aa0000000f0f0f0f0f0f0f0f0000000000000000ffffffffaaaa0000000000000000000000ffff0000ffff0000ffff0000ffff00cccccccccccccccccc00cc0088008800ffffffff00000000ff00000000000000cccccccc33333333cccccccc333333338888888888888888ffffffffffffffff
  | 2, 0 => 0xf0f0c0c0f0f08080f0f0c0c0f0f08080ffffffff0000000000000000ffffffffff88ff8888888888ff88ff88888888880f0f00000f0f00000f0f00000f0f0000ffccffcccc00cc00ffccffcccc00cc00ffaaffaa00000000ffaaffaa0000000088cc88cc8888888888cc88cc88888888cccccccccccc8888cccccccccccc8888
  | 2, 1 => 0xcc000000cc000000cc000000cc000000aaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff88888888888888880000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f000f0f0a000f0f0f000f0f0a000ffeeffeeaaaaaaaaffeeffeeaaaaaaaa
  | 2, 2 => 0xcccccccc8888cccccccccccc8888ccccfffffffffa00fa00fffffffffa00fa0000ff00ff05ff05ff00ff00ff05ff05ffffffffffffffffffff00ff00aa00aa00ff00ff00aa00aa000000000000000000ffccffccff00ff00ffccffccff00ff00ffffffff00000000aaaaaaaa0000000088cc88cc88cc88cc8888888888888888
  | 2, 3 => 0xccccccccddddddddccccccccddddddddcccccccc88cc88cccccccccc88cc88ccffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000ff00ff00fa00fa00ff00ff0000000000fff0fff0f0f0f0f000000000000000000000ffff0000ffffffff0000ffff0000ffaa0000aaaa0000ffaa0000aaaa0000
  | 2, 4 => 0xaaaaffffaaaaffffaaaaffffaaaaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa05050505050505050505050505050505fafffafffafffafffafffafffafffafff0f0f0f0f0f0f0f0fff0fff0fff0fff0fffffffffafaf0f00000000000000000
  | 2, 5 => 0xfffffffffafafafafffffffffafafafafafafafa00000000fafafafa000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aff00ff00aa00aa00aa00aa00aa00aa00ffccffccffccffccff00ff00ff00ff0055005500550055000000000000000000aa00aa00aa000000aa00aa00aa000000fafafffffafafffffafafffffafaffff
  | 2, 6 => 0x44444444444444444444444444444444fafafafac8c8c8c8fafafafac8c8c8c833333333333333332222222222222222ffffffffaaffaaffffffffffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb00000000550055000000000055005500ffffffffffffffffcccccccc88888888
  | 2, 7 => 0xfffffafaaaaaaaaafffffafaaaaaaaaaccccffccccccffccccccffccccccffccaa00aa00aa00aa00fffffffffffffffffffffffffafafafafafafafafafafafaffffffff00000000ffffffff0000fffffffffffff0f0f0f0fffffffff0f0f0f0ffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafa
  | 2, 8 => 0xccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffff000000005555555500000000555555558888aaaa8888aaaa8888aaaa8888aaaaccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaa33333333333300003333333333330000ffffffff00330033ffffffff00330033
  | 2, 9 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fafafafafafafafafafafafa00000000bbbb0000bbbb0000bbbb0000bbbb0000ffffffffffff0000ffff0000ffff000000000000ffccffcc00000000ffccffcc5550555055505550555055505550555005ff05ff05ff05ff05ff05ff05ff05ff00000000aaaaaaaa00000000aaaaaaaa
  | 2, 10 => 0xfefefefefefefefefefefefefefefefeffccffccffccffccccccccccccccccccf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffffffffffffffffaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff888888888888ffff888888888888f0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 2, 11 => 0x5050f0f05050f0f05050f0f05050f0fccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaa00ffffaa00ffffaa00ffffaa00ffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafa00fa00fa00fa000000000000000000
  | 2, 12 => 0xffffffffaaaaaaaaffaaffaaaaaaaaaa00ffffff00ffffff00ffffff00ffffff05050505050505050000000000000000aa00ff00aa00ff00aa00ff00aa00ff00aa00aa0088008800aa00aa0088008800ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ffffffcc00000000ffffffcc00000000
  | 2, 13 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fafa0000fafa0000f0f00000f0f000000505050505050505ffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaaaaaaaaaaaaaaa8888888888888888fffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc
  | 2, 14 => 0xffffffff00000000ffffff0000000000aaffaaffaaffaaff00ff00ff00ff00ffffffccccffff8888ffffccccffff8888aa88aa88aa88aa88aa88aa88aa88aa88fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8fafaf0f0fafaf0f0fafaf0f0fafaf0f0ffaaffaaffaaffaaffaaffaaffaaffaa55550000555500005555000055550000
  | 2, 15 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaabbbbbbbbbbbbbbbb0000000000000000ffffaaaaaaaaaaaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffaaffaaaaaaaaaaff00ff0000000000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 3, 0 => 0x30303030f0f0f0f030303030f0f0f0faaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaa00aa00aa00aa00fffafffafafafafafffafffafafafafaff00ff00ffffffffff00ff00ffffffffaaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444ffcc0000ffcc0000ffcc0000ffcc0000
  | 3, 1 => 0xaaa00000aaa00000aaa00000aaa00000ffffffffffaaffaaffffffffffaaffaa0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000fffffffff8f8f8f8fffffffff8f8f8f8aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 3, 2 => 0xff00ff00ff00ff33333333333333333030303030303030fafafafafafafafaffffffffffffffffff00ffccff00ffccff00ffccff00ffcc55005500550055005500550055005500fff0fff0faf0faf0fff0fff0faf0faf000ff00ff00ffffff00ff00ff00ffffff07070707070707070707070707070707
  | 3, 3 => 0x5555000055550000000000000000000055555555550055005555555555005500fafa0000fafa00000000000000000000fcfc0000f0f00000fcfc0000f0f00000fffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc
  | 3, 4 => 0xccccccccccccccccccccffffccccffffffffffffffffffffffffffffaaaaaaaaff00ff00cc00cc00ff00ff0000000000aaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaa0000aaaa0000aa000000aa000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 3, 5 => 0xff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0550000005500000055000000550000008888888888888888cccccccccccccccc0f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c888800008888000088880000888800008888cccc8888cccc8888cccc8888cccc
  | 3, 6 => 0xccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff8888ffff8888ffff8888ffff8888ffffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffccffccccccccccccccccccccccccccfafafafafafafafafafa0000fafa0000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000
  | 3, 7 => 0xffffffff55005500ffffffff55005500ffffffaaaaaaaaaaffffffaaaaaaaaaaf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f055555555555555550000000000000000fcfcfcfcf8f8f8f8fcfcfcfcf8f8f8f8ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff000005050505050505050f0f0f0f0f0f0f0f
  | 3, 8 => 0xf0f0fffff0f0ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffffaaaaffffaaaaffffaaaaffffaaaaaaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000aaffaaffaaffaaffffffffffffffffff
  | 3, 9 => 0xffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000ccccccccffffffffccccccccffffffff00003333000033330000333300003333ffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaaaaaaffaaffaaffaaffaa050f050f050f050f050f050f050f050f00000000555555555555555555555555
  | 3, 10 => 0xfffffffffafafafaf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f00000f0f00000aaaa00aaaaaa00aaaaaa00aaaaaa00aaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaddccddccddccddccddccddccddccddccffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffaaaaaaaaffffffffffffffff
  | 3, 11 => 0xaaaaafafaaaaafafaaaaafafaaaaafafaaff00ffaaff00ffaaff00ffaaff00fffa00f000fa00f000fa00f000fa00f000fffc0000fffc0000fffc0000fffc0000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00ffffff00aaaaaa00ffffff00aaaaaa00aaffffffaaffffffaaffffffaaffffff
  | 3, 12 => 0xffeeffee00000000ffeeffee00000000fafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaafafafafafafafafaf0f0f0f0f0f0f0f005000500050005000500050005000500aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000
  | 3, 13 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffccffccff88ff88ffccffccff88ff88ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff88888888ffffffff00000000aa00aa00aa00aa00ff00ff00ff00ff00f0f00000f0f00000ffffffffffffffff00000000000000003333333333333333aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 3, 14 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00fffffffffafaf0f0fffffffffafaf0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f088008800880088008800880088008800aaaa0000aaaa0000ffffffffffffffff55555555555555554444444444444444ffffffff00000000ffccffcc00000000
  | 3, 15 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 4, 0 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aa00aa00aa00aa00aa00aa00000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaafffffa000000fa000000fa000000fa000000ffff0000aaaa00000000000000000000ffaa0000ffaa0000ffaa0000ffaa0000
  | 4, 1 => 0xff00ff00cc000000ff00ff00cc000000ffffffffaaaaaaaacccccccc88888888050500000505000005050000050500005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffffaa00aa00aa00aa00aa000000aa000000ffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 4, 2 => 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaa33333333333333333333000033330000ffff0000f0f00000ffff0000f0f0000000000000aa00aa0000000000aa00aa00ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff000000
  | 4, 3 => 0xfafafafa00000000fafafafaffff0000ff000000ffff0000ff000000ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300faf0faf0faf0faf00000000000000000f8f8f8f8f8f8f8f800000000000000000000fff00000fff00000fff00000fff000330033333333330033003333333333
  | 4, 4 => 0xffffffffaaaaffffffffffffaaaaffffff00aa00aa00aa00ff00aa00aa00aa00ccccccccccccccccc8c8c8c8c8c8c8c8fefefefefafafafafefefefefafafafa00ff00ff0000000000ff00ff00000000ffffffffffffffffff00ff0000000000ffffffffaaaaaaaaff00ff00aa00aa00fffff0f0fafaf0f0fffff0f0fafaf0f0
  | 4, 5 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffffccffffffcc0000000000000000ccffccffccffccffccffccffccffccff00ff00ff00cc00cc00ff00ff00cc00ccffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffff00ffff0000ffffff00ffff0000
  | 4, 6 => 0xffff0000ffff0000ffff00ffffff00fffac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffffffffffcccccccc0000000000000000ff00ff00ff00ff00ff00000000000000
  | 4, 7 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000ffff0000ffff0000ffaa0000ffaa0000aa00aa00aa00aa000000000000000000f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 4, 8 => 0xfffa0000fffa0000fffa0000fffa0000fff0fff000000000fff0fff00000000088aa88aa88aa88aa88aa88aa88aa88aaf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f0f00000f0f00000f0f0f0f0f0f0f0f00a0a00000a0a00000a0a00000a0a0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000
  | 4, 9 => 0xff00ff00ff00ff00ff00ff00cc00cc00aaff0000aaff0000aaff0000aaff0000fff0fff0fff0fff000000000000000000f0f00000f0f0000000000000000000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000
  | 4, 10 => 0xffffccccaaaa8888ffffccccaaaa8888fefefefeaaaaaaaafefefefeaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000bb00bb00bb00bb00bb00bb00bb00bb0000000000aaaaaaaa00000000000000003333333300000000333333330000000000330033003300330033003300330033
  | 4, 11 => 0xffffaa00aa00aa00ffffaa00aa00aa00fcfc0000fcfc0000fcfc0000fcfc0000ff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc0000000000000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0fffffff00ffffff00ff00ff00ff00ff00f0f0f0f0fafafafaf0f0f0f0fafafafa
  | 4, 12 => 0xf8f80000f8f80000f8f80000f8f80000ffccccccffccccccffccccccffccccccfffff0f0aaaaa0a0fffff0f0aaaaa0a0f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fbbaabbaabbaabbaabbaabbaabbaabbaafafafafafafafafac8c8c8c8c8c8c8c8ffffeeeeaaaaaaaaffffeeeeaaaaaaaa
  | 4, 13 => 0x554455445544554455445544554455445555555555555555505050505050505000000000555500000000000055550000ffffffffc8c8c8c8ffffffffc8c8c8c8000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 4, 14 => 0xcccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00000000000000000a0a0a0a0a0a0a0a0000000000000000fcfcfcfc00000000fcfcfcfc00000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffff55550000ffffffff55550000
  | 4, 15 => 0xffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000
  | 5, 0 => 0xff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000ffaaffaa00000000f0f0f0f0f0f0f0f000000000f0f0f0f0cccccccccccccccc00cc00cc00cc00ccfafafafafa00fa00fafafafafa00fa00fff0fff0f0f0f0f0ff00ff0000000000
  | 5, 1 => 0xffccccccccccccccffcccccccccccccc00005555555555550000555555555555ffffaaaa00000000ffffaaaa00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0ffffffffeeeeeeeeffffffffeeeeeeeeffccffccfcccfcccffccffccfcccfccc
  | 5, 2 => 0xaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000cccccccc00000000cccccccc000000005555555500000000ffffffff000000005555ffff000000005555ffffffffffff00000000fff0fff000000000f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 5, 3 => 0xffffffffaaaa0000aaaa0000aaaa000055555555555555555555555500000000fffffffffafafafafffffffff0f0f0f000550055555555550055005555555555fafafa00fafafa00fafafa00fafafa00ffffffff05050505ffffffff05050505fcfcfcfcf0f0f0f0cccccccc00000000fffffffff0f0f0f00000000000000000
  | 5, 4 => 0xccccccccccccffffccccccccccccfffffffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0000000f000000000000000aaaa000000000000aaaa0000ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 5, 5 => 0xf0f0f0f0f0f0f0f000f000f000f000f0ffffffffffffff000000000000000000fafac8c8fafac8c8fafac8c8fafac8c855555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa0000000005050505000000000505050500ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffff
  | 5, 6 => 0xff00ff00ff00ff00ff00ff00ff000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f500ff00ff00ff000000ff00ff00ff0000ffffffff55555555ffffffff00000000ffffff00ffffff00ffff0000ffff0000faf00000faf00000faf00000faf00000f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4fffcfffcfffcfffc0000000000000000
  | 5, 7 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffcc00cc00ffffffffcc00cc005454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 5, 8 => 0xfffff000fffff000fffff000ffffffafaf0f0fafaf0f000000000000000000000000000ff00ff0000000000ff00ffabababababababababababababababab0000ffff0000ffff00ffffff00ffffff00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000cccccccccccccccc
  | 5, 9 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f00000f0f00000f0f0fffafffafffafffafffafffafffafffaf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 5, 10 => 0xfa00fa00fa00fa00f000f000f000f000ff00ff00ff33ff33ff00ff00ff33ff33fffffafafafafafafffffafafafafafaff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ffaa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000
  | 5, 11 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaa00000000ffffffff00ff00ffffffffff0505ffff0505ffff0505ffff0505ffffffffffff44444444ffffffff44444444f0f0fffff0f0ffffffffffffffffffff0000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfc
  | 5, 12 => 0xffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500fffffffffffffffffafafafafafafafaffffffffffffffffff00000000000000fffffffffaf0faf0fffffffffaf0faf0aaaaaaaaaaffaaffaaaaaaaaaaffaaff00000000ff00ff0000000000ff00ff00
  | 5, 13 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffff888888888888888888888888f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 5, 14 => 0xf0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000ffffccccffffccccffff0000ffff0000
  | 5, 15 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffffccccccccccccccccccccccccaaaaaaaaffffffffaaaaaaaaffffffff000f000f000f000f000f000f000f000fffaaffaaffaaffaa0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 6, 0 => 0xff00ff00ff00ff00aa00aa00aa00aa0000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 6, 1 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000
  | 6, 2 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc03030303030303030303030303030303ff00f000ff00f000ff00f000ff00f000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 6, 3 => 0xffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ffffffff00000000cccccccc00000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000fffffcfcfffffcfcfffffcfcfffffcfcff00ff00ff00ff00cc00cc00cc00cc00
  | 6, 4 => 0xfffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0000005555000055550000555500005555fffff0f000000000fffff0f000000000ffffffffffffffffffffccccffffccccff00aa00ff00aa00ff00aa00ff00aa00
  | 6, 5 => 0xffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300
  | 6, 6 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0
  | 6, 7 => 0xfffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ff00ff00000000000000000000000000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000
  | 6, 8 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180501000400c02004004
  | 5, 0, 0 => 0x6c0e0341a05d403014040640050600e0340905d40a00c0e004005048030080d01d4030080700011503c160340902d4030540503400500c02024140454030340404c005048030140d0114030140400011500c100080700140f0380d0300b502806014090014030080801c005
  | 5, 0, 1 => 0xa40e0341a0a140309c0203400500c0d01c2600140a0180e02400500c02034250014030080d090005054230202200140f0840d0240b50080d01c1c00141b0840d02417500c20014040014030080706400500c1f024170454030081e07400503c0e0341a02d40503404070005
  | 5, 0, 2 => 0x1b0380d0b017500c150382b0014290380d0242a500c05020040014290840d024285
  | 6, 0, 0 => 0x1b0380d0f42d05d80002821020090700060000a00c21034090f180000c150203b0b4006000290380d0243a0a180002803034390b40060000a0e00e0200900180000c02034370b4006000290380d024280d98000d403008080240060001b0d00d0242d05d800028030840d0cc326000290c40d0242d0a180000c0e0201a0c00060000f0382f0340902d8000b81b0380d0242d6
  | 6, 0, 1 => 0x290380d0242d0a18000480a00c0e0344a6000030080d0244900180002803038081200060000a00c0e0b00004580011c030540d0ec0060000a1180e114090018000280308444024006000120280308409045800028030841a0001160000a00c0e0341a0a180000c0e10c0d108006000031041503822001800028400fc0d0240060003e0a4210340900180000c21034090c0006
  | 6, 0, 2 => 0x30341d0b4260018000280e1500d0680060000a14c0e0200900180002803034091480060000f0380d0b44b02d800028030c40d0680060001b034090b45105d8000480a00c0e0342c6000030380d0c0001418000280313c0d0684e60000a00c050340900180000c4d0bc0d01000600012028030840d0698000280307c080240060000e034090b44c02d80006c0e0342d12c176
  | 6, 0, 3 => 0xa00c210340700180017029038080240060003500c100080900180002803084080003260000316c0d0242d0018000280d068510700060000a00c0e1681a001800164030380d0b017600003084430340900180004858028030380d60000a00c2b02451001800028530380d0245760000f034090b45102d80000c34158090b41760000a00c1a064510018000280303451154006
  | 6, 0, 4 => 0x290380d1b42d0a1800028031b00d1ac0060000a00c0e1a8091a58000280307c0d1a00060000a00c6703409001800028030381a1980060001b038090b417045800028031940d024006000030080d0746400180018c0a00c210340060000a00c620380d001800028610840d02400600060028030380d001800028030385f0680060005e0480a1740e02580005423020090b4006
  | 6, 0, 5 => 0x12028030381a06580002803034781440060000a0380d0241c0f180000c150bc0d0ec0060280208c0802477001c00028030380d0247660000a1d42302022001800028030840d1d00060007300c0e0101900180003c0e0242d02c1160001b0380d0247205d8000480a1c40e0247060000308408024300018000286f0380d0240060000a1b8230341a0018000282108c08024006
  | 6, 0, 6 => 0x7f03c0e0340902d8000480a0380d0681c60000a00c7e034000c980002803024191f40060000310c090b44e04580011c290380d0242860000a00c0d0247c00180a008230202d0003270000a0387b0681c0018001cc0e034040700060000a1e8230202d0018000280e0681c0001160000a00c0502009001800028790380d0003260000a00c21034090a18000a40e020090b4286
  | 6, 0, 7 => 0xa00c0e20c1a0018001e40e034090c00060000a00c0e034090a980002803038080680060000a1e40e034090f180002803034821440060003500c020344b00180000c150380d0880060001200c4d034040b58000280d0247d0700060000a08454034090018001780a00c0e068006000030080d2042d001800028030844b0640060000a00c210340020180000c4d0102d000116
  | 6, 0, 8 => 0xa00c211680900180002803038780001160000a00c0d23051001800028031348b0240060000a2280e03409001800028030380d0685760000a0380d0242d225800028032200d0680060000a00c0e0888704580000c0d068510c00060000a00c0e01c19001800028210344b070006000860480a00c21035800028212140d0240060000a00c0d1a0510018001780a00c0e024846
  | 6, 0, 9 => 0xa00c0e0b49404580002803034481440060000a00c9302419001800028030384b1a41160000a00c0d068920018000480a00c0e0347860009100c020341a00180000c340242d05c1160000a00c0e240220018000280307c0d12c0060000a00c2117c090018000280e034070700060000a00c8f23809001800028030380d0f03260000a00c8d0341a001800028180380d024006
  | 6, 0, 10 => 0x3038050340400180002803020781440060000a00c0e208000458000d4031e8020340060000a00c0e0249a00180002893034090700060000a00c0d2649800180006c0e034091c01760000a00c091446904580000c020341d0e8006000030380d088970018000480a2580e0200960000a06c0e0341a00180000c0f0380d030006000030080d074000d9800028950380d024006
  | 6, 0, 11 => 0xa100c0e024170458000480a00c210241960000a00c21068190018000480a00c0e0348260003500c02024000458000280e2807b0240060000a00c0d27c5100180000c0e06830000116000030080d0b400279800028030380d0f09d60000f0380d0247002d8000289c020090b4006000290380d0249b0a1800028030347d0003260000a00c0e1a00004580000c0e034090c03c6
  | 6, 0, 12 => 0xa700c210340400180000c020242d2981160000a0847b0241c0018000483500c020340960000a2940d0241c001800028030382c064006000030544d0342d001800028030381a2900060001200c0e0341a0c1800028210241c000116000030543b0b40004580028c290380d0242860000a00c100381a0018000a40e0bc0d0242860000a00ca2034090b58000480a00c0e034686
  | 6, 0, 13 => 0x5e028030840900180000c210344b0c000600012028030380d121800038a8034090b41760000a0380d0b01c00180006c0e0340908817600003034091f43000180000c15038080880060000a00c1f0240004580002803038480001160000a00c210346d0018000280303856068006000120282103409071800048030540d0ec2d60000a0840d0681c00180000c0f0382d044326
  | 6, 0, 14 => 0xa2c00e034090018000a40e0342d12c286000af00c0e034090b580208c080242d0001770000a2b80e020090018000280324c0d0003260000a00c0e0686904580003c0e034090880b60000a00c0e2b41a001800028030840d2b00060000a00c0e068ab00180000c0d0102d2a80060000a00c2120c0900180002803084080240060000a14c0e2a4090018000480a00c1f034096
  | 6, 0, 15 => 0xa14c0e0204b001800028b5038080240060000a00c21000110c98000480a00c0e0349f60000a00cb40340900180002803038080005060000a14c0e2cc09001800028030d00d06800600029034090b4510a180000c1508c0d0880060000a00c0e034002c9800028030140d12c006000030380d01c30001800028030840d0245760000a03808024b1001800028460380d068006
  | 6, 1, 0 => 0xf038a00340900180003c0e0242d0640b6000030380203407001800028790380d024006000030540e0341a00180000c020201d0b40060000a00c102e409001800028530200914400600012028030840d0c980000c93034090c00060001b038090b41905d8000281b0840d0240060280208c08024000d9c0002854034b80b44e6000030080d024b7001800028032d80d024006
  | 6, 1, 1 => 0xa00c21024a4001800048030840d024306000030840d0683000180000c620540e0340060000a1840e034091a58000288a0400e0240060000a00c1008409001800028031e8050340060000a0381a0641c00180002803084bc0240060000a0843f020090018002ec290380d02400600003084090c00004580006c0e034092e81760004700c020341d001800028030341a144006
  | 6, 1, 2 => 0xa2fc0e024700018001340d0102d0700060000a00cb90349f001800028030840d1200060000a00c0e024692f98000a40e2cc090b428600012028030140d025800028030140d0680060000a00c211580900180000c4d0102d0640060000303c160340900180000c0e0342c0c00060000a00c05024000458000380d0242d2f400600029038090b4280458000280e0ac09070006
  | 6, 1, 3 => 0x3040020742d00180006c0e0342d05c326000030080d074c3001800028460840d0240060000a00c0e0680004580000c150380d3080060000a00c210246904580006c0e034093041760000a00c0e2a41a0018000480a14c0e0200960000a14c0e0201a00180002803084ad0240060000a00c0e034090f180002803084092ac0060000a00c20038090018000280e034c00b4006
  | 6, 1, 4 => 0xa00c210343d0018000280e034780700060000a00c0e2cc1a00180003c0e0342d02c3260000a00c0e1a4111418000a40e0242d0a0c860000a00c210349f001800028030340904c0060000a00cc70341a00180003c0e034c60b40b600012028030380d069800028032e40d12c0060000f0380d0240b315800028030387b0680060000a00c0d144003118000280303878064006
  | 6, 1, 5 => 0xa00c0e20819001800164030380d068176000030082f0341d00180002853038cc0240060000a00c0806851001800028030840d12c00600c02020090e80005dc00028030140d010006000030380d010cb00180000c15034221440060000a00c21034ca001800028031d40e0ac006000600480a00c0e03580002803034091f4006000030080d0749b00180002803034c9144006
  | 6, 1, 6 => 0xa0380d2081c00180000c0e0ac090c0006000d50380d0242d001800028031e051000116000290380d0242835180002803084d30240060003500c020241900180000c0e068190c00060000a00cd20341a00180000c0e3440d0880060000a00c21034d000180033c0a00c0e0340960000a00c0e1a01900180003cce034090b40b6000030542103409001800028033340d024006
  | 6, 1, 7 => 0x150343b0b41c00180000c020342d3640060000a00c0e120190018000285d0380d0240060000a00c0d1440014180002803034d81440060000a00cce0b4110c98000d40203409070006000290380d024700a1800028d70380d0680b60000a358230242d0018000380d0681c0c00060001202803034781458000280e034680700060000a084090641c00180000c150ec2d064006
  | 6, 1, 8 => 0xa14c21020090018001cc03038080100060000a07c0d0241c001800028031e8210340060000a0380d1201c0018000480a00cb9034096000030540e08800045800028032e40d0680060000a0382d070df0c980002803040de02400600003374020341d00180000c150380d3700060000a00c930340900180000c1536c0d0b40060001b038da0242d05d8000280307c09064006
  | 6, 1, 9 => 0x30380d1e030001800028e40380d0240b6000030080d02400051800028030847b0240060280338c230342d001c00388030380d0241760000a00ca5034090018000480a00c0e0201a60000a00c210240004580002803384e00240060000a0380907069045800048030540e034226000030540e1140d00180000c0f0380d0680060005e0480a00c0e06980002803084a9024006
  | 6, 1, 10 => 0xa0840d070000c9800028030840812c0060000a00ce803409001800028540342d1383260003500c02034000c980000c150380d39c0060000a00c0e0001114180002803084b30240060000a00c080247d0018000280e0349f0700060000a00c21064000c98000a40e0342d0a0e66000290380d024220a18000480a00c210340960000a00c210341a001800028e50380d024006
  | 6, 1, 11 => 0x30840906430001800028030380d024ec6000030380d208300018000d40303409098006000030081d0b40004580003c0e0242d02cbe60000a00c0e3301a001800028030380801c0060000a0380d024eb0018001600a00c0e0340060000a338a003409001800028030840d3a80060005900c210340905d800028030080d01c00600012028030380d14180000c02034e90b4006
  | 6, 1, 12 => 0xef03c0e034090b580002803014090640060000a06c0e034091a58000840d0241c0c00060001b0380d024170d98000a40e0242d0642860000a00c0e0342d3b98003b40a00c0e0241160001200c020341d0b580002803038690443260005e0285d03809001800028790380d27c0060000a00c1f034000c980000c0e034680c00060000f0380802470001800028030386a068006
  | 6, 1, 13 => 0x1b0380d0242d05d80003c0e034090e80b60000a1c40e0247000180002803034090b4f260000a0140d0241c00180002803038093c41160000307c0d0243000180000c410543b0b4006000030380d1203000180003c0e0340902c3660000a1e40e0344b00180000c150380d3c00060000a00c21034b800180006c0e034090e81760000a00c9302009001800028d70840d0240b6
  | 6, 1, 14 => 0xc0503404001400028033dc0d0ec00600012028030840802580002803084080680060000f0380d0242d02d8000380d0242d3d8176028030083f03409001c000380d0242d3d42860000303c2103409001800028030381a0640060005e0480a00c210258003d0290380d0242d600003038090c069045800028230342d3cc3260000a1e40d0245100180a2fc0208c090b4007
  | 6, 1, 15 => 0xa00c210341d00180000c21034300003260000a00c4d0341a001800038fa034090b40b60000a3380d0b40b0c98000d4030080d01c006000030380d3e42d0018000280e0341a0700060000a00c0e158091a5800028ce034c60b40b60000a00c0e0202c00180010c54034090b44e6000030380d27c30001800028030380d27c3c60000f0385a0242d02d8003e00a00c0e034326
  | 6, 2, 0 => 0xa00c1a1440004580002803084cc0240060000a00c05034000c980002803034091443c600086028030840d0018000a40e0342d0a03260000a00c210340014180000c4317c090b44e60000a254210340900180002803038093f41160000a00c0e024ab1a58000280d0242d3f00060000a1188f0242d0018000280324c0d2080060000a00c0e0344b0f1800028030840d3ec006
  | 6, 2, 1 => 0xa2580e0200900180002803080050240060000a00c21035000018000280d1e0510700060000a00c0d12c7d001800028033fc0d0240060000a00c0e068003f98000480a00c0d0685160000a14c0e020000c9800028031d40503400600012028790380d025800028790380d0680060007300c0d01051001800028031e0191440060000a00c211a80900180000c020341d1c0006
  | 6, 2, 2 => 0xa0383f0200900180000c020341d0880060000a14c0e024002f980003c0e020090b40b60000a2e40d0241c00180014c0e020090c00060000a00c0e0690400180000d030080d0b40060004706c0e0340905d80000d020380d068006000030540e088190018001cc030140d0100060000307c0d0240005d80002803035011440060001b038080242d05d80000c05034090c0006
  | 6, 2, 3 => 0xa00c2142409001800028530380d0242860000a038080681c001800028030380d0683c60007300c0e0100004580011c0f0380d0240b60000000c020340700140000d080540d0ec0060000a00c0e41c1a0018000540e034220700060000a00c0d01c51001800028030840906400602803008230341a001c00028033380d068006000030380d0242d41980000d050380d010006
  | 6, 2, 4 => 0xa00c091f40004580000c150350f0b40060000f0380d0250e02d80000c4d020040b40060000a00c0e0640014180000c0d0242d4340060000a4300d0242d0018000487300c0e0340460000a0840d0241c0018000280324c0d12c00600003038d10340042d8000480a00c0e0681160003500c02034090018000a40e034094282860003e0a40e0341a00180000c0e0341a0c0006
  | 6, 2, 5 => 0xa00d140340944d80000c020742d0640060000a00c0e024690458000480a00c0d0247d60000a00c0d0687d00180002803038090501160000a0380d0700014180000d120080d0880060000a00c2112c0004580011c031340d0100060000a00c160340900180000c21034094440060000a00c0d440510018000280338c0d0e80060000a00c0e0b4df0c9800028792e40d024006
  | 6, 2, 6 => 0xa00c21024003f980006c0e158090b41760000a4600e0200900180000c0d1e0510c0006000030343b0b49700180000c0e10c0d0680060000a00c0e01c00045800028790840d02400600012028033340d02580002803038081e00060000a0380d45c1c001800458030080d0240060000a00c0d02515001800028032e40d00032600012028030840d12d800028ce020091c0006
  | 6, 2, 7 => 0x120285d0380d02580000cb9034090c00060000a00cb9034090f18000291d0840d4700060000a00c930240004580006c0e0bc0d0241760000a1840e0341a0018000280346c0d0240060000a00c21034000c9800028030382d4683260000a00c21034c6001800028030342c1440060001b0380d0249b05d8000480a00c0e0340760000a4640e034090b58000080d0742d070006
  | 6, 2, 8 => 0xa038230201a00180002803038081a00060007300c150380d0018000480a00c930340960000a00c2102504001800028030380d0252060000a00c210351f00180002803038082080060000a00c0d4785100180003c0e0340926c0b6
  | 7, 0, 0 => 0x47028d70380d0240b70000a100030840d0240070000a00c0d0f42d1440070000a03928034090700070000a00c0d0e84b1440070000a00c0e025270001170000a4980d0242d494007000470380d0241c0c00070000a0387b024700700070000a00c0d1c05100032700003038440242d0c00070000a0380d490090700070005906c0e034090b417700012028030380d0252370000a00c0e4880d0240070000a00d21038090b4007
  | 7, 0, 1 => 0xa00c0e034091a40b700047028030380d2e000700003038430342d0003270001202803038092902d70012f00c0e4b80d0240070000a00c0e0242d4b4007000120280e034091c01c70000a00c0e034094b00070000a00c21034330240070000a00c7a0380d26c0070000a00d2b0380d0880070000a00c0e034090012a70000a00c4f0242d0644e70000a0380d0242d07028700012028030400e0242d70000a00c31034094a4007
  | 7, 0, 2 => 0xa00c21034090004e700134028030380d02400700012028030380d0252770000a00c0e035331e000700012028032580e0340970000a00c0e4c84b0001170000000c21034090c0006000030540e0342d12c0070000a00cdd0380d12c0070000a00c023780d0240070000a00c310242d0640070000a00c0e034094c40070000a00c0e0b4190008070280e08c080242d0001780000a00c0e035300680070000a00c0e1ec0949c007
  | 7, 0, 3 => 0xa00c0e4f00d0240070000a00c0d0b44b1440070005c028030380d0003270013a028030388e0240070000a038540242d0640070013b00c0e034090b40070013a028030380d0243c70000a00c7a0382f034007000f4028030380d0242d70000a00d390380d0240070000a4e00e2800d024007000030380d025370c0007000030380d024640c00070000a00c0d0b4ca1440070000a00c0e4d80d0240070000a00c0e0342d4d4007
  | 7, 0, 4 => 0x303c0e020090b40070000a00c0e1ec0926c0070000a13c0d0242d0704e70005e02803038091c0007000030540d0242d1440070000a00cdd03409144007000030380d1c04b0c00070000a1b82303409088007000a1028030380d12c0070000a00c21034090ec0070000a4fc030380d0240070000a0380d4f82d0700070012f028030380d27c0070013d0480a00c0e0340970001202803038560242d70000a00c0e158091c8007
  | 7, 0, 5 => 0x30380d0250a0c00070000a00c0e20c091c00070000a0382d12c1907000700143028030380d0b40070000a0c40d0242d0700070000a0380d0b41c000807000860480a00c0e0354270003e028530380d024007000000a40e034090b4286000860480a00c0e0b41970000a00c0e0342d5040070014000c0e034090b40070000a00c750380d30800700047028032e40d02400700012028030380d4c84b70000a35c0e034094380b7
  | 7, 0, 6 => 0xa00c0e034095240070000a00c0e0254800011700003038d1034090b40070000a00c9c034090b40070000a03823020091dc0070000a00c0e26c190003270000a00c0e035470b40070000a0380d0254607000700000028030140d0240060000a00c0e034ba0b00070000a00c0e0241951400700091028030840d0240070000a28c03038090001170003e0a40e034094280070000a0380d025440700070000a00c0e034091f4007
  | 7, 0, 7 => 0xa00c0e0840d12c0070000a00c0e53c090b40070000a00c0e5380d0240070004700c0f0380d0240070000a00c4d034090003670000a00c0e2cc0926c0070000a00c0e034095340070000a5300e020090b40070005e04847028030380970000a00c0e0bc7b024007000030380d0242d52c0070000a0380d49c1c0003270000a00c0e034092dc00700003034091c0510c0007000a102803034091440070000a00c0e03409528007
  | 7, 0, 8 => 0xa00c0e0209b12c0070000a00c0e024002f8c570000a544030380d02400700012028a300c0e0340970000a039500242d0700070001202803038ad0242d70000a00c020341d0b40070001211c0a00c0e020097000ed028030380d0240070000a00c0e0bc0d0680070001202803038090b4ab70000a0242d064510700070004702803038080680070000a00c0e034001a43270000a00c21020090b4007000120280303809088197
  | 7, 0, 9 => 0x3038080b4300003270005900c0e158090b417700153028030380d0680070008654812028030380d70000a0380d0241c514007000030380d024c20c00070000a00c7a0343b0b400700000028530380802400600086028030380d0b43270000a038230202d00032702803038230242200011800012028030380d0254870012f028030380d12c007000860480a0380d0b41c70000a00c4d034090e80070000a038090881c000117
  | 7, 0, 10 => 0x31d4150380d0880070000a00c0e55c0d3080070005c00c0e034090c000700047028030840d0240070000a00c0e035560880070000a0387b024220700070000a00c0e12c000443670000a00c21034091440070000a00c0e554090b40070000a00d140840d0240070000a00c0e034090b55470000a0380d26c1c0003270000a00c340242d00011700012028460380d0242d70000a00c0d088510003270000a00c0e0201d0b4007
  | 7, 0, 11 => 0x303c0e034094380070000a0385a0242d0700070000a00c0e0f42d0001170000a00c0e034092e80070000a00c0e0e84b0001170005900c0e0340926c17700152028030380d0240070012f02803034091440070000a00c2103409000327000120280e034090881c70000a03845034090700070009100c02034091c00070000a00c0e1c0000443270000a00c080249b1440070000a00c0d0249914400700c0e008080242d000178
  | 7, 0, 12 => 0xa0380d025590700070006300c0e0342d0c000700047028030380d07400700012028030380d12c3670004700c0e034300003270000a00c09144000443670000a00c75034221440070000a0382f0341c00032700012028030d00d0242d70000a00c71038090b40070000a00c0e3800d0240070000a00c4d034090b40070000a00c34034091c80070005e2180a00c0e0b40070000a00c0e2800d12c0070000a00c0e03409001587
  | 7, 0, 13 => 0x12028030380d1c0327000031e8150380d0b40070000a00c0e03409000f170000a00c0e0340957c0070000a00c7a3740e0340070000a00c0e0342d0a0327000030380926c190c00070000a0380d5782d5740070000a06c0e034091c00070008602803038080b40070000a00c0e024e70640070000a00c0e034095700070000a00c0d0242d56c0070000a00c0e0242d5680070000a0385f0242d07000700000028030380d068006
  | 7, 0, 14 => 0x30380d024300006970005e0280303809088007000030380d0884b0c00070000a5880e034090b40b70000a00c0e0b4ca0001170000a00c0e5840d0240070016000c0e034090b40070000a00ca00340914400700012028030380d0f42d700012028030380d0e84b70000a00c090e8510001170000a00c0e2a42d12c00700073028030380d12c0070005900c0e0bc0d0241770000e0340949c1c0c00070000a00c750840d024007
  | 7, 0, 15 => 0x35028030840d0240070008611c0a00c0e034007000030540e0242d0001170000a00d670380d0240070000a00cdd038090001170000a00c0e20c090880070000a1b80d0242d5980070009100c020341d0b40070000a00c0e034090016570000a00c0e034095900070000a00c7a0342d14400700047028030380d0005070000a00c0e024000d8fe70001202803034091443670000a1b8230242d0640070000a00c4d0340958c007
  | 7, 1, 0 => 0x16d028030380d0240070280303802020090003680000a0380d024e70700070000a00c0d0256c1440070000a00c0e24c0d0240070000303809064305200070000a00c0e0243a000fe70001202803034090e85170000a00ca90242d1440070007302803034091440070000a00c0e1ec2d12c0070000a00c0e034095ac0070000e08c080242d0c0007000030380d0256a0c00070000a00c0e034090b56970000a00c0d5a02d144007
  | 7, 1, 1 => 0xa00c0e5c80d12c0070000a00cae0380d024007000030380d025320c00070000a00c750ec2d0640070000a35c0e0340926c0b70004702803038cc0240070000a00d710380d0680070002e164030380d0242d70000a038230242d000be70000a00c0e020095c00070000a00c4f0342d1383270000a00c0e5bc2f0240070000a00c0e0356e0240070000e0340926c1c0c00070000303409088510c000700012028030380d0b4ca7
  | 7, 1, 2 => 0xa1e40e034090b40070000a5d4030380d0680070000a00c4d0340939c0070001200c150380d0242d700012028033740e03409700047028030386a02400700003038091c030000117000030540e034095d00070000a00c0e034092c4007000a102803038090001170005900c34034090b41770000a00c310342d0003270000a00c0e5cc0d02400700003038090b430000be700012028030380d0b44b700c0208c0d0242d000178
  | 7, 1, 3 => 0xa00c0d0682d1440070000a00c0e5ec0d0240070000a35c0e0bc0d0240b70000a00c0d024721440070000a00d7a034090b40070000a5e403038090b40070000a0380d025780700070000a00c8f034090e80070000a038540342d0003270000a00c0e010220640070017700c0e034090b40070000e0bc0d0241c0c0007000030380d490090c00070000a00c0e2cc2d12c0070000a00c7b0242d1440070000a00c0d02576144007
  | 7, 1, 4 => 0xa00c020243a0640070000a1d40d0ec2d0700070000a00c0e0bc0d2e00070000a00c0e024a41c00070001200c0e034091c0307000122840a00c0e0340970000a00c2d064510003270003e0a40e034090b42870000a5f0030840d024007000030380d0242d0c02870000e03409070305200070001202803034090b45170000a00c10038091c00070000a00d72034091440070000a00c0d025741440070005900c0e0343d0b4177
  | 7, 1, 5 => 0xa00c0e1b42d0640070017f028030380d0240070000a00c530380d12c0070000a00c0e035450003270000a00cb50380d024007000120280e0242d0641c70000a00c7536c0d0b40070000a00c0e0344b0017e70000a00c0e025040003670000a00cb30242d1440070000a00c0e08409000117000a700c0e0102d0640070009100c02034090880070000a00c0e088000443270000a00c0e034090017d70000a00c6c0840d024007
  | 7, 1, 6 => 0xa00c0e025820640070000a00c0e034096040070000a038a8034090b40070280300823034090003680000a00c0e158091c000700073028030140d0240070000a06c0e034090880070005900c0e0342d12c1770000a0380d010220700070000a00cce034090003670000a00c0e0243a4100070000a00c0e168c60b40070000a00c080b44b14400700047028030380d4000070000a6000e020090b4007001520480a00c0e024197
  | 7, 1, 7 => 0xa00cce034090e80070000a00d840380d0240070000a00c0e03409000fd70000a00cb90bc0d0240070000303c0e0340926c0070000a0342d1441c0003270000a00c0e1682d0003270000002803034781440060000313c0d0242d0c04e70000a00d83034090e80070005e0480a00c0e0249b70001202803038210340970000a00c75038220001170000a00c0e0840d06800700012028030380d0883270000a00c0e1140d000327
  | 7, 1, 8 => 0x124bc0a00c0e0340970003e0a431034090b400700012028030380d0258870000a00c0e0242d61c007000030382d12c190c00070012f028030380d0680070001202803038080249b7000030c40d0242d0c00070280300823034090e8008000030380d0b430000807000a70380d0102d0700070000a038080241c0003670000a00c0d025861440070000a00c0e025850640070000a0080d0243a0700070000a00c5303409144007
  | 7, 1, 9 => 0xa6300e034090b4007001520480a0380d0241c700012028031d40e0342270000a00c75038450340070000a00c0e0351f0b40070000a00c0e0344b0008470000a00d8b0242d1440070000a0380d1b42d0700070000a0398a034090b40b700189028030380d0240070000a00d050380d0240070005900c0d0242d14417700047028030344b1440070000a00c0e17c2d0003270003e0a40e034090003670000a00c0e0351f514007
  | 7, 1, 10 => 0x30242d064510c00070000a0380d025820700070000a00c0e034096400070000a0380d024f00700070000a1180e0340963c0070018e028030380d068007000f80480a00c0e0340970003e0a40e034090e80070000a00c0e0242d6340070000303c0e0bc0d0240070000e1500d0242d0c0007000a700c4d034040b40070000a00c7a0382d0001170005e0480a00c0e0bc0970000a038080243a070007000120280303809044367
  | 7, 1, 11 => 0xa00c0e034094282870000a0380d025850700070280300823034090b40080000a00c0e0359312c00700086048030380d0b43070000a1b823034091dc0070000303809088300001170000a00c0e0353312c0070003e028030380d0680070001202803038a00340970000a00cce034090b40070001202803038090e81170007302803038090001170000a00d920380d0240070000a00c0e2b4091c00070000a00c0d0242d644007
  | 7, 1, 12 => 0x5e5480a00c0e024007000030380d26c300003270000a00c0e0342d6580070000a1180e034091c00070000a00cce168090b400700000028032e40d0240060000a35c0e0342d12c0b7001950480a00c0e034097000030380d0243051400700012028031e80e0342d70000a00c210fc0d0240070000a6500d0242d0700070005e0280e0242d0700070000e0342d12c1c0c00070005c0280324c0d0240070000a00c0d02451000847
  | 7, 1, 13 => 0x303845034090c00070000a00c0d02533144007001520280303808024007000120299800c0e0342d70001202803038a90242d7000121cc0a00c0e0340970003e0a40e034090b40070000a0380d2b02d07000700073028030380d0680070000a00c0d0242d65c4e7000030380d0242d0c00070000a00c10038090880070000a038830242d0700070000a00c0e034090b43c70000a00c210bc0d024007000470280308408024007
  | 7, 1, 14 => 0xa35c0d0242d1440b70000000c150380d0880060000a00c4d020090b400702803038080243a00017800153028030840d0240070000a00c0e025740001170000a00c0e0682d0001170000d0242d1441c0c0007000030385a0242d0c00070000a00c0e024720001170000a1b8230342d0003270000a00c0e020092e80070000a00c0d025931440070000a6640e034090b40070000a00c0e024a40880070001200c0e03409088307
  | 7, 1, 15 => 0x86028030380d26c007000030380d0c14800032700012028030387b0242d70000a00c0d2e02d144007000470280e034090700070000a00c0e670090b4007000030385f0242d0c00070000002803038080680060000a00c0e0bc0d0740070009100c020242d064007000030382f034300003270000a00ce123c090b40070000a00c0e0340966c0070000a00c34034091c00070000a00c750380d39c0070000a00c0e03409668007
  | 7, 2, 0 => 0xa00c0e034096840070000a00c0e020000c90b70000a00c41038090b400700012028030397203409700012028030380d02574700012028030380d0682d70000a00c0e034096800070000a00c0e034090019f700012028030380d0247270000a00c0e034096780070000a00c0e034090019d70000a00c0e158090880070000a00c0e0250e0640070000a00c3103409428007000030380d0242d1300070000a00c022380d024007
  | 7, 2, 1 => 0x1a6028030380d0680070000a00da50342d000327000910080d0242d0700070000a0382d070000443270000a0380d0241c6900070001202803038b30242d700086028030382f0340070000a00c0e3780d12c0070000313c43034090b44e70000a038540340968c00700000028030840d0240060000a00c0e6880d06800700035028030380906400700012028030382d06432700047028031340d0240070000a06c0e0242d064007
  | 7, 2, 2 => 0xa0380d025a90700070000a00c020343a0003270000a0380d025a80700070005900c0e0242d05c11700047028030384b0001170000a0380d0250e0700070000a0387b0b41c0003270001202803038080b44b70000a00c0e035a70b40070000a00c0e02586000117000030380d024e70c00070000a00c53038090001170000303843034090003670000303c0e0342d12c0070005e0480a00c0e0b44b70004700c0e03409444007
  | 7, 2, 3 => 0x303c0d0242d1440070000a00c530380d0680070000a00c0e0242d6ac0070005e0480a00c090b45170006e08c0d0242d0c0007000350280e03409070007000120280e0342d0703270000a00c0e0242d6a80070000a00c0e2b409088007000030540e034091c00070000e10c54034090b40070000303843034090e80070000a00cde034091440070000a00c0e020000c83670000a00c0e034090003c70000a00c0d0242d1f4007
  | 7, 2, 4 => 0x4702803024510001170000a00daf034090b40070005900c0e034091c817700000028030380d0005060000a1180e034090880070001202803020090b4517000030380d025780c00070000a00c210342d12c0070000a00c0e035ae0240070000a00d710840d0240070000a00c0e0203a0003270000a00c0e034096b4007001520480a00c0e03432700012028030380d02586700012028030380d025ac7000120280314c0e034097
  | 7, 2, 5 => 0x5e028030382d0003270012f028032e40d0240070000a038091c0190700070280e08c0d024220000b80000a00c0e020c60b400700012028030380d0680070000303843034090b400700047028790380d0240070000a00c0e6c80d024007000031d40d0ec2d0c00070000a00c0e03409001b170000a00c0d024781440070000a0a40e2800d024007000030380d0242d6c00070000a00cdd0840d0240070001211c0a00c0e0344b7
  | 7, 2, 6 => 0x12028030380d0248470000a00db70380d0b400700073028030380d0100070000a00c0e025930001170000a00c750380d3c00070000a00c0e02533000117000470280303809000fe70001211c0a00c0d0245170000a00c0d0243a0980070000a00c0e034096d80070000a00c340340908800700047028030341a1440070000a0380d025b50700070001200c0e0242d0643070000a00c0e035b412c0070000a00c0e035b30b4007
  | 7, 2, 7 => 0xa4740e20d1c0b40070000a03823020090003670000a00c0d0742d144007000030342d144300003270000a4740e0211c0b4007000030384317c090b40070000a00c0e6ec0d0680070000a0380d02523070007001ba0380d0242d6e40070000a35c0e0242d02c1170000a00c0e02527064007000030380d010220c00070000a00c0d26c4b1440070000e0242d070300001170000a00c0e20c2d0003270000a00c0e034096e0007
  | 7, 2, 8 => 0xa00c0e4c84b0640070000a00c0e0353200080700012028030380d025937001c0028030380d024007001bf028030380d02400700012028030380d0253370000303808024300003670000a0400e0242d0700070000000c020341d0b4006000030080d0243a0c00070000a6f8030380d0240070000a00c0e6f40d0240070000a00c0e02009001bc70000a00c0e2e02d00011700047028030380d3180070000e1ec090b41c0c0007
  | 7, 2, 9 => 0xa00c790380d024007001c60380d0242d71400700003038080243a0c000700152048030380d0243070000a00c0e035c40b40070003e0a40e0346d0b40070000a70c0e2800d024007000030380d1b42d0c00070000a03823020090e80070000a00c0d02451001c270000a1840e034090b40070000a038092902d07000700047028030380d000327000120380d0242d0703070000a00c2f0344b1440070000a7040e034090b4007
  | 7, 2, 10 => 0x19517812028030380970000a00cce020090b40070000a00dca0380d0240070000a00c0e034090006970000a00c0e0340972400700086028030342d1440070000a00c0e034090001470000a00c0e034097200070000a00cd6038090b40070012f028030840d024007000030380d025820c0007000030380d024f00c00070000a038090b5c70700070000a0380d0252707000700012028030380d2e02d7000470291d0380d470007
  | 7, 2, 11 => 0x5e00c0e0242d0c00070000a00c0e73c0d0240070000a00c0e0340973800700047028030380d47c007000030380d734220c00070009100c020342d000327000030380d025850c00070000a00c0e034090a03670004700d020380d0240070000a0380d4702d7300070000a00c31034090b4287000030540e034090880070000a038560242d0700070280300823020090b40080000a00c0e020330b43270000a00dcb0380d024007
  | 7, 2, 12 => 0x30384d034040b40070003e0a40e020090b400700003038830242d0c00070000a00c0e034090e82870000a00c0e024195200070000a7480e034090b40070000a00dd1034090b40070018e028030840d0240070000a0380d4c84b0700070000a06c0e034093040070004702803038094100070000a28c03038090640070000a00c7a0380d1c00070000a00c0e0357012c0070000a00c0e02009068007001d00480a00c0e034097
  | 7, 2, 13 => 0xa00c4d0340926c0070000a00c0e75c0d0240070000a00c0e7582d0003270000a00c0d025701440070000a00c0d025d5144007000030380d025d40c000700035028030380d00032711c0a00c0208c0d02400800047028030380d0cc32700047028033380d0240070000a06c0e0342d0003270000a00c0e035d364c0070000a00c08025331440070003e028030840d0240070000303c0e0242d000117000030380d2b02d0c0007
  | 7, 2, 14 => 0xa00c0e034097600070001200c0f0380d0242d70000a00c0e4a00d0240070003e11c290380d0240070000a28c0e034090700070004700c0e034090c00070000a00c0e1ec091c00070000a038ad0242d070007000470280e0200907000700047028030380d0243c70000a038090b4ab0700070000a00c4f034091383670013a02803038450240070000a03809088190700070001202803038de034097000030380203404088007
  | 7, 2, 15 => 0x47028030381a0001170000a13c54034090b44e70000a00c4f034090e84e70000a00c210242d0001170000a00c0e034090b42870000a7700e034090b40070009100c0d0242d0980070000a0380d0241c5200070000a00c0e12c190003670000a00d22034091440070000a00c310340900036700012028030380d76c0970000a00c0e034000d88070000a00c340242d0640070000a00dda034090b40070000a764030380d024007
  | 7, 3, 0 => 0xa7840e034090b40070000a00c0e0f42d0640070000a03854034090003670000a00c0e0e84b0640070000a00c31034090e80070000a00c0e0343a0008070000a00c0e26c4b0001170000002803084080240060000a00c0e1c019000327001e000c0e034090b41770000a00c4d0bc0d0240070000a00c0e0340977c0070000a00c0e034097780070000a00c02034091900070001211c0a00c0e0241170000a00c0e7740d024007
  | 7, 3, 1 => 0xa03854034090e80070001211c0a00c0e0341a70000a00c0d4cc781440070000a00c0e7900d12c00700012028030840d0242d70000a00c210341a0b40070000a00c09064510003670000a00c0e020094dc0070000a00c0e0742d0001170000a00c0e02009190007000030382d0c0000443270000a00c0e2cc091c00070000a00c0e0340978c0070000a00cce034094380070000a00c0e03409788007000470280303844024007
  | 7, 3, 2 => 0x12028030380d26c4b70000a00c0926c510001170007f00c0f0380d0240070000a00c0e7980d0240070000a0380d12c1c0003670000a00c216880d0240070000a00c0e0207012c0070000a00c0e0342c0001770000a0d00d0242d0700070000a00c0e0353e0b40070000a70c530380d0240070000a00c0d08851260007000860480a00c0e03436700134028030340914400700012029e500c0e0340970000a00c0e03523000327
  | 7, 3, 3 => 0xa00c31034090b40070000a00c0e0342d0008070000a00c0e020094280070000a00c0e0342d7a43270000a0380d1c01c000327000860480a00c0e0343a7001a6028030840d0240070001b0380d0242d0c00070000a00c0e0b4ca0640070000a00c0d025e81440070000379c0e034090b40070000a00c100382d0003270000a00c090e819144007028034600e0080d0240080000a00c4f034090b44e7000030380d0250e0c0007
  | 7, 3, 4 => 0xa00c08024701440070000a00c7a0380d088007000030540e0242d06400700086028030382d0001170000a00cdd038090640070000a00d840400e0240070000a00c0e034095180070000a00de4034091440070000a00c0e0354d12c0070000a0380d0f42d0700070000a0380d0e84b07000700059028030380d06800700012028030380d0742d70003500c0e034090c00070000a00c0e2902d0003270001200c0e0342d0c0327
  | 7, 3, 5 => 0xa00c0e17c090003670000a1e40e0bc0d0240070000a00d080380d024007001ea0480a00c0e0242d70004702803034091f40070000a03854034090b40070005900c0e034091c01770000a00c0e035270003270000a00c4f17c090b44e70000a00c0e0249b000fe700012028030382f0344b700012028030340926c5170000303843034096140070000a034091441c0003670000a00c0e168090003670000a00d2b0380d0010b7
  | 7, 3, 6 => 0x860480a00c0e0342d700003038091c0190c00070009100c0203409190007000a102803038090640070000a0380d0b4ca070007001ec028030380d0003270000a00c21034091ac007000030080d0241d0b40070000a00c0e540090b40070000a034090e8510700070000a00c0e168090e80070000303843020090b40070000a00c0e1582d0003270001202803039eb0340970000a00c530840d0240070000a00c0e03409001137
  | 7, 3, 7 => 0xa00c0e034ba12c0070000a00c0e02570000117028030400208c090b40080000a00c0e1ec0908800700152028030380d12c007000150380d0242d0700070000a3740e034090700070000a00c0d025ef1440070000a00c0e034095140070000a00dee0380d0680070000a0385417c090b40070000a00c0e17c090e80070000a00c0e034097b400700012028030bc0d0245170000a0380d0b44b07000700047028030840d12c007
  | 7, 3, 8 => 0x1f2028030380d0240070000a00c0e084090640070000a00c0e034097c4007000d703c0e034090b40b70000a00c0e08819000327000030400e0242d0c000702803038022800d0240080000a034090b4510700070000a00c0e0bc0d3180070004700c0e10c0d0240070000a00c4d0342d12c00700012028030840d024007000030380d025230c00070000a00c0e0cca40b4327000037c00e034090b40070005c0280303808024007
  | 7, 3, 9 => 0xa00c0e0340956400700000028790380d0240060000a35c0e034091c00b70000a00c0e2cc090880070000a00c0d024ba14400700012028030380d0257070000a00c0d025f31440070000a28c030380d00032700003038092902d0c00070015202803034091440070000a00c0e2b42d0003270006302803038080b40070000e034091c01c0c0007000a10280e034090700070004702803038080003270000a00c0e0b4ab000327
  | 7, 3, 10 => 0xa00823020090b400700012028034840e0242d70000a1180e0342d00032700000028030341a1440060000a039281ec090700070003500c0e0080d024007000030380d025270c00070000a06c0e368090b40070000a00c0e2380d12c007000030080d0243a0001770000a03808025270700070000a4740e0bc0d4700070000a1b82303409000367001f5028030380d0240070000a00c0e0249b410007000127d00a00c0e0242d7
  | 7, 3, 11 => 0x30540e0343b0b40070000a0380d0881c0003270000a7e80e034090b400700003038560242d0c00070000a1b823034090e80070006311c0a00c0e0340070000a00c0e035f90b400700047028610380d0240070000a00cce0340926c0070000a00c0e0356b12c0070000a00c0d025f81440070000a7dc0d0242d7d80070000a00c0e020090006970000a00c75038220640070000a00d713780d0240070000a00c0e0202212c007
  | 7, 3, 12 => 0xa8000e020090b40070000a00c340342d0003270000a00c8e034091440070000a00dff034090b4007000030380d0242d7f81770000a00c0e0346d0b4287000030380d0b4307f40070000a14c0e034090000b70000a00c2d12c51000117000030380d4c84b0c00070000a00c0e020095a80070000a00c0e034097f00070000a00c0d024517ec0070000a00c0d144000c90b70000a038210340907000702803008080242d0004e8
  | 7, 3, 13 => 0xa0380d0242d810007000035880e034090b41770000a00c0e0bc0d0cc3270000a35c030382d0443270000a00cce0bc0d0240070000a00c0e0340980c0070000a00c0e8080d0240070000a00c0e020094c80070000a00c7a0382d0640070003e0a40e0340926c0070005900c0e034090881770001202803038090643670012f0280e034090700070000a00c0e034090020170000a038080249b0700070000a00c0802422144007
  | 7, 3, 14 => 0x12028030380d025e87000470280e08c080240070000a1b823034090b40070000a00c0e0b44b000fe700012028030342d12c5170000a00c0e0242d81c0070001202803038090e81970000a00c0e0242d81800700073028030380906400700035028030380d01c0070000a00c340340981400700012028030380926c1170000a03809070000443670000a1d40e0342207000702803008230bc0d0240080000344802034090b4007
  | 7, 3, 15 => 0xa300c0e034090c00070000a038090e81c0001170003e0a40e0bc0d02400700003038ad0242d0c00070000a00e090380d0240070005e0480a00c0e0247070000a0387b0241c0003670000a00c0e07c0d0240070004700c0e020090c000700003038090b4ab0c00070000a00c0d144000c83670000a00c0e0bc0d0243c70000a00c0e034098200070000a00c0e021240240070000303809088190c00070000a038232b4090b4007
  | 7, 4, 0 => 0x47028030380d1d00070000a00c310346d0b40070000a0387b0243a0700070000a00cce034098280070000a1e80e0342d0700070000a00c0d0e851000327000120280e034090703670001202803038080247070001250c0a00c0e0342d70000a00c0e020090b42870000a00ce103845024007000e2028030380d0240070000a038a0034090700070001202803039e40340970003e28c290380d0240070000303c0e034091c0007
  | 7, 4, 1 => 0xa00c0e025740640070021000c02034090b40070000a00c0e0682d0640070000a00e0f034090b40070000a00c0e024720640070000a00c0e034098380070000a00c0e1102f0240070000a00c0e034098340070000a00c0e0342d3cc3270000a00c0e03409830007028032fc0e008090b40080000a00c0d024771440070000a00c290380d068007000460380d0242d0c00070000a00c0d0242d82c0070000a00c090b451000fe7
  | 7, 4, 2 => 0xa00c0e0342d8500070000e034090881c0c0007000030540e0342d0003270000a00cdd0380d0003270000a00c4f034096144e70000a00c7a1340d0b40070000a84c0e034091c000700012028030380d0254270000a00c0d02451000c570280314c0e0080d024008000120280e034090e81c7000030380d024308480070000a038a90242d070007000730280e034090700070000a00c0e38c0d0b40070021100c0e034090b4007
  | 7, 4, 3 => 0x15202803038090001170000a00c4f020090b44e7000030380d12c300003670005c028030380d2080070000a00e17038090b400700012028030380d025ef70000a00c0e8580d0240070000a00e150380d024007000030d00d0242d0c00070000a00c0e0344b001bc70000a00da5034090b40070000a00c0d3182d144007000470280308409000117000a7028030380d0680070000a35c0e034090880b700047028030380d024287
  | 7, 4, 4 => 0xa1028030380d0003270000a00c31020090b40070000a00c0e034090021d70000a00c0e0202d0008070000a00c4d0242d0001170000a00c0e0342d8700070000a00c0e034090021b70000a0387b0242d0700070000a00c0d0b4510003270000a00c0e034090021a70000a00c0e024ba0001170000a0380d0242d86400700000028030380d0243c60000a00c0e025f30001170005e02803038090003670000a00c0e0342d860007
  | 7, 4, 5 => 0xa0380d025740700070000a4740d4702d1440070000a0380d0682d0700070001211c0a00c210340970005e02803038090e800700000028030381a0001160000a0380d02472070007000030380d0f42d0c0007000030380d0e84b0c000700047028030840d0680070000a00c0e0b44b4100070000a8780e020090b40070000a00c0e20c090003670000a03854034096140070012f028790380d024007000030380d1c030000327
  | 7, 4, 6 => 0xa00c530380906400700012028030380d024ba70000a00c0e20c090e8007000470280313c0d0244e70000a03854020090b4007000001cc030380d010006001520480a00c0e0340970000303409144300003670000a0382d0641c0003270000a00c0e8840d02400700c0e0080d024700001780000a00c0d02451001bc7000120280e034090b41c70000a880030380d024007000030380d0243087c0070000a0397203409070007
  | 7, 4, 7 => 0x47028030c40d02400700047028030380d00080700012028031c40e0242d70000a00c21034094700070000a00c0e0b4170443270000a00c0e890440240070000a00c0d0243a88c00700012028031340d0242d70005e21812028030382d70000a038b30242d0700070000a00c0e000110c90b70000a70c030380d0680070000303a22034090b41770000a00c0e025860640070000a00cce0342d12c0070001b0380d0242d000177
  | 7, 4, 8 => 0xa00c0e035cd0880070000a038080b44b07000700086028030380d1c0007000860480a00c0e0202d70000a00c0e0840d0003270000a00c0e8980d024007000030380d0b4ca0c00070000a00c0e0bc0d894007000000480a00c0e0341a600003038430340926c007028033740208c0d02400800003034090e8510c00070005900c0e0242d0641770000a00c090b50414400700047028030384b06400700059028030840d024007
  | 7, 4, 9 => 0x303c0e034090880070005e0480a00c0e02422700012028030380d0c90b7000033740e034090c00070012f028030380d0003270000a00c0d4cc4b1440070000a8a023034090b40070000a00c0d0cc2d1443270000a06c0e034090b41770000a00c0e0209b000327000470280e1500d024007002270280e034090700070003e0a40e0342d12c0070000a00c0e020095140070005e02803038090b4007000030380d0b44b0c0007
  | 7, 4, 10 => 0xa00c88034095140070009100c02034090003670000a00c0d0242d8b00070000a00c0e000110c83670001202803038080242270000a0380d0258607000700003038430bc0d0240070000a14c0e0340907000700012028030388e0340970000a00c0d0241a1440070004702803024191440070013a028030380d27c00700012028030382d12c1170000f0380d0242d0000b70022b02a2a0380d0242d70000a8a4030380d024007
  | 7, 4, 11 => 0xa00c0e034090b45770000a00e30034090b4007000a100c0e034090c00070000a00c88034090b40070000002803034091f40060003e0a40d0242d144007000590380d0242d0701770000a00c0e0341a8bc007000470280e0344b07000700003034090b4510c00070000a00c0e024a45a80070000a00c0e034090b62e70000a020090b4510700070000a00c0e17c096140070008604847028030380d70000a00c0d8b42d260007
  | 7, 4, 12 => 0xa00c0d0259a1440070000a00c0e02593064007000290380d0242d05c0b7002320280313c0d0242d70000a00c0e025330640070000a06c0e034090003670000a03c0e034090b40b70000a00c0e034098bc8470000a00c0e0242d8c41170000a0a40e020091c000700012028030242d1441170014c0a40e034090b40070005900c0e034092e81770000a00c0e2800d0003270009100c02034090e80070000a00c0e0e800044327
  | 7, 4, 13 => 0xa8dc0e034090b40070000a00c8d034090b40070000a00c0e8d80d0240070000a00c0e034098d4007000470280d0245107000700047028030385a0240070000a00c0e8d0090b40070000a35c0e2800d0240070000a35c0e0242d0640b70000a00c440242d14400700000028030840d12c0060000310415038090b40070000a00c0e8cc090b40070000e0242d0641c0c000700012028030380d0c83670000a00c4f0380d068007
  | 7, 4, 14 => 0x30380d0883000032700047028030385f0240070000303a390242d0c00070001202803038090b4fe70000310c0d0242d0004e70000a00c0d025a0144007000120297900c0e0242d700012028030380d0e83270000a00c0e2a42d00032700063028030382f0340070000a00c0e2e02d06400700073028030380d0003270000a00c0e8e0090b40070000a00c0e3182d0001170000a0380d0241c0008470000a06c0e034090e8007
  | 7, 4, 15 => 0xa00c0e1ec2d00032700012028030380d3182d70000a4740e4702d0001170000a0380d025930700070012f00c0e034090c000700003038080249b0c00070000a0380d025330700070012f028030380d0243c70000a00c0e0200939c00700c0e0080d024220001780000a00c0d0242d2480070000a038230200926c0070009100c02034090b4007000030380d024300023a70000a1b823034096080070000303821034090c0007
  | 7, 5, 0 => 0xa00c0d1c04b14400700012028030380d0b43270000a00c0e5c80d0003270000a1b823020090b40070000a00cf70380d02400700003038090c0000443670000a06c0e034090b4007000031d40e034220c0007000125fc0a00c0e0340970000a00c02034095e00070000a00c0e02400045bc700073028031d40e03400700000028030380d01c0060000a00c0d025371440070000a00c0d024641440070000a8ec0e034090b4007
  | 7, 5, 1 => 0x303808024305200070000a8f00e034090b40070000a00c100380900036700003038a0034090c0007000120291d0380d4702d70000a00c0d0250a1440070000a00c4d034040b400700003038090e8300001170000a00c0e0140d0240070000a00c0e0341a0000b70000a038232800d024007028031e80208c0d0b40080000a474030380d06800700086028030380d0880070000a0380d2e02d0700070000a00c0e16809438007
  | 7, 5, 2 => 0x470286e08c0d0240070000a00cce0242d0001170000303c0e0242d0640070000a00c750203b0b4007000031e80e0342d0c00070000a00c0e024a40003670001200c0e034090c03670000a00c0e904090b40070000a9000e020090b40070000a00c210363f0240070000a00c0e0363e0240070000a8f40e034090b40070000a00c0e0340926c28700012028030380d025bc700003038430342d12c0070000a00c0e2cc2d000327
  | 7, 5, 3 => 0xa00c0e034096d40070000a00c0e024a40e80070001200c0e034090e83070000a00c0e910090b400700003038a90242d0c00070000a00c0e0241a0001170007300c0e034090c00070001202803038090b5047000120280303a430242d7000031e80e034040b40070000a00c0e0342200087702803008230242d0001180000a00c10038090e80070000a0380d0242d3d80070000a00c0e0cc2d0443270000a00c0e02504908007
  | 7, 5, 4 => 0x12028033380d0242d700047028031d40d0ec0070000a00c0e158090003670000a00c530380d0003270003e0a40e0242d0001170013a00e46038090b40070000a00c0e020040880070000a08c080242d0004e70000a00c0e0b44e044327000000280324c0d0240060000a00c21034091f40070000a00c0e0bc0d0242870000310c0d0242d1440070013a02846038090b40070005c028030380d12c0070000a00c0d02645144007
  | 7, 5, 5 => 0xf0380d0242d07000700012028030380d0241a70000a00c02020090e80070001211c0a00c0e024197000030387b0242d0c00070005e0480a038090b41c700047028030381a0640070005900c0e0342d05c3270000a00c210242d0640070000a00c080b4510003270000a00c4f0340926c4e70000a91c0e034090b40070000a00c094cc510001170000a00c0d024c21440070000a038de034090700070000a00c290840d024007
  | 7, 5, 6 => 0x30380d025740c0007000030380d0682d0c0007000030380d024720c0007000120280e020090b41c70000a00c0e034090b64870000a038090b41c000df7000a7028030840d0240070005e54812028030380970000a00c0e26c4b0640070000a00c310340926c0070000a00c0e0349b0008070000a00d120380d0880070000a00c0e158090e80070000a00c10038090b4007000a700c0e020040b40070005c0280303409144007
  | 7, 5, 7 => 0xa00c0e0344b0006970000a00c4f0bc0d0244e70000a0380d0264a0700070000a00c0e6888e0240070000a00c0e0742d0640070001202803034094cc517001520480a00c0e020097000030382d064300003270000a00c0e0206d0b40070000a00c0e0342d924007000030d00d0242d000177000120f8290380d0242d70000a0380d49c4b0700070001200c0e034090b4307000470280e0241c0001170000303972034090c0007
  | 7, 5, 8 => 0xa00c0e0242d0024c700116028030380d0240070003e0a40e2cc090b4007000030380d0242d92c0070000a00c0e034002103270000a00c0e0342d0009470000a00c4d034091c000700003038b30242d0c00070000a00c0e020096080070000a00c0e0242d71c0070000a00c0e0340949c007000470280e1ec0907000700063028030342d1440070004702803034510003270000a00c960380d0240070000a038540340926c007
  | 7, 5, 9 => 0x1211c0a0380d0241c70000a00c0d0ec2d940007000470280e0341a0700070000a00e4f034090b40070000a038230202d12c0070001202803038440242d70000a00c0e034099380070000a0840d0242d0700070000002803084090001160000a00c0e2b4090003670000a00c0e0342d9343270000a00c0926c19144007000a711c030380d0100070000a00c310bc0d0240070000306c0e034090b41770000a00c0e0bc0d000807
  | 7, 5, 10 => 0xa00c0e2b4090e80070000a038540bc0d0240070000a35c0e034c60b40b70000a00c0d024510006970000a00c0e025370001170000a00c0e034229440070000a00c0e024640001170000a0380d26c4b0700070000a00c0d0884b14400700003038080b44b0c000700047028030380d1b40070013d028030380d0240070000a00c0e02009614007000860480a00c0e0349b70000a0340949c510700070000a35c0e0340902cc57
  | 7, 5, 11 => 0xa35c0e0342d02c327000000480a00c210340960000a00c0e0340994c00700000028030840d0680060000a00c210340912c0070000a4980e020090b40070000a00c0e1c04b0001170000a0380d0742d0700070000e0342d0703000032700086028030380d50800700086028030382d0640070000a00c0e035930003270000a00c0e035330003270000a1180e03409000367000030380d024300025270000a70c030840d024007
  | 7, 5, 12 => 0xa00c0e0250a0001170000a0382f0344b0700070000a0340926c510700070000a00c0e1680926c0070000a00c0e9580d02400700003020090b4510c00070000a1180e034090e80070000303c0e034090b40b7000860480a00c0e0bc0d7000030380d025860c00070000a00c0e0242d9540070025400c0e034090b40070000a08c080242d1440070000314c0e034090c00070000a00c0d0242d2a80070000a00c0d0256a144007
  | 7, 5, 13 => 0xa96423034090b400700012028030380d1c04b70000a00c0e17c0926c0070000a00c091c0510001170000a00c0e0342d12c2870000303a58034090c000700000028030380d0b00060000a00c34034090003670000a95c030380d0240070000a00c0e0fc0d0240070000a00c0d025321440070013a028030380d0680070005e11c0a00c0e02400700012028030380d02537700012028030380d0246470004700c0e0344b0c0007
  | 7, 5, 14 => 0xa1500d0242d0004e70000a00c21034098bc0070000a00c0d490091440070000a4740e9780d0b40070000a00c0e025700640070000a5300e034090b40b70000a00c34034090e80070000a00e5d034090b4007000039700e034090b4007000860280e0342d0700070000a00c0e0242d1a41170000a00c0e034090025b700047028030380d2b00070000a28c030380d0240070000a00c0e0242d968007000470280303883024007
  | 7, 5, 15 => 0x1202803034091c05170000a00c0e0340998400700047028030380d0245770000a00c0d0242d144287000030380d0243000084700047028032200d0240070000a1d423020090b4007000a100c0e0340900017700003038430242d000117000865480a00c0e0340070000a980030380d0240070004700c0d024510c000700012028030380d0250a70000a00c0e0341a0700070000a0bc0d024510700070000a97c030380d024007
  | 7, 6, 0 => 0xa00c0e99c0d0240070000303c0e034c60b40070000a00e660380d0880070000a00c4f0342d12c4e70000a00c0d024510010b70000a994030380d0240070000a03a640242d0700070000a00c0e0341a0c00070000a98c0e034090b40070009100c02020090b40070000a00c4f0840d0240070000a00c0e2cc094280070000a35cce034090b40b70000a00c0e034099880070000a00c0d025de1440070000a00c0e02470000fe7
  | 7, 6, 1 => 0xa0380d0257007000700c0e0080d0242d05c0b80005e0480a00c0e0b43270000a00c0e020094380070000a00c310342d12c0070000a00c34034090b40070280303802020091c000800047028032340d024007000030380d025930c00070001200c0e10c0d0242d7000030080d0242d000a67000030380d025330c00070005c028030380900011700035028030080d0240070000a00c0e3780d0003270000a0380d02668070007
  | 7, 6, 2 => 0xa00c0e8900d0240070003502803038080240070001202803038080b432700012028036dc0e0342d70000a00c150343b0b40070000a00c0e03478144007000030540e0340900036700012028030380d024c270026c028030380d0240070000a06c0e020090b40070000a08c0d0242d9ac007001a6028030380d024697000030380d0242d9aa6970000a00c4d03409088007000d70380d0242d0c00b70000303c0e0342d000327
  | 7, 6, 3 => 0xa00c0e034099bc0070000a00c2d12c191440070000a00c0e034099b80070000a00c0d0b451000807000030540e034090e80070000a00c10008090e80070000a00c0e034099b4007000121700a00c0e0340970000a00c0e0340987c0070004702803034092480070000a038540342d12c007000030380d2e02d0c000700063028030382d0001170009111c030080d0240070000a1b8230340926c007000470280303800044327
  | 7, 6, 4 => 0xa1500d0242d1440070000a00c0e0344b5140070000a0380d026710700070000a0387b02527070007000630480a00c0e0342d70000a474030840d0240070000a1b8232b4090b40070001211c0a00c0e0343270000a1b8230bc0d0240070000a00c0e024001a41170000a00c210342d000327000470281b0380d0240070000a00c0e0884b00011700003420150380d02400700270028030380d0240070000a0380949c1c000117
  | 7, 6, 5 => 0x860480a00c0d0b45170000a0380926c1c0001170000a00c4f0340913a3a700012028030380d0884b70000a00c09088510001170000a00c0e1140d12c0070000a00c0e024170443670000303cce034090b4007000120280e0340949c1c70013a00c0e9cc090b40070000a00c0e0256a0001170000a00c0e0247041000700012028030380926c1970000a00c21034090000b70000a038090641c0003670000a00c0e036720b4007
  | 7, 6, 6 => 0xa00c0e024003fa7470000a0380d025e80700070000a00cce034091c00070000a00c0e025320001170000a00c750bc0d0ec0070000a0342d12c510700070000a00c0e1682d12c00700012028037280e034097000bb028030380d02400700012028030380d0246970000a038090e8190700070000a00c0e0341a0006970000a00c0e2e40d0240070000a00c0e03409124007000030540e034090b40070000a00cdd0380d024007
  | 7, 6, 7 => 0xa00e78034090b40070000a00c0d0242d144007000120280e08c080242d70000a00c0e17c2d12c00700012028030380d0256a70000a039e4034090700070000a00c0e0080d0680070005e04803038090b43070000a0387b0249b0700070000a00c0e036770b40070000a00c0d26c510003270280300823034091c00080000a1180e034095e00070000a00c0d0245151400700003038de034090c00070000a00c0d0242d9da757
  | 7, 6, 8 => 0xa00e7b034090b40070000a00c5a0242d1440070000a0380d0b41c9e80070000a00d180380d0240070003e0a40e034091c00070004700c0e02430000117000120280e0340926c1c70000a00c0e02422000fe70001202803034090885170000a00c45034091440070001200c0e020090b43070000a00d920840d0240070027900c0e034090b40070000a00c0e490090001170000a03808024700700070000a00c0e0242d21c117
  | 7, 6, 9 => 0x1520280303809064007000a700c0e0bc0d01000700047028030400e0240070000a00c5f0242d1440070000a00c0e4a07b0240070027e028039f40d0242d70000a00c0e0200949c0070000a0382f1ec090700070001202803038091c01170000a00c21034090680070000a00c2f034510003270004702803084090640070000006c0e034090b41760000a00e7c0380d0240070000a00c0e0242d0a011700012028030380d025327
  | 7, 6, 10 => 0xa00c4d0242d0640070013a028032e40d0240070004702803038092900070001211c030380d0243070000a00c0ea040d0240070004700c0e0341a0c0007000120280e0bc0d0241c70000a08c0d0242d000f370000a35c030380d06800700012028030380d4900970000a00c0e024ba064007000030840d0242d0c00070000a00c0ea00090b40070000a00c0e025f30640070000a00c0e035fc12c0070027f00c0e034090b4007
  | 7, 6, 11 => 0x3c0e034090b40b60000a00c0e2b4096080070000303843034b80b40070000a00c0e034092640070000a00c0e240090b400700003038090b430a0c00700000028030381a0640060000a00c0d0b451a080070000a00c0e0213212c0070000a00c7a0380d0003670005e028030380926c0070000a00c0e0840d024007000030380d26c4b0c00070000a0380d025ef070007000030540e6880d0b40070000a00c0e0bc0d1b4007
  | 7, 6, 12 => 0x4702803038560240070000a00e87034090b40070000a00c0e064000c90b7000030380d026860c00070000a00c0ea140d0680070000a00c0e2cc090b42870000a00c7a0380d0e80070000a1b8230342d12c0070009100c10008090b40070004702821034090700070000a00c4f0242d1381170000a00c0e035700003270000a00c0e20c0926c00700003a100e034090b4007000030380d0742d0c00070000a039550242d070007
  | 7, 6, 13 => 0x30380d0242d25c0070028b00c02034090b4007000f8028030380d0240070000a0380d024ba0700070000a00c0ea280d02400700289028030380d0680070005e028030382f0240070000a0380d025f3070007000030382f0344b0c0007000030340926c510c0007001520280e034090700070000a00c310242d0001170000a00c0e0b4000448070000a00e880380d0b40070000a00c7a0380d3700070000a00c0d024e7144007
  | 7, 6, 14 => 0x8600c0e0342d0c00070000a00c0e020095200070000a00c0e03409a3800700047a34030380d0240070000a00c0e08c0d0680070000a0380d0255c0700070000a038540242d000117000000280e0341a0700060000a00ce10380d0680070000a00c0e1ec090003670000a28c03038080240070000a11802034090b40070000a00c0e03409a300070000a1340d0242d0700070000a00c0e02422410007000030380d12c30520007
  | 7, 6, 15 => 0xa00c7a0380d0b40070013a028030840d0240070000a3380d0242d0000b70000a00c0e03409a50007000030bc0d024510c000700012028030382d12c19700003a4c0e034090b40070000a00c0ea480d0003270000a00cce0340908800700012028030c40d0242d70000a00c0e03409a44007000031d4150343b0b400700012028030380d0b48070000a00c0e03409a4000700047028030380d1200070000a00e8f0380d0b4007
  | 7, 7, 0 => 0xa14c0e020090b40070004702803038092ac0070000a00c380380d0240070000a0382d12c1c000117000030380d026970c0007000030340914430520007000860480a00c0e0b41170000a0380d070000c90b70000a00c0e064000c83670280208c0d0242d0000b8000030380d7342da580070000a00c0e1ec090e80070000a00c0e03409a5400700195028030380d0240070280300823034090880080000a00c0d02578144007
  | 7, 7, 1 => 0x3e0a40e034090880070000a00c0e026990b40070009100c020340926c0070000a00c0e26c000443270004702803038091a41170000a660030380d0b40070000a03808024220700070000a00c0e034095b00070000a00c0e0342da603270000a00c0e2cc09000367000120280e1500d0242d70000a00c0e025450001170000a00c312cc090b40070004702803038ad0240070000a0380d025640700070000a0388e03409070007
  | 7, 7, 2 => 0x30380d025700c00070001202803038090881170000a00c0e2cc090e80070004700c0e4b80d02400700047028460380d0240070000a00c0e0204b0003670000a00c34020090b40070000a00c020343a12c0070000303843034091c00070000000c4d034040b40060029a028030380d0240070000a0387b0b44b07000700012028030242d0645170000a00c21034090700070000a06c0e158090b40070000a00c0e0e819000327
  | 7, 7, 3 => 0xa00c0e020700003270000a00c21034090c00070000a00c0e03409a700070000a00c0e0341a00017700012028030380d0254570000a00c0e0341a5140070000a06c0e0340926c0070000a00c0d010221440070000a00c0e1ec090b40070000a00c0e0242d0a0c870000a00ce40380d0240070000a00c0e034095d8007000120280e0342d12c1c70000a0242d1441c0001170000a00c0ea6c0d0240070000a00c0e7900d000327
  | 7, 7, 4 => 0x12028030380d0242d70000a00c0ea80090b40070000a1ec090b4510700070000a00c0e03409a7c00700003038020341d0b4007000290380d0242d0002870000a00c0e0203d0b40070000a00c0e0203a12c0070000a00c0e03409a78007001520480a00c0e0344b70000a00c0e3182d0640070009100c020bc0d0240070029d028030380d02400700012028030380d26c3270000a35c0e0242d02cbe70000a0380d070000c8367
  | 7, 7, 5 => 0x120280d0242d1441c700012028030385a0242d7000030380d02430a8800700047028030380d27c0070000aa840e034090b40070005900c0e0340905c3670000a0380d0e81c00032700012028030384503409700047028030d00d024007000a700c0d0102d1440070000a00c08024510003670000a35c0e020091c00070000a00cc7034090b40070000a00c0e0340905c8470000a00c210340901000700003038d10342d000327
  | 7, 7, 6 => 0xa0a40e034090b42870000a00c0e02419001bc70000a0380d0241c000c570000a00c080243a1440070000a00c0e03409a940070005e028030382d12c007001520480a00c0d0245170000a00c0ea90090b40070000a4740e4702d0640070000a03854a8c090b400700012028030382f0343270000a00c0d1b42d144007001f20480a00c0e03409700059028030380d0246970000a06c0e0bc0d0240070000a038090b41c000fe7
  | 7, 7, 7 => 0x227028030380d0240070000a00c0e03409aa80070000a00c0d0242daa4007002a8028030380d0240070000a00c0e036a70b40070000a00c0e20c2d12c0070000a0380d3182d0700070000a00c0d025821440070000a00c0e0340932c0070000a00c0d024f01440070000303809064300003670000a00c0e034090b6a6700012028030385f0242d70005900c0e034090e81770000a00c0e0202d32800700047028030380d0f4007
  | 7, 7, 8 => 0xa0380d0b41c00032700003038090e8190c00070000a00c0e034090017e700000028030380d1e000600047028030840d0003270000a1fc030380d024007000ef028d70380d0242d70000a00c0d025851440070000a00cbf038090b4007000030380926c30000117000030540e020090b40070000a00cdd038080240070000a00c0eab40d0240070000a00c0e024e70001170000a00c0e03409ab00070000a00eab0380d024007
  | 7, 7, 9 => 0xa00cce0242d0640070000a00c0eac80d0240070000a06c34034090b40070000a03823020091c000700003039e4034090c00070000a00c0eac40d0240070000a00c0e034ba0003270000a00c0e034090b6b0700047028030380d32800700152028030380d0003270000a00c090b451abc0070000a00c530380d0240070000a00c0e034090b6ae70005e028030242d144007000030380d025e80c0007000030342d12c510c0007
  | 7, 7, 10 => 0xa00c21034090006970000e03409070300003670000303808024700c000700012028030380d024e770000a00c0e0342d3a8007000a102803038080240070000a00e22034090b44e70000a00c4d0342d0003270000a0380d0241c001bc70000a00c0d2b02d1440070005900c0e034090b41770000a00c0e0cc2d06432700047028030380d12c0070000a00c100380926c0070000a1b8230242d0001170000a00c830242d144007
  | 7, 7, 11 => 0xa038090b5040700070000a00c210080d0240070000a00cd2034090b40070000a06c0e0343d0b400700003038090c14800011700047028030380d3400070000a91c0e0bc0d0240070000a35c0e0340902c3670000a00c4f034b80b44e70000a00c0e0241a0640070000a00c0e034090a0d47002b4028030380d0240070004700c150380d0240070000a00c0e024a426c0070001200c0e0340926c3070000aacc23034090b4007
  | 7, 7, 12 => 0xa00c0ead80d0240070001200c0e0bc0d0243070009100c020342d12c0070000a00c0d0242dad40070000a00c751340d0b40070000a00d8a034090b44e70000a00c094cc191440070000a35c0e034090e80b70004702803034091440070000a00c100382f024007000120286e08c0d0242d70000a00c750ec2d0001170000303843034090880070000e034090e81c0c00070003e0a40e0242d0640070000a00c750380d7cc007
  | 7, 7, 13 => 0xa00c0e6ec0d0240070000a00c0e03409ae80070000a00c0e0342dae4007000030380d025ef0c00070009100cdd0080d0240070000a00c0e084080240070000a00c7a0080d0e80070000a0380d0cc2d0703270000a00c0e020220003270000a3380d0242d0700070000a03854034b80b400700003ae002034090b400700012028030380d0257870000a00c0e1580926c0070000a00eb7034090b40070000a00c0e2380d000327
  | 7, 7, 14 => 0xa00c0e03409afc0070000a00c0e034094cc0070000a06c0e0342d12c00700012028031d40d0ec2d70000305423034090b40070000a00c0e03409af80070000a0380d0241a0700070000a00c0eaf4090b40070000a00c0e010220001170005c00c290380d0240070000a0380d026bc070007000470280e02419070007002bb00c02034090b40070000a00c0e034091c02870001200c0e034090c14870000a1b8030380d068007
  | 7, 7, 15 => 0xa00ec1034090b400700086028030380db002d700000028030380d208006000a700c0e0102d0001170000a034094cc510700070000a00c75038080880070000a00c020243a0001170000a35c0e034090b40b7001e00a40e034090b40070000e034090b41c0c000700035028030380d12c0070000a00c2d144000443270000a00c0e034001a45070004700c21034090c00070000a00c0d0b4781440070000a35c030840d024007
  | 7, 8, 0 => 0xa06c0d0242d1440070000a00c0e1b42d000117000030540e0351c0b4007000031340d0242d0c00070000a35c0e168090b40b700012028030380d0102270000a00c0e1140d0100070000a00c0d0250e14400700000028030380d1a0006000120280e0242d0701170000a00c0e03433068007000030380d024ba0c0007000030380d025f30c00070000002803084090640060015200c0e034090c0007000030380d0102db08007
  | 7, 8, 1 => 0x120280e1ec090b41c70000a00c21a140d0240070003502803034091440070000a00c0e0b4000c8fe70000a0380d0242db0c00700012028030342d1443270000000c0e0341a0c00060000303c0e03409000367001951780a00c0e0240070000a038440242d0700070000a00c4f034091c04e70000a00c0e2b40926c0070000a00c0e025370640070005e0480a00c0e0243670000a00c0e02464064007001520480a00c0e024117
  | 7, 8, 2 => 0xa00c0e03409002c670005e0480a00c0e0243a7000030080d0242db14007001d0028030380d0240070000a00c7a038080b40070000a00c0e03409b100070000a00c0e1c04b0640070001229c030380d0102d700289028030840d0240070001202803038080243670000a00c31034091c00070000a00c0e034700008070000a00c0e0341a0004e70000a00c0e02582000117000000d4030080d02400600012028030080d0243a7
  | 7, 8, 3 => 0xa00c34158090b40070000a00ce10840d0240070000000c150343b0b40060000a00c0e0250a064007000030382d12c300001170000a0380d0242db240b70000a03823020090880070000a00c0e03409b2000700012028030380d1b42d70000a0380d0242db1c0070000a00c0e0258500011702803038020202d000328000030380d0c0000c90b70000303c0e034090e80070000a00c0e17cb80b40070000a1180e0340926c007
  | 7, 8, 4 => 0xa00c0e2cc6d0b40070000a0380d025370700070000a0380d024640700070000a00c091c01914400700012028030380d02582700012028030380d024f070000a00c0e0344b48c0070000303808024220c00070000a00cb9034090b40070000a00c2108c0d0240070003e0380d0242d3d40070000a03854034091c0007000030388e034090c00070001202803038080243a7000000282103409070006000730280303808024007
  | 7, 8, 5 => 0xa00c0e2902d12c0070000a00c103740e0240070001200c0e0342d12c307000030242d144300001170000a0380d1c04b07000700012028030380d0258570000a00c0e0242d002cd7000860480a00c0e0347070000a038090b41cb300070000a00c340340926c0070000a00c0e1583d0b40070000a00c100382d12c00700091028030380d0680070000a00ecb3780d02400700047028031e80e034007000120280303aca0242d7
  | 7, 8, 6 => 0xa00c0e020091c80070000a0380d0242db3c0070000a00c21034090011370000a00c0e0342294000700000028030380d1200060000a00c0d02523144007000030380d0c0000c83670000a00c0e035b40008070000a00c0d0242db380070000303c0e034090b40070004702803038a902400700003038430242d0640070000a00c7508c0d0880070004702853038080240070000a00c0e034000c9bc70005e0480a00c0e0242d7
  | 7, 8, 7 => 0x153028530380d0240070000a00c340bc0d024007000030a40e034090b42870000a00c100242d1440070000a00c0e0342d0a0e670000a00c0e034090882870000303c0e168090b400700012028030380d2b02d70000a00c0e0352712c007000000280307c0d0240060001202803038830242d70000a0380d0250a0700070280300823034091dc0080000a00c0e020095d00070000a00c0e0201a0b40070000a00c0e0242d000df7
  | 7, 8, 8 => 0xa00c092902d14400700003038090b430000fe70001200c0d0242d1443070000a00c21034095140070005c02803038090640070000a00cce034c60b40070000a034091c0510700070000a00c0e168091c00070000a00c0e03409928007000030380d0e8300003270000a00c0e0bc0d27c0070009100c7a0080d0b4007000030380d026d10c0007000a1028030380d1a00070000a00c0e0b5040003270000a00c0e034090b6d07
  | 7, 8, 9 => 0xa794030380d02400700047028030380d0680070000a00c0e17c091c00070000a00cce0342d0003270000a00c0e0bc0d0f4007000030380d02430000c570000a00c0e0341a1440070000a0380d0241c001b170000a00ed4034090b40070000a00c7a08c0d0b4007000030380d02430b4c007002d200c0d0242d88c0070000002803038091a41160000a00c0e1582d12c00700047028030387b0240070000a00c2103409000177
  | 7, 8, 10 => 0xa00c560242d1440070000a0380d024c20700070000a00c0d0264e1440070000a00c0e0365312c00700063028030382d06400700003038fa034090b4007000470280303819000327000030380d3182d0c00070009100c020242d0001170000ab54030380d024007000470280331c0d0240070000e10c0d0242d07000700086028030380d00036702803008230342d0003280000a00c0d025271440070001211c0a00c0e034097
  | 7, 8, 11 => 0xa00c0e0242db640070000a00c53038080240070000a0380949c190700070000a03ad80242d0700070000a00c0e0250e0001170000a00c0e034096d00070003e0a40e0342d000327028030380202470000118000030380d0b4300003270000a00c0e036d702400700086028030380d0e80070000a00ed6034090b40070004702803038b30240070000a038080b41c0003270000a00c4f034090884e7000030540e0340926c007
  | 7, 8, 12 => 0xa00c0e0b4ab12c0070000a00c0e024190006970000360c0d0243a0c00070000a06c0e0242d0001170000a00c0e0884b0640070000a00c31034090880070000a00c0e0bc0d328007002db02803038090b40070000a00c0e034220008070000a00c0e20c096180070000a00c0d4cc51000327002da028030380d0242d70005c0280e034090700070000a00c0e0b4ab3280070000a00c0e020096180070000a00c0d4c84b144007
  | 7, 8, 13 => 0x30380d02430001bc70000a00c750380d0680070000a28c030380d12c0070000a00c0e2b42d12c0070000a00c0e03409001c27000030380d0242db780070005900c0e020090b417700000028030380d27c0060000a00c0e03409b74007002dc028030380d0240070011d0380d4702d0c00070000a498080242d14400700012244030080d0242d700047028030380812c00700035028030380900011700012028030382d044327
  | 7, 8, 14 => 0xa00c0e034098bc6970000a038080242d5980070000a06c0e034091c80070000a1180e0342d12c00700012028030380d025a970000a038080242d7d800700012028030380d0250e70000a00c0e7ac0d024007000630280e0342d070007000470280e0341c0003270000a00c0e0256a0640070000a03854034090880070000a00c340343d0b4007000030540e0bc0d024007001ea02803038090b40070013a028790380d024007
  | 7, 8, 15 => 0xa28c03034091440070000a00cad0242d144007000120d40a00c0e0340970000a1b823034091c00070004702803020091440070000a00c0e025320640070000360c0d0242db800070000a00c090b4ab14400700012028030380d026df70000359c0e10c0d024007000a10280307c0d02400700003038090b5040c000700086028030380d0b40070000a0380926c19070007000120281b0380d0242d70000a00c0908819144007
  | 7, 9, 0 => 0x33380d0242d0c00070000a00c150380d0880070000a0380d0241c0006970000a00c0e0242d0011a70000a00c0eb900d0248470000a00c0d0245152000700000028030840d0003260000a00c0eb8c0d0242d7002e2028030380d02400700047028030380d3a80070000a0380d0884b0700070000a00c0e03409b840070000a00c0e0242d29811700047164030380d0241770000a00c0e0366212c007000860480a00c0e034227
  | 7, 9, 1 => 0xa00c0e020094cc0070000a00c0e03409ba00070000a00c0e034099a0007000290380d0242db9c0070000a0380d0256a070007000030380d0241a0c00070004700c0e024190c00070000a00c0e990090b40070000a00c0e03409b9800700047028033480d0240070000a00c0e490090640070000a00c340342d12c0070000a1180d0242d1440070000a00c0e03409b940070000a00c101e80e0b4007000030380d0cc2d0c0327
  | 7, 9, 2 => 0xa00c0e024190010b70000a1b8030840d02400700003034094cc510c0007001f402803038090b40070000a00c0e03409a603670000a0380d025320700070000a35c0e020090b40b70000a0380d0242dbb2eb70001202803038091c01970000a03409088510700070000a00c0e168090880070000e020090b41c0c00070000a00c0e0242d064287000a700c150380d0b40070000a00c0e0200964c007002eaba4030380d0242d7
  | 7, 9, 3 => 0xa00c0e03409bb80070001200c0e0242d0c01170000a00c0ebb4090b40070000a00c0e020b80b40070000a00c0d12c510003670000a5f0030380d0680070000a038091c01c0001170000a00c0e17c09088007
  | 8, 0, 0 => 0xa00c290382f034090020000f80a00c0e034091c00080009100c0e034090b430002000028030380d0242d0006980000a00eef0380d0242d002000028030380d0242d7300080000a35c030380d024000da00029c0a00c0e0340926c0080000a00c0e6880d0102d002000028030380d734090b40080000a0380d025270b41c00200011c0a00c0e034090000b80000a00c0e034090b66a00200000c0e034090ec2d0c0008000470291d00c0e03409002000028030a40e0340926c008
  | 8, 0, 1 => 0xa00c0ea140d0243a002000028030380d0242d88c00800047028030380d0241a0020000280303843034090b40080000002803039e403409001c0002af000c0e0342d00032800000028030342d12c51001c000280303a85034090003680000002803038090e819001c000000a00c0e0249b000117000a7028030382f034090020000280303802034090b40080000a35c030380d0243a002000028031d40e0342d000328000000280303809064000d9c00028a300c290380d024008
  | 8, 0, 2 => 0xa00ce10380d0243a00200002803bc80e034090b40080000a35c030385a0242d00200000c0e034090b4300003280000a0380d0242d071c50020000280303823034090003680004700c0e034090b4300020000291d00c0e0351c0b40080000a00c0e03409bc42d0020000280e0bc0d0242d0700080000a35c030380d0242d00200000012028030380d0249b7000000280e03409070000d9c00028033840e03409000368000030380d0242d144300020000000a00c0e020091c0007
  | 8, 0, 3 => 0x86028030380d0242d0020002440303802034090b40080000a00c0e034090b6c900200000c750380d0242d0c00080005902803038090b400046000a240a00c0e034090b40080000a00c0e0251c0b4000460000297c00c0e0342d000328000000480a00c0e0bc0d025c00028030382f0340912c0080000a00c0e6880d02470002000028030380d026f30b40080000a00c0e08c0d0243a002000029c300c0e0bc0d024008000000280e034090e81c001c002440a00c0e03409190008
  | 8, 0, 4 => 0x3e028030380d024220020001640a00c0e034091c800800012028030380d0251c0b600002803038098bc2d2ac008000005480a00c0e03409001c0002803038080242d0700080000a00d71038090b419002000028030a40e0342d12c0080000a00c0e08c0d0242d0020000280313c0e0340926c0080000a00c0e03409000170da0000000a0380d0242d0700070000abd4030380d0242d00200000047028030840d0240070000a00c0d8fc090b4510020000280303af4034090b4008
  | 8, 0, 5 => 0x47028030380d0241c002000028030a40d0242d1440080000a00c4f0382f0340900200002803038080242d0c00080000a00c0e034090b40021e00000000028030380d068006000a7028030380d0b44b002000028030380d0242dbdc00800000028031340d0242d001c00028030380d0243a0001780013a11c0a00c0e0340900200004859028030380d0242d80003e00c290380d0242d002000028030380d0242dbd800800000028030380d024ba001c00028030382f034098bc008
  | 8, 0, 6 => 0x17c00c0e034090b4300020000000a00c0e020090880070000a00c0e034090b40005e0000280e1ec0d0242d0700080000a00c0e034090b5450020000000a00c0e2380d0240070000a00c0ebe00d0242d002000028030380d0242dbb000800000028030382d12c00045c0029c0a00c0d0242d1440080000a00c0e034330256a002000029710380d0242d07000800000028030380d0003242dc000480a00c0e034091c00080000a00c0e020090102d002000028030380d0242d000288
  | 8, 0, 7 => 0xa00c0e9f40d0242d0020000291d00c0e0bc0d0240080000a00c0e0bc0d0b4000ca0000000a00c0e034000c83670000a00c0e6880d024220020000280313c0d0242d0004e80000a00c0e034090b6fa00200000012028030380d0b44b700000028030242d14400045c0011c0a00c0e034090100080000a00c0e0340926c0002e000029c300c0e0342d12c0080000a474030380d0249b002000028034480e034090b40080000a00c0e034090b400be600011c0a00c0e034090c0008
  | 8, 0, 8 => 0xa00c0e8fc090b4000460000286e00c0e034090003680000a00c0e0362f0b44b002000028030380d8bc2d32800800210028030380d0242d002000028030380d0242d9440080000002803038090b4003f9c001780a00c0e034090b4008000000480a00c0d0242d145c0002803034090b44b1440080000a00c0e036fc0242d0020000000a00c0e0343a0003270000a00ce10380d02578002000028030382f034090000b80000a00c0e03409bec2d002000029c300c0d0242d144008
  | 8, 0, 9 => 0x12028030380d0242200200011c0a00c0e0080d024008000000291d0380d4702d001c000480a00c0e0363f0242d80000a00c0e03433024000da00002803034098bc2d1440080001202ae900c0e034090b600011c0a00c0e0340900069800000028030380d0b4000c9c000286e00c0e034090e80080000a00c4f0380d0b44b0020000f80a00c0e0242d064008000860480a00c0e0342d0020000000a00c0e034c60b40070000a00c0e034090b6760020000280303802020090b4008
  | 8, 0, 10 => 0xa00ecb0382f03409002000028030380dbfc090b4008001e0028030380d0242d0020000f80a0380d0242d0700080000a00c0e034090004e0da00002afe00c0e034090b40080000a7dc0e034090b41c002000028030380d0cc090e8008000030382f034090b430002000000030380d024300003670000a00c4f034090b451002000028d700c0e020090b40080000a00c0e036fd0242d0020000280303a5e034090b40080000a00c29038090b4000460000000a00c0e03409001bc7
  | 8, 0, 11 => 0xa474030380d0b44b002000028030380d0252707000800047028d700c0e03409002000028035c40e0342d0003280000a00c0e034090e80013a0000480a00c290380d0242d80000a00e660380d0242d00200002b0200c0e034090b40080000a00c0e034090b400c060008ac12028030380d0242d80000000c0e034090e830001c00028030380d0242db080080000002803038090b504001c0029c0a00c0e0242d0001180000ac00030380d0242d0020000286e00c0e034090b4008
  | 8, 0, 12 => 0xc0e034090b430001c000000a038080242d0700070000a70c03038a90242d0020000000a00c0e0340906800700091028030380d024000da000028030380d0cc090b40080000011c0a00c0e02419001c004e80a00c0e0340926c0080001229c0a00c0e034090b6000028030380d0b44b0000b80000a00c0208c0d0242d002000ba80a00c0e034090b400800000028030380d0cc2d0c9c000280303a85034ac0b400800000028033380d0242d001c000280338402034090b4008
  | 8, 0, 13 => 0xa00c0e0242d12c00046000a2447028030380d02400800059028030380d0247000200002803034090b4510000b80000a00c0e0340926c1c002000028038000e034090b40080000a00c0e034090b40013a0000000a00c0d025331440070000a47403034090b4510020002440a00c0e034090e8008000470280303a85034090020000280303834034090b40080000a70c03038090b4000460000003e0a40e034090b400700303028030380d0242d0020000280303823020090b4008
  | 8, 0, 14 => 0x91028030380d0242d0020000480a00c0e034090b44b80000a00c0e0bc0d0241c0020000280303b04034090b40080000a00c0e03409144000da00011c0a00c0e08c0d02400800012029c300c0e034090b6000028030380d0249b0c00080000011c0a0380d0241c001c0011c0a00ce10380d0240080000002803038440242d001c000280e6880d0242d070008001520480a00c0e034090b6000028d700c0e0340943800800012028038a80e034090b60000001202803038090b4117
  | 8, 0, 15 => 0xa00c0e0bc0d02404002000028030400e008090b40080000a00c0e034090c1480020000000a00c0e034094dc0070000a00c0e034090b70700200000c0e034090b4306e40080000a00c100380d0242d002000028030382f034090c00080001202803038090b41900200002803038080242d0001780000a00c0e0262f0b40004600000000028030840d0240060000a00c0e034090e851002000028030380d0242dc18008000035c40e034090b430002000028030380d0242dc14008
  | 8, 1, 0 => 0x120280313c0e034090b6000028030380d0242d002758000120280e034090b41c002000028031d40e034090e80080003e028030380d0b4000ca000028030380d0242d14400800047028030380d0240005e00011c0a00c0e0340951400800012028030380d0262f0b6000028030382f0340930800800000028030380d1c04b001c0002a2800c0e034090b40080000a00c750380d024000da00002803c240e034090b40080000a00c4f038090b400046000028030380d0242d003088
  | 8, 1, 1 => 0xa00c750380d0242d002000028035880e034090b40080000a00c0e0080d0249b0020001640a00c0e034090880080030d028030380d0242d0020000000303843034090b40070000a00c0e0370c0242d00200029c0a00c0e034040b40080013a028030380d0b44b0020000280303854034090b40080000a00c0e034090b5fe002000c2c0a00c0e034090b40080000a00c0e0342d12f0a00200054812028030380d0240080000002803034091c051001c00028038780e034090b4008
  | 8, 1, 2 => 0xabc0030380d0242d002000028034ac0e0342d0003280000a00c0e0082f0340900200002803c400e034090b40080000a00c0eb900d0242d0020000297c00c0e034090003680013a02803034090b4510020000005c028030380d0240070000a00c0ec3c0d0242d0020000286e00c0e034096080080000a00c0e0342d12c1c002000028030380d0242d0030e80000a00c0e0242d0000b0460000000a00c0e0202d00032700000028030380d024c2001c000291d00c0e0242d000118
  | 8, 1, 3 => 0xa00c290380d024700020000000a0380d0252707000700000028030380926c19001c000286e00c0e020090b40080003e00c0e034090b43000200002803034090b4510700080000018c0a00c0e0342d001c009f80a00c0e034090b40080000011c0a00c0e034000c9c000480a00c0e034090b40b80000a5f0030380d0243a00200002803039a20342d0003280000a35c030380d0249b002000028030380d0b44b0c00080000a00c0e034090b6e70020000480a474030380d0242d8
  | 8, 1, 4 => 0xa00c0e034090b5230020000000a03823020090b40070012f4e80a00c0e034090020000280303b11034090b40080000a00c02034090b40013a00002803038080cc090b4008000a7028030380d0247000200011c0a1b8030380d0240080000a00c0d024040b4510020000280303957034090b40080000a00c0ea140d0249b0020000000a00c0e034090006970000a00c75039a20342d002000028d700c0e0bc0d0240080000a00c0d0242d144300020000000a00c0e0342212c007
  | 8, 1, 5 => 0x12028030380d0b4000ca0000280e0355e0242d0700080000a00c0e8880d0242d00200011c0a00c0e034330240080000002803038091c000045c0002803038080242d0004e800000028030380d02532001c00c4c0a00c0e034090b40080000a00c02034090ec2d00200002803038230340926c008000000280e0340926c1c001c000000a00c0d024221440070000a00ce10380d0249b00200000003038080242d0c000700312028030380d0242d0020000291d00c0e03409618008
  | 8, 1, 6 => 0xa00c0e0080d0b44b0020000000a00c0e034090b428700047028030380d0240013a000028030380d025270b40080000a00c0e08c2f034090020000286e00c23034090b40080000011c030380d02430001c000000a0382f034090700070005902803038090b419002000028030362d0242d14400800000028030380d49009001c0000c0e6880d0242d0c00080000a00c0e020090ec2d00200002803038094702d0640080000a00c4f0380d2e02d0020002440a00c02034090b4008
  | 8, 1, 7 => 0xa00c0e0242d07000046000028d700c0e0342d12c0080009111c0a00c0e03409002000028030080d0242d144008000590280e034090b41c0020000280e034094702d0700080000a00c0e0340926c0005e00011c0a00c0e034090ec0080000a00e400380d0242d002000028030380d0242d000a680000a00cdd0380203409002000028e11180e034090b40080003e028030380d0250a002000028030398a034090b40080009102803038080242d00200000012028030380d024707
  | 8, 1, 8 => 0xa00c0e034090b5c500200002803034090b45188c0080000a28c030380d0242d002000028030387b0242d0700080004702803038080242d0020000000a00c0e0b44b06400700000028030c40d0242d001c000000a00c0e0342d0008070000a00c0e020090b4510020000493a028030380d0242d80000a0a40e034090b40002e000028030382f034090001780000a00c0ec500d0242d002000028030a40e034090880080000a00c23034090b40013a0000000a00c4f034090b44e7
  | 8, 1, 9 => 0x47028030380d0245100200002803038090102d0001180000a00e590380d0242d00200054c0a00c0e034090b4008000000280e1500d0242d001c000280303a850342d12c00800012028030380d0242d072000028d700c0d0242d14400800232028030380d0242d002000028030380d0242dc540080000a00c0e020090b4000ca00002803038090b4300001180000a00c4f0380d0247000200029c0a00c0e034090880080001200c0e034090b430002000028030380d0242d7a4008
  | 8, 1, 10 => 0x12028030380d024040b60000000a00c0e0349b0003270000a00e85034090b4510020000000a00c0e034095140070000a00c0e08c0d0b44b0020000000a0380d0b44b07000700047028030380d024000ca000028033840e0342d12c0080000a00c0e037170242d002000028031d40e020090b400800012028030380d0242d0c2000000860480a00c0e0342d700000028030380908800045c00c580a00c0e034090b40080002e028030380d0242d0020000000a00c090b419144007
  | 8, 1, 11 => 0xa00c7a038020342d0020000000a00c0e0bc0d0003270000a00c0e034091c00002e000028030380d0242d9ac0080000a00c0e8fc090b41900200000c0e034090b4300026980000a00c23034090b45100200011c0a00c750380d0240080000a474030380d02470002000028030380d027180b4008000000280d0242d1441c001c00028033840d0242d1440080000a498030380d0242d0020000280303833024a40b4008000000480a00c0e03409089c000000a00c0e1140d024007
  | 8, 1, 12 => 0x59028030380d0b4000ca0000280e0363f0242d0700080000a00c0e034330249b002000028033740e034090b40080000a00c7508c0d0242d0020000286e00c0e2b4090b40080000a1b8030382f03409002000028030387b034090b40080000a00c29038090b41900200002803038020242d0001180000ac64030380d0242d0020000280e034090b41c7d80080000a00c0e0342d12c0005e00002a8d00c0e034090b40080000a00c0e034090b5250020000286e00c0e0340926c008
  | 8, 1, 13 => 0xa00c0e0bc0d0cc09002000028039180e034090b40080000a00c750380d4702d002000028d700c0e0242d0001180000a00c0e0340926c0013a000028030392e034090b4008000120280303802034090b6000000030380d0249b0c0007000a702803038090b419002000a2c0a00c0e034090b40080000a00c0d0242d1440005e0000280313c0e034090880080000a00ef8034090b451002000028030380d0242d9400080003e028030380d0242d0a2000028030380d0242d6e4008
  | 8, 1, 14 => 0xa70c03038090b4190020000f80a00c0e0340900036800091028030380d0249b0020000f80a00c31034090b400800012028d700c0e034090b600029c0a0380d0242d0700080013a02803039a20242d002000000030380d024305200070000a00c0e03409c682d002000028030382f034090004e80000000c0e0bc0d02430001c000280306c0e034090b40080000a0a40e034090b41c002000028030380d0b44b944008000000286e08c0d0242d001c0011c0a5f0030380d024008
  | 8, 1, 15 => 0x5900c0e034090b43000200002803034090b6761440080012f028030380d0242d00200000c0e034094702d0c00080000a00c0e034090880002e0000f80a00c0e034090e80080000a00c0e034090b4003ce00029c0a00c4d034090b4008000000480a00c0e0242d065c0002803c6c0e034090b40080000a474030380d0242200200002803038090b44b0640080000a00c0e0bc0d0243b002000028030380d0242d0008080000a00c0e0840d0242d0020000000a00c750343b0b4007
  | 8, 2, 0 => 0xa00c0e0340926c510020000286e00c0e0342d12c00800000028030080d0243a001c00029c30380d0242d0700080018e028030380d0242d0020004e80a00c0e034091c0008000000280e1ec090b41c001c000000a00c0d0b4510003270000a00c0e03409c702d0020000480a00c0e03409b002d80000a00c0e034090b4f50020000480a00c0ea140d0242d80000a00c0e08c090b4000460002440a00c0e0bc0d02400800000028030380d01022001c000000a038090b41c000117
  | 8, 2, 1 => 0x54812028030380d025c000000a00c0e0346d0b40070000a00c150380d0242d0020000f80a00c0e034090b4008000120280303823034090b6000028030380d0242dc740080000a00c0e2800d0242d002000028037dc0e034090b4008000000480a0380d0242d071c00028030396f034090b400800012028033840e034090b60000280e034090b44b0700080000a00c0e0262f0b41900200021812028030380d0242d80000029c030380d0102d001c000000a00c0e02009000367
  | 8, 2, 2 => 0xac7c030380d0242d002000028031d40e0340926c0080000a00c0e0bc0d024000ca00a00c0e0080d0242d0000b90000a00c0e034091c03000200000d830380d0242d0c00080000a00c0e0242d0001704600011c0a00c0e0bc0d0240080000a00c0e034330b44b002000028030382f034091440080000a00c0ec780d0242d0020000286e00c0d0242d1440080000a00c0e6880d024000da0000280313c0e0242d0640080000002803038080243a001c00028030380d02470070008
  | 8, 2, 3 => 0xa00c290380d0b4000ca000028034ac0e034090b40080000000c0d0242d14430001c00028031d40e0bc0d0240080000a13c0e034090b41c0020000480a00c0e034090b417800000028030380d2b02d001c0002803034330242d1440080000a00c0ec800d0242d002000028030380d0b44b0004e80015311c0a00c0e034090020000280e034090b41c5740080000a0380d0262f0b41c0020000005e02803038090b40070000a00c0e6880d0243a002000000030380d0b44b0c0007
  | 8, 2, 4 => 0xa4e0030380d0242d002000028035c40e020090b4008000120280303a7d034090b60000480a00c0e03409000368002bb028030380d0242d00200002803034090ec2d144008001a6028030380d0242d00200029c0a00c0e0342d0003280000a00c0e0242d0640002e00002803ae00e034090b40080000a00c0eb902f0340900200002b2100c0e034090b40080000011c0a00c0e03409001c002440a00c0e0342d12c0080000a47403038090b41900200002803034090b4510004e8
  | 8, 2, 5 => 0xa0380d0242d0700002e000028030380d024220700080000ac88030380d0242d002000028030380d0240013a3a80000a00c530380d0242d0020000291d0380d0242d070008000a7028031d40e0342d0020000009100c02034090b400700000028030382d000110c9c0000c0e0363f0242d0c000800012028030380d0243a0020000297c00c0e0340926c0080000a00c460380d0242d0020002440a00c0d0242d1440080005e0480a00c0e034090b60004e80a00c0e03409088008
  | 8, 2, 6 => 0xa00c0e034090b6c50020000286e00c0e0242d000118000030a40e034090b430002000028030382f0340948c0080000a00c0e0340908830002000028030380d0242dc8c008000000d40a00c0e03409001c0000012028030380d0b4327000000281b0380d0242d001c00029c300c0e0342d00032800047028030380d0b44b0020000280303a73034090b400800047028035c40e0340900200002803039570bc0d0240080000a00c0e0080d02470002000028030380d0b44b144008
  | 8, 2, 7 => 0xa00c0e0362f0b4000ca0000f80a00c0e0346d0b40080000002803038091c019001c0000c750540e034090b4008000120286e00c0e034090b6000028030380d558090b40080000a00c750380d0b44b00200002803034090b4510003280000a35c030380d0247000200029c030380d0242d0c00080000a00c0e034090b40021200002803034090b4510027580004702803034090b45100200002ab300c0e034090b4008000d700c0f0380d0242d0020000480a00c0e034090b4008
  | 8, 2, 8 => 0x5900c0e034090b40005e0000000a00c10038090b4007001c300c0e034090b4300020000480a00c0e034330242d8000470280303821034090020000000a00c0e0340948c007002ea0480a00c0e034090b600002803038090b4001381180000a00c4f0380d0b4000ca000c900a00c0e034090b40080000a00c75034090b4510020000280303a85034091c00080000000c0e0242d0c000045c00b480a00c0e034090b40080000a00c0e034094cc2d00200002803038330242d000118
  | 8, 2, 9 => 0x18e11c0a00c0e034090020000280e034090b41c002eb800000028030380d02527001c002440a00c0e0242d00011800012028030380d0242d13a000028030384d034090b40080000a00c0e08c0d024700020000f80a00c0e020090b400800000048030380d0242d0c1c0002803c940e034090b4008000000280e034091c01c001c0000c0e034090b44b0c00080000a00ce10380d0247000200002803038090ec2d0001180012f11c0a00c0e03409002000028030380d0242d002698
  | 8, 2, 10 => 0xa00c0e0242d0643000200002803038de034090b4008000122440a00c0e034090b600002803039a2034093c00080013a0280e034090b41c0020000000a00c0e0353212c0070000a474030380d0b4000ca00000c0e034098bc2d0c00080003e11c0a00c0e03409002000028030380d0242d0024d800012028030380d0243b0b60001640a00c0e034090b41780000a00c0e034090000b31600002803038090b4190700080000a5f0030380d0b44b002000028030380203409088008
  | 8, 2, 11 => 0x11c0a00c0e02009001c0002803038090b40004432800000028030380908819001c00028030380d578090b40080004702803038090b40004600002b2700c0e034090b400800059028030380d024000da00002803038090b4510001180000a35c0e034090b40002e000028d700c0e034090880080000313c0e034090b43000200002803038090102d0640080000a00c0e034091c00005e0000297c00c0d0242d1440080000a00f260380d0242d002000028030380d0b40002c328
  | 8, 2, 12 => 0x1c60280e034090b41c002000028031d40e0242d0001180004702803039a2034090020000480a00c0e034090b43280000a0380d024040b41c0020000000a1180e034090b40070000303b2a034090b43000200004847028030380d0242d800047028030380d0682d0020000480a00c0e034090b45180000a00c0ea140d024220020000280e034090b41c0c00080000a00c0e03409ca42d002000028030380d0242dca000800000028a300c0e03409001c001640a00c0e034090e8008
  | 8, 2, 13 => 0xa00c0e0bc0d0b44b0020000000a00c0e0344b0003670000a00d710382f03409002000028030380d0242d65c008000030380d0242d0c00002e0000000a00c34034090b40070000a00c0e23c0d0242d00200002b2c00c0e034090b40080011d00c0e034090b4300020000280e08c0d0242d0000b80000a00c0e034090b400cae0001640a00c0e034090b40080000a00c0e08c0d0242200200069847028030380d024008000000280e034090881c001c00028033840e03409088008
  | 8, 2, 14 => 0x27e0480a00c0e034090b6000028030380d024220001780000a00c0f0380d0242d002000028030bc0d0242d1440080000a00c0e0bd2e034090020000000a00c0d024510003670001202803038080242d00200011c0a00c530380d02400800000028030380d0f42d001c000000a00c0e0343a12c0070000a00c0ecb40d0242d00200002803038020242d06400800000028030380d1c0000c9c001781202803038090b400800012028031d40e034090b6000028031d40e034095d0008
  | 8, 2, 15 => 0x28033740e03409001c0a00c0e00823034090b4009001ba00c0e034090b4300020000000a00c0e0342d12c0070013a028030380d0b4000ca0000280e0080d0242d0700080000a00c0e3380d0242d00200000c4f03843034090b40080000acb8030380d0242d002000028d700c0e0242d0640080001211c0a00c0e034090020000000a00c0e0342d3280070000a1b8030380d024700020000280360c0e034090b40080000002803034090e851001c0000c290380d0242d000178
  | 8, 3, 0 => 0xa00c0e0342d0c0000ca000028030380d024700004e80003e028030380d0249b0020000292600c0d0242d1440080000a35c0e034090b41c002000000030380d024700c0007000002840a00c0e03409001c004bc0a00c0e0bc0d0240080000acc0030380d0242d002000028030380d025331440080000002803034090b451001c000480a5f0030380d0242d80000a00c0e0343302470002000028030380d0b41c0003280000a00c0e034090b72f002000000030540e034090b4007
  | 8, 3, 1 => 0xa7028030380d024000da000028030a40e034090e800800000028030380d088000c9c000f80a00c0e0bc0d0240080000a03a85034090b41c002000028030382f2800d0240080000aba4030380d0242d00200002803034090b4514940080000a00c0e034090b566002000028030380d0242d7d80080000a00c290380d024000da00002803038230242d0640080000a00c0e037310242d0020000000a038090b4190700070000a00d710380d0b44b0020000280303a85034097bc008
  | 8, 3, 2 => 0xa00c0e0242d0640005e0000286e00c0e034090880080022b028030380d0242d00200000c0e034090b41c0c0008000000280303809000110d9c000000a00c750380d0880070000a03823034090b41c002000028e10380d0242d070008000a7028030380d0243a0020000012f028030380d0240070000002803038080249b001c002440a00c0e034091c00080013a00c0e034090b430002000028035c40d0242d1440080000acc8030380d0242d0020000000a00c0e0840d024007
  | 8, 3, 3 => 0x30380d024040b4300020000000a00c7a0380d0b400700012028030382f034090b60002440a00c0e0341d0b4008000000480a00c0e034090d9c0029c0a00c0e034090b40080000a00c0e034091c051002000028030380d0b44b00080800334028030380d0242d0020000000a00c0e2800d0240070000002803038090e800045c0000c0e034090b430b800080000accc030380d0242d00200002803039a20340926c0080000a00c290380d0242d002000028d700c0e034090b40b8
  | 8, 3, 4 => 0xa00e2a0380d0242d002000028030380d024ba0001780000a00c0e034090880013a000028030380d0242d00298800047028030840d0242d0020001640a00c0e020090b40080280303823034090b40005e400000030380d024220c00070000a00c0e020094702d0020000280e034090b41c000178000000480a00c0e034090e9c0000073028030380d0240070000acd4030380d0242d0020000280e034090b6ec0700080000a00c0e0080d0b4000ca000028030380d0cc09088008
  | 8, 3, 5 => 0x12028030380d0249b00200000012028030380d0242d700000028030397203409001c0011c59028030380d02400800000028030380d0682d001c0011c0a00c0e034094700080000a35c030380d0b4000ca0000f80a00c0e0342d12c0080000a00c0e0242d0000b2fa0000000a00c0e1ec090b40070000a00c0e034092e82d002000028031d40e034091c000800152028030380d0242d00200002803cd80e034090b40080000a35c030380d3182d0020000293800c0e0bc0d024008
  | 8, 3, 6 => 0xa00e130380d0242d0020000480a00c0e0bc0d0240080000a530030380d0242d0020000280303a850342d0003280000a00d71038090b4000460000280303823034091dc0080000a13c0e1500d0242d0020000280313c0e034090e80080003e02803034090b45100200029c0a00c0e0340939c008000030380d734090b430002000028030380d0242d09800800091028030380d024220020000000a00c0e0b419000327000030380d0242d9a8300020000280313c0e03409000368
  | 8, 3, 7 => 0xa00c0e034090b400ce20000280303844034090b40080000a00c0e08c0d0b4000ca000028d700cce034090b400800012028035c40e034090b60000000a0380d0b41c0003270000a00ce10380d0b4000ca00000c0e0080d024040b40080000a00c0ebd00d0b4000ca000028030382f034090008480000a00c0e03409cdc2d0020000286e00c0e0242d064008000ef028030380d0242d00200000c0e0080d0242d0c00080000002803038080b44b001c00028030380d0242d05c0b8
  | 8, 3, 8 => 0xa474030380d0243a00200002803038330242d064008000d700c0e034090b430002000ce40a00c0e034090b40080000a00c0e034090000b0da0000005900c0e034090b41770000011c0a00c0e0344b001c000291d00c0e034090003680000002803020090b451001c0002803039a20342d12c008000030380d0242d0c2960020000297c00c0e034091c00080000a00c4f0380d0242d002000028030380d02422144008000590281b0380d0242d0020000000a00c530380d024007
  | 8, 3, 9 => 0xa00c0e0243b0b41900200002803038088fc090b40080000a00c0e0342d000170ca00000c0ea140d0242d0c00080000a00c0d0242d14498002000ce80a00c0e034090b40080000a00c750380d024220020000000a00c0e034090008470000a00c0eca80d0242d00200002803038090b4190004e80000011c0a00c0d02451001c00028036880d0242d1440080000a00c0e034090e80002e00000003038090b4190c00070000a00c4f0385f0242d0020000286e0380d0242d070008
  | 8, 3, 10 => 0x12028030380d0b44b0020000280e034090b41c0004e80000a00c0e034090b400cee0000000a35c0e034090b40b70000303823034090b4300020002440a00c0e0242d0640080000a00c7a0380d0242d0020000000e034090b41c0c0007000033840e034090b430002000028030380d0242d0000b800000028030380d02593001c00028030380d0242d44400800000028030380d02533001c000291d00c0e034090b40080000a0380d0cc090b41c00200a8a00303802034090b4009
  | 8, 3, 11 => 0x120f80a00c0e034090b60000297c00c0e034090880080005902803038560242d0020002440a0380d0242d0700080000a00c0e034090b4008c60000480a00c0d0242d144008000a702803038080242d00200002803038db034090b40080000a0380d0243b0b41c0020000280303831034090b40080003e02803038090b400046000028030a40e020090b40080000a00c0e0bcde034090020000000a00c0e034b80b400700047028030380d8fc090020000280313c0e034090b44e8
  | 8, 3, 12 => 0xa00ecb0380d0242d00200002803034094cc2d1440080000002803038de03409001c0029c47028030380d02400800059028030380d0249b0020000f80a00c0e2cc090b40080000a00c0ecf80d0242d00200002803038090b4190003280000a6e8030380d0242d00200000c0e034090b4300001780000a47403039a20342d00200011c0a00c0e0242d0640080000acf4030380d0242d00200002803038090b41914400800047028030a40e03409002000028030380d0242d0033c8
  | 8, 3, 13 => 0x13a028030380d0243a00200000c0e03409bec2d0c0008000470280e034090b41c0020000004702803038090001170000a00c75038090b4190020000001202803038080242d700059028030382f034090020000280e034090b4510700080000a00c0e020090b44b002000028030382f034094700080000000c0f0380d0242d001c00029c300c0e020090b4008000001781202803038090b5c004e80a00c0e034090003680000a00d800380d0242d002000b480a00c0d0242d144008
  | 8, 3, 14 => 0xa00c0e020098bc2d002000028030380d0cc2d00032800000028030380d26c4b001c00028030380d0242dc280080000a00c0e034090c0000da0000001211c0a00c0e0340970000011c0a00c0e0341a001c0011c0a00c0e0340912c0080000a00c0e034090e81c0020000480a00c0e6880d0242d800000028030840d0242d001c0011c0a70c030380d0240080000a00c0e034090b400bae0000280e034090b41c0003280000a00c0e03409070000da0000286e00c0e0342d000328
  | 8, 3, 15 => 0x59028030380d0f42d0020000000a00c0e0bc0d12c00700000028030340926c51001c0000c0e0080d0242d0001780000a00c4f038080242d002000028030380d0b4001383280033f028030380d0242d002000c0c0a00c0e0342d00032800000028030380d0742d001c00000030380d0b4300003270000a00c0e034090e8300020001640a00c34034090b40080000a00c4f0380d02585002000028034080e034090b40080000a1d40e034090b41c0020000297c00c0e034097a0008
  | 8, 4, 0 => 0xa00c750380d0ec2d0020000280303b41034090b400800091028030380d0b4000ca0000000a00c2f034091440070003e028290380d0242d00200011c0a00c4f0380d0240080000a00c0e034090b43000200000086028030380d0b40070006e00c0e034090b430002000028030380d0242db800080000a1b80e08c0d0242d00200002b4000c0e034090b40080001202803038090b40004600011c0a00c0e034098bc0080000a00c0e0342d12f28002000028030380d0242d070008
  | 8, 4, 1 => 0xa00c0e0bc0d8fc09002000028030380d0b451000328000030380d0242d0c00013a0001640a00c0d0242d1440080000a00c0e03409d0c2d0020000000a00c0e034095c00070000a00c0d0251c0b4510020000280303802034090003680000a00c0e020090b40002e000d080a00c0e034090b40080000a47403038830242d0020000291d00c0e020090b4008000030380d0cc090b4300020000297c0380d0242d070008001c6028030380d0242d0020001640a00c0e0342d12c008
  | 8, 4, 2 => 0xa00c0e0080d0243a00200011c0a00c0e0342d0003280013a028033840e0242d002000028030380d8b4090b4008
  | 9, 0, 0 => 0x28030380d0242d1440082440a00c0e034090b4008028030380d0243b0b4008028030380d0242d0004e8000030380d0242d0c0007028030380d0cc090b40080286e00c0e034090b40080000a00c0e0342d000327028030380d0242d0001780280303823034090b40080000a0380d0242d070007028033840e034090b40080280303a85034090b40080000a00c0e0242d064007028d700c0e034090b40080280303802034090b4008
  | 9, 0, 1 => 0xa00c0e0bc0d0240070000a00c0e0340926c0070480a00c0e034090b400800047028030380d02400702803039a2034090b40080000a00c0e020090b40070f80a00c0e034090b4008028035c40e034090b40080000a00c0e034090b40070000a00c0e034090e8007028030382f034090b40080000a00c0e034090003670297c00c0e034090b4008028031d40e034090b4008028030380d0242d00032811c0a00c0e034090b4008
  | 9, 0, 2 => 0xa00c0e034091c0007028030380d0242d0000b80291d00c0e034090b40080280313c0e034090b4008028030380d0262f0b400800012028030380d0242d7028030380d0242d12c008029c300c0e034090b40080000a00c0e0242d00011729c0a00c0e034090b4008028030a40e034090b4008028030380d8fc090b40080000a00c0d0242d1440070000a00c0e0342d12c0071640a00c0e034090b4008028030380d0251c0b4008
  | 9, 0, 3 => 0xa00c0e03409088007028030380d024040b4008028030380d0242d0c0008028030380d0242d0700084e80a00c0e034090b4008
  | 10, 0, 0 => 0xa00c0e034090b4007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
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
  | 0, 0 => 0x181800f0f3c3c3f03000000000000001fe0000007fe3c0000000606000000ffff0c0c000000000000007879e1e1e0000fc00fffe00000fffc00003fffe00000000000000007fff8000000000000606003ffcf0f0fffc7fffffffffffff8000000000000
  | 0, 1 => 0xffff000000000fffc0000000000001fe03ffe000007fff87ffc00fc00007f83f3fc0ff00cff0780000070c0c617879818158188fc00fffe000000000000000001fffe000000001ffffffff80000000383e7873cfc3cf0f0ff0e600000000000007f8000001fe0f
  | 0, 2 => 0xffff0000000000000000000000000038033340000066660666800000000000003c3cfffff00007fff8e00ccd000000000000000fffffffe7e7fffffc0003cfcfe0000000000001ffffffffffffc0fc00007f83f000000000000001f80000ff07e7f81ffff9fe0f
  | 0, 3 => 0x1c0199a000003fffc0000007e00003ff1f9ff87fe077fe3c0003800787003c3cf0f0ff0e001ff8000fffff8001ffffe0000fc00fffe00000fffc000000000000001c303185e1e78787e0623f03ffff807c0c03f00ff300f87e000e72000007ffe000000000
  | 0, 4 => 0x181800f0f3fffff0301ffffffffffffffff80007ffffc0000000606000000c0c00c0c000000000f0c007879e1e1fe1800000ff0000000000000003ffe0000001c30318581860605606200000700666800000ffff0ccd001f80000ffc7e7f81ffff9ff8f
  | 0, 5 => 0xe3fc1ce5ffafeffcbff33bff5e0001ffffffffffffffffffffff8e30739666b2b332ccccaccd500000070c0c61606181815818803f00001ff8fcff03ff033ff1ffffe39c8000000000000000003f000000000003fff0000000007fffffff000000000000000000
  | 0, 6 => 0xe00000000f0f3c3c3fc381c71839cb335940000000000003fffc700666803ffffffffccd000007f80fff800001fffe00000ffffffffffffff0f3c3c3fc3980001c1f3c39e600000000000000003fc0000000000ffff0fff800007ffffffff800000001ffff
  | 0, 7 => 0x1c00000000000000033341fffffffc00001ffffffffffffc000383e7873cfc3cf0f0f00007fff8e72ffd7f00000000000000000e001e1c000003c3c03c38000003803334000006666066683ffff801f870303c3f0f00f0e1fe000e00000007ffe0000199a0
  | 0, 8 => 0xffff1ce599acafffffffff33540001fe0000001fe0000007fffc0fc00387fe3fbff0ffc0effc781f80000ff07e7ff9ffe1ffe0fffff0000000000003fffc00000000001c30318581878785606200fc00007f83f3ffcfffffff07fe007fffccd007ffffffe1ffff
  | 0, 9 => 0xfffffffffffff0003fffc3ffe00001fe03ffe0000000000000000003800787000000ffff0f0e000007ffffffff8001fffffffffffff1f061e30c0f0c3c3c03c66000001c303185e1e78787f873000038ff9997fc00000000332fffffff8f3f39e87861e1e07e77
  | 0, 10 => 0xffffffff99aca000000000000007e00003fc1f9fe07f80600000000003e6063cfc3c0000f00067e007fff00000000000001fff0fc001ce400000fffc000033355ffffc7ffffffffff800079997ffffc03f8003fffff0000f000780000070c0c610000000000000
  | 0, 11 => 0x3f00001fe0fc0003fc003fc0007e00003fc1f9fffffffffffff8000739000003fff00000ffffffff8e72000007ffffffff99aa000000fe000ff0003fffc0001e07e00003fc1f9fe0000007f83ffffffffffffffffffffff000000000070c0c617ffffffff99aa
  | 0, 12 => 0x1c01ffa000003fffc3fc0007e00003fc1f9e00780066002000007007f8000000ffff0ffd071c60e00ccd0066659999599a0ffff1f061e30cffffffffffffe000001c303185e1e7ffffe0623f003fff800003fff00000ccd500000070c0c617ffffffffffff
  | 0, 13 => 0xfc0000e000000fffc00003ff1ff801ffffffe01fffffff87fffc000383e000003c3cf0f0ff0e600007e7cfcf79f879ffffff9ec00000001818000003c3c03030007e00003fc1f9fe07f8066602bfffc739666b2800000000000000000070c0c617879e1e1e0000
  | 0, 14 => 0x1c00000000000000033341fffe01c3ff1fc00000000000000003ffe7fffcfc3cffffffffe0000707cf0e79f879e1e1f8188ffff00e1818c2fffffffff0311c71839cb3359599966665000000000000000003fff00000fffff0000e720000066640000199aa
  | 0, 15 => 0xffff1ce599acaffff3332b335400000003030000007fff800003ffff8ff9997fffff0000f332ffffff1ff332fffffe0001fffff03ff0001fffffff03ffffffc1e0001c1f3c39e7e1e7fffff8733f000739000003fff00000ffd78000007cc0c79f8798181f818c
  | 1, 0 => 0xfff9ffff300000000000000001c1f3c39e7ffffffffffffff003fff80000000000000ccd071fe0e72ffd7f000000000000000000001e00f0ff03c0033fc1e000001c000001e1e78787e06200003800787003c3cf0f0f00007fff8f830f1860000000000000
  | 1, 1 => 0x1fe0000003fffc3fc0007e03803ff5f9fe07fe667febc0003f007e7800000ffff0fcf07fffff833f38607867e7e07e7303f00001ff8fcff03ff333ff1fc00039c800001ff9000007febff003fff800000000fffff000000007f8dfff9a8001fffe1fff5
  | 1, 2 => 0xfffffffffffff0f0c00003ffffc00039c800001fff800007fffc0000700000003fc000000ffd78000707cf0e79800000000000000001c00000000003fffc33341fffe01c800195fff800078002bfffffc07ffc03fffffffffff800000000000007ff9e1e1ffe0f
  | 1, 3 => 0xe1e18f2f0f3c3c3fc3180001c003c3800000000000000000000387863c800000000000000007f8000000000000001fff01c73e31a665353334cccd4ccaa07e00003ff1f80006060060603fffc03fe063fffffc0c0fc0c78000007c00079f8780001e000c
  | 1, 4 => 0xffffe0f9e1cf3fffffffffc399fffffe03ffe00000000000000000007007ffc00000ffff0ccd001f80000ff07e7801e0019e00cff8c1ce599acaffff3332b3355fffe01fc001fe0007fff87ffc3fffc739666b2bffffffff000070000e72000007fe400001ffaf
  | 1, 5 => 0xfffffffffffffffffc0001f80039c800001fff800000000000000007f8003fc0ff000ff078000707cf0e79f801e0019e00c03f00001fe0fccc03300233015fffe3ffc3c7fffff80007878fc0e00000660323fc0cc008ff07fe007fff000000000000000000
  | 1, 6 => 0xffff1c0199a00000333303334000000003c30000007fff878603f000038000003fff00000c0c400000e00000000001fffe1ffa003f0000000000ff03fc033fc1ffffffe3cfce7a00000000000000fff8c6fffffc000fffff332afe000e72000007ffe00001fe0f
  | 1, 7 => 0xff0000003fc1e000000000000000000000000000ffffff800000000fffffffff81f80000ffc7e7f81ffe19ff8fffff1ce400000fffffffffff5ffffe39cb3359599966665666a800007007fe800000ffff0ffd00000707cf0e798001e1e01e1c0
  | 1, 8 => 0xff0199a000003fffc3ffe00001c1f3c39e7e1e000007873380007390000000000000000000000007cc0c7980000000000000000000181800c0c30302b0300000001c3c31e5e187860778633800073900000333200000000001fff07c0f18678781e1e1e1cc
  | 1, 9 => 0xe31a00501ffffffffffffe0001fe03ffe00000000007ffc00000700666800000ffff0fff801f80000cc0647f81fe019fe0f0000ff1e7e73d000000000fcee0001c1f3c39e78186060560620000003e0003cfc3c0000fc0c601f80000000000000000000000
  | 1, 10 => 0xffffffffffffffffc00003fffe0000000000001fe07fff87f83ff0000007ffffffff00000000071c60e7200000000000000000003f00001fe0fc0003fc00330000001fe03ffe000007fff8666800000000000000000ffff0000000007070f0e617879e1e1fe1c8
  | 1, 11 => 0x3ff0001fffff000000000000000003803ff4000007fe607fe838e30739666b2b332ffffaccd500000070c0c6160619999581880000e001ffc000003ffc03ff800000000000001fe00000000003fffc7ff878ffc3c30f0f00f1f8000007cf0c79f879e181fe18c
  | 1, 12 => 0xe38c00e1818c2cccb3332b03100001c1f0000000000000000003f000700000003fff00000ffd7ffff8e72ccd657ffe0000199aa0000e0f9e1cf30003fffc00001fffe39cbff5fdffffffff800000fc3fc07ffff3fc0ffffcffff80000000ffc000001ff801ff80
  | 1, 13 => 0x3ff0001fffffffffffffffffe0001c1f3c39e61e187878078cc00038c69994d7ffffffffffffffff8e00ffd7e000000000000003ffe31bfffff0003ffffc00a1fffe3808304101e187878060880003800787000000f0f00f0e000000000ffc000001fffe1ff80
  | 1, 14 => 0x1ce199ac2f0f3fffff335007fe0003ffffe0007ffffffffc0fffffffffffc000fffffffff80000000fffffffffffffffffffc00fffffff0000000000000000001fe03ffe01fff800078003ffffc03860630800000000000001c00070ccc65666199815998a
  | 1, 15 => 0x1c0199a000000000033341f81ffffc03e060000000000003fffc7390000000000000000007e00007ffff807ffffffe0000f0000e0f9e1cf30003c3c030301fffe000000000000000000000000007c1878c33c3cf0f0f0f1980000070c0c617ffffffffffff
  | 2, 0 => 0x1800c0ff03c0033fc1ffffe000000000000000007fffc000003860630b030ffffac0c47e007fff00000007e0000001f00000e001e1c00f0f3fffffc381c7180000000019997fffd00000000003860630bc3cc0c0fc0c40000707cc0c617879e1e1fe1cc
  | 2, 1 => 0xe00000000000000003c381c71839cb3359599900000666abfffffc07ffc03fff0000ffff801ffff800007f80000001ffff0000000e1818c20000000000001c71839c80000199966665666a80000000660003fc0ff000ff07f1c60e72ccd657e7dfffff99aa
  | 2, 2 => 0xe1e1cf3f0f3c3c3f0311fffe3803ff401ffffffffffe83ffff8ff8017fffff0000f002ffffffffffffff8001fffe199a000001c0199a0000000000000000001fe03ffe01e1e7fffffffc3fffc000000003332cccca00000000007cc0c79e061818158188
  | 2, 3 => 0xe3fbe7df7f0f3c3c3fcfba000001f3031e7e1e78787e0633f003ffff873cfffff0f0fffff8000707c00000787800001e1cc00001c01ffa000003fffc0000007e00003fc1f800000000000000ffc0007ffffffff00000fffff0000e720000066640000199aa
  | 2, 4 => 0xe3ff1ce5fffffcccbfffff3355fffffffc001fffff80007ffffff00003f800003fff000000007f1c60e72ccd657e7df9f9f99aa1c03e31a00501003400cc400a1fffe39ffff5fffffffe67ffebc0fc00007f83f3fc0ffffcffffffff8e72ff07e0000000000000
  | 2, 5 => 0xffff1ce5ffafefffffffffff5fc7f8000000001ff97fe6700003f03ffff807c0c03200cc200d000000e00ccd0000019998199a00000fff9ffff30003fffc3ffe00001c600cca0000000000000000000700000000000cccc0ccd071ff8e72fffffffe5fffffffaf
  | 2, 6 => 0xe018604313030c0c14c089c7f801c3c31e5ff97fe6778633fffc7c1878c303020c0c00c117fff8e7fccd7ffffffffff99afffff1cff99affffff3333f335ffffe3fcf3f79d9f9e7e7d67eec00038c01994000000000033287fffffffffffff879e1e1f8188
  | 2, 7 => 0xfffc1ce599acaffffff33b33540001c1f3fffe7e1e7fffff87300000700666803ffffffffffffffff8e72ffd7f7fe5ff99dffafffff000000000ffffffffc0001fffe0003fc1f9ffffffffff83f8e307397feb2b332ffffaffd57ffe7fffffd7f7fffff99dffff
  | 2, 8 => 0xe0f9e1cf3f0f3c3c3fffffc7fe39cbffffe0007ffff8000000038c69994d400000000332a81c60070ccd6560619999581880000e0f9e1cf3fffffffffc398000001c30318599966665666abfffc7c18000003c30f0f00f19ffff8003000067fffffffe0003
  | 2, 9 => 0x3f30001fe5fdff03fccf7fc1fc7f839cbff5fdff97fe6700003f0007f98000033f300000cfddffffffff000007ffe00001ffff0000fff9ffff3000000003fff800e1c600cca686601999a19957ffff8ff8017fffff0033f002f80000e72ccd6500000000199aa
  | 2, 10 => 0xe3fcfcfdffefffffbfff3fffde0001fff3fffe7e1e78787f87300ffc0007ffffffc0ff00cff07fffffffffffff8000000000000ffffffff99acafffffffffffffc71839cb33595ffffffffffffff00003860630bfffc0c0ac0c401f80000ffffe7f81ffff9fe0f
  | 2, 11 => 0x1c0fe31a01f03003403fcc00a007ffc1f3fffffe1e7fffff873000000007873cc000f0f0f000001ff8e00fffff8001fffff99a0ffff00fe000ffffffffffc001ff81ffffc03e0601f807f9800038e307397fff2b332ffffaccd500000e00ffd000000000000000
  | 2, 12 => 0xffff1ce599acacccbfffeb3355fffe01fffffffffffffff8003c700f8c680140400000000000000000e00fff800001fffe199a000000001818000003333030301ffffffffffffffff80000000038ff0739000003ff2ffcceffd7fe000000000007fffffffe0000
  | 2, 13 => 0x3f0e001ffcfcff03ffc33ff9fc00039c800001fe0000007f83c700f8c6801407ffffffffffffffff8e7fccd7fe6659999599aaff8c1fe799acacfcf3332b3f77c71839cb335958186060560623fffffffff83f00000000000000000707c00079f8780001fe1cc
  | 2, 14 => 0xffff000000000fffffffc00001fffe39ff335fffff800078003ff003fffe0630bffff0f0fffff80000e70ccd6160619999599a803f000e1998cafff3ffc3f3315c7e039cbfc1f9ff97f8067febf8e33ff97fff2b332ffffafffd0e00718d00000199a000006655
  | 2, 15 => 0xe38c1ce599acafffffffff3355fffe3fcf3f79c0000000000003fe30739666b280000000000007ff87fffff07e7ffffe019ffffe38c1ce599aca0003fffc000000001fe03ffe00000787807ffc00fc00007f83f3fffff00cffff81c00e00ccd6466019999199aa
  | 3, 0 => 0xfc0ffffe01f03000c003c003e1c00039cb0318599960605666ab8e30739666b28000cccc0ccd071fe0e72ffd7f7fe5ffffdffaf0000fffffffff0003fffc3ffffc00039cb3340199966660666a870038c69810c4ccd30305332a80007ffc00000787800001fffc
  | 3, 1 => 0x1c0000000cc00000033355ffffffcbfff95fffffffffffebf03ffff807c0c03f0000000f87e007fff000007f8000001ffff03f00000000fcff0000033fc1fffffffffffffe000000007ffc3fffc0387fe3fbffffffffffc780000e00ccd0066659999599aa
  | 3, 2 => 0xfffc0003c001ffffe3e0c3c6181e0078000780f8ff07397febfbffffffffffff80007f80ffff98001ffffffff00000e300665000000cccc0cca007e03803ff5f9fe07fffe7febffffc03ffffffffff0000f0007fe07ff8f00380801e007e20070
  | 3, 3 => 0x1c00e31a00000000000000000038e7c600cca006669999a99943800073900000000000000000000000000000007ff800001fe0fffff1ce5ffafecccb3332b3355ff1839ff33595fffe6665666bff003fff800003fff00000ffff8000707cf0e79ffffe1e1fffff
  | 3, 4 => 0xe0f9e1cf3f0f3fffffc399fffffffffffffffffffffe66a80003800787000000ffff0000071c60e72ccd650001999940000e0001ce400000000000003334007e1c1f3ff9ffffe7ff87fff3c71cf8c69994d40003333033287fff8e72ccd657fff9999f99aa
  | 3, 5 => 0xff01fffff0003fffc3ffe1fffe39cb33595fe07f8066602800038c000000000000000332800000070c0c617879e1e1fe1ccfc0ffffe0000000fc03fcc03e1f801fffc0380601f80781807c0000003800000303000000c0c400000070f0e79e061e1e1f8188
  | 3, 6 => 0xe0f9e1cf3f0f3ffffffff9c71839cb33595fffe6667e66bc0ffc0387fffff030fffffc0c47fff8ff3cfde766659999599aa0000e0f9e1cf3f0f3c3c3fc399c7f839cbff5fdff9000007febf8ffc7397ffffc00000000000000007ffffffff800000001ffff
  | 3, 7 => 0xffffe30066500ffffffffccca1ff1839cb33595fffffffd666a87fc38c6ff83f3fcdff00cff2f8e39f18d3329a800000000000003f000e1ff8fefff3ffc3fff1ff801ffffffffffff800007fffc0003fff80000000000000ffff8e01f18d00280807e01fe601f0
  | 3, 8 => 0x3ff0001fffff0003ffffc0001fffe0003fffffffffffff800000ffc000000000000fffff00000000707ff0e7ff879e1e1fe1cfff8cffff99acaffff3332bfffffffe39ff335fe0000000000003f003fc0000003fff00000ffffffff8e7fccd7ffffffffffffff
  | 3, 9 => 0xffff1ce599acaffcbff33b3355f80039c80000199900000666a80003fffffffffc3cf0f0fffff81ff80000f18600001e1e00000e0001ce400000cccbfffc33355c71839cb335959997fffd7ffebf03f8ff80140c03f0033300280000718d3329a999a6666a6655
  | 3, 10 => 0xffff1ce5ffafeff03fc033fc1e00000003c01e1fe0000007f83f8e3073900032b3320000accd501c00e72ccd6566019801199aa0000e3f9e7df3f0f3cfcffcfb9f801fffc00001fff800007f83c0003fc07f8000000ffff0fff87fff8e72ccd657ffffffffffff
  | 3, 11 => 0xe38f1ce599fcbcccb33fef3355fffe39fc001fffff80007e66bc00007007f8000000ff000ffd000007ffc000007ff800001ffffe38c1ce599acafcfbf3f3ff3dc0001c003ff8000007fff87ff03f000739666803fffffff0ccd57fff8e7fffffffffffffff99af
  | 3, 12 => 0xe38c000000000fcfbffffc0001c7f839cbff5fc0007fe607fe838e30739666b2bfffccccafffff1fe0e72ffd7f7f81fe019fe0f0000e30000500000000cc000a1c7183fcf3f79d9996666567eeff003fff800003fff00000f0e67fffffff000007fffffffe0000
  | 3, 13 => 0xe38c1ce599acacc033002330140001ffc3fff85e1e7fffffffe38e30739666b2b332ccccaccd57fff8070c0c617fffffffe000000001c0199a000003fffc3ffe00000000000001ffffffffffffc00000000000003c30f0f00f19f1c00e72cc06466659801199aa
  | 3, 14 => 0x3ffff01fffff0003fffffffe000000003ffe000007fff800003fffc7397f83f3ffffffffffd781f80000ff07e7fffffffffe0f00000001818000003030030301c00039c800001ffffffffffffc71cf8c69994d4c0c3030530227fff8000000007879ffffe0000
  | 3, 15 => 0xff01fff00000333303ffe00000000000000000000007fffc000383e7873cc00000000f0e67fff8e72ccd6567e79f9f599aae38c1ce599acaccc8000280015f801fffc00001fff800007ffc0000383e7873cfffff0f0ff0e7f1c60e7eccd7dfe7d9999f99ae
  | 4, 0 => 0xfc00fffe01f0000fc03fc003e1f81ffffc03e06000007f8007c00000700666800000cccc0000001ff8000fffff8001fffe00000e38c1ce599acacccbfffff33540000380000000000000007fe83f00073900000000000000000070007ff200000666400001fffa
  | 4, 1 => 0xe000000000003fffc3c381fffe39cb33595e1e78787e062070038c680000000d0000000280e39f18d00000199a6666a6655ffff00fe000fffffc0003ffffe00003803334000000000066683fe30739666b2bfff00000000071ff8e72ccd7fe6659999f99aa
  | 4, 2 => 0x3f00001fe0fcff03fc033fc1e3fe7c637fcbfbfe07f8067f83f8ff0739666b2bff2ffffeccd57fff8f830f1860786000001e33fc00000000000fffc00003fc1e00003803334000000000066683fffc000000003fffcccca00007fffff80000007fffffffffff0
  | 4, 3 => 0x1ce5ffafe000000003ff5ff801fe0000001fff800007ffc38e30739666b280000000000007fff8f830f18600001e1e01e3003f01c01ffafc000000000000007e001c3ff1fc00000000000000fc00007ffff0000ffffc00007fff8f830f1860786000001e33
  | 4, 4 => 0xffff1ce5ffffffffffffff335400003803334000006666066680000383e7873cfc30f0c0ef0c671fe0e72ffd7f7ffdfff9fffafffff000000000fffc0003c0001ffffffffffffe0007fff800003fffc739666b28000ffff0ccd07ff80e72ff07e7ffffe019ffaf
  | 4, 5 => 0xfffffffffffffcccb3332b3355f801fffffffe60000000000003ffff83ff873ffffff0f0ff0e7ffff807c00079fffe0001e000cfc00fffe00000ffffffffffffe0000000000001fff800007fffffe30739666b2bfffccccaffd7fe007fff000007ffffffe1ffff
  | 4, 6 => 0xfc00fffe00000fffc0003ffffe000039c3ff5e5e187fe677feb3fe3c73fe66b2f33fccccbccd501f80000ff07e7ffffe01ffe0f03ff0001fe0ffff03fc03ffc1ffffe01fc001fffffffffffffffffff83e7873cc00000000000000007f80fff800000000000000
  | 4, 7 => 0xe38cfcfdf9efbfcfbf3f3ff3ddfffe39cb33595f9f7e7e7e66abf003fff800003fff00000fffffe00707c000007ffe00001ffcffc00fffe00000ccc800003fff40000380333400000000000000000000007f83f3fc000000ff0781f80000ff07e7f87fe1f9fe3f
  | 4, 8 => 0xe000ffe400000ffc800003fffe07e0000000001fe07fffe000038e3003960632b332c0c0ac0c501f80000ff07e7f9bfe67bfe5f0000000000000ff03fc033fc1fc00039c80000001900000006800fc00007ffffffc0ff00cff07fe00707c000007ffe00001e1cc
  | 4, 9 => 0xff01fff000003fffc3c381f80039fc00001fff80000666bc0fc3fc07ffff00000000000007e007fff0000000000000000000000fffffffff000000003ffe1c7fe39cbfffff99966665666abfffc7c0078c003c30f0f00f187fffff80ffffe0000000000000
  | 4, 10 => 0xfc001ce5818c2ffffc3c3f3355c7f839cb33595fff7ffe7e66abf03ffff807c0c03c00f0300e07fff8000000007ffffe018000000001f019fb0000033f3c33f60000039cb335940000000000003fffc0000000003c30f0f000007fff8003000060786000000003
  | 4, 11 => 0xfc001c0199a00ffff3330333400001c1f000001ffe000007ff3c0003fc0000000000ffff0000001f80000000007ff9ffffe00000000e31a665350000000000001f81ffffc03e0601f80001807c3f003ffffffc00000ffff0fff801f80e72ffd7f7f81fe019ffaf
  | 4, 12 => 0xe000000ffc000003ff1e0001fff3c39e7e1e78787ffff3ffc0739660323fffff00cccd501ff8000ff07e7f81ffffffe0ffc0ffffe00003fffc0000fffffc7183fcb3f79599967e7d67eeb8ff07397febfbc30f0c0ef0c67fc60e72ccd657ffff9f9f99aa
  | 4, 13 => 0xe318665313030cccd4cca838e7c634cca6a660198021981400038c680000000000000332affff8070f0c797ffffffffe18c03ff0000000ff00000003c0001ffffffffffffe000000007fffc0003ffffffffc00000000000071ff8e72ccd656665fffff99aa
  | 4, 14 => 0xe0f9e1cf3f0ffc3fffc3f9ffffffffffffffff800078003ffffc03f8003fc00000000000070060e7200d01000000000000003f0000000000fff3ffc3c00000001c1f3c39e7e7ef9f9ff9f778e307397e7bef332fcfcfccd57ffff18d000007fffffffe6655
  | 4, 15 => 0xffff000000000ffffc3c3c00000001fe03ffe01ffffffffffffc0000000000000000ffff0fff801f80e00ccd647f81ffff999aa0000ff01fff000003fffffffe00001c1f3c39e60007878780003fffc000000003ffffffff000780007f80fff800001fe001fff0
  | 5, 0 => 0xff01fff000003fffc3fffe000039cb3359581860605666abffffffffffffffc0ff00cff07ffff8000000006665ffff4000003f00001fe0fc000000003fc1e0001c1f3c39e7e1e00007800338ff07007fe803ff2ffcceffd001f80000ff07e0001fffe00000
  | 5, 1 => 0xe0f9e1cf3f0f3c3c3fc39800e7c634cca6a0001999a99957fe30000000003fffcccca000071c60e72ccd6567e79f9f59fbbffffff01fff00ffffffffc000007e1c603fcbf9fe07f99e7f97ffffff3f7e7beffffffffffcf70000707cffe79f879fffffffcc
  | 5, 2 => 0xe0001ce599acaccc80000333540001c1f3c39e6000000007873000038c69994d400000000ffff8000718dfffff8000000006655ffff000000000ff03ffff0000007e001c3ff1fdfe07f8067f83f8e307397fffff332ccccaccd57fc60e72ccd6566659999599aa
  | 5, 3 => 0xffff1ce400000ccc800003335438e7c634cca6a6669999a80003fffc7397febfbffffffffff078e39f18d3329a999a0000a6655e0001ce5ffa00ffcbff303ff5fffffc63400a03ffffffff801400fc00007f83f3c3cf0f0f00007fff8000ff07e0000000000000
  | 5, 4 => 0xe0f9ffffff0f3c3c3fc399ffffc1f3ff9fe0000000000003fffc739e66b3b3f3ccccaccd581f80000ff07e7f81fe019fe0f0000000000000000000003fc00000039c80000000000000666abf003fff800003c3c00000fffe01f80000ff07e7f81fe019ffff
  | 5, 5 => 0x3f00001fe0fcff0000030001fffffffffffe00000000000000380007397863cbff2f0c0effd78e39f00c30218999a6666a6044e38c1ce599acacccb3332b33540001c63400a020000000000143fffc03f8003fffff000000007f1ff8e72ffffffffffffffffff
  | 5, 6 => 0xff01fff000003fffc3ffe007e1c637fcbfbfe07f8067f97ffffc03f800003fff0000f0007fffff18d3329affffffffe0000fc00fffffff00fffc00003fffe0000380000001fe0000007febc0fc38067f93f7fccff30dff2781f87ffcfffff8000000000000
  | 5, 7 => 0xe38c1ce599acacccb3332bfffe38e1c634cc06866699802199540fc00007f83f3fc0fffffff0781c60e00ccd6500019999599a0ffffe001e1c00fffffffffc38000e1c030cc86a6661998299917fffc7c1878c303c30f0f000007fffff80fff800001fffe1fff0
  | 5, 8 => 0xffff00fffffff00ffffffc0001c7e039cbfc1f80000000000000000003f8003fc000000000007ffc78ff3ccde56667999f599ba03ff0001fffffffffffffc001e00003e0c3c61800000000078cc0003fc0787000000ffff0fff800000000000007879e1e1fe1cc
  | 5, 9 => 0x3ff0001fffff0003ffffc0001fffe01fc001fffff80007800000fc00007f83f000000000000001f80000ff07e0001fe0180000e3fcffe5ffffeffcbffffbfffe07e00003fc1f9ffe7ff87fff3c0000000000000000fffff000071c60e72ccd65667f99ff799fa
  | 5, 10 => 0x1c01ffa000003fc003fc000001fe0fffe180007fff87ffcffff07397febfbfffffcceffd780007f80fff800001fffe1fe00e38c1ce599aca0000000033355fffe01fc001ffffffffff8003c0000739666b28000cccc0ccd57ffffffff0e798000000000000
  | 5, 11 => 0xe0001ce400000cccb3332b33540001ffffffffffff80007ffffc7fff8c6fffffc00dfffff00287ffff00c30218ffffffffe604403ff0001fffffffffffffffffe0000000000001ffffffffffffff033fff80680803f00cc200f801f80000ffe7fff81ffe1ffe0f
  | 5, 12 => 0x1fffff000000000000038e7c634cca6a666800001995470038c6999400ccd33330332afffffffffffffffe5ff99dffaffffffffffffff0000000000001fffe3803ff5f9ffffffffffebf8e3073fe66bff332ccccaccd780007f80fff80000000001fff0
  | 5, 13 => 0xe38cffe599acacccb3332bfff5fffe01c30318581860605606200ffc0007f8ff3fc0ff0fcff07fffffffffffff8001ffffe000003ff0001fffff0000000000001fffe000000001ffffffffffffc0000000000003ffffffff000071ff8e72cfde766659f9f599aa
  | 5, 14 => 0xfffe01f0300000000003e000000000000006669999a99957f003fffffffcfffffffffffff81f8707cffe7fff81fe019fe0fffffffffffffff0f3c3c3c000007e1fff3fffffffe7ffffffffff003fff800003c3c00000f0e67e007ffff0e79fffe00001ffff
  | 5, 15 => 0xffffffffffffffcfbf3f3ff3ddf801c1f3c39e7ffff8787f8733f003ffff873cfc3cf0f0ff0e67ffff07cf0e79f879e1e1fe1cce38cfffffffffcccb3332bfffff81e01fc0000601f80001800038e33ff97fff280000000000007fff807fff07ffffffe01ffe0f
  | 6, 0 => 0xff01fff000003333033340001e000003e06000007f980000000000000000003f00ff300f801f8707cff07e7ff9fe019ffcfffffe0f9e1cf3ffffffffc0001ff19fffffff95fffffffd7fffc0003fc00000000000000000007ffffffffffffffff99995ffff
  | 6, 1 => 0xffff0001fe0fcff03fc033fc1fff19ffff335940000000000003ffffffe7fffcffffffffffffe7e007fff000007f8000001fe0fffffff01ffffcffffffffffffff8003e0c000001e180000078cf8e33fff7fffeff3efffffffff7e007ffff0e798000000000000
  | 6, 2 => 0xffff000000000ff03fc0300001ffffffffc39e7ffffffffffffff03c7c1800c00003000f0001800007f80ff0000001fe001fff0fffffffffffffffffffffffc1fffffffffffffffffffffffffc0000000000000000000000000001f87f80ff07e7f81fe019ffff
  | 6, 3 => 0xfc00000000000ffffc3c3c0001fffffffffffffffe7ff87fff3c71cc0068000d4ccd000050002ffff8000000007879e1e1e0000fffffffffffffcccbfffebfff5fffffffffffffe1e0000078733ffc3ffffff3ffffffff0fffff80007f80fff800001e1e01e1c0
  | 6, 4 => 0xfff0ffffffffcffffffff3fffe0001fff3ffe01e1e7fff87fff3fffffffffffffc3cffffffffe7ffffffffff807ffffffffffff00730000665350000cccd40001ffe0000000001fffff80600003fffffffffffffffff0f0fffff80007f80ccd00000199981fff0
  | 6, 5 => 0xfc00fffe00000ccc8000033355f801fe03ffe01fffffff87ffc00fc3fc07ffff3fc0ff00cff07fe007fff000007fffe1e1ffffffc00000000000000000000000007e1ffffffffffe07f8067ffffffffffffffffc000f0f00f0e000000f800f18000001e1e01e30
  | 6, 6 => 0xe38cffe5fffcacccb3332b3355ffffffffffffffe07fffe7fffff000000000003fffffff000007fffffffffffffffffffffffffff8cfffff9efbfffff3f3ffffff801ffffc3801ffff87807fffc0003fc07ffc00000ff000ff007fffffffffffffffffe019ffff
  | 6, 7 => 0xfffffffffe0fcfffffffffffffffe1fffffc1f9fe07f8067f83fffc00007f83f3fffff00cff07fff87fffff07e000000000000000000000000000000000000001ffffc1f000001fffffffff8733ffff83e7ff3ffffffffffffe781f8707cffe7f8000000000000
  | 6, 8 => 0xff8cffff99acacccb3332b3355ffffffffffffffffffffff87300003fc0787000000f0f00fff87fffffffffffffffffffe1ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2495a4d1c1ca3f0f3c3c3f4381b481fedd550b9febaaaa87fffe44aad90757c01557ffff0d5f8124ac048a0a51f879e1e1ea0c0fe40fffeaa85cfffd55543ffff22552402aae00aabffff82abc1bb57b7ffaf3ffffcf5f0fffe7fffffffffffffd5515555f550f
  | 0, 1 => 0xffff9291557a3ffffffffd55e12255fe83ffe00aabffff87ffc12fc124bff83f3fc0ff00cff07924ad278e0e71f879e1e1fa1c8fe40fffeaa85caaa000002aa1fffff2522aaf47ffffffffaabc0925793e7873cfc3cf0f0ff0e6252024975502e7f80aa001fe0f
  | 0, 2 => 0xffff9291557a3aaa2aaabc000122557c83bbe00aabffff86efc2d6fe4a4555e8fd7ffffff55787fffdf68eefd1d5515555f11006ed549be2a0ffaaa00003ca81e0000000000000aabaaaa82abc12fc124bff83f2a80aa00caa07edfd6d97ffbfe7fafffff9feff
  | 0, 3 => 0x912abe41ddf00555ffffc377e0d7e8dbdfff1fdff87fe077fe3c925793478728fc3cf0f0ff0e000df8000aabd180015555e0000fe40fffeaa85cfffd55543fffe492b49e3839c7e1e78787e8722d03edb4007c0c03f00ff300f87f207fff5542e7ffeaaaa1ffff
  | 0, 4 => 0xb5bfb6d1d5fa3f5fffffff57e0ddaadbfd551ff55400007d543c925693470728f838e0e0fc0c0124af268f0e51f879e1e1fe1c09000ff40aa800555d55543ffe0410849c303185818606056062244aaf90777c01557ffff0ddf86dfd7fb7ffffe7fafffff9ffff
  | 0, 5 => 0xebfc7defffafeffcbff33bff5e0000dadd550b8aabaaaa87ffff8e30f39666b2b332ccccaccd5124ad278e0e71f071c1c1f81884bf06d6fff8fcff43ff033ff1ffffffffffffff55455557d543ff9024a4000003fff5555055787ffffffffffffd5515555f550f
  | 0, 6 => 0x2495e4d1e1ca3f0f3c3c3fc381c71879cb33595110444454442bfffefb4777e8fffffffffddf848957fa0fff802aaffffe1fff0ffffffffffffffaf3ebebfeb9e492bc9f3c39e741450507d043244abfd07ffc01557ffff0fff8000036b75542e000000001550f
  | 0, 7 => 0x9000be4088800555d5554377e1fffffffffffffffffffffffffc925793e7873cfc3cf0f0ff0e67ffffffffffffd5515555f550f0000e441e1c005053c3c03c381021078833340088966660666812903911f87031694f0f00f0e1ff205f68444007ffeaaaa1bbf0
  | 0, 8 => 0xffffbef5ddfebfffffffff77f5b481fedd550b9febaaaa87fffdafd1b7bffe3fbff0ffc0effc7b7fae4dfffa7ffff9ffe1ffecfffff9291557a3ffffffffd55e0492b49e3839c7e1e78787e8723ffff6efffdfffffffffffff7fffb57ffffffae7ffffffe1ffff
  | 0, 9 => 0xffffffffffffffffffffffffff2255fe83ffe00000555505540244abd907d7c01557ffff0f5f8000036b75542e000000001550fdb6a1b061e30c0f0c3c3c03c66492b49e3839c7e1e78787e8720000104b888170000000002207edb52d871f18e07861e1e05e37
  | 0, 10 => 0xfffffffffffffaaa2aaabeaa1e97e0925ffc1f9fe07f8067f83c925493e6063ce8288080f80867f207fff5542e7ffeaaaa1fffffe40bef488848fffd5554377f4ddaa837c441ff554000079103dbb5402f8003feaa80000f0007924ad278e0e71d0514141f0108
  | 0, 11 => 0x4bf0492ffe0fcff03fc033fc1e97e0925ffc1f9febffaae7fbffa901f7baaa173ff755550ffffffffdf7aeeff5fffffffffbbfa912a922f5575c555ffffc155fe97e0925ffc1f9fe07f8067f83ffffffffffffffffffffffffff924ad278e0e71faffebebfabf8
  | 0, 12 => 0x912aff41fff00555ffffc3ffe097e0925ffc1f9f407d0067d03e44abfd07ffc01557ffff0fff871c61e60ccd4166659999599a0db6a1b061e30c5f5d7d7c17de76b7f6de3abfc7ebffffffeafe3f903fffaaa173fff55550ffff924ad278e0e71faffebebfabf8
  | 0, 13 => 0xfe40fffeaa85cfffd55543fffffed5ffffffeb9fffffff87fffc925793e7873cfc3cf0f0ff0e65adfff7cfeff9faffffffffbfc0000a441c1c005053c3c03438097e0925ffc1f9fe07f8067f83ffffefbd777faeaa8aaaaf8885124ad278e0e71f879e1e1fa1c8
  | 0, 14 => 0x80003c40888004449111033341fffffffffffff55455557d543ed6ffffe7fffcfd7fffffffffe124af27cf0e79f879e1e1fe1ccffffb6f1d5fe3fffffffff57f1c71879cb3359599966665666a9290124baa8173fd755550ff7ff1001e724442466648888199aa
  | 0, 15 => 0xffffbef5ddfebfffffffff77f522556c83abe00aabffff86afc1bb5506f8883feaa80000f2207b76aa0df1107fd5500001e440f4bff492fff7ffff03feabffc1f6b7fedf3ebfe7ebfffffffaff3f903fffaaa173fff55550ffff924a927cc0c79f0718181f818c
  | 1, 0 => 0xb5bffff9ffff3a0a2aaabeaa18492bc9f3c39e7ebffafaffaff3f903fffaaa173fff55550fffff5fe3ef7ffd7f55415511d550f4ad0492fea0fcff03d4033fc1e492b49e3839c7e1e78787e8720925793478728fc3cf0f0ff0e06db50d830f1860500141401403
  | 1, 1 => 0x912adb01ff700555ffffc3fde197f0fadfff5f9fe97fe667febe44abf907f7c01557ffff0fdf86db56d833f3860f8e7e7e07e73cbf87d6fffafcff4bff333ff5ff481ffdd550b9ffbaaaa87fffff903fffaaa172aa800000aa87c8957fa5fff8a2aaffffe1fff5
  | 1, 2 => 0x4a406d6eaa85c0a0000002aa1fc40079c911091bbbaaaa86efeb6903fdbaaa173fd755550ffffdadffb7cfaff9d0515555f410c912abe41ddf00555ffffc377e0ddaa0168001d7554000078002bffffff47ffe8ffffffffffff8376ae4dff5a7ffff9ebe1ffecf
  | 1, 3 => 0x2495e4f9e1cf3f0f3c3c3fc398492bc9a3c394741450507d0400925793e7873ce828a0a0fa08648957fa0fff802aaffffe1fff01c73c31a665353334cccd4ccaa97e0dadfff1f9d48756067563dbb5493fe063ffab8c0c0fc0c7924a805c00079d0500001e000c
  | 1, 4 => 0xfffff6f9f5ff3fffffffffd7f9ffffffa3fff4755455557d540244aaf90777c01557ffff0ddf825f82497ff07e7d01f4019f40fffccbef599acaffff7776b77f4ddaa017c001fffffaaaafaabfffffefbd777fafffffffffddfd75203ef75542e7fe4aa881ffaf
  | 1, 5 => 0x6d6eaa85c555d55543fffffc817de911091fffaaaa86efe92d8124bff8173fc0ff000ff07924af27cf0e79f851e141fe10c4bf0492ffe0fcee03b8033b81eddaa137c141ff554000078503d2f0124bee8373fc0dd008ff07ff207fff5542e7ffeaaaa1ffff
  | 1, 6 => 0xffffbed1ddfa3eeebbbbbf33412255ec83ebe00aabffff87afc3f902dbc202103fff55550d5fc48957fa0fff802aaffffe1fff04bf0492ffe0fcff03fc033fc1fb6d4b61c7c638140050501501c06fd042dddedc000aaaaf2202ff207fff5542e7ffeaaaa1ffff
  | 1, 7 => 0xda40db2eaa05cff5d55543fdfe9480925d540b9540000005503c06fdb5bfffffc000aaaafaa87a5f876b7ffe7e7fa9ffe19ffcfffffffffffffffffffffffffffffff7debbbfd7ddd77777e66aa44abfd07ffc01557ffff0fff8124af27cf0e79f879e1e1fe1cc
  | 1, 8 => 0x912aff41fff00555ffffc3ffe0492bc9f3c39e7e1e78787f87338800f39222122220000008885124a927cc0c79d0510101f010c208424c181882c0c30302b03004128c9d3c31e5e1878607786338800f3922212333244440ccd51295727c5a5a87878b4b41e1cc
  | 1, 9 => 0x555d5554155e12255fe83ffe00aabffff87ffc244aaf90777c01557ffff0ddf825f82497ff07e7f81fe019fe0f0000490e2a01c000000000a80e492bc9f3c39e7c1c70707f0630925493e2023cf8384040fc0c625f82497ff07e550154019540f
  | 1, 10 => 0xffffffffffffffffffffffffffb6d5b65ffeeb9febffff87fbfff9024a4000003fff55550557871c61e72ccd65444111115110a4bf0492ffe0fcff03fc033fc1f2255fe83ffe00aabffff87ffc2d6fe4a4555e8fd7ffffff5578124af278f0e71f879e1e1fe1c8
  | 1, 11 => 0x4bff492fff7ffaa02aaabea81f0250fa83ff400aa97fe607fe83cebafb9777f2b777ffffaddfd50c61a70c8d6162659999589a80120ed41ffc005553ffc03ff809480925d540b9fe02a8007f83f6da86cb878d703c30f0f00f1f924ab27cf0c79f871e181fe18c
  | 1, 12 => 0xe38c34e191ac2cccb3332b1350492bc9f3c39e741450507d0433f903fffaaa173fff55550ffffffffdf7aeeff5fffffffffbbfab5bff6f9f5ff3f5fffffffd7f9ffffffffffffffffffffffffff6febfdbfffff3fd7ffffcffff809036a0ffc002aa1ff801ff80
  | 1, 13 => 0x1bf0001557a3555fffffd55e0492bc9f3c39e74b5d2d2fd2cf0000104288805155755550777afffffffffffffd5515555f550f01bf0001557a30002aaabc0001b6d43408386101e187878068c8925793478728fc3cf0f0ff0e048957fa0fff802aaffffe1fff0
  | 1, 14 => 0xb5bfbef1ddfe3f5fffffff77f0037e0002aaf46000555578000006fdb5bfffffc000aaaafaa8780000000000002aaeaaaa0aaf0ff6afffffff5caaa2aaa82aa1f2255fe83ffe000005555055403fffedbc757f8eaa8aaaaf808431c21672ccc65666199815998a
  | 1, 15 => 0x912abe41ddf00555ffffc377e1681f6da003e060140055180403fffefbd777faeaa8aaaaf888537b5005faabae555155540000f2495e4f9e1cf3f0f3c3c3fc399ffff2522aaf47ffffffffaabc09256265d2d2bfc3cf0f0f5a6190421270c0c616aefabab5abf8
  | 2, 0 => 0x4ad0492fea0fcff03d4033fc1fffff2522aaf475545555780002c6badb8757f0b577ffffad5fc5a005b6800400007e00aa001f0b5bff6d1f5fa3f5fffffffd7e1e75d2502aaf05bbbffffd2abc0925493c60638f838c0c0fc0c4124af27cf0e79f879e1e1fe1cc
  | 2, 1 => 0xe440a0800505141403c381c71879cb3359599966665666a9bb55b742aa28eaa80000faa80484affa055451aaaeaaabffff0208424e1818c280820202a0211c71879cb3359599966665666a92d8124bff8173fc0ff000ff07fbdfdf7aeeff5fefffffffbbfa
  | 2, 2 => 0x2495a4f1c1ce3f0f3c3c3f4391ffffffa3fff47fffffffffffc1bb5402f8003feaa80000f0007ffffffffffffffffffffffffff912abe41ddf000002aaa8222016b7fffa3fff47ebfffffffffc3fffe4a4555e8fbbaeeeef4450124a927cc0c79f0718181f818c
  | 2, 3 => 0x2495e5fbe3cf7f0f3c3c3fcb9a492b49f3839e7e1e78787e8733fb57ffffaf3ffffff5f5fffff9200727c504287878a0a01e1cc912aff41fff00555ffffc3ffe1b7f5b65ffeff9540555565503c06fc000555e8d557fffff557879005f72444246eeeaaaa1bbfa
  | 2, 4 => 0xe3bf3ce5ddfebcccbbbbbf3355fdabfffd551fffffaaaafffffdb90002f800172aa8000000007f3cede7aecf75fe7df9f9fb9ea1403821000501003400cc400a1dffafbffff5ffffd7fe67ffebd2fc124bff83f3fd7ff55cff7ffffffffffffffd5515555f550f
  | 2, 5 => 0xffffffffffffffffffffffffffd7f82102aa545ff97fe672aa82d03edb4007c0c03a00ee300d048955f20eef802225dddc199a0b5bffff9ffff3f5ffffffffff820458600cca0000011110110020420f10666801112cccc0ccd075ffbef7fffffffe5ffddfffaf
  | 2, 6 => 0x411c018604313030c0c14c089d7f8e9d3eb5e5ff97fe677aeb36da86c1878c303820e0e00e11ffffdf7feeffffffffffffbbffefdd3cff99affeeeb3333f335ff7dc7fcf3f79d9f9e7e7d67eec00010400880000000000022007fffffffffffffd79f5f5ff5cf
  | 2, 7 => 0xfffcbef5ddaeaffffff77b77f44b7fc9f3ebfe7e1e7d7d7f87320420f10666801557dddd0ddf87fffffffffffffff5ffddfffafffff9291557a3ffffffffd55e1ffffb77ffefffffffffffffbffcebbff97fff2b777ffffafffd7ffe7fffffd7f7fffffbbdffff
  | 2, 8 => 0x2495e4f9e1cf3f0f3c3c3fc399c77e79cbbbfd711055557c4428000104288805000000000220290c61270c8d6160619191581882495e4f9e1cf3f5ffd7d7fd7f8410849c30318589962625626a36da86c1878c303c30f0f00f19ffffc94baabd7ffffffffeaaf3
  | 2, 9 => 0x4bf3492ffe5fdff03fc8b7fc1fd7f8fbdfff5fdff97fe677febfe900ff9a2a1333f345450cfddffffffffffffffffffffffffff00006d68aa850000000002aa1830e58614cca686629999a19955fb5e0af8017feaad0033f002f8000163244424000000001110a
  | 2, 10 => 0xeffdfdffffefffffbfff3fffdf6b7ffff3fffe7e1e7d7d7fd7312ffd24bffdffffc0ffaafff07fffffffffffffd5515555f550fffffffffffffffffffffffffffc71879cb33595bbbeeeed6efebfb12dbc60630bfffd5d5ad5fc25fd2497ffbfe7f81ff559fe0f
  | 2, 11 => 0x140f821001703003402ecc00a04b7fc9f3ebfe7e1e7d7d7f8730025400050528c000a0a0f000040df9e20eefd1a225ddddf99a06ed500be000ffaaa00003c001f681f6da003e0601f807f9807c38eb8f39777f2b332eeeeaccd540943ea0ffd000001551015500
  | 2, 12 => 0xffffbef5ddfebfffffffff77f4dffe017eaafff554555578003c500e08400140400800221000040951e20eef802225dddc199a08108344191a00444b333031341ffffffffffffffffffffffffffaff1f7bffebfbff2ffcceffd7ffffc948aabd1ffffffffeaaf0
  | 2, 13 => 0x4bf0ed6fffcfcff53ffc33ff9fd480fbdd550b9ff02a8007fc3c500e08400140555f55771557877ee9e7fccd7ff7759999f99affbcc3fe79bacecfcf3736b3f77c71879cb33595918646456462bffffffffffffeaa8aaaafaa87924af27c50479f878a0a1fe1cc
  | 2, 14 => 0xffff9291557a3ffffffffd55e1dfba79ff335ff55444447c443ffb57ffffaf3ffffff5f5fffffd0c61e70ccd6162659999599a86ff5acf5ddcebfff3ffc3f7795d7e0fbdffd1f9ff97fa267febfcebbff97fff2b777ffffafffd0e20618d1100a199a222206655
  | 2, 15 => 0xe38c3ce599acadddf7776b77f5f7dc7fcf3f79d150454554542fff32fbd666b2aaa88888a88857ff87fffff47e7ffffeab9fffff3aebee5ddfcadddffffeb77f52255fe83ffe00aabffff87ffc12fc124bff83f3fd7ff55cff7fe1c41e32ccd6466259999199aa
  | 3, 0 => 0x900a364000b00000c003c00261c50879cb1319599962625666ab8e30f39666b2b332ccccaccd57dff7ff7fffff7fefffffdffff912aff6ffff5c555ffffc3ffffc61079cb3349199966660666a871470c69890d4ccd31315332ada007ffc554287afeaaaa1fffc
  | 3, 1 => 0xc2003c6488848cc49111033355ffffffebfffd7fffffffffffead03edb4007c0c03f00ff300f87f207fff5542e7ffeaaaa1ffff4ad0492eaa0fcff0154033fc1ffffffffffffffffffffffffffffffffffffffffffffffffffffc0841e20ccd0022259998199a0
  | 3, 2 => 0x1b6d4360c3c6181e0078500780faff1f7bffebfbff7ffddeffffc8dfffa0fffd1aaafffffffff01022c300665001114cccc0cca1b7f5fedfffff9febffffe7fffdbb5402f8003feaa80000f0007ca05c90800380801e007e20070
  | 3, 3 => 0x1c40c31a22014222000000880a38e78620cca426669999a99943a901f7baaa172aa000000aa87b72064df5502e7ff8aaa01fecffffffffffffffeeebbbbbfbb5fdf9879ff335bdddd66665666bffdabffffffd73fffffff0ffff924af27cf0e79faffebebfebfc
  | 3, 4 => 0x2495e4f9e1cf3f0f3c3c3fc399fffffffffffffffffffffffffe44abd907d7c01557ffff0f5f871c61e72ccd65444111115110ae2003ce488848ccc9111033354dfebdbffff9ffffe7ff87fff3c71cf0c69994d4ccd33335332af7ee9e7accd75f7759999f99aa
  | 3, 5 => 0x912aff41fff00555ffffc3ffe1ffff7debbbfd7ff47fd57eec2840030c008800044511110332810421270c0c616869a1a15a1c8b40fb6d001f0300fc03fcc03e1680b6da00380601f807a9807c0800093820210303040400c0c4104a9270e0e71e061c1c1f8188
  | 3, 6 => 0x2495e4f9e1cf3f5ffd7d7fd7f9c71879cb3359599966665666a886fc938757f8f030eaeafc0c47df71ff3cfde767659d9d59dabb5bff6f9f5ff3f0f3ebebfc399d7f8fbdfff5fdff97fe677febf8efcf39777fae220aaaaf8885000036b75542e000000001550f
  | 3, 7 => 0xffffd391777a3ffffffffddde1ffdd7debbbf95fffffffd6efe97fc32cfff83f3fcdff11cff2f8e39e18d3329a91104444a44056ff5edffffcfffff3ffc3fff9ffc81fffd550b9fffaaaa87fffc0001b5baaa17000000000aa878a01c10800280803e00ee200f0
  | 3, 8 => 0x4bff492fff7ffaa02aaabea81fffff2522aaf47ffffffffaabc006fc000555e8c000aaaaf0000124af27ff0e7ff879e1e1fe1cfffccffffbbadeffff7776bffffdfba79ff335ff55444447c443ff903fffaaa173fff55550fffff7ee9e7fccd7fffffbbbbfbbff
  | 3, 9 => 0xffffbef5ddfebffebffbbf7755fc817de911091ddd22220666a89257b7ffaf3ffc3cf0f0ffae7809500000a1800000141400000f32abee5ddf48dddffffc377f5c71879cb33595bbbeeeed6efe8d01e0a400140c02d003330028000020851100a088a222206655
  | 3, 10 => 0xfffffffffffffffa3feabffe1e95a0925fd41f9fe07a8067f83f8a10f3922232b3324444accd521c01632cc464660198011990a34b7e7f9e7df3f1f7cfcffcfb9fc81fffd550b9fffaaaa87fffe44abfd07ffc01557ffff0fff87fffdf7aeeff5fffffffffbbfa
  | 3, 11 => 0xe38f3ce599fcbcccb33baf3355ddaa79fd111ffddd22227e66be0481f507fa001552ff440ffd07f207fff5542e7ffeaaaa1ffffe38c3ce599acadcdb7372b73d52255fe83ffe00aabffff87ffc3fdaafbd777d23fffffff0ddfd77ff9e7feeffff775ddddf99af
  | 3, 12 => 0xf7bf9291557a3fdffffffd55e1d7f8fbdfff5fdff97fe677febf8e30f39666b2b777ddddaddfd75fe3ef7ffd7f7fc1ff11dff0f1002820000500001400cc000a1c7187bcf3759d99966665676aff903fffaaa173fff55550ffffffffffffffffffffffffffffff
  | 3, 13 => 0xe38c3ce599acacc833222b32156b7fffe3fffc7ebfffffffffe3cebafb9777f2b332eeeeaccd57fffdb78eaff1fffffffffabf881083c4199a00555f7774377e09480925d540b9febaaaa87fbfc000000000000014305050051871c01e72cc46466659889199aa
  | 3, 14 => 0x91bfff41fffa3555ffffffffe002540002aae000005555000003fffffffffffffffffffffffffa5f82497ff07e7faffeab9feff00002441818004043030030301c40079c911091bbbaaaa86efe871cf0c69994d4c8c323253222ffffc948aabd1ffffffffeaaf0
  | 3, 15 => 0x912aff41fff00555ffffc3ffe000000000000000000000000000925793e7873ce828a0a0fa0867df71f72cede567e79f9f59bbae38c3ce599aca88822222a2215fc81fffd550b9fffaaaa87fffc925793e7873cfc3cf0f0ff0e673ce9e7eccd7df6759999f99ae
  | 4, 0 => 0xb40ab6d001f0000fc03fc003e1681f6da003e0601f807f9807c20420f10666801112cccc0ccd000df8000aabd180015555e0000e38c3ce599acacccb3332b33550000fa8155000aa92aa207fe83f902fbd222122aa800000888579007ff2554246eeeaaaa1fffa
  | 4, 1 => 0x912af641f5f00555ffffc3d7e1ffff7debbbfd7f5e7d7d7ec728500208400000000d0011000280e39e18d3329a999a6666a66556ed500be000ffaaa00003c001f02107883334008896666066683ff32fbd666b2bfffddddaddfd71ce9e72ccd75e6659999f99aa
  | 4, 2 => 0xdbf0db2ffe0fcff5ffd573fdfebfe7967ffcbfbfe47f916ff83feffafb9777fabff7ffffeddfd6db50d830f18607861e1e01e33fe40dbbeaa05cfffd55543fdfe00005881110000000000044403fffe4a4555e8fffffffff55787fffffe8fffd1ffffffffffff0
  | 4, 3 => 0x6d6eaa85c000000002aa1ffc81ffa155001fffaaaa87ffc3cebafb9777f2a220aaaaa88856db50d830f18607861e1e01e33cbf87d6fffafcaa02aa232aa1ed7e8dbdfff1fd550554075543c06e8000555e80000aaaac000025200483050060500000001403
  | 4, 4 => 0xffffbef5ddfebfffffffff77f522117c8333400aabeeee86efc0925793e7873cfc38f0e0ff0c677fefefffff7ffffdfff9fffef6ed50090000a3aaa00003c0001fffffffffffffffffffffffffffffefbd777fafffffffffddfd7ff87fffff47e7ffffeab9ffff
  | 4, 5 => 0xfffffffffffffeeebbbbbfbb5ffffffffffffff55455557d543dbb5793ff873ffebcf0f0ff0e7b76a805c00079d5500001e000cfe40fffeaa85cfffd55543fffe0000000000000aabaaaa82abc3ff33fffeeeb7bfffddddaffffffb57ffffffae7ffffffe1ffff
  | 4, 6 => 0xfe40fffeaa85cfffd55543ffff4378fbd3ff5e5eb97fe677feb39e34f3d666b2f33accccbccd525f82497ff07e7f81fe019fe0f4bf5492ffe0ffff03fc03ffc1eddaa017c001fffffaaaafaabffffffdbe7d7fceaa8aaaafa08648957fa0fff802aaffffe1fff0
  | 4, 7 => 0xe79dfcfdf9efbfcfbf3f3ff3ddffff7debbbfd7fdf7f7f7ee7abf903fffaaa173fff55550ffffff207fff5542e7ffeaaaa1fffffe40fffeaa85cfffd55543ffff02107883334000004444044401290124baa8173fc055000ff07a5f82497ff07e7f87fe0b9fe3f
  | 4, 8 => 0xfa40ffeeaa85cffdd55543ffffb7f52402aaf41febffffe2abc18a1093960632b230c0c0ac0c525f82497ff07e7f8bfe239fe5f4a40492eaa05cff0154003fc1f400069800100001900220006812fc124bff83f3fc0ff00cff07ff207b7c504287ffeaaaa1ebfc
  | 4, 9 => 0x912aff41fff00555ffffc3ffe1dc8079fd110b9ddd22220666bf6febfdbfffff2a80aaaacaa87da005b6800400005000000010000006d6eaa85c000000002aa1fc77e79cbbbfd799977777e66ab6da86c0078c003c30f0f00f187ffffffffffffd5515555f550f
  | 4, 10 => 0xfed5bef5c9cebffffd7d7f77f5dffb79ebbbdd7fff7ffe7eefaad03edb4007c0c03c00fa300e07fffc948aabd1ffffffffeaaf0912a3f419fb00454f3f3c33f60000058c911090000000004442b6da8480050c003c30f0f0051825200003000060500000000003
  | 4, 11 => 0xff48bed199a00ffff7774377e0dc81dbfd550b9ffe2aa807ff3e44abfd07ffc01557ffff0fff87fffc948aabd1ffffffffeaaf00000410a22014000000000880a480a49a0010060140000180403fdabffffffd73fffffff0ffffa5f836b7ff47e7f81fe019ff0f
  | 4, 12 => 0x6a406deeaa85cffc155003ff1f692bfff3d79e7ebffafafffff3ffc2fbd7723a3fffff55cddfd25ffa497ffbffff81ff55ffe0ffe45fffeaa85ffffd5554fffffe75c7fcb3f7959b9e7e7d67eebaff1f7bffebfbeb0fac8efac7ffeedf7aecf75fffffbfbfbbfa
  | 4, 13 => 0x1433c318665313134cccd4cca838e78634cca6a66419912998140001042888050000000002202fffffb7cfaff9fffffffffebfc00950000000a300000003c0001fffffffffffff55455557d543c0001b5baaa17000000000aa87f1df9e72eeff5e665ddddf99aa
  | 4, 14 => 0x2495e4f9e1cf3f0ffc3d7fc3f9fffffffffffff55455557d543dbb5402f8003feaa80000f0007d0061a6000d0100400110401006ff58091554a3fff3ffc3d5580492bc9f3c39e7e3ef8f8ff8f738e74f39767baf332ececfccd57fffe9cdbbbdbffffffffeeef5
  | 4, 15 => 0xffff9291557a3ffffffffd55e12255fe83ffe00aabffff87ffc000000000000015575555055786dfd5f32eeff47fafffff9bbfa912aff41fff00555ffffc3ffe0492bc9f3c39e741450507d0433fffe4a4555e8fffffffff557848957fa0fff802aaffffe1fff0
  | 5, 0 => 0x912aff41fff00555ffffc3ffe0410859cb13195818606056462bffffffffffffffe8ffaafff87ffffc948aabd1ffffffffeaaf04bf0492ffe0fcaa02a8032a81e492bc9f3c39e741450507d0433aff1f707fea8bff2ffcceffd06dfd6d97ffbfe7fafffff9feff
  | 5, 1 => 0xb495f6f9e1cf3f5ffd7d7fd7f800668214cca6a0001111291017ff324a4444a0bfffdddda557871c61e72ccd6566e79b9b59bbaffffffd1fffa3fffffffffffe0b7e5965ffcbf9fe2ff99e7f97ffffffbf7f7feffffffffffdff5adffffcffff9faffffffffffc
  | 5, 2 => 0xe2003ce488848ccc91110333540000c8d1410a000000000504300001042888050000000002202800020851100a0000000004405ffff9291557a3ffffffffd55e0d7e8dbdfff1fdff07fc077fc3f8e30f39666b2b332ccccaccd57fe65f7accd6577759999599aa
  | 5, 3 => 0xffffbef5ddfebeeebbbbbf335438e78634cca6a6669999a99957fffffffffffffffffffffffff8628a08d1101a91100000a4405eb687defffa5cffcbff303ff5fffff2522aaf47ffffffffaabc1bfd726fffd3ffebcfaf0ffa67ffffeddfffbffd5515555f540f
  | 5, 4 => 0x2495e4f9e1cf3f0f3c3c3fc399fffffffffffff55455557d543faf30f39e66b3b3b2ccccaccd5edfd6d97ffbfe7f81ff559fe0f4a40492eaa05cff0154003fc1e000058c911090000000004442bf903fffaaa173fff55550ffffa5f82497ff07e7f81fe019fe0f
  | 5, 5 => 0x4bf0492ffe0fcaa02a8032a81ffffffffffffff55455557d543fab51f7bfae3fbff2f5c4effd78e39e10c32298999a6666a6254f38cbee599acadddf7776b77f400000000000000000000000001bb5402f8003feaa80000f0007f1df9e72eeff5eeeffffffbbfa
  | 5, 6 => 0x912aff41fff00555ffffc3ffe097e0925ffc1f9fe07f8067f83dbb5402f8003feaa80000f0007ffffe9cdbbbdbffffffffeeef5ff6afffffff5cfffffffc3ffff9480fadd550b9fe92aa207febd3fc724fff93f7fccff30dff27fffffffffffffd5515555f550f
  | 5, 7 => 0xe38c3ce599acacccb3332b335438e18634cc0686669988a199552fc124bff83f3fc0ff00cff07c0c61e20ccd4122259999599a0fffff6d1f5fa3fffffffffd7e018e38234cc86a66619982999176da86c1878c303c30f0f00f19ffffffe8fffd1ffffffffffff0
  | 5, 8 => 0x25bf0091557a300a2aaabc0001d7e0fbdffd1f9550550065543c000000b800170000000000007f9c71f72ccde56667999f599ba01bf0001557a30002aaabc00000000120c14018000000000500e44abfd07ffc01557ffff0fff800000000000002828a0a00a0c0
  | 5, 9 => 0x1bf0001557a30002aaabc0000ddaa017c001ff554000078003dbfd726fffd3feaa8aaa0faa07a5f82497ff07e550154019540ffbfeffefffffeffdfffffbfffe97e0925ffc1f9fea7fa867fb3c000000000000000000000000071c61e72ccd65666f99bb599fa
  | 5, 10 => 0x81287d41ffa005503fe203fe012255fe8fffe18aabffff87ffcffff3fffffebfbfffffddeffffc8957fa0fff802aaffffe1fff0e38c3ce599aca88822222a2215ffff257eaafffffffffffaabfe0420f19666921112cccc0ccd57ffffffffffffd5515555f550f
  | 5, 11 => 0xe2003ce488848ccc91110333540000dadd550b8000000005543c56fe084555e8c00daabbf00287fffe94cbabd9ffffffffeeaf44bff492fff7ffff5fffffffdfe0000000000000aabaaaa82abc2d032db400680803f00dd200f825faa497ffa7fff81ff41ffe0f
  | 5, 12 => 0x38e78634cca6a6669999a99954718b0c6999450ccd33330332affffffffffffffff5ffddfffafffffffffffffffffffffffffffffffffffffffffffffffffffff8e30f3be66b7b332ccccaccd7800036a0554000000000015500
  | 5, 13 => 0xf38cffe5bbacadddf7776bfff5ffff6de3abfc7d5c75757e06212fe924bff8ff3fc0ff0acff07fffffffffffffd5515555f550f01bf0001557a30002aaabc0001ffff2522aaf47ffffffffaabc0000000000000155755550557871d71e72cede566659d9d599aa
  | 5, 14 => 0x244000800000000000020000000000000002228888808943fffffffffffffffffffffffffb7faf6ffffe7fffd1ff41fff0fffffffffffffffaf3ebebfeb9ffffffffffffffffffffffffffff903fffaaa173ebc50500fae7ff6afffff5e7fffffebebfffff
  | 5, 15 => 0xffffffffffffffefbfbfbffbdffdabedf3c39e7ffffafaffaff3fb57ffffaf3ffebcf0f0ffae7fffffb7cfaff9fd79f5f5fe1cce38c7defbbadecccb3332bbb5e480a0120000060140000180003cebbff97fff2a220aaaaaaa8537faa4dfff07fffd1fe01ffe0f
  | 6, 0 => 0x912aff41fff00444bbbb83bb40001e000002e060000055180000000000000000001700550007837f876ffff47e7ff9fea19ffcffffff6f9f5ff3fffffffffd7f9ffddfffffffbdfffffffd7fffe4003fd02aa00000000000aa807fffffffffffffffffffffffff
  | 6, 1 => 0xffffdbbfff7ffffa3feabffc1fff99ffff775bd554444455543fffffffe7fffcffffffffffffe7f207fff5542e7fd0aa001ff0fffffffffffffffffffffffffffb480360c140181e182828078cfdefffff7fffeff7ffffffffff7f6afffff5e7fd5514141f550f
  | 6, 2 => 0xffff9291557a3ffa3feabd5401fffffffffffffffffffffffffe4028480000c00003000f0001848907fa0ff4002aaffeaa1fff0fffffffffffffffffffffffffffffffffffffffffffffffffffe40024800000015575555055786df87fb7ff47e7faffeab9ffff
  | 6, 3 => 0xfed59291414a3ffffd7d7d55e1fffffffffffffffe7ffd7fff3c31440068000d4888000050002ffffc948aabd1fd79f5f5ea0c0ffffffffffffffffffffffffffffffffffffffff5e7d7d7fd73fffd7ffffff3ffffffff5fffffc8957fa0fff802829f5f41f5c0
  | 6, 4 => 0xfffaffffffffcffffffff3ffff6a55fff3ffea1ebfffff87fff3fffffffffffffffffffffffffffffffffffffffffffffffffff00330000445210000888940001ffe12522a8141fffffaae2abc3fffffffffffffffffffffffffc8847fa0ddd002aafbbba1fff0
  | 6, 5 => 0xfe40fffeaa85ceee911103bb5ffed5ffa3ffe01fffffff87ffc36febfdbfffff3fc0ffaacff87ff6afffff5e7fffffebebffffffe40929000000aaa000000000097e0dadffd1f9fe07f8067fc3ffffffffffffffebcfafaffae7c8950d800f18002861e1e01e30
  | 6, 6 => 0xf3aeffe5fffcacccbbbbabbb55fffffffffffffffffffffffffffdaa4a4555c03fffffff055787fffffffffffffffffffffffffffddfffffbefffffff7f7ffffffc81ffffd78b9ffffafa87fffe44abfd07ffc01540ffaa0ff807fffffffffffffffffffffffff
  | 6, 7 => 0xffffffffffffffffffffffffffffe1fffffd1f9ff47f8067fc3fffc36efff83f3fffff55cff7ffff87fffff47e555154019550f912a9201557000002aaa800001ffffedf3ebfe7fffffffffaff3fffffffffffffffffffffffffb7faf6ffffe7fd5515541f550f
  | 6, 8 => 0xffccffffbbadeeeeb3332bbb5ffffffffffffffffffffffffffe4003fd07af001557f5f50fff87fffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 836 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 836 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 836 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 836 then wireAt i else 0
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
  | 5 => 13
  | 6 => 152
  | 7 => 1045
  | 8 => 573
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xed50291ee1cc864cc601a881c0085e77905676b186fb20fd3f917da53b356d4331b686881c746f411bfb61751581683804410eb9
  | 6, 0 => 0x77838e14770d9cc374272e4f7192876d7148f67f6f3c30416dcdebc96a8bc5a7688f37eb66f8971d632c46d3630250e1622ff57561de63e2616b166d5eee0c9d5d08d1955a195cb755d101285192b8b34f30967e4d9adf064d1295f24d0964d14af89d884a8557254a1afe804921130f470c69ff455a421d44e1324b435a0ff74239034341ca0d233f6140773ed20ff63cbc73f73adf374639299cc4380b6bdb37e13b5d37ab20c52ff94a702f40cafe2c9fd0ad2a7d9c1329209a8728ef804228317261248d38b8240251f523c322e323200de621735bec1fa072d41689663015b7a10e1556fa2e12fffdb710660fa8106179d70fd13aff06e4dad002639e69
  | 6, 1 => 0xdff65c76de75b8aede286f56dd476574d9784654d91202ccd7b1e144d7698253d3aea0ced363ba75d2904fdad1c38146cdd1b7a7cce9becdccd397c1c9b4237fc9ab014cc81233afc8054e2dc539952ec4f401e9c44d9194c2cec4fac1ed3c40c19b1eb9c043bb34bda173d5bce1cde7bb759a82ba6e07dbb99eb4b3b8ab2dc4b89c397cb752a787b6e375cfb3d07793a9eb6d41a82a65eea433303da3ca4d55a03ae73b9d45752e9d16fff59ccfba159a023bb9975c59ae96f86928958aca2a95061d4c94b43e068df6345d8d5d653885ba38c1852beb30850a029882eb176c82a5cfcb806943d27df9aa277da649837cbb4c977b34caad7aea7778789ab80a
  | 6, 2 => 0xff3eac63fe8ebb75fbcb2c06fb3c6e29fa5c0232f9931ca2f7e85b63f4a5e9aff42767d3f19eeec4f11e75baf01cb308efc6b177ebfa8e0ceafc7e66e7e8545ce605b948e5ef5695e5723185e4ff9425e422cfaae131d703e0eab0dae088c4aa
  | 7, 0 => 0xe5087eb0e15d18c0ddfc2d80d5866180d16ba5e0cbe7aec0ca67d530c7697f70c51f0e90c0222b40bfbc44d0b9cd77b0b20270b0ae507220ac65b250a9c659f0a6e173a0a6775ad0a4627ff0a448bfe0a43a2c80a27a3d709f4a63c098867910975d7d209380fd40910d451090035de08ff991c08d2564307f001d107c3f6b60758499e072df15d06702c4b06287a76060df97305d3068805809f57057cac94054d91460508f76c04f27c6e04e3e22c04c274a204bc783904a619a8049854cd046c6643041491590406ef93039d8bc802df34f902dd727602bc342702af72fa02862a770285c8da02830780025be68501dfd2d500e3454100ddacaa005fcfe3
  | 7, 1 => 0x20e5525020d7c66920bf63c9205bea2e204a0829202c29fd202c095d2014f6c61ff036351f8615fe1e9c7e4d1e6fda161e4bb9171de9b2d51dd37b561dcbd4a91daf3f791ceb37d71cd9d5571cadccc41c9b82401c520d8e1c0f84c21bf5e1041b69c1021b697d621b5e1ca21aa0e7c51a74c3591a42a17d19cc054c196f8b13193520121931313f190c087618780cfb1849a47e18110f5d17bf34b4175808f016e500d916d9da461629b54d14a7a459146ac20b13ecef131305d17812f79db5125c976f12373fbc12344f221234443f1224450012210860120d0f3e11ed677b11cfb3ee11c3d67511bef239111ba5e110e7060f10b7f35f0facef040f34d85c
  | 7, 2 => 0x2f996bda2f60310a2f2ce4cc2f2788eb2f14040b2eecde952eeb9d9e2ec860f22e44bd4a2e17c79a2dc2dfc42dc2b55f2d6bd8602d3c4e342d2583f22caa9bf32c76e7bc2c6d3d172c680b9e2ba14e5f2b6264c42b57d14a2b2ee6b12b18875c2b03ffa72a9d141729b979b428f77bf6285c4dd9283e128928370b7227b71d742795f4ba27848d53275e42542759ad2426cf67d326bde4b6265d7657261f0583260f2fa525fbf88525b09a142592bbe8254d36b0251bbce724d9ce6d24b2ba8123f4142323e6a35b23d66c0123c3db1f23bd7fd6239b7b152362218523576d9f231a64bb231151c22272cfa322508b89218e6eda21811b9d21462e5921377e6e
  | 7, 3 => 0x3faf4df33fa462ac3fa042613f565a033f341a963eb9fe2e3e9706b43e7b3bf63e3769f53e06d4c33db5a0413da1925e3d9317b13d7fd1de3d79f0be3d53b7463d459d153d2176a73cdde42c3c799cf33c1464d73bd8a15b3b8770e43b7ba0d23b772aa23b5279633b137ccc3abf5c353a6750383a13611739c351b339c157c739b5888339a231d3393070e1390a1faa389f240237c99f1b375409f437126a6836e9b4de36c340c7362e5c24362166ce35ad2d64347febe2343e2e1c342ef2dd33fed9d1336af7b6335a973e330fd5ca32f2c27532b0d2f1329b66cd3293c93d32607e9c3202a67731e4291431d6624030e893b330cc821c306723462fce003c
  | 7, 4 => 0x50145d9c4ff417044fdce9894f9572af4f8d054f4f794c924f3dc68f4f3155844f2eb7bd4f18773d4e6f646e4e47505d4e0283ef4ddd2f934dcababa4d5727714d3068584cbfb1264c16ca034be2eb4c4b2646134ad8304c4acb698b4a3fadf249ff594849d14abc4968042248eba98648e27d6448d1af4748c5f0bf48a074f04890b207487a7262482c689d481d4629470492d145f9c48845f008c2453a480944e89d0944cc1fc5449cab7f440aae1c43ff596443f9addb43c02be1437dd1d5432daa8d4313e07742b550e641e1cfe041d1236f414c2a24411cef8640f80d6b40cce3ab40b9507d40b38b234062af31403f446240383abf3fea01423fbaa975
  | 7, 5 => 0x61d7e5dd610723526101f15c60633bfc5fe8db155fd8f5d75f58cc9f5f57bf115ef28c9d5ea479365e7a48b85e6720a05dfe5fd95da366f15d8b50955d2738d75d0b8ef85cbea7345c8581a55c7888225c5f2fc45c4423e25c35b7855c19f3645c09abb45bee5de45b956cea5b5bdba75b2597be5b04f3075ac5551e5ab49b4a5aa9b1995a9ace705a1f307859d726d858d128545893afaf577cac4657070c4f566cd1dc562a450e56156b0c55e5f96d55cf124055919f6c55493044551bf51d54f180ab53f4d42853956e5f53877f185320374052ffcd5b52f646eb52d7e4e85249aa2d51fa356a51b27c0b519388af5169e9d2508cd7fe508cb8125088b999
  | 7, 6 => 0x722a8a6e71d18b3771ca9ab871b92228719899b9717cb6c0717a4b48715faa2e70fde9246fea429c6ee49ddb6e730c246def1a866d9e77176d9071996d3864836cf6ca2c6cb71cf26c85ab036c8448876c543ca86c15e9156bf34f786b71051d6af397156a9dabb86a77f3216992fa2469745b9668f996fa68cf74db6889e073687f3cf668631a7e68196025681958196807888b67fe6ecb679e9220679d2e7c6770f194670364cb66c3c21666991e53662772626623482a6602c52a65a07173655ad6176522b22b64f452d764e7d4c564e74fd264e4a61b64c9de6563e67dd563e0daa36351ed8063340903630d969562e1516562ccf2c462c373396261d50e
  | 7, 7 => 0x81eee4a581b2eb5a81ab1ba0817ed1338141899c8090baef80685adb800163fe7ff7c77e7ff077797f7740317f34ac6f7f16c98d7ee2fe1b7edf43b67ed72b9e7e36f1407e1a41d17e09bf007e0913087d8a0d707d573e807cd8d37e7c35fc257c23b9497b694c667b3c6fc47b35cfc17b2cdee67af6e92c7ab75ba97a7d51517a7bde1f7a11fe8b79f6d0847929a61478d1f4b4788830f1783dceec779c153b77808246774daf85771b1afa76cf6a3a7679e2cb76689af475ae762f75990a0b754a76b37516bf6674d3f915746f14e6746a552e744b2fc6740f871773c3faf3732684b3731dec597318b350731551ac72fb49e772b66a12729ab36a7261ed79
  | 7, 8 => 0x8e8552348e1b7a948df3f5888deb1aab8dbd8f4f8dafcf868da15e9c8d6196138d31ab898d0967c28cd57b3f8cc75b0d8c6299ca8c5bedf68c3f7de58bcf54e98b4205528b240d1c8b09f57a8b09eb378b02c9b08afb01f28aa2b39f8a6c67b38a543bd989a8159289791292896d434e8955c375893e63778923c46288e82bac88aaf13187e642ab87e6404786f378b486b9a16186a6bff686a4b7d6868e9052867a875885ab29b385966c7e85820d04854bebae85325e86851dd61e846045eb84408b86842ce8478422344c83e6ada883b60a8a83a1def08395fa12834163da833ce7a082c7909582bdd06b82b9ab5582af60f18269d182823aeeab81f9df87
  | 7, 9 => 0xa113d58ea11191f4a0fc0317a0b572eaa04492c9a00a0aa49fabd1cf9ee8402f9e937c8b9e57715f9d94ea5e9d693aad9d1cd3b69c6c5b109c542b6c9b3bcf879ad50d409a9a9c9d9a8f70539a3a2cdd9a1f044199eba47298d5e95c98d1428798a1d40c988348d297acbdb196d95f6596cabf2796c3f03e9631d63d962e593b962b347495dcf3a895d53d9c95774b2a9458c1d993f38e189374e84893358ca091f26ddc91a0000091607a009144f39b90faa97290f27a0090da2e519066cae39063591e9041c92b902b9f3f901edd428ff1716e8fcb74758fc7441f8fb3ae968f97414e8f1e1dd48f15abf18f1371988ef1d9fd8eef412e8eec82708ec5d16a
  | 7, 10 => 0xafb0dd90af95b2a8af12edf9aef18a41aedefe89ae8a98b4ae42d19aae320383ada54cd5ad8f2f48ad8742aaad71511cad3c9579ad222919ac52b293ac1759e6ac013418abd1ae2fabc4f88babb50135aba21d90ab933007ab5ee949aafa63baaac1d3c5aaab4b85aa66fef0a9c4022ca99be060a964a337a9430d46a920185fa8f144dda8dc3fafa8d1e28da8b0567ea84c7657a7f0e008a7b400a6a7a34756a71f7285a6cd4d15a6b39975a67bea5ba637c91aa6319fd8a6076445a5b70c88a5b5c75aa5131d6fa4f402a5a4d49b60a48c7509a46037bda423c22aa411b0a7a28f9fb3a28cf627a257c8cfa21e5207a1cdfa4aa144e972a13bc272a117e473
  | 7, 11 => 0xbfe32be9bfd66a53bfb53233bfa849dfbf9eb5febf6e1062bf40bc43bebb03bdbe28080dbdd57c3cbdb67b22bdb64b1ebd816734bd57b953bd49aed6bd482c64bd3a3532bd0f724abced9093bc9c0c5fbc0d8811bc09f5bcbbed5815bbacd4a2bb8d5eefbb43bf1aba7e2584b9e95d44b966b376b9094b65b9042b79b8e23f5db89cf869b893aa48b88be143b7ae08a2b7a1f54db7a087e6b7599c14b6c19e31b678c9cab6778466b5f12616b5c738d6b5c72fceb5a40fa5b5a3a737b5a174f8b58e7cbeb3a760c3b398956eb3425201b2de4f3db2b65ccfb21132e4b17be717b170af62b151df95b14e9730b14d27d4b0f9b8a0b05e22f7b03607c1affadb47
  | 7, 12 => 0xcffe75a4cfb91ec9cfb0dcf9cfa4cb5dcf7262f4cf1008b0ce21b05acdf784aecdd1fc9ccd97494dcd679067cd27f3c5cd221a8cccf611f9cc76e58bcc37351ecbe5e5cbcbcd89eecbc0b069cb503a95cb1388dccae3e5e9ca5ac2dac9c41893c9b7449fc994b0ecc9911ba5c9544dabc91f10f5c8755623c871f6cbc7d6cdfec7ac80f8c7ac598cc75404f1c6ebced0c639282cc5fd5b5ec579d2b2c57678aac54c0438c506b13dc4f0cb8fc45af3f8c44606acc412c2bac3d0f86dc37cf984c34e16adc3418c63c2a30e25c2033928c1ef4465c1e6d52bc1e0a159c1816788c16ff612c16ce0f6c1609695c158cb21c11c134cc07bc497c03691f8bfee87bc
  | 7, 13 => 0xdfcc4edcdfc005fcdf6a9961de6f68a2de635fcdde025de7dd8c6fafdd7500a9dd1950dedc9f5b07dc821c15dc3ecb7bdc2f9540dc1e7956dbb46fdbdb80ec10db4e918ddb322c43db126aabdacbd15adab666a9da925f1dda208f12d9c529f5d9bfbde0d9541a87d9521e35d92f797bd8c02ba6d86c86d8d86b6d32d7b8170dd744fe3fd743ead6d7377236d72631afd6dac6d3d6377cd4d5d1d8d7d5c22955d58b596ad54c0da9d5492b22d53a5323d4faffb6d4f9c91cd4eb6a13d4c3fe82d4a27a0dd4a25d6ad4501e62d40fa247d3f0c7d1d3c5372bd3bef083d2f411f7d2b1456bd23315a7d1f2a976d10f2d3ad10a9143d0590796d008803ed0070b00
  | 7, 14 => 0xeed2b9b3ee5c41c7ee4b3756ee23b6ebed36b700ed1e88abec5198b6ebf66933ebeee81bebedfa60ebe9a055ebbf6fd7eb9773f1eb8441e4eb8207cdeb7388ebeb5b6847eaf38a52ead7139aead661aceab87239ea86bbddea6f674ae9d5f3dbe9c7d1f7e965b42be95d0352e8d49d57e8d3dd55e8b66f58e843caece835be74e8314373e804970ae7759e87e7627b59e75ca57ce6d02b6de6264571e6142725e604c103e5fdd998e5cf861ae5ba54d6e59e1bbbe51bf545e4cb9d88e4b2b810e4428f14e4107ca4e3b02d3ce3240b5ce315edcae2a01ab4e182da1be154300ae13c4d92e13c0a65e123dac1e11b01c6e0f0d7fce0c3e70de085d8abe0316550
  | 7, 15 => 0xfb97cd91fb914d86fb911738fb8547f4fb7b65c8fb3647f0fb003052faccf6ddfa7ade33fa5a98b7fa479e7dfa32d941fa16eee0f9ff19d6f9fde3c6f9b970c1f973ffa9f9664453f9387697f9348253f925e562f8e229d9f8b10098f88aecd1f72cb833f6bc8ae0f6819ca5f679b8b1f5feb24ef5ef83e5f5aa601df5a8419df5603df3f55246cef53ae9b1f51d45bdf4df953bf4c76597f4abbd70f4a87c20f4737d4cf3e928d1f3cf99bdf3b3e885f330b8e6f323f456f2fc3cbbf29d48ebf287106df270447af264f621f22a66b7f1558e16f0f7485cf0efa983f0c94cbff0af8180f06e3af4efc8a02fefc08131efb97255ef3c85c6eefdf988eee682d4
  | 7, 16 => 0xffed5e5cffdf9f6affd52eb8ff5f3e72ff49b02ffef5b678feb90c99fe7a9e70fde618fefdcf3e09fd9364acfd3b8b21fd0dbf9cfcef2995fcd99326fcbd0637fc6ebbb2fc29c4fafbc1fe0ffbb3eaeffba17b77
  | 8, 0 => 0x17beeb921795e89716bebe4f165c071915ecdf7b15d5932115837862143b447a137c4e3813753dcd11f56dd811f2fca411337061100ddd370fc3b1df0f5790440f3fa5900f3ad1d20f2555520f0eb80d0ebf39420ebc67fb0e0815b50dd52f760dcb36fc0cf90b1c0c773f860c61d3620c51f0e90c0d30c80bb540450a6775ad0a39349c0a332f5109d68ccf09b19a35092d7b5908f35af2089092cb088e2d480833f081082f42f207db97c807c4f17b074f616d074f5184069910f8068a0226060e483705dedabf053879fc04d9263804c063540449746d03b7b653034fb32f02aad2c5025d084f02364b0c022591170149a9e500e34df100ddf2a300274461
  | 8, 1 => 0x36703f89360eea82360b263135758c3a353ad8eb34f2412834b61b21346eef69343d60ba342fa729330fd5ca32f7a62632c6f13131f62cad31cf51d531b98c5b31a90883316d48f4304d10ac2f2a78582ed6cecf2eaf12402eada9342e5ad0f42e4d59812dbc729b2d8692982d194d4a2c76797b2b6276682b44983c2aa02e0c2a709c1529c14690298a64c9294880552946da27281f54352795f4ba26e82b0126516308264ef7d72592bbe8254a64ef24ebbc022406283b23ba19b02337f35b22e2f89f22a83ace227957f72272cfa321bca95921462e591e4a28f41dedaf2f1d12c60c1cca14431c4f9d401b23c1681aea0a4d1ab270b81a3c9bce18668b02
  | 8, 2 => 0x5169f3c25148bef55146eedb508cd7fe4fd261444f47666b4ddd2f934d8b8bdc4d6518eb4c976bcf4b8bd0864b68370a493fdda948729a87475dbbe84732c7a14719203d46710d20465f838145f21165455186bb45189047451304ac44fac76444bce07c44474d2343baff444319324343007ac4426ce24241f729fd41ce8a674127055141082a1641063c8740fbaa51404f1c0b3ff68f7c3f96d4a93f2081f13ef803273e95daab3dd5d1c13dd234a33d79f0be3d64d1663d5b38783d4653de3cecc7523cc3a4413caadeff3c82caf53c5a87423a5d6d8d39b9f00639b58883393070e138e13390386f3fd6378e462f375cae6737599ab236b8da2f36a4a3bc
  | 8, 3 => 0x6aa615616a49ed7c69f7689d6992b6f7698745fb696c7d4d687be4eb686b79bd6820446d67fd978d679d2e7c670c27f96673a3f365a07173658d4dec653f8376650d018564ea79b164bf7039642c250c640b0b2163e0daa3638c7ff96379968f632cf89862fdb38362df2e22628e8b8f61ea5a3f61cbcfb861acaf40615fcb71611f4c956119ebcc60e2837260b4fdac60800df65faa0f485f0070025e7a48b85d9313835c4f4d0e5c19f3645b642e405abc8ed05a718fc259d44cdb59ae2624586cdc5d57fc45db57273c3757071c3856f6dacc56e8bb235679e50d563eb45255ca6f1f54e7127f548865cf547a381d5459f5dc53f2a6e153a138d5530624a6
  | 8, 4 => 0x8870e3ea878bfb7786ca8c4985e9baae85096e75848e7339847d64f5847427a684515c6283f51b85838f1173835820f58269d1828245fc6c823aeeab8166b8128162dfe38065600a800163fe7fe33ba27fd0a08c7f3218677e66cd0b7e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5139427b9511f57b4906297b0689127aa961167a73dcc5796de2c778e8b0d578cb407b77666fac76c6f065769239d8761042237583527674c2d76b74b531aa7432ac4a73f5bfea73c806ee723112c2722f1a60716e180b7159e16370c409cc701cc08b6ff842d26fe334a96fc23a426e6019a66dc9ac696dbc6b376db13d6a6d9071996be756ea6be59fe46bdfc991
  | 8, 5 => 0xa8249728a7d86a90a7d6ccb2a787170ba729c84aa6c36e48a637c91aa58c2264a5131d6fa4f402a5a4df6420a4c972f6a4bc5e18a4b1058ea443ceb6a390573ea31aba40a250b03aa11191f49f665d639f1e214a9e937c8b9e6b37349e57715f9e2ebeaa9d88b8ae9d7dd3be9c8387569c2db8489be8037b9b3bcf879af4a6149a2e810c9a24df759a1f044199ef25fd9980045f98cdf0cd980b9786971576b396d0746a9676bde995cf9faa95a5e4029510fdda9501a08593ed392e93676f2d9222e770913f15cc90bdf7528ed83cbc8e9eb3de8e6174548dbd45de8dbb17a38d6196138c564a1f8c2c63ac8bd5dd3d8bbd1c568b44b64e8ac9c940890870db
  | 8, 6 => 0xc5b466f5c57106b6c541960cc401c7bcc3fbbc62c3c94e1ec34e16adc28895cfc2838668c23db30dc1c961a3c1c2c016c1a17268c174ce48c11ea7c2bf932072bf203be4bf043721beaa9bedbe46a967be28080dbe137c31bde04f65bd803bb0bd29a123bca839f7bc493651bc1bf5eebbe65413bb57e24fba6412eaba304ae5b94a71c2b91fb8a3b91bb9acb8d96746b8acea46b893fc46b87c35b6b7304f88b6b87180b68da774b64c94f2b5f3d32ab4bc9425b3f98d29b2fefee4b2f317fab1c03c6db12b8a76b0ba412eb074c118afb0ccd5aec60e88ae13f666ad2b887fac905a35ac03c689aaa5def9aa57ed2baa179779a9dcb0daa873edcca854886d
  | 8, 7 => 0xe052c65fdf752a01df14aed6ddcd5c28dd4e61d9dcdb46dbdccf8335da3e4308d9ce1a0cd98aad38d8a178c2d8a058a1d85ec19bd7a55292d70629ebd6d9413cd6d774dfd58cc4afd544fd3ed4faffb6d3f402b4d3803890d33ae6d7d3360f72d2ef6187d2ef3c3dd2cc32a8d292fa8ed20732cdd14d2c02d12c9509d0a58c92d0a04b2ccfa4eee7cfa4cb5dcf3c511ccf2bfc21cf2a06eacdf784aecd2c68a3cd221a8ccd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbf453a8cbc2a3a1cb644391cb4cccc0cad798a1cacc134fc9d63b18c9544dabc88e04d1c7bf2e41c7b2b977c7a1eb60c78ef939c6ff1725c6fce2b0c6961c3bc666052ec65c11b6
  | 8, 8 => 0xff4ee851fdcbb131fc481500fbb07c3ffba4bd59fb97cd91fb8c9ad2fb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3f9cf5244f98822def6b1a46cf649ea54f60d202bf5fca222f589f083f4d53b27f42190f3f4063ffcf3f7ad9df3e99500f3b5d1abf3481209f2d2750bf284aa95f2721ab8f1c13b9ff1b3c92ff1714c2bf110d2ecf0cb414af07ed1b1ef86a911ef56e089ee40ed3beda38237ed407379ecdca221ebbf6fd7eb937f53eb5d2db6ea52f08fe9c11186e87f2d23e79942e3e7484ecae682d354e5b9d19ce4f1973be48b24f7e4491768e42de242e3d8d44fe2b31bb3e2a438f4e1daa23be10884fd
  | 9, 0 => 0xfbb07c3fb2f317faac905a35a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe82eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc4100002108010080000310400000018820000000c4100000006208047099050c04000018820000000c4100000006208047099050c04000018820000000c4100
  | 6, 0 => 0x62080001884048080000000000000000000000000620800018440480800c420240400621012020031080901000000000000000000000006210120200000620800000031040000c620240400000000000000000000001884048080000000000000000000000000620800019440480800c220240400000c410000000000000000000000000c220240400000c410000000000000018c40480800001882000061101202
  | 6, 1 => 0x8c10240200000000000031880901001884048080000188200000000000000308809010018c4048080000000000006110120200308809010000000000000001882000000000000003108090100184404808000000000000000c410000000620800018840480800c220240400000000000023040900801944048080000000000000000000000000620800018840480800001882000000000000
  | 6, 2 => 0x1320a1008000000000000c620240400000000000000000000000000000000000000000000000000000000000000000031040000c22024040000000000000006208000194404808000000000000000c4100001320a10080188404808008c102402000000000000318809010018840480800000000000065101202000000000000000310400000000000000000c410000000000000000000000000000000000065101202
  | 6, 3 => 0x1944048080000188200000000000000000620800011820480400c420240400611012020000000000000003104000000000000006210120200000620800000000000000c620240400000c410000000000000000031040000000000000046081201000000000000000310400000000000000000c410000310809010000000000400000000000000000000000000000000184404808000000000000000c4100
  | 6, 4 => 0x3188090100184404808000000000000000c41000000000000001884048080000000000000000000000328809010010840080400c220240400000000000000000000000004204040000000000000000000000000000000000031040000c62024040000000000002108010080194404808000000000000000c4100
  | 7, 0 => 0x200408000000c204000000e10200000090808000000000000000802040000012101000000000000000000000000000000200000c4100000000508100000000004000001c202000001610200000000000000000000000000a82020000000000000000000080000000000000000000000621012020000007081000000000000000102202000000000000000000008000001840800000000020000000000
  | 7, 1 => 0xb0810000000000000000000000000040102000006408100000000004000001c2020000000000000000000100000000000000000c204000000000100000000008000000000000000000000000000000000000b08080000000008000001c202000000a1010000080080800000000040000200202000001210100000000010000004840400000802040000000002000000000080000000008000002c2020000000001
  | 7, 2 => 0x308080000000008000000c2040000000001000000a080800000000000000000000000000000000000050810000000000000000a82040000000000000000508100000000000000000c2040000000001000002a0810000003840800000000020000000000000000000100000000004000001c20400000000000000000000800000000000000014202000008010200000600810000000000800000000000000054102
  | 7, 3 => 0x8000000000800000802040000000000000000a08080000200408000000000200000161020000000000000000384080000000002000000000000000000000000005040400000000020000014102000000108080000028408000000000000000000000000000000000002044040000000000000000e10200000030808018440480800c4202404000000000000000000000000004840800000a82040000000001
  | 7, 4 => 0x8000005840400000000000000014102000000000080000008404000002c20400000c41010000000000800000000000000000000000000000200000030808000040440800000242040000000000000000000100000000000000000000000000c8102000000000080000150404000000000200000121010000060081000000384080000000002000000000000000050808000000000400000000020000012102
  | 7, 5 => 0x2a081000000000000000004202000000000000000840808000000000400002022040000000000000000000100000000000000000000000000000010000080080800000000000000000000000001610200000600810000042040400000000000000000000000000b08080000048404000028820400000000020000000001000000284040000180204000001210100000000000000000000400000000020000000000
  | 7, 6 => 0x80000000008000000000200000c0102000000000080000200408000002c2020000000001000000000080000000000000000c2020000000000000008088100000038404000000000200000000000000000000000001504040000000004000000000100000200810000005840800001802040000014101000000000000000000004000000000200000c4101000000908100000000000000001c2040000000000
  | 7, 7 => 0x188202000000a101000000000080000000008000018020400000000000000009081000000000000000000004000001210100310809010000000000400000000020000000001000000000000000320408000021020200000541010000003081000000000000000000000000000000100000010808000000000000000000000000000002000000a0808000000000400000000040000000001
  | 7, 8 => 0x62080000000000000000202204000000000000000030808000000000000001882020000000001000002a080800004044080000000002000005410200000400810000040040400000000000000040102000008408080000000000000000000400000141010000000000000000000040000000000000000000000000620808000000000800000000000000016101000000a0810000040040400000000000000002102
  | 7, 9 => 0x640810000000000000000000000000108101000000a08080000000000000001c202000000000000000050808000004840800000802040000080102000006408100000000004000000000200000000000000000000000000384040000008204000000000000000400810000015040800000000000000014101000000000000000000008000001c204000001610100000200810000005840400000282040000054101
  | 7, 10 => 0x48404000000c204000008010200000000000000005040400000042020000000000000000a080800000000040000000000000001210200000000000000015040400c2202404000001610100000800808000000000400001022020000000000000000708100000000008000019020400000000000000062080800000000080000000000000000000000000620808000000000800000000000000014102
  | 7, 11 => 0x208100000000000000000000400000141010000005081000000000080000000002000000e1020000000000000002004080000000002006110120200000050810000000000000000000000000000001000002a0810000000000800002802040000040102000000000000000050408000000000200000000010000003081000000000000000000000000000a101000000000000000310404000000000200000c4101
  | 7, 12 => 0x2a08100000200408000020220400000121020000000000000000000040000000004000000000200000000000000032040800000a8204000000610100000840808000042040400000282040000000002000000000100000000000000002c20200000000000000000000800000384080000200202000000000000000000008000000000800000042020000000001000000a0808000000000400000042040000108101
  | 7, 13 => 0x10808000004840800000000000000000000000000000100000000004000001c2040000000000000000108080000000000000000000000000141020000009080800000000000000000002000005410100000000008000030040800000000020000000000000000708080000000008000010020400000121010000000000000000000040000000000000001410200000000000000000000000000a82020000000001
  | 7, 14 => 0x4204040000000000000000a1020000000000000001504080000000000000000000000000070810000000840400002102020000000000000000508100000018404000002c20400000c01020000003081000000000000000188202000000000000000030808000000000000000000000000016102000008088100000000008000001c2040000012101000002a08100000000000000000c2040000000002
  | 7, 15 => 0x30808000000000000001902040000000002000000a0810018840480800000000040000000001000000a08080000000000000000c20200000000000000000000000002004080000000000000000000100000000010000000000400000802040000012102000000000080000000000000002c20200000000000000007080800000000000000000002000000000200000050808000000000000000000000000000000
  | 7, 16 => 0x100000150404000000c2020000108101000002a080800000284040000202204000000a1010000000000800000000000000004202000000000100000000000000003840400000a820400000000010000000000000000000000000000002000000000000000030808000020040800000242040000040102000000a0810000000840400000a8204000000000200000010808000000000800000000040000000001
  | 7, 17 => 0x328809010000000000000000000040000000002000000108100000000000000001c20200000000010000000000000001504040000000002000000a101000000108080000000000000002c204000001610100000000008000015040800000000000000000000000000000100000000004000002c20200000000010000000000000000000040000000000000000000000000000008000000000400000000000000002101
  | 7, 18 => 0x100204000010810100000000000000040440800000282040000000000000008088100000000008000000000200000801020000009081000000584040000000004000000000000000808810000002840400000242040000000000000000508080000000008000002820200001001010000000000000003104040000190204000000000100000000000000005840800000000020000000000
  | 7, 19 => 0x308080000000004000001420400000000010000003081000000000000000000000000000000100000000008000000000800000000000000000001000000308100000058404000002c2020000000002000000908080000048404000000000200000000010000000001000000384040000028202000000000000000000008000015040400000000020000000000000000000000000000004000002420400000c8102
  | 7, 20 => 0x20810000000000000000000000000000002000000000000000028408000000c20400000c810200000070810000000000000000000040000000000000000000080000008404000002c2020000016101000000000100000000008000000000200001011020000000001000000000000000014204000000610200000000000000005840400000000000000054101000002a0808000005040400000042040000144102
  | 7, 21 => 0x508080000000000000000000200000141020000000000000000084080000000000000000210100000000000000005040400c220240400000c0102000000000080000050404000002420200000c41010000000000000000084040000100204000000000000000808810000002840800000000000000002102000000a080800000000080000000002000000e10100000620808000005040800000000000000000001
  | 7, 22 => 0x9080800000384080000000002000000000000000050810000000000400000000020000016102000000708080000000000000001c2020000000000000000000000000000000000000420400000000000030880901000000000040000000000000000000100000090808000015040800000142020000000000000000a081000002004080000000002000000000100000600810018c404808000000c2020000000001
  | 7, 23 => 0x584040000000000000010110200000000008000000000000002022040000000002000000000080000404408000002c2040000000001000000308100000000008000008020400000000000000000000000000000040000188202000001210100000000000000000000000000a82020000000001000000000000000000000000001c204000001610200000000000000020440400000000020000100101
  | 7, 24 => 0x8000040040400000000000000000000000000108100000320408000000000000000161010000080080800002004080000014204000000a1010000060081000000000040000288204000000000200000000010000005840800000282040000000000000000508100000000000000010020400000000010000040880800000000080000014204000001610200000000000000000840400000000020000000000
  | 7, 25 => 0x8000000000000c4202404000000000200000070808000000000800000a82040000000001000000000000000000000000002c204000000000100000000008000000000400000a8204000005410200000000000000040040400000000020000000001000006008100000018404000008020400000000000000003080800000504040000202204000000000200000000000000004840400000000000000016101
  | 7, 26 => 0x908100000000000000000000000000161020000000001000001504040000014204000000e101000000000100000050404000000000000000000000000000000800000000040000000000000000000100000090808000031040400c22024040000000001000000000000000404408000001c2040000000001000008008080000320408000000c204000000e10200000000000000000000000002882040000006101
  | 7, 27 => 0x800000484080000000004000000000200000000008000040440800000000000000002101000000000000000028408000018820200000000010000000000000000000040000000000000000610100000000008000000000800000000020000014102000000b08100000000008000002c20200000161020000084080800000000000000202204000001210200000030810000000840800001802040062101202
  | 7, 28 => 0xa208100000000004000021020200000541020000007080800000000040000000004000000000000000000000000000000000000000040000000002000000000000000018404000000c2020000054102000000a08080000000000000010020400000c41000000000000000003004080000000002000000a101000000000080000038404000001c202000000000000000840808000000000400c22024040000000000
  | 7, 29 => 0x508100000008408000000420200000121010000000000000000000000000188202000000000000000020810000040440800001802040000000001000000b0810000010040800001802040000000000000000000080000018408000001c2020000000000000000000000000038404008c10240200001081010000000000000000504040000080204000000000200000400810000032040800000802040000000001
  | 7, 30 => 0x620808000002840400000000000000000002000000a08080000050404000000c204000000a10100000090808000000840800000000020000000000000002a0808000000000000000000000000000000003108090100000048408000002c204000000a1010000000001000000000000000000002000000210100000050808000000000800000a82040000012102000000a0808000042040400000000040000000002
  | 7, 31 => 0x800000384080000000000000000000000000000010000000000400000282020000000000000006408100000000000000000000000000141010000000000000000000080000000002000000000000000000000000000000000001802040061101202000000a08100000050404000001c202000000a10200000000000000000000000000000040062101202000000000000000000000000000000000000c0102
  | 7, 32 => 0x12101000000b080800000484040000188200000000000000000000008000003840800000282020000000001000006208080000000004000000000000000000010000000000800000000080000004204000000000000000000000000010040800000000040000000000
  | 8, 0 => 0x40000000000000002a081000000000040000000000000005410100000000000000000000000000000040000000001000000000000000000004000001c202000000a101000000000080000000008000000000200000000000000000001000000000080000000004000000000200000010808000000000400000000000000000001000002008100000000004000000c202000000a102
  | 8, 1 => 0x70810000000000000000000020000000002000000b081000000000040000000002000001210200000000008000000000400000000000000000002000000000000000000008000000000200000000020000000000000000000040000000004000000e10100000000010000000000000000000040000000001000000000000000000008000002c202000000000100000000010000000000000000000040000000002
  | 8, 2 => 0x908080000038404000000000200000801020000000001000000000040000000002000001410200000808810000000000000000000040000012101000000000080000018404000000000000000000000000000001000000000080000000004000000000100000000010000000000400002022040000000002000004008100000000004000002c202000000000200000000008000005040800000282020000054101
  | 8, 3 => 0x908100000000004000002c2040000000001000000000080000000008000000000400000c0102000000000000000310404000000000200000000010000000001000000000000000188202000000000000000000000000042040400000000040000100101000000000000000000008000000000200000000020000000000800000000040000000002000000000200000000000000015040800000000040000000001
  | 8, 4 => 0x40000000002000000000200000070808000000000800000282040000000000000000000080000000008000000000200000000020000000000800000504040000000004000000000000000000000000000000800000000020000000002000000000080000000008000000000000000000010000000000800000084080000000002000000000000000000008000000000000000000000000000001
  | 8, 5 => 0x100000404408000001c202000000000200000000010000002840800000000020000000002000000000100000038408000000c20200000061020000000000000000484040000000004000000000000000000010000000000000000000000000000001000000000100000000004000020220400000000020000000000800001004080000000002000000000100000000010000000000000001002040000000000
  | 8, 6 => 0x7080800000000080000000002000000000100000000008000000840800000242020000000001000000000080000000004000000000200000061010000007081000000000040000000004000000000200000000008000000000800000000040000000000000000000100000000004000000000200000000020000000000800000000000000000002000000a10100000000010000005040400000000020000000002
  | 8, 7 => 0x8000000000400002022040000000002000000000100000028404000000000200000000020000000000800000000080000000004000000a10100000000008000000000800000042020000000001000000b0810000005040400000000000000080102000000000100000000004000000000400000000010000001080800000000040000000002000000000100000000000000005040800000000020000000000
  | 8, 8 => 0x100000000008000002420400000541010000040880800000000080000188202000000000000000050810000000000400000282020000000000000000000100000000000000000000400000061020000000000800000000000000000004000000000100000000008000004840400000000040000000002000002a081000000000080000000002000000000000000000008000000000000000000040000002102
  | 8, 9 => 0x1000000000000000000002000000000200000000010000000840800000000020000000001000000000080000000000000018020400000c41010000000001000000284080000000004000000000000000000000000000000400000000020000000000000000908080000058404000000c20400000000010000000000800000000040000000004000001610100000000000000000000400000a82020000000001
  | 8, 10 => 0x2a08100000000008000000000400000c4101000000000080000000008000002c2040000006102000000000080000000004000000000200000000000000000000800000000040000000000000004010200000000008000000000000000042020000000000000000000100000000004000000000200000000000000000000800000000040000202204000001610200000000008000000000000000000040000000002
  | 8, 11 => 0x108080000000004000000000200000000020000040081000000084080000000002000000000100000000010000000000800000000040000014102000000000100000000000000000000400000000000000000000800000000000000000002000000000200000000000000000000400000000040000000002000000000080000000000000002420400000000020000000000000001504040000000004000000a102
  | 8, 12 => 0x30810000000000800000000000000000002000000000080000000004000000000000000000020000000001000003004080000000002000000000200000000008000000000400000000040000000001000000000080000000008000002c204000000000000000000000000000000400000000040000000001000000000100000028404000000000400000c010200000000000000003840800000000040000016101
  | 8, 13 => 0x800000000040000000000000000e10100000000008000000000800000000040000000002000000000080000000000000002c2020000000002000000708080000310404000000000000000000000000000000800000000080000000002000000610100000000008000000000400000a820200000541020000005081000000000040000000004000000000000000030808000000000000000000040000040102
  | 8, 14 => 0x100000050404000000000400000c010200000050808000040440800000000020000000001000000000080000000000000000000200000000010000000001000000000000000000000000000000100000000008000000840400000000020000000001000000000000000000008000002420400000000020000000000000000000000000000004000000000000000000010000000000400000802040000000001
  | 8, 15 => 0x90808000000000400000802040000000001000000000000000038408000000000200000061010000000000800000000040000000002000000a102000000000100000050404000000000200000000010000000000000000000040000028202000000000100000000000000000000000000000020000000001000000000080000058408000000000000000000010000000000800003104040000000004000000e102
  | 8, 16 => 0x80000000000000000000400000c010200000000008000000000800000a82040000000002000000908100000320408000000000400000000000000000000800000000040000000000000000000200000000008000000840800000000000000000001000000000000000000000000001420200000161010000000001000001504080000000002000000000000000090808000000000400000042020000054101
  | 8, 17 => 0x30810000001840800000000040000000001000000000080000048408000002c20200000000010000000000800000000040000000000000000000000000000000000000000000000142020000080102000000000000000000008000001c20400000000010000000000000000000040000000002000001410200000000008000000000000000042020000000001
  | 9, 0 => 0x2000000000080000000008000000000200000000010000000000800000000080000000002000000000200000000010000000000800000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 37 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 37 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 650 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 650 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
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
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 2352 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2360 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576)))))) (range_split (range_split (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720)))) (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 (range_split z7_848 z7_864))))) (range_split (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008)))) (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232)) (range_split (range_split z7_1248 z7_1264) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 (range_split z7_1440 z7_1456))))) (range_split (range_split (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520)) (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 (range_split z7_1584 z7_1600)))) (range_split (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 (range_split z7_1664 z7_1680))) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 (range_split z7_1744 z7_1760)))))) (range_split (range_split (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)) (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 (range_split z7_1888 z7_1904)))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048))))) (range_split (range_split (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 z7_2112)) (range_split (range_split z7_2128 z7_2144) (range_split z7_2160 (range_split z7_2176 z7_2192)))) (range_split (range_split (range_split z7_2208 z7_2224) (range_split z7_2240 (range_split z7_2256 z7_2272))) (range_split (range_split z7_2288 z7_2304) (range_split z7_2320 (range_split z7_2336 z7_2352))))))))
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
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1060 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 1056 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1060 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784))))) (range_split (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848)) (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912))) (range_split (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976)) (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056)))))))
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

def target (x : Fin 7 → Bool) : Bool := (340266785987540832889519235603841941504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101089__k11_aux

theorem PEqualNP.Outside.V_meta_101089__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266785987540832889519235603841941504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266785987540832889519235603841941504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101089__k11_aux.upper, PEqualNP.Outside.V_meta_101089__k11_aux.lower⟩
