import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111002__k11_aux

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

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffccffcccc00cc000000000000000000ffccffcccc00cc000000000000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfaf0f000faf0f0000000000000000000faf0f000faf0f0000000000000000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffccffccfc00fc000000000000000000ffccffccfc00fc000000000000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffccccf0f00000ffff000000000000ffffccccf0f00000ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00aa000000ffff000000000000ffffff00aa000000ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffcccc00cc00ffff000000000000ffffffcccc00cc00ffff000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfef0fc00fef0fc000000000000000000fef0fc00fef0fc000000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccee00cc00ffff000000000000ffffffccee00cc00ffff000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00faf0f000ffff000000000000ffffff00faf0f000ffff000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffccfcf0fc00ffff000000000000ffffffccfcf0fc00ffff000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffccfef0fc00ffff000000000000ffffffccfef0fc00ffff000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_106
def pairsG : List (Nat × Nat) := [(10, 74), (34, 98), (40, 104), (42, 106), (66, 74), (66, 98), (72, 74), (72, 104), (96, 98), (96, 104)]
def r1sG : List Nat := [10, 34, 40, 42, 66, 66, 72, 72, 96, 96]
def r2sG : List Nat := [74, 98, 104, 106, 74, 98, 74, 104, 98, 104]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [79449922495050]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (20, 84), (21, 85), (25, 89), (28, 92), (29, 93), (68, 76), (68, 84), (69, 77), (69, 85), (72, 76), (73, 77), (73, 89), (80, 84), (81, 85), (81, 89), (88, 89), (88, 92)]
def r1sG : List Nat := [12, 13, 20, 21, 25, 28, 29, 68, 68, 69, 69, 72, 73, 73, 80, 81, 81, 88, 88]
def r2sG : List Nat := [76, 77, 84, 85, 89, 92, 93, 76, 84, 77, 85, 76, 77, 89, 84, 85, 89, 89, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [80562066379852, 89358025182292]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07cc70e601fbcdb2d7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e57ce75e737fbddb2d7ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050, 72, 76)] (by decide +kernel) (by decide +kernel) low_106

namespace S_118
def pairsG : List (Nat × Nat) := [(16, 48), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (32, 48), (34, 50), (34, 98), (36, 52), (38, 54), (38, 102), (66, 98), (68, 84), (70, 86), (70, 102), (80, 84), (80, 112), (82, 86), (82, 114), (96, 98), (96, 112), (100, 102), (100, 116)]
def r1sG : List Nat := [16, 18, 20, 20, 22, 22, 32, 34, 34, 36, 38, 38, 66, 68, 70, 70, 80, 80, 82, 82, 96, 96, 100, 100]
def r2sG : List Nat := [48, 50, 52, 84, 54, 86, 48, 50, 98, 52, 54, 102, 98, 84, 86, 102, 84, 112, 86, 114, 98, 112, 102, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [41877111985200, 77060947193940, 77129397317730]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x550055000000000055005500000000aa000000aa000000aa000000aa000140014001400140014001400140014220022002200220022002200220022550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00f003fc0ee3c0cddb2fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa9fd7af66ffc5ee3c5cddb2fff928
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (24, 56), (25, 57), (25, 89), (32, 48), (33, 49), (40, 56), (40, 104), (41, 57), (41, 105), (72, 104), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [16, 17, 24, 25, 25, 32, 33, 40, 40, 41, 41, 72, 73, 73, 80, 81, 81, 88, 88, 96, 96, 97, 97]
def r2sG : List Nat := [48, 49, 56, 57, 89, 48, 49, 56, 104, 57, 105, 104, 89, 105, 112, 89, 113, 89, 120, 104, 112, 105, 113]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [45188581517360, 80440867762280]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb53413af
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c03030303030303030000000000000000c0c0c0c000000000c0c0c0c00000003030000030300000303000003030000808080808080808080808080808080b000300030003000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31fce7ff800f00fc01f007f0db2d063800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x175fce7ffd10fadfdf5f4bff1db2d2ebd10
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 74), (16, 48), (18, 50), (24, 56), (26, 58), (26, 90), (32, 48), (34, 50), (34, 98), (40, 56), (40, 104), (42, 58), (42, 106), (66, 74), (66, 98), (72, 74), (72, 104), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 98), (96, 104), (96, 112)]
def r1sG : List Nat := [10, 16, 18, 24, 26, 26, 32, 34, 34, 40, 40, 42, 42, 66, 66, 72, 72, 80, 82, 82, 88, 88, 96, 96, 96]
def r2sG : List Nat := [74, 48, 50, 56, 58, 90, 48, 50, 98, 56, 104, 58, 106, 74, 98, 74, 104, 112, 90, 114, 90, 120, 98, 104, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [79449922495050, 90340783173730, 105932453982312, 105906784841826, 96937852940392]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbb9f7d0
  | 5, 0 => 0xc2a576ec95745bd494313c4024ac2c94
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a010101010101010101010101010101010028002800280028002800280028002d050505050505050000000000000000a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400028002800280028000000000000000004040404040404040000000000000000
  | 0, 1 => 0x282828280000000028282828000000000000000505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x327405276945832765326545
  | 6, 0, 0 => 0x327645
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x18cf1c831e6d79cc38dffe000e00fe00f800f86300000c6000
  | 0, 1 => 0x7fc07e001fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5adf1c973e6d694838dfff521f5afef4f82bf96b68425cf121
  | 0, 1 => 0x294042000ade
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x89219d1853eefe4336791b3d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_106 roots_106 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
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

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000cccccccc, 72, 74)] (by decide +kernel) (by decide +kernel) low_93

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (16, 48), (17, 49), (18, 50), (19, 51), (24, 56), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 48), (33, 49), (34, 50), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (66, 74), (66, 98), (67, 75), (67, 99), (72, 74), (72, 104), (73, 75), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 89), (88, 90), (88, 120), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [10, 11, 16, 17, 18, 19, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 66, 66, 67, 67, 72, 72, 73, 73, 73, 80, 81, 81, 82, 82, 83, 83, 88, 88, 88, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [74, 75, 48, 49, 50, 51, 56, 57, 89, 58, 90, 59, 91, 48, 49, 50, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 74, 98, 75, 99, 74, 104, 75, 89, 105, 112, 89, 113, 90, 114, 91, 115, 89, 90, 120, 98, 104, 112, 99, 105, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [107010341751394, 80381041193049, 80622465344074, 91444606546018, 44359653873968, 106967559457384, 107010591436898, 80622465331289, 80381039226969, 80449490268264]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 18
  | 6 => 68
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x19c3d3ce
  | 4, 0 => 0x9905e5fa14557c1f
  | 5, 0 => 0xec9ad9cce5ad19c7b41fb351a9da361ea392786b93978e4b91847d0e7fb9808068cc09475aa50a6d3da1b8ed285f06a32316b2a422ec51602123821b0e5f90370b431245080dfc86
  | 6, 0 => 0xfe0c827efc45a9d0f40360d2e9e206b9dfe43b56df4f4114dead62f0d9e71c99d0eb77b7ccdeb539c2e0e9d6be4972d8bce3cb19bc9bb3cbbc803c24b8f93e9fb82792ccb71ac66cb50b14dab2f3e1c2ae29c769ab0d4977a82ca8aca5102abaa0659447968965f69662dc618e2dc6118c6510fe87ed1f4e849e699d7d3b66707335fce170197eef6dc92940696640f2625ec7065cb6eefa54af1e8553da3c655192a0934d73d595497a012547dad5a8435caf9d3d5f90e037abcd05348f4f133361c57d32ea681a32c2e5302d4fcf5f2046bcea201409b61f5beff41f4c9cc915e7169a10c68f3a0e0656430868e51506f8bd64012ff42d0103a953006bb0cc
  | 6, 1 => 0xff3c51d0fefb92acfe6b19b2fe13763b
  | 7, 0 => 0xdaef8eb2da6193ead717d1f4cd1a0691c8bc1351c71ce7d4b313b80c92263c097d4e94aa739f5dad569c0c2d4e9cd50441e4e9c03f074be33ec86bce39f6e671344d27062a4cf9df23b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0a0a0a0a0000000000000000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000f0f00000a0a00000f0f00000a0a0000c0c0c0c0c0c0c0c0000000000000000f0f0f0f000000000f0f0f0f00000000f0f0c0c0e0e0c0c0f0f00000a0a0000f000f000f000f000000000000000000
  | 0, 1 => 0xf000f000f000f0f0f0f0f0f0f0f0f00000000f0f0f0f000000000f0f0f0fc0c0c0c0c0c0c0c0c0c00000c0c0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ae0e0e0e0e0e0e0e000000000000000000f000f000f000f000f000f000f000fc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000f0f00000f0f0000
  | 0, 2 => 0x3030303030303030303030303030303f0f0f0f0e0e0e0e00000000000000000000f0f00000f0f00000f0f00000f0fc0c0c0c0c0c0c0c0c000c000c000c000000000000000000f0f0f0f0f0f0f0ff0f0f0f000000000f0f000000000000f000f000e000e000f000f000e000e00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | 0, 3 => 0xf000f000f000f000f0000000f000000f0f0f0f0f0f0f0f0f0f00000f0f0000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0ff000f000f000f000f0f0f0f0f0f0f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ea0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fe000e000e000e000e000e000e000e00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f
  | 0, 4 => 0x3030303030303030000000000000000f0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f000f000f0f0f0f0f000f00f000f00000000000f000f0000000000f000f000f000f000c000c000c000c00f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0cf000f000a000a000f000f000a000a00f0c0f0c0f0c0f0c0000000000000000
  | 0, 5 => 0xf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef000f000f000f000f000f0000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0af0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0000000050505050000000005050505f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f000000000000000000000000
  | 0, 6 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f000f0f0f000f0f0f000f0f0f001010101010101010101010101010101f0f0f0f0f000f00000000000000000000f000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x8118540840034
  | 5, 0, 0 => 0x8c5400d4221430054c21062542106143521224c01422091c050884491550088003520c3800d4f088303510624e154220d30050882402d42109285508424501422061c35
  | 5, 0, 1 => 0x8419715422062565
  | 6, 0, 0 => 0x8631514364022065c5675308818c60021062455702209305608818c003608818960563c220930562063173856212189305640210624564c22066c966822062456088317285608819924560882582856
  | 6, 0, 1 => 0x886c928560886c914060882633056408189385608888630560881a124564022092856088189320640220914060887c9305609e209300600220c00354c218931564c2206303620930a385620930e1406
  | 6, 0, 2 => 0x4c220930a6a4818932864c2209300608818c167608930a5456089315140608830a1436088305003608818914b671308824c64c22063176088989300608631754562066c9385694890930566930881896
  | 6, 0, 3 => 0x8824ca006088189331608824c17064d008818964021895456bc22062456088b89305640220614360ad2066c564c818930e61893153856088b06245620630e1436088189ac567422063056088189a856
  | 6, 0, 4 => 0x88189c85608818914760866c954560883171406
  | 7, 0, 0 => 0x10088189158020624c38560881a424c15c008824c28560881b624c15c008824c1406088d4624c15d3088189305794220624c15f40881893057002206317158220624c285708818930501c220624c38570b320624c15c22261893057
  | 7, 0, 1 => 0x3708818930570ad20624c15c04c220624c6002189315158278818930570022063050da908818930570022066c9158220624c1687
  | 8, 0, 0 => 0x881893056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc66e600000000380f87f81fc3ffffff800000000660000019a80078078000000fc00007ffe000007e0780019a80380f80000000
  | 0, 1 => 0xfc7f07fffffff03ffff8001fff0078078001e30e066e666659aae07ee78000000fc7f07807e03c007807f879e3303ff000001ffc
  | 0, 2 => 0xff87f807861ccfc7ee78000000fc00fffffe003007807f801e030000007fffffffc000000000000000e07f81f83fc66e67fff9aa
  | 0, 3 => 0x380f80001fc0ffffff8001ffc007807fffffff0380f87ffffffe07ee7fe7dfbbe066e67ffffff0000e07e01f83fc7fe7e67f9be
  | 0, 4 => 0xff87f80000000ffffffff81fc3ff80f87ffffc30000007f800000380f87801e03007807fff9e330000e07f8198203f8ff8000000
  | 0, 5 => 0xfc7ee7fffffbb0380f87f8000003ff07f879fffe066e67fe59aafc66e666659aa0399198000655fffffffffe000fc00000000000
  | 0, 6 => 0xffff007fffffcfffffff879e3303f8fffff9ff3fc7807ffffe3303fff87f81fff1f81180182044ff80f80000000fc7f078000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfef7f755511024baafaff81fc3ffffffd55150392f7402aafbfc25782fd051403fe55957ffeafcb7ff6ffafffff4baafad501503
  | 0, 1 => 0xb455052afeafc01aa6a800150325782ff879e33e0e6e666659aae5feefd451503b45505007e03c25782ff879e3393ff402aafffc
  | 0, 2 => 0xda87d007861ccffffffd5515036c00bfd55000325782ff851e030000002aaeafcfe55957ffeafc4baafaff81fc3fef7f77fffbfe
  | 0, 3 => 0x4baafaff81fc3fffffffffffff25782ffaffeff4baafaffaffffe5feeffe7dfbbe0e6e66eefbfe41aaeafe01f83f4f7e7667f9be
  | 0, 4 => 0xda87d00500100ffffffffd1fc3fffffffffffff4a00907f80ac04baafafd01f036f78bffff9ef34aa2f27f81bc26ffaffd551503
  | 0, 5 => 0xfffffffffffff4baafaff81fc3b7ff6ffafffffeae6f67fe5beafef7f777759aa0108088000401ffffffffffffffe55955550000
  | 0, 6 => 0xffffd57fffffcfffffffd79f336ffafffff9ff3ff7dbfffffeffdbfffaffaffff1a01100182044ffffffd551503b455050050000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 56 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 56 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 56 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 56 then wireAt i else 0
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
  | 5 => 16
  | 6 => 64
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf9fba5baf8af1077e842d324d746220ac60bb297b36cb175a1025939996232377c95600c792be8c976db931a64b2867e6367a48261ccef4340619e0b38d0d488
  | 6, 0 => 0xf86dfaf5f832fa7df3ef82caee0e3d00edf9ddc2e9f1b767e3f498aae2a9b6aee10f016fdd4895a6d4cce91cd1a44cfacf9e9a57cc6704b5cb1180a7c5a0cef4c015c6afbfa3b037bcf948bdbad819c4ba12d2b8b37edee2b1f9aa30aa5a479ba98cc057a82368bca500a0ada22e638c9edcd3239e5d4a479e51104494c5e564936c464f904fc85d82a204fc7c11cded7373bd0371a78fe462b20a1860d528e85ebc9a965ba01ca4568834365548aee3517146764f22d4904b4ae3804819b5bd454dc4c33cf7e42b3a6bb223374f34313341d9a72c3c2ef52adad744291c484a289f2e832712f18a22ac80111ff75add18a6fbb818a4446306d6224f06381e05
  | 7, 0 => 0xe388f41bdf0605d7ce6c705ec8901368b25c8577acf257f6a097e2039c90aff190717f2f8dcd670d8048d7967dacd9be60d528e860128e285f6186d85ae762a9595bf14b4b992bdd418bafcc3a0d165434901c9631d42deb2748436a05e26ce301e41728
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x708000028400000c20000501000000001000484000004200001010000000000014040a80204000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2113122212210
  | 6, 0 => 0x9823b57398767ba74598075760005433
  | 6, 1 => 0x7363ba4770b3633a948733783b070750
  | 7, 0 => 0x7330333733333377333000337
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (16, 48), (17, 49), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (33, 49), (36, 52), (37, 53), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (68, 76), (68, 84), (69, 77), (69, 85), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (88, 89), (88, 92), (88, 120), (96, 104), (96, 112), (97, 105), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117)]
def r1sG : List Nat := [12, 13, 16, 17, 20, 20, 21, 21, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 68, 68, 69, 69, 72, 72, 73, 73, 73, 80, 80, 81, 81, 81, 88, 88, 88, 96, 96, 97, 97, 100, 100, 101, 101]
def r2sG : List Nat := [76, 77, 48, 49, 52, 84, 53, 85, 56, 57, 89, 60, 92, 61, 93, 48, 49, 52, 53, 56, 104, 57, 105, 60, 108, 61, 109, 76, 84, 77, 85, 76, 104, 77, 89, 105, 84, 112, 85, 89, 113, 89, 92, 120, 104, 112, 105, 113, 108, 116, 109, 117]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [80699505333324, 49603807897648, 111175988424788, 48500002347312]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5d61221bdb31c75feab927ca78b6345505c549113328aca9e0437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc011111111111111111111111111111111cccccccc00000000cccccccc000000033330000333300003333000033330000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222cccccccccccccccc00000000000000033003300330033000000000000000000
  | 0, 1 => 0x88880000888800008888000088880000000333300003333000033330000333388008800880088008800880088008800000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00ce2222222222222220000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5473d165732c165473b16a5473265432916547318654736165432106
  | 7, 0, 0 => 0x5473216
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
  | 0, 0 => 0xe0f87f87f0333e31999a9935ff00007ff800000ff000007ffcf00007f8678f3cc1ce666566caffffff800000000e0f80000000
  | 0, 1 => 0x1c0000066c8ff00fffff80030000e066066020000007ffffffff1f0780780fccc1ce60000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55e8faff87f0333c31999a9935ff92907ffab5caaff452affffcf0452ff8678f3cc3ce666566caffffffd5054a355e8fad505403
  | 0, 1 => 0x883c4422566c85500bad5000034428e266066020000002afab5caa170500780fccc3ce64404482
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
  | 5, 0 => 0x803701ab
  | 6, 0 => 0xce189fc0c3e03a5073bf584e7330ab0951458ca53d78b30f27f2bb88
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1a69
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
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
def pairsG : List (Nat × Nat) := [(10, 74), (12, 76), (14, 78), (16, 48), (18, 50), (20, 52), (20, 84), (22, 54), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 50), (34, 98), (36, 52), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (66, 74), (66, 98), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (72, 74), (72, 76), (72, 104), (80, 84), (80, 112), (82, 86), (82, 90), (82, 114), (88, 90), (88, 92), (88, 120), (96, 98), (96, 104), (96, 112), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [10, 12, 14, 16, 18, 20, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 66, 66, 68, 68, 70, 70, 70, 72, 72, 72, 80, 80, 82, 82, 82, 88, 88, 88, 96, 96, 96, 100, 100, 100]
def r2sG : List Nat := [74, 76, 78, 48, 50, 52, 84, 54, 86, 56, 58, 90, 60, 92, 62, 94, 48, 50, 98, 52, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 74, 98, 76, 84, 78, 86, 102, 74, 76, 104, 84, 112, 86, 90, 114, 90, 92, 120, 98, 104, 112, 102, 108, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [97059052210764, 48499950772784, 96955099918440, 110253293718114, 77095439708244, 77163890618466, 77095441150036, 97059355118666]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 50
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbb6c588d525a10bd
  | 6, 0 => 0xf7f4fd23edf4cfaee28b4b38e0379701d6936ff5d53f521ed201c71ccfcc128cc6f37fa8c349234bb9965a73adb1ba19abe7c392aa1c55f2a9922db29c47d3459482782b90c14e078eac80a88e2ce43a8894dcf884e287de7cb03c9e78a8109f7660c4f274da41bc6d8128256be170976b08504c672c3e165de930955a0c8e935204903b4b8d86624b190a204683e52e3a9f44d437c11af0365b98902f22857524ddc689233de51b1ef64d291c041e2e16aba0df139df4ce0794ed70055a1b15052925b20114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c4b9451aafb03a38a2731a4e9f0900429ea5623e8ed5037677c76deb63fab46e635d6ed160b05f56606222844900c2cb3b20f4e13960d27e34e3af232faee1db2ebb9d35183a16db
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000000000000000000154015401540154015401540154015402222222222222222000000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000111111111111111111111111111111112aaaaaaaa8282828000000000000000055005500550055000000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa00000000000000015555555555555554888888888888888888888888888888880000000555555550000000055555555000000000a0a0a0a000000000a0a0a0b55555555555555540000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000050505050505050505050505050505050
  | 0, 2 => 0x2222222222222222aaaaaaaaaaaaaaaa444444444444444400000000000000022222222222222222aaaaaaaaaaaaaaa80550055005500550055005500550055aaaaaaaa00000000aaaa00000000000155555555414141415555555541414142222222222222222222200002222000050505050505050505555555555555555
  | 0, 3 => 0x8888888888888888880088008800880111111111111111111111111000000002aaaaaaaaa802a800000000000000000555555554444444455555555444444448888888800000000888888880000000151515151414141415151515141414142222222222002200222222222200220055005500550055005555555555555555
  | 0, 4 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000155555401555554015555540155555402aa22aa22aa22aa22aa22aa22aa22aa255555555555555554444444444444444aa88aa88aa00aa00aa88aa88aa00aa0001540154015401540000000000000002aaa8000282800002aaa80002828000055555555505050505050505050505050
  | 0, 5 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000155555555555555555401540154015402aaaaaaaaa802a802aaaaaaaaa802a8055554444555544445555444455554444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10318115440c20405
  | 6, 0, 0 => 0x40c620a59804840c250a601210608f29805440c620a600318834c29803840c809460034c6202298038418808f601210318d298010318844a60103840c6098010808f280600e10318835800c620c28560040c608b29802431880876
  | 6, 0, 1 => 0x40c621f298060e10320260040c850a15804840c228060041883ca158010318878a610318808a75c07031886ca600e103202018054e10318860040c6682298010318864a600320250c29806040c808a60062023cc29805c40c620a6
  | 6, 0, 2 => 0x101031822980103188905600e10318815801080943ca60040e320229801032022a260040c8280158048318230a60040c8354298010620d3ca600e0c6202318048484608a60040c608a05800c808c280600e4840c609801031a008a6
  | 6, 0, 3 => 0x40c834a01804840c62856
  | 7, 0, 0 => 0x40c620a15840ea18808a7a440c620229c4a0318808a700318808c29849c318808a71260c620229c40c620234a701210318229803840c620267040c620229c010320228062440c620229c40c6202285710318809b29c40e518808a7
  | 7, 0, 1 => 0x40c809429801062023ca6ac40c620229c010318834a610318890229c40c620230a73840c620229c40c62022877
  | 8, 0, 0 => 0x10318808a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0000000000000e0e03fc0fe0700707300000003f00003fff000003fc000003ffe001c1cf336cd95fc007c000000000e0e000000000
  | 0, 1 => 0xfc03fffffc001c000003fffffffff8f8c3324c9a80ffffc000ffff03ff8300003867fffffc0000000fffffffffc00038001f3c38f1e6
  | 0, 2 => 0xff8f8cfffffffffe3e300000000007073fffffffff1f1fc03f01f8fc000000000003f001f3ffff1e6007073000336438001f3fffffff
  | 0, 3 => 0x7073cc03301401c1cf3360000ff838000000003f1c1cffffcd95000000ccd800038001f3f3ef1e6000000ccdb30140e0e03fffffff
  | 0, 4 => 0xffffff0003ffe00ffe03fc0ffff03f3f3ffdbfe5fffffff336cd95038380ffdbf81ff1f1fc00000000000000003c783f001f3c38f1e6
  | 0, 5 => 0xfffc00ffffffe3fffffffc0fe07ff8380fffff81c0ff1cf336fffd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe4a42aa9000012e8e57fc0fe0724f0f388922417f9290bfff56b893fc28556fffe093c3cf336cd95ff5f7eaa9285192e8e56a80a807
  | 0, 1 => 0x6c03d7aa90001c00000155b56b8db0f0c3324c9a806d6f4000a94700a08100002007fffffeaa4a947ffffffffffffff8455f3c38f1e6
  | 0, 2 => 0xdb0f0c776ddbeb6c3c30880204224f0f3ddff7ef6d171a803f01f8fe4a42fffd5ae3fd7dfbffff7fe24f0f3ccdb36578455f3d7bf7fe
  | 0, 3 => 0x24f0f3cc93341493c3cf336cd95ffebd7aa92a01ffbebcffffdfbd244042ccd912439555fbf3ef5f624e0d3ccdb32552e8e57fdbfebf
  | 0, 4 => 0xffffffffffffff6ffef7fdbffff6ff3f7ffdbfe5fffffffbb6edd76fe3d7ffdbfa5ed171a80240140935c28556fdfe3fd7dfbebcf1e6
  | 0, 5 => 0xfffe6affffffe3fffffffe4ff47ffebd7fffffafedff3ef77ffffd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 44 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 44 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 44 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 44 then wireAt i else 0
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
  | 5 => 1
  | 6 => 35
  | 7 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7e25f33d
  | 6, 0 => 0xfdfd1678f14685faee5d262be399ed5fdc71c598d55e1032d066722db6213bcdaffe837bae5a0ed7aab263cfa44baa91a419e3218d5c9d228870eb767bebb8af721a0e6b70e476ec6c4bc8626806fd8b59c88df7576f6dfb556cd20e4d2160bd47d0e34d3f58c65f321fc6b12ded25b22cc3c1982208855820b6c2f51fd30ae514e06d240bd32a63065f8dad
  | 7, 0 => 0xffa47019ce630649c9dcc0d1be7047f6a95904f9a6db65159eb586be9629d1cc91edaff88a8e20287d931250743552236b3ea2115f44859747cb630845cf79b544996c48407e18382cdfff612788069917d70c3014e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4840000a020000101000003080000384000014200000000100000000000000800042014010200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x338427463531a4493284346476524321
  | 6, 1 => 0xa49
  | 7, 0 => 0x33324423233343333243334
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 50 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 50 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 79), (16, 48), (17, 49), (18, 50), (19, 51), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 84), (69, 77), (69, 85), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 74), (72, 76), (72, 104), (73, 75), (73, 77), (73, 89), (73, 105), (80, 84), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (88, 89), (88, 90), (88, 92), (88, 120), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 73, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 88, 96, 96, 96, 97, 97, 97, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [74, 75, 76, 77, 78, 79, 48, 49, 50, 51, 52, 84, 53, 85, 54, 86, 55, 87, 56, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 50, 98, 51, 99, 52, 53, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 74, 98, 75, 99, 76, 84, 77, 85, 78, 86, 102, 79, 87, 103, 74, 76, 104, 75, 77, 89, 105, 84, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 89, 90, 92, 120, 98, 104, 112, 99, 105, 113, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [80570689538636, 51811387335218, 47396194707504, 111356848654946, 80398286205017, 97059371961674, 111184613355604, 91565638372436, 78267714646114, 80466737246313, 80699338148456, 50707581588784, 80398286336089, 80622532316234, 42980935357488, 50707615537456, 91461853524066, 49603807897648, 78199263080532]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 63
  | 7 => 600
  | 8 => 346
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb19142eb
  | 6, 0 => 0xfdc9b3a0f645a314f0e7c28ef0b0f64ae704dad0e3771fc0e18cdc65df4548b4da454fa9d58ea666d539bd9ad0aba58ac14e5045c0d5dfb7be512f3fbb431585b96108cfb867a100b0029b8caeb63b19ae5aedfead9ee7dbac0cf961a8c8525ba88b9425a4ac64c4a2a455129d141a2c98e656b798c7fb428cdb9e19890e09fe8732e8387da667b37aef81677a6bffae7825a702720da31a6fe1b8465d54dc6b5c4808005c3e2d705730dc3751c871dc50e94ffa50d08e074938c12a478f41513c17c758390b7d753701c3712da9c48b2c78f48c28668a5721d2328b17f6bf5a177d525a16c4696a09d96811077eb0bd0673bbc60239c64c01c6b552
  | 7, 0 => 0x1c355ec21bfc3ee21bb52a8d1baa94c31b4ae3291b2429571a5e9e631983e46718b82046179f56e0177db4111779615f175e0d3116d2a80516995465158ea45c1570a5ab15611b67155cd01c14e9bf22147ae8ee13aface313675ed81361064e124a94ac1092fa65107ee1450f4dab8f0e9ae28d0e68cf550e3a65150e262e370daa57250d683f020d634f9d0d07549a0c8d03de0c5044100b37ca880ac27edd0a899ff40a81360c0a03363809ecdd2d09cbe13e08b11dd40891d3ec087b95a0087b508f07afb53306e6a5af06a874ac05b0d54a05356f3f03f8ce1902f1555c02793894024a68570217f6ea01d9bbc60184448500e6e35400d3b94b00bd3370
  | 7, 1 => 0x396f1cf4395d73d2381509df37f67cd137d1d90237737a3936761c5d35d31eca3504a78034b1ebf234126f5e33dc524a3315346132fd2d27328181fc327a3587325fc7243212c75c318250eb312906ef30c18748300855542f3605002f1cdf502ec3067e2ea2529b2dfeff862dd1e7c02bef5f272adb17f529e3487529c92c4f299decba293a71f928b48a2f2839bed827eb5c75279dba682773b8db275bfc03274327e3272ca486270a080327081a1825c134f625b1b486245a8f77244f057324226c1b236e290822d29187223b41332220601b2109cec1209fd9b11fb278471f459c611e6bce7c1e51b2561e40eba91e22fe391df8bd821cf6aac91cc244df
  | 7, 2 => 0x523ac7af51ea0e22508fed59502950cc50216f3b500047f24fe731ea4f594f494eb5fc344e890bdc4e6491014deb255e4d7ce0cc4d745a754bec6c984bea8d404b93572b4b5bdbda4b4d97c54a77870c49fd1e33498c6bec496b86dd496638ed493c11254935f30748a55667485b9b8f48471d16483633aa47fa249147e3a13447c104b14776b23b471a17ac4634331746250cd2436df6ca434e2aa4426691544234e402419026f040d2088b4074f29f406732c9405a00c33fe461e13f8ec7693ea2494b3e7ea2cb3e60d2653dff59f23df1af803d8a41553d6d90453d3953f53cf23fa03c6c273b3be4e7613b997b553af7f12a3abcb91e3aad92d939ab11f4
  | 7, 3 => 0x6e93a4626d5cf94d6cf2899a6bf5dc346bd7c96d6bc2002f6b12ba756af45aa56a43689a698375266931d8966929db1068fe19c46817639e67dfa9406747949566f00f7066e9484066dc0980667258a865f834e6656a310665148ae76482279c63f6989a63eb3f7b630a18df62f2ad8e62e3bf6262551a0361b207b2612176f460171ebd5e248cf35e240f755da93c4e5d04cb7e5cf3b5ca5cc566b45c6f06355bfa40e15bf9ce315beaa7ec5bd01a9c5b9b31fa5b71ce475b6903ba5b648f875b2f385c59b96e77593190ac58d23770587f1ea15830b5a357ef206b571f67065676f0ec54f4a9f954c96c0c5455a11553d021ab53b74a9a53387eaa530a146a
  | 7, 4 => 0x89e8d54489d827e989517772883da61f881f9cfd880cee8687af6dbb875cc5a7873df43686e9adc2865fd64585a1636784c119b2848f9194847892e484629952845e76be840328a083bb23a983337b938266625e82649a208255a15a81c1eef58168d1ec7f7b54437e70ae527e1cc0b37dd76e347d475ee27d2177ed7d0d2faf7cff4c067cc62c267ca1a49a7c9094a27c09507f7be6350a7ba719f27b0af8cf7a939a467a1a57b179f31e1879bc33b47918179b78b1654178a61d19786ac26e776d562d76f2570576e2099a754e146e751f57d873ec8ea57372886072045d5271e9d2a1713c407e71191aa970bf0e7c708c04e06ff9f4c36facc9a36f0c8e90
  | 7, 5 => 0xa56f79faa52e01a8a5112a3ca3f671d0a3ea7841a3b43106a3307e98a29fa9b3a278eba3a1a3e4ada1805d3ea14e09a6a0c97d86a0ba5741a09bb0449fe9ec669f73db939f7181e09e176ecb9e0341399cb6e0b29be130f59b92527f9b77801d9b7673659b0d9c679a9c48d39a8db0ae9a552cae9a383f6a9a03611b9964da9a995eda829921bf1c9886f9ef981f8bc49799064897462e21974009a196ec295d96bb73419672941d944b299c93fa07e79329b468929ff4d2926503fb92562fbc91d10b019069b6fc8f7062738f4736618eb62a0d8e0bc07a8de760898dc931fe8d32f1478ce6217b8ccaae4e8cadea3e8c4661908c2d8d838a891d6489f3052f
  | 7, 6 => 0xc17e92afc17153efc0ec9831c0c99b53c047c27ec02a7d50bfd37632bfd151e2bf0d2c90bcc5cd1fbcb49530bc2e7ccbbace1b3bbacbd0f8b9b17a84b94cd0e8b8f8f515b8c3dad5b87796e4b8342741b6d0dfbbb5e996d6b56f331db55bb435b54488cab5371cfab4b86120b4098ec8b3dd09e5b23aac22b20a6775b1a6cc0fb0eb5c7fb0275f21af6debc9af5456ffaf24759caed3ceb9aec6d0e7ae11f8d5ad49e388acbd1471ac9d4b7eac9565f9ac82173dac5bd2c7ac132a3dabc3169aab401a12aaf7b587aa9420a4aa721cddaa1d5a1ca9f31830a9e43a3ca940e727a92d13a9a736751fa6eefa16a681b707a6586015a60106a0a5f12649a5bae45c
  | 7, 7 => 0xd79fc674d72c8f8dd725df11d71006a7d6711ffdd5fe0f03d545c405d5221d85d43ee6d4d42dbc0fd40d082cd3a10dfcd331080cd2866056d275bea4d202a09cd144a0a0d0916c12d06dcc28d066fb3cd0563805d04e8caed045cd86cf765337cf007eb0cec6b64cce26e691cded4e43cd7581b5cd74111fcd2dcdf1cd12cf75ccb0237dcc7f1d10cc669e25cbd1019bcbaf31f0cbaeb235cb37e1d1cb214f4fc8b64216c8958e33c83d4718c8299403c813aa97c7a5f6c4c7a59af4c66150c4c5c826eac537b917c53386e3c5330afec4e97dd7c4ce538dc4a27a40c45e17b7c42072cbc3aba13ac38904b7c3246cf4c292d9e1c23759ecc1dcdf04c1d8c557
  | 7, 8 => 0xf66241cdf5ef30d3f5d73308f55c3f52f4c4b163f4c404daf48dc47df46e1d1ff43bbc7df3f85725f380d692f16bc5caf11a2739efeb3a30ef5f6388eefe3d26edbf1e98edb1d2a7ed853575ed5dcd7aed4a3ecaecfd5002eca9b022ec0c0acfeb477ce2eaec18d4eac969e7eab89a10e9d2a346e94c8ae1e5ea07ace5d3c32de55976eee52c8696e4d0d922e485ba91e473c037e4205b86e2a40986e28e07fae23a58aee1e899f6e02fe6a6dfdd4bbcdf565032df48d121dea88205de538ab3de50faa1de096a95de02e232dd6b91dedd4c2fc8dd455094dc6a99cfdc33cd8bdc198727dbbbd8b2db60e298db5d878ada1b93c2d9ec8cf9d920fb9fd8b3a6c1
  | 7, 9 => 0xff7f6ccdfe8e9fb3fe756334fd3cf676fd03d696fcf489eafc792c06fc6db308fc5978d2fb5e3d05fb44f4a7fb1b8d44facd4e5ffa6d2ca9fa06cc4ff9f6ba5df9573119f8d54773f8cce7b9f88e1954f874c9fbf7c4f1aef7ae3510f6767b64
  | 8, 0 => 0x30f8a76830bd70412ecb0af82e8161812e4ff8b42de250752d8fa4172d5eedfb2d137bb42c54b4db2c07c3d52bef5f272b61d0852ad6a3842a23fcd82a134ad928f9aa7628e43b1e28d33cda26e916e92603f20d25ece7b725eb3ab625cf8ed225050bbd2456a363242898c8211ed87820d44a151f5f298b1ebe6d631e52e8751d6cc1251cf51ab41c8ec76719056fde18275124179e92531783eafc168f19c115c9f8f4155cd01c13e03d4013b0aa6913525e1413451f5412034bf41134d98b10cf47f71088948f105fae6e100673930d8df5e50b179fc80b0609310a1fa6d6072f7f9a04372296039fa6b502c61e3b02794b780163536b00672439001a2430
  | 8, 1 => 0x5fdbcaf95ed814615e46c38d5e10b92b5d220a4f5cf92bd15ccd19515bd7019d5a659f515a4f1bf45a3189ca5a2c7f71595bcad858afec95587c401156bc14ea555817c95464510053580fea52993f32528823fa528778155214412e51b693ab5193eedc4ef8d9b44ed7a1fb4d5b0f1f4d2c78994bda97b44b7de2204a80849f48c49ed048812873485d3356484a46c948262bfc4747e7a84729fcca45c7f05644a1f912431145a44210a9cf4129e34b400668273fb6052e3ea9d6383e8e344a3e70b6583db6d5af3d6ce5633d09ae7a3c47a3c83b6409d33ab90383394fb8b4351f4ba534a6bbf33380ffa7331bd8e23271372f326090e231b11721316461b0
  | 8, 2 => 0x8cf9d90f8bf9ac1f8b485b348b46ae338b313f378b1197d98a59084f887fc317873a7812869920c38679d8ee84554d618379858d8335bccb82912c5381a0fddb81825f16815e91d78096d1e380761e00800a23d07ee18e567e29b6107dd906fd7caee35a7be224367b6994847a915ed17a4a86af7947844078ddd3687824a81777a9b5ef7761408c7719b25a7656ba3b74a65cec740f0c9873d65445739aba4d72b23c17709007b37014b70e6e9f6f316ddf391b6dd00a476d7021b16ccba2d86c53776b69a020e9697b9b7e6734e6cc66a00faf6633c4bb66337e2b65c297b665a3f96a6252acaa623d59bb61f8a7b861c4ca0961437d3a612176f460de9ed7
  | 8, 3 => 0xb6cc9902b6b9fdb8b655f301b5fea94eb55cf615b4e46663b4c678f3b36f1e86b3294770b2de2e72b2aee19fb1b9b89cae97cbcaad512624ad3ccf1facfa78fdac857047aba938e9aba72f48ab8d39dcaaf8f363aaab0016aa2928b5aa048108a69ea38aa6132c8fa53e5d47a50c4a0fa4dddfcfa2856c09a22ad984a12d1aaea0996627a01ea3699e80c2f39c8471599c702a6a9c5450049b2729919a1ae87b99f353819994d01699563c299953801d9917c93398ede3119856c76d98183d3a97c1956c97a08bf0973ed5bb971d1063971b78fa96bfd52d93ef512a936e5d7d92251e76913ca0a890f3b9b0903fd50c9016997d8f0d1f5a8e51afca8e158a82
  | 8, 4 => 0xeb6e52dfea5ac554e9f35729e5443967e5439b84e4ee52bee3db6be9e27ec387e06c94e1e0197569dffc3c88dff6d8e6dfdf8bdfdf7e4a35df632782deea97d0de1a2cf5dd999779dd2676c2db8dcdb0da117184d9997548d95c10dbd8bf007fd863f1f0d833a1aad7575791d64c5e49d6324223d4f48d21d4a2d4acd4a1fb70d4555e61d4289873d3dcceafd395ba5ad134612bcf7e006ace99f78bcd6a2309cd1d64afcd1adb1fcc5e2bf6cc498e70cb9ed109cb61fcc4ca6f605dc8056c20c5c05a0ac57e8c6bc4d96a24c4c3a943c4068671c397ce49c2e1d632c292d9e1c2054b3fc1c7c6d9bf05185fbdab94d2bc61b383bad1e529b8c3dad5b8a6039a
  | 8, 5 => 0xffa1947eff11ddb5fea82cddfe1aa226fcfd74c7fbd7cab9fbb805a1fa3b72c5f891dd94f855826cf80e543ff7e6fda7f7c4f1aef7705476f5d284e5f4e5aef1f44cb708f39a63bcf2a3282df28e22a6f2301733f1551f9cefd70c9eeef680fbee43f5cfec628b55
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eac004ad6aa83b7fa904481bd867a87587be7163e51755fe34328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e0a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffff0000fafa0000ffff0000fafa0000ccccccccccccccccccccccccccccccccfffffffff0f0f0f00000000000000000ff00ff00ff00ff000000000000000000
  | 0, 1 => 0xffff0000ffff00000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0ffffccccfefeccccffffccccfefeccccffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ffffffffffffffff0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 2 => 0x3333000033330000333300003333fffffffffafafafa000000000000000000000000ffffffff00000000ffffffffff00ff0000ff00ffff00ff0000ff00fffffffffff0f0f0f0ff00ff00f000f000cccccccccccccccc0000000000000000fffffffffafafafafffffffffafafafaffffffff00000000ffff000000000000
  | 0, 3 => 0xffffccccffffccccffffccccffffcccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffccccffffcccc000000000000000000ff00ff00ff00ff00ff00ff00ff00ffffffcccceeeeccccffffcccceeeeccccffffcccceeeeccccffff0000aaaa0000ffff0000ffff00000000ffff0000ffffeeee0000eeee0000eeee0000eeee0000
  | 0, 4 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaeeffcccceeffcccceeffcccceeffcccc000000000f0f0f0f000000000f0f0f0f0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffeeeecccceeeeccccffffccccffffccccffff000000000000ffff000000000000ffffffffffff00000000000000000000
  | 0, 5 => 0x33333333333333333333333333333333000033331111333300003333111133330000ffff0505ffff0000ffff0505ffff000000000f0f0f0fffffffffffffffffffff00000000ffffffff00000000ffffff00ff00ff00ff00ff000000ff000000ccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000
  | 0, 6 => 0xffffffffaaaaaaaaffffffffaaaaaaaaff00ff00f000f000ff00ff00f000f000fffffffffff0fff00000000000000000ff00ff00ff00ff0000ff00ff00ff00fffffffffffefefefe0000000000000000ffffcccceeeecccc0000000000000000ff00ff00fe00fe00ff00ff00fe00fe00ffffffffff00ff00ffffffff00000000
  | 0, 7 => 0xcccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffffffffff00000000ff00ff00ff00ff00ff00ff00f000f000ff0000ffff0000ffff0000ffff0000ffffff0000fefe0000ffff0000fefe0000ffffffff0000000000000000ffffffff00ff00ff00ff00ffffffffffffffffff
  | 0, 8 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffffff00000000ffffffff0000ffffffffffffeeeeeeeeffffffffeeeeeeeeaaaaffffaaaaffffaaaaffffaaaaffffaaaa0000aaaa0000ffff0000ffff0000ff00ff00ff00ff00cc00cc00cc00cc00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffffffffffff0000ffff0000
  | 0, 9 => 0xffffffffff00ff00ffffffffff00ff00ff00ff00aa00aa00ff00ff00aa00aa00ee00ee00ee00ee00ee00ee00ee00ee0033333333333333330000000000000000ffffffffffff0000ffffffffffff0000ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ff0000000000000000
  | 0, 10 => 0x555555550000000055555555ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f00000000055555555ffffffffffffffffffffffffaaaaaaaa0000000000000000ffffccccfcfcccccffffccccfcfcccccf0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccccccccccffffffff
  | 0, 11 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffeeeeeeeeccccccccccccccccaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffff00ffffff00ffff0000ffff0000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ff00ff00ff00ff00ffffffffffffffff
  | 0, 12 => 0xffccffccccccccccffccffcccccccccccccccccccccccccccc00cc00cc00cc00fffffffff0f0f0f0ffff0000f0f00000eeeeee00eeeeee00eeeeee00eeeeee00cccccccccc00cc00cccccccc00000000000000000f0f0f0f0000000000000000aaffaaffaaffaaffaaffaaffaaffaaffffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 0, 13 => 0xccccccccccccccccccccffffccccffffcccccccccc00cc00cccccccccc00cc00ff00ff0000000000ff00ff0000000000ffffff00f0f0f000ffffff00f0f0f000ffff0000fff00000ffff0000fff00000ffffffffeeeeeeeeffffffff00000000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0f0faaaaffffaaaaffff00000000000000001111111111111111111111111111111100000000ffffffff00000000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee0000eeeeeeeeeeeeeeeeffffffffffffffffffffffff11111111ffffffff11111111ffff0000ffff0000ffff0000f0f00000
  | 0, 15 => 0xfafafafafafafafaffffffffffffffff00000000555555555555555555555555000000ff00ff00ff000000ff00ff00ffccccccccccffccffccccccccccffccffffff000000000000ffffffffffffffffaaffaaffaaffaaff0000000000000000fffffffffafafafafafafafafafafafaaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 0 => 0xff00ff00ff00ff00ffffff00ffffff00ffffff00aaaaaa00ffffff00aaaaaa0000000000111111110000000011111111fffffffffffffffffffffffff0f0f0f0ffffffffffff0000ffffffff00000000ffffffffee00ee00ffffffffee00ee00ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffff
  | 1, 1 => 0xfffffffff0f0f0f0fffffffffffffffffffafffafafafafafffafffafafafafaffffff00fff0ff00ffffff00fff0ff00eeeeeeeeee00ee00eeeeeeeeee00ee00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffccccccccccccffffcccccccccccceeeeeeeeeeeeeeeeeeee0000eeee0000
  | 1, 2 => 0xffffffffeeeeeeee0000000000000000ccccccccccccccccccffccffccffccffffff0000ffff0000ffff0000aaaa0000f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffff00ffffff000000000000000000fffffffffff0fff0fffffffffff0fff0aa00aa00aa00aa00ff00ff00ff00ff00
  | 1, 3 => 0xffffffffaaaaaaaacccccccc88888888ccccccccccccccccffffffffccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111110000000000000000ffffaaaafafaaaaaffffaaaafafaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffcccccccccccccccccccc0000cccc0000
  | 1, 4 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffccffffffcc0000000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ff00ff00ff00ff00ff33ff33ff33ff33ffffffffaaaaaaaaff00ff00aa00aa003333333333333333330033003300330033333333333333333333000033330000
  | 1, 5 => 0xeeeeeeeeeeeeeeeeeeeeeeee00000000ccccccccddddddddccccccccddddddddaaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f300000000000000000000fffffffffffff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff
  | 1, 6 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300ffccffcceecceeccffccffcceecceeccffffff00ff00ff00ffffff00ff00ff00ffff0000ffff0000ffff0000ffffffffffccffccaa88aa88ffccffccaa88aa88fffff0f0f0f0f0f0fffff0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 7 => 0xffffffffeeee0000ffffffffeeee0000fffffffff0f0f0f0ccccccccc0c0c0c000000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0fffffccccaaaa8888ffffccccaaaa8888ff00ff00fa00fa00ff00ff00fa00fa00ffffffffffffffffffff000000000000ff00ff00ff00ff00ff00000000000000
  | 1, 8 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffccccffffccccccccccccccccccccffccffccfcccfcccffccffccfcccfcccccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 1, 9 => 0xffffff00ff00ff00ffff000000000000ff00ff00ff00ff00ff00ff00ffffffff000000000505050500000000050505051111111111111111ffffffffffffffff0000000000000000ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffffccccccffccccccffccccccffcccccc
  | 1, 10 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabbf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffff0000aaaa0000aa00ff00aa00ff00aa00ff00aa00ff00aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffff00ff00ff000000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 1, 11 => 0xfffffffffffff0f0fffffffffffff0f0ffff0000f0f00000ffff0000f0f00000f0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000fffffffffefefefefffffffffefefefe00ff00ff00ff00ff00cc00cc00cc00ccffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000
  | 1, 12 => 0xffffffffffffaaaaffffffffffffaaaa0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000000000000000000000000ffff0000ffffff00ff00ff00ff00ffffffffff00ff000000000000ff00ff0000000000ff00ffccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 1, 13 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f00000000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffaaffaafaaafaaaffaaffaafaaafaaaaaff0000aaff0000aaff0000aaff0000
  | 1, 14 => 0xffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffccffffffffccccccccffffffffcccccccc0000ffff000000000000ffff00000000ff00ff00ff00ff00ee00ee00ee00ee00ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 1, 15 => 0xffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffccffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff0000ffffffffff000000ffffffffff000000ffffffffffffffffcccccccccccccccc
  | 2, 0 => 0x3300330033003300330033003300330000ff000000ff000000ff000000ff0000000000ffffffff0000000000000000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff000000000000000000333333333333333300ff00ff0000000000ff00ff00000000ffffffffff00ff000000000000000000
  | 2, 1 => 0xff00ff0000000000ff00ff0000ff000000ff000000ff000000ff00000000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc
  | 2, 2 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffffffffffff0000ffff0000ffff0000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x206c18070e0298081b0601c1400602030340b038298080b038080c1960202c0e180b82980803058081401607010180b0b04981c03058082a0a6060500e02030298080c098080c00607010060b050498220406008020060801c04060780181c0406830160a60481c04060280181208038080c056
  | 6, 0, 1 => 0x80a80e020303d852040602c0e28602030042700801818020305402006020300e260e02980803058084a0a6118103e0b038618080c030040012611810360c0581d8081f03860380a6020080c24008018460411030160761081c0406100018080c0f008020060207c0e18050018080c038783a006
  | 6, 0, 2 => 0x20306c02030d58080c038080c346020301602008a181c040602c043360701018020b0018080c0581c143260203010020300581c04060c4040a61803016020300581c0401808380a607010060b178298080c0581c5c0a60701006020500181c04058085a0a6160101802030018560b038080c0a6
  | 6, 0, 3 => 0x80c030bc02006070103e0b0c0298600c0101802006020307802030058083b038080c0a607010740b0102981c040d830160a60602c0e02030e587004060080c0160f82c0e180a8298080903818001261b81018020080181c040680c160a60d83016070a8298460e0200c16026
  | 7, 0, 0 => 0x100e1e01070480a7000108e0b03860040a700118180b038080c0a700114080b03808480a70008c080c0581c044470008c080c2182c0e027000a446040602c0e1e70008c1c04060080c007000dc080c03808840a70008c080c2082c04067000dc08400581c040f70001018071f818380a7000dc1607010902a0a7000f81c040602c040a7000441c0406008380a7000f4120b038080c057
  | 7, 0, 1 => 0x10180b03828a612700010360c0581c040a700010180b2701c5e0a70003808520602c0c0a70014446370203016027000101607220901412700010180b039400c0a70013c080c2701c040a70008c1c040602c0c2f7000103e0c0581c9a0a700010160703090144c700010180701070142870012c084a0581c040a700000081f0581c300a60001092070101848007000101807030bc14487
  | 7, 0, 2 => 0x18010b60c038080c0a8000103e0b03878480a70008c080c038080c0070008c080c0401c040670014452040602c0c0a7000b0080c058080c0a700010b45903878040a70008c080c0581c9a02700160080c038185e0a7000a47c23020301607700010160701090ae0a7000a446040581c0c2470008c08560602c0e0270008c1c04060080c1c70008c080c059540406700150080c0581c040a7
  | 7, 0, 3 => 0x1018490381800127000100e061202800127000300e1e01054140070001018070117c380a700010180b03978040a700038080c150080c0a7000a46e040602c0e0a700160460e020300406700030160701054145370008c080c0581c7e06700010180b0f0084a0a700010180b03974040a70002c0e02220902a0a7000103e0c0581c142870008c220e020301602700010160701170480a7
  | 7, 0, 4 => 0x10180b0395c1412700144080c05878040a7000101602030904a0a7000386e0405808480a70008c080c038080c48700038080c058084e0a700010180b01018146270008c080c0581c0428700038080c01184380a7000f41807010180a007000dc080c038bc140070008c080b03878042470008c080c3002c0e027000f41808038080c0570001018070117c1448700010184a0380814007
  | 7, 0, 5 => 0x38080c0580814167000101807330181400700030160703054144c700010184a03808380a7000e0080c038185e0a7000108007010181e007000100e060e09014127000101865058080c0a7000309207010182a007000300e1e010702a0a70001c040612054140070008c080c059380e02700010180b03990040a70001018070303c0012700010184a0581c5e0a70001018073181814007
  | 7, 0, 6 => 0x10b4590381814127001444604060080c0070008c08690602c0e06700010120b03878040a700010180701018d0007001447c040602c040a700010800b038185e0f70008c080c3382c0e06700144080b01018480a70002c0e06178902a0a7000a4460c0581c0c15700010180b039845e0a70016046040601c04067000f846040581c04247000f418070101838057000dc080c038bc380a7
  | 7, 0, 7 => 0x38080c05808145370013cda0701018480a700038080b01110480a70008c6e040601c0400700038080c0182c040a700010d80c058080c0a700010180b030941412700038086b058080c0a7001a8080c0581c040a700010180733018380a70007c180b038782a0a700010180b010180200700010800701018380f700010180701184144870001c04060e0902a0a70003020070101814007
  | 7, 0, 8 => 0x1c846040602c0e027000f846040602c0e127001c4080c0581c040a70008c080c2502c0e02700030200701018380a7001444604060080c1c700168b207010182a0a70008c080b03818481270008c180b038780415700038080c0f0081400700038080c0101802007000380870058080c0a700010180b039bc0c0a70001018073701814007000300e060a828001270014446040602c0c2f7
  | 7, 0, 9 => 0x38080203090140070008c080c0581c0461700010820b01018480a700010180737018380a7000300e060e054141270008c6e040601c041c700010180b03808f00a700144080c058181412700010180b01018ee0a7000e046040601c0406700010180b0380814767000101807011d41400700030160701018e80a700010180b039cc040a7000a4080c03818140070008c6e040602c0e2f7
  | 7, 0, 10 => 0xdc080c0580814017000a4080c03818380a700010180b03808fc0a70008c080c0581ccc06700010180701018fa0a7000f8460c0581c0415700038080c05818144c700010180b039f00c0a70008c080c0380884067001ec080c0581c0406700160a223020300406700010180701070147a70008c1607010184815700010180b3c954040a700038080c248080c00700038080c0f008380a7
  | 7, 0, 11 => 0x10180b038090a0a700210080c058080c01700039060c058080c0a7000dc080c1501c040a700010120b038181412700208080c0581c040a700038080c05808ae0a700038080b030bc480a7000a4460e0203016067001604637020300e02700010180803878040a700204080c2701c040a70020046040602c0e02700144180b010182a0a7000101807011d4380a7001fca2230203016027
  | 7, 0, 12 => 0x241607010182a0a700010100701018480a70008c088a0602c0e027000103e0c0581cea0a700011120c038181400700010160726808480a70003016070c0082a0a700010180b03a20040a70016052040601c0c0a7000001c040182c040a600038081f0602c3c0a70008c08870601c04067000110c0c0581c040a70008c18100581c0406700038080203070480a700010165501018480a7
  | 7, 0, 13 => 0x8c080c05a400e02700038085a2c8080c0a700010180b03910141270008c1c040602c3c0270023c080c058080c0a700010188e2082c040a700038088d060080c0a70001016071f818480a700010180b03a30040a70008c080c0581cdc0670008c180b038182a1270001018070122c140070001018070f00814487000f8080c0380814007000441c0405808480a700038080c0302800127
  | 7, 0, 14 => 0x100e020309014487000f8080c03808380a700038080c0307014127000381802030541400700100200b038080c0f700160080c03878040a70008c080c038185e007000101607010901428700011120c03818380a707010180b0101814928000f8080c0581c5e0a700010c00b03808480a7000103e0b03878300a700244080c1b0080c0a70008c080c0581c04757000a446040602c0e067
  | 7, 0, 15 => 0x10180b03809340a7000101808038181412700030160701019320570001018074c0181400700010164e03808480a700010180b038081497700010180b03a580c0a7000dc08950581c040a7000f8460e02030160270008c080c4a02c04067000301607011102a0a7001c852040602c0e0a70008c1c04058080c247000441c040182c040a70008d26040602c040670001018070122c380a7
  | 7, 1, 0 => 0x1018074c018380a700010180b03819400a7000301607268082a0a700010180b038093e0a700010180b038192412700010ce0b03818480a70008d3c040602c0e067001607c040601c040a7000381802030702a0a700010180b038093a0a7000101802030280200700160080701018480a70008c080c038185e1c700010180b03808149c700038089b0602c040a7000441c040602c14127
  | 7, 1, 1 => 0xdc080c2481c04007000dc080701090140070008c1c040602c0c127000101802030701401700010180b5101c040a7000380809058080c0a70016046040601c0c2f7000e0080c03878040a70001018070302824487000441c0c058082a0a700010180b03819420a70008c08890602c0e0670012c4207010181400700010180b030bc1401700038080c05860040a7000301007010182a0a7
  | 7, 1, 2 => 0xdc080b038bc480a700010180b038080ca67000a446370203016077000301607010541428700040160701018140f70029408a40581c0406700010800b03878040f70002c0e1e010902a0a7000101807308bc380a700010180b2701c14127000dc080c0581c144c70001018a3038080c0a7001445223020301606700010182a038185e0a700024160701018140570008c080c0581c048b7
  | 7, 1, 3 => 0x38080c05808880a70008c08ac0602c0406700010180b558080c0a7000dc080701070480a700010180b038080caa700010180b548080c0a70008c1c0c058080c15700010180b540080c0a700038080c058080c3570001018070129c380a7000e0080701018480a7000300e02030541448700044080c05808140170012c420701018380a7000f41607010184805700160080c0381814127
  | 7, 1, 4 => 0x11660b038080c0a7000dc080c0382800127001601807010182a0a700010160733018480a70001018b20581c040a7000100e0221018480a700011620c01018140070008d60040602c0e0270008c080c0581d3006700010180b03abc040a70014446040602c3c02700010180b03ab8040a700010160701184480a700010180b038782e0a700030164e038082a0a7000101807012b4380a7
  | 7, 1, 5 => 0x11620c01018380a700038080c040080c0a700040160701018480a7001444604058080c24700038080c05934040a70001018b50581c040a7000dc080c058084a0a70008c080c1501c040670008c08b40601c0406700010184a0581c1412700038600c058080c0a700010180701028a6007000dc085a2c81c040a7000100e02220901400700010180b098080c0a70008c080c058080c017
  | 7, 1, 6 => 0x10800b03a600c0f70001018070107014537000100e0222070480a70008c6e040581c042470001018070101840007000dc080c038701412700010180b038bc14537000dc18070105414007000101607012dc480a70008c080c03808c21c7000a4080c0581c3c0a700010180b038196c0a70008c96210581c04067000101607220bc480a7000e0080c0381814127001447c230203016027
  | 7, 1, 7 => 0x10180b0380814bd700010180b01019780a7000e01807010182a0a700010180703028004c700038080c058081428700011760c0581c040a7001446e040602c040a700038080c05ae8040a700038080b0f008480a70001018b95c01c0406700030940b038082a0a700010800b038181e12700010160737018480a70002c0e06120541412700114080c038081400700010180b0398414127
  | 7, 1, 8 => 0x38080c05938040a7000301607011842a0a700010160701304480a70001018070115c14007000101849038185e0070001016c001018480a7000100e061789014007000a446040601c0c00700010802a038080c0f7000a47c040602c0e0a7000dc1807010702a0a7000101607011d4480a700038080c0101814487002fc080c0581c040a7000a4080b03818480a700010180b012f80c0a7
  | 7, 1, 9 => 0xdc08090581c040a7001601c04060080c0a700010180703070144c7000103e0c03878140070008c08b10602c0406700038080c6282c0c0a718010b40c038080c0a800000080c01018020060008c080c6202c0e067000300e02210182a0a700010b20701019860a7000f4080c058080c01700308080c0581c04537001001607010182a0f700114080c03808380a70014446040602c0c127
  | 7, 1, 10 => 0x114081f0602c0e0a7000101807010181448700010b44a0581c040a70008c080c038780400700144460c058080c15700010180701070ae0a70001018c80581c3c0a7000100e0617870480a70008c080c6382c0e0270008c080c0581c04537000a446040601c0c1c700030202a038080c0a70008c080b038088824700010180b038798c0a700010180b038bcae0a70008c6e040602c0e127
  | 7, 1, 11 => 0xf8080b03808480a700038080b03090141270001018cf038080c0a70001018ce038080c0a700010b459038185e0a700038080c058099a0a7001605223020300e067000101807010183a00700330080c0581c040a700010180203094140070008c6e0c0581c04157000386e04060081400700160080c6581c04067000103e0c03878380a700010180b03b28042870001018c9038080c0a7
  | 7, 1, 12 => 0xe01c04060080c0a700010180b03809a40a70008c080c0581c0c4c7000301607011d42a0a70001018070101814d17000f846040601c04007000a4180b038182a0a700010180b030bc4a0a700010180b03878141d70008c080c03878041c70008c0807010184800700010180b03809a00a700160080c038080c0a700038080c2502c040a70001016070122c480a70008c8a040602c0e027
  | 7, 1, 13 => 0x8416070101814207000381602030902a0a7000f846040602c0e2f700010180b0f008140170008c080c0581c0457700038080c05808c20a70001018d40581c040a70008c080b038185e24700144080c0101814007000300e061785414007000101802030704a0a70001018b9038080c00700010180b03808be0a7000386e0406008380a70001016070134c480a70023c46040602c04067
  | 7, 1, 14 => 0x1018d701018380a70008c081f0602c0e1e700044080c058084a0a700010182a03878040a700010180b03809ac0a700144080c058185e0a7000f846040601c041c7000f4080c0581c045370008c080701018382470016046040601c3c027000dc080c0401c040a7000dc081b0602c0e0a700160080c038080c00700038080c011080c0a700010180b6a8080c0a7000380840058080c0f7
  | 7, 1, 15 => 0x101849039980c0070008c080c0381800127000101602030901401700010180701019b40a70001012070101814007000101208038080c0a7001c8080c0581c040a7000f8080c0581c1412700010180b038080cd9700144080c01018380a7000300e06178702a0a70001018b9038080c1c70001018070c00814007001c85223020301607700010180701019b00a70001016074c018480a7
  | 7, 2, 0 => 0x10180b03809c00a700010120b038185e0a70008c080c058080c2570008c1c3702030160270037c08de058080c0a700010180b6e8080c0a700038600c010181400700038080c1e0080c0a700010180b03819b80a700010540701018480a7001607c23020300e027000dc080c0380814487001604604038080c2470008c085a2c81c040670036c1c040602c040a700010120b038fc0c0a7
  | 7, 2, 1 => 0xa41c040602c0c0a7001606e040601c040a70008dc6040601c0406700030da0701019c40a7000101807011101400700200080c0581c040a70008c080c0381838127001fca2040602c040a70008c1807010182a00700010120701018380a7000f8180b038082a0a7000100e0230870480a700010180770818380a700160a204060080c0a70001018070c008380a727810b60c038080c0a8
  | 7, 2, 2 => 0x16046040601c0c1270008c1807010183815700010182a03a600c0a700010ac0c038081400700010180b038096e0a700010185501018140070039c084a0581c040a700010180b039105e0a700010160701019cc0a700010b40c03934040a700010180b030280212700010180701019ca0a70008c180b038185e15700038080c030bc1400700038080c05808ea0a700010160701019c80f7
  | 7, 2, 3 => 0x1018071f81814007000101808038fc0c0a70003016020305414017000441c04060081400700010180b03808147a700038080c030bc380a70008c9e0c3681c040670008c080c0581c3002700038080c7482c040a700000081b0602c0e0a60001018073087014127000f4080c0381800127000101807013a0380a700010180701110380a700010182a03818141270001016070109014767
  | 7, 2, 4 => 0x84160701019dc0a7000dc080c7681c040a7000101808038185e0a70001018ec03934040a7000e06e040601c040a7000305407010182a0a7000101607010901453700010180b0101814eb700010180b03809d40a700010ac0c03808380a700160460c038080c15700010180b0109c1401700010185501018380a7000a4080c0581c0c0a70008c08090581c04067000dc080b0389014127
  | 7, 2, 5 => 0x1018070f3c8040a7000300e02308702a0a700010180701028002870001018490387804007000100e1e0109014007000441c040602c5e0a7003c5e00c0581c0406700010180b03809de0a7
  | 8, 0, 0 => 0x2030160701019c80a80203016070f0081428800011120c0581c0c0a7063d41607010182a0a87a0101807010181400802030420701018140080202c0e0203091e60a80602c0e02030702a0a8000101807030bc380a70203016070f134040a8278301607010182a0a8020301607010182e0a807010180b010184a0a81b810180b03808140f81b8103e0c0581c040a807010180b2c8080c0a8
  | 8, 0, 1 => 0x2030920701018140080008c080c0581c0c2f707010180b7c0080c0a87a010180701018380a807010b40c058080c0a802030160701018142081b810180b03808480a802030420701018380a80203016070101814f780008c080c038080c007118f4080c0581c0406800010180b03809160a7000f8080c0581c040a700038080c0581814127023d8180b038080c0a814810180b038080c0a8
  | 8, 0, 2 => 0x10180b010181401702030920701018380a8020301607630080c0a8020300e02030281e00811811e00c0581c040680207c180701018140087a0103e0c0581c0c0a81b810180b038081453802030920b038185e0a827838080c058080c0a81488c080c0581c0c0a87c810180b038080c0a80008c080c038080c1c707010180b010181400825810180b03878040a800038180b010182a0a7
  | 8, 0, 3 => 0x12c420b038080c0a70701018f5058080c0a811bd0080c0581c04068020301607030bc140f848838080c058080c0a878810180b038080c0a800010182a038080c0a700011680c038080c0a71b810800c0581c040a81181018210581c0406802031900b038080c0a80016046040601c040675288c080c0581c0406807010180b01018380a841810180b038080c0a825810160701018480a8
  | 8, 0, 4 => 0x11810160701018480a825810180b038181412842038080c058080c0a8020300e0203090140081b810180b03808ae0a8023ec180b038080c0a802030160701018141d80602c0e0203055f40a81b810180b2c81c040a8000dc080b03808480a71181018a40581c0406811810180b03878040a8228dc080c0581c040a8020300e0203070140f800010180701184380a70207c180701018380a8
  | 8, 0, 5 => 0x258301607010182a0a8020300e0203070480a82c010180b038080c0a8000dc080c0581c1412711810180b038080c0f802030160701019dc0a8118103e0c0581c0406800011620c058080c0a7020301607030bc480a802031720b038080c0a87e010180b038080c0a802030160701019320a8020300e0203054140081f08c080c0581c040a81181018490581c040680203016070101814488
  | 8, 0, 6 => 0x203016ff038080c0a81b810180b0380814008000dc180b038082a0a702100180701018140080203016070f008ea0a802030920b039980c0a811810180b03818141280203016fe038080c0a81b810180b03be0040a87e810180b038080c0a80001018070f008140071e810180b03878040a81b810b40c0581c040a800010180b0380814537020300e02030702a0a800010160701110480a7
  | 8, 0, 7 => 0x1b810180b03808380a802032060b038080c0a811810180b038080c24802100180701018380a8118301607010182a0a80203016070101a040a8020300e0203072020a800010180b03818144c7000101849038080c0070001018070f008380a702100180b038185e0a8000100e020309014007278dc080c0581c040a81e810160701018480a800114080c0581c040a70203016070101815008
  | 8, 0, 8 => 0x1e810180b03818141280202c0e02030920c0a825838080c058080c0a8000103e0c0581c3c0a702030160701019860a80602c0e0203054150580211c180b03878040a81b81018f50581c040a8000100e0203070480a700010180b03808ae0a7020301659038185e0a8020300e02030280a008000101607030bc480a711810180b038080c158000a446040602c0e06782010180b038080c0a8
  | 8, 0, 9 => 0x27810b40c038080c0a81e8301607010182a0a8020300ef80101814008020301607010181492800010180b010184a0a7000386e040602c040a711810800c0581c040687a010160701018480a8021681807010181400800010b459038080c0a70008c080c0581c3c02711810180b3681c0406818010180b038080c0a80001018070302800127020300e0203070140580203016070101a0e0a8
  | 8, 0, 10 => 0x20301607030bc14008738dc080c0581c040a800144080c058080c0a7000301607030bc2a0a70001018b90581c04067278101807010181400802168180701018380a811838080c058080c0a8000f846040602c0e02711810180b2c81c040680008c080b038080c2471488c080c0581c0406802168180b038185e0a80001018070307014127000300e02030541400702030920b03878040a8
  | 8, 0, 11 => 0x20301607030bc380a80207c160701018480a802031ea0701018140087a01018f50581c0c0a80013c186d038080c0a700010180b03860040a727810180701018380a811810180b6581c0406802032120b038080c0a802420180b038080c0a827810180b038185e0a8000300e02030702a0a702124160701018480a811810180b038080c058020300ef801018380a80203016070f008140f8
  | 8, 0, 12 => 0x203016070f008480a81b810180b2701c040a87888c080c0581c0406802030920b038181412885810180b038080c0a802031ea0701018380a811810b40c0581c04068020301607850080c0a8020300e0203070144880216c180b038080c0a820030200b038080c0a82781018f5038080c0a802030160701019c40a80008c080c0581c0c12700010120b038080c0a71e810800c0581c04068
  | 8, 0, 13 => 0x20301607030281e1281193c080c0581c04068258dc080c0581c040a8408dc080c0581c040a80202c0e0203090150d800010180b03808880a711810180b038080c0080008c180b038080c15702032180b038080c0a800038080c010181400702030160701018150581e8301607010181405807010180b1b0080c0a8000101841058080c0a711810180b03be004068070f4080c058080c0a8
  | 8, 0, 14 => 0x1181018f50581c0406802030160701018d00a80602c0e0203054140f8000101808038080c0a7020300ef8011080c0a80f8301607010182a0a8610dc080c0581c040a800010180b03934040a711810180b038080c1c80202c0e02030902a0a800010ac0c0581c040a700038080c01018380a700010180b2a8080c0a702100160701018140f8061241607010182a0a800038080c058185e0a7
  | 8, 0, 15 => 0x7010180b0101814018020301607030901412800010180b0380814287180101807010181400802030165903878040a80001016070f008480a70001018600581c040a70202cda0701018480a8022d0180b038080c0a8118dc080c0581c040a822810180b03878040a82c08c080c0581c040681b810184a0581c040a802100180b03878040a8000441c040602c040a72888c080c058080c0a8
  | 8, 1, 0 => 0x1018670581c0c0a727810180b039b80c0a888838080c058080c0a888010180b038080c0a825810180701018140080602c0e02030561e0a8070101849058080c0a800160080c038080c0a752810180b038080c0a80602c0e02030902a0a80701018de058080c0a800010180b2701c040a7020300e02030721c0a80008c1c040602c04067000101807010181448702100160701018480a8
  | 8, 1, 1 => 0x20301659038181412802100182a038080c0a800010160703090141270003016070f0082a0a702448180b038080c0a825810180701018380a8000dc080c038081400702168180b03878040a81b8f4080c0581c040a802030160765078040a807010180b01018140f802100180b038181412825810180b038185e0a8070103e0c058080c0a802100180b03a600c0a80202c0e020309014058
  | 8, 1, 2 => 0x10180b03808c20a702031d80b03878040a80202c0ef801018480a8020300f0a0101814008000dc080c03808380a727810180b03878040a80216c1807010181400802168160701018480a81181018070101814008000e0080c038080c0a7200301607010182a0a8000f4180b038080c057000dc080c0581c5e0a71e810120b038080c0a800010184a0581c040a70203016070f00814008
  | 8, 1, 3 => 0x202c0e0203070480a800030200b038080c0a70014446040602c040670203016070f060040a81192c080c0581c0406827810160701018480a811810180701018380a807010180b01018480a86f838080c058080c0a80203016070f008380a811810180b038185e0a80202c0e020309014008000101807011080c0a700010800b038080c0f70602cb207010182a0a80002c0e02030902a0a7
  | 8, 1, 4 => 0x7010800c058080c0a81b81018490581c040a8000a4080c0581c0c0a72d0301607010182a0a80244c180b038080c0a81e810180b038fc0c0a800038080c05878040a702030160703028001281e8101807010181400800030160703054141271e8101808038080c0a8023d4160701018480a80008c6e040602c0e0272c08c080c038080c0a802030160701018150d802168180b0381814128
  | 8, 1, 5 => 0x38080b01018480a702030160703070141280602c0e0203054140081e810180701018380a88a010180b038080c0a80602c0ef8010182a0a8000101807030bc140071e810180b038185e0a827810180b038181412800010180b03808ea0a7
  | 9, 0, 0 => 0x25810180b038080c0a800038080c058080c0a702031ea0b038080c0a802030160701018380a827810180b038080c0a80203016070101814008000301607010182a0a70203016077c0080c0a802168180b038080c0a800010180b03818141270203016070101814058020301659038080c0a800010160701018480a702100180b038080c0a800010180b03878040a702030166d038080c0a8
  | 9, 0, 1 => 0x20301607010182a0a802030160701018480a802030160701018140f80207c180b038080c0a802030920b038080c0a80008c080c0581c040677a010180b038080c0a802030420b038080c0a800010180701018380a700010180b038185e0a700010180701018140071e810180b038080c0a811810180b038080c0a8000dc080c0581c040a7
  | 10, 0, 0 => 0x10180b038080c0a7
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc0000003ff0ff00fc0ff01fe1e71c071cf1c6666666596666ccaabffc000000000000000000000001ffe000000001ffffffe000000000000e38000000000000ffcdff4000007e001f87f87879e7878f0ccfffc00000ffc0000000000000000001e003f8000000000000000000
  | 0, 1 => 0xfffe000000000000000000007ff800001ff87ffffffff80ff0f00003fe00fc3fc3c3cf3fff7ff66001fffc000000000001ffffffc0000f001fc000ffff000fffe001fffffffffffff8000000000000000003fff800000000000000000000001e003f8001fffe00000000000
  | 0, 2 => 0xfff0001fc0f00f0f0c3000000067ff871cf1ffe0000000000000000003ffffffffc0000003fffffffe0001ffc07ffffffe0000003ffc0fff000003ff0ffff000ff00001e00007e001f878000000000000003ffc38e78fff3fffffffff37fd7dffe000000000000000000000000
  | 0, 3 => 0xfffe03f0ff0f0f3cfffffff9f1c07fcf1fe7fe7e7df7e7efceec003fff80fc3c000000000000001ffe1ffc07ffe0001ffe0003ffc00000ff803f0ff0f0f3cfcfdf9d980007fc01f8780000006666cca00003fff800003ffffffc0000007e0001ff0000000000001f9fbf380
  | 0, 4 => 0xfff0e39e3ffccccccb2cccd995500007ff01f87f87879e7e7efffcc003fffff003c000000003f80787ffe0003fffffffffffe0000003f000000000000fffffffffffffff80007fc01f87f87879e7ffffffcc000000000000000000000000001ffffffc00000000000000000000
  | 0, 5 => 0xffff03ffc0f00f0f0c30f0e1e667fff803fe0780787861818103133fffc71ffffffffffffc00c802fe001fffff801ffffffffffffffff0000001fffff00000000000001f8007800fe00000000007fff000000003f000fc3ffffffffffffffffc701ff3c7f9e000000000000000
  | 0, 6 => 0xfff0e39e38ccfffffffcccd99550000000000007fff8007f80000f3fffc007fffc0000000000000000001e003f80000001ffe0003ffc0fff0ff9e3fff00000000000000000007fc01f878000000000000000000000780003fffc003fff0007ffffe003f8001ffffffe00000000
  | 0, 7 => 0xfc003f0ff0f0f3c0000000071c071cf1c667fffffffffffffffffffffffffffffffffc00000000001e003f8001fffe001fe00003cffff00003fff0000ffffffe000000007fc0000000000007ffeffe03ffc0000000000000003ffffffffffe1ffc07ffffffffffffffffff
  | 0, 8 => 0xe38ffffe3fcffcfcfbefffffffdfff8000000007ffffff8000000ffffc3fe78ff3fffffffff3f7e777ffe1c73ffffffffffff999b32bf0000e38000000000000ffffffe00007800fe00078780007878000cff0000000ffc3fffff03fc07f879fffffffffffe0000001ffffffc0
  | 0, 9 => 0xffff001fc000ffffffffffe001f8000000f00007fff8006666000a8000000780003f3f0003f3f00077fffe07ff81e0000000000000000ffffffe00000fffffffffffffe0000071c0000000000006666cca03fffffffffffffffc003fff8007fffe1ffc07ffe000000000000000
  | 0, 10 => 0xf1c61c7330000000333266aaf1c071cf1c6666666596666ccaabffc00000ffc3fc03f03fc07f878001e38c38e67ffffffffffffffffff0e39e38cc00000000000000000007e001f87f87879e7ff8ffccff0000000ffc3ffffffffffffffe0001f8007e1fe1e1e79ffffffff
  | 0, 11 => 0xfff0fffe3fffcccccb2cccd995571c07fcf1fe7fe7e0007e7e000efffc3fe78ff3fc3c3cf3c3c78667c701c73ff199ffff965999b32bf000fffffc0000000000ffffffe00007ffffe0007fff8007fffffffc003c000000000000003fff80000001e003f8001fffffffffffffff
  | 0, 12 => 0xfc003f0ffffff3cf0f1e19980007e001f87f8780007878000cfffc00000ffc00000003fc07f8000001ff3c0001f9f8001f9fbf3bb000000000000f0f0f3c000000000007ffffe0078000000000000003ffc3fff8ffff3333fff3337ffd5c701c73c7199ffff965999b32aa
  | 0, 13 => 0xfc003f0fffffffff0f1e19f800000000000787879e7878000cc000000000003fffc00000000000000000000001fffe001fe03fc3c000f000000000000000fffffe007ff87fcf1fe7fffffff8000000000003f000fc3fc3c3cf3ffffffe60000000000000001ffe0003ffc0
  | 0, 14 => 0xfffffc00f00ff03f00fe01e1fff871cfffff800000000000000071fc018700c00c0c1040c081888001ffffffffe0000001ffffffc0e380ff800000fcfcfbefcfdf9c071c07fcf1fe7fffffffffffffffffffc018700c3ffffffc0c081888001fffc000000000001fe03fc00
  | 0, 15 => 0xff80e39e3ffcfffffffffffffff80078e30e39999999a6999933557ffc3ff80fffc0003ffc0007ff800001ffc07fffe1e1e79e1e3fff3000000000000ffffffffffffffffff87fff1fff8000000000000003ffc38e78fff3ff33fcbff37fd7dc701c73c71999999fff999bffea
  | 1, 0 => 0xf001fc000ffff000ffffffff800071cf00007fff8006666ccaa8003c018700c000000000c081889ffffffffffffffffffffe03fc3cffffffe00000fffffff000000007ff8000f00007fffffffe7e000efffff8e7fe333ffffffffffe657fffe1c73c7199fffffffffffffff
  | 1, 1 => 0xfff000003ff0fffffffffffffffffc071cf1ffe7fffff97fe6ffaf8003c007f0003fffc003fffff87fc700003c0001f9f9f7df9f8003bfff0e39e38cccccccb2cccd995571c071cf1c6666666597ffffffa80003f000fc3fc3c3cf3c3c78667c701ff3c7f9e0000001f9fbf380
  | 1, 2 => 0xfff0ff9e3fcf00000000000000000007e001f87f8787fff878fffcc003fff800000000000333366501f80000007fe1fffff81fffffc3ffc0000003ff0fffffffff01fe1e0007ffffe0000000000000000003fffc007fffc3ffffffffffff87e0000003c0001fffe001fffc003f
  | 1, 3 => 0xfff0e39e38ccf0f0f3cc0c1811100007e001f87ffffffff878f0ccfffc38e78ffff3333fff3336655438fe00c38060000000000000000e380e39e38cccccccb2ffcdff5571c071cf1c667ffffffe666ccafc0000000000000000003fffffffe0001f8007e1e0000001e1e3c300
  | 1, 4 => 0xe380fffe38cccccccb2cccdfff50007ffffff878000000000000000003fff800003ffffffffffffffe0000000000000000001ffffffc0000f001fc000ffff0c3fffe1e7ffff871cf1c667fff8006666000abfffc0fff03c03c3c0003c380019fffe07ff81e000000001e1c3cc0
  | 1, 5 => 0xe380ff9e3fcffcfcfbe000000000007fe30ff9ff87879e79f9f3ddfffc38e78e3333333fff33366555f80000007fe1fe01f81fffffffcfc0000003ff0ff0ffc3ff0ffe7e0000000000007ffffffffffffffff0000000ffc3fc03ffffc07fff9ffe000007ffffe01ffffe03fc3c
  | 1, 6 => 0xfff0e39fffffcccccb2cccd99557fff800fe00007878618787000300003f078fc3fffffcf3f3f78676001e003f8001fffe001fffc003f000fffe000000000000ffffffff8000700f1c067ffff9e6666c08abf0000000ffc3fc03f03fc07f879c701c73c7199fffffff999b32aa
  | 1, 7 => 0xfff0ff800000ffffffffcfdf9c07ff800001ff8787879e7800f00c0003c71871ccc00000000000000007ffffff801e000007e01fc03c30000e380380cf0f0f3ccccd99510000000f00007fff8007fe6000fbfffffffffffc000000000000000001e003f8000000000000000000
  | 1, 8 => 0xe380e39e38ccffffcb2ffff995f8007fff01f87f87879e7878f0ccc0003f000fc3fffffcf3ffc7867e0001f8007e1fffffe79ffffc33ffff000003fff0000fff000000007ffffffffffffffffffe666ccaabffc38e78e333fffffff33366555ffe000007fe1ffffffffe03fc3c
  | 1, 9 => 0xf001fc0000000000000000000007800fe0007fff8007fffffffc003c7187000c000000000c8028238fe00c38061fffffffffffffff000000000000ffff000fffe001ffffffffffffffe7e7df7e7efceec003c007f0003ffffffffff8007e001ff8007e1fe1e1e79ffffc333
  | 1, 10 => 0xfff000003ff0ff00fffff01fe1e7ff871ff1c7e6666679e666cfbabf0000000ffc3fc03f03ffffffffffe1c73c71980000001999b32800000001fc000ffff000cccc001ff1c071cfffffe6666596666ccafc003c007f0000000000000000001c701c73c71999f9f9e79f9f3eee
  | 1, 11 => 0xffffffe03ff0ffffffffffffffe00000000000000000007f80ff003f0000000ffc3ffffffffc07f87ffffe07ff81e01e1e18600000000fff0ff9e3fffffffffffffdffdffff87ff01fff800079e0000f0c03ffffffff0000000000000000001ffe1ffc07ffe00000000003ffc0
  | 1, 12 => 0xfffffffe38ccffffffffffffff57ff8000ffffffffffff800000003ffc3ff80fffc0003ffc00000000000000000001ffffffe0000003f000f001fc000ffffffffffe001f80007ff01fff80000000000fff000003ff80fc3fc3c3cf3c3c7ffe7c701c73c71999999965ffffffff
  | 1, 13 => 0xfff0e39ff8fccfcfcf3cccd99570000000fffff80000000000000fc003c007f0003fffc00333300055c71fff3fff9ffffff7dfffff3bffc0000003ff000000000000000071c07fff1fffe6666596666fffab8e038e78e333ffff2cbff36657c0001ffc000000000001999bffc0
  | 1, 14 => 0xffc1fff0f0000000000000000007ffffff87fffff9e7fffffffc003ff07ffc3fffffcf3ffff867fffe1f8007e1ffffffffe1e3c333fff000000000fffffff000000000007800fe0007e7e0007e7e000efffc000000003ffffffffffffffe000000000001ffffffe00000000
  | 1, 15 => 0xffffffffffff0000000fffe00007fffffffffffffff800000000003ffffffffffffffffffffff8007ffffff83ffe1ffffffffffffc33f000fffe00000ffff000ffffffe00007fff0000000000007ffffff03fffc00000003ffffffffff80001ffffffffffffe1e1e79e1e3c333
  | 2, 0 => 0xfff003e000f000000c300001e600000000fe0007fff8000000000fc003ffffffffc000000000000001ffffffc07e1fffffffffffffff3000fffffc000ffff000fffe001f800000000000078786187870f333ffc0000000000003ffc00000001fffe003f8000000000000000000
  | 2, 1 => 0xf001fc0000000000fffe001f80007ff0000000000000000fff03ffc0007ffffc000000000000001ffffffffffffffffe79ffffc33fffffffffc000fffffffffffffff8007fe0fff87f87879e7878f0ccffffc007f0003fffc003fff8007fffffffffffffe1e1e79fffffff3
  | 2, 2 => 0x1fffffffffffffffffffe1e3c333ffffffffffffffff000fffffffffffffff0000000000007ffffff03ffc3f000fffffffffffffc7fe7ffffffffffffffffffffffffffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0424a4bff0ff00fc0ff01fe1e71c0f1cf1c6666666596666ccaabffe24944902aaaaa8a000000001fff124a24815ffffffeaaad57c0924df7e812a055555d7ffdfffe012497e013f87f87879e7878f0ccffff2dbd6ffeaaaaa8a2a8055078925e923f92ab55540015550003f
  | 0, 1 => 0x924fffe812a00000000aaa954007ffe5b7adffd7ffffffffabffff2db7fffa9febfd7d7fffffffffe7249fffd02540aaaabafffffffc0492f491fc955ffff000fffe001fffffffffffffd5555145554aa0fe493fffa04a81555575fffffff80925e923f92abfffe001fffc003f
  | 0, 2 => 0x4920001580500a0a000000000067ffefbffdfff55555145544aa0f8001db6bb6fd40000002aaa5507e925049622541fffe000aaaea800fffcb6f5bffaffffa28ff57541e12497e013f87d0505145050a00cffff7dffefffbfffffffff7ffffdfff124a24815ffffffeaaad57c0
  | 0, 3 => 0xb6dfffea7faff5f5ffffffffff9f3c9ffcf3fe7fe7e7df7e7efceeedb7fffa9febe82828a2aaa550676da16dc06d540001ffe0003ffc0b6dbffca7f8ff5f5ffffdfffbf9db6dffe53fc7fafaffffefffdfce493fffa04a800000002aaa550010407ff102500a8a8b2df9fbf380
  | 0, 4 => 0xfffdf7ffbffeeeeeebaeecddd5f5b69fff53fd7fa7a7fffe7efffcc000d24290014000000002a00006db60002fdabf55554500000003f00000000000055555d75556abe05349ffc53fc7fafaffffefffdfce492249000001555575d555aaf81fffffff26d5555554515552a800
  | 0, 5 => 0xdb6d03fd80f00f0f0c30f0e1e662492001ac0380505000010002031b6c8205fb57eaaaa8a00080007e00069214800aaaaabaeabfd57c392489246c95555555d75556abffa497a48fe4aaffff8007fff000fc924bf009fc3fd7d7fffd7dfafe7cf27ff3cff9f51514515152a03b
  | 0, 6 => 0xfff9f3df3ccefffffffdddfbbf52496000ac4a87fff8007fab000f3fffffffffffeaaaa8a2aaa5507e925e923f92ab5554baf555157ffffffffffffffaaaaa28aaa9541fdb6dffe53fc7d0505145454a80cd24bd247f2557fffc003fff8007fffffb6bfdabfffffffffffd57ff
  | 0, 7 => 0x2492fc027f0ff0f0f3cf0f1e199f1c0f1cf1c666eeeefbeeefddfabffffffffffffffffffffffffffe925e923f92abfffe001fffc003f249f4908240a5555a28fffe00004927fff409502aaaaebfffffff03ffe24944902aaaaa8a0000000016da16dc06d54aaabffeaaafffc0
  | 0, 8 => 0xf7dffffe7feffdfdffffffffffdfffc492892057ffffffaaab55f03ffefff7dff3fffffffff7ffeff7df63c73ffbbfddddd75999b32bf8201e388108055555d7dddfbbe02497a48fe4aafd7d0007d7c000fff4b092d6ffc3fffff03fd5ff879fffffffffffffffffffffffffff
  | 0, 9 => 0xffffdb5fed5fffffffffffeabffa494a08f84227fff8006eef000a9040d24792517f3f0003f3f00077b6da07fb01e014140001410280cfffffff936aafffffffffffffe04924f9e408402aaaaebeeefddf03fffffffffffffffe8a3fffd507f6da16dc06d5400014500002a800
  | 0, 10 => 0x60c20c33100000002220440af9e4f9ef1c666eeeefbeeefddfabfff2dbd6ffebfeabfa3fc07f878000c18418662aaaabaeeeeddfd5fff9f3df3cceaaaaa28888910155b6f7f713fd7fafaffffffbfffcff0109292ffc3fd57f5ffd5ffff84925f804fe1fe1e1e79e1e3c333
  | 0, 11 => 0xf7d1f7fe3eeeccccebacccddd5573c9ffcf3fe7fe7e5147e7ea80efffefff7dff3febebcf3e3e7c677d743c73ff3bbdddd965999b32bfdb6fffffdbf5ffff5d7ffffffffedb7ffffedfaffffaebffffffffc003d242000015554003fff80000925e923f92abfffebaffffd57ff
  | 0, 12 => 0x6dbafc137f0ffffff3cf5f7e19992497e013f87f8785147878a00cffff2dbd6ffebffffffffd5ffff98607ff3cb78bf9f8b2df9fbf3bb2492d8026d0ff0f0f3cf0f0a1998001a4852002800000000540000fdf47dff8fbbb3333fff3337ffd5d753c73e7199ffff965bbbf32aa
  | 0, 13 => 0x2492fc027f0ff0f0f3cf0f1e19992496c013687f87879e787850ccd24a000440003fffc00155580001b6d96deb37e1fffebaffeaffffc924fffe812a055555d7ffffffe07ffdffefbfe7ffffffffefffdfec924bf009fc3fd7d7fffd7dfafe60000000000000000bae000157c0
  | 0, 14 => 0x3490a4005005501700fe01e1f7d8f1cffeefd5555144444880fc61b0018600c00c0c1040c081888000edb5db7ea00000015552a83fe793ff98368afcfcfbefcfdf9c073c9ffcf3fe7fefeffffefffdfeffff249c690ebffffffd5d5abf89249fffd02540aaaabafffffffc0
  | 0, 15 => 0xff85e7bebffcffddff7ffdfffff00030610619888888a299993355492409280daa800028a0000550004925f944ff5fe1e1e79e1e3eb3392489240000055555d75556abe07be8fbff1f7744445144444aa0abfff7dffefffbffbbfebff37fd7dc703c73c71999999bef999b77ea
  | 1, 0 => 0x492f491fc955ffff5d7fffeabffedb4f9ef8c627fffaebeeefddfa80010008200c0000000008001009ffffffffffffffffffffffffffffffffff936aafffffffffffffe07ffdedafb6a7ffffffffeff55fefffffef7ff77fffffffffffeeffffff3e7be799dfffffffbbbf77ea
  | 1, 1 => 0xfffcb6f5bffafffffffff57fffe7fd6f3dfdffe7fffff97fefffafb6dbfffff6fd7fffd75fffffffffcf27b63cda9ff9f9f7df9f953bbfff9f3df3cceeeeeebacccd995571c0f1cf1c666eeeefbeeefddfaadb6bf909fc3fd7d7fffd7dfafe7cf27ff3cff9ff9f9f7df9fbf3bb
  | 1, 2 => 0xfffbffdf7fcfaaaaa28a8a9501d92497e013f87f8787fff878f5fce493fffa04a81555575fffffff81f80849497fe1feabf81feaffc3cfc0424a4bff0ff55fd7ff57fffe6db7ffffedfad5550005554aa0ffffffffffffffffffffffffffffe8202823c1089bbba001bbbc002a
  | 1, 3 => 0xfff9f3df3ccefafaf3cd8d9b19512497e013f87fafaffffafbf5fcf9e478e78f33b3333aeb3336655430d800c30060040400004000804f3cdf7fe3aecdddddf7ffdffff571c0f1cf1c6666666596666ccaa80000000000000000000000000004925f804fe1fe1e1e79e1e3c333
  | 1, 4 => 0xf3c1f7fe3aecccccdf7cccdfff57fffffffffffd5555145554aa0fe493fffa04a81555575fffffff80000000000000aaaabaeaaad57c0492f491fc955ffff0c3fffe0a7ffffcf9ef9e677fffd146eef880ab6db40ff603c03c3c0003c385019b6da07fb01e01e1e1861e1c3ccc
  | 1, 5 => 0xe793ff9e7fcffcfcfbefcfdf9dd924b7e117f9ff87879e7978f2cdfdf47cf78f33b3333fff3336efd5f80849497fe1feabfaffeaffffcfc0424a4bff0ff05fc3ff07fe7e0000000000000000000000000003f0109292ffc3fc03f5ffc07fff9f92849497ff5fe01fd1fe03fc3c
  | 1, 6 => 0xefb1e39ffddfeeeeebacccd995fedb681aec0280787861878705331b6eff47dfd3fffffcf3f7ff8677b6dfb6bf92abfffebaffffd57ff924fffe812a055555d7ffffffe036dcf88f9e277ffff9e6eefd0cabf932db92ffc3fd57f5ffd5ffff9c703c73c7199bbbbbefbbbf77ea
  | 1, 7 => 0xfffbffd9368affffffffdfffbe07ffe5b7adffd7d7d79e7d28facf0001830830cc400000008881102a05a7b694801e000007e015003c3b6d9f3ca3c8ef5f5fffdddfbbf12496a08fc4aa7fff8007fef000fbffffffffffffffffffffffffffe925e923f92abfffe001fffc003f
  | 1, 8 => 0xe381e39e38ccddddcb2dddf99555b6ffff53fd7f87879e7d7cfaccdb6fbf05ffd7fffffcf3ffdf867e4925f804fe1febebe79ebefc33324900000240a0000a28000000007fffffffffffffffffffffffffffbec78e7cf33bbbbbaeb33366555fb68496b7ff5ff55fd1fe03fc3c
  | 1, 9 => 0xdb6fdb5fc955ffff5d7fffeabffa497a48fe4aaffff8007fff000fc00082001000400000000080000230d800c30060aeaebaeaead5fc40000000000005555000555600007fffffffffffff7f7df7f7efeefd24bd247f2557fffc003fff8007e493ffa14fe1febebe79ffffc333
  | 1, 10 => 0xfed4b6e4bffaff00fffff01fffe79e0f1ff1c766666679e666cfbabf0109292ffc3fc03f03fc07f879fff3e7be799dfffffffbbbf77ea4921411fc955eeee000cccc001ff1c0f1cf7ceee6666596666ccaff6dbf6d7f2556aaa8002aaa0007fc703c73c71999b9b9e79b9f36ea
  | 1, 11 => 0xfffffffdbffaffffffffffffffe49265b7009502aaaaebffabfff03f0109292ffc3fc03f03fc07f879b6da07fb01e01e1e1861e1c3cccfffffffffffffffffffffffffffdb685b701b55000079e0000fac03fffffffffffeaaaa8a2aaa5507f6da16dc06d540001ffe0003ffc0
  | 1, 12 => 0xffffffff3eeeffffffffffffff536d8000bf6afd5555140000000fedb42db80daa80003ffc0007ff80000000000000000000000000000492f491fc955ffff5d7fffeabff80001250095000000000000aa002db4bfb89febfc3c3fffc3c7ffe7c703c73c71999999965999b32aa
  | 1, 13 => 0xeba1e39fb8dccececb2cccd99570000000364aa80000000000000fd24bd247f2557fffc003fff8007fdf7fff3fffbffffff7dfffff3bffd2c24b5bff0aaaaa00aa01541e71c0f3df1d7666666596666eeaabaeb78e7ee773ffff2cbff7e657d2483efd025408888baf999bffc0
  | 1, 14 => 0x6dbffd1fff5faaaaa28aaa9401ffffffffffffffffffffffffffffdb6fff47ffd7fffffcf3ffff867ffff5fca6fe1ffffffffebefd7f36db00011240aaaaaa28000000002497a48fe4aaff7f0007f7e000ffffe24944902bffffffd555aaf80000000000000aaaabaeaaad57c0
  | 1, 15 => 0xffffffffffffffffa28ffff541fffffffffffffffffd147fffaa0ffffffffffffffffffffffffffffffffffebffebffffffffffffd7ffdb6ffff912a0ffff5d7ffffffe00003b6d4095000000005554aa003ffff6d64902bffffffffffaaf81fffffffffffff5f5e79f5f3eb3f
  | 2, 0 => 0x924002e000a000000c300001e602490000be4aad5550000000000fc001db6bb6fd40000002aaa5507ffffffff6ff5fffffffffffffff3db6fffffdbf5ffff000ffff541f8000000000000282861828305302db42490090280003ffc0002af81ffffb6bfdabf55554515550003f
  | 2, 1 => 0x7490ec9550000000aaa8001fc9205b70095000002eb8000fff01b6c0005fb57eaaaa8a00000007fffffffffffffffffe79ffffeb3ffffffffffffffffffffffffffffb6dffe8fffaffd7d79e7d7cf0cffffff6d7fb57ffffe8a3fff8007ffffffffffffffffffffffffffff
  | 2, 2 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc9b557fffffffffffff03fffbfbdffffffffffffffdffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 277 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 277 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 277 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 277 then wireAt i else 0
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
  | 6 => 44
  | 7 => 1115
  | 8 => 796
  | 9 => 37
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf3f85725efd6185aeb42b026ea936afbe53f7f2fdd19e40dd4f2a517d4e686bbcd708399cba6c32dbe689016b122341ab016a859ae853c4cae11f8d5a8ab66eaa64b1196a5c3bba6a2248bc0a0e1b4689c696d6b8ffe208c8486a69379dcffc26e2490dc69efa3fe6217012b596bca2d54f4a9f93c6fb24f3666591b35f08e09347aa6c632f7e86f32d608302e4448f12a7b249b29fbbba01ffb60d41131a3fa0e622d680e2e51630944bef20859263f
  | 7, 0 => 0xac65b250ac3c2f00ab1d04f0a91bd830a7485a10a606dbb0a5fd68b0a5779500a448bfe0a35e04f09928d3a0975d7d2091053d108ff05a50898c72f0877c89808756717085d631f0854b33407e8b90407c7ba1207b3f6a50797afc707392e7e06d3820c06b831c80693111506840e81060dadcc05ea760e05cb050505b5f86d04f27c6e04bc7839049c212e047e33be0464f8ec044f8bc2044817e303b4ae7b03a601e3039d8bc8038237f1037b8987034829b80313303702f1115b02d6b59702c0323a029d95b70285c8da01e3fbdb01cb171101c8edaf01c7c30c01c0a2e70173efe301520e1401452fa90126197400ed565700ddacaa00bc689c00a4a32e
  | 7, 1 => 0x19011df918ec568a1885cd541815c0da17e67a60178e88c9175f864b175808f01749637516ebb48e168c01361641208d1622a10b161db57d15e7beba15c96317156458fb1557faf4154ba2b415418abf1536f5a0152e33751527cf5b1515822c14eff6b114a2713213db80c413cca60e137d159a13525e14133f340b130fd46b12dfbd1b12d7441512a578e812344f22120d0f3e116af14111427efe110d86001100ace410c2f50510a7616c105fae6e103c5b7b100754e30ffd77280ff63e310fa5fd120f944e600f77f4100f6004aa0edab3990e6fa2b50e150fb00ddfca3d0ddfc2d80dde8d690dd129210d95e8dd0cf472090c33e2950b7e38150af91c83
  | 7, 2 => 0x242877e823daaaca23bd7fd62393188b234d7525231f07da22e17af522cbbd572295363722776461222105b121f97daf21b89a8621821d1c2173654a214ee9ae214186472132c33720f2b3e120e5525020d7c66920cc784520b904b820ae554020917237208cfc252086e9f0200418631ffdbfd21ff503dc1fd917271fc6d4f51e9c7e4d1e8d2ca81e50b53c1e374ddd1e15127d1e01f7391db1811b1d1a6fe91d1043301caf01861cadccc41c71e4881c1edb651c1b4f211c159b971bc966091b6db82a1b5765041af3733b1af33dff1abab8251a57d96b1a4bff821a39ebfb1a156fdb19f6988819edad7f19796659195744361946c9ac1931313f190d62d6
  | 7, 3 => 0x336bcf1032f95b2332b0d2f1327dfa0531fa49f931e4767f31b1172130cc821c30be63352fbed9f72f9746aa2f4f3ae72f3496002f30353c2ebf4c122e44bd4a2e36586b2e2d98992e08965c2df55b692d8fa4172d5eedfb2cfe0c6a2cf997152ceadf432cc663a72cbc75032c46766c2b92157d2b6ded562b33cd122b0e75fe29ab40a1296ceded2931c029290bafe22904cf2528fb3b4428f9aa7628e7344628a985ec2891e9e2287b3a16283e128928064ce927f85c1027e6ad5c27d4feb7278b7ca527848d53277030e4274a0dc327240e7a26cf67d32688cd3c26399d282604191425c8bcd825b09a14259806bc259602d12559c8a3251ff9a0243de989
  | 7, 4 => 0x455edaa545553f884552fee7453a480944f1bd3d44c5664a449cab7f446036eb445e0ad8440471d3438d9ffd4316f3cd42ea671542bf322f42b07a5d428bfec141d9e34141d1236f4183e57e412ec8844128b85840ec952a40a2700940615e6b3fea01423f84e48c3f61959f3e687dc93e5784fc3e0109173da714b23cd24bcf3ccb2da33c6736603bc53a363bbfd1513ba5b52b3b9c97af3b8dcaae3b71b4d33a1647b43a12801f395041b7393dcc7439092d6238e8bcf238d819b03804dfb9377e35a037246ae436c2c610367e9fd23652973f363e06d3360ef7a235decc09352a871634f5a8ff34e5111d347ab70e340d6a9333a2557d33a14aa83382ae1f
  | 7, 5 => 0x554a7fa654c5ed865476faa35463fdb5543b8d5a54101a5e53fe502253fc49d053f4d428539ee2765392541d53877f18536a91e2533f520a52ab4345529eb812528d876d5275974e5265983251bb169f51755fe35172d670511a28bf50d6549e5075d6a5505c8c795030d8994ff89ab04fe661fa4fd0fd9e4fce385c4f3155844dd2f6ac4daf738d4d9eef3e4d9065bf4d5727714d4045134d3e1ed84d21f0954d00fea84cf7253d4ce7ac624ce1574a4cdeec904cafc42b4c83a5fa4c1affd44bda97b44af7ca634a80849f4a716f154a50ca2949dd75b7487a7262484b38dc4842a79c480d3d3747ea749447b536f446ec3db9467018b64610c55145f52fd4
  | 7, 6 => 0x67be2113679e92206770f194670e1cb866fc8cd366e2dce066c92d0466ad9f40669befb8662a61c7661cab186609230865cb6ba36526cf0a6444381b64067e8a63e0daa36368653461e7721761dfb506619bbb0c6134f11b612b78a96105ed1760a9d6ec603d677f602730d0601236de5fd8ab745ec709475e7a48b85e2af37d5e21f32a5e0842b65e0501665ddd122b5dc8f5745d557ca95d3864b65d378f395d2738d75c5e381e5c33a1f05c19f3645bd7019d5bc1c96e5bbb63e35bbae5095b839fc65abda2825a3f1ea55a25d2055a18f8a059fde2ca595a8fb5594ce299580195ae574a2e1a57105f8756b5173b56706fb2566ff81e55ff330b55d71e3d
  | 7, 7 => 0x768628ac7609b9cf7603029975fda0f175e24ff775d32176746f70fc744c28c07415c86473e0f25573a2ad457377417d731dec59731551ac72562a0c72395a88722a8a6e721be5d9720bcf6a71f0a60171e3825271d1ec5d71bb6861719899b971809d017116ec2970fde9246fe36aab6fd68da76fa3fd866f3fcb016ed9ebf36ea2cc196e7215fd6e3170506e295eb96e0aa3406df680d76dd47e7a6da1d0876d9ea9106d95e93e6d0287296cdf75ad6cae71b66ca2f2a26c543ca86bd440796baec7116b7f01cc6b34f9f16b141f176b03f0276afe209f6ac05b686a923fd66a8fa54c6a5d6d8d69a3cd406920167868c920746889e0736869785c68619d0b
  | 7, 8 => 0x84b329a083f8cc0c83f258eb83969ad5836a57f88327345182f8a7a782cf094782b6e304828287ca82688dbc81d4f8b681a40185817809508159c9f080e6c36080b0623380a4b7f08096d1e380685adb80379128800a23d07ff7c77e7fa386e27f6653577f16c98d7eeebb767ebd748f7ea358697e5d77067e36f1407d16a8c67d13eaf27caee35a7c8e66227c4de4f57c06d0a07b6690d07b4e4f277b4e07a07b3c6fc47b303ff87b2246947b205a2c7b0f8c157af61b537ad043247aa391e57a6cb7da7a33cbf279241d717923b56e78cfeaa478c7fc7178c5d11c78c5c47778af36c17881521378804a3378433c917825b272770b0dd176b425d476963864
  | 7, 9 => 0x94f64d1294b45690942e3e2b93921dff93875126937bc7e49303171f92d2e28792d2610392cbdb9a929de29c9254013c923e8a8f91cde8d7919a97cf9181ae309162d22f9126fbd29113a2ba9110daea909ecb799099e2958f1371988f0e14ce8f0d1f5a8eec82708ec5d16a8e51afca8deb1aab8d4c72af8d321c798d31ab898c85d2718c7cc56f8c0003358bcf54e98b05909f8ac96ee18aa2b39f8a6c67b38a36db318a344baf89a8159289a68d6f896d434e88eb1ddf88b31da28850a225883a1e2887ef607b87ad3a82878ee184878029b2875bae168746381b8698f625868b433b868ac88b867a87588647bd1d8645f255861c2e0f859960f1857a9b80
  | 7, 10 => 0xa3120dc9a30fcab5a2d7f20ba2d4b0bba2a3d085a25afe33a2349ef6a1d88848a1af4b50a17419bfa0c698b2a03607f4a016c1979fd19a899fa5b8249f774de49ef5815a9e8f5cc69e522e459e103f359dede79d9dbfc3e49d833d0d9d46d0fb9d4562d09d3b65509d16f8909cea299f9ce7d7389c8b4a339c5450049c115c8e9be8896a9bd8e9f99bd756da9bc688c39b78c7539b3fa7739b23b4889aff38ec9a3a2cdd9a1a2efb99ffa31e99d39a8b99be6726998c1a009966336f9907b8ee98f368bc984822e4983e43a2981c1dba979656a2975d36c297248a2996e4dc7b9699d7ee966c1a709606b4f095fc9fc695e0fb97957fab219574a010956579cb
  | 7, 11 => 0xb5c9bb84b5a4d64fb56e394bb56b533eb5582c3eb53d832fb4acccbbb473acdbb44b1503b3cdf45bb3a760c3b398956eb397465bb35d48eab354df4ab30afdeab1d7143db1d6f7a8b1c24a7fb1a32fb5b14e0abcb0fcf396b0d83faab07ac4c7b05e22f7aff3f7a7afbc9eafafa095e0aee33249aecd5a69ae0157b3adf88a58adcb1738adcaebecadc0bf04adbfe1a6adbdb9d1ad3ccf1fac65e7a8ac2a84c5ac124d99ac004ad6abbc8d4dab8d39dcab6b9f0dab00c198aafffa6caa7af8f7aa5056b2aa06d6bfa9c19100a8b2df49a833fadca7f81ba7a6d67604a6c8d022a6b7216ca640357ba6317da9a4d3afe8a46ae2b5a4291be7a3c6529da3a292e9
  | 7, 12 => 0xc1894602c18604b2c1816788c14a74a5c12a3f9ac11d4bd2c0f11e14c059c81fc03e47a5bfd91259bfcc71d9bfc28efcbf9ff279bf9eb5febf7ad17dbf198673bf0f29e3be8be309be6838b1bdf972cbbdefb319bdcde662bdc78934bdb64b1ebdab94d2bda6d551bd3adb21bd2c47f6bd0f724abcb8b0f6bc9c0c5fbc7cbc86bc21c0afbbddcba3bbc864ccbbc3745abb878fc6bb34c1dfbb3418a8bacbf2a2bab69fccba8a9739ba5aac42ba307dcfba2541ddb9f0fb6ab9b809ecb9375b9fb908a40ab9042b79b8d0c4b4b8cb82f2b89a4bd5b88be143b8364a28b7a087e6b777c4cfb7599c14b754e947b739b4d9b6783b91b653d341b61c7679b60e8ab9
  | 7, 13 => 0xd020475ccffe75a4cfc1de9bcfb91ec9cf64d7cccf1008b0cefcf6b9cebd5b67ceaf8706ce85770ace763cc4ce708fc6ce143b7dcdf784aecdd1fc9ccda6858acd3d5fe9cca859d4cc446739cc3dd6abcc15e770cbc5e90bcbc0b069cb82671bcb176c72c9dbe0cfc9544dabc945605bc8c84686c887f139c871f6cbc861f688c820d431c81737b1c7c61fb2c7acca24c7778c84c7701672c7383d11c6f73229c6adc326c6ac3bd8c694e9fcc639b204c5d810bac5c05a0ac57678aac5687563c56630fac4a4259ec49e94e4c490a242c47e3942c3e0e389c3c6c763c3a682a9c39c7124c35bdff7c3418c63c2cd0c77c29cc184c28f84f6c24e5a2fc1ae50e5
  | 7, 14 => 0xdda7b50cdd777b33dd3d3700dd1950dedd17d239dcdda2addc71d6f2dc2f9540dc1e7956dc16dd87dbef145fdb8b2296db57c61adb357291db2e107ddb126aabdae8fa02dac952a4da7d8061da706628da222d67da17b84ad98405e5d969bdaed8efed87d860e58bd833a1aad818a4a0d7ef4a94d7b762f6d74b9fccd739dc77d723b091d6cee20ad6c58767d61e9a62d6037abbd600ba5dd5d00441d5882a16d5810646d58069dad53e2f9dd4f9c91cd4a2d4acd46a395dd460756dd3cffe8dd39c51fed3984e2ad3437d4fd32500d2d3014440d2f411f7d2ba8ec5d27a56d6d1b12bfdd14ba1afd0f9b3c2d0e5cc5ed0dc7e4fd0cf9e62d06cba6bd0364520
  | 7, 15 => 0xebbf6fd7eba62559eb8e4cddeb8c765feac73b67eab87239ea5ac554e9f35729e9c8c069e9a35f3de95de944e9000c28e8d49d57e8bdf12de8b96856e8a59ddce89f477be85a06bfe8551ca6e7e1bd1ee776c717e6d02b6de676e192e668c321e603d098e5e99108e57d96d8e4f43369e4d7559fe48cc53ee4428f14e3d9d697e3b596d1e315edcae293de15e2443485e23e7474e23d0160e22c6feae2225662e20e9720e20b14a5e13de105e13c4d92e10d5344e0f8803fe0dd078ce0c3e70de08e32fbe031ce2be022a7e6e01c9ac7dfdf8bdfdfcc4edcdfb58e84df358e02debaf748de9aaa1ede8e167bde6f68a2de635fcdde5dd1ffde514670de1a2cf5
  | 7, 16 => 0xfa3c768dfa3b0293f9d702d7f9ceb346f9bc3bd3f928661ef8e60afef8b10098f8aa079bf85763bff84907b6f8029c7af7daad3ff766e720f748b841f70c3badf6be1b59f6ba9977f6a6a6fdf6819ca5f65173b6f5f49226f5ae9f7bf53ae77ef5059066f4f61812f4cad83af4959a9af494a606f4809262f44badfaf3f424f1f3f11e62f3dbfd80f3c522d2f323f456f2f19ae5f2c866d9f25e5fc3f223f13bf1ee5b8bf0bb5d0ff0b3f493f0a4b23ff0934123f0850ae1f0231878effe0a6fefd9d97def505835ef2ead6ceefdf988ee587d50ee57394dee23b6ebee0f2c2aedb5ee6ded828e9eed328da2ed2790bbed10be9eeca061deec84cd3dec1a5c24
  | 7, 17 => 0xffdf9f6affc39132ffbff819ffa0ef7eff8e5b83ff68985bff64392eff49b02fff002d24feff169ffe1ab7c0fdf433aefde618fefd9c6aa0fd9b6b34fd3f6a72fd3b8b21fcead502fce5e926fcd3c5d1fc84f220fc09642efbc92630fb8547f4faa06856fa98b1cffa76bac0
  | 8, 0 => 0x11f56dd811aa665d1173bdde1133706110fb98ac0ff72b020fd78a7a0f5b4b4d0f3fa5900f0eb80d0e5087eb0d1f0d050ca67d530c96cc030c773f860c6a0e1c0c5d09e50c3965cf0c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff09362f25092d7b59091c8009090539cd089092cb084ce4640833f081082f42f207db97c807b290a5076dbcc5069910f8068a02260681adb4064778400632ec6405dedabf053879fc052a6dd705133d1404f8aa720455b239040b579703c5ab72036a1861030b9f2e02b2e7c0029f3d0302364b0c0207384501dbcf0801203cb5011ae94c0109c30d00e34df10028e6e600274461
  | 8, 1 => 0x2629e4ba254a64ef252c39f924ebbc0224582c8423d66c0123c8f7f123ba19b02337f35b22cbe4a522a83ace2272cfa3224ab55921d1e5fa21462e5920d53b2f209f67772073dbac204a08291fdcceb81f6c42e51f598dcd1f233dd11ee09f861e9031351e4a28f41e1f0c7f1de9b2d51ceb37d71c4f9d401c21cf931bfa5e071b7a5e6c1b458e0c1b23c1681afe2ed51aea0a4d1ab26ac11a80a4a91a69146e1a3c9bce19cec221194af0fa191da051190c087618f6971718d249fc182316f117beeb92166078f4165c071915ecdf7b1527ed7e1526407d1472a59a144d75e4143b447a13e213d413d5d6711398ef5013741cbf12afea60127e084312125046
  | 8, 2 => 0x3a4ff2593a3de66b39d3396239b58883392c4c5d38fa1ff638b5980337db8c59378e462f37839df3375cae6736703f8936650291360b263135fd6649357b370535758c3a351f28e73517af45348ca9593415ef49340a2dc333fa8a6f33dee00a32b0d2f132624d2e321af598315b8c383158e5f7315793513061e1e02efb36e42eeb9d9e2dc2dfc42d85324f2d5db3a82cb507312c75d4d22c6412602b7606152b6edaf12b6a57012b6276682b57d14a2b1fd4852ae1f8ba2adb030f2a709c152a4383fa2a03bd0c29cf964b29c14690299e18fb2993b03c292cd5a028f77bf628c111d3286ba29d27fbd72727dc96a027b71d742770017727335ae826516308
  | 8, 3 => 0x4fd860234fb656414f67b15a4f47666b4f3dc68f4ee79c974ddd2f934d654bd94d625a1e4d4d1ae64d1f0d0a4ceeee9e4c976bcf4c0ecdf84bc1e32f4b8cf7014ad6c4c949ae78a4487a726248729a8747aa8650479eb2bf4732c7a14674aa7a465611ed462e36a14601619d455186bb454ab35b451c491b451304ac44cc331244bce07c443d19be43cfec724340ea8c43007ac44273a13c41a7931141a5e610416b83fa41579f7d4127055140bb7374404f1c0b404bf1993ff68f7c3f565a033f3c68383ef803273e95daab3dc259163d79f0be3d64d1663d5b38783d4653de3d421e443c72e43a3bef7fd43b772aa23b6203c23ac240543ac0c3fa3a5d6d8d
  | 8, 4 => 0x650d018564ea79b16498198863e0daa3632cf89862e4a82462e151656256236e61ba2ea661aab76f611f4c9560e283725ffebdc45fe8db155f0070025ec4e5225e76f40d5dfdfb1f5df503545d9313835d5a6afc5d2be6265cd9d4965c99a7b05c09abb45b94ae005b104e755b03cc9f5aec5f875ad63cb15abc8ed05aa50f235a5db14f5a126cd758d9d4175843cc14583a9aa15709eed657071c3856dea97556d70d6f56cab362566fec935628883b55802c59551bf51d54faa4b6547a381d5471611c5408293353f2a6e153af9a6d5398c6f2536d36bc5320374052f4ce4052da947052d9dbb352c743405259d3f651e8ca485148bef55146eedb50d3f889
  | 8, 5 => 0x76ce8273769239d8768084537610422375ae762f75a3384475835276744b2fc674202eff73f2d574738e4b24731551ac72ddcc4d723112c271d18b37712eded371246430709f29e070253891700d6a296ff842d26fed42076fe334a96fdfd4706f7703606efb5b9c6e6019a66def1a866ddf9bf86ce1db266c7230226c3fb0cc6c2ba4d06c2af9786c21c35c6bc50eb06ba5f3e66ba28d866b6945db6ab65cf36aad1ab56a98c82a69f7689d6990f250696c7d4d6929973568cac957687be4eb6845dcd767c38335679d2e7c67226952670c27f966c3c21666a83bea661c891c65cf86ba65ac0cb865a9e55465a07173658d4dec6589e6d0657e3cb165386bc5
  | 8, 6 => 0x8c2c63ac8c11d1b58bd5dd3d8b240d1c8b1feaf78af104c38addefd28a31c075887d9a7e87d44ae6878f7c00878bfb77873ff224873e4523873abcfc863e8dca85f541f485618e7785096e7584c7ef06847d64f584515c62843c13038245fc6c8162dfe380f8674380bf2f2980a4cea9805cdfa18059a252800163fe7fd0a08c7fc58d287f4e6f717f4caa8d7f3218677eb1fcf27e66cd0b7e5546467e439ce07e1a41d17dbe67387cd1c3137cc8d37b7c5cd0ed7bf5a68f7b71e4607b4f81ea7b34b1e67a7d51517a73dcc57a72d59579eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e781bbe8877f911f877d5462577808246775fe21d76f5200b
  | 8, 7 => 0xa08c4c90a0879d3aa0580e3a9fdffdca9f9d36f59f7083209f665d639f1e214a9e87d3649e6b37349e57715f9d99e6009d7dd3be9d74f3089d5b9bb69d5b548d9d4346a79c5f7a039c35912b9af4a6149abe4f199a6fb1559a6434249a2e810c9a1f044199eba47299e605dd999d40fd98a02c33980b978697ac1cb9973e1753971576b39631d63d95f6170295aafc0f95a5e4029575775e94be327a94ba15be948b2054946db52f9462b9ff93ed392e92e0a5cc92b76c1d92586433924c0e44916cbbed90bdf75290af3f80904481bd90063eec8fd5b8278f7d2c1b8ea617348dbb17a38d9263128d8d8c8c8d6196138d217f1f8cf5db518c7642ed8c564a1f
  | 8, 8 => 0xb91526ddb89cf869b7f3667ab77b7096b6e81122b6d8d75bb4ca53c9b3a73663b38388a0b359fd8cb3030af2b2eae545b2c58594b2716118b270e6dfb21132e4b1c7f7b8b1b2272ab1969067b1835a13b0ba412eb08cb4d5afe6373aafb0dd90af29480eaec60e88ae42d19aae320383adeac070adb40031ad8f2f48acade3f4ac88f15aac6a2aeaac0707d9ac03c689abd1ae2faba80171aa8f5ebaa9dcb0daa9167427a89c5e09a8836763a87d0737a854886da8249728a81a4110a7b45779a7451c10a7325707a699b8eba637c91aa61d6b52a51d260fa5131d6fa4df4548a46ebd41a4396397a3bc95ada2dc573ea2bcd0bba2b5914ca1b7ccb9a1227608
  | 8, 9 => 0xccf611f9ccb1442eccaea0ebcb4cccc0cb0bf4d2cb078035caada87dcaa8a944ca247a61c9a9074bc88e04d1c887f139c7d6cdfec7b2b977c74fc98cc749d4ecc712a95cc665ab70c5abd254c57678aac550af1cc520b378c4fea445c467ff31c401c7bcc3b48228c35c2706c25b793ec24a4dcbc1c961a3c1a17268c11ea7c2c0b1d38bc0277fcec01f313fc007f3c7bfa849dfbf932072bea0b357be9151c1be3cff8dbe28080dbda79e73bda2c2a9bd919daabd29a123bcfa3e40bceb6dddbcb08eaabca76cc7bc493651bbec2fc5bb73ec4ebb314856baf6b536ba9d028bba7e2584ba5dd02cba09eb20b9b6b765b9a9397fb95728e1b94a71c2b917cd8f
  | 8, 10 => 0xe11b01c6e052c65fe02ff8c6dfdc66f4df333469df3041e7df2178c2ded08536dd4e61d9dcdb46dbdba8f6f6db9cc1d4db22e5a3da67937eda4257a3da3bba91d9ce1a0cd980a4dad96314cbd962ace9d953f517d92f797bd909a4cbd8a178c2d8a058a1d866e599d7a55292d76b586dd744e4e4d714b7dfd702bf77d6069045d56e1b5dd544fd3ed4faffb6d4029aa7d3c2bc15d3770f2dd3261dd9d303e22ad2ef3c3dd2e7ae7fd2cc32a8d220727dd1d1994cd1866965d157a9bfd0a58c92d0a04b2cd08ef8b3cfeaf2a6cfe6bf07cfa4eee7cf2bfc21cf2a06eacee4c0d7ce88a557ce21b05ace092ae1cdfdc547cd8669b3cd75390ecd221a8ccd087d4b
  | 8, 11 => 0xf4ea3e47f4d53b27f4afca68f4abbd70f4a87c20f3481209f2d80fa1f2d76f2bf2d2750bf2becd6af29d48ebf2806609f23707acf16dda4df110d2ecf0cb414af0ca0198f0c94cbff07ed1b1f062e301f02010b5efa22a00ef83ac5cef56e089ef463ff4eef0d408ed4cb68ced407379ed235708ed1372d8ec49cb77ec02065cebedfa60eb9a0147eb96dffceb3a2a73ea35130de9b0e5b2e98d012ee9310227e90c618ae8083267e7b46f4be7a23e5ee71ca81ee6c9add1e6b6c017e6666fb2e60659a2e6004226e5b9d19ce5b3348ae591dc4ae57b7d34e4fa4eb6e4f1973be4491768e3e7eb29e2b31bb3e2699555e1f7d916e1daa23be1b418c1e15a8946
  | 8, 12 => 0xffdc5800ffa59132ff4ee851ff42f187fe02d276fdcbb131fdae81a5fd7c02acfd3f6a72fc481500fbb7c077fb8c9ad2fb7f6cb6fb12882dfaea3f8cfa8ae9a3fa15893bf9305a69f88aecd1f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f60a30a3f5b7f4c5f589f083f50052a3
  | 9, 0 => 0xfbb07c3ff98822def1b3c92febbf6fd7d292fa8ecd087d4bcbc2a3a1c9544dabbe137c31b2f317faac905a35aa179779a4f402a5a31aba40a11191f49222e77085e9baae7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18207100c5494150c00244a0a860000000000038e1aa4a18003894150c03a8808a86009525054300002284a1000001630080528ca082600003000a201001804a100800000000118a6c082601c425494300e2b18809800018c4148043c4a0a8601d4404943000000009081b258c404c02024a0a86000000000001001820a10080105300807a8828286020000000002e21aa4a18075181414c000060024403d441494301
  | 1 => 0xd535080400c0a1840200104d52000030a0b1008000204880400caa1840200404942000002c8a9000001945080000c2a104000042412201000000a0828000003841400ca00c4000062416200000004008280016154800000b01c40200605082010012a4a1000004102880000071284000000000005000040510080019038800000000000e0000000006000140a100801814148000009128402000640a200
  | 2 => 0x22a8a10080000058404008081440000425082010001c091008000e05080400c422a4000045514200000004a0828009415080000829a84020000016105000826290000016048804004c08240000404062000020a6410080016324800000501c4000000894201003282090000016250804000502440200414142010003480900001814308000086a1840200104952000021a0910080000028404000301c4000061416200
  | 3 => 0x3120b1008019402880000caa024000030494201001300a90080115008804000001420a00000c01010002a0910080041038800000020220a006050820000328011008001a250800000b01440200324c82000002c2090000180454804000b0284020041412201001302a90000095038800000d1284020000012105000008288280081250804000b00440200454942010001c2a10000188454804008c1aa402003540e200
  | 4 => 0x2306a90000105434804000d08240000254542000020a011008001640480000002282000001812200001820510080195430800006a8a84000041509201003106a9008001205080400c4a1840200610d5200003020b10000119250804000b01c400006210120000034829008000030041400050a84000041494201000244a1000019441480400c2a10402002040a201001aa6a1000011502880400070244000040412200
  | 5 => 0x90800004145480000ca01440200324142010002c6090080185430804008281c4020001894200001aa071008010505480400c620240000104122000002c2a1000018c454800000b1024020005915201001b24a10080181058804004a8244000042508200000242a100000d8104800000002c2000035412200003106a90000000048404004a81c40200324c82010020a051008000a048800002ca28402003240e201
  | 6 => 0x1922a1000009405080400ca882400000580a2000022a2a10000016018800000501c4020035412201000040710080016250800008082c400003240e200000000000400095250804000712840200651012000030a86100000d505080400c622a40200600d52010012a09100801150388000000228202003241220100000070808005503880000030144000000002101000826490000016414804000b0244000025414201
  | 7 => 0x2a4a100801940488000086814402004541420100212051008010d00880400c4a0a40200058d42010002c6410080101254800008480440200404d52000021a4a1008010925080400808a8400002040e2010022a0710080105354804000002820200028d42010013009100800023508040086a184000032412200001900110080189430800008081c40000414952010020a6490080115048800006a1284020015412200
  | 8 => 0x1b009100800c900880400c021240200404c9200001924a100801053048040080a2a4000000108101002022a90000095028800008290240200415152010000001082800d9250800006a81440000650852000012a031000001605480400001822020035406200000824a1000010505880400caa0a4020035494200000008288080016434804000b21240200304122010002a051008019404880400408244020045412201
  | 9 => 0x192051000018d058804000b1aa40200324062000022a051000001235080400640244020045406200000aa05100000c9250800008681c4020005895201003088a90000109038804000b1924020045494200003084a900000d405080400640284020015494200001aa0510080194424804006a8044020063505201000820b100000d52508040000218202002540a201001920510080016254800004a80440200058d5200
  | 10 => 0x6488080000350400000018a20000000d4101000000308000000054404000001c2000000095100000008088000000454404000012a2020000094100000008a8800000042440400000822000000085100000006a88000000150400000020a2000000094101000008608000000434404000019020200000d5101000008088080000028400000c9284020043414201003004a9008001503880400848284020065109200
  | 11 => 0x154400000019220000000c81000000084880000002044040000210200000010d100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc8602e0000058081507850261208840100f070341800058281208038180a04018080200
  | 6, 1 => 0x2070001f0f074381b020403411
  | 7, 0 => 0x402064250b8486225180a05e2e16848582b150a450241309c4c12128904823110204220
  | 7, 1 => 0x1411c8c4522048644321104803f090f87a3c1d84874391c0dc4a361a8206824198902412
  | 7, 2 => 0x1209048082d894245a2c960ae242b154a84a29948a250279389a1226120964a12124903d
  | 7, 3 => 0x381b0de0412194b06e121b4d856129ac246a349a0ce66129944a6431988c2602f978ba5c
  | 7, 4 => 0x4090fe7e3e810d07c3d8f8f4243c96c084b3899c48783b9d8ea74398484a12091c87e71
  | 7, 5 => 0x3fa341086342304a04458c914524493110872da18d6081fa15082541a082424408950025
  | 7, 6 => 0x4ea708a9b4d1fd32981925d2c0818244e812309292a941d820fe1212a4d2491480951e8e
  | 7, 7 => 0x3109152a82115084282da48aea747a984a3f022944aa409091182751a8942a022a7c6a9e
  | 7, 8 => 0x5c0204a58282a96eb65a894c6045a13080085989564b1582bcce25122b924ad1c2b156aa
  | 7, 9 => 0x43890d6084189810274099c40043b19584c112b017ebe340917aba5e174be675dae8e4b9
  | 7, 10 => 0x66918583d66010482412a60488a658c9942864b218e7f3a81050c662b1186252b8944a12
  | 7, 11 => 0x6ab44485b101ccb23f04098482802351a6d225145a2d045b3c50a2241d410242b8113ece
  | 7, 12 => 0x15b68e2d94e9d880740435c500814150b4ae36095b0651235d5c1255849260439b589808
  | 7, 13 => 0x3d8fc50257037cb62560a1918de12095ba0e04095b8675a1f9705c36365b6690912c105f
  | 7, 14 => 0x53b986a4512891ca0412390608b02315a22f71811c4751804926e1488104a7f52021bc24
  | 7, 15 => 0x693b05aeb2bb3c24254988c5a211fa98486175091d2e8020ec483f11885ce622b9291624
  | 7, 16 => 0x5a97892635a2d5e079040edde251d3b9ac39490486c251d8951e241d21c4a39768e06425
  | 7, 17 => 0x1ca88504c2e07d74042b975b4f2123c4f204129c8763f28891bcae090a09258282bc7e25
  | 7, 18 => 0x403e5a6f810a91ee087b2a4106d7ab34ea6b7a20cfed75ca04da121033410dc12091e612
  | 7, 19 => 0x141491004428114e247327c485204220bcfe18214a8fd1295c10272a021f8041fbec4afa
  | 7, 20 => 0x1f8104a9b158a490ab0439603006084936732ba687a25693444075043a4acff128945068
  | 7, 21 => 0x8289482d91209081042bc0d3a405a40946a16b95d5c3e3c8480804519294231090958e79
  | 7, 22 => 0x84891490878c1c482563885101240b780804129e4ae713a84a0c24268e8d8653cae0c412
  | 7, 23 => 0x204926c286245a4d1859fc103a092f4490a45950e070682f50c565a89856c52b010f625
  | 7, 24 => 0x1b048488f120862c7f8ac51125489a1e2511090219e80168222008248221f0e11c34ce21
  | 7, 25 => 0x4c124103112a5a322c120aca82a148204abf55810662c1135876088c0e8727f0445d4c8d
  | 7, 26 => 0x693788f1c121d4829b14124811b47890bca26d0fd8857020904a1212abd523a2bc682475
  | 7, 27 => 0x598204b21590fe411f1297cb4913c8223cba2914d586d2d04810cd269ec7edc593b63a5c
  | 7, 28 => 0x2d84910853829dcd27930947e0892810602502490ac210402008d39199e445f12848d225
  | 7, 29 => 0x2a090492972c2ca4280409064040911d820812a282412100f8b6e994094247b120f8a412
  | 7, 30 => 0x39cb4c2d29628c768f50b450608094ad1a08120944a542b820240444ca9023f0426d0e42
  | 7, 31 => 0x44d40822490a0483b5135e68ae1f98a66251289055329882260242ca612c61978ee5c54
  | 7, 32 => 0x262216428130955c129dbc44aac232a824ae094e84a3f0908673389bb666c9212164249f
  | 7, 33 => 0x122e4fc4917d0048c79f8927cc25cb36163f9e848643f262f5bc53840967825342cda004
  | 7, 34 => 0x178ff45143044e8ba20c8246f1202008125fd0c48120222e8480a09a12c24
  | 8, 0 => 0x140a1da3f2b8918e42a6d32983f0419e90281252e9507a4d228e281231c4868838224b46
  | 8, 1 => 0x1410aa8280954e8f4e1431d534963d48bd51a853c5068a4a985004639798e24a71d44828
  | 8, 2 => 0x625307f0d0453048bf76d668c04add698e5eacd607ea92b8a193575fd3009562a096aac9
  | 8, 3 => 0x2129abe08b00a024281457c7e086219c10a93c895db5e53108255d86d5ddaeda3178eb5c
  | 8, 4 => 0xab8a0500433bb6995f0941e9ca612d3690a6ad5304ac7025694ca6a8d2c24241417ab557
  | 8, 5 => 0x1229aa808b0afd52421429810bf2a2a6b242041794d57ac97a914c54d598f52ab8487f52
  | 8, 6 => 0x457aa95d1fc60ae28ad8105163638a07e42020207f62043b47e2821090bcc4b158ab03f
  | 8, 7 => 0xa9d26a34663c3410240951cf228acc1ea14f92c1c50a6a40945028b0d920e3fa3266af5f
  | 8, 8 => 0xacd50243283b2589543a8105024a51784a42aa41ddac7b2012b353b28497e240255d8e28
  | 8, 9 => 0x54bb60e0862151db463ad6d8e08125194d4aad84a98085fd544925add3152044c892b212
  | 8, 10 => 0xa8d6a3165b2d669761aed52ae252141c08081457c7e242153ab81212c34243f625182566
  | 8, 11 => 0xaa0a2954654d541028a554824a6aa56d7e04020a2af665353c7e28125329ca6a6d1808c7
  | 8, 12 => 0x53091325e1456e8d6604560bcc72b89008a9190a07e4263d497e242a0915364b1d642468
  | 8, 13 => 0xabd31534eaa298bca92f1e6ac282b8a2bd5da60487e2504022a146140c98e281258810a6
  | 8, 14 => 0xadafc25541410aa228a8d99da28141e69025213120e5eb2892a907143b588088c0104808
  | 8, 15 => 0xa641d7f59142987e28a88fc7e545f892b959ad8a2c7461284a934e1fb1cd157532a4cf54
  | 8, 16 => 0x12d8988426241c495902542ae542f3104a325f97a9808095587e24a65300965ab5199346
  | 8, 17 => 0x929a9e1254d6aa224a70484b4fa657c484212552a224548908442a882050c4aa585db51
  | 8, 18 => 0x241eb347ab8a2a4bf210228f4c92d1ac159128907e1209496c867acb104a25a641eb74a
  | 8, 19 => 0x41d47ec464d88bd58020917e282f0a04804129a0bc5ea890850bf63d321a044c9798e28
  | 8, 20 => 0x343b4105ea753a99655481050241454553591fd3a93557690aae241253aa824aa97810c4
  | 8, 21 => 0x142982424b189448bf145644abf3cafe99540451ab8c483afeb008a3435db66a68a2b90d
  | 8, 22 => 0xabd42a74ca8810254c21096ad5e33890495da58a0854612092a65ea70954c32143102560
  | 8, 23 => 0x63822a95b2156ec024620a050a62bd54103f143129d51531d58ebf54d44642863d514cc7
  | 8, 24 => 0x8c3b45012ae56cf3185fd6eb2bf2f53008281404a8c24530488412aa2a6b228
  | 9, 0 => 0x140207e08040fc503f04020103f040207e080402010081f8fc5008140fc7e08040fc7e3f
  | 9, 1 => 0x3f140fc1008
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 4 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 7 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 8 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 600 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 346 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 346 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282362879974537467758356774833356800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111002__k11_aux

theorem PEqualNP.Outside.V_meta_111002__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362879974537467758356774833356800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282362879974537467758356774833356800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111002__k11_aux.upper, PEqualNP.Outside.V_meta_111002__k11_aux.lower⟩
