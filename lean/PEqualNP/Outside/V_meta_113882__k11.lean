import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113882__k11_aux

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

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfcfc808000000000fcfc808000000000fcfc808000000000fcfc808000000000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xa8a8a8a8a0a0a0a08080808000000000a8a8a8a8a0a0a0a08080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffa0ffa0ffa0ffa0f000f00000000000ffa0ffa0ffa0ffa0f000f00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffff8888ffff0000cccc000000000000ffff8888ffff0000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0ffffa0a0f0f0000000000000ffffa0a0ffffa0a0f0f0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcfcf08000000000fcfcf08000000000fcfcf08000000000fcfcf08000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffa8ffa8ffa0ffa0f080f08000000000ffa8ffa8ffa0ffa0f080f08000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffa8a8ffffa0a0fcfc808000000000ffffa8a8ffffa0a0fcfc808000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff88ffffff00cccc000000000000ffffff88ffffff00cccc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0ffffffa0f0f0f00000000000ffffffa0ffffffa0f0f0f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffa8ffffffa0fcfcf08000000000ffffffa8ffffffa0fcfcf08000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_55
def pairsG : List (Nat × Nat) := [(7, 39), (18, 50), (19, 51), (20, 52), (21, 53), (22, 54), (23, 55), (34, 50), (35, 39), (35, 51), (36, 52), (37, 39), (37, 53), (38, 39), (38, 54), (48, 50), (48, 52), (49, 51), (49, 53)]
def r1sG : List Nat := [7, 18, 19, 20, 21, 22, 23, 34, 35, 35, 36, 37, 37, 38, 38, 48, 48, 49, 49]
def r2sG : List Nat := [39, 50, 51, 52, 53, 54, 55, 50, 39, 51, 52, 39, 53, 39, 54, 50, 52, 51, 53]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [54027016942642, 54035573322292]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00000000ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7ff80f00fc1f1e431f3e1b55
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffadfd5f5e575f3e3b55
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

namespace S_103
def pairsG : List (Nat × Nat) := [(5, 69), (7, 39), (7, 71), (35, 39), (35, 99), (37, 39), (37, 101), (38, 39), (65, 69), (67, 71), (67, 99), (68, 69), (70, 71), (97, 99), (97, 101), (98, 99), (100, 101), (102, 103)]
def r1sG : List Nat := [5, 7, 7, 35, 35, 37, 37, 38, 65, 67, 67, 68, 70, 97, 97, 98, 100, 102]
def r2sG : List Nat := [69, 39, 71, 39, 99, 39, 101, 39, 69, 71, 99, 69, 71, 99, 101, 99, 101, 103]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [73697937532741]
def xsM : List Nat := roots_103.map (· &&& dom_103)
def goalM : Nat := goal_103 &&& dom_103
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaec3d489
  | 5, 0 => 0x57a150e6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000000000ff00000000cc000000cc000000cc000000ccf0000000f0000000f0000000f0cc00000000000000cc00000000aa000000aa000000aa000000aaff000000ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xf83e2969ec639e809819dffff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93eab6bed6fbea4bafffffff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_103 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_103 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_103 == dom_103) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_103 goalM u ys) : RunD dom_103 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_103 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_109
def pairsG : List (Nat × Nat) := [(5, 69), (8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (36, 44), (37, 45), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (64, 72), (65, 69), (65, 73), (68, 69), (68, 76), (96, 104), (97, 101), (97, 105), (100, 101), (100, 108)]
def r1sG : List Nat := [5, 8, 9, 12, 12, 13, 13, 36, 37, 37, 40, 40, 41, 41, 64, 65, 65, 68, 68, 96, 97, 97, 100, 100]
def r2sG : List Nat := [69, 72, 73, 44, 76, 45, 77, 44, 45, 101, 44, 104, 45, 105, 72, 69, 73, 69, 76, 104, 101, 105, 101, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [106709087759432, 45240522459180, 106709153237061]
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
  | 0, 0 => 0xf83f80003c7ec603f931b365ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fa8ad7dfed697f973b365ffea57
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (34, 50), (35, 51), (35, 99), (48, 50), (48, 112), (49, 51), (49, 113), (64, 80), (65, 81), (66, 82), (67, 83), (67, 99), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114)]
def r1sG : List Nat := [16, 17, 18, 18, 19, 19, 34, 35, 35, 48, 48, 49, 49, 64, 65, 66, 67, 67, 96, 97, 97, 98, 98]
def r2sG : List Nat := [80, 81, 50, 82, 51, 83, 50, 51, 99, 50, 112, 51, 113, 80, 81, 82, 83, 99, 112, 99, 113, 99, 114]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73749477143120, 38565641932850]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x88a30add
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000c000c000c000c000c000c000c000cf0000000f0000000f0000000f0000c000c00000000000c000c00000000a000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0fe06381fc003c7f800700dacd97fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f0fea6b8bfcabfdffa82f51dacd97ff52b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

def isoMv_117 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_iso isoMv_117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 36, 44)] (by decide +kernel) (by decide +kernel) low_55

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 69), (7, 39), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (35, 39), (35, 99), (36, 44), (37, 39), (37, 45), (37, 101), (38, 39), (38, 46), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (64, 72), (65, 69), (65, 73), (66, 74), (67, 71), (67, 75), (67, 99), (68, 69), (68, 76), (70, 71), (70, 78), (96, 104), (97, 99), (97, 101), (97, 105), (98, 99), (98, 106), (100, 101), (100, 108), (102, 103), (102, 110)]
def r1sG : List Nat := [5, 7, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 35, 35, 36, 37, 37, 37, 38, 38, 40, 40, 41, 41, 42, 42, 43, 43, 64, 65, 65, 66, 67, 67, 67, 68, 68, 70, 70, 96, 97, 97, 97, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [69, 39, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 39, 99, 44, 39, 45, 101, 39, 46, 44, 104, 45, 105, 46, 106, 47, 107, 72, 69, 73, 74, 71, 75, 99, 69, 76, 71, 78, 104, 99, 101, 105, 99, 106, 101, 108, 103, 110]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [106709087759432, 112335998240812, 15831873176904, 73732427565125, 112215741122604, 47344555083052]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb0028674a3f1d6576bd497411a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f000000000ffff000000000000ffffffff000000000000ffff00000000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fffff0000ffff0000000000000000
  | 0, 1 => 0x55550000555500005555000055550000000000000000ffff0000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5473906854732647326065432106
  | 7, 0, 0 => 0x5473206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03c0007e7f87003ff80007fffffc007fff8000000007f807ff8cc33c7861f8660383b661de6570fc3fff818078fffff80000000
  | 0, 1 => 0xfc7c499e219a8000007fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf13c92afeff87003df8000557dffc207fffaa82aa696ffca7ff8ccb3c7865f8665797b663de6570ec36d5010078fffffd511557d
  | 0, 1 => 0xa868499c219a8000002aeeaa82
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb1606fc28166842f57517cde3cb3cd0b2c92a790277dd4931e17f50e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x63
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(5, 69), (7, 39), (7, 71), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (34, 50), (35, 39), (35, 51), (35, 99), (36, 52), (37, 39), (37, 53), (37, 101), (38, 39), (38, 54), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (64, 80), (65, 69), (65, 81), (66, 82), (67, 71), (67, 83), (67, 99), (68, 69), (68, 84), (70, 71), (70, 86), (96, 112), (97, 99), (97, 101), (97, 113), (98, 99), (98, 114), (100, 101), (100, 116), (102, 103), (102, 118)]
def r1sG : List Nat := [5, 7, 7, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 34, 35, 35, 35, 36, 37, 37, 37, 38, 38, 48, 48, 48, 49, 49, 49, 64, 65, 65, 66, 67, 67, 67, 68, 68, 70, 70, 96, 97, 97, 97, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [69, 39, 71, 80, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 50, 39, 51, 99, 52, 39, 53, 101, 39, 54, 50, 52, 112, 51, 53, 113, 80, 69, 81, 82, 71, 83, 99, 69, 84, 71, 86, 112, 99, 101, 113, 99, 114, 101, 116, 103, 118]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [54027016942642, 73766657009477, 73766888820805, 73817992089699, 53215269037874, 54314746196532, 112249563984464]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 7
  | 6 => 46
  | 7 => 27
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb98902fbc43d9dab14518cf63bfcdac396ea1ab341a50fe14367611
  | 6, 0 => 0xfcb86c3dfc456964fa3cc45cf7f725b7f63e726bf3917ff7f0f3c376eda32f29eb787581e7ff289fe76519b7e6b72efbe422cd46e251893be1d11418e1bfe3c0df952a18dad3e392d2e2d68ad1b30fc8ccf1c942cb219187c88c2382c7238903c6ff8b21b91d70d1b87202a7a2653074972d9cf28f4cbc8c85c3903d79e044d46e45840f6e1e8b476bfe2a8468a04e185dac0afb5abe33c854851eb54edae85f49d7b28a40b0c644304879cb235584151d7f12381d741b30
  | 7, 0 => 0xfee325e5f8ad5c21f8739231eda32f29e1bfe3c0dcd4d7f1d3ddc970c5580fd0b81bd1329c3a8c3992f883ab87baa2dc7ec2570e7364ddb36c19aef86ad3d40866c2c4d164980b2963548af55fd6c4a35fbc4a4a5b711ee35b2202474c026c32292c55cc14543f840c0f5fe5
  | 8, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00ccff00aa00ff00aa0000000000000000ff000000ff000000ff000000000000f000f000f000f000f000f000f000f0cc00cc0000000000cc00cc00000000aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | 0, 1 => 0xaa00aa0000000000aa00aa00000000fc00fc0000000000fc00fc00000000000055000000550000005500000055f000f000f000f000f000f000000000ff00ff0000000000ff00ff00000000f000a000f000a000f000a000f000a0cc008800cc008800cc008800cc0088ff00aa0000000000ff00aa00000000
  | 0, 2 => 0xf000f000f000f000f000f000f000f00000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ff5500550055005500550055005500550000ff000000ff000000ff000000ff330033003300330033003300330033ff00aa00ff00aa00ff00aa00ff00aaff00ff00aa00aa00ff00ff00aa00aa
  | 0, 3 => 0xaa00aa00a000a000aa00aa00a000a0aa00aa00aa00aa0088008800880088ff00cc0000000000ff00cc00000000ff00ff00ff00ff00ff00ff00000000aa00aa00aa00aa00aa00aa00000000330033000000000033003300000000aa00aa00aa00aa00a000a000a000a0cc00cc00ff00ff00cc00cc00ff00ff
  | 0, 4 => 0xff00cc00ff00cc00ff00cc00ff00ccff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00cc00cc00cc00ccff00ff00ff00ff00ff000000ff0000ff00ff00f000f000ff00ff00f000f0ff00ff00cc00cc00ff00ff00cc00cca800a800a800a800a800a800a800a8ff005500ff005500ff005500ff0055
  | 0, 5 => 0xfa00fa00fa00fa00fa00fa00fa00fafc00fc00fc00fc00fc00fc00fc00fcff00f000ff00f000ff00f000ff00f0ff00ff00ff00ff00aa00aa00aa00aaff00ff00ff00ff00f000f000f000f0ee00ee00ee00ee00ee00ee00ee00ee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb1ca1855207286014b1c324551cc081014b1ca24052070c615440c20405
  | 6, 0, 0 => 0x1c605758062c71945c061c360158062d11c3240654b1c605761c319458062c30814c065470c605662d11c3080654b1c319462c30524c062d11c348062d11c318564070c63c061ce0c604062c70c63406
  | 6, 0, 1 => 0x2c70c678062c70c650062c31944c062c70c250061c3052580654b0c6053654b1c308167470c6040654b4470c667070c204062c70d4480654b1c305262d11ca18062c70c66c062c70c168062c70c66406
  | 6, 0, 2 => 0x2c60574c062070c604062c70c684062c70815c062e01c318062d11c65c064481c318061c318158060c605358062c70c67c062c70d804061c308158062c70525c064470c65806
  | 7, 0, 0 => 0x2c7a4318101cb1c3181500770b1c318101cb1c3a0604072e71c318101c02c70c6040600b0c605301a62c70c6040700b1c3081018b1c3946040700b4470c6018b9070c6040700b1c305201a32c70c6040740b1c318101e22c70c60407
  | 7, 0, 1 => 0x2c71815c062c7b4318101cb4470c604070070c605601802c70c650062c7b0318101c054b1c318162eb1c318101cb1c31813c072c70c6a8101cb1c31815807
  | 8, 0, 0 => 0x2c70c60406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7e007ffe330cf0061fe1e60383b00000000000001f8000000f03c001f87f81f30000061e00000383b70776665fffffe00000000
  | 0, 1 => 0x3800707700003f000007fe0000fc7c4818880003c0f0007e00000ffc007fff800000000001c1fe07000380007787980e001f9dc0000
  | 0, 2 => 0xfc3ffe07807e000ffe0001ffff000007fffffffff1f123e226668fffff81ff8001ccf30ff9e01e190383b7e777ffffff0edffff9997
  | 0, 3 => 0x380070776601c0e0ec001d8186cc0007f8780003ffffffffe00000383b707700000cf001f9e000000383b00706601f30ffe061fffff
  | 0, 4 => 0xcc33c7f87ffffbff001fffffff8fffff8187f879bffffff801fff8fffc07fffff81fffcf1ffffe1e60003800776661ff1f13fe23fff8
  | 0, 5 => 0xf3bfb71ff7fe5ff0ff007ffffe7f03c07ff87fffffffffc1dd9997fffff81f87f81f3ecfdc7dff9f7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa696ff2afffe332cf04e5fe1e6fffffc84455576a9a5bfcabfff8f13c925f97f81f320804e5ea0a25797b70f76665ffffff2111555d
  | 0, 1 => 0x5782070f72220bf6080dffeaaa200000000000003c4f2497e5fe07ffc207fffaaa8bc4f2497e5fe07ccb3c1397f879bff081fffeaaa2
  | 0, 2 => 0xec36da06807e000f7e0001555d0000037bbaaa8aa1a123c2266685596900d50001ccd30fb1a01e19ffffffffffffffff5edffffbbb7
  | 0, 3 => 0x5796970f76621d5e5ed435d9197eec207fbfaaa8bfffffffffffff5797b70f76665ccd001b1a00a005797b60f56645f32ffe4e5ff5ff
  | 0, 4 => 0xeefbeffbfffffbffadbfffffffafffffdbd7fd7ffffffffdbbfffdfffe97fffffa9fffcf1ffffebe65597930f76661ea9a5bfcabfff8
  | 0, 5 => 0xf7bfb75ff7fe5ff6ff4dfffffe7fb7dffffbffffffffffe3dddddffffffedfd7fd7f7edfdcfdff9f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 36
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff5746acfee325e5f610c9ebf3c517bbedbd8510d52f0985d3ddc970d373ae58d20785f6c9410d48c3c3a895c077cac1b73a2bf3b726badda78444039e8b45489d85a9549b19da839283a9868c3595b1797031357763797b66c2c4d164980b295fd6c4a35fce0b355b711ee35946653b54e35e654c026c32442625c73b9a1fb93b0fcc94135bf4211001225c0e0204c6
  | 7, 0 => 0xfe93ff06fdf919b2e37a9bc3da8dfe87b99b7f08b16773e6ae8b2317ab989b5c85e85c638381e5777fb5030879675eb66fad8d066981f9dd6502e0db200bb9b715eddc020e7a6fca
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc4101c410000003000000000100002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x41c40a2082c20c2012003288
  | 6, 1 => 0xa41
  | 7, 0 => 0x1221864040224b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 46 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 46 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 27 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 27 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 9 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 9 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 64, 72)] (by decide +kernel) (by decide +kernel) low_115

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 36, 44)] (by decide +kernel) (by decide +kernel) low_117

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (7, 39), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (35, 39), (35, 51), (35, 99), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (37, 101), (38, 39), (38, 46), (38, 54), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 80), (65, 69), (65, 73), (65, 81), (66, 74), (66, 82), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 76), (68, 84), (70, 71), (70, 78), (70, 86), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [5, 7, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 35, 36, 36, 37, 37, 37, 37, 38, 38, 38, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 67, 68, 68, 68, 70, 70, 70, 96, 96, 97, 97, 97, 97, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [69, 39, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 39, 51, 99, 44, 52, 39, 45, 53, 101, 39, 46, 54, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 50, 52, 112, 51, 53, 113, 58, 60, 120, 59, 61, 121, 72, 80, 69, 73, 81, 74, 82, 71, 75, 83, 99, 69, 76, 84, 71, 78, 86, 104, 112, 99, 101, 105, 113, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [112335494917192, 40867573410855, 112284460599340, 112279742990416, 112395622495282, 40868247717159, 73852486043747, 40927872109100, 110072045585736, 112284460601394, 106838271084643, 73801147369543, 47412767306802, 112395723877428, 46309467964716, 62857469703218, 62858480272690, 112284054734900, 62797847414572, 110076344216904]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 52
  | 7 => 503
  | 8 => 478
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xffc6108ffa830bc2f9deeeaff46f4fc7f0f69517edc5f2e9ea85c2f9ea1a851ae5801d0de315fd22df4548b4da99e5c6d12d4ba0ce934bcacc0bba9dc57362dbc405e489c001035dbf514679be7b06cfbe67bfb3bcc2c244bc7b7454b1c02771adf4fb33a7659d22a40cc527a3e338379fb9c3449bda2ff198f0026f9712df8d96d42874944dd4ca9096f44f8b72df2386c6548e80a051e97dd7122578e1058f717402b76dbe6c1165dbb6055e8d6d2a5e0cd01e4a219f00479e02e83b2e57a12c0753bf1b9926fb03ecbb9301927199
  | 7, 0 => 0x1abab8251a8ed1bd1a1711471874ded017edc1b717bf34b4179f56e0175808f01733f6151720c06616ac241d1677a176166030cc165248d915ff762c15fdcf3d15e1007b14f279e51451c20913ffcb9c13b495d2137d159a12a9864311b19f2611a581a210f54e0810c2f505109ecf341019022e0fb4034e0f8dc2d60f3ad1d20e41ea2f0ddda9c50dbeb8340cebf57e0c902a490b37ca880a43a2c80a427ada0a35e04f098f4acd09380fd4092e377c091783d6089a90f1080ed280080399df07b3f6a507778738076ca8b5072f532d065ade4e060a6a3f05f4b6be04e6c9e204bc783904ba0e4303b66013037ab4c9037872b202f6ee5300e3454100bd3370
  | 7, 1 => 0x390fcfdc38a5bb7e36c2c61036b585e2366f70bd3652973f35a094a83561c05434f2d6df32988ce531e4291431b0e48b3139b3d630fc9c9530e893b3308d71053056d5992fa440a72f890e292f3ec9ee2ea2529b2e92a2222e51cea52df7d7e62dcef4e22d62ead42d606b5e2c0bc31d2b4fb9e82a994cca29dbb78d297ee83428f587ba28e734462822d25f27daf61927cd54fd2763609f26c4706526bde4b62690bff92650a4c82634f4c42604191425c807b9258e4f99254d36b024f5f74b24a7126b23dab2aa23daaaca239e6b4b22ee6797221de1df20ae55401ed15e401e5ed8be1e502afe1e066d8b1dd37b561d6063d91cadccc41c1b4f211bf5e104
  | 7, 2 => 0x5ae54a305a25d20559b50b9859b0e18758ce122c57896fd0577cac4656b3e7e056a8dc01567627c15566d9d9548765b6545a9bac54070ae553663cfe533d8a4952bef0ce5283bea751f3d5ae5149e0dc50833f635022699e4f7a0c0e4eddeff44ddd2f934db334394c83a5fa4b55af064abd17144aa167104a323b80495d7fa1492d7257491384b748eba98648ac8947485f1f0448471d16466efaf845d8cf744574402344d4169444a83e89428bfec1427f1bbf426523954238d4a8421dfd1941af5a81417fc0944164619d4120f1b34062af3140383abf3f61959f3e02b9c43dab0aa53d541f533c7aba583c1464d73b56b80b3a9dbba6399d3ed8396b9b11
  | 7, 3 => 0x7e0913087ddf8e827da049527cc9d9287bf5e21c7b2df68d7b2246947b205a2c795538f878be18cb7897571878737d3177f13b087799965376ce39f6758401bd7567283f7473effc7468dbe874422f0a73df3df271b6386670d40c7e6ed9b0ba6eb8d1a76df9b6296da735336cf2899a6cd624db6b34f9f16af397156a42d5ae6782860066028f3c65fb578f65c90ccd65a550f964ca940363e7f16763d279b563a10d956370652b62ccf2c461b2090b60fd27c85fe289355fe0b2175fc444005f9283995f57bf115ef28c9d5e84028c5e308a1e5de5ef405ddcb2805d7c42285d7369be5d448e255d2738d75d0d16985c8581a55bc1c96e5b2f385c5b21f82e
  | 7, 4 => 0xa7474a8ea6971700a639a73ea5ecd2b1a5b70c88a5b4ef13a500c3e0a4917b8da460e4d3a458f83ba1bba7cca13bc272a0aa0458a07a1b659ef5815a9d94ea5e9cf143809cc33aea9c542b6c9a9a9c9d9a0adbb49a091a5599f0740999d39a8b993a6305991dcefd9876011e97b68f5e97acbdb197033c9d96c3850395a6371491d10b01910866ae90fc68cc90faa9728ec4c75f8b7232308a6c67b38a6a40068a5c58138a11c3458a0358c089b5f8108946cc80875bae1686d2dcde86a5779885af16cb85325e86847c1013847892e483fc51d983ae5f9e82af60f181dfdc0a8146080f8145c02c809451947f7740317ebd748f7eb5b3787e69aead7e09bf00
  | 7, 5 => 0xc647bb61c62dc337c61e73d1c5ba0898c56630fac553f016c5321e52c4a1cf13c47709d4c3ec82f8c3e25d53c3d239f0c3246cf4c2959a8ac19d0f9bc15db5ccc0c99b53c03691f8bec7264ebe31eb63bda6d551bd816734bd67066dbcb499b3bbcfd5a8baa00935b966b376b9012b50b89a4bd5b83bf28db7fe05cdb7ae08a2b7abe818b739b4d9b71603e4b6960dfbb635e9f2b62f0854b5f12616b5a3bbd3b574d8fab48a66c7b37d6ce8b33107d2b2df2d80b2de4f3db20c4066b1bad7c1b03607c1afe89d7eaf7c2f46af5c0aa0af2f0684af18598aaed6b252aeb14435adb33eccacf5c393acf3061cac65e7a8aafa63baaa98bc22aa85986ba9497ebb
  | 7, 6 => 0xe592816be5661d35e4cb9d88e4bb9820e3fe676ce3d9d697e123dac1e0943642e0466f40e02ea024dfc005fcdfb0ad65df3f092bde50faa1dd989cf2dd23eededc3e8f5edc198727dc185a64db89aee9db8828b0db3e52f8db12bdacdb028047daeafa2fdabf9265d9c529f5d7e9df34d74b9fccd72631afd6e6c563d69e9c4fd633f60ad4a27a0dd4550fcad240b5b8d1e0bd08d16c9a71d0328d07cec838b8ceb9b6ddcd97494dcd7b9949cd679067cd2dcdf1ccf611f9ccd5d24dcccb1e18ccba9fc1ccab5ddbcc9c318dcc88d239cb82671bcb7526edcb214f4fcb03894cca148ff1c970e913c94fc850c8ef08dfc8c84686c8a7baefc68757acc671ebdf
  | 7, 7 => 0xffd52eb8fed01455fcef2995fcd4e632fc09642efbea10dbfbb044bdfb4daf6afb48ea22fad2f087faa06856fa2ef952fa16eee0f9fb3edcf8b68fc1f7aedcd5f7ae3510f7a0f4e2f766e720f65c70c6f64e45d9f638aeeaf477ebd1f3a4a64af3324ae0f2eaf353f2a5904bf256d183f25253aef2132242f1fa5d86f1e5d68df0efa983effff156eed46c98ee893859ee5c41c7ee0f2c2aeddd5b5feb7388ebeb5b6847eb477ce2eaaaf7a5ea43a18aea27aeb4ea267ae4ea010cc7e9d2a346e954da0ae8c6abf0e8b96856e8975068e7a3386ae73c13c8e5abbc3a
  | 8, 0 => 0x2406283b224ab55920ffd2cd20e76f152073dbac1f6c42e51f1de2f31d48f2521cf51ab41cca14431c4f9d401c429a3b1b7a5e6c1afe2ed51a69146e1a19358c19adf713198c707318f697171884162217beeb9215ecdf7b15dc6f641526407d14e4c638143b447a13e03d4013b9b2991398ef50137f559c137a925a11a74fbc10cf47f70fd78a7a0fc3b1df0f4b63b70f3ad1d20e5a47ce0e24f7b50dcb36fc0dadfa5a0cd5cba30c7be21b0bfe0a830b0c56a20ab35a530a7b81a90a6e173a0a39349c0a332f5109b19a3508f35af207c4f17b07778738069910f806561d7e053879fc04c06354029f3d0302211b0c02073845012c952501203cb500ddf2a3
  | 8, 1 => 0x451c491b44bce07c42a9660541a5e610416b83fa4129e34b41063c8740cb005240c7e707404f1c0b4005044c3ef803273e70b6583d6e44253ceb48163c5a87423bef7fd43a4adc8f39a40a0838e1339038ce8fc038b59803379bce5137933a553758d8c136ba1cb136b8da2f36703f893670394336650291360b2631353ad8eb351f28e73517af4534f241283415ef4932f7a626329b60fb31cd2cc230ef0df92ee480802ecb0af82e5ad0f42e4d59812dc2dfc42dbc729b2d121e5d2c1b908a2b1fd4852adb030f2a709c152a4383fa29d9da5e29c1469029bd37e2292cd5a028c7ba932770017726bb18582617efd52603f20d254a64ef24ebbc0224582c84
  | 8, 2 => 0x6633c4bb650d0185649c97a1648b31c7641f1403640b0b2163794d07632cf89862e4a82462c0d36d61c4ca09619d587e61437d3a60de9ed75f9283995f42f66a5f0070025ec4e5225e76f40d5df314645d9313835d220a4f5d16d8ca5cf92bd15c09abb45b642e405b4549cd5b104e755b0a368f5ac0cf515abc8ed05a85d80d5a3189ca58afec95582b812f5709eed6545cd59952f4ce4052eae3c052c7434050a5f51e50a4bc874fd860234fa6d10e4f3dc68f4eca5aec4ea4dd984ddd2f934d3988b54c197ce34beff0934999d4f84982a83a4974c04748c49ed048729a8747fa03ff47aa8650479eb2bf4747e7a84729fcca4719203d465f8381460f7327
  | 8, 3 => 0x86b12f5d869920c3866a8faf863e8dca8552cf17848e7339846c584a84515c628319792380bf2f2980761e007fd0a08c7f07cb617ebd698d7eb1fcf27e439ce07df89e587ddf8e827dc3de7e7c9d6db97c5139427c35fc257b6994847b0689127b0410d47a7d5151796de2c779026b7678bbf1df789c2ad6781bbe887761408c7703944875f5044775ae762f75799391748f851c7433b9e7741e585273e2a59b73d6544573ce2ab6739aba4d71a5fb01712e11c7709f29e06fe72bac6fe1d9f36ecbe70b6e99fac66def1a866deb298d6ddf9bf86dc9ac696c5d9de16c3fb0cc6c2af9786aad1ab56990f250698745fb6905f1de688437c2668492776673a3f3
  | 8, 4 => 0xab31a285ab2c30bbaaab0016aa7a4ec3a86d7689a854886da850758ba8249728a7451c10a7325707a707e295a6c36e48a641cd3da6132c8fa5b90342a23a47c4a1f93924a0580e3a9fe86e8d9fdffdca9f7083209e57715f9e2ebeaa9ddc40279d7dd3be9d74f3089d4346a79d36e4da9cc887c49cc2dcc39a24df759a1ae87b99e605dd9980045f9954742998a02c339856c76d971576b3961097e3943c37c0924c0e4490ca03d590bdf752909eb9968fac9e2b8f7e85b78f76f72b8e6174548e446f9c8d8d8c8c8d7d2b808d7050208ca08ee28bf8ef468af699a08af104c38abc432d8a5c003189e55ab8891d8b7388895147884553b4878f7c0086ca8c49
  | 8, 5 => 0xcb9ed109cb4cccc0cb0bf4d2ca5fb61ac9c2ec3ac95ae30ec88e04d1c8056c20c78ef939c6d1527ac6961c3bc665ab70c647bb61c5abd254c4fea445c4c3a943c3fbbc62c3951c46c35c2706c31a71ffc2838668c267a10bc24a4dcbc1c961a3c1a17268c05ae385bf45b7d7bf203be4beaa9bedbe9151c1be33af47bd343ab3bceb6dddbcd86f7ebca76cc7bc7ca9c1bbe65413bb8c1028ba7e2584ba193071ba0d321fb94a71c2b917cd8fb8c5c946b7f3667ab7304f88b6e81122b6c6f64cb574d8fab5025378b3a73663b2eae545b1c03c6db1835a13b12b8a76b0ba412eafb0ccd5af18598aaedf1bd4ae42d19aacf5c393ac0707d9ab95f49fab623f55
  | 8, 6 => 0xef8f5aa1ef602a22ef463ff4ee5c5056ed77f201ec49cb77ec02065ceb6b4fc6ea52f08fe9c11186e8975068e8509b6ce815afe5e7b46f4be7919837e6c9add1e6b6c017e6666fb2e646e807e5ca1755e5439b84e4fa4eb6e4f1973be3c3ef0ae1f929c0e1daa23be145aa89e144e1cae0d5b63ae052c65fdffc3c88df80c0bcdeea97d0de2301cddd2676c2db9cc1d4db6181a4da67937eda3e4308d92f797bd886ad6cd8233b4ed80310c6d76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5a17579d56e1b5dd4f48d21d4a43cbbd46d5c29d30a7f3cd134612bd12c1989cf56029bcf539ec1cee4c0d7cdfdc547cd75390ecd12eb77ccf611f9
  | 8, 7 => 0xfefb13fdfe2600bafdcbb131fcfd74c7fc6c8787fc481500fbd7cab9fba678c4fb7f6cb6fb615ed6fb443382fb0f5a8dfa3b72c5f81e769cf7e43a7df7cc7253f5fca222f589f083f4eb2b32f4e5aef1f4d53b27f4802d3af43ab31cf3f7ad9df3b5d1abf2d80fa1f27bd459f0c94cbff08bbb4af023cf4b
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe0183b01ddcd7784d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faac905a35aa83b7faa4c8726fa11191f49222e770904481bd85e9baae7be7163e7b9511f56992b6f75c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c130be63352efa422719d937851467593813753dcd120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffffffffffffffffffff0000000000000000
  | 0, 1 => 0xffffaaaaffffaaaaffffa0a0ffffa0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffaa00000000ffffffaa00000000ffffff00ffffff00ffffff00ffffff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xfcfcfcfc00000000fcfcfcfc00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000ffffffaaffffffaa0000000000000000aaaaaaaa55555555aaaaaaaa55555555f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff
  | 0, 3 => 0x55555555555555555555555555555555aaaaaaaaaaaaaaaa5555555555555555f0f0f0f0a0a0a0a0f0f0f0f000000000ffffaaaa00000000ffffaaaa00000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffff0000ffff0000ffff000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0fffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f000000000f0f0f0f000000000fffff0f000000000fffff0f00000000055555555aaaaaaaa55555555aaaaaaaaffffffaaffffffaaf0f0f0a0f0f0f0a0fffffffffffffffff0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f0cccccccc00000000aaaaaaaaaaaaaaaa8888888888888888
  | 0, 5 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 0, 6 => 0xffffffff0000000000000000ffffffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f33333333ffffffff33333333ffffffffcccccc88cccccc88cccccc88cccccc88cccccccc33333333cccccccc3333333399999999999999999999999999999999fffffffffffffffff0f0f0f000000000
  | 0, 7 => 0xfafafafa00000000fafafafa00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffff00ffffff00ffffff0000000000fcfca8a8fcfca8a8cccc8888cccc8888fffffafa00000000fffffafa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff0055ffff0055ffff0055ffff0055f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 8 => 0xffffffaaffffffaaffffffaaffffffaacccc8888cccc8888cccc8888cccc88880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000ffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffff00000000fffff0f000000000
  | 0, 9 => 0x33333333000000003333333300000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffff5555ffff5555ffff5555ffff555500005555000055550000555500005555ffffffff55555555ffffffff00000000aaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 0, 10 => 0x33333333333300003333333333330000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8888888888888888888888888888888800000000ffffffff00000000ffffffffffffaaaaffffaaaaffffaaaaffff0000ffffffffaaaaaaaaffffffff00000000aaaaaaaaafafafafaaaaaaaaafafafaffffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 11 => 0x3030303ffffffff03030303ffffffffffff0000ffffffffffff0000ffffffffffffffffffffffffffff0000ffff0000ffffffff33333333ffffffff00000000ffffffff00000000ffff000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0cccccccceeeeeeeecccccccceeeeeeeeccccccccccccccccccccccccffffffff
  | 0, 12 => 0xcccccccccccccccccccccccc00000000fefefefe00000000fefefefe00000000ffffffff00000000f0f0f0f000000000ffffffffffffffffa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa0000000000000000fffffffffffffffffffff0f0fffff0f00f0f0f0f0f0f0f0f0f0f0f0f00000000fcfcfcfcccccccccfcfcfcfccccccccc
  | 0, 13 => 0xccccccccffffffffccccccccffffffff000000ff000000ff000000ff000000ffaaaaaaaaaaaaaaaa8888888800000000fcfcfcfcfcfcfcfccccccccccccccccca8a8a8a8a8a8a8a88888888888888888ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000
  | 0, 14 => 0xaaaaaaaaa0a0a0a0aaaaaaaa00000000ffffccccffffccccffffccccffffcccc00000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505cccccccccccc0000cccccccccccc0000ccccddddccccddddccccddddccccddddffffffffccccccccffffffffcccccccc03030303030303033333333333333333
  | 0, 15 => 0xffffffffffff0000ffff0000ffff0000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a01111111111111111111111111111111155555555505050505555555550505050fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcccccccccddddddddccccccccdddddddd33332222333322223333222233332222fffffffff0f0f0f0ffffffff00000000
  | 1, 0 => 0x55000000550000005500000055fffffcfc00000000fffffcfc00000000ecececececececececececececececec03030303030303030303030303030303dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc000000000f0f0f0f00000000fffffffffffffafafffffafafffffafafffffafaa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0
  | 1, 1 => 0xffffffcc00000000ffffffcc00000000fcfca8a8fcfca8a8fcfca8a8fcfca8a8fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfc00000000cccccccc0000000000000000000000005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffff555555555555555555555555555555550000000000000000
  | 1, 2 => 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a055555555555555555f5f5f5f5f5f5f5faaaaaaaaaaaaaaaaaaaaaaaa8888888800000000000000003333333333333333ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffffffff55555555ffffffff5555555555555555000000005555555500000000fffff0f0fffff0f0ffff0000ffff0000
  | 1, 3 => 0xffff0000ffffeeeeeeeeeeeeeeeecccccccccccccccc000000000000000000000000ffffffff55555555555555554444444444444444ffffffffffffffffcccccccc00000000ffffaaaaffffaaaaffff8888ffff8888ffffffff03030303ffffffff03030303ffffaaaaffffa0a0ffffaaaaffffa0a0
  | 1, 4 => 0xf0f0f0f000000000f0f0f0f0ffffaaaaffffaaaa0000000000000000ffffffffa0a0a0a0ffffffffa0a0a0a0ffffff55ffffff55ffffff55ffffff55ccccccccfcfcfcfcccccccccfcfcfcfc555555555f5f5f5f555555555f5f5f5ffafafafafafafafafafafafafafafafa0000000000000000ffffffff00000000
  | 1, 5 => 0xaaaaaaaa00000000aaaaaaaaaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fafafafafafafafaf0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0fffff0000ffff0000ffff0000ffffffffffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0faaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 1, 6 => 0xffffffffffffffffffffffffcccccccc555555555555555555555555ffffffff55555555555555555050505050505050ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccfcfcfcfcccccccccfcfcfcf0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 7 => 0xfffff0f0ffff0000fffff0f0ffff0000ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a055555555ffffffff55555555ffffffffffffaaaaffffaaaaf0f0a0a0f0f0a0a0ccccccccffffffffccccccccccccccccffffaaaaffffaaaaffffaaaa0000000000000000555555550000000055555555
  | 1, 8 => 0xf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ddddddddddddddddcccccccccccccccc00000000cccccccc00000000ccccccccffffffff00000000fcfcfcfc00000000ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 1, 9 => 0xffffffffffffffffaaaaaaaa0000000000000000000000000f0f0f0f0f0f0f0f33333333222222223333333322222222ccccccccccccffffccccccccccccfffff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 1, 10 => 0xababababababababababababababababffffffffffffffff888888888888888800000000333333330000000033333333f0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff5454545454545454545454545454545433333333333333333333333300000000aaaaaaaaaaaaaaaa8080808080808080
  | 1, 11 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a00000ffff0000ffff0000ffff0000000055555555555555557777777777777777fafafafaf0f0f0f0fafafafaf0f0f0f0f0f0f0f0ffffffff00000000ffffffffaaaaaaaaaaaaaaaaafafafafafafafafffffffffffffaaaaffffffffffffaaaa
  | 1, 12 => 0xaaaaaaaaaaaaaaaaa0a0a0a000000000ffffaaaaffffaaaaffff0000ffff0000ccccccccc0c0c0c0cccccccc000000003333333330303030333333333030303057575757575757575757575757575757cccccccc44444444cccccccc44444444f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 1, 13 => 0xffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee00000000eeeeeeee00000000fafafafaaaaaaaaafafafafaaaaaaaaaaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8
  | 1, 14 => 0xf0f0f0f0f0f0f0f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0affffffffccccccccffffffff00000000ffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888ffffffffffff0000ffffffffffff0000
  | 1, 15 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000222222222222222222222222222222220000000000000000aaaaaaaaaaaaaaaaffffffffffffffffffffff00ffffff00
  | 2, 0 => 0xffffeeeeffffeeeeffffeeeeffffeeeefffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffccccffffffccffffffccffffffccffffffccfffffffffffffffffffffffff0f0f0f0fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffff
  | 2, 1 => 0xffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc000000000000000000000000ccccccccccccccccfffffffffafafafafffffffffafafafa
  | 2, 2 => 0xffffffffffffff00ffffffffffffff00fffffffffcfcfcfcfffffffffcfcfcfcffffffffaaaaaaaaaaaaaaaaaaaaaaaa33333333333333330000000000000000ffffffffffffffffffffffffffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0eeeeeeeecccccccceeeeeeeeccccccccfafafafafafafafaaaaaaaaaaaaaaaaa
  | 2, 3 => 0x30303030303030303030303030303030aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0fffffff0fffffff0fffffff0fffffff0ffffffff00000000aaaaaaaa00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x180a1d0180800c000e0180a1b040018001a0281006020030000c050b00c28006000180a040c80800c00050602e080100180006028582a140030001a0a0302410136000180a0e0404800c0003014220801001800060280c04100030001a0a0783810006000340c050403000c00058280c0904001800070301408030030000a040180802006
  | 6, 0, 1 => 0x180a17170b400c00160180a04018098000602810062b0030001a0602838042a6000340c051480800c00030144c0314001800060289c060200300014181300c04006000284a0e0180800c00030141c081200181a0a0303846080038001a060288842026000180a170708000c00050180803010018000602810061f0030001a0602838101e6
  | 6, 0, 2 => 0x340c05070f000c00058280c0e0404d8003b030147408003000380602858100060003414390702000c00030142e3801001800060283810021bb0006c060289810006000340c05040086ac000301408021a0018000d050181c3309b0000c051306450006000180a0e1900800c00068180a0e1880181406070c006020038000c051300c5e006
  | 6, 0, 3 => 0x28800e0400800c00030147e031f0018000d0501812330030007a060700c04006
  | 7, 0, 0 => 0xb01a060281010027000340c05070089e007000340c050202056007000280c17070200400700034144e0702004007000340c0507134980070003496050702094007001240c05070203e007000340c050702090007000348e0a0303888007000340c05010d08a0070002c14060702004007000180a17070203e007000340c05230088a007000340c0511008884370010834050702004417
  | 7, 0, 1 => 0x180a0e2c808a80070003414060702056007001080a0e01808020070003496060283888007000340e06029108a007000340c050716004007000340c05070543e007068280c0e1802004008000340a022211402007000340c0507008ae007000180a0e2b154a800700034a6060283810007001480c050702028007000340c0507020a2007001400c051306404007001080c05018088a007
  | 7, 0, 2 => 0x340c0504008c2007000b01a0a0c03810027000180a600700c04007000340e0602858100070011c160a0303810007001080c05070203e417000180a0e04008be00700028bc0e04008a8007000340a16040080200700034145d040088a007001080c050202004417001700c050700888007001080e060283806007000600c050b8200400700034145b0702004007000340c0507020b4007
  | 7, 0, 3 => 0x180a0e04080a8007000340c050200c04007000280c0801114a8007000b01a060283810287001a814060702028007000340c05071a440687000b01a0602838ce027000340c050719c560070010814060702004417000180a660702004007000180a0e3280c04007000340c0507020c8637000180a080f914a8007000b00c050700c04547000180a1707008880070003414620702004007
  | 7, 0, 4 => 0x340c05398088a007000180a3f0700c04007000b01a05040088a017000340c05071c894007001c40c05018088a007000340c0507008e0007001080c050719c04417000b00c05071bc04547000b01a47050181c087001400e060289810007000340c0e0407cdc007000340c0507020da007000340c05071b0d6007000340c05070ac88007000141c080f804a8007001400a260400802007
  | 7, 0, 5 => 0x1e00c0507020ee007000180a0222114a8007000180a0e010d0a8007000340c0507110940070003414180700c04007000180a0e23008a8007001d80c050b83804007001a80c050705088007000b01a4b030141c087000340c05040b48a007000b01a070301410457001080c050700888417000340c05071bc3e007000180a0e04008ea007000340c05040f8e8007001480c050700c04007
  | 7, 0, 6 => 0x180a1604008a8007000b00c050b83810027000340c05071a45a00700034147f0702004007000141c0222004a8007001080c050702050007000340c0507020fc007000340c0507154fa007000340c0507020f8007000340c051100c044370003414183d82004007000340a0e040b402007000340c050700c50007000340c05071e804007000340e0602838f2007000341406071bc04007
  | 7, 0, 7 => 0x340e060280c8a007000180a0e0400904007000343405040088a007000340a030111402007000b01a06028382a027000b01a0602838102b7000350206028e81000700028ba0e04008a8007000340e0602838d8007000340a0e3600802007000340c0507021000070003414060707c88007000348e0a03038060070001c0c0507110a8007000180a7b17008a8007000340c0e01110dc007
  | 7, 0, 8 => 0x940c050700c04007000b01a0602838104a7000340c050716404007000341406070210e007000b0d4060283810147001a80c050705428007001080c050702056417000ec0c050702004007002180c050702004007000280c0e1300c04007000340c0507214aa007000340c051700908007000340c05070643e007000340c050720c3e007000180a0e1300c3e0070003496060283806007
  | 7, 0, 9 => 0x340c050700c56007000180a0e39808a8007000340c0507021166370003414060702114637000341406070089e007000b00a0e04008025470003414060702004137000600c051300c04007000340c051f8207c00700034145e0702004007000340c050707c9e007000b00c05040088a547000180a170700c04007000340c050700c5e007000340e4b0283810007000340c050702112887
  | 7, 0, 10 => 0x340c050711800637001080c050700c04417000b01a0602838de027000180a0e36008a8007000180a8d130200400700034140607020b4007000340c050708404007000340e060281010007000340c050702040007000340c050723004007000340a040400802007000b01a0a03038101f7000180a0e040b4a8007000b00e060283810547000b01a0607020046e7000340c050706450007
  | 7, 0, 11 => 0x3526060283810007000b01a06028383e447002480c05070212200700034149007020040070023c14060702004007000340c05040a08a007000340c050722888637000340c05338088a007000348e0a0303810137000340c053d83840007000180a0301114a8007000340c054703810007000340c050700c94007000341418040088a007000000c050200c04006001a80c050700c28007
  | 7, 0, 12 => 0x1080c050700c04007000340a220400802437000340c050716888007000346c0602838100070003414060700c3e007000180a6f01114a8007000b01a0a03038044470001c0c050700ca8007000348e0a030208a007000340a0e040a002007000340c05070212a007000340c0e01808dc007000340c0511020b4437000340c050700928687000680a0e04008a8007000141c0301004a8007
  | 7, 0, 13 => 0xb01a060283832027000340c0507021380070001c0c05071bca8007000b00c050709806027000349606028208a007068180a8d0726c040080003534060283810007002640c050702004007000141c6f01004a80070003530060283810007000340c05070212e007000340e060288810437000340c05070212c007000340e0602838e40070691c14061103810008000340c0507020ee007
  | 7, 0, 14 => 0x340c05040ac8a007000142e0e0400802007000b01a07030141c4670003414060482004007000341406508207c007002800c050700c04007000b01a0602838044f700034140e040093e007000180a17040088a007001e014060702004007000340c0507278aa007000180a0e040093a417000180a040400c04007000180a0404008a8007000340c05071a43e687001e00c05070203e007
  | 7, 0, 15 => 0x180a2204008a8437000340c05070205a007001080c050706404007001e00c050700888007000180a0e040a0a8007000340c050702144007000340a0e040ac02007000180a0e33808a8007000340c0507008f2007000348e0a2e83810007000b01a0602838105a700028300e04008a8007000180a17071a404007000180a0e13008680070001c0c050b83810007000340c050a8088a007
  | 7, 1, 0 => 0x180a0e018094e007001a80a0e0405002007000348e0a0302410007001080a0e0400802417000340c050700d14637000340c050711800a67000340c05508f8880070011c140607020a8007002940c05070202800700035480a0303810007000340c050411494007001a80c05040508a007001080c05040088a417000180a0e51808a8007000180a0e1800c04007000340c053d8b85a007
  | 7, 1, 1 => 0x3556050702004007000340c05378088a0070003554060283810a67000180a2604009520070003414060702040007000340c050700cb4007000340c0507021500070003414060407c8a007000b01a0a03038060270012c0c0507020a80070010834050700c040070001c0c0504114a8007000340c0801114dc00700014100222804a8007001080e060283810417000b01a0602838061f7
  | 7, 1, 2 => 0x341406011108a007001080c050700c3e007000b01a0602a84103e7000180a0e042c15e007000340c050700cda007001080c050200c04007000180a0e0a808a8007000180a0e040aca8007000340c050f9108a007000340e0602838de007000340c050707c68007000340c05071183e007000340c05070215c007000340c05568207c007000340a0e378080200700034140e0400958007
  | 7, 1, 3 => 0x340c05070e88c007000340c050c8088a007030141c264d80c04008000340c05072c804007000b01a0602838ac55700034145d070203e007000180a0e04128a800700034ba0e04008dc0070003414060b02004007000340c050400962007001000c050702004007000340c053d8b83e007000340c050b0203e0070010814060700c04007000340a0e0f91002007000340c050708088007
  | 7, 1, 4 => 0x340c05042288a637000340c050113c8a007000340c05070216a007000340c05071c804007000340c055080c7c007000340c050702050007000280c0e0407ca80070014014061302004007000181c08011b8a8007000180a0e01808a80070001c0c050709806007000180a0e0400968b37001400c05130203e007000141c260180802007000340e060286c10007001e00c050700c04007
  | 7, 1, 5 => 0x340c05041688a007000b01a060283810207000180a0e3780c04007000b01a0a03020044570003414181102004007000180a0e0180968007000340a0e0422802637000340a0e0113c02007000180a0e37808a80070003572060283810007000340e06029188a007000340c050b00888007000b01a06028203e457000180a0e0405170007002dc0c050700c04007000340c05070216c007
  | 7, 1, 6 => 0x340cbe0702004007000340c05070217a007000341406070205a007001a80c050702178007000180a0e0f910a8007001400c051300888007000340a0e0416802007000340c05072ec10007000348e0a0c03810007000180a0e5d008a8007000340c05071cc3e007001400c051302050007000b01a05070203e01700034145d0700888007000340e06028389e007001c40c050700c3e007
  | 7, 1, 7 => 0x180a170702004007000340c05070205e007000180a0e3780986007000340c050187c8a007000b01a060280888457000341406071b004007000180ac20702004007000b01a060283804347001a838060283810007000340c050702182007000b01a06028388c027000340c050b02028007000340c0507021800070003414bf0702004007000340c05071b03e007000280c0e01110a8007
  | 7, 1, 8 => 0x180a8d1300c04007000340c050b05404007000340cc60702004007000340c05070218a007000343405070203e007000340a0e0187c02007000b01a050700888017000180a0e0c808a8007000340c050700c40007000341406018088a007000340e900283810007000b0840602838060270003434050202004007001080c050700c56007000340c05073103e007000180a7b0b8b804007
  | 7, 1, 9 => 0x340c05348088a687000180a0e04228a8637000180a0e0113ca8007000340c050733004007000b01a0a2e83810027000340c05071187c007000180a0e6580c04007000340c050711894007000340c056502192007000340c05070b488007000b01a07030141c447000b01a06029ec5c027000340c056402004007000340c050702056007000b01a060285810027000340c05638203e007
  | 7, 1, 10 => 0x340c0507021a4007000340c0507009a2007000180a0e04168a8007000340c0507021a0007000340c05020203e007001e00a0e0400802007000b140060283806027000b014060702004547000340c05070219e637001080c050700868007000340c05040099c4370001c0c0507118a8007000b00c05070203e547000b0a0060289810027000340c05070099a007001a80c050b02028007
  | 7, 1, 11 => 0xb01a0602838e60270036038060283810007000340c052b1548a00700034145d0700c04007000340c0507021ae007000b0e2060283806027000340aa1040f802007000340c0507021ac637000180a17070205a007000180a0e01809aa007000180ad4040094e007000340c050b00c040070003414060202004007000340c0507021a6007001e00e060283810007000341e060283810007
  | 7, 1, 12 => 0x340c050719c3e007000340c0507021bc007000340a0e04009ba0070003414250702004007000340c0507021b8007000340c056d8207c007000180a0e0187ca8007001400c051300c04007000b00c050700888547000180a0e04009b4007000341418070203e007000340c050219c04007000340c05071bc0400700034300e04008dc007000b01a0602838102d7000340c0507021b2007
  | 7, 1, 13 => 0x180a0e0200c04007000340c05073883e007000340c05708207c007000180a0e3787ca8007000340c051302050007000340c0570020040070003414061102004437000348e0a0303866007000b01a060280c04457000340c0507021be00700034140607020500070003414181302004007000ec0e060283810007000340c05110203e437000340c050200888007000280c0e01808a8007
  | 7, 1, 14 => 0x3414180700888007000340c0507021ce0070003414e60702004007000180a0e34808a8687001e00c050739404007000340c050700c5a007000b01a07030141c037000340c0507009c8007000340a080f91402007000b01a1a0283810027000b01a050700c040170003434050702056007000280c0e37808a8007000340c05040808a007000180a0e018093a007000340c0507021c6007
  | 7, 1, 15 => 0x180aa1040f8a8007000340c05070a088007000340c0507021d0007000340c0507020d6007000340a0e0408002007000180a1707008aa007001080c05071cc04007
  | 8, 0, 0 => 0x68180a0e0407c88008068180a0e7582004008068180a0e75020040080681c0c05070203e008000340c050702114637000340c05070089e007068141c080107c020083883414060702004008068180a0e0400840008068180aa1040088a008388340c05070203e008068180a7b0700c04008068180a0e3782004008068180ae90702004008068180a0e0400968008068180a080107c8a008
  | 8, 0, 1 => 0x68180a0e040093e008760340c050702004008068180a0e042283e0086c0340e060283810008000340c0507020b4007068180a0e018087c008000b01a0a0303810027068180a0e2b00888008068180a0e0426c040080681c0c055083810008160340c050700c04008030141c080115000688000340e06028388c007350180a0e04008a800806815420e0400802008000b01a0602838101f7
  | 8, 0, 2 => 0x68180a0e04009700080681c38060283810008068180a0e34820400080681c0c05070e810008068141c080100400438160340c050702004458030141c260400c04008388340c050700888008068180a0e0400952008030141c2604008a8008161081a060283810028068180a0e0400916008210340c050702056008068180adb0702004008068280c0e0422804008068180aed0702004008
  | 8, 0, 3 => 0x68180a08010508a008068180a0e45008880080003414060700c04007068180a0e040089e008068180a0e7782004008068180a0e042c004008068180a0e04009dc008000340c050700c3e007000b01a060283804447068180a0e0407c00888160340c050702004558068180ae107020040080681c0c050700888008069d80c05070203e0080c0180a0e04008a80080681c0c050702000438
  | 8, 0, 4 => 0x68180a0e04009aa00806aa80c050702004008030141c08011515e008068180a0e7a02004008068180a0e040f8aa008068141c080105002008068180a0e798200400803015420e04008a8008068180a0e018088a008160340c050715810028210340c050700c04008068180a0e043c8040081603540060283810028030141c080107ca8008068180a0e04009e2008780340c05040088a008
  | 8, 0, 5 => 0x160340e060283810028068180a0e0407ca8008280340c05130200400806814f60e0400802008000340c05508207c0072803414060702004008068180a0e04009ec0087a8340c050702004008280340c05070203e008161c41a060283810028068180a7b040088a008068180a0e0407c98008000340c05071a404687068180aca070203e008001e00c0507020040070681c0c050702028008
  | 8, 0, 6 => 0x160340c050702114028068180a0e2b00c0400806a040e060283810008068180a0e040b83e008068280c0e04008a8008160340c05040088a008068180a0e0400958008068180a7b071a404008068180a0e040099c00806be014060702004008068180a0e0400c3e008030141c0801150004380681c0c053d83810008160340c050702004448160340c05073dc10028068180a0e040085a008
  | 8, 0, 7 => 0x68180afc0702004008068180a0e04009f60080681c0c05070207c008388340c050700c04008280340c050700888008068180a0e040093a008068180a0e04009f4008160340e060283810008068180a0e0400912008068141c08010f8020080681c0c050702094008068180a0e04009f2008160340a0e0400802008350340c050b02004008280340c050702050008000340c0507158aa007
  | 8, 0, 8 => 0x341406040088a007068180b010702004008068180a22070203e008068180a0e2682004008000340c050407c8a007000b01a060283806027780180a0e04008a8008030141c0801050a80080681c0c050700c04008069740c05070203e008068180a0e01110a8008068180a0e0400a0000816034ec060283810028068180a0801115fe008068180a0e043f804008068180afd0702004008
  | 8, 0, 9 => 0x69740c050700888008210340a0e0400802008068600c051102004008068180a0e0407c00418068280c0e0400800638210340c05040088a00806c0c1406070200400803014f60e04008a8008068180a0e0407c00638068180a8d0700c04008810340c050702004008068280c220702004008000340a0e0407c02007068180a0e01a2804008068180a0e04008e8008000340c050702040007
  | 8, 0, 10 => 0x30141c08010f8a80086c0340c050702004008068180a220700888008068180a0e0400908008068180a0e040095e008160180a0e04008a80080681c0c05070208a008068180a0e0400928008000340c05011108a007068180a08011548a008000340c050700868007161401a060283810028210340e060283810008068280c0e0400800418068141c080111402008000340c050711804007
  | 8, 0, 11 => 0x30141c080115000b38160340c05070205c028068180a0e34808aa00806afc0c050702004008000340e060283888007000340c053d8b804007000340c050b02004007068180a0e0111000638160340c050702006028068180a0e0400978008000340a0e0111002007068180a0e3282004008160340c050702004548820340c050702004008001080c050700c04007068180a600702004008
  | 8, 0, 12 => 0x68180a3f07020040080681c0c050715810008000180a0e0407ca8007280340c050700c04008388340c05040088a008001400c0513020040070691c14060702004008068141c560400802008068180a0e348203e00806c180c050702004008068180a0e0111000418068180a080111401058068700c05070200400800034145d0702004007068180a56040088a008068180a0e0400850008
  | 8, 0, 13 => 0x840340c050702004008388340e060283810008000b01a060282004457068180a08011108a0080692c0c0507020040080681c0c05040088a008068180a0e01808a800806c1c0e06028381000816034ba060283810028068180a0e0405000638388340a0e0400802008000280c0e04008a8007281080c050702004008068180a0e011109e008290340c050702004008068280c0e3482004008
  | 8, 0, 14 => 0x68180a0e042243e008000340c05070205a007000b01a07030141c087068180a0e37808a8008068180a0e0407c00688000340c05071cc04007000b01a050702004017350340c05070203e008068180a08450088a008001c40c050700c04007030141c0801114a8008210180a0e0400c04008068180a0e0442804008160340c050702212028160340c051103810028210180a0e04008a8008
  | 8, 0, 15 => 0x69740c050700c0400806c340c050702004008068180a0e7580c04008069d80c05040088a008490340c050702004008068180a0e130203e008000340c05071b004007068180a0e04008560080681c0c050702114008068141c084500802008000180a0e01110a8007030141c0801154a8008860340c0507020040083503414060702004008068180a0e3480888008068180b0b0702004008
  | 8, 1, 0 => 0x340a0e0180802007350340c05070088800806c3c0c050702004008068180a170702004008068940c050702004008280340c050706404008068180a220700c04008030141c5604008a8008068600c05070203e008068180a0e040f800638068180a0e4d80c0400806a040c050702004008000340c05018088a007068280c0e1302004008870340c050702004008068180a0e268203e008
  | 8, 1, 1 => 0x30141c0801110a8008068180aa1070203e008068280c0e040083e008038180a0e04008a8008160340c05071a410028068180a0e1300888008068180a0e0180800418780340c05071cc04008388180a0e04008a8008068600c051302004008068180a0e01111f4008000340e060283806007068180a0e0180800638068180a0e0400894008069d80c05071a404008350180a0e0400828008
  | 8, 1, 2 => 0x68180a08018088a008068180a0801114a8008068180a7b070205a008280340a0e0400802008030141c0845008a8008000340c050202004007350340c050702028008068180a0e3602004008030141c08011514e008210340c050702004418068600c050700888008068280ca1070200400806b980c050702004008068180a22040087c008280340c05040088a008000b00c050702004547
  | 8, 1, 3 => 0x68180a0e3480c04008068180a0e04154006383b0180a0e04008a8008068280c0e04008004380681c0c0507020a8008160340c050702004f98069380c050702004008068180a0e0107c8800803015a80e04008a8008161a81a060283810028350340c050705404008068180a0e0407c00438068180a0e0444004008068141c0801004a8008068180a0e040099e008280340e060283810008
  | 8, 1, 4 => 0x180a0e37808a8007000348e0a03038100072f0180a0e04008a8008069740c05040088a0080692c0c05070203e00806818b6050702004008000340c051102004437160340c050709810028068180a0e04008fa008000340c050702050007068180a0e8882004008000340c050719c04007000180a0e01808a8007068180aa107008880080003414180702004007068180a0e04009ac008
  | 8, 1, 5 => 0x6814440e0400802008000340e06028208a00706a800c050702004008068280c0e0400828008068180a080111400638068180a7b07008aa008000340a080111402007068180a2207020b4008350340c050700c04008068180a0e0111000438780340c05070203e008068180a0e040503e008069880c050702004008068180a22040088a0081603430060283810028068180a0e0400922008
  | 8, 1, 6 => 0x681c0c050702000638068180a0e1300c0400806c1c0c050702004008068180a7b070203e008490340c05070203e0080681c0c050711804008068180a080111400418160340c0507020041f8068141c080100400638068180aad07020040080681c0c051103810008068180a0e0422804638068180a0e0400a24008280180a0e04008a8008068180a0e42820040080003496060283810007
  | 8, 1, 7 => 0x780340c050700888008068180a0e0105088008068180a0e04454040080681c0c050702000418068600c050700c04008068180a0e1802004008030141c0817008a8008068141c080100400418068180a0801115dc008068280c7b0702004008068180a0e04008b4008030141c0801808a8008000180a170702004007160340c055083810028068180a0e0111001148898340c050702004008
  | 8, 1, 8 => 0x1080c050702004417068180a7b0700888008030141c0801151860082103434050702004008068180a0e018083e008068180a8d0702004008068280c0e040087c008069fc0c0507020040081603414060702004008068600c053d82004008068180a0e040f83e008030141c6f04008a8008030141c08012d0a8008160340c05070203e008000340c050705404007000340c050702056007
  | 8, 1, 9 => 0x141c0801004a8007068180a0e0400a30008068141c69040080200803014440e04008a800806aa80e060283810008068180ad40702004008068180a0801115ec008000180a0801114a8007068180aa10700c04008000340c0507020940078b83414060702004008068180a69040088a0082e8180a0e04008a80088b0340c050702004008001a80c050702028007068180a0e0407d92008
  | 8, 1, 10 => 0x30141c080115000418069d80c053d83804008350340c05040088a008068180a0e0180800438163c01a060283810028210340c050202004008160340c05070200414806c6414060702004008000341406070203e007068180a0e010f888008068180a0e04008c80080001c0c0507020a8007000340c0e04008dc007030141c080115000638160340c0507008880080681c0c05071a410008
  | 8, 1, 11 => 0x8d0340c050702004008068180a0e4f02004008160340c053d83810028350340e060283810008068280c0e040088a008030141c0858008a8008350340a0e04008020082103414060702004008068180aa1040087c008068180a0e0407c8a008000340c05071bc0400703014f6170702004008528340c050702004008210340c05070203e008068180a080111400688069780c050702004008
  | 8, 1, 12 => 0x681c0c050709810008068180a0e0180828008068600c05040088a008068141c2604008020080681c0c050702000a68210340c050719c04008068180a0e0400a3800800034140607008880073c0340c050702004008068180a0e0407d22008068180a0e2b008aa0088d8340c050702004008068180a0e040507c008000340c050707c88007068180aca0702004008068180a0e041543e008
  | 8, 1, 13 => 0x68280c0e2b02004008000340c050706404007068180a0e011123a0085b8340c050702004008000180a0e1300c04007068180a0e011108a008030141c6904008a800806a400c050702004008160340c0507020043e8781080c050702004008068180a0e2b0203e008210180a0e0400828008210340c050700888008780340c050700c04008
  | 9, 0, 0 => 0x68180a0e0400800438068180aa10702004008068180a0e040083e008068600c050702004008068180a0e1302004008068180a0e0400800688350340c050702004008000180a0e04008a8007068180a0e3482004008068180a0e0400800418000340e060283810007068180a0e0400800638000340a0e0400802007068180a220702004008000340c05040088a007069740c050702004008
  | 9, 0, 1 => 0xb01a060283810027068180a0e04008880080681c0c050702004008388340c050702004008068180a0e2b02004008000340c050700888007068180a0e04008aa008068180a0e040088a008210340c0507020040080003414060702004007000340c05070203e007068180a0e040087c008160340c050702004008068180a7b0702004008780340c050702004008068180a0e0400828008
  | 9, 0, 2 => 0x68180a0e040b804008068180a0e0400c04008068180a0e04008a8008280340c050702004008000340c050700c04007069d80c050702004008068180a0e0422804008
  | 10, 0, 0 => 0x340c050702004007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x78079cfffe3079dfffffff995c00000003ffc000007ffffff800000000000fc0ffc001fff8001ffe3f007e00000000ff800000000000e3800000000fc381e0000000000001e01e738e38c1e766659996657ffffffff000fffffe0000001fffffffffffc0000000000000000000
  | 0, 1 => 0x78079cfff000781fffffff981ff007e00000000ff87f81fe07f87fffe0000ffffffffe000000000000e18018c71c731e0e61b986e62f00780000fffffc79c0000000000000000003fffff0007fffffffff800000000000000781fe07f81fe1f8e071f80003f0e07f879e1e7866
  | 0, 2 => 0xff800000000fc3ffe00000000003f000000000000ff866019806607e3800780000fc381f8186061811801e000038e38c1e7000000000000078079c0000000000000000000001e7e18f8e38c1e7199a66699a8fc0007ff000003fe001f807e01e00ff81ffffffff007fffffffffff
  | 0, 3 => 0xff87f8631c71cf862666999a66a001e01e7071c73e18999a66699a8fc000000000003fe00000000000001e00003fff8c1e700000000000fc000000000003fe1fe07f81981c00000003ffc0000000000000000e381c000000fc381fe007801e01bf007e003ffc00ff87ffffffff87
  | 0, 4 => 0xfc01f800000003fe1e007801e01bf000000000000ff800000000000fc000000fff003fe000000000003fe181e7071c73e18e66599966570078079c000000781fe07f81fe1ffffffffc00000ff87f81fe07f87ff81f800000fc381e0000000000001e01e700038000760618186046
  | 0, 5 => 0xe0079d9806601981f8007000000000e007801e00780600000780000e0079d9986661991c00000003fffffffffffffffffff0078079ce38e3079c000000000038e071f83ffc0f1f807861e18799e07fc01ffff03f801e01f807e07801e000038e38c1e766019806607
  | 0, 6 => 0xfffe0000000000001ffffffffffc01e00003fff8c1e77f81fe06607fc01f800fffffc01e01f807e01e071ffffffffc0f1f87ffffffffff00000780000fc001de1e7879e19b8e00e07c003f0e0787861e187991c063f831c7e0c07d878e1e3873bfffffffc00000ff800000000000
  | 0, 7 => 0xfc780000e38e33ffc0000000000000000000000001e06601980660700000000fffffc0000000000000000001e00003800077879e1e6046fc780000fffe33ffc0000000000000000000000001e07f81fe06607ff87f863fff003863ffffffe0003f007e00000000e007801e007806
  | 0, 8 => 0x78079cfffffc79dffffffffffc00001e00003800077879e1e604603fe07fffffffc01e01f807e01e071f8e07fffc0f1f807861e18799fc01f80000000000000000000003ffffffffffffffff80000000000fffe000000000000000000000003fff80003ffc00ff800000000000
  | 0, 9 => 0x1c7e0000fff03c7e00000000000000000003ffc001e07ffffffe607ff87ffe31c7fcf87fe7ef9fbe7bb8e07018000070e0098186061820ff87f863fff1cf863ffffffe66a3fe1fe18c00073e18800000019a8fffff863ffffffffe0000000000001e01e738e38000766659996046
  | 0, 10 => 0x1c7e0000fff03c7e01e1878600038fe71ff38e3fcfe7fe7df9f7e7700000780000e0001d818606181180007fffc000000007ffffffffff0078079cfffe3079dffffffe0003fff81e73ffffffff80000000000007807ffe38e3079d99fe67f99ffffffe003ffffffffff81fe07f87
  | 0, 11 => 0x7ffffffff03c001ffffffffffc0007ffffffc000007fffffffffffffffffffff000001ffffffe0003fff8e07fffffffff80000000000fffe0000fff0000000000000000001e01e70000001e066019806607e381c7fc000fc381ff9f7e7df9df8e071f80003f0e07fffffffffff
  | 0, 12 => 0xe381c7e0000fc381e00000000003ffe000038e3fcfff80000000000fffe0000000003fe000000000003fffffffc000001e0660198066070078079c00000000000000000003ffffffffffc00ff87ffffffff8703fe07fffffffc01e00000000003fe071f80003f0ffff879e1e7866
  | 0, 13 => 0xe381ffff000fc381fffffffffffffffffffc00000fff800000000070078079c000e0001c00000000003fe07ff80003f0e07f879e1e786600000780000e0001d8186061811bfff81e73ffffffffe6659996657ffffffff000fc381fe1e7879e19b8e071f800000000000000000000
  | 0, 14 => 0x780000e38e3079c000000000038e071f83ffff0e07ffffffff8660001ffe0000000001ffe7ff9ff9c0e18018c71c73000801a0068028e3800000000fc381fe1e78780003fe1fff8c003f3e1ff879e1e79eeffffc7e0fffffffffe1e7879e19801f8007fffc0f1f807861e18799
  | 0, 15 => 0xfffe0000fff000001ffffffe000001e00000000001e0660198066071c0638031c700c06006081820623fe1fe00071c73e1899806601980ff81ffe0000fc3fffffe7ff9ff9f8e07ff8c003f0e07f9fbe7ef9ee0078001cfff0307801e187861847ffffe003ffffffff80000000000
  | 1, 0 => 0xff87f86300000386200000000003fe000003ffff0fff80000000000e381c7e0000fc3f9ff9e7e79f99c01f8007fffc0f00000060018018ff81ffe0000fc387fe7e79f9e79800001ffc000000007fffffffffffc79ff9cfffe33ffdfffffffff5c00001e00000001e066019806607
  | 1, 1 => 0xe3800000ffffff81e0000000000000001e00003801e77ff9ffe6647ff81f800000fc3ffffe07f81fe1ffe000000003f0e0780000000000000000001c71cf862666999a66a3ffffffff8e38c1e766659996657ffffffff1c71cf862666999a66a3fe1fe18c0000000000000000000
  | 1, 2 => 0x78079ce380007819996665981ffe1fe18ffffffe1f99fe67f99f80078079ce38e3079d8186061811800000003ffc0f1f807861e1879900000780fffe0079dfffffff991fffffe18fffffffff999a66699a8ff8600001c71cf86200000000003f007e003ffc000007ffffff8000
  | 1, 3 => 0xfffffe0000001ffff8fe71ff0003f0e07f879e1e786600000000000000001ffffffffffffe1fe18c00070e0098186061820ffffffff000fc381e0000000000001e01e73fff800077ffffffe046fffe001fffffffffe0018006006001e00003fff8c1e77ffffffe607
  | 1, 4 => 0x1f800000000001fe07f81fe1c01e01e700000000000000000000fffe0000fffffffff9806601981ffe1fe18ffffffe18ffffffffff8e381ffe0000fc381fffe7ff9ff9ffe1ffffc71c73e1899fe67f99f8fc79ff9ce38e33ffdff97fe5ff5c00000003ffffffff80000000000
  | 1, 5 => 0x79c0000000019996665995c00001e038e3801e766659996647fc79ff9c000003fe1fe07f81fe1c0ff81ffc003ff0078000000007800000000fff000001ffffffffffffffffffffff8c1e77ffffffe657000007ff00000000001f807e01e001e01e738e38c1e766659990000
  | 1, 6 => 0xfffffffffffffffffe1e7879e19bfe1fe18c71c73e18fffffffffffff87f86300000386066019806603fffffffc000000007ffffffffff0001ffff000000000000000000038e071ffc003f0e07f87fe1ff87e03fe079cfffffc01e0190064014001e7ffff8e38c1e77ffffffffff
  | 1, 7 => 0xfc000000fff003fe1ffffffe000000000003f03ff0007ffffffffff0078079ce38e3079d9806601981ffe1ffffc71c73e18fffffffffff0078079c000000781fe07f81981f8e07fffc003f0e07f879e1e78660078079cfffe3079c000000000000007e18c00000000199a66699a8
  | 1, 8 => 0xff87f863000003fe1fe07f81fe1c00000003fffff007fffe01ffff8ff87f8631c71cf86200000000003fe1fff8c003f0e07f879e1e78660001c7e0000000001e1e7879e19bfff80000003f0fff800000000000078079c000e0001de1e7879811801e01e73fff8f1ff67e79f9e7df
  | 1, 9 => 0xffffffffe38e3079c0000000000000000003fffff007807e01f80781c7e001cfff03c7e0181060418478e07fffc003f0e07f879e1e7ffffc01c000000003fe1e007801e01bfe1fe18c71c73ff8ff9bfe6ffaffc01f80000000386066019806603f007e00000000ff87ffffffffff
  | 1, 10 => 0x7e079ffffe3c79d999e667997ffffffffc00380007606181860460000381f0000000001e187861e67f007fffc00000ff87ffffffffff0078079ce38e3079dffffffffffffe07e18000070e18999866619a01c7e381ffff03c7e00000000000001e01e700000000060018006006
  | 1, 11 => 0x780780e38e3079d9986661991c01e000038e38c1e766659996607ffffffff000fffffe00000000003fe1fe18fffc7fff89f9e7e79fb9fc79f800e38e33ffdfe07f81fe1ff007fffc000000007ffffffffff0078079cfffffc79f99fe67f99fffff81e73fffffffffffffffe657
  | 1, 12 => 0x78079c0000007800000000000001e01e73ffc000007ffffff8000e381c000000fc381e0000000000071f8e003ffc0f1f807801e00781fffff87ffff1ff862667999e66e38e070180003f0e0798186061820fc01ff80000e03ffdff87fe1ff1ff007e18c00000ff87f9bfe6ffaf
  | 1, 13 => 0xffffc7e0000fc381fe1e7879e1980ff80003fffff00780000000000ff81ffe0000003fe1fe07f81fe1fffff1ff3fffffffffe7df9f7e77e3f8079ce38ff3f9f9996665995f8fe000038e3fcfe780000000000fc78079ce38e33ffd9996665995c01e01e70003801e766619986647
  | 1, 14 => 0x3fe1fe07f81fe1c01e01e738e38c00700640190050ffffc7e0ffffffffe00000000003ffffffff8e3fcfe7fe7df9f7e77e079c79ce38e33f9df997e65f95ffffffffc00000e007801e00780600780780e38e3079d8186061811bfff80003fffffffffffffff8000
  | 1, 15 => 0x38007e0000fc001e01e007801838fe71ff38e38c1e766659996657ffffffffe38e33ffdff97fe5ff5fffffe00000000ff87f81fe07f870078079ce380000019996664000001e000738e00c1e00604181061100000000e38e3079d9996665995ffffffffffffff0007fffffffff8
  | 2, 0 => 0xe3f9c7fcfffff3f9fffffffff9dffe07ff83ffff0ffffffffffffe703fe07ff00000000000000000003ffff1f83ffffffffffffffff866e381c7e0ffffff81fffffffffffbffffffffffffffffff81fe07f87fff9fffce38ff3ffffff7ffdffdc0007fffc0000000000000007fff
  | 2, 1 => 0x780000fffe3079dffffffe0003ffffffffffffffffe6659996657ffffffffffffc381ffffffffe19bfff81e03ffffffffe0618186046ffffffff000fc3fffffe7ff9ff9ffff80000003f0e078000000000000000000000fc381fe1e7879e19bfffffe73ffffffffffe5ff97fd7
  | 2, 2 => 0xfffe0000ffffffffffffffffffe3ffffff83fffffffffff9ffe7fe7fffe079ce38e3079d9996665995c71f8e07c0000000000000000000fffffffffffffffffffffffe0000000000038e0001e066659996607e3f9c7e0e38ff3f9fe1e7879e19bf1e7fe738e38c1e766659996657
  | 2, 3 => 0x1c0038000000007e01e007801e0401e000038e38c1e766659990000fffff800fffffffffffffffffe1fffff0003fffffffff801e007806fc01f800fffffffe1ffffffffffffff800038e38c1e700000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb6fd6fdefffeb2fdffffffff995e4914894bffd20892fffffff800049229129fc0ffd121fff8001ffe3f047e21124895ff97f81fe07f87e3880400249fc389ea0a2828a00893e13e738e38c3e7666599966576dbaddad000b7ddb40000001fffffffffffe4924a1045557555d57d
  | 0, 1 => 0xb6fd6fdefffeb2fdffffffff995ff047e21124895ff97f81fe07f87fffe0400ffffffffeaaa2aa8aa089c59239d554e63e1e61b986e62ffffe0400ffffffffeaaa2aa8aa0b6d9ecdeffffffcdaffffffffff8fc11f884492257fe5fe07f81fe1f8e271f80927f0e27f879e1e7866
  | 0, 2 => 0xff9804006dbfd7ffeaaa2aa8aa0bf041221124895ff96e81ba06e87e3884780249fc389fa1a6869a11893e010038e38c3e722208882202ffffffff924928411555d55755f493e6d18f8e38c3e73332cccb32afc10037b492257fe4ab5aad6abe80fb81deedb76a006807e01f8078
  | 0, 3 => 0xdb07b0631c71cf062666999a66a093e13e7238e39d1ccccd3334cd5fc104884492257fe5ba06e81ba1edbf01003fffacbf7aaa8aaa2202fc116884492257fe5fe07f81ba1e4914894bffd20892fffffff8000e389c480249fc389fe0a7829e01bf957eb5bffdb5ffbfffffffff87
  | 0, 4 => 0xfc11f884492257fe5fe07f81fe1ff040000124895ff92a80aa02a82fe540000fff6d7feeaaa2aa8aa0b6c192e7071c73c18cccd3334cd5ffffffffdb6b7fff5ff5ffd7ffffffffffff6dadfffd7fd7ff5ffffff99fc84249fc3c9ff4a7d29f41c93e13e728a38832764659196457
  | 0, 5 => 0x24984c84618e10f9d9886621981f8007020000090e217801e00780624984f84618e10f9d9986661991c00000001b6db5efbaaa8aaa2a8224f84f9ce38e30f9d9996665995f8e271f8124a450dc52d14b452e4e067c09b92426b885e01f807e07893e132138e38c3e766219886607
  | 0, 6 => 0xfffe040092492841000000000002dbf5b213fffacbf7ffa9fea6607fc11f88424948040b54a5529541471dfefff6d80f1d857d75f5d7fde389c7e0249fc389fe1e7879e19b8e20f07c927f0e27ad2eb4bad1b388e778338ee0c8fd878e1e3873bffffffff6dadfffd7fd7ff5ffff
  | 0, 7 => 0xfcf80400ebae77ffcaa82aa0aa0890412211040843e166019806607db67b37bffffff36bfffffffffe2da65bf10927a0b27fd79f5e6447fefc0400fffef7ffeaaa2aa8aa0ad045a21124884bf17f81fe0660792452252fff48224bffffffe0003f047e21000090f217d01f407d07
  | 0, 8 => 0xfffffffffffffffffffffffffffe8a251f00927a0a27f879e1e604603ee077bb6dda801a01f807e01e071d8e07f6d80f1d807861e18799fc11f88400000040154055015417ffffffffffffffffffffffffffffffe040092492841000000000003fff81003ffffffffaaa8aaa2a82
  | 0, 9 => 0x1c760000db603c7600a002800a02d955ab5bffda4bf3fffffffe607fb8ff7e33cffcf8ffe7ef9fbe7bb0c06018010470c0098186061820db47b273fff5cf26bffffffe66a1240a408400053408000000019a8ffffb463ffffffffeeeebbbaeea893e13e738e3883a766659996457
  | 0, 10 => 0x1c762012db603c7601e187860a039fe73ff39e7fcfe7fe7df9f7e7720884780208e0089d818606181180007effc000000005557555d57db6fd6fdefffeb2fdffffffff995ffff93e73ffffffffeeedbbb6ed724f84fffe38e30f9d99de67799fffffff213ffffffffffa9fea7f87
  | 0, 11 => 0x67fbff924028001555d55755f64917efffffd20892fffffffd57dfffffffffffdaa65bfffffff55f7fff8f07fffffffffafaebebaf9bfffe0400fffdaa65aaaa2aa8000093e13e730c28c3e566459916657e389cffc249fc389ff1f7c7df1df8e271f80927f0e27f879e1e7866
  | 0, 12 => 0xe389c7e0249fc389fe1e7879e19bffe01003beffdfffaaa8aaa2a82fffe0400db6b7fff4aa02a80aa0bffffffff4d2ce3e57757dd5f77f24f84f9c82082041111144451157fffffffffffffffffffffffffff03ee077bb6dda801a01f807e01e3fe671f81b6ff5ffffaf9ebe7ae6
  | 0, 13 => 0xe389ffff249fc389ff5ffd7ff5fc92613210000003250000000000724f84f9ca28e20c9d9196465915ffe67ff90927f0f27fd79f5e7d6724984f84208e00c9d9186461911ffff93e73ffffffffeeedbbb6ed7ffffffffb6dfebc9ff5ffd7ff5ff8e271f800024000450514145064
  | 0, 14 => 0x24f84c84e38e30f9d9886621981fcf379fcbffff0eb7ffffffff8660001fbe4000000001554555155940c18018c51462000801a0068028e3890640249fc389fe1e7878a00bae2f5f84927f3e2ff879e1e79eeffffc7e0fffffffffebe7af9eb980198006f6d80f0d802860a18298
  | 0, 15 => 0xffff2652fffdaa65bffffffe000093e132130c28c3e5660198066071806300318600c060060818206236c1ec00071c73c1899886621980ff99ffe46dbfd7fffffe7ff9ff9f8e27df8c927f0e27f97be5ef96e1474281edb60307401e187861847fffff213ffffffffffa9fea7f87
  | 1, 0 => 0x3ff701003ffff5fffaaa8aaa2a82e799cfe4659fd3f9ff9e7e79f99c0198006e4900a00000060018018fb89f7e02cbfc78ffe7e79f9e79800000dec0000000000560158078fefdffdefffef7ffffffffffff5c92613e11042843e566419906647
  | 1, 1 => 0xfbee0400ffffffbfeaaa2aa8aa0ada65bf11b6fa4bf7fff9ffe6647ff99fc846dbfd7ffffea7fa9fe1ffe601000927f0f27a828a0a2802000000000c30c706222208882203ffffffffcf3ce3e77777dddf77fffffffff9e79ef473777dddf77f76c1ec18c4104200011124449128
  | 1, 2 => 0x24f84f9ce38e30f9d9996665995f6c1ec18cf3d73c1a99ba66e99a824f84f9ce38e30f9d9996665995c00000001248050d802800a00280b6dd6fd6fffe92fdffffffff991ffffed18fffffffffbbbaeeebbaadb0600001c71cf06222208882203f957eb5bffd20992fffffffd505
  | 1, 3 => 0x2559a40000000aa0b9fe73ff29a7f8f27fc7df1f7c7700000000000000000000000000036c1ec18c51472c00991a6469928ffffffffb6dfebc9ff5ffd7ff5fedbf5bf7bfffa8bb7fffffffe457fffe041bffffffffeaabaaaeaa6adbf5bb5bfffacbf7fffffffe607
  | 1, 4 => 0x1f88400000000154055015416dbf5bf7a492081045557555c455fffe4c84fffffffffbaa6ea9ba1f6d9ecdeffffffcdaffffffffff8e389ffe4249fc389ff5e7d79f59f6c1ecdec71c73c1899de67799f8fcf9ff9cebae77ffdff97fe5ff5c00000001b6db5efbaaa8aaa2a82
  | 1, 5 => 0x4b9c0000000011114445115493613e538e3843e766659996647fcf9ff9ccb2a77ff5ff17fc5ff5c06a814a40024a0040000000007892452252fff48224bffffffe0003fffffffffffeebf7ffffffff77f0000037b000000000015805601e093e13e738e38c3e766659996657
  | 1, 6 => 0xffffffffffffffffffffffffffff6c1ec18c71c73c18999a66699a8db07b06318614f060664999266a3fffffffe4924a1045557555d57d0001fbff000000001555d55755f78e271fec927f0e27f87fe1ff87e03ee0718b6dda801a01b006c014093e7ffff8e38c3e77777dddf77f
  | 1, 7 => 0xfe552252fff6d7fefffffffeaa09248a44a7f03ff4487ffe0007ff824f84f9ce38e30f9d9996665995f6c1feffc71c73c18dddf777ddfdb6fd6fdedb6a32fd5ff5ffd7995f8e27fffc927f0e27fd7ff5ffd7fb6fd6fdefffeb2fdffffffff995c0006c18c0000000011124449128
  | 1, 8 => 0xff17f8e759635ffe5fe4ff93febd248a44a7f27ff44afffe00a7ff8db07b0631c71cf062666999a66a3ee3fdf8cd37f2e27f97be5ef96e0001c3e000000000141450514193fff81003ffffffffaaa8aaa2a82b6fd6fdeb6dea2c9ff5ffd7f915c93e13e73aeb8d3ff66e59b966d7
  | 1, 9 => 0xfffffffff3cf38f9ddddf777ddfc0000000092520002802800a00001c76081cdb603c7601a106841a478e277fb4927f0e27f879e1e7d7ffc11c080492257fe5ea07a81ea1bfc5fe39d75cf7ff9ff9bfe6ffafd801b00008204706066019806603f047e21124895ff97f81fe07f87
  | 1, 10 => 0x24fe4f9ff3ce38f9d999e667997ffffffffecb3ca3277577d5df57f0000381f00000000014185061467f047effd24895ff97fd7ff5ffff24f84f9ce38e30f9d9996665995f6c06c18030c71c18999866619a01c76381fdb603c7601e187861e6493e13e720828832564459116457
  | 1, 11 => 0x24f84f84e38e30f9d9986661991c93e13a538e38c3e7666599966076dbaddad000b7ddb40000001ffff6c1ec18d75c77cd89b9a6e69ba8fcf9fc84ebae77ffdfe87fa1fe1ff047effc000001005557555d57d24f84f9ce79eb0f9f99b666d995ffffdbf7bfffffffffffffffeed7
  | 1, 12 => 0x24f84f9cc30a30f959916645995edbf5bf7bfff28996fffffffc455e389c480249fc389fe0a7829e01871d8e0136d80f1d807801e00781db67b07b9e71ef062667999e66e38e261180927f0e27b838e0e3822fc99ff8469ae57ffdff87fe1ff1ff047e39d24895ff97f93fe4ffaf
  | 1, 13 => 0xffffc7e0b6dfebc9fe1e7879e1980fb81002db76a006802800a0000ff99ffe4492b57ff5ff47fd1ff9fffff3ff3fffffffffefdfbf7ef7e7f84f9ce79ff3f9fb9b6e6db95f9fe010039e7fcfe7aa28a8a2a02fcf84f9cebae77ffdbb96ee5bb5c93e13e738e38c3e766659996657
  | 1, 14 => 0x492257be4aa02a80aa0803a01c628a30800600640190050ffffc7e0fffffffffebe7af9eb9bffffffffdf7fefe7ff7ffdfff7fe4f9cf9ce38e73f9df997e65f95ffffffffe492daf257d57f55fd7f24f84780e38e30f9d8986261891bfffc994bfffffffffffffffaa82
  | 1, 15 => 0x3880760249d8001a01e007801839fe73ff38e3cc3e77675d9d7677fffffffffbef7fffdffdfff7fffffffff2136dadfffd7f81fe07f8724f84f9ce38c206199996665115411c020730c00c1c00604181061100000000618610b8c8882220880bfffffffffffffddeffffffffffd
  | 2, 0 => 0xf7fdeffefffff3fdfffffffff9dfff77ffdbffff5ffffffffffffe703ee077b924928010015805601e3ffff9fcbffffffffffffffffae6fbeff7fbffffffbffffffffffffbffffffffffffffffffffffffffffff9fffcefbff7ffffff7ffdffdc000366b4000000000000000557d
  | 2, 1 => 0xb6fd2652fffeb2fdfffffffe880bfffffffffffffffffffffffffffffffffffffffebedfffffffff5fffff91e03ffffffffeae9aba6ac6fffffffffffffffffffffffffffffff81002db7faf27a828a0a2802000000002496c388ea0a2828a00bfffffe73ffffffffffedffb7fd7
  | 2, 2 => 0xffffb77bffffffffffffffffffebffffff93fffffffffff9ffe7fe7fffe4f9cf3cf38f9d9996665995c71d8e07e4900a10005061418519fffffffffffffffffffffffffffc91412a538e1843e366659996607e7f9c7e0e79ff3f9fe9e7a79e99bf3e7fe738e38c3e77765dd97757
  | 2, 3 => 0x1c1038044920147601e007801e0493e018438e38c3e766659992202fffffed6fffffffffffffffffe1fffff1203fffffffffaa9eaa7a86ff77fbfffffffffefffffffffffffff81003cf3ce3e722208882202
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 286 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 286 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 286 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 286 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 14
  | 7 => 439
  | 8 => 555
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf3a28229cb8fef48cb3e1ddda6fd272aa44bb795a2d02d53a2b7b81c9b129c378b0cdaa256a9724e53663cfe20d5ffe11f267c0f0f2d7692
  | 7, 0 => 0x25b64e9e2490f636222c799621fc0c0b21067ec520a9d5a3208cfc251fd22f9c1df8bd821db2a8401caf01861c8bd1f21c7cdbcc1c71e4881a7a4d4019dea58d19a37236193520121931313f190ad31a185be14516d9da4615b1abb614e9bf2214a27132149189b61467593813a9910b12d1ff7e124b489e12373fbc120d0f3e11ed677b10cb24df106f59aa101631ce0f6354fd0e150fb00dfa83430d69f8b30c7697f70c51f0e90bcbc8620b0c56a20a8910280a40403c09e815d909717e68090bc32608d2564308b20ca808574190053fd13904dec94f04c274a202dd727602af43b602a5da0701db182601d9bbc60099c77000957acb008cadbf002483ea
  | 7, 1 => 0x494dc8ea494aa0a1493db084485aadf04763d51246a7880d45553f884552b78d44a77520446036eb442f440743c02be140f8443e405e28603f6084283f0d98863ed82e5f3ecaee313da1925e3c2e3a9439b6d15139a231d3393eacb738b4604b380140bd34dbcbf634d6e723347febe2343c79b934169700341521d8338d823f3313e5fc32dee432328181fc32607e9c313c796130fdb59830be63352f7afbe22f3605002e5488252d121e5d2ce16d0d2cdd6e902cc663a72cbc7aba2bf013192bba257a2bb7946e2b6264c42b03cfe62a9d14172a8b64882a6230c029e3487529689b072961596b295b615628a985ec289969d0282ee32427c49a3a265d7657
  | 7, 2 => 0x70f2bb8470dfdc7e70ba5323708c04e0705096566eaa77906e295eb96d82a8a26d33b51a6d2c29ab6c5f0b096bc734426b606f4e6b56c2126b04a4196abfb916688690d16788b5196769073666cbbb606501cb2c64e7d4c5642b931f63e0daa363794d07632e881362fb681962e38efb62d1bbfe61dffa8f61109d0b600d27d25ec9502f5ea340ce5e4440955e334fa95e0501665d8b50955d0fdc235c6f06355c13b8715bb5aa935b5bdba75b4549cd5b0e716459b96e7759a76ea156e1778d56b5173b55e5f96d53fe502252ffcd5b51bceae651b27c0b51234980508cb812500371b34fdc9dd44e04f6154d8ff10f4d324cba4bf3ee6e4bd677dc4bd60637
  | 7, 3 => 0x9dbfc3e49d39f8b69d1992669d0baa739cd489b09c2ce1999b6d6fd99b50bca19a552cae98deb09c98b731ef9845fb43966ea3a395981966928f3749918b686a915c34cf9113a2ba90255e5b8ff1716e8f7116658f58542e8f01ead58c46ddba8c1fe3e28b02c9b08a702b088a5f1d9e887a3a62881bae0987ef607b86d3a40d868e9052864f6fe985ab3a86857d0f57857a69d784b54a5f846c584a844682b783d55b4e83b5fb2482f8317e82483f678159c9f081425c1e80b0623380a908897d996a0c7d6d98b07d421f0e7d2cd0197c7c0eb27b3f20127a5cce307a4dbe1a79f6d08479a807f87966c62c786ac26e78273e627318b350722e46e5717e8582
  | 7, 4 => 0xbf76e934beab764abd462cf7bd343ab3bd339cbebd1d93f1bc512c50bb64e91db9388b3db7f2f586b7b5fe2fb7a1f54db78e6097b73af671b7103733b601938fb55bb435b4d51c25b398956eb374fb76b363f10bb3296dc5b2e33d5cb28eac9cb134eff2b12eba5eb0b35006b0931682afa095e0aefc73eeaedc33f9aeac7f4fae42d19aae1cc239ad9779afad3007c6ac5bd2c7ac523555ac013418ab739c09aaaf3a22aaa477dfa9efc862a9873909a8588960a84df81ca76b286fa73ee2d2a668c145a53e5d47a506abcfa4f2a2eda4dd9dcda4c8726fa49e2640a2d4b0bba2b7fc6fa2ac61d5a257c8cfa17419bfa11191f4a0774b059e5a14da9e57715f
  | 7, 5 => 0xdedfcd84debad3e1de495e59de096a95ddae5ff1dd85be9cdd7740f2dd6ea5dadc78142ddc203b73dbef145fdb57c61ada208f12d969bdaed8c49050d8c02ba6d8b3a6c1d8a81123d8034276d7f3419cd7d4ee3dd5fe0f03d5f63ab4d58334a3d4ff88ced411b917d40d082cd3eace02d3d6489fd2fc7aced1d26fb1d1b788efd1b7081dd1865162d17678aed15ac8aad02833bacfe00e55cfcce651cf394796cf2c0768cf007eb0ce143b7dcdb5eb8acd3d5fe9cd12eb77cb9fec7acad384d9ca02ec8fc9e741a6c973ae9ec952a32ec945605bc76058dbc639282cc5186684c3d27677c3376a2fc18604b2c1609695c11c134cc10ff2eac07bc497bfe513ce
  | 7, 6 => 0xff95e93ffe2600bafe1bd27ffdc0074afdacc1effd5d2f32fc792c06fc5fb3e8fc5978d2fb7b65c8fb65bd50fb44f4a7fab9d6acf9ff19d6f905cab7f72cb833f5ef30d3f5aa601df494a606f264f621f1ee5b8bf10f9743f0521c0af01a596aef47096bef2a6966eefdf988ee9f484bee1a69a7ede020eaedc8dd90edc161b4edb1d2a7ecfb6a2aecc8376beab87239ea86bbddea0887d8e984d8d0e8bdf12de825346ae603d098e5fdd998e5d3c32de5840e29e53031e4e435a3c2e329c42fe1db59c8e1c07c7de05786c3e01c9ac7e0183b01dfb3e33cdf2f56a6
  | 8, 0 => 0x1b23c1681aea0a4d1ac0a68719cec22119056fde18d249fc179e92531795e897166637bb165c071914d8760713d5d67113741cbf13172ba712afea60127e0843120700081203cd3d12034bf411f56dd811aa665d1134d98b11337061100673930fccaf800f3fa5900f0eb80d0e0815b50df015170dd52f760d82bce40d7d6c860caa3b6d0c773f860c5d09e50b0609310a944c7d0a7c280e0a1fa6d609d68ccf089092cb083761580833f0810822003c074f616d072f7f9a068a022605dedabf04d926380449746d03dfc76103b7b653039fa6b50335e21d030285c302c61e3b02aad2c5025d084f02364b0c01dbcf08011ae94c00e490f20028e6e600274461
  | 8, 1 => 0x3d4653de3c98140b3c1a0eb13ac240543ab903833a93fdb63a6fbaaa3a5d6d8d3958a0f3394fb8b437839df33674907335d1d61334fd8f94340a2dc333af252d3380ffa732c3fab1322fe9df321af598316461b031604e143157935130f8a7682f822b562f2a78582e8161812de250752d85324f2d3767d92c6d94d32c54b4db2b7606152b61d0852a134ad9299e18fb2946da2728c93b4a281f543527b71d742788a41f264ef7d72629e4ba25050bbd247c3e7f2337f35b22a83ace21fceae32102985820d53b2f20d44a15209f67771fb13e821f598dcd1f521a9e1f233dd11eb50f501dedaf2f1ca7503e1c92f1f71c726da01bfa5e071b5837d81b2c93f6
  | 8, 2 => 0x5e10b92b5bbbe13e5b0107145ab1743c5a9e160e5a04d7e259e3bf545985c237586cdc5d57b36da457071c3856cab36255ca6f1f554ef1045531749d54faa4b653a138d553064a7252f4a70a5288adbf51e8ca485184b1505169f3c24fb656414f47666b4f23b3f54ef8d9b44d1f0d0a4c976bcf4bc1e32f4b8bd0864b7de2204b68370a4b6166cb4b1a6c944a3e1242493fdda948f21333485d335648262bfc4750e8494732c7a1467d24f3454ab35b4518904744fac76444a1f9124464ac9d43007ac44273a13c426ce2424210a9cf41bedf3841270551411db98440fbaa5140bb7374404bf1993ff68f7c3f6bf1183f2f8ff33ebff62d3ea9d6383e95daab
  | 8, 3 => 0x7a4a86af79eed83c79eac4a477e7dc9d76f5200b765d240675a3384475835276757c98e97546e97a7506df3b74b531aa7432ac4a741abbac73f5bfea73f2d57473c806ee737eae2a723112c2716e180b712eded371219ea570c409cc6ffad12e6ff842d26fe334a96fdeeb236efb5b9c6e9f6f316db13d6a6d7021b16c7230226be59fe46bdfc9916b6945db69a020e9694327da687be4eb686b79bd67fe436467fd978d67c38335670c27f965a9e55465a3f96a658d4dec64fe0ced63edca6b63e0daa36379968f6360efc362df2e226256236e623d59bb61ea5a3f61aab76f6176ff93615fcb71611f4c955ffebdc45fe8db155faa0f485e46c38d5e292997
  | 8, 4 => 0x93ef512a93ed392e92e93b1e92e0a5cc92b76c1d925f47ca92271bc3920cf37f916cbbed904481bd8fd5b8278f50254b8ed83cbc8ebcff4e8e8a72468e7323a88e53f6198e51afca8e2a5d028d6ad0bf8d3fc2168cf9d90f8c564a1f8bfe1f158bf9ac1f8bd5dd3d8a31c0758a1e349e890870db887fc317873abcfc873a78128679d8ee86391e8785d3cf8784a4eb0984554d6183f51b858379858d8335bccb82912c5381a96b4a81825f16817a4a4980f86743805cdfa18059a2528028538a800819bd7f4e6f717f3218677e6dab6a7e66cd0b7e64327c7dbe67387d8efbe07d7af2fe7cd1c3137be224367ba151157b4f81ea7b34b1e67a915ed17a72d595
  | 8, 5 => 0xafe6373aaec60e88ae13f666ae0204a9adb40031ad2b887facd12ef0ac905a35ac857047ac36fad4ac040c56ac03c689abb93d63aba72f48ab8d39dcab8343f3ab5143c1aae6729eaa8f5ebaaa0ea173a9dcb0daa9167427a87d0737a7d6ccb2a7b45779a787a77ba787170ba6ca2c42a69ea38aa570bcdca54897d8a4219285a390573ea2dc573ea2856c09a22ad984a1227608a02f27bea01ea3699eb0b8559ea809f79e3da5289d99e6009d88b8ae9d5b548d9cf57c319c702a6a9c2db8489b2729919af4a6149a6fb15599f3538199a889eb99563c299953801d988a940b980b9786973ed5bb971b78fa96f806e596c7ac3d95cf9faa95beaa3695a5e402
  | 8, 6 => 0xccaea0ebcbf8a2e1cb56f0a8cb510693caff024acaea6e3dcad798a1cacc134fcaada87dcaa8a944ca247a61c93813c2c7b2b977c749d4ecc65c11b6c5d12534c401c7bcc3c94e1ec397ce49c30c1d85c2938dd3c28895cfc2797b39c25b793ec23db30dc2054b3fc1c7c6d9c1162fb5c01f313fbffa6377bf932072bf604b5fbe46a967bd29a123bcceae0abc493651bb57e24fbb004d94baf6b536bac7e909ba6412eaba5dd02cb9797ea2b8fca74cb8d96746b8a6039ab89f86c5b87c35b6b873dd03b779d1a4b73e5207b6ad522db63c66bbb5f3d32ab5c96880b54ee1f2b5416367b36f1e86b359fd8cb2f97e81b2840b19b270e6dfb1b9b89cb074c118
  | 8, 7 => 0xeaff2f45ea6b2033e98519f3e955a311e7489cb8e7484ecae6dd75bfe682d354e5b9d19ce5b3348ae548998ee4ee52bee4c3df4fe48b24f7e402520ce3e7eb29e3db6be9e3d5c774e39c45fae2b31bb3e2699555e25122e0e1b418c1e18cd7c5e04b7191dff6d8e6dfdc66f4dfdbee33dfb9ecf3dfae7212df995cf2df7e4a35df632782df3590d5df333469ded08536dd4e61d9dcdb46dbdcae7700dbfc84aadb194a79da3bba91d9ce1a0cd980a4dad85ec19bd7202886d5712a83d5615f69d553ab03d4950c5cd4029aa7d3803890d3360f72d303e22ad2ffd68cd2ef6187d2ef3c3dd220727dd170931fd12c9509d0a04b2ccf7e006acf2bfc21cd087d4b
  | 8, 8 => 0xff4ee851ff1600c5fea82cddfe1aa226fe120a71fbfa4a8afbb7c077fb8c9ad2fad91c3ef9eda84ff9cf5244f9305a69f8213c27f7e6f7f4f7705476f6ba45b7f5d284e5f50052a3f4ea3e47f4d26aa8f4a87c20f4062968f3daafc6f3af6996f3481209f2d2750bf2721ab8f2301733f1551f9cf11ca230f0ec9208f0cb414af0ca0198f09436ceefced22eefa70086ef56e089ee4e9137edc89cd9ed4cb68ced407379eb9a0147eb6e52df
  | 9, 0 => 0xf4ea3e47dec9a6b6d54d50f2c2f82f95b777c4cfb34acaf8aa179779a31aba406aa6156163e0daa34328eb013d421e4436c21e23343d60ba31caa44b2eaf12402a92cbe4227957f715d5932112859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1820910200180254810000000c2040003812204001b201102000c1028810000502440800610c120400210821020000a03881000000000020000004102000040310200000410408002c824408000000000600300849020000000001c004a8244080061115204003008a902000952508100082024408000000a10200000000010011831480b908aa08609cc4550430400000000000000041040400000000060000000004
  | 1 => 0xaa2a10200119250810008a82440800254022040002c0310200002028810008201c40800305152040002a0a10200115038810008c00c408004540a204003088490200016038810000001c20400410022040000c0710200180154810000002c20400068c1204002028010200115410810000b004408000080e20400000090810011545081000c22024080000000005000000108100000304408008c10a4080005915204
  | 2 => 0x3108a902000c12548100060a08408002540e2040012a051020010402881000c622a40800164942040002c609020001604881000c221a40800600852040020a821020001602881000001882000042508204001820310200006048810004290840800621012040012a8210200006028810000d20840800058952040000062881000164108100020880408000000e104001024010200002048810004a80c40800000c9106
  | 3 => 0x20081000004004100000102208000010d104000002a0820000015441000002022080000114104000000a0820000035441000002102080000115104000004208200000424410000012820800000c9104000000a88200000058410000012a20800000c1104000008208200000414410000000420800000c5104000002088200000214410000000c2080000040104000000908200000028410008a80c4080045402204
  | 4 => 0x80104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x702010502050605040302020100
  | 7, 0 => 0x101b1a0707160e1510190e180e17160e1115141312110a100f0e0d0c0b0a0908
  | 7, 1 => 0x2627272928250b27260e231a2524022115081523221021200b0e1f101e1d0e1c
  | 7, 2 => 0x2e101c1022101c071d1c15241519122d2c23240e2b0212261507240e19072a24
  | 7, 3 => 0x12070e0707072723021331101f1b030e071227112c071024111f30230e10102f
  | 7, 4 => 0xe1803232910310e381237103536073507273407331010101700073332141707
  | 7, 5 => 0x14301d3b150e230210103b15231008180715142815231500152207011e023a39
  | 7, 6 => 0x432324420e4115001510070a3f401d3e0e100e3f3e0e15071000103d10083c2d
  | 7, 7 => 0x123a46470e14012d4610102407152d312d2345270744162115022d10070807
  | 7, 8 => 0x10180312270e104a491018070e071d2a07071d0e02001028151d102e42074815
  | 7, 9 => 0x32d512350122d0e14034f4d00154c102f074e4d0e2a4c104b2f1c084a2a490e
  | 7, 10 => 0x15125457084e5507123253105610553254530815520e23524f244250102d1d03
  | 7, 11 => 0x15240e0e3910575b125a0e002d08001d0e0f585a1559101527244e1258020815
  | 7, 12 => 0x3000e15000327245f561203100e075660155f102d5e005d5c390e1e24090007
  | 7, 13 => 0x441023080c102409271508610e1515100c10272d5f035d
  | 8, 0 => 0x72d6607070763151003650710656415101507156324650e1064070763002362
  | 8, 1 => 0x15006b076a44241015076a072d621d691015681067240063101007150e101567
  | 8, 2 => 0x6c240744070707070e126f650e10156f07246e65076c120007156e6d6523626c
  | 8, 3 => 0x100e006724150e15002763150700246b2d156c23687000076b101d240e68072d
  | 8, 4 => 0x10077373106b6e2d63100e7207151d240069076a07077215721d007112106e15
  | 8, 5 => 0x76621200070e7610690710071007756507690708076b15697369746b07660863
  | 8, 6 => 0x76908447824156c1569770044650764000e07776d65106544000e2462232d6d
  | 8, 7 => 0x6507791027036f0015240010246c106908071d6907120769271515696e247807
  | 8, 8 => 0x65036c7b636544247a00656b070e69630e636e12657a620e10246e076e0e2469
  | 8, 9 => 0x6e1010657b0e246b796e2707106b7b0707076b6b79650e07072d2415076e0878
  | 8, 10 => 0x1070076370006e1210776e10087007106e75007a152424156e247c6b75100010
  | 8, 11 => 0x7d07156b626915626e0e0e697d2700000e6b070e0e0724690e03156b6e070015
  | 8, 12 => 0x627107151007620062656b7100076965150e037574156c070744006b7e636e6b
  | 8, 13 => 0x1510077c7e080024246d072410076c154462636c07106c07102427244415006b
  | 8, 14 => 0x636c62631044626c6c62076610626d1566246e101562076924630707157c7e65
  | 8, 15 => 0x724807d6c236b10806224446c6207246e440063446c00802344006d7f6e2407
  | 8, 16 => 0x76363007665447a69100e6c101d2374441010072407150e27766c0e106244
  | 8, 17 => 0x71563740762076310741d
  | 9, 0 => 0x7070007000007070000000000000000000700000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 9 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 7 => checkCutEntry dom_109 roots_109 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 52 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 52 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 503 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 503 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 478 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 478 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 39 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 39 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282360028088322969719515541562982400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113882__k11_aux

theorem PEqualNP.Outside.V_meta_113882__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360028088322969719515541562982400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360028088322969719515541562982400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113882__k11_aux.upper, PEqualNP.Outside.V_meta_113882__k11_aux.lower⟩
