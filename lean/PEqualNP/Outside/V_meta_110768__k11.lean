import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110768__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xeeeecccccccc00000000000000000000eeeecccccccc00000000000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffccccccffcc0000ff00000000000000ffccccccffcc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffaa0000ff000000ff00000000000000ffaa0000ff000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f000fff00000ff00f00000000000fff0f000fff00000ff00f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfefeccccfcfc00000000000000000000fefeccccfcfc00000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeccccffcc0000ff00000000000000ffeeccccffcc0000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaf000fff00000ff00f00000000000fffaf000fff00000ff00f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcccfffc0000ff00f00000000000fffcfcccfffc0000ff00f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefcccfffc0000ff00f00000000000fffefcccfffc0000ff00f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (34, 98), (35, 99), (49, 113), (50, 114), (51, 115), (66, 82), (66, 98), (67, 83), (67, 99), (80, 82), (81, 83), (81, 113), (96, 98), (97, 99), (97, 113), (112, 113), (112, 114)]
def r1sG : List Nat := [18, 19, 34, 35, 49, 50, 51, 66, 66, 67, 67, 80, 81, 81, 96, 97, 97, 112, 112]
def r2sG : List Nat := [82, 83, 98, 99, 113, 114, 115, 82, 98, 83, 99, 82, 83, 113, 98, 99, 113, 113, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89349839479378, 106941757084258]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (34, 98), (40, 56), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 82), (66, 98), (72, 88), (74, 90), (74, 106), (80, 82), (80, 88), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 24, 24, 26, 26, 34, 40, 42, 42, 48, 50, 50, 66, 66, 72, 74, 74, 80, 80, 96, 104, 104, 112, 112]
def r2sG : List Nat := [82, 56, 88, 58, 90, 98, 56, 58, 106, 56, 58, 114, 82, 98, 88, 90, 106, 82, 88, 98, 106, 120, 114, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46292405473848, 123257815709784]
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
  | 0, 0 => 0xf80fe0c60e1f31c1de01bdb9fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf92feae6dedfb5c7de5bbdb9fff935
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

def isoMv_121 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115

def isoMv_124 : List (Nat × Nat) := [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 80, 84)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (34, 98), (35, 99), (40, 56), (41, 57), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (66, 82), (66, 98), (67, 83), (67, 99), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 88), (81, 83), (81, 89), (81, 113), (96, 98), (97, 99), (97, 113), (104, 106), (104, 120), (105, 107), (105, 121), (112, 113), (112, 114), (112, 120)]
def r1sG : List Nat := [18, 19, 24, 24, 25, 25, 26, 26, 27, 27, 34, 35, 40, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 66, 66, 67, 67, 72, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 96, 97, 97, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [82, 83, 56, 88, 57, 89, 58, 90, 59, 91, 98, 99, 56, 57, 58, 106, 59, 107, 56, 57, 113, 58, 114, 59, 115, 82, 98, 83, 99, 88, 89, 90, 106, 91, 107, 82, 88, 83, 89, 113, 98, 99, 113, 106, 120, 107, 121, 113, 114, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [89177269024856, 89384333435474, 27940026995256, 115772209844834, 55088616921400, 82648514050146, 89177266993240, 115668492105841, 89384332449874, 46292422316856, 46296717218360]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 58
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x314b70bf
  | 5, 0 => 0xd46f3b1eab4eed5c68b61b572b19ffea26eb86da2553118f1cbeee6a
  | 6, 0 => 0xf6470184e9f1b767dd4895a6d9b80babcd1a0691c2e0e9d6bfe2b8c9bfcb28acbf23abbdae38c3d0a82368bca06594479662dc61936c464f8c6510fe8aec0cfe7f950f777d3b66707773e10e7672aab37373bd037335fce171a78fe46cc4fbe86af44e4966c7dd2b6191650a6022c58c569c0c2d4f61dd224810444f454dc4c343c44d2d435caf9d431f802e3eb0634e3dd727943d5f90e03cf7e42b3c0289243361c57d32c2e5302dbcfe092b7fffba289f2e831ff75add1ea163201dd91d0018e6044a18a4446315e7169a10c68f3a0ec029060e74a1110868e51506f8bd64012ff42d00036e50
  | 7, 0 => 0xcd1a0691c8bc1351b313b80cb25c857790717f2f7dacd9be7d4e94aa60d528e8599af9dd569c0c2d418bafcc3a0d165439f6e67137f61ac4344d270623b408a92020335511d9147d0d8d18330d6fd83d05e26ce300801e3f
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0c0c0c0f0c0c0c0f0000000f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f00000f0f00000000000000000000
  | 0, 1 => 0xf0000000f0000000f0000000f000000f0e0f0e000000000f0e0f0e00000000f0e00000f0e00000f0e00000f0e0000f0f00000f0f00000f0f000000000000f0f0f0f000000000000000000000000f0a0f0a0f0a0f0a0000000000000000c0c0c0c0c0c0c0c0000000000000000f0f0f0f000000000f0f000000000000
  | 0, 2 => 0xf0f0f0f0f0f0000000000000000000000500050005000500050005000500050000000000000000f0f0f0f0f0f0f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ea0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f303030303030303030303030303030300f000f000f000f000f000f000f000f5050505050505050000000000000000
  | 0, 3 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0ff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af000f0f0f000f0f0f000f0f0f000f0ff0f0f0f0f0f00000f0f0f0f0f0f0000f0f0000000000000f0f0000000000000000f0f00000f0f00000f0f00000f0fa0a00000a0a00000a0a00000a0a000000000000f0f0f0f000000000f0f0f0f
  | 0, 4 => 0xf0f0f0f000000000f000f0000000000f0a0f0a0f0a0f0a0f000f000f000f00a0a0a0a0a0a0a0a0000000000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0cf0f0c0c0f0f0c0c0000000000000000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f5050505050505050505050505050505f0a0f0a000000000f0a0f0a00000000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f0f0f0f0f0f00000f0f0000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ee0e0e0e0e0e0e0e000000000000000000f0000000f0000000f0000000f00005050505000000000505050500000000f0a0f0a0f000f000f0a0f0a0f000f00a0a0a0a000000000a0a0a0a00000000
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0f000f0f0f000f0f0f000f0f0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x33c1009514e1c6114334718453071812d43147289520718101431420445
  | 6, 0, 0 => 0x578719811800c574604460150c51c6658071b1c604460031c665a11800c51c610a600314f05211800c51d910960051c149811801481c604460031471815d800c51c658460150c51d419804c3147184600314149111800c51c61106
  | 6, 0, 1 => 0x51e718111800c598718460051c6058118014f18160460031471a211800c51c4265600314790611805431c605a600314704025800c51c606360051c68981180543147049600314785211800c580718460031c168425807d50c51c16
  | 6, 0, 2 => 0x51c665811800c51c612c60150c51c149800c519944460031c149a11800c53d4184600314606b11804d50c51c660031471aa11800c53c684460051c685811800c5506444600314765211800c71a868460031691c611800c51e81096
  | 6, 0, 3 => 0x51c6a1811800c71a16846003b8718101831471a810070031c605a11801c605a604600314f04425800c51e8484600316d1c6118054315e1c66
  | 7, 0, 0 => 0xc51c60442dc00c51c6044600314f18111801471816046cc314718111c314718110070c5c8718111c00c5787184654314718111f10c51c60447003147052118314718160470f014718111c316f1c604470c578718111c00c51c6a046
  | 7, 0, 1 => 0x31c605a1183b851c60447d4314718111c00c51c664460f414718111c00c51c68446
  | 8, 0, 0 => 0xc51c60446
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 46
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
  | 0, 0 => 0x1e01f800fcff000079fe3cfc3e03e007f00ffffffffe000000ffc0007fff00000079e0003fc19b99666caccb80f800000000
  | 0, 1 => 0xff07e0001fbfc000038007e00fff80f801fc0000ffc00000000007ee7f80000000001e78000003ff0001fc0000
  | 0, 2 => 0xfffe0000000038118066404010000007fffffc66e7dffbeff319b9967fffffffff8601c303ce1fe07ff0300f9919a6000000
  | 0, 3 => 0x1e7ffffffc7ee7f99bfbfe1fc1ff80ffff3fff801ffffffe000007f000007f07fe03fc000038006600cc800fffe0003ff
  | 0, 4 => 0xffc00000fc0007ee7f803f3fc19b996000000066e7dfe3cfc3e03fe7800000066ffff9b2bffe6466999353347e00019bf800
  | 0, 5 => 0xffffff80fcff3fffffffc03ff1fb9fffeffffc66e7de000000e03e007f0000f99000064d4001f81f866feff06600019b2800
  | 0, 6 => 0xffffffffff003e6fe59ff2bfffff9967fffcc87807ffe3ffffffc1e7fffff0ff8ffe1fff3ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9e15f82bfcff12b2f9fe3cfc3f53ebaff5cfffffffff528eabffe1457fff5537b7fffefffff39b99666caccbd4faeb5002ab
  | 0, 1 => 0x9414b82b5cff3ff8515fffd54f53ebaff5cfffd4faebfd73ffffe14554a3002fef7f9128aaa4acbe7d0a3a0fff8515fffd54
  | 0, 2 => 0xffffffd4a3aad0108064004010000002b5c551efefdffbeff339b9966fdeddad4d0601c303c61ea07d40300f1919a6408489
  | 0, 3 => 0x4acbe7fbfff5efef7f9bffbfe9ed5fd2bffff3fffffffffffff520007f5c5502b0514028c003138926648cc8007aea0002ab
  | 0, 4 => 0xffe1457fff552fef7f9bffbfe39b9964482889efefdff3cfe3ffffffd4a3aace6fefb9b2bbbc646699935336fe8511bff954
  | 0, 5 => 0xfffffffffffffffffffffffffffffffffffffdefefdf528ea3612a02d40000f19010464d444bfb5fc6ffeff0e684119b2910
  | 0, 6 => 0xffffffffffffff6fefbff7bfffff9d77fffddb7b7fffefffffffebe7fffff5ffcffebfff3ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
  | 6 => 35
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xeff76e00d1a44cfac8cfc036b37edee2b25c8577b1f9aa30a2ade1ff9c1a89298e2dc61183d3314b7dacd9be7a82c5b962b20a1860d528e8599af9dd549050574d73d5954819b5bd425eb76937f61ac430bbebb92c3c2ef52adad7442a91b45b291c484a2630013825f99cd3202033551f903fc01af4975a1905db9c0e53edc406d6224f06381e0500801e3f
  | 7, 0 => 0xce6c705e9c90aff18048d7964e9cd5044b992bdd2748436a1a1e1dce17019fdc01e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x52254660a0452655
  | 6, 1 => 0x16
  | 7, 0 => 0x11968
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 58 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 58 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (20, 84), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (40, 56), (41, 45), (41, 57), (48, 56), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (68, 84), (69, 85), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 88), (81, 85), (81, 89), (81, 113), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 20, 21, 24, 24, 25, 25, 28, 28, 29, 29, 36, 37, 40, 40, 41, 41, 48, 49, 49, 52, 52, 53, 53, 68, 69, 72, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 97, 100, 100, 101, 101, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [44, 45, 84, 85, 56, 88, 57, 89, 60, 92, 61, 93, 44, 45, 44, 56, 45, 57, 56, 57, 113, 60, 116, 61, 117, 84, 85, 88, 89, 92, 108, 93, 109, 84, 88, 85, 89, 113, 113, 108, 116, 109, 117, 108, 120, 109, 121, 113, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [115883877356588, 115574572330040, 58400036706348, 115574641349676, 114573912397100, 115678054198328, 89392919620692]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x4564644d
  | 6, 0 => 0xd61221bdce189fc0ab927ca78b63455037fc57c620e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc000000000000000000033333333000000003333333300000000cc88cc88cc88cc88cc88cc88cc88cc8b3330000333300003333000033330000cc88cc8800000000cc88cc88000000033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00ce2222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x6218c064218b06a642186641890664218766452106
  | 7, 0, 0 => 0x6421806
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
  | 0, 0 => 0xe00f800000003ffc001fff0001f9e7f66fbfef803e01fc0ffc1f900066f80007801f803cff301e079f80fc3ffffffe000000
  | 0, 1 => 0x7fc1fe03f003000fff8003ffc000001ffffffe1ff81ff0c0306679959b2cca
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf55fafd402ab3ffe141fff553bfbf7f6ffffefd57ebffe8ffcbfb8506ffd54e7a95f8affff34be2f9f85fc3fffffff500aac
  | 0, 1 => 0x2a81400170030007af8002ab0000000aff553615a81d400030e679959b2cca
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6, 0 => 0xf476c5d5c3e03a50aed23dd273bf584e5c5491133d78b30f328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (20, 84), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (40, 56), (42, 46), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 82), (66, 98), (68, 84), (70, 86), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 84), (80, 88), (96, 98), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 40, 42, 42, 42, 48, 50, 50, 52, 52, 54, 54, 66, 66, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 96, 100, 100, 100, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [44, 46, 82, 84, 86, 56, 88, 58, 90, 60, 92, 62, 94, 98, 44, 46, 102, 44, 56, 46, 58, 106, 56, 58, 114, 60, 116, 62, 118, 82, 98, 84, 86, 102, 88, 90, 106, 92, 108, 94, 110, 82, 84, 88, 98, 102, 108, 116, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [123481993925714, 46413303265324, 46309651393592, 123275062684760, 110080722876500, 85994343902306]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 46
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfdfd1678fb022fcef0da0ac0ef1d8f74e90c0443d6936ff5d53f521ed2f2f7e6c0e5ddb8b9965a73b6213bcdb08fb199b07a5041affe837bae5a0ed7adb1ba19abe7c392a419e32195b1f3728894dcf88870eb768091dd527d7a4f2c7cb03c9e77c76deb721a0e6b6fb17db66be1709760b214fe5de93095576f6dfb5204903b4b190a204900c2cb47d0e34d37c11af0365b9890321fc6b12f2285752cc3c198233de51b20b6c2f50bd32a630794ed70055a1b150114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e134e3af232cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000111111111111111100000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555000000000000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaab55555555555555555554000155540002aaa80002aaa80000000000000000000555500005555000055550000000000000000000000000000aaaaaaaaaaaaaaab55555554000000015555555400000000888888888888888888888888888888880000000555555550000000055555555
  | 0, 2 => 0xaa00a000aa00a000aa00a000aa00a00044444444444444440000000000000002aaaaaaaaaaaaaaaaa802a802a802a80550055005500550000000000000000008888888888888888aaaaaaaaaaaaaaab5401540154015401540154000000000002a802a802a802a802a802a802a802a85050505050505050505050505050505
  | 0, 3 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0154015400000000015401540000000002aaaaaaaaaaa80002aaaaaaa8000000055555555555500000000000000000000aaa0a0a0aaa0a0a0aaa0a0a0aaa0a0a155555401555554015555540155555402a8000002a8000002a8000002a80000055445544000000005544554400000000
  | 0, 4 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155551111555511100000000000000002aa222222aa222222aa222222aa2222255550000555500005500000055000000aaaaaaaa00000000aa00aa000000000155555555555400015555555555540002aaa8000000000002aaa80000000000055005500550000005500550055000000
  | 0, 5 => 0xaaaaaaaaaaaaaaaa888888888888888955555555414141415555555541414142aaaa2222aaaa2222aaaa2222aaaa22255505550555055505550555055505550aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2840d01c660c204f20762840c21d662ca103081628454205464ca1030876103089207628448204762ca102051610305020762ca0c204f628e0c204d628c0c204762ca10308961030881c661440c20406
  | 6, 0, 1 => 0x7c478204762830893c762c40c204862830503c767440c204762840911c662840c940762840c205c62846c3047628308f1c66103081207629a64204761180c204764cb2840c262845c204761020512076
  | 6, 0, 2 => 0x2ca103050628408144762840c206662830813c7628494308762ca10308662820513c7628390204761038c2047628408944768a10c204762840c2346628480204762840504476
  | 7, 0, 0 => 0x2ad1030811dc01030812076284b030811dca1030811d4728e1030811dca6840c2047700b2840c2058aac40c204772840ea0811dca1030813c77a4a1030811dc52840c204772840c20511dca1280c204772840e70811dc02840c20476
  | 7, 0, 1 => 0xa0c204f1da22840c2047700a1030891d8a1030af04772840c20481dc02840c140762ca1030811dca1030811c072840de0811dca103642047700a103087198a1150c204772840c204735df2840c20477b8a1030811dca1210c20477
  | 7, 0, 2 => 0x2840814476
  | 8, 0, 0 => 0x2840c20476
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 40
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
  | 0, 0 => 0xffffff800000000019b60000000ffffffffff800380e001fc01ffc1c07f000f87f8c0e1e39e01de1b00066de6e6e65bff00000000000
  | 0, 1 => 0x1fc7ff80ff800ffffffffc01ffce038000000000380e001fc000000000007fffffffff0001fffe000fff992191919a400fffe0001fff
  | 0, 2 => 0x78000007f8fffe6480000000ffffff80f87f8c701fc0000000000066dfffffffc701fc003e0000e3f80fff078073f1e1c61fe21e4
  | 0, 3 => 0xffc7f07fffff8c70000003e0000fff8007fff8003ffe000000000003878e78077feff0ffc1ffe1fff00000000007f807000019bfa000
  | 0, 4 => 0xfffffff807786f80f9b6000000000066de6e6ffdb80e0000001fe0ffc00000f80003ffe001ffffffce000007f00000070000003e1fe0
  | 0, 5 => 0xffffffe6e6e65bff1e39ffffe1be03e6dffe6fff87e1ff9e3fdffbe3bf8e7f077ffc0e1fbffb9ff9fffc66dffffe658701ff79bfbff7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffd484d5709339b71213114ffffffffffffffc8eadbfd41ffc9d27f02bfb7f8d2e5e39e0bde1b24ce6de6e6e65bff15255212000
  | 0, 1 => 0xdc54900af800fffffffff53ffcf23ab6d4005573c8eadbfd41ffc0000002b7b2a8fff1525fffeaa3db3192191919a400eada000155c
  | 0, 2 => 0x9927b02b7b7f8f6cc6484000448fffffffffffffe749fc0020154024ce6defffeede749fc0afedfe362d80fd4048072d1a1c61f421e4
  | 0, 3 => 0xffe7f97fffff8e741500afecaa3ffffffffffffffffffff521355cdbb7be7b7f7feffcffdbffedfff9022b02b507f82f71525bffeaa3
  | 0, 4 => 0xfffffffcaffd7fdbfbff521355cb4eefdeff6ffdbc8eadbfd41ffcffc5497fffaa8fffffffffffffff200007f502a82749fc0afedfe3
  | 0, 5 => 0xfffffff6e6f77bff5f3dffffebbf6fefffff6fffb7edff9effdffbfbbfbeff7f7ffdbf7fbffbbff9fffcf6dffffeedef7bff7bfffff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
  | 6 => 25
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe399ed5fe0379701d37497c9cf097fc5cce14829cbfa0de6c9dcc0d1a44baa91a2731a4e97485f958eac80a88329b9df78a8109f7829dace74da41bc70fa73636806fd8b66e4770a59c88df7556cd20e4b8d866228dd5a3c1f376cbd1c041e2e14e06d24
  | 7, 0 => 0xffa47019ce630649be7047f68a8e20287d93125060b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd9d67b
  | 7, 0 => 0x13d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 33 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 33 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 56), (41, 45), (41, 57), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89), (81, 113), (96, 98), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 81, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105, 112, 112, 112, 112]
def r2sG : List Nat := [44, 45, 46, 47, 82, 83, 84, 85, 86, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 44, 45, 46, 102, 47, 103, 44, 56, 45, 57, 46, 58, 106, 47, 59, 107, 56, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 82, 98, 83, 99, 84, 85, 86, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 84, 88, 83, 85, 89, 113, 98, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [89401445209170, 47413510362156, 47517109860396, 85891483908434, 60607649896504, 89495998835796, 87098167274594, 111391343202914, 46413301168172, 115677718926380, 47516923210808, 89401513290837, 47413474765880, 46309703767340]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 32
  | 7 => 500
  | 8 => 347
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf706977ef5d78a13e704dad0df4548b4d6c77aaac18e893ec05cd09abfdf6be3b9ed4653b96108cfae62936ea36fad528cdb9e198b29a01c8732e8387fc118277009635a6c5a31e868197aee638b1476594311d4519be1ed3cc407fc3701c371252f27e017f6bf5a115db22c1065c9940ccc329801c6b55201b1e6520134d5d8
  | 7, 0 => 0x2174f911210621ad20ae5540207ba2a3204a2fe5200418631fb278471f33d85e1e40eba91e22fe391df8bd821db97ebd1c71e4881c355ec2188ddd571815c0da17e67a6017e63dee179f56e0175e0d3116672ff0163d2d17158ea45c14e9bf22143cdd4213675ed81295148f11949130119315e1115b71501129b4bb1092fa650f4dab8f0f4c529b0f00e8f20e9bf3170d8014360c5044100b37ca880a8682730a16031a0a15f3e70a03363809ecdd2d09e8b8d7098f4acd093deaba0891d3ec087b508f06da9beb06cb4f9005b0d54a0573648d05356f3f049cc46f047e33be03f8ce1903ac647f02c3a51a01d9bbc60151c79900bd33700082846700086ca6
  | 7, 1 => 0x3d6d90453d3953f53cf23fa03c763adf3c5936f63bc6ce883b614e5e3af7f12a3a676995395d73d2393dcc74386169bc3846089136823e553615600934b1ebf2338ad15033153461328181fc325fc72431932a86318250eb31292e7f312906ef30c187483084f21b300cc5472f3605002ee83a8a2ebf4c122ea2529b2e5488252e08965c2dfeff862de1a7bd2cfc34a82c8fca552bb31bf82b57f9062adb17f52a6230c02a5c92ff29e3487529e0b7ed29018c1128ccdb7c28c747de28b5ac2028b48a2f2773b8db274327e3272ca48626668a4326653d7e263428a32604191425fe02b425de164a25b64e9e24fefc26246cacb82346bf0421af3d4421aef5ac
  | 7, 2 => 0x649f9cbd6482279c63d7187c630a18df62f2ad8e61b207b2612176f45fa1511e5f4173ee5e7a70745e5e39bd5e240f755c6f06355beaa7ec5b2f385c59cc6a3c59b96e77593190ac57ef206b57e3f66c56cf2e8f56b5173b56996fef55eca32754ff352254d16d1a5497707f541c01f0507f314850447e7d5025c54b50216f3b4e6491014d11f1314d00fea84ca055284bec6c984b5bdbda4b1f58a54a77870c49dd75b7498c6bec494dc8ea491384b748c7247a48471d1647670017472ee20346250cd2461875a545b5c21a45553f88448f6a41434e2aa442eea78f41f812fb41dca50e40d2088b3f66c3a93ea2494b3e7ea2cb3e64f3fa3dfb6a5f3d8a0a30
  | 7, 3 => 0x880cee86875cc5a78687d5498654e1e8852758b684d3cffb84a63bd9848f9194847892e4840328a083af0ef983337b9382b7bdb082649a208255a15a81c1eef581a401858142ead880b06233806297bd7d870b357d7f39fa7bf4613e7b205a2c7a5113037a33cbf279f31e187923b56e786ac26e776d562d76f2570576963864763c3336751f57d8743ee0ce7372886073405c5672cd55e772b15712721a85c3713c407e708c04e0703e3a6a6ff9f4c36f0d31046e93a4626e379d406d5cf94d6cf2899a6cec92016ce793366c5f0b096b828e3b6b7f01cc6b704acf6b12ba756a9842116a5d6d8d6931d8966929db1067f8662167bf8cc667506bad66e94840
  | 7, 4 => 0xab392a54ab2b35feaafffa6caa9420a4aa6fcce5aa34e810aa1d5a1ca959d997a82e5aaba7beda6da736751fa681b707a638dc61a5f12649a5ed39f8a586cc79a4d55030a44f2b4aa40160d4a3b10deea36fad52a359989fa209c314a14e09a6a0ba57419f73db939ee33ce79e4b06549e1e2fe69e176ecb9ca0039b9bd8e9f99b7673659b680f909b5a5bf79abc16a09a9c48d39a5d01ff9a552cae9a383f6a994f0535981c1dba96ffd3bf95738f3a937bc7e49248a43491d10b0191945fd99162ab09914695638f5a87fa8f4736618e51afca8dc931fe8d93fd858d32f1478bbe78ee8adaba3589fc154189d827e989b4ce2488de689b88dc4f8288856b3a
  | 7, 5 => 0xcad384d9ca413250c9f7080bc98542edc8ed17fec8b17495c825cba5c7d6f5bac71bd204c6127289c5464492c5411131c537b917c53386e3c5330afec4a27a40c465a25dc42598aac3aba13ac3246cf4c25696b2c17e92afc0c99b53c0c41093c047c27ebf16cc31bf127549be844f39bbb2d512bba7e2a8bae4bf4cbace1b3bb9113bbdb908a40ab84bc6d0b7c8b347b6c626e1b5c9bb84b56f331db55bb435b54488cab50de9bfb50cda0bb4b86120b3dd09e5b3370593b2e6f780b2115aa0b1ea7882b12eba5eb08b6749af8841d1af6debc9af39fd97ae34a141ae322b3fadf88a58ade460c9ad49e388ac9d4b7eac65e7a8ac5bd2c7aba17a17ab40f1f2
  | 7, 6 => 0xe7911db5e668c321e6422b07e5d3c32de592816be4b3fc33e485ba91e3e5fccbe31ab5a9e2a5312be2a40986e1e899f6e02fe6a6df75648adf358e02dea88205de770fafde50faa1de096a95ddbba01fdd9a92e1dcae06e2dc198727dbb81640dbb49797dba99926dae8fa02daa84752d9ec8cf9d8b3a6c1d79fc674d6fde017d670a0d3d5fe0f03d545c405d52c3a82d5221d85d43ee6d4d40d082cd3cffe8dd3bf3db6d39c51fed2866056d2514c02d240b5b8d202a09cd1b04c1cd16d7dc2d140a754d0d19668d045cd86cfe00e55cfcce651cf007eb0ce98c8f3ce860bb7ce2061b1cd2dcdf1cc8bc1fbcc669e25cbc5e90bcb9fec7acb48cbdbcb214f4f
  | 7, 7 => 0xfec11671fdacc1effda24ee0fd9c6aa0fd3cf676fcd3c5d1fc792c06fc6db308fc6a6169fc67ec09fc5978d2fbccd2cafb44f4a7f9dc8960f9573119f89ec72ff85763bff8452433f7c4f1aef7ae3510f76ec7a4f7481018f6be407ff5ef30d3f5a78820f4b52652f48dc47df46e1d1ff3667e36f2ec0243f2c866d9f234ecb7f1a6c6a7f0b3f493f008d9a9efeb3a30efd50b66ef2bee39eefe3d26edb1d2a7ed4a3ecaecc37b31ecb0f16cec581153ec0c0acfeb477ce2eab89a10e9f30323e9d2a346e984d8d0e8a85c02e82947f4
  | 8, 0 => 0x394fb8b434ee810e3380ffa7331bd8e2326090e2316461b030f8a7682ecb0af82ecb07db2e8161812e33970b2de250752d5db3a82d3767d92c54b4db2c07c3d52b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda2603f20d25050bbd24b74147242898c8211ed87820d44a152073dbac1ebe6d631d6cc1251cf51ab41ca7503e1bcad370191da05119056fde179e9253168f19c115c9f8f414d8760713e03d4013d5d67113525e1412afea601297dbf812621fea12034bf41134d98b10cf47f7100673930b0609310a7c280e0a1fa6d609362f25090539cd072f7f9a06e1b524039fa6b5030285c302c61e3b0207384501203cb5
  | 8, 1 => 0x6176ff9361437d3a612176f460de9ed75ffebdc45ed814615ec0a0d45e7a70745e46c38d5e10b92b5d220a4f5cf92bd15cd9d4965ccd19515be9bf4c5bd7019d5b03cc9f5a659f515a4f1bf45a3189ca59e3bf5458afec9556cab36256bc14ea555817c954faa4b65497707f536d36bc528778155259d3f652564fcc5214412e51e8ca4851b693ab4ef8d9b44d5b0f1f4bb054c54b7de2204a80849f48c49ed048812873485d335648262bfc479eb2bf4750e8494747e7a84729fcca44a1f91244542e9c431145a44210a9cf41dca50e41579f7d4129e34b40c24e173fb6052e3f3c68383ea9d6383e8e344a3e70b6583db6d5af3b6409d33ab9038339fd1359
  | 8, 2 => 0x8679d8ee862c0e7884c7ef0684554d618379858d8366f5eb8335bccb82912c5381a0fddb81825f16814eb24380761e00805cdfa18028538a7f4e6f717e64327c7e29b6107caee35a7bf5a68f7be224367b71e4607b6994847adff66a7a915ed17a8977857a4a86af79fcbc397947844078bbf1df78684b4e7824a81777b1e1af7761408c7656ba3b751a8a6973effae773d65445739aba4d712eded371246430709007b37014b70e6e9f6f316ddf391b6d7021b16ccba2d86c9dac1a6c7230226c53776b69f4777369a020e96990f250694327da68cac9576810f87c66a00faf6633c4bb66337e2b65cf86ba65a3f96a632f3cb562af0649623d59bb61c4ca09
  | 8, 3 => 0xb4c678f3b3a73663b36f1e86b3491b5db3294770b2aee19fb270e6dfb1b9b89cb1835a13ad512624ac857047aba938e9aba72f48ab8d39dcaaab0016aa913bfaaa8f5ebaa9167427a81a4110a69ea38aa6132c8fa5efcd55a3bc95ada3a5a005a2856c09a22ad984a0996627a01ea3699d74f3089c702a6a9c5450049b2729919abe4f199a1ae87b99f3538199563c299953801d9856c76d97c1956c973ed5bb971d1063971b78fa96bfd52d943c37c093ef512a936e5d7d9292db56924c0e4492251e76913ca0a89016997d8fd5b8278f0d1f5a8e51afca8cf9d90f8cf5db518bf9ac1f8b313f378b1197d98a59084f8a2c30a9887fc317873a7812869920c3
  | 8, 4 => 0xe6b6c017e5439b84e4ee52bee3e7eb29e3db6be9e0197569dffc3c88dff6d8e6dfae7212df7e4a35df632782df3041e7deea97d0dd999779dd924453dd2676c2dba8f6f6d9997548d8bf007fd7575791d64c5e49d4f48d21d4a1fb70d4555e61d3dcceafd395ba5ad2e7ae7fd220727dd1bae1c4d134612bcfe6e6c3cf7e006acee4c0d7cdfdc547cd6a2309cd1adb1fcc498e70cb9ed109cb510693cb4a5d35ca6f605dca247a61c954b4f9c8056c20c74fc98cc749d4ecc712a95cc50d2899c4c3a943c4852277c397ce49c25b793ec2054b3fc1c7c6d9c0b1d38bbcb08eaabca76cc7bc61b383b9b6b765b8a6039ab6b9fdb8b655f301b55cf615b4e46663
  | 8, 5 => 0xff11ddb5fea82cddfe1aa226fcfd74c7fc1715cdfbd7cab9faea3f8cfa3b72c5f9eda84ff891dd94f855826cf8213c27f7c4f1aef7705476f5d284e5f4e5aef1f412b20ef39a63bcf28e22a6f2301733f19e7e90f1551f9cee43f5cfec628b55eb6e52dfe9b0e5b2e6c9add1
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eb34acaf8aa83b7fa904481bd7be7163e4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e0a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccccccccccccccccccffffffffffff00000000000000000000ffffffff00000000ffffffff00000000ffcc0000ffcc0000ffcc0000ffcc0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffccccffffcccc0000000000000000
  | 0, 1 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff0000ffeeffee00000000ffeeffee00000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 2 => 0xffff0000ffff00000000ffff0000ffffffff0000ffff0000ff00000000000000ff00ff0000ff00ffff00ff0000ff00ffffffffffffffffff0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000cccccccccccccccc0000000000000000ffccccccffccccccff000000ff000000ffff0000ffff00000000000000000000
  | 0, 3 => 0xfffaf0f0f0f0f0f0fffaf0f0f0f0f0f00000ffffffff00000000ffffffff0000ffeeffee00000000ff00ff0000000000ffaaffff00000000ffaaffff00000000ffaaffaa00000000ffaaffaa0000000000000000ffffffffffffffff000000000000ffff0000ffff0000ffff0000fffffff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 0, 4 => 0xffeeffeeff00ff00ffeeffeeff00ff00ff00ff0000000000ff00ff0000000000ff00ff00ff00ff0000ff00ff00ff00ffaaaaffff00000000ffffffff00000000ffff00000000ffffffff00000000ffffcccccccccccc0000cccccccccccc0000ccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000
  | 0, 5 => 0xffff0000ffffffff0000ffff0000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffffeeccccccccccccffeeccccccccccccffffffff00000000ff00ff0000000000ffff0000ffff0000ff000000ff000000ff00ff00ff00ff00000000000000000000110011ffffffff00110011ffffffff
  | 0, 6 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa33333333333333333333333333333333cccccccccccccccccccccccc00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffffffff00000000eeeeeeee00000000eeeeeeee00000000aaaaffff00000000aaaaffff0000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffeeffeeffeeffeeff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff0000000000ffffffff00000000ffffffff000000000000ffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaaffff00ee00ee00ee00ee00ee00ee00ee00eeaaaa0000aaaa0000ffff0000ffff0000ffffeeeeffffeeee0000000000000000
  | 0, 8 => 0xffeeffeeccccccccffeeffeeccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaaccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88ccccccccccccccccffffffffcccccccc33333333333333330000000000000000aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000
  | 0, 9 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffeeff00ffeeff00ffeeff00ffeeff00ffaaffaaffaaffaa0000000000000000ffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaffffffff00000000ffaaffaa00000000
  | 0, 10 => 0xffffffff00000000ffffff000000000000000000ffffffffffffffffffffffffffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000ffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaffaaaaaaffaaaaaaffaaaaaaffaa00550055005500550055005500550055
  | 0, 11 => 0xaaaaaaaaffffffffffffffffffffffffffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffff0000ffffffffffff0000ffaaffaaffffffffffaaffaaffffffff0000333300003333fffffffffffffffff0f0f0f0f0f0f0f0fffff0f0fffff0f0
  | 0, 12 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffcccccccccccccccccc00cc00cc00cc00ffffffffffffffffffff0000ffff0000ffeeffeeeeeeeeeeffeeffeeeeeeeeeeffffffffff00ff00ffffffffff00ff00aaaaaaaa00000000ffffffff00000000ffffffffffffffffff000000ff000000
  | 0, 13 => 0x550055005500555555555555555555eeee0000eeee0000eeee0000eeee000000333333003333330033333300333333ccddccddccddccddccddccddccddccddaaaaffffffffffffaaaaffffffffffffffeeeeeeffeeeeeeffeeeeeeffeeeeeeffccccccffccccccffccccccffccccccffeeffeeffeeffeeffeeffeeffeeffee
  | 0, 14 => 0x550055ffffffff00550055ffffffffaaaaffffaaaaffff0000000000000000ff00ff00ff00ffffff00ff00ff00ffffeeeeeeeeeeeeeeeeffffffffffffffffffccffccffccffcc0000000000000000ffccffccffccffccffccffccffccffccffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff
  | 0, 15 => 0x11111111111111111111111111111111ffeeffeeffeeffeeaaaaaaaaaaaaaaaaffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffaa0000ffaa00000000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 0 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000ffffffffffffffffff00ff000000000000555555005555550055555500555555ffeeffeeffeeffeeeeeeeeeeeeeeeeee
  | 1, 1 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000ffffccccffffccccffffccccffffcccc00110011001100110011001100110011ffffffff00000000ffccffcc00000000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffffaaffffffaaffffffaaffffffaa
  | 1, 2 => 0x111111111111111100000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 1, 3 => 0xffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300333333333333333333330000333300000000000000000000ffffccccffffccccffffff00ffffff000000000000000000cccccccccccccccccccc0000cccc0000ffaaffaa000000000000000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 4 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00000000ffff000000000000ffffffccffffffcc0000000000000000ffaa0000ffaa0000aaaa0000aaaa0000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffee0000ffee0000ffee0000ffee0000
  | 1, 5 => 0x550000005500000055000000550000005500550055005500000000000000000055ffff0055ffff0055ffff0055ffff0000ffff0000ffff0000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ff
  | 1, 6 => 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff00ffeeffeeffeeffee0000000000000000aaaa0000ffff0000aaaa0000ffff0000cccccccccccccccccc88cc88cc88cc88aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 1, 7 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000eeeeffffeeeeffffeeeeffffeeeeffffaaaaffffaaaaaaaaaaaaffffaaaaaaaa0055005500550055ffffffffffffffffffffffffffff0000ffff0000ffff0000
  | 1, 8 => 0xffffffff00000000ffffffff00ff00ff11110000111100001111000011110000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffffccccccccccccffffccccccccccccffffffffffffffffffaaffaaffaaffaafffcf0f0fffcf0f0fffcf0f0fffcf0f0ffeeffeeffeeffeeccccccccccccccccccccccccccccccccffccffccffccffcc
  | 1, 9 => 0xff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000eeeeeeeeffffffffeeeeeeeeffffffff00550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00cccccccccccccccc0000cccc0000ccccffaa0000aaaa0000ffaa0000aaaa0000
  | 1, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff0055005555555555005500555555555511111111000000001111111100000000ffeeccccffeeccccffeeccccffeeccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 1, 11 => 0xff00ff00ff000000ff00ff00ff0000ffaaaaaa00000000ffaaaaaa00000000ffffffffffffff000000000000000000aaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccffff0000ffff0000ffffffffffffffffffffffccccccffcccccc0000000000000000ffff0000ffff0000ffcc0000ffcc0000
  | 1, 12 => 0xffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffaa0000ffaa000033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00
  | 1, 13 => 0xffffffffffffffff0000333300003333ffaaaaaaffaaaaaa0000000000000000ffffffffffffcccc0000000000000000cccccccccccc000000000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000ffaaffaaffaaffaaffaa0000ffaa00000000ffffffffffff0000ffffffffffff
  | 1, 14 => 0xffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaffffaa000000000000ffaa000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffaaffaacc88cc88ffaaffaacc88cc8800000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000
  | 1, 15 => 0xff00ff0000000000ff00ff0000000000003333000033330000333300003333ccccccccffffffffccccccccffffffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc
  | 2, 0 => 0xffffff00ffff0000ffffff00ffff000000000000333333330000000033333333ffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccffffffffccccccccffffffffccccccccffffffccffffffccffffffccffffffccffff0000ffff0000cccc0000cccc0000
  | 2, 1 => 0xffffffffffffccccffffffffffffcccc00000000000000003333333333333333ffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccffffffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffccffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000
  | 2, 2 => 0xffffcccc00000000ffffcccc00000000ffffffffffffffffccccccccccccccccffccffcc00000000ffccffcc00000000ffffffff00000000cccccccc00000000ffffffffff00ff00ffffffff000000000033003300330033003300330033003300ff000000ff000000ff000000ff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 2, 3 => 0xffffff00ff00ff00ffffff00ff00ff00ffffffffeeeeeeeeffffffffeeeeeeeeffff0000000000000000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffffffffffffffffffccccffffcccc
  | 2, 4 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffffffffcccccccc0000000000000000ffccffccccccccccffccffccccccccccffffffffffffffffeeeeeeeeeeeeeeeeffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x18080e010f05181c030e8080e1460e00c04070c85181c1b018080e0660d03806020380581a030101c321460286006010804980a030101c021760280c2c020084981c150101c021460284c06020804980a030880802106078381a030101d8180b0101c020a60482004070081980a040180802006
  | 6, 0, 1 => 0x703404071805180a2f018080e016028b804070085181c030101c022d6028385803010518562a0101c022960700c04071405181c27130080e1460707006020385180a0e0101c022561203806020385181c0d018080e1461180c04070085181c1b0180844146108141c030108180a0e0f80c0e146
  | 7, 0, 0 => 0x280868071806428e0e0d80c04071e851c78050700c040700b83c0a0e018080e3b7028380407180e828e0f0283872030101dc0a0e0180868071c38141c37018086c1471083c0a0e0180868e0e018ac04010a049c0a030101c02190338141c021a804601470280c54021a01c28e330600c040700829c0a03010c80e190a38141c030101c62147
  | 7, 0, 1 => 0x1083c0a030100432e0f02838300303805c1c492400c04070a38141c47018080e147028388c030105024e050180876190a049c0a0e018088a010a38141c030101c88147218141c030100428e05040080e010c851c0a030100432142138141c02038c0282070700c0407208f428e050700c040120051c0a0e1f80c04070a38147c020380432297
  | 7, 0, 2 => 0x2a03806020380428e050700c040129849c1e050700c043500b80c04071d8647a1470283806020081824e05018080e520c851c0a030101ca2190a383c0a0e058080e0170283806021b14028e0527938043403851c0a13018080e140838141c3e018080e4c7028389a030101c28e05018080e190a131c0a0e018080e0125b884940f0283806027
  | 7, 0, 3 => 0x700c0407008f40ce5902838060203805c660e018086a01053814b00e0181c021470280c54020085024e570700c040700851c1e050700c040710383806021901c7a1470781406021a01c32e0f028386e030101dc660e058080e010538141c0801004281272b0cc1c030101c02e05070f8040114849c1c46018080e3d0a3814aa030101c02107
  | 7, 0, 4 => 0x700c04011e85084e050100460190a049c1c3e0101c023d14b8380434038c07a1470280c2c020380428e5f02838060203851c0a0e2f00c04070a38cc1c03010046c0a72e8141c030101c28e05018080e010c801c660e2480c04070538141c0301050981272e0141c030101c28e052480c04190a049cb609018080e01033838b4030101c7a147
  | 7, 0, 5 => 0x310384c021a01c28e21078380602008f5c1e050700c04072838141c4901808201270700c4c021901c28e0f029841c030101dc062a0101c023d0a39281e05018080e1970280c04220086428e0501980040700841c660e0101c02300538141c0301148281272d82410020380428e0e0d80c04070a029c1c080101c023d0a381426030101c32147
  | 7, 0, 6 => 0x2838d4690180828e05320080e0118041c0407008c0323d0a38149e4e0100428127029a006020386428e0f0299c1c0301005c0a0e0100460100938141803010d00e1470283804070099852e0507124060232851c1c030101c7a14263814c803010046c1070299092030101c20e050718c060203851c0602008d8323d0a39240602038647a147
  | 7, 0, 7 => 0x279380407008f428e0f0280c04010c849c1e0e0180868071eb80c562a0101c021470283826030105024e05071c4060203851c0a0e0184404010a38141c03011c002147028380602039bc28e62130080e010c851c0a03011b80e190a38387c2b0101c02297028380602009b428e050700c046c03851c0a0e018080e6b0a38141c023280460147
  | 7, 0, 8 => 0x700802301e85024e050700c04070a1edcc40e0d80c04070a39e8060203804f21470700c0407008f400e050700c04073c051c0a0e018080e770a38389203010f4281270700c56020380428e050700c04070a1d9c0a0e3a8080e010a39d01e050700c040772503c0a0e0180824e05070f80407009cdc0a180181c02140838141c720180802007
  | 7, 0, 9 => 0x283816021a01c28e050700c048003851cc40e1300802140938141c080101c020670283804073f8c028e2102838040118051c0a0e018080e7e0a383c0a0e01808ca0173e80c0407009f028e4a078380602038f5cb6090180844010a38380602110047a1470283830031a01c28e0f018080e010c8f5c1c13018080e3d0a38840a0e2480c04147
  | 7, 0, 10 => 0x282c04070086428e0f02a1c1c030101dc1c03011b80e3d0a38141c030101d0c14702838060203a1428e054200c040700851c0a0e248086c300a3a0c1c030101c020a7028f854020380452e0507168060203851c0a0e018080e01033814300303804321470283806820100424e0e3400c04071e851c0a0e018080e810a381418030100428127
  | 7, 0, 11 => 0x2838060203a2c28e05018080e190a081c1c8a018080e010a39280a0e018086c147028dc06020386428e0f028380602039fdc420f02838060200b8141c89018080e14702a2026030101c28e05018a8040700851c0a4f0980c04070a38141c03010ec281270280c04350086428e0f0700c04011e849c18030101c023d0a381412030100420127
  | 7, 0, 12 => 0x700c040700a5014e050700c042200819c1c03010047a930a383c0a0e2480c04367028380602490d828e054880c040700851c0a0e1380c04070a38141c030124002147028381a030101c28e05478080e0147051c1c030101c763d0a39d042050700c04147028391a030101c28e050706006010a049c0a8c0200c04010a39280a0e0101c60147
  | 7, 0, 13 => 0x2a701c030101c02e050700c04014d849c0a0e0400844010a383c86050700c040170283892030126828e0e0c00c0e011e851c0a030101ca0190a38141c030101c2899702838060203a6028e0f0283804011b0c1c1e050712404071838141c030101c289770280c040700a5828e050700c04074a851c0a0e018080e101038141c0b0100428127
  | 7, 0, 14 => 0x70dc0602038f428e050600c040700829cb6090180802360a396c1249018080e1470283940030101c28e0e01a08040700829c1e05071a4060200b83806021a8047a147071a01a030101c28e050700c04070a27dc0a0e01808029e0a38cc1c03010d00e0a70702c0407008f428e0507009340118051c0a0e01808029d0a38141c370180828127
  | 7, 0, 15 => 0x283806a70380428e050700d4c0700851c0aa5018080e010838141c030114028127078141c030101d24e05071a8060203851c1c03011486c3d0a396c120203804601471980c04070086414e050700c040700a91c0a0e018080ea30a38380602038f42820707034e4030101c28ea202a84060203805c0a6401808680708380c0434038647a147
  | 7, 1, 0 => 0x700c0407280f428e0e2480c560203851cba0f02838060203b814060232804321470283006020380428e0f2e0141c030101dc0a0e0d8080e300a383c0a0e01809340170280c04010c84024e5b0706c060203851c1c2b0101c021414b83c0a580700c0e017028383603010d828ea90706c060203851c0aa8018080e010a38380407290c07a147
  | 7, 1, 1 => 0x280c04075806428e050711806021b051c1c72158080e010a38141c030101d5e147108141c03010d028e0e058080e010a029c1e5b0480c040700b81406021d8d832147028380602038515ce330700c040105049c0a0e018080ead0a3838560203804601470280c040700ab028e050700d560700851c0aaa018080e010a3838062b010046c147
  | 7, 1, 2 => 0x2ad89c020380428e050700c04011b019c0a0e2480c04070338141c030101c28b57000381a030101c28c0f0283836030101dc1c030101d683d0a3814c80301004201270180802191e85024e053200c049a00841c0a0e2480c04b30a383c1c030101ca43d70700c0407590f428e050101c76300c851c1c030101c02b10a38141c39018080e147
  | 7, 1, 3 => 0x7838062b0101c02e0e130080e010a2f1c0a03012ec0e190a3814060203ae8321470700c04011e84024e0e06924060203851c0a0e1f008023614b814064e0100420127028380407008c00ceb902838060203851c424a0283806020a38140602039fc3214702ae006020380420e210280c04010c851c0a0e010c80e300a383806b7038047a147
  | 7, 1, 4 => 0x283986030101c98e052480c04360c851c420f0283892030138141cc20181c021470283804011805084e050700c04c103851c0a030101c62190a3814062a010046c1470700c0465008f428e052480c540203851c1e0507300060200b8149c02038057e1470700c040700af97ae64018080e011e841c0a0e0400802360a38141c490180828427
  | 7, 1, 5 => 0x280c04010cb2428e0507320060203851d8e0e018080e010a38141c03011486c1470283804071805098e050700c040763051c0a0e3480c04340a381404011b0c032147078141cc5018080ee05248080e300c851c1e0507118060203b8841e050700802307078140602038ec32e056203806021a051c0a0e018086c1426381454020380460147
  | 7, 1, 6 => 0x2839a4030101c28e0e018080ed11e851c1e050700868071838141c030101da0147029841c030101c28e4a0280c04070c851c0a0e678080e010a3814d20301004321470293c9c02008d828e0e018ac046500851c1c030101c7a1467383806026681c7a147078141c03010c80ee05070080e5218051c0a0e018080ecc0a3b2c0a0e650080e017
  | 7, 1, 7 => 0x781492030101c32e050704c06021b051c0a030101d24190a38141c030101daa1470283942030100424e050712404300a049c0a670700c04010a383c0a03150080e0170283892030101c00e050180802530c849c1e0507020040700b8141cd4018080e14702838060203b4c28e0f02838060200909c1c030101cfe3d0a38841c03010047a147
  | 7, 1, 8 => 0x2838060203ac828e050480c040700819c940f0283804071838389203010d87a147028380422008c028e0f028080e0118065c0a0e0180802146cb815b0030101c02147028382602038c028e050700dae0700851c1e050700c04072639281e050700c0436702838060203b5828e0507124060211051c0a0e0101c023000383c0a03010046c197
  | 7, 1, 9 => 0x2839bc030101c28e050602c040700851ce8050700c04070a38141c030101d68147250141c030105024e050700c040700b75c1c02008d8603d0a396c1203010d00e147071240407180f428eda02990060203805ce821078141c03013b700a0e018080e1470283806026d80428e050180934010c851db4050700c040109383c0a0e018080e527
  | 7, 1, 10 => 0x78141c490180824e050700c040771851c0a0c0180802360a38141849018080e1470283806024905024e0524b88060203851c0a0e0180802e10a38141c0301268021070280c54023280428e0e70098040700851cc40e1300802360a38141c0203805be147078149e4e0101c02e050600c043500851c0a0e1f008ca0114b8141c680101c60147
  | 7, 1, 11 => 0x2839d2030101c28e5b018080e0174051c0a0e7380c04070a3814060203805cc107078141c030108802e0e018ac043403851c1c260101c02e50a383c0a0e0980c04077018080e520c8f428e05018080e0172051c1e0507008023009381418020380460147250380602038f428e0e3480c04011e851d0609018080e010a38141c023701c60147
  | 7, 1, 12 => 0x2a1c1c030101c28e050700c04070a3b9c0a030101c32143b383c1c0203804603d702838060203ac028e0f02838d0030101dc0a0e018080e0176b8141c03010040cec70283806021d8d828e05018080e0175851c0a0e0101c02ea0a3814e2030101c32147078380602008d87ae0f071240602038f5c1c030101d243d0a381436030101c32147
  | 7, 1, 13 => 0x283806021a01c0ce050700c040768851c1c03011487a140938141c0b010d402147028383003008d828e0e018080e0178851c1e6207098040700b83c0a0e01808dc077780141c030101c02e050700c040700bbdcb6090180802140938141c030101c28ce70283806026681c28e0e0180934011e851c062b0101c02190a38141c02038ec60147
  | 7, 1, 14 => 0x28387c021a01c52e050700c04bb03851df6fa0700c040700b8141c030101df21470700c04f8008f428e050700c04075d051c12030101c02f70a38141c1b0180828127028381602008d828e052300c04070c851c0a0e018080ef60a38141cf5018080e147073d0040700bcc28e05073c8060203851c42050700c04010a383c0a0c018080e017
  | 7, 1, 15 => 0x283810021a01c28e050712406021a851c1c0d0180868070a3814060203804a6fc7
  | 8, 0, 0 => 0x2c041c030101c02148108141c030101c0214802838060203805cc148071c80602038047a1480280c040700864f814802838060203c00021480700c0407008c07a14802838060203805fe14802838062b0101c02148000141c02008d860147000141c490101c60147310380602038047a148000141c49018086c14702838060203805fc1480283806027e81c02148028380602038057c148
  | 8, 0, 1 => 0x28387c0203804282980003c0a0e01808023670003c0a0e2480c04077000141c030101d2414702838060203804a6148810141c020380460148028380602038042806802838120203804601480283806020380428738810141c49018080e148078cc0a0e018080e0182d83812030101c02148001280a0e018080e147028381203010046c148000141c690180802147028381249018080e148
  | 8, 0, 2 => 0x5103c0a0e018080e018028380602038060c148418141c030101c021482d8140602038043214802b101c030101c0214802a3c06020380432148028387c0203804601480283806028281c0214807815f40e018080e018028387c03010046c14802838923e018080e1481083c0a0e0180802148820141c030101c021480003c0a0e0101c023070283806028181c021482d8141c03010d00e148
  | 8, 0, 3 => 0x700c0407008f4f2148000380602039487a147078141ca1018080e018078141c03010d00e148028380407008c02810802a301c0203804601480016c12030101c0214707c080a0e018080e01802838e43e0101c02148028380602008d8281080283892030101c281087d8141c030101c02148028380602038ec3214802a301c49018080e148078141c09018080e01802838d2030101c02148
  | 8, 0, 4 => 0x283892030101c3214802838aa030101c02148850141c030101c0214800038062b0101c0214702838062a0101c02148028380602038052814802838921b018080e1482503c0a0e018080e1480283a12030101c02148078141c3e018080e018028380602038042908807814060203804321482d8141c03010042812802c1c1c030101c021480283806020380428008000141c1b018080e147
  | 8, 0, 5 => 0x280c050c03804321480283806820101c02148858141c030101c02148198141c03010d00e148000141c46018080e147028380407008c07a148000140602038ec321472d8380602038047a148028380407008c032148658141c030101c02148078141c030101c02108028380602008d87a1480283892030101c7a14802838060203805ee14807815180e018080e018028380602008d832148
  | 8, 0, 6 => 0x282406020380428108000141c3e0101c02297000141c021a01c60147029901c03010046c148029901c49018080e14819814060203804321480283a1a030101c021480283806020380428bc80283806600101c02148028380626010046c148000141c030101c020670293c1c4e0101c02148028387c030119402148310141c260101c02148000141c03010c80e147078141c030100428128
  | 8, 0, 7 => 0x1492030101c32147078141c030101c023d8000841e050700c04017878141c030101c021482b0141c030101c02148028396c030101c0214802838e4260101c0214800014062a0101c02147078141c030101c02198029901c020380460148078380602038047a148028380602038061c14802838060203804f8148028380407008c1fe148000141c080101c02147000141c030100428427
  | 8, 0, 8 => 0x198141c0301004281280283892030101c284c80280c0407008651c148028380602008d8280a80283892030101c280a80283806020380622148000141c030101ca4147028380602038057e1480700c0407008f428bd802c401c03010d00e148028381203010d00e148000140407008c032147000141c030101c284c702838d072018080e14802838064e010046c148000140602008d832147
  | 8, 0, 9 => 0x198380602038047a14802838060203804289b8000141c4901808281272d8141c080101c0214807814c80e018080e01881014060203804321480283818030101c021480282406020380432148000149e4e0101c021470003c0a0e0180868077078141c03130080e018898141c030101c02148028380407008c0280a802838060203806241482d8141c030101c0206802838060203804f2148
  | 8, 0, 10 => 0x293c1c020380460148001281e050700c040770283a2a030101c02148078141c03270080e018028391e030101c021480003c0a030101c0219702a201c49018080e1481083c0a0e018080e018000141c13018080e1470293c1c03010046c1480293c1c49018080e148000141c02008c02812702838060203c500214802838060203805d0148028387c03010d00e148000141c030101c02007
  | 8, 0, 11 => 0x310141c03010046c148310141c49018080e1480283812030100428128000380407008c07a147028f806020380432148000141c68018080e147078141c030101c020a802838051603804601480283806021a01c28108028380602008d828298028389213018080e148000380602008d87a14702c5c1c030101c021480003892030101c7a147073d00602038047a148028389203014580e148
  | 8, 0, 12 => 0x28380407008c02908802c641c030101c0214802838060203805ca148070240602038047a1480003c0a0e01808021270001418030101c02147028380602008d8601480280c0407008642810802a3006020380432148001881c260101c02147000141c03011b80e147310141c02038046014802838d049018080e148078141c03650080e01802839c0030101c0214802c601c030101c02148
  | 8, 0, 13 => 0x283806021a01c7a1480003c1c030101c023d70283a38030101c021480283806020380428bd819838060203804280a8078141c03014580e0180283806021a01c321487d83c0a0e018080e018028387c0301004281288d8141c030101c0214802838e40203804601482d8141c030108802148078149e0e018080e0180283806028d01c0214802838e449018080e148810380602038047a148
  | 8, 0, 14 => 0x2838060203804291d83e81406020380432148028380626010d00e148078141c030101c023080280c0407008647a148000141c180181c021470283806028601c0214802a301c7201808021480299006020380428108070f80602038047a1480283806020085020128079880a0e018080e018198141c030101c020a80280c04070086428fc8000141c030101c76147078141c030101c02298
  | 8, 0, 15 => 0x141c37018080e1473d0380602038047a1480280c4c020380432148070f8062b0101c0214802c7c1c030101c021488f0141c03010d00e14802839e8030101c021486583c0a0e018080e018028394a030101c02148029901c03010d00e148078141c72018080e01802838060203804cc1480700c0407008f428108000141c0b0101c02147460380602038047a1480280c9c020380428108
  | 8, 1, 0 => 0x900141c030101c02148000141c030101ca01470700c0407008f5e6148029901c030101c02108510141c030101c021480700c0407008647a1480280c9c0203804321480283806021a01c280a802be81c030101c02148028380407008c222148028380602008f42812802990060203804321480283806020086428128000141c030101c2820702838064e010d00e1480001406021a01c32147
  | 8, 1, 1 => 0x700c04fd038047a1480700c040700af87a1480293c1c03010d00e148028380602910d00e148029901c0301004281282d8141c03010046c1482d8141c49018080e1480283892030101ca0148029901c0301268021480283942030101c02148548141c49018080e1480280c040700864280a802c841c030101c021480280c04070094c321480283806260100428128028398649018080e148
  | 8, 1, 2 => 0x283806020085014128310141c03010d00e1480293c06020380432148320380602038047a148000cc1c030101c020a71981418030101c021480283806021a01c2829802838064e010042812800014060200864281270003806021a01c7a1476d0141c030101c021480700c4c02038047a148028380602038041410802ae01c030101c02148028f8062a0101c021482d8141c020380460148
  | 8, 1, 3 => 0x700c0407008f4280a80796c0a0e018080e01831014060203804321480283806020380429248078141c0203804601480283806021a01c60148078141c03010046c1480280c04070086428298078141c49018080e14800014c8030101c021070700c9c02038047a1480283a46030101c021480000c0407008647a14702838d003010d00e148000141c0301004201270280c05160380432148
  | 8, 1, 4 => 0x2d81412030101c02148000840a0e0180802147278380602038047a14802c941c030101c02148198141c03010d4021480700c4c0203804280a80283806020085052128000380602008f428127198141c0b0101c0214802a301c030101c02008029c8060203804321480283806020380428fc80293c1c0301004281280280c0407008c0321480283808030101c02148029e81c030101c02148
  | 8, 1, 5 => 0x28380602008c0281280700c0407008f428298198141c020380460148930141c030101c02148028380602039487a1480700c0516038047a1483e8141c030101c02148198141c03010046c148198141c49018080e148310141c030100428128000141c030101cfe147
  | 9, 0, 0 => 0x78141c030101c021482d8141c030101c0214802838e4030101c021480283806020380460148310141c030101c021480283806020380428298000380602038047a1470283806028b01c021480293c1c030101c02148000141c03010042812702838060203804280a802838064e0101c021480001406020380432147029901c030101c02148000141c03010d00e1470283806260101c02148
  | 9, 0, 1 => 0x28380602038047a1480283806020380432148028380602038042810802a301c030101c02148028387c030101c021480003c0a0e018080e017810141c030101c021480283812030101c02148000141c020380460147000141c03010046c147000141c49018080e147198141c030101c02148
  | 10, 0, 0 => 0x141c030101c02147
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0x3c3cf3fc3c7e1e7e1e19e7fffffe000000000000000000003ffff80000000ffffffff8000000000000000000787800003ffff300fc0003fff0000007fe01fffe07801f801fe07e1fe0000fcff00f3c38e378cccb2ccccdc6656666555e0003ff879e7800000000000000
  | 0, 1 => 0x3fffffffffffffff8000fe000001fffc0000fffffc03fe300000000fcfdfffd8000001e0003f8000007fff000000000000fc0003fff0000007fe000000007ffff00000000000000000000003c00000000000fffe000000000001f80000000000000ffc03fffc00
  | 0, 2 => 0xf0001fc0000000007fffe000007f8000fe0000000000000000000003f007f0003ff0001ff8000007e1ffffffffffff80000000000000000001e000000333300001ffff500000001e1e79e000000000000000000000f0f3cf000000007fff801e0003f800000000000000000000
  | 0, 3 => 0x3f003fc0fc3ff3001f9fe01e787ffffe0000000003fffffffffc03fe3000000000001ff8000000001fffc00000006666ffffc0000000ff8c000000033337ff9400000000000ffffffffffffffff00000003fff80ffffff0001ffff800001e007e007f81f87f80003f3ffffcf
  | 0, 4 => 0xff8c03fff003f3f7fff7fffe0787e00000000000003ff0000000003f0000fffc00fffe007f80007e01fffc00000007fffffffc000000f000003fffffffff800000000078000000000001e1e3f0f3f0f0cc0000000f0f3cfffffffffffffffe1c71bc7e7df7800000000000000
  | 0, 5 => 0xfffe03fffffffff80001fffff8001ff000007fe000000ffffff003ffff80000000000000007fffffe0000007879e7fe7efc3cfc3c33cffffe000000000007fe0000000078000fe00000000000000ffff0003f0000fffc00000000000000001e00e7fffffff818100013ffffff
  | 0, 6 => 0xff8de3332cb33337ff959999557fffffe1e18601e1c0f0c0f0f30c000000f0f3cff0f1f87980000001c71bc7e7df7fe7eff3eff3f3beffffffffffffffffffffe000000071c600000001f9fbfcfb00000003fff80000000cccdffff8000001e07fff8001ffffff003fc0003f0
  | 0, 7 => 0xff8de3ffffbc0007fe01fffe07ffffffffffffe0003ff00ffff03c00007fffffff000000007fffffe0000007ffffffffffffffffffff0ffffe3ffffff3337ffff999957801c6f00007dff9f800fb0000ec0000078000000fffe00007ffffe1fc71bffe7df7800000000000000
  | 0, 8 => 0xff8c03c3cf3ff3f7fff7e1e19e071c6f1999659999b8ccaffffaa8000000f0f3cff0f1f879ffffffe1ff1bc7fff966060fc30bc3c22c0000003c3cf3fffffffffe1e19e7fffffe1e186000000000000000038e378ffff2ccccdc6657fffd5fffffff800000078703c303c3cc0
  | 0, 9 => 0xffc01fffff003fffffe01ffffff800000000000000000000ffff0003f0078fffc00fcfdff807ffff7e1ff1bc7fff96000000000000000ffffffffffffc00000000000007871c6f1999659ffffffffffffffc3fe378ffff2ccccdffe57fffd5fffffc00000006666fff28000000
  | 0, 10 => 0xffffe00000003fffffe0000000000000ffffffffffffffffffffffffffffffffffffffe00000000001ff80000000007ffffffcc000000ffffffffffffc0007fffe000007871c6ffffffff999b8ccaffffffc3fe378ffff2ccccdffe5666655fe00e438000699999000d4000150
  | 0, 11 => 0xe38dffffffffffffffffffffff871c6f1999659f9fb8ccaffffee83fe378ffff2cffffffffffffffe1c71bc6665967ffffffff3332aaffffffc000003fffffffffffff807fc6ffffffff999bffcaffffffc3fff800f0c30ffffffffffffffe007e007f81f87fff003f3ffffff
  | 0, 12 => 0x3c3cf3fffffe1e7fffffe0000000000001fffc00ff0000fc0000000f0f3cf0001f8007878019ffffffffffffffff00003fffff00ff8de3f3efbff3f7fff7f9f9df7ffff01fff801ffffffffffff03c38e300000000ffffffff8000001ffffffffffff800000003fffc00
  | 0, 13 => 0xf00721c00034cccc8e66a6666aa80000f0000001f9f80000fcfcec3ffffff0f0c300f0e07860000187e00e43f879eff9f9fc3dfc3c37c0ffffffffffff3337ffffffffff871c6f1f9f7dff9fbfcfbffffef8000000f0f3cff0f1f879ffffe781ff1bc7ffff7fe7efffefffffbf
  | 0, 14 => 0xf0073fffffffcccc8006bffffff87ffff1fffffe0000000000000003f0000ffffff0001ff807fff81e1c71bc7e7df7fffffffffffffff0fc0003ffff3c0000000000000007e0001ffff9fe1e3fff3ffffcfc3ffff8ffffffcccdffffffffd5e0000007879e7f878fffffc3c33f
  | 0, 15 => 0xf1c721c0c10400c08060806062087fc6f1ffffdf999b8ccaccccaabffff80ffffffffffffff800001e1fffc00000000000ffffc00000000001e00000000000000000000078000fffffffffffc0000ffffffc00007f000000000000007ffffe01c71bc6665967fffe33ff3333fa
  | 1, 0 => 0xe38de3332cb3ffff1995fffffd07fc600000001999b8cca000000038e37fcfcf3ccccdc66567e7dd7e0003f8000007fff00003c3c330ffffffc000003fffffffe0000007fffffffffffe0003ff000000003c71c873334d33332399a80002aa1ff1bc7ffff7fe7eff3eff3f3be
  | 1, 1 => 0xfffe03fffffc0007fffffffe0787e0001fff8000003ff00000003c3fe378000000cccdffe57fffd41e0003ff879e7fffffc3cffffffcf00721c0000400c0800080000207ffff00000001e1e3fff300000003fe378cccb2cfcfdfffde666555fff1bfffff967ffffff2bffffff
  | 1, 2 => 0xf1c721c0c10400000000000000007fff01fffffe0003ff00000003c38e378cccb2ccccdffffe66655e000000000000000000003ffffff0000003c3cf3c00000001e1e19e07fc6f1fffe59999b8ccaccccaabc0007f000000fffe00007fff8000000007879e7fffffc3ffc3c3fc
  | 1, 3 => 0xff8de3332cb0000000000000007fffffe1e186000000f000f0f00fffffff0f0c300f0e000007879800000000000007ffffc3cffffffcffc01fffff000000000000000000000001e1e79fe1e00000f0f0cc03fe3000000000000000000000001c7ffc6665ffe666e33ff3332aa
  | 1, 4 => 0x3f003fc0fc3fff801fffe01ff801ff01fe07fffe0000ffff00f3fffff80000000fffe00000000001ff803fffffe780000000000000000001e00000033330000199995078000fe000001ffffffffffffffc000000000000fffe00007ffffe000003c0000007e7e00003ffffb0
  | 1, 5 => 0xf00001c000000ccc800000000a8780390e0001a6000000000000003ffff87ffffff3333ffff80002be1fffc07fffff8000fffffffffff003f003fffffffc0001f9fe01e7f8000fe000001fffc0000ffffffffffff8ffff2cffffffffffffd5fe0003f8000007fff003fffffff0
  | 1, 6 => 0x3f003ffffc3fc0001f9ffffe7ffe00fffff8000003ff00ffff03c3fe378ffffef00000000000000000003f800000666600003fffff00000003c3cf3f0307e185e1e116071c6ff999659999b8ccafffffe800007fffffff000000007fff81e1ffffc7fffffe666e332b3332aa
  | 1, 7 => 0x3fe00000ffc000001fe0000007fffffffffffe00000000ffffffc00007fffffff000000000000001ffffc07ffe000000000000000000ffffe3fffffff3f7fffff9f9df87ffff1999659999bffffccccaabc01c870000d3fffffffffffffffffffff8000007fff00003fffff0
  | 1, 8 => 0xffffe00000003fffffffe0001f8780000e00000006040000030310038e378cccb2ccccdffe57fffd5fe000007879e7fffffc3cfc3c33cfffffffffffff3337ff95ffff57801f801fe07e1ffe000fcffffffc3fe378ffffeff0f1f879f8786780000007879e7f878fffcfffff3f
  | 1, 9 => 0xfc0003fff0000007fe01ffffff871c6fffffffe00000000000000038e37ffffffffcfdfe7dfffffffe00e400000001999000d40000000fc0003fff003ffffffffffffff80000000000000003ff00ffff03c000000f0f3cf0001f879800001800003c0000006666000033332a0
  | 1, 10 => 0x3f003fc0fc3fc0001f9fffffff80390e6669a6666400353333557c71c8000000003020182000000000003c7879e7fe7efc3cfffffbc0e38de3ffffff3337199599995787fc6f1fffe59999bffca000000038e37fffffffcccdc66566665541c71bc66659667e7e3f3b3f3eeb
  | 1, 11 => 0xf03fffc000003fff801fe0001f8071c600000001999b8cca0000003fffffffffc000000000000000001ffffc7ffffffffffffffffffff0000003ffffffc3c7e1e7e1e19f87fff01ffffffffffffffffffffc000000f0f3cf000000000000001e0003f800000787800003ffff30
  | 1, 12 => 0x1e3c3cc333337e185ffff5600000000000000003ffff000003c00007f0003ff0000000000007e01fffc07fffffffffffffc0003ff0e38de3332cb333371995fffffff8000fe00000199980000ffffa83ffffff0f0c300f0e07860000001ffffc07ffe000000ffc03fffc0f
  | 1, 13 => 0xffffffffffffc00001e18000001871c6f1999658000000000000003fffffff0f3cf0000000000000000000000000000000000000000000fffe03fffffc0007fffe000000781fffe0007fffffc00ff00000003fe378ffff2ccccc00007fffd401fffffffffff8000fffffffffff
  | 1, 14 => 0x3fffffc00000000000007871c6ff9997ff999b8ccaccccfe8000000000000cccc000000000001f803fffffff8000ffc03ffffff0000003fff00000000001fffe0787fc601e1e619999bffcaf0f08b000007ffffffffffe007fffffffe0000000000007fffffffffffff0
  | 1, 15 => 0xf03fe00000003fff801fe00000007fff001e186000000f0c000000c00007ffffffff0f1f879ffffffe1fffc07fffff800000000000000ffffe00000003ffffffffffffff8000000000001ffffffff00000003ffff8cfcf3ccccdc7e766665560000007fffe7f878fc3cfffff3f
  | 2, 0 => 0xffc01fc000003fffffe01fffff800000fe1e1860000000000f0f30fc0007ff0f3cff0f1f879f878679ffffc00000007fffffffffffc00ffffe03c3cf3fc3c7e1e7e1e19e7ffff01e1e79ffffffffff0f0cf3ff007fffffcffffffff9fffffffe0003f800000787800003c3c330
  | 2, 1 => 0xfffffffc3cf3ffffffffffffffe00000000000001e1c0f0c0f0f30fc00000000000fffe000078786601fffc07ffffff878fffffc3c33fffffffffffffffffffffffffe07fffff01ffff9fffffffffffffcffc00000000000fffe00007fff801e07fff8001ff800000000000000
  | 2, 2 => 0xf000000000003ffffe1e60000007ffffffffffffe1e3f0f3f0f0cf03f0000000000f0f1fff98000001ffffc00000007878fc3cc000000ffffe03fff003fffffffe000000781fffe0000601e1c000c0000303c0007f000000fffe000000007e1fc71bffe7df7ffffff3effffffe
  | 2, 3 => 0xffc0003fff003fffffe01fffe07ffffff1f9f7dffffffffffcfcefbc00000000000000000000000001fffffffffffff878fffcfffff3fffffffffff003ffffffffffffff87e0001ffff9fe1e3f0f3f0f0cf3ff007ffffc00fffe00007ffffe1fffffffffffffffffc3cffffffc
  | 2, 4 => 0x7fffffffffffffffffffff0f0cf3ffffffffffffffffff807ffffffffffc07879e78000000000000000fc0003c3cf3fc3c7ffe7e1e19e7fffffffffffff9fbfcfbfcfcefbff0000000000ffffff800000001ffffffffffffffffffffffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2249627c3cf3fc3c7e1e7e1e19e7ffffffffffff555240a3aaaafc3ffffc0aaa28affffffffaaaa81f520016aaaea2fafb4a803ffff308fd2093fff001555ffeb9fffe07a25f825fe07e1fe0095fcff00f3c78e378cccb2ccccdc6656666555f6dbfffaffffd5549028eaaabf0
  | 0, 1 => 0x1555b7eb8aaaa07fc924feaabaebfffd2a00fffffc2ffefc0aaa28afdffffffaaaa81ff2493faaaebaffff4a803fffff08fd2093fff001555ffeb9fffe07fffff81554515555240a30000003e49240000000fffe95002aaa8011fa4127ffe002aabffd73fffc0f
  | 0, 2 => 0xf9249fd5575d6aaa12ab95555fffc924feaabaebfffd2a00fffffc23f481baaa1755557ffae2aaafffffffffffffffd5549028eaaabf099209f1557493777a5401ffff501124b13e1e79f414240a3a0a0cc2ad25adf5ffcff5f7b551ffffe61f2493faaaebad55400002aaabf0
  | 0, 3 => 0xddbf94bfc0fc3ff7b7ff9feabe7836db7ffffffe0002d5ffaaaaffeffefc0aaa28afdffffffaaaa81f3ff7e05551456eefffffd55540f9ffad02aa8823777fffbcaaaa07800007eaabaeaaaadbf5cffffffc1b6d80aaa28a00016aff800001f9b7e1b7faff87fab6fff3ffffcf
  | 0, 4 => 0xbffbf93fffa2bf7fffffffffe07c7e9001554000aaafff5c555503e3f4824fffc000001200055550003df7e05551456eefffffd55540ff924900000003fffa5400aaaa001124b13e1e79fe1e3f0f3f0f0cf0892589f0f3cff5f7fffffafae7e7cf3fcfe7df7d4549028ea2a3b0
  | 0, 5 => 0x6db602aa8a29555ed546aaaa004484b48aabd14aaad2aa3ffff003ffffc0aaa28aaaa92051800000176d3e4f879e7fefffebcfd7d73cfffff02aa8a2bfffffffeaaaa07fc924feaabaebfffd2a00fffffc23f4824fffc0000012000555500080081faaaeba810000002aaabf0
  | 0, 6 => 0x9ffade3bbacb3777fffbdbbbb57eedb4ec1e18601e1c0f0c0f0f30c892589f0f3cff0f1f879f8786787cf3fcfe7df7fe7eff3eff3f3befffffffffffffffffffffffffff9f3cf81514515f9fbfcfb54540387befc0aaa28acccdeeffa22201ee05bed8001ffd5540028c0003f0
  | 0, 7 => 0xbffbff7ffffbff7ffffffffffdffffffffffffffffffffffffffffc00003f555d750000000055557e00000000000002aab6fd7155540f1efbfe3bbaebb3337bbff9999579814fb20007df515000a30000ec0608278444924ddde95006eeed41fefbfffeffffd5549028eaaabf0
  | 0, 8 => 0xbffbf27ebcf3ff7ffffffebeb9fcf9c6f9bbbe59bbbfaecaffffaa8892589f0f3cff0f1f879f8786793ff5be7fff966c6cfc34bebeaac2249627c3cf3fd7dfffffebeb9feedb4ec1e1860141000000a0a30078e37cdddf2ccccdc6657777555bb6d3b078618078703c303c3cc3
  | 0, 9 => 0xfff69fffff5d7fffffeb9ffffffc480048aab800aaad2a00ffff002ffca7dfffd65fdffffae7ffff7f3ff5be7fff9644449020aaaaaa0ffffffffffffeaaa481475555f80f1c6f1999659bbbfbfdeddddabe7feb7cffff2cdddfffef7fffd5fffffe05551457fffffffd55540f
  | 0, 10 => 0xfffff02aa8a2bfffffffeaaaa07800007eaabaeaaaadbf5cfffffffffffffffffffffffb551fffffe1ffffe05551457fffffffd55540fffffffffffffeaaa5abff5555ff8f1c6ffbbbefb999b8ccaeeeefe87beb78eeeb2ccccdeeef666655ec00a41800069911000084000150
  | 0, 11 => 0x1e38dff777df7777f7fbdffffffdf9c6fbbbbedbfbffaecaffffeea7feb7cffff2cdddfffef7fffd5e3c71bc6665966eefeff7b7776affffffffffffffffffffffffffffcffd6fffffefbbbbfffdeffffffc1248000a00005556dfae2aaa81e897e097f81f87fab6fff3fd57cf
  | 0, 12 => 0x2249627c3cf3fd7dff5e7ebeb9e0000000000000000000000000000892589f0f3cff0f1f879f878679ffffffffffffffffdaa8ffffff0bffbfe7fbefbff7fffffffbfbdffffffc9fffd15ffffffffffff03c78e340888208dddfdfef2aaa81fffffffffffffffffdaa8ffffff0
  | 0, 13 => 0x600520c00034cccc8666a2222aa9c104f2a8b2cbf9f92800fcfcec152da520a00300a0802860000186c49ac5f879eff978fc3cfc3c37c1efbfffffffff3337bbffddddffdfbcffbfbffdffbfffefbffffefaad25adf5ffcff5f7fd79ffffe797ff7fefffff7fefffffffffffbf
  | 0, 14 => 0x60052fd5577dc888000435555f80f7dff1ddd75d111240a38888a823f4824fffc005557ffae7fff81e7cf3fcfe7df7feffffffff7f7bfafdb6b7ffff3e8284814755559857edb5bffff9febefffffffffcfe7feffcffffaedddfffffffffd5e4492c4f879e7f878fd7ffc3c33f
  | 0, 15 => 0xc1860180c10400c080608060620dffdffbffffdfd9dbccebeeeeeebffffc0aaa28affffffffaaaa81e0db6c05551450000b57fc00000f99209f1557492222000015555507c924feaabaebfffd2a00fffffc000003f555d750000000055557e03c71bc6665966666e332b3332aa
  | 1, 0 => 0x1e38de3332cb3777f5d95bbbb554ffd681554411999bccca444402878e37ecdcf3ccccdc66567675d5f2493faaaebaffff4a803fffff0ffffffffffffffffffffffffffffffffffffffffffffffffffffffd831c832220d32220289a80002ab7ff7fefffff7fe7eff3effbfbbe
  | 1, 1 => 0x8fdb693fffa29555ffffffffe0783690015540000002d55c000003e7feb7cffff2cdddfffef7fffd5ff6dbfffafffffffffebcffffffc4004008000040080000000000207ffff81554515ffffffff555503effeff8eeebaefdffffffeeeed5ffffdbfffffbefffffff7bffffff
  | 1, 2 => 0xc1860180c104008000000040420036db015545140002d5ff000003c78e378cccb2ccccdceef666655e0000000000000000000000000002249627c3cf3e828481474141984ffd6f9fffe59999bcccaeeeeaabe4927f555d75fffe95007ffffe04492c4f879e7f878fc3cfc3c33c
  | 1, 3 => 0x9ffade3bbacb2222481051111506edb4ec1e18601e1c0f0c0f0f30f76da760f0c300f0e050007879800000000000002aab6e94155540cfff69fffff5d6aaa480015555f81124b13e1e79fe1e360a3f0f0cc27feb40aaa2088889204100000003c73fc6665d76666e33af3332aa
  | 1, 4 => 0x44bf04bfc0fc3fc012bf9fe01e7a25fb25fe07f5fe0095ffff00f3fffffc0aaa28affffb551aaaa801ffffffffffffd5549028eaaabf099209f155749333321001dddd507c924feaabaebfffdbf5cffffffc000000000000555695002aaa80172413eaaaeb2feff4a803ffffb0
  | 1, 5 => 0x600400c000144888000000000a830029060001a64440002100005419b7d83aaa2db22216aff80002be0db6c05551450000b57fc00000f44bf04bfc0fc3fc012bf9fe01e7fc924feaabaebfffd2a00fffffc3fffffcffffaeffffffffffffd5ff2493faaaebaffff4a803fffff0
  | 1, 6 => 0x44bf0dbfd7fc3fc012bf9ff55e7fffb4fffffaebffffff5cffffffeffeffdffffefa8a92051d55576030413faaaebae66642003bbbbf02249627c3cf3fc3c7e1e7e1e19e0f1c6ffbbbefb999b8ccaeeeefe800003f555d750000000055557e03df7fc7775d76666f33af3332aa
  | 1, 7 => 0x9600000a28000001460000007ffffffffffff555240a3aaaafc000003f555d750000000055557e1fffff27fff4555549028eaaa8003efbfe7fbefbff3f7fbfff9f9df8f7dff1ddd75d999bddffccccabd8014830000d37776dfbeaaaaabfffffffffffffffffdaa8ffffff0
  | 1, 8 => 0xfffff02aa8a2bfffffffeaaaa07e08200c02082006040200030310078e378cccb2cdddfdfef6eeed5ff6dbe4f879e7fffffebcfd7d73cffffffffffffffffffffffffffff6df87ffebfebffedbffcffffffeffeffdffffeff8f9f879fd7d7784492c4f879e7fafbfffffd7d73f
  | 1, 9 => 0x8fd2093fff001555ffeb9fffe078f1c6ffbbbefb11120082aaaafc0f9e7fffdfffffcfdfe7dff7f7fcc00a400000411110000840000008fd2093fff001555ffeb9fffe078000000000000aaadbf5c555503c892589f0f3cfa0a16879d05067932413c2224926eef4a8037776a0
  | 1, 10 => 0x44bf04bfc0fc3fc012bf9fe01e7b00290e2229a644400021222254306180002000003020182008080376d3fefafff7fefffebcfffffbc1e38de3332cb3333719959999554ffd6f9fffe59bbbfffdeffffabc78e37fdddf7dcccdc66577777f43c71bc66659666e7e3f3b3736ab
  | 1, 11 => 0x702df6c000ffeaaa001460001f84f9c681110411bbbfaeca555502bffffffffffffaaa92051d5557e03df7fc7775d76eeffffff7776af2249627c3cf3fc3c7e1e7e1e19e036db01554514aaafffff555503ead25adf5ffcfa0a12051d555661f2493faaaebaffff4a803fffff0
  | 1, 12 => 0x9b68df3d7fcb3777ff5a5ffff5600000000000000000955c000003c00001b0001750000000000007e00db6c05551450000b57fc00000f1e38de3332cb3333719959999557c924feaabaebfffd2a00fffffc376da760f0c300f0e07860787987fffff27fff457fffffffffffc0f
  | 1, 13 => 0xffffffffffffeaaa48b5f5555f9cf9c6f9bbbe5911120082aaaaa83ffffffffffffaaa92051d5557e04492c4f879e7d0509028e82833006db602aa8a280005abfe000007b816fb60007ff555000a30000fc27feb7cffff2cdddfb5417fffd400db6dfffffff8000b57feaaabff
  | 1, 14 => 0xf1c6f79996fb999b8ccaccccfea648240000000ddde95002aaa8011fa41ffffebaaaabffd73ffffff0000091557000000000015554004ffd691f5e619bbbfffdef5f58bc00003f555d750000000055557e00000000000002aab6fd7155540f
  | 1, 15 => 0x702df00000a2aaaa0014600000002490001400000000050c000000c8925bff5fffff0f1f879fd7d7f80db6c055514500009028c000000fffff02aa8a2bfffffffeaaaa078000000000000aaadbf5c555503c7aeb78cecb2ccccdc6e766665564492d6faffe7f878fc3cfebeb3c
  | 2, 0 => 0xfff69fffff5d7fffffeb9ffffff800006c0a1860000000000a0a303edb7fff5fffffaf9f879fd7d7f9fffff27fff457fffffffffffc0ffffff27ebcf3febe7e1e7e1e19e7ffff93f5e79ffffffffff5f5cffffffffffffffffffffffffffffff2493faaaebafd7c48003ebebf0
  | 2, 1 => 0xfffffffffffffffffffffffffff80000000000000a0c0f0c050500fe49249505145fffe95007afae604db6c4fd79e7f878fd7ffc3c33fffffffffffffffffffffffffffffffffdbffff9fffffffffffffcffe49264555c00fffe95007fff800e05bed8001ffd5540028c0003f0
  | 2, 2 => 0xfb6df02828a2bfffff5e6aaaa067fffffffffffff5f3f0f3fafaff2bf6d80aaa28af5f7ffffaaaa81fffffe05551457d7cfc3cd41400cfffff93fffa2bfffffffffffe07a8124a4000060141000000000301c0925b000175aaa8000000007e1fefbfffeffffffffffbeffffffe
  | 2, 3 => 0xfff6993fff003fffffeb9fffe07ffffff3fdf7dffffffffffdfdeffe49240000000aaa800000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffd7edb5bffff9fe1e3f0f3fafacf3ffda7ffffd75ffffb5007ffffe1fffffffffffffffffebcffffffc
  | 2, 4 => 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4fd79e7d5549028e828330afdb627ebcf3fd7dfffffebeb9fffffffffffffffdfbfcfbfefeffbffda40aaa000ffffffae2aaa81ffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 295 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 295 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 295 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 295 then wireAt i else 0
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
  | 6 => 8
  | 7 => 701
  | 8 => 619
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf490ecd5f327681dc3aabeb6b3da0275756cf263653f6cc359de83934be0c398
  | 7, 0 => 0x137d159a13525e14130fd46b1297dbf8124f981e12344f22120d0f3e110d860010c2f50510820ec21014415a0ffd77280e6fa2b50e150fb00dd129210c33e2950be626c50ba052fb0b9cd77b0b57c2f90ae507220ad0f4b90ac65b250a91bd830a7485a10a5779500a35e04f0a106d0709e815d909928d3a0975d7d20944c5ab08ff05a508b5a2c8087bc6d5085d631f0854b33407b3f6a507afb53306eb86ba06b831c806931115067b72fa0648ba3e060dadcc04f27c6e04bc783904b784ae049c212e045ad592044817e303d63cb3039d8bc8034829b802d6b59702c0323a0285c8da01cb171101c0a2e70126197400ddacaa00d8554d005c1ca100162e73
  | 7, 1 => 0x26cf67d325c134f625b09a14251ff9a023f4142323daaaca23c3d3e623bd7fd6238c1e2823622185234d7525233bb58922fa8dcb22776461222105b121f97daf21b89a8621811b9d20e5525020917237208cfc252022f7f5201ce9d31ffdbfd21f5c86281f4709081f0ebbb21f0d534a1ea56c551e9c7e4d1db1811b1d8ba0af1d5ce7251caf01861cadccc41c1edb651c1b4f211bbca6341b4ae3291ac2fba41abab8251a8938d41a7d1fc81a156fdb19f698881931313f190d62d619011df91885cd54181c0ca3175f864b175808f016f60d7916ebb48e16658c1a165ad6cc163044fe15c963171557faf4152e33751525feb914eff6b114a2713214260f3d
  | 7, 2 => 0x3deb313c3d7fd1de3d53b7463b9c97af3b8dcaae3b8824803abf5c353a98b8af3a6dfa2b3a15bdcf39fd1359399a680e3981a120393e29753927368d390150a338d819b03804dfb937ed4d17377e35a037535db637246ae436c2c61036a54b3236633b5d3652973f3582d56734f5a8ff34ee810e347ab70e343e2e1c3435bb9833a2557d33a14aa83382ae1f336bcf10326d8559323d584731e4767f30cc821c30be63352fbed9f72f3496002e44bd4a2e30869a2e2f91cb2e2d98992dce62892cf997152cd3970b2cc663a72c46766c2bd80c312a06d64b29ab40a1296ceded2931c02928e7344628a985ec289969d02891e9e2283e128927e6ad5c279bda77
  | 7, 3 => 0x571f670656b3893555d71e3d55cf12405476faa35422d80d54101a5e53fe502253f4d42853ab03fa539ee276533f520a52f5349d52e70f8f529eb812517586c751413f6d511a28bf4fd0fd9e4fc893494f8217a04f3155844dd2f6ac4d5727714ce1574a4cdeec904cd089404cafc42b4c87408b4c83a5fa4c1f5fb94b4b224f4b1ddb444b0b215c4b01ae4b4af7ca634ad4bf8d4a80849f487a72624842a79c480d3d3747ea749447b8accd47227eea463fb2194598f8e74536b55c44c5664a449cab7f446036eb43bbe51b4316f3cd42ea671542bf322f428bfec141d1236f412ec8844128b858405a00c33fea01423fd7371e3f61959f3f4384b93e5784fc
  | 7, 4 => 0x72f059f3727c2282722a8a6e720bcf6a71f0a60171809d01717cb6c06feafa706f61bd9c6ed685a06e295eb96e0e64b46d0f56f16cf638bd6c85ab036b34f9f169fc764668c920746889e0736810f87c67ba188f679e922067886c836770f194675cdf6966e2dce066c92d04662ec62465cee4de6570d98763e0daa3632f3cb56236c44d6201cc4d61e77217619bbb0c6105ed176101f15c60c74965602730d05f4ccf1d5eeead255ec709475e2af37d5e21f32a5e0842b65e0501665dfd2e695ddd122b5d557ca95d378f395d2738d75c19f3645bfa40e15be9bf4c5bd7019d5bc1c96e5bbb63e35a3f1ea55a25d20559fde2ca595a8fb5585f81d5581dde97
  | 7, 5 => 0x8ce6217b8bcf54e98afb01f28ac96ee18a6c67b389a81592896d434e87ef607b878ee184875bae168746381b86cf900d86c4cffe8698f625868ac88b86035a99859142d483f258eb836a57f88366f5eb8327345182efcd1082c4879382a48f0e82a2963681b21373816145a28159c9f0812d36fe80699b78804ad9dd7fa386e27f34ac6f7f16c98d7f0d5c5f7ebd748f7e36f1407dfe23147dd0fff87d4e079d7d2cd0197caee35a7c8e66227c4de4f57c06d0a07b4e07a07b3c6fc47b2246947a9af9cf7a8977857a6cb7da78af36c1788bfb447825b27277b1e1af77210dc976b425d4768628ac7609b9cf758df98c746f70fc73a2ad45731dec5972f0c8e1
  | 7, 6 => 0xa2d7f20ba2d4b0bba299a634a23591f7a2349ef6a20e0a97a1d88848a17419bfa0c698b2a03607f4a00a0aa49fa7d0499f8d98769f473ef19ef5815a9e522e459e28e6169e103f359dede79d9dbfc3e49d1eedb49cfce74e9cea299f9cbc98229c952b279c8253ef9c5450049c2439539c115c8e9bab27c59b78c7539b56ddee9aff38ec9a76712c9a3a2cdd99eba47299d39a8b993fbe53991a769d9907b8ee97e462b7979656a29752cf4795aa9881956579cb93d14b0e9254013c923e8a8f91c827d0919a97cf91748ace915194519117501e9113a2ba9110daea8faa386b8f0e14ce8f0d1f5a8eec82708ec5d16a8deb1aab8d87d9978d4c72af8d31ab89
  | 7, 7 => 0xbe6838b1bdb64b1ebda6d551bd0f724abc7cbc86bc42ac35bc2fee86bbc3745abb3418a8bb08f23ebabe8c3aba5aac42ba307dcfba2541ddb9b17a84b99d2edcb98de3f4b93a8390b8d73c9cb8c509b1b89f86c5b89c9b0fb89a4bd5b777c4cfb7599c14b754e947b739b4d9b7071ed1b6783b91b5a4d64fb4f05d68b4e29900b3a760c3b398956eb35a91ceb34acaf8b2e488ceb29efa65b1dc7a61b1d6f7a8b1c24a7fb1a32fb5afa095e0af52cb6aadc0bf04ac124d99ab8d39dcab739c09ab53afa1aa06d6bfa9cf8fa6a9430d46a8b2df49a6d67604a6b7216ca640357ba616e4bfa5b44f89a596f8baa4d3afe8a478b6a8a46ae2b5a3c6529da3120dc9
  | 7, 8 => 0xd4f9c91cd3984e2ad33df032d31eb0b6d1b12bfdd154c6f5d0f9b3c2d0e8f49cd09f043ed020475ccfb91ec9cf64d7ccce85770ace143b7dcded8847cdd1fc9ccdb430fbcd3d5fe9cc493475cc446739cc3dd6abcc15e770cbc0b069cb82671bcb503a95ca82e4d1ca31ef17c9e741a6c9bb3a42c945605bc8c84686c861f688c7adb006c7699c7ac6db6c58c6adc326c61e73d1c5fce653c5d810bac57678aac5687563c56630fac5186684c49e94e4c48290e4c4484cb1c43be9b6c439c78cc3b5201bc3545502c24e5a2fc21db6f2c1894602c1878328c18604b2c1816788c17a63ddc1275bc5c05b6139bff9f808bfcc71d9bf0d2c90bed35d5dbebb03bd
  | 7, 9 => 0xeb8a2c20eb1a5020eac73b67eab87239ea4dbb54e9a35f3de95de944e9000c28e8eb90d0e8cc06c2e8bdf12de8b96856e8551ca6e7f9ecdfe7e1bd1ee776c717e6e25abfe6d02b6de65905a8e603d098e55f3bdfe4d7559fe4ae3a4ae45fc683e459506ae4428f14e3d9d697e3c85480e3b596d1e32084a6e26e299fe2443485e164da7ce0f8803fe0cf0ae9e02ea024e0277a65e0268d43e01c9ac7dfcc4edcdda7b50cdd5f9754dd515f9add1950dedc7605b3dc1e7956dc16dd87dbef145fdbc2816ddb57c61adb2e107ddb126aabdac952a4da9b2f8cd9a07129d969bdaed80ace98d7b762f6d786c149d74b9fccd723b091d6ecf6dfd6cee20ad5cb5d14
  | 7, 10 => 0xffdf9f6aff9076e3ff6babe3ff68985bff5e4a71ff49b02fff002d24feda9194fed7e13afe1ab7c0fde618fefdde9c9bfd3b8b21fd0886c5fc09642efba17b77fb8547f4fb28c0b0fb1b8d44faf72a31fac76612faa06856fa73d564f9fde3c6f986b781f906bdb1f8b10098f8aa079bf88b93dff86e9ce7f84907b6f7b43823f783d16bf766e720f6be1b59f6a6a6fdf6819ca5f559bdaaf4cad83af494a606f47d0dc4f4216b0bf3ca1819f2f19ae5f1ee5b8beffe0a6fef660c43ef505835eefdf988eeaa9cb3ee5ea42fee587d50ee0f2c2aede010e7edc161b4ed828e9eecd6a87fecbb661ceca061deebbf6fd7eba62559
  | 8, 0 => 0x194af0fa18f6971718d249fc182316f117d0b1b817beeb92166078f4165c071915ecdf7b1526407d143b447a13f182571398ef5013741cbf127e08431212504611f56dd811aa665d1133706110fb98ac1088948f0fd78a7a0f5b4b4d0f3fa5900f0eb80d0e6e27760e5087eb0c96cc030c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff092d7b59089092cb084ce4640833f081082f42f207db97c8069910f8068a02260681adb405dedabf053879fc04f8aa7204372296040b579703c5ab72030b9f2e02b2e7c0029f3d0302364b0c01dbcf08011ae94c00e34df10028e6e600274461
  | 8, 1 => 0x3517af453415ef49340a2dc333fa8a6f3338a5e132624d2e321af59831fa58a8315793512efb36e42e1d54c32dc2dfc42d964cd22d8ab2772d85324f2c75d4d22b7606152b6edaf12b6276682adb030f2a709c152a4383fa2a03bd0c29c14690292cd5a028f77bf628c111d327b71d742770017727335ae82629e4ba25c7729b254a64ef24ebbc0224582c8423d66c0123c8f7f123ba19b023511c7e2337f35b22e9472922cbe4a522a83ace2272cfa3224ab55920d53b2f209f67771fdcceb81f6c42e51f598dcd1f233dd11ee09f861e1f0c7f1de9b2d51c726da01c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a69146e1a3c9bce19cec221
  | 8, 2 => 0x4d625a1e4d4d1ae64d1f0d0a4ceeee9e4c976bcf4bc1e32f4b8cf7014b1a6c944ad6c4c94988038848f21333487a726248729a8747aa86504732c7a14674aa7a465611ed462e36a1455186bb454ab35b451c491b44cc331244bce07c43007ac44273a13c41a5e610416b83fa41270551411db98440bb7374404f1c0b404bf1993ff68f7c3f565a033f22939f3ef803273e95daab3e26646d3d79f0be3d64d1663d5b38783d4653de3d421e443bef7fd43b772aa23b6203c23ac240543a5d6d8d39b58883392c4c5d38fa1ff638bf936638b59803378e462f37839df3375cae6736703f8936650291360b263135fd664935a63ddb357b370535758c3a351f28e7
  | 8, 3 => 0x65a9e554659bd6d4658d4dec6589e6d0657e3cb1650d018564ea79b163e0daa3632cf89862e4a82462e151656256236e61ef8f4561aab76f615cecf9611f4c9560e283725fe8db155f0070025ec4e5225e76f40d5e2929975dfdfb1f5d9313835d2be6265c99a7b05c09abb45bbbe13e5b104e755aec5f875abc8ed058d9d4175843cc14583fe4dd57897d185709eed657071c3856821911566fec935628883b55802c5955432b30551bf51d54acda40549491a2547a381d53f2a6e153af9a6d5398c6f25320374052f4ce4052d9dbb352c74340528823fa5146eedb50d3f8894fd860234fb656414f67b15a4f47666b4f3dc68f4ee79c974ddd2f934d654bd9
  | 8, 4 => 0x7e1902957dbe67387cd1c3137cc8d37b7c35fc257b4f81ea7b34b1e67a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a4796de2c7789c2ad6781bbe8877d54625775fe21d76f5200b769239d87610422375ae762f75a3384475835276744b2fc674202eff73f2d57472de8bd972ddcc4d7265fc27723112c271e3484c71d18b37709f29e0700d6a296ff842d26fe334a96fdfd4706efb5b9c6e6019a66def1a866ddf9bf86d9071996ce1db266c3fb0cc6c2af9786c21c35c6bc50eb06ba5f3e66ba28d866b6945db6ad2bbe86aad1ab5696c7d4d687be4eb6845dcd767c38335679d2e7c6718f764670c27f966c3c21666a83bea661c891c65ac0cb8
  | 8, 5 => 0x98a02c33980b9786971b0b0c971576b396c7ac3d95f6170295dafd7595a5e4029575775e94be327a948b20549462b9ff93ed392e92e0a5cc92b76c1d9258643392239134916cbbed9117501e90bdf752904481bd8f532f108e8a72468dbb17a38d9263128d8d8c8c8d6196138d217f1f8cac0e998c564a1f8bd5dd3d8af104c38aebb8cd8a31c075887d9a7e87d44ae6878f7c00878bfb77873e4523873abcfc863e8dca860986fd85618e7785096e75847d64f584515c62843c130383a7510f8245fc6c8162dfe3813494a080f8674380bf2f2980a4cea98059a252800163fe7fd0a08c7fc58d287f3218677eb1fcf27e66cd0b7e5546467e439ce07e1a41d1
  | 8, 6 => 0xb91526ddb8fca74cb89cf869b7f3667ab6e81122b6d8d75bb4ca53c9b38388a0b359fd8cb2eae545b2716118b1969067b1209a82b0ba412eafe6373aafb0dd90af29480eaec60e88ae42d19aadeac070adb40031ad8f2f48acade3f4ac88f15aac0707d9ac03c689abd1ae2fa9dcb0daa87d0737a854886da8249728a7b45779a7451c10a7325707a5131d6fa381d7eaa2dc573ea2bcd0bba1b7ccb9a1227608a0580e3a9fdffdca9f9d36f59f7083209f665d639f1e214a9e87d3649e6b37349e57715f9d9b0b2d9d99e6009d7dd3be9d5b9bb69d5b548d9d4346a79d1eedb49cf57c319c5f7a039af4a6149a6fb1559a6434249a2e810c99eba47299e605dd
  | 8, 7 => 0xd3770f2dd3261dd9d303e22ad2ef3c3dd2cc32a8d1d1994cd1866965d157a9bfd0a58c92d0a04b2cd08ef8b3cfa4eee7cfa4cb5dcf2bfc21cf1e1ca8ce88a557ce21b05acd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2cb078035caada87dcaa8a944c88e04d1c887f139c7b2b977c665ab70c5abd254c57678aac550af1cc520b378c4fea445c401c7bcc35c2706c24a4dcbc1c961a3c1a17268c13ca045c11ea7c2c0aa5105c01f313fbf932072bf604b5fbea0b357be9151c1be3cff8dbda79e73bd29a123bcfa3e40bceb6dddbc493651bbec2fc5bb73ec4ebb314856baf6b536ba7e2584ba5dd02cb9a9397fb94a71c2b917cd8f
  | 8, 8 => 0xef56e089ef463ff4eef0d408ed4cb68ced407379ed235708ec49cb77ec02065ceb9a0147eb96dffcea35130de9b49d18e98d012ee90c618ae7b46f4be7ab06f8e7a23e5ee6666fb2e60659a2e6004226e5b9d19ce5b3348ae59728e6e5443967e4fa4eb6e4f1973be4491768e2b31bb3e2699555e1f7d916e1daa23be1b418c1e11b01c6e052c65fe02ff8c6dfdc66f4df333469ded08536dd4e61d9dcdb46dbdc400327db9cc1d4db22e5a3da67937eda3bba91d9ce1a0cd980a4dad962ace9d92f797bd909a4cbd8a178c2d8a058a1d7a55292d76b586dd744e4e4d714b7dfd702bf77d6069045d56e1b5dd553ab03d544fd3ed4faffb6d4029aa7d3c2bc15
  | 8, 9 => 0xffa59132ff4ee851ff42f187fe02d276fdcbb131fdae81a5fd7c02acfc481500fbfa4a8afbb7c077fb8c9ad2fb7f6cb6fa8ae9a3fa551912fa15893bf98187cef9305a69f88aecd1f7e6f7f4f76ac41ff7022c30f6ba45b7f6b1a46cf65a6128f589f083f50052a3f4ea3e47f4d53b27f4abbd70f4a87c20f3481209f2d80fa1f2d2750bf2becd6af16dda4df110d2ecf0cb414af0ca0198f0c94cbff09d6ea6f07ed1b1f062e301f02010b5
  | 9, 0 => 0xfbb07c3ff98822def1b3c92febbf6fd7d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a4f402a5a31aba40a11191f49222e77085e9baae7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe622a8a18000118204804008c1024020046081201ea21a861800011820480400000000051c60485300
  | 7, 0 => 0x1aa6a10100000350404008c102402000000000400004091010001645480000000000060036095200000000000100109048808000502c40400614c8202000000a080800000000080000000004000291420200000070808018843480000ca00c4000000000005000000000080016038808004a12a400001040a2000000000000800190388000000000008000281420200000000010000245080800001a82020000012101
  | 7, 1 => 0x22a8a101000000584080084a104040000000004000000000200000000008000702440400038142020022a8a1000001904880000001022020000016101001920b1000000a03880000ca0824000002812202003108a90100194204800000000000400028142020000000000801813208080000000002004350c202000824a90000012434808000700c40000604c8200001020710000185058800000000000000000d4101
  | 7, 2 => 0x1000d5350808000122a404000000a1010001c091010000e40480800000000060035014202000240a90100000350404000b2284040065002202000000000200000000000000502c40400324c8200000820b10000000028408008aa2840000601152020000064080000160508080005024404000000e101003188a9010000e2548000000024202000580220200230409010000e15080000c422a4040000100101
  | 7, 3 => 0x10000000000c0000000002006041620000000000000000e058800000000000400000000020022a8a101000000000080000024202000290d200001b0409000000003840400001802020005812202000142a10000000000008000000000400354d4200000148a90100194314800000010220200038122000021a03100000000000100040a1a4000000000001001a82a1000000000000800000242020020454200
  | 7, 4 => 0x2128410000012150800006c0824000062115202003286090100019250800000002c20200000000010001c091010001205080800c082c4000000000000003288690100000000010000712a40400614c82020001401101000000000100005024400003240e202003024290000000058404000d08240000254542000021a8610100006048800000001c202002041220000014609010000000000800c0a1040000000d4101
  | 7, 5 => 0x1a80a1010000000000800000000040036041200001aa07101000003504040000000000000000000100024809010011825480800002102040000000002000006a0808000000001000ca81c40400434162000030a0b10000000000008006c12a404000585420000000000018000000000c00c622a400004551420200000408808001645480800c421a404006041620200000090810001225480000000000040003814202
  | 7, 6 => 0x32a409000011825480800052184040032412202000000508100000038408000000000200028062000000001081000c9104800000000000400430022020023020900001182548000000102202000640e20000000000010000a00880800000000040000000003000820710000016008808000b0244000025414202000828a9000000004840400000000060032414202001aa6a10100115450808000901c40400058c1202
  | 7, 7 => 0x1800d82548080000000004006010d20200000000020018843480800ca0044040062115200000000000100185320800000c81c400003240e200003280510100012050808004a12a404004600a202000000000080000000004000000000600604c82020003209100000d505080800c622a40400600d520200000600808001225480800ca21a404000000e10100000408808000e454800000000000a000280e202
  | 7, 8 => 0x1b04a90000000000010000502c4000010412200002128410100000000000000b21840400454542000001c8a1010000a05080800ca0824000045514202001284a90000016018800000502c404004609520200014071010004103880000c0a10400000000000200000000010000000000c00000000080000000001000000b0808000e050808006a82440400058022020001c011010018105880800000000080060416202
  | 7, 9 => 0x2280a1010004143480000011a8404004350c20000192091000000a050808000000000400650c12020000000002000000384040086a18404000000000200000000010001a204800000000000400049152000001409101000c93208080000000004000001210200232071010000000000000050044040000000001001aa6a101000c9150800000702440400000000040000000001000d405080800000000040000094102
  | 7, 10 => 0x80000000004008c12a4040045514200000000000000012450808008681c40000058022020000040880800000584080005024404000385420000082091000000002840400000000040003915202001b04a9010000032040800090284040000812202000006a0808000005040800001a8202000008110100000070808009425480800051a8404000000000400000000020000e058808000000000000604c8202
  | 7, 11 => 0x180016350808000000000400324c8202000000000100000000008008480440400354d42000001c011010000e048800000b028404000000a10100000000020000000001000c622a40400350542000010205100000000000040084a104040000081102001820710100118254800006c90240000064122000000040880800810188000000000008000000a101000140b1010000035040400ca18a4000060416202
  | 7, 12 => 0x242a100001813208080000000004000000e102000248a9010000a00880800c421a4040065002202000004088080094254808006c014404006510d200000000908080000204404000b024404000000000200328869010000005840800868a8400004350c202000000908100000058404000521a40400000000020001401101000000584040000000004004541420200000000000000004840400052124040043402202
  | 7, 13 => 0x1c031000000a038808008c10240000460952020030a0b100000004004040060824404000281520200034209000018505880000000000020060485200001b04a90000000000010000700440400604162020030a64101000d53508080000014202000000000400000050810018843480000ca00c400004350c200000000b08080012434800000001c20400350142020000005080800d8254808004a12a4000020416200
  | 7, 14 => 0x10001600880800ca1024000000000002000140b10100000000010000000000600000161010019264100000c9320800000500c400002040a2000019264101000000384080000000008002040620000000000020000002840400000000080000000001000140b1010010d058808000501c400000081220200000000020000000000c008601c4040005802202000006a0808000002840400c422a4040042416202
  | 7, 15 => 0xa08080000000008000102440400000000020001c0b1000018843480800ca0044040060416200000144a90000185320800004a12a4040002854200000000b080800000084040000000006000000000200000000010010c0508080086a1840400650c5200000000000100000048408000702c4040002812202000000000100006254800000b02a4040020495200000140a1010000000001000ca21a40400650c1202
  | 7, 16 => 0x3108690000000350404006c824404000000000100000090808000a03880800c082c4000000016102000140910000016018800004082c40000000021020021a8610100012430808000c9284000000000002000004088080119350808000000000800038022020000c091000000000001000050244040000000002003020b1010000a40480800ca21a4000000000004000000b0808000000000c006c12a4040000000000
  | 7, 17 => 0x10000a25480800000000060000081101001920510100000028404000b12a40000324c82020001c6a10100016150800000112a40400631152000022a8a1010000002840400649904000032402202000000000100016008808000002420400425082000002c0a1010000e05080800000000040063115202000000000100000000008006c1024000000081101002304a9010000a05880000c622a4000042508202
  | 7, 18 => 0x7080800d502880800090044040000012101000000000200081038800000002c2020000000002000000b0808001904880000001a820200354022020032886901000000000080000000008000000e1010001c0b10100000000010000b02440000000000020000060080800000000100005028404004350c2000032860901000d535080800ca21a40400058122020001c091010001640480800000000080035014202
  | 7, 19 => 0x212841010000035040400090284040000000001002304a90000002038808000b12a40400604162020032a071000019430480800c422a4040061115200000820510000184434800008481c4040032416202000000000100000000008006c12a4040062115200000000000200184254800000901440400350542000003440900000d4050808000002c202006210d202003280110100185320808008c1024000025095202
  | 7, 20 => 0x192641010018d058808000501c4040000000002003188a901000d5058808000001c20200000000000000000002000c901880000000242020032481200003026410000081150800000c81c4000002915200003020b1010001605080800091a84040000000000003188a9010019504880800000000080001915200000000000180081454800000501c40400028022020000080080801884548000000000004004340e202
  | 7, 21 => 0x16102003286090100000000008000500440400000000020021a0a1010000003840400000000020020412200000820b100000000000080000000004006009520200328869000000e0548080000000002004241420200000000010000000000c0000000008004604120000000090808001205880800000000040000000004003220b1010000003840800648144000000000001
  | 8, 0 => 0x90808000045440800001902040000012102000000000080000038408000002c204000000e102000002a0800000000000400000000020000000001000000a08100000000000000001c204000000a10200000828800000000000000000000040000000001000000000180000430400000021a20400000c8102000006a881000004044080000000002000000e1020000009080800000000080000218204000000a100
  | 8, 1 => 0x508000000054408000001c2040000016102000000508100000038400000012a2000000000000000000b0800000000000400000242000000002102000008a88100000058404000012a20400001141020000000000800000284080000000002000000000400000000018000040440800000a82000000000001000000708100000204400000002c2000000109102000000b08100000104400000010a2000000000001
  | 8, 2 => 0x908100000000008000021a20000000000010000000002000000000040000218204000000000100000050810000032440800000000000000000002000000108100000058400000001420200000d4100000000908100000028408000000000800000c5100000000a0810000005040800001022020000016102000006a08100000008408000000000000000c11020000000001000000484000000028204000000e100
  | 8, 3 => 0x908100000038400000002c20400000d5102000000000080000454408000001c204000008110000000000020000042440800000000080000000001000000b081000004204000000000002000001410200000648810000000001000000a820000000d51020000009081000000544080000128204000000e10200000090810000004840800000822000000000001000000b0810000005440800000142040000101102
  | 8, 4 => 0x2840800001a8204000000000200000000000000030440800000000040000014102000000000000000000004000001420400000161020000001081000002044080000102204000000000000000000010000042040000000242000000081100000000b0800000000000400000242040000000002000000908000000058404000002c200000000e100000004a8810000002840800000000040000016102
  | 8, 5 => 0x2000004044080000014202000000000100000070800000021440000001aa200000008110000000860810000000000800001022020000000001000000908100000354408000000000200000000010000084080000003204000000000000000000a100000008a0800000032440800000000040000000000000008408100000000004000000c2000000000001000004088000000424400000001c2040000000001
  | 8, 6 => 0x7080800000484080000190200000011410200000010810000043040800000000020000000004000008688100000038408000002c20400000000040000000002000000284080000028204000000e102000006408000000038400000022a200000000000400000090800000000000c000001c2040000000001000008a880000003204080000082200000000a10000000070810000030440800000000040000000004
  | 8, 7 => 0x2000004204080000004204000000a100000000000200000058400000002820400000000020000001081000000584040000028204000000a1000000000002000000184000000102200000000e1020000000001000000284000000024204000010d10200000030800000020440000000000080000000002000004a88100000430408000000c2000000081100000000b08000000450400000001c2000000000004
  | 8, 8 => 0x90800000000000400000aa2000000012102000000000000000000004000012820400000541000000009081000004144000000000004000000a100000000708100000054408000021020400000c9100000006488000000038400000021820000000d5102000006288000000028408000000000400000000010000064881000000000000000228204000000a102000002a08000000350408000000000800000c1102
  | 8, 9 => 0x4088000000254400000002c204000000e102000000000080000058400000001c20200000000010000000000000000284080000228204000000e102000008488100000048400000002c202000001610000000848800000000001000000242020000000001000000508000000058400000012a2040000000002000000000080000434408000021220400000c8102000004a08000000038408000000c2000000081100
  | 8, 10 => 0x6488100000058400000002c204000000a101000008a88100000000004000000000200000d410000000628800000005040800000000080000000000000000000100000000008000010a20000000811010000005080000000000040000000008000000e10100000070810000000000400001022040000000002000000908100000048408000002c204000000000100000030800000002840000000aa2000000000002
  | 8, 11 => 0x908100000058400000021220400000061000000040880000000000100000102202000000000100000050810000010440000000822000000014102000000000080000000004000001420200000d5102000004a0810000002840800000242040000002102000000b0810000005440800001022020000000001000000a0810000000840800000000040000108102000000000200000000008000002c2000000012102
  | 8, 12 => 0x908000000058408000000000000000811020000064880000004544080000228204000000a1000000009080000000384000000000002000001210200000000000000000000400000822000000000000000000000000000028408000002c2020000012100000006a08100000038400000000c200000000a10200000408800000000000400000142000000000004000006408100000150400000001c2040000012101
  | 8, 13 => 0x200000204400000002420400000d5100000000b0800000005440800000822000000054100000000000200000354400000019220400000411000000000001000000584000000014204000000a10200000208800000000000800000000020000094100000008408000000050408000008220000000000030000001081000000284080000004204000000e100000000b080800000584080000004204000000e101
  | 8, 14 => 0xb08100000104400000001420400000000010000007081000003044080000228200000001610200000070810000000001000000000020000000001000000708000000000004000000000200001091020000009080000000284080000202204000000a100000008688000000038400000000000000000000040000000002000004304080000190200000000e100000000108100000250408000000c200000010d102
  | 8, 15 => 0x2a08000000250408000019220000000161000000000000800000000040000082200000001610000000070800000000000000000a8200000001410200000000000000002840800002022040000000004000002a08000000254408000002c204000000210200000000010000000000000000042040000114102000004088100000058408000012a200000001210000000000008000000000400000242020000016102
  | 8, 16 => 0x80000048408000000000800000000040000084880000000484000000000002000000e10000000868810000004840000000142020000012100000004a08000000000008000001420000000021020000009080000002544000000000004000000a100000000a08100000154400000020a2000000000001000006a0810000030440800000242020000081100000000a08100000000008000002c2040000054100
  | 8, 17 => 0x9080000000584000000082200000000e1010000000000800000384080000024204000000e10200000428800000045440000000822000000000004000000000200000028408000022a204000010d100000006a080000003144000000218200000000000100000050810000002840000001a82000000000003000008a8800000005840800000a8200000001210200000070808000000000400000042040000000004
  | 8, 18 => 0xb0810000000000400000000080000000001000004088080000000010000001420000000121020000000001000003504040000000008000000a1020000000002000000384000000000002000000e102000000000100000018400000001420400000061000000086880000000084080000000002000009510200000000010000000000000000000020000002102000000b0810000015040000000822000000012102
  | 8, 19 => 0x5040800000000020000000004000006a0810000001840000000142020000108102000000308000000204400000001c2000000012100
  | 9, 0 => 0x1000000000040000000004000000000200000000010000000000800000000000000000001000000000000000000008000000000400000000020000000000000000000080000000004000000000000000000010000000000800000000040000000002000000000000000000000000000000200000000020000000000800000000000000000000000000000200000000010000000000000000000000000000000
  | 9, 1 => 0x400000000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 5 => checkCutEntry dom_115 roots_115 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 32 → Z 6 i = true := (range_split z6_0 z6_16)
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
private theorem z7_496 : ∀ i, 496 ≤ i → i < 500 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 496 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 500 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496)))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 347 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 347 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340277109736209993768350079668707131392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110768__k11_aux

theorem PEqualNP.Outside.V_meta_110768__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277109736209993768350079668707131392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277109736209993768350079668707131392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110768__k11_aux.upper, PEqualNP.Outside.V_meta_110768__k11_aux.lower⟩
