import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96047__k11_aux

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

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0x777f777f777f777f7fff7fff7fff7fff777f777f777f777f7fff7fff7fff7fff
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x153f3f3f55ff7fff153f3f3f55ff7fff153f3f3f55ff7fff153f3f3f55ff7fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x555f777f555f777f55ff7fff55ff7fff555f777f555f777f55ff7fff55ff7fff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x373f373f777f777f3f3f3f3f7fff7fff373f373f777f777f3f3f3f3f7fff7fff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0x1f1f3f3f5f5f7f7f3f3f3f3fffffffff1f1f3f3f5f5f7f7f3f3f3f3fffffffff
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x151f373f555f777f153f3f3f55ff7fff151f373f555f777f153f3f3f55ff7fff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_79
def pairsG : List (Nat × Nat) := [(15, 7), (71, 7), (15, 11), (75, 11), (15, 13), (15, 14), (71, 67), (75, 67), (71, 69), (71, 70), (75, 73), (75, 74), (79, 77), (79, 78)]
def r1sG : List Nat := [15, 71, 15, 75, 15, 15, 71, 75, 71, 71, 75, 75, 79, 79]
def r2sG : List Nat := [7, 7, 11, 11, 13, 14, 67, 67, 69, 70, 73, 74, 77, 78]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [87202046871303]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2aa70527
  | 4, 0 => 0x714c4f3c5d2363893ba61c4535a6ff733277b20a2629c4a21dc49b6517035c54
  | 5, 0 => 0xa90d60ae945a4a098d990af888207c935fd304c117035c54105d0332
  | 6, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0fc0c0000000000000c0c0ff00000000000000ff0088880000000000008888ffff0000000000000000f0f0000000000000f0f08800000000000000880088880000000000000000
  | 0, 1 => 0xaaaa000000000000aaaa00ff00000000000000ffaaaa000000000000000077770000000000007777cccc000000000000cccca0a0000000000000a0a080800000000000008080aa00000000000000aa00
  | 0, 2 => 0x55550000000000005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8203
  | 4, 0, 0 => 0x2ad4d42898345a1434291234120834290e34298834288834
  | 5, 0, 0 => 0x96f40d4ab33c6a512de35289701a896f70d40511068512c835
  | 6, 0, 0 => 0x512de35
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3223377f2f7fffff2b377f2f7fca
  | 0, 1 => 0xfffc342ff28000ffff377cddfcbd
  | 0, 2 => 0x0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3332223f0f00cfff0333300300c0
  | 0, 1 => 0x577c3c35703f30abbd113000d41c
  | 0, 2 => 0x2a20
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 7 := S_79.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(38, 6), (15, 7), (39, 7), (25, 9), (15, 11), (27, 11), (15, 13), (29, 13), (15, 14), (46, 14), (25, 17), (27, 19), (29, 21), (54, 22), (31, 23), (55, 23), (25, 24), (27, 26), (29, 28), (31, 30), (62, 30), (38, 34), (39, 35), (38, 36), (39, 37), (57, 41), (46, 42), (47, 43), (59, 43), (46, 44), (47, 45), (61, 45), (57, 49), (54, 50), (55, 51), (59, 51), (54, 52), (55, 53), (61, 53), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60)]
def r1sG : List Nat := [38, 15, 39, 25, 15, 27, 15, 29, 15, 46, 25, 27, 29, 54, 31, 55, 25, 27, 29, 31, 62, 38, 39, 38, 39, 57, 46, 47, 59, 46, 47, 61, 57, 54, 55, 59, 54, 55, 61, 57, 59, 62, 61, 62]
def r2sG : List Nat := [6, 7, 7, 9, 11, 11, 13, 13, 14, 14, 17, 19, 21, 22, 23, 23, 24, 26, 28, 30, 30, 34, 35, 36, 37, 41, 42, 43, 43, 44, 45, 45, 49, 50, 51, 51, 52, 53, 53, 56, 58, 58, 60, 60]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [34218524935686]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb3dbf71c
  | 5, 0 => 0x30c31dc1
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ccccccccccccccccff00ff00ff00ff00aaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000c0c0c0c0c0c0c0c0aa00aa00aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x354c5
  | 6, 0, 0 => 0x1abf46
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe76edfcf3d7b3e7dfaeb77fc9fe1f5ffa5eddb4fddfeffffff0a205fff921ffca8a366df8e3575c9da0f5dfa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc70e19cf3c730e1c7aeb37f80fe1f03f806ddb40dcfefffffe00000fff001ffc000000018e307000da0000f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff0000, 9, 25)] (by decide +kernel) (by decide +kernel) low_79

namespace S_111
def pairsG : List (Nat × Nat) := [(38, 6), (15, 7), (39, 7), (71, 7), (15, 11), (75, 11), (15, 13), (15, 14), (46, 14), (38, 34), (39, 35), (38, 36), (39, 37), (46, 42), (47, 43), (107, 43), (46, 44), (47, 45), (71, 67), (75, 67), (71, 69), (71, 70), (102, 70), (75, 73), (75, 74), (79, 77), (79, 78), (110, 78), (102, 98), (103, 99), (107, 99), (102, 100), (103, 101), (107, 105), (107, 106), (110, 106), (110, 108), (111, 109)]
def r1sG : List Nat := [38, 15, 39, 71, 15, 75, 15, 15, 46, 38, 39, 38, 39, 46, 47, 107, 46, 47, 71, 75, 71, 71, 102, 75, 75, 79, 79, 110, 102, 103, 107, 102, 103, 107, 107, 110, 110, 111]
def r2sG : List Nat := [6, 7, 7, 7, 11, 11, 13, 14, 14, 34, 35, 36, 37, 42, 43, 43, 44, 45, 67, 67, 69, 70, 70, 73, 74, 77, 78, 78, 98, 99, 99, 100, 101, 105, 106, 106, 108, 109]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [122524394718726]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 2
  | 5 => 30
  | 6 => 84
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa4f73f846675ad35
  | 5, 0 => 0xfe020f38fc184c89e13d5677d32f1da2bfa64cf5b2a6e87cb265cbfbb00267faa34fbd159f48d9a694ad8b539444a96980efc1888004d2647dc9817d6d95737f64031ac15feebbde5e5746ac5d4516e24405f6533e54eef5309756e92fd5fb981e540cc51435ef4a0cf5e9870c466d36087f8530059acf35
  | 6, 0 => 0xa492d8de9c5422b79bcd519d9a9053da990ada44923af8df8a333fd2806f17c27ea444b57873a21b723dd4716f4eee136deab6616d4621776c8ccd136c5096e2645ef13d61c9c62660d78ff85ecb6ef55d35e0315c8c93235b2ea9d557fb54d9551bab0954b3f8fb4f1df9b84c8beae34b6feba84a9106df4a43494149331d9146480db344fa0ee941f785613d226d743bb6c6f53b2dc7a536eac7e92c5fbd622c39ed562a57f06c2a502aa729323b6122ff537b2086a0381ff684e51dc49d4d1d0f30281947665117674d071762f54816e5bf531343da0011ac3caa0fb8ecb00f7534950f3cf6910ddf0d4308e03dd40438c65401ce5d260191f7050071c7a9
  | 6, 1 => 0xf213e9a9f0b6005bf08cb4a5ef186d2ce6bb5d6ce5f9c30fdffc7207d48cc471d0b51e2bcb2e5a20c6e1ffbec244dc54c03ef3cebffb8fd7bf1e8199bea77e9cac015f9ba933e00fa86ccb65a65c3f85
  | 7, 0 => 0xfca45aa7d9e66a7cc742b862c63cd4e3c224757bc219fe16b1606fc2b0028674ad042f43a54a46d99001a4448d034d137974cc856f700999552177dd4ec968ed459ad3663df0cace39b575da36d61ca92e54f1832c92a790204bc7c71a971b4c0ff5fcaa0e741013
  | 8, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000000000000000ff000000ff000000ff000000ff00aaaa0000aaaa0000aaaa0000aaaa8800000088000000880000008800ffff000000000000ffff00000000c0c00000c0c00000c0c00000c0c0aa000000aa000000aa000000aa008888000088880000000000000000
  | 0, 1 => 0xf0f00000f0f00000f0f00000f0f0888800008888000088880000888800ff000000ff000000ff000000ffffff0000ffff00000000000000003f3f00003f3f00003f3f00003f3fcccc0000cccc0000000000000000cccc0000cccc0000cccc0000cccc0f0f00000f0f00000f0f00000f0f
  | 0, 2 => 0xe0e00000e0e00000e0e00000e0e0aaaa0000aaaa0000aa000000aa00ff000000ff000000000000000000fc000000fc000000fc000000fc005555000055550000555500005555f0000000f0000000f0000000f000ccc00000ccc00000ccc00000ccc0ffff0000aaaa0000ffff00000000
  | 0, 3 => 0xff000000ff000000aa000000aa003333000033330000333300003333ffff0000aa000000ffff0000aa00f0c00000f0c00000f0c00000f0c05555000055550000ffff0000ffff3333000033330000ffff0000ffff0000000000000000ffff0000ffffcc000000cc000000cc000000cc00
  | 0, 4 => 0x55ff000055ff000055ff000055ff0c0c00000c0c00000c0c00000c0ccccc0000cccc0000c0c00000c0c07777000077770000777700007777a8a80000a8a80000a8a80000a8a8aaa00000aaa00000aa000000aa00c8c80000c8c80000c8c80000c8c8a0a00000a0a00000a0a00000a0a0
  | 0, 5 => 0xaaaa0000aaaa0000a0a00000a0a0ffff0000ffff0000cccc0000cccc00cc000000cc000000cc000000ccffff0000ffff0000555500005555bbbb0000bbbb0000bbbb0000bbbbff330000ff330000ff330000ff33ffff0000ffff0000333300003333fcfc0000fcfc0000fcfc0000fcfc
  | 0, 6 => 0xff550000ff550000ff550000ff55fafa0000fafa0000fafa0000fafaff000000ff000000f0000000f000eeee0000eeee0000000000000000ffff0000ffff0000f0f00000f0f0f0f00000f0f00000000000000000ffcc0000ffcc0000000000000000eeee0000eeee0000eeee0000eeee
  | 0, 7 => 0xf3f30000f3f30000f3f30000f3f3fafa0000fafa0000000000000000ffff000033330000ffff00003333ffaa0000ffaa0000ffaa0000ffaa4444000044440000444400004444aaaa0000aaaa0000888800008888ffff00000f0f0000ffff00000f0ffff00000fff00000ff000000ff00
  | 0, 8 => 0xffcc0000ffcc0000ffcc0000ffccfff00000fff00000fff00000fff0ffff0000ffff0000ff000000ff000000000000000000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x608200406080804
  | 5, 0, 0 => 0x340c3020aa0c10502294c8330082a830c5c70c5061870b18a0c7892c554194041462830c0898a5064888518a4078902314186043852830c087005060870d18a0c3051629418902203a830c082805
  | 5, 0, 1 => 0x198041452830c0920c5061812318a0c78908014182023862831e2510c506190a018a0c482021d418f127c3a831e04f075063c48100a74789021d419c3014629b063c4815
  | 6, 0, 0 => 0x6187891c1d81aa1e2428c6061878552798186500828c6063c4854e31818f1214f8c606184854c3180030c0828a506187894631818f0a04f0c6063c48126318189301440c63a3c48502318c831e2428160618e090a3181861e9428c6
  | 6, 0, 1 => 0x6187890ac581861ec070c606187895e318c830c24288606187ae0a29818f123868c6063c4855a31818f123820c6063c4980a2981861e256136061878948318186123840c6063c481403181861eacf0c606241050231818f121420c6
  | 6, 0, 2 => 0x7218485103180030c0870c506e07890a318186041470c606dc7890a31818f0a7868c6063c4931a3181866c2500c6063da890a3181861e242b46320c7890a3581861e2470a606199890ac981860a7840c606187820a298186124c40c6
  | 6, 0, 3 => 0x7a187890a3181861e0870c6063c485022981bc1e2408c60618c020a318c831e24c0560618789763181861e25d0c606184820a2981890a0440c606507890a3180031e24087506187853c298189041468c606187892629818f12140876
  | 6, 0, 4 => 0x6187892c3181c11e24295606187933c319e861e14f0c606184821c319c861e2428c60618789021d81861e242c060618b890a3181861e38f0c60619f890a318186121458c6340c30f121581861e8428c606187890af98e861e2428c6
  | 6, 0, 5 => 0x6181053c318186120898c60618789563181867e14f0c6
  | 7, 0, 0 => 0xc30f123863030c3c4851c31c1c20c3c48518e0e0861e2428c706187890a2063830cd87890a31c186503c48518e001861e2428a606f030f121463830c3c4850231cc830c3c48518e0018f121468c606187890a7863800618485103181861e4848518e001861e242876
  | 7, 0, 1 => 0x1861e2410518e0c30f1214615706187893014638386187890a31c1861e242a018e00186120828c6000c30f0a7863000618789263181861e2429318e0c30f602428c7
  | 8, 0, 0 => 0x1861e2428c6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9d9ef200a3e4f8be1f29d9efb53fa6478ac0f2ffe10ffc179be777fdf991e2b03ca767bc8028
  | 0, 1 => 0xe6f9ddff7e767bed4fe06c1d07837ffffc80281906220083ffffc8028fffffffffc641888020
  | 0, 2 => 0xe6f9ddff7e767bec0faf93e220083e4f8be1f2626104ac0780e0361d2fffffffffffffffff2d
  | 0, 3 => 0xf93e2b03c8000000000ffff2fffdf9be777fdf62610dff5c000037fd700000dff5fe4f8be1f2
  | 0, 4 => 0x66e1d4fc34641888020fffffffffd898412b019d9efb53fa767bec0fafffffffffe1263654de
  | 0, 5 => 0x9d9efb53fbfffffffff06c1d07837ffffdab299d9efb53fbe4f8be1f2fffff200a3fffffffff
  | 0, 6 => 0xfb7f2fafcfffffffffff93e2f87cbffffc8028ffffffffff9be740008fffff200a3fffffffff
  | 0, 7 => 0xe6f9ddff7fffffc8028ffe10ffc17f6fbff5fe626104ac06767bed4feffe72ffc97fffffe1fa
  | 0, 8 => 0xfffffffffffffffffffffffff87e80000254d6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8d8a700003e0f83e1f08d8a7b51f800000c030ffc00ff80000c60018f880a0b01c00600c0000
  | 0, 1 => 0xc639cc673c0600cc43e07c1f0783fffffc0000ffce7ff9c0c7d6c000031f5b39efce718ce630
  | 0, 2 => 0x8439c8473e3629ec070f83e000003c0f03e1f0727584ae0700e0301c030358386ffff29ffe00
  | 0, 3 => 0xf83e0b01c3382931840ffca0ff9c300e6301cf72758fffff38293ffff00000ffffcc0d00e1b0
  | 0, 4 => 0x77f5f4fe3cc710ce63031f5b0063ff9ff33bc185887b51fa30292c07001b1b316fe10212104e
  | 0, 5 => 0x8d8a78413bffffce7bf01c1b0183fffffd2b81cf8a7f71fbf8f93f9f0fffffc6103dff7fffff
  | 0, 6 => 0xfa7f8fafc73eeffddfff83e0c0702f7ffc0000fffffc673f18e700000f9ffb00002f7ffef7ff
  | 0, 7 => 0xce3bcc673f3eefc0000ffca4ff903f6f9ff5fe3075808e063629cc43effc63ff8c3f8ff3e1f0
  | 0, 8 => 0xf9ffbf9ffff8ff3f9ffffffff87c000002d47e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 68 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 68 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 68 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
  | 4 => 1
  | 5 => 21
  | 6 => 37
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x804d7413
  | 5, 0 => 0xd97e13d3d95843c7d76e8118d65091d2bb6b8ea19afc81848d04e06d8b589c897dd3749c6720aff95fab4cdd59bd01254c37d938424585ca34c05ddd2be5dbab2bc29b262b691d3d266d3612150fd683146e6050
  | 6, 0 => 0xed8db303ed55185dde23ac8ccf9f697ecd6a1e38cc0c34eac9b11e10c770e7e9b239a2b5ac881128ac0b52ba9bce82d49a709986951095cd86bd6e028457077982f91e2b8166842f7a6fb75676e86e0e62f83bfb5a90b0a159fa794448c0ecdb489c56063d1ffab53a21a38436a0c9c23618f4a82a7dbe89285edde0268357e71700baa2126855c010e7628508037a6b05052e5e
  | 7, 0 => 0x9d7032a59ce3352696692c98825c72ab8166842f796ac1ab6bd4974164cd9134545d1be64d5615d927bad6fd1c7fdeee0bb7c113
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x15053040300
  | 5, 0 => 0x530402000018828100000161008000005080400000308020000018201000004010480000600204000021040200001082010000040048800006002040000210402000018008100000841008000042098400002105020000080261000008410080000420a0400002104c200
  | 6, 0 => 0x1080000000304000000108200000000c100000004208000000100400000000c2000000002100000004208000000000000000000c2000000002100000000000000000100400000002420000000401000000040080000001404000000000000000000e100000002008000000100400000001420000000401000000008080000001404000000000000000000e1000000008080000001404000000000000000000a100
  | 6, 1 => 0xa10000000000000000021040000000000000000006100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_79 roots_79 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
def pairsG : List (Nat × Nat) := [(38, 6), (39, 7), (71, 7), (85, 21), (54, 22), (55, 23), (87, 23), (38, 34), (39, 35), (38, 36), (39, 37), (54, 50), (55, 51), (54, 52), (55, 53), (117, 53), (71, 67), (71, 69), (85, 69), (71, 70), (102, 70), (85, 81), (87, 83), (85, 84), (87, 86), (118, 86), (102, 98), (103, 99), (102, 100), (103, 101), (117, 101), (117, 113), (118, 114), (119, 115), (117, 116), (118, 116)]
def r1sG : List Nat := [38, 39, 71, 85, 54, 55, 87, 38, 39, 38, 39, 54, 55, 54, 55, 117, 71, 71, 85, 71, 102, 85, 87, 85, 87, 118, 102, 103, 102, 103, 117, 117, 118, 119, 117, 118]
def r2sG : List Nat := [6, 7, 7, 21, 22, 23, 23, 34, 35, 36, 37, 50, 51, 52, 53, 53, 67, 69, 69, 70, 70, 81, 83, 84, 86, 86, 98, 99, 100, 101, 101, 113, 114, 115, 116, 116]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [131354981697030]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x41ebb213
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000ff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x234756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6e9efd56efffff804cffe10ffb3fc3e4f878fffffffffb3f5b7ff76e9ef804c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2e867d56efffff0000ffc00ff80f83e0f878c739ee67f30f5919f72e8670000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa, 63)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(38, 6), (15, 7), (39, 7), (71, 7), (25, 9), (15, 11), (27, 11), (75, 11), (15, 13), (29, 13), (15, 14), (46, 14), (25, 17), (27, 19), (29, 21), (85, 21), (54, 22), (31, 23), (55, 23), (87, 23), (25, 24), (27, 26), (29, 28), (31, 30), (62, 30), (38, 34), (39, 35), (38, 36), (39, 37), (57, 41), (46, 42), (47, 43), (59, 43), (107, 43), (46, 44), (47, 45), (61, 45), (57, 49), (54, 50), (55, 51), (59, 51), (54, 52), (55, 53), (61, 53), (117, 53), (57, 56), (59, 58), (62, 58), (61, 60), (62, 60), (71, 67), (75, 67), (71, 69), (85, 69), (71, 70), (102, 70), (75, 73), (89, 73), (75, 74), (79, 77), (93, 77), (79, 78), (110, 78), (85, 81), (89, 81), (87, 83), (91, 83), (85, 84), (87, 86), (118, 86), (89, 88), (91, 90), (93, 92), (95, 94), (126, 94), (102, 98), (103, 99), (107, 99), (102, 100), (103, 101), (117, 101), (107, 105), (121, 105), (107, 106), (110, 106), (110, 108), (111, 109), (125, 109), (117, 113), (121, 113), (118, 114), (119, 115), (123, 115), (117, 116), (118, 116), (121, 120), (123, 122), (126, 122), (125, 124), (126, 124)]
def r1sG : List Nat := [38, 15, 39, 71, 25, 15, 27, 75, 15, 29, 15, 46, 25, 27, 29, 85, 54, 31, 55, 87, 25, 27, 29, 31, 62, 38, 39, 38, 39, 57, 46, 47, 59, 107, 46, 47, 61, 57, 54, 55, 59, 54, 55, 61, 117, 57, 59, 62, 61, 62, 71, 75, 71, 85, 71, 102, 75, 89, 75, 79, 93, 79, 110, 85, 89, 87, 91, 85, 87, 118, 89, 91, 93, 95, 126, 102, 103, 107, 102, 103, 117, 107, 121, 107, 110, 110, 111, 125, 117, 121, 118, 119, 123, 117, 118, 121, 123, 126, 125, 126]
def r2sG : List Nat := [6, 7, 7, 7, 9, 11, 11, 11, 13, 13, 14, 14, 17, 19, 21, 21, 22, 23, 23, 23, 24, 26, 28, 30, 30, 34, 35, 36, 37, 41, 42, 43, 43, 43, 44, 45, 45, 49, 50, 51, 51, 52, 53, 53, 53, 56, 58, 58, 60, 60, 67, 67, 69, 69, 70, 70, 73, 73, 74, 77, 77, 78, 78, 81, 81, 83, 83, 84, 86, 86, 88, 90, 92, 94, 94, 98, 99, 99, 100, 101, 101, 105, 105, 106, 106, 108, 109, 109, 113, 113, 114, 115, 115, 116, 116, 120, 122, 122, 124, 124]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [104863220762118]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 17
  | 6 => 197
  | 7 => 979
  | 8 => 596
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3fa0173b3e55a491
  | 5, 0 => 0xfec15197fd4fb1bcec8d8c3dda8d8adcca570d68c23fc157bee4cfd3a7dc04879d33c607918d4ed17bba47a66b6515d04a23c2a1352977be28eefc611f1607d41a6a0ca0
  | 6, 0 => 0x4e412a2e4c7820da4c238b4c4be9a4574ba2372c4a213b09494957d244a429454346252742c58a57417e6e253c2cfa5b3b5079193b2059dd3a8bcf713877f93637bc79e536c9f2e135c80148354859ff34e8a0df34cf9f0a3348dbc2334775f5314937ea30d6b87e305a38032e6f416d2cdff24c2c0753bf27a4115726b7b7722587c3ed23b22d21218be161216dfee31d8eb7a81c0a34b51bd99a041826aeb81779ead7162967c615776b9714098d9d12efb31610e217a210de6eb7103f6e770fb05a200edb03a90d6173e70c29b3720c0387810a2f090d09d8b01f09895c8708ffa842074b2f95067b19cb05148af103eb20ac03cb6e3c01ccd3b0015cfde9
  | 6, 1 => 0xa300249aa2d36014a2c454029c3312ff9ad12d669970c30b9930027c9551be4194519f1d92bd268a913154b1907e80cf8f122ead8e58dc9b8e16f71b8b72df238a0293658913937e882b3dfe877434b0872e616886e6ab0684d9356b82be39e98139ce827d16ada779a90338793134e678c10bcb77a6a45774c3903073e030c27225662871d8441471ceec9570e5595f6f9520a06e95811f6c02722e6ad40c636ab1c67b69109b9167ed9ec16766555a669439366669ed6365c52a70654ebf01625ad8f05f93c5ed5dfb25b35d8879dd5cd790175be667b05bbe0abb5b36652d59d2a7ae59975d68591270ca54d16d2854973f19529b9eb052161bb9515480a8
  | 6, 2 => 0xf58c58b1f3a8d51bf30eac09f207aa31ec7e8c0aec646490ebeacdcaea080421e8a6c670e69a245be43bec82e41a2661e3dca053e3739ee0e216ecc0e1d273f6de109766dc96bc08dbd737f2d690940ed618592fd5dc7163d554ae01d39865d9d33698e5d2bf9a15d1f73aefd12d4ba0caf47979c9e3423bc95e398fc683c8b9c5676117c51200e7c4d5a2fdc3730270c001035dbed9ea18be74452dbe2dee77bd6601aabcb95d71bc8cc38db96108cfb8875f85b8217066b7985f9eb73ef1e7b6d10434b621a82eb59dc6fdb53bee64b2b15729b28c0329b1c02771b137255eafe92efbadf4fb33ad8ac8a3aaad2921aa760a6da8566f43a7a59801a3e55b6c
  | 6, 3 => 0xfbd119b5fb7b5a37f85c58b5f7667ea7f60da144
  | 7, 0 => 0x12b8d41c12a520101246b2cf122f385d12054a6511b81b0610ffd79210fcc8a6109ecf341072f9df100a20cb0e9b52710e8866b00e779e8b0decb02b0d93936a0d1d99450c7135af0c50b1400c110c300be00df00bda75390ad93abe0aa9374f0a43a2c80a1aece3097f320209744d750959526e09380fd4091f22d808d238bf0863fbfc082dc8af07a31bb806fb036e06f20f9f0684c43f06702c4b060a6a3f05ee62f005adbcb60559d884052a474c0519b25d04c274a20484cc9b0410624903d14905037b8987037872b203460249031902ed02d6b597028a82f801eaee5601a196cd0197fbf4017659a2014b17eb010daddf00e34541006590fa00166312
  | 7, 1 => 0x24e08d722461f7992460eddc24193e0124115f1d238a0ac22383cc20237cdf752346489622b6e41b228d49a2227d3eb22279f790225eb2ef225748af21fd6c7421b7397b20cda5c420a9d5a3206a95232014f6c61f84e77c1f6fd2271f65482c1ed7b4ba1e9ac82f1e99ebb21e2997161dc537cc1cf3abc81ceaccc41cbc460c1b02b2151aefe2661aa030a61a48036e19dea58d19a3723619863d8a195e111b18de9e0718c6294d18a974001801f32918015bb617e512a017d3959d17b0897017055526166030cc15ff762c15bc0b7815337ec514f4eb6414cd0b91144f6df0141844ef13ee706013a9910b1390db40138e4896135c295e130cb9c812e27198
  | 7, 2 => 0x32f5492732a63d723289be9d32607e9c32272b72321ea966321b92e731cb1f32312324e63102568a30e893b330c1874830b568b330a7b316307d7e7c30773b9f2fa77c282fa440a72f2ce4cc2f1646cc2f0fa6db2e93880f2e678e912e64d3412e50538c2df7d7e62df53f622de2370e2d80326f2d3c4e342cc663a72c6d3d172b4d2cc72b30777a2b2ee6b12b1009f72ac2e7ca2a994cca2a95d5372a885f302a00a3aa29f70e1b29689b07292dc61e28e7c89828e7344628e452cd28727a4427b73d8827a5992a27612f0a274327e326cadba826c263c026b2557d2642c9d92631db7926046e40260218c6258e4f99254d36b0252bac0a252a219f25099148
  | 7, 3 => 0x47013f2e46a86dbe45b4270444f1f742446036eb442d29ab43b84ae543b57b9043525bc6434e2aa442e5da0542c9e34242c406de428bfec1421dfd194211d0224201ef9441f503d84141199a4128b85840c821be40adcddc4009abcd3fd12bfb3fcf42193fc732ad3fbca9353faa9b8c3f0ca2f23ef440913e9a097c3e87bd2c3e06d4c33dbcee893db849913d28969b3c1464d73c0adfaf3bd957e83b6530db3b1a1a5b3a6329b33a236c5939e832843949673a39260b2a3890b861383f92aa3816d6ff36d08ad836b91acf36ae235836a9a6e8369876433675ac15366f70bd360fe9903601a23235a6f5cd35a2157635001e8d341521d833ef508433d34bc1
  | 7, 4 => 0x586e969a57f32f0757acf5a35795859a577cac4657725e5656c305e956a9b6db562564d95574ae3e5532aa7a5521daff54d09c78548f24ef546871925425533753e19c91538e5d68538cfcff531b31dc53101f2552423dc351b4b41951b27c0b515ffe6f5143c95d513c83e7512fad3350bc801850984c775014689250068e5d4fa73e7e4f9b58fd4f746b474f56601e4f4bf2ac4ebea1d94e80177a4deac8fa4cdeec904cbe08404ca853ad4c8d340f4c81eae24c761c6b4c3f78af4ba1a81c4b6981fb4b17bbdb4b172e7e4ac5b9a74a9e4dc54a6f94cf4a172c4a4997a7f849760394491f79bd48eba98648d1af4748ce69e54896ed0a48404e5647f67d0e
  | 7, 5 => 0x6c591f526bdbbe3f6bd368986af397156a33f91d6a1c891469d59c8969c052b06998238368e878f868e44eaa689db7bd6884e64b686eb7e967d8a0c967a635d2675bd69466fc8cd36669ed6365d6f4c06524d4b464bc865664b2fce36494b5b0647e4f746401096263d279b5636292ca6348960b6212ade961cfb4d66145a55360d8711c60ad96c66031098f5f22052f5f1fa8305ebc5bb65e8fdea55e542e935e2745f25e0501665df085755dd1373a5da43b845d3e28165d0ea0995d0cd2355c1d86c65bff5dc45bf3cfaa5bc1c96e5b5bdba75adb56825aa9b1995a7c5bdc5a25d2055a04736659ed3ecd59775ad4593f69f9592f713858aed3c858990b0c
  | 7, 6 => 0x7d6d98b07d5f779a7d37ed3a7c5fa1537c3d279b7bfd909a7bf0e1537b7562417b6057077b18f47c7afae88b7a078e9c79aec8e67959983a793b97007928cf12785df83a782b5af078273e6277954ff0779110357787a428775423aa771bb92a7718e9d57713c9a176ba1dcf76b9ebd7768628ac7654765275f9ddf475ad0743758401bd757b32347538ef81745316ca73f4cb4673d7b1d0734f529a72edbd6672d43bb37283b9a1722f1a60719b27fe70e28eb7708c04e0704e8156701b8f387001187e6f6cd7e26f4b11c16f31fbc86f0d8bb36eb8d1a76eb3647f6ea48a406e8a97e06dae46df6d925d156d035f566cd8ee756ca19e846c8ea5546c8a5b1b
  | 7, 7 => 0x8fe4f7088fca54f38fc166988fa3ac108f7464008f599bbe8e8366e68e58dc9b8d9ed34a8cd964bb8ba7fbe18b354c5b89e1cbbf89da4aa789703000895246698951777288dc4f82884a06e788340abd88204b1f87e6404787cf0516877ec3c38702051586ac4597868e9052867f203585ec700985a3ed95853724fc8505c93884d63ca3846045eb8406884283f17b0283e9d2f583d55b4e83c1538f83adc4538395fa128323c8358307df4a82ef797982bdd06b82af60f18251d1848224bef1820cfafa8159c9f081076e80806bd010805f57a7800163fe7ff442707fb9bcc77faa3df27f16c98d7ed13a357e98b55d7e3f97697e36f1407e0913087e00cc3d
  | 7, 8 => 0x9d9ead6b9d693aad9d61c0e09d1992669ce38a169c55b0849c54ffba9c542b6c9c3312ff9c0f5a179bfd82819bc095f69bbaa4799b7059d79b14c1819ae145809abf44d99a4c25ca9a1f04419a19798f9a1511b9993a630598ecc78898e7a1de98b9045d98452dd99839e978981e741997fdc7a197ed280797ad9c0c979656a2976d4102975a9ed2970002bf96579cff961fefa295c2828c955ff46d94fee83894ba47e794b41c9b943093a2942c42a293f5d1c193c5aa7593bbe41592a18dff927c1af59240c041921ab92b9202c2b59199fc1391560a88914b90ad911fb8d790bdb450909f7c4c9056981d90356a2a8ff1716e8feda4478fe67b148fe54658
  | 7, 9 => 0xac2bc307ac013418abe58abcab9240a3ab43a513ab1a4f76aacd5d7caac48352aa5c049caa1d5a1caa142578aa09ed8ba9f7702ba9f31fd0a9eb243ca9d255d5a999d69aa960d11da914f507a8dea079a872fa8ea8564541a84c7657a8492c8aa81b405ca80442f3a7cb11f7a7732e94a73b2015a71b6004a6c8dad4a67cd53ba5b70c88a5329aeaa51ec3d5a4989ef3a48540f7a458f83ba3a99f0ca357db3ca345b2d6a2aad637a257c8cfa1e8076da1d8d538a1d49452a178d46ea15a5326a13bc272a12ecd69a0d0ad3ba0aa0458a01b88d49fa377959f3a78fd9f3227b79f2dd7079f121cf19ee8402f9eb96a409e5979699e36c5729e209e769dede79d
  | 7, 10 => 0xbddcb51cbdaba304bda6d551bd2f0dafbc7a234abc76de93bc74fcc6bb98cdc5bb704ebaba3d9ccfb9ff00ceb9c93253b9af5be2b9a02ccdb99cdd83b951b987b94fde4eb92198a4b8af2b35b849abcdb7a1f54db7599c14b73af671b736e016b732f888b720f2d4b7103733b70e004bb6a0808bb67350c7b61d94e1b5c738d6b4af6017b40f1e9bb357b0b5b33107d2b2df2d80b2d4fcb7b2b65ccfb25789bbb1e8ccb3b17be717b132cff3b0b8af4db07fffe4b0616476b03607c1afe7e7ddafcdab28afac493fafa095e0af99b542af631256af153b88aee82f74aee31881ae54042aae46bcf3ae41a7f3ae06a299adf3dd7dade30ffcaca07d09ac52b293
  | 7, 11 => 0xcecab364ceb9b6ddce88f500cdf675b7cd88a925cd7fd6fccd787ffecd679067cd3bf0fdccd5d24dccab5ddbcc5279eacc5035cdcc439624cc2b06fccc026b57cbedf5bbcbd66547cba89c1ecb8a6b6ccaf0a123cad0af47c945605bc92a11b8c8844109c85513e3c822b352c7e6726ec75de5bbc6fe681cc6d4cfb4c69f22c8c671ebdfc649634ac6454784c5c6048cc5bcbad1c5814d8dc5688aebc56630fac55b617cc53766f3c506b13dc32a61c8c3272f9cc2ed6545c2ed5498c2dfd697c2d5e48fc2836af4c1ef4465c1e6d52bc1d2ab33c18604b2c176374cc16ce0f6c110aa9ec05952abc02f8b6bc0219fb6bfee87bcbfc77b96bf48003bbf3e9b05
  | 7, 12 => 0xdcd42ee6dbc9c71cdbac77cadb8b9fa6db6756b3db42b893db15adefdb126aabda7e6333d9c529f5d9c403e7d97d8e5bd8eccab6d8cb9a38d7fc0d38d7a90c3ad7a57b10d7a19b35d74fbb92d74b9fccd745c90ad71a8fb7d6e6c563d6d47a9fd6bdb90fd685bb76d654ba97d643a4f7d633f60ad5f5e429d5ae3316d570af8cd53a5323d4fd1220d4fc1c9ed4e8f5f6d4a27a0dd48df76ed47a4332d40d082cd3cf84a2d3cdb155d39d8d9dd3984e2ad381203dd317b4a8d30cbe06d309f4ffd2f4a8c9d27c8f94d15e68dfd157af5fd14922ded14381a2d00da812d008803ecfe29404cfd514a5cfd24550cfb91ec9cfb82fdbcf87cb7fcf407144cefde20d
  | 7, 13 => 0xeb744675eb73ce30eb3759eaeb1bcae4eafa1bbcea8d4e61ea2c7e8ae9d91452e9d6bf0ce9d2a346e9c6fc6ce9903d83e9819e2ce97b99cce9783526e95de944e9094971e8faf1cee8e381c5e8e2c26fe8c2f7f4e8c03e6be8a2ac88e8a13d9ce89fd68fe825346ae7ed01dce7dad2e7e7d186bee7bf7392e759c6e4e74610a4e74256dbe71bdb8de6f19e3ce6036a68e5ef4e3ee549403fe503930ee4d4099de4cb9d88e4c9e5cee47579c2e36d6b55e2f3959fe2989782e270f368e1ffafa9e1917d1fe17bead7e16a10dee1693461e16874dae14cbadce135bd76e0f770d9e0a27d38e00c9e04dfc27458de6b731addbdbc29dda7b50cdd568e15dd55e97f
  | 7, 14 => 0xfb4a58f8fb3a3c78fb284116fb0edb59fb0d6c6dfac60c00faa06856fa63eaaefa61d661f93d4a80f9207102f905cab7f8cf0298f88a6de2f87651b8f7e9be82f7cd0935f75b0d17f72cb833f6d31acff6d24ef4f6c3bb14f6819ca5f6150826f604f7c3f5e2b1dbf5dfe286f44186f1f43eb79cf3e928d1f3bcc0f0f37f3d66f378a054f33ae923f2721a6af25253aef1fdc921f1fb92f1f19ff405f1910b3ef1125685f0befecff0af8180f05a6807efc8a02fefaf3afbef52fd91eefdf988eed4f82aeec41471ee5c41c7ee232b98ee0badebedfb81e6edb5ee6dedb1d2a7ed8889f2ed784389ed4b5bdbecb2d012ec59ea74ec3446d8ec1a55b1eb84bb7b
  | 7, 15 => 0xfff47b90ffd52eb8ffcfb59fff99fb1eff39d38cfea8a097fe833460fe4105c2fe0bbef5fdbd80e7fc699d43fc558119fc419340fc1740fdfbc97687fbaa49f4fb8a318efb7fd8bffb7b65c8
  | 8, 0 => 0x1a23b76719adf71319056fde1804c8c51795e897166637bb15ecdf7b1526407d14e4c63813e03d4013b9b29913172ba712d340b4127e08431203cd3d11f56dd811aa665d11a79e7d11a74fbc118dea88100673930fd78a7a0fccaf800fc3b1df0f3fa5900e38caaa0e0eabe20dcb36fc0d9f356d0d82bce40c5d09e50c0d30c80bfe0a830bc0d1c00a6e173a0a39349c0a1fa6d609de22d109d68ccf098434f40977b66d0833f08107db97c807c4f17b078c2302074f616d072f7f9a06f1fc10068a0226053879fc04dcbd2404c063540449746d03b7b65302bc143602aad2c5029f3d030262d4770177affb011ae94c00e34df100ddf2a3004957c700274461
  | 8, 1 => 0x353ad8eb33b6820b3396ca9332f7a6263229dfa731cd2cc23152d1b930ef0df92fc98a532fb62c572ee480802ecb0af82e5ad0f42e4d59812e47492a2dc2dfc42dbc729b2d9c2f0a2b1fd4852b1385c82ace008a2a6313172a4383fa29cf5f9a29bd37e2298a64c9292cd5a028e43b1e28a63d6f27dadb48277001772763fe5f27612f0a26eb8fd92629e4ba2617efd52617deba254a64ef25050bbd24ebbc02237cdf75234f5f79224ab5592240676920d44a1520caa210209f677720413c611eeccf751dedaf2f1dde28381d4ba48b1d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1b87837d1b5837d81b3c53961b23c1681a7c3e521a64ce49
  | 8, 2 => 0x4f47666b4f23b3f54ef8d9b44ea4dd984e1ef0d14c197ce34beff0934b68370a4b4e8ead4b078a0e4b035ec64a3e12424999d4f8498e80824982a83a48dc8e644751ba5d4732c7a14719203d46710d20466ebc01465f8381460f73274553225e454ab35b44fac76444fa1db34210a9cf416b83fa4167fe0c4129e34b41063c8740fbaa5140c7e70740bb7374402ec0493f9f9cd63f87c6973f6bf1183ef803273ea9d6383e95daab3e1d5bad3d6e44253d5b38783cecc7523c5a87423bef7fd43ae9984b3ac240543a93fdb63a5d6d8d3924c8dd38e1339038b59803387c4ff238116a7337839df3375cae673758d8c136703f8936650291360b263135c8138a
  | 8, 3 => 0x6ddf9bf86ddf391b6ccba2d86cc2687f6c2af9786bdfc9916b4ae0fa6a0030ca69982383698745fb6801e399670c27f9668492776673a3f3658d4dec6589e6d065386bc5650d0185640b0b2163edca6b639ff5ea63794d07632cf89862ec7d2c6256236e61aab76f6123ef4760a19aec5fe8db155f7d37875f0070025ec335395e89ed285e76f40d5e48a0085df314645d220a4f5cf92bd15ce8c23e5c746d025c09abb45b74ce775b642e405b24a1305b104e755a659f5159966aca5926e5ae5783654a573356b757071c3856f6dacc56e4d51856c51a7055ca6f1f547a381d54686e2a53064a7252f4ce4052c743405169f3c250a5f51e5091ad404fd86023
  | 8, 4 => 0x8552cf1785096e7584a4eb0984973b66847d64f584554d6184515c6283f51b8582bdd06b82912c53821748ea81825f168171cb7680761e008059a252800163fe7fd0a08c7f4627427f3218677f07cb617eb1fcf27eb028c67e66cd0b7e439ce07df89e587dc0c5337dbe67387d7af2fe7cacc4a47c987b027c5139427bf0e1537be06ce07b560a617b4f81ea7b18f47c7b0f0db17b0689127b0410d47a72d59579eac4a4796de2c778a39994789c2ad6781bbe887703944875ae762f75a33844757c98e97579939174c128e3744b2fc673f2d57472991b0a7276fc04724cc6ed722f1a60716e180b6ffad12e6fe72bac6f9045706f534a0a6efb5b9c6def1a86
  | 8, 5 => 0x9f7083209f665d639ea809f79e3da5289ddc40279d99e6009d88b8ae9cbba7049c2db8489bbc13659b8730c79a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f991d9b8b988a940b9856c76d980b97869710f95096d0746a96bfd52d95bd1600954bd8439415222e936e5d7d932fa2ac92e93b1e92e0a5cc92b76c1d92251e7691b25613916cbbed90bdf75290bb5efa9016997d8ed83cbc8dbb17a38d9ed34a8d8d8c8c8cf9d90f8cbc55858c922fad8b44b64e8af104c38acae67e8a59084f89b41fc0898adeb0887fc3178879ac178844526d8836d176878f7c00878bfb7786fa61e786ca8c498679d8ee863e57cd85f6784b85e7037d
  | 8, 6 => 0xbd803bb0bd65de7abd501a59bd29a123bd248dbdbc6ee0c6bbe65413baf17c84ba6412eaba5dd02cb9a197a3b995bea1b94a71c2b87c35b6b7304f88b6b87180b5f3d32ab38e477eb29d1a79b21419b7b1fbc708b12b8a76afe6373aafb0ccd5af8218c1ae7733f6ae54042aae13f666adeac070ad3efc7bad2b887face824dbac98ce43ac857047ac5f8632ac0707d9ac03c689aba938e9ab70864bab623f55aaaa1b96aaa0bd87a8be96eda854886da8249728a7d6ccb2a787170ba7325707a707e295a6c36e48a69ea38aa641cd3da5979a20a4219285a4050625a3cc046ea390573ea23e0734a22ad984a111ae0aa025d6c4a01ea369a011c4b79f805950
  | 8, 7 => 0xdbed6b78db9cc1d4db9571fcdb78bcafdb22e5a3dad0a465da67c8b7da3e4308da3bba91d9d7a6ccd980a4dad9695b84d92f797bd8bab93ed8a058a1d76b586dd744e4e4d7202886d6d9413cd6ae1703d66023efd5a17579d4029aa7d3cc1155d3360f72d3261dd9d2ef6187d18f0176d0cad57ccfece1f4cf539ec1cf476480cf1ff9efcee30d64cd75390ecd3bf0fdcd12eb77ccaea0ebcbf8a2e1caa8a944ca2f2fbbc9317ce4c8e4a6bbc88e04d1c7b2b977c78e6c5ac6961c3bc5abd254c53d3099c4fea445c3cac511c3c94e1ec31a71ffc2838668c23db30dc1da9248c1c961a3c05ae385bf203be4bf043721be4d4679be46a967be3cff8dbe33af47
  | 8, 8 => 0xf967bef2f932dc54f8df323ff70383bcf50052a3f4a87c20f43ab31cf4062968f3b5d1abf3481209f1a19d78f198e4bbf16dda4df11ca230f110d2ecf0c94cbff08bbb4af023cf4bef8f5aa1ef602a22ef463ff4ef3c85c6eee74714ed85d66ced407379eb9a0147ea52f08fea3ddb3aea3077b9e9c11186e991ac6fe98519f3e95cc9d1e955a311e8509b6ce83dbd95e815afe5e7b46f4be7919837e682d354e646e807e5b9d19ce5b3348ae48b24f7e454469de3db6be9e2b31bb3e1f3f149e1daa23be1693461e145aa89e071b020e052c65fdffc3c88dfc2f477df752a01df333469df1d7703ded08536debc7973de410a85dd836026dd3decbedcae7700
  | 8, 9 => 0xff1600c5febd5997fea82cddfe803dfafe1aa226fdcbb131fd95197efd78f5a3fd2dc5bcfcfd74c7fcf53485fc481500fbd7cab9fb8c9ad2fb7f6cb6fb4c7a98fb443382fad91c3efa8ae9a3fa3b72c5
  | 9, 0 => 0xfbb07c3ff1b3c92fd54d50f2d292fa8ecd3d5fe9cd087d4bc56e85b2be137c31b777c4cfb398956eb2f317faac905a35aa83b7faa11191f49222e770904481bd900b39ac85e9baae803527296aa615616992b6f75c4f4d0e586cdc5d506e1bf94328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba325f8e1f31caa44b30be63352efa42272eaf124015d5932113753dcd11f2fca40ebf39420c51f0e9
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00cccccccc00000000c0c0c0c000000000aaaa8888aaaa8888aaaa8080aaaa8080f0f0f0f0f0f0f0f00000000000000000ffff0000ffff0000ffff0000ffff0000f0f0f0f000000000f0f0f0f000000000ccccccccccccccccc0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0aa00aa00aa00aa00
  | 0, 1 => 0xcccccccc00000000cccccccc00000000ffffffffffffffff0000000000000000fffffffffffffffff000f000f000f000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f0f0f0f0a0a0a0a0f0f0f0f0a000a000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff000000000000000000
  | 0, 2 => 0xfff0fff0fff0fff0ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafaf0faf0faf0faf0aa00aa00aa00aa00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aa00aa00aa00aa00aa00aa00aa00aa00a8a8a8a8a8a8a8a80000000000000000ffffffff00000000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xffffffffaaa0aaa0ffffffffaa00aa00faf0faf000000000faf0faf000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffffccccffffc0c0ffffc0c0fffffffffffffffff0f0f0f0f0f0f0f0cccccccc88888888cccccccc88008800aaaaaaaaaaaaaaaa0000000000000000cccccccc88808880cccccccc88008800
  | 0, 4 => 0xeeeeeeee00000000cccccccc00000000fafafafa00000000fafafafa000000005f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f0000000055ff55ff0000000055ff55ffff00ff00ff00ff00aa00aa00aa00aa00cc33cc33cc33cc33cc33cc33cc33cc333f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ffcfcfcfcfcfcfcfc0000000000000000
  | 0, 5 => 0xeeeeeeeeaaaaaaaacccccccc00000000ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffa00fa00fa00fa00fa00fa00fa00fa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f000000000fff0fff000000000fff0fff000000000aaa0aaa0aaa0aaa00000000000000000
  | 0, 6 => 0xcccccccccccccccc0000000000000000000000005555555500000000ffffffffffccffcc00000000ffccffcc00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e088888888888888888888888888888888ffffffff00000000cccccccc000000000055005500550055ffffffffffffffffffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 0, 7 => 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5fcfcfcfc00000000fcfcfcfc00000000ffffffffaaaaaaaaffffffffaa00aa00afafafafafafafaf0000000000000000eecceeccaa00aa00eecceeccaa00aa0033333333333333333333333333333333ffaaffaaffaaffaa00000000000000000f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f
  | 0, 8 => 0xf0f0f0f0a000a000f0f0f0f0a000a000eecceecc00000000eecceecc00000000f000f000f000f000f000f000f000f00000000000ffffffff00000000ffffffffaa55aa55aa55aa55aa55aa55aa55aa55ffffffffaa00aa00ffffffffaa00aa00cccccccc88888888cccccccc8888888855555555555555555555555555555555
  | 0, 9 => 0xf8f8f8f8f8f8f8f80000000000000000fafafafaaaaaaaaaf0f0f0f0000000005555555555555555ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ffc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0ffffffff33333333ffffffff3333333355ff55ff55ff55ff55ff55ff55ff55ff
  | 0, 10 => 0xffffffff00000000f0f0f0f000000000ffffffffaaaaaaaaffffffff0000000000ff00ff00ff00ff55ff55ff55ff55fff00ff00ff00ff00ff00ff00ff00ff00ffaf0faf0aa00aa00faf0faf0aa00aa00ffffffffffffffffff00ff00ff00ff00c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0cccccccc88888888cccccccc00000000
  | 0, 11 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ecececececececec0000000000000000fff0fff0fff0fff00000000000000000555f555f555f555f55ff55ff55ff55ff00000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 12 => 0x303030303030303ffffffffffffffffff00ff00ff00ff00f000f000f000f000aaaaaaaaaaaaaaaa5555555555555555a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c0c0c0c000000000c0c0c0c000000000aaaa8080aaaa8080aaaa8080aaaa8080ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc033333333333333333f3f3f3f3f3f3f3f
  | 0, 13 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3fcf0fcf0fcf0fcf00000000000000000555555555555555555ff55ff55ff55ffeeeeeeee00000000eeeeeeee0000000000000000cccccccc00000000ccccccccffa0ffa0ffa0ffa000000000000000003c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 0, 14 => 0x66666666666666666666666666666666ffffccccffffccccffff0000ffff0000ff00ff00ff00ff0000ff00ff00ff00ffe0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c05a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5acccccccccccccccc3333333333333333fff0fff0fff0fff0fff0fff0fff0fff0faaafaaafaaafaaaf000f000f000f000
  | 0, 15 => 0xffff5555ffff5555ffff5555ffff55550000000000000000fffffffffffffffffafafafa00000000f0f0f0f000000000aaaa8888aaaa8888aaaa0000aaaa0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f000f000f000f00099999999999999999999999999999999
  | 1, 0 => 0xff55ff55ff55ff55ff55ff55ff55ff55ffffffffffffffff5555555555555555ffffffffffffffff5500550055005500fafafafafafafafafafafafafafafafaffff0000ffff0000ffff5555ffff5555eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeacccccccc88008800cccccccc88008800f0f0f0f000000000c0c0c0c000000000
  | 1, 1 => 0x55505550555055505550555055505550ffffffff00330033ffffffff00330033ff44ff44ff44ff44ff44ff44ff44ff44eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaf00af00af00af00af00af00af00af00dddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 1, 2 => 0xc8c8c8c800000000c8c8c8c800000000ffffffff0a0a0a0affffffff0a0a0a0affffffff33333333ffffffff00000000ffffffffffffffffaa00aa00aa00aa005050505050505050505050505050505000000000ffccffcc00000000ffccffccfafafafafafafafa0000000000000000ffffffffffffffffffffffff00000000
  | 1, 3 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cbbbbbbbbbbbbbbbb0000000000000000ffffffffffffffff330033003300330000000000000000000fff0fff0fff0fffbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb2222222222222222222222222222222200ff00ff00ff00ff00aa00aa00aa00aaffaaffaaffaaffaaff00ff00ff00ff00
  | 1, 4 => 0xaa00aa00aa00aa00aa00aa00aa00aabb00bb00bb00bb00bb00bb00bb00bb00eeeeeeeeeeeeeeee0000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffff0505ffff0505ffff0505ffff0505cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 1, 5 => 0xffffffffccccccccffffffffccccccccffff5050ffff5050ffff5050ffff505000000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505ffffffffffffffffc0c0c0c0c0c0c0c00000000000000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa00000000ffffffff00000000cccccccc
  | 1, 6 => 0xf3f3f3f333333333f3f3f3f333333333ccccccccccccccccccc0ccc0ccc0ccc0ff00ff00aa00aa00ff00ff00aa00aa00cfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fafafafafafafafafafafafafafafafafccccccccddddddddccccccccddddddddffffffff0c0c0c0cffffffff0c0c0c0cf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 1, 7 => 0x1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f000000000000000000ff00ff00ff00ffffff5500ffff5500ffff5500ffff55000000000000000000fcfcfcfcfcfcfcfc33333333333333333030303030303030ffaaffaaffaaffaaffaaffaaffaaffaaffffffff11111111ffffffff1111111111111111111111111111111111111111
  | 1, 8 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a05555555555555555550055005500550000003333000033330000ffff0000fffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030ffffffffffffffff1111111111111111ccccccccccccccccccccccccc0c0c0c0faf0faf0faf0faf0faf0faf0faf0faf0
  | 1, 9 => 0xf1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1ffffffff30303030ffffffff30303030cfcfcfcf00000000cfcfcfcf00000000ffffffffaaaaaaaa0000000000000000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccc8c8c8c8c8c8c8c803030303030303030303030303030303ffff4444ffff4444ffff4444ffff4444
  | 1, 10 => 0xffffffff0f000f00ffffffff0f000f00ffffffffffffffff000f000f000f000fffffffffaaaaaaaaffffffffaaaaaaaaffff1111ffff1111ffff1111ffff1111ffffffffffffffffcccccccccccccccc00000000000000005555555555555555aaaaaaaaaaaaaaaaaaffaaffaaffaaff55555555555555550000000000000000
  | 1, 11 => 0x33003300330033003300330033003300fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffff000f000fffffffff000f000fffffffffffffffff4444444444444444fffffffff0f0f0f0fffffffff0f0f0f0cccccccccccccccccccccccc88888888eeeeeeeeeeeeeeeeccccccccccccccccff00ff00ff00ff00ff55ff55ff55ff55
  | 1, 12 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff03030303ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffff0055ffff0055ffff0055ffff005500000000000000003333333333333333000f000f000f000f00ff00ff00ff00ffff33ff33ff33ff33ff33ff33ff33ff33
  | 1, 13 => 0xffffffffff00ff00ffffffffff00ff000000000000000000ffffffffaaaaaaaaf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f500000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0eecceecceecceecceecceecceecceeccff11ff11ff11ff11ff11ff11ff11ff1155005500550055005500550055005500
  | 1, 14 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaaaaaaaaaaaaa8888888888888888ffffffffffffffff0505050505050505ccc0ccc000000000ccc0ccc0000000000000000000000000ffaaffaaffaaffaacccccccc0c0c0c0ccccccccc0c0c0c0c00fa00fa00fa00fa00fa00fa00fa00fa
  | 1, 15 => 0xff00ff00ff55ff55ff00ff00ff55ff55f0f0f0f030303030f0f0f0f030303030aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa80a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0acccccccccccccccc8888888888888888cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0f0f0f0f0f000f00077777777777777777777777777777777
  | 2, 0 => 0xfaf0faf0faf0faf00000000000000000ffffffffffffffff505050505050505000ff00ff00aa00aa00ff00ff00aa00aa37373737373737373737373737373737f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaafffff00ccffff00ccffff00ccffff00cc
  | 2, 1 => 0xff50ff50ff50ff50ff50ff50ff50ff5000000000ffffffff00000000f0f0f0f0aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa000000000fafafafa00000000fafafafa00330033003300330033003300330033aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffff5555ffff5555ffff0000ffff0000ecececececececececececececececec
  | 2, 2 => 0xffff000fffff000fffff000fffff000fccccccccccc0ccc0ccccccccccc0ccc0ffffffff22222222ffffffff222222220f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a33333333777777773333333377777777f5f5f5f500000000f5f5f5f5000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c32323232323232323232323232323232
  | 2, 3 => 0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88cccccccccccccccccfcfcfcfcfcfcfcfcccccccccc88cc88cccccccccc88cc88f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0cccccccccccccccccc00cc00cc00cc000000000000000000fff0fff0fff0fff0ccccccccc8c8c8c8ccccccccc8c8c8c8a0a0a0a0a0a0a0a00000000000000000
  | 2, 4 => 0xf000f000f000f000f000f000f000fffff8080ffff8080ffff8080ffff8080f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffff0055005500550055ffffffff0f0f0f0fffffffff00000000aa88aa88aa88aa88aa88aa88aa88aa88ffffffff05050505ffffffff05050505
  | 2, 5 => 0xffffffff33003300ffffffff33003300aaaaaaaaaaaaaaaaa000a000a000a000ffffffff00000000ffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ff55ff55ff55ff55ff00ff00ff00ff000000000000000000fafafafafafafafa0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
  | 2, 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffffffffffff0000000055555555aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000000000000000000f0f0f0f0f0f0f0ff3f3f3f300000000f3f3f3f300000000dddddddd00000000dddddddd0000000033333333222222223333333322222222
  | 2, 7 => 0xffffffffffffffff0303030303030303ffffffff3f3f3f3fffffffff3f3f3f3fe0e0e0e000000000e0e0e0e0000000000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f00000000eeeeeeee00000000eeeeeeee00ee00ee00ee00ee00ee00ee00ee00ee555f555f555f555f555f555f555f555fffff0000ffff5555ffff0000ffff5555
  | 2, 8 => 0xc0c0c0c000000000c0c0c0c000550055005500550055005500550055fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0333f333f333f333f333f333f333f333fffffc0c000000000ffffc0c00000000033303330333033303330333033303330ffffffff00000000ffffffff33333333
  | 2, 9 => 0xf0f0f0f0f0f0f0f000000000000000000003f3f00003f3f00003f3f00003f3fffffffffffffffff333333333333333333333333333333330000000000000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5cccfcccfcccfcccfcccfcccfcccfcccf0000000000000000eeeeeeeeeeeeeeee
  | 2, 10 => 0xfffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00fcccfcccfcccfcccfcccfcccfcccfcccff05ff05ff05ff05ff05ff05ff05ff05cc88cc88cc88cc88cc88cc88cc88cc88f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffffffffffffffff0f0f0f0f0f0f0f0f
  | 2, 11 => 0xaaaaaaaa88888888aaaaaaaa88888888faaafaaafaaafaaafaaafaaafaaafaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000000000555555550000000055555555ccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0fffffffffeeeeeeeeffffffffeeeeeeee0000000000000000cccccccccccccccc
  | 2, 12 => 0xfffffffffff0fff0fffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffee0000000000000000f0f0f0f0f0f0f0f0ffffffffccccccccffffffff0000000000000000333333330000000033333333ffffffffffffffffeeeeeeeeeeeeeeee
  | 2, 13 => 0xff88ff88ff88ff88ff88ff88ff88ff88fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff
  | 2, 14 => 0xf000f000f000f000f000f000f000f0ffccffccffccffccff00ff00ff00ff00ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffff00ff00ffffffff00000000
  | 2, 15 => 0xfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0000000000000000ff00ff00ff00ff00ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00ccffffffff55555555ffffffff55555555
  | 3, 0 => 0xffffffffffffffff8888888888888888fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc00f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffffccffccffccffccffccffccffccffcccccccccccccccccc8080808080808080808080808080808000ff00ff00ff00ff0000000000000000
  | 3, 1 => 0xffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0cccccccccccccccccccccccc00000000
  | 3, 2 => 0xffffffffffffffffffffffffccccccccfffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x38180a0440180802004
  | 5, 0, 0 => 0x1874040a04a8700e060b0114060b0504c32a030d808140050880c200100280c201a09865406100c0001ca07080180a0e50185c04010b280c160a0003942203008582aa1101850261250881c020502281c200f02839406020682818a030582812085
  | 5, 0, 1 => 0x30806812085
  | 6, 0, 0 => 0x1700c200a0986582203050005a0e6018b0040a158398061015028261960181c04140b0818062908028261960880c200a098a1806100509c2619601898200a09865806020504c4a0e6018401413120658061001028461960880c20220b0398220303858422060f80c200a000398061e0802826196
  | 6, 0, 1 => 0x880c1413168f180610050bc260e601840760a098658061001028120860185c360205059822030804c743960880c2816098818220303858703760184014131b0658063508028261960880c2e1000859822031a04c660e601840143209865862110184014136088c0200a0986580610050bc26196
  | 6, 0, 2 => 0x2480c200a0986582203051205a1960191c14131583980610230282619601840140f000398062616028560e6018088a0a060398061005000880e60184004131d0658220308028860e62100c20131d0658220308104261960880c0e142008182203038287e0e6018f8200a0986587a030802826196
  | 6, 0, 3 => 0x880c36100500182203081442619601808142b240398061005140261960880c0e140b13d83807080182c0e6018409c0a0986589a1101828262d60880c281626081822030812c261960181c04010b0118060a0784c5a196088c00e140b08182203081282619601828262d22065822030808c74196
  | 6, 0, 4 => 0x880c0e0120011822032c0d0660e60880c14140003980607080682c0e601840140f240658062922828180e60181cae010b0118061005120881962b00c20131d0658220308028aa1960880ca80a0b0398220308024740860194c200a09865806520e808141660181c7c140b081822030085826046
  | 6, 0, 5 => 0x181cbe0a2f03982203038502c5d60880c200a049718220308028b60e601808141315865822031612c560e60880c200a09849806100504cb41962680c200a0784d89a0308028264460181c02060b01180607079642c3761e80c200a048218220308028000e60181cb216220dd89a110184014486
  | 6, 0, 6 => 0x1808141316865884030504c5a1960880c281332039892030804c741960181c28630b0818220708028c41960880c2061098658061001028000e60880c3a10050258220308028263c60181c201a0483980607058282c0e60880c0216260118220303858c00460880c1413168e582207080280a0e6
  | 6, 0, 7 => 0x880c200d050318061e0504c560e60184014133506589a11018401413601840140f098e5822030802826696018401413220e58060705828120e6018408e0a0986582207080040a0e60880c1423168658220303858d00e63384406070a0598220308028901960880c206605025822030384014656
  | 6, 0, 8 => 0x880c1474098658220308000740e60184014232206580607011642c3760880c0e0a398398ac030504c5a1960880c0e100b1c982203389c01416601808de0a0983982203039b82c0e60880c1409168218061001028901960189814131583982203038502c6d60880c200a36021806103582826196
  | 6, 0, 9 => 0x880cf41409865822032c858263760880cbe0a0986582203039e4021660880c0e103c0398067101034141660880c0e103b83980607078502c2060880c263a168658227603840140960181c28162208182203080282c7562680c20020504d85c030504c5a1962690806100504d806100503c46196
  | 6, 0, 10 => 0x880c20481d065822032504c560e60880c0e10008258220322984180e60880c0e59200dd838070803c2c0e60880c0e140b049806100503c120862b00c200a2406580602098ac740e60184014092202182203038282c7b60880c680a098658060729828560e6018401e13198658221005188260e6
  | 6, 0, 11 => 0x181cb2800b0dd80607078042c046089fc200a098658060700858880460880cb216260dd8fc0301028262b6268440610098e9806103e8282619601840040a098e580607191642c3760880c96131583982203080042619608840147c09839806100784c74196088700e010b01180610098e888196
  | 6, 0, 12 => 0x6102b828261960880c1459098658061005204261960880c360a0b055806530504c560e6
  | 7, 0, 0 => 0x3f00c0e102b8282ce7e0880c0e0a2c859c06071f040144007384406100b08c740e7088c0200a0b1301ce1101948141616821c9203080282c130738b8061005058980e70880c0e10051010ae11018282c4816839c0607420281e2b07380c0e1019058740e708a0c0e10050581ce110181c36161d011c220303a08142b07380c204605058260e7
  | 7, 0, 1 => 0x18d4200a0b1301ce1101829161616839c2203080282c132e380c140f0b04c5a0e70880c58100505832e0343840040a0b039c2203389142c3a073844060708229120e70880c204a0b04c1ce110181c20880b039c060a0b04c5a4407380c200a19058980e70004406100502410c110186c141626011c0635038402c3a0738440687080282c867
  | 7, 0, 2 => 0x181c2002200e81ce0303840141649039c220303840144048b844ec07050585a0e74804406100504c32e110181c200a47839c0607082301e33073844060708218803a70880c0e10209001ce002b00c200a0986591c03038401416073844068d08028800e70880c2e100b0e81ce0303841183322039c220303828281610380c0e020504c560e7
  | 7, 0, 3 => 0x181c204b4b8581ce490181c20161d065d2c03038282c2d0739f806290384014167089d8a407080282ce110181cf4140b081cfc0303898200a0b380c200205100980e74a80c0e100b0e81ce030383c2c3316839c220303840c2160cb844061005250261970880c200a4310098e1101840141349839c220308028262d0cb844061025858260e7
  | 7, 0, 4 => 0x880c0e100b0e93ae0303828802d22039c06071f0402c3a0739f80610010282c1370181c040a0b0b432e000880c20131d0658fc4201840141609b84406100504c661970880c0e100505938e1101a1c200a20065c220303841369a073924060708028800e70880c200a0b2641ce110181c281632039c22034c040141307380c0e26080282c917
  | 7, 0, 5 => 0x181c208c358cc1ce7e0181c200a19059c220303828182d0738454207080282c0e7018f8200a0b1301ce110181d40164f839c0607080281e130cb844060705058700e73f0446007080282ce1101840b00a20039c22030384014402e3844fe87080282c0e70181c140f200b41ce0303840141322065c2203038402c3a4f39f85c030384014167
  | 7, 0, 6 => 0x880d48100504c32e110e01c200a0b039c2203081042c4c07380c5207080282c5c73f0440671228282ce110181d080a15865c22030823014130cb80ca61005058260e70880c0e100b0e922e113f81c20401d039c22030384096400739f8063503840141670880c200a0b0001ce110184026401d039cfc1101840141611b84406a3510585a0e7
  | 7, 0, 7 => 0x880c0e10558586ee110181c1416550b5c0607080282c441cb80c0e1001029521970181c200a0b2a01ce11018282c2d53839c061001058744c0738440607081842c0e701840040a098ac1ce1101840141626245c220303840146c073844061053058740e7089fc200a201301ce1101840b00a0b295c840308028262b07393422030384014137
  | 7, 0, 8 => 0x2100c0e0a0b0b41ce03080281e1624039c220343840144007380ca41005058880875784406100504c32e7e0181c200205101c22ae038401440073844060708028bc1970880c0e0a0b2185ae03080282c4822039c0607080281e161cb80c0e10050595a0e70880c0e0a15ab01ce0303898204b0b039c00110181c0216023044060a0b04c5a197
  | 7, 0, 9 => 0x880c20580b0e81ce110181c20161d171c2203038042c2d07380c0e105a0282c0e70880c14b3098b41ce110181c20b20b039d6203038282c2d07380c0e0f0b0e85a0e70181c3a02050581ce4901840141626039c220303ac014160738440607081c0141670880c0e10460cc32e0303858742d22039c0652080281e160438440607050245a0e7
  | 7, 0, 10 => 0x880c0e100b2ec1ce7e0181c7c1005059c22035d040263a07380c0e10358282c1970880c200a0b130b8eb90181c200a0b039c060a078585a4c07384406100504c741970880ce24505058b8e110181c20335c039c0607080282c6a0cb80c0e10010282c2070181d6e10050581ce110181c20b60b039c060a0b0b4984407384406b508028800e7
  | 7, 0, 11 => 0x181c2047050581ce110181c200a0b309c06073d03c28160738440607083042c0e70880d80100504c32e7603840140f0b039c2203038282cbf073844060708184180e70880ca407080042ce0303840c61619839c06073d0502c440738440610050597c0870880c14131683832e115e81c200a20039cec07080282c4407384406075e04014167
  | 7, 0, 12 => 0x181c680a078581ce0303840040d05059c062c0800814160738440607080298c0e70880ca4100504c32e7e0880c200a09901c06071a0282c440739f8220303840821670880c0e0a200b432e1103840141662839c0607130282c2b07380c200a0b04cb40e70880c204b0b1301ce110181d881661839c22030802952130cb844061037828260e7
  | 7, 0, 13 => 0x880c0e10650581ce560181c141616865c2203080282c131039f80610010282c4c70880c0e140b3241ce116401c200a0b039c0607082281e4007384406100504d8e0e70181c046f050581ce03010282c1315839c227f038282c2d073844068708058740e73f00c0e100105874e110181c20590b0ddc060708028c6400739f8227f0384014407
  | 7, 0, 14 => 0x880c0e0a3a05832e110185c200a00039c220343840148620380d461051058880e70880c0ecf050581ce0303840140f06039d9c0303840141607380c0e10011842c0e70181d9a0a0b0b41ce110181cbe0a0b331cfc490181c200a0b38443807080042c0e70181c200a061101ce1101ad420161d039c220303828021602384406070832c2c0e7
  | 7, 0, 15 => 0x1801c200a318581ce030384014402d039c2203080282c480cb9f8220308160141670880c20401d1301ce7e0181c140f0b0b5c9a0303840040a0b380d0e1001028800e71700c0e0a0b0b432e110181c200a68839c06072b8282c2d07380d461007a882c0e70880ce210068282ce7e0181c141616911c22030384014866838440607460d0660e7
  | 7, 1, 0 => 0x181c040a159001ce0303840c6161d039c06100503c2c130cb9f8220303840961670181c200a0b21888e0303840140f0b2a9c060708009a6161bb80c200a078594e0e70184014160991032e7e0880c2016098e9c22030384014d20cb9f822035d040141370181c200a0b2a888e110181c2c3a16865c0607358d0141607380c200a0b29c880e7
  | 7, 1, 1 => 0x880c20610b04c1ce0303840021622039c22030386cf20a0b384406d8080282c0e70181d0802050ac1ce110181c200a20081c0607080281e09073b5c0607050585a0e70181c200a049101ce110181c200a0b359c220303840961648ba400607081042c0e76a80c0e10051781ce11018282c2d26065c0607080281e16433845a807080282c0e7
  | 7, 1, 2 => 0x2100c1416098b41ce4d0880c200a0b04dcfc1101a1c200a0b38440607050585aa576d84406100504c32e49018402c131d039c2207080282c620738440607083682c0e70880c200a2403832e031481c141616839c06070803c02160739580607050585a0e70880c20d90504c32e110181cf4140b065c0607130282c2d07384406072f8282c197
  | 7, 1, 3 => 0x880d6a10208581ce111801c141616839c2203038401a0a203844062c08028800e70880c0e10548e832e110184014a911865c06100503c260e0cb8440610098ac740e70880c0e340505832e110181c14740b039c227f43840144007380c200a099101c197018081416098b41ce03038401e1619865c220308028260e6838440607080282cdc7
  | 7, 1, 4 => 0x181c200a0790032e11018282c2316839c22e3038401416073844060708059c43770880c200a5493032e1101840141670839c2203700402cdf07380c0e1005100881973f04406070810074e0303828641616839c22030834c2c131bb84406076f0502c0e76e80c0e10050581ce03038402c3a2d039c06070800918330739f822035a84014167
  | 7, 1, 5 => 0x880d46105105832e110181c206120039cfe07080281e1607384406840504c560e7018408e0a0b04c1ce110181c200a06065cfe07080282c4407384406e508028260e7018985810050581ce7e0880c200a20131c060701058563a073844065208028180e70880c0e10720581ce031a81c141616839c061005058985a07384406100505026197
  | 7, 1, 6 => 0x181c20020504c32e0303828b21622039c001101840140007300c0e02051005a0e70880c200a0b13040e7e0181c200a31859c22034384014e8073934220303840144070880c0ee7050581ce110181da6590b0dddcc03038401416073844060705218802d72480c0e10200e81ce110185c141616839c060205058564c07384406070805874207
  | 7, 1, 7 => 0x880c200a0b04d98e110181dd60a0b039c84030384014160cb84406070834c803770880c0e100685874e11018b020161d039d2c03038401416073844060705050180e70880c0e34050581ce1101841d40a09865c220374840141607380c0e0a079642c0e70880c208c098cc1ce031481c20610b039c22030386c200a04b8440610050594e197
  | 7, 1, 8 => 0x880c200a0b3c01ce110181c961615839c22030384002160cbbbc06072f8282c0e70881c200a0b1f01ce03038f8141616839c0610358282c1307380c0e1007858741970880c0e100508c32e000880c1413168658061005058266a07380c0e100b0e888197770440607080282ce0303bb4040a0b039c22030384014090cb80c0e1005059d80e7
  | 7, 1, 9 => 0x880c0e410b0b41ce0308008141624039c0607081f414160cb80c0e1030bcc2c0e70181c7c100505840e0303840040a0b0e5c22033884014130cb84406f203840141673f00c0e1005058b4e03080281e1626065c220303840140c07380c0e0a788585a0e70184014162611032e7e0880c20161d131cfc1101840141315b844061b0802826197
  | 7, 1, 10 => 0x181c04161d0b41ce0303840d61619839c2203039e82c210739f80607010282c2b70880c0e0a0b0b522e0303840141622295c227f03828802d0739342203038402c3a70880d0e10200e81ce1101840c21626039c060742098142b07380ca410010282c0870880ca4100502410e11019c48a610b039c22030384014860cb844060a099005a0e7
  | 7, 1, 11 => 0x880c0e10463e01ce110181c200a20331c06075b8402c3a0738c00e1005058880e7018081416169301ce110181dee140b039c220303840141655380c0e10698c82c3770880dec10510581ce1101840141653839c9a1101840141626384406100504dea0e72480c20161d1301ce110181c200a0b3d1c22c803840144007380c0e100503c2ca57
  | 7, 1, 12 => 0x1840140f0b08c1ce1101841a616260ddc06070803c2cfb07380c200a0b08c880e70181cf4020a0581ce110181c200a04839cec0708008141607380c0e1035828800e70181c360a0785808e110181c20fa0b039c9203038282c2d07380c0e1005100d40e7089fc0e100505832e110181df20a0b039c06070d8282c440238c00e100503c2c0e7
  | 7, 1, 13 => 0x181c20fe050581ce110181c200a7e839c22032c0282c2d07380c0e023c8282c0e70880c0e0a0b0b4b8e110181c14b37e039cfc11018b0200a0b384406100505826397019c48a0a0b1101ce110181c208c19a95c000301028262b0730b8060a0b04c5a0e70880c0e10008581ce110181d082b1d039c2203080296613073ac40607080282c0e7
  | 7, 1, 14 => 0x880c0f03050581ce118101c200a0b039c22030384015010738440616098e85a0e70185c200a078581ce1101ae8141316839c0607080290c402238460007080282c0e70181c20570505832e110181c14590b065c220342028564c07380c2e1005058880e70181c0434050581ce11018b0200a0b245c0671228281e1607384406ff080282c0e7
  | 7, 1, 15 => 0x880ce279050581ce113b040141609839d9c03038402c3a073844065f05058260e73f12406070805874e11018401413070e5c060708008140c073800220308028901960880c0e100510032e7e0880c0e1030859c2203080282d0507384406100504c4a0e70880c0e100b4101ce110181c961616839c0607080281e8620380c0e10358282ca57
  | 7, 2, 0 => 0x181c040a0b0941ce0303840d6161d039c00030802826440cb1f80607010282c2d70880c0e100505a0ce110181c200a20371c220316040142b07380c0e100b0e8d40e73f04406870802880e035184004a20b039c22030834c14130cb844067a0a058260e70880c208c199301ce110181c20140b081c2203038402c3a66395806070802826197
  | 7, 2, 1 => 0x1840040a0b29c1ce0303840540a0b065c0607080290216073844061005120800e701840d60a0b1301ce11018d0141609839c06290384014160cb80c200a0b130d40e70181c200a1385832e110181c200a200e5c06071304014160cb80c200f0b04c660e71700c0e0a200b41ce1101840141626331c0003080281e130cb0440687050585a0e7
  | 7, 2, 2 => 0x880c0e10098e832e1101840141609c1dc220303828b21607380c200a09900880e70181c2002050590ce110181c803a16839c0610010282c130cb8002203039642c3760880c200a0484c32e0303840040a0b2a9c22030384014091bbbbc220308028261972100c200a0b04c32e11018b0204b0b039c22035a8282c2d07384406520802880087
  | 7, 2, 3 => 0x181c200a0785922e110181c200a85039cfe07080281e40073844060a200b4980e708c240e10051001ce0303840040a04839c220303c2028160739f8220303a10142b70013422030802826c111801c200a0b065c0607080282c4448b9fc0e1005100880e701840140f099001ce0303840142f0b065c220303840c2162e38b80607080282c197
  | 7, 2, 4 => 0x880c0e7a0a1001ce110181c201688039c227603840144007384406072f828800e70880c200a0b08c32e1101c3c200a0b039c2203038d02c33073b54220308028261970181c200a0b4381ce030384004010b039c220303840150d07380c0e100505a180e70880c200a0604c1ce110181d080a15a45c06070802864160cb84406105105a160e7
  | 7, 2, 5 => 0x3f04406070823066e03038401e3320039c0607080282c2407380c20020504c1c1970880d46100504c32e110181c14168a039c840308028260e0cb844060708028182870880ce2450505832e030384014161b065c2203038402d1307380c0f1208028800e73f044060a0b04c5ae110181c141688839c22030b86c200a0b380c6a07080282c197
  | 7, 2, 6 => 0x8c5c0e10050581ce110181c20410b331c06070803c2cf807384406100b120740e701840b00a0b1101ce0303840141622171c2203038422c16073844067108028120e70880c200a0b2a826e110181c208219839c84110184014130cb844060760028560e70880c0e100b0e872f150181c200a0b039c2203038d014400738b806070b0e85a0e7
  | 7, 2, 7 => 0x880c200a0484c1ce110181c21190b039cfc0303840d60a0b3844fe07080282c8670880c200a0983a30e11018401416260e5c0607080a814160739f80607080282c6a71700c1416169301ce110194820161d021c06102c0281e1607384406100504cc80e70181c200a07858b8e0303840040a20065c2203080282c1343380c0eed01028800e7
  | 7, 2, 8 => 0x880c200a0b0541ce111801cf4140b039c22030b0e85a4c07380c0e1007c6c2c0e70880c1413158b41ce1101c680e1005059c2203080042c1307380c0e10050bc2c0e71700c0e10050581ce0303840961622039c061007858263a0739fc0e10010282c0e701ae8200a0784c1ce030380814167e039c06100b04c744407380d74100504c880e7
  | 7, 2, 9 => 0x880c0f1c0b0e81ce1101841185819839c2276038402c3a07384406072f858740e73f0440607051005ae03038f8200a0b065c2203038502c0e1038440607051642c3770181c1416169681ce1101a8c20a220039c22030b82828160738440607050585a3c70880c0e84258ac1ce110181c680a0b295c220303829522d0cb80c0e100792c2c0e7
  | 7, 2, 10 => 0x880c0e340b0e81ce110181c200a55101c0687080281e160738440610051014e0e70880cf4140b1301ce110181c200a8f839c220303a101425073844ec1005058980e70880c2045050301ce031481c200a06039c22032f8282c4c07380d0e1005058880e70880c0e108f0581ce030380814590b039c0607080282c360738440607084742c0e7
  | 7, 2, 11 => 0x89fc200a0b04c1ce1101a10200a09865c0607081007444073844063405058980e70181c20020b0e832e420181c200a20039c2203080282c0904380c200f0b0cc980e7089fc0e100510032e03081acb00a0b039c2203038282c2d10384406100504c801970880c0e100548432e110181c20410b065e400303840141607380c0e102b8042c0e7
  | 7, 2, 12 => 0x880c580a0b0b41ce7e0880c200a0b121c2203228282d27073844060708030740e708c980e10050581ce0308028804c22039cac03080282c130cb8440607928282c0e70181c040a0b4901ce0308008141626065c0607080ec14160739f85c03038282c2d70880c0e10009001ce110181c200a0b48dc06070803c803a073c880607050585a0e7
  | 7, 2, 13 => 0x181cf43e0a0581ce1101828b21609839cfc03080282c13223844061005030980e70181c14161691032e030384002060b039c22030384002160239f8220303858742d71e80c0e10050581ce03518d420a20b039c220338914140c07380c200a40858260e701840140f201301ce490181c200a0b065c220303834141616b84406070505a500e7
  | 7, 2, 14 => 0x880c0e610b0b41ce3003840040a0b039c2203038402caa1d384406b5080282ccc70880c0e10053a032e11018402c3a53839cfc11018282c2d26380c0e10053c42c0e70880c0e0a5585808e1101ca8200a20039c22030816014160cb9f806100503c2c1370181c140f0b0b432e0303840040a0b295c220303ca4200a0b380c205705058260e7
  | 7, 2, 15 => 0x880c0e10051020ce110181dda0a49839c920303858742d07384406070812c2c1970880e580a0b4ac1ce030386c040a0b011c2203038402c861d39f82203039e8281670880c200a099001ce7e0880c0e5f05059c22030397c8216073800220308028263960880c2016098e832e1101a34200a0b039c061e080282c1307384406ba0802826197
  | 7, 3, 0 => 0x3f04406071a0282ce560181c200a20065cfc03038401e1619b8440610050590c4c7018401416098901ce560880c200a09865c220308028564807384406070d8042c04701840040a0b08c1ce4d0880c0e0a0b0b5c220343828802d073844060708024740e70880c0e100505a5ce1101840141655131e5a03038401416073908060708058740e7
  | 7, 3, 1 => 0x880c0e100b1801ce0314840141609839e5e03038402c3a073958061005058260e70181c200a5491032e0303841fc161d039c06070813814160cb80c20161d130880e7018401413159101ce0313040141609839c220360028262b073844061005024980e70181d680a0b0b41ce1101ae8200a098e5c06710111414160738440607050502c5c7
  | 7, 3, 2 => 0x181c2057051001ce0303842620a20039c220303828b2400739f8060708028804470181c20020521880e030384014500b065c2203038402d3007384406100505826a570880d0e100505832e11019483a1005059c2203080042c4c07380c0e100503d521970880c0ed30b0b46ee030b840040a0b039c061007858744c07380c200a0784c560e7
  | 7, 3, 3 => 0x880e1e10051001ce1101ad4200a0b065c2230080282c130739f8220303840140c70880c0e100505a6ce1101840153509839c2300080282c4c07384406070802a680e71700c200a0b04c1ce110181c141699811c220303840941607380c0f3208058740e73f00c0e100503c80eef0181c20410b039c22030804c740e0cb8440607081442c197
  | 7, 3, 4 => 0xc20020504c32c3d0181c200a04839c227f038402c3a07384406070812c2c0e708ce00e10050581ce1101960680a0b039c220308028804c0cb80c6a1005058260e70010806100504c32c0303840140f0b081daa0303840153707380c0e1005058882070184014320b04c1ce7e0880d461051059c220303840803a0cb844061b0505826047
  | 7, 3, 5 => 0x18b0200a0b1101ce1101840141343101c0607080282d3b07380c520708028800e72b00c0e10051001ce113f840141626039cac03038402c3a0cb80c0e2608028800e70880c0e8c198b41ce1101a1c200a09839cfc1101840141653b84406100505a740e74800c0e5f050581ce110181c200a9c839c22030384014940cb844ec07080502c0e7
  | 7, 3, 6 => 0x181c693d050581ce03038401a0a07859c062c080281e1607395806100505898197089fc0e100521880e000880c200a118658fc420181c200a0b390806100504c800e70880c0e0a0b0b598e110181c14169e039c060708138141607384406070802880a570181c14322c8581ce030386cae0a0b011c0607080341416223844067a0802826197
  | 7, 3, 7 => 0x181c20020505922e7e0181c200f0b0e9cfe070800814400738440607081442c0e70181cd60a0b0b41ce030384014500b039c06070815c2c3a07380c0e0a0b0b4d40e70880c0e590b0e81ce7e0181c20161d111c220303840140c2e380c20020504c800e708ab80e10050581ce1101a10580a15839e7c030384014160739f822030384014097
  | 7, 3, 8 => 0x880d6a5f050581ce0303840143220039c22030386c144002384406070805a860e701840ae0a0b1301ce30a101c200a0b039c2203051642c4c0739f8061005058984470880c0e100b5041cf400181c200a0b039c22030384014169fb844600708028800e701840760a0b04c1ce110181c200a00039cfc110181c20010b38b8060708028800e7
  | 7, 3, 9 => 0x880c0e0a098b432e030394c200a0b039c063e080282c130738440607a50282c0e7018d40e10051001ce03038401e610b039c2203038429216073844060708520141670181c200a0b51c1ce1101840142320039c220308028274607380c0e1030858880e70880c0f450a0581ce000880c0e140b0818fc03080281e162638440607a20282c0e7
  | 7, 3, 10 => 0x181c200205058b8e030389820161d039c2203038402d4da63c54060708058740e70880c2e10051001ce0303828b2800b039c220303d2c141607380c0e1007859340e70181c200a0b16832e4d0181c200a07859c0687080281e400739340607080282c44701a1c200a201101ce11019c48a0a20039c220308058744c0cb84406100504c56197
  | 7, 3, 11 => 0x880c200a0b04d22e0313040141626039c840308058263a0739f8227f0384014167089fc200a099001ce0303808141615865c06070834c2c441bb8440607a88502c0e70880c0e100b0e94ae1101840821609839c22030802a6e1307384406070505aa14f70881c200a0b5381ce031481c20161d039cac03038402c3a07380c20022c0282c0e7
  | 7, 3, 12 => 0x880d30100504c32e111801c20161d039c0607082281e16073844060a0a04c560e70880c200a0b1314ae2e0181c20161d039c060708008961607380c521005058980e72b00c200a0b1301ce0303841a60f0b0ddc061001058263a07380d741001028260e7019c45245050581ce03039e828630b039c06070803ea6160738440607a90282c0e7
  | 7, 3, 13 => 0x110181c1416168e5c06074202856440738440754080282c0e7
  | 8, 0, 0 => 0x880c200a0b0cc980e80880c0e1005059ea0e80880c0e10460282ca580880c0e84050585a0e80880c0e7a080502c0e80880c0e102f8282c0e80181c200a07a882c0e80880c0e100b0cc740e857844060708028800e80880c0e1005058261980880ca41005058260e80181c200a51058880e80880c0e10050594e0e80880c0e0a0b1005a0e80181c200a078581c0880880c200a0b0b4980e8
  | 8, 0, 1 => 0x181c200a0b1101c3780181c200a07858980e8001f8220303840144070880c0e1005100740e80181c200a0b130880e80880c0f55080282c0e80880c0e101a0282c0e80880ce207050502c0e80000c0e1005058b40e70880dc00708058740e80880c0e103c8282c0e800044060708029521970880c0e10750282c0e80880c0e100526c2c0e80004406100b0e8980e70004406100504c560e7
  | 8, 0, 2 => 0x880c208c05058980e801a8c0e100503c2c0e80880c0f45080282c0e8000440607080282c20701a8c0e1005058880e8ac8440607080282c0e80880c0e1005058420e80880c0e10052a4800e80880c0e10055602c0e80000c0e0205058560e70880c0e100504c1c1980880c0e1046058740e80181c200a078581c3780880c0e10052cc2c0e80880eae07080282c0e80880c0e10055582c0e8
  | 8, 0, 3 => 0x6a8440607080282ccc80880c0e100505ab80e857844061005058980e80181c2002050502c0e80880c0e100556c2c0e80880c0e10050584a0e83f0440607080282c2d857844060708058740e80880c0e100505ab40e83f240220303840141680880c0e1005059a40e80880d7407050585a0e80880d082c080282c0e80880ca40708028800e80880c0e0a0b0b41c0480880c0e100b534740e8
  | 8, 0, 4 => 0xc0e100503c2c197170440607050585a0e86d844061005058260e80000c0e1005058881970880c0e100505a4e0e8001f82203038402c3a70880c0e10051001cd080880c0f5e080282c0e83f0440607080282c3380880c0f51080282c0e80880c0e10698282c1980880e5807080282c0e80880c0e10228282c1980880c0e10ae8282c0e8000440607080341416700044062c080282c0e7
  | 8, 0, 5 => 0x44068708028800e70181c200a07858800e80880c200a54858980e80880c0e10052ac2c0e800124060708058740e70181c200a0b100880e80880ca40708058740e80880c0e100505abe0e8000440607081842c0e7778440607080282c1980880c0e1054858740e80880c200a54858460e8001f82203080282c4c70880c0e10052882c1980880c200a0b0e8980e80880ce20708028180e8
  | 8, 0, 6 => 0x880c0eed08028800e80880c0e1b080042c0e80880c0e100505ac20e80181c3610010282c0e80181d08100503c2c0e86a8440607080282c1980880c0e10b00282c0e80880c0e1005058981980880c0e10410282c0e80880c0e1005058180e80181d081005058880e80880ca41005058980e80000c0e02050585a0e70880c200a0a058260e83f044060708230141680013422030384014167
  | 8, 0, 7 => 0x880c0e1005058c80e80880c20ea05058260e80880c0e7a080282c20800044060742028560e70181c200205058260e80880c0e1005059f80e80880c0e100a058660e8b10440607080282c0e80181c2002050581c1980880d4607080282c1986d844060708028800e83f2bc220303840141680880c0e7a050585a0e80880c0e1005101120e8019c40e10010282c0e80004406070834c2c377
  | 8, 0, 8 => 0x880c361005058260e80880ec807080282c0e80880c0e0a0b0ac5a0e80880c0e10051642c0e801ae80e100503c2c0e80880c0e1005050800e83f0440607050585a0e800044060a0b04c5a0e70181c200a078581c04801ae80e1005058880e80880c0e1005058120e80880c0e100505a660e80181c200a0b1101c0483f0440607080282c3a83f04406070858c141680880c208c2c0282c0e8
  | 8, 0, 9 => 0x880c0ea0050585a0e80880c0e10050590c0e8b38440607080282c0e8000440607080282ccc70880c200a0b04c1c1982480c0e1005058740e80880c2e07080282c0e80880c0e1005059540e83f044065203840141680880c0e10b30282c0e80880ce21005058260e86a84406072f8282c0e80880c0e10b28282c0e80880c0e10051842c0e800044060708230660e73f04406070802952168
  | 8, 0, 10 => 0x88c00e10050502c0e80880c0e10698282c3780880c0e0a0b0b53e0e80880c0e100554c2c0e8210440607080282c0e80880c0e10055ac2c0e80880c0f6a080282c0e80181c36102b8282c0e86d844061005058980e80880c0e100505a480e80880c0e100505880198b48440607080282c0e86d844060708058740e80000c0e1005058d40e70880c0e100505ad00e80880c0e1005059340e8
  | 8, 0, 11 => 0x880c200a0a058980e80880ce20708028800e8b68440607080282c0e80880c0e1005059580e80181c2002050581c0880880c0f6c080282c0e80880c0e1b08028800e80880c0e100a058740e80181c2002698282c0e800044060708028261970181c2002228282c0e80880dec07080282c0e80880c0e10450282c0e877b540607080282c0e8000440607051005a0e70880c0e84080282c198
  | 8, 0, 12 => 0x440607080282c3970880d7407080282c1980880c0e104d858740e80880ce210228282c0e8019c45207080282c0e8000b80607050585a0e70880c0e1046028660e80880c200a0b1314e0e80181cf4100503c2c0e80880c0e100504c800e8480440607050585a0e80181cf41005058880e80880c0e1b080282c0480880c0e10051001c1980181c2002052882c0e8b70440607080282c0e8
  | 8, 0, 13 => 0xc200a07858260e70880c0e1b08058740e80880d7407080282c3980880c0e1005059920e83f00c0e1005058880e80880c0e1005059c40e80000c200a0b04c880e72b0440607080282c1980004406070b0e85a0e70181c2002050581c3780880c0e0a0b0cc5a0e80880c20d305058260e83f36c22030384014168000440652080282c0870181c200205058980e800044061005058900e7
  | 8, 0, 14 => 0x880c0ed3051642c0e83f044060708028281680004406073d0502c0e70880ede07080282c0e800044ec07080282c0e70004406072f8282c0e70880c0e100b0e81c19877844061005058260e80880c361005058980e80880ce20708058740e80880c0e0a0a0581c0480181c200a07858560e800044060a0b0b4980e701a8c0e10010282c0e80181c200a0b0ac880e83f00c0e100503c2c0e8
  | 8, 0, 15 => 0x578440607050585a0e8b80440607080282c0e80880c0e100505a160e80000c0e10010282c1970880c0e1069828800e80880c0e1022828800e80880c200a0b04c1c3786a844061005058260e80004406071a0282c0e70880c0e0a0b0b41d4f80000c0e1007858660e70880c200a0b1301c1980880c0e8c050585a0e80880c0e100505a6a0e80880c0e100b04c740e80880ce21005058980e8
  | 8, 1, 0 => 0x170440607080282c0e80880c0e0a0b0e85a0e80181c200205058800e80004406a3082882c0e777844060708028800e821044061005058260e80880c0e7a080282c1980880c0e10050590c40800044060708028180e70880c0e1005288800e80880d0e07080282c0e82b0440607080282c0e80000c0e100503c800e70880d461005058260e80880c0e10051001c0880000c0e1005100880e7
  | 8, 1, 1 => 0x880c0e100505a8c0e80880c0ede080282c0e83f04406710384014168000440610050594e0e70181c200a078585a0e86a844060708028800e80880c0e0a548585a0e80880c0e1005100980e8b98440607080282c0e80181c200a0b0b4880e80181d0810010282c0e83f04406070802ab01683f04406070d84014168b90440607080282c0e8001f82203038282c2d70880ee207080282c0e8
  | 8, 1, 2 => 0x181c200a0b0cc880e8001080607080282c0e73f0440607080282c138ba8440607080282c0e80880c0e1069858740e80880c0e1005058561980880c0e1022858740e80880c0f74080282c0e80880c0e1005218800e8000440607080282c8670880ca407050585a0e80880c0e7a050502c0e80181c20d3050c82c0e800044061005058261970880c0e10051001c378000440607080282caa7
  | 8, 1, 3 => 0xbc0440607080282c0e80880c0e100505aee0e80880eec07080282c0e80880c200a0b04c800e80880c0e100505a420e80000c200a0b130880e70880c0e100505a6e0e80880c0e1051058740e8000440607080042c0e70880c20d305058980e80000c0e1007858740e70880c0e100b0e81c0880181c200a07858660e80000c0e100b0e8880e70880d460708028800e800044060708028120e7
  | 8, 1, 4 => 0x880d3007080282c19877844061005058980e80880c0e0a0a058560e80880ce207080282c5c83f0440607be040141680880d081005058260e80004406100504c1c197bd8440607080282c0e8bd0440607080282c0e80880c0e100505af20e801ae80e10010282c0e80880c0e1045028800e877844060708058740e8089fc0e1005058800e80000c200a07858980e70181c2002050581c048
  | 8, 1, 5 => 0x880c200a0b1301c3780880c200a0b1301d80800044fe07080282c0e76a844061005058980e80880c0e100b0e9340e8bf8440607080282c0e80880c0e100505afc0e80880c0e100b0e81c3780880d4610052882c0e800044060708028801976a844060708058740e80880c0e100b0e8980e80880c0e100504c560e80181c208c0503c2c0e80880c0e10be8282c0e80181c208c05058880e8
  | 8, 1, 6 => 0x880c0e1005059260e80880c0e8408028800e80880c0e10050585a1980880c0e10500282c0e83f04406070834c141683f04406070811414168480440607080282c1980880d741005058260e80880d461005058980e80880c200a0b04c1c048001580607080282c19701a8c6a07080282c0e80880c0e10c10282c0e80181c200a0a18c2c0e80880c0e100505b020e80880d460708058740e8
  | 8, 1, 7 => 0x181c200a54858880e80880c0e10c20282c0e80880c0e10050593e0e80880d3007080282c0e80880c0e107b8282c0e83f04406070802944168248440607080282c0e80181c208c358282c0e80880c0e10050042c0e8001f80607080281e1670181c200a07858740e86d8440607050585a0e8000440607051642c0e7001f80607080282c4470880f0607080282c0e80181c200a0b0e8880e8
  | 8, 1, 8 => 0x6a8440607081042c0e80880c0e10051001c0483f0440607080282c4c80880c0e10056182c0e80880c0e10056142c0e80880c0e0a0a0585a0e80004406100505898197019480e100503c2c0e80880c0ec4080282c0e80181cf410010282c0e8019480e1005058880e80181c200a07aa42c0e800044060708058741973f3bc220303840141680181d0826080282c0e80880c0e100505866198
  | 8, 1, 9 => 0x3f00c0e10010282c0e83f04406a303840141680000c200205058260e70880c0e8408058740e80880c200a0b100980e80880c0e10050597c0e800108061005058260e70880c0e100505b0e0e8000440607080282ca570880c0e10460282c198001580607080282c0e73f0440607080282caa80880c0e100b100740e80880d740708028800e80880c0e0a0b5405a0e83f35422030384014168
  | 8, 1, 10 => 0x880c0e0a598585a0e800044061005058460e70880c0e10510502c0e80880cf41005058260e8578440607080282c1980004406070d8282c0470880d081005058980e80880c0e1005059700e8000446007080282c0e70181c200205058560e8000b80607080282c0e70880c0e1005059860e80880c0e1d080282c0e80880c0e1005059280e80880d0e0708028800e80880c0ea4080282c198
  | 8, 1, 11 => 0x880c0e100a0581c3780000c0e1001028800e76aa400607080282c0e80880c200a0b1301c0480880ca4070d840141683f044061005058260e80880c0e0a0b0b41c198000440607080290c4070880ce207050585a0e80880d740708058740e8000440617080282c0e70880c0e1005058741980880c0e100b0e81c0480880dc007080282c0e80880c0e1b050585a0e8000440671228282c0e7
  | 8, 1, 12 => 0x220308028261960880c0e100b0e81d4c80880c0e8c1a0282c0e80880e5807050585a0e80880c0e7a08028800e8bc044060708028800e80880c0e100505a9a0e80880ca407080282c1983f0440607080282c4080880c0ea4080282c0e80880c0e10052a42c1980880c0e10378282c0e80880c200a0b04c560e80880c0e0a0b04c5a0e80880d741005058980e80880c0e10840282c0e8
  | 8, 1, 13 => 0x440607080282c91700044fe0708028800e73f044060708028800e80004406100504c800e7000440607081042c0e70880c0e10b18282c0e80880c0e1005059f60e80880f1207080282c0e80181c200a078502c0e86a84406b5080282c0e80181c2002050585a0e80181c200a0a058880e80880c0e10056202c0e80880c0e84080282c9180880c0e10050598e0e83f04406074204014168
  | 8, 1, 14 => 0xc58440607080282c0e80880c0e45050585a0e80880c0e1005101260e848044061005058260e8001240607080282c0e70880c0e7a08058740e83f04406ba03840141680000c200205058980e70880c0e8408028560e80880c0e10056282c0e80880c0e1005101d00e80880ce207081842c0e80880c0ec0080282c0e80000c0e1001058740e70880c0e10050ac800e80181c200205058660e8
  | 8, 1, 15 => 0x880c0e106c8282c1980181c361005058880e80004406102c0282c0e7000440607080282c5c70880c200a0b132f20e80000c0e0a078585a0e70181c2002460282c0e80880c0e0a0b0b5f80e80880c0e0a0b0b41c0880880c0e840812c2c0e80880cf41005058980e80880c200a0b250260e80000c0e0a0b0b4880e70880c200a0b04c5a0e80880c200a0b132ee0e80880c0ed3050585a0e8
  | 8, 2, 0 => 0x880c0e100b0ac740e80004406070812c2c0e70880c0e100505b180e8019c40e100503c2c0e80181c200a0b1101c1983f044060708058740e80004406100b04c740e70004406ba08028260e7778440607050585a0e80880c200a0b04c660e8019c40e1005058880e80880d0e1005058800e86d8440607080282c1980880c0e10068282c0e80181c36100503c2c0e80880c0e0a510585a0e8
  | 8, 2, 1 => 0x181c200205058740e80880f1c07080282c0e80181cf43e080282c0e80880c0e10050502c198c68440607080282c0e848044060708028800e80880c0e0a0b0b41c3780880c0e10051042c0e86a8440607050585a0e80880c200a0b0ac980e80880c0e0a0b0b4980e80880c0e0a0b0b6560e80181c200a07858260e83f044061005058980e80181c200a0b04c880e80181c200a078581c198
  | 8, 2, 2 => 0x880c0eed080282c0e80880c0e10050cc800e8c78440607080282c0e80880c0e106c8282c0e83f04406073d040141680004406b5080282c0e70181c2002052a42c0e80880ca407080282c37824844060708058740e80880d4607050585a0e80880c0e8405058560e80880c208c05058260e8000440687080282c0e70880c0e10051005a0e8001f8060708008141670880dca07080282c0e8
  | 8, 2, 3 => 0x1f82203080282c1370880c200a0b04c740e8000440607050585a1971700c0e10050585a0e80880c0e100b0e9be0e800044061005100980e7c80440607080282c0e80880c0e1005059f00e80880c0e1046058660e80880c0ec408058740e8019480e10010282c0e857844061005058260e80880ca40708028120e80880c0e1005059120e80880c0e1005058bc0e800044060708100740e7
  | 8, 2, 4 => 0x48044061005058980e80880c0e100b0e9860e80880ce252080282c0e80181c20d30503c2c0e80181c20450503c2c0e8c88440607080282c0e80880d801005058260e80880c0e100b0e85a0e80181c20d305058880e80181c204505058880e83f0440607080282c2b80880c0e1b080282c1980880c0e1046028800e80880c0e100512c2c0e80880c0e100546c2c0e848044060708058740e8
  | 8, 2, 5 => 0x880c0e100505aa00e80880c200a54858260e80181c200a0b1101c0880880ce207080282c198
  | 9, 0, 0 => 0x880d4607080282c0e80880c0e10050581c3786a8440607080282c0e80880c0e1005058980e8778440607080282c0e80880c0e10052882c0e80000c0e100503c2c0e70880c0e10050581c0880000c0e1005058880e70880c0e10698282c0e80880c0e10228282c0e80880c0e1005058260e80880c0e10050581c1980880ce207080282c0e80880c0e1b080282c0e8000440607050585a0e7
  | 9, 0, 1 => 0x44061005058980e700044060708058740e70880c0e1005058660e80880c0e10050585a0e8480440607080282c0e800044060708028800e70880c0e1005058560e83f0440607080282c0e800044061005058260e70880c0e7a080282c0e80000c0e10010282c0e70880d7407080282c0e80880c0e10050581c0480880c0e84080282c0e80880c0e1005058800e8000440607080282c197
  | 9, 0, 2 => 0x880c0e10050502c0e86d8440607080282c0e80880ca407080282c0e80880c0e10052a42c0e8001f8220303840141670880c0e1005058740e8578440607080282c0e80880c0e10460282c0e8
  | 10, 0, 0 => 0x440607080282c0e7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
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
  | 0, 0 => 0xf92fe27c57f0be93fe1f27ff2b5c7afc20408286cedf0508055bbcfb3dfbf7d7dbbb4fef7fee6df1df3af8f4100000088008fff8507ff9223fff121fff250e6df1dc2040839edcdf050805b5c7afeb66dde86cedf8f0daf5bbcfb3dfbf7d793ba0faf7fa
  | 0, 1 => 0xb5c7afc204082c7cfdf050805ffffffffffffc100200088088fffffffffffff981ec1cacfaa5bbcfb3dfbf7d7dbbb4fef7fee6df1df3af8f79edcdfcfcf2fb5c7afeb66ddec7cfdfaf2def5bbcfb3dfbf7d793ba0faf7faf92fe27c57f08000200000080
  | 0, 2 => 0xffffffffffffff93fe1fafffa5bbcfb3dfbf7d7dbbb4fef7feffffffffffffd793ba0faf7faa4c70de3268d686ccdf8f0d2f592ce23c53f09693ba0f277f2539cbb39ebd7c100200088088ffffffc204083ffffff050805e6df1df3af8f79edcdfcfcf2f
  | 0, 3 => 0xfffffffffffffffffffffffffffffffc204083ffffff050805fffffffffffff9ededfcfcfafffffffffffffffffffffffffffffffffffffff9ededfcfcfafb5c7afeb66ddec7cfdfaf2def5bbcfb3dfbf7c100200088088b5c7afeb66ddec7cfdfaf2def
  | 0, 4 => 0xffffffc204082d7cfdf050805ffffffc204083ffffff050805bd63e6ce5478ae3676b3138d100000001a8074000000088008f92fe27c57f09693ba0f277f2b317b268ced2ad10fc1a2ade25b38f21cd972979332070f2d0f7dfbffbefdfc100200088088
  | 0, 5 => 0xffffffffffffed7cfdf0d888dffffffce5478bffffff3538d51920e20c507086123203030d0f92fe27c57f0be93fe1f27ff2429c1931ab8751c9894cec72ee6df1df3af8f79edcdf0d880dffffffc204083ffffff0508055bbcfb3dfbf7c100200088088
  | 0, 6 => 0xb5c7afeb66ddc0002000800880000000000000000000f27772fdefefc204083efffff050805e6df1df3af8f79edcdfcfcf2f1184ab2962d5c458b94ae25eeffffffc204082d7cfdf0508050440048200083effdfff77f77ffff5dffffaf7fffdffffff7f
  | 0, 7 => 0x429c1931ab8751c9894cec72ef7dfbfc204083dfdfdf050805fffffffffffffffffffffffff5bbcfb3dfbf7c100200088088fdefeffe57f8beffffff77ff74a3850149922138302050d210fbbffb7dfff7c1002000880881920e20c507096933207072d0
  | 0, 8 => 0xe6df1df2078839edcdfc74f27fdefefc204083efffff050805e00f007007803881cc1c24f220000003dfbf7c000000faf7fa5d6ce6be53f896b7baaf377f3fffffffe57f8bfffffff77ff7b5c7afeb66ddec7cfdfaf2defa44304c20408282444b010801
  | 0, 9 => 0xf7dfbffbefdfc100200088088fffffffffffff9ededf0d888da44304c204083effdfff77f7706d01d83a80f416c01e0d800db5c7afeb66ddec7cfdfaf2defb5c7afeb66ddec7cfdfaf2defffffffd69d2a3ffffff55da15a6d31dc3ac0f696c45f0d880d
  | 0, 10 => 0xffffffc2040839ededf050805fffffffffffffffffff0d888d06d01d83a80f696c45f0d880de00f007007803881cc1c24f22fffffffe57f8bfffffff77ff7ffffffffffffff93fe1fafffab5c7afeb66dde86cedf8f0dafb5c7afeb66ddec7cfdf0d088d
  | 0, 11 => 0xe6df1df3af8f79edcdfcfcf2f5bbcfb3c53f097dbbb4f677f6f7dfbffbefdfc100200088088ffffffffffffc100200088088a44304c20408286c45f05080500000031ab874000000cac72ae6df1df3af8f696ccdf8f8d2ff92fe27c57f0be93fe1f27ff2
  | 0, 12 => 0x820400410203effdfff77f77f92fe27c57f0b881ec1c24fa25bbcfb3dfbf7e92464b098889539cbb39ebd7d5d9b94eee7eea4c70dc20408286ccdf0508055bbc593dfba757db9b4fef77eb5c7afeb66ddec7cfdfaf2def4a3850149922179312070f250
  | 0, 13 => 0xe29f1971af8779c9cd5cecf2eace74de736ad6a6ecff9f1d3ff7dfbffbefdfc100200088088a44304c20408286c45f050805ffffffc204083ffffff0508050000002962d5c000000aa25eafbbffb7dfff7c1002000880885318b218c952959130060e2c0
  | 0, 14 => 0xee7b54d69d2a3ba746b51da11ffffffffffffffff321fff2d8f92fe27c57f0806c21e050085e6df1df3af8f696ccdf8f8d2fbd63e6ce5478ae3676b3138d1b5c7afeb66ddd283220585298ffffffffffffffffffffffffffbbffb7dfff7f981ec1cacfaa
  | 0, 15 => 0xfffb54fffd2a3fff56bfffa510000000000003effdfff77f77ffffffc2040839ededf0508055bbcfb3dfbf7d7db320fef2d8e6df1df3af8f471212038b058f7dfbffbefdffdfdfdfefefefe6df1df3af8f7981cc1cacf2a1184ab2962d5c458b94ae25ee
  | 1, 0 => 0xfd6fe6fe57f8beb7febf37ff3ffffffffffffe92464b098889ffffffffffffe900641088888ffffffffffffffffffffffffffff8507ff9223fff56bfffa51fffffffffffffffffffffffffb5c7afea46d8ac7cfdfa72de7e6df1dc20408296ccdf050805
  | 1, 1 => 0xa44304c20408282444b010801ffffffc28c0a3ffffff058805fd6fe6fe57f8beb7febf37ff3fffffffffffffffffffffffff592ce23c53f09693ba0f277f2b5c7afeb66ddec7cfdfaf2defa44304c20408282444b010801b5c7afeb66ddec7cfdfaf2def
  | 1, 2 => 0xb5c7afc204082c7cfdf050805ffffffce5478bffffff3538d5ffffffd69d2a3ffffff058805ffffffffffffd793ba0faf7faa44304c20408282444b0108010000003d73f5c000000fa77faffffffffffffc100200088088fffffffffffffffffff0d888d
  | 1, 3 => 0x1100a208405084103002020c05bbcfb3dfbf7c100200088088ffffffffffffd38322058d298000000000000067e13e3530555bbcfb3dfbf7d7dbbb4fef7fe4a3850149922138302050d21006d01d83a80f41480140c800cfbbffb7dfff7ff93fe1fafffa
  | 1, 4 => 0x2901901a80741480140c800c592ce23c53f09693ba0f277f2ffffffffffffc100200088088fffffffffffff9ededfcfcfaffdefefff77fdfefffffff7fffb107a26846d0ac10fc1a22de2fff8507ff9223fff121fff250bde7efef76fdee7efffbf3dff
  | 1, 5 => 0xffffffeb66ddfffffffaf2deffffb54fffd2a3fff56bfffa5100000039ebd7c000000eae7ea0000000000000000000000000ffffffffffffe96cedf8f8daf00000000000016db9b4f67776ffffffffffffd7dbbb4fef7fe0000003dfbf7c000000aaa5ea
  | 1, 6 => 0xeeff5dd69d2a3befcff55da15b5c7afeb66ddec7cfdfaf2deff92fe27c57f0be93fe1f27ff2bde7efce5478ae7efff3538d55bbcfb3dfbf7d7dbbb4fef7feb5c7afeb66ddec7cfdfaf2defffffffca4458bffffff2528c5e6df1df3af8f79edcdfcfcf2f
  | 1, 7 => 0x1920e20c507086123203030d0000000000000006c01e050005fffb507ffd223fff561fffa500000000000003cfdddfe76f674a3850149922118100040c200fbbffb7dfff7ffdbff5fefffeffffffc204083ffffff0508050000000000000000000000000
  | 1, 8 => 0x5bbcfb3dfbf7d1c9a94cec7aea44304c2040828004410008000000000000000000cde000d27eeff5df7bfaf7befcffdfdf3f421810108902118100040c200ffffffffffffc100200088088b5c7afeb66ddec7cfdf8f0daffffffffffffffffffffffffff
  | 1, 9 => 0xe6df1df3af8f79edcdfcfcf2fffffffd28d0a3ffffff45ca05bde7efc204082e7efff050805ffffffffffffc100200088088b5c7afeb66dde86cedf8f0dafb5c7afeb66ddec7cfdfaf2def0820400410200202020101010fffb54fffd2a3fff56bfffa51
  | 1, 10 => 0xffffffce5478bffffff3538d5ffffffffffffc100200088088ffffffffffffffffffffffffffff8507ff9223fff121fff250ffffffffffffed7cfdfafadef000000000000282444b0108015bbcfb3dfbf7d7ffbbefff7ffa44304c204080000000000000
  | 1, 11 => 0x4828401411201283020505210f7dfbffbefdffdfdfdfefefefffffffc204083ffffff050805ffffffffffffe92464b098889fffffff3af8f7ffffffcfcf2fb5c7afeb66ddec7cfdfaf2defffffffffffffed7cfdfafadeff92fe27c57f0beb7febf37ff3
  | 1, 12 => 0xe6df1df3af8f79edcdfcfcf2fffffffc614283ffffff151815fbbffb7dfff7ffdbff5fefffeb5c7afeb66ddec7cfdfaf2deffff854fff92a3fff12bfff2510000000000001283020505210000000000000006c01e050005fb3ff27cdff2bf93fe1f2fff2
  | 1, 13 => 0xfffffffe57f8bfffffff77ff70000000000003effdfff77f77e6df1df3af8f79edcdfcfcf2f0000003dfbf7c000000faf7fae6df1df3af8f79edcdfcfcf2ffdefefff77fdfefffffff7ffff92fe27c57f0be93fe1f27ff2a003004004002800441000800
  | 1, 14 => 0xf7dfbffbefdfed7cfdfafadeffdefefff77fdfefffffff7fff5bbcfb3dfbf7c558b94aea5eeffffffffffffc100200088088b5c7afc204082c7cfdf0508050000000000003edbdf5f67f76b5c7afca4458ac7cfdf2528c506d01d83a80f416c01e0d800d
  | 1, 15 => 0xf92fe27c57f0be93fe1f27ff2e6df1dd28d0a39edcdf45ca055bbcfb3dfbf7d7dbbb4fef7fe1920e20c507086123203030d0b5c7afeb66ddc458b94ae25eeb5c7afeb66ddec7cfdfaf2defe6df1df3af8f79edcdfcfcf2fee7b54d69d2a3ba746b51da11
  | 2, 0 => 0xffffffffffffc100200088088ffffffffffffe92464b09888906d01d83a80f416c01e0d800d4a3850149922138302050d210e6df1df3af8f7befcffdfdf3ffff8507ff9223fff13ffff2555bbcfb3dfbf7d7dbbb4fef7fefff85dfff92f7fff13ffff25d
  | 2, 1 => 0xfd6fe6fe57f8beb7febf37ff30000003dfbf7c000000cac7aa5bbcfb3dfbf7d7dbbb4fef7fe0000003dfbf7c000000faf7fa02101000880201000000080005bbcfb3dfbf7d7dbbb4fef7fefffb54fffd2a3fff121fff250f7dfbffbefdffdfdfdfefefef
  | 2, 2 => 0xfff8507ff9223fff121fff250b5c7afeb66ddec7cfdfaf2defffffffd69d2a3ffffff55da151920e20c507086123203030d04a3850149922138302050d210e6df1dc2040839edcdf0508051920e20c507084103002020c04a3850149922138302050d210
  | 2, 3 => 0x5bbcfb3dfbf7d7dbbb4fef7feb5c7afeb66ddee7efffbf3dffb5c7afeb66ddec7cfdfaf2defeeff5df7bfaf7befcffdfdf3fb5c7afeb66ddec10fc1aa2dea0000000000003effdfff77f77b5c7afeb66ddec7cfdfaf2def429c1931ab874100000088008
  | 2, 4 => 0xfffc597ffba77fff9b5fff77ee6df1df3af8f79edcdfcfcf2fe6df1df3af8f51c9894cec72effffffffffffc12420a098089ffffffce5478bffffff05088559aceb3d73f5d6dbbb4fe77feffffffc204083ffffff050805
  | 2, 5 => 0xffffffd615283ffffff555a155bbcfb3dfbf7d181a80cac7aaffffffc204083ffffff353855f92fe27c57f0be93fe1f27ff21920e20c507086123203030d0fd6fe6fe57f8be93fe1f27ff20000000000003effdfff77f771920e20c507086123203030d0
  | 2, 6 => 0x5bbcfb3dfbf7d7dbbb40c808cffffffffffffc1002000880885bbcfb31ab8757dbbb4cec72e5bbcfb3dfbf7d7dbbb4fef7fe0000000000000612120303050eeff5dc204083befcff050805b5c7afc204082c7cfdf0508054a3850149922138302050d210
  | 2, 7 => 0xffffffffffffc302220189098ffffffdedd7abffffff75fad5e6df1dc2040839edcdf0508051920e20c507086123203030d00000003dfbf7c000000faf7fa06d01d83a80f416c01e0d800da44304c20408282444b010801fff8507ff9223fff121fff250
  | 2, 8 => 0x21228540000008a052a044004820008002400a010001f7dfbffbefdff9ededfcfcfafe6df1df3af8f79edcdf8f8d2f4a3850149922138302050d210ffff5dc204083fffdff0508054a3850149922138302050d210ffffffc204083ffffff555a15
  | 2, 9 => 0x1920e20c507080002000000800000a20000508000200000080ffffffffffffd38322058d2984a38501499220100000008000e6df1df3af8f79edcdfcfcf2fe6df1df3af8f79edcdfcfcf2fb5c7afeb66ddec7cfdfaf2def0000000000003effdfff77f77
  | 2, 10 => 0xfffffffffffffffffffffffffb5c7afea46d8ac7cfdfa72de7f5cfaffb67ddfcfdfdfef6feff92fe27c57f0be93fe1f27ff2b187ab6966d5ec58fd5ae2deee6df1df3af8f79edcdfcfcf2ff7dfbffbefdffdfdfdfefefefffffffffffffc71232038b0d8
  | 2, 11 => 0x5bbcfb2962d5d7dbbb4ae25eefbbffb7dfff7ffdbff5fefffee6df1de3268d79edcdf8f0d2f0000000000000000000000000b5c7afe3268d6c7cfdf8f0d2f0000000c507080000003030d0fffffffffffffffffffffffff0000000000002c7cddfa72d67
  | 2, 12 => 0xfffffffffffffffffffffffffe6df1df3af8f79edcdf0d880de4cf0df3278d78edcdfcf4f2ffffffffffffffffffffffffff00000000000038edcdfc74f27ffffffeb66ddfffffff0d088d000000149922000000050d210fffffffffffffffffffffffff
  | 2, 13 => 0xf9afeb7d77f5fedbff5fe7ffefffffffffffffffffffcfcfafffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7dbbb4fef7fefffffffffffffffffffffffffffffffff77fdfffffffff7fff0000000000000000000f27772
  | 2, 14 => 0x6d01d83a80f416c01e0d800dfdefefff77fdfe93fe1fa7ffaffffffeb66ddfffffffaf2deffffffffffffffdfdfdfefefefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbff5fefffefffffffe57f8bffffff050885
  | 2, 15 => 0xfffffff207883ffffffc74f2700000001a8074000000088008fbbffb7dfff7ffdbff5fefffe0000000000003e93de1f27f72ffffffea46d8bffffffa72de7fffffffffffffffffffffffff04c00d83200d406c01e0d000dffffffc204083ffffff050805
  | 3, 0 => 0xffffffffffffc558b94aea5eeffffffffffffd7dbbb4fef7feffffffffffffed10fc1aaadeae6df1df2078839edcdfc74f27ffffffffffffffffffffffffffdefefff77fdec7cfdfaf2def00840921228540488948e052e06d01d83a80f4100000088008
  | 3, 1 => 0xffffffe3268d7ffffff8f0d2fffffffffffffffffffffffffffffffff3af8f7ffffffcfcf2fffffffffffffd1c9a94cec7aefffffffbefdffffffffefefeffbbffb7dfff7d7dbbb4fef7fefffffffffffffffffffffffffb5c7afeb66ddec7cfdf0d088d
  | 3, 2 => 0xfffffffffffffffffffafadeffffffff3af8f7ffffff0d880d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe07c07f03e01fe1f00ff031c183800000000000000000001b003007800c1da0000ef00ec60e1c73878f0000000000000fff0007ff8003ffe001fff000c60e1c00000031e1c1800000031c183eb664cc0000018f0c0f000c780001b30001ba00003f0
  | 0, 1 => 0x31c1838000000c1c3c6000000ffffffffffffc000000000000fffffffffffff001c01c00f00000c780001b301c1bb00ec3fec60e1c00018331e1c1800030031c183eb664ccc1c3c7af2cef01bc7b0079b3c001ba00003f0f80fe07c07f00000000000000
  | 0, 2 => 0xfe0ffc7f87ff3e01fe1f00ff001bc7b0079b3c1dbbb40ef3fec60e7c7387bf0001ba00003f000000063060c00000018f0c0f000c600001b00001ba00003f0018c1b006183c000000000000ffffff8000003fffffe000000c60e1c73878f31e1c19cfcf0f
  | 0, 3 => 0xffffff8001b33fffffe0003f0c60e7c00000031e1fb8000000fe0ffc7f87ff31e1c19cfcf0ffff183fffe4cfffe001fffc0ffffffffffffff1e1c19cfcf0f31c183806000cc1c3c60000e001bc7b0079b3c00000000000031c1838000000c1c3c60000e0
  | 0, 4 => 0x31fdfb8000000c1c3c6000000c7be7f00000031fbfbc000000fff3e7fffe7cfe3e7eff13cf10000007ffe4fc000001fffc0ff80fe07c07f00001ba00003f036319c689e430de23d9a0dce0ffffff9cf9f3ffffffe70f3f0f7cf9ffbe7cfc000000000000
  | 0, 5 => 0x31fdfb8079b3cc1c3c6000000ffffff8c7870ffffffe3030f039f1e38c7870ce1e3e63030f0c00e607007b03001fa1c00ff0000c1800018301c18100ec30ec60e1c00018331e1c18000000fe0ffc0000003fe1ff8000000000c780001b30000000000000
  | 0, 6 => 0x31c183eb664cc0000000000000000007f864c0000001fffffff9cfe38000003e1dfe6000000000c1863078f01c18118fcf0f018003006000c0183840e20eeffffff8000000c1c3c600000006400483800c3fffffffffffffff0007ffe0c3ffe001fffc0f
  | 0, 7 => 0x384d988c01c30fc58523ec30ef7cf9f8000003dfdfde000000ffffff8079b3ffffffe0003f039fdfb8c79f3c00000000000031cde38001b00c1dbe60003f0ce3e7c1499b333e3c3850d310f9bffb7c7ff3c00000000000039f1e38c7870ffffffe70f3f0
  | 0, 8 => 0xc60e1c00018031e1c1800030031cde38000000c1dbe6000000c00e007007803001c01c00f000000007fffffc000001ffffff064c648381bc0025baa0103f1ffffff8001b03fffffe0003f031c183806000cc1c3c60e20eefe4384ff864c3e2444bf10c01
  | 0, 9 => 0xc78e1f73e78fc000000000000c7be7f0079b3f1e1c18000000fe4384ff864c3ffffffffffff07f01f83f80fc1fe01e0ff00f01800363660cc0183858f2cef00000063060c00003818f0cefffffff9499b33fffffe50d310fff39ffffe4ffffe45ffffc0f
  | 0, 10 => 0xffffff80000031e1c18000000ffffff8079b3ffffffe00000007f01f83f80ffffe45ffffc0fc1fe03f07f80f01fc07c03f00c60e7c0001b031e1fb80003f0fffffffffffffe01fe1f00ff001800363660cc0000018f0c0f31c183806000cc1c3c6000000
  | 0, 11 => 0xc60e1c00018331e1c180ec30e01bc7b0001b001dbbb40003f031cd9beb67cfc000000000000fe0ffc7f87ff0000000000000fff387fffe4cfffe45ffffc0f00000073878f0000001cfcf0fc60e1c73878f00000018f0c0f300de06807f00c01be1a00ff0
  | 0, 12 => 0x830600418303fffffffffffff80fe07c07f03001c01c00f0001bc7b0079b3fe2444bf10c01018c1b006183c1d9b940ee3ee000000000000000000000000001b00000780001da0000ef00e3001806b064c0c003c1af0cefce3e7c1499b33fffffe70f3f0
  | 0, 13 => 0xc00e1870078331c1c11cecf0e083060671e3c02020219f1c1ff60f9c7b87cf0000000000000fe4384ff864c3ffe45ffffc0f31fdfb8000000ddfbf60000000000006b664cc000001af2ceff80ff87c07f30000000000000f7cf9f98e1c3fdfdfde60e3e0
  | 0, 14 => 0x307df8eb1fff0dc7873a1df11fff183fffe4cfffe001fff000f80fe07c07f001fe01e0ff00f000c1863078f00000018f0c0fc7b26773fe3cf03a7adc13cf131c183eb664cf3e3c3850d310fe0ffc7f87ff3fe1ff9ffcfffc1be7b707fb3f001c01c00f00
  | 0, 15 => 0xfff384fffe4c3ffe44bfffc010000000000003ffffffffffffc7be7f00000031e1c1800000001b003007800c1da0000ef000c60e1c73878f0e1e3e63030f0f7cf9ffbe7cffdfdfdfefefefc60e1c73878f3001c01c00f00cf820714e000f23878c5e20ee
  | 1, 0 => 0xfe4fe4ff87fc3e25febf10ff1fffffffffffffe2444bf10c01fffffffffffffe00441f00c00c7be7f73ffbff1fbfbdcffffffff0007ff8003ffe44bfffc0101bc7b637fbfc1dbbb58fffff31c1838000000c1c3c60000e0c60e1c0000000000000000000
  | 1, 1 => 0xfe03847f864c3e20449f10c01ffffff8098033fffffe00d000f84fe0ff07fc3e05fe3f10ff131fdfbeb7fffcddfbf7afffff380de00c01f00e01be03003f0ffc387ffe64cfe3c7cfff2cef304180eb064c0c04043a10c013181836b664ccc183c5af2cef
  | 1, 2 => 0x180030000000018384000000ffffff807830ffffffe0030f0ffffff9499b33fffffe000000ffffffffffffc001ba00003f0c6020473860c3020409c10c010000007f67fcc000001ff2fffc7be7f73ffbfc000000000000ffffffffffffffffffe000000
  | 1, 3 => 0x31c183886040cc1c3c62020e0cfbe7f14f9b3c000000000000fffffffffffff201c205003100000000000000ffe3fe3ff0ffcfbe7f14f9b3f3fbfbc5ef3fe003c780019b301c383000d31007f01f83f80fc1da0140ef00ef9bffb7c7ff3fe01fe1f00ff0
  | 1, 4 => 0x1b01b007803c1da0140ef00ec80e601401b03201fa05003f031fdfbeb7fffc000000000000c7be7f73ffbff1e1c19cfcf0ff9cfe3ff67fcfe1dfe7ff2fff3001806806400c003c1a00ce0fff180fff8403ffe043fff00039f1e3ef7e7cce1e3e7bf3cff
  | 1, 5 => 0xffffffeb664cfffffffaf2ceffff2047ffe0c3ffe409fffc010000007be7cfc000001efefef3841808c00400e04042300000ffffffffffffc0000018f0c0f00000000000001dbbb40ef3feffffffffffffc1dbbb40ef3fe0000007fffffc000001af2cef
  | 1, 6 => 0xce3e7c1499b333e3c3850d31031c183eb664ccc003c1af0ceff80fe00001b03e01fe00003f039f1e38c7870ce1e3e63030f039fdfb8c79f3cfdfbf63ef3fe31c183ffe64ccc1c3c7ff2cefffffff886040ffffffe2020e0c60e1c63078f31e1c198fcf0f
  | 1, 7 => 0xfff3e79cf870fe3e7ee7030f000000000000001fe01e0ff00ffff3807ffe403ffe441fffc000000000000003dfdfdfefefefce3e7c1499b331e1c1840c300f9bffb7c7ff3ffdbff5fefffeffffff9480003fffffe500000ce02041480003220408500000
  | 1, 8 => 0x1bc7b0079b3c1c18100ec30efe4384ff864c3e00441f00c00000e7c0001b30001ffe000fffce3e7c779fbf33e3c39dfdf1fc60e1c10818331e1c1840c300fffffffffffff22040850000031c183eb664ccc1c3c78f0c0fc60e7c7387bf31e1fb9cfcfff
  | 1, 9 => 0xce0e1c77878f33e1c19dfcf0fffffff9081833fffffe40c30039f1e38000000e1e3e6000000ffffff8079b3c0000000000003001806b064c00000018f0c0f31c183eb664cc0183858f2cef0830600418300202020101010fff180fffe4c3ffe043fffc01
  | 1, 10 => 0xffffff8c00703fffffe3000f0ffffffffffffc01e006003000ffffff8079b3ffffffe0ef3fefff2047ff8003ffe409fff000ffffffffffffcc1c3c7af2cef0000000000003e2444bf10c0101bc7b0079b3c1ffbbe0ff3fffe4384ff864c0000000000000
  | 1, 11 => 0xc80e601401b03201c20500310f60f9c7b87cf3de1fd9efcfefffffff807800ffffffe003000ffffffffffffcc04043a10c01fffffff3878f3ffffffcfcf0f31c183eb664ccc1c3c60e20ee31fdfbeb7fffcc1c3c7af2ceff80fe07c07f03e25febf10ff1
  | 1, 12 => 0xc00e1873078f31c1c11cfcf0fffffff8418303fffffe101010f80ff87c07f33fc1ff1fecffe39c183ef664cce1c3c7bf2ceffff004fff80c3ffe00bfff00100000000000033e3c3850d31001f003807800c1fe01e0ff00ffe3ffc7c9ff33fe3ff9f0dff0
  | 1, 13 => 0xfffffffc07f03fffffff00ff00000000000003fffffe0ef3fefe4f9cff87cf3fe5c5bffcf0f0000007f87ff0000001ffcfffc60e1c70078331e1c19cecf0e31cde3eb67fccc1dbe7af2ffffe0fe47c87f03e21fe9f00ff0f803807c06403e00441f00c00
  | 1, 14 => 0xf7cf9ffbe7cfcc1c3c7af2ceff80fe07f07fc3e01fe1ff0fff01bc7b0079b3c0183840e20eeffffffffffffce040423000003001800000000c003c00000000000000000003fdbff5fefffe31c183886040cc1c3c62020e007b01f03f80fc1fa01c0ff00f
  | 1, 15 => 0xf80fe07f87fc3e01fe1f10ff1c60e1c10818331e1c1840c300018c7b0061b3c1d9bb40ee3fe01b063007830c01a3a40030f031c183eb664cc0183840e20ee31c183eb664ccc1c3c7a00ce0c60e1c73878f31e1c19c00f00fe7ffcff9fff3fe7c7bf1df11
  | 2, 0 => 0xc60e7c7387bf0000000000000fffffffffffff020409c10c0107f01f807803c1fe01e0ef00efe7ffc9c99f33fe7c7a70d310c60e1c73878f33e3c39dfdf1ffff0007ff8003ffe01ffff00f01fc7b8079b3c1dfbb60ef3fefff003fff80cfffe007fff00f
  | 2, 1 => 0xfe0fe47f87fc3e21fe9f10ff10000007fffffc000001cfcf0f01bc7b0001b301dbbb40ec3fe00000073ffbfc000001cfffff06301c00980301e201800d00001bc7b0079b3c1c1bb00ec3fefff384fffe4c3ffe001fff00031cd9beb67cfcdddbd7afefef
  | 2, 2 => 0xfff003fff800fffe007fff00031c183eb064c0c1c3c7af0cefffffff8019b33fffffe00d31039f1e3807830ce1e3e60030f0ce3e7c7f9fff33e3c39f1df11fe4f9c8000003fe5c5a00000039f1e38c7870cc1c3c62020e0c63e7c1099b331e3c3840d310
  | 2, 3 => 0x1bc7b0079b3c019ba40e23fe31c183eb664cce1e3e7bf3cff31c183e86640cc1c3c7ae2ceece0e7c7787bf33e1c39dfcf1f31c183eb664ccc003c1a00ce00000000000003fe1ff9ffcfff31c183e3660ccc1c3c78f2cef000c180001830000000000000
  | 2, 4 => 0x1f003807800c01e006003000fff0007ff8003ffe001fff00ec60e1c73878f01c18118fcf0fc60e1c73878f01c18100ec30effffffffffffc02400a010001ffffff8c7870ffffffe000000018c630061b0c019ba40e23feffffff8c00403fffffe300000
  | 2, 5 => 0xffffff9401b03fffffe50031001bc7b0079b3c001800000300ffffff8000003fffffe3030f0f9ffe3fc7ff0fe1ffe7f03ff03801e00c00700e003e03000f0fe4fe4ff87fc3e01fe1f00ff000000000000031fbfbdcfffff31f1e3887870cc1e3e62030f0
  | 2, 6 => 0x1bc7b0079b3c1dbbb4000000ffffffffffffc000001f10c0101bc7b00018301dbbb40ec30e01bc7b0079b3c1dbbb40003f00000000000000e1e3e63030f0ce3e7c00000033e3c38000000ffc3878000003e3c7ce000000ce3e7c0019b333e3c3800d310
  | 2, 7 => 0xffffffffffffc202020101010ffffff9cf9f3ffffffe70f3f0000c1800000001c181000000039f1e3fffe7cce1e3e7f13cf10000006b7fffc000001afffff01f01b83780fc1de0160ff00ffff387fffe4cfe3e44ff13c01fff0007ffe4c3ffe001fffc01
  | 2, 8 => 0x63060c00000018f0c0f06400483800c002400a010001f7cf9ffbe7cff1e1c19cfcf0fc60e1c73878f31e1c198f0c0fcffe7f94f9b3f3ffc3e50f310fff0000000003ffe000000000ce0e7c1481b333e1c3850c310ffffff8000003fffffe50d310
  | 2, 9 => 0x39f1e38c7870c000000000000000fff8001f3c001ffe0003f0fffffffffffff3e3c3850d310ce3e7c1499b30000000000000c60e1c73878f3001c01cf0f0fc60e1c7f87cf31e1c19ffcf0f31f183eb7e4ccc1e3c7af3cef0000000000000ddfbf7afffff
  | 2, 10 => 0xffcfffffe7fffffdfffffefff31c183e806400c1c3c7a00ce0f1cf83fb67ccfc1dfc7ef2feff84fe0fc07f03e05fe3f00ff0318183686640cc183c5ae2ceec60e1c73878f31e1c180ec30ec78e1f73e78ff1f9f9dcfefefffffffffffffce1e3e63030f0
  | 2, 11 => 0x1bc7b006000c1dbbb40e20eec1be7b707fb3f1dbfb5cefffec60e1c63060c31e1c198f0c0f0000007f864c0000001f10c0131c183e3060c0c1c3c78f0c0f0000000c7870c0000003030f0ffffffeb7ffffffffffafffff0000000000000c1c3c7af2cef
  | 2, 12 => 0xffffffff87ff3ffffffffcfffc60e1c73878f31e1c18000000c00e0073078c3001c01cf0f0ff9fffbff7fffffdfff7ffffff00000000000031e1c19cfcf0fffffffeb664cffffffe0000000000001499b3000000050d310ffffffffffffcddfbf7afffff
  | 2, 13 => 0xf98fe37c67f0fe19fe5fe2ffefffffffffffffffffffcfcf0fffffffffffffffffffff00ff0f7fffffbfffffdfffffefffff31fdfbeb7fffc1dbbb40ef3fefffffffffffff1fbfbdcfffffffffffff67fcfffffffff2fff0000000000000000001ffffff
  | 2, 14 => 0x6001c03800f01e00180fc00ff9cfe3ff67fcfe01fe1f00ff0ffffff806000ffffffe0e20eefffffffffffffdfdfdfefefeffffffffc7ff3ffffffffefffefffffff3ffbffffffffcfffffffffffffffffffdbff5fefffefffffffc07f03fffffe000000
  | 2, 15 => 0xfffffff007803ffffffc00f0000000003f80fc0000000ff00f31bdfb687ff3cddbbf5aefffe0000000000003e01fe1f00ff0ffffffe806403ffffffa00ce0ffffffffffffffffffe0ef3fe01c00383600cc01c0060f200fffffffff864c3fffffff10c01
  | 3, 0 => 0xffffffffffffc0183840e20eec7be7f73ffbfc1dbbb40ef3feffffffffffffcc003c1a00ce0c60e1c70078031e1c19c00f00fffffffffffffe1dfe7ff2ffff9cfe3ff67fccc1c3c7af2cef00000000000000000000e000e07f01f83f80fc000000000000
  | 3, 1 => 0xffffffe3060c3ffffff8f0c0fffbfff7ffffffffbffdffffffffffff8001833fffffe0ec30effffffffffffc1c18100ec30efffffffbe7cffffffffefefeff9bffb7c7ff3c1dbbb40ef3feffffffffffffffe1ff9ffcfff31c183eb664ccc1c3c6000000
  | 3, 2 => 0xfffffffffffffffffffaf2ceffffffff3878f3fffffe000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 402 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 402 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 402 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 402 then wireAt i else 0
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
  | 5 => 3
  | 6 => 138
  | 7 => 706
  | 8 => 557
  | 9 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xcf390a3497c10e005cc3c350
  | 6, 0 => 0x79ea5c21765fcf0a74b99606732e289c71519bf8714c953766779d77650f0f6f617662f1609a33f05f2194015ea192f85cbc57065a69f59457589bcd575116b1543d4bdb52f72eb952a79e3a4e165b324c0beb8f4a5f479a49fbbfeb48fafa2e48d260884713d679462100ca451ceeff4487447b443bdf2841e818b04046edc63dee2db33cff2dcc3c851136392da8cd34a5123b33ce08df31ac89e4314d0931313413e52d9dfab528d4043a28af2a7e2669911c252a219f22f1f96020d6c39e20bc768b1d2cc11b1bda7b7a149621fe146e3e0d115a857d10d4cec30ee8f2e10cf5cb980c04c1040bdb1f540a7d46020a1aece308ff9d4c0519b25d047a969b
  | 6, 1 => 0xefaf3afbee7769bfecf4d4e2eab58d2fe8c03e6be7b7c689e5b6f464e4ffa215e38e072ae110cf49e0f40e60e0a27d38df648fdede01cf6fdbd9a747d603bcb5d356563acfc672a9cf26025fcc5279eaca0af773c53d3099c4fc4be0c3211fffc2c69df7c0ec092fbfd6c66abfb620d1bc7ee91dbbb17a2cb85d8f89b847217eb779322cb574600ab345e6f8b30aaa60b063e8dbaffb6d90ac5571c6a9be293aa47822d59fc7722b9e3eb0ab9dfcdabe9ddb6f9698e7a1de98a6bd259792ae3f96ec7306956e25ec8fbdb1ba8eceb1d38d881c188cd944d389f0aafa88055054846c00dd8186d23381688fdc80cb2d477ea272dd7cf7bff77aeade9f7a7eae85
  | 6, 2 => 0xffb3482efe32b931fa207802f9908b1af88fc393f5445272f507f488f4389919f41e0065f01894a9
  | 7, 0 => 0x16e92231164c7bca162e183415fe48371521965a146ac20b14233610137d159a13152214127d7552125300e012373fbc121b1c3311d1d2a611a581a2118dea8810ffcc9c10ef09dd102d253b0feaf8120fa26a3a0f0196f50ead73c50e150fb00d883b0a0d69f8b30d0c48db0d0349c40cb621c30c51f0e90b90d24c0b73ed6f0b14f6d90ab0b4be0aa1d2650a6cb8d80a35e04f0977b66d08bc36c60891d3ec08730c6c085814c6084799070800c97f07cd36df07531a490706cc2a06ec477606eb86ba05b2248e05af99e5051b478104f14f0b0477103604034158033088f4027a56cc0276bd5202608f560220a752012387170065946b0061b6b90013caee
  | 7, 1 => 0x2cf923f02c6d3bcb2c5edd722c4992882c33ee972becf9ce2ba14e5f2b7ceedd2b7caa832b6264c42b57f9062ae907422ac4af9d2a9d14172a205bc92a1d15ee29e348752998a191297ecb20296f9c0b2945291728a63d6f28945504278a60192763fe5f26bde4b6267331a1265d76572617deba26089d152604191424d206b724a340dd24a1ae6b2465667b2454858b23daaaca23b18ef12355f38722fe1ce922ee67972277646122296db4221f1fc42199e12d21944118205b4efb1f3b29621ebb6f221e3e58771dbc7a0b1d9e8e0a1d8646611d75a74d1c1b4f211be51b771aee9d1a1a7c3e521a64ce4919c28f0e1990eb4717c4581e174e2d181720c066
  | 7, 2 => 0x44e232704481bf7b43780cde42aa1d8c4167fe0c413538524103030f40f555e2406ff8b64062af31404d951940383abf402ec0494025fcac3f7cbd1d3f29cd7a3ece0e933e37de0c3dc5e4f53d46296d3c1fa50b3bf15eaf3bd1da953bce382f3bcb07e53b94d43b3b4d59693b2a700239fdceb838ae67c738095fd837f2229037d56d43372d54f936708708358c2a0f34a481ec347c9b2f3422ace63416970033a2557d32bcd483328181fc325f8e1f32574ada31f80083313979af3109978c30ea050630be6335305d900f3056d59930437d853028c1e92fa90e352f817f762ea2529b2e7bff952e2d98992e0e66b52df25c012d81fb0b2d725bdd2d1ef997
  | 7, 3 => 0x5f3a34d35d81b6995ca815a85c830ccf5c8038c55beec3b25ae478d45acaf7bb5aa7cd8a5a8bbacd5a56edbf59b50b98599cbae659434dea5926e5ae58d65031582d2a5957a74de65783654a56f8edde56eacb8856c51a705646943d55fdb33155c46f86554f41b6553be2d354ff3522549072755297844d52313ac0521cd35f520526955192065251052cb4508cb812506e1bf9505711a4502d374050145d9c4f4815b24ef6eb3c4e520b5f4d80f76d4d25fd534cba1ea64ca2adc54c1cf48f4bc776294b99365a4b1fdc7a4b07b1ca4a30740949e8480048a6f855485aadf0484b38dc48471d16483e998a47f5327947c5c90a46a69d5b468d284d45ee5d03
  | 7, 4 => 0x76d8eee676c17edd76b2f5ee7655c9c17621fad2760ff90575b2629175904a58748c324d7480cfe87448caab7429fa1473e1f4e6736965346f31856c6e21c6c16e13287e6e1219f96dea9b1c6d80e6b96d53d52f6cf2899a6c41baa96bd624f56b9782666b9213156b7f01cc6b5bdf6b6a957b3e691db11f6810395f67daed8f67cdcc3e6742d588673f4c28670ea1b2670a92a766cac7ce669f3fe1666cd6ad65d4670165a1aa9e6546fc1964e4a61b64b7501c642b931f6421a20f63e0daa363d7187c63933686638c302e63794d07634eaca462c734b96261d50e6240e6e8622c095161ba7c196112d7f5602d75d8601628c45fec8ce45fbcb2695f57bf11
  | 7, 5 => 0x8f5456ba8def29128da15e9c8d44168d8c384a368bef21da8bba12428ae40bd28aa4cf7d8a1f905889c5d39089c1a69789a4f14a8963a49188fcd90088db1f0e88abae2b888f042f875bae168698f625856ed5b285516362850c7c938502ee03848c588a841edd2e8415ca2183d5aded83c0aef383bddf9e83b3d10982748f4e821748ea81f845f0803527297fd990097fcd998d7f7740317f6984797f4eebc57f4627427ebd748f7e19168f7e0554697dc0c5337d4c2e8a7d30faa97cfd474b7c4660437be3ffbf7b917a6e7b6825987b4980097b3f20127b358d7b7b31f1ee7ae2c92f7acebcfa7a9af9cf79f6d08479a8551f7951cb4877be808d7770fcf6
  | 7, 6 => 0xa658f42ca64ab06aa62ed8f9a610798ba5df58cea506fc81a3d11756a2d4b0bba29e7d11a11191f4a0f06665a07cd7e7a000a7f39ffa87579f4f3b7b9f347fa69ef5815a9ebf4db09e9e743a9e7462ac9e1e4d7c9dc4aea09d68ba619d336a2b9cc06a8a9ca4ddc49c8b70dd9c1303029bafd1fb9bab27c59b919ef39adddd159a70e3e49a19de4199f40b7299f0740999bc5e8a99a96ef699078f9398b737d6985cac549805368397d0e66997bde10a975e2bd397332a14961e085b95ae31629599b6b0954bd84395307a5e951bd0ed95099b7f94d90086943088ac93b6f3a19334d6a19326fa4191b256139185352090faa972900b6836900b39ac8f9568fc
  | 7, 7 => 0xbb360bbabaf17c84bae69dbcbace1b3bb9a197a3b94572d2b89a4bd5b8665c48b864182bb804af12b7ae08a2b7a3eb08b777c4cfb6c24fe5b5f18713b5f12616b5a4d64fb5839642b55bb435b51e30abb5186e92b4b711f8b413a0f0b404ef9ab3e015deb398956eb38e477eb3615525b3540f91b3269d65b321cb04b2de4f3db2dc8055b2998481b2754e97b2115aa0b19a7c7cb0f0de3ab084fd77af8c2f98af476e04aee7e1d2ae322b3fad8c9cebac50c798abc7603fab8b6851ab70864baafa63baaaaa1b96aa7ec95eaa39e027a8d94263a8be96eda8ba11dea8b96270a890d603a82d0691a7ac38f0a793f38da7643aa2a70b66daa6a7b05aa6a457c5
  | 7, 8 => 0xcf489faecf1ff9efcf007eb0cee30d64ce8bcaf4ce860bb7ce143b7dce0b0fa0cdc71827cd3d5fe9cd220eb7cd190410cd12eb77ccfc7b30cbecf604cb77d926cb214f4fcb021991caef0cedcaa76e4bca9be243ca4bcb1aca351ed0c9ed222dc9d83ae1c952a32ec91f1913c8ec387fc8a872edc89102e4c861f688c820d431c81bdad2c7d6f5bac71ad989c5f4d417c55a2346c5321e52c4ee8115c4843f77c45e942dc3f793dcc3936b41c362495dc1609695c151036bc0859176c067bbb5c03d8b37bfd5fd9bbfba1f23bfa908e1bf9f4a40bf602095bf2e94b3bf06a22cbefef43fbdbb3942bd816734bcdd7544bcb3d9d4bc64ff45bc458ba9bc1a0e58
  | 7, 9 => 0xe3d9d697e362e40fe3520091e32ef265e289872de25328dfe151dcc1e123dac1e0b1fdf5e056ecece02ea024e01c9ac7df1a80ffdebad3e1de73f97ede2a1898ddd8899add436c34dcf167ebdcd2ce94dc8699b5dc5e1492dbef145fdba2d7d6db9571fcdb78bcafdb73c42adae8fa02da3c3f16da1d75c7d9fa87a1d9b6fbf4d95a882ed8f52b96d8c49050d84d91e7d7f295bcd775a510d7444a92d72631afd6dfa86cd6d2720ad6a92867d69e9c4fd66023efd65437e4d5f4d95dd59032fad58d63a5d5669d3bd54b4f15d4441355d42be58ed3ec0409d3cda65fd2dd116ed2c583e7d20b26c3d1da1d1dd1a91410d130158dd0a7e05ad00cfa74cf647942
  | 7, 10 => 0xfd6e4288fd4457b6fcd3209dfcb7da38fc828758fc38c869fc088263fb600110fb3a3182faf53487fada76a0fa7ade33f933bea9f8d8aad7f818c3f9f7aedcd5f778a92bf75b0221f746a627f7335d8ef67bb4d5f677990ff55246cef48dc47df4293ac3f3730772f209b1aff1a888d7f1a0d7b3f1927c23f14b4844f0e783b6efe078cdef9432a7ef3c85c6eec5ff6fee8ec002ee5af4e4ee28c7bfedceb31bec951fcaec5b0c38ebcdba36eb8a7f9eeabd543cea86bbddea527f61ea3077b9e9fb83dee96737fde892bc86e87bdcd7e8314373e7ed4266e79ea438e6a8848de69c1567e6732d4fe651a75de53031e4e4d3fea7e4a10301e48d0c5be485ba91
  | 7, 11 => 0xfe9c11f2fe24ddba
  | 8, 0 => 0x23c8f7f12337f35b2301d1c921cb364621149d5020e76f1520d53b2f1f598dcd1f233dd11f1de2f31e57e5a11d80e1ab1d6cc1251c0a3f581bfa5e071b7a5e6c1afe2ed51aea0a4d1a8a871e1a702cc51a69146e1a0a9047194af0fa18d249fc17beeb9217200d3a168f19c115c9f8f413d4756313741cbf12afea6012034bf4113e8acd1134d98b1133706110fb98ac0ff546020f4fc88e0f06994d0e0815b50dd52f760c773f860c54853d0b1b9e2c0af405bf0ab35a530a7c280e0a7b81a909f7d68d09b19a3509362f25090539cd08f35af208ed0ac906e0688e069910f8066678db0540d19f04cbd7cb039fa6b50335e21d00e490f200cfb35b0028e6e6
  | 8, 1 => 0x4123d2d4404f1c0b404bf1993ff68f7c3f3c68383edf9d383ecda47d3eaffdf93e8e344a3e70b6583e376e473d421e443c82caf53c1a0eb13ad1ad2e3a18cd323958a0f3394fb8b4378e462f36b8da2f36a42e0836749073351f28e73517af4534f241283415ef49340a2dc333eafd3e3380ffa732b0539f326090e2321af59831e4c1ee31aa0186316d48f4316461b031579351313adfc02f2a78582eefab222ed9eb762e8161812e615bc42de250752d85324f2d0eeffb2cfa12642c54b4db2badc3472b7606152b6edaf12b61d0852adb030f2a709c15299a107d29652ddf28c93b4a26ce1b85263c19f42603f20d25b281e724582c84241156fd2406283b
  | 8, 2 => 0x5f8fb3395ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5df503545d17cb925ccd19515c4adc025c2d31435ad971495abc8ed05a3189ca5a2a1e4758d9d41758afec95586cdc5d5852fa17580d2cd357f47e255709eed656cab36256bd2aed56bc14ea561ff84d55cccda355b569575509264154faa4b653166aa952d9dbb35288adbf5259d3f64fb656414f3dc68f4f0792e54ea3b7004e1079c34d24897f4d1f0d0a4b8bd0864b7de220493fdda948812873485d335648262bfc47aa8650479eb2bf4729fcca4714695646e7186a467d24f34603968e4518904744a1f9124333e52643007ac4428905764273a13c426ce24241bedf3841a5e61041579f7d
  | 8, 3 => 0x76f5200b76104223758352767546e97a7506df3b748f851c74755ecb7433b9e77432ac4a73d6544573c806ee739aba4d73881af1723243b5723112c271996dbc712eded3709f29e06ffb47d66ff842d26fdeeb236fd1ee616ecbe70b6e9f6f316e4fad386dc9ac696db13d6a6d7021b16ce1db266c3fb0cc6b6945db6b1be9d66aad1ab569dfd8626990f250696c7d4d68cac95768aea17d687be4eb68745794686b79bd6822534b67c383356633c4bb661c891c65a9e55465a3f96a657e3cb1653f837664fe0ced644e532663e0daa362e4a824623d59bb621093cc61ea5a3f61c4ca09619d587e615fcb7161437d3a611f4c9560de9ed76067bfc35faa0f48
  | 8, 4 => 0x95beaa369575775e93ef512a93ed392e931eceb792dc4323925f47ca924c0e4492271bc3913ca0a8913294779107494b909a114e904481bd8fa7fb968ebc3eb38e6174548e2754df8d7050208d1b13c98c3337a98bfe1f158bd5dd3d8b56f2bb8b313f378b0bc2d48abc432d8a80765f8a31c0758955c91a891d8b7387d44ae6873abcfc869920c3863e8dca85618e77848e73398379858d8335bccb8315e72a8245fc6c81cb3c7180df7e4d80bf2f297f4e6f717e29b6107cd1c3137bf5a68f7be224367ba151157b9742f07b6994847b34b1e67a915ed17a7d51517a73dcc57a4a86af79cff73d79b5eae579026b7678bbf1df78964af57761408c775fe21d
  | 8, 5 => 0xb4cd11d0b4c98cf1b3a73663b2eae545b1c03c6db1b9b89cb1935d20b0ba412eaf8570ebadb40031ad8c9cebad485a32accacc8dac905a35ac4c2b00ac040c56abcd1555aba72f48ab8343f3aaab0016a9dcb0daa920f00ca8d2b317a87d0737a850758ba8117547a7bf70fea7a3524ca7a34756a7451c10a54897d8a2ec0fa5a2dc573ea1f93924a1adb17fa1227608a0580e3aa02f27be9fdffdca9f859b959e7fde839e2ebeaa9d7dd3be9d74f3089d5b548d9d4346a79cc887c49b7d32859b2729919af4a6149a74c3bf9a6fb1559a41571d9a328255999eced89953801d98c4220c98a02c33973ed5bb971b78fa971576b396a4d8cf95f6170295cf9faa
  | 8, 6 => 0xcf7e006acf451949cf2bfc21cee4c0d7cdfdc547cd087d4bcb9ed109cb56f0a8cb56e80ccb4cccc0caea6e3dcad798a1cacc134fcaada87dca5ab8daca247a61c93813c2c78ef939c702c5f5c6d80480c66be3ffc65b5b62c647bb61c5ef678bc5d12534c4c3a943c401c7bcc397ce49c368f1c3c35c2706c28895cfc24a4dcbc2054b3fc1c7c6d9c1a17268c1162fb5c0327cabc01f313fbffa6377bf932072bf6f06c6bf5373f7be9151c1bdadf2e6bceb6dddbca76cc7bc61b383bc493651baf6b536bac7e909ba7e2584b9c254c7b917cd8fb91526ddb8df237ab8d96746b8c5c946b8abfda2b84fe4f7b7f3667ab6e81122b6c6f64cb54ee1f2b5416367
  | 8, 7 => 0xeb6e52dfea6b2033e9b0e5b2e98d012ee93f5a03e90c618ae816f027e7484ecae6156434e5af2f94e54a75efe5439b84e4f1973be4ee52bee474394ae3e7eb29e39c45fae2699555e2466b42e1c2d238e1777f9de104526ce08bc2bae04b7191e02ff8c6dff6d8e6dfdc66f4dfb223dddf995cf2df632782def13f23deea97d0dedce255de2301cddd4e61d9dd2676c2dcdb46dbdc91d7bddc2cadd6d9ce1a0cd8f8827bd8b1e2cdd8a178c2d89d82d7d85ec19bd7575791d70629ebd6f86189d64c5e49d641f682d5785759d56e1b5dd5615f69d4c82989d4950c5cd3803890d303e22ad3019eb3d2ef3c3dd271b2e9d170931fd12c9509d0b4fe88cfe6e6c3
  | 8, 8 => 0xff4ee851ff42f187ff12e046fe9a5094fdae81a5fd6e4288fba678c4fb600110fb1df33cfa6270ccfa21c40afa15893bf9cf5244f9117f60f7ed02aaf7e6f7f4f7705476f7071055f7022c30f701f7aaf6b1a46cf5fca222f5d284e5f3f7ad9df2d80fa1f2d2750bf2721ab8f1d02b41f1585dc2f1551f9cf14b4844f0f80b73f0cb414af0ca0198f09436ceefced22eef56e089ef228e9eee7f9804ed4cb68ceca13251ec67ea40ec49cb77ec02065ceb937f53
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47dec9a6b6ddcd7784cbc2a3a1c2f82f95c03d8b37aa179779a31aba407be7163e7b9511f563e0daa34d8b8bdc475dbbe82a92cbe4227957f719d9378512859ef0120d0f3e0a79ceff0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84300800004218040000210c0200
  | 6, 0 => 0x840286018185119300c0c340a180606c041040303603108098185414300c0c000018020000001401018410060181800003004000060010405d4304c0303000006008000000210400000010820000354542030a32a60181c7041100c0c140a180607c036494303c210040981b0194404c0c288c98060600050c0202e01b24a181b2184324c0d320a180606c0404143038e82860181b00c9050c0c00000282020000014101
  | 6, 1 => 0x8e8286018185904100c0f80ca9906079d050c0303030286018180000300401808c828607c0364943036a3006a98183904100c0c000a180405c44041430300028601010000021040000401804041436015303000004208000000300400000a1804041a41040303423284298187814300c0f806c92860600050c020200000a0080a7055150c0c0000028202d80501530300000a008090098104c0e080a18060614048c0303
  | 6, 2 => 0xea1826018190104028c0f006a1aa60780350d530360028609818000021040208208806060000014101000006008005080420c0d80c22026060000014101423284298180000210400000010820000000c01000a1b00a98180000050406100a18060719050c0303000004208000014300809806c8286060003008202000004208061094254c0c0000108201cc404143030000060080000000504040000108201d4304c0303
  | 6, 3 => 0x4208005012300c0f084010260614068c0303000000a08080000050404000a18040400000c0100201302098180000300400000010820014464c030360100841818000030040000600284051810084303c21284a98180000300400000a1804040000014101050286018181814300c0c000018020006050c0303e01b24a18185041300c0d800a1aa60600000c01008e082201818000021040108c010a6071d050c0303
  | 6, 4 => 0x1a8c01aa60600300802020a1026018190104050c0c3c0a1806069c15454303e42020a181c1014300c0c0040180404c041014303
  | 7, 0 => 0x24601018011902880c00000000020000000003000140310180000000008008418040600350d52030000000001800000000000000000000001040a20300232601018001a30080c00ca0824060000000000000146a9018000000000000ca182406004641420300232051018001430080c00ca10240600000c01020000000000000003004080000000002000588120300000070810000a10080c000a01c4060000000001
  | 7, 1 => 0xb0810018420480c00820804060036494203001b20a101800000000040000028202000000210200192641018001640480c00c2202406002148420300000000000000000000c00c420240600000000000002c6490180000000004000000000000360152030002a011018010130080c0000028204000280e203001284a901800000000000000028204004104020300208601018001202880c000001820400050c0203
  | 7, 2 => 0x100000000000000000000200050c02030002c051018008005080c000000000000000000000000005081000c431480c000302a406003601520300028601018000000000000c019240600650c920300000000018000005040400012084060000004102002086090180000300408000102440600048c12030002884101800000000040000000002004200220300000010818009810480c00ca8044060000000002
  | 7, 3 => 0x2086a9018001210480c00000000020001908203000000a0808019500880c0000000002000000000200328409018000000000000091aa40600000000030002860101800000384080000000006006001620300000070810000230080c00c018a4060061101203000300710180000028408000000000600000c01020000000000000000184080082080406000000000000232031018001503880c000000c2040004840203
  | 7, 4 => 0x328649018010402880c000a180406000480a20300000000018018c40480c008201c406000004010200000050810011901880c000901c406004100a20300000000008000002040800000000000006406203003084a9018001604880c0000000000000000810200208031018010803880c0000000000000000000300024031018000000840800c01aa4060041041203003006a90180000000000008c98040600050c0203
  | 7, 5 => 0x70810004005080c008c82840600650c120300000000010000a20480c000000c204000000000000000000018000005840800000282020000004102000000a0810001430080c000018020000050c020300000000008011810480c00c210240600000000010000c60101800000000040060980406000541620300028011018001430480c008201440600050c020300028601018000000000400208804060036041203
  | 7, 6 => 0x18010102880c000101c406000000000000000a0081000000000000000000000003240a203001b04090180000038408000302840600000c01020000c01101800000000080000000000001041420300000600800018c40480c000000000000050d520300100601010001641080c00000000000000000003001302a9018001604880c00000000060000000001000000000080000000004006c8044060005908203
  | 7, 7 => 0x600800000000000400000000020000014102002320510180000210400000a1804040000000002000000b0810010830080c000002820400000021020023260101800143008080000000002006504120300000000018000030040800000000000000040102002320a1018011902880c000a180406000000a1020002c601018000000000c000502840600350d5203000000000180000018408000a01c4060000014101
  | 7, 8 => 0x1b24a1018010420480c00c21924060000000000000000a0810001600880c000a180404000001410100130091018001220480c004c08240600324c8203000000000100000200408000a02a406000000000300000000010018035480c000301c4060000080102001006010180000000000000001820400000141010002860101800d805480c0082080406003649420300000000000000021040000000000020025095203
  | 7, 9 => 0x32a64101800d820480c002a1aa4060005015203001928210180000000004000000000200000000010000000000800c904880c0020210406000000000000028601018001430080c0000180200000000000000000000008000000000800ca10a4060000000000000000000080000058408000000000000050c0203003004a9018000242080c0000000006003050820300100841018019500880c00000000060020081203
  | 7, 10 => 0x30810010803880c000000000400610c920300000040810000002840800820284060000080102000000000080000028408000321040600000000030032a011018019420480c000b01c406000000000000028601010004142080c000000000000008c0203002080a1018018440480c000a18040400304c0203000140a901800d542080c00c01aa4060000006102000240a1018001601880c00000282040000054103
  | 7, 11 => 0x100409018000630080c0060980406000000000300182011018001430080c00209804060000140101001aa601018005515080c000000000400360412030032864901800002004080082014406000000000100000000010010401880c0009014406000000000100328809018001420480c0000000000000290820300232031018004030080c000000000400050c0203000340a101800d900880c00000000020046406203
  | 7, 12 => 0x10000005040800001802040000004102000000508100000000000000d0804060010440203001b201101800000000000000180200000590820300000000010000000000c002c0044060040414203000000a0808011905080c0000000004000000000100000000000000a30080c006482840600000000000000000001800000504040000004206000000000100000050810000005040400091804060061081203
  | 7, 13 => 0x3282090180000000000000000000000000000020001401101800d901880c0000014204000080e2030001c609018000203880c008202a40600000c0100000000000100000000008000902a406003248420300004031018000630480c0000028202000000000000000000008005804880c00c6202406003649420300082011018000000000000ca2024060000000000000000a0810000235480c000000820400000c0102
  | 7, 14 => 0x100000000000000000000400038d52030000000000000000000000000180204000000000300082031018001430080c00031aa4060000000002000320310180000300400002001c40600464c020300000010810000000000000000000060060055203000006008000000000000000a1804040062101203000000000080000000008002000c40600058c020300028601018000a05080c00001802040000000002
  | 7, 15 => 0x10818019500880c0082180406000000000000000000000001230080c000102c40600028062030002c609018000000000c000000420400260122030002c07101800d435480c00c0192406000501520300000000008001a30080c000301c40600200c02030021040901800000000080000000000000000810200328609018000201880c00000000020000000000000000a0810004103880c008c8144060000002102
  | 7, 16 => 0xd505880c00000000000026041203000000000100000000008004098040600000000000020820101800c942080c0000028204000000000300000070810001610080c0000000004002148420300000000018018840480c00ca10a406000000000000000000010000000000c000000000600410c0203000280a90180000030408000000c204000000000000000000018008042080c000501c406000000c102
  | 7, 17 => 0x80000000000000b01c406000000210300300649018000000000c000001c204000008410300000000010001603880c00001802000041014203000002008100000000000008200440600048142030002c031018018032480c0000180200000001410100182601018001200880c00000000000060105203000286010100000028408000a21040600058412030032a64101800d820480c000000420400000c0100
  | 7, 18 => 0x8001430080c0000000002006001620300032051018001803880c006c0824060000016102000000a0808000a42080c004c980406000000810200232031018004021080c00408044060006814203001b2011018000000000000809804060046406203000000a081000000000080064980406000000000100000000008001602880c000000000000610c92030000000000000c431480c00012084060040414203
  | 7, 19 => 0xb081000000000040000000004000004010200000400810010403880c00000000060020081203000240710180000000004000000c2040000000000003084a90180000000000008200c4060000000000000000a0810001430080c000a180404000480620300230409018018035480c002a8a840600464c02030000000000800000000000000000000000000610200300429018019500880c000008020400000c0102
  | 7, 20 => 0x208201018005804880c0000180204000550820300000000018019440480c0000000000000000000200230649018008103880c000000000600654c020300000010810004110080c0000028204003640220300028011018000001040800000000020001881203000004208000000050408000000000400028c020300000000008010403880c0080804406000000000100004649018001430080c0000000004000000e102
  | 7, 21 => 0x1081800000184080000000004004040e2030000c0a1018001641080c000c80c4060000000002001920710180000000004000000000200324c820300028601018010101880c000b208406000080a2030001460901800c901880c00208804060000000000001302a9018001604880c000000000200000161020000040081000000000080000000004004641420300000600800000002840800000000040000000002
  | 7, 22 => 0xa98040600050c0203
  | 8, 0 => 0x84081800000000000000000004000000000200000030818000010040c0000028206000000000200000000000000005840c00000000040000000001000006008180000000008000000000600000811030000060081800000000080000000004000000000200000010818000002840c000022a2060000002103000000a081000000000080000180206000000000200000000000000000000400001802060000002103
  | 8, 1 => 0x8000001840c000000000000001051030000060081800000000080000000000000000e1030000000000800000000080000000000000000000200000000000000041040c000000420600000061030000001081800000000080000000000000004110300000090818000021040c000000000200000c1103000004a0818000005040c000001c206000000000000000070818000005840c000000c20600000c5103
  | 8, 2 => 0x18000035440c0000180204000000e1030000000000800000000040000080204000001510300000840818000001840c000021020600000000000000003081800000000040000180206000001610300000000000000030440c00000000060000016103000000a88180000000008000002c206000000610300000000018000042040c0000190206000001610200000600810000002840c0000180204000000a102
  | 8, 3 => 0xa8818000020040c000000c2060000000002000000000180000000000000021020600000c010300000000000000005840c0000180206000000e1030000000000800000000040000080206000001410300000000008000004840c00000000060000002102000006008180000000000000002c206000000210200000000010000021440c00000000000000014102000000b0818000042040c000001c2060000002103
  | 8, 4 => 0x5081800000000080000004206000000210300000000018000030040c0000212206000009410300000070810000002840c000001c2040000006102000000708180000000000000002c206000000210300000030810000005840c00001802040000108103000002a08180000300408000000000600000061030000000001000000000040000000004000000210200000000018000000000c00000000040000000003
  | 8, 5 => 0x18000040440c00000000060000016103000000708180000000004000000000200000c41030000007081000000000080000108206000000000100000050818000001840c0000000004000000e102000008a8818000000840c00000000000000084103000002008180000008408000000000600000c0103000000000000000000000000018220600000c9103000000a0810000001840800000000040000000001
  | 8, 6 => 0x428818000042040c000000c204000000000100000000018000002840c0000000004000001410300000050818000005040800000042060000000002000000708180000000004000001c206000000e10300000000008000000000c00000000040000000003000000b0810000001840c000000000000000000000000003081800000000080000000002000001610200000200818000041440c00000000020000002103
  | 8, 7 => 0x90818000003840c0000000002000000000000000000008000000840c0000000000000000a10300000000000000005840c0000014206000010510300000600810000030040c000000c20600001041030000000001800000184080000000004000001210300000000010000005040c000000000400000161020000064881800000000080000000000000000e10200000000008000010440c00000142060000095103
  | 8, 8 => 0x50818000015440c0000014206000000000100000010810000035440c000002c20400001011030000000000800000000000000210206000001510300000000010000003840c00000000000000000002000000b0818000000000c000000000400000161030000003081800000000000000000004000000000300000030818000041040c0000180206000000000200000000010000041040c00000000040000000001
  | 8, 9 => 0x80000000004000002c206000000000200000868818000041040c0000108206000000000200000000000000035040c0000102206000000000200000620818000005840c0000028206000010410300000000010000035040c0000000004000001210300000000010000000000c000002c206000005510300000000010000032040c0000004206000000000300000000000000005040c00001022060000000001
  | 8, 10 => 0x64881800000284080000000002000000e103000000508100000000004000021220600000c51030000000000000000000080000000004000000000200000050818000001840c000002820600000541030000000000000000384080000000004000000000100000820818000040440c000001c206000000000200000000018000004840c0000000000000010d10300000030810000005040c00000000020000000002
  | 8, 11 => 0x10000000840c0000024206000000a10300000010818000000000000000000040000016102000000a0818000002840800000000040000104103000000a0818000002840c0000208206000004010300000000010000004840c0000000002000001210300000420818000000000c0000000004000000000000000400818000030040c0000180204000000000200000000018000000000800000000020000000002
  | 8, 12 => 0xb0818000004840c0000028206000000000000000000010000032440c00000142060000000001000008408180000000000000000000400000c4103000004a88180000000008000001c20600000000020000005081800000000040000014206000004110300000010818000003840c00001aa206000000000100000010810000020440c00000282060000095103000000b0818000000000800000000060000000003
  | 8, 13 => 0x70818000030040c000001c204000000000200000000010000001840c000000c2060000000003000000a0818000001840800000142060000000001000000000000000000000000002820600000000030000000000000000284080000182206000000000200000840818000005040c0000000004000009410300000000000000045440c0000180206000000000200000820818000010440c0000000004000000a102
  | 8, 14 => 0x1000000000080000000004000005510300000640818000042040c000000000400000000030000082081800000000080000000006000000000200000000000000004840c0000000004000000000000000000010000030040c00000000020000000002000004008100000000008000000000000000061030000005081800000000080000000000000000000300000000018000000000c000020820600000d5103
  | 8, 15 => 0x7081800000000000000000006000000000100000000010000000000400002102060000002103000000a0810000000000800000000020000016103000000b0810000043440c0000028204000000000000000000008000031040c000010a2060000000002000000a0818000041040c0000208206000000210300000000008000035040c0000000004000000000200000000000000004840c00000000020000012103
  | 8, 16 => 0x820818000030040c00000242060000012103000000a0818000015040c0000000002000000e10300000050818000035440c0000004204000010910300000030818000000840c000002820400000000020000062881800000000080000208206000000000300000000000000000000c0000014204000001210300000600818000020040c00000a8206000001610300000600818000000000800002022060000000001
  | 8, 17 => 0x300000000008000005040c0000028206000000e10300000010818000025040c0000000004000010810300000000000000042040c00000000020000006103
  | 9, 0 => 0x4000000000200000000018000000000c0000000006000000000300000000018000000000c000000000600000000030000000001800000000080000000006000000000300000000010000000000c0000000006000000000200000000018000000000c00000000060000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 197 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 197 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_976 : ∀ i, 976 ≤ i → i < 979 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 976 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 979 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split z7_496 (range_split z7_512 z7_528)) (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592))) (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)))) (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))) (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 596 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 596 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (28075869664421890321547670545867177983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96047__k11_aux

theorem PEqualNP.Outside.V_meta_96047__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28075869664421890321547670545867177983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28075869664421890321547670545867177983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96047__k11_aux.upper, PEqualNP.Outside.V_meta_96047__k11_aux.lower⟩
