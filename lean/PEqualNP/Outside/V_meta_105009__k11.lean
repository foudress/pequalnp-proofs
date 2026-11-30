import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105009__k11_aux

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

def dom_103 : Nat := 0xff000000ff000000ff000000ff
def goal_103 : Nat := 0xa8a8a8a8a8a8a8a88080808000000000a8a8a8a8a8a8a8a88080808000000000
def roots_103 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffa0ffa0ffa0ffa0f000f00000000000ffa0ffa0ffa0ffa0f000f00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffff8888ffff8888cccc000000000000ffff8888ffff8888cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffa8ffa8ffa8ffa8f080f08000000000ffa8ffa8ffa8ffa8f080f08000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff88ffffff88cccc000000000000ffffff88ffffff88cccc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00ffffff00fcccf00000000000ffffff00ffffff00fcccf00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffa8a8ffffa8a8cccc808000000000ffffa8a8ffffa8a8cccc808000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0ffffffa0f000f00000000000ffffffa0ffffffa0f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffa8ffffffa8fcccf08000000000ffffffa8ffffffa8fcccf08000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_103
def pairsG : List (Nat × Nat) := [(3, 67), (5, 69), (7, 39), (7, 71), (35, 39), (35, 99), (37, 39), (37, 101), (38, 39), (65, 67), (65, 69), (66, 67), (68, 69), (70, 71), (97, 99), (97, 101), (98, 99), (100, 101), (102, 103)]
def r1sG : List Nat := [3, 5, 7, 7, 35, 35, 37, 37, 38, 65, 65, 66, 68, 70, 97, 97, 98, 100, 102]
def r2sG : List Nat := [67, 69, 39, 71, 39, 99, 39, 101, 39, 67, 69, 67, 69, 71, 99, 101, 99, 101, 103]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [106803575080259, 106683282441029]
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
  | 0, 0 => 0x7c1f0c639d4a4f4637fffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f4d6bbd5adf7ffffffeab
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

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

def isoMv_115 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000cccc0000cccc, 37, 39)] (by decide +kernel) (by decide +kernel) low_109

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 64, 72)] (by decide +kernel) (by decide +kernel) low_115

namespace S_126
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 50), (18, 82), (20, 84), (22, 54), (22, 86), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 50), (36, 44), (38, 46), (38, 54), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (64, 72), (64, 80), (66, 74), (66, 82), (68, 76), (68, 84), (70, 78), (70, 86), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 26, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56, 64, 64, 66, 66, 68, 68, 70, 70, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [72, 74, 44, 76, 46, 78, 80, 50, 82, 84, 54, 86, 88, 58, 90, 60, 92, 62, 94, 50, 44, 46, 54, 44, 104, 46, 58, 106, 50, 112, 54, 60, 116, 58, 60, 120, 72, 80, 74, 82, 76, 84, 78, 86, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [112279910371400, 112279742990416, 46618450350152]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffff800000000ff007ffc00000e0f87f03ff0f01c0778e3ccccc00e6e6db2ffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffaa494aaaaff44fffc05555e8fb7f03ff0f05c2f78e3ccccc25e6e6db2ffff929055b6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

def isoMv_119 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_iso isoMv_119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111

def isoMv_125 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_iso isoMv_125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 67), (5, 69), (7, 39), (7, 71), (8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 50), (35, 39), (35, 51), (35, 99), (36, 44), (37, 39), (37, 45), (37, 101), (38, 39), (38, 46), (38, 54), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 80), (65, 67), (65, 69), (65, 73), (65, 81), (66, 67), (66, 74), (66, 82), (68, 69), (68, 76), (68, 84), (70, 71), (70, 78), (70, 86), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [3, 5, 7, 7, 8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 35, 35, 36, 37, 37, 37, 38, 38, 38, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 65, 65, 66, 66, 66, 68, 68, 68, 70, 70, 70, 96, 96, 97, 97, 97, 97, 98, 98, 98, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [67, 69, 39, 71, 72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 88, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 50, 39, 51, 99, 44, 39, 45, 101, 39, 46, 54, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 72, 80, 67, 69, 73, 81, 67, 74, 82, 69, 76, 84, 71, 78, 86, 104, 112, 99, 101, 105, 113, 99, 106, 114, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [106898334755912, 62858478178354, 112378547548784, 58460431794983, 112279759831888, 58459759455271, 77095558786376, 112336501557292, 106683585155139, 106881220366437, 106778074042441, 62901427980332, 106838271084643, 58459323247655, 112379451101234, 112284054734930, 46618470853960, 62901427849260, 106880985876592, 112249561887312, 106786496202821, 112395723884624, 34218728762440, 112279910371400, 58460433901612, 107868831560528, 62858478309426]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 69
  | 7 => 580
  | 8 => 489
  | 9 => 39
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x64dcbaae18ebc01d
  | 6, 0 => 0xcca05387be67bfb3b8f756e3b1c02771b18b6e5badf4fb33acde5b1d927131f58b72df238aed58dd8aa60aed7e308c697c7971a77b753c8e7a1c710c77eab19a762cd21a7527bdc372a44a3f72375bc070fac3ec6afc370d6ab4e91d65dbb6055ec18ae85e0f80d65e0cd01e594311d4578223e155bf7ac255369bf351576c925109a21c4c01a8be4b7f74614b16b0844ae5a57b4a219f00494c11003ef414d03ed069183701c37135ecb16430d6b87e2c0753bf2b17331a27d868c427ade2c52343b2972190d39720f9261c1da5d55e1bd2617517f6bf5a15c899810dd6637209fe323609110bf506d251eb06c9c9e104bcf98303eb20ac02ca7344019fb1c7
  | 6, 1 => 0xfea6566cf33893dfe8f84c32e2f7ea73df4548b4
  | 7, 0 => 0xf61dbe30eda3acc0e9ae28d0e150fb00dcbf8620dbe580b0d0791e90cebf57e0cd2d6e20cc881e10c902a490c7135af0c3670f10b9faaee0b6c7e5f0b4507a70b37ca880a8682730a6e173a0a43a2c80a35e04f09e8b8d709e815d909e6b04b097f320209380fd40882b9730863fbfc0857419007b3f6a5076ca8b5074c7394072f7f9a06be6058067fba65067b72fa06702c4b063f189605f4b6be0587632c05451ddd0531292b04e6c9e20484cc9b047e33be046c56c7043702250407a16f03e6a0e203afe778037872b2030285c302f6ee5302db69ec02a8b17401db182601d9bbc6019fb1c70127e61400e3454100bd33700099c770003959e7002483ea
  | 7, 1 => 0x1c5bf2c51c2ddfdb1c1b4f211bf5e1041be5d1a21abab82519dea58d199cc2f1193f3be619352012190ee44f188ddd57181c0ca317e67a6017bf34b417bbf6e51720c06616fee69616cd84bf1695453916658c1a166030cc1646f288163e723d15ff762c15e1007b15c1443515b1abb615617a0f152fb4ee152b014d151261fe14e9bf2214e1ea7814bc4ede14a271321451c20914415da4143cdd4213ffcb9c1385109f137d159a132f3bae12f6107c12e3be4f12d1ff7e12c72afb12a9864312378f80121b1c3312097fe111fd0d5211d9d8d211a581a2119b4df5114b539910cb24df10c2f505109ecf34106f59aa103c737d101329a21003f8990fb4034e
  | 7, 2 => 0x2d9ef2452d8d614b2cc663a72c0bc31d2bf013192bba257a2b6264c42a9d14172a994cca2a87cd212a0246e029e3487529dbb78d297c1e97290181a128e73446289969d0282d8327280be9ab27daf6192763609f274327e326bde4b6265d76572650a4c82634f4c42604191425d4d0bb25b64e9e258e4f99254d36b025375d2a24b8a5df2490f6362457c97323e7ab3f23daaaca239e6b4b2312661722ee679722bed460227264d2221de1df21fc0c0b2190d39721583e7120d44a15208cfc25208bda8c2014f6c61e502afe1e2997161e142fe71e02d9601dd1b9f71d6063d91d3a0c7c1cf51ab41caf01861cadccc41ca7503e1c99364c1c8bd1f21c71e488
  | 7, 3 => 0x428bfec142332fa8420dd66b4171567a4128b85840f8443e4062af3140383abf3fb0da903f61959f3ea76fab3e466f023e1ad5123e02b9c43dab0aa53da1925e3d6d90453d45f12b3c52b8163c1464d73b0d46bc3b00bb743a87e91e3a6769953a0ea20039f86e1c39f7a7f639b6d1513819cf5d38087fa736f20d6736c2c61036b1bf2b366f70bd3652973f364631923632ba1835a094a834f2d6df347febe23404af5f3313e5fc3312de0632c5139032af8f5932988ce5328181fc32385ea9323481533135205930e893b330e4f3ac30c1874830be633530a5d30e3056d5992fa440a72f890e292f63ab4f2effaede2ecfcbc82e5488252de1a7bd2dd9ba37
  | 7, 4 => 0x5d6411ef5d35e8b75c803cac5c09abb45bf685265bc1c96e5b93cfbf5b5bdba75b2f385c5b0271485ae54a305ad20eb25a25d20559df87b459cac03a59451582593190ac583ed8e858344fd1582def59577cac4656eacb8856b3e7e056996fef55db6cd45578579b54f1538154398eca5363b47d522c8dba51f84f4f512fad335025c54b4f3dc68f4eddeff44e4481e94e2911e94cc975b84cb7a8814ca816894c8d340f4c705a914c031ad14afcafb34ae021dc4add0e754abd17144aa1671049fab5e94982a83a4915c23448eba98648d1af4748471d1648428f1e483683f1474270e245553f88453692d344ed8f1a44e8c85d446036eb43ff6b0f43947847
  | 7, 5 => 0x7af5ae607ae83ddc7abf3d3f7a7172c97a0bed587a014e8c791a938b7897571877287da877285f477708dc6a76e12fb8762f5c2876250727758401bd7468dbe8744cb3407422c4b8737a60f97318b350721be5d97168a423705eae6e70439557701ae59e6ecbc5946e7842206e295eb96e1990e36def1a866d8974c26d3baa4c6cf2899a6cd624db6b828e3b6b34f9f16af397156aec96336a42d5ae6a32e2a86a32bad168afb5526833b0ee66028f3c64e7d4c564cfb05663d7187c63d279b562d1bbfe6275a1f8621c3cdc61b2090b6162e28e6149a3415f57bf115ef892cd5ef28c9d5eef72995edb5d4e5e7353615e0501665dcb43395db4b90e5d83b32d
  | 7, 6 => 0x9a018e7999d39a8b993a630598ab79d7966ea3a3964bc78a952e2b1c9316a5b69250cf1491d10b019162ab0990fc68cc90fb7e4b90faa97290f0952e8ff1716e8fccf09d8f7116658eb51a6a8e727eb78d8e92228d269fbc8ca97afb8c42ca798c1c911a8ade04fd8a869f3a89e85fd289b5f81089af62c18961984b8956a05b88de689b8822531b87ef607b875bae16873f3a13872e3f3d86e6f14d85ab3a86857d0f57852758b684b54a5f84948c6384601dc684554d6183fff40483ad5b258395fa1282af60f182649a20817ed1328154045e80761e008036d6ff8028538a801410087f6a15a97f132f067e36fe467e09bf007e0913087d270a877b3cfa31
  | 7, 7 => 0xc47e3942c3246cf4c2931cfdc11e067bbfa908e1be92b95dbd936379bd5d6366bbe8538db930698fb7a6e080b73205ddb67cc0c3b61d94e1b5ccdfd7b50cda0bb4cd11d0b490f589b48a66c7b477e548b37d6ce8b362808cb2de4f3db2894c5cb271eebeb1d5a5aeb17be717b0c05a58af5c0aa0ae999dc1ae1cc239adc0bf04ac65e7a8ac2d1129aafa63baaa34e810a9efc862a94cbc5ba93692e9a7f17eeaa719419da47223b3a458f83ba3542d3ca2d4b0bba17419bfa13bc272a04e92ada02c1f6aa00744bd9e77c3099e40166d9d94ea5e9d1992669c6f634c9c542b6c9c28155c9c2198d69c0c149f9b451c089a9a9c9d9a7de1189a552cae9a1ae87b
  | 7, 8 => 0xf4716e8af3950444f00a504bedb4ffc6ecb31530eab89a10e8b96856e79ea438e73c13c8e51e4202e4d51eafe485ba91e3fe676ce3e115d3e38553b9e35dd3d2e35b233be31685e2e28b1699e0f1482be0466f40dff3a056df6323adde50faa1dda7b50cdd7740f2dc3e8f5edb8828b0db83f44cdb3629d6dac56bb6da89dfb6d9ec8cf9d9a60a73d969bdaed74b9fccd72631afd64c5e49d4a27a0dd36a1de8d2ccfe06cf007eb0ceb75b5dcd679067cd3d5fe9ccab5ddbcc88d239cb82671bcb2a9d5dcb241b8dcad384d9c945605bc8c84686c7b61291c6de1daac68757acc671ebdfc647bb61c61e73d1c56630fac53766f3c5321e52c5186684c4852277
  | 7, 9 => 0xfd59d71afc792c06f673331af57ed808
  | 8, 0 => 0x1398ef50137f559c13741cbf13172ba7127e0843120d0f3e12034bf411a74fbc119d30081134d98b10cf47f7100673930fd78a7a0fc3b1df0fbeca550f4b63b70f3ad1d20f0eb80d0ebf39420dcbf8620dadfa5a0dac57240cd5cba30cc881e10c773f860c5d09e50c51f0e90bfe0a830b0c56a20b0609310ab35a530a7b81a90a79ceff0a6e173a0a39349c0a1fa6d609de22d109b19a3509362f25090539cd08f35af207c4f17b078c2302072f7f9a0709c49806e1b524069910f8068a02260564034604c0635403cba4fa039fa6b50335e21d030b9f2e030285c3029f3d03025d084f02211b0c02073845012c952501203cb5011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x28e43b1e27b71d74279ef905277001772629e4ba2617efd52603f20d258b0893254a64ef25050bbd24b7414724582c842406283b229502d8224ab55921fceae321e27f22211ed87820d44a15209f6777208bda8c2073dbac1f6c42e51f1de2f31ec5cdd51dd1b9f71d6cc1251cf51ab41cca14431cb620801ca7503e1c92f1f71c726da01c4f9d401c429a3b1bfa5e071bcad3701b2c93f61b0398801afe2ed51ac0a6871a8a871e1a19358c19d9378519adf713198c707319056fde18f6971718d249fc18a4f3601884162217beeb92179e92531634e8be15ecdf7b15dc6f6415c9f8f41526407d14e4c63814d8760714675938143b447a13e03d4013b9b299
  | 8, 2 => 0x40bb73744005044c3ea9d6383e8e344a3e70b6583dd5d1c13d8dc4c93d6e44253bef7fd43ac2405439f7a7f639a40a0839a231d3394fb8b438e1339038bf936638b59803379bce5137933a5537839df33758d8c136f20d6736c21e2336b8da2f36703943360b2631351f28e73517af4534f241283415ef49340a2dc33380ffa73312de0632f7a62632c51390321af598316461b031604e1430f8a76830ef0df930be63352ecb0af82e5ad0f42e4d59812de250752dc2dfc42d3767d92d121e5d2cd39c3a2c6d94d32c54b4db2c1b908a2c0aa2cd2b7606152b61d0852adb030f2a709c152a4383fa2a23fcd82a134ad929c1469029bd37e22991e011292cd5a0
  | 8, 3 => 0x5c99a7b05c4f4d0e5c09abb45bbbe13e5b642e405b0a368f5a659f515a3189ca59e3bf5458afec95582b812f57b36da45709eed6555817c954faa4b654c7998a52f4ce4052c743405288adbf5259d3f6520d43264fd860234fb656414f3dc68f4ef8d9b44ea4dd984d1f0d0a4cb7a8814c9babef4c976bcf4c705a914c197ce34beff0934bc1e32f4bb054c54b8bd0864b7de2204b3cec39498803884982a83a48f2133348729a87485d335648262bfc479eb2bf4763d5124750e8494747e7a8472d020f4729fcca4719203d466ebc01465f8381454ab35b44e8ce4a443df1db4328eb01431145a44272782d4210a9cf416b83fa4129e34b411db98440cb0052
  | 8, 4 => 0x7546e97a746486df744b2fc67433b9e77432ac4a741abbac73f2d57473c806ee72f0848b7168e67070c409cc709f29e0709007b36ff842d26fe72bac6e99fac66def1a866dc9ac696db13d6a6d7021b16c3fb0cc6bdfc9916aa6156169f477736990f250698745fb694327da6905f1de67c38335670c27f9668492776633c4bb65a3f96a655ad617650d0185649c97a1640b0b2163edca6b63e0daa363794d07632cf89862fb681962e4a82462df2e226256236e61aab76f619d587e6176ff9361437d3a5ffebdc45fe8db155faa0f485f42f66a5f0070025edb5d4e5ec4e5225e76f40d5e46c38d5e43ef4e5e2929975e10b92b5df314645d47c01c5d220a4f
  | 8, 5 => 0x959819669415222e93ef512a936e5d7d92ef866592e0a5cc9292db56924c0e4492251e7691ffe788916cbbed90ca03d590bdf75290bb5efa904481bd8fd5b8278e51afca8e3981da8d8d8c8c8d7d2b808d7050208d3fc2168cf9d90f8bd5dd3d8b44b64e8836d176878f7c00873a7812869920c385e9baae84a4eb0984554d618335bccb82912c5381825f1680761e008059a2528028538a7f4e6f717f07cb617eb1fcf27e64327c7e439ce07e29734e7ddf8e827cd1c3137c77bd5f7c5139427bf5a68f7be224367be06ce07b2ac4d77b0689127adff66a7a915ed17a4a86af7a014e8c79eed83c796de2c779026b76781bbe887761408c76f5200b75799391
  | 8, 6 => 0xcacc134fcaada87dc93813c2c88e04d1c647bb61c5734682c56e85b2c50d2899c4852277c423cc4ac35c2706c31a71ffc2a33399c1c961a3c0a42be3c05ae385be9aca89bd501a59bca76cc7b94a71c2b89f86c5b6c6f64cb63c66bbb4cd11d0b270e6dfb0d1dbe9ae5f719fad3efc7bac857047aba72f48ab623f55aaab0016aa83b7faaa0d147ca8be96eda87d0737a854886da7451c10a7325707a5b90342a53e5d47a22ad984a1f3a08fa1227608a11191f4a01ea3699fe86e8d9f7083209e57715f9e2ebeaa9d7dd3be9d74f3089d4346a79cf57c319cc887c49a1ae87b99f353819980045f99563c299953801d973ed5bb971b78fa971576b396bfd52d
  | 8, 7 => 0xfb0f5a8df7e6f7f4f7705476f5d284e5f57ed808f3f7ad9def8f5aa1ef463ff4ec49cb77e8509b6ce7b46f4be6b6c017e4fa4eb6e4f1973be35b233be052c65fdfdbee33df995cf2df632782df3041e7de2301cddb9cc1d4d9d8a0c6d7e724f5d744e4e4d70629ebd64c5e49d4f48d21d4950c5cd3c19d67d3261dd9d2ef6187d292fa8ecf7e006acdfdc547cd75390ecd3d5fe9ccf611f9cb9ed109cb510693cb0bf4d2
  | 9, 0 => 0xfbb07c3ff7e6f7f4e35b233bd292fa8ecd3d5fe9c56e85b2ac905a35aa83b7faa11191f49222e770904481bd85e9baae7b9511f56aa6156163e0daa35c4f4d0e586cdc5d475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffcc00000000ffccffcc00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfc00000000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xfffff0f000000000fffff0f000000000ffccffccffccffccffccffccffccffccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ccccccccccccccccccccccccccccccccffffff00ffffff00ffffff00ffffff00fffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 2 => 0xcccccccccccccccccccccccc00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffaaffffffaa00000000000000000000ffff0000ffff0000ffffffffffffffffa0a0ffffa0a0ffffa0a0ffffa0a0cccc8888cccc8888cccc8888cccc8888ffffffff00000000ffffffff00000000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 3 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffaaaaffffaaaaffffaaaaffffaaaafffff0f0fffff0f0ccccc0c0ccccc0c0ff00ff0000ff00ffff00ff0000ff00ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffaaffaaffaaffaaffaaffaaaaaaaaaaff00ff00ff00ff00ff00ff0000000000
  | 0, 4 => 0xffff0000ffff00000000ffff0000fffffca8fca8fca8fca8f0a0f0a0f0a0f0a0aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffaaaaffffaaaaffffaaaa00000000ffaaffaaffaaffaaffaaffaa00000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ff00ff00ff00ff00ff00ff00cc00cc00
  | 0, 5 => 0xfcfcfcfcfcfcfcfcccccccccccccccccffffa8a8ffffa8a8ffffa0a0ffffa0a0fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0a0a0a0a0f0f0f0f000000000cccccccc88888888cccccccc0000000055555555555555555555555555555555
  | 0, 6 => 0xaaaaaaaa55555555aaaaaaaa5555555500000000ffffffffffffffff00000000fcccfcccfcccfcccfcccfccc00000000fcfcfcfc00000000fcfcfcfc0000000000ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333ffaaffaaffaaffaaffaaffaaffaaffaafffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 7 => 0xcccccccc00000000cccccccc00000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c00000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0cccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000
  | 0, 8 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffaa00000000ffffffaa00000000333333333333333333333333ffffffffaaaaaaaaaaaaaaaa5555555555555555f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffccffccffccffccffccffcc00000000fca8fca8fca8fca8fca8fca8fca8fca8f0f0f0f000000000f0f0f0f000000000
  | 0, 9 => 0xfffffffffffffffff0f0f0f000000000ffffffffffffffffcccccccc00000000cc00cc00cc00cc00cc00cc00cc00cc00ffffffff0000000000000000ffffffffffffffaaffffffaaffffffaa00000000cccccc88cccccc88cccccc88cccccc88cccccccccccccccc3333333333333333c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 10 => 0xf0f0f0f0f0f0f0f00000000000000000ffffffff000000000000000000000000ffaaffaaffaaffaaffaaffaaff00ff00000000550000005500000055000000550f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000ffff0000ffff0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccccccccccc
  | 0, 11 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffccffccffccffcc0000000000000000ffffffff0000ffffffffffff00000000ff00ff00ffffffff00000000fffffffffffffffffffffffffcfcfcfc00000000ff00ff00ff00ff00f000f000f000f00000000000ffffffff00000000ffffffff000000003333333300000000ffffffff
  | 0, 12 => 0xaa00aa00aa00aa00aa00aa00aa00aafff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffff5555ffff5555ffff5555ffff55550000555500005555000055550000555500000f0f00000f0f00000f0f00000f0fcccccccccc88cc88cccccccccc88cc88ffffffff55555555ffffffff00000000
  | 0, 13 => 0xffffffff00330033ffffffff00330033eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888f0f00000f0f00000f0f00000f0f00000ff55ff55ff55ff55ff55ff55ff55ff550000000000000000ffffffff00000000f0f0f0f000000000ffffffff00000000fafaaaaafafaaaaafafaaaaafafaaaaa
  | 0, 14 => 0xffccffcc00000000ffccffccccccccccffffccccccccccccffffccccffffffffffff0000ffffffff0000000011115555111155551111555511115555ccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 0, 15 => 0xffffffff33333333ffffffff00000000fffff000fffff000fffff000fffff000ffffffffff00ff00ffffffff00000000ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffccffcc00000000ff00ff0000000000ffffffff00000000
  | 1, 0 => 0xffffffffff00ff000000000000000000ffaaffaaffaaffaaffa0ffa0ffa0ffa003030303ffffffff03030303ffffffffffffffffccccccccffffffff00000000ffffffffaaaaaaaaffffffff00000000ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888ffff0000ffff0000ffff0000ffffffff
  | 1, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000ffffffaaffffffaaffffffaaffffffaafcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffff0000ffffff00ffff0000ffffff00fcfcfcfcccccccccfcfcfcfcccccccccfffff0f0fffff0f0f0f0f0f0f0f0f0f000550055005500550055005500550055ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 2 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffcc00000000ffffffcc00000000cccccccccccccccc0000000000000000ffffff00ffffff00ffff0000ffff0000fefefefe00000000fefefefe00000000aaaaaaaaaaaaaaaa0000000000000000ffffffff0f0f0f0fffffffff00000000ffffff00ffffff00ff00ff00ff00ff00
  | 1, 3 => 0xfffffffffffffffffffffffffcfcfcfcfcfcfcfc0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaa00000000ffffffff00000000fffff0f0ffff0000fffff0f0ffff0000ffff000000000000ffff000000000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0aaaa0000aaaa0000aaaa0000aaaa0000
  | 1, 4 => 0xccccddddccccddddccccddddccccddddffffffffccccccccffffffffcccccccceeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa03030303030303033333333333333333000000000000000000000000ffffffffa8a8a8a8a8a8a8a88888888888888888ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000
  | 1, 5 => 0xf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f000000000fcfcfcfc00000000fcfcfcfca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505ffffffffeeeeeeeeffffffff00000000afafaaaaafafaaaaafafaaaaafafaaaa03330333033303330333033303330333
  | 1, 6 => 0xaaaaaaaaaaaaaaaaccccccccddddddddccccccccdddddddd33332222333322223333222233332222ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffffffff0000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 7 => 0xfaaafaaafaaafaaafaaafaaafaaafaaa555555555555555555555555fffffffffffffffffffff0f0ffffffff00000000000000000000000000ff00ff00ff00ffffffffffffffffffcccc0000cccc0000fcccfcccfcccfcccfcccfcccfcccfcccff88ff88ff88ff88ff88ff88ff88ff88aaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 8 => 0x5f5f00005f5f00005f5f00005f5f00550055005500555555555555555555ffffffffffffffff00000000ffffffffff00ff55ff00ff55ff00ff55ff00ff55000000000000ffff00000000ffffffff11551155115511551155115511551155fffffafafffffafafffffafafffffafaffaaffaaffaaffaaff88ff88ff88ff88
  | 1, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0fcfcf0f000000000fcfcf0f000000000ffffffffffffaaaaffffffff00000000fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000ff000000ff000000ff000000ff000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa03030303030303030303030303030303
  | 1, 10 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fff0fff0fff0fff0f0f0f0f0f0f0f0f0cc88cc88cc88cc88cc88cc88cc88cc8800000000000000005555555555555555aa00aa00aa00aa00aa00aa00aa00aa00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff00000f0f00000f0f00000f0f00000f0f0000
  | 1, 11 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffccff00ffccff00ffccff00ffccff00fafaf0f0fafaf0f0fafaf0f0fafaf0f000555555005555550055555500555555ffccffccffccffccff00ff00ff00ff00ffaaffaa00000000ffaaffaa00000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000
  | 1, 12 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaffffffff0000000000000000333333333333333333333333333333333333333300000000ffffa8a8ffffa8a8ffffa8a8ffffa8a8ff00ff00ff00ff00ff00ff00ff000000f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcaaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 13 => 0xcccccccccccccccccccccccccccc00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a55555555555555554444444444444444ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000ffffffff00000000ffccffcc00000000ffffffff03030303ffffffff03030303fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 14 => 0xffffffffffffffffffffffffccccccccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ccccccccffffffff00000000ffffffffffffffffffff0000ffffffffffff0000ff00ff00ff00ff00ff00ff00f000f000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffff0f0f0f0ffffffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 1, 15 => 0xddddddddddddddddccccccccccccccccffffffffffaaffaaffffffffffaaffaafffffffff0f0f0f0000000000000000000330033003300333333333333333333fffffcfcfffffcfcccccccccccccccccfafafafafafafafafafafafafafafafaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 2, 0 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaa0000000000000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333f0f0f0f0fffff0f0f0f0f0f0fffff0f0
  | 2, 1 => 0xf0fffffffff00000f0fffffffff000000005555555500000000ffffffffffffffffffffffffff000000ff0000000000000055555555000000005555555500000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffeeffee00000000ffeeffee00000000fffffffffcfcfcfcffffffff00000000
  | 2, 2 => 0x54545454545454545454545454545454ffff3300ffff3300ffff3300ffff3300ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fcfcfcfc0000000000005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffaaaaaaaa0000000000000000
  | 2, 3 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaffffffff00000000ffffffffffffffff0000ffff0000ffff0000cccc0000ccccffffffffffaaffaaffffffff00000000aaaaaaaaffffffff00000000ffffffffff00ff0000000000ff00ff00000000000000000000ff00ff0000000000ff00ffabababababababababababababababab
  | 2, 4 => 0xffffffffffffaaaaffffffffffffaaaafffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeee00000000eeeeeeee0000000000ff00ff0000000000ff00ff00000000ffffffff00000000ff00ff0000000000eecceecceecceecceecceecceecceeccffffffffff00ff00ffffffffff00ff00
  | 2, 5 => 0xffccffccff00ff00ffccffccff00ff00ffffaaaa00000000ffffaaaa00000000ffffffffffff00000000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffffffffffffeeeeeeeeffffffffeeeeeeee
  | 2, 6 => 0x44444444444444444444444444444444ffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffff000000ffffffffff000000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f0000000055555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 2, 7 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffeefffafffafffafffafffafffafffafffa00000000000000000f0f0f0f0f0f0f0f
  | 2, 8 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000ffff0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffffaa00aa00ffffffffaa00aa00
  | 2, 9 => 0xffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f000003333333333333333000000000000000033333333000000003333333300000000eeeeeeeeeeeeeeee00000000000000000f0f0f0f0f0f0f0f0000000000000000ffffffff00000000f0f0f0f000000000
  | 2, 10 => 0xffccffccffccffcccccccccccccccccc22222222222222222222222222222222fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000ffffffffcc00cc00ffffffffcc00cc00ffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccff00ff00ffffffffff00ff00ffffffff
  | 2, 11 => 0xffffffffffffffffaa00aa00aa00aa00ffffffffffffffff8888888888888888f0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffffffaaaaaaaa0000000000000000f0f0f0f000000000f0f0f0f0ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 2, 12 => 0xffffffff00000000aaaaaaaa00000000fffffffffcfcfcfcfffffffffcfcfcfc55005500550055005500550055005500ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaaffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f055555555000000005555555500000000
  | 2, 13 => 0xffffffffffffffffffffff00ffffff00ffffffffc0c0c0c0ffffffffc0c0c0c0ffccffccccccccccffccffcccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x48200e0600015800040180802005
  | 6, 0, 0 => 0x441003108280ac000200c16170001580004100342e0002b00022040187c1415608878060d050740ae00020701a0a00015800040185c001b02b000220801868240560001032180685c0ac0008810061605055810040380c0c0002b800060b0500028056000442603068480ac00088101a10000158120f07034140002b80018030582800056
  | 6, 0, 1 => 0x306203058280ac000600c1617000158002c0200c602f003000222e018b414056000b008030300400c000200c560a000158000c0c02c140002b0000803150a40005600030060b050a00ac000880c1a0a0009d800110200c4c0a02b0002204068284a056000440803050900ac090780c0c0a00015c00230200c160a02b00018220183414056
  | 6, 0, 2 => 0x1006401f8f80ac000202c2e0019815800110200c3e1202b00008031e85c000560001062030585c0ac001e030060b050018000c0182c143b02b00008031d0e47005600010060b0b8a00ac00088100616090158000401834143702b0006c040183414006000100635068000ac00020386234068158000c05828003302b00018030580064056
  | 6, 0, 3 => 0x12c0803068280ac000200c68481f015800110200c3e4a02b00022040183400496000100602240000ac0008810064700015800460200c1a0a0ab0000818068008a0560004408030682888c001e010060b0b801800040182c2e3b02b00008310c0342e056000300643050000ac0002108620d050158001102038820d02b00018180682876056
  | 6, 0, 4 => 0xb00803030c0a000708824100e030000ae04018349e0a27001c0004210349a0002b000080306828004c6
  | 7, 0, 0 => 0xb00803068bc0005700010060d05000b80570001006340682850057000440831018346405700044080309000a605700010065b06828000570003c08030682850057000101a5a05000b205700044080d0b80066057000001803058280005600010060d05000b00570004408031800064577000b018030682800567000440855018341405700044080306828a805700044060a29948a2057
  | 7, 0, 1 => 0x44080d000c866057001a40803068280005700010066806828b2057000f0220406828666770004408663280064057000b008190c0341405700044c80306828c60570004408030682800157000443c0306828c405700044083101834c20570018008030682850057000100e03068006405700044085f018346405700044080306940005e7000100e31018341405700174060d05000a4057
  | 7, 0, 2 => 0x440803069cc0005700044080306828e4057000f022040183414287000440803068e4500570004406001914ca405700010060d051c4b20570004462030514ca4057000b0080306828e0057001bc0803068280005700010060d371b4b2057000b010033602800057000100e0d050006605700044086b0183464057000f022040182c140070004408030582876057000f0d4040182800537
  | 7, 0, 3 => 0xf0d41e0200c1a0a700044080306828f87b7000f0227a0200c1a0a7000441400298cca4057000b01803068280005700010f2030682800057000f0d403068280052700044c8040183464057001e00803068280005700044080e1883414057000443c04018c8a605700010060d05000ee05700044086b068286605700010060d3b000b2057001d4080305000a605700044080306828e8057
  | 7, 0, 4 => 0x210080305000a6057000f106040183414007000b008030500036057001180831018341405700044101e018342405700044063a05000a405700044060d0520902057000b10003068280005700044c8040682866057000b008030582800567001fc08030680064057000443c040514c66057001f8060d05000b2057000f0fa04018341400716010060618028000580002008031a02800057
  | 7, 0, 5 => 0xf022040c034140070003c0831018341405700230060d05000b2057000440818068287605700010068b068fc0005700010068a05000b2057000440803068c912057000443c04018e81405700010060d05220b2057000b008030682850567000b008030682800877000b0060d0500028057000f0220401834145170004408860183414057088200803278280005800010060d050010a057
  | 7, 0, 6 => 0x10069306828000570004408030b0280a92700244080306828000570020c0803150280005700010060d0519cb205700010060a1414cb2057088100606069380005800044089006828500570001006340680064057000440803050011e057000451c0401834141570001062031a0341405700044080e188181a0570003c080306800640570004426030680064057000b008034682800057
  | 7, 0, 7 => 0x4462030b028a405700044080318028009e70000c1a0a14148b205700274064005000a4057000f13804018341400700010060d05204b205700010680d05000660570026d34030682800057000f0220401a6414007000443c0305260a60570003c080d0500066057000112e0306828b205700044080d050cd1205700258080306828000570004408030694102957000f022940183414007
  | 7, 0, 8 => 0xb008030682850057000f022043319414007002743c040190014057000f0080701834140070004408030b0280a7b700044080e0682912057000b008030582800057000440803068bd44057000b008200682800057000f0220401834003270004542030682850a07000440803068ec64057000f022041880c1a0a7000b0080d050ccce057000451c0401828a60570027c58040183414007
  | 7, 0, 9 => 0xb0f40401834140570000c1a0a29144b2057000440803052a4a60570004408030680150057000f0220305000a652700044080306a9cc605700044080316940000570029808031f800a605700044080352828a605700010060a0014d460570004408030680148057000f022043580c1a0a70000008030585c0005600010060d3980146057000f02204068280033700044080d050ec66057
  | 7, 0, 10 => 0x1062030514cb20570000c1a0a0014946057002cc18030682800057000440803068c8c605700010060d09000b205700011640d05000b2b17002c00803068e064057002bc220401ab814007000440803050f8a6057000f0221e0200c14537000b00803068006456700044101e018c014057000b00831018341456700010060d050015a057000440803052b156057002a808030682800057
  | 7, 0, 11 => 0x4408035d034500570004408315c83414057000101400298ccb205700044060d050f8a4057000f0221e018341452700044080d050ccc6057002e022040183414b77002c0080d050e06605700044080306ad80005700078080306829460570200c1a400513800058000b0080d0500066567000443c04018356a057002d008030682876057000b0080306828a20570001006001914cb2057
  | 7, 0, 12 => 0x45361e0183414057000b00803068297c05700010060624000b2057002f40803068280005700044080d0500178b1700010060d05000b2057000b00803180280057700010063a05000b2057000f008031a03414007000440803069407c057000b008030682976007000451c040185814057000f022130183414007000c4060d05148b2057000f022040183414897000b128030682800057
  | 7, 0, 13 => 0x4408030682984057000f022040183472007000f0220401834143b70001134030582800057000b0086632828000570004582040186814057000443c04018345e05700044060d05260c6057000b0460401834140570004408c00183414057000b008030680064057000b008310183414057001a80803068285005700044060d17800a405700034140019948b20570001006bf06828b2057
  | 7, 0, 14 => 0x25940d05000b2057000f0220401835920a7000b03c0401828a605700044080324001900570001062030b028b205700010060b0505c0005700044060d050018e057000440803068298c0570004408032083414057000b0060a0014ca405700010060d050018a0570004408c40183414057000b0086b018341405700010060d0500186057000b0080d050006605700044180305000a6057
  | 7, 0, 15 => 0xf0080305000a65970881006061814000058000b03c0306828a4057000443c030514da0057000101c0d26800b205700238080306828b2057000f160040183414387002c00803068e470057000b00803068299e057000b0080306828765670001006ce068280005700010062d05000b2057003340803068280005700330080306828000570032c0803068280005700078060d05260b2057
  | 7, 1, 0 => 0x4408030b029aa057000440803050a0a6057001a8080d050006605700044080306829a8927000f022041883414d37000f0060d05000a4597000b01803058280005700010300d0505c000570003c0803030280005700348060d05001a2057001a808030680064057000b026030682800057001a80831018341405700044080d140c866057000b008030682912057000451c040187c14057
  | 7, 1, 1 => 0x44080306829b805700044060d050a0a4057000443c040182c140570004408316d8341405708810060d0507400058002c008da0183414057000f058040183414007000b008036c82800057000b00803068e400057000b008030682876057000b0080306829b0057000b01803068285005700044083101b5c140570004408036b0285005700010060d050f8b2057000f03c040183414597
  | 7, 1, 2 => 0xf022e00200c1a0a7000b008df06828000570004408de0682850057000b018030685c00057000440803069f0649270020c060d05000a40570004408030b800a6057000440831068c8660570017408030682800057000b018180682800057000440831018341415700010060d050018aa37000b0080306b2414057000443c036e834140570004408030514ca20570020c080305000a6057
  | 7, 1, 3 => 0x4408036b00064057000b01831018341405700044080e1883464057000440803000c8a60570004408030b0285005700044080306801ca957000b0080306801c805700044080d051f06692700030060d05000b2057000b00803058285005700045c6040183414057000b008e20682800057000f0220401834503270001006e105000b2057000f0220401ae81a0070020c3c040183414057
  | 7, 1, 4 => 0x44080d0539c6605700010068d05000b2057003a008032002800057000443c04018c014577000b0180d050006605702268060d278280005800044063005000a4577000b142030682800a0700044080306b9c64057000b0083106829a6057000f0d404018341400700044101e0190014057000f022040682850337000b0080306829cc057000101c071883414057000b018030680064057
  | 7, 1, 5 => 0x10060d050014656700010060b050fc0005700044080306bc86405700010060b05000b2057000440803069405095700044101e0183464057003c408030682850057000b0080d05001e0057000b0080306bbc0005700044080305001dc057000b008030585c0005700044080306829da05700045d80306bac5005700044060d052085005700011d4030682800057003a408030682800057
  | 7, 1, 6 => 0x160101c030694000058000b0080d050a06605700010060d05001ea05700044066c05000c4057001e8080306828b2057000b0080b050006605700010068d6702800057000b00803068a064057000f0d204018341400700044101e0682866057000b008031e82800057003d134030682850057000b008f3068280005700010060d050a0b2057000b008030580064057000b008310182c14057
  | 7, 1, 7 => 0xb008037b02800057000451c080183414057000b008180680064057000b008310c0341405700010300d050fc0005700010060d0500146057000b0d4040183414007000f022040183414e77000f0580c018341400700010060d050a18a057000f0220401b5814007000b018030682876057000f0f0040183414007000f02204070c41a0a70004408031c800a6057000f0221e0200c1a127
  | 7, 1, 8 => 0x10cc6505000b20570004408037d2b064057003e422f8018341400700044089005000a6057000b0080d0b8006605700010060d000c8b2057003dc08030685c0005700010620306828b2057000b0085501834140570004408030b0291205700044101e0186814057000100606200fc00057000440803031207c05700010063005000b2577000b00831018342e05700250060d05000b2057
  | 7, 1, 9 => 0x3f808da0183414057000f02204018581400700045420305000a6a070000c140029948b2057000b0080306828f8927000f058040182c14007000b008030582876057000b008030682800fd700010d60306828b2057000f022040183414f2700044080d2d000640570004408034502850057000f022046f03414007000101a0a000ccb205700044080306801f805700044080306bec00057
  | 7, 1, 10 => 0x4408b9069400005700078060d05148b2057000b0080306829ce0570004408030300400057000101a0a000cd8a057000b008036b0280005708824080e0303400058000b0080e188341405700010070005000b205708824100e0682800058000b03c040183424057000f0580401834142870007808030514cb205700010060d000c98a057000106203068298a05700044080306bfc00057
  | 7, 1, 11 => 0x4528b2068280005700010060d050ecb2057000440803140c8a6057000b008032182800057000f1e2040183414007160100630069401400808820080e018180005800044fc0306800640570004c060d05000b2057000450003068280005700010060d05224b20570004608040183415037000f0220306829040070001006400500204057000460203068280005700044080d371b466057
  | 7, 1, 12 => 0x1d408030682850057000b0080d050ec66057040100e030682800058000b008030b0280005700044080306a046405700044080a1414c66057000f058040183400327000f0220401be814ac7000b00803068ec64057000f058041880c1a0a7000f0d4040183414287000b0080306829e405700010060d0541a0a057000b008de0682800057000f1e89a0183414007000f008030682800597
  | 7, 1, 13 => 0x10060d050018b0b700044080306c2814057002740803200285005700012123101834140570004408310183424057000241e030682800057004200803068280005700200060d0500146057000b0060d052080005700030060d0500146057000440803050020e057000f008030682800c57000441a0a140cca405700044080d05204660570004408030312050057000f058040682800337
  | 7, 1, 14 => 0x100e0306828000570001006180685c00057000444604018341405700010060b0500146057000443c0401848a605700044130d068280005700010060d050e2180570027008030682800057000b008037d02958057000108403068280005700044080e0693450057000f0220401a281400700044080306a9c00057000440803168285005700044080d09000660570004412ca0682850057
  | 7, 1, 15 => 0x4408030682a240570004408030682a220570011808030682800057000440803200287c057000b008030682801107000b008190183414057000b008030682800c5700210080d050006605700010060d050021e0570021008310183414057088101c31180341405800010060d050a1460570004408030b028da05700010060d050021c057000f0580401834143b7000f022044b80c1a0a7
  | 7, 2, 0 => 0xb008970183414057000462c030680064057000f022310183414527000f0220405000a633700044180305828000570018008030682800057000b00803450280005700044080306bfc500570001006061a12000057000100634068280005700010060d8a80228057000f022040180064537000101c0706934000570001007130682800057000f022041880c145370004408030682912057
  | 7, 2, 1 => 0xf022096503414007000101c3106828b2057003d1340305000a6057000f008030682850597000f13a040190014007000b00803068280056700010060d051f0b29270001006020682800057002388c040183414057000f0220d0500066527000f0220401afc1a0a7000f022040181890007000f0220401834140070004408031d0e40005700044080306829b00570004418030682850057
  | 7, 2, 2 => 0xb00803068280005700010060d050ed46057000b008030682802007000b0620306828a4057000100634068287c057088106203030c014058000b0080a0014c6605700044080306829cc057000f02204070349a007000f0228e0200c1a0a70004408030682a2e0570004408030582850057000b00803000c8a6057000b0083101828a6057000f02204018b4140070001006d605000b2057
  | 7, 2, 3 => 0x10060d0539946057000b11c040183414057000b012ca068280005700044060d050023a057004700831018341405700044080d05001e00570004408030585c0005700010060d0500236057000f0220401834143e7000b01a0a000cca4057000b008035f8341405700012340d05002320570004408030682a30057000443c040187c14057000b008030312000057000f008030682800a37
  | 7, 2, 4 => 0xb00803068287c05700478d404018341400708820080e1883414058001a808030682800057
  | 8, 0, 0 => 0xb0080303034140002c000220401be81400298160002c0200c1a0a000ec0b00090010060d05000b205800044080306828000588400022044b80c1a0a0001600000088106203068c80ae00530440803068285005800044083101834146d02c0002204018181a3f00016000110200c1b15050000b00008810071f06828000580004408030682800c502c0000803068289a002c816000110200c14001414c0b0000881134030682850058
  | 8, 0, 1 => 0x45420401834140002c000003c08810060d050a1c00110200c1a0a140c80b0000200c1a0a000ccb20580004408035d034140002c000220401836480a00016000110200c1a0a0048c0b0000881007220682800058000443c0401834142802c00000110200c1a0a3e249c00110200c1b21050000b00000044080d000c866057002d0580401834140002c0000011020c41a0a19815c0011018341400141480b000088101a0a001b466058
  | 8, 0, 2 => 0x22040183414e702b800220306828005228816000110200c600d050000b000000b018030682800057000440803068289c0002c00000110200dac0a00015c00110f01006fa068280b00000044080e1883414057000f022040183414004c400022049300c1a0a000160000008810060a0014c0ae000200c1a0a001640a95800000221e0200c1a1202b800220306828005292816000b00200c1a0a001640b0000880df40d05000a4058
  | 8, 0, 3 => 0xb0220401834143b02c000220401cb01a0a000160003c08810060d053ac0100008810620305000a60580004408b201834142802c000001101834140029015c001195810060d050000b00008810062d0682800058000b008030682800ac02c00254110200c1a0a00016000110200c1a0a004a40b00002038060d05000b2058004a0220401834140002c000220401834147c140160003c16010060d050000b000938443c040183414058
  | 8, 0, 4 => 0x44620306828005202c044100401834a00a00016400110f010060d0d0280b0000880c1a0a001480a57800044080306828000596c0002209022c81a0a000160003c08810060d05000a70000200c1a40050fc000580004408030682800052f40014c110200c1a0019016000110200c1a0a004080b000530440831018341405800000221e0200c1a0a02b80008030690014002c8160003c160440803068280100008810060d05001a8058
  | 8, 0, 5 => 0x44083101834143202c00078110200c1a0a001b6000110200e600d050000b00008810060d050a00aa080000022040183414f202b800221e020c4060d050160000008811bc0d050000ae0008bb00803068285005800044092f01834140002c0002204018341400029ee000110f010060d05014af00008810060d050000a56800044080306828010c02c000221e97010060d05016000a6088101a0a000cc0b00008810060d2802902058
  | 8, 0, 6 => 0xf0d40401834140002c00268110200c1a0a00016000001e044080d0500066e00088101a0a000c86605800000580401834142802b800220401836660a00016000110200c1a0a830000b00008810060d050026405800000220401858140002b800002c0200c160a00015c0011022c81a0a0001563000000f02204018340032700044080306828500598c000220401afc1a0a00016000001e04408310183414e0008810cc031802800058
  | 8, 0, 7 => 0x4408b206828003302c00000117600c1aeb00015c00000880c1a0a410000ae001e0440803069b81400800044080d051f0003302c0002204018341401000160003c089a8080306828010000881062030b0280005800010060d05000505902c00022045900c1a001901600011020c56403068280b0007a044080305000a605800044080305000705302c00058040183414004c016000110200c1a7c000c80b00008810620306828f8058
  | 8, 0, 8 => 0x8820080e01834140002c801e8110f010060d050160003c08811340306828010000887808030682870058000b0080306828005302c000228e0200c1a0a00016000f91e0440803068280100008c100803068280005800010060d05000b30502c0002204018366c0a000160007508810060d050000b0007a044060d05000a405800044060d05000705202c0002204018366a0a000160002c0200c1a0a758000b0000200df40d05000b2058
  | 8, 0, 9 => 0x580401834003202b80000110200df40a56015c0000160106203068280ae0008810060d050a0a405800045d80406828003302c00022090400c1a0a00016000007a268060d050000ae00420440803068280005800000080306828005902b80078a608810060d05002000110200c0c0a0014c0b00008810060d050a26e05800478220401834140002c00000110200c1a5000255c0011760106203068280b000003c408030682800057
  | 8, 0, 10 => 0xf0220401828005302c000220401834140031016000110200c0c0d280000b000020c4060d05000b205800044080306828013802c000002c02034140019815c012008810060d050000b00008810060d050fc50058000443c04018181a0a02c00078110200c1aae050020003c088780803068280100008810060d050a0b205800274220401900140002c000220303034140029016000b81e044080306828010001e04408f80183414008
  | 8, 0, 11 => 0x4f0220401834140002c000221e0200c1a0a318160003c088116403068280100008810060d050000b3b8000f0220306828005202c00160110200c1a0a000160002c0200c1a6e050000b0005804408031d02800058000f0220401834147c00400022049d00c1a0a00016000000200c1a0a003140ae0008b043c040183414058000002204019a01a0a02b800080306828005968816000110200c1a0a240a00b0000881272310183414058
  | 8, 0, 12 => 0xb00803068282e0002c000781176010060d05002000110200c140029d040b000a0044080306828000580004408030682a7e0002c0013a1102034140019816000a616010060d050000b000598b00803068280005800044080e01834140002c00022049f00c1a0a000160002c02268060d050000b0009e8440803068280005800274220401834003202c0002204018341400518160009d088106203068280b0001e0443c040183414058
  | 8, 0, 13 => 0x44080318034142802c00022040700c0c0d0001600000088112e03068280ae0008810060a00260a605800044080d05000665902c000581e0200c1a0a000160000008810060d0519c0ae00000440803050a0a605700044083101834143f02c00008030682800382c8160014308810060d050000b0001e04408030682800a0800044080306800645902c00000110200d140a00015c0011020c4060d051640b00008810060d0500284058
  | 8, 0, 14 => 0xb0220401828005302c00008030303414002c816000110200c14eb0014c0b00090044091a0682800058000b0080306828f80002c0028e110200c1a0a00016000110200d940d050a00b00000044060d050a0a405700518220401834140002c0002204018341400558160001102034143f000cc0b000000f05804018341400708824080303034140002c8002203068280052a28160000016010060d050ec0ae000881007440682800058
  | 8, 0, 15 => 0x44f40401834140002c000220401be81a0a00016000000881006001914c0ae0000044083101828a605700044080305000da5302c00058110f010060d050160000008811640d0500162e0008a84080306800640580004542041880c1a0a02c00058110183414002901600011040100630050000b00000044060d05148a20570004408030682850052b4000220401c341a0a00016000110200e340d000c80b0001601164030682800058
  | 8, 1, 0 => 0xf022040183414002cc0013e110200c1a0a0001600000088101400298cc0ae0008810060d360285005800044080345834140002c00008030682800ac2c816000001e1a808030682800e00938440803068280005800044080318034003202c00078110200c1a0a0014a0002c0200c1a0a0001541000088106203180341405800045420406828003302c0002204018341400640160002c76010060d050000b0001e010060d05000b2058
  | 8, 1, 1 => 0x220d05000665202b80000110200d7e0d05015c003c08810060d051200100008810060d28000da05800000220401818900002b80022045c80c1a0a000160000008810060d050000ae000004408031d0280005700044080306800640549400000750200c1a0a00015c003c08810060d050fc01000088106203068280a92800044083006828003302c00022043300c1a0019016000110200c1b48050000b00000044620306828a4057
  | 8, 1, 2 => 0x80306828505902b800009d0200c800a00015c00110200c1a0a0001695000088101a0a000cc0a56800044060d37028005202c000220401834ca0a1401600011020c4060d050000b000088106203068280a7b80004408030680064052b4000220401828005302d2600011020c4060d05014ad00008cb80803068280005800044120401834142802c000220406828003302a4a000110200cdc0a0014c0b0000200c1a0a001640b0b8
  | 8, 1, 3 => 0x440803068280005a6400058040183414002901600000088101c0d268000ae0008878080305000a60580004408031802800052bc000001147010060d05015c012008810060d050a00b00008810060a0014da005800044080306829760002c00000110200c5a0a00015c000008878060d052600ae0008810060d000ca9605800000220965034140002b80008030682800982c8160008308810060d050000b000088780803069b814058
  | 8, 1, 4 => 0x44080701834140002c00078110200d940d05002000110200c1a0a002240b00016010060d0512000058002c0220401834142802c000228e020c4060d050160012a1e0440803068280100008824080306800640580000008030682800a302b800221e0183414002901600004018341400299640b00016010060d050fc00058000f02204018c01a0a00400058040183414002c816000040183414eb001640b00008810060a000c8a6058
  | 8, 1, 5 => 0xf022040183414002b4000220406940140019816000110200c1a00190156300000010060d000c8b205700044080e01834142802c00000041880c1a0a2c815c0004a800c1a0a001640b000a78440803068280005800044080306940003202c00022041880c1a5005016000110200e9c0d050000b00008810060da68280005800000220401834143e02b80078110200c1a0a0024a000f716010060d050000b00008810060d050a00a958
  | 8, 1, 6 => 0x220c01834140002b8005804018c01a0a00016000b008810060d000c80b00008d50080306828000580004408031a034140002c0016011020c4060d05016000110200c1a00190cc0b0001e0440803069b01400800044080306b24140002c002a6110200c1a0a00016000b408810060d050000b00008812a403068280005800046a20401834140002c0002204018181a0a00016000110236c060d050000b000000101a0a000ccb2057
  | 8, 1, 7 => 0x220401a34140002b800080e0380c1a0a000160003c088240803068280100008810060dab82800058000b0080306828000549400022040700c1a001901600011020386203068280b00053010060d05000b205800044080d0500066059dc000580401b281a0a00016000b0088101a0a000cc0b000088200803200280005800044080306800655602c002aa110200c1a0a000160003c08810060d050000b00002268060d05000b2058
  | 8, 1, 8 => 0x22040182c140002b80160110200c1a0a1c016000040183414002cd6c0b000160440803068280056800044100401834003202c0002208020c4060d0501600011ad010060d050000b000000f00803068280059700044095901834140002c000220401be81a0a14016000110200c1a0a000161700016010060d050000a5680047878110200c1a0a004002b0110200c1a0a00016000110200c1a40000c80b000088101c0d0500066058
  | 8, 1, 9 => 0xb0220401834140002c00058090200c1a0a000160000041810060d050000ae001e04408030682800958000f022040183414005bc0000803ae83414002c8160003c580440803068280100008810060d05002b805800000227a0200c1a0a02b80008b20183414002c8160002c0200c1a6c050000b00008820080d050006605800000220401834142802b800792008810060d05002000110200c0c0d050f80b0000200c1a0a3e000b2058
  | 8, 1, 10 => 0xb008030682800054ac001602c0200c1a0a000160001135010060d050000b00008810060d000c80a5780000022043580c1a0a02b8002204018341400b00160012016010060d050000b000000100e03068280005700044095001834140002c0005804018601a0a000160000008a50060d050000ae0008810060d05002be058000f022040700c1a0a004000080306828005902a82000110200c1a0a005780b00076010060d05000b2058
  | 8, 1, 11 => 0x44080306828f80549400170110200c1a0a00016000110200c1a0a00015fb0000200c1a0a24000b20580000008031a034140002b80000110980c1a0a00015c00a608810060d050000b00008812c631018341405800000220401834148902b8002204070c41a0a0001600011b1010060d050000b0000881006060682850058000b0080e01834140002c00078110200c1a0a000a20002c0200c1a0a0028c0b0000881007610682800058
  | 8, 1, 12 => 0x1600401834143802b800002c0200c1a0a00159c002c08830060d050000b00008810060d050000a9e800010071a068287e0002c00022040183414f200016000110200c1a0a145940b00008810060d051f000058003d0220406828003302c00008030682800c52c8160003c08810060d050a00b000000f02204018341400700000220401834143b02b801e8110200c1a0019016000f4088106203068280b00008810060d0559000058
  | 8, 1, 13 => 0x1006061a034140002c00058110200c1a0a14016000040183414002c814ad0001604408030582800058000f022040183414001c4000002c0200c1a0a00015c00040183414002c8152500008810600d2d0280005800044080306828000598c00008036503414002c81600011025a0060d050000b00008810060d05002ce05800010063006828005902c044080318034a00a000164002c0200c1a0a000a00b000b304408030682800058
  | 8, 1, 14 => 0x16010060d050007005800044080306828005902c00012040183414002c81600011b5010060d050000b000001a80803068280005700044080306828516002c002d2110200c1a0a000160003c08810060606828010000200c1a0a83000b2058
  | 9, 0, 0 => 0x8810060d050000ab1800010060d05000b205708810060d3282800058088240803068280005808810060d360280005808810060d050000a56808810060d05001a6058000443c04018341405708810060d050000a9280881006ca068280005800044060d05000a405708810cc030682800058088100630068280005800044080305000a605708a840803068280005808810071a0682800058
  | 9, 0, 1 => 0x1604408030682800058000440803068285005708810060d05001580581e04408030682800058088100606068280005808810060d0500070058088106203068280005800044080306828000570881006fa068280005808810060d050005005808810060d2002800058088101c03068280005808810060d050000a958580440803068280005808810060d05000660589004408030682800058
  | 9, 0, 2 => 0x8810060d051200005808810060d05000b2058000b00803068280005708810060d051f000058000f022040183414007530440803068280005808810060d05000a6058
  | 10, 0, 0 => 0x4408030682800057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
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
  | 0, 0 => 0xe3800003f003ffe1e00000000007fc0ff8007e1f87fffff3ff3ff3ffffffff0000000000000000000000000007fff800003ffffff000000000003f003ff001fff8007ff87fc0ff8007e1f87ff00000000003fffffff0000003807801e01e01800f001e71c67183bb332cb2ccaf
  | 0, 1 => 0xfc000003fffc00fe0000000000071c0e381f801fff0fffffcf3fff7f007e0003f0003f87f81f81fe1c00000007fff8000000000000000fc01f8000fc000fe0000000000071c0e3800001f870ff0f3cf3c3340000000ffffffc007ffffffffe1f803f007fff801fc3ffffffff0e
  | 0, 2 => 0xe381c7000003f0e1e0000000000000000000700000e0ff03203fc3801e003c00000000000000000001fffffff80007fffffffffffffff00000003fffc001c1ffffffe607000000000001c000ef0f3cf30237fff8000fffffffff8000000000038fc71f81fffe03c3c3c0c3f0c2
  | 0, 3 => 0xfc0001c1fe07e07f87003c0079ffffc60eefffffff32bff007e000000003807879e79e0180003ffffe007fe000000fff000f03fe07fff03fff01fffffffffff8000000007e0000e0ff03f03303801e003cff8cffc776665965995e00000007e007fe0000000000000
  | 0, 4 => 0x3ffffe0000007fff800000000700000e0ff03203fc3bfe1ffc3e073e3388e66469b9940070c0e18fc18e638730dc8dcc5e007800f3ffff8c1dc0000000000003c0079ff19ff8ee0000000000001e003c03f0000707f81f81981c00000007e007fe003c3c000f0c0
  | 0, 5 => 0xff81ff000003f0e1fe1e79e786680000001fffe000e0fffffff303bfe07fc003f0003f87f81f81fe1dffffffffffffffffc0000000000fc0007fc0fc000fe001f81f8078fe00000007e0007f0000000000038e000000000fc38780000000001ff0ffe18e398e7c44ccd34d3350
  | 0, 6 => 0x79ff0f8e338c1dc6669a699a80000fffffffffffff000000000038e071c00000fc38780000000001ff0000001f87e1ffc0000000000fffffffc0ffc00ffe0007ff80078e3f1c7ffffe078f00f0c30c3cc801e003cff8cffc777fff965fffffffffff81f8001fc3fc0fc0ff0e
  | 0, 7 => 0xe38000000003f0e1e0000000000000000000701c00eeccc32c3323ff007e0003f0003f87801e01e01800000007fffffffffffffffffff007800f38e338c1dc00000000007e00000007e0007f0cc03203303b8e000000000fc387e061861811a00f000071c67183b80000000000
  | 0, 8 => 0xe07fc0fff03c0fe01e01f81f81e003c0001ffffff8ee0000000000071f8e3fffff03c787fffffffffe00f001e0e398e7c44ccd34d3350fc01f8000fc000fe1fe07e0000071c0e381f801fff0f0000000000000000000380fc0777ff9961ff9ff80000001f8001fc00000000000
  | 0, 9 => 0xfffffffc0fc000fe000000000007ffffffe0001f870f0000000000000000000000fc0007878001e181fffc0000000000003ffffffffff007800f3ffffff1dc0000000000000000000001f800ef0f3cf3c3378e071c0ffff03c7807861861e65c0038000000001c03c00f00f00c
  | 0, 10 => 0xfc01f80000000000000000000007fff00000000000000000000000001e003cff8cffc777ffe001ffe1ff0ffe18000001c44000000000003fe07fff03fff01e01f81f8078fffffffe0001fffff0000003fffc01e003c0000e30770000001995ffffffff80007e1c3fc3cf3cf0cd
  | 0, 11 => 0x7800f3fe33ff1dd9996596657f1c0e38000000000000000000003ffffffffffffffff800000000000003fff8000000003fffffffffffffffffc0fc3f0ffe000000000000000000000000000ff00003fc000007fff0000000007fffffffffe000071f8000000003ffffffffff
  | 0, 12 => 0x7800f00e30001dc0006590007fe00fc01ffe1ffff0fffff03fff800000000000000007f80001fe01ff0ffe1ffff8e7c47ffffff3350ff87ff0c000073e2200000019a801ff03fe0001ff80f000000003c78e000000000fc387f879861e19bfffffe1fffffffffc0000000000
  | 0, 13 => 0xfffe38ffffffffffe000061800171fce3f9c719fe7effcfbefbf3bc00000000000e00076061861811a000000001f8000003fc0fc00000ff87ff0ff1cfffe23fff9a6fff800000001fffffffff00000000003f000000fffffffff8000000000000f001e71fe7183bbff2ff2ccaf
  | 0, 14 => 0x1c700000000001ffff9e7ffef1c0e3800001f870ffffffffc337fff8000fffffffff80000000001ff0ffe18e398e7c440c10413350e381c7000003f0e1fffffffffff803c00780001f800ef0f30c3c33401e003ce38ce30777fff965fffe00f001e71c67183bb332cb20000
  | 0, 15 => 0xfffe38ffffffffffe000000000000000001fffe00000ffffffffc03fff8000fffffffff80000000001ffffffff1c67183bb332cb2ccaf007800f00000000000000000000003c0079ffffc60eecccb2cb32bfffffffffc00fff878000000000000000007ffffffffc0000000000
  | 1, 0 => 0xfffe00000000000000000000000003c0079ff01ff8e0ffff203fff801ffffffc0f03c007ffffffffffffff8e07ffffffffc0000000000fffe00f3ffffffffe000000000000000000000000000f0f3cf0000001e003c0000e00076061861811a00000007fff800003ffffffffff
  | 1, 1 => 0x3fe07fff03fff01e0000000000003c0079ffffff8eeffffffffffff007e0003f0003f87ff9ff9fe1c00000007fff800003fffffffff0ff81c7000fc3f0fffe1e79e7866fe00fc0007e0007f0ff03f03fc3bfe1ffc3007300388800069a000000f001e71c67183bb332cb2ccaf
  | 1, 2 => 0x7800f3fe338c1ddfffe596657f1c00001fffffff0f000000000038e071c00000000000000000000000000007fff800003ffffff0000fff800038ff3fcffe0000000000003c007800000000000000000003fff81fffffffffff8000000000000000007e007fe003fff000fff0
  | 1, 3 => 0x1fffffffffffffffffffffffffc0ff8000000000000000000003ffffe00fffffffffff81f81fe1c00f00007ffffffffc0000000000fc000003fffc00fe1ffffff800000000001fffe0000000000000000000000003f0003f87f81f81fe1c000000071c6000003332cb20000
  | 1, 4 => 0xff87ff0c0003f3e3fe1e79e79eeffffe381ffffffffff0f3cf3c33401e003ce38ce30777e7df7d995e00fc01fffff81e3c03c30c30f3200000000000000001ffffffffff800000000001c000ec0c30c30237fffffffffff000007fffffe0000000000000000000000000000000
  | 1, 5 => 0xfc01f803fffffffffffffffffff8000000007e0007f0ff03f03fc380007fc00000000007ff9ff9ff9e000000001c0000383300c80cc0e0386070c700c7300200680680287fffe3f9fffffffff0000000000001e003cff8fe3077667f97f995e38fc71fffff81e3c00030c30032
  | 1, 6 => 0x38e338c1dd9996596657f1c0ff860001f870ff3f7df7cf7401e003cffff0307007861861845fffffffffffffffff332cb2ccaffffffffffffffffffffffff80007ffffffff801ff800fffc003ffc0000000000000000000000000001fffc01e7fffffffff332cb2ccaf
  | 1, 7 => 0x7800f38e338c1ddff96597fd7ffc3ff8638e639f11fffffffffffffffe00fffffffff80000000000000000001ff801ffc000fff000ffffffffc000000001e1e79e000071c0e3800001f870ffff3cf3ff340000000fc00ffc077fff861fffa00f001e7fffffffffffffffffff
  | 1, 8 => 0xfffffffc0003ffe3e00000019f8ffc3ff8638e639f113334d34cd43fffffff0000000007ffffffffffff0ffe1fe007ffc47fff000fff00001fffc000000001ffffffffffffc3ff8638e601f110304d340c43f1e7e3cffffe33ff7ffffffff5e00f001e7e007fe03bfffc30fffd
  | 1, 9 => 0x7800f38e338c1dd98064066077e00000007e0007f000000000003fff803cfffffffff80000000001f8f00007ffff19ff80000000000ff800003fffff0ffe000000000000000001f80000000fffc000000001e003ce38cff0777e7d965f9de00fc01ffe0781e0000030030030
  | 1, 10 => 0xff87ff0c0fcc00fe3fe07e6ff877e00fc0007e0007f0ff03f03fc3800000000000fc0077879861e19a00000000e398e7c44ccd34d33500000000380038c00199900066500000fffffffe00000ffffffffffc00000000000000007fffffe000000000007e0780000003f03f0000
  | 1, 11 => 0x3f003ff001999000665000000001f801ff800ffffcf3ffc3f007e00e3fc003f87fe5fe5fe1dff0ffe180398e7c4400034d3350e381c703f003ff001fff8007ff8003c0001ff19ff8ee00000000003f007e0003f0003f87ffffffffffff0ffe18e398e7c440000000000
  | 1, 12 => 0x7800f00e00001c19806406607003c0079c719c60eeffffffffffc0000000ffff03c7807861861e6438fc71fffff81e3c0000000000000000003ffff801ddffffffe64780000001f801ff800fffc0000003f007fc003f0003f87ff9ff9ff9e00f001e7ffff183bbffffffccaf
  | 1, 13 => 0xe381c7000003f0e1fe1e79e0000003c0079f819ff80e00fc0c803c7fe1ffc300001c38098186186081c7038e07ffffe1c3ffffffff0cd00000000000000001e1e79e00007fff0001f801fff0f00000000003fff803ffffffffff80060060061f803f007fff801fc3fc0fc0ff0e
  | 1, 14 => 0xfffffffffffffffffe1e79e7866fe00fc0007e0007f0cc03203303b8e07fff0000000007fffffffffffffc0007fffffffffffffff000000000003f003ff001fe00007f80003c0079c719c60eecccb2cb32bfffffe00fffffffff80000000001fffffff81ff801ffc0000000000
  | 1, 15 => 0xff87ff0c0003f0e1fe1e79e7866ffff0079fffffffffffff2cbffffffffe000000000000000000000038fc71fffff81e3c03c30c30f32ff81ff000003f0e1fe1e79e7866fe3cfc79c7f9c67feffcbfcbfebc0000000fffffffffffffffffffe00000007fff800003ffffff0000
  | 2, 0 => 0x3fe00f3f03fff01e0190190050803cffffc719c60eeffffffffffc000003c0000000006665965995fffffffffffff183bbffffffccaf007800f00000000000000000000000003fe00000000000fc0fc03c40000000ffff03c787fffffe1e65f803f0001f8001fc3ffffffff0e
  | 2, 1 => 0x3fffffc0003ff01fffffffffff8000ff86000000000fffffffffffffffffffc00000007ffe00000000003fe18000000000ccd34d33500001fffc0000000000000000000003c00780700000e0ff03203fc3b8fe0000ff8cffff780000000001fffffe07ffffffffc0000000000
  | 2, 2 => 0xff81ff0001c070e226661a619a000000001fffe07800ffffffc3cc38e07fff0000fc387ffffffffffe00038e00000000003c3cf3cf0cdfffe00000fc3f0ffe00000000007fc3ff86000039f113334d34cd4001e003cffffe3c7f67e79e79f7ffffc01e00000000000000000000
  | 2, 3 => 0xfc7800f38ff38cffd9996596657ffff0001fffffffffffffffffffffffffff0000fc3878000001e19bfffc01e7ffffffffc00000000000079fffc000000001ffffffffff80000001f801ff800000000000000007fff0000000000001ffe001e00fc01fffc7f1e3bb333cb3ccbf
  | 2, 4 => 0xfffe00f3fffffffffffffffe657ffc0ff81ffe1fffffffffff3fffffff80000000fffff80000000001c7f000071c67f9fbc0000000000fffe00000ffc00ffe00000000007fff0001f801ff800000000000038e071c0e000ff387fe7de79f9dbfffc0007ffffffffffff000fff0
  | 2, 5 => 0xe3800003f003ffe1ffff8007ff8003c0001ffffc60ee00000000003fff800000000000000000000001f8f3f0071fe719ffbfc0fc0ff0ee381c703ffffffe1ffffffffffef1c0e381fffffffffffffffffffc00000000000fffff8000001ffffffff8fe7ffffffffff3efbefcef
  | 2, 6 => 0xe381c700000070e0260618618207fffffffc719fe7effcfbefbf3bf81e703ce38ce33f77e65f65f95ffffc0007ffffffffffff0000000ffffc7000003f0e1fe1e79e786681ff0001f81fff80f00000000003fe1ffc300000000000000000001f803f0001f8701ffbff0ff0ff8f
  | 2, 7 => 0xe3f9c7f38e338c1dd9996596657fffffffffffe0000000000000003ffff1c0fffffffffffffe79fffbfffff007fffffffffffffc0fffefffffffc000000000000000000071fce3f9ff19fffefffffefbfffff1e7e3cfffcfffff7ffffe5fffe00000007e07ffe03c03f03f00f1
  | 2, 8 => 0xffffffffffffffffffe07e07f877fffffffffffffffffffc003ffc3f007e000000003f80000001fe1dfff3ffe71fe7f9fffffeffeffef00000003fffffffffffffffffff8000fffe0000000000000003fffc0e001c00000fc00780780780183fffc0007fffffffff332000cca0
  | 2, 9 => 0xfffe0003fffffffff8186186046fffffffe07e1f87fffff3ff3ff3ffffffff03f0000007f81f80000038fc71f800000000000000000001c7e0003fffc0f1e0000000000071fce3f8000000000000000000000ff81ff00000000000000000001fffc00001f8001fc00000000000
  | 2, 10 => 0xe381c7000003f0e1fe1e79e7866803c0079c718060e00c08208308bfff8000fffffffffff80001fe0000f00007ffff183bbffffff0000fffe0003fffffffffe1e00078607fff0001f801ff800fffc003ffc3ffffffffffffc387fffffffe19a0003ffffe007fe003ffffffffff
  | 2, 11 => 0xffffffff80038c00199900066507ffffffe0001c000ec0c30c30237f007fff03f0003f87ffffffffffffffffff1c67183b800000000000001f800000000001fe07e07f87003c0079fffe00000ffffffc0003ffffffffc00fff87ffffe79fffbfffc0007ffffffffffffffffff0
  | 2, 12 => 0xfffe00038e338c1dc00000000007fffff81ffffffffffff3ff3ff3c00000001c001cc00199a00066a1fffc01e71c67183bb332cb2ccaffffffffffe33ff1ddfffe597ffff1fce3f9fffffe7efffffffff3bff1e7e3c03f0003f87f81f81fe1dff0c0000e398e7c440000000000
  | 2, 13 => 0x7fffffffffffff800fffffffffc3ffff000ffffffffff801e01e019c7038e07e007ffc3fc3cf3cf0cd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebaa0003f6d7ffefeaaa28a2a827fccff98dfebfaffffff3ff3ff3ffffffff924a9284455575d755f7248a4917fffa41017ffffff000049229247f483ff4a1fff8007ff87fccff98dfebfaffffff3ff3ff3ffffffff92dab6bd57d57fd7f5fe49f093e71c67187bb332cb2ccaf
  | 0, 1 => 0xfe540003fffdb5feeaaa28a2a8275d5ebabfb6bfff7fffffcf3fff7f047e084bf0257f97f81f81fe1d248a4917fffa41017ffffff0000fc11f8212fc095fe5fe07e07f8771c4e388492bf872ff0f3cf3c3376d9edb3fffffff2afffffffffe1fcabf957fffb6bfdfffffffff0e
  | 0, 2 => 0xe389c7109257f0e5fe1e79e7866b6086c1097404abf2ff03203fc3bfffffff924a9284455575d755f6db75b6e80005befe8000000ffffb6556cabfffda4bcfffffffe6075144a288492bd052ff0f3cf30237fff8000fffffffffaaa8a28aa08aaa955513257e0a03c3c0c3f0c2
  | 0, 3 => 0xfc11f8212fc095fe5fe07e07f875b7eb6fdffffd65effffffff32bff957f2ab6df6c3d3fd7fffff41c9246db77e907fe941554aeb550b03ee07ded03f6a01a01f81f8078da08b41097e0425e2ff03f033039b7eb6fdffacffdff7fff965fffe9245248fe907fe943fff000fff0
  | 0, 4 => 0x9245248a4928956e5555d75aa8236cc6d9897416abfaffa3283ff3e4894912e153e3220e66469b99404e2c9c5abc19cc78f30dc8dcc5eb6fd6dfbffffacbdfffffffe657b6fd6dfbff59ffbfeffff2cbfffedbf5b7edbfaa32f57fd7fd7995e9245248fe907fe943fff000fff0
  | 0, 5 => 0xff99ff309b57f0f5ff5e7fe7d67db6eb6ddffffd25effffffff323ffe67fcc4bf0b57fd7fd1fd1ff9fffffffffffffffffffffffffffffc1007dd2fc095fe4ab5a95aafafe08241097e04aff2dd03603743b8e210442495fc397e869a69a11bb60f6c18e398e7844ccd34d3350
  | 0, 6 => 0x24f9b60f8e338c3dccccb2cb32a0000fffedb6adaf77fffffffffffae275c46db5fd7bffff9e79ff9bff3000037fafebffd5545145504b6dd6db80b7c00b5e0007ff80078e3b1c77b6d4078d00f0c30c3cc9b7eb6fdffacffdff7fff965fffffffffffedfd5bffebfebfebffff
  | 0, 7 => 0xe38800009257f0e5ea0a28a2802124c2498c709c21eeccc32c3323ff047e084bf0257f97f81f81fe1c000000036dab6bddd554514550424f849f38e338c3dd9996596657fe08241097e04aff2dd03603743b8e210442495fc397e869a69a11a49f000071c67187b91104104404
  | 0, 8 => 0xe067c0ce42689ae45e01f81f81e7fff0001fffffffff5551451541071d8e3bdb6a03c6807861861e6449f093e471cc73a666669a699abfc11f8212fc095fe5fe07e07f8775d5ebabfb6bfff7fffffcf3fff5b6636cc6fa4fd5ff7ff9961ff9ff82000025f812bfc95405005504
  | 0, 9 => 0xffffffff6feadfff5ff5ff5ffffffffffff6dbffd7affafffffebfd04020802400fc1007878001e181fffc00049254942200000000000ffffffffffffffffffffffffffff1c4e388492bf872ff0f3cf3c3378e271c449209142c52d14514b93c0038000048121c8bc00f00f00c
  | 0, 10 => 0xfc11f82009000010154056055057fff000124952508800000000001b7eb6fdffacffdff7fff965fffe00000000000000000000000000003ee07ded03f6a01a01f81f8078b6dd6dba00016fbfa0000003fffc92e125c0000a30f50000001995ffffffffdb6fff5ebfebfffffaff
  | 0, 11 => 0x6dfa49f3feb3ff7fdbbb6596ed7f5d5ebab200125008aaae8a2abe7fffb6ddfffffffffaaa8a29fffe9247fffc800494002aabaebaafbfffffffffffffffffffffffffffa4914923b2416fa50ffac003ffc00007fff00000000055575d755f6000071d80000000002830c30a32
  | 0, 12 => 0x24d849b00a300035c0006590007fe99fd33ffe1ffff2fffff03fff920024004920255287f80001fe01b68f6d1ffffae7857ffffff33504902920400005342000000019a800d501aa000125008000000003c78e230c42495fc397f879a69e19bffff6c1fffffffffdddd75d7754
  | 0, 13 => 0xfffe28abffffffffeaaa2ebaa8373fce7f9cf3bfe7effcfbefbf3bc82210442084e00976061861811b200240025f8001003fc0fc00000db27b64ff5cfffca3fff9a6fff800000000db6adaf7755514515413f0400006ff56d7fbaaa8a28aa0969f2d3e75fe7197bbff2ff2ccaf
  | 0, 14 => 0x1d754000000001555d14557cf1c4f3cc492bf872ffafffffc337fffc922fffffffffffffffeaa08b20d6418c310a68400c10413350e389c7109257f0e5fe1e79e7866b6fd6dfb6d19fd3aefaff2cbebfc93e36fde38ce30f77777965ddfe49f093e71c67187bb332cb2ccaf
  | 0, 15 => 0xfffe38efffffffffebebaebaf9b6d22da45fffedae55ffffffffc03fffa491ffffffffffffea29ffe9ffffffff9e779c7bbbbbefbeeff6dfadbf648224a111555c51557ddb7e24f9ffffd65efdddb6db32bfffffffffffffffffffffffffffe92440007edafffddd5545145504
  | 1, 0 => 0xfffe9246492a4a111555800557836fd6dfbff51ffbfaffff28bfffc019ffff900a0280055575d755f7ffff8e27fffffffffd7cf3cf5cdfffe49f3fffffffffbbb6db6ed7c92292456dbe90405faffffc000093e127ca28ce20d76465965915f248a4917fffa41017ffffff0000
  | 1, 1 => 0x3ee07ded03f6a01a01f81f8078fffffffffffffffffffffffffffff847f086ff56d7fbfff9ff9fe1d248b6d9ffffa41017ffffffaaf0ff99c711bfd7f5fffebe79e7ae6ff2afe55b7f44aff2ffaffaffc3a4814902005300200800069a00016dfadbf79e77187bbbbbefbccaf
  | 1, 2 => 0x24f849f3feb3ac3ddfffe596657fdf70001fffffff7f555145154138e271c400009000450514514193b6cf6d9ffffed5017ffffffaaf0fff80003bff7fdffeaaa28a2a82127c24f9041104088888a28a22affff81f7fffffffffaafea7eabebb6cf6d9ffb57fe943fffaebfff0
  | 1, 3 => 0x1fffdb6d5b5eefffffffffffffccff98048120088aaa2ba2ab2fffffe08fffffffffffa9fa9fe1c49f000077def7bffd5545145504fe55248bfffdb5fefffffffaa8249220001fffe904055551450000090412084bb0257f96e81b01ba1c008001071c6200013332cb20000
  | 1, 4 => 0xeb8bd7149257f3e7fe1e79e79eeffffe389ffffffffff5f3cf3d7369be537ce79deb2f7fe7df7d995e00cc019ec9501e1401430030530000000000000000000000000000124c24984509c01aec8c32c3223ffffffffffffdaa46fffffff55f7248a4914925000002aabaeb0000
  | 1, 5 => 0xfc11f821bfd5b5feffea7ea7f870000000093604af72550140154100007fcc00000000055515d15596482090421c010878b300c80cc0e0306060c500c6200200680680287fffe7f9ffffffffffdfbefbf7bc9bf137ef78feb0f7e67f97f995e28ec51dc9250142000030c30032
  | 1, 6 => 0x18611842cc888208220271c4fb8e492bf872ff2f7df7cb7451d0a3adb6a0306007861861845fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed5ffad8fffebafffed248a491900092800555600155e1fffc93e7fffffffff776db6ddaf
  | 1, 7 => 0x6cf8d9f3aeb39d7fdff96597fd7ed83db0638e639e113334d34cd43fffff2afffffffffffffffffe1c0000000004a80149c0005140004fffffffedb7f6a91bf5ffffd57df5c4eb88db6bfaf7ffff3cf3ff35a6ab4d5fda4ffdbf7fff861fffa49f093e77def7bfff776db6ddaf
  | 1, 8 => 0x49aa935400025b43000000019f8c902920418e618e111110d344403fffffff924a9284455575d755f69245248fe907fe943fff000fff00000db74000000000000000557dcd039a0630e601c110304d340c43fbf7f7effffef7fffffffffff5edbf5b7effd67feffbfffcb2ffff
  | 1, 9 => 0x24f849f38e338c3dd9996596657ff080000dfeadaff755514515413fffdb7effffffffffffffffbb5ffdf80007ffff7bffd5545145504ffdc0003fffff5ffeaaa28a2a8200000001fa4090000fffc000000197e32fce78cff1f77e7d965f9de00cc019c8050140000030030030
  | 1, 10 => 0xfe15fc292fcc95fe7fe07e6ff877e99fd33b7e16fff2ffaff03fff986230c42484fc1977879861e19a0000000061886384444410411000020004384038c08199900066504922fffffffe90405ffffffeabec000492200000000055575d6000004880915a07a4001403f03f0000
  | 1, 11 => 0x49229247f483ff4a1fff8007ff86591cb23fb6bffe55ffffcf3ffc3f147e28ebfc657fb7fe5fe5fe1db60f6c180298a784400034d3350ebabd757f483ff4b1fffd147ffcb6fd0001ff59ffbfe55510415413f047e084bf0257f97f81f81fe1db60f6c18e398e7844ccd34d3350
  | 1, 12 => 0x24f849f30e228c3d59916516657927c24f9c719c61eecccb2cb32bc000000049200142802800000a0038ec71dedb501e3403c30c30f32b6dd6dbbffffa4bdfffffffe647a4914923fa41ffa50fffc003ffc3f047fcc4bf0257f97fd1fd1ff9e49f093e77def597bf776db6ccaf
  | 1, 13 => 0xe389c7109257f0e5fe1e79e786680f501eb6819b500c00fc0c803c76c1ed8314531cb00991a69a64a1e79bcf37ffffe1cbffffffff0cd8201040092552080be1e79e00007fff0001fffffffff55514515413fff8033fffffffffaaaea2eaa69fcabf047fffb6bfdffd4fd4ff0e
  | 1, 14 => 0xffffffffffffffffffffffffffffe08fc1097e04aff2ff03f03fc3b8e27fff00009000455575d755f7fffe4917fffffffffffffff550449229247f483ff4a1fff8007ff836fd6dfbe719e71eeeeef2cbbbffffffe08fffffffffffa9fa9fe1d6dbadb7016f8016bc000fff000f
  | 1, 15 => 0xfb8ff71cd35ff2e5fe5efbef96effff6dfbfffffffffffff6dbffffffffe08924a928445501581541428a851525b500a3401400c30502ffddffbadb7ff0f5ff5fffffd67fe7cfcf9d7f9ceffeffcbfcbfebe4914922ffff6d7bbffffffeaa08000000036daa410155545140000
  | 2, 0 => 0x3ee01d2d03f6a01a01b01b0050927cffffc719c61eeeeefbefbbfc000127c00000000044451451157ffffffffffffdd7bfffffffeeffb6fd6dfa492a08111555d75c455800003ee00000000000ac0ac03c64914922ffff4962affffffe0a01f823f9525f812bfcbfebfebff0e
  | 2, 1 => 0x1abfffc00024a011555d75d57d8000db0600000000022249248943fffffffff6ada8447fff5d755f600036c1800000000088924922500001fffc000000001555d75d57db6fd6dfbb7516fbfaffaf28bffffbfe8000ffbdfffffaaa8a28aa09fffffe67fffffffffffcffcffcf
  | 2, 2 => 0xdb01b60031c471c226661a619a04d339a67fffe97c55ffffffc3cc38e27fff2495fc397fd7fffff5fe00038e20000000002828a28a0c9fffe0003ffffffffeaaa28a2a822481db06000029a102224924cd4093e127cebace34ff66e59659b5ffffc93e49254942222228a288ab
  | 2, 3 => 0xfcf849f3aff39dffdbb96d96ed7ffff0001fffffffff55514515411b6eb6dd0000b69d50000001f5fffffdb7efffffffffffffdb6ffff24f9fffe082208111555d75d57da4910001fa41ffa50555000154000005b6e00000000000015d6001649fc93ff9c771c7bb333cb3ccbf
  | 2, 4 => 0xffff6dfbfffffffffffffffeed7ffddffbbffebfffffffffff3fffdb6e80000000b7dfd0000000aa09cff000073ceff9fbd5145145404b6dc00000b7c00b5e00028a00027fff0001fed5ffad8555000154038ea71d4e595ff3b7fe7de79f9dbfffd248fffffffffffff514fff4
  | 2, 5 => 0xebaa9247f6d7ffefffffa8a7ffa5b7e0001ffffd65ef55514511013fffc922924a9284455575d60001f9f3f0475fe73bffbfd0fd0ff0efbeff7dfffffffefffffffffffef1c4e388db6bfaf7ff5f3cf3d73400000000000255b90000000aa09ffff9fe7ffffffffff7efbefdef
  | 2, 6 => 0xc3018600104470c0260618618207fffffffefbfff7effeffffffbff93e727ce39ce73f77e65f65f95ffffc0007ffffffffffff5145504ffffc712db7ffaf5fe1e79e786681f70001681fb500d005005000036c1ed83104210800111249244a1f933f2635fa72bffbff0ff0ff8f
  | 2, 7 => 0xe7f9cff38e33cc3ddd9d75d7677ffffffffffffb548dffffffeabefffff5d5fffffffffffffe79fffbfffff4cffffffffffffffd4fffeb6dd6db80928001100005758005f7fdeffbff7bfffffffffefbfffff7efefdfffcfffff7ffffe5fffe00000001202a400140140140000
  | 2, 8 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffdb0436080000255f90000001fe1dfff3ffe77feffbfffffeffeffef49229247f6d7ffeeffffa8a7ffa00006dba0000000000000002abec0e201c42405d800680780780183fffc0087fffffffff776514dda4
  | 2, 9 => 0xfffe4113fffffffffaba69a6ac6fffffffffffffffffffffffffffffffffffdbfa92a447fd7fd755f638ec71dc9250142002830c30a321c7600036da80f1a00a0000028073fce7f9041124088a8aaaaaa3ac0fb81f7900a92804005605601e3fffc0006dfd5bffe95405005504
  | 2, 10 => 0xebabd756d257fae5ff5ff9e7d7e823804718610060c00c08208308bfffa400fffffffffffa8a29fe096dfa4917ffff597bfffffff4404fffe8203fffffffffebe28a7ae27fff4923fed5ffad8fffc003ffc3ffffffffffffebd7ffffffff5fe9247ffffe907fe943fffaebfffb
  | 2, 11 => 0xffffffffcd2bce191dddd75f77dffffffff659de51aeeaefbefabfff047fff4bf0257f97fd7fd7ffffffffffff9e779c7bbbbbefbeeff0001f82000000000154056055055b7eb6fdffff9448dffffffe22affffffffffffffffffffffffffffffff6d9fffffffffffffffffff4
  | 2, 12 => 0xfffe0003cf3bce3dc88820822027fffff99ffffffffffff3ff3ff3d240a4811c201cd08199a00066a1fffc93e79e779c7bb332cb2ccafffffffffffbbff7fdffff7dfffffbfef7fdfffffe7efffffffff3bff3e7e7ccbf8a77fd7fc5fc5ff5fb60c0000e398e78444441041100
  | 2, 13 => 0x7fffffffffffffeddfffffffffefffff000ffffffffffaa9e29ea19d7578e27edafffdffd7cf3cf5cd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 363 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 363 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 363 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 363 then wireAt i else 0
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
  | 6 => 2
  | 7 => 329
  | 8 => 262
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x8871a77b4c13270d
  | 7, 0 => 0x1b0398801ad056141a4cf7cf19f6988819a372361931313f190a30ae19011df91815c0da17f2add516d9da461677a176162a77ff1551c19914dd36d7149189b61467593813a9910b13870ab21381e6ae1300b680124f981e124b489e12373fbc120d0f3e11ed677b11d3ce431164664f11279cb4101631ce0f3ad1d20f03be340dcbec5d0dac57240d69f8b30c7697f70c51f0e90c18f2de0b0c56a20aec1de60aea45ef091783d608d2564308b20ca808b1be7b0891d3ec085d631f07c4f17b06e51c2a06e1b52406866e84060a6a3f04c274a204bc78390488472a04311bd202f837d302dd727602d6b59702a5da0702a3fdd301f65bcb00957acb0035752d
  | 7, 1 => 0x3c6748b93bb7bdcc3b4aeb9139da82e139a231d3399a680e398f56da398eef70395d73d2394bdd1234f71233343c79b93416970033a87e5b33a2557d335a973e32f7a62632dee43232607e9c31e429143155d2c030f8a7682e8bd2fe2ddb2bc12dc2dfc42d6722ce2d121e5d2cdd6e902bb7946e2ba14e5f2b03cfe62aff62512ae324b12a84f43529689b07295b615628c575b728ab0abf28a985ec2879f2b5282aaa3b279ef9052780561126256a5224d1ae5b249f76b323aa150623a126b023981680231151c222776461226f8be62246f047220049b521ef650520cdd00120b3af6f203fc9491f951b0b1f545e271ec5cdd51dd37b561cbc460c1bcad370
  | 7, 2 => 0x5fd8f5d75ecd45525ec9c80b5ec9502f5d81b6995d414e7f5d378f395d2738d75d1647795c6f06355c13b8715bbbe13e5aa9b1995a659f515a53194659b96e7759b50b98585f81d557b36da4573d22f156b5173b5547e0d5550a335a54e2d8f754ab2a7e5476faa353fe502251b27c0b515f63464fdc9dd44f27baa24e1cfbd54e04f6154cafc42b4ca2adc54bd606374bb054c54b4b224f4b49022a4b1ddb4449dd75b749880388493db08448a7e7ea485aadf047f4ffc147bb4e7547a1cc1a4763d51247575b0e459003fa4410d9a143c44e0143c390384345d1d142d148494282088a421dfd19405e28603fd82b493ed82e5f3ea6761b3e2400eb3c7aba58
  | 7, 3 => 0x8a6c67b389943981887a3a6287e6404786cadd9886c4cffe8698f625868e9052867edc2c84677fe9846045eb844abaf482483f678215a08080c9e8bc7e69d7817e36f1407ddf8e827d996a0c7d6d98b07c5a822b7b3f20127b35e33179f6d08478273e627756b3d0770b5dba7708e95a76ffd320746f70fc744b2fc6741abbac72d6cc9f72562a0c7168e67070c409cc70833a4e705096566f61bd9c6ee82eb86dc9ac696da735336d33b51a6b7f01cc6abb534b6788b51967690736673ef015661484f865a3f96a655ad61764e4a61b647e4f74640b0b2163e0daa363794d0762fb681962fa3f2962f2ad8e62ccf2c46176ff936143415060fd27c85fe8db15
  | 7, 4 => 0xdebad3e1db89aee9daeafa2fda9b2f8cd8b3a6c1d70629ebd69c2940d5fe0f03d321735fcdfa28bdcd955fccccf611f9c96865f5c7aad043c5734682c412c2bac24e5a2fc11c134cbe31eb63bdac5f43b97e3405b9388b3db9279b05b89f86c5b78e6097b7551651b745e89db678c9cab5c738d6b5a4d64fb363f10bb1bad7c1aff01394ae5f719fac9d4b7eabe09f9fab6fb49ca8be96eda5b7b460a53e5d47a257c8cfa1a99967a11191f4a0f4b9899f473ef19e9a6f8f9e57715f9d3b690a9b680f909a3e723998df513a9845fb4396f5d517965f42d8963681c895981966948a12059334d6a192c8db409004c8ca8e8f709d8e51afca8da15e9c8d6c3d40
  | 7, 5 => 0xfcef2995f7b43823f72cb833f477ebd1f1f919cef0efa983e5ef4e3edfc27458dedfcd84
  | 8, 0 => 0x29cf964b299e18fb298a64c92946da2728d33cda28c93b4a281f5435263c19f424ebbc022337f35b22e9472922a83ace227957f71f233dd11dedaf2f1b5837d81aea0a4d19cec221194af0fa191da0511795e897168f19c1166637bb15d5932113753dcd12afea6012859ef012621fea1203cd3d11f56dd811f2fca41133706110fb98ac0fccaf800f3fa5900ebc67fb0e6e27760e2d22880e0815b50dd52f760d3268a60c0d30c80a944c7d0a7c280e09d68ccf089092cb0833f08107db97c8074f616d05dedabf0542e9eb053879fc04d926380455b2390449746d03b7b65302c61e3b02aad2c502364b0c01dbcf0800e490f200e34df100cfb35b00274461
  | 8, 1 => 0x4f47666b4d654bd94d625a1e4ca88dbe4b68370a4b1a6c944a3e12424999d4f8493fdda94881287347e83f48475dbbe84732c7a146710d20462a81b7455186bb44fac76444a1f91244542e9c43007ac4426ce2424223348341bedf3841579f7d4127055140fbaa5140c7e707404bf1993f6bf1183f3c68383f2081f13ef803273e95daab3d421e443c1a0eb13b7a38d33b6409d33accaced3ab903833a5d6d8d3958a0f3378e462f375cae6735758c3a353ad8eb32c3fab1326090e2322fe9df31e4c1ee31cd2cc231caa44b3157935130290db42f2a78582eaf12402e8161812e33970b2dbc729b2d85324f2d35ae4d2c07c3d52b6edaf12a92cbe429d9da5e
  | 8, 2 => 0x7d8efbe07b9511f579fcbc3978684b4e775fe21d7656ba3b7610422375835276757c98e97506df3b74b531aa74a06e0473f5bfea73ce2ab6723112c271e3484c6ffb47d66ffad12e6fefbffa6fdeeb236f96aa0c6c7230226c6fb5386be59fe46ba28d8669a020e968cac957687be4eb66a00faf661c891c6589e6d0657e3cb164fe0ced6379968f62c0d36d623d59bb61ef8f4561ea5a3f615fcb71615cecf9611f4c955ed814615dfdfb1f5d9313835ab1743c5a9e160e58d9d417586cdc5d5852fa175843cc1457071c3856cab36255eec6f455ca6f1f5531749d54acda4053f686ff53af9a6d53a138d5536d36bc53064a7251e8ca485146eedb50a5f51e
  | 8, 3 => 0xdcdb46dbd8a178c2d85ec19bd7202886cf539ec1c74fc98cc65c11b6c401c7bcc28895cfc2838668c25b793ec23db30dc1905420bf932072bf203be4be46a967bdadf2e6bd29a123bcb2b5c1bc493651bbec2fc5bb3c7291b8fca74cb8d96746b8c5c946b87c35b6ad2b887facd12ef0ac905a35ac040c56ab5143c1aa8f5ebaa9167427a54897d8a445f1fc9ea809f79af4a6149a6fb15599a889eb988a940b96c7ac3d95f6170295beaa3695a5e40292e93b1e9222e7708e6174548cac0e998a80765f8a5c00318a4c211087d44ae6878bfb7785618e778552cf1785096e75847d64f584515c6283f51b8583a7510f813494a080f867437e29b6107df89e58
  | 8, 4 => 0xfbb07c3ffa551912f110d2ecea6b2033ea52f08fdf3590d5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1
  | 7, 0 => 0x75a64151866c15cd15ab0977
  | 7, 1 => 0x4056f6e142b0e8f340ea5fe1
  | 7, 2 => 0x4580c73ec12a9c6304ec3735
  | 7, 3 => 0xe5170f3c84b38943e249b885
  | 7, 4 => 0xe27a6ef02ff9e71f5d325f54
  | 7, 5 => 0x658634a0e571979fe1f72174
  | 7, 6 => 0x5d4aed7174c1a596a3e4c366
  | 7, 7 => 0x9d636e566c09704c0a409751
  | 7, 8 => 0x54bb2f5e1a5d05aa1a9ef3cf
  | 7, 9 => 0x925109e6cae4aa440caef544
  | 7, 10 => 0x42a6923
  | 8, 0 => 0xa92cdc0bf6934ec5db09790e
  | 8, 1 => 0x1e31e18ab75b9ef4648296b2
  | 8, 2 => 0x76b243aa48c9f2d69830414c
  | 8, 3 => 0xd6a5b446b48b60bfff4e0dd4
  | 8, 4 => 0x820aae06cbec9d78b5fff9fc
  | 8, 5 => 0x10fa74755506d0c3c7e7c375
  | 8, 6 => 0xf52d5bd6a925f3d563915a0c
  | 8, 7 => 0x31384953aea619baf28a3607
  | 8, 8 => 0x15921
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 1 => checkCutEntry dom_103 roots_103 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 6 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_103 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 69 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 69 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 580 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 580 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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
private theorem z8_480 : ∀ i, 480 ≤ i → i < 489 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 480 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 489 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split (range_split z8_240 z8_256) (range_split z8_272 z8_288)) (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352))) (range_split (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)) (range_split (range_split z8_432 z8_448) (range_split z8_464 z8_480)))))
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

def target (x : Fin 7 → Bool) : Bool := (340282360028088323117279957332357283840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105009__k11_aux

theorem PEqualNP.Outside.V_meta_105009__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360028088323117279957332357283840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282360028088323117279957332357283840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105009__k11_aux.upper, PEqualNP.Outside.V_meta_105009__k11_aux.lower⟩
