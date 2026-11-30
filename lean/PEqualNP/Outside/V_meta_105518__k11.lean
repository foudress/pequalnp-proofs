import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105518__k11_aux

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

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcccf000fcccf000c0000000c0000000fcccf000fcccf000c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffcccc0000ff00000000000000ffffffffcccc0000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000ff00000000000000fffffffff000f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffa00000c0000000ffa00000c0000000ffa00000c0000000ffa00000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffcccc0000a0a0000000000000ffffffffcccc0000a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff000f000ffa0000000000000fffffffff000f000ffa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcccf000ff000000c0000000fffffffffcccf000ff000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffcccf000ffa00000c0000000fffffffffcccf000ffa00000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 76), (14, 30), (14, 78), (18, 82), (22, 30), (22, 86), (26, 30), (26, 90), (28, 30), (28, 92), (66, 82), (68, 76), (70, 78), (70, 86), (72, 76), (74, 78), (74, 90), (80, 82), (84, 86), (84, 92), (88, 90), (88, 92)]
def r1sG : List Nat := [12, 14, 14, 18, 22, 22, 26, 26, 28, 28, 66, 68, 70, 70, 72, 74, 74, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 30, 78, 82, 30, 86, 30, 90, 30, 92, 82, 76, 78, 86, 76, 78, 90, 82, 86, 92, 90, 92]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [77026314572364, 81424428192332]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb6b7ed0d
  | 4, 0 => 0x124b216
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x15401540000000001540154028282828000000002828282855550000000000005555000088888888000000008888888940014000000000014001400222200000000000022220000555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | 5, 0, 0 => 0x4d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 95 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c3c730ecdfe03f806d3f8003070003e3ffc00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbd7b3eddff27fa5ed7fa8db575c97ebffead
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_94 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_94 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_94 roots_94 goal_94 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_94 goal_94 := by
    have h0 : isConstB dom_94 goal_94 = false := by decide +kernel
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

end S_94

theorem low_94 : Lower dom_94 roots_94 goal_94 6 := S_94.noCircuit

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

def isoMv_124 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_63
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (21, 53), (22, 30), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (37, 53), (39, 55), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 56), (49, 53), (49, 57), (50, 58), (51, 55), (51, 59), (52, 53), (52, 60), (54, 55), (54, 62)]
def r1sG : List Nat := [14, 15, 21, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 49, 50, 51, 51, 52, 52, 54, 54]
def r2sG : List Nat := [30, 31, 53, 30, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 56, 53, 57, 58, 55, 59, 53, 60, 55, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [56191446490680, 29786457323550, 56174332229685]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffff0000ffc00fffc003fcffc3f03c3f03fce3320f3b0daabccb6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffaae4fffffffffab7fcffdbf4bc3f53fce3325f3b5daabccb6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_119
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (21, 53), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (48, 112), (49, 53), (49, 113), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [18, 19, 21, 22, 23, 23, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 48, 49, 49, 50, 51, 51, 52, 52, 54, 54, 64, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 80, 80, 81, 81, 84, 84, 85, 85]
def r2sG : List Nat := [82, 83, 53, 86, 55, 87, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 112, 53, 113, 114, 55, 115, 53, 116, 55, 118, 96, 97, 82, 98, 83, 99, 100, 101, 86, 102, 87, 103, 82, 112, 83, 113, 86, 116, 87, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [78233218667104, 78164767629394, 42980934311989]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x254f94a3
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0aa00aa00aa00aa00aa00aa00aa00aaff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00cca000a000a000a000a000a000a000a0ff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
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
  | 0, 0 => 0x3c3f03c0fc3ccccb20db6ad800003ffffc0ff000ffc00fc03cf338e33bc0c8000360d3ffffc000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3f03d2fc3ccccb25db6adaaabafffffd4ff514ffd20fd57cf338e33bc0c8054b60d3ffffeadb7eb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (21, 53), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (52, 53), (52, 60), (52, 116), (64, 96), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101), (72, 76), (72, 104), (73, 77), (73, 105), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 21, 24, 25, 28, 28, 29, 29, 32, 33, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 52, 52, 52, 64, 65, 68, 68, 69, 69, 72, 72, 73, 73, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89]
def r2sG : List Nat := [76, 77, 53, 56, 57, 60, 92, 61, 93, 96, 97, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 53, 57, 113, 53, 60, 116, 96, 97, 76, 100, 77, 101, 76, 104, 77, 105, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [93583868190796, 92548446893408, 54002053368888, 54002121990197, 54259752919096, 76060068427872]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf684b93ee31d31646b67b7470f7abb98
  | 6, 0 => 0xd61221bdce189fc0ab927ca7a22344f88b63455073bf584e6423bffa63ae426420e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222222222222222c080c080c080c080c080c080c080c0833333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c080808080808080833333333333333330000000000000000
  | 0, 1 => 0xcccccccccccccccc888888888888888803300330033003300330033003300330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000000000003333000000000000cccccccccccccccccccc0000cccc00033223322332233223322332233223322cc880000cc880000cc880000cc8800033333333000000003333000000000000
  | 0, 2 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc0000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2244702a0473014831140a4188205
  | 6, 0, 0 => 0x8239a406188e6881a04188e6620c47781883399c0620c4668188c11cc0622c47301883508e06
  | 7, 0, 0 => 0x8311cc06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03ce0f0e79f32cc873335960c03000f0c79c00003ffffe00ffc00ff0007f3c0f0003fc1fb0f03c00c0c61bffffc0000000
  | 0, 1 => 0xfffff1cccd6583f0fffc03e04f0fc31f0f186000003fc00000fffffff0007f3f2fc873ff5fffc8001c0007f000003fc00000
  | 0, 2 => 0xffc03ffe03fffff000007fc00003fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5f17ce4f0e79f32cc8f3335965d17464f0c79eabaafffffebcffc00ff5547f3d4f5127fc1fb5f17ca4e0e71fffffe4aaaf43
  | 0, 1 => 0xfffffbeeeff5c2b0aed803e04a0e831b0f1862ab003fd550bcffffffffffffff6fd9f7ff5fffd8007d5547f2abaafffffebc
  | 0, 2 => 0xffc02aae03551540000050c00001b5550bc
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
  | 6, 0 => 0xf476c5d5c3e03a50aed23dd2aa938d87328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
def pairsG : List (Nat × Nat) := [(12, 76), (14, 30), (14, 78), (18, 82), (22, 30), (22, 86), (24, 56), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 14, 14, 18, 22, 22, 24, 26, 26, 26, 28, 28, 28, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 74, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [76, 30, 78, 82, 30, 86, 56, 30, 58, 90, 30, 60, 92, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 82, 98, 76, 100, 78, 86, 102, 76, 104, 78, 90, 106, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [81484557734476, 77164290400332, 30985073877048, 77163822469728, 77163857197154, 96955838652472, 28820409966648, 77198517624914, 72782957918304, 57364762743352]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 37
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xac4c23f
  | 5, 0 => 0xca71dd8c994c6e8f7df512806be7f8525c5009af2b2aee591cd10a30187070890f6e5c8e
  | 6, 0 => 0xef1d8f74d53f521ed2f2f7e6b05481f6adb1ba19abe7c392a419e321a1ca295c9482782b89e759d38870eb767cb635c9721a0e6b54a758185204903b51dd7faf4900c2cb4683e52e449e8a5c3a9f44d435b0a3a62eee3eef2cc3c1982c81549625e0acf8233de51b20b6c2f51ef64d291e7f40b41756431316bd8a360ed6db140e146a960b71a2b90a90a29f0794ed70052925b2
  | 7, 0 => 0xef1d8f74c9dcc0d1c4b9451aa6db65159ea5623e77c76deb743552236b3ea21163fab46e635d6ed1606222844900c2cb44996c483b20f4e134e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402828282828282828282828282828282800005555111155550000555511115555aaaaaaaa88880000aaaaaaaa8888000155540001555400015554000155540002a802a80280028002a802a802800280055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000aa00aa000000000111111111111111111111111111111112aaaaaaaa82828282aaaaaaaa828282855000000550000005500000055000000a000a000a000a000a000a000a000a001111000011110000111100001111000000000000000000002aaaaaaaaaaaaaaad5550000444400005555000044440000
  | 0, 2 => 0xaaaaaaaaa000a000aaaaaaaaa000a00000015554000155540001555400015556aaaaaaaa22222222aaaaaaaa222222211111111111111111111111111111111000000000a0a0a0a000000000a0a0a0a015401540154015401540154015401542828282828282828282828282828282d5550000555500005500000055000000
  | 0, 3 => 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa14001400140014001400140014001402aaaaa802aaaaa802aaaaa802aaaaa8000000000555555550000000055555555aa880000aa880000aa880000aa88000155555555555555555554000155540002aaa80002aaa8000000000000000000044445555444455554444555544445555
  | 0, 4 => 0x155555555540154015555555554015402aa82aa82aa82aa82aa82aa82aa82aa855005500550055000000000000000000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955555555555555555555555400000002aa22aa22aa22aa22aa22aa22aa22aa255555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x720548051c8191014740b380508f2ce014d0c218051c204a014730b280524720615471851005
  | 6, 0, 0 => 0x1da185280608639170061db18538062470862ce624718539661da185399634708650061c218560061c214a48065c7086380600708138051c218b28061c614a5806547206140624708615461c218e4c06
  | 6, 0, 1 => 0x24218539c61c639158061c27ce480624d1c218e61c218e78061c2194440634708628061dd30538060862ce700618539670061c230b380624708614e634708e48061c2045380634718e58061c22061406
  | 6, 0, 2 => 0x1c614e58061c539258061c640538061c218b50061c61545806
  | 7, 0, 0 => 0x98708614e01c008614e70061c294614e01c708614e02471da08614e01c7742185380700d1c218e018024708614e61c21a314e01d51c2185380788708614e01c01c218528061c218539201c70a118538071c21a014e01c01c21853806
  | 7, 0, 1 => 0x718539601801c218e440624708614e01c70863053807
  | 8, 0, 0 => 0x1c21853806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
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
  | 0, 0 => 0x7ffff800383e0001fe1fc71c07c7878670dfffffe01fffc47000007ffff8ee3fc001fe001ff800000007f8701fffffe00000000
  | 0, 1 => 0x7f80000039cd999943be1c07c7fffff0df8000000001fc00000000780701c00001980003b8000007fffffffc00001fe0003b8
  | 0, 2 => 0x7fffff01c03ffe01ffe00700e737ffff8efbfc6326666bc41e3f83800000f207c1fffe01e038e3f83878798f23fc00000001fc0
  | 0, 3 => 0x1f07ffff87f0ff83e00001e03c0fff807fff87fffffffe00001fffe0000660007fe3ffffffe001ff8ff00000000000003fff99ffe3bf
  | 0, 4 => 0x383e01ffffffc7fcffc787fe7fdf83e00000000001ce7f7e7e77efffffffffffe000e0ff3667fd7ffffffffe1e19c37
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x9294afffffa503a3e50abfe1fd75c2fc7878672dd22f7a0155f005b7d6bfffffbfebfd085feaa1ffac8b942aff8775ffffff5555f22d
  | 0, 1 => 0x9294afffffa500979cd999947bedebfeffffff7dfa1000aaaa1fd24829428780725c95085988807ba000002aaa8374add085feaa0ffa
  | 0, 2 => 0xdabdeffffff75c02f7a0155e005b7f7bfffffbffb686326666b841214010000008205c1af5401e028a3d03878798d23fd085feaa1ffa
  | 0, 3 => 0x5f2fffd787f2fe834000a1e0340fffb57fff87ffdb5ad4000016bfed4216eaa87febfffffffffffffff4215500048a097fff99dde7bf
  | 0, 4 => 0x3ebf7bffffffd7fcffc7affe7fdfa3e50015412057deff7e7e77effffffffffffb6dedff76effd7fffffffff5f5febf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
  | 5 => 4
  | 6 => 25
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x47371ba92fd1d042267236cf0ed6db14
  | 6, 0 => 0xf966e2b4e6641d04cf097fc5cbfa0de6c9dcc0d1ae5a0ed7a44baa918d5c9d2277c76deb74da41bc60622284556cd20e545b1f934d2160bd4541cdfd427ffe9d3134806928dd5a3c24ddc6891f376cbd1c041e2e154a00fa14e06d2410cc2e1b0114de3f
  | 7, 0 => 0xcaad8994afb03a3891edaff860b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200001000000c10084100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x240
  | 6, 0 => 0x271c5226988db6a34d2
  | 7, 0 => 0x249b6e3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 82), (19, 83), (21, 53), (22, 30), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (25, 57), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 18, 19, 21, 22, 22, 23, 23, 23, 24, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [76, 77, 30, 78, 31, 79, 82, 83, 53, 30, 86, 31, 55, 87, 56, 57, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 53, 57, 113, 58, 114, 55, 59, 115, 53, 60, 116, 55, 62, 118, 96, 97, 82, 98, 83, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 105, 78, 90, 106, 79, 91, 107, 82, 112, 83, 113, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0xffffffffffffffffffffffffffff
def pool6G : List Nat := [93557761133650, 56174332229685, 78182081912914, 82666094682188, 28820426809656, 31986052910110, 81544640673120, 98051006026296, 93574941002834, 77163770368844, 56260973448248, 28786134573368, 78164900339794, 82769140332620, 93652253423712, 93583430275660, 28819618477368, 78267647408224, 45462618330720, 59572393037112, 77198133507424]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 14
  | 6 => 270
  | 7 => 932
  | 8 => 532
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfed8700ddf17e6a6c763ca8bb19e2f71ac58528a7a3b63b967ec822f5e0745455b194b993af5625f37ce140d2ae4cdd72616c72a06b15b43
  | 6, 0 => 0x3c028b343add6534384c91563701c371360402143502832d34825031319eea1e317ac3a531194ce02ff112752e0890722dcfa2bb2cc360232af82e32297fb65029429347276014ca25f75de625c5ca2425a086ef259638ff24f7cd0324e86a2e246d2b62245df2de242c65f0242868b7207ec37d2033376c1fd2b7cd1f7bf4f11f22d1361e068f561d1a87d91c55ac571b9ba1ba1ab5e34c18e4cbe4180a07a117f6bf5a17d72e3717710bee16d2adf61539957114d380b113e95737137e0306134412171267954911d471fe11362918106b7e4e0ee678520e85ff850c3e09770ab928630a8d9c980a27e45f04f9c766031f30ca02eeb2c202afa11d0000b916
  | 6, 1 => 0x7c65cf307b30f7447af20f3a7938e0d7792f912b77772d2276c5156375548abc7198337a7126395e711f757f6e773ab46dbbdc706ce433bb6c4b38086bc330e26a1f9822692da2336656fdac656b5c2a654e72d2653ce56e64dd002d64cc800362757d32610ee0f760abfac45e0745455db47b395c3d334c5bf797f05bd29860599829f2591270ca57f368ff57ed1db8578fa2d05759650d56859cee558ecf5e5355aeda5322f34753155e835302f55b52fb2a095258a3175102612a4dba1b904d6bf0684cc434544a7f87024a219f00432de64f42886d1f425d8d00424d169e414fcab940fd4c3c40e4744e3f45516a3eed76ce3e2d48e83d4449e63d2ad4bf
  | 6, 2 => 0xbb21e450ba458844b96d8388b96108cfb667e2cfb4e4afb4b0acc47ab010fe6cb00169feaf39238aae921970ae1486a8adb525ccad553359ad31bc10ab268cfca9e78cd1a8301ef9a7c84c4fa6f99325a67ddac3a4628d7aa2c654b6a00ebe809ecdd7ca9e16954f9da491449da0f08a9d4c98a79bafdf4899e2064297ef8ab297ec637e96f40c96945c85bd94105b5192f111dd928e005d9150a60790edbfd490cdbf5690b7aa548dd656998cf978fa8cdb9e198c7663b88b27d2ea890e09fe87def62a87db5570864779348575d557856256ab843c3ed483ffc6c983ae5b99812cd7817fbfa4ee7f5810a77f142d067ef33d4d7e59e26a7e5740ad7dee6e75
  | 6, 3 => 0xf4905962f3d42023f2aa53b7f284d521f1e0daebf060bcc7eef2e724eee1e60cede46e1deb9b40c6e7c84291e704dad0e59abb61e58344ade4c531f4e4a4aa8fe451d096e307f2fee2744099e256993ae0f7872de0e979afe00e4036df4548b4deb1fa90dcb5818adb638817daadf7badaac459cd9d60712d97f1201d870c390d5e8cc24d4a4528ad1f04f38d170cdfcd12d4ba0d093cdbdcfcc3b54cfae7c1ecec4ab29cc6d90d2cb83dca0ca569680ca48a51cc7ccd766c7870dcfc61bab45c59decfdc529d28fc4e6aa82c4252ca6c3da21c2c320a166c1bebd9cc192c7a9c1813e13c11ed75ac1077b21c0ec2816c02f8c14bf94f054bf87dc49bc0e6a4e
  | 6, 4 => 0xfec072e2fe6ae497fe45ae91fdf334b8fd8dddabfd7e76fdfb046958fae46c4df8c0646bf6cad0fff5c4b5f0f56b979ff5354a9af4e1350a
  | 7, 0 => 0x11b08d6d11afeca81181a7f2110a1a1b1090d49310820ec20fc21ad20fa231b70f951dac0f00e8f20e6fa2b50e150fb00e0377c80dffa8a60df55ab60ca2e5a90c451f2e0bc6899d0bba4a710bb16cc90b7537e00b6823d50b54e87e0b4e86960a8a9ccb0a3854170a35e04f09e8b8d709e815d909ab03ee098f4acd092260c9089a90f10891d3ec088fbe7d083bae3407dca6b806e6a5af06d0221406702c4b0665b10d05f64e7405cd0c7905b0d54a05936841055bfb1b05566afd04cf7e7604c274a2049e4094047e33be0453a71603747a5c0313334203037fac02eeb2c202d6b597029be8b6024a685701adefc001574ffd011690d800e3454100957acb
  | 7, 1 => 0x24974fb82457c9732449b05c23daaaca231151c22304fb0d22fa8dcb22c9928a21bc965e214d3cad2140fd81212f8dbd206c58242014f6c61e22fe391e142fe71e123e631dc56f2a1d62e04e1d04ddf91cfaceec1cf746f51c5e9a9f1c5bf2c51bf5e1041bad57cd1baa94c31b5a390f1b1e071b19fe0bd519f6e381194dd8bf191b9f8b191619d019011df9188ddd5717f36915175e0d31173fb09717219a4d163d2d171631152715a62dff1596b807158ea45c157ca56d153713f214e1804714dc0db014c0bcb21479277d143cdd42140e205113cca60e13870ab21385109f13608136134c178f1295148f1248e20b12456c1d11ded80711d471fe11c08341
  | 7, 2 => 0x30c187483084f21b3058dfd13032fbe92fa77c282fa1bc442f8d19062f4f3ae72f45eb3b2f3605002f1cdf502effaede2ee83a8a2ea2529b2e5488252e3c7fa42e36f3962e1c74ad2de1a7bd2d5edffc2d475e712d0d35552d054bb12cc663a72c4f33532beec9102b895bc02b5f5dba2b4459db2b2ee6b12b00135a2afcaf0c2ae907422abb391d2aba6c822a6230c02a3660b52a23f4e029ffda8d29e34875293bf0c228e7344628b5ac20289969d02867662428025eef27e6dd3527a47321279c0d67275b250e274327e327085b02268e3f46267858ab2604191425b64e9e25970400259602d12567ccd1255ab8c6254bd419252081eb24a7126b249ed592
  | 7, 3 => 0x427d6d004234e40241ee1c4e41a38352411a725e40cb0ceb4080d43740777f62406732c94062e765405f465d3ff1c1783f0028873e9e3d9f3e8a9b433e4be91d3e43a00d3e0eeced3df1af803dc122773d6d90453d5acb853cabcc2d3c766e513bcbb1963bc6ce883bac22e33b8214fe3b0d46bc3af7f12a3ad32eb03a6cd1d93a6769953a4bc6ec3a14a5ed3a12801f3a0ea20039c5acda39c4b5a9395d73d238ad6ba83878e26b37ccf382371bbcba37044606359441ce356e6ab734b1ebf2346fc1b134480bfe34446b4433dee01d33a88a1d33a2557d338cd1a73315346132c06a0632bdc4163283eaf0328181fc327dfa0532385ea9315b24cc30ea0506
  | 7, 4 => 0x56230bbf561afe2755e5f96d556ef3b354c5c3a1549072755462dc1653b74a9a538e8c5d5372abb0533f520a530a146a52bede43527fbf77522f72ed518a81b55171bdfd5127d968511534a550da0ef25044b8935025c54b4fc6afea4f9b58fd4eff78564edfaee24e91e46c4e50438c4e04f6154dab52544d9b1f0e4d974eeb4c37c6724b1ddb444afb74aa4ae021dc4a797b8f4a77870c49dd75b7496e2537494dc8ea491384b74891a86948471d1647670017475542734745b749472c79c2471a17ac46b64bf346b293ca466d6ad046115abb45b5c21a45901eb444c5664a449aec0f4458a0864433111844284db54412fe8642b7951a428bfec1428814b9
  | 7, 5 => 0x69d17f0b6931d89668f20d476884795d67f8662167f50e0767501ccf6747949566c3e85266b9042165f834e66566451d6546d6d464e4a61b64ce292c64c51370647c5dd1646f49c663f6989a63e896a263686534634816206307464162f2ad8e6275014361b556076119dcfd6078bfb16062af3f602f78d05fc99ec35f57bf115f4173ee5e5e39bd5ded0e415dbf7c615d378f395c6f7e7f5c69f2f15c4bc5da5c1a795b5b3fd6e45b0364165ab8ede75a9addfb5a7d9c7c5a7d058d5a7aa1765a5679105a3bcf3b598ee9f959193b28587d3034578fa2d0577b60b05760a783572a3662570ec13856cf2e8f56b5173b56996fef566de42456522feb563011c7
  | 7, 6 => 0x7bbd82d77b34023b7b0c71ee7a5ea19079f31e1879bc33b479a8248379945916792ce10d78f6ff4878c7fc7178c3b67878804a33787729be7814fb14776d562d7747599876f2570576edce1f76b1baf0767f722f7678ce5c763e5acb75ad67497570a54974e94e5574a825d473ec8ea573728860736e5d0673621d0d7355090273405c567318b35072b157127283d817720702d171f0a60171d4fb06714fc056713c407e710571fe70ff8aad70ec57cc708c04e0705a60a2703e3a6a6fcc5e616f6e1e206e93a4626e6c0d696e3170506e0f47026dd6adb06cf638bd6cf2899a6c7422766c5f0b096b828e3b6b7f01cc6b12ba756a5d6d8d6a2a681b6a11400c
  | 7, 7 => 0x8ec54b3f8e8f31768e7db2588e7b24738e3dd48c8d93fd858d32f1478d1a424e8cfaeb948cc4bbda8cafb00e8c3df0498c0fcc978b25766d8a4cadd089b4ce24898c180c897363778972a06889260e2889253d2988e8d01d88de689b88856b3a8882b637884a06e787ef607b87e2d2c0875cc5a7875bae16872c744a86e14396855bef198550838c84a63bd9848f9194847892e483af0ef98395fa12834dc40283134f6282ee477482c48793822613d180b06233806297bd804ce90d7f9565377f70bf077f6a15a97ef675757ebd748f7e9994d17e44617c7e0913087d746d6d7d6aa5977d58310d7d475ee27d172f8c7cea88a37c867c877c674eb07be6b32d
  | 7, 8 => 0xa16f16eaa12079d3a08d7b9ca0801229a010f3e09f73db939eecf1c19ee33ce79ed2da6d9e5494c79e4b06549e4535ad9e1e2fe69e176ecb9d56dcac9d4cdf899d12b76f9c00885b9b956f4a9b7673659b680f909af693239abc16a09a9081629a552cae9a3e72399a383f6a999572f69969f8b99886f9ef9871d748983f724e9791c13496ffd3bf96ec295d96c8486896c5f825965f42d896416d52957ad503953cfee294d7cd759457c2bf9431586593da54a193ce2a8693ce17f793cbe0d292cbdb9a929e47d1926ace639267466c9221ab109162ab09913362cd910c732e90faa97290f1b5b190864efd90243caa8fd751e68f4736618f156fc48ec594d2
  | 7, 9 => 0xaf750a15af52cb6aaf2f93d3aeb1f0d4ae34a141ae1486a8ae0d60c3adf88a58adc1bc9cadbe34a5ad789949ad5428b2ad3a037dacef2883acc4bd5cac9d4b7eac8c4250ac5bd2c7ac2d1129ac1fcc24ac1622fbab739c09ab42b1d2ab192b4baa9420a4aa5056b2aa1d5a1ca9f31830a9e78cd1a9e134e3a9e05fcaa9be5ca7a994c2c5a92d2baba92d13a9a8c8c70fa830697da8069e47a7fa5f1ba7504c7ea6c37a86a6b750cba6778070a664adcfa654f32ba641fffca5df2d46a52e01a8a5297a3fa47c2b62a401d783a3f43a8ba3d9a470a3cd6544a37e9414a359989fa32d1c0ea2c013dda2836283a2754b28a209c314a1d567b1a1c4a359a1b19ad6
  | 7, 10 => 0xbfdc2143bf83f7c1bea16afebe8be309be86551cbde778f5bdcc3961bdbffa35bd816734bd339cbebc21c0afbbc40b66bba7e2a8bb45ae94bb1884c3bb016d98ba6651f4ba2102eeb94cd0e8b9375b9fb91d4ddfb8d0c4b4b8c5fb2db8adcae5b86da8c8b846c6edb819a5a7b7f81430b7c8b347b7223e37b6ec5d83b6a0808bb67ec999b64d815cb5d52153b5cf45d4b5c516d5b55bb435b5582c3eb552ebcbb54488cab530286ab51290e2b50de9bfb50cda0bb50a61c8b4ccb289b4098ec8b3e83fc9b3dd09e5b30ac071b1ea7882b1c24a7fb15b0a64b12eba5eb11c225ab0b93c27b061f5bdaff5525cafbc9d27afb28417afa095e0af9c5338af88469e
  | 7, 11 => 0xcfcce651cf8fac33cf38cdaacf007eb0cefcf6b9ced644e2ceb75b5dce30afc8ce2a00c4ce2061b1ce135fd6cded8847cde1a6bdccb1f89dcc731093cc478247cc057ca9cbea12cbcb9fec7acb761153cb735301cb385833cb214f4fcad384d9cad1201bca413250c9f7080bc9bb2ccdc97b1a82c945605bc91b24fdc906c22ac8f82e7bc8dcdd4bc8c49cb4c84616bcc7b683f0c7846e85c6e1bd74c681d85ec67ed741c5b4b80ac56630fac537b917c5186684c48511e2c4731d75c465a25dc45d49c2c43be9b6c438ab07c42598aac3eaac78c3da21c2c38757b6c35774aec2c02331c2a73ab7c1ef4465c1dcdf04c1c6a856c1af5cdcc1609695c047c27e
  | 7, 12 => 0xdf12aa53de8d753ade50faa1ddf25f6fdde397fcdd5f9754dd5737c6dd4a099fdd455094dd0fc000dcae06e2dc9f5b07dc9b34e1dbbbd8b2db2d4183db264698dae8fa02dadd5fa0da84ad02d9ec8cf9d9c529f5d9b69e25d969bdaed9653f2fd95125ffd8d6f9bbd8c02ba6d8726130d82b1f97d79fc674d78c4370d72631afd6e35804d654ba97d600ba5dd5e8cc24d5bd402dd566688fd52c3a82d4f3ebffd4d97a80d486754ad46a395dd46a1c4fd44bf036d40d082cd3e51f19d3dcf19fd3bf3db6d275bea4d240b5b8d227c0c0d202a09cd1d9f268d1d9204fd1acd37cd1a4b4c8d16d7dc2d140a754d126340dd124e644d0c708b2d008803ecfe00e55
  | 7, 13 => 0xf3ff4328f3e65ab9f3a93316f39a36a0f3412ecff2f19ae5f2967310f264f621f14bf770f0b3f493f06f9b64f042d506efeb3a30efcfb7edef189e53edb1d2a7ed853575ed30e0a1ecdf4bdaec1a5c24ec1a55b1ec0c0acfeb870020eb0ec2d4eaca10f1e9f30323e9d2a346e984d8d0e8a85c02e8a59ddce8508b08e84f7ceae83190e8e82947f4e7f61a17e7d97a98e7ab29c5e7911db5e74ea068e744fa7de6422b07e5dd8716e5d3c32de5cbe1cbe5abbc3ae592816be4e67999e485ba91e4721336e3fe676ce3e5fccbe3e02e5be37f4679e31ab5a9e26e299fe2534f7fe238abade21090ece1fd57a2e18d4dece157204de13de105e1366727e0e9f8b1
  | 7, 14 => 0xff3a73d5fed634b2fd9c6aa0fd29e40ffcd48b35fc6db308fc5978d2fbf145f8fb70a0bdfb6d0003fa6d2ca9fa0eb0fff9dc8960f9573119f9494da8f93ef24ef8aa079bf874c9fbf873e710f8633169f8452433f6fc0241f62ab9b9f55daa45f53d71f8f4e2068bf4dc82a0f4d3bca8f4cad83af4c93604f4b1a107f4959a9af48dc47df47d0dc4f447d024f4216b0b
  | 8, 0 => 0x263c19f42603f20d25eb3ab625b8ea7e25050bbd24b7414724adcced24582c8423d4433c22643afd21b11340211ed87820d44a152073dbac1f62a8161e7a9e281d6b14241d29cf891cf51ab41ca7503e1bcad3701b5611741a69146e1a512f1a19cec221191da05119056fde17beeb92168f19c115ecdf7b155b231b14e4c63814d8760713e03d4013d5d67113b0aa6912afea6012621fea12034bf411afeca810cf47f7105fae6e100ddd37100673930e6e27760ce1d5850c5d09e50c3965cf0b907baf0b0609310a7c280e0a1fa6d609de22d107a8ecb8072f7f9a0703f3cf06e1b52404e2615e039fa6b5030285c302c61e3b021425eb01701e9d00274461
  | 8, 1 => 0x41579f7d4129e34b411db98440c24e1740bb73743fa2db913f6bf1183f4c73e93f3c68383ee651823ed3e4373eb9d19d3ea9d6383e70b6583d5acb853d4090303d0801793b860e3b3b6409d339fd135939d18c61394fb8b4394f0793392c4c5d3918c5e238bf936638b598033878e26b379bce513758d8c13740a3f836703f89360b263134ee810e3415ef493380ffa7333debc0326090e23209bee4316461b030f8a7682fb4642a2ecb0af82e8161812e5ad0f42e33970b2d9c2f0a2d8fa4172d5db3a82d3767d92cfa0dc62c54b4db2c07c3d52c05ae5b2b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a26e769e826c7b764
  | 8, 2 => 0x5e46c38d5e2929975e10b92b5df314645d85382e5d220a4f5cf92bd15ccd19515c5e68305c09abb45bbbe13e5b75e7395b104e755abc8ed05aa362225a7d9c7c5a659f515a3189ca5a2ad2705a10bfd659e3bf5458afec955759a0dd56dcfc7456cab3625627727b555817c954faa4b6546fb41b546374ef536d36bc52f4ce4052c74340529792315287781551e8ca4851b693ab4fd860234f402cf04ef8d9b44c976bcf4bb054c54b7de2204a80849f48c49ed04881287347fe851e479eb2bf4750e8494747e7a84729fcca46a7880d46a00c7e462e36a145d30e8d454ab35b451c491b451b37f944a1f91244542e9c431145a44210a9cf41bedf38416b83fa
  | 8, 3 => 0x73ed845973d6544573c806ee739aba4d733d97b772b08f16723112c271e3484c712eded371246430709007b36ece9a516e9f6f316e2fbe2a6ddf9bf86ddf391b6dc9ac696d7021b16ccba2d86ca5b7746c7230226c6fb5386be59fe46bc50eb06ba28d866b6945db6aef6af06aad1ab56a971b296a08f33d69f4777369a020e96990f250698745fb694327da68cac9576810f87c676a836c66a00faf6633c4bb65a3f96a65a071736589e6d0655ad617648b31c763e72fb76388f31c635573576341849a6256236e623d59bb61da8d7c61c4ca0961aab76f6176ff93615cecf961437d3a60de9ed75fe8db155f9c88fb5f42f66a5ed814615e9179445e76f40d
  | 8, 4 => 0x924c0e4492251e76913ca0a890f3b9b090bb5efa9016997d8d9f7cfb8cf9d90f8cf5db518ca426748bf9ac1f8bd5dd3d8b46ae338b313f378a80765f8a59084f8a4cadd08a2e6d018a2c30a9890870db887fc317873abcfc873a7812869920c38679d8ee863e8dca862c0e78855fe1768494356b84554d618379858d82912c5381825f16814eb24380761e008028538a7edfe1557e66cd0b7e64327c7e439ce07e29b6107e29734e7dbe67387cc55b347be224367b71e4607b6994847b4f81ea7adff66a7a8977857a5260d57a4f05177a4a86af79fcbc3979e8677d796de2c778dc2667781bbe887761408c7718055976ccd5727610422375ae762f742490e1
  | 8, 5 => 0xb7f3667ab7304f88b6e81122b6b87180b6ad522db4c678f3b38bd90ab36f1e86b3294770b2eae545b1b07a29b12b8a76b0ba412eaf3dcd76adeac070adb40031ac857047ac4113c9aba938e9aba72f48aaab0016a9167427a90a9eb1a8fc6209a8adeb37a69ea38aa6132c8fa5131d6fa4dddfcfa3bc95ada2dc573ea22ad984a1227608a0580e3aa01ea3699fdffdca9ee876949ddc40279d7dd3be9d5b548d9d4346a79cf57c319c702a6a9c5450049af4a6149ac5a49b9a24df759a1ae87b99f3538198ede3119856c76d980b9786971b78fa971576b396c7ac3d96bfd52d96598bf095a94f0e9579d74f95244d06943c37c093ef512a936e5d7d9292db56
  | 8, 6 => 0xd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d57b2f68d553ab03d513ef94d4e71ac7d4289873d303e22ad2093797d170931fd134612bd0a58c92cf7e006ace077de0cb9ed109cb56f0a8cb510693cb4a5d35cb10881bcaa8a944ca6f605dca247a61c9dc7472c963e4c0c95ae30ec954b4f9c949d226c8056c20c78ef939c749d4ecc6160ec4c5c05a0ac50d2899c4c3a943c4852277c404d970c3a8c66bc397ce49c25b793ec24a4dcbc1d0a481c1c7c6d9c1a029c6c0b1d38bc01f313fbe91cc00be9151c1be47eddbbd29a123bd0b56b6bceb6dddbc99bf6dbc61b383bc0b478bbbfe3380baf6b536ba7e2584ba6412eab94a71c2b8fca74cb8a6039a
  | 8, 7 => 0xfa7fc083fa3b72c5fa0434e2f9eda84ff7705476f5fca222f5d284e5f589f083f4ae1d67f498f3c6f43ab31cf2d80fa1f2a17b2cf1551f9cf0af7675efbf048eef56e089ef463ff4eee682d4ee9ef714ee573222ee18f3a5eb9a0147eb6e52dfea5ac554e9b0e5b2e81538b7e7a23e5ee65117a9e60659a2e605e7c2e5b3348ae5439b84e4ee52bee48b24f7e43e99c8e3db6be9e28d7487e231d891e1e9a166e19a597ce0119ff1dffc3c88dff6d8e6dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dd836026dd2676c2dcdb46dbdb9cc1d4da3bba91d9d02d79d980a4dad9572f2ed92f797bd8bf007fd8a058a1d86244efd76b586d
  | 8, 8 => 0xff958801ff8781e4ff27f417feb4916afea82cddfe9888c1fe1aa226fdf39789fd6648a9fcfd74c7fc53be82fc519ce6fc481500fbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2fb688e2afaea3f8c
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35abfe9dd5aa83b7fa90a7af9c904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffffffffffff00000000ffaa000000000000cccc0000cccc0000cccc0000cccc0000ffffffff00000000ffffffff00000000ffff0000cccc0000ffaa0000cc880000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffcccc0000ffffffffcccc0000ffff000000000000ffff0000000000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0000ffff3333ffff0000ffff3333fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffff00000000ffff000000000000ffff0000cccc0000ffff0000cccc0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 2 => 0xffff0000ffff0000ffaa0000ffaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ffaaffaa00000000ffee0000cccc0000ffee0000cccc00000000000000000000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ffffaa000000000000ffaa000000000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a033333333333333333333333333333333ffffffffccccccccccccccccccccccccffaaffaaf0a0f0a0f0a0f0a0f0a0f0a0ffffffffff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccffffffffccccccccffffffffccccccccffff0000ffff0000ffff0000ffff0000
  | 0, 4 => 0xffffff00ffffff00aaaaaa00aaaaaa00ffffccccccccccccffffccccccccccccccccc080ccccc080ccccc080ccccc080ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ccccccccccccccccc0c0c0c0c0c0c0c0
  | 0, 5 => 0xccccccccccccccccc080c080c080c080ff00ff00ff00ff00ff000000cc000000ffaa0000ffaa0000ffaa0000ffaa0000ff00ff0000ff00ffff00ff0000ff00fff0f0f000f0f0f000f0f0f000f0f0f000ffffffffcccc0000ffff0000cccc000000000000333333330000000033333333ff000000ff000000ff000000ff000000
  | 0, 6 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff000000ff000000ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff0000aaaa0000aaaa0000cccccccccccc0000cccccccccccc00000000ffff0000ffff0000ffff0000ffffffffaaaaeeeeaaaaaaaaaaaaaaaaaaaaff00ff00f000f000ff00ff00f000f000
  | 0, 7 => 0xffaaffaaffaaffaaffaa0000ffaa0000cccccccccccccccccc88cc88cc88cc88ffffffffeeeeeeeeaaaaaaaaaaaaaaaacccccccccccccccccccc0000cccc0000cccc0000cccc0000ffff0000cccc0000ffff0000cccc0000aaaa000088880000ff00ff00ff00ff00aa00aa00aa00aa00ffaaffaaeeaaeeaaffaaffaaeeaaeeaa
  | 0, 8 => 0xccccffffccccffffccccffffccccffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffffffffffffaa0000ffaa0000ffff0000ffff00000000000000000000ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffff0000ffffffffffff0000
  | 0, 9 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff00ff00ff00ff00ff00cc00cc00ffffffffcccccccc0000000000000000f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0ffaa0000cc880000ffaa0000cc880000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000
  | 0, 10 => 0xffffffffccccccccffaaffaacc88cc8800000000000000005555555555555555ffffffffcccc0000ffffffff00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafafafafafafafafafff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000ffff0000ffff0055ffff0055ffff
  | 0, 11 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaffffffffffff0000ffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffffff0000ffff0000ffffffff00000000ff00ff0000000000f0f0f0f0f000f000f0f0f0f0f000f000ffee0000ffee0000ffee0000ffee0000cccccccccccccccccc00cc00cc00cc00
  | 0, 12 => 0xf000f000f000f000f000f000f000f000ffffffffccccccccf0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffccffcc0000000000000000fffff0f0fcfcf0f0fffff0f0fcfcf0f0f0f00000c0c00000f0f00000c0c00000cccccc00cccccc00cccccc00cccccc00
  | 0, 13 => 0xffffffff0000ffffffffffffffffffffccccccccff00ff00cc00cc00000000003333ffff000000003333fffffff00000fff00000fff00000fff00000cccc0000cccc0000cc880000cc880000a0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a0ffaaaaaaeeaaaaaaffaaaaaaeeaaaaaaffffffff00000000fff0fff000000000
  | 0, 14 => 0xaaaaffffbbbbffffaaaaffffbbbbffffaaaaffffaaaaffffaaaaffffaaaafffff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0ffffffffccccccccaaaaaaaa88888888fffffffff0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f0f00000c0c00000fff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000cccccccc00000000fffffffffffffffff0f0f0f0f0f0f0f0ffffff00ffccff00ffffff00ffccff00ff000000cc000000ff000000cc000000cccccc88cccccc88cccccc88cccccc88ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 0 => 0xccccccccccccccccc8c8c8c8c8c8c8c8fffffffff000f000fffffffff000f00000000000cccccccc00000000ccccccccffffffff00000000f0f0f0f00000000000550055005500550055005500550055ff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffaaffaaffaaffaaffeeffeeccccccccffeeffeecccccccc
  | 1, 1 => 0xffffff00ffccff00ff00ff00ff00ff00f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffaaffaa00000000ffaaffaa00000000ffff0000ffff0000fff00000fff00000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffffffff0000cccc0000ffff0000cccc00000000000000000000fffffffffcfcfcfc0000000000000000
  | 1, 2 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaf0f0f000f0c0f000f0f0f000f0c0f0000055ffff0055ffff0055ffff0055ffffffffffff0000000000000000ffffffff33330000333300003333000033330000ffffffffffffffffffffffff00000000ffffffff000000000000000000000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0
  | 1, 3 => 0xffffff00ffffff00ffaaff00ffaaff005f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0fff00f000fc00f000ff00f000fc00f000ffffffffffffffffffff000000000000ffffffffffff0000ffff0000ffff0000fffff0f0fcfcf0f0f0f0f0f0f0f0f0f0ffaaffaacc88cc88ffaaffaacc88cc88ff0000ffff0000ffff0000ffff0000ff
  | 1, 4 => 0xccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000fffffffff0f0ccccc0c0fffff0f0ccccc0c0ffaaffaaaaaaaaaaffaaffaaaaaaaaaaafaf0000afaf0000afaf0000afaf0000cfcfcfcfcccccccccfcfcfcfccccccccfff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000055005500550055
  | 1, 5 => 0xfffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaffffffffaaaaaaaaffffffffffff0000cccc0000cccc0000cccc00000000ffff0000cccc0000ffff0000ccccaaaaaaaaffaaffaaaaaaaaaaffaaffaacccccccccccc0000cccc0000cccc000033333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 6 => 0xffff0000ffcc0000ffff0000ffcc0000ffffff00ffffff00ffffff00ffffff00ff00ff0fff00ff0fff00ff0fff00ff0fffffffffccccffffffffffffccccffffaaaaffaaaaaaffaaaaaaffaaaaaaffaafff0fff000000000fff0fff0000000000000000000000000ffff0000ffff0000fff0fff0fff0fff0aaa0aaa0aaa0aaa0
  | 1, 7 => 0xf0f00000f0f00000f0f00000f0f0ffffaaaaffffaaaaffaaaaaaffaaaaaaffaaffaaffaaffaa0000000000000000ff00ff00ff00ff00ff55ff55ff55ff55fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000aaffaaffaaffaaffaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000
  | 1, 8 => 0xffff0000ffff3333ffff0000ffff333333333030333330303333303033333030ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffffffffccccccccccccccccffffffffffffffffffaaffaa00000000afafaaaaafafaaaaafafaaaaafafaaaaf0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 9 => 0xfffffffffffffffff0a0f0a0f0a0f0a0ffccffccccccccccffccffccccccccccffffffaaffffffaaffffffaaffffffaaffffffff33330000ffffffff33330000fffffffffffffffffaaafaaafaaafaaaffffffff00000000ffffaaaa00000000f0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 10 => 0x550055005500555555555555555555fca8fca8fca8fca8fca8fca8fca8fca8ffccffccffccffccffccffccffccffccffffffffffccffccffffffffffccffcc00ff00ff00ff00ff00aa00aa00aa00aaffffffffffaaffaaffaaffaaffaaffaa000000000000000000ff00ff00ff00ff33333333333333333030303030303030
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff
  | 1, 12 => 0xccccffffccccffffcccccccccccccccc000000000000ffff0000ffff0000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000cccccfcfcccccfcfcccccfcfcccccfcffffff0f0fffff0f0ffff0000ffff000000000000333300000000000033330000
  | 1, 13 => 0xaaaaafafaaaaafafaaaaafafaaaaafaffffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffffffff00000000aaaaaaaa00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f000555555005555550055555500555555ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ff
  | 1, 14 => 0xffffffffffff0000aaaaaaaaaaaa0000fffffffff0a0f0a0fffffffff0a0f0a0fff0fff0fff0fff0ffa0ffa0ffa0ffa0ffffffffffffccccffffffffffffccccffffffffcccccccceeeeeeeeccccccccffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 15 => 0xff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000afafafafaaaaaaaaafafafafaaaaaaaaffffffffffffffff0000ffff0000ffffffffffff0000ffff0000ffff0000fffffffff0a0fffff0a0fffff0a0fffff0a0fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a800000000000000000000ffff0000ffff
  | 2, 0 => 0xf0f0f000f0f0f000f0f0f000f0f0f00fffffffffffffffffff0fff0fff0fff0aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 2, 1 => 0x330033333333330033003333333333f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e00000333333333333000033333333333333333333333333333333000033330000ffffffffffffffffffaaaaaaffaaaaaaccccccccccccccccffffffffcccccccc00000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 2, 2 => 0xfff0fff0ff00ff00fff0fff0ff00ff000000000000000000ffaaffaaffaaffaaffffffffffaaffaaffffffffffaaffaaffffffaaffffffaaffaaffaaffaaffaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcafafafaf00000000afafafaf0000000033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff
  | 2, 3 => 0xffffccccffffccccaaaa8888aaaa8888ffff0000ff000000ffff0000ff000000aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffaa0000ffaa0000aaaa0000aaaa0000ffffffffffffffffffffffffaaaaaaaaf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ff0fff0fff0fff0fff00ff00ff00ff00
  | 2, 4 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a0ffffffffffffffffaaaaffffaaaafffffcfcfcfcccccccccfcfcfcfcccccccccffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00ff00ffffff00ff00ff00ffffff00ff000f0f0f0f0f000f000f0f0f0f0f000f00
  | 2, 5 => 0xffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000ffffffffffffffffffffffffcccccccc00ff00ff00f000f000ff00ff00f000f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaa00550000005500000055000000550000
  | 2, 6 => 0xfcfcf0f0cccc0000fcfcf0f0cccc0000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0ccffccffccccccccccffccffccccccccffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0fcecfcecfcecfcecfcecfcecfcecfcec000f000f0f0f0f0f000f000f0f0f0f0faaaafafaaaaafafaaaaafafaaaaafafa
  | 2, 7 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffffffffffaaffaaaaaaaaaaffffff00cccccc00ffffff00cccccc00aaaaaaaafafafafaaaaaaaaafafafafaaaaaffff00000000aaaaffff00000000afaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ffffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 2, 8 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000fffffffffccccccccffff0000cccc0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ff00ff00ff00ff00ff00ffffff00ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0acccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 2, 9 => 0xcccccccccccccccccccc8888cccc8888fffafffafffafffaffaaffaaffaaffaafffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffff0055005500550055f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000
  | 2, 10 => 0xfcfc0000cccc0000fcfc0000cccc0000ffffff00ffffff00ffff0000ffff000000000000000000000f0f0f0f0f0f0f0fffffccccffffccccffffccccffffccccffffffffff00ff00ffaaffaaff00ff0000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffffffffffffffffffafafafafafafafa
  | 2, 11 => 0xaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ffababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffffffffffffffffaaaaffffaaaaffcc0000cccc0000ffcc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 12 => 0xffffffffcccc0000cccc0000cccc0000ff00ff00ff0fff0fff00ff00ff0fff0fffccff00cccc0000ffccff00cccc0000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0fffafffafffafffafffafffafffafffa0303030333333333030303033333333300000000333333333333333333333333ffaacc88ffaacc88ffaacc88ffaacc88
  | 2, 13 => 0xffff0000ffff0000cccc0000cccc0000fcccfcccfcccfcccfcccfcccfcccfccc00003333000033330000333300003333ccccffffccccccccccccffffcccccccc0000ffff0000ffff0000000000000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffaaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 14 => 0xffccccccffccccccffccccccffccccccffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000ffffffffff000000ffffffffff000000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc
  | 2, 15 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff00000000000000000000f0f0f0f0f0f0f0f0
  | 3, 0 => 0xffffff00ffffff00ff00ff00ff00ff00030303030303030303030303030303030000000000000000333333333333333300ff00ff0000000000ff00ff00000000ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 1 => 0xffffffffff00ff00ffffffff0000000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 3, 2 => 0xffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc00ff00ff00ff00ff00000000000000000000000000000000ff00ff00ff00ff00ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f000000f0f00000f0f00000f0f00000f0f0000
  | 3, 3 => 0xfffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffcc
  | 3, 4 => 0xf000f000f000f000f000f000f000f00ffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00
  | 3, 5 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x12140100400a04098081000509010120204281012080880141e100100400a0f070081000502024040d002810120204001408020403000a04048081600505008100500282404080380140c020081400a040180802005
  | 6, 0, 0 => 0x90101224010058080901004460060202404011100183002058680e006020380408028018080200888180060901030020d08580818010803e00602060101e0880180818010203a00602060041c0d001808180d820340060c81030080880180809010582a0060205c040102801808020b05418006
  | 6, 0, 1 => 0x783804160a801832040b808020060202404011880180809180042c0060206004081780180809170042c006090640818010218082d00814220060c0b0021a0b00180828158142c0060901012010b0458082a010042c0060206004081480180828008684e0060209830020400180818010204a006
  | 6, 0, 2 => 0x206060080d001808180102078006090107602008598080901004740060205c04010f0018081700868720060202470020080181e37010042c006010042c0c03801824040c02034116020246c010b001808350086868006090103002040798041a108c80e0060500802330b001808020d03464006
  | 6, 0, 3 => 0x2008104719001808182302c344560211004010d10d80802008682c4260500882050b00183014010040a0062003804080d001828170100434006020fc040102801808181b0203400602060040b1f00181e0e0100444006090105a020081580809010047a0060204c480200801808170086822006
  | 6, 0, 4 => 0x202404012a0018080901004a600602024a4010b00183002288682c00602008021a2800180810010040a00602008100519001808092780802006020609c010b135808180d9303400602060120204001824040b808021a602024960200801830020d0340e0060202404012500180849240142c006
  | 6, 0, 5 => 0x2f02404010b001808182e8682c0060c05004010f0018085c010200a006020080216060018305b2d0682c006020242c1508801808590102034006020083421190018081701004b000602060ae020080180818010207c0060202404012b00180809120082a006020248c010b1158aa09010042c006
  | 6, 0, 6 => 0xc1a0ce1a0b001808080d044640060206004660b19580809008882200602008101e1900181e0a010042c00602060c8010b18d8080912008100060218804610b00183002040140e006020600408300018000404808100050c81004081900180809011042c00602024045f00801830140086822006
  | 6, 0, 7 => 0xc860040803801824040480802226048042c110380180836208142c006021b0ce050b001808090102034006048900401038018081701004d60060906028020086980809168080200602060040b02801830020d1a80e0060205c040b0d0018082d010142a0060901012020b055808093480802006
  | 6, 0, 8 => 0xc020341103801814010285822006020600408100018301401004b00060202404013880180809010043e0060c008101e0380181424010040a0060206004700d001808180102066006020b40408028018040102858de0060901004080d0c980817010682a00602060dc010b11581c0200858da006
  | 6, 0, 9 => 0x212490780b00180802009dc18006020249c010b001808180102c3c0060202404013b00180818011d42c4d6168080205038018082d01004c00060205c04080d00182409010042c07602060040823801808023a0682c00639808021a0b001832040c0081600602008e41a1900181436008682c436
  | 6, 0, 10 => 0x202448020080181202009f42c00602024047c0b195808240100418006021ecf4010b0018081801020f20060b808021a03801830140102c340060c0080a210380180818010141a0060906004080d01d8240a010040a1661502804010b00180809010ac2c0060202404013b801808180586822006
  | 6, 0, 11 => 0x202404014180180809010882a0060c81030020680180818008682c8260a008021a190018080940808020060c050041a0a801808184000810006020b404011980180818180683e00602024047f0b00180809008582200609010300205869808093f19c2c00602110040102801808010b04418006
  | 6, 0, 12 => 0xc06842110380181e040c0081000602060340d0880180809010042c636090101202008598301401020340060c008421e03801808180102cb00060205c04011f00181402208682c43602060041e0680182404010042c0c64302404010b0018320404808100060c00810074280183030420682c006
  | 6, 0, 13 => 0x205c04010d0018082d01004f20060206004051080180809478042c00602060041a0b23981e184680802006048082c15038018088c338682c00602060048b0b2218081723004344560202492010b0018088a010042c8960783802160880180809010042c8860206004870f80181e0e1200802006
  | 6, 0, 14 => 0x20a056600b0018085c01020344360102034320380180809012582c0060482804010b00180802008152a0060903c1c020085983002008682c9460480802220380181402028582a00609060041a1081d8081801021260060901030020d0359241801020349160202404900b001808182482034006
  | 6, 0, 15 => 0x202404011a00183014010047c006020600408428018080205868640060226c04080d00180809012682c0060206004083c001808094c808020060c02804080d0018140200814440060206010050880180898008682c0060202404750b00180809010052e006020d8021a1a0018081801020b0006
  | 6, 1, 0 => 0xc0508c010d1158089f14004340060202404010400181436008142c006090103002040158080912004220060c008349e03801808094e8042c0060206034210880181e9c010042c00602024045a0b00181e0416808020060202404530a80180818010843c006
  | 7, 0, 0 => 0x2060f81a0b044cae040c008025414801c081852008021e00381004010d14c6400702060041a5185400e920c00802050b245c0818012882c150038000809010582a006020608c1a0b0548ae19020082c1519001c24040c284041a0b38103049008142c0070206004010d28000e042e02404010b001c0818011f02c1e32b8103024011f034657
  | 7, 0, 1 => 0x206004010d2a000e0423004341619115c08093f0080216003800301401004340060200802a70b0c800ea60c008021a0b001c0818010047c22003810307e338583c0070c81030810100400e18010142c1503801c08a50c0080216003848081801004347670206004600b05400e0404808f8010b001c040123858640700381030020d1582a007
  | 7, 0, 2 => 0x217004010285886e190206004220a801c085c010040a2200380802050b0c80e0070c81012240100400e1812008020742801c0802008682cac0038100401300586400702008021a2b0c800e1804808021603801c08020b0782a3200386004010d2ac0e00702090041a0a8c800e044d80802aa0b001c0818010042ca90038101202140042c007
  | 7, 0, 3 => 0x4306430020085800e040c008021614801c320401004443200383c08181200802007022bc04483c05800e040c00834ae0a801c0818010055a16003864080900858220070c0042c1103a1400e181205004010d001c24040c008561a0b381034160a844640070217030020406800e040c20404010f001c081840804343900386408180100506007
  | 7, 0, 4 => 0xc00802051101c00e040c2c8ce1a0b001c081801004c02200381030020087906007022c404010285800e0401104341619001c08022f804343200386004010d1280e0070206004220f05400e040c008021a58001c082d01004340021b81030023e020340070c008021a1081c00e040c204021a08801c0004048080222003010120200a2c2c007
  | 7, 0, 5 => 0x200802220f0c800e040480802480b001c08b6140682c150038609e02008680e007020616a010d05800e0200868ec3203801c08180d0882a110038601402008142c00702008021a570c800eb40206004010b001c32040c008021631b8000802040686400602008021a598c800e040c1f804080d001c1e040c0042c1100381012023d0042c007
  | 7, 0, 6 => 0x21706c010285800e040c2f004010d001c081801020340048b8640818248042c007020043422088c800e040c008821a11001c0809010682c15003810480204068640075d809741a0b0c800e040c00802054b801c08180086972110038117002008142c0070226c04010285800e184085004010d001c32045b80802160038640818010042c887
  | 7, 0, 7 => 0x206184020086800e040c00834c10a801c08181a804342200384808020d0582a32702009801a0b2fc00e1801004345303801c081816808341500381030be01004340070202404010b0a400e190c0082c1503801cb802008142c070038116c09010042c0070209812020085800e1202060fc670d059c24040c29004010d381030020406800bd7
  | 7, 0, 8 => 0xc810b8020085886e000480802160380183046008682c0722b86404010b0c80e00702060480200a4c00ec50c310b41a0b001d2418010042c1e48ba48302401004349170202404016185800e040c008823c0b001c24190202404010b38483002008580e8570202404013385800ebb0c009741a11001c0818010cc2c150038103049008583c007
  | 7, 0, 9 => 0x223004010d05800e040c0042c9308801c0818010040a34003810040119858640070231c04010b0a400e040c008021663001c3002009802c07003a4830010d058229170c008021a2b01c00e18010583c1503801c082d01004343200386048020d0540e0070202404010b0008ae040c0a0b41a0b001c08b6140043422003848081840808021a7
  | 7, 0, 10 => 0x206036010285800e045b06004080d001c24040c008021a41bb140809010042c0070206004cb0086800eca0c008021a11001c24040c00834220ab86034160a8440e00702061921a0b04400e040c008b4050b001c0818010682cc800381030020294c2a0070202404010d08800e040c00840160a801c32040c00920160038481e040c00802167
  | 7, 0, 11 => 0x2060021a0b3448ae040c09004012c001c0818181f034160038643002008880e0070206004010b34000ebb0c0c1741a0b001c08180133c101a0038103036208682c00702060d8670d05800e042e00802160f10dc24040c33804010b38119a1801020340070217048020086886e02008583c3203801c4802008686407003b300818010042c007
  | 7, 0, 12 => 0x206004010401400e000c008101a038018000a010040a16003010120200858220070206048010284400ec50c31034160a801c0818010046622003810b8010d058224370901004010d08864e040c0088e160a801c081801021861a0038043416088c80e0070c008821a0b01c00e180117c021a03801c08186906c021a00381004011005864007
  | 7, 0, 13 => 0x206004010d35c00ec50206004080d001c08180100440220038601402008583c0070206004d60086800e0404b5404010b001c300a12008021a003b1588010d058640076a01012020085800e04010048e1619001c3002008883c070038640818011d42c0070c810300200a5c00e040c004341169801c081816808101a00381030012c05822007
  | 7, 0, 14 => 0x90103049008682ce044d80802160f001c300a008682c11003811362401004340075b0a0021a0b01c00e040c02404010b001c0818008682cdb003810300200869b400702008021a0f8c800e040c36404010d001c30010d0882207003810308101004b00070c09004080d01c00e040c00802d80b001c081812008027800381030020085818007
  | 7, 0, 15 => 0x2060021a4b84400e040c00834166f801c089b008682c1100381030020091c4400707a4830020085800e0901004341603801c24040c008021649b810300200815bc0070c008021a0b37400e1902061320200801c08af011203422003810b802008cc2c0070206002780b04400e040c00802970f001c081812008028500381030dc0102034007
  | 7, 1, 0 => 0x2284041a0b0c800e190206004530a801c08186a808101a003810120200858008970c8103002008d000ec50c23404010d001c08e1010040a1600381030020d1d82a0070205c04010d08800e0002060040b0d00180818010042ce00038115e09010042c0070206060480d05800e040c0042c1142801c2418010682c1503bb1430c40086844007
  | 7, 1, 1 => 0x200802e70b0c800e040c090040b0d001c0802008682ce6003810302401394340070202404010b03000e120206004012c059dc802008682ce3003848081812008020572003804011985800e1801004661603801c0818010040a2300384804010d058640770c0b404010d01c00e040b91804010d001c32040c008b416003810300200b882c007
  | 7, 1, 2 => 0x906004010d0880ee040c06c02160f001c08af0c008101a00381030240d804340070206142020d08800e040c008021a75001c32040c00802080038600401100580e0070c81030240084400e040c008b4160f001c081812008b41a0038103002298782a007023a404010d05800e040c00802340f001c24040c0040a1608b81030010d059d0007
  | 7, 1, 3 => 0x217004410285800e040c204040b0d001d5e02240682c07003810300200869de007090103002009e02ce0477008021a0b001c0818010042ced003848300a010043416702060040102bb000e1902008021656001c0802158682c3200381004eb0d0586400702060b41a0b04400e040c0c002050b001c08180d14c2a1100381030010d0d022007
  | 7, 1, 4 => 0x20606c010285800ef60206004080d001c1e1807008021600381030f50100434007090103002008590ae00020080216060019e8040480802160038103002008203c0070c00802470b01c00e040c00802f311001c0818010043454003811e402008682c0070206048010f04400e040c09004010e801c080200bc42c3200381030020d3c02a007
  | 7, 1, 5 => 0x23345a020086800e045b0b404010d001c08180100434f90039001c02008142c0070206148020d05400e040c12402780b001c0818010ac34220038101c24010040a0070206004e50d20c00e040c004101a08801c08180100434a3003810040102859f000702060021d0b04400e000202404010b00183002008683e07003810300200869ee007
  | 7, 1, 6 => 0xc81012020b05400e18010582a0742801c08260c0042c11003864081801004460070206004016f07800e040c11004010d001c0802008142cfc0038114802008686400702008021a0b3ec00e18010040aae03801c08181200802290038101c010285822007023e830020406800e0404808021600195c08260c0900401003810047c0d05864657
  | 7, 1, 7 => 0x22d850013005800e1801004347603801c241902060021608b8480818011683416702061fc020086800e1202060041a29855c24040c008021a1a381030010d37822007020611a020081400e040c204041a0a801cb80a01004341621b81030020d3f42a007020600216088a400e043f19c341619001c087b04808021600384832040c09004017
  | 7, 1, 8 => 0x20620c670d05800e040c008021a82801c081801006081600381030ce010582a00702060fc670d08800e190206060010b001c0818010682a8300386004010d05a069170220404010d0c800e1202060480200879c081801004461e0038120402008682c0070206004018085800e048000434167f801c04010b0c80e8500383c0818010582a007
  | 7, 1, 9 => 0x20604802008f000e0401120341684801c08020086906320039000809010042c00700060041a1081c00c18010ac341603801c08020d0882a320038000818010681a0060206004010d42000e1202060040104069c0802008682c0c0038100401239d8640070901030010b07822e040c008341683801c24040c090021a08b83c08020085864007
  | 7, 1, 10 => 0x200802053b0c800e040c008021686001c30140100434220038001e0e010042c0060206004017607800e1902060700200801c24040700802050b386408181b0042c0070206060010b07800e040c42c04010d001c0818010059e1a0038119c020085864007094280818010042ce040c008020525001c320404808022200386004011101d0a007
  | 7, 1, 11 => 0x2060041a8905400ebb02060041a0f801c24040c008021614b81030010d3b0220070206004010b44400e1202098300200859c301423008021a0038103002880682c0070206102020406800e0f02060040111001c0818010042d0f003810300287068440070206004010b43400e040c13c040102801c081812008340d00381030011e05822007
  | 7, 1, 12 => 0x2001030020406800e040c008101a41801c0862048080216003a4830020d0582a917020622c020086800e190206004011e801c30023e0682c0732bc5408180102034007090116202008142ce040c12434160a801c08181b0042c1e00381030ce01004440070206228020086800e040480a26010b001c08c701004341600381030020086982007
  | 7, 1, 13 => 0x7810b8020085800e04010042c9319001c300200ab83c070039001c010d0582200749008021a0b0c922e040c008021a8d801c307e338682c07003c68300200869d800702124021a0b0c800e040c008020529801c08181200a321a00381031180d0582a0072003804010b07800e400709004010d001c08188b890021a00381030020b24c2a007
  | 7, 1, 14 => 0x206004580b05400e040c00a26080d001c081801004351f0038123c02008142c0070206004010295800e1904808021603801e2a1846808021a003860021a570440e0070206048020285400e040c008021a8e801c085c010682c1521b81048020091c6400702060051c0d05800e020d0582a3203801c0818230040a1622b8480809010042c007
  | 7, 1, 15 => 0xc81030020092800e0490804341619001c1e18010042c0700381030020088926007020900401028c800e040c234021a08801c24040c008023c0b381030020d05a400070227004010285800e040c024480200801c0818028582a1100381030490086844007020048e16088c800e1840808021a03801c0818010048e16003810308d010043c007
  | 7, 2, 0 => 0xc028041a0b05400e1902008027619001c08010285822320038103002208142c00702060045f0081400e1801004348303801c09240100434160038101202320042c0070c009741a0b48c00e040c024021608801c30020d0882a0700384808180100434ec70206004010d48800e0401004b01619001c24040c0c0021a0b3810300200868e2007
  | 7, 2, 1 => 0x206004160aa1400e040c008021a4a801c24040c0d8021a0b381136020d0582a0070206004010d49c00e040c008024a0f001c04010d088640700381004010d498640070206048029280400e040c008020557001c088a0480802160038000818010200a0060206004780b05400e120206004080d001c32040c13c040100381030d20100434007
  | 7, 2, 2 => 0x2008021a4b8c800e1902060a4010b001c081800814441100381004010d4a464007020609e020087800e040c090040802801c0818010043528003aec30025d0142c007091001c02008682ce040c004344a08801c0802009d83c3200381004013c05864007020624a010b04400e0a01004341619001c081801004b02200381030023e0683e007
  | 7, 2, 3 => 0x216448020086800e920202404010b001e5a040c008021626b81030010d05a5800702008021a958c800e042e008023c0b10dc32040c00802540038103024010047c0070c811e4020085800e040c00856600b001c24180100434ae03b864081801004a60070c008021a9501c00e0400868ec1119001c08b6140040a1600381004010b0c90a007
  | 7, 2, 4 => 0x1030020d08400c190206004012b001c300200859260700381004010d4c0640070c81030240105400e042e090040102801c081801004352f003848081846808021a70202404010b05400e040c008027811001c32040c118021622b8480818010142c1570c008021a9701c00e120200802470b0c9c3049008682c0700386014020086844007
  | 7, 2, 5 => 0xc8104802008c800e040c006681608801c085c1b004341621b810313301004340070901004010285864e19020602c1508801c085c008142c11003810302d010040a0070200802050b38c00e1202060120200859c081801004448500381030020d0d02a0070206005320406800e920c008021a76001c081801004a61e00381030020d05a62007
  | 7, 2, 6 => 0x206048020098000e5c0100434160390dc081801006701a00381004010d0d0640070206004012b07800e040c090041e0a801c0818014dc0216003864bc18010042c00702008021a9b0c800e1805008023c0b001c0818230042c1e22b81005350d058640070001012240100400c040c06c34160a801c081840808023e00381030010d14c22007
  | 7, 2, 7 => 0x2060041d0b05400e040c090341508801c24040c00a4a010b386004010d4f00e00702008021a9d8c800e0002024021608801924040c008101a00386004012c0580e0070c8100216088c800e190206004410b001c32040c008be01003810045a0d0586400702060041a9d05400e1812008020503801c08020d14c2a3200381050010d05a72007
  | 7, 2, 8 => 0x206048029f86800e1202008021a3b0c9c08180102c342200381030810100434bd7022d8502b0d05800e1202060040102889c0824010043c3200386002050b0440e0070206002600b04400e040c4f804010d001c081800868ac110038127a18010042c007200105a020086800e040c0583c1508801c081b008682c3200380032040c00810006
  | 7, 2, 9 => 0x2060045a0d08800e1902060480204001c08020082034320038115e02240142c007020608c020586800e04008583c1119001c0818011042c1e0038101c02028582a0070901031400100434e04010043a1619001c08180117c021e00381048010d0446400709010304f0100434e040c09004410d001c081840918021a22b8601436008682c007
  | 7, 2, 10 => 0x206004010287c00e040c0082c1514801c0818a1804341600381030410d058220070c81004010b03000e041306004160a801c08180b808021a00386408b6140042c007020613e020086800e1801004f01603801c0818120083542003b1430c4008142c0070206004015707800e000206004080f001832040c0044411003810300200d042c007
  | 7, 2, 11 => 0x20080216190a400e120206004010d14dc0818a280802160038104c0200858640070206002220f04400e040c09004080f001c24190206004160ab848085c010040a1675d86004ba0b07800ebb0c09004ba0d001c081801069bc1500386004010d25c0e00702060021a5704400e040c09005440d001c0837010040a1600380008180406822006
  | 7, 2, 12 => 0x5a01004010b0c800e040c00834230a801c080e010040a2200386004010d51c0e0070206004013305800e00090101202008598241902008021619381012240100434007020600401239d800e19020605a0200801c0818338682d4600381004010d378640070206048080d04400e042e008021a1a001d76185d0682c110038116c28008583c007
  | 7, 2, 13 => 0xc81030020406800e040c008021636801c081801004354a0038643024010040e0070209830020088800e0404804341608801c2418010040a1603b810300e0102034007090103002009802ce040c28404050b001c24040c0082c1e0ab81030020086a92007090103024010682ae190231c04010b001c000416808020500301031480100434007
  | 7, 2, 14 => 0xc008b41a0b01c00e040491804010b001c0818120080233003860041a298540e0070206004010d53000e04120b4040102801c2404010042c1e193848082401004343270c008021a1a01c00e040c0b404010f001c08020086846320038100428008686800702060054b0d08800e120206034160a845c0818010040a7600381030020088852007
  | 7, 2, 15 => 0x206002330b04400e040c00aa01a0f801c081801069d81500384808010d05822327090103002208682ce040c008021a13801c24040c008be010d3810300200d3c4400702060601a0b05400e040c0b4021a08801c0818a7008021a0038103028158682c007a681012020085800e120c810300200889c321800858220700381030021e0582a007
  | 7, 3, 0 => 0xc090021a0881c00e040c0043416a9001c081801006a2160038103024010044000702008023c0b0c800e040c00856050b001c08b701004341600383c0809010042c0070206004eb0285800e120206004010d2b9c081801004352a00386408af011202c0070202404013085800e000901030020406980818011f0401632b8604802008780e007
  | 7, 3, 1 => 0xc8103002009c400e040c004401608801c08181b0682c15003800081701004340060c81030020087c00e040480802160010dc081801004352e00381004010d3b064007a681030024585800e1801004101a03801c0954048080216003810d802008142c007090103002008883ce18008583c1103801c0830008682c3200381031530100434007
  | 7, 3, 2 => 0x6286188010b07800e5c0500802050b001c0809010042c0026b84808b6140043416702060041a0b554cae040c090040123801c800e010682c15003b500818320042c0070c81248020085800e040c11804080d001c08af011202c1e0038115e2401120340070901030010d08822e040c11802580b115c24040c09004080d38497618012e834167
  | 7, 3, 3 => 0x2062b4020085800e18010042c0714801c081801004355900381030023e0142c6570206002470b04400e18010695c1503801c0818010043e1e003848080901004341670206005580d05800e040c0c0021a11001c08240b808021a0038115e480d058220070206005570085800e041b004341619001c0818010047822003812ac02008142c007
  | 7, 3, 4 => 0xc8103002009d800e040c008021aae801c24040c0b404010d381030020086ab800702060fc670285800e02008695c3203801c081846808341500381030020406800437090643002008580ee04ad808021a1a001c08180100434d300381030a4010040a0070255030020406800e042e008821a0b10dc0818008683e1100381004470b05464007
  | 7, 3, 5 => 0x206004010b58800e0446808021a19001c24040c45804010d381030020085ac2007022042e020086800e040c0fc04010d001c081801004352600381004050b0546400702062c0020086800e19020609c010b001c0802008682cf821b8103009010582a0070206004010d57c00e1202060040119859c08181b004342200386188010d05abc007
  | 7, 3, 6 => 0x20606c011e05800e1902060042b0b001c0818b1808101a0038601402208682c007090103002008802ce040c00802760f001c0809010042c320038103081010040a007020608c5a0d05800e046c808021a19001c2418010042c1e03b848302401004340770c008021a1181c00e040c28404160f001d76040480802160039001c020086844007
  | 7, 3, 7 => 0x200a4a010b0c800e040c59004010d001c24040c00802470b3cb40809010042c0070206092480d05800e0401068ec1519001c3030008682c0700384808af011203416702060040102a0c00e1801004781603801c0818010144415003810302401004f200702060021a3b04400e04010048e2219001c081801068941500384830010d05822077
  | 7, 3, 8 => 0x206132020086800e120206004010d07dc0802008144432003810300200a1c440075d81030020406800e040c23404080d001c0818b3004341600381004010d1286400702060042b0b07800e040c59404010b001c08180480802220038103002758583c0070931430c4008682ce040c090042b0d001c081812009d61a003810304f010682a007
  | 7, 3, 9 => 0x217004050b05400e040c008021ab5001c1c02008682d69003810308012008020070206004080d01c00e040500802050b001c3036008682c070038115e49240682c0070213c04010d0c800e040c008021ab4001c32040c008f81632b8103002370042c00702060561a0b04400e040c3ac341608801c0818010203432003810300200d9c2c007
  | 7, 3, 10 => 0x2008036c0b0c800e1902060fc670b001c0802008682cfcb5b81030029280444007
  | 8, 0, 0 => 0x20600401028580043802008021a0b0c9c60080206004010d5bc2c0080c008021a0b0440e00802060056e008682c00800010300200820340070001030010b07822007000103002008742c0070001030240086822007022bc300200868440086286004010d0580e008000103024010043c0070206004010d05ada008020608c02008142c00800010301b008682c00702060021a0b05422008
  | 8, 0, 1 => 0xc810302401004340080924808180100434168200601c02008682c00800010300200869bc007020601c02008583c008020601c240100434008025c43002008682c00800010300200858520070206004010d059f0008000104c18010042c0075d8103002240682c0080c35404010d0580e0080206048020082034008000101c02008142c00702062e002008682c008021703002208682c008
  | 8, 0, 2 => 0xc8103046010042c0080206004010d05a8c008000480818010042c1e700048081812008021a7000103002008684600702060040123858640085786004010d0580e008020608c01338682c0080200980010d058640080206004010d059f80080c81030010d0582200802008021a0b0c800658020601c010d05822008090103002008682c1580004832040c008021670206004010d05a46008
  | 8, 0, 3 => 0x25d03002008682c00809012e61801004341680c812a818010042c008000103030008682c007020608c02008583c0080206048460100434008020600401028580e0082001030020d0582a008022d83002009802c008628103046008682c0080206004010285864008b90103002008682c008000480818008682c1170206004010e8682c008a68640818010042c0085d8103002008142c008
  | 8, 0, 4 => 0x206004010d1d8640080255030240100434008020610202008684400809010300e010043416802062ee02008682c0080c810300200858004d80206004010d058520082f0103002008682c0082001004010d05864008020983002008682c0080240004010d05864008020608c010d05822008020600401bb0682c008020600575008682c0080c8103002008580043800010300200869d8007
  | 8, 0, 5 => 0x9010300200de0341680006004010d2b80e0070200a26010d058640080901030b10100434168200103002008684400802060021a0b044004380206004c4008142c0080255030010d05822008001001c02008682c007020610246010043400809064081801004341680206004010b078004380206005130d0582a008020604802008680043802060047c008802c008000103036008682c007
  | 8, 0, 6 => 0xc8103002008586400802060047c008142c008025e83002008682c00800010308d01004340075d8640818010042c0080c008021a0b01ef200802060047c338682c008020614202008682c008000103002028582a00702062c62401004340080901030020d0582a00800010040123858640070206004010d05a120080206004010d05aaa008021703002008142c0080c008021a0b01c00658
  | 8, 0, 7 => 0x2060057d008682c0080206004010d05a060085d8103024010043400802060488d0100434008be0103002008682c00820010b802008682c00802062f602008682c008020600428008142c008020623c02008682c0088d01030020086844008000100401028586400702060fc02008142c00809010304601004341680901004010d05864008000103009010042c0070206005130086844008
  | 8, 0, 8 => 0x20604802008680e0080206004010d05ad200809012a81801004341680001030020086894007020600401028580091802062fe02008682c008000103002928042c0075d81030010d058220080206004eb008682c008968640818010042c0080206004010b078640080206048020086864008020613802008682c0086a0103002008682c008020600401bf0682c0085d8103002008583c008
  | 8, 0, 9 => 0xc00a26010d0580e0080c810b818010042c008020608c02009602c0080200802470d05864008020600582008682c008c08103002008682c008020600401240142c008c00103002008682c00802008021a0b0c97e00800010304f010043400702060021a0b0440e0080001004010d1d8640072006004010d0580e00802060021a0b0446400800010300200814440070206004010b0780e008
  | 8, 0, 10 => 0x103046008682c457021703002008583c00800064080200858640070c810307e010042c00802170302401004340084901004010d05864008022d83002008142c0080c81030023e0042c008020601202008682c00800010300200868a6007020600583008682c0080206004c4008583c008000640818010582a00700010b802008142c007022d83028008682c0084901030020d0582a008
  | 8, 0, 11 => 0x90103002008682c3280206048023e004340080217030010d058220080206004010d05b0c008000600401028580e0070906004010d0580e0080206004010d05b0a00802060021a0b0470800800010300200868ac0070001030020b0782a007000103024010682a007020600401338142c008092ec0818010043416802008021a0b054640080c8103002140042c008000000809010042c006
  | 8, 0, 12 => 0xc810300200a2c2c00802060f8010d05822008020600428008583c00849010300200868440080001004010b0786400702060fc02008583c008000104802008686400702060fc240100434008090103002008682c0787a0103002008682c00800010301a0b05422007628103028008682c008020600525008682c008020630e02008682c008020600401028580045802060047c008583c008
  | 8, 0, 13 => 0x206004010b0780091802060041a0b054018b802060480200868009180206004010d05b14008000103002008695c00700000081801020340060206004010d05a720080c008021a0b01c0189800010021a0b04464007000103002208682c00702060fc010d058220080001030022f80434007026203002008682c0080206004010d0882a008628103002008142c0080006408180100444007
  | 8, 0, 14 => 0x2ec30025d0682c00702060021a0b044009180206004010d05b1c0080206004010d088680080206004010d05af200802060058d008682c008022bc3002240682c008022d83002158682c0080206004c0008682c008020601c020d0582a008000103002008883c007026303002008682c0080c8103002009202c00802060040102858220080206048020086800bd802008021a0b0c9fe008
  | 8, 0, 15 => 0x101202008682c00709010b818010043416802060041a0b057200080c81004010d058640080c810300200858520080c8116c18010042c008020600401240583c0080206048020092034008020606e02008682c0080203804010d05864008000116c28008682c0070001030010d08822007090103002620043416800010302401020340070c81030020d0582a008c78103002008682c008
  | 8, 1, 0 => 0x23343024010043400800010302d0100434007022bc3002008142c008020601c020086844008022d83002008583c008022d8302401004340080c810300200858004580c008021a0b0540e008000643002008580e0070901030023e004341684906004010d0580e0080c810300200b0c2c0080c81030020099c2c0080206002480d05822008000480818010682c1570206004015d0142c008
  | 8, 1, 1 => 0x206004010b0780045802060482d01004340080006004010b0780e007000604802008680e007628640818010042c008020600401338583c00802060480200b0c34008020600592008682c008022d830010d05822008020600401c88682c008020608c020d0582a0080c810300200868440080901030021400434168020620002008682c008000480802008682c32709010307e0100434168
  | 8, 1, 2 => 0x1030020091c2c0076a0640818010042c00802061b8240100434008000115e02240682c007090103002ca0043416802060041a0b05400438020603602008682c0080264c3002008682c008628103002008583c0080255030020d0582a00862810302401004340080c81030020085822008000480818010043422700060021a0b0440e0070211804010d058640080206002c30d05822008
  | 8, 1, 3 => 0xc86004010d0580e00802060021a0b04401958025583002008682c0082e0601402008682c008430103002008682c0080206004010d05abc008000103002008683e0070206004010b0782200802008021a0b0c800438020608c0200868440080255004010d0586400809010300200920341680c81030d5010042c0080031430c4008682c00702060d802008682c0086281030010d05822008
  | 8, 1, 4 => 0x20633002008682c0080001030a1010682c00709010300200b0c341680901030020099c34168cb8103002008682c0080206004015d0583c00802060480200ae83400802061aa010d0582200802060040102858006580c8115e18010042c0080206004010d089d80080255030020086844008200103002008cc2c008090116c180100434168020600401cb0682c00802061aa240100434008
  | 8, 1, 5 => 0x22bc30010d0582200802060041a0b0540e00809314081801004341685d81004010d058640080c8103009010042c008020600401cd8682c0080c008021a0b01f3400802060041a0b05464008022bc3002008583c008022bc3024010043400802008021a0b0c8016b800010300200868ec0070206002ba0d05822008cc8103002008682c0085d81030020d0582a008000483002008682c077
  | 8, 1, 6 => 0x901030d501004341680206004010d088640080206004010d059a20080c008021a0b01c00438aa06004010d0580e0087201004010d058640085d810300200868440087a0640818010042c008200103002008142c008090103002008682c11802008021a0b0c80e008000103002158682c007000103002758682c007020600401238682c008026703002008682c0080c11804010d0580e008
  | 8, 1, 7 => 0x267c3002008682c00802060047c0d0582a008090115e18010043416800010307e338682c007020622e02008682c0080001030a401004340075d8103030008682c0080200988010d05864008026783002008682c0080217030020d0582a0080c810300200858006580001030023e0682c65709010300200ae8341680206004010d0880e00802060059d008682c0080206004c40d0582a008
  | 8, 1, 8 => 0x22bc3049008682c0085d86004010d0580e008000103081010043400702060021a0b04400658090103002008142c00802008f8010d058640080206004c4008684400802060021a0b04714008000640809010042c0070006004010b01d0a0070206004280d0582a00800010041a0b0546400702060fc020d0582a0080206004010b0780065802060480200868006580217004010d05864008
  | 8, 1, 9 => 0x2008021a0b3f06400802060047c00868440080001030ce010042c0070206102240100434008d08103002008682c0080001030020086906007200640818010042c0080001030020d0882a0070c008021a0b01f40008021703002008682c43802060041a0b0540091802170300200868440080c008021a0b0c80e0080003c0818010042c0070200850010d05864008021f804010d05864008
  | 8, 1, 10 => 0xc8103002898042c008200103002008583c0080206004010d05b20008200103024010043400802060480200869060080206004010d088ac008020620c02008682c008021703002008f02c008020616202008682c00802060042800868440080001004010d08864007020600401d18682c0088a8103024010043400802060fc02008684400802008021a0b0c80091802060041a0b05744008
  | 8, 1, 11 => 0x2e06004010d0580e008490103002008142c008a68103002008682c0080001030020085926007002483002008682c9170c8101202008682c0080206048028980434008022bc3002009e02c008000103049008682c007021703036008682c008022d830020d0582a0086281030022d0682c008020617002008682c0080226c3002008682c0080200802480d058640082001030010d05822008
  | 8, 1, 12 => 0x20619c02008682c00800008021a0b0c80e0070c1f804010d0580e008020600401d28682c0080200802c30d058640080200802670d058640080c008f8010d0580e00802060041a0b0540045802060040124068440080206226010d05822008020600401028582a00800060041a0b0540e007022d804010d0586400802060021a0b04748008090640818010042c0080206004c30d0582a008
  | 8, 1, 13 => 0x9100081801004341686281004010d0586400802060041a0b0574e00800010300102858220070901030010d058220080c8103002320042c0080256c30020086844008022d830020086844008020600401d306844008000103024010040a007090103002008583c00802008021a0b0c800458090103024010043400800010b802008682c4370c00850010d0580e0086281030020d0582a008
  | 8, 1, 14 => 0xc00802480d0580e0080901030028980434168000103002008692e007020635602008682c008000113602008682c007628103002008684400802061aa020d0582a00802008021a0b04464008000601402008682c007020635402008682c0080006004010d0880e0070206005a9008682c0080206004016186844008026a03002008682c008020600401338684400802060041a0b05422008
  | 8, 1, 15 => 0x2061aa020086844008490103002008583c008000480818010040a16749010302401004340085b06004010d0580e008022bc30020d0582a008026b83002008682c0080200802ba0d058640080c8103002008582a0080206004010d08822008d68103002008682c008d60103002008682c0080ca480818010042c0080235404010d058640080206004010d08872008020601c02008142c008
  | 8, 2, 0 => 0xc008021a0b01c004580001030020d14c2a0074901030010d0582200800010300200868680070206005500086844008968103002008682c0085d81030023e0682c0080206004010d0883e0080206004010b0782a008020604802008682a0080c00802c30d0580e008022bc04010d05864008023843002008682c0080c00802670d0580e0080006408181200802007720103002008682c008
  | 8, 2, 1 => 0x64081800858220075d810307e010682c0080001030022d0682c0070206004015d06844008
  | 9, 0, 0 => 0x628103002008682c0080206004010d058004580006004010d0580e007020600401618682c008020600401338682c008022d83002008682c008020600401240682c00800010300200868440070206004010d05800918020600428008682c0080001004010d0586400702060fc02008682c00802060047c008682c0080001030020d0582a007021703002008682c0080206004c4008682c008
  | 9, 0, 1 => 0x20601c02008682c0080001030010d05822007000103002008583c00700010302401004340070206004010d0582a008000640818010042c007490103002008682c008000103002008142c007090103002008682c008020600513008682c008200103002008682c0080206004010d05800658022bc3002008682c0080206004015d0682c00802061aa02008682c0080206004010d05822008
  | 9, 0, 2 => 0x206004010d0580e0080206004010d058640085d8103002008682c0080206004010d05800438025503002008682c008020608c02008682c00800048081801004341670c8103002008682c008
  | 10, 0, 0 => 0x103002008682c007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffffffffffc0000000000fffffff000000000000e700000000000000000000000038f8000000003f3ec000000000003ffffffffff0000000000000000000e7000000003f3880fc00ffc00000003fffc00fffc03f03f0003ff03f003fc03f0fc03f3fffffffffffc00000000000000000
  | 0, 1 => 0x3ffffffffff03f3ec000000000003fffc0000000000000fc7fffc73fffffc03fc9f03fc6c0ffffffffffc0003fffffffc0c13f03f0003ff000003fc0360fc0393f00000000003fffc000000000000000000000003fffc00000003f3ec003800038c000003fc0360fc0393f
  | 0, 2 => 0xffff00000000e70000000ffff980e38ce338cc80e7333336ae38b9b2fc0fffc00fc0ffc03fc0f03fc0c0000000000000e73ffff6a0000000000000000038ff000000003f3ec000000000003fffffffffffffffff03ff003fffffffc0003ff0003fc0000000000000e700000000000000
  | 0, 3 => 0x3f0003ff000003300360e003932ffff03c0f0c707c3c3c73fc0c1030000fc3f0f38f83c3c38c03f3efc03800038c000003fc0360fc0393ffc00ffc00000003fffc00fffc03f0000fc3f0f38f83c3c38c03f3efc0000fc3f0f3ffffffffff03f3efcffff0000003fffc000000fffffc0
  | 0, 4 => 0xffffffc00000e73333000e38b9b20000fc3f0f3ffffc3c38c03f3efc000000380038f83c0030003f3efcff8cfff8cc80e73ffff6affff9bfff8cfff8cc80e7333336ae38b9b2ffffffffffc0e7333336ae38b9b203f0003ff000003300360fc03f3f0000fc3f0f38003c003800003e3c
  | 0, 5 => 0xfc3f0f00003c00300000383cfc00ffc0000000000000003f0000ff8c00000000e70000000ffff98003ff003fffc0003fffc000003fc003f00000003f003fc0000fc03f3f00000000003fffc00000003f3ec0ffff03c0f0c0000000000fc0c103fc0000000000000000000fffc000
  | 0, 6 => 0xffff0000003fffc0000000000000fc00ffc00000000000000fffc000fc00ffc00000003333000fffc032ffff00000000e70000000e38b980000000000038f83c3c38c03f3ec00000ffffffc0003ffffff000003fe38ce338cc80e7333336ae38b9b2000000000000003fffc00fc0003f
  | 0, 7 => 0xff8cfff8cc80e70000000ffff9800000fc3f0f00e03c3c30803f38bce38cff3fcf80e7333336ae38b9b20000fc3f0f38f8000000003f3ec000000000003fffc00000003f3ec0000000000000e700000000383880fc00ffc00000003333000e388032e38cff38cc80e73ffff6ae3fb9be
  | 0, 8 => 0xfffffff8f83ffffff03f3effffffffffffc0003fffc00fffc03ffc00ffc000000000000000000000ffffffffffc0e70000000ffff980ffff000000000000000000000000ffff00000000003ffffff000003f03f0003ff03f000000000fc03f00ffff0000003fffffffffffffffc0
  | 0, 9 => 0xff8ce338cc80e7333336affff9b2fc00ffc00000003fffc0003f003c0000fc3f0f00000000000000000003800038c000003fc0360fc0393f000000000000e7000000003f3880ffffe338cc80e7333336ae38b9b2fc0000000000003fc0000fffc03f03f00000003f000000000fc03f00
  | 0, 10 => 0xfc3f0f00e73ffff6a03f38bc00000000003f18ccccc951c7464d00000000003ffffffffff0000000ffffe3f8fcc0e7333336aff8f9b3ff8ffff8cfc0fff33ff6fe3ff9f20000fc000000003fffc00fff003ffc0fffc00fff003fc03f003fc0c00000ffffffff18fffffff000067f
  | 0, 11 => 0xe38ce338cc80e73ff336aff8b9bfffff0000003ffffffffff0000000000f00000fc0ffffc000ffc000ffffffffffffffffc000000fffffc0000000000000003fffc00000000000000000003f003fc03f0fc0003fff8c00000038ff0000000fffffc00000fc3f0f00003c3c00003f003c
  | 0, 12 => 0x3fc0000fc0003f0000fc3f0f3f003fc03f00003e3c03f0003ff00000000000000000000000fc000000003fffc0003f003cfc00ffff0f00000000000000000003f0003ff03fffffc03f0fff3fff00000000003f0000000000003e000000fc000038f83c3c00003f3efc
  | 0, 13 => 0xffffffffffc0003fffffffffffff0000fc3f0f00003fffc0003f003cffffffffffc0000000000fc0c13ffff00000003f000000000fffff00000000000000e0000000003f388003800038c000003300360fc0393fe38ce338cc80e7333336ae3fb9b200000000003f003fffff00000000
  | 0, 14 => 0xffffffffffc0e73ffffffff8f9bfe38cffffffc0e73ffffffe38b9bf03f0003ff03f003fc03f00003e3c03f0ffc00fff00003fc0ffc03f000000ffffffffffc000000000003f0380003ff000003fc03f0fc0393f0000fc3f0f00e7333336a03838b003800038c000003fc0360fc0393f
  | 0, 15 => 0x3f0003ff03f0000000000003e00fff0fffff03f003fffff0fffff3f000000000038f83c3c38c0000000ffffffffffff003fc03f0fc03f3ffc00ffc0003fffffffc00ffffeff00000000000000000000003f00000000fc380c38f83c3c30803f3efc0000003f0038f83c0038003f3efc
  | 1, 0 => 0xfc3f0f38e03c303880383ebc00000000003fffffffffffc0003f0000fc3f0f0000000000003f3efc00000000003f003fc03f0000000000730007337f18c0000950000640fc00ffc0003fffc0003ff0003fc0ffffffffffc0e73ffff6affff9bf0000fc3f0f38ff3ffffee03f3efc
  | 1, 1 => 0xfc00ffc00000003fffc00fffc03f03f0003ff000ffc03fc0f03fc0c0000000000000e73ffff6a0000000ffff0000003f000000000fffff000000003f003f003fc03f00003e3cffffffffffffffc00000003f3ec0000000000000000000000000000003f0fc3fff000000000000000000
  | 1, 2 => 0xe3fce33ffc80e7333336ae38b9b200000000003f003fc0000fc03e3f0073ffffffff18fffffff000067f000000000000000000000fffffffffff0000000707c000000fc0c100fffffffffffffffffffff000000000000000000000000000000000000000003f003f003fc03f0fc03e3f
  | 1, 3 => 0xffffffc00000e73fffc00ffff9bffc0fffc00fffffccffc9f03fc0c0000000000000003fc0000fff003fffffffffffffffc0000000000000ffff0000003fffc000000fffffc003f0003ff03f003fc03f0fc03f3f0000fc380c00e73ffff6a03f38bcfc00003fffc00000003fffffc000
  | 1, 4 => 0xffff0f38f83ffff8c03f3eff00000000003ffffffffff000003f0000003f003fffffc03f003f3efce38ce338cc80e73ffff6ae38b9b2ff8f00000000ffc000000e3ff9c00000fc3f0f38fffc3ff8f03f3efc03f0003ff03f003fffff0fc03f3f00000000003f18c0000950000640
  | 1, 5 => 0xffff003ff03fffffc03f0fffffffffffffffffc0e7333336afffffff000000000038f8000000003f3ec00000fc3f0f00003ffffff000003cff8cfff8cc80e7333336affff9bf000000000038f8000000003f3ec0ffff0000000707c3c3c73fc0c100ff8ffff8cfc0e7333336ae3ff9f2
  | 1, 6 => 0xfc000000003fffc000000ffffec0ffffffc0003fffffffc00ffffffffc00ffc00fc0003fffc0ffffc03f0000fffffffffffffffff03f3effe38cfff8cc80e73ffff6ae38b9bf00000000003f003fffff0000000000000000003fffc000000fffffc0fff0fffff000003333360e38b932
  | 1, 7 => 0x3ff000003fc03f0000003fffffe338cc80e7333336affff9b2ff8cfff8cc800000000000000000fc00ffc0003f18ffffc95fffc67f03f0003ff03fffffffffffc03f3f00000000003f003fc03f00000000e3ffe33fffc0e7333336ae38b9b203f00000003fffc000000fc03f00
  | 1, 8 => 0xffff03c0f0ffffc000000fffffc3ffff0000f00707c3c0070fc0c103fc00ffc0003fffffffffffffc03f000000000000003fffc000000000fffffffffff8f83c3c38c03f3efcffffffffffc0e73ffff6a0000000ff8fe338cc80fff33336ae3ff9f203f0ffffffff003fffffffc03f3f
  | 1, 9 => 0xffffffffffc0003fc0360fc0393f0000fc3f0f38f83ffff8c03f3efcfffffff8ccbffffffff6afffffffffff0000003fffffffffffc0c100ffffffffffc0e73ff336aff8b9bf00000000003ffff33336a000000003ff003fffff003fc03f0fc03f3ffc0fffc00fc0ffc00000003fc0c0
  | 1, 10 => 0x730007337f18ccccc951c7464d0380fc38cc00e03ffc368fff39bffc00ffff0f38f83ffff8cffffefffc00ffff0f3ffffffffffffffeff03ff003fffc0e7000036a0003980ff8cfff8cc80e73ffff6affff9bf00000000003fffc0003ff0003fc0ffff03c0f0c70003c0070fc00103
  | 1, 11 => 0xfc0fffc00fc0ffc03fc0f03fc0c0e38ce338cc80e7333336ae38b9b2ffffffffffc0000000000fffffc0ff8cffffcfb8ff3ffffeefffffff03ff003ff03fffc0003f00003fc000001cc7337f18ccccc951c7464dff8cffffffc0e73ffffffffff9bf0000fc3f0f38f83ffffff03f3eff
  | 1, 12 => 0xfffffff8f83c3c38c03f3efc0000ffffffc0003ffffff000003f03f3003ff37f18ffc03f5fc03f7f0000fffffffffffffffff000003f000000000000003ffffff00000000000ffff0ff8f83c3ff8f03f3efcffff003ff03fffc000000fffffc0ffff00000000000000000fc0c100
  | 1, 13 => 0xe38cfff8cfc0e7333ff6fe38b9b2fff00000003ff80000000fffffc0ffff03c0000707c3c3c00fc0c103000000000000e7333336a000000003f0003ff03f003fc03f0fc03f3f00731cc7337f18ccccc95000064dffff0000003fffc000000fc03f0003ff003fffffffc0003ff0003fc0
  | 1, 14 => 0xffff00000000e7333336ae38b98003800038c03fffffffffffc0393ffff0fffff000003ffff60ffff93ffffffc3f0f3ffffffffffffffffc0000fc3f0f38ff3f3f3ee03f3efcffff0000003fffc00000003f3ec00000fc3fff38f83ffc3fc03f3effff8ffff8cfc0e7333336ae38b9b2
  | 1, 15 => 0xffc00000003fffc00000003fff8c00000000e73ffff6affff980e38ce338cc80fff33ff6fe38b9b2ffffffffffc0003ffffff000003f0000ffffffc0003ffffff000003fffff0038c03fffffc0360fffffff03f0fc3fff00e03330368e3839b2000000000000003ffffff000003f
  | 2, 0 => 0xfc0fffc00000ffc03fc0003fc0c0ffffffffffff003fffff0fffff3fe38ce338cc80e73ffffffe38b9bf0000fc3ffff8f83c3c3ff03f3efc000000000000000000000fffffffffff0000003fffc000000fffc0000000fc3f0f3ffffc3c3ff03f3ffcfc00ffffffc0003fffffffffc03f
  | 2, 1 => 0xffff03c0f0c707c000073fc0c10303f0003ff038003f003e0e003f3effff03c0f0c00003c3c73fc0c103ffff03c0f0c707c000000fc0c100ffffffffffc0e7333336affff9b20000fc3f0f3ffffffffff03f3efc0000ffc00fc000003fc0f0000000e38ce33fffc0e733333ffe38b9b2
  | 2, 2 => 0xfc00ffc0003f003fffff0fffc03f000000000000e73ffff6affff9bfff8cfff8ccbffffffffffffff9bffffffff8cc80e73ffff6affff9bf03f0fc3fff3ff83ffc3fcfff3fff000000000000fff33ff6f0000000ffff03c0f0c00003c3c00fc0c00303ff003fffff003fc03f0fc03fff
  | 2, 3 => 0xfffffc3f0f00e73030308e38b9b0fc000000003fffc000000fffc000e38fe338cfc0fff33336fe38b9f203f0003fffff003fc03fffc03f3fff8c00000000e70000000e38b980fffffffffffffffffffffe38b9b203f00038c03f003fc0360fc03f3ffc0fffc00fc0003fffc00fffc03f
  | 2, 4 => 0x3f0003ff000e7333336ae003932ffffffffffc0e73ffffffe38b9bf0000fc3f0f3ff83ffc3fc03f3efc03f00000003fffc000000fff3fc0fc0fffc00fc000000000003fc0c0fc00ffc00000e7333336ae388032fc00ffc00000003fffffffffc03ffc00ffc00000ffc03fc0f03fc000
  | 2, 5 => 0xffffffff18fffffff1c7467fffff00000000e70000000fffffc0fffffffffffffffffffff03f3efc03f0003ff03fffc0003ff0003f000380003ff000003fc03f0e00393fffffe338cc80e7333336affffff2e38cffffffc0e7333336ae38b9b200730000003f18c0000000000640
  | 2, 6 => 0x3ff83fc03f003f3ec0e38ce338cc80e73ffffffe38b9b203f0003ff03f003fffffffc03f3f0000fc3f0f3ffffc3c3ff03f3efcff8c0038c000e73fc0360ffff9bf0380fc3fcf38f83ffc3ecfff3ffffc0fffc00fc0ffc00000f03fc0c0e38ce33ffc80e73ff33fae38b9bf
  | 2, 7 => 0x380003fc038003fc03e0fc03f3fffffffffffc0e73ffff6ae38b9b20000fc00003fffffffc0003f3efce3fce33ffc80e7333336aff8bfbf000000000000e73ffffff0000000ff8cfff8cc80e7333ff6ae3ff9b20000003fffc00000003ff0000000ff8cfff8cc80003fc0360fc0393f
  | 2, 8 => 0xffffffffffc0e7333336ae38b9b2000f00000fc0ffc00000f00000c00000fc3f0f3fffc00000003f3ec003800038c03f003fc03f0fc0393ffc00ffc00000003fffffffffc03ffc0cffc00c80e7003fc0a03fc0800000fc3f0f38fffc3ff8f03ffefce38ce338cc80e73ffff6affff9bf
  | 2, 9 => 0xfc3f0f38f8303030803f3ef0fffcfffffc80e73ffff6affff9bf03f0fc3fff3fffffffffffff3fffffffffffffff18c000095000064003f0003ff03f003300360fc03f3200000000003f18c0000001c74640e38cffffffc0e7333336ae38b9bfff8cfff8cc80e73ffff6a0000000
  | 2, 10 => 0x3ff8000000003f3ec0ffffffc0003fffc000000fffffc0000000000000ffc03fc0f03fc0c0fffffc3f0f3ffffc3c38cffffffcfc00ffc00000e73ffff6afffc03f03ff003fffffffc0000000003fc00000fffffff8f83c3c38c03f3effffffffffffffe73ff33faff8bfbf
  | 2, 11 => 0xe38ce338cc80fff33ff6fe3ff9f203ff003fffc00000000000003fc0ff8fe3f8ccc0e7f333f6be38f9b2ffff003ff000e73300360e38b9b2fffffffffffffff33336affffff2000000000038f8000000003f3ec0e38ce338cc80e7333336afffffff03f0003ff03f003fffffffc03f3f
  | 2, 12 => 0x38f8000000003f3ec0fc0fffc00fc0003fffc00fffc0ff000000000038f83fffc0003f3ec003800038c000e73ffff6afc0393ffffcfffffcbfe73fffffafffffbfffff03c0f0c007c003c03fc0c103ffff03c0f0c707c3c3c73fc0c103ff8cfc380c00e73c3c308ffff9bc
  | 2, 13 => 0xffff00000038f8000000003f3ec00000fc3f0f38f83ffc38cfff3eff000003c0f0c00003c3c7300000030000fc3f0f38f83ffffff03f3efc0000ffffffc00000000000000000e38ce3f8fcc0e733f3f7be38b9b30000ffffffc0000000000000003fe3ffe33fffc0e7333336ae38bff2
  | 2, 14 => 0xfc00fc3f0f38f83c3c38cffffefcfffffc3f0f38f83c3c38c03f3efc03f00000003ff80000000fff3fc0ffff0000003fffffc0000fffffff00000000003ffffffffff0000000fc000000003fffffffffffffc000ffffffff0f3ffffffff8cffffffffff0ffffff3ff83fffffcfffffff
  | 2, 15 => 0xfff0003ff03f003fc03f0fffff3fffff0000003f000000000fc03f00ffff00000000000000000fffc000fff0fffff03fffffffffffffff3ffff0fffff000003fffc00fffc03fffff0000003fffffffc00fffffc0ffff00000000000000000fffffc000000000003f003fc03f0fc03f3f
  | 3, 0 => 0xffffffc00000003fffc00fffc03ffc0f03c000c007c003c03000c00000000000000707c3c3c73fc0c10300000000003fffc0003ff0000000ffffffffffc0000000000fffc000ffffffffffc0003fffc000000000ffffffffffffffffffffffc03f3fffffffffffffffffffffffffc03f
  | 3, 1 => 0xfc00ffc0003ffffffffff000000003ff0000f0c707c000073000010003f0fc3f0f3ff83c3c38cfff3ffcfffffc3fff3ffffffc3fcffffffffc0fffc00fc0000000000000000003ff0000003fffc0000000003fc0ffffffffffc00000000000000000ffff0000003fffffc03f0fffffc0
  | 3, 2 => 0xffffffc0003ffffffffffffffffffc00ffff0f38f83c3c38c03f3efc03ff003fffc00000000000000000000000000000003fffc00fffc03ffffffffffffffffc3c38cffffffcfffffffffffff83ffc3fcfff3fffffffffffffff000000000fc03f00fc0f00000000ffc00000003fc0c0
  | 3, 3 => 0xffffffffffffffffc03f0ffffffffc00ffc0003fffffffc00fffc03ffff0fffff03f003fc03f0fc03f3ffffffffff03fffffffff0fffffff03f0fc3fff38f83c3c38c03f3efc03f0003ff000000000000fc03f3f03f00000003fffffffffffc03f00fffffffffff8f83ffff8cffffeff
  | 3, 4 => 0xfc00ffc0000000003fc0003fc000fffffffffff8ff3f3f3eee3fbffeffffffffffc0003fc0000fc0003f03f0003ff03f0000003f00003f00ffffffffffff003fc03f00000000000000000000ffc03fc0f0000000ffffffffffffffffffffffffffc0fc00ffc00000000000000fffc03f
  | 3, 5 => 0xffffffffffffffffffc00fffffff03f0003ff03ffffffffff0000000ffff003ff03ffffffffffffffffffff0ffc0003f003fffc00fffff3ffc0000000038f80000000ffffec0ffff003ff03f003fc03f0fc03f3f03f0003ff03fffffc03f0fc03f3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db56d5b5500000000000b6d2eff924a92a4aafffffffffff492d100249548120538f8141410027f3ed4924a92a4aafffffffffff492d100b6df4812053fffd5555206ffffd4fd20ffc950124a7fffc00fffca3f4bf0257ff03f213fc03f0fc93f3fffffffffffe494aaaaadf92424eb
  | 0, 1 => 0xb6dfdab6affffffffffff6ffffd4924a0000003fffd555520492d100b45fda862fe4dec03fc9f036c4c04920b7edfac0002aaaadf900002b4bf0257ff03f213fc03f0fc93f3f924a92a4aafffffffffff492d100b6df4812053fffd5555206ffffd44ba02579d01b213fc0360fc93b3f
  | 0, 2 => 0xffff4812053fffd555520fffffd4e38ce338cc89e7333336ae38b9b2b40fda800fc0dec03fc0f036c0c0924a92a4aafffffffffff492d100b69d4812053bff55555206ffffd400000000001b6b55555206dbdb1402df0036afedb580003ff00035c092080000001bef5555520492d100
  | 0, 3 => 0x4bf0257ff02d213b803f0f083d3bdb6a03c0f0c707c3c3c73d80c103b6dffebfaffcfcbebebdf27f3efcdba8b7f9d89ba53feab6afc93b3fff6affedfaf6deffffedffffca3f2495fc3f0f38f83c3c38c27f3efcb6dffebfaffffffffffff6fffffcffff4812053fffd555520fffffd4
  | 0, 4 => 0xffffffdb552df7bbbb920f3cbdfbb6dffc3f0f3ffffd7d7ac6fffffc24956c3b0538f83c1430027f3efcffacfff9dc9bef7ffff6affffbbfffacfff9dc89e73bbbb6af3cb9bbffffffffffedf7bbbbbfff3cbdfb4bb0257bd009213300360f493f3f2495fc3f0f38b03c2838c26d3efc
  | 0, 5 => 0x2495fc3f0f38b03c2838c26d3efcfd20ffc950124a7fffc00fffca3fffac4810041bef5555520ffffb949095929205124a7fffc00492e4c04bf0255b503f213fc0120fc93f3fb6dfdab6affffffffffff6ffffd44920014050000000000009000003fd20480000124a5555400fffca14
  | 0, 6 => 0xffff4812053fffd555520db6f5c0fd20ffc950124a7fffc00fffca3ffd20ffc950124a7fffc00fffca3fffff4812052df79111120f3cbdd02495d8360f38f83c3c38c27f3ed40000b7edfac0002aaaadf000002bf7dfeb3acdadf7b33336ae3cbdf2d920b7c950124a7fffc00fdbca3f
  | 0, 7 => 0xffacfff9dc9bef7ffff6affffbbf2495fc3f0f38f83c3c38c27f3efcf7dfffbfefedf7bbbbbffe3cbdfa2495fc3f0f38f83c3c38c27f3efc24954812053bfb55555206ffffd4b6df4812052df7911112063cbdd0fd20ffc95000423bbb800f3c883bf78cffb9cc9bef7ffff6aefffbbe
  | 0, 8 => 0x2495fffffff8f83ebebdf27f3efffffffffffff6deffffedffffeefffd20ffc95000002aaa800924002bffffffffffffffffffffffffffffffff4812052494800000092424c0ffff4812052494800000092424c04bf0257ff03f213fc03f0fc93f3fffffdab6afffffffffffffffffd4
  | 0, 9 => 0xffaceb38cc9bef777776affffbb6fd20ffc950124a7fffc00fffca3fb6dffebfafe494aaaaadf02424e84be0257df03f213fc03f0fc93b3fb68c4810041bef55555206fffb94ffffeb3acdadf7b33336af3cbdf2fd206d4950124a7fd5400fffca3f4bf00012003f211540120fc93f14
  | 0, 10 => 0xb6dffebfaffffffffffff6fffffc0000000000120844444000c34204b6dfdab6affffffffffff4b6f5c0ebace378dc89e7333336af38b9b3f78ffbb8cfc9fff33ff6fe3ef9f2fd20ffc950124a7fffc00fffca3f26454824a53f213fc03f04a411c00000b7edfac0002aaaadf000002b
  | 0, 11 => 0xebace779dc9be73ff336aff9bbbfffffdab6affffffffffffdb6f5c0492f25495fd294bfc000ffc90affffffffffffffffffffffffffffff924a92a4aaf6deffffedf492c0004b60256df03f213fc03f0fc91b3fffbd4812053bff5555520fffffd42495fc3f0f30d83c3c28c27f2efc
  | 0, 12 => 0x492025495012003fc0000fc90a3fb6dffebfafffb5bfeabff6ed3ffc4bf0257ff024002a802d0900242bb400fe8900124a7fffc006ffca3cffffffffffe494aaaaadf92424ebffff6d7ff53fffffd57f0fffffff02d00012003f2115401206c93f142495fc1b0538f83c3c10027f3efc
  | 0, 13 => 0x6db56d5b5500000000000b6d2effb6dffebfaff6deffffedf6ffeefc492025495000000000000900002bfff04812003f6b5555520fffff14249548120538f8141410027f3ed44ba02579d009213300360f493b3ff78ceb38cc9bef777776aefffbb6924a92a4aafffffffffff492d100
  | 0, 14 => 0xebacf7fdfec9e73bbbbfff38b9bbe38cf7fdfec9e73bbbbffe38b9bb4bf0257ff03f213fc03f0fc93f3f4bf092920aff21156a92ffc93f14924a2549503fffd555520492d12b4ba0257df01b213fc03f0fc93b3fb6dffebfafedf7bbbbbff63cbdf8dbeab7fdfaffb5bfeabfffc93b3f
  | 0, 15 => 0x4bf0257ff03f213fc03f0fc93f3ffff0fffff03f6b7fffff0fffff3f924a92a4aafcfcbebebdf0121000ffffffffffffb5bfeabfffed3fffffffffdb553fffffffd20fffffffb400480000124a55554006ffca142495fc3b0d38f83c3c30827f3efc24956c3f0538f83c1438027f3efc
  | 1, 0 => 0x2495fc3f0f38f03c3838c27d3efcdb6ab7edfaffffffffffffdbdb3f24956c1b050000000000026d2efc924a92a4aaffb5bfeabff48011000053000623641080000950000440fd20ffc95009212aaa920924112bffffffffffffffffffffffffffffb69dfebf8fbbff7ffffee6fffffc
  | 1, 1 => 0xffffffdb5536deffffc00fffeeff4bf0257ff0244a6a956d0912e42b920892a0889bef7ffff6a492d100ffff4812053fffd555520fffffd402d0243fa03f213fc03f06c93f3cffffffffffffffffffffffffffffb6df4812052494800000002424c0ffffffffffe494aaaaadf92424eb
  | 1, 2 => 0xebfce77ffcade73bb33faf38bdbb4bf0255b503f213fc0120fc93f3f0053b7effbe410aaaaadf000046b924a92a4aae494aaaaadf2490a14db6a0000000707c141420d80c100fffffffffffffffffffffdb6f5eb924a92a4aae494aaaaadf00000004bf0257ff03f213fc03f0fc93f3f
  | 1, 3 => 0xffffffdb553fffffffd20fffffffb44fda842ff6deccffc9f0b6c0c0fd206d4950124a7fd5400fffca3ffffffffffffffffffffffdb6f5ebffffdab6afffffffffffffffffd4ffff6d7ff53fb5bfc03f0fed3fffb68cfeb98c9bef7ffff6a6fffbbcfd204824aad24a55556dffffca14
  | 1, 4 => 0x2495ffff5f38f83ebeb8c27f3eff924a92a4aafffffffffff492d100b6df6c3fa53fffffd57f06fffffcf38cf3b8cc9bef7ffff6aebaf9b2f78f48100509ffd115520e3ef9d0b49ffebf0ff8fefc3ff8f27ffefcdbf0b7fff03f6b7fffff0fdbff3f0000000000000000000000000000
  | 1, 5 => 0xffff6d7ff53fffffd57f0fffffffefbdef7bdd89e7333336af7dbfffb6df4812053cfc941410027f3ed40000b6adaac0002aaaadf0000028efacef79dc89e7333336af7dbbbf2495d8360f38f83c3c38c27f3ed4db6a0280a0c707c3c3c73d80c100e78deb38cd89e7333336ae3cb9f2
  | 1, 6 => 0xffff4812053fffd555520fffffd4ffffffdb553fffffffd20ffffffffd20ffc95ad24a7fffc0ffffca3fb6dffffffffffffffffff6ffffffe38cf7f9dc89e73bbbb6ae38b9bb924092a4a03f6b7fffff0492d10000000000001b6b55555206dbdb14fff0fffff02d633bbbbf0f3cbd3b
  | 1, 7 => 0x256df000002a802d0000002bffffeb3acdbffff77776affffff6ffacfff9dc80842aaaa4a92420abfd20ffc950124a7fffc00fffca3fdbfab7fffaffffffffffffdbff3f02400024a03f213fc03f04801100e3dfe33eefedf7b3333ffe38bdf2dbfa0012003fffd555520fdbff14
  | 1, 8 => 0xffff4952553fffd555520fffffd7db6a0140f00707c3c1470d80c103ff6affedfaffffffffffffffdb3f9000928000124a7fffc00492c000fffffffffffcfcbebebdfb7f3efffffffffffffffffffffffdb6f5ebf78feb38cd89fff33776ae3ef9f24bf0b7fffaff213feabfffc93f3f
  | 1, 9 => 0xffffffffffffb5bfeabfffed3fffb495febf0f3afa7ffff8c6fffefcfffffffbddbffffffff6afffffffdb6a92a4aafffffffffffd92d100fffffffffffff7bffbbffffdbfff924a92a4aafffffffffff492d1004bff257fffffb5bfc03fffc93fffb40fda800fc0dec03fc0f036c0c0
  | 1, 10 => 0x530006237618c4444950c346446fa4fd79dc1be93ffc368fff3bbffdb5ffff5f3afa7ffff8cffffeffffffffffffffffffffffffffffff02df0036afedb580003ff00035c0ffeefffdfefffffffffffffffbbf0000000000092100001200001100db6a03c0f0c70583c2873d800103
  | 1, 11 => 0x2405480005004a4015400036c0c0f3cef3bceeedf7bbbbbffe38b9b26db56d5b5500000000000b6d2effffbdffffdfbbff7ffffeefffffff02df0036a52db580003f000035c0000014c53252084cccc950c3420dffacfffdfedbef7ffffffffffbbf2495fc3f0f38f83c3c38c27f3efc
  | 1, 12 => 0x2495fffffff8f83ebebdf27f3eff000025495000000000000000002b4bf3257ff37f31bfc03f5fc93f7f924ab7edfafffffffffff492d12b000092a4aac0002aaaadf00000002495febf0ff8f83c3eb8f27f3efcffff6d7ff53fffffd57f0fffffff4920000000000000000009000000
  | 1, 13 => 0xe38cf3b8cec9e7333bb6fe38b9b2fff54812053ffb5555520fffffd4db6a03c0500707c3c3c20d80c103924a92a4aaedf7bbbbbff4109100dbfab7fffaffb5bfeabfffc93f3f005314c733641088888950000449ffff4812053fffd555520fffffd400950012050921000012000035c0
  | 1, 14 => 0xffffdab6afedf7bbbbbfff3cbdd0dbeab7fdfaffffffffffffdbfb3ffff0fffff03f6b7fffff0fffff3ffffffebfaffffffffffffffffffcb6dffebfaffdffbfbfbff67fbffcffff4812053fffd555520fffffd42495fd7fff38f83ebc3dc27f3efff78ffbb8cfc9f7b33bb6fe3cb9f2
  | 1, 15 => 0xb7c95000002aaa800000002bffacdab08c9bef7ffff6affffb94f38ef3b8cec9fff33ff6fe3af9b2ffffffffffe494aaaaadf92424eb924ab7edfae494aaaaadf000002bffff6d7bd53fffffd5760fffffff6ff5fd7fff2df13bb83fcf3c3dfb0000000000000000000000000000
  | 2, 0 => 0xb40fda800500dec03fc00036c0c0ffffffffffffffffffffffffffffe38ce338cc89e7333336ae38b9b22495fc3faff8f83c3c3df27f3efc0000000000000000000002490a14ffff4812053fffd555520fffffd42495fc3f0f39f93c3c3ac27f3ffcfd20ffedfad24a7fffedffffca3f
  | 2, 1 => 0x4b6a0140f0c505800007390001034bf0257ff03d213f803f0f493f3f492003c0f0c00002828539000003db6a03c0f0c707c3c3c73d80c103ffffffffffffffffffffffffffff2495fc3f0f3bfb7d7d7ac6fffffc000092800ac000002a80f0000000e38ce33ceec9e733333ffe38b9b2
  | 2, 2 => 0xff60ffedf03f6b7fffff0fffdb3f00000000001b6b55555206dbdb14ffeefffdfefffffffffffffffbbffffffffbddbffffffff6afffffff6ff5fd7fff3ff93ffc3fcfff3fff920a92a08ac9fff33ff6f412d100db6a03c0f0c606c3c3c53d80c0034bf5257ff53f213fc03f0fc93fff
  | 2, 3 => 0xfffffc3f0f2df7b9393acf3cbdf8ff6a4800003fffd555520fffdb14e38fe338cfc9f7b33336fe38b9f24bf0257ffaff213fc03fffc93f3fffac48100409e71111120f3cb990ffffffffffffffffffffffbefdfb4bf0257bd03f213fc0360fc93f3ffd2fffc95fd2deffffc0ffffcaff
  | 2, 4 => 0xdbfab7fffaedf7bbbbbfff18bd3bffffffffffedf7bbbbbfff3cbdfb26d5fc3faf3ff93ffc3fc6ff3ffcffff4812053fffd555520fffffd424054800050000000000002400c0ff6affedfaedf7bbbbbfff3c993bfd20ffedfad24a7fffedffffca3fb40ada800ac0dec03fc0f036c000
  | 2, 5 => 0xb7edfad2086eeeedf0c3422fefbd48120509e71111120f7dbfd4ffffffffffffffffffffffffffff02da0036aaedb580003ff00035004380257df009213b803f0e08393befbdeb3acd89e7333336af7dbff6e38cf7fdfec9e73bbbbffe38b9bb0053000201241080000000000440
  | 2, 6 => 0x26d54836a53ff93fd43f06ff3fd4e38cf3bceec9e73bbbbffe38b9b24bf0b7fffaff213feabfffc93f3f26dffc3faffdfdbc3c3ff27f3ffcffac6d79d41bef7fd5760ffffbbf6fb5fd7fdf3bf93ffc3ecfff3fff240f48000fc094800000f02400c0e38ce77dfc89e73bb33fae38b9bb
  | 2, 7 => 0x4bb0257fd03b213fc03e0fc93f3fffffffffffffffffffffffbefdfbb6dffe9b053fffffffd206fffffcebbce77bdc89e7333336af79bfbf820892a4aac9e73bbbbff4109100f78cfbb8cc89ef733ff6ae3ef9b200000024aac00000002df0000000ffacfff9dc9ba53feab6afed3bbf
  | 2, 8 => 0xefbdef7bdd89e7333336af3cbdfb000f00000fc094800000f00000c0b6dffebfaffffffffffff6fffffc4be0257df03f213fc03f0fc93b3ffd20ffc950124a7fffc00fffca3fb40cda800c80ce403fc0a036c0802495fc3f0f38fa7c3d78c27ffefce38ce338cc9bef777776aefbfbb6
  | 2, 9 => 0x2495fc3f0f38f83c3c38c27f3efcfffcfffffcbfef7fffffafffffbfffffffffffffffffffffffffffffffffffffffe494aaaaadf92424eb4bf0257ff03f213fc03f0fc93f3f0000000000120844444000c34204e38ce779dc89e7333336ae38b9bbffacfff9dc9bef7ffff6adb6f1ab
  | 2, 10 => 0x26d54812053ff915541206ff3fd4ffffffdb553fffffffd20fffffff0000000000004a4015400012c000fffffc3f0f3ffffd7d7acffffffcff6affedfaffffffffffffffdb3f02df0036afedb580003ff00035c02495fd7f5f38f83c3c38c27f3efffffffffffffff7bffbbffffdbfff
  | 2, 11 => 0xe38ce338cc89ef733776ae3af9b200950012050000000000000024c0f38ee3b8ccc9e7f333f6be38f9b2ffff6d7ff52df7bb913f0f3cbdfbffffffffffffffffffffffffffffb4954812053afa55555006fffed4e38ce338cc89e7333336ae79bbb64bf0257ff03f213fc03f0fc93f3f
  | 2, 12 => 0xb6dfdab6affcfcbebebdf27f3ed4fd25ffc955124a7fffc00fffcaffb495da92053afa7fffd006fffed4dba8b7f9d89bef7ffff6afdbfb3ffffcfffffcbfef7fffffafffffbfd92a03c050c006c003c03900c003492001405003034141420d80c103ffacfc390c1bef7d7d728ffffbbc
  | 2, 13 => 0xffff4812053cfc9414100b7f3ed46db5fd7f5f3af83ffc38cfff3eff000003c0f0c000028285300000032495febfaff8f83ebebdf27f3efc0000b7edfac0002aaaadf000002be38ce3f8fcc9e733b3b7be38b9b3000025495000000000000000002be39de33acd89e7333336ae38bdf2
  | 2, 14 => 0xfdb5fc3f0f3afa7d7d78cffffefcfffffc3f0f3cfcbc3c38cb7f3efc6ff54812053ff91554120fff3fd4ffff6d5b553fffffd5520fffffff00000000001b6b5555520492d100ff6adaa4aaffffffffffffffdb14ffffffff5f3ffffffffacffffffffff5ffffff3ffb7fffffcfffffff
  | 2, 15 => 0xfff06d7ff03f6b7fd57f0fffff3fffff4812053fb59540120fed3fd4ffff48120536ded555400fffeed4fffafffffaffffffffffffffff3ffff0fffff0364a7fffed0fffee3fffffda92053fffffffd20fffffd46db548120500000000000b6d2ed400000000001b2115401206c91b14
  | 3, 0 => 0xffffffdb5536deffffc00fffeeff900a028000c006c003c03000c000000000000003034141420480c100024a0024aaedb580003ff0001100fffffffffff6deffffedffffeefffffffffffff6deffffedfdb6e4ebffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 1 => 0xff6affedfafffffffffffdb6d12b024a0000a0c505800007300001006ff5fc3f0f3ff93d7c3acfff3ffcfffffd7fff3ffffffd7fcfffffffb40fda800fc094802a80f02400c002df0012052db5800012000035c06db56d5b550000000000092424ebffff4836a53fffffd57f0fffffd4
  | 3, 2 => 0xfffffffffffffffffffffffffffffdb5ffff5f38f83ebeb8cb7f3eff02df0036afe49480002df00024c00000000000124a55554006dbca14fffffffffffffffffffffffffffffffffffffffffdbffebfffff3fffffffffffffffb5bfeabfffed3fffb40f48000500dec015400036c0c0
  | 3, 3 => 0xffffffffffffffffffffffffffffff6affc9503fffffffd20fffdb3ffff0fffff03f213feabf0fed3f3ffffffffff53fffffffff0fffffff6ff5fd7fff3cf83ebc3dcb7f3eff49b0255b5000000000000b492e3fdbfa92b6aaffffffffffffdbff14fffffffffffefefffffdfffffeff
  | 3, 4 => 0xb400da8000004a403fc00036c000fffffffffffdffbfbfbfff7fbffffffffffffff694bfeaadffed2eff02d00036a02d2100003f00003500ffffffffffffb5bfeabffda435eb900a92800ac0dec03fc0f012c000ffffffffffffffffffffffffffff6d206d495000000000000b6d0a3f
  | 3, 5 => 0xffffffffffffffffffffffffffffdbfab7fffafffffffffffd92f52bfffffffffffffffffffffffffffffff0ffdb503f6b7fffd20fffff3ffdb54812053afa5555500ffffed4ffff6d7ff53fb5bfc03f0fed3fffdbfa257ff03fffffd57f0fdbff3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 112 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 112 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 431 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 431 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 431 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 431 then wireAt i else 0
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
  | 5 => 2
  | 6 => 162
  | 7 => 987
  | 8 => 695
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf2fe056f96d7e52c
  | 6, 0 => 0x613f39c66083d9e05def481a5dc526b45a7d9c7c58b976ee5792a59853c3fab0505ff607505971664d2a2ac84c18fe614bb8b6f6495cb7564549d736447f06c84458a0864024c561401f6a133e6892843c0e5eb43b2c7fc63ac0e4263632757f35f31bdc346ca18134480bfe34446b443416b297314c888d310abc0430d478613099d53230524a5c302bd0f72e26e0c62c21d6a92b8b42e72b4981b42b40c63d292d83752928188f2917edf7284c12b3275b250e24fb490c24330eab22d168171d64793d17821429171477081596b8071583e69a1063c2940e6d73910c9e49b80a3ba46c08a01d87083bae3405d793ab05bdb12c02f249fa02399954010ad913
  | 6, 1 => 0xbef8e420bc230078bad68965b8c391e3b7e88fb9b7c41d9eb7b4bcf4b7223e37b63b0dd8b3e27241af88469eaf39ba42ad74c293ab2b2da8aa8d7831a7e9e9ada5caf22ea5b51b63a5297a3fa43f845da36e0842a1a827b2a0fa05779e41e7729da5a1ca98e93bc6980b42eb97ae53cd94c05a21949d582d9431586593bbaf8d8fa189da8eca85008ebae8008acd47f68aa3387987a2799a8766bd138414107e83fe57ec81ce01107e397a977e06fa1a79d5752678aad96f77d4d88f76b1baf074b703aa747c505b7419b07c720702d171752295714fc0566a5e12b468cbdc39676a836c65bdc8dc64dbaaa6648bdc5f64666e4263ca26cc63479fab632470f9
  | 6, 2 => 0xff57df3bfe905024fdec135dfddeb004fd46d31cfbf42d31f8d628e7f77a6e83ed987d54ed473d71ed27fb80eb453df9e858e685e795ffdde78c6b5ce25c31b0df6e3804dcfb9e4fdc2d213ad1645ee0d0c708b2cf3c6913ce766534cd89b8b8cce92022cb97c18fc93ecc28c60e03a9c4731d75c41e0821c392d3d2c1ecfc6ec0442bcdbeff02c2
  | 7, 0 => 0x118e29a21184775f1101aadf10e7060f10d0e7411079e5791075f95e105fae6e0fd4a5750fd0eae90f0c76f70e657e930e56e7f80e3a65150dcbec5d0d69f8b30cd142340ca0f5270c7254fa0c51f0e90c33e2950c1a8ae60b9cd77b0aef37990ac65b250a91bd830a5779500a11ffa60975d7d209451ef708ff05a508cc92b4085d631f0854b334083b5b8507a8ecb8073101d6072b8fbc0703f3cf06da9beb06931115067b72fa06744c53062261d5056c0a580536ccb804f27c6e04bc78390469870f034829b802f1115b02af43b60285c8da0218019b01c0a2e701701e9d01520e140139acb001337034010131ed00fe0bba00ddacaa00babb9b00086ca6
  | 7, 1 => 0x2095c482208cfc252086e9f0205b4efb203fc949200418631f83d1e61f0aba111e7de7211e6a217b1dc012fd1d18c2e81cbc460c1caf01861cadccc41c71e4881c6434741c1b4f211bf30c731bc4a2331bbca6341b887ddb1b61e0a31b5f839e1b37b0251ae869901ad7126d1abfa9ea1aa030a61a8af6b419f69888195744361931313f18fa93691874ded0185335d2181c0ca31813dd121749637517115e6916ff47ca16658c1a166030cc165ad6cc160f47b9160187df15e7beba152a4a5f1513d52b146ac20b1455064213db80c41399e5af137d159a136dfdc7130fd46b12b0971f124f981e12373fbc12344f22122b43041217d218120d0f3e11bc74d3
  | 7, 2 => 0x338ca3333347b6d532f209ef32e4f5e4328d461d3278888632607e9c3245056c3238bb093229cf8a321e405131d426d331b8a78d3164e7e830e893b330be633530b353c13083330030166e86300dcf042f3b37e52e51cea52e17c79a2dc2b55f2d926b132d8fa4172d3c4e342cf1b2a32cbc75032c89e7172c76e7bc2c46766c2c0bc31d2ba205482b986fc92b87e9732ada229329ea602029d8b8d128ccdb7c28a985ec2891e9e2278b7ca526c7b764268b5817265d76572650a4c8261946f3260300c025b8ea7e24510b1c2431991823c3d3e6237aa77d2362218522ee67972277646121f97daf21f916af21e0260021aef5ac216f511920e5525020cc7845
  | 7, 3 => 0x43c02be143bbe51b42eea78f42aa2aba425cbab841795f66412b806d4128b85840cbc70d40b0f8cf4088dc53407c88213fd7371e3f61959f3f4384b93f0ca2f23ed3e4373ea0d5ee3e9706b43e5784fc3dfa7dc13dda4faf3cc63f523ca71c6e3c58ab683c3132a73c1464d73c01a6cb3b8dcaae3b6fa6533ac8ab9f3a6dfa2b3a13611739fd135939caa02339c351b3399a680e398866643926d0fb39170b0e39170136390d6cb5390a1faa3886ec2a37c70983377d3bda3734ec3337235dc336e9b4de3674f5543652973f3610934135d2ac5935c8ed5935bd43ca35544d14354007b0352a871635179ab534fe19b334ee810e3472939a3416267d33f4f10c
  | 7, 4 => 0x54d16d1a547a41505476faa3546374ef53f4d42853e2c52953ba0d8352ec0ee7528bda6c517586c750f6596350163bdf4fbbe0534f6d14b64f29e0d14f099e364ee0a3f94eb01f0b4e0b11554deb8f024db453214d9eef3e4d9065bf4d752e8a4d5727714d4045134d3320ad4cafc42b4c87408b4c350c634bf7bf074bcddd2b4b4d97c54b4b224f4b01ae4b4afd6da54af7ca634af6c6034ae764b14ad4bf8d4abd17144a80849f4a128cd649fab5e9498de1cf497ebefa493fe19848fb6fdc48e36a4a47227eea470a627b45d30e8d45d1dfad459003fa4567e38b45553f8844b67073449cab7f449786b144902830446036eb4434ab2043e9dcbf43dcc8b4
  | 7, 5 => 0x66afd555667c5d7c65cb6ba365a07173653df486642d337263e0daa363da6966630d969562e9a1cf62d1bbfe62ccf2c4629ec87761c90b8661b8fef36142d73a614187b8610e0eaf6105ed1760c7496560c2b5c860b4e2815fee74ea5fe2f2035fc444005fc39fa05f80e1005f02e4255ef28c9d5ea905645e2af37d5e1f4b115e0501665d81b6995d448e255d2738d75cc5affb5c8581a55c34b5515bcef71f5bce6d9b5bc1c96e5b72c7095b255c2c5ae670115ae63bb05ac5f2ec5a5d21cb5a3f1ea55a25d20558ff5b21585f81d55843081a57e3f66c57b3b76857896fd05758950457105f8757070c4f56650c995627727b55d15a3455cf1240550f2623
  | 7, 6 => 0x775bb92977210dc9768856e2767c4a65764ed88176497d33763e52c07635c75675b4100475a999bc7567283f7522dad374d11cd374262cd673fad5ba73ed845973dba24373b93c3b72395a887231d3ce7208d99171bb6861719afeef719899b97186a607717cb6c070f0696570eaf74670b89b5770abd6ca708d871c706079156f61bd9c6f4ed3d16ee57a966ed9ebf36eb3f09e6e295eb96d3ac26e6d1c5fc06cd6c8606cc13a4b6c3955c36c1d2efc6bfb4b7e6ba0e55a6acca3e36ac05b686a40c5b769fc76466903158268f762776889e07368825ff86810f87c67ba188f679e922067886c836770f194676a836c6763b812675ce0b8675cdf6966c92d04
  | 7, 7 => 0x88bfa9498896af0c882df267880948ff87741d35874670d28706894b8698f6258645f255861c2e0f8611d7678597b3f08530b54b852758b6846045eb842f35f48418d0d183c897e9837e504a832734518303c5de82a38e59828bbd5d82649a20821ad68b81e2ca1681d34bb581a401858159c9f0812d36fe809a22397f570ff07f34ac6f7f16c98d7e36f1407e1641fe7deab6337de4305f7d9d1b4f7d6c15fc7d4e079d7d2cd0197d0d2faf7d0c44407cf9946c7cd451587c049b887bf5e21c7bc7bc8f7b4e07a07b3c6fc47b2246947a8b82d67a8977857a804b167a68497c79739b36796f7775796ca7a0794846d779166a9a789757187856e101785591a8
  | 7, 8 => 0x9b3747c49ab5ef7f9a847f429a3a2cdd99eba47299e8769b99d39a8b99b77c19998e81dc9971b2cb996a544a993fbe53993a630598ede31198dce24798d1cf54983e43a297bb0c7997ae53cd97acbdb1979656a2975b89c19757991a9752cf4796d51fb7966738579539aad994c06ab993dbdd1893646bf0929de29c91bbdcff91a5c6ba91a06b6c91942c409113a2ba9110daea90a7af9c8f9cdb348f212ce38f0e14ce8ef38f198ee289038ed7b53c8eb24bdd8e112fb38deb1aab8de891008da333cb8d9f7cfb8d4c72af8d31ab898c41e57f8ac96ee18abe55c88a89fb078a6c67b38a34322289aeb17089a815928985c13e896d434e896c9c9e894eb3d1
  | 7, 9 => 0xb0040d53afff8846afc067caaf5fa4cfadc0bf04ada14042ad977fb2ad8ac0eaaca355a0ac65e7a8ac124d99abfe9dd5abf99103aafa63baaae116caaad8b033a9cf8fa6a9b9bcbfa98fd9d3a8b2df49a7df69cca7d3d57ba70ff54ba6d67604a62bfb76a5ae07a4a596f8baa58c3994a56db6dba544fc09a5131d6fa4dddfcfa4d3afe8a4ca2b77a476667ba454e127a378b4b9a3120dc9a2d4b0bba2d128c4a20951b7a1d88848a1bba7cca0b45952a06bbf019fe3b1b99fdbda659f473ef19f2cd1209f25729f9ef5ef599ef5815a9ee8402f9dede79d9dbfc3e49dbd96649db3b86e9d693aad9d39b84f9d1eedb49d1992669c9face29c5450049b69b2ca
  | 7, 10 => 0xbdde2517bdd6c696bda6d551bd67066dbd5007a4bce877c6bcb9d0f1bcaeb2babc62989dbc0b478bbbfe3380bbc864ccbb34bab4bae4bf4cbad68965bace1b3bbabe8c3aba83bf59ba4cdd92ba286b0cb994f16eb98de3f4b908a40ab9084571b9012b50b8f1c043b8d73c9cb8c6f41fb89f86c5b89c9b0fb89a4bd5b8326cf4b82f4b4cb81bab46b7abe818b7a1f54db78e6097b777c4cfb690892eb6223002b60cddb8b5e76f9bb5baa69bb5a4d64fb5a40fa5b57b861fb56e394bb4c8a104b4bc61d8b4b03e0ab4638db7b4418de9b3bc8dffb398956eb3839ff3b374fb76b34acaf8b2e488ceb2df2d80b2ab3aa7b11e3baab032b5edb02ebbaeb01a02fe
  | 7, 11 => 0xcd88a925cd886acdcd679067cd3d5fe9cc731cd4cc493475cbc5e90bcbc0b069cb56767fcb503a95cb4a3753ca82e4d1c9e741a6c9e5c2adc952a32ec92fbc67c87f4718c861f688c785e859c77d6521c6b2796bc65511a7c639282cc6380503c5fd51b4c5fce653c5f95e5cc5c6048cc5c05a0ac5baed76c5bade81c55a2346c53960b9c506b13dc48290e4c439c78cc403ad38c3b5201bc3a53f24c26c7280c25f657ac251f13ec244f79fc22a08b0c21db6f2c1ecfc6ec1e6d52bc1a029c6c19019f2c18604b2c1816788c1275bc5c11c134cc0f75b16c057779fc041c7fec03e47a5c03691f8c02e5159bff9f808bf4c849dbeb67797be5ac951be47eddb
  | 7, 12 => 0xdbef145fdbdf2e83dbc2816ddb8b9fa6db5ce44bdb57c61adb38df51db33a2eadb126aabdafe5c63dac79d07da9b2f8cda7d8061da706628da69977dd9bf5e17d8ab8c6dd7c9d0fdd7afbafdd7547389d74b9fccd739dc77d7244ef1d6ecf6dfd6cf9d79d670a0d3d633f60ad61e9a62d6076318d57f5945d4fca1f7d4e71ac7d46bfa92d4467142d43ee6d4d42cda16d3e17c61d39c51fed382c126d34f0269d34c6c91d2f06e18d2ca58bcd28a48fcd234f3ead1b12bfdd17678aed1645ee0d14c61b5d130158dd11194d4d0e8f49cd0922614d082c6b3d02833bacfba7bf0cf6442f3cf1008b0ceb2c227ce4da72fce143b7dcdd59e19cdd1fc9ccdb1a3c1
  | 7, 13 => 0xeaf3ab7dead446bdeacf18d8eab87239eaa74662eaa59ab9ea5ac554e9a35f3de9615dc4e857d366e835be74e7e1bd1ee7c77049e776ca17e776c717e73c13c8e668c321e65905a8e5eb0704e563cd62e54a75b3e53cb0e6e52a800ee519b546e4ae3a4ae49709d2e44dda14e42b15fce3e840e8e3d9d697e3d1af63e2e37376e2e25028e2d72b5fe25c31b0e24d3f82e2443485e243d4c0e2269ec9e20e9720e20967a4e10ba643e0f8803fe0cf0ae9e08e32fbe02ea024dfc005fcdf5e8ecfdf0df2f6dedfcd84ddf1c139dde30552dda7b50cdd777b33dd3d3700dd1950dedc8abbcedc4e494fdc420a23dc3ecb7bdc2439d2dc1e7956dc185a64dc16dd87
  | 7, 14 => 0xfb28c0b0faa06856fa82cad5fa73d564f9bce6f2f9b12052f946cffaf93bfedcf92eead1f905cab7f8b10098f89ec72ff86e9ce7f85763bff83e27e8f7c7322ff7b43823f7aedcd5f75ce064f7361cbcf6be1b59f5c085b6f5a8419df54c801ef522f740f494a606f3e928d1f3a53ff6f25056e8f24d3e18f1f919cef1e4bf45f0f98832f0f93e04f0efa983f024e4b7efc2e8cbef20aaeeeefdf988eee42dfdee9f484bee83b9cdee5db8d9ee5c41c7ee587d50ee573222ee4424d3eda63b9ded970bf3ed828e9eed7f06a7ed755617ed3c9defed10be9eed0ec2bcecfba301ecd6a87fec953893ec84cd3dec48cf8febbf6fd7eba62559eb8d1f50eb5b6847
  | 7, 15 => 0xffa51c9eff6babe3ff3a2508ff27f417fed0e117fed01455fe9edf05fe9888c1fdf39789fde618fefd90dc53fd8d0b63fd5a7d4ffd11cba7fcef2995fcead502fce43c25fccf5712fc792c06fc614396fbdfabc4fbcc198dfbb19da8fb762a92fb48ea22fb3c0fc5fb3647f0
  | 8, 0 => 0x1526407d143b447a13f1825713e066d31398ef5013741cbf13172ba7127e08431203cd3d11f56dd811aa665d1134d98b1133706110fb98ac0fd78a7a0f3fa5900f3ad1d20f0eb80d0e0815b50dc84fe20d82bce40ce9471e0c96cc030c773f860c578abe0c0d30c80bfe0a830b15f2c70adca4e30ab35a530a944c7d0a7b81a90a6e173a09362f25090539cd089092cb0833f08107db97c807d6e69c078e7200074f5184072b4421069910f8068a022606313f6305dedabf05576b58053879fc04d9263804c063540449746d03c5ab72030b9f2e029f3d0302364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x2de250752dc2dfc42d964cd22d85324f2c15bd4a2b7606152b6edaf12b61d0852adb030f2a7f57d22a709c152a4383fa29c14690298a64c9294fefd22946da27292cd5a027b71d74277001772651bd622629e4ba25c7729b254a64ef24ebbc022406283b23d66c0123c8f7f123771c9923511c7e2337f35b22e9472922e5603922a83ace224ab559216a7a5e20e98c7920d53b2f209f677720413c611f6c42e51f598dcd1f233dd11f1de2f31dedaf2f1d6cc1251cb620801c726da01c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1ab0bdc0194af0fa18d249fc188644d0182316f117d0b1b8179e92531795e897165c071915c9f8f4
  | 8, 2 => 0x44cc331244bce07c4424224d43ce3f7143007ac4429c681a4273a13c41a5e6104127055140fbaa51404f1c0b404bf199403c12c64004bb263ff68f7c3f565a033f22939f3ef803273e95daab3e8e344a3e26646d3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c5548163c1a0eb13bef7fd43b833cf43b7a38d33b772aa23ac240543ab903833a93fdb63a5d6d8d3a4ff25939def1f939b58883378e462f37839df3375cae67367490733665029135a63ddb35758c3a353ad8eb351f28e73517af4534f24128346eef69340a2dc333fa8a6f33dd330932624d2e321af59831cd2cc23157935130290db42efd20052ee480802e5e8733
  | 8, 3 => 0x5d2be6265d2251fb5cd9d4965c99a7b05bc117205b9300ff5b642e405ad63cb15ab1743c5aa50f2358d9d4175843cc14583fe4dd57f54dac57897d185709eed657071c3856f6dacc56bc14ea568219115628883b55b0691a55802c5955432b30551bf51d54b439e854acda40547a381d53af9a6d52d9dbb35288adbf5259d3f6520cb6185169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54ee79c974d654bd94d60ad1d4d4d1ae64d1f0d0a4d0926484c3413564c197ce34beff0934b8bd0864b1a6c944ad6c4c94a46c813498803884982a83a48f2133348729a87485d335648262bfc47aa8650479b573f4732c7a14719203d460f7327455186bb
  | 8, 4 => 0x71ed8a3971df6540709f29e06ffb47d66ff842d26fefbffa6fe334a96fdeeb236f7703606f18262b6efb5b9c6ecdba586def1a866dd35ccc6d9071996d097f346ce1db266caaddd26c3fb0cc6c3b3fd86c2af9786c21c35c6bdfc9916bd100ab6ad2bbe86a9ca6ba696c7d4d689a8b93687be4eb686b79bd67c3833567226952670c27f966a83bea668492776673a3f3661c891c65ac0cb865a9e554659bd6d4658d4dec657e3cb1650d018564fe0ced64551b28640b0b2163e0daa3632cf89862e4a824629d57ab61f6fab761ef8f45619d587e616e6cfb611f4c9560e283725ffebdc45faa0f485f0070025ec4e5225e6fdd7c5dfdfb1f5df356535d931383
  | 8, 5 => 0x847d64f5845f52cd84515c628418d0d183a7510f834f78638338b34d8335bccb8326c83f82d244e082bdd06b8245fc6c81609163813494a080f8674380bf2f29805cdfa18059a2527fd0a08c7fc58d287fb76cb07f4e6f717f3218677eb1fcf27e1a41d17e1902957ddf8e827d7af2fe7cd1c3137cc8d37b7c5b23ec7c35fc257c29ac4f7bf5a68f7b34b1e67b0410d47a915ed17a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a479925e6378bbf1df789c2ad678684b4e775fe21d7703944876f5200b769239d87656ba3b75a3384475835276757c98e975799391744b2fc67433b9e77432ac4a73f2d57472de8bd97265fc27724be98d722f1a60
  | 8, 6 => 0x9a6fb1559a64342499eba47299e605dd99d191d899601a5b99563c299953801d98a02c33988a940b976cea5a973ed5bb971b0b0c969dce7696207c3895f6170295dafd7595a5e4029575775e9430861d93ed392e92e0a5cc92b76c1d9258643392239134916cbbed9117501e90bff9e990bdf752904481bd8fd5b8278f7b7f1a8f532f108f07ff298e8a72468dbb17a38d8d8c8c8d7050208d6196138d217f1f8cac0e998ca08ee28c564a1f8af104c38aebb8cd8abc432d8a31c075896c6154891d8b738916220788f3d1a288d9bf0887eccaff87d44ae6879cb8be878f7c00878bfb77873e452385f394f385a5fba685618e778533b15685096e75848e7339
  | 8, 7 => 0xb4005fd8b3a73663b359fd8cb30751c1b2c3d893b2b08fa7b2716118b270e6dfb1c7f7b8b1b9b89cb1835a13b0def860afe6373aaf18598aaec60e88ade478c5ada8e087ada2c284ac905a35ac0707d9ac03c689ab8343f3aa8f5ebaaa57ed2ba9dcb0daa8b166afa87d0737a85be6eea854886da8249728a7b6a8d1a7b45779a7a52599a787170ba7451c10a7325707a6c36e48a641cd3da5e1048ba595d4a4a46d1040a44f8f04a4219285a381d7eaa2856c09a1f93924a1b7ccb9a1798e48a08a9f8f9fe86e8d9fb759849f7083209f665d639ed6f20d9ea809f79e7fde839e6b37349d9b0b2d9d99e6009d74f3089d1eedb49c2db8489c0081ff9b272991
  | 8, 8 => 0xccf611f9ccaea0ebcb4cccc0cb0bf4d2cb078035caea6e3dcaada87dc9eba3e0c9a9074bc93813c2c88e04d1c85c2247c7b2b977c74fc98cc6961c3bc665ab70c5d12534c5abd254c520b378c4fea445c4724e40c401c7bcc3c94e1ec3b2d527c35c2706c31a71ffc28895cfc2054b3fc1c961a3c1a17268c1905420c1162fb5bffa6377bf932072bee9bc69beaa9bedbea0b357be46a967be447e4cbe3cff8dbcfc50b1bcb2b5c1bca76cc7bc493651bbec2fc5bbe65413bb73ec4ebac7e909ba5dd02cba193071ba0fad65b9a9397fb917cd8fb91526ddb8d96746b89cf869b883a0bab873dd03b7687b7fb6d8d75bb68da774b5f3d32ab5ae34cbb428e0a8
  | 8, 9 => 0xe9c11186e9b49d18e98d012ee955a311e92f5526e92179cde90c618ae7b46f4be7919837e6c9add1e6b6c017e646e807e642a797e5b9d19ce548998ee4f1973be3e7eb29e39c45fae2b31bb3e2699555e1daa23be1b418c1e11b01c6e079795be052c65fe02ff8c6dfdc66f4dd4e61d9dcae7700dc400327db22e5a3da67937eda40aaa2da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d5a17579d5785759d56e1b5dd56a2110d4faffb6d4950c5cd4029aa7d3261dd9d2ef3c3dd2e7ae7fd2cc32a8d220727dd1300d07d12c9509d0a04b2ccfe18f39cf3c511ccf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cdd866edcd94c6eecd75390ecd087d4b
  | 8, 10 => 0xff59cf87ff4ee851ff42f187ff1600c5fe02d276fdf36a02fdcbb131fdae81a5fcd07d12fc1715cdfb7f6cb6fb10db2cfa8ae9a3fa551912fa15893bf98187cef9305a69f889789af8213c27f7e6f7f4f76ac41ff6ba45b7f6b1a46cf6775773f65a6128f54c801ef50052a3f4ea3e47f4d53b27f4a87c20f4985f28f3481209f2d2750bf2cdd8a2f2355aabf1714c2bf110d2ecf1009c85f0fd7c3cf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbff09d6ea6efced22eef20aaeeee43f5cfed4cb68ced407379ec49cb77ec02065ceb94363ceb693e5beb387d72
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7dac79d07d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x81040019563101300001c963101300001c8414023000010162105300001c463101300000001601520300000324842000011c354c030000000210122000010d63101300001cc40412300000556210530000109631013000000061081203001c8414c03000000036081203000000000c10200189631013000000000000001000002100e200001cc4040a300001cc4040630000119430c03000000000000002001cc40455300000004248420000000000c0102001c16310130000016631013008310162105400465cc40484400
  | 1 => 0x18d63101300001d563101300001014648430000185631013000000005884200001c8414c4300000c163101300001c841412300000000000000000000320c020000115631013000000021002200001c5631013000000040484200001c84140e3000011d631013000010563101300001cc404c4300001c8354c030000000460d5203001d9430c030000000210c02000018c61101300000dc60508300000d563101300000000010c103000c96310130000041631013000000016012200001cc4048530000016621053000001e63101300
  | 2 => 0x40505200000006150820000000464c0200000000001210300000018122000000002812200000004100a200000004350c2000000043412200000004040a20000000354d4200000000081220000000410022000000000084100000001640e2000000042412200000000580a200000006310120000000610c92000000016514200000000580e2000000060508200000004140a2000000000000003000004250820000000000000040000000000005000003100a200000000640e2000000040412200000c563101300001cc40484300
  | 3 => 0x430c02000000005904200000003000a200000004540a200000002140e200000000590120000000058c020000000404c120000000000061030000045402200000004040e20000000000151030000006901200000000180e200000000008410200000214062000000005905200000000000a1000000041402200000002148420000000058c420000000404062000000040515200000003600220000000460d52000000045514200000000000e10300000620c520000000038122000000015454200000000581220000000314c4200
  | 4 => 0xa1030000043002200000000180a2000000000081103000000080a2000000006514200000000580220000000610162000000021412200000002651420000000058c1200000006110920000000154c0200000003540e2000000000108100000001548420000000610d5200000006150120000000059152000000035406200000000001210000000314c0200000000601220000000058062000000060055200000003240e200000001040e2000000036514200000003040a200000000011410000000324062000000010406200
  | 5 => 0x48102000004640e2000000046484200000004100e20000000424c02000000062105200000001540a200000000590c20000000414852000000015402200000004140e200000003100e2000000000016103000003140a20000000354122000000041406200000004045520000000620d520000000314022000000000006100000006010d20000000000d5103000004600a20000000404c5200000006050c20000000600d5200000000280e200000004300a20000000324122000000010412200000000000e1000000063501200
  | 6 => 0x25494200000003600a200000004340a200000003001220000000600c520000000360812000000000054100000004240a200000004340220000000324c82000000042402200000004050d200000003040e200000004050920000000354c02000000030406200000001600a200000003000e2000000041412200000004540e20000000000c81000000031012200000000585520000000600c920000000300062000000000016100000004540620000000058c52000000063016200000006050420000000434c02000000062501200
  | 7 => 0x588520000000310c020000000404d52000000031412200000003240a200000001040a2000000040416200000003240220000000404c92000000040441200000002140a20000000214022000000000095100000001540e200000006150c20000000404852000000015406200000003140e2000000031406200000004150420000000324c0200000000590d200000004300e200000006550120000000059092000000030412200000004300620000000214c0200000000080e20000000414c420000000454122000000000806200
  | 8 => 0xc1100000000000210000000000411000000000109100000000011510000000000c0100000000010d10000000001011000000000104100000000010c10000000000d410000000310022000000041455200000006401620000000454c020000000058d520000000404c42000000025484200000004340e2000000006905200000004240e20000000058c920000000058412000000036095200000004340620000000410c02000000042406200000003540a20000000354022000000061101200000001541220000000414c0200
  | 9 => 0xc5100000000009410000000000c410000000000551000000000081100000000010510000000000c910000000000d510000000000151000000000085100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x200
  | 6, 0 => 0x70481e0c020380411060401e0702028040407034180b0501c1409040100e06028100602
  | 6, 1 => 0x100303e170a064181e0381c3a1c01030181b06028121a0c8600417050302c040a8442813
  | 6, 2 => 0x38503e09148441828138380411048302226128903e230b83012220b08422140703c120c
  | 6, 3 => 0x1785c56041002818341982064140205c6230038bc462e0601c5a14060b0182b1005c540a
  | 6, 4 => 0x208300e40088fc10071f0287a021e0ac400c038ac763a100081c391c0dc6c081a8ac0e20
  | 6, 5 => 0x5a08
  | 7, 0 => 0x23150a6521b9448a072813c9c46269306e371b92c94492411c8c450391086071b8dc8407
  | 7, 1 => 0x6188c2602297c1c072f0dcba072e1141845060309c5b2d1646e0724160ae4e06158aa1f
  | 7, 2 => 0x6030de45371b48a6c35968b6650f9a88c4634918d067061989c4703918ca3721990c645
  | 7, 3 => 0x61f08c7b2901c0e7a2401cf2783b954ec452718c924c3a938e8731b918e471381148c46
  | 7, 4 => 0x429d01884130dc900732a0cce8240915004a061188c7f1b9386e7732984ba7e039f46e5e
  | 7, 5 => 0x230dc9c890601c9065290dc5474379c8b863021789088240dd0e3703918904d261dcc086
  | 7, 6 => 0x1ba45200c1b96c6e8f3d238c45d089a0f20c1b81d1a0c4612c4c1f3201c6e4845939140c
  | 7, 7 => 0x240dc0e11391206e5c0fa6530462a998c69732a58d89507010ac4a4a114ee93491d09042
  | 7, 8 => 0x3a95480751830186e51284fe11039749aa04fa789c0c03a7418074e0dcfa4f4da689c89
  | 7, 9 => 0x39848caa1b9188c4e3d2a4b85b062a0904e39a10d046161294e325301ccc654e0310864
  | 7, 10 => 0x279196a37321888ab403acc187d4a2c88c7958a646e462281c8ab057ab95a555618d5634
  | 7, 11 => 0x5e2ec0e0c421386e751bae9723703a58184e3396c8eb82281cac0c1badd28685b2cccc6a
  | 7, 12 => 0x231300e071d960fe0c1b81c8c7d243088aae6096980bf1b91516be0626c90525ea68aa63
  | 7, 13 => 0x642716a563eb1d8c843d10d8a460388c182622898ce4e3981c180c130dd747953b118645
  | 7, 14 => 0x24120189b4d3449cd04ca708a072333d9ccd2327c6ecc2732d9407061148c4e03b252c64
  | 7, 15 => 0x271cc6e072b29d28460391574d40c9146e5c241fc18d36101c8445039e5a4074f93c8c45
  | 7, 16 => 0x2b1a9a2b36eb70908f4d81d34db6d11818ae22b65b0d73d35958261bae86e37243546e96
  | 7, 17 => 0x713702237508ddc24e39b1d109b701180e435393c9c376f9d418de2281d9a7f4c8300e0c
  | 7, 18 => 0x4c9395c0c32b9d4a8f063980e263f81dca466712dc8e31ba7c8c77270dcf46e4eae9420c
  | 7, 19 => 0x22b1dda436b04574073a01d4273063b1d637231189c4f2c12018ea61115d20c1bba01845
  | 7, 20 => 0x629dde9f2316818482101d9c46243b95c6a68938f24e5d150169c1b93d1048270300e0c
  | 7, 21 => 0x6e184a8f20609984f170138b8070381c9c456f9d5e0d1020dc0eaa76118b0451ba2c9646
  | 7, 22 => 0x271b0b037062704cec270108a5c71939e8483a1686e562431c869d230dc0e462681c8af3
  | 7, 23 => 0x611566610622c0e37350dda2374e1f4184e2311c184367120c0f77b2951ef5233189c07
  | 7, 24 => 0x6e1388afc03915380703b80c0450b3edf44e6f914ead608aa8eef90383018074f921f0c2
  | 7, 25 => 0x32c0096ff27118904f1b8306e4623119fc04718dd3e9930918907a4e81cee5e443f52846
  | 7, 26 => 0x60309c376f9360a4c3a81e0854039700e483a0308c0f5981c0f03529a9a237810de0246
  | 7, 27 => 0x231389c480610c0ee3301186f0b4eb5a150903c220edc831588c742d0306cac702cc6e0c
  | 7, 28 => 0x873186e2621224180c230386e6223114186503a951eb306118a4074da208c671bc361837
  | 7, 29 => 0x1b97224618881cbc4e4483142076b01cb80c529c8a85f8843dd84880170d807258993a0c
  | 7, 30 => 0xdc6e1106174da0c564546e044445022370381e26455d0389c041b8dcb437
  | 8, 0 => 0x6301c0e4824030911a1bb19426e8c030a437242b0911965c60900750c5c0e5c1b8dd5916
  | 8, 1 => 0x2401e3d188dacd58f306120dc452411a30481ba84191d562b238c68c120b8078da2c90a1
  | 8, 2 => 0x647a364522a7e408b371180e0c2294938c68ac78180c8f8de304650c698c6e229201845
  | 8, 3 => 0x229218c482448c8c45914791721508dc180c459218c26374611637561208cac8b120dd18
  | 8, 4 => 0x647a4a45560308d161b92116371bacde6371bb1916075631a45188da846e4623122486e
  | 8, 5 => 0x918dd8c482346922482403142488d01c8c6e8a8dc18458f8dc18483712248468c1198c48
  | 8, 6 => 0x9203142cb4fa86411f2301e309f063ce3b26562722c461bab1388b229164445241de4c0c
  | 8, 7 => 0x799200f16244615845231188c6545c608c828f0308b162345632a16347c8c6e50918ee07
  | 8, 8 => 0x3745558372347c8c918f1196637241206f1e599200e46039d1423722c9d17198d11a3037
  | 8, 9 => 0x6468900745920183703c9a508b45aa86f18232b1432790a44a4a191468dd241b8324646
  | 8, 10 => 0x4881ccaac229208c6e41286392403acc0e46921709045798dc1877242b08b1c65a864037
  | 8, 11 => 0x1b9d06e484e1d1584503c9c904691118caa103c95168b9201d8c481b9186e48632849048
  | 8, 12 => 0x9094938488f01c6e912301c6e8b91ca48acb94c6943200627c6f1b241223126234681917
  | 8, 13 => 0x2332d425c9049c8a454583234458e4988a464e120dcac241213f22941b916828f3180e07
  | 8, 14 => 0x458300ec66cb6642528c114ef25229dd05238c474908b060309045061b96607371222e45
  | 8, 15 => 0x6301c8c748c1224607039140e74370dc6f298e0dd591e371188b2732ca1671a6347a2e65
  | 8, 16 => 0x612234378e2b22e6e229480e45232b08c468f49a4b288c918908b1b8308b21292b2306e
  | 8, 17 => 0x1b8323c82928318cd922914b9242401c6e5c22b18dc4894a8419188fc749045632848a45
  | 8, 18 => 0x8c2b06e372403090462e4a46e45634a08a452401c8a480646a2e6e8c01c8c078d1218d1e
  | 8, 19 => 0x561188d208c114dd1b3b81c0eac8e9b88ac62291916658f11890d9459188c483bc653e07
  | 8, 20 => 0x3a1189048508dcdc452447a32486c8de352794b188a488f318184822994908b509d09118
  | 8, 21 => 0x46890460645490484fc740ec68c1208c484e11a3407458dc8c6e
  | 9, 0 => 0x241206e371b9206e371b8dc90371b8dc6e371b8dc6e481b9206e37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 5 => checkCutEntry dom_63 roots_63 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 270 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 270 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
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
private theorem z7_928 : ∀ i, 928 ≤ i → i < 932 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 932 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))))))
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
private theorem z8_528 : ∀ i, 528 ≤ i → i < 532 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 528 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 532 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919948277677666222702526988288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105518__k11_aux

theorem PEqualNP.Outside.V_meta_105518__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919948277677666222702526988288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919948277677666222702526988288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105518__k11_aux.upper, PEqualNP.Outside.V_meta_105518__k11_aux.lower⟩
