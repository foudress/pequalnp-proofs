import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129201__k11_aux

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

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xaaaacc88aaaacc88aaaacc88aaaacc88aaaacc88aaaacc88aaaacc88aaaacc88
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf0ccc000f0ccc000f0ccc000f0ccc000f0ccc000f0ccc000f0ccc000f0ccc0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x22220000aaaa888822220000aaaa888822220000aaaa888822220000aaaa8888
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a0000fafa00000a0a0000fafa00000a0a0000fafa00000a0a0000fafa0000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xaafaccc8aafaccc8aafaccc8aafaccc8aafaccc8aafaccc8aafaccc8aafaccc8
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x2020000fafac8c802020000fafac8c802020000fafac8c802020000fafac8c8
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x22220000aaaacc8822220000aaaacc8822220000aaaacc8822220000aaaacc88
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa0a0000aafa0000aa0a0000aafa0000aa0a0000aafa0000aa0a0000aafa0000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0ccc00000000000f0ccc00000000000f0ccc00000000000f0ccc0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x22020000aafaccc822020000aafaccc822020000aafaccc822020000aafaccc8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_27
def pairsG : List (Nat × Nat) := [(1, 3), (1, 17), (2, 3), (2, 10), (8, 10), (9, 11), (9, 25), (26, 10), (16, 17), (18, 19), (24, 25), (26, 27)]
def r1sG : List Nat := [1, 1, 2, 2, 8, 9, 9, 26, 16, 18, 24, 26]
def r2sG : List Nat := [3, 17, 3, 10, 10, 11, 25, 10, 17, 19, 25, 27]
def mpG : Nat := 0xfff
def pool6G : List Nat := [28699408337411]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000f000f00c0c0c0ca0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80cf0a8c063
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf42cf8abdf67
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(2, 6), (2, 10), (4, 6), (4, 20), (8, 10), (26, 10), (12, 14), (30, 14), (16, 20), (18, 22), (28, 20), (30, 22)]
def r1sG : List Nat := [2, 2, 4, 4, 8, 26, 12, 30, 16, 18, 28, 30]
def r2sG : List Nat := [6, 10, 6, 20, 10, 10, 14, 14, 20, 22, 20, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701563398]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91ad69f77958637236075bf78b
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x14141416222222200005555aaaa888955540002a802a8050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x445446e422c46884
  | 5, 0, 0 => 0x4454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x333aa305ffa3fa0cf0ccc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x32af70f7ffff080f2fcd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(1, 3), (1, 17), (2, 3), (35, 3), (16, 17), (18, 19), (51, 19), (33, 49), (48, 49), (51, 49)]
def r1sG : List Nat := [1, 1, 2, 35, 16, 18, 51, 33, 48, 51]
def r2sG : List Nat := [3, 17, 3, 3, 17, 19, 19, 49, 49, 49]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [56294992184067]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000f0000000f0000c000c000c000ca000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf23709b2cb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe03f21b7ff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

def isoMv_53 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_30

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 3), (1, 17), (2, 3), (2, 6), (35, 3), (4, 6), (4, 20), (5, 7), (5, 21), (38, 6), (39, 7), (16, 17), (16, 20), (18, 19), (18, 22), (51, 19), (52, 20), (53, 21), (54, 22), (55, 23), (33, 49), (48, 49), (51, 49), (53, 49)]
def r1sG : List Nat := [1, 1, 2, 2, 35, 4, 4, 5, 5, 38, 39, 16, 16, 18, 18, 51, 52, 53, 54, 55, 33, 48, 51, 53]
def r2sG : List Nat := [3, 17, 3, 6, 3, 6, 20, 7, 21, 6, 7, 17, 20, 19, 22, 19, 20, 21, 22, 23, 49, 49, 49, 49]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [60710285673219]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x27b801ee2352f7d6
  | 6, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000000000ff00ffff00ff00000000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa0000ff000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3346ac6885
  | 6, 0, 0 => 0x4cd15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xeff8000079efff86108f07e04ce61cda85931007ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff9420ffffff000000f57e80ce6bdfaad970006bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa5e2e6eb97e340d811927a61
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 7 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 3), (1, 17), (2, 3), (2, 10), (35, 3), (8, 10), (9, 11), (9, 25), (26, 10), (42, 10), (43, 11), (16, 17), (18, 19), (51, 19), (24, 25), (26, 27), (59, 27), (33, 49), (41, 57), (48, 49), (51, 49), (56, 57), (59, 57)]
def r1sG : List Nat := [1, 1, 2, 2, 35, 8, 9, 9, 26, 42, 43, 16, 18, 51, 24, 26, 59, 33, 41, 48, 51, 56, 59]
def r2sG : List Nat := [3, 17, 3, 10, 3, 10, 11, 25, 10, 10, 11, 17, 19, 19, 25, 27, 27, 49, 57, 49, 49, 57, 57]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [65125579162371]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 19
  | 5 => 75
  | 6 => 27
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xec90d668e4849857d7190dded68b0391c213b552b0b66e6aa3630199a1478a0d98fe373a980c16b3828f9aa67125e14c6efa12825ed58b4d51704b2e3f2fc8b621dd02db1396ab080aa5b72b
  | 5, 0 => 0xd770c281d736d694cf7e460ecc7e0956cc317199c9f14586c9e93b37c62be9b5c6162c0fc213b552be055dc8bc6de6cbbc46f2cabb78fa15b93be7d5b6097297b4a64b58b2254702ad57d0f0a576a76fa3ba2b29944c7ddc90a66f0b901fcc768ef4682888d19fa982b65a1f801570617d3bef65797e9de3795292f671f5bb527025b56a6b7ed9ce6790f0f3670c46a4669ed06c65639444641c84cb6216d57f608556705bafac8c5862d817533c5b155247928d518fca975122545f4c9a5972480b13b744dd529644c40fa43dbfdf0839760cc431a80ded308138b12f4793971c2b91e018da6622104d91480e2ff8a70dc2826f0b2302c006264181059a46bb
  | 5, 1 => 0xf5a25667f0dd32ccf06fbc94ec490353e4fac21be22964c1e1adeda6ddc13115dd53badddb92a81cd8cbbff0
  | 6, 0 => 0xff13f26aebb17d13e4fac21bdf9b2bafdd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899374a8b29113e54390a66f0b8c1e741e7d6da2187d43f9b47407ca1a6ecbae435bafac8c3d562263104786800f0260ba0d6ebd470bb58c45059a46bb
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0000000000000000f0f0f0ff0a00000f0a0000c080c080c080c08f0f0f0f00000000f0f00000f0f0000a0a0a0a0a0a0a0a307030703070307
  | 0, 1 => 0x505050505050505a0a0f0a0a0a0f0a0000f0f00000f0fe0a0e0a0e0a0e0a8080808080808080000f0a00000f0ac0c0c0c0c0c0c0c00000000f0a0f0a
  | 0, 2 => 0xf0f000c0f0f000cf0f00050f0f0005f0f0f0f00050005c0c0c0c0c080c08c080c0800000000a0a00000a0a0000c0c0c080c0c0c08f0a0f0a00000000
  | 0, 3 => 0x303030303030303005000500050005c0c0c000c0c0c0000f000f000f000ff0a0f0a0f0a0f0a00c000c000c000cf0f0f0a0f0f0f0af0f0f000f0f0f00
  | 0, 4 => 0xa0a08080a0a0808f0f0a0a0f0f0a0ac000c000c000c00e0e00000e0e0000f0f0c0c0f0f0c0cf0f0f0f0f000f00f0f08080f0f0808f000f000f000f00
  | 0, 5 => 0xf0f0c000f0f0c00f0f0f0f0f0a0f0a0000f0000000f005000500050005000000000000f000ff0f0f0f03030303f030f030f030f03c0c00000c0c0000
  | 0, 6 => 0xe0e0e0e0e0e0e0e00000000c0c0c0cf0a0f000f0a0f00f0f0f0f0f0f0f00000000f0000000ff0f0f0f0c000c00c0c0c0c0c000c00f080f080f080f08
  | 0, 7 => 0xf0c0f0c0f0c0f0cf0f0f0f0c0c0c0cf0f0f0f0a0a0a0af0f0f0f0f0f0000f0c0f000f0c0f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc250140c210140844c140c211240c2441409010140c404d40c210f40c938d40c230b40c904a40890484087101408404640c510140c20404
  | 4, 0, 1 => 0xd724140d624145422414
  | 5, 0, 0 => 0xe090905630a01c1580904d19620c224f50e180905438017cd50c280405428093c650c280f7d4308905e50c225d054224705c509b247054308905a50d908905436022415
  | 5, 0, 1 => 0xc28099d42265046509b409054324170d50db241355808904650e6809496024704d50c580905430a005f50c29417d620c904d50d80817d430893dc50c26c93d428091cf5
  | 5, 0, 2 => 0xef089054309b1015b8308905438093cd50c2244054324136d50c26c9054308c24150c224fb1422479415602247054308906b5a8280905430a924150e3828054309b2525
  | 5, 0, 3 => 0xc29412d4280907650c28093d430b524150c22653d620c205f5a828017d430a905f50d80893d400c21014d0308905430890735c8308905428017c650c227105430b02415
  | 5, 0, 4 => 0x30b8241508905c19426c904650c28372d4380904d50db149054326504d50c205f714309b05f50d8241354280705f5
  | 6, 0, 0 => 0xec30a02416e830a0241600308905c500309b24150028091c150e60a024160220c224150d80a0241600280904650030a005f50c280905f6e430a024160030a024150c2837241600308994150036022415
  | 6, 0, 1 => 0xc26e024168830a0241600380904d50c280904d60c280905260030a024f50c280904b60c280904f60c2809a0160c2f2024160e30a02416
  | 7, 0, 0 => 0x30a02415
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa24c200367bf8f08051a710fe4c21e7e402b9269ae58ef
  | 0, 1 => 0x51b6595c9bcc3037fd7a7d3a24820181bce8db8e00c1e3
  | 0, 2 => 0xf3f239e7e433f9f0e51a710a24c214480028db88772610
  | 0, 3 => 0x5c91c62060328db801a381fefcfe640c073ffff9fdffe0
  | 0, 4 => 0xa24821fff74e0c38051b100f3fe39ff9fc3cfe8865c7e0
  | 0, 5 => 0xf3fe01ff9fcc2037020c32000301ffdbbcf7e7f1d1b100
  | 0, 6 => 0xaf6fbe024433af3f07ffff004003ffe9c428d38875e7f0
  | 0, 7 => 0x75f7fcff6e39fc9b4ffff8875f7e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffffc4101b77dfc0001ffe20bffe6bfe4882
  | 0, 1 => 0x651fffffc003beffffff0368aa001df40dbbe81ffff
  | 0, 2 => 0xfff12fffe20bf000001b77d000001ffe2080dbbefe0000
  | 0, 3 => 0xfc91040000000dbb41a3817fffffe00c057fffffffffea
  | 0, 4 => 0xfff9affff35c0c3b47ff882ffffffff1fa3ffe6be5c7e8
  | 0, 5 => 0xffffd5fffffc003b400032800702ff9220bfe7f501b000
  | 0, 6 => 0xfffffe06ddf7ffff57fffea00002bfe1da00c3b465f7fd
  | 0, 7 => 0x65f7fdff6efbfff35fffc4165f7e8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 5 => 33
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfbb348f5fa600d18e5ece2a2e3c4be77dd0d473dd9f2ef5fd88f1b14d0fd7416ce7882d4be541c7ba828d88c9fcbeed69113e5438e23c4498c1e741e7d43f9b474bf188e730a82926ecbae436872c81b670f24d1667e7f5451d0012b4d507cb849ce25c838c9eb162eb3dbda19e3579412a67e2d0f0260ba0bb58c4508fb59e903876782
  | 6, 0 => 0xff8168a289a9dbc07a230fa478f12a1a771306256cb2dc48638b81de4638bc0343cbfcf3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd86743d2
  | 5, 1 => 0x1
  | 6, 0 => 0xa6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 75 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 75 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 27 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 27 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 17), (4, 20), (5, 21), (9, 25), (13, 29), (16, 17), (16, 20), (28, 20), (52, 20), (53, 21), (24, 25), (28, 29), (33, 49), (41, 57), (45, 61), (48, 49), (53, 49), (53, 61), (56, 57), (60, 61)]
def r1sG : List Nat := [1, 4, 5, 9, 13, 16, 16, 28, 52, 53, 24, 28, 33, 41, 45, 48, 53, 53, 56, 60]
def r2sG : List Nat := [17, 20, 21, 25, 29, 17, 20, 20, 20, 21, 25, 29, 49, 57, 61, 49, 49, 61, 57, 61]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [58502505632017]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 2
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa525084b7ee73ac1
  | 5, 0 => 0xf5eee4dae3c1d732e335c3d3cd7c0010b673a5c7788d0285782e51cd1e3ea038
  | 6, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c3333000033330000cc0ccc0ccc0ccc0e222222222222222cccccccc00000003300330033003300c0c00000c0c00002222000022220000
  | 0, 1 => 0xcccc0000000000011111111111111110c0c0c0c0c0c0c0f0303030000000000000cccc0000cccc000000033333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3654432104
  | 5, 0, 0 => 0x6d27453627c53624b5627a45362145327495627485362705
  | 6, 0, 0 => 0x362745
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb4b96f8fe0cfcf93721dff300c6c98b0b8030200
  | 0, 1 => 0xf8300c8de24b469b43000701f00cff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa4bd6fffffffc39ffe3dff000e6c18a4bd6ffe3d
  | 0, 1 => 0xff000001c25b429a40000000000fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd56418a17a5c60966eaa8555653667d830ead9671269e6c3
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 7 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555555500000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_30

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 3), (1, 17), (2, 3), (2, 6), (2, 10), (35, 3), (4, 6), (4, 20), (5, 7), (5, 21), (38, 6), (39, 7), (8, 10), (9, 11), (9, 25), (26, 10), (42, 10), (43, 11), (12, 14), (13, 15), (13, 29), (30, 14), (46, 14), (47, 15), (16, 17), (16, 20), (18, 19), (18, 22), (51, 19), (28, 20), (52, 20), (53, 21), (30, 22), (54, 22), (55, 23), (24, 25), (26, 27), (59, 27), (28, 29), (30, 31), (63, 31), (33, 49), (41, 57), (45, 61), (48, 49), (51, 49), (53, 49), (53, 61), (56, 57), (59, 57), (60, 61), (63, 61)]
def r1sG : List Nat := [1, 1, 2, 2, 2, 35, 4, 4, 5, 5, 38, 39, 8, 9, 9, 26, 42, 43, 12, 13, 13, 30, 46, 47, 16, 16, 18, 18, 51, 28, 52, 53, 30, 54, 55, 24, 26, 59, 28, 30, 63, 33, 41, 45, 48, 51, 53, 53, 56, 59, 60, 63]
def r2sG : List Nat := [3, 17, 3, 6, 10, 3, 6, 20, 7, 21, 6, 7, 10, 11, 25, 10, 10, 11, 14, 15, 29, 14, 14, 15, 17, 20, 19, 22, 19, 20, 20, 21, 22, 22, 23, 25, 27, 27, 29, 31, 31, 49, 57, 61, 49, 49, 49, 61, 57, 57, 61, 61]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 68
  | 6 => 1459
  | 7 => 2822
  | 8 => 713
  | 9 => 38
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e3c551f0a2df9ee6dc7468e2d64ce8e1e2ea60dcfafcf7dcbc8144dbc7943dd71d2b72d4ab8b88bbfec185b8cc8c36b7bad9f3b28ef75fa9d9b1f0a955124da4a48c63a4899814a22682d7a087fc9ba07ed32a9c6489df99a7360691a3b1728d29b11f8acc4db58870f103879ae29b80639b2d7e2718977cb61b1977cb72c46eb321426e4a752b6ddb9c2069de761959a21c8e5589ab1f511e0e87503f9a3c4cd75e0049208c1540ba5b35364ed47634af332728d7f3c024de99661f70ba5d1f314d9a1ede97f31cb0fc151bc771ce199f3d2b195e22e1124f6a3610c135dc0f6f10230c3dfa7307ede7d105f915af043ba150033e1cb8019b09cf00df2f26
  | 5, 1 => 0xfd1fcb79fadf2db3f9ebae8cf6874eca
  | 6, 0 => 0xa1d365a0a052a9109be2b3a09a1cd8c0910513f08d7f62e08b6f5e5087ae06f08635ee1085988c5085716b2084bce6e0833d2e408265c8d081b9fb007df8e7307c7ef3007c68e2e0792cf54078cb60907729535075b3a9107522af60728c5210722e32e071e0d86070bcdf005fcea2e05f8641705db819305c3c28905ad99b60558271f052fc39804ebb28c04ab5bb50498a6dd0488104004757b8c04557b3903dc75ba03ba28a40383f0de035a7a4d03580c47032e490f02ff1a6002ed76e002ea1b4d028a86760280eafc025d0df7024a02050196fffc01949d8e015b005a01288f4a00c78cfd00b9368500a0b27c00970b64006244bc004c81e600142a83
  | 6, 1 => 0x158916871582f96d155c002a153a04721511a0eb143c724813c1536113bcc61c13482b5e12b290a11206649d11ef7e1e118ac7001189f7dd1182c6e911274d23110c7901106d4bc01044220f1004b54c0fb4d6910faf23b10f7b96710f6a17a90f4b40d70f468fe50f0b63c60f0723220efd143c0ed037d30eba320c0eae838d0e9fc0db0e47373f0e46ee300e1c7b980dff82120de293390de1bbc50dcc7cf30d9f1de60d9ceb350d9371530d892b870d8463c70d587b960d53ba3f0d46a86e0d26bcb40d213aee0cee65510caedf080cae0d710c9261c60c4cb7f20c3b1c200bf6c2450b78864d0b3a5e140b231d290b1cef790ae3b0660aa1a23b0a9e0998
  | 6, 2 => 0x20c74fcc20bca44220accd4d20a6edd120765c632039ec4f202215df1fde28751faa53541fa04fcb1f5aed031f45b2851ee09f6b1e75518f1e5d01b71de8a87b1db7f4151db482fc1d423dc31d3c5beb1d3892091d11b6e41d1108c01cdb6dcc1cd9c0c21cc6de621c6528f71c640a981c09f7011bfdf2541ba9c3f91b88be5b1b7fd8db1a97ec0a1a604d051a25df4619c573ed19339620192e7db719151d4818f0cf6818af80cd18917f94185ac1ca184636a5183e0dc1181d39c5181bc52617de9cac17d3535117ba9f93177fcfa91774269017723dda16cc0ac116c01ac31678d054167792e516597d231647162015c8eab715bd3c3815a98fe315a5342c
  | 6, 3 => 0x2b86667e2b5c24492b2517102aedfda82abe31a82ab939f32ab3b9702a9652ee2a836b2f2a6a88422a5f178b2a5c41642a0c1ce12a02f34b29a3554f298c2afd29711cf9293f63c528fba1f728d82d2228ae58f3286fdc462851d902282951ab27f1c1e227e4d59527add7e82788d4ea277c494d276f68442758d89b271d03af26e7436b26b79e7a266246692560e4f8254f9c34253f8be52524702724f5fc4d24dbc8a824c2625e24b8a0c5249c71b6249b79c924759751244bec26244b1496240c04912402d8e52374b2842373e1a2234953f3230caaff22fdda5c22f43aa022b87ca422649c5e21b61e75214d8aa9210e1de620e568b420e3093720c879db
  | 6, 4 => 0x3543c16a34d8372634bd92e334b9130234ab5128348add3634702ab83456a4b43381b39233671c96333c467d3325bfca331bed9932fc7e7c32ec637832e3492232adedcd32951f29329039f6327ae4c0326332c932530d61322895b2320252803200c37631fd177f31ccea53319b56113182d4f3317940ed311d8ece30e427ac30c0fbd430bbb4ab30a260ec3072394f300c74c93008d22f2ff09e262fe85a292fbd585e2fb3cc1a2f9ad2e52f6091ad2eeac7ff2e8e9e7d2e8b01f82e6abac62e43c1832e33740b2e16df622daaeabe2d95d3212d88a0c02d7869a22d676a9a2d2a8a3e2d02c8e62cd85ddb2c4944712c45e7eb2c2d59f52bedc5d12bbd926f
  | 6, 5 => 0x425bd43d4231626b42294c46421e5f37420b92be41fabde641f1f92941da3bae41b41ea8418260784126cadd4103894f40c1665340649337403676c540116d2e3ffd5c943fead9ec3f7e6b503efb16aa3ee48ff33ebe14493e9e695b3e9a4cb73e242ad43e0c31803dc5a8a23d6089e83d5352743cf74d003cc117773c97b1a23c81479b3c7689f93c331bbc3c0a0b453bd6dcde3bcc4b8e3b1a939b3afb57d93ac12caf3a8e511539f7395239d7878039cd2a0d39bddf0e39b2ada83860a14c383a77d13827a48937ec5dff377c4b013747c532374712233744c3103723f98a36f9bc60368022d5365527443605cedd35ef20c435743994357076da355e1f04
  | 6, 6 => 0x4d0adf614cdb938c4ca3c5b04c862c7b4c7f3ba84c73adc54c58a61e4c58674c4c50d89e4c02f4b54bda912e4b76c6d44b5c0cb54acaefcf4ac5524f4a993d914a85b65f4a2ebe744a25967249f37a7b4996b0664971ec70495c5a5f48a22a37487aac794828404748213b174802432547f4ce6947d35ce047b74cd347a21b4a474b8012473ca83a4729a285472025d946fea0bb46ab4d1c46946407468d23fb464da80f46175dfc45f3489e45ef580545e6f7d845d842c745b068fe45a97bc2456d4dbb454bd5a345192bb044c698cd44b2fa0c444d540a4443e5a2440f21f243aebfc643a66a4d439b7ac9438693be438086bb435b492b42ad9c654274edd6
  | 6, 7 => 0x5737fc8657333aac571d3cdb56dc0d5556c687de564852af5602fb7755e20adb55a8d8d055a206055597600d54fb75e554fa77a554cf805a54c7492e54c0800c5497c3b154955f8e54774a8954761e8b545768b653f5ff4253ea6df553ea4c37537eb0cd537cdd1a535f914953323ebb53319f33532cafce532b517f532180925311ad6052fcaa0952f4755052ba233552893af35214e84051b24439519a39485191d7c951769627515dae7e51278ed8510a117650a5691150a2dad350a17daa5088ef99506210e7504c9b224ffc86634f7ab48e4f7123154f433b5f4f2ff3c24f1b0cdb4ef442cc4ee4194c4e8eafae4e7dc5fb4e08c2864debbefa4d94fecd
  | 6, 8 => 0x631b857c6307a40662de11fd629bea3d6240567961da81d361d91fd661a43c1e61a2353161464e0560dd57f660a1bfe5603b7a87602b4efd60246993600bda0160068f305f7c25605f6c131d5f4a9cb45f3c4d2a5f0f70c15ed7195e5ed4b2175ebab2255eb484ae5eabf44e5e9d510e5e41f3575e2deb885e2d01575e21cc275e177c725dc15ef75dbeadc75d97b4845d915def5d77f8b95d6449345d39c2045d2d2ddb5ce704d55cd19ab45c0cccd15b6a77a45b493f185b39ef025b2363ca5b1404d95ae27f3f5ab50d465ab12b455a4057de5a32a71a59f0a09c59816ce75956b601592b136c58000af757ee351557e1921f57a5cc03578b9dd65738c896
  | 6, 9 => 0x6fe98c426f6ed5c36f284fd76ef537bc6e2d06846e03c0bc6df72d036de41db76de07b1d6dc003176d95014c6d7172686d3049b76d1836916cce9bde6cca69576cbe28646ca343866ca2efb26c59d1856c3a40cc6bcf3dbd6ba22ebc6b89c6606b86963e6b3c127a6a5e57806a471a206a1d90d96a0d4c996a0153b2694fe0066929058e6914cfb968fcbffe68eeb9bb68cf682268cda02c68b9e66b6895da96689187ad684dd3b468333a5668128c3f67ae2a066799c55866edd0ee66d60a7b66b14a6c66ad06a5665c0eb1661467a165de5ea665d9a5ee653d59ad64937611648fec3464816ebd64201dfd640d757a63b99ff963aca9c1637dd590635e23ba
  | 6, 10 => 0x7bdfce387ba061757b86ff3f7b59935b7b40b9687b3832d67b2817d27ae169ca7ac0e12f7ab6d2f37aae5e877aa014097a98c0657a58f0897a48cace79c7ccb079aa718a794458b5793bf04f78f23c897846c68b782b7f6f782415f178240e8377ea5190778a5696776db15b774bc051772817947720ead276d1129176a6444475c6313775c406ed759043da74dbaaa4743a0c1e742b347674297a2b742353cf7408bcc47364daac7312237a72fbbb0672b0ab2172afe01472ae08b5729bb8df7289d0a0725351d3722bbfa8716db0df7161940070e7cc5070c9537870adc0e1704e22e57047aefd703777bb702388647020915d701d6163701232277004fe34
  | 6, 11 => 0x8906a1d388a9ed8f8892e0518888c9e78825b57d881dc300881ae44f87edbf7087e468bc87d687b28786fe20875d8dfa871a9ad587191cef870da61e86bf5bc3869460328665b59d8652556785ec9ab085a5e440855998d285232900850ad51384b6ff1684a85216847bb0f28349beaa833bb76a8321578f830677ff8305193682bd6582827719248267cea08237a15f8237974981db1e5e80c85e37800599bc7ff33fb47fa5f8127f7fc9267f6c39c97f405c637f04dc867e920f367e7c6a067df292c87dd982e57da733507da3795d7d9fe4ef7d8e09817d7d9fac7d56143e7cff77447cc623967cb729807c489e6e7c4862047c45e5137c2cfebf7c12e656
  | 6, 12 => 0x9203be1d920146c391f3579691db2e5091b407999174222991648d7a915efa7b915b644d91440b27910bd74a9109482190bd92a4906fc843906bfd5f903bfae08fe9c3bb8fdaa8568f508dfb8f4176b68f346e288f23c8e18ee932258ec02ae88eadf2908dfc68998defe0e48de0fb728dddf53b8d62f2018d37f1918ccbebba8cb5c2e78caaaabd8c88f5dc8c810a2e8c746e238c5d640d8bf6a3398bd8232b8b766b3b8b6f8f5f8b5e4aef8b30229c8b26eecc8a82c8e58a7a9db88a5bf1058a5041d08a4955598a460fa98a3672408a28818c89fd17fc89f5a01189cc0be38989ed48898984eb898176fc895d44b48953a5b98944c899893119fc891e1227
  | 6, 13 => 0x9dbee2009dbaa9329db8a1379dacf66a9d8eef8d9d8783339d80f9859d43c2f59d24fef49d13f6189d0e682e9cc565699c839d3c9c7ae5fd9c4cd39b9c422da39c1a15d69bb5ffc29baf858a9b9b45a39b6dd9ec9b6d1b9b9b27dcd09adf1fc19a3798a49958866899385e9099383c09990cccb598db010d98c09a869882dad4980140bd97a7848897a5a417978295b197658c3e972a7c9e96a9bb7c9687f730967df8e09678ca88964f0adf96350a4a963432ba9632818c96053d6d9602e23c95a2230b955f3ded955cffc69536a090951cc6a794f5f19a94b1cd8f94a19ac8948c8cf893acbee993a4089e938081be92af8e0992a33050927cc2599206db71
  | 6, 14 => 0xaadedeb1aa7c8eadaa7aabc2aa6ea393aa14d430a989727fa98398f3a9816fdba94a4e01a920f33da8fec9e0a8a1335da843fe72a8423f27a83062dca827425ca7d83ee8a6e429f2a6c15be9a66393dda65948dca6069ca6a5b28cb1a56ad1b6a4f182c7a4e0dc78a4e0bce2a4d6fc9fa46b4488a469e96ca44c50eda43c2b85a409ce84a3ef2ec3a3bc1608a3a44a91a36bf317a3625f11a350e64ea30f4518a2ff0113a271aea1a26b1effa219dcb6a1f7c6eba1e7fa53a196cef6a190e44aa1708b40a166c7c6a13545c7a0e80946a03bbf51a000de489f777d389f5088be9f3f73b09f071d109eddd8b59eb63d339e9f7e499e66196e9e415a2b9e3d8425
  | 6, 15 => 0xb69c1830b68a78a6b668badeb5fbb771b5da9890b5ba88abb574c2ceb55ace8db55105a1b4ddad8db4458a1bb434601db3db174db3898f8bb34f7836b30a824ab29955e6b258eb63b24db15bb219bac1b2012a25b1ed975cb1d5974cb1c586fdb1a27f24b13debc5b0ef6a38b0dc1214b0a7326db092519eb08cf5bab088540fb061798eb049f617b0462de5b03ee8f2b00d48f8afa3f1f3af7a35b8af6983deaf16d433aef9eb13aeeffd3baeecfec6aecbdfe5ae90a44bae4c15e2ae369fb3ae14d144ae0f20a9adb731a7ad73aa6ead021631ace13bd3ac798a61ac437c00ac420587ac251fbdac050ab8abf2ec2cab9e8267ab67e865ab662088ab3ca001
  | 6, 16 => 0xc231ccd5c176fd74c1438dfbc134c0ddc0dc9fccc0cd3770c0b5521bc0920075c05fca4bc021bcacbfcadd86bf832c7bbf3470aabf27ec29bf1ccb07bef52a4fbef19421bebf4b2fbeb1d3d3bea15291be3eed50be2356a5be1fb40bbdff3c05bddd42aabdd5c701bdd43a3abdc89dd1bdadc90bbdaad0dbbd6bb6a7bd5111dabcfd5a39bce783c6bc90d928bc6ed483bc48b084bc0704cbbbf7cea5bbc1cc9abb2650b0bae9cff8bae0263dba5cc9c7ba346190ba04a7adb9b95279b98347cab95e58f3b95c6a06b8d51384b8cad44fb877bcf7b876e661b8658e97b853a286b7f41375b7890510b76aa654b71c01a3b6f0835ab6ce55fab6b968dbb69f1060
  | 6, 17 => 0xcb81173fcb8111c2cb7a0fdfcb6beadbcb6a8b0bcb59380fcb4742dccaf022eacac81641caae937ecaad4856ca982977ca6a5320ca58b31cca535851ca01e845c9c0c485c9b1f6f1c99e2a16c9995479c9694876c959e7b6c93a99a1c9317577c8dc60bac89798d3c885b61fc87f7a37c85246a6c8245490c819d741c803b5f7c7ec199bc7c98f84c7bd6661c7807e31c7581aaac734eda2c6ee8771c6a43d0fc6882862c685f08fc62a8c70c61a89bec6033fdbc6004cccc52c5fdac527379cc4f29a0ac4725917c41efd68c4183bc8c3ea909bc3bd291ec3b06551c37d8d2ec37652fec35e1693c35664ecc34ff2fec2f32f9ac2ef1902c28a9bcec24b2f0b
  | 6, 18 => 0xd4d50b45d4c085fdd478df15d43d47ebd429749dd4281662d424d67bd40cb338d40bdba8d37e4266d3747b03d360907dd340ef87d3225edfd3038f92d2f6df7cd2b65212d27943b6d26b0923d26435e6d2461a4cd22ab307d1de03e0d1bc92d8d15ea7bad133bad8d12fc961d117d3c2d0f88ee5d0f47166d0f0dd3fd0c77044d09da2d2d076d979d044f370d02b6f52d027d924d00aea4bd009fbe6cff11d8acfcd6a68cfa7cbebcf64d69ccf4d6758cf330d3bcf2569d9cf1bb415cef9e76ecec1f621cebab8d8ce513842ce31cbb6ce1dc8c9cdbf1ffdcd830333cd45468bcd2f9a87ccffac12ccfd22fdccfb71cfcc9d4ce4cbcbceefcbbd23b8cba49ca0
  | 6, 19 => 0xe103af6be0e2663ae0addab3e0a853f5e07c7bbddfe04b27decd531fde9a69cfde95f45ade8c61aade203460dde36ecbddd391e7dd82b20add32c4c6dd2831acdd0213f2dce52519dc53f80adc530cc6dc0a0b83db8e4e51db4bf104db382d48db0a3b32daf27568daeb582edad7d7dfdad11129da9458e1da67ba7ada4fa832da2c1a25da2b4f54da1c8236da19d691d9fbaa63d9cd73c7d979c1ced93c2e05d922ad33d8aa02eed862e4a0d8427383d80ce53dd7f56e8fd7e8a131d7ad9242d793771ed76ad3f0d73691cfd7302f56d719a2f6d6c67342d6b68496d6918e55d630a036d5baae54d59e56b2d55e5a97d55324bed54afafdd540a216d4fe8f5e
  | 6, 20 => 0xebf99862ebe74499eb8dba33eb8bf429eb50cb07eb45ff38eb1c0bceea8142f2ea4f1827ea175907e9cfbd4fe99929a3e990adefe9153832e91330abe90f9a7de8f80c1ce8e16311e8af74c8e87fffcce84a6075e83bb1e0e81f06c2e7e47600e782c1ace707d935e7058a22e6f299dae6c4c8c8e68a060ee657fb50e64a994be6232a42e603cb31e5afe7d6e59e76dbe580f6c7e57667b4e54a1c88e5352a88e510e704e4e2e5e5e47a497ae469af96e40d9017e3d70c28e36347ffe325b25fe2f0fe61e2bf71b1e283b555e250d461e242f70be22d262ae223f9dbe218f3dde217e931e20857e0e1fd7feee1d2aa66e1ce3c1de1a0a153e1439c05e13a07ff
  | 6, 21 => 0xf8675426f828deddf7a5846af72000aaf70c4724f6f0178af6bb5340f69881caf685e050f66ded6cf61be5f3f5e9d54bf5e86244f5dedc51f5dc8d17f5bcad07f5a0b63ef59acad1f5851674f57f1f75f5713010f56a42d4f524d58ef4f0477ff4c82c48f477dc2af450ecc4f42982a7f4274364f420b56df41feea1f3e3837ff3803ce8f362625ff30843bff25b3195f2529cbbf236ffd9f221ca1bf1f85bc0f1d39cfff1b2c03bf1601fd8f027e72ef01e5328f006fa02efdcb04fef7727a5ef3e15c7eeace534ee8f2be5ee8b8f1eee7edb5bee44bfeeedf013deedcce998ed6437e2ed2150faed1135f6ecd04a38ecc2d62aec8faf72ec6603bfec23bed0
  | 6, 22 => 0xfffd1545ffc9d27bff7b3cefff2fa5baff09a572fef9eda2feb509defeaeddbdfea4e05efe9ee10bfe93793efe88033cfe7f4015fe4e5997fdf4a2a0fded9a48fdae2d85fda3dd43fd97e0eefd96c546fd6dc768fd33475ffcf55170fcecd02efcc93d0ffc813e75fc7a3de2fc7398a8fc516273fbe63620fbbd212cfbb96c69fb680628fb5fa56ffb4e554cfb2ddc00fae54147fa861961fa16fc6af9eb70c4f9b644cff9b54fe0f95a1690f903b8f9f8e255aaf8d39dbaf8cff746f8a879e7f8a23684f89864f2f87d7e56
  | 7, 0 => 0x5b329cf05b2eac505ad8c8305ab6a7705a82a2b05a60b080581b0c60573298d056f9218056af0ba0567fa510558271f053be41f0532d237050cdc2204fa6d9d04ec2fca04e3ea0204715e16046531a9043f6445041cbc310414a87703f28e3f03c61cd003bc375b03b1e82a0371beab0337d67b0331cac602ebe2d002e65fec02e42d5302db817802c7e1c6027dd2a4026f3bc20263fddc021dfac801e36a0e01dfe0b301c0cf2f01bf50c301be086c01b60d15019f51af0185e19d017ddc74015f4010013b4c3e01271ba70118105d00f26ece00ed4cdb00e24e8900bd628100a0b27c009978f50091daa400851c91003aa60a0025265100242408001528ba
  | 7, 1 => 0xbd38b9f0bd00f4f0bab8a350b4b37440b45d6cd0b32932f0b236e970ae4e73e0adb1bc30ab1ebd10a9cd3050a668a080a61674a0a5db90d0a3a77c00a3643350a2d480b0a200d4a09d69a7109d0162a09bad19109a5fecf097f4255095e84ee094a91aa09280bb2090b2c3008f222b908ea402b08cb9ce108c04d1d0882600e086df8bb084975360821c8800812e9d208028ac807fc058607b7fb5607983db6078c5152078c48b2075f54fb0750f592074a9e1907493bb10740f164071e8afe06e9109206d1977a06d133fa06c2272c06a947f106a471e50694c2350644efc80630c5f6062c153d0620bd3c0613f48206094b0a05f81c9c05ee8e6e05dba0bf
  | 7, 2 => 0x113c00b6112ec5f5112b6c9011227e6f1100bba210deced510d0ce6c109959ad108dfb0010886d1610873aff1082e40b107fb85f10737b161073336b1068fb731042fee70fe2f5fd0fcf05c80fcc143d0fb172a50fa21c940fa1b6220f83d7b30f5e8c8c0f4801f60f342ea80f250b2c0ef455fe0ef2837c0eeac9300ed51c0e0eabbbcd0e99059e0e68f5ce0e68bc0a0e5684bd0dfa82c30de050250db766cd0daeef0b0d7fcf030d4c96070d37803a0d2f75e70d1a20270d16ec7b0cfdf2310cd494d50cd48c5c0c9069710c86d19d0c7e4ac30c7d955a0c76b2fc0c4eb6810c3b0d7b0c3025590c2d1daa0c1de1fe0c1b94cd0c0ce0890c0600430bd79f82
  | 7, 3 => 0x17e0543f17d900ce17ce3e9517cbc60d17c0c8c917bc20f017919cb61783d36c17803e9d176707ad1751b792173d5ee0173ca74e171691611714a0de1704ee8716b5a5a316a0d74d16942b501682538b167ebc1d16295c7e161ad83315f7f74015e3d4b915d9e630159e41e515653d681561ff3b15554fd015522f70154ef37814d1b9a314c1c47914a47329149a4ea114916fcd147387c81425a52613fda56313fcc42d13deb8c613b478a213ad7a42138eec7e1370e8061357233a133bd65512e9494d12e4a74a12dd98a11289117b1288b04612819f611255565b1235f00a1231c29f1227f09d122391de119bc9621194d57e119004a51183546d1182c6e9
  | 7, 4 => 0x1de5ae731dd645d51dbf2e791daf8ff81d64beba1d0839f91d05f3ec1d05ad701cbc6c011cb356241ca1fc5c1c90119b1c6ef0421c6686f61c198c1f1bf318101bb8628c1ba9074c1ba123781ba028781b8f4bc21b8240731b77905d1b5aa7ce1b5236211b13bb7c1adb9ef91a76b50e1a2a21f61a2448241a0a201f19f1274919ed676819d6e25419d5167019d3606619bfab7f1990580c19799bfd19729319196c97d4196939d21937c60519324a89192f3fd61929eff6191c8807190ce7aa1907eea11904587318f5929718b26e2218ac6e2518a28870189a8125189a75c218917f9418889a7a185ae16018287b19181b6ec817ec8ed517e67a9117e17fa4
  | 7, 5 => 0x23e95a4623b0b50723a5583523a12dde23941853239023cf237b121b23457a66234439c9231e048e22f43aa022f2103122eebb1f22b7fe0e22b12ef0227a492c2267088322340de722272e9b220099e721da66e821d6d25821a80e762185dc3721701c6821677a512161cccc214525f5213b82992118d8ca20fb4f1320fa4ce020ea4c2120e5768320c1d9bd20a5b92d20a37ff720814bc42070a08e2059c65c20448ff3202b40b22016bee32013111e20067cd61fcf4aa11fce16b31fa9b9161f904b671f56939c1f3e23d61f26c67e1f181ed11ee4f7fc1eb906901eb1f0a11e9742441e85d81f1e82e74f1e52b2131e2bbd6f1df5c4f81de93ccb1de8a87b
  | 7, 6 => 0x2b641f9a2b5b931b2b4529312b3d17b42b3beed92b343acd2b2189222b0b53372af159b02ad714aa2ad101ba2ab1acaf2aafe6892a9e670e2a71ab6e2a6a88422a20277c29e09a2c297400f829676491293af780292d555f292cb8d4290c466228f8e7e628c5433128b7dffc28b6c72128a5bcb42892c9352870857728412658282ec36b282e0aca281e7a942808992627caf5c827bf8f0327bcdd6727872db92773e48626f8f64c26b85e4826b01136269d0485261f419326135ace260e7d4425f87f7325e5b38a25e2d44e25d1e1fb25c7bf3b25613c15254f9c34253f8be52525ce5d24ecb71b24cde72424a4de90246a0b8a2422aaa32414ac9723efb985
  | 7, 7 => 0x3119d491311656bb3107d3ae30b5147d30ae889130a3e249309c69e3308a8d7e304e44793044b9103039d3cb303247ff300d73082fedd83d2fd90f922fa0d4092f4cd03b2f3d7c162f2d333f2ee6a1a12ee11b4d2ed106232ecb96122e73ac012e5171f02e4aff5f2e46958b2e36b4d12e2cb24b2e1f778a2e1d68462e1add622e19d2062e19b6e22dfd8d012de3d37c2dd5e4112dc41def2db8ca292d9bba682d93fbea2d7eac952d6eb0c32d4ca52a2d48cd4d2d0b08af2cfd4cb22cd99b922cd85ddb2cc6b4a22cbfb75d2ca409f32c9ae42c2c60eef42c50ed702c002f4b2bd487d02bb7e6892b93415e2b8ad2742b7e36a02b77caf02b6d142c2b6ae73c
  | 7, 8 => 0x35d7765e35c4726635ac22d835a4da9635a12634359b177d359ae37e3597574d358f6ee5358231293574f688355ab1d0353cf1b33532e67c350e8d4335017f8434d0c55034bd92e334b3dda734824e4b34770d1b346473883457b9423456a4b4340c055d3403b3df340390f133f8bf9833f8b6f933e9102333d8a15833ba360733b2c29e338c9ad2338b1457338929b9337098c0335987b8333fecef331102a833102a5c32f5b1f632f1e17832e8b81232d4864e32c69f3432c2068732b0148932a1551e32998b1f3275a8f2326f284232681bf43228d06732239fe8321a0be231f3ad7631c427d731bdaf9d318e383a317940ed315f0dca315708a13141dd3a
  | 7, 9 => 0x3bbb8b303bb88a8e3b9f76a43b8ba3563b8441d43b7827f33b6fd6b23b6671ed3b27d3a13b1437703add98ba3acbb0003ac228413a9cdd1a3a91acbc3a8e31643a8c70293a76391a3a75749a3a6d9d903a57ddc13a498e253a48df3c3a1fbb533a046aa13a009a2339f7320a3977cb6c395f96ae391f6c3e38f9f1d038c12eb938b70bfa38879a073873d4223872f20838650d4238610513380acf4537ec5dff37c82cde37b5a97237b130ac378ac532378a07dd376d9978376cca45375cfd24375c328c374701c6374100aa37223166370a73e83705812c36fc90e836c90eb036936f6836727dff365b88e636595b00364c80133622fc1e35ef6b4e35d968a5
  | 7, 10 => 0x42e11d4e42b870d042b2771e4292c41e425bc251424c63d0423d3c4e4222f01b42147a2d41f8e2d841be98b941bbd4fa41b76904419fa1554197cdb1417ae7e74173da3e416a6756415846d041055e2c40c8224540a1669c406eef12403aa2ec3fe0c39e3fcfecc43fc6f07c3fb6817f3faaa6243faa646c3f96f1e83f8b767a3f5f549d3efb16aa3ee040cc3eca76ba3ec4f5c93e4848ff3e1439d73e098a5f3df657a43dc8296e3dbce0d53d71fd593d6b71c53d6a91643d68e4823d51cce33d1bf2473d1bc8603d03c2b33cf4fcd73ceaa2313cc117773cb7623b3c9e943e3c7bdb083c771e663c4e2a8a3c43a1fe3c10696e3c0964e83bfbc27a3bcc4b8e
  | 7, 11 => 0x4879a9734878fb4b487273a6486b9cc54860daab4859eb60483a13a94830af334828eedb4819470e4804f0f947dc3ca447d9b37e47c2ddf347be979047b74cd347a7bf1847a37985473a6d92472fea2746f8474e46f5e80846e8148746cd9c5046c5dd0646a5aa93466e17d8465ec4094646e00c4634ed24463466834627e0b8461ee95a45d63c9845bd00e645b5059c4591ff1b458ce263458408bd4566e491456621344561370c4553c501451f45964512459e44d8eb5a44c58ca544bf6ebc447f5f9c44637b7c4421a80f43ff470e43f8662a43cfd02243ce55d043a70ae543a4a4f943a46cb743a1de0c437f917b436fcda14366279842f9159c42e48510
  | 7, 12 => 0x4da940f24d6d7cb44d5415874d4c34e14d3699634d194e6b4cefaf374ceb75384cd4e6414cd1a6274ccf2af44cc3be474cba213e4cacc4fc4c7f88724c74d9df4c585a194c2e2dab4c1de4d44c077a304bfbeabe4bf1bf454bed02054bce73ae4bb6a0f34b60c5b44b5cde484b5a26174b59e9114b4abf9a4b45bfcc4b4480574b43dff14b3414874b3060ba4afc9a304aee95694ae809a44ac954934ab096b74aacdde34aac3dc34a993d914a97a0934a07ce474a058ddf4a04c69849b6faac49a0cb71499b5245495faea749486086492c7a69491a09584919c6404910e1cf490d76454909972048f220d548efca7f48c10a3548a30f48488041ea487aac79
  | 7, 13 => 0x5247580752368d01520b52db52084b2c5200f47051e1ba9751da19ef51d54e5151ccfdab51aadc6b51750ba6515673275142489f5102dbdc50fece0850fcb6f250f4e59f50f4996050b9f53e50af841c509f8ca3509d6acb509287a750816807507c18da506f7319506c24dd5038f49e502eaa455028c203502712395011dd495008758d4ffb3acc4fe884164fb750c94f8a3cb44f8965244f87c10a4f84e4414f5a6fd74f3f67de4f2d2da44ef755754ec129fe4ebdb7684eb232304eabf50f4eaa869d4e68e09d4e5aaf8b4e5a8cf94e491bfe4e42b01a4e40162e4e3ea2d24e3716484e1aa7d54e162c9e4df9f4364df6cd324df64e9c4de933c94de1bf62
  | 7, 14 => 0x578794ff576b3227574a3c075737fc865710d06857106ce8570fdb9c56f73cc156f51c3656dc016156cd3b8556c33a9c56ac9100565e118d56382b02563267f6561e2c6955f262bd55eaa36555ca7c5c55ba9a3455a8d8d0559f23945597600d55784b9c557784d6555672e1554860d65539a68b5529dc495522f6105511610f55073dee54cd2663548cc5b5547db4535478803b54617bf9545ca44a5431b23f542a9fec54122220540efd8e53f6003c53ed427d53dc75bd538f338b5375f2bd536d4d26535def0f53561912534c3a7b532862f052f5f8e752f219fd52def36352ca0c5852b2351452996d67528cf084528731525277ab615271f78f524b30b6
  | 7, 15 => 0x5d6720f55d45a2725d32d82e5d2de73a5d0c7e285cfd51295ce708675cd935075cc5a5c95cc125815cb7917b5c8c99095c8704475c7c04cf5c7b507f5c4de8f15c4850ef5c46243c5c4539315bdb091e5bcfb5ce5bb9c0fe5b96d7675b850fbb5b791fcb5b6d297d5b3425295af33ad65aedd26d5ae8b88d5aca5d735abb7be85ab8a9c85a9cf1fb5a8a78315a7c05d15a79a54a5a757c235a6ea6af5a5f46385a4eb54a5a2b544f5a06035559e3c8af59d8d2e559d2e09259c808ea59c4b28559b0e45a595af48459166efa58eb419658c7185158a0143c586801f8585ccce358304ff058039e4a57ace74657a4a252579bcc905790cf04578e7901578a7e97
  | 7, 16 => 0x63965c2863668026635ccb646353023f634e7c6462e9c1c962e1216e62d8cb5d62bc2e5c62adb27b628562b16283139e627d29de626edda762626a1b6241b5f7622d0e0961db876d61d9161e61c76273618ad0a1617f5bf8617b5421616dfee36142791d612d715260d6c19560a658e96088d7de608375a06051f21a603fd01260222eeb601d50b960140768600e0d00600403e25ffed7895fb55da95fb3bc025fb03bb65fae7b465f66e6445f4dc09b5f165cf25f13a1b05f07bf1b5ef7581a5ee9bd685edf85f55ec2971c5ec004205eb0a15f5e4e7aea5e46b5315e2b0c335e1f89135e1eb9435dfc82eb5de69a595dd47c0b5d97f1e35d94e3875d915def
  | 7, 17 => 0x697c5b606977216c696e78c4696a7a8269627b6269506ea26914cfb968f9245d68f036e668e2fc2568bee2ec68b35734689eda766893050568832f49684231306821124f680afefb67d6a2c867a5dec467a1484c679a9a7567833bf86780426e67767087676ca753675e66dd6742a7d3672e598167287c61672552056722c01366c18c7966ae51336678e449664bb3f9664606fd6625159d662141df65f6238265dd7ad365d1941465cca1a365c2ec6765c078d865b9e4e565b5e2c865948655657665f06564da55655c4e5a655258d664e3ac1764e280c964de24d464a6aa8e64a176186494341264545b1d6438425e63d45e7463cfcafd63b72ebb639a5bfb
  | 7, 18 => 0x6e550da16e2ca2d66e2912af6e25ed676e09f0ed6dd70a656dc1dc046da404a86da035b16d939a626d8340c86d7b8cdc6d72199c6d60d6bf6d4dd02f6d3049b76d1b550a6cfba4ef6cee2f236ce2ddcd6cdc10756cd1684b6cb4bf456ca5bfe46c9140786c6b07056c6767be6c4760526c383a706c3019736c24c4ee6c1cce2b6c1c3b6c6bd9db566bb6c94b6bad69396bab9a0f6ba8875c6ba2e3c56b9ca6a46b7ee8ea6b78b4ba6b2ac9b66af00c856ad542766ac5e7666ac4e77d6ac103f16abaf32d6aa680f36a8d10a46a6356dd6a5f38936a5e2e496a161b426a03c48169d5be7169cae70769c1e80369bc6b2669b46fdc699f49ad698f8f776986998d
  | 7, 19 => 0x7480d247747d87ae7446e1237438a398741250437404923d73e9c48973ccaf6873b1119373a86ee7739605b4739446207384b3547371dd96735d3d7c734d3476734c9f76733676a3732cb95172d87a3472bc21e472ab5f4f72a641717289d0a072800926727f3775726581d471fe46de71faf0d171e3fb2171d3a02871cee00e7162bd4571448e3c711b87ca70eeb98c70e8ab9670e7cc5070e680b970ddc82b70d1106770cd5ae470c70be97098f8c1708a57377052f3807045b5c4700eb7ac6fe4a1f76fc2e55f6fc2e2136fa224ac6f9d17036f987e2f6f58bf446f508a4a6f45d2e66f43ea976f36b6b86f2eb18f6f1a294f6eec8df16ecf3bf56e9f0d0f
  | 7, 20 => 0x7ba3efb57ba061757b9acc097b64eb377b5ee8917b59935b7b46cb957b38ee6a7b31925d7b103aa87b07922d7a98c0657a8d2c777a5716df7a5120837a451b037a32935a79f15f8f79e8d72b79e0d20279c81d3079a6a9347976ef1678fb876978f5751a78ecff3a78e4f5a278d0df7878cd0efa789e7b0c786dfc597860e639785ddb12784d1d887846c68b783581f4780e15a177c7474e77c666a777af7d44776db15b77540ede7750096577300fd376e3013076d0c1e376cc466276b71ad4769ada32768b9554765f42f5761777c47603a2dd75f001ec75d1e25675c905bf75c5b47475c406ed7590c5d1758859847563c6287527fdbd7520f49f74e4177e
  | 7, 21 => 0x8024bba7801965a9800599bc7fe457a97fda735e7fcb0c4b7fca39d47fb1a60d7f8b9f887f7cb5047f6c93bd7f348d087f2e03877f1dbf9e7f1a8fd67f18940b7ef423fe7eed37017ee6282e7ed849657e9e811e7e6bc8717e6b005c7e62c7897e5eb0787e3253227e2fc5837e2ed4767e1ec8e37e1b01e17e151cff7e0700227debd82b7de629e77dc78b817dc7732a7d908acf7d7bf56b7d77b8657d6f894a7d6e825a7d4a419d7d3455687d22d1117d0c8cbb7d0b4e037cee56067ccc37567cbd2ffa7ca027e27c9f7e7c7c9266867c85f1297c821d547c7e1f537c4862047c3f68397c2fad4a7c2395e47c14ddb87bdfce387bc8e2c77baf134d7bac4d1a
  | 7, 22 => 0x84eb872d84cdc56e84bfbd7584aaecad844f163184439cc984430e13843f1833843103188428a1a9841cbaf9841371a88401ad4183ff89a683cbd3c083b377ea83b341868394a9d4838cae8a8369a80983461925833e3f8283324e8f832f88fb8315c73282e41c9182b2a860829f1014829a5eec828b485b8277261f8277192482641cb9824f20f682476245823c15fd8232e664821c9d5a81e71ca881a29664818e76678170c2f1816d22cc816cf5d78168cc8a8167be348147aab081414c058130b740812d517a811a2ab5810ceb778106891180fcaa6180e3c6c680df133980c510098077f71980576af3805299318050a21c80458e7c803b4860802a692c
  | 7, 23 => 0x8b5058e28b34a47b8b3227778b226ac38b1cd1a88b04dcb88af2be0a8aa94f158a9de2f18a88ed428a88182a8a7a9db88a460fa98a224c2889fb74e689f2d53c89c707b2897d0b8e895dd9a18937da5e89148cd38904226888fcfe5588d6051288d4431e888486d1887bae82887b09918869664f8856635b882c96a288263f79881a721688127aa287e29fff878a6a0587592602874a584a87499d30874394018738119c86f1b246868a74a686525567864345b38641203786148b2b860858218602dca985b6fcdc85a98f21859d96c685839d3f857544508574e5528573fcd585721f6a8569583985437c808539b2dc8515b8cd8507931584fccbd184f31695
  | 7, 24 => 0x90ae280090962ebf90830544906c0573903e54b5903bd037901c386b900d98039007b8408fcac2898fb464b68f7bf8f38f70e3568f6f7fe28f577a9f8f4ddcde8f295bc48f042eb78ef536da8ef342fb8ed298248ecbd7548ec451bd8eb0c7188ead3fb68e5910f58e46ca478e3337608e29d7d78e1d627c8e0fbf168e032ec18da5d4788da11cc88d927a558d9225708d7ea7078d7869e68d145d498d0b17a98d0a84aa8cfa119c8cbb13f68c98d2ec8c9621f18c9493468c89107e8c86d0e28c839dfd8c3afb688c39f18b8c120b358c0b847c8be51f988bd6858c8bc200e88bc03b8d8bb2b8e58b933bf28b90331e8b832ba38b66f8ce8b5cebb78b55b5f8
  | 7, 25 => 0x97d1d21e97b2375997a7d927979e957997956ff4977147d6976c8913974a88e2974a5a399728c2da96d0132196816d65965c9589965321709651769995e626af95ce48c695c62ad995c3b198957a9ecf955a7cc095522fc3952d57ed951eb3b894b8dcd494a6be2694a11c32949a1183949410e3948a0f56948722919466b5f394279e19941fa722941f45fe9413414f9400e2b093c41c01939c8143938081be93726da5935a14d493593a8c934ff48a93494f899340ec7093384e8a9323bdfe931bfd999281b4d39270e19092646ea3923924e791d7069f91ce723291b8a0d191b3d82e916d61b3916040ff914d95599144f614911fadd9910a122a90eb9e8f
  | 7, 26 => 0x9dd91c739db847829daa7bcd9d9501b29d8e14769d66305e9d3e8f329d185a189d17cb689cebfdea9ce503cd9cd157399ca75a479ca0aa3d9c6d66999c69df519c3c10989c27b13a9c14133a9c0945a09bfe70fe9bd8f2ff9bd7494f9bd4a9df9bafd4dd9ba5a9de9b6f9ad19b5bb1f19b53791e9b52b2589b2dce579b27dcd09b0590289b0132a19aeb76b19ace43989a9d4eb79a9a44729a67f3379a5e5fd59a56ee569a4707359a43ff869a3d974f9a2a447c99ed80b299ba47d0995d02aa99487aa8993863759937be1a99205edf990e95b29906cc3b98f5fe4c98a206619865c5e9985348ae985061c6984429e79836ef269811ba8397ef9c3997e6f806
  | 7, 27 => 0xa3625f11a33be304a333f748a31cb54da317fe4ba30914bca304b735a2f38e3ea2d910b0a2a0d34ba29f09e9a28a69a4a2785d63a26f432ea264cce7a241a4fda23757caa214873fa2066a62a1c22db6a1b636a0a1b60c82a190e44aa18ed7a9a13bd84ba138fd27a11a685fa1197445a10849b1a0f982e0a0da09f5a0cfbfc5a0c15f01a0be116ea0ba2447a0b0d0eba0a58af5a098813da093d74aa0855b69a06bbb55a06a0ba9a05bb1f0a03a73baa02ab1c0a01fd2f5a006866a9ff9bc2a9fa3366c9f7bf9f09f7a2af59f67cab99f31eb719ea8ad009e99c5e79e7b41be9e68ddc59e59e0c39e5912e49e469a269e2ffdbd9e2dbe589df4f9a79debb056
  | 7, 28 => 0xa863ba4ca85b9c23a84a90f6a84315e6a8417749a8359e37a8255610a81ce379a7e819d4a7df1306a7db6d6fa7c8dcf2a78974f5a77db8c7a778c454a7778458a76b4f4da7683111a7454648a73ab329a7352dc1a72e8ba0a72e4336a72b3a68a721042fa7153f15a715035ca7147ac5a70c7473a6f39e0ea6ea9da8a6d0c780a6ae75daa68ba4eea6851c23a67b0d35a6768364a6666860a6602b3fa640a41ca5f1ecc4a5ef34eaa5cc6a95a5ae4bb6a5a8627ba5948afea54714f0a521b2e4a4f94880a4f18a74a4b7b929a4b07958a497a2f7a477f477a43fb11da4232d48a411ee8ba3cc32b4a3b74bbea3acb0dfa3ac4ce7a3a81ebfa375a935a3731f65
  | 7, 29 => 0xae43e66cae3e4430ae0a7021adfaec91adf95653ade71943adcd7a96adbb5be8ada61f2ead7136f2ad6ee3eaad5c62cbad4fc582ad444677ad3be70cad2bb445ad13ee5aad09eef0ad06ab7eacf4fbe3ac91ea69ac6a27a0ac5d7629ac4ee4a6ac40fbe5ac3bcc57ac2a5629ac11e4e2ac08d977ac0816faac08012babdbb680abd61055ab803d66ab78be69ab49c28aab387fadab377bdcab20a736ab1cd5c8ab0b474daaf7e2b6aadedeb1aacb382daab955c8aab8de38aab59f25aab538d2aaaa4cddaa844201aa6547cdaa452991aa0b2f28aa076f32aa0163e3a9f47719a9e57dcaa9925c3da987160ea98165a6a9744f92a927f774a8d0e661a8cd2fae
  | 7, 30 => 0xb3b30757b3aebd22b36c0fb2b34fb490b34d471eb325233eb320141eb2f89d8db29c2d66b28cc84eb2069b61b1fdac51b1eb51cbb1a8b6d9b1a60c98b196982bb18896bbb18017d5b177d426b176d427b1514e89b14872c1b133e235b1200722b0f7f7a1b0ec7e09b0df3a84b0c810ccb0b06ff8b0912b08b085131bb061798eb0544a6cb04a1743b0443e12b03e1077b03b1c5fb0316723b0161ee7b0154818b0040039aff0b358afedb434afdef203afd5efccafcba01eafbe655dafb7d47aaf8ad50eaf6a54ceaf470c66af4456e2af2498e4af0ce2c6af0aef8caee9412baebe4c37aeba08ffaeab72f1ae9ed6f3ae8e3c58ae7b7888ae7a07f8ae58d5c6
  | 7, 31 => 0xb9f8020cb9e14439b9cec865b9a1b450b98d4c4eb97b98a3b95bf854b9238bb6b9223513b8c03314b8b4c543b88ec8b7b88af7c5b87a7005b8750d6ab8572b6cb853a286b82ebfcdb80a3c48b80431b8b7f41375b7d3b0e4b7c51bbdb7c1e9f1b7901f62b7869644b7630317b7401fceb714a43db6fee0c2b6bfb898b696bc18b66e4141b66db2f5b657f013b6355c70b60a28a2b60754e6b5e1844eb5d3bf43b59cf503b5902909b57ac8adb5784485b574c2ceb57154edb54c23f5b54a1540b539d552b533f09fb52bb7ccb4e51f2fb4c0b458b4b27f72b4a6978cb4a387b6b48d6b37b4826f84b46b6fb3b46a87eeb46a8797b43a73b1b4265a72b4122ae2
  | 7, 32 => 0xbed6f643beb104f9beab9042bea2b086be9f0fa5be652655be620e8cbe4929dbbe36b069be29aebcbe1a2a96be16890ebdfad6fbbde508e2bdd94bcdbdcb34bdbd7b9c44bd5d4066bd5c6ceabd569d44bd40c60fbd266794bd012136bcf03cf9bc959f10bc878051bc7607b4bc6a04fabc5ae0bebc242858bc1d4022bbf0d615bbecc5edbbec788ebbdea910bbce6b82bbbb2494bbb4f983bba3605bbba2f3c3bb8e6e19bb8894a4bb7be6e9bb6bf353bb688f1abb49c479bb35131dbb151e4fbb0bfe56bae435a9bad76d08bac15411bab6ad22ba9df7f9ba9c640eba62196fba427f45ba3f7614ba3e134fba3a7919ba28212eba24396fba1aaad3b9fb3ed2
  | 7, 33 => 0xc4f17c22c4f09b0fc4cf2a05c4828b8bc47ed87dc46e9e48c46caf09c45b15b3c3f04a81c3e97801c3e22da4c3c143e6c3970a15c38bd864c3827a75c3753fb4c3638169c35d868cc3559500c33155b1c32ceaeac301a16cc2f087e7c2a56e5cc2a44bffc29e518fc27a1d96c23b429cc232b877c2290d86c1fec366c1d21335c1a1f633c17f1d37c1732924c170d21ac157bd32c14db770c1438dfbc10c93d2c104a4d2c1009540c0e46e0dc0a7fd53c093a4c1c08177edc04efcebc0324461c005c2cebfebd318bfdda1e4bfd53b9fbfccba17bfcadd86bfb4dfb5bf8fc338bf8928b0bf75efa6bf6dea7dbf487896bf449ec5bf309476bf1f539ebee9f73a
  | 7, 34 => 0xcb78c448cb69ce5ecb50d9e6cb5012d4cb4f5e73cb349801caea07e8cad7f953cac05273cabe2c2bcaac0d7dcaa402a1ca938aceca705814ca17292dca011952c9f8ee7ac9f3d846c9d81675c9d7625fc9d2406cc9c03996c9afe55ec9983151c980ba33c95b1a9dc93615f1c928cbe7c928a34fc8f98b0cc8f8b2c0c8c9026fc8c6b35cc8bf4a13c88c5676c85246a6c840f805c8084020c803b5f7c7db80e1c7b58e37c7a25d6cc796669ac78dca68c7807e31c75c52b8c7581aaac7482359c72fa268c722d832c722c4afc7147b79c6d9a3e1c6d99631c6af14d6c6a40ad0c69e7be3c66f5291c66c1ee5c6441140c6033fdbc5ea2390c53b428bc50fba8a
  | 7, 35 => 0xd2467e2cd22df939d20b4d0fd1f4f67fd1e29601d1cce4d6d1bac628d1967357d18d030ad17225bbd130e37ad10ff778d0f46623d0b349a4d0a9ab4ad01d5aded0154d2dd008a737d00843b7cfd785f5cf73c5f6cf5eaabbcf586f77cefa6696cee27a34ce8f36dcce8a9911ce8368cace6b0b63ce62bd75ce6005dece5b4dccce43ae61ce361821ce317d5ace2e5755ce137925cdeda824cdcf1489cdc8ba32cdc18071cd6d5593cd65b544cd4ee83fcd4016e2cd3ae17acd2585cccd197cd1cd18a10acd083060ccc52a17ccbf29a0ccaf2f41cca51854cc86101fcc7a28d9cc5e9a47cc3c99e2cc3c7c97cc2a050dcc104161cc06253ecbacd557cb7a0fdf
  | 7, 36 => 0xd730eb34d72b6c0ed716699ed71460e3d6fbf4abd6d8e7e8d6d828a2d6ccca3bd6b9f68bd6951e9fd6918e55d6827ea1d65b2656d647910fd61a4d78d5fe0fffd5fbe00cd5f72ec6d5e245bed5b41e40d5a576d8d59fc158d57f7a4cd55dc90dd55324bed546cc03d540a216d5340983d5220327d51d6919d50ef428d4fef663d4f171c4d4ee9b61d466f399d43ec294d430d163d420b052d4138bfad3fcff7dd3f88ffed3eac63ed3d3e2c2d3cbe778d3cb818cd3a8e0f7d388e184d36d52f2d3627602d3571d07d342f70ad338bdb8d313bffed30a59ccd30500dbd2f50777d2d954e0d2d200f6d2c7c583d2b65212d28da698d278c520d25fdb2ad2598add
  | 7, 37 => 0xdc79da45dc733d9ddc530cc6dc47429bdc20ac21dc15be7adc14de50dc054a56dbff3966dbda1018dbb7db00dbaaaeb5dba5bc52db94eee6db812237db73afb5db6fd9b3db61cf48db5796e8db3dab48db34dcecdb08856fdae88803dae684bfdaaba938da9cb0a9da7c49b4da7ab10fda74f836da50817dda3f7e8bda383ba1da36c061da2b4f54da1a19abd9e0ee8ed9c6cb2fd9bc7fd4d9b59298d98f9349d93cbd2cd9393f92d91a05bad9137c0cd8cd705ed8c3bfbfd8ada960d8a57436d89ca10ed8513566d825c4b2d80f767ed80abb2ad809fbf4d801ed6ad7e7ef97d7dce4b3d7db0a89d7d7b214d7c698f7d7899138d76dd3b0d734ab98d732594a
  | 7, 38 => 0xe2a82170e2a3a791e29557f5e283c095e2785dd5e22ed3e8e1f35799e1e99779e1e94c04e1e47322e1d5d790e1c39079e1a70b6ce19d3319e1842f02e178769ee1560784e13a07ffe12ddecce102d5cae0e3dbfae08a5211e0783363e0763318e02e78d6e01d51f1e00a998bdfb96348df99d6a4df96d62fdf739b43df6b7fc2df6ad04adf4ac80fdf4942a5df38302cdf18e78bdee4c313ded551a2deb61762dea768b3de9849e3de91cd35de8ede08de498400de49630fde3eec65de1706d8de165839ddf7daf6ddf77be3ddb15119dd9fe76fdd864f99dd82a33bdd580b4fdd2587bbdd09945fdcd80bdadccf3521dcc9eefddcc2d6ebdcae849bdc8e32f7
  | 7, 39 => 0xe71705cde6e4ee01e6e489dbe6d5697de6d3c175e6cd35a2e6c8900fe6c57e21e6aaed47e6792921e67125ffe6709438e669c3c7e649397ae645392be6334511e62b425de626c786e61c5f1fe60d4725e5efa957e5eae77de5e1b3ece59b1a55e56dd178e54ed277e54da510e5465ba0e542f83be52df795e51820dde50bc1f0e4ddfc46e4c24696e4b2c0f1e4aea01ae4ae95b3e4a63fcce49a5b9be4930f01e48f5f95e46085a1e437d42de41a242ee4136412e3bfbaace398d376e38f2d78e38d9811e3866ba8e381f648e3609dbae3518b52e34e7f0ce3106e12e30df211e2e8daabe2dcb27ae2d452cfe2d1c9bae2d0f16ee2cbffe1e2c8a1c0e2b96760
  | 7, 40 => 0xedf34286ed83ea2ded7dc820ed63a11fed2ee0bfed105b43ecf958ccece05157ecc5cb2aec99ef6dec87d0bfec61014eec55144bec4ffe10ec4ae460ec3b58c1ec1a7a9bebdaeb21ebb44423eb9e1ad9eb8f5511eb4ba032eb44c916eb406b8feb222eefeadc87a5ead47602ead3dda5eace13c6eabefb5eeaa78c21ea6a2fdcea698b8eea6043fdea59e197ea50b532ea4e9f6fea4d85d2ea18a4d3e9ed1c0de9eb6b25e9e08265e9debdd1e9877a69e985868ae95e1494e93d8c93e935373ae927bc4fe91c666ae9191212e8e13f4fe8d36004e8cb42f1e8bab8e2e881f5cbe8538ae5e7c7a543e7bbb4d2e79dfa21e79d5b38e77177a8e76c92fde75621b1
  | 7, 41 => 0xf396896af3733036f36d449cf367d1f7f356f03af34b22e2f307e012f3031826f2d7cacef2abe031f2a6c099f2a618ebf280ddebf22dc195f21c2967f21939acf20fcb3bf2091ed0f1fe0360f1e29650f1de31ecf1dccc71f1da7bf0f1ce1097f1784439f17526c4f16d981ff165d328f1419069f1153c05f0f73096f0d31038f0c49457f0c2cbe2f0be3d76f0ba83bff0857a5ff0799319f0792bf4f07522b8f047ce9cf0296f4defa703a7ef95be8def57b8faef3f8a25ef335fc1ef201bafef19a4d0ef015542ee94a449ee894606ee803053ee7e9e40ee60f2f9ee5fdd46ee36c9a5ee343295ee2ae944ee28865dee21ebdbee10cbb9ee091011ee04b134
  | 7, 42 => 0xf9592829f9400c56f91c22e6f9008fb6f8ffd0fff8e9349bf8d39dbaf8961f61f84a8b11f839c25df82e5cddf821a1bdf81ff185f81aa65df7f3e07af7de38b0f7c43d1bf7a84e94f7813a1af768559bf75b3d8ef7568747f6fb34a4f6da13f8f6b5bc52f6a9cb55f66671a5f660409df642186cf635a2a4f62f77eef62f3c0af61f6178f60d4914f60c94a5f5ed84a4f5e05daef5dbf51af5b4f1e4f56e4c46f563e839f5471d38f545a6acf5410f6bf5373f08f4ee35ecf4cc96aaf4b65ebff4b303e2f4a57edbf4a423e9f4a1f9dcf499d820f492a2d8f48e01d5f488d54ef477dc2af46fc605f42bd9dcf41c0488f4081177f3e6b4a2f3ae7779f3a8a818
  | 7, 43 => 0xff4a5af6ff3d1588ff2cfa84ff0a3806fed227d0fec97545fea4321afe9ee10bfe7e7e7afe6b4daffe69f639fe58fe07fe559d87fe24198cfe19f26afdf4a2a0fdf3875ffdeaed64fda28674fd8afa16fd87d69ffd676c26fd3c276cfd3824dafd05efccfd03f230fcbedbcdfcb0afc1fc7614e9fc71364efc34fec9fc24ab7bfc02cecffbfba3a5fbe92245fbdaa587fbc7ad2efbc1bc8dfbbcb1d0fba0aebcfb88fb78fb8694d5fb77b89bfb6b81eefb50f6a5fb2f6e18fb2abd33fb155584fb1502d4fad792e2fab21684fa9321d7fa5d4e62fa53aa51fa44015bfa33b007fa2bdd19fa0187f4f9b38880f98fd556f983ac7ef9701c44f96dfabbf964d1c6
  | 7, 44 => 0xfffec726fffd9e4bff92aea0ff86fb6aff86098aff703f49
  | 8, 0 => 0x1439cce4141f8fdd140ddc3213b478a2133606d9131d3b5412b5374512a036a6128177ed126f593f11f546a611b6e00f1106cdc710dfc44d10af5719108d2ef0108a262d106602d20f970d4b0f1faec60efe0b3a0ecd7e060eccb7400e9187990de1f81f0db6ae630db3a33c0d4c5b2b0d2e3d660cd4669f0cc27f900c041eab0b8bbf6b0b15b6280af1fed60ae68dfb0a9f6c030a4a180909efeca509d69a7109703723093db68008165c680801277907f0d0240790ca2a07540f0806d33f7406940e5504be9b5d0499b2c10451cc9a03e5727602c7e1c6026f3bc2020fff7e01cfdee301c0cf2f0185e19d010c7f3d00f8abef00f26ece00851c91003d46f1
  | 8, 1 => 0x2d6782ad2d2b64b72cfda1512ceb381e2cc710002c9d909e2c33b3742bdf030a2b5379482b3beed929ac839628a5bcb427a4a97827928aca2781934226dddbc726c74c0626b60929268e2ccc25956519257200952547379b24f1d90e24c639ab24ba3ed6249d63ef242a74e0241a19e723937e852358f6eb22b3913a21f40ce02085ba6f1f505e561eb180c41dbf2e791da0f8bb1d42c60e1d3ebfa81d0c61251cc1ea541c3bd1d81c1a73291c1160c61c02e4e51b96e8611b54b30e1ae554351ad3e37a196939d2186b8f5c180f157b179ba568174164871723715416ed244d169ad4dc168319a4167ebc1d167506e1161ad83315303b8814c25be7147387c8
  | 8, 2 => 0x40b9cff8409f8ab4408d4406400015073ff1a89f3fd89f2f3ef2c9303eca17bc3eb72f933e51fe3b3d9f9c853d88f5423d7b1e3a3d41059b3d0bb5b13ce83b323cc117773c79d3023c394efb3bcc4b8e3ba453603b6b92a33ac228413a9cdd1a3a2919be3a1aa6c23889bf72387f886f386dc67538495668382614fb376a4f69375c328c36aa1577368987d235db23933578c84e352b3a5934f9221f34bd92e334bca48e33e83ed833dbc03533c0c90033ac49493387c5c4332ee49d3265f7993263f9b831c32ec331b30d7c315f0dca30b17a1b30a941483069bd2d30452eee2ff1212a2ff00c9c2f21b87a2f1583e82ee5f83b2ea7d59d2e7627092dbb214e
  | 8, 3 => 0x5a9a33625a910ab55a24f22f5a0f56b15975055f595bb8d458bcfd2358871ddb58652e3d56a6587655fdc57d55da718055a8d8d0555e780a5514da2a5400b90d53fc1e2653fb90b353ebb6ee53e9ff7853d94335537f76e652d41b9452c6dafb52b2351451bfab725111b38450c1bb7d509f8ca34fed6a864e828a574df64e9c4dcff4e94d2e4be94cae6cf64c8d80f44be20cd84bba97004b550f714a258bc549e5240849dfd61949d837ae499102a148a30f48477294e64749554c4716cec646e757da46cd9c50464f4406455fb1d0452bb7f644aae86243cfd02243cc419643cb072843a4cbbe4307780a42de074341e4c4534167ad0c414c634940f62fdf
  | 8, 4 => 0x70e422b070821968706ffaba70227bd6700149d46fef2b266f36b6b86ee55b736ea16f056e8f07bc6e3ca8b56d97aec66d7b8cdc6d6ed5cb6d16df326bf2d3266b3d020a6afb3f026ad542766a9da52b6a75398c6a314b0769da458569a97cd66986998d6952e2d9690b8184686021f6685bd80f67360e8c6722ad006716b47367108e5265962e4f655e0be164ede01564d6e24c644d15206438425e63ff7f4763e033f761b0ce8d619f6a45618ad0a161318505611f665760f5b64260c081b76091d258608a602b603fd0126013f4556001d5a75fb55da95f938c875ebd6c475e4f53365e4e7aea5e471a635d6720f55d017f515cb7917b5c6c86d75b176020
  | 8, 5 => 0x86c3604986bb277686ac8c48861b4d85861a5c8185db428985cf5b4385b3ccb1859d96c6857f37778513d73f84fccbd184135e958402ce3784013fe783490ab082fc9636824f20f6824ebd76816c4ed88128f3f381127705810644fc80d5b09b8077f719801c3ae37f1e4fa97e67abc27dd7bdf57db0481d7d57e2b57c3a52057b9abeb87b7c8fb07b4367897ac297f57ab727867a98c0657a51c30479fc07f679e8d72b7985c097795af53878e4f5a2773a3b4c76b73a4776abcfae76374ac775b7bbb07596bf2d7584e273752fd48174e1c74f740bdf8c73f742fa73e927a173a4843a739f2b397278be20724ff73c71e3fb2171cfa26f71a8d4f0712a2db9
  | 8, 6 => 0x9c4dfd449c31e4e49c26fc249bea8a5f9bce994c9b8406529b237b579b0132a19a8d182a9a7af97c999e3acc9972845b97e4107297a2ad88979476b896f519d99660873495f9626495c87007958aec45956af0e495546bd094ea215094dbd1b494acc9529492ddb29406f9df938081be93494f8992e1305c9291ef96923c767591ffdd07917f8e97911bcb6190dec3a290c13cd390761323902d5b0c9021fca58faa1b9f8f0950aa8ed4acb68ea1b5b78e95d4808e3118c78d8425078d452c7b8d29a2818cac4f718ca877188c5ba5cf8c27a7848c0b847c8b607f798b3625d88969c355895dd9a188c8f86088c3fb8588a3b6dc8899f1fd87abe572878389bf
  | 8, 7 => 0xb25ec8e9b1838f47b141b29ab0b06ff8b03b1c5fb0316723af8e44b8af359018af1d0a4eae08364cadcd0e94adb8d1c0ad7136f2ad70b361ad1f9a1cacd99b96ab2fae5aaaea7c7eaabb0592a99d0106a9536d8da92e1f67a91c00b9a906a98fa8fc3611a8f48ae1a8aceb64a888922ba7de7870a77db8c7a7787976a7420870a6ea9da8a6d91c97a64e8b36a643b4c5a61c3eeda5ef21d7a5dd0329a558841ea54e664ba549f6c7a4c9dd97a4c92733a429100fa4234630a3bebdf8a3bd12ada3ac4ce7a38fee89a304b735a156df12a0c6aa12a08ce91fa039bc459ec303e29e9b8e0a9e60f45a9df24a1a9d717a869d3b975e9cee05e09ca6bdbc9c6b500d
  | 8, 8 => 0xc9ac6cdec9983151c88323f1c82a4e78c7fd48dcc7abb727c77d5d96c76b3ee8c66c1ee5c6579413c6457565c638f60bc634e73dc58557c3c5825014c5547d17c52d073fc5164b1ec492f2f4c3827a75c3753fb4c3254894c2d474bfc242cba7c2157f87c1ad5ec7c026c9e4c016ba9bbf75efa6bed6e330bec4c482bebd2cbbbe769f18be620e8cbd880469bd541193bd4946fdbd15572dbcc844cbbc41653bbc1d1430bbec788ebb553d6fbb389c78bab4727aba47a138ba427f45b9a45e1db981579cb940c30cb8db3bf4b806c79fb7f96484b7794bf6b749d50ab6c414e4b6b375dab65b2236b5c668b8b535655eb40748eeb3ef6d88b3c7f7b0b399a266
  | 8, 9 => 0xe183f5d5e173acfee1120fd1e042b81de03fa7b4dfcb65f5df0b1436dea4ce9ede2570bcddf5fcc6ddce86eedd44ebefdcf66048dbcf7b96db747efcdb2c04c2dafd40e0dabcacbbdab6ff36da025fd3d9e2caf7d99ad6ebd963f390d7a6873cd753c3f4d749a837d71460e3d69e5019d676da41d65b2656d6363344d5f72ec6d5053b33d35f5289d304bc80d2c7c583d277431ed271ba71d2598addd24ac501d23eabb7d1c37e0ed118e234d111535ad0bc3a17cff609b7cf7791e2cf54f589ce904c00ce16f6e3cdef810bcde6a237cdc8ba32cd52d7cdcbd6d1cbcb78c448cb694c08cb41d630cae5370fcad7f953ca5896e9ca1e5d15c9d81675c9ad816c
  | 8, 10 => 0xfc4e4806fc453af5fb1f7172fabb6945fab21684f98cef47f8efc2edf8ec2452f87f3071f8437cc5f8350b36f8037aa5f779aaaaf6b00b97f63e7977f61649e1f4ed8e48f4da989ff46969daf3caa704f3c7c4c5f39ec08ff28c5bebf1dccc71f179c596f1419069f0715766ef2e9b0feecba126eeb98278ee9a4055ee12c54dedacebaced070007ece046c1ec9f0221ec663512ec4ae460ec4713e2ebe13684eb8687baeb406b8feace13c6eab44034eaac3b0bea5d0618e9f914b3e9a376e3e9877a69e9430aa7e8a202a5e892c0b4e78c552be72b167be6a45857e6527f1ce50d18f3e4e004dee46085a1e3bfbaace3a3bb46e27df1c3e2182b15e1c02f6e
  | 8, 11 => 0xfffdfc59ffb3f673ff7d1322ff123350ff0a3806feceb7ccfdf4a2a0fd76da79fcf71076
  | 9, 0 => 0xf9554771f92dd199f61649e1ee12c54deab44034e5f2c308d43a869fc708d5a6c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab40748eeb158ad0fb03b1c5fa4234630a0e187958f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d95771448b58423ef2c9303e51fe3b3ba45360358f846f242a74e0196926bf1957081117a485a0167ebc1d0efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ccc8ccc8ccc8ccc8aaaa0000aaaa0000ff00ff0000ff00fff0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa0000ffff0000ffff
  | 0, 1 => 0xaaaa8888aaaa8888ffffccccffffccccff0f000fff0f000fffff0000ffff0000ff03ff03ff03ff03ccc0ccc0ccc0ccc0ffffffff00000000fff00000fff00000
  | 0, 2 => 0xfff0fff0fff0fff0aaaa5555aaaa5555cc33cc33cc33cc3355555555555555553333333333333333ff00cc00ff00cc00f0f0c0c0f0f0c0c0cccc0000cccc0000
  | 0, 3 => 0x99999999999999990f0f0f0f0f0f0f0fffff00000000ffff00ff00ff00ff00ff00000000ffffffffaa55aa55aa55aa55f0f0f3f3f0f0f3f3cccc3333cccc3333
  | 0, 4 => 0xcccc00000000cccc00f000c000f000c0ffff00ccffff00cc00f000f000f000f0fff0fff0000f000fcccccccc33333333ff00ff33ff00ff33ffffffff00003333
  | 0, 5 => 0xaaa5aaa5aaa5aaa5fff0ffc0fff0ffc0ffffcccc00000000aaaabbbbaaaabbbbfff0000ffff0000fff000000ff000000fff0ccc0fff0ccc0ff0000ffff0000ff
  | 0, 6 => 0x3333ffffffff0000ff330000ff33ccc3ccc3ccc3ccc300000000ffffccccfffa0000fffa0000aaa0aaa0aaa0aaa0ccccffffcccc3333aaaa0088aaaa0088
  | 0, 7 => 0xf000f0f0f0f0f000f000f000f000f0003000300030003f0f0fafaf0f0fafaaaaaffffaaaafffffe00fe00fe00fe005555777755557777fcf0fcf0fcf0fcf0
  | 0, 8 => 0xfefe0000fefe0000ffffffff03030303ffffff00ffffff00ffaaffaaffaaffaaaa00aaaaaa00aaaaffffffff0000ffffcccccccc00000000ffff8888ffff8888
  | 0, 9 => 0xffffffffff00ff00f0f0fff0f0f0fff0ddddccccddddcccc03ff03ff03ff03fffaf0fff0faf0fff0f8f8f8f8f8f8f8f8fcfcfcfc00000000f0f0f0c0f0f0f0c0
  | 0, 10 => 0x88888888888888880005ffff0005ffffff0aff0aff0aff0afc00fc00fc00fc00ff00ffffff00fffffff0f0f0fff0f0f0aaaaffaaaaaaffaaeeeeeeeeeeeeeeee
  | 0, 11 => 0xfffafffa00000000ccccffffccccccccfafafafafafafafaf0f000c0f0f000c0ffffaaaaffffaaaaf0f0f0f0f0f0c0c0aaaaaaaaaaaa8888fffcfffc00000000
  | 0, 12 => 0xffff000000000000000000000000ffffffccffccffccffcccc88cc88cc88cc88fc00ff00fc00ff00ffffccccff00cc00ff00ff000000000000000000fffcfffc
  | 0, 13 => 0xffff0000fefe0000ffffffffccccccccccccffff00000000000033330000fffffffff8f8fffff8f8f8f80000f8f80000ff00ffffff00ff00ccccffffccccffff
  | 0, 14 => 0x55005500550055aa88aa88aa88aa88ff00ff00ff000000ccccccccffffccccfcfc0000fcfc0000ccddccccccddcccc8888cccc8888cccc33333333ffff3333
  | 0, 15 => 0xfff0fff00000000000000000000f000f3332333233323332fff0fffffff0fff0fff0faf0fff0faf0aaaaa8a8aaaaa8a8ff00ff00ff00cc000000cccc0000cccc
  | 1, 0 => 0xff0fff00ff0fff008888cccc0000cccc0f0f000f0f0f000fa8a8a8a8a8a8a8a800ff00cc00ff00ccffffeeeeffffeeeeeeee0000eeee0000fffafffafffafffa
  | 1, 1 => 0xfcfcfcfcfcfcfcfcc8c8c8c8c8c8c8c8fafa0000fafa0000aaaaaa88aaaaaa8800770077007700770f0f0f0f0f0f0c0c0000333300003333ccffcccc00000000
  | 1, 2 => 0xff03ff00ff03ff0000ff000000ff0000f0f0fffff0f0fff000cc00cc00cc00cc0f0f0c0c0f0f0c0cffccffccff00ff0000ff00ff00ff000000000000fcfcfcfc
  | 1, 3 => 0xccccffff0000333300ff00ff00fc00fc00ccffff00ccffffffffffffaaaaaaaaaaaaaaaa00000000cccccccc0000cccccccdcccdcccdcccdfff0fcf0fff0fcf0
  | 1, 4 => 0xff00ffaaff00ffaafcfcf0f0fcfcf0f0f3f0f3f0f3f0f3f0cccccccc8888cccccc00cc00cc00cc00fcfcfcfcf0f0f0f0fffffcfc00000000fffffffff0f0f0f0
  | 1, 5 => 0xaa00aa00aa00aa00fcf0fff0fcf0fff0ffffffffffff00005555444455554444fa00fa00fa00fa0033003300ffffffff00ff00ff00ff00cccccccccccccc0000
  | 1, 6 => 0x33003300330033fefefefe000000005555555555554444ff88ff88ff88ff8800000000ffffffcc00fc00fc00fc00fcff00ffff00000000aaaafffaaaaafffa
  | 1, 7 => 0xffff0000ffffcccc00000000ffff0000eeeeeeeeaaaaaaaa8888ffff8888ffffaaaaffffaaaaaaaa000000ff000000fffff0fff0fff0f0f00707070707070707
  | 1, 8 => 0xffffccccffff0000fa00ff00fa00ff00ff00ffccff00ffccffff0005ffff0005ffccffcc00000000fff0fff0fcf0fcf0ccccccccc0c0c0c00303030303030303
  | 1, 9 => 0xfffe0000fffe0000cccccccccc00cc00ccccffff0000ffff0000555500005555c8c8ccccc8c8ccccffffeeee000000003333333300003333ff00ff00ff03ff03
  | 1, 10 => 0xff05ff05ff05ff05fcfcfcfcfcf0fcf0ff00ff00fc00fc00ff00aa00ff00aa000000777700007777fffefffe00000000ff00ff00f000f0000000fff00000fff0
  | 1, 11 => 0xfef0fef0fef0fef0000f0f0f000f0f0ffffaaaaafffaaaaafff0fff0f0f0fff000ff33ff00ff33ffffff4444ffff44445555000055550000cccc8888cccc8888
  | 1, 12 => 0xccccccccfafaf0f0fafaf0f0fcfca8a8fcfca8a8ff00f000ff00f00000ff00ee00ff00ee00000000fffafffa0005000500050005ffffffff00030003
  | 1, 13 => 0xfffffffc00000000ff00fc00ff00fc00ffffffff00000303ffaaff00ffaaff00f000ff00f000ff000033003300ff00ff030f030f030f030ffffcfffcfffcfffc
  | 1, 14 => 0xffff0000cccc0000ffffffff330033000000aaaa0000aaaa3333ffff33333333fcf8fcf8fcf8fcf8ffffffaaffffffaaffaa0000ffaa0000f0f0e0e0f0f0e0e0
  | 1, 15 => 0xfa00fa00fa00fafffcfffcf0f0f0f0aaeeaaeeaaeeaaee11111111111111110000000033333333f0f0fffaf0f0fffafaf0faf0faf0faf0ffffffffffffcccc
  | 2, 0 => 0xf0f0ffff00000000fefa0000fefa00000000000000ff00ffffffffcc00000000f0f0fffff0f0ffff0000ffff0000f0f000000000ffffeeeeff00fffaff00fffa
  | 2, 1 => 0x505050505050505ff0fff0fff00ff00f0f0f0f0fff0fff0ffffffff0005000500030003ffffffffff00ff00ff00ff330f0f05050f0f05050000ff000000ff00
  | 2, 2 => 0xffffffff00cc00ccff00ff11ff00ff110000ffaa0000ffaaffffffff03030000fcfcfcfcfc00fc0000ff00fc00ff00fc0000fffa0000fffaff07ff07ff07ff07
  | 2, 3 => 0xf0f0e0e0f0f0e0ef0f04040f0f0404044444444444444440000ffff0000ff00fcfcfffff0f0f0f0ff00ff03ff00ff03fff0fff0f0f0f0f0fffff0f0fffff0f0
  | 2, 4 => 0xf0f00000f0f0f0f00000000fefefefeffffffffffffff00ffffff000000000000ffffff00ff00fffffffff0fffffff0ff00ff00ff0fff00fff0fffff0f0f0f0
  | 2, 5 => 0xfafaffff00000000ccffccccccffccccfcfcffff0000000000ff00f000ff00f0ffff0101ffff0101f0f0fffff0f0f0f05555554455555544ff00ee00ff00ee00
  | 2, 6 => 0xffff000cffff000caaaaffffaaaaffaa00000000ccffccff7777333377773333f8f8fafaf8f8fafafffcfffcfff0fff003030303ffffffffccffccff00ff00ff
  | 2, 7 => 0xfafa0000fafafefafefa00000000ff05ff00ff05ff00fffafff0fffafff0ccccccccccffccccfffffffffff0fff0ffffffff000000330fff00ff0fff00ff
  | 2, 8 => 0x3333000033333333aa00ff00aa00ff0000ff000000ff00ff00fe00fe00fe00feffff0000fffa000000030003000f000fff01ff01ff01ff012222333322223333
  | 2, 9 => 0xffff0000000000000f0f00000f0fff00ff00f000ff00050f050f050f050fffffffff0000ccccaaaaababaaaaababcc88cccccc88ccccaaa8aaa8aaa8aaa8
  | 2, 10 => 0xff00ff55ff00ff5500f000ff00f000ffaaaaaa00aaaaaa00ffffffff01010101f000f000fc00fc000a0f0a0f0a0f0a0feeeeffffaaaaaaaafff8fff8fff8fff8
  | 2, 11 => 0xfaf0fafafaf0fafaf400f400f400f4000c0f0c0f0c0f0c0fff0fff0cff0fff0cfff0fff3fff0fff3fffccccc0000000000000000fffffcfcfff0fffafff0fffa
  | 2, 12 => 0x30303030f0f0f0fffaacc88ffaacc8800ff00aa00ff00aaaaaaffffaaaafafaff00fff0ff00fff0aaaaaabbaaaaaabbff0cff0cff0cff0caaaaaaaaaaaabbbb
  | 2, 13 => 0xa0a0aaaaa0a0aaaaf0f0f0f3f0f0f0f3ffff0000ff000000000700070007000700ee00ee00ee00eefefeaaaafefeaaaaaa00ffffaa00ffff5555ff555555ff55
  | 2, 14 => 0xf0f0f1f1f0f0f1f155550055555500550000ffff0000ccccffffccccffccccccffccffffff00ff00ff00ff00ff00fffffff0fffffff0ffff00ff005500ff0055
  | 2, 15 => 0xff88ffaaff88ffaacccccccccc00cccc5555545455555454ff00ff0fff00ff0faaaaaaa8aaaaaaa80000fefe0000fefeff004400ff004400fffffffa00000000
  | 3, 0 => 0xf0000000fcccc0000ffff3333ccccccccc0c0ccccfaf8faf8faf8faf8fffcfcfc00000000f5f0f5f0f5f0f5f0cccccccccfcfccccffffffff00001111
  | 3, 1 => 0xf0f0f0f0f0f0f3f3fffaff00fffaff00f000fc00f000fc00fefeccccfefecccc00ff00ff00cc00ccffffffff0505000088ff88ff88ff88ff0101ffff0101ffff
  | 3, 2 => 0xffaaff00ffaaff000f000c000f000cffffffffffaaffaacdcdcccccdcdccccff00ffffff00fff00f0f0f0c0f0f0f0c8888aaaa8888aaaaff000000ff00cc00
  | 3, 3 => 0x5555550055555500f0faf0faf0faf0fafffffffffcf0fcf0eeaaeeaaeeaaeeaaffcc0000ffcc00000101010101010101fffcfffcfcfcfcfc0f0f0f0f000f000f
  | 3, 4 => 0xffffffffccccffffccccccccccffccffffffffff0000ff00ffffffffeeeeeeeefffffcfcfffffcfcfffffffffcfcfcfc000055ff000055ff2222222222222222
  | 3, 5 => 0xffffff00ffff0000fffffffffffff0f01111ffff1111ffffeeeeeeeecccccccccccceeeecccceeeeffeeffeeffeeffeeee00ee00ee00ee00fffffff0ffff0000
  | 3, 6 => 0xccccc0c0ccccc0c0fffffffffff0f0f0ffffcc00ffffcc00ffffffffffaa00003333333333330000ffff0000ffff3333ff55ff00ff55ff0000ff000000000000
  | 3, 7 => 0xffffffffffffaaaa000000000f0f0000ffffffff00ff0000ffaaffaaffaa0000ffffff00ff00ff00fffcfff0fffcfff0f0fff0fff0f0f0f0aaaaa0a0aaaaa0a0
  | 3, 8 => 0x3333303033333030ffffcc00cc00cc000055005500ff00ff3330333033303330ffffaaaafafaaaaa000f0000000f00003333000033330000ffffffffccc0ccc0
  | 3, 9 => 0xabababababababab00000000ff00ff00ffccccccffccccccfffc0000fffc0000000000ff0000fffffefefefefefefefeffffffffffeeffeeffaaffaaff00ff00
  | 3, 10 => 0xfffcf0f0fffcf0f03333333330303030fffffffffffcfffc00000000000000ffffff0055ffff0055ffffffff050505053333333333003300ffffffffffccffcc
  | 3, 11 => 0xffff0000ffffff00ffffffffffffffaaffaaffffffaaffffffaa0000ff000000eeeeaaaaeeeeaaaafffff0f0ccccc0c0eeeeffffeeeeffffffffffaaffffff00
  | 3, 12 => 0xfafafafaf0f0f0f0ffaaaaaaffaaaaaafffff0f000000000ffffffffff000000fffffcf0fffffcf0fffcff00fffcff00ff00ff00cc00cc00f0fff0f0f0fff0f0
  | 3, 13 => 0xffee0000ffee0000000f000f00000000ffff0000fcfc0000ffff0000f0f00000ccccffccccccffcc000000000f0f0f0f0000000000ffffffffffffffffffcc00
  | 3, 14 => 0x55000000550000fffcccccfffccccc3232323232323232fffffffffafafafaffffffccffffff00ff00ff00ffffff00fffff0f0f0f0f0f0eeeecccceeeecccc
  | 3, 15 => 0xfffffffffafa0000ffeeccccffeecccc0033000000330000ffff0505ffff05053322332233223322ffff0000cc000000fffffffffffffff0ffffffccffffffcc
  | 4, 0 => 0xffffeeeeffffcccc00aa00aa00aa00aaf0f0fcfcf0f0fcfcff11ff11ff11ff11fefafefafefafefa00000000050505055550555055505550fcfcfffffcfcffff
  | 4, 1 => 0xeeeeeeeeee00ee000000fcfc0000fcfcffffffffaaaafffffffffffffffafffaffff0000eeee00003333222233332222ffffffff33330000ffccff00ffccff00
  | 4, 2 => 0xffff3333fffffefefafafefefafa000000003333ffffffffcccccccccccc3300330033003300fefefefefcfcfcfcfffffff0000000003333333300000000
  | 4, 3 => 0xeeeaeeeaeeeaeeeaccccccccccccfffffafafafafa00fa001111111133333333fffffffffcfcf0f0fefef0f0fefef0f0aaffaaaaaaffaaaa0000000000003333
  | 4, 4 => 0xfffffff0fff0fff0fefefcfcfefefcfcf0f0f0f0fffff0f0ffff3333ffff0000cccccc00cccccc00555550505555505055005500550055000000000000330033
  | 4, 5 => 0xffffff00fff0ff00fffffefefffffefe00ff00ff00f000f0fffffffff0f0fffffffffffcfffffffc0000000000005555f0f0f0f0fcfcfcfcf2f2f2f2f2f2f2f2
  | 4, 6 => 0xf0fcf0fcf0fcf0fcbbbbaaaabbbbaaaafffffafafffffafafffffffffff000000000003300000033aaaaeeeeaaaaeeeecc00ffffcc00ffffffccffffffccffff
  | 4, 7 => 0xffffffffcccc0000ffffffccffccffccfca8fca8fca8fca8ffffaaaaffff0000000c000c000c000caaaaaaaaaaaafffff1f1f1f1f1f1f1f1f3f3f3f3f0f0f0f0
  | 4, 8 => 0xfffaf0f0fffaf0f0ff00ff00ff33ff33fffff0f0fcfcf0f0eeeceeeceeeceeecfffff0f0ff00f000f3f3f0f0f3f3f0f0f0f0f0fff0f0f0ffff00ffff0000ffff
  | 4, 9 => 0xeeeee0e0eeeee0e0fffefffefffefffefcfcfc00fcfcfc0000ff00ff00000000ff00ff00ffccffccfffff0f0fff0f0f00000000003030303fffffffafffffffa
  | 4, 10 => 0x11111111f0f0f0f0f0f0ffffffff0000ffcc0000ccffccffccccccccffffffccffffccccffffffffcc00cc0033333300333333001111000011110000
  | 4, 11 => 0xffccffccccccccccaaaaffff0000ffffaaaaaaffaaaaaafffafafafafafa0000ffffffffffcccccc5454545454545454000a000a000a000affffffffff00ffff
  | 4, 12 => 0x303ffff0303ffffffffffff1111111100000000ffffff00fffcfffccccccccc000000003333000000000000fffff0f0fffffcfcfffff0f0cccccfcfcccccfcf
  | 4, 13 => 0x3030f0f03030f0ffafafa00fafafa00aaaaaaa0aaaaaaa0ffffff88ffffff88005500ff005500fffffffaf0fffffaf0ffff5500ffff5500ffeeffaaffeeffaa
  | 4, 14 => 0xffffeeaaffffeeaaffff00ffffff0000ffffffffeeee0000ffffaa00ffffaa00000000ff00ff00ff111155551111555500000000fff0fff00000005500000055
  | 4, 15 => 0xffeeffccffeeffccfffcfcfcfffcfcfcffaaffaacc88cc880505ffff0505ffffffeeff00ffeeff00ccccddddccccddddaaaaaaaaaaffaaff0000111100001111
  | 5, 0 => 0xfffffff0fffff0f0ff33ff00ff33ff000055ffff0055fffffafafffffafaffffffff0000fff00000ffffccccfcfcccccccddccddccddccddaaaaaaaabbbbbbbb
  | 5, 1 => 0xff00ff000000ff00f5f5f0f0f5f5f0f0bbaabbaabbaabbaa33330000000000000000000000ff0000ffffffff00550055fffafffafff0fff0ffffffffeeeeaaaa
  | 5, 2 => 0x505000005050000fefcfefcfefcfefc0000000033ff33fffffafafafffafafaffff0000fafa0000ffffffffffffffccfffffffffffffafaffffaaaaffaaaaaa
  | 5, 3 => 0xffcc0000ffcc0000eeee0000eeeecdcdcdcdcdcdcdcdeecceecceecceeccf0f0f0f0f0fff0ffffffccc0ffffccc00000000000000f0feeeeaaaacccc0000
  | 5, 4 => 0xc0c0ccccc0c0ccccffffffffffcc0000eeaacc00eeaacc00eeaaeeaacc00cc00ffffaaa0ffffaaa005050f0f05050f0ff0f5f0f5f0f5f0f5ffeeffeeffccffcc
  | 5, 5 => 0xffff3300ffff3300ffff2222ffff2222000033ff000033ffcceecceecceecceeffffffffffaaaaaaf0f0f0f0f3f3f3f3ffaaf0a0ffaaf0a0eeaa0000eeaa0000
  | 5, 6 => 0xffffeeccffffeeccffeeaaaaffeeaaaaccccccffccccccffffffffff000000ffffff1111ffff1111f0f0f5f5f0f0f5f5eeee0000cccc00000000000000550055
  | 5, 7 => 0xffff0303ffff0303cc00cccccc00ccccffff0000ffaa0000fffffffffcfc000011113333111133330000ffff00ffffffffffaaaacccc8888ff44ff44ff44ff44
  | 5, 8 => 0xaaaaafafaaaaafaf0000030300000303fffffafafffff0f0ddccddccddccddcc00000505000005050000333333333333ff22ff22ff22ff22cc00ff00cc00ff00
  | 5, 9 => 0x1155115511551155f4f4f4f4f4f4f4f4ffff00aaffff00aaffffffffffccff00fffffffffffffcfcccccccccffccffccfffffffffefefefefafafafac8c8c8c8
  | 5, 10 => 0xffaaaaaaff00000000000000ffccffcceeeeeeeeeeee0000ffffaaaaeeeeaaaaffffffff00000f0fffffffeeffffffeeffeeeeeeffeeeeeefafac8c8fafac8c8
  | 5, 11 => 0x55445544554455440011001100110011ffffffff00005555ff33ff33ff00ff000303000003030000ffffffffeeaaeeaaffffff00cccccc00000055550000ffff
  | 5, 12 => 0xffffaaaaff00aa00ffffff00ffccff00fcfcfcfcfcfc0000fffffcfcfcfcfcfc0055555500555555eeeeee00eeeeee00ffffffffffffeeeeffff0000ffff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x800700c180054090300707c1e5024070441800541d00c020041c50300d0080106d40903003068135024030081a00140901c190600150241701c02059409030030541450300400c0104d409048110400f50240e034020054090300b0280150240801c0601540400c02004005
  | 5, 0, 1 => 0x3003088010714090a4070400f50242800c0104d4090300d0081450240c05c0707d41d01c0309c0150242500801099425008010901b5030070880107940c08c070080150240c00c1f071409030020681e50741701c0200540700c22004005030040080107940908403060015
  | 5, 0, 2 => 0xa0030080106d42d01c030600150240c0540107940901c030600f5024250081409140901c030602c5024030600107140700c180041b50800700c1003d4090a0020041e50241200c1800540c05c070880150242b01c0200540900c15004005024290a80203d40901c180041e5
  | 5, 0, 3 => 0x242800c02051409030070d401501c030400f0d14090300d0041350240700c1805141d01c030041350243301c060c9409034020040050240700c3100540901c020581e5030030540106d409094020c02450240700c1604d40905c070600150240c01c020bd4090b82a0080f5
  | 5, 0, 4 => 0x2402004240d940901c0307c005074070080107940900c020581c5
  | 6, 0, 0 => 0x244400c0210c0061080e01c031040160244005c070080f60240c01c0104c3f6030020041c0f81b60240c01c0a0043d6024070640104c0060940700c020041b60240c01c3c0083b60240c0e8030081460240700c020e40060240c01c380081460240c01c190080f60302100c020041b60241200c0205000601c0300801000376
  | 6, 0, 1 => 0x305201c020041b60300700c021441b60240c01c031401f613c0c010030080160b40c01c1900801601c4e008010001b60240c05c071341460240e05c2a0080f602403008011300060240712c020040060240c01c4a0083b61142a124030080160240c01c480080f60240711c030041361180c05c070080161142a00c0104c1b6
  | 6, 0, 2 => 0x240c01c030e41360240c02c5d0080160800c01c0310401602425170020041c60245b150030080560240c048030501360240c00c021641c60240c01c5a0085960300700c0104c3760240c01c0203c2460305801c030041360240c140570781c60240700c020045660240c05c550080160305400c0104c1b60240c05c53004136
  | 6, 0, 3 => 0x240c110020142461080700c020046c60246b01c6a0080160240c05c69008016024170a86800801619c07008010786660240c194031901460246300c020040060240c01c110082c61880c184030080160382d05c2a0080160301701c020046060305f05c2a0080160800c00c020041c602407004130900060240317801070006
  | 6, 0, 4 => 0x240e048030401460000901c030600150380700c100043760240c110021d81e602407008140f8006030171d4020041b61080700c6d0080160240c01c740041e6024071cc5d0080560240c01c031c80160241701c011c40060240c084030082c60300700c011c01b60800c01c030082c60246f01c030080161b80700c6d004006
  | 6, 0, 5 => 0x248201c03204576024800cc070083260307f01c020047e60240c01c4e008146030030080f0701b60302e01c020041b60240c01c030047d60240c1f0070080160247b01c020040060240c150030087a60240e01c030403960240c1e4030080f6024070440104c00601c031a0011e01b60300700c740043460240c00801090776
  | 6, 0, 6 => 0x240700c1800489603003220020041c60242100c0104c0060800700c0104c0060240c05c870080160b40c048030080f60240700c01218006124030080107000602407008012140060240c084030080f603044008010901b60800c01c030080f600c0104c1c0001b603017048020041b60240717402210006024030080120c006
  | 6, 0, 7 => 0x2469008010780060300300801070906024031a0010707860245201c0104c0060240700c5104c0060240c148070080f60240c01c8f2380560240c01c1404c3e60b40c084030080160245201c8d0080160240700c022300060240c008010788b60b40c1e4030080160241701c020046c602403008140700060240c01c020048a6
  | 6, 0, 8 => 0x1b80c01c410043e603098048020041b60245b00c0504c1c60240c25c030080160240c05c0205096602407254020040060240c00c4d0041c602402004242500060304900c0104c1c60240c048020049360380700c100501b60240c248020043e60240c01c5d2101360240c00c0104c8360240c05c020049160241701c06004006
  | 6, 0, 9 => 0x24530e0020040060240c194a30501e601ca2124020040062840c048030080162800c124540080160243301c030041360240c01c0327c0160240c01c032301360240c00c020049e60300723c8e0041b60240c00c1404c1c60240700c020049d62700c05c0226c1c60b40c148070080160240700c682680160240c05c07264016
  | 6, 0, 10 => 0x30172ac020041b60240c05c120080f60300b12403008016024170a8020500060300700c0104caa60240c00c02004a960240e01c112a00160241729c02004006024072988d0080160240c0b8070080f60b40700c0205000603007294020041b60240700ca400400601c0300801000346024020501c0900060240e00c10004836
  | 6, 0, 11 => 0x241701c5e00400613cb100c020040060240700c022c00060243311003008af60240c00c020687760240c05c07008596000090a0030080151142a008010781b6030070080124c1b602417150020040060240c02c03008146024072b8020040060240e01c030408c62b4671940328c0160240e00c100501c60240c01c03008ac6
  | 6, 0, 12 => 0x240c048110045760240328c012dc00601cb600c020040060b40c01c030501360240c01c03008b560300700c0104c346024b400801078006024070f0020040060240c050130702460300700c02004b360b40c05c120080160240c05c210080160800c05c070080160b40c00c0203c1c602403008012c80060b40c0b807008016
  | 6, 0, 13 => 0x301701c0203c1b60240c260120080f60240700c68004716024072f40207800602407128020040060240700c02004bc60240c00c022ec1c60240c008012583e60240c00801090ba60240c00c021d87760240c01c020e41e6030b901c020041b60245b01c030081660240c008012e01c60240c048020501e60240c05c2a050136
  | 6, 0, 14 => 0x13cc300c020040060382d01c0304014602453138020040060380700c1000434601cb611c030080160240c01c030b057605c07124020040062b467048030080160240c00c0104cb2605c07004130001b60240c0080124c1c61180c1500300801602407174020c80060240c308070081460240c01cc1004c062fc0700c02004be6
  | 6, 0, 15 => 0x3280700c020040062840c00c020041c60240700c01324006030581940328c0160242a008010f80060b40c2601200801619c03008010706660240c32003008016030072d8030041360241701c02050006024c7008010781c6024c600c0200400602417314020040060240c01c3c0041360240c14c03008516024c401c03008016
  | 6, 1, 0 => 0x241701c68004786030d205c070080160240c00c740041c602417344020040060245300c02004d06024cf05c070080160240c01c11008ac60240c194033381460240e01c030ec5760240700cbb04c0060240700ccd0080160240700c9a050006024072940104c0060240700c0203ccc6008010781c0001b60240700ccb004006
  | 6, 1, 1 => 0x24da01c03008d960240e01c033601460245b05c070141360240c05cd70080160240735802004006024d500c020040060305f01c03018016024170041307000602417350020040060240c05c071340160240700801078d360301701c490041360240c05c0203c1c60240c01c0203c9360240c01c5d0c81360301701c02004906
  | 6, 1, 2 => 0x240c008010788363280c01c030041360b40c01c020049363800c01c030080160240c01cdf0081461180c01c0300814603007008013781b602407008510780060242503002004246024dd01c030080560240c0a80104c3e6024dc01c020040060240c0a4070081460240c05c07050136024030080136c0060243305c07018016
  | 6, 1, 3 => 0x240739403008056024173900200400601c03008010001b60301200c020043760245b008050781c62b46701c020043e60306500ca30501b60244001c020041e60305805c070081460240c00c02004e360300700c02004e2602480020070080560240c01c020c8e160300104c1e0701b60b40c05c020041c60240c01c8e004c06
  | 6, 1, 4 => 0x3b40c01c030080160240c3b00200424602407008010f80060000903003054015030033ac020041b60242a00c02050ba60240e05c0704014602403008013a80062b40901c0303c13603007008013a41b60300723c0a0041b60240c01c022301e60240c3a0070281460300700c74004e760240801ce60080160240c04803008396
  | 6, 1, 5 => 0x2438150020040060301714c020041b60240c01cf00080f60240700ca80048963bc0c05c070080160300700c0104c1b602412044020040062b42d01c0300413602403008010703660240700c7105000601c4700c020041b62700e01c030409b60b40c05c070080f6030ee00c020041b602445008010900063280e01c03040016
  | 6, 1, 6 => 0x30070080107834602492008010780060240700c020b00060240c01c0104c3e601c02004240001b60240c01cf30081460240c01c03134ac61180c02c030080160301200c020501b60240c05c07008bb60800c01c031a00160240705013078006024f23c403008af60240c1940328c8c602403008010700060240716802004006
  | 6, 1, 7 => 0x240c01cfa008016024073e40104c0060240c048110041363e0f701c0310401603058200070080160244700c020041c60240c01c190081463d80700c0104c00603003008011301b61b807104010780060240700c3b04cf560305801c020043e6024450300104c2460b40c01c020501e60240700c013d000601c4917402004006
  | 6, 1, 8 => 0x300700c020050160240c400030080162b46705c2a0080160240e01c100043e60240c01c4800814601c11008010001b62840c05c070080160240c05c02004ff601c0310401000fb60240c01c5a00413619c1701c020046662b46700801070246024fe01c020040060240c008fd0042460240700c573f00060300700c22004fb6
  | 6, 1, 9 => 0x24070e002050006024032f402070006024033ac0104c006030071245d0041360240c05c071d00160240c048030088c60240c00c020e41c60240c01c030b01360240740c02005026024f23500300805603007004130901b6030030080107037631c2d048030080160305800c020041c60240e05c2a0081460243305c07008146
  | 6, 1, 10 => 0x3007008140f81b602407128020ec0062800741c0200400602407008bb07800613c09008010900060240e01c5a04001602407418380080160240c3b8030080f6024170a802004006030c300c020050564100700c020040060240c28c01078b760240e04811040016024070f0020ec00602407288020040060245b01c02014246
  | 6, 1, 11 => 0x245b01c110080561245400c020040060b40c3b803008016030030080120c1b60301701c020050b60240c428030080160240e01c030402c60241714c0104c006024110080107000614807008010001b601c03008510001b60307b01c020041b6030070440104c1b602407008014240060245300c020510860240c02c03008016
  | 6, 1, 12 => 0x240c01c0a004c060800c01c03008146024171a4020040060cc0700c020041b60240c440070080160240c01c022110f60240e01c03004bc64100c01c030041360247c1a4020040060245400c020500060240c1e4030081460240c05c070180560240c438020043e60240c01cf014057601d0d008010001b64300c05c07008016
  | 6, 1, 13 => 0x305201c0104c1b64500c01c030080160305400c020049060306144c030080160240c008140703e60240c00c020051260240700c020051160242501c030081460305805c2a0080160240300801070d360244001c020043e603807044100041b60b40c0480300814613c090300104c2460301200c020043460240c08403008146
  | 6, 1, 14 => 0x3002004242501b60240c174022101c60247c01c020040060240c45803008016024070a8110080f60240700c020ed1562b40901c0203c1e603049150030041360305201c490080160301701c060041b60240c0440104c1c60240e0a8020043e6024070440203c006024450a8030501360243301c020043e60244400caf04c006
  | 6, 1, 15 => 0x251901c020040060b4070440200400631c2d00c020041c60240e01c033340160240711c0300884602407040010788960240c150030501360251801c6a0080160241701c020040060240c29c030083b60240c148070081464100e01c03040016030074340104c1b645c090300200424602407138020500060245b14807008056
  | 6, 2, 0 => 0x30170a8020501b60241701c47008016024450a0030080160240711c031405760240c01c1103c1360245300c020051c60240746c02004006030020501c0901b60240c468030080160240e044100041c60243300c020041c62700c1940328c9b60240c00c022301c601c4900c020500060240c0080120c26601c03050130001b6
  | 6, 2, 1 => 0x24070083b078f56024172d0020040060300700c020509060240700c680507861180c01c0300801603017150020041b60240c01c8f3041460240c484030080160252001c020040060240c01c020051f60240c05c7500814617c1701c020040060240c00c0203c8360240c01d1e0081460240c01c031351d60240c00801078ea6
  | 6, 2, 2 => 0x800c01c030400160240c05c070083960b40c00c020048360240c1100205024602403050130700060240c05c120081460301701c02004376024f20a80300805603003008012c81b603007124030501360249801c02004006024030080148c0060b40c01c11004136280090300b00801602522020070041360240c0b807008146
  | 6, 2, 3 => 0x305f05c070041360248201c033600560300700c02004606024071cc030080f60b40c00c020501c60300328c012dc1b60300300801070346024070080149c0062700c048030089b60300700c020052660245b01c110080f6495240a803008016030a2124020041c63280c048030080160241701cbd0080060240e01c110400f6
  | 6, 2, 4 => 0x5c020041c0001b60240c01c573f01e602518020070041360240700c0504ccc60240c01c030092963d80c01c0104c1e62b46701c0104c1e60240700c022b00062b409048030080f60386701c032a00160252800c020040060382d01c110400160243305c2a00801602417020070080f60240c01c020b01e61b80310401070006
  | 6, 2, 5 => 0x252b01c03008016024074a8020040060300700c013241b60240c01c8f2381460240c0f0020041c62840c150030080160300700c0203c3460302a008010f81b62b42d048030080160240c008010910560240c01c020c90f60240c260120081460300710401078fb60240801c5d0080560241200c100048960300723c49238016
  | 6, 2, 6 => 0x1c031d0010001b60240c01ca50081460244001c110080f60240c200070183260240c05d0e00801602403008bb0700060240c01c032b01360240e01c113600160240200424000ba60240c2f4020781c60241701c02004d360240c21c03008016030072940104c1b60300400c020050560000901c03008165030b600c020041c6
  | 6, 2, 7 => 0x240c01c020509360245b05c020141c62b46701c38008016030030080136c1b603017124020041c62700c01c0226c3e60240c05cab00814603007358020041b6030d500c020041b603017004130701b603017350020041b60240c05c020048360240c01c1900801601d2d00c0200400602407044810080160240c05c020052c6
  | 6, 2, 8 => 0x24070e002004006024034c00200400601d2f00c020040060240e01c03040ac63280c00c020041c60243305c070080160240c05c070088c6024070f00104c0060245300c021440060240c00d2e0049460240700c060040060240c01d2a00413601c03040012241b6024450a8020501e602444008af07800631c2d05c07008016
  | 6, 2, 9 => 0x2b40900c0203c1c603007008010f81b60300700c0104d3560240c2e4070081460240c01c034d0146024074cc0200400601c020501e0001b60240c048030082c602425008010781c60240c01c030600164100c1940328c0160253201c020040060243a00c0200400603017390020041b60240c01c0326401601c03008014c4006
  | 6, 2, 10 => 0x300700c0104d3160241200c0104c006024170205300801603012044020041b60240c048030080f60240e01ca80041e602403040010708960241701c1404c006024470e8030080161140c008010901b6024a700c0200400617c3305c070080160253701c020043e60240c110af04c1e62b467150030080160240c01c03009366
  | 6, 2, 11 => 0x240c084030080160800c01c030080160240c01c9a0041e60240700c5e0040064e40c01c0300801603007050130781b60b40c05c070081460240700c100b08960301701c020043462700700c9b04c00602417248020040060246500c6400400603003008010701b603038150020041b602403008014e00062b42d00c020041c6
  | 6, 2, 12 => 0xceb008010001b60240c00c0203cdb60240c4f4030080160240c01c111900160253c020070080160240c01cf00081460240c01c034ec0160300700c020b01b62700c0089b0702464100c048030080160245b01cf00080564e80c160070080160b40c048030080161b81701c41004006024020501e0700060313216007008016
  | 6, 2, 13 => 0x30074f83800801601c03004130001b60240c01c02050de60301701cb60080163d80c01c030081460b40c00c02004db603007124020050f60240713802004006024030083b070f560240c05c02004b260240c0841900801602447150030080160800c01c190080160240700c1003c8962700c05c2a0089b60240c29c03004136
  | 6, 2, 14 => 0x240c01c8f0281460240c0a003008016030170a8020041b603049174020041c602407004130f80060240c00c020b01c6030070e0020501b60240700c020ed3f60241701c022ec0060240c01c0203c3e60300723c4902801603058150030080160240c050130781c605c53008010001b60b40700c100048960240700805078cc6
  | 6, 2, 15 => 0x24073e8020040060b40c01c020043e60240c01c022b01e60240c00c573f01c602403008af1dc00601c4712403008016024cf01c030080160240700c68008516030ee124030080160240c048110080f60240c00ceb0081461b80c104010781c60240c01c030514062b46700c0104c1c602407418030080160240c01c02050e96
  | 6, 3, 0 => 0x240700c021e80063280c05c070080160240c01c031340160240711c0300814603011008010701b60240c3b8030081461142a00c020501b60240c01c011c41e60300310401070fb60240c00c02005446494090300200424602417008012580060240c01c5a0080f60254305c070080160240c01c020054260240c50403008016
  | 6, 3, 1 => 0x240c05c530081460240700c0151c0060242800c02004ba60246528c010780060244400c025180060240c0a4070045760250000c020040060b40c048110080160243301c030180160240c084110080160240c1e4030085960800c01c1100801602403008015140060240700cd800489602403004130700060240c01c11008596
  | 6, 3, 2 => 0x2407008012f01e60304900c020044c60240c3b8030087a60001d01c030080150240c00caf04c77602407008140900060240c01c030094a60240700d490040062b40905c070080f64100c00c020041c60800c0840300801609403008010701b60240c200070094861080901c030080f60240700c2c04c0060305400c020501b6
  | 6, 3, 3 => 0x380700ca80041b63e00901c030400f60240c00c020504c613c6100c0104c0060254d00c0200400602407008015300061082d01c030080160240c01c031e81360240700c0f04c0060240b00c020040060241701c10004896030070440203c1b6030071d0010781b652c0901c031a00160240c05c0104c9660b40c01c030082c6
  | 6, 3, 4 => 0x255001c020040060300700c9a0041b60b40700c0104c0060240c05c2a0080f6000090300d0080154880801c020041b61080700c0104d4f60240104c1c0900060240704402050006024170a88d0080160240c0080f0702460301701c020041b62b42d05c070080160240801c020054e6024450a8030088c60240c1505d008846
  | 6, 3, 5 => 0x253224802004006270070089b0780060b40c0080107024602407334020041e60240c17402004b260240e01c030407a60240700c020ec0f60240c2d0030083b60240c01c5015c3e628007124020040060240700d510080060241200801078006024170a80104c0060240c01c1404c24600c020501c0001b63e02d01c03040016
  | 6, 3, 6 => 0x5500c01c030080160240c1ec070081460300354c020041b60240c01c110501360240c01c020515260240c29c020041e60240c01c020049360245b1ec070080560240c14c020043e6024c201c020040060240c04803008ac60b40c05c2a0080160240c0440203c1c60241701c020ecf563280c4a0030080160240c01c0104d4c6
  | 6, 3, 7 => 0x240c00c02005566025502d0020040060240c110030081a6030a212454008016024f20a8030095562800c01c490041360304900c020501c60240c0480104c1e64600801c020041b603003050130701b60b40c044020041c60240c00c020508360309801c020041b6024073c081008016024a700c020ec0060245201c02050006
  | 6, 3, 8 => 0x240c05c0715cfc60240e01c110401464e87f01c020040060240e01c032a00f60243301c030081462b46705c07004136024170a8020048960246500cce004006030b60e8030080160245b01c0303c136024173ac020040062700c01c9b04c1e60240c194640041e60240c560070080160240c05c070082c60240c05d57008016
  | 6, 3, 9 => 0x2b467008010781c60b40c01c110080f60240c05c070181460300700c011c41b60242901c020040060241701c0104c0060240c148070501360240e048100041e60315a05c070080160301701c41004fb60300700c022b01b60300700c020055960312800c020041b60305f05c020041c6024f2030020042460240c01c031d0016
  | 6, 3, 10 => 0x24e801c0a0040064100c05c07008016030b6150030080160240c570070080161940328c010001b63e06701c032a00160240700c4d0500061601701c020040060251901c0104c0060240300805070cc602403008010709d60240c00814090946494671d4030080160240c56c070080160240737c020040061180700c02004006
  | 6, 3, 11 => 0x246900c020040060240c584020043e60240c0a4070041360240c00c022b01c60300700c020503460240c01c0300960618403008010010560240757c02004006024071cc030087a60240c01c030180560240700c3b1c4f562700c01c380089b64e80c1fc070041360240c578030081460240c01c0104d5d64300c01c03008016
  | 6, 3, 12 => 0x240c05c020056560300700c060041b60240c05c54008146270450a8030089b60240700c025900060304900c02004b260305805c070041360255829c0200400603807040010781b60240c008af0787760241758c020040060240c01c0300962603017124540080160240c260070080f60241701c020045660800c01c03004576
  | 6, 3, 13 => 0x30070e0020041b62700c150030089b60240e0a4070400160242a00c0104cba604803008010001b6024070080159c0060243c008010700060b40c260070080160245b1940328c0560240c00c02050b260240c4a8020041c605c07008140001b613c61008010780060240c59803008af6024070080f0780060240c24802005426
  | 6, 3, 14 => 0x30031d0010701b60240c01c030054060b407008010780060240c00ca3050b760240700c025a00060240c1a4030041360244a0080107000602403008012f01c610807008010794f60240c01c060043e6030e8160070280160240c4a0030080f6024073cc020040060306100c0104d0560242500c020049660303a00c020041b6
  | 6, 3, 15 => 0x2407120020040060240c008010916b60301701c490081460301701c1404c1b613c0c1840104c1e6024075a8030080560240711c030080160240c01c0f04c1e60b40c01c03008ac60b40c4a0030080160240e040010781c6000090300700c1f502407064020040060240c194031900560240c05c070047d60240c11003009696
  | 6, 4, 0 => 0x2403334020041c60b40c01c0104c1e60240c0a8020503e60245b048030080560306500c640041b603003008014c41c60396d01c03104016024b400c020040060240c05c5300801603012124030080160240c01c020056c60301200c0104c1b60241700814070006024074a80104c0060240c56c2100801617c0700c02004006
  | 6, 4, 1 => 0x245b05cd40080560381200c100041b602407174025bc00601c020043e0001b60240c01d6e008016030d5124030080160245b01c0203c1e60240c05cd10081460240e01c1003c1e60240c01c19004136024c701c020043e60240c01ca50501360000c01003008015030020501e0701b60300700c10004346270030089b070006
  | 6, 4, 2 => 0x241200c0203c0060257101c02004d060240e0a42a0080160243305c070041360240801c030080f60240c01cd60081460240c354030081460240c05c1404c1c603007138020041b602403008015c00060240c05cd40081460241701c02014cc60305f01c030041360240c01c480041362b4671e4030080160240700c024d8006
  | 6, 4, 3 => 0x2407268010780060240700c0216400600c020041c0001b60240c00c5e0041c602440008010781c60247900c020040060240e01c190400162700c00c9b04c1c60240700c10050896024071405707800602407044020040060240c2d0020056c60240c00c02050db60382d01c100041e60240c05d720080160240c048030087a6
  | 6, 4, 4 => 0x308001c49008016024020041c0f80062b46714807008016024450a8030080f603007124020043e60245300c0104d086024210a80300801603007004130f81b60240e01c48040016030491505d0080160240c05c07008ac60240c194ce0041e60b41200c020040060240c05ce40081460242100c020040060800700c02004006
  | 6, 4, 5 => 0x245400c0104c00602445030020502460244001c0203c1e60245201c020040060240700c0214400603017008012581b60240c150030080f60240e01cd80041e60240700c680057565d00c01c031040160257300c020040060241701c022c00060240c01c020503e60240c0480303c1360245b01c020143e6024a700c0104c006
  | 6, 4, 6 => 0x240c01d770080160240c01c4d0501e60240c01c110083960240c0840300413602407434020040060800c01c030041360244e3ac020040060240c048110081460240700c025d8006410450a8030080160240c01c03164136030490e05400801603003004130701b601c030080f0001b61142d0a8030080160240c00c02004836
  | 6, 4, 7 => 0x301701c740041b60240c004130703e60243301c030080160240c05c070097b600801070240001b62b46705c750080160240700c020057a60b40c150030080160240c5e4030081460240c01c5a0081460241701c02004bc60240c0e0540081465e00c05c070080160306528c010781b64956d184030080160b40c04803004136
  | 6, 4, 8 => 0x240c01c030097d6024171d4020040060240e01c03040596024033ac0205000603803040010701b6024071380104c00603061008010790560240700c011c00060242a00801078ba60240c05d7c00801605c2a008010001b603007008140901b60245b048030080f60240e048030400f6000090940200424500009030030081a5
  | 6, 4, 9 => 0x1c4900c0104c00602407004710780060240c01c030081660240c00c021e81c6024030080f0700060242e01c020040060240700d7e0040063d80c01c030501360382d0480304001601c03008010009060240e084030400160240723cc10040060300700c0f04c1b60800e01c030400160300b00c020041b6024c405c07008016
  | 6, 4, 10 => 0x240700c1404c0060300104c1c0901b62701701c0226c00603007044020501b60241701ccd0080160240c0080120c24617c3301c030080160240c01c480088c60301701c0200531602444008010900066000c01c03008016108c701c0300801602417048020040060257f00c020040060240700c4d0040060240c01c95008016
  | 6, 4, 11 => 0x240c14c380080160240761002004006030170a849008016024a2008010700060b403008010700060245b008050702460240700ccd26801603012008010781b6030170a80104c1b610803008010714f603183148070080160241714c0205000602407608020500060740700c020046660241714c02004d060240c01c03604016
  | 6, 4, 12 => 0x240c04402004836024dd05c070080560240c00c0f04c1c6030c201c020041b60240c0b80700413602407008010786c60300700c0104c9060240c05c2a0081460240c05ca70080160245b05c2a0080561b80c01c030880160305f05c070180160300700c020043460240700d850040060249200c020040060380700c1003c1b6
  | 6, 4, 13 => 0x240c01c0361801605c07008010001b60240c05c071780160305201c020501b60249804802004006024071cce60080162700c05c0726c1360244001c110080160240740c020053f60301701c02004e2602440048030080f60240c1100104c2460245300c020051560248201c030400f63800c05c0700801613c0903002050246
  | 6, 4, 14 => 0x240e00c1003c1c60240e0b8070400162800c124020041c60240c2d0020041e601c03268010001b60240e01c033600560242500c020048360b40c00c0104c1c60b40700c0203c00603049150030081460240c01c110088c60240723c8e0040060240700c012f07160240700c0203c6660240c044020501c60240c01d82050136
  | 6, 4, 15 => 0x382d00c100041c602453008010f80060245300801079086024f101c110080160380700cd80041b6024172ac020040062b46705c020041c602407008012e00060b40700c0200466602407294020040060242500c020501c60240801c020058760245b00c0203c1c62700c0089b0781c6024b400c020ec0060306500cce0041b6
  | 6, 5, 0 => 0x240c0480203c1e602433148070080160240e01c030600160240c14c4e0080160240e01c032a01460000c01c030880150300737c020041b60b40c01c0303c136024a7008010780060240c008140907760240314057070006024070080124c0062b41d01c030080160240700c020058860302901c020041b60301701c0104c1b6
  | 6, 5, 1 => 0x240700c014d00060240717801078006030e801c0a0041b60240c01c032681462840700c020040060240c01c021641e60b40c01c1100814602522020070081460255801c0200400603007044020043460240c01c03004c96024030080155800602403268010700060254301c030080162b4672e4070080160240c00c020c01c6
  | 6, 5, 2 => 0x2403008016240060240c01c0104c9360244400c021d80060240c048190080160240c020070180160240700c740040060240c154020043e60382d01c030400f60242501c020041e60a803008012e81b60381701c100041b60b40c048020041e6024b901c020040060240c084020041e60240c01c032ec1360800c01c020041e6
  | 6, 5, 3 => 0x24076300304001619c0700c0104c6660240c00c4d0501c60240c0080162c2460240e0b82a0080160305805c020041c66280c01c030080162840c3b80300801601c03004710001b61180c00c020041c60240700c020ecd360244000c0203c1c60240c01cf3008056024450a80104c1e60240c05c070087a60241701c0203c006
  | 6, 5, 4 => 0x2407064100048960240e01c1000493602403634020040060244001c030083b6030073cc020041b61080700c9a0054f6024030080122c0062800903002004b26025180200700814601c0104c1e0001b60b41701c02004006030020042406d0560240c260070081462840c01c030041361081701c020054f6030070080f0781b6
  | 6, 5, 5 => 0x24071a0010787860382d01c033600160248001c020c80062840e01c0304001602403004710700060240c4a0030081460240c01c0307cfc60240c21c020043e62807f01c0200400603007064020041b60245b4a0030080560240c0a4070080f60240c05c0703c1360240c05c0b0080160258e0a803008016024073c002004006
  | 6, 5, 6 => 0x240c01d8f0080160252a008010700060301d01c030080160240c0080159c1c6038170a8020041b60cc1701c020041b60240104c1e0700060240c01c4d0041e603017008140701b6024073e40200400602407008013780060b40c0a4070080160240c0080f0781c63d80700c020040060b40c05c070041360240c01c031c4146
  | 6, 5, 7 => 0x240c01c020059260b40c008010781c60305f01c020043e60241701c0200511601c38008010001b60800c048030080160245b05c070080f60246500ca30500060240c01cf00041360242500c020c01c60240c048030085960240e05c070400f60305400c020053160245b01c0504c1e60240700c020ed9160319000c020041b6
  | 6, 5, 8 => 0x2407044100048960241701c5015c00614c03008014201b60240c200070c81360382d05c070400160240c064020041c60244400c025a40060240c2d0020043e60240700c015000062800c1fc070041360240c01c030082c62b40901c110080f602407008013a400602403008010706c60246900c0104c0060240723c0a004006
  | 6, 5, 9 => 0x240740c02004d060243305c020041c60240c01c020059660241701c9a00400665409030020042460301200c0203c1b60240e01c100501e60305f00c020041c60240c01c190082c60240e01cf0040016024ee00c020040060240c01cbd0083e60240c01c036500160259300c020040060240c01c0104cde602407008010fc006
  | 6, 5, 10 => 0x4e80c01c490080160b40c01c0203c1e60313201c4900801615003008010001b60303a124030080160307900c020041b60241714c0200400603007008016601b6030071243800801602407608020040060240c01c030181460240700c0104c0060242100c100048960800700c10004896024030080165c0062700c148070089b6
  | 6, 5, 11 => 0x1600700c020040060245b01c380080560240700c02058cc6
  | 7, 0, 0 => 0x2800901c0300814001c094900c05c070080170240c1945d00ca3005c090380c01c031a00170240700c5000801001c090381200c020040070240c01c030080f225c090300700c02004b8700009030070e0020518090300700c020059a700009030032f4020718090308005c070080170240e0200700c02005c0900c020041c0007870240c6640700c02005c0903007008a30501e7
  | 7, 0, 1 => 0x240c01c0236001079c090300700c020519f72b40901c0300801001c090319e00c020041c71b8090301701c02005cad0256d01c03008017674090300700c02005c091100700c020140070240700c0104c00225c4f0240c01c030041370240c01c0367002051d25024450a8030080170240c01c03008141e1c091140c0a8020041e70240c1944400c02005c090319b11003008017
  | 7, 0, 2 => 0x240c01c0300801685c2d0300700c020048970306701c0300801199c094600c01cf9008017024451000700c02005c0931c0c01c020041e70240c01c8f1740104dcad19c0700c0228c0170240c01c8f39802005c09030f705c070080170240c11003008012ddcad4606701c030080170240c1102a00c02051c0903003004136801c70004f0240c0080109180901c030089a004007
  | 7, 0, 3 => 0x300700c020049406dc094880c01c03004137108090301701c02005c0c01c020041e0001b702482030073c002005c000240c044020041c60241701c0200414001c00024450a8030081460246705c0700801001c091140c00c020501c70000911003008af0018000305201c020041b668ca10300700c02005da20240c01c030041370240700c0200477001cf80300700c020041b7
  | 7, 0, 4 => 0x308017c1701c02005c4401c03008010001b7030070a8020041e06dc096a00c05c0700801769c090300700c02005c090300700da60080170240c01c0126c13079da50240700c020040070000c1245400c0200580901c4700c500080170246501c0300814001c091140e0a8030080170240c1944400c64005da40240c05c07008017024450300700c02231c090300b01c03008017
  | 7, 0, 5 => 0x280090300700c1404dc000240c15003008146030071247300c02005c090300700c020510870240300801070003d5c090380c048030041370240c01c03008016b5c0c01c020041e06cbe713c090380700c10005c420240c01c03268017280090300729802005c09030076b0020041e70240700dab00801001c09031aa00da90080170000c01d0d0080106d8090301701c8d008017
  | 7, 0, 6 => 0x240700c8100801001c0e01c03008010001b72b4090300700c0104dc0923c5400c020040070240c05c0717402051c090301701c0104c0070000700c020500006d8000242500c020041c60240c01d1300c02005c09030070e0020041b7025af0300700801079c090304401c030141370240e0305400c02005dae2b46701c030080172700900c020041c001c090300717503008017
  | 7, 0, 7 => 0x2518030ee00c02005c090300700c0104db37024453c40700c02005c090301702007008147038070a8030080106dc090301701c030080f70240c01c030080a051c096c80c01c030080170240c0485d00c02005c09031b101c030080170300700c020501c06dc090300700c4d0081470240c00c020041c6c1c0c00c02040010701b70240c01c7300c02051c0c23c03008010701b7
  | 7, 0, 8 => 0x240700c026dc01001cf80240c01c5a0080170240c05c070041404dc000240c01c110080f60240c19c1701c0104dc090317101c03008017000090304400caf04d9b60240c01c030080170240c0a80300801415c0905c0700c0104c0076b80901c0300801001c09030f101c030081470240c01c03004131ddc0e01c030080106cbe76d40c01c030080106ddb40240c01c03008017
  | 7, 0, 9 => 0x240c6f00700c02005c090385b048030080170245b0300700805079c096ec0c0a8030080171b80901c020041e001c091142a00c020041b70304401c030041306dc09031ba01c030080170240c008010781c001c096bc0e01c030080170240c6e40300801071c0903003008016e01c70240c1940700c1404dc0901c03008010013f70248201c0300801001cf80240c00c020041c7
  | 7, 0, 10 => 0x245b05c0700801001ca00301701c020041b7270090300300413071c0903003008010708370240c01c03008016f9cad0240e01c030400176f4090300700c02005d3a0240c05c07008147494090300700c02051c090301701ca20080170b40c05c0700c02005c0903003008010712c70240c05c070083b005cf8024f701c030080170240c01c0300814539c091100300801070007
  | 7, 0, 11 => 0x240c01c032040104dc0e0300700c0104c1b70240700c0200471001c090306900c02004007024f20300700c02555c090308f150030041370240c150030080106dc0903002004140781c70000c01c030501306d8000b40c01c110080160240c19c020041e071c0901c0300801000fb70240c01c380080126dc0002522020070080160240c1480723c02005dbf0240c05c07008017
  | 7, 0, 12 => 0x240c05c0700801225c090300700c023381470240e16c0700c02015c090301701c02005c270240c01c0104dc1079c0723c4900c020040070240c00c02004d9071dc00240c05c070080172b40c01c03008012f9c0903007008013f01e70240e00c020041c001c0e03007124030080171080901c020041e001c090380700c4100400713c090302a00801079c000240300814070006
  | 7, 0, 13 => 0x240c01c0300413711c0901c030081005000703017194070080106dc0901c8f00c020500070240717403008af001c0914c0700c02004007024820300700c0104dc0901c02004130780070240e0301701c0115dcf80240c01c030080f70240e0300700c02051c094600e01c030400170240c11003008af1ddc0970c0c01c0300801716c0c01c020041e06ddae0240c01c03004137
  | 7, 0, 14 => 0x240c01c0300801715c0968c0700c020040070240e16c0700cd8005c0740c03008010001b70240c01c0300801001c6e0240c01c030401470240c5b40700c02005c4f0240e0a8030080170240c1100300413071c9c0240c01c500081e70300801c030080106dc6e0240c01c0104c1e70000c17c1701c020058094600c11003008af7024450a8030080126dc4f0240c00c020501c7
  | 7, 0, 15 => 0x3e02d0300700c02005c0916c0700c810080170240c01c03008d8015c0e16c0700c020041b70240e01c0304001015c0900c02004570700070240c01c03004133edc002b46701c020041e60240c01c0300801471c0901c03004af04c0070245b0301701c0104dc0903017720070080170240c01c5d008010f9c000240c05cb40080160240c01c030041371dc097180c01c03008017
  | 7, 1, 0 => 0x240e0300700c021e9c090380700c0203c007025cd01c0300801001d950240c01c020041e70240c3740700c02005c0002518020070080160300723c0300801241c09031cc05c070080170000903003050130718090300700c02005cb70000901c03008053318090305400c020049b70240c01c020041e199c090300772803238017280090301700801071dc90240c01c03008017
  | 7, 1, 1 => 0x300700c0228c1406dd3a0300700c020041b70240c2000801c02005c093c8450a8030080170240c01c0300413745c0c01c8f12403004137000090301701cbd0099d00240700c020040074600c01c030081406dc090300700c02005057024450300712802005c090380c00c0104c1c7030070e0030080106dc090300700c0273c01701c03008010001b739c0905c0700801000787
  | 7, 1, 2 => 0x240c01c4700c02005c090300723c03050137025a3030ee00c02005c0903007174032bc1370240c00c5000814071c090305301c030041371140c0a8030080106dc0916c0c008010781c70240700c6d00801001c090308001c03018017024070083b0041e001c0901c0300814000cc70240e01c2a00c0203dc09030e81940328c01702403008010700006dc092080e01c03040017
  | 7, 1, 3 => 0x270090300700d9c009c0974c0c01c030080170240700c6800801001c0968c0c01c030041372b4090300300814071c090301701c031405770382d01c0300801001d3a0240c01c020043e70300700c023600106dc001b80c00c410041c60240700c02004002e9c090380700c02004667748090300700c02005c0c01c03008013001b70240c05c0700413681c090300739403008017
  | 7, 1, 4 => 0x25d80300700c02005c4f0240c05c650080170240c75c0700c02005c6e0240c01c031a00170240c01c030ec011c5c0901c2a00c680080170240700c020040f001c090300700c0104dd670240c2d00300801001c0940c03008010700070240c01c03008a8051c091140c05c070081470382d01c2a00c02005dd50240c01c030080170240c01c0300801751c000240c01c03008ac6
  | 7, 1, 5 => 0x241701c02004003d5c9c1140c01c030089b70240c05c5300c02005c0903007008010900070240c7700700c02005dd00240c01c030041370240c01ddb00801079c097680c01c03008017025181000700c02005c0c01c030041306dce70240c01d0300c02051c090380c01c0303c1370000c05c020041c06d8090385b00c020041c70240c01c0376402005c090300300814070777
  | 7, 1, 6 => 0x30071d4030080106dc0903007780030080170240700da900801001c090300300801070b274e8090300300801071c000246500ca30040062700905c0700801001c090304900c020041c7025180300300814071c0700c020040006ce77024030080126c1c001ddf0300700c020041b7778090300700c02005c0903003004130701b7025dd01c0300801001c090300700cbd008007
  | 7, 1, 7 => 0x240c01c030083b331c090300700c0104cba72b4093c40700c02005c0901ce600c020040076d8090305201c02005c090300700801050247025a30380700c10005c0c05c07008100041b70240e0300704402051c0c05c0723c020041b70000901c3c0080100180914c0300801001087024454902a00c02005c09030e805c07008147024077840300801001c0905c070080a004007
  | 7, 1, 8 => 0x24c70300300801071cf80240c05c070080170240c1100700805079c09031e201c030080170240c01c030040f04dc09031aa01c030081470000901c4a008010018000240700c02004bc60240c4f00700c02005c090380c048020041e70240c01c031a00104dc0c01c1200c020041b70240c00c02004c0071c6e024450a8030080170382d0300700c0104dc0901c5d00c0104c007
  | 7, 1, 9 => 0x1b80700c020040006ddae7940c01c030080177900901c0300801001c0978c0c01c380080170240c05c2a17402005c000240e01c100041e6024171100700801001c0c00c020041c0001b7024f20300700c02051c6e0240c150030080170240700c5e00801001c090385b01c030080f7024f216c0700c02015c090301701c02005b870000c01c031d00106d8090300704402004007
  | 7, 1, 10 => 0x240c1940700814079c0901c7300c0200405703003008010701b2f9c000240c110022bc1e64e84f0306100c02005c0903003008010718b70240c00dac00801071c0903007008010787770240c01c1100801051de80240c01c030080170240c79c0300801071c9c0240c05c070041371140c01c030080106dc0903007008410043e70240c00c0126c13071c09031e601c03008147
  | 7, 1, 11 => 0x240c01c03008017a5c4f0302a00c020041b70244414c0300801001c090301701c02004d972b4090380700c02005c090300700c02004d370240c05c8f00801071c090381701c02004007024170200700801015c090301701c020058770304401c020041e06dc0e0b45b01c030080170240c01ce600c0104dc093680c01c0300814703003008010701b415c000241701c02050006
  | 7, 1, 12 => 0x901c03334020058093c80c3500300801727009030020041e071c0901c03008012100070240c4c80728802005c0c01c03004137041b7000090313201c0200580c01c03008013f01b70244503007008010f9c0900c020041c2580070240e01c030400103dc000241200c020040060240c01c0300801245c090316601c030080171080700c020040006dc0916c0700c68008017
  | 7, 1, 13 => 0x240c01c030080167dc090300700c020043472b4671940700c02005c0901c037ac0200400701c030080104c0006dc090305201c020040072b4090306500ca3005c090300700c021440074e809030170a802005c0003007008140781b6494090302a00c02005c090300300801071ea70240c01c0300814259c0c3a00700c020041b70009c01c030089b0018090315001c4a008017
  | 7, 1, 14 => 0x240700df000801001c6e0300700c0104c1b7790090300700c0104dc090300700c02051c170240c7bc0700c02005c090300700c020503e70240c05c4401c0104dca10300723c030080170245b0300700801091c0903007008010f9ee70240c7b40700c02005c4f0240c05c070081470240c01c8100801079c0e03007008010781b70240c7b00700c02051c9c0300700c0226c1c7
  | 7, 1, 15 => 0x7d0090300723c02005c092080c01c020041e70240700c020511d001c097cc0c01c030080170240c1480700801051c0905c070080115c0070240c19c5201c02005c0c7c80700c020041b70245201c0300801001c0916c0c00c020141c70240c3a007008010f9c6e0240300801070007025f10300723c02005c093b00700c020040070240c2000700c02051c090300700c68004897
  | 7, 2, 0 => 0x240e01c0320402005c000240c048030041360240e1000700c0203dc09031f601c030080170240c01c03004137d5c094880c05c070081470240e0302901c02005c090380c05c070041370300700c020041b199c094600c1940328c0170240c0cc0700c02005c0901c0300801000d07000090301701c1404d8091940700c020040070259b01c0300801001c09030e820007008017
  | 7, 2, 1 => 0x240c01c030048404dc0c01cab00c020041b70240700c02004b7001c0903007048030080f71080900c020041c001c09031fa01c030080177e4090300700c02005c0901c2a00c020500070240c3dc0700c02051c097e00700c020040070241701c020040006dc090380c01c110400170240c110020041e071c0903003004130709670240c01c03008017ddc0929c0700c02004007
  | 7, 2, 2 => 0x240c7f80700c02005c0001c03008010001b601c030083b0040006dc090300700801078fb70240c05c0714002051c0903003004137041c702407008012bc1e001c000244001c020041e60009c0300700c9b04d80903003008013f01c70000903017248020058090300700c02005fd7025fc0300700c02005c090300700c02005fb713c090300735802005c0916c0c01c11008017
  | 7, 2, 3 => 0x240c1940328c01015c0901c031a001000787024078000300801001c090300700c4d0080177fc090300700c02005c001b80c05c07104016025a301c7300c02005c090301200c500080170240e0300710401079c000240c008140781c6024071500300801001c090300700ddb008057025180300712802005c5b03003008010701b70240c3a00300801071c420240c01c03008147
  | 7, 2, 4 => 0x240c3c40700c02005da20240c354030080171b8090300300413071c090302101c030080170240c01e0300c02005c091fc0700c020040070240c3b00700c0104dc090300700c020060270245b01c030080504dc0903007234030081470240c01c037c00104dc090301701c020520172b4090301701c02051c090380c008010781c70240c01c8f17402015c0900c0200413070007
  | 7, 2, 5 => 0x240e16c1701c02005c091140700c0104c0077900c19c0700c02005c090305301c020041e7000090381200c1000580901e0500c020040070240c8100700c02005c0002407008010f80060240c05c0700c06005c9c0240c00c500081c70240c195c800c02005c2d0300704803008017024450300700c0203dc0905c0740c020040072b4090301200c02005c090305201c03004137
  | 7, 2, 6 => 0x240c4c81701c02005c0c1606501c03008017024072980300801001c090301701c49008017025180301701c02051c0905c070080126c0070300700ddb0080106dc09030070a803050137025f80300700c0104dc090301701c0104c1b70240c00c020041c199ca00240e01c03040017000ad19c03008010718094600c01d030080170240c01c0305013001c0903007008100501e7
  | 7, 2, 7 => 0x240c0080115c1e071c4f0240c01c020043e7024450300728802005c450b40c01c030080170240c2480300801001c094600c048030080170245b0305201c02005c0903007004af04c1e7026070300700c02005c0900c020041c8180070300723c5d0080106dcad0240e01c110080174e8090301701c02005d250240c01c030080170240700c6800801421d950240c00c020041c7
  | 7, 2, 8 => 0x3007008010781b739c6e0300700c410040070240e030070080f079c09031cd01c020041e7271180300700c0226dc000240300801070006024030083b0041c001cad19c0700c020400174880c01c030080106dcad19c0723c03008017824090300700c0104dc0903208110030080170240c110073cc02005d041140c01c030080176880c01c030080106dc000300700c0104c1b6
  | 7, 2, 9 => 0x240c05c2a00c02051c000240c01c0104c3e6024c70301701c02005c420300700c021040170380c048030080106dc090300700c020ec1470240c1fc0700c0104dc09030020041e0701b70240c01c03008051ddc090320b01c030080170240c01c8f0080143ddd00240c01c020041e72700c01c03008a326dc090300723cf90080170240c01c0300801829c090301701c02004c07
  | 7, 2, 10 => 0x240c01c0383c02005c0931c1701c030080170240c05c070049b04dc0e0b40c01c020041e70240c3a0170a802005c090300700801078ba70301701c020040006dc0901c03008010020e7024c501c0300801001c097e00e01c030400178340901c0300801001c9c0240c01c020042470252203007008010f9e0c0240c01c030080170245b01c0300814001c090301200c02004057
  | 7, 2, 11 => 0x240c23c5d00801071c09030070080103c1e70000903017008012598090380c01c190080170301701c020041b2f9c090300376c020041c70240c01c0300814225c0903003004130720670240c05c076b002005c0903007140020043e70240c01c6800801079c092080c04803008017208ca0300700c02005c090301701de70080170000e01c030400106d8000240c00c022bc776
  | 7, 2, 12 => 0x25220300300801071dd00240c1940328c0170004f18403008010019a20240c00c020041c70306501c030081406dc000240c00c0104c1c62b40903007008010f9c090300700c1404e1370240c01e1200c02005c098440c05c070080170000901c030080f00180901cd100c020040070240c01c4a1a802005c0903003008018401c705c0700c020040006dc0c01c03008011dc1b7
  | 7, 2, 13 => 0x1b809030c201c02005c000240c194a30041e60240700c0104c1c001c0901c0300801000cc7024073500300801001c090300700c022ec007024f20302a00c02005c0c01c020041e06ce770240700c0200432001c09030020049b0781c70240e0300712002005c9c0240c01c110080170240711c8f00c02005c09030ee23c03008017025180301739002005c090300700c0203c1c7
  | 7, 2, 14 => 0x308f150030080106dc000b40700c02004006280090300300814071c092001701c020040070004201c030080153d809030078580300801700009008010702400180903003140020041c70240c01c0300801855c0916c0c01c030501372b40901c0300801705c098500700c020040070240c35c0700c02005c090380c048031040170240c05c07008017a9c0905c07008010f8007
  | 7, 2, 15 => 0x2b4090300716802005c000240c01c020502460240c05c020041c001c4f0240700c0104c0070240700c02050001e1e1b0240c01c030080170240c01e1a00c02005c091944400c020040070240c00c0286401071c090300700c020061870300700c810080106dc090300700c020061770251803007008010f9c090380700c680040070240c1100300805071c000240728802004006
  | 7, 3, 0 => 0x240700c0200555001c000240e00c100041c6024450300700c5015dc0903007874030080170245b0301701c02015c6e0241701c020040070240e0300700801091c090300700c020047e728009030071cc02005c0916c0c01c030083b70240c01c03008010f5c0c1600723c030080170b40c01c0300801071cad0240c00c020041c70240c01c0300801871c00024170a802004006
  | 7, 3, 1 => 0x240c05c0787c02005c090304401c110080170004f0306100c0104d80905c03008010700072080c01c030080106dc0903003008010707770000903007008015318000240c01c0303c136024073900300801001c0c01c03009b70041b7000090300b00c020058ad024f701c030080170301701c030041306dc090300700e1e0080176b80c01c030080106dc092080c01c03360017
  | 7, 3, 2 => 0x1080905c0700801001c6e03007008010781b7790090300700801079c090301701c02005ee70240c1940300814071c090300700c020522270240c01c02004050f9c09030034b8020041c70245b05c0700c02015c090306500c020522170240c05c0200414071c420300700c020046670240c01c0300801881c090306705c020041c7025a30301200c02005c0901c0300413840007
  | 7, 3, 3 => 0x240e0301200c0203dc098500c01c0300413769c0901c0300801001c090301701c0104dc170240c05c07004130f9c091140c14c030080170240c01c031d002005c090301701c02004fc7270090305201c02005c0901c0300a230040070240c23c0300801131c090300700c0104ccc70240c01c03140573f1c0c11003008010701b70240c1940700c02231c090300700c010c8137
  | 7, 3, 4 => 0x13c090306500c02051c0903007294030041370240c1108f00c022bdc0c01c030080106cfb70240c0200717402005c0c01e2500c020041b7026240300700c0104dc090308005c070041371080901c0326801001c5b0301701c020041b7025f80300700c02231cad0240723403008017000090300104c1c091809030e805c070080170240c2002a00c02005c000240c01c11008146
  | 7, 3, 5 => 0x240c00c8100801071c0e03003008010701b7025f101c0300801001c09030020041e0709670000903012008010798000240c05c2a0041360240c01c5d00c06005c090380c1e4030080170000c00c020501c06d8090306511003004137024071750300801001c000240c540070080160241701c0200413001c0901c03008140010870002d0300700c0104d80901c031400104c007
  | 7, 3, 6 => 0x7d00901c0300801001c0903050008010702470240700c0200546001c090300700c015541370240c6a80700c02005c9c0240c05c07140027790090380700c02005cad0240700c0104c007000090380700c1003d80903003008010716570240c01c031d0012f9c094880c05c2a0080170240e0300700c02165c6e0240c05c07004137026270301701c02005c090300789803008017
  | 7, 3, 7 => 0xad19c1701c0200580901c02104010780070240c05c0300413071dae0240c00c020041c70240c0e85d00c02005c090300700c100048970240c01c3817402005c0c01c02004130781b70240c01c03008018a9c0e0b40c04803008017030078a4030080106dc000240c4c8920080160240e0302100c02005c200380c01c030080170240c01e2800c0104dc002700c01c0226c1e6
  | 7, 3, 8 => 0x2800901c8f00801001c090301200c020040f70240c00c020041c8b5c09030077c0020041e70257101c0300801001c090380c01c03005a07024820300300801071c090301701c020046672b409030020041c091c093c80c01c030080170300700c020401406de2c0240c01c030080170240c05c2a14002005c098ac0c05c070080170300723c030081406dc0c14c0700c020041b7
  | 7, 3, 9 => 0x240c01c020511d079c098bc0c01c030080170251801c0300413001c000382d01c0304001668c0c01c030080106dc0900c020041c2500072b409030170a802005c6e0240c008010781c70262e0300700c02005d3a0240c0200700801713d180306100c02005cf60240c01c030041370240c3b00700801079c0901c03008c1004007025180300700c0203dd950240c05c07008017
  | 7, 3, 10 => 0x245b0301700801071c090300700c020509470240c01c020501e001c0901c5d00c02014007025f30309200c02005c000241701c020040060241701c020ec01001c000240c148070081460244501c020041e001c000240700c5015c0060240c66c0700801079c090300700c022bd0f73e0090300700c02051c090323001c030080170240c6a80700c64005c090300717402004c07
  | 7, 3, 11 => 0x901c03268010018090380c00c410041c77400c01c030080106dc000251901c020040060244401c0300814001c09030070a8020501e700009031502d0020058097c40c01c03004137025f80300700801079c0e0300700c0203c1b7031cd01c030080106dc090300700c023651d7024450a85d00c02005c090300300801070fb70240e0305201c02005c000244000c020041c6
  | 7, 3, 12 => 0x240c01c030083b3d5c090300700c028d8017026350300700c026e1e340240c01c030080170240c01c03008018cdc0901c030040504c00702518030170a802005c0c23c4900c020041c70240700c028c801001df40240c01c030041370240c01c8f17402211c094600c01ca20080170240c01c0300a31005d180b40c01c03008017280090306500ca3005c090300700801078b77
  | 7, 3, 13 => 0x1c5d00c020040006dc0903003008100501c70013a0307f01c020058a00240c01c8f0041370300700c02004ba06dc090308f00c020501c7270090300700c020edc090380700c020500070240c14c0300801071c090323700c020041c72b4420300700c02005c090300700c02004ff70240c0080104c1e071c092080c01c030080f72b46701c0300801001cad0240700c02004897
  | 7, 3, 14 => 0x240c01e3d00c02005c0901c0300801474007025b50300700c02051c098f00700c020040070240c01c020043e8edc090300700c028e80170300700c680080106dc09038070a8030081470240c01e3900c02005c0901c6100c0104c0070240c05c0776c02005c09030078e0030041372b46701c2a00c02005c090300200405070247024077280300801001c09030073e402004007
  | 7, 3, 15 => 0x25220301701c02005c0901cf900c020040070240c5401701c02005e3f0240700c020040070240c01c030041353dc4f0240c14c03008017688090301701c02005c0903007174030141370256d01c0300801001c000240c0a407008016000090301701c0104d8098f80c01c03008017024450300700413079c0968c0c00c020041c70240c05c2a00801015c090301701c02006107
  | 7, 4, 0 => 0x280090300740c02005c090380c00c0203c1c70240e0302e01c02005c000305805c070080160240c01e4200c02005c09030f701c03008017000090311901c0104d80901c03008010011c70240c1100700c1404dc090305201c020041b70240c01e4100c02005c097e00c1940328c0172082d0300700c02005c0901c030080143c0070240c9000700c02005c001180c01c03008016
  | 7, 4, 1 => 0x280090301701c02051c0901c03008640040070240700c0200400415cad0240e01c032a0017024077284700c02005c0c01c036a4020041b70240c05c0714002005c09030033ac020040070240e0301704802005c000306500ca30041b60240700c0223801001dd00240c00c020041c70240700c02004002f9c09030020041e072067000090300700c4d0518090304915003008017
  | 7, 4, 2 => 0x245301c0300413001c090305400c02004c070240c01dca00c0104dc0c01c5d00c0104c1b72b4090301701c02005c4f0240c734030080170308017c0700c02005c090380c01c03050137280090301200c02005c000240c3a0070280162b40c19c0700c0104dc09030171100700805703007784030080106dc090304401c030083b70301701c020280106dc420240c01c03008017
  | 7, 4, 3 => 0x245b0300700814079c0916c0c01cf0008017025a30300700c0203dc0c01c8f288490080170240c6380700c02005c098f00c01c030041370382d0300300801071c000306100c020050560245d00c020041c001c0901c020041e070007000090a803008012e98000240e05c070400160240c00c020041c2e9c092003305c07008017026430300700c02005c096ec0700c02004007
  | 7, 4, 4 => 0x240c148070080126dc094600c01c0314057713c0901c020041e001c0916c0c01c03008d970240c05c6501c02051c090301714c020040073e0090300700c10005c090300700c0104d0f70240c7202a00c02005c09030030080103c1c70240c01cf900c0104dc090300700c0104c0070240c5b40700c0104dc090301701c020047770263501c0300801001c09030031a0020041c7
  | 7, 4, 5 => 0x240740c0300814001dd013c0c184030080170240700dd900801001c090301701e440080170300700c020041b241c090300700c0104cbe70246901c0300801001de40300700c020041b70240c0200700c02051c6e0240700c680040070000901c030047100180901c030ec011c400728009030d500c02005c0978c0c01c030080170240c3a00717402005c0c05c4401c020041b7
  | 7, 4, 6 => 0x4f03061008010798090385b01c030081470240700c0200613001c090300700c020056b700009030070080f0798097e00c04803008017270090301700801071c420240700c680080172700c1940700c0226dc0905c5300c0200400768c2d0300700c02005c0c00c020041c06ce77026450300700c02005c6e0240c01c02004247025180311901c02005c090300700c0104d057
  | 7, 4, 7 => 0x240c3980300801071c090324701c030080170240c01c3800c02051c090300700c020ec5770000c048030080106d8096ec0c01c030041370000901d2a008010018000240c01c020056760240c05c0720402005c0e0301701c020041b70240c01c031408115dc090380c260120080170000901c0104c1e0018090301723c540080170240c9180700c02005c000301701c020501b6
  | 7, 4, 8 => 0x264a0300700c02005c090300700c02005757030071240300801301c090300700c02006497026480301701c02005c098500c01c020041e74e8090300700c02051c090380700c100040070240c23c03008012c9c090305d00c0104c1c70382d0300700c0203dc0903007004130781c70240c01c020041e331c090305300c0228c01703003008010709606dc090300700c020ec017
  | 7, 4, 9 => 0x901c03008011b18092080c05c07008017024450302a00c02051c097940700c020040070240c11003008af001c092080c01c031405770002d030070080107980901c50008010780074e809030e801c02005c0901c031a00104c007000090304a008010719ae0240c05c070080170245b01c0300801001c098d40c01c0300413702403008010724c001c0c92c0700c020041b7
  | 7, 4, 10 => 0x240c01c0300801709c090300700c023601470240e01c0304001051c090300700c020065170240e19c0700c10005c090300700c020065070240c01c0393c02005c090300700c02050c071b8090300704402005c4f0240c01c0104c1e7030072d88f00c02005c090324e05c070080170240c01e4d00c02005c0903065110020041e70245b01c03008d8015c098200700c02004007
  | 7, 4, 11 => 0x26530300700c02005c090312800c500080170240e01c0300801331c0c1480700c020041b71b80c00c020041c06dc0903007630030080170244531c0700c02005ca00240c01c020043e70240c01c0200555079c6e0240c1e4030080178fc0c19c0700c02005c090300700c020048972b40901c020041e001e520240700c020040077900c01c030080126dc000240c01c19008016
  | 7, 4, 12 => 0x240c01c020043e965e580240c01c030080170300700c020500006dc090940c00c020041c70240700c02005a0001c090300700c020065770240c1100300801259c4501c03008010001b70240c05c07008013edc0903007004138401e70306501c030080106dc0c66c0700c020041b7000091001701c0200580903007958030080170240c9540700c02005c0903003950020041c7
  | 7, 4, 13 => 0x300700c02004b706dc0c05c0723c490080170240c01c1900801225c000240e05c2a008016030070a8030081406dc000243305c070080160240e0301700801071e5b0240c01c030080170240c01c0288c01079df80300700c020041b70240700c680083b005c090300700c020525a70240e030070080124dc090380c05c0710401700009030170081407180c01d0d00c020041b7
  | 7, 4, 14 => 0x3007150030080106dc090301714c070080170240c7300700c02005c002700c00c0226c1c6025e50300700c0104dc09030071400104c1e70240c01c7500c02051c00024070e0020040060240c3a05400c02005c0903003008012101c70240c19407008010f9c0901c0228c010780070240c01c0300a5d005c0916c0c01c030041370240c00c0104c1c931c090300797003008017
  | 7, 4, 15 => 0x2b4090300700413079c090301223c030080171b8090305201c02005ca10380c01c0300801702403008410041c001c091ac0c01c03008017654090306500c02005cad025b501c03008017030030080104c1c06dc0901c0367002004007024b401c0300801001c090300700e600080170240c05c0700810051c0997c0700c020040070240c05c0723c02051c090300700c02978017
  | 7, 5, 0 => 0x244001c0300801001c0c01c030080106e6271140c01c030041306dc9c0300700c020409b70000914c030080142189c0300723c030089b70240c01c4a008012e1c09030ec00c020041c7026610300728802005c0003007008010f81b602407008010141e001c090300700c02051ea7025a30301701c02005c09030037c0020041c7024440a80300801001c090300704803008147
  | 7, 5, 1 => 0x2407184020041e001c0c01ca600c020041b7000090301200c0203d9d00240c05c070080170244516c0700c02015c090380c05c070080f70240c00c020501c001c090385b01c030400170000929c030080100180911403008010700070240c01c03008015a5c090300700c020062270240c00c020511d071c090300700c020066371140c01c4900c02005c094880c02007008017
  | 7, 5, 2 => 0x91500300801001a660240c01c0300801713c090306500c02005c4f0240c66c030080170300700c020041b995c090326405c07008017000090300714057079809030d523c030080172b4090380700c0104dc090300b00c02004c07024450300700c02051c097e00c00c020041c70240c05c020041c06dc0700c020040006c6671b80901c0300814001c09030020041e070947
  | 7, 5, 3 => 0x241701c5d00801001c000800c01c0300801613c090302a00c02051c090301701c02004ba7026690300700c02051c000240700c5e0040060240c01c0313414365d4b0240700c02004007030e801c4900c02005c090304401c020501e70240c9a00700c02005c0003003008010701b60240c01c030080199dca00240700c0104c007024820312800c02005c0901c0300801001027
  | 7, 5, 4 => 0x240c0e80314002005c090300700c1404dc170240c01c0101413079c099b00c01c0300801701c03008010700006dc090301701c680080170240c01c03008019adc000b40c048030080160240c01c03008143f1c09030440a803004137024071cc0300801001c4f0240c00c02004b77000090302100c0200580e0b40c05c070080170266a0300700c02005c420240700c02050007
  | 7, 5, 5 => 0x240700c0200591001d252b46701c0300801700009030020041c0f98ad0306701c020041e70240c01c03008019c9c090301701c020040f70301701c020041b9c5c090300700c020067070240c01c03008019bdc09030e801c03008147024170200700801001c09030079b8030080170240700c0202801001c0903007044020048970240c05c07008019b5c090304401c03008d97
  | 7, 5, 6 => 0x267401c0300801001c090305300c02004ba7025180300801c02005c090300700c020067370240c01c0300805331cad0240c01c38008017000091142a00c0104d8091140c00c0104c1c70240e0300700814079ca00240c05c2a0080170305f05c0700c02005c090380c01cf00080170240e030070440115dc090306501c030080f70240700c0205013001c093c40700c02004007
  | 7, 5, 7 => 0x240c05c020049b071c090308005c070080570000901c4e00801001809030172d0030080170263c0300700801079c090302100c020048970251801d0300801001c097e00c01c030080f70800c01c0300801225c6e0240c01c030501370240c01c6100413079c4f01c03008010001b79d4090300700c02005c0914c0700801078007025221142a00c02005c091940700c0104c007
  | 7, 5, 8 => 0x25a30300700db7005e3f0240c01c020041e70240c1944400c02015c090300700dac0400170240c01c02040010f9c0903003008fd0041c7494095b40700c02005c090300723c020043e70240c5b40700801079cf80240c01c03008017026770300700c02005c090308f1505d0080170240c2980300801071c0903007008014741e7026760300300801071c0c05c070080106ce77
  | 7, 5, 9 => 0x240c05c0739802005c091100700c020040070240c05c0700cbd009cad0386701c030080170240c01c0300814199c2d0306501c030080170240c2000723c02005c090300700c0104dfb70245b0307b01c02005da20240c150030080170240c01c0300a79005d3a0241701c02004007024450a80314002005c090300700c020067874940901c0300801001c000240c15003004136
  | 7, 5, 10 => 0x7e02d0300700c02005c0c01c03004130701b70300700c02004cc06dc0c01cd400c020041b70240c01c030080120dcad024450a8030080170240c01c7300c0104dc090380c01cf90080170240c01c020041e2f9c0001c4900c020040060240c05c071740104dc090300700c020052c74100c1940700c02005c090300700c0104cf5702518030070e002005c0001c03004130001b6
  | 7, 5, 11 => 0x1b80c3dc0700c41005c0901c03008ce0040070000c008010702406d8099b00c2d0030080170240e8f00700c02005c090306500c020047770240c05c0801c0104dc090305400c500080177e1040300700c02005c090380c01c03005c170240c01c0219001079c090300700801079057030071240300801071c0c05c07008010f81b70240c01cab00c02051c090300700e7a008017
  | 7, 5, 12 => 0x26740300700c0104dc090304400c0104e1370240c05c0700801521c090380700c020040070240801c0300801015c4201c030084100400701c03140020040006dc090308f0e0540080170245b0300300814071c090300700c020058770245b01c0300805071c090396d01c030080170240c3c40700c0104dc0c2001701c020041b70000901c030081400180901c030083b050007
  | 7, 5, 13 => 0x240c1940328c01001c6e0240700c100040070240c01c0300413539c090380700c02004be703007728b600c02005cad01c03008010001b7024454602a00c02005c090301701c02004e1713c0900c020041c001c6e0301701c020041b70240c01c3800801015c00030170a8020041b613c0c01c030041306dc096ec0c01c020041e72b4090305400c02005c0c1944400c020041b7
  | 7, 5, 14 => 0x251831c0700c02005c000240c00c0203c1c60240c1100700c0104dc09030070f002004007270090380700c10005c0c01c8f1245d0080170000c01c03008012418000240700c680047860301700c020041c06dc0c01ce400c020041b74e8090301701c0104dc090300700c020067c7024071a0020041e001d250240c01c030041370240c9ec0700c02005d3a0240c0a803008017
  | 7, 5, 15 => 0x244001c030080134dc000245b01c03014136024072340300810005c090300700c0104e0a70240c01c8f17402051c090306500ca30041470240c19c6500ca3005c0c01c0300a230041b70240e030ee00c02005c000240c110020042460240c01c0376c02051c000240300413070006000090300700c4d0059a2030071240300801774009031e100c02005c000300712403004136
  | 7, 6, 0 => 0x300700c500041306dda20240c01c03008147026140300300801071c090327d01c03008017000090300700c1404d8460300700c02004c0701c03008a30040006dc0901c3c00c020040070009c0301701c0226d80916cf101c030080170240c01c4a00801001c090300300801070cc70240c01c03008012f1c090301701c02004847024450a80300801015d1801c03008010001b7
  | 7, 6, 1 => 0x240c9fc0700c02005c090301701c0200659700009030a20080107180901c8f00c0104c0070002d030030080107180900c500080107000713c0c1848f00c02005c090308005c020041c72b46701c03008a8005c0905c0700841004007025220300700c02051c0c05c070080104c1b70000903007608020518090300723c030080f70240c110f100c022bdc090327e01c03008017
  | 7, 6, 2 => 0x240e1100700c10005c090380c048030081471b8090301700801071c090328305c07008017026820300700c02005c0e0300700c020043770240c008010781c931c09030173b0070080170240c01c03a0402005cad0300700c0104c1b713c090300300413071c090305400c020040570240c01c0300a80005c0901c4a00c020040070240c05c077c002005c090380c01c100041e7
  | 7, 6, 3 => 0x240c05c0700814001c2d0300723c030080170249201c0300801001c0901c03008a80040070240ca180700c02005c091141701c020040070240c8200700801079c090300700c020068573e0090300704402005c090301701c020511d70245b01c030083b001c0903003008015541c70240e0300700c020e5c0903007a10030080170240741c0300801001cad0240300801070007
  | 7, 6, 4 => 0x240c01c0333402005e880240c01c0300801745c090300300801071d180300700c0104c1b703003008010709406dc000240e01c030401460240c0480300801001c097e00c05c070080173e0090300700c02165c09030170a88f008017948090300700801079c09a1c0c464070080172800c01c8f0080106dc0903003004138401c73e0090307900c02005c090300700c02052017
  | 7, 6, 5 => 0x2b40901c0300413705c090380c11003008af70240c01c0300801a2dc094605b01c03008057a28090300700c02005c091145300c020040070240c01c02005a0079c000301701c020041b60240ca241701c02005c095d00c01c030080170251800c020041c001c4503007008010781b70240e16c0700c02005c9c0300700c0226c0070241701c0300814001c090300700c02050777
  | 7, 6, 6 => 0x308f1245400c02005c0916c0c1940328c017025f10300300801071c090300700c02004b270240c01c0300801455c090300700c0104e8c70240e01c1100801001c090313201c030080170240c0480300801051c090306704803008017024e805c0700801001c0901c0300801001ce70245b01c03008a3015c090310300ceb0080170240c00c5000413071c9c030070a8030089b7
  | 7, 6, 7 => 0x244501c0320402005c0903007a38030081470240c01d9c00801079c0903007008010787870240c2d00700801079c090325f01c020041e702403008010141c001c091140c05c07004137025aa01c0300801001c094880c390030080177d0090300300801071c090300700c020150f72b4090300300413071c09038070a8110080170240c01c03a340104dcad0240e01c020041e7
  | 7, 6, 8 => 0x280090308f00801071c090301701ca60080178b00901c0300801001c09030440a8020041e70240c01d0300c0104dc090300700c0219005714c0700c020040006dc0c01dca00c020041b7270090300700c023f1c0c194030080106dce70240c01c030088e015c090300700c810081470380c01c030081406dc0903002104010781c70000903007008012e18090308f15003008147
  | 7, 6, 9 => 0x8fc0c01c030080106dc0c01c03008010001b70240c01c03009b7051c09a400c01c030080170316d01c030080106dc091000c01c020041e7025180300300413071c090380700c100041b70248216c0700c02015c090301701c030501376b8090300700c02051c094600c01c030087a7025e601c0300801001c0968c0c1500300801702407a3c0300801001c093c80700c02004007
  | 7, 6, 10 => 0x240e030070440104ddbd0240c00c020041c70300700c0104c1b3edc091940700801078007024c701c03008011b1c0903003008010714f70240c01c0300801969c098c00700c020040070240c3a01701c0104dc090305d00c020141c70300700c020050f06dc00024450a8020041e602445030020041e071c000240c00c5015c1c6024820300700c02051c000240c01c02004936
  | 7, 6, 11 => 0x931c070080107980c3a05805c07008017a44090300700c02005c09038440a803008017024331100700c02005c090380c00c020048370300700c022380106dc091142a00c02004ba70240c01c0300457225c090304400c020501c70240700c020040039dc0903017248030080170240c01c030080162dc098d40c01c030080571b8090300700814079c09030075a803008017
  | 7, 6, 12 => 0x2b40c19c0300801071c090300700801078f570245b0301200c02005c0001c020041e0001b60240700c0200496001c090380c048030400170240c01c03008143edc09030030040504c1c71b80c05c0700c41005c0916c0c05c070081470240c6a80700c0104dc0901c0300a310040070240c01c020043e001c0019c0700c020046660300700c021900106dc0c01c030080106d057
  | 7, 6, 13 => 0x306701c03008a8005c090380c01c030088c70240700c020043e001cad1080700c020040070240c7280300801071c0c01c8f124030081470305d00c020041c06dc0c01c020041e0701b7024f20300700c0104dc090b40700c020040070240700c020ec003d5c090380c00c020501c70240c4640723c02005c4f0241701c02004007025ec01c0300801001c0e31c2d01c03008017
  | 7, 6, 14 => 0x1b8090300700c01705c09030070081404c1e70240c3c40700801079c092000700c020040070263c0300300801071c090380700c100049b7000090300700c74005a350300700c020041b70240700c02050d9001c09031e601c030041370240c01c02004140f9c9c0240700c020ec0070240c19c07008010f9c0914c0300801070007654090302a00c02005c0901c0300801704007
  | 7, 6, 15 => 0x905c0700413001a920240c01c0300801713c0c01c020041e06dc4f0240c194033380170240c1940700413079e3f0240c00c020041c70240c00c020041c001c099d00c01c020041e70240e16c0704402005c090316d00c020041c768c0c01c4900c02005c090305301c030081470252401c0300801001c0901c0300851004007000090301701c0203d80700c68008010001b7
  | 7, 7, 0 => 0x24f701c0300801001c090300300801070be7025a30300700c02051ca00240c020070080170240e01c7300c02005c090301701c02004cc70264001c0300801001c090329401c030080170252205c0700801001c090327e148070080170240700c0104c0053dc0916c0c05cd40080171b80901c0300801001c4f0245300c020040070240ca4c0700c02005c09030030080143c1c7
  | 7, 7, 1 => 0x270090300700ddb009cad0240e048030080170240c01c0313401365c09038f101c030080170000c01c0104c1e06d8000b40c05c070080160241701c5000801001c090300700c0104c9672b46701c030080104dc0903003008010710570240c6a84400c022bdc0c01c030080184c1b70240e05c0801c02005ca00240740c02004007494090300700801079c098500c05c07008017
  | 7, 7, 2 => 0x9008010781c00180903a7401c0300801700009030030080122d8090300700c020069576900901c0300801001c4f0240c05c070041370244401c030083b001c9c0240c1940328c0170240c6651901c02005c09031ec01c030041373e06e0300700c41005c090300700e360041370240c7340700c02051c0903017194440080171080901c0300801001c090305201c5d008017
  | 7, 7, 3 => 0x240c05c0700801555c0901c8d00c020040070240c01c03050d904dc090300700c0200697728009030070e002005cad0241701c020040070000916c07008050798096ec0c00c020041c70266131c0700c02005c093c80c11003008af70380c01c030400106dc090300700c0104c3e7740090300700c02051c090300700c02004fc70242d0300700c0104dc0903007a5803008017
  | 7, 7, 4 => 0x2407008100041e001c091140c01c4800801713c0c1840300801001c0900c6800801070007025a30300700c021e9c090301701c0104e10713c0c5b46100c02005c0c8200700c020041b70240c01c030080f001c098d40c00c020041c7025240300700c0104dc0901c2a2340300801703007140020041e06dc0900c020041c000ba70240c2000700c0104dc0903007008ce0041e7
  | 7, 7, 5 => 0x240c01c031a002051c090301700c02004967280090300700801301cad03007008010781b79480c01c030080106dc4f0240c008010781c7025220301701c0104dc0e0b40c01c030081470240c01c2a00c0203dc0901c5d00c02050007000091a403008010018094880c0a803008017026270300700c02005c090300700c02050ba70380c01c03008010d1c090300700e98008017
  | 7, 7, 6 => 0x280091142a00c02005c098ac0c01c030080170269a0301701c02005c0901c03008011d80070240c01c0367002015c090300790803004137000090308001c020c980c01c03008012f8e770251805c0700801001c091140c2d0030080170240c01c0300801a65c6e0240c01c100041e7024070a80300413001c09031f201c030080170240c3dc0700c0104dc0916c0c01c020043e7
  | 7, 7, 7 => 0x690090300700c0104dc090300700c10004fb70240c1102a00c02015c090300728802004007108090300700c0104dc2d0300700c020040070240700c0105013001c0919c0700c0104c0070000903007008013798090300700c020046670240c05c071400104dc0903007a6c0300801713c0c1840300801415c090382d01c030400171080c01c030080153dc09030020041c090007
  | 7, 7, 8 => 0x240c01c0300801a79c0903007234030041370240c01c03a7402005cad0240c05c070041370240c194ec00c02005c2d030070a8030080170240700e9c00801001c098d407234030080170240c05c2a00801001c09031e000c020041c7025f10301701c02005c091140c01c032f40270240700c0200606001c0916c0700c02005c17000090300104c1e0718090300737c50008017
  | 7, 7, 9 => 0x241701c0200405001c0914c03008a30040070240c2004400c022bdc090300700da90081470000901c030080100180901c030083b0040070240c008010501c091c0901c030083b15c0070240c19c020041c091c090305400c02004847000090306500ca30518090380c00c100041c703007008a30041e06dcad0240700c810080172b40e01c030080106ddf40240c05c07008017
  | 7, 7, 10 => 0x25e50300300801071c0c01c03670020041b70240c140020041e071c0c01c03008011e01b70240700c02004005d5c0905c2a00c020040070240c0a803008011ddca001c03008010001b70240c01ca617402005c0901c03008010029f7270090301200c02005c0903007784030081470245b0300300801071c090301701c02028147024072880300801001c00030070e0020041b6
  | 7, 7, 11 => 0x24450300704402005d250240c1d403008017025f81142a00c02005c094600c05c070041372b409030020041e071c09031ba05c070080170240c01d0300801539c0c1102a00c020041b70300700c020041b0d1c09032a001c030080170240c01c5d00c1404dc000240c01c02004e960240c5c41701c02005c09030170a8020041476fc0901c0300801001c090306705c2a008017
  | 7, 7, 12 => 0x240e01c0300457001c001142a00c020041b61140c00c020041c06dc0903003008012589470240c05c070080153dc0901c033ac0200400713c090320800c02005c000240c01c020043f60240c05c0717402015c090309201c020041e70240c01c022a001079c0903007174030083b7270090300700c81009c000240c05c071405760240700c0200400225c090315701c03008017
  | 7, 7, 13 => 0x26a30301701c02005e580240700c02004007118090300700c02005de40240c01c030081470240c01c0300801a89c0916c07234030080171940700c020040006dc0903017110070081470240c01c0300413819c0901c030041384c0070240c01ea100c02005c0903003008016801c70000901c4700c020058090300772803008847024070a80300801225cf80240c01c032a0017
  | 7, 7, 14 => 0x92d003008010018a00300700c0104c1b70000c150030080106d8090300300801070917000090301714c0200580c01c03008014201b70240c5400700c02005cad0240e00c020041c70240700c02a9c01001c090305805c070080170240c05c070040504dc090300700c3b004137a98090300700c02005c090300700ea50080170240e0300700c1003dc090300700ea4008017
  | 7, 7, 15 => 0x240700c0297801001c0905c5301c020040070240c00c020501c259c000240c048030081460240c05c0772802005c0c05c07174020041b70240c01dca00c5015dca002403008010700070240e0301701c02051c090300700ea80080176fc090300700c0104dc0916c0700c0104c0072b40c19c1701c02005c097200700c020040070240c1940328c0106dc09030170a803004137
  | 7, 8, 0 => 0x3017020070080106dc0c01c030080a0041b70245b030020041c091c0e0b40c01c030400170000901c032f4020018098f00c05c070080170240c01c0300413945c0002407008010900060240e0301200c02005c090301701c0104dc473280e0300700c02005c093c8f101c030080170240c01c8f1748e005c0903132248030080170248201c0320402005c0c01c7300c020041b7
  | 7, 8, 1 => 0x300700c020501306dc090301701c02004007030f101c030080106dcbf0300700c020041b70240c01c0314057001c9c0380c01c030089b70240c0e88f00c02005c090300700c028640170300723c03008014c5c090316d05c070080170240caa40700c02005c0903002004050781c70240ca505201c02005c09031aa01c020041e70240c01c0300413225cad19c1701c03008017
  | 7, 8, 2 => 0x240c4640700801001c0c1940712403008017024f20300700801079c0901c03004136800072700903007008010f9eab0240c01c03008017024800cc0700c02005c0c1940700c0104c1b713c0e0300700c41005c0903007aa803008017024400300300801071c0916c0c05c2a0080170240c05c070080143dd3a0240c01c8f00801728009030e801c02005e3f0240c05c07008017
  | 7, 8, 3 => 0x240c05c0700801415c090300700c02006ad70300700c020054e06dcad0240e01c030080f70245b1940700c02015c090305201c030081470240c01c03008011ddc6e0240c00c020501c70240c00eac00801071c09031e601c020041e70240c3741701c02005c090300700c02005b370240700c0200569001c0919403008010700070240c05c07008012f9c090300700c9a004007
  | 7, 8, 4 => 0x251901c0300801001c099a80c01cf90080170240c540b400c02005c090380c00c02004db70240c1940328c0126dc0002407044020040060000931c03008010718091140700c020500070240c7200700c0104dc090306501c030081470240c66c0700c02051c090300700d2e0080174e80c05c070080106dc0903017174ab0080174940c01c030080106dc091880c01c03008017
  | 7, 8, 5 => 0x240c01c03008142ddc0903017174020041c7030071245400c02005c000240c01c0104c2460240c00c020041c3d5c09ab80c01c0300413700003008010700006d8097e00c01c03008147025bb0301701c02005c090380700c100048970240c01c020041e39dc0901c020041e0014f713c091940300801001c090308005c07018017024450a88f00c02005ca00240c00c0104c1c7
  | 7, 8, 6 => 0x754090301701c02005cad0240700c680080170240c11007008010f9c0903007008010789670241701c6800801001c090300723de70080170240c01e8e00c02005c0c01c03008ce0041b72b40e0b40700c02005c09039e601c03008017026350301701c02005c09031aa1940328c017026af0300700c0104dc090301200c020041b70240c1cc0300801071c0916c0700c02004897
  | 7, 8, 7 => 0x26480300700c02005c000240700c02004d360240c01c02005c1079c0700c02040010001b70240c01c0300801ac1c09030071400200424767409030070e002005c0723c03008010001b70240c00c0205013071c090300700c020056570240c3c40300801071cf82b46701c0300801713c090300704402005c0903007150030081470240c01c0320402005c0e0300700c020041b7
  | 7, 8, 8 => 0x240700c0200443001d250240c00c020041c73e00901c0300801001c090311901c030041370240c9380700c02005c000240c01c110041360240c00c020041c539c090380c01c020043e7024450300700c1404dc090300700c020053f7024820300700c02005cad0240c01c020042470000903007008140f986e0300700c100041b70240c01c02050d9079c4f03003008010701b7
  | 7, 8, 9 => 0x240e0301701c10005c000304900c020041c60240c01ca600c02051c0003003004130701b602518030b400c02005c090300700eb100801700009030030080120d80901c03008012500070240700c0104c00421c4f0240c194030041370240c01c8f008017a9c0c1601701c0300801700009148070080100180901c03008016e00070000901c030085100193a0240c05c020041c7
  | 7, 8, 10 => 0x240c01c03050133f1c9c0240700c0104c0070240c01c03008013edc0903007044500080170240e0301204402005c0903007894030080170240e01c0300814365c0916c0c05c070080170240c048030080126dc090300700c02005c770240700c0104c003d5c091140c248030080170240c01eb200c02005c0901c2a008010780070240c3dc0700801079c090302a00c02004ba7
  | 7, 8, 11 => 0x240e0300300801071c0c01c8f00c0104c1b70240e05c0700c10005c0c00c50008010701b70240e0300716802005da40240c01c020041e7108090300700801079c000240c00c020501c61b8450300700c41005c0901c02004140780070246701c020041e001c094600c01c032f40270240c4f01701c02005c097940c05c07008017024450a80300801555c000245b00c020141c6
  | 7, 8, 12 => 0x245b01c8f00c02015c090300700df00400170240700c020501c001c09acc0c01c030080172b4090307900c02005c000240e01c1104001602403008100041c001c0901c03008013640070248f00c020041c001c09030070080115c3e727009030020041c091c0901c03008148840070240c01c0300471001c090300700c02005d172b4090300704402005c000243301c03008016
  | 7, 8, 13 => 0x300700c022a00106dc090380c01c030082c73e0090300700c0104dc096d40700c020040071140c05c070080106dc6e0240c00c100041c727009030170a802005c090305301c030080170240c01c03008142b1c09038f701c03008017026b70300700c02005c09032b601c030080170245b01c0300810015c090300700eb50080172b40c00c020041c06deb40240c01c03008017
  | 7, 8, 14 => 0x903002004242518091100700c0104c0070240c01c2a00413079c0c01d0300c020041b713c0901c0300814001c420240e01c030080170240c01d2a00801001c000240c05c070180160240c01c0104c1e001c000240c148070041360240c01c020043e06dd2513c0c184030080170240c01c03005b804dc0903007008010142470240c05c0700801681c09030071a803008017
  | 7, 8, 15 => 0x24f20300700c02015c0901c03008012f00072800905c0700801001c09ae40c01c03008017024074a80300801001c09030070041404c1e70240c19c0700413079c0903007344030081470240c1480714002005c0c01c031d0020041b74600c00c020041c06dc0c05c0700c020501b70240c01c0200476079c090300717403008d972b4090381701c02005c09032b801c03008147
  | 7, 9, 0 => 0x2b4090305201c02005c090380700c0104c0070240c01c8f00c021e9c090300700c148841370240c7980700c02015c0903007a70020041e70380c01c110080106dc0916c0700c02014cc713c0e0306100c02005c0916c0735003008057740090300700c02005c000240700c1404c0060240c01c020041e819c0c3a01701c020041b70240c01c03008011b1c090380c01c030080f7
  | 7, 9, 1 => 0x240c5c80700c02005c0c01c031d00106cbe7080090300700c02005c090301701c020503e70240c01c020ec01079c091ac4001c03008017495240300700c02005cf80240e01c030400170240c1280300801071c090300700c020b00170240c01c0305013071c090300700c02050cc70240c01c1100801015c0903007350030081470240c01c03004d904dc090308f00c0104c1c7
  | 7, 9, 2 => 0x24820300704402005c090300700c02004ba70240c01c020049b0f9c0901c03140020500076fc090300700801079c090380c008010702470245b01c020041e001c091000c05c070080170000c01c03008010d18090308005c070081470000924803008010018090300700c02006bb7031aa01c030080106dc090300700c02006ba70242d0301200c02005c000240c00814070246
  | 7, 9, 3 => 0x1b8090301701c02051c090303305c07008017af0090300700c02005c090300700c680080170241701c0200400341d040380c01c030080170006e01c031040100180905c6501c02004007280090308f15002005c09031ca0e80300801700009030170a80205184f0240c01c030501370382d0300700c02005c09030651100300814702407a100300801001c090300706403008017
  | 7, 9, 4 => 0x931c1701c0200586e0240c048030080170240c01c020041e225c0916c0c4a0030080170240caf40700c02005c0c01c030080106e717031e601c030080106dc091001701c030080170240c7d81701c02005c090310300c020041c7024450300300801259c090200700c020040072b40901c0300814001c094600c148070080173c80c01c030080106dc090380c05c2a008017
  | 7, 9, 5 => 0x240c02c8f00c02005c0005c07008010001b66fc090380700c02005c0c19407008010781b70240700ccd00801001c09038170a8030080170243305c0700c02005c09030070041384c1e713c0700c0210401001c090380c01c0115c1e7280090301701c0104dc090301700c020501c70240c01c3800801001c0903007390030081477e4090301701c02005c090380700c020ec017
  | 7, 9, 6 => 0x240711c5d00c02005c0901c0300abe004007024070e00300801001c0901c03004130001b70250300ceb00801001c090380c044020041c70240c01c0300a23051c090301701c730080170240c2000700c02015cad0240c05c750080170240c3a01700801071c0901c03008015bc0070240e0300704441005c09031dd01c030080170240c05c07008013d5c000240c00c02004b26
  | 7, 9, 7 => 0x240c7200700801079c0905c7f01c0200400700009030b4008010798090305300c020050870240700c02b0001001c0901c03008a30500070240c3b02a00c02005c0901c03008010011574e80901c0300801001c096d45b01c030080170240c01c3800801051c0901c4900c020040070240c19c070e002005c094600700c020500070240c1480700801015c09afc0c01c03008017
  | 7, 9, 8 => 0x6886e0300700c41005c090328601c0300413713c0c05c070080106dc09030a700c02004007024450a80300801001c09030020041c0901b7025f80300700e23005c000240c00ca3004b760240c6a80300801071c0c01c03008012581b70240c05c070081404dc6e0240c354030080170240c05cf101c02005c090300700c500501370266c1000700c02005c0916c0c01c0104c1e7
  | 7, 9, 9 => 0x2700c01c030089b04dc090306500c020050570000901c03008bb0018093c80c00c020041c70240c05c2a0080106dc0901c03008d80040070240c0200700c0104dc000240c01cbd0081e60300700c02005c106dcad0240c01c030501370300700c020043e06dc0901c0300801300007026610300700c02005c0901c020041e0007870240700c020064c001c09031ca15003008017
  | 7, 9, 10 => 0x240c01c0104da0079c000301701c0104c1b62b46701c7500c02005c090385b01c030041370240e0300700c01841c091142a00c020041470244519c2a00c02005c090305400c020040070240cb040700c0104dc0931c0700c02004007494090301701c02005c0901d0300c0104c0070308001c030080106dc090301701c020054e70240c6c40700c02051ca00300723c49008017
  | 7, 9, 11 => 0x240c01c0300801b09c094600c01c030501370240700c0126c13001c0900c020041c0014f70240c00c020501c251c0002417008010700060240c01c03008c1051d220301701c020041b70240e030070440203dc0903065008010781c70240c01c0300801385c090300700c020049070000c05c07124020058090300700c5e004007280090300723c02051c096ec0c19403008017
  | 7, 9, 12 => 0x26c50300700c02005c090300700ec40081470240c05c7f01c0104dc090305400c020041470240700dac00801001c0903067150030080170240e01c5d00c10005d3a0240c01c030041370000916c1701c0201580901de700c020040070240c5f00700c02005c070a803008010001b7030f701c030080106dc090300700c02006c370240c20007008010f9c090300712403004137
  | 7, 9, 13 => 0x240c0080126c1c091c420300700c020041b71b80903007008010f9c091140c0a8030041370240c01c03008017d5c0901c020041e0010870240c1105300c02005c4f0240c194020041e7024071d40300801001c090380c05c070080170301701c500080106dc098500c01c03040017000090302a008010f98000240c05c0700814601c03008010001b2f9c091140c01c020501e7
  | 7, 9, 14 => 0x240c01c0300ac7005c0901c020041e000f570240c01c0300801b19cad0301701c020041b70240e0311901c02005c0e0b40c01c110080170240c7b00300801071c000240c01ca50041360241701c0204001001c09030802ac030080170240c01c0300413931c0905c0723c020040070000c008010781c06d8094600c24803008017830090301701c02005c096bc0700c02004007
  | 7, 9, 15 => 0x240c00c02050d9071c0c01c03b28020041b72700901c020041e001c6e0240c05c07040017b24090300700c02005c0901c1200c02004007030077284900c02005c6e4600c01c031040170240c00c02005c1071c0916c0c01c380080170240c01ec800c02005c09030170a8020049b70240c00c020041c3fdc0903007138020040070242d0300300801071c0c01c8d00c020041b7
  | 7, 10, 0 => 0x30071240300801001c09031cd110030080170246b0300712802005c090300772803008147024071380300801001c090301200c020048970300700c0104c0006dc0c01c02040010781b7025240300300801071ecc0240c01c0300801713c090300300801259c0903007044020040f70240c2000300801071c0901c0300801001ea72b44519c0700c02005ecb0240c01c03008017
  | 7, 10, 1 => 0x245b01c0300805001c090300700dac0041370240c01c02004130f9c09a1c0c01c03008017024b101c0300801001c0c01c2a124030080174600c05c070080106dc094880c05c020041c70240c01de700c0104dc0c01c2a00c0104c1b70240e0301200c0115dc6e0240c00c020041c70240ca0c0700c02005c6e0240c01c5a00801700009030170041307180914c0700c02050007
  | 7, 10, 2 => 0x25af0300700c0104dc0903007008010789470240c01e963e402005c000240700c100048960245b01c2a00c02015c091145b0a8030080178fc090300700c02051c090300700c020500073e0090300700801079c090316d01c030081470240c3dc0300801071c0905c07008010c80070244501c0300801001c09b340c00c020041c70300700c0104c1b2f9c091156d01c03008017
  | 7, 10, 3 => 0x270090300700413079c4f0242a00c020040070240c01c030088e051c090380c260070080171180c01c8f00c02005da40240c00c020041c70244401c020041e001c090301701c4a008017108090300300801071c0900c02004140700070246700c020041c001c090300700c02006cf70240c05c0723c0104dc0903007b3803008147025f80300700c02005c0903017140020041c7
  | 7, 10, 4 => 0x240c01c031a0011e1c090300780003008017824090300700c02005c0901c03004137040070240c01c03004137a9c090301701c020047e70240c01ed000c02005c090301701c020043d70240c2340300801071c090300700c021901470240c01c0300814415c0901c03008013f00070245b0305400c02005cad0240c05c020041c70300700c020ec0106dc090328901c03008017
  | 7, 10, 5 => 0x240c01c020501e071c090301701d030080170240c00c0104c1c001cad19c0700c020046670240c008100041e071c0903007008013641e70000903003008013a986e0300700c41004fb70240e01c020041e001c0903007008148841e70000901c020501e001809b480c01c0300801716c0700c020040006dc09032d101c03008017024e801c0300801001c0c05c2a00c020041b7
  | 7, 10, 6 => 0x26d40300700c02005c090300700c020066270300700c020048906dc090301701c010c8137b4c090300700c02005c091140c01c030041372700901c0314002001c098d40c01c030081470245b0300700c0504dc090cc07174030080170240e01c2a00801079c6e0240700c0104c0070000903007008010f98090306501c480080170263516c0700c02015c090305d00c020501c7
  | 7, 10, 7 => 0x240c19c0300413071c4f0240c01c020501e70000901c030083b3d580c01c030041384c1b70240c200170a802005c090380c01c03008ac7000091140c0080109180930c0700c020040070240e0312800c02005c097e00c01c480080172b409030b901c02005c09030071cc5d0080170240700c6800814001c096d40c01c020041e7025180301700801071c090300700ed5008017
  | 7, 10, 8 => 0x6540901c0300801001c0c5b40700c021040171080901c0300413001cad19c0700c020041c70240cb5c0700c02005c4f0240c0a8030041372700c05c0700c0226dc0c01c030080106ed670000901cf9008010018000240c048110080160240c00c020041c5adc0901c03008010006670240c1100700413079c4201c03008010014f71b809030020041c091c09030030041404c1c7
  | 7, 10, 9 => 0x26d90300700c02005c09030176a8070080170240c00c020ec01071c090300700c02052137024070080115c1e001c09031aa01c03140577024072ac0300801001ca14600c01c030080170240c01d8200c02051c090300700c02006d870240c01c0300801995c6e0240c05c2a0080170240c01c03004133f1c090380700c02004d970240c01c020043e709c090300723c5d008af7
  | 7, 10, 10 => 0xb74090300700c02005c091140e01c030400176fc090300300801071c0901c03008018840070245b00c020041c001c090380c01c0104c1e72800c00c020041c06dc09032dc01c030041370000903007050130798090300700c02006db716c0c01c030041306dc09030a200c020041c70240c3a00700c0104dc0901c03008010029e70240c05c0200405071eda0240c01c03008017
  | 7, 10, 11 => 0x240c01e030e002005c000240c248020041e6834090300700c02005c090300700c02006de70240c01c03008012b1c9c0240c01c03140137000090300700c020b18095c41701c02004007030e81600700c02005c0003007008010901b602407008010780006dc0700c02004001e01b7024f20301701c02005c090380c01c030401470300700c0210401415c9c0240c01c38008017
  | 7, 10, 12 => 0x240e0300300457071c001b80c01c410041e613c0901c0300801001c002b46701c03004136026e00300700c02005c097ccc701c030080170240c1940704402005c090320801c030081470240c01c0300814b7dc0903003008010708970240c01c5000814079c090300700c020060e70240c01cf014002005c00024033ac020040060240c01c0310401225dd01b80c01c03104017
  | 7, 10, 13 => 0x90300700c573f19d00240c01c033380170240c01c03b8802005c097e00c01c110080173e0090301200c02005d950240c01c030041370306500c020041c06dc090304401c030180172b4090300700814079c000240c01cf9004136948090300700c02051c0905c07008010014f7b84090300700c02005c003d80c01c030041360240c01c0300413199c0901c5d00c020ec007
  | 7, 10, 14 => 0x240e16c0700801079c0901c030ec0104c0070000c01c110080106d80901c03008018400070240c01ee500c02005c450300700c020501b713c0c01c0210401079ca00240c148070080170240723c5d00801001c000300700c41004fb60240c01c030082c225c9c024450a803008017026e40300700c02005c0901c0376c020040070245b01c0300413705c090300700c02006e37
  | 7, 10, 15 => 0x26e70300700c02005c0903007004130781b70242d0301701c02005c090300700c02004cc7026e60300700c02005c09031ec05c070080170252201c0300801001c000241714c0200400601c03008010010806dc4f0306500c020041b70245b0300300413071e340240c05c070080170240c7200300801071da20240700c0200400713c09030030041384dc000240700c0104c006
  | 7, 11, 0 => 0x240c05c0700814365cad0240e01c030081470240c05c0700801705c9c0240c15003008017024070080126c1e001c090307315003008017
  | 8, 0, 0 => 0x2b44f0240c01c0300801813c090300700c50008018000090300700c0104e107000090301700c020041c72b4090300700c020041c8000ad0240700c020040070006e0240c05c070080170240c01c03140020041c8000000240c05c2a0080160004f0240c01c03004137000090306511003008017000000240c01ca2008016000000b40c01c030080160000901c0314002004007000090308005c07008017000000240c00801070246
  | 8, 0, 1 => 0x903007008410041e71b809030070a803008018270090380c01c030080180000901c030080101400713c094600c01c03008018001f40240c01c030080171b8090300700c02004008000ad0240c01c030041370240c110f101c03008018000097c40c01c03008017000090301701c02004137000090300700c50004137025180300700c020041c80240c05c0700c020400180000901c03008a3004007000094600700c02004007
  | 8, 0, 2 => 0x24450300700c02004ba8000090304401c030081470240c01c030080104c008000090300717403008057000000240c05c07008016000091140c01c020041e7000000240c01c03140576025224600c01c03008018000094600c01c030041370000903003008010709470000901c6100c02004007024f216c0c01c03008018108090300700c020040082b4090300700c50008018000a00240c01c8f0080170240c01c03008010141c8
  | 8, 0, 3 => 0x240c01c03140810080180000903007728030080170000c01c5d00c020041b7000090380c01c030081472b4090300700c0228c018000ad0306701c030080172b4094600c01c030080180240c01c8f00c02004af80240c01c03008010501380240c19c0700c02004138000090300700c010141374e8a00240c01c030080180240e0304401c03008018025180300700c500080180240c1940717403008018000000240c46407008016
  | 8, 0, 4 => 0x25180300700c02004058000090300700c02005057000090300700c02004be76b8ad0240c01c030080181b80916c0c01c03008018025180300700c0228c018024820300700c50008018000090300700c020050f700009030073e4030080170023f0240c01c03008017000090300700c020040070240c01c030083b004008000090316d01c03008017000098f00c01c030080170000903007184030041370000914c0700c02004007
  | 8, 0, 5 => 0x280091140c01c030080180240c01c5d00c020400180004f0240c01c020041e70000901c031a0020040070251803007184030080180245b0300700c020041387404f0240c01c03008018000098d40c01c03008017025180300700c026dc0180240e0300700c020041b86b8094600c01c03008018000090305d00c020041c70000903007008010781c7000096ec0c01c030080170240c01c03008a3004058000000240700801078006
  | 8, 0, 6 => 0xad0240c01c020041e7002520240c01c03008017025a34600c01c030080186fc0916c0c01c03008018000090320801c03008017024450306501c030080180000903007140020041e7024f20304401c030080180240c05c0700c020040080240c01c8f124030080180000916c0c01c030080170000903003008010724c70240e0300700c020049b8000090380c01c030400170240c6a84401c03008018000000240c01c0104c1e6
  | 8, 0, 7 => 0x903003008410041c70240c2004401c03008018000090300700d9c00801700009030b401c03008017000090325f01c03008017000a00240700c020040070240c01c03141a9008018000000240c01c380080160000903007008a30041e7000ad0240e01c030080170240c3a06501c03008018000450300700c020041b70240c05c0700c020041480240c19c1701c030080180240c01c8f00c02004c08025f81140c01c03008018
  | 8, 0, 8 => 0x1b8090380c01c030080180006e0240c01c030081470000903007184020041e7000091940700c0200400700000024450a803008016000091140c00c020041c713ca00240c01c030080187d00903007174030080180240c01c03008012bc008000091000c01c030080170240e0b40c01c030080181b8090304401c030080180000903007008010141e7270090300700c0200413800009030440a803008017280090300700c020041c8
  | 8, 0, 9 => 0x9030f101c03008017280090300700c500080180000903017020070080170000c01c03008010701b700009030071cc0300801713c090306501c03008018000090301701c5d0080170000001c03008010001b60240c1100700c02004138024450300700c02040018688a00240c01c03008018024450300723c03008018000a00240c01c03004137000000240c1500300801600000024c701c030080160245b0301701c03008018
  | 8, 0, 10 => 0x2403008010700060240c01c5d00c02004008000000300712403008016000000300700c0104c1b6000090304401c030080170240c1940700c500080180013a0240c05c07008017001250240c01c03008017000090300700c020054e70240c01dca174030080180004f0300700c020041b72b4a00240c01c03008018000090306501c03004137000099d00c01c030080170240c3a00723c03008018000090300700c02050137
  | 8, 0, 11 => 0x24450300700c0288c018000ad0300700c020041b70004f0240c00c020041c70000901c03008100040070240c01c030080104c1b80000901c8f00c02004007000090380c01c030080170000c01c03140020041b70240c01c5d00c02238018000000240c01c030081460240c01c2a17403008018024450300700c02005558000000245b01c030080562b4090306501c03008018280090300700c0228c0180240c01c5d00c020050f8
  | 8, 0, 12 => 0x90300723c030041370000903003140020041c7000090301701c021040170240c1940700c020040580000c01c03008a30041b7001180300700c020041b7000000240c00c0104c1c613c090300700c02040018270090301701c0300801813c090300723c030080180263503007174030080180240e0300700c020048986b8a00240c01c030080180006e0240c01c03040017025180306501c030080180240c01c8f00c020041c8
  | 8, 0, 13 => 0x240c01c03008410040080240e0301701c03008018000094600c00c020041c7000090301701c030081472b4090300700c020400182b4090300723c03008018000090300740c030080170245b03007174030080180240c01c8f00c500080180240c05c4401c03008018000090309201c03008017000091140c05c07008017000ad0240c00c020041c70000903007128030080170240c01c030080126c138688090300723c03008018
  | 8, 0, 14 => 0x24450300700c020041486906e0240c01c03008018740090306501c03008018024450306701c030080180240c01c8f00c0200405800009031e601c030080170245b0300700c023600180240c05c0700c02004578000093c80c01c030080171b809030f701c03008018024450300700c020040080000903003008010141c700009031aa01c03008017025180300700c02040018000090380c01c1100801700009030e805c07008017
  | 8, 0, 15 => 0x25180300739003008018000090300700c02050d97000090300700c02005c17000090300700c020043e70004f0240c05c0700801700009031ec01c030080170000003007008010781b6000090300700c020049670240e0300700c02004af80240c01c6123c030080180000901c03008010014f73e0090380c01c03008018000000241701c02004006000090306501c020041e70240c05c0700c020041b80240c01c0300810004058
  | 8, 1, 0 => 0x13c090316d01c03008018001a40240c01c03008017000420240c01c030080170000901c03008010500070000919c0700c02004007000090301701c50008017025a30300723c030080180244516c0c01c030080180000901c2a00c0200400700009030f701c030080170240c01c0300801070008000094880c05c070080170006e0240c01c03008017000000240c05c070041360240c05c0700c020049b8000090308001c03008017
  | 8, 1, 1 => 0x90306701c03004137000094600c05c0700801700009030070a8030041370240e03007174030080180240c01dca00c50008018000090300717403008147000090300700c0104c0070000903007008100041e713c090300700c020050580000903007234030080170240c1100717403008018000ad0240c05c070080170240c01c03008010501c80240c19c0700c020041c813c090300700c02004008000000240c008010781c6
  | 8, 1, 2 => 0x1b8090301701c03008018001bf0240c01c030080170000916c0700c0200400700009030170a803008017000a00300700c020041b72b409030070a803008018000090300728803008017000090301701c02004057000090300700c020ec0170240c2001701c030080182b4090300700c02004008000090300700e9c0080170240c01c2a00c500080180240c01c0314002004008000090300700c01050137280090306501c03008018
  | 8, 1, 3 => 0x240c05c0700c020041380240c01c03008a30041480240c19c0700c0228c018270091140c01c03008018025180300700c02004148025180306701c030080180000c1940700c020041b7000090300700c0104e13713c0916c0c01c03008018000090380c01c0300457702518030070a8030080180240c01c03008a3004008000090300700c02004897025f80306501c03008018025180300700c020040080245b0300700c020041c8
  | 8, 1, 4 => 0x280090300700c020400180240c01c8f00c020048480240e0300704803008018494091140c01c030080180245b0300700c50008018000000240c01c032f40260240c01c6100c020040083e06e0240c01c03008018026354600c01c030080180000901c0300801000787000a00240c00c020041c70240c01c2a00c020040580000916c0c01c0300413700009031c801c03008017000000240c2d0030080160240c01c0300801014008
  | 8, 1, 5 => 0x25187940c01c030080180000901c0300801000f570245b0300700c0228c0180251816c0c01c030080180240c14c0700c020040080000003003008010701b60240c1940723c030080180000901c03008010010870004f0240c19403008017024450380c01c03008018000090311901c03008017000091140c01c03008147000090306500c020041c72b40916c0c01c03008018000090300700c0104da07024450304401c03008018
  | 8, 1, 6 => 0x1b8090300717403008018000091100700c0200400700009030070a8020041e7024450300700c020041b80000903007008010780070240c20007174030080180248216c0c01c03008018000000240c14807008016000f80240c01c03008017654090304401c03008018024450300700c020045780240c01c8f150030080180000c01c03008100041b70000c01c8f00c020041b7270090300700c020041c80009c0240700c02004007
  | 8, 1, 7 => 0x9038070a8030080170240e0300700c020041c87d0a00240c01c0300801813c090304401c03008018000090300700c020501c70000903003008100041c7000090300700c02004d97000090308f00c020041c7000090380700c02004007000090300700c020522174944f0240c01c03008018000000240700c020500060000903007008010501e70240c01c031a002004008000090306701c020041e70009c0240c01c03004137
  | 8, 1, 8 => 0x494ad0240c01c03008018000090380c01c03004137270090300700c0228c0180240c1100700c50008018270094600c01c03008018000000240c01c03050136000a00240c05c070080170000901c030080115c00713c090380c01c03008018000090304401c030041370004f0240c01c03008147024450300700c020049b80240c01c5d00c0200413813c090300700c023380180240c01c5d23403008018000096d40c01c03008017
  | 8, 1, 9 => 0x901d0300c020040072b4090380c01c03008018000090300801c03008017000ad0240c01c03008147025180300700c020054e80240c1100700c02004778000001b80c01c031040160000903017194070080170240e0300700c50008018000090300700c500081470000916c0c01c020041e70240c01c03008010701b8000000240c248030080162b4090304401c030080180000901c03008010001b7024f21140c01c03008018
  | 8, 1, 10 => 0x24454900c01c030080180240c01c030080126c1c800009030171fc07008017025180380c01c03008018000090300700c0228c1470013a0240c01c03008017000094600c01c030081470000901c030080126c00700009030070e003008017000090300700c0104c1b728009030070a803008018000000301701c020041b6000090385b01c03008017280090300700c020040080004f0300700c02104017025180304401c03008018
  | 8, 1, 11 => 0x2b4090300700c022a0018000090300779c030080170000c01c2a00c020041b7000090300700c0126c137024820380c01c03008018000000240c05c020041c6025180300700c020045780000c01c03008010001b70240c1940700c020041480240c19c6501c030080180240e0300700c020040580000931c0c01c03008017000090300700c02004c070240c1940700c020040081b8091140c01c03008018000091140c0a803008017
  | 8, 1, 12 => 0x6e0240700c020040074e8090301701c030080180000903003008010700070240c6a80700c50008018000090300700c02005ea72800916c0c01c030080180009c0240c01c020041e7000090301701c02040017000090301701c8f008017000096bc0c01c030080170240c01c03008a30041b8025180300700c020041b8024450300700c020041380000c01c030080106cbe7000090300700dac0080170240e0300718403008018
  | 8, 1, 13 => 0x420240700c020040070004f0240c0a803008017000090304401c020041e70240c01c03008100040080240c01c8f00c020040080000903003008010501c7000090306700c020041c7025a30380c01c030080180245b0306501c030080180240c01c03008a30049b81b8090300700c020041c8025180300700c020049b8000090301701c02004327000091140c01c030080170000916c0c01c030080570240c01dca23c03008018
  | 8, 1, 14 => 0x9c0240c01c031400276886e0240c01c030080180006e0240c01c03004137000090380c01c020041e70000901c030080104c0070240c01c03008100041480240c19c0700c020400180240c01c8f00c02004148000000240c01c020501e60240c19c0723c030080180005b0300700c020041b700009030e801c03008017000090300700c0104dc17000090300700c02004fc713c6e0240c01c030080180240c01c2a23c03008018
  | 8, 1, 15 => 0x24450301701c030080180000903007008010781b7690090300700c500080180000916c0c00c020041c7000000240700c020040060000901c030083b0040072b46e0240c01c0300801800009030070080115c1e70240c05c0700c02104018001950240c01c03008017000000240c01cf90080161b8090300700c50008018000090300700c020046670240e0300700c020040f813c090300700c02004138000002b46701c03008016
  | 8, 2, 0 => 0x245b0300735003008018025180300700c0200413800009030070080126c1e7280090304401c03008018000094880c01c03008017001a20240c01c03008017000000240c01c030041360240c3a01701c03008018270090306501c03008018000090300723c5d008017000090300700ddb0080172b4090300700c020041380004f0240c01c030080170245b0300700c020400180245b0300723c030080181b8094600c01c03008018
  | 8, 2, 1 => 0x905c0700c02004007000090300700c020047776fcad0240c01c030080180240c01c03008010141381b8090300700c02004fb8000000240e01c030400160240c1944401c030080180240c01c03008010014f8000ad0240c01c03008017000090301701c02004007280090380c01c03008018000090304401c03008057000a00240c01c03008147000090300700c50008017000090380c048030080170245b0300700c02004cc8
  | 8, 2, 2 => 0x270090300723c030080180240c01c8f1cc030080180240c01c2a00c02004008000090300700c810080170000e0300700c020041b7000090308f15003008017000000300700c020501b613c090301701c030080180009c0240c00c020041c7025f80380c01c030080180000c1100700c020041b70240e0306501c03008018000090306501c03008147000090301701c02004147000090306705c07008017000000240c11003008af6
  | 8, 2, 3 => 0x244001c030080160000916c0c05c070080170240c05c0700c50008018000090304400c020041c70240c1940700c020041b80006e0240c01c020041e70240c01c2a00c020041480240c19c070a803008018000092080c01c030080170240c01c03008010500080240c19c0700c020040087406e0240c01c03008018025220301701c03008018000090301701c03004137001ae0240c01c03008017270090300700c02040018
  | 8, 2, 4 => 0x240e0300723c03008018000090300700c02040147000090300723c03008147000090300717403008af7000090305301c0300801700009030070080104c1e70000c01c8f12403008017000090380c00c020041c70240c1100700c020400180240c1100723c03008018000090380c01c03104017000000240c00c020501c62b4090301701c03008018024450300717403008018000090300700c02004fb70000901c03008012bc007
  | 8, 2, 5 => 0x240c01c5d2ac030080180000903003008010701b73e0ad0240c01c03008018001d00240c01c030080170240c05c0700c020040580000c01c030080106dce7000090380c01c030080f700009031cd01c030080170245b030070a8030080180240c6a86501c030080180245b0300700c0200400800009030030080115c1c7000090300700c012bc1370000968c0c01c030080171b80903007784030080180240c1940700c020049b8
  | 8, 2, 6 => 0x9c0240c05c070080170000c01c030080106ce7700009030030080126c1c713c0903007174030080180240c01c0300801000788025180300700c02004af82806e0240c01c030080180263516c0c01c030080180240c01c5d00c020041c8025180300700c02005b88000090300700c680080170240c01c03008100041b80240c01c8f00c020041b80000e0b40c01c030080170000901c5d00c02004007000090300700c02004ba7
  | 8, 2, 7 => 0x6e0300700c020041b7001e40240c01c030080170000903017110070080170240c01c5d00c500080180240c01c03008010010884e84f0240c01c03008018280090300700c02004138000000240c01c4a0080161b8090306501c030080180240c01c03008100049b80240c01c8f00c020049b8000090300717403004137000090300739803008017000090301701c02028017024450300700c02104018000000240c1940328c016
  | 8, 2, 8 => 0x6e0240c00c020041c700009030ec01c03008017000090300700df00080170240c1100700c020040080000901c03008410040070000c01c030080104c1b70240c01c5d00c0228c018000002700c01c030089b6000090300300801070967000000240c04803008016000090380c05c07008017000000240c05c0700814627009030070a803008018270090300700c020040082b40903007174030080180240c01c0300801000f58
  | 8, 2, 9 => 0x903007008012bc1e70240e030070a803008018000090300700c02004b771b8090300723c0300801800009030070a803008147000097e00c01c03008017000090301701c020041b70240e0300700c020040080240c1100700c02190018000090300700c02050007000091140700c02004007000090306501c03008017000090319b01c03008017000090300700c020511d7000090301701c02004577000090305201c03008017
  | 8, 2, 10 => 0x240c01c2a00c020041b8024450300700c500080180000903003008010720670000903007298030080170240c01c03008010001b8000090301701c020049b7025221140c01c03008018000091140c01c030041370240c01c030080115c008000000240c01c020043e62b409030071d40300801800009030030080104c1c70240e0300700c020041480240e0306701c0300801813c091140c01c03008018000000300700c020041b6
  | 8, 2, 11 => 0xc05c0700c020041b70240c01c2a00c020049b80240c01c030080126c008024454600c01c030080180004f0240700c020040070240e16c0c01c030080180240c05c6501c030080180000916c0c01c030081476544f0240c01c030080180240c01d0300c020040080240c01c0314002004fc80000901c0300801070007025180300700c021040182b4091140c01c030080180245b0304401c03008018000000240c00c020041c6
  | 8, 2, 12 => 0x2b4090300700c02004668000098500c01c03008017000090301701c020043e7000090300700c0104c1c7000090300700c02004cc7024450300700c02004058000000240700c0104c0060000013c0c18403008016000000240c01c030080f6
  | 9, 0, 0 => 0x90300700c020058090300700c020041371b8090300700c02005c090300700c020049b70240c01c030080106dc090300700c020045770240e0300700c02005c000240c01c030081460240c1100700c02005c9c0240c01c030080170245b0300700c02005c090300700c020041470240c19c0700c02005c09030070a8030080170240c01c0300801001c000240c05c07008016
  | 9, 0, 1 => 0x9030070080107980903007184030080170240c01c0300801015c090300700c0228c017025180300700c02005cad0240c01c030080170240c01c0314002005c000240c01c0300413613c090300700c02005c090300700c020041c70000901c03008010018091140c01c030080170240c01c0300841005c0903007174030080170240c01c03008012bdc090301701c03008017
  | 9, 0, 2 => 0x240c01c0300810005c090300723c030080170000903003008010718000300700c020041b60240c1940700c02005ca00240c01c03008017
  | 10, 0, 0 => 0x240c01c03008016
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0df920fff000a21b710e38c20ae12490000000f0d200fc303dfcc9c7e0fc0fc0a21b71ce38c3caef24909a6b2300e0000df7fff
  | 0, 1 => 0xae12490820820ff1ffffe38c3cf33f93f20803fff1ffff208000f1ff923fff003a01b700e38c00fff26d0c30c20fc1ffe0208000
  | 0, 2 => 0xfcdffe0ffffc0ae124904514dcad3b1c3e383c3510db6f6594dc5de48e31c73c3f01f920e38000cc1c7e0e00c00a21b71c208000
  | 0, 3 => 0xf316c738618e0336381f03f03fff126d01c73df0f206df000fff000d92f3cf3dfa1d224f9a64dcccfc7e0fc7fc3a2fb71c3cf3c3
  | 0, 4 => 0xa21261000001c0c006c0000c00ff1ffff208c3c0c006c0000fc0fcd26cfc30c1fa216e33df7fe3f0ff920fff3c3fff26d0df7fe3
  | 0, 5 => 0xadd248f9a6b1cfcdffe0fffc00ff126d0c30c20aef24909e7be3fc3ffe020803ff01f920208000fc1ffe0e38c00f03f920208fff
  | 0, 6 => 0xed92f3cf3df00e0000df73c3a13b703e38c03000d92f20801cfe1fff0208000acd24809a6b00a2fb71cffffe3ae12490000820
  | 0, 7 => 0x32181f00f03f032001f00003f0120003000003ccfc7e0fe6fe3aef2490df7fffe0df120ffe00051edb6f7df7dfec9f7e0ff8fc0
  | 0, 8 => 0xee1f7fc208000fff2ed3c37c23ffdfffffff000feffdb0fffb23a0f20009a6b23fff26d0df7fffa212610c30c20ff1ffffa28820
  | 0, 9 => 0xffffff0fffc20ccdc7e0ff7fc0f31ff7fe38c3c1f60edf007fffecde7e0ff7fc0ee9e7f0fe0fe0ee926d0c30c20cc9c7e0fc0c00
  | 0, 10 => 0xa21241082082001e000fdf7ffff2ff930fff023e09f120ff8000f0ff920fffffffc9ffe0fc8fc0aef2490df7b23aefb79cfbef3f
  | 0, 11 => 0xfef26d0c30c20a2fb71ce38c3ceefe7f0fe6fe3cc1c7e0200c00fffffffbaeb23cc9c7e0e00c00aef2490820820fed26d0c30c20
  | 0, 12 => 0xff126d000000000000001c73dff2dff3cfffc3ca21b510e38820e0df120fff000ff1fff0e38c20f0d2000c30000000d92c3cf3dc
  | 0, 13 => 0xff1f7fc208000fffb7dce38c3ca2f2610c30c2000e00001c73dfff9fffffe8fe0ee1e7f0200000f0ff920fffc20a2fb71cffffff
  | 0, 14 => 0x10024f0004dca2d24109a6820f0df920e38000a21ff3fe38c3cee1f7fc208000a31b75fe38c3ca212410c30c3c5ded9ef3cf3c3
  | 0, 15 => 0xfcd26c0c30c00000000f00001f5ce48e01c73c3fcfffe0ffffe0fcdffe0feefc0ae924909a0b20f0df920e380000000000c30c3c
  | 1, 0 => 0xf3df93ffff000a212410c30c3c332381f00803fae924909a0b200f006df000c3cffffffffbef3fae1b79c208000feffff0ffffe3
  | 1, 1 => 0xee9f7fcff8ffca21a710e20c20ee1e7f0200000aed24909a68200d202cf0007df336381f03803c00e00001c73c3af126d0c30c20
  | 1, 2 => 0xf1df923fff0000f006df000000ccfc7e0ff7fe0020061c000c3c330381f03803cf2dff30fffc200f206df000c20000d12c3c83dc
  | 1, 3 => 0xa2f2610df7fe30f206dc000ffc02e061cdf7ffffff26d0db6f23aef2490820820a212610c30c3ca31b71fe38c3cfc9ffe0ff8fc0
  | 1, 4 => 0xf0ff920fffb23ee9f7fcfc8fc0dcdcfe0fc7fc0a212610c30c3ca01b100e38000ee9e7f0ff0fe0ff926d0c30c20fffe7f0ff0fe0
  | 1, 5 => 0xa0d20009a6000ecdf7e0ffffc0fffffffe38c20510db6f61841ce0de120fe600050cd92f3cf3df0f206df000c3ca21b71ce38c20
  | 1, 6 => 0xd200c30003c3eef26d0c30c20510db6f61841cf2dfd30fff820000d92f3cf01c0e006dc000ffcf0f2000c30c20aef2490df7fe3
  | 1, 7 => 0xff1ffff20801c000d92f208000aef2690db6f23a2f2410df7fffaef2490db6f230020000000ffffcdffe0ff8fc0116180f01f01f
  | 1, 8 => 0xff1ffffe38c20e0de120ff7000f0df920fffc3cff1ffff20801cf2d2610c30c20fcdf7e0ff8fc0a21a710e30c201160803007003
  | 1, 9 => 0xfe1fffc208000a21b710e38c20a2f2610df7fff00000004514dca21a710e30c3cfff26d0c30c205de00c01c73c3f0df923fff003
  | 1, 10 => 0xf1df92ffff01cee9f7f0ff8fe0f0df120ff8000f0df920bae00000e00005d77dffef26d0c30c20f0de120ff000000c0000df7fc0
  | 1, 11 => 0xecdf7e0ffefc0036001f03703ffeffff0baeb23fcde7e0ff7fc00fe06df1c7fffff1ffff61841c510db6f208000a21b71ca28820
  | 1, 12 => 0x910c20801cee9e7f0fc0fc0ee9f7fcba8b20f09f920fc80000f206df000f3f000d9203cf3c3010000f00001cfff26d3c30c23
  | 1, 13 => 0xffd26d0c30c20f09f920ff8000fff26d0c37c23fedfdb0fff000c0dc120ff70000d200cf0003df136081f00703ffedfffcfffffc
  | 1, 14 => 0xff1b7dc208000fff6ef0df7c2000e00009a6b235de48e3df7fe3ee9f7f0ff8fe0ffffffffffb23fe1fdb0208000cc9c7e0f80f00
  | 1, 15 => 0xe206d0000fe3fede7f0ff0fe0aef269c9a6f3f51048630410c000048231c73c3ccfc7e0ff7fe3ecde7e0fe6fc0fffffffe38c3c
  | 2, 0 => 0xccf06c0c30c20ee1f7f0208000000000f0003dfffd26d0c30c20ccfc7e0ff7fff00e0000df0fe0000d92f38e31ff0ff920ffffe3
  | 2, 1 => 0x110180f01901cf3ff930fff020cc9dfe0fcffc0fff26dfc30c3c012d92f3cf3dff0df920fff3c3330381f01901c00c0000df7000
  | 2, 2 => 0xfff26dcc30c3cf0df920fff0c000e0000df7b23fff2ed3c30c20ee9f7f0ff8c200f006df000ffc00e0000df7fe3f1ff92ffff01f
  | 2, 3 => 0x336381f03e03fcc1c7e0600400000930c61841c00e0000df7c20eefe7f0ff0fe0f0ff920fff003fcde7e0ff0fc0ff9fffffc8fc0
  | 2, 4 => 0x330381f00f01f000d12c3ce3dfffffffffffc20ffd26d0c300000fe06dfc30fffffdffffffffc0f0df92ffff000fcfe7e0ff0fe0
  | 2, 5 => 0xeef26d0c30c20af1b7dfe38c3ceef26d0c30c200f006df000fc0ff1ffff209000ccfc7e0ff0fe0510db6f65941cf0df920fbe000
  | 2, 6 => 0xff1ffff20803caef2490df7f23000910f2083df5dedbef3cf3c3eefe7f0fe6fe3fedfff0ffffe0116d92f3cf3dfaf326dfc30fff
  | 2, 7 => 0xe0000de6fe3eef26d0c30c20f1df92ffff000fedfff0ffffc0a21b71fe38c3cffffff0ffffe0fff26d0c30fe33f23edf008fff
  | 2, 8 => 0x5d048e31c73c3a0d2000df70000f006df0003df0e206dc000fffff1fff0208000012000f00001ff1df923fff0000ce00801c73c3
  | 2, 9 => 0xe0000c30c20006000003703ff0de120ff7000132181f01903ffff26d0c30c3caef24909a7b23a21b510e38c3caed24909a6b20
  | 2, 10 => 0xf0df920fff4dc0c206c0000fffaed24909a6000fff2ed3c31c20c09d120fc8000236201f02603faef2690db6f23fedfff0ffffe0
  | 2, 11 => 0xecfe7e0fe6fe3c09d120fd8000232301f03803ff3df93ffff03cfcfffe0ffffc3fe126d0c30c20000d92f3c83dcfcfffe0ffffe3
  | 2, 12 => 0x116180f00f01ffe1fdb0e388200f206df000b23aef2490df6fe3f0df920ffffc0aef24909a6be3f2df93cfff03caef24909e7be3
  | 2, 13 => 0x8cf04809a6b23ccbc7e0fc0fc3ff1fff0208000012000f00001f0e2069c000f3feeff7fcbaeb23a0f2000df7fff51cdb6ffff4dc
  | 2, 14 => 0xcc9c7e0fc1fc0510db6f2084dc00e0000c30c3cff1fffce38c3cf2fff30fffc20f0df920fff3dffcfffe0ffffff0f006df0004dc
  | 2, 15 => 0xf2ffd30fffb23a21b710e38c3c510db6f6584dcf0ff920fff03faed24909a6b2000e0000df6ffff01f920618000fff26d0c30c20
  | 3, 0 => 0x2000000003fa21ff3f3cf3c3a21a710e30c3ceede7f0fe6fe0fe926d0c30c20dc9dfe0fd9fc0a21bf1fe38c3cfff26d0c71ce0
  | 3, 1 => 0xcc9c7e0fc7fc3fedfff0fff000c09c120ff0000ee1f7fce38c3c0f206dc000c3cfff3edfc38c20af326df820fff11e0803df7fff
  | 3, 2 => 0xfe06df9a6fff030001f00003cffffff0ffff23b31bf1fe38c3cf0ff920ffffe0334381f03f03ca2f24109a6b23f01f920208000
  | 3, 3 => 0x510db6f659000cebc7f0fc0fe3ffff7f0ff8fe0aefb590fbeb23f21ff3c2080001100803001000fedf7fcff8ffc336201f03003f
  | 3, 4 => 0xfffb7dcffffffa21b71fe38ffffff26d0df7c20fffb7dcfbef3fff9ffffff8ffcffff7fcff8ffc0020000451fff0ce0080186303
  | 3, 5 => 0xffdffffe38000fffffffff8fe051e4863df7fffaefb79ce38c3ca2fb71cfbef3ffefffbcffff3fa0db100fbe000ffdffffe38c00
  | 3, 6 => 0xa21b71ce08c00ffffff0ff8fe0ff1ffffe38000ffffff0e38c205de48e3000000ff1ffff3cf3c3f1dfb6ffff0000f006d0000000
  | 3, 7 => 0xffffffffbef23000180f008000fff26dfc30c20feffdb0e38820ffdfff0fff000fedfffcffffc0cfbc7f0fc0fe0ae92490980b00
  | 3, 8 => 0x5d848e31c03c0ff1b7d0e38000010024f0007df5cc48e01c73c0fffe7f0ba6b23030001f0000005d048e3000000fffb7d0e38c20
  | 3, 9 => 0xbff2c939a7b23000d9203cf000f21ff3ce38c3cfe1fffc20800000200001c7fffeeff7fcffefffffffffcffff3ffeffdb0fff820
  | 3, 10 => 0xfe9fffcfc8fc05de40e01c03c0ffffffcfffffc00000000003dfff1ffff2084dcfff3edfc39c3c5de48e01c7000ffffffcfffc3c
  | 3, 11 => 0xff1ffff3cf000fffffffffff23feffdb0fffffffe1fdb0208000aefb79cbaeb23ff9b7dce08c00aefb79cffffffffffffffff820
  | 3, 12 => 0xeefe7f0fe0fe0feffdb0baeb23ff926d0c00c00ffffff0e38c20ff9ffffff8fc0fedfffcfff000f0db100e38000cf9c7fffc0fc0
  | 3, 13 => 0xfe1ffbc2080000320010000020ff1f7fc208000ff1e7f0200000a2db71cfffc3c000180f00f01f000000f1c73dffffffffe38c20
  | 3, 14 => 0x10024f000000fe1fffce38c3c4ce40e01c63c3fffe7f0ff6fe3ffdfffffffc20f0df92ffff000ff9e7f0fc0fc0ae1b79ce38c3c
  | 3, 15 => 0xfffe7f0e30c20fe1ffbce38c3c0d000c3000000ff1ffff21901c5ce48a01c7303ff1b7d0208000fffffffffffe0ffdfffffffc3c
  | 4, 0 => 0xfffffffe38c3c0e20490000b23cc9c7e0ff0ffcf1df963fff0c0eeff7f0ffefe3000180f00901c500db606594c0eeff7fcffffff
  | 4, 1 => 0xaefb790fbec200080000df0ffcfff26d0df7fffffffff0ffffe3ff1b7dc2080005de48e3186303fff6ef3c30c20f2dff3cfff000
  | 4, 2 => 0xe4823df7fffeeff7fcfeefe300048231c73dfff1b7dce38c3c50c48201c7000eeff7fcff8ffcffd26d0c30c005de00c0000000
  | 4, 3 => 0xaefb790fbef23a21b71cffffffeefe7f0fe6c2051048631c73c3ffff7fcff8fe0ee9f7fcfc8fc0aff26df9a6b2300000001c73c3
  | 4, 4 => 0xffdfff0ffffc0ee9f7fcff8ffccc9dfeffc8fc0fffffff208000a21b71ce38000510db6f6484c0500d92065900000000030003c3
  | 4, 5 => 0xffdfff0fff000fffffffffefff0f206d0000fe0fffe7f0ff7fffffdfffffffffc00000000410dccc9d7ecfc8fdcccfc7e0fc6fc3
  | 4, 6 => 0xce9c7fcfc0ffcfff6cf39a6b23ffffffffeefe3ffffff0e38c2000200000003c3aef2490db6f3fa0fb100fffffff2fff3cffffff
  | 4, 7 => 0xfffb7dce38c20ffdfffcfffc3cee9f5b0ff8b20fffffffa28820020001c00003caef24909e7bffdd9cfe3fc1fc0ddfc7e0fc0fc0
  | 4, 8 => 0xfe9fff0fc8fc0f0df923fff3c3ff9f7fcfc8fc0aedb79cfbef3cff9fff0fc8c00dd9cfe3fc0fc0ccbc7e0fc0ffff0f2000df7fff
  | 4, 9 => 0xae9b79cf88f00feffffcffffffee9f7fcff80000f206d0000c20f0df92cfff01cff9fff0fc8fc00000803007003fffffffffffe3
  | 4, 10 => 0x48230410c0cc9c7e0fc7fdfff1fffc208000af3b7dce38c3cffdffffe38c3cfffb7d0e38c205dc48e31c70005104863000000
  | 4, 11 => 0xf2db71ce38c3caef2490df7fffaef24909a6fffeefe7f0e20c20ffffffce38c3c400d36c6584dc0220010000023ffffff0ffffff
  | 4, 12 => 0x11e0803df7ffffff6ef3c71ce0000d92f3cf000fedb7dce38c3c0004823000000000d92f3c83c0ff9ffffff8fe0a27b71ce3fc3f
  | 4, 13 => 0x116080303703feede7f0fe6000aed24909a6b00ffdfffffff820012024f000fffffdfffffeefc0ff1ffff659000fefffbcfffb23
  | 4, 14 => 0xffffffffbeb23ff3ffff208c20fffb7dce38c20ffdffffbae000002000f000fff51048634514dc000d9203cf3c000000000004dc
  | 4, 15 => 0xfedffbcfffc3cfe9fffcff8ffcfefb590e3882011e180fdffffffedffbcfff000a21b71ce79cfcaef249f9a6bff00000000410c0
  | 5, 0 => 0xffdffffff8fc0fddf9e3fff00001e024fdf7fffeefe7f0ff7fffff1fff0208000ff1f7fce38c3ca31b75fe38cfcaef6cb39e7be3
  | 5, 1 => 0xf0d2000df7000dd9dfeffc8fc0fef6cb09e7b235d000c0000000000000f000000fff26dfc30cfcfeffff0ffffe0fffb7dcfbef23
  | 5, 2 => 0x110180f008000eedf7fcffeffc000482f1c73dffeffff0feefe3ff1e7f0200000ffffffffffc3cfffffffffefe3ffffff0baeb23
  | 5, 3 => 0xc0000df7c3c00e0000db6f3fb31bf1fe39c3ca2db71cfbec3ccc9c7effc0fdfff1ffffe38c00000000000701faefb79ca28820
  | 5, 4 => 0x8018700e30c3cffffffce38c20ae1b590e38000aefb590e38820ffdffffbaeb00116180f03f03fcd9c7effc0fdcfefffbcfffc3c
  | 5, 5 => 0xffdffff3cf000fffffff38e30300e00001c7fffae3b79ce38f3fffffff0fbef23cc9cfe3fc7fc3fe9fdb0fc8b00ae1b590208000
  | 5, 6 => 0xffdfffffbec3cfefffbcbaeb23a23b71ce38ffffff26d0c30fffff1ffff2490c0cc9c7e0fd1fdcae1b79c208000000000f0000dc
  | 5, 7 => 0xff7ffff20f003a01b100e38c3cff1fff0208000ffff7fce38c2051e48631c73c300e000fdf7ffffffb7dca28820f0dfb2cfff41c
  | 5, 8 => 0xaef24909b7b3f0060000007003ffffffffe8fe0f21ff3ce79c3c000000001101c00e48231c73c3fcff9a0fff303a0db100fff000
  | 5, 9 => 0x5104a6f0414dccc9d7ecfd8fdcff3ffff208b23ffffffcfffc20fffffffff8ffca21ff3cfffc3cffff7fcffefffeefa7d0e20c20
  | 5, 10 => 0xfeffdb0a28820000d92c3cf01caefb79ce38c20fffb7dcbaeb23fff26d0c37c3ffffffffffff3ffefffbcfbef3fee1e7f0e20c20
  | 5, 11 => 0x500db2c65941c01000430000c0fff26d0c71cfcfdff9e0fff0001100803000000fffb7d0fbef23ffdb7dce3800000000005d77df
  | 5, 12 => 0xffffff0bae820ffdfffcfff000ee9f7fce38c20ff9f7fcff8ffc010024f4514dcaedb79cfbe000ffffffffbef3fff1ffff2083df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8df800fff010001b71cefbd7dffffc95104202f8c07ff000fefc89c7eafc0fc8001b71cefbd7dffffc959a6b270000000efbd7d
  | 0, 1 => 0xffffc959a6b27fffffffffffffffff815104027fffffff104282ffff801fff012001b708efbd58ffe0000000000f8dffea104280
  | 0, 2 => 0xf8dffeaffffd8ffffc9575d65a073b0e3efb292000036a6594d8ffe48e3104282f8df800fff010c89c7eafc0fc8001b71c000000
  | 0, 3 => 0x1b4768a29a5376381503f037ffe0000efbd7d07207ff000fef001fffffffffff8dfb6a9a64c8c89c7eafc0fc8001b71c000000
  | 0, 4 => 0xefbd7d00007ea000fc8fffffff104fef00007ea000fc8f8c001500002700048e3104282f8df800fff010ffe0000000000
  | 0, 5 => 0xf8dfc809a6b00f8dffeaffffd8ffe0000000000ffffc959a6b27f8dffea1042a5f8df800104000f8dffeaffffd8f8df800104d6d
  | 0, 6 => 0x1ffffffffff0000000efb010073b709efbd5a001fffffffffffffffff104282f8dfc809a6b00001b71c000000ffffc95104b27
  | 0, 7 => 0x72381503f03707200150000270720001000002c89c7eafe2fedffffc95ffff7ff8df800fff010000036a6594d8c89f7eaffbfd8
  | 0, 8 => 0xfffffff104282ffe0801004002ffffffffff292ffffc95fffb37f8df8009a6925ffe0000efbd7d0000000000000fffffff9a6ba7
  | 0, 9 => 0xffff800fff010c89c7eaffbfd8001b77eefbdfd3760fff004feff8dffeaffffd8c89f7fefe2fedc880000000000c89c7eafc0fc8
  | 0, 10 => 0x1b4148a29250000000efbd7dffff815fff037c89f000ffb010f8df800fffd7df8dffeafc4fc8ffffc95fffb37fffff9dffff7f
  | 0, 11 => 0xffe0000000000001b71cefbd7dffffffffe6fefc89c7ea100fc8fffffff9a6ba7c89c7eafc0fc8ffffc959a6b27f8c0000000000
  | 0, 12 => 0xffe00000000000000000efbd7df8dff1cfffd7d001b414efb935c89f000ffb010ffff800fff010f8c0000000000001fffefffffd
  | 0, 13 => 0xfffffff104282fffb71cefbd7d00000000000000000000efbd7dffffffffe6fefc89f7fe100280f8df800fff010001b71cefbd7d
  | 0, 14 => 0x36a0004c8f8dfc149a6925f8df800104000001ffffffffffc89f7fe100280001b77eefbdfd001b414efbd7dfffffff104282
  | 0, 15 => 0xf8c00000000000000015000027ffe48e3104282f8dffeaffffd8f8dffeafe6fc8ffffc959a6b27f8df800fff0100000000efbd7d
  | 1, 0 => 0xffff815fff0120000000efbd7d3763815004027c89f4949a2b2507207ff000fefffffffffffffffffff9d104202fffffffffffff
  | 1, 1 => 0xc89f7feffbffd001b71cee2d6dfffffff104282ffffc959a6b2707203eb0006ca376381503f03700000000000000720000000000
  | 1, 2 => 0xffff801fff01207207ff000282c89c7eaffbfd8000071c000d6d376381503f037f8df800fff01007207ff000282001f7feffbffd
  | 1, 3 => 0x7207fe000fed000071cefbd7dffffc959a6b27ffe00000000000000000efbd7d001b71cefbd7df8dffeaffffd8
  | 1, 4 => 0xf8df800fff935c89f7fefc0fc8f8dcfeafc4fc8001b414efbd7d001b000efb010c89c7eafc0fc8ffe0000000000fffc7eafc0fc8
  | 1, 5 => 0xf8df8009a6000c89f7eaffbfd8fffffff104282000036a6594d8f8df800fe6000f8dffffffffff07207ff000fef001b71c000000
  | 1, 6 => 0x7200e3000282ffe0000000000000036a6594d8f8dfc14fff935001ffffffffff00007fe000fedf8c0000000000ffffc95ffff7f
  | 1, 7 => 0xfffffffffffff001ffff104282ffffc959a6b27001b414efbd7dffffc959a6b270000000000d6df8dffeafc4fc8376080101d012
  | 1, 8 => 0xfffffff104282f8df800fff010f8df800fffd7dfffffff104282f8c0000000000f8df7eaffbfd80018708ec0d483760801004002
  | 1, 9 => 0xfffffff104282001b000efb0100000000efbd7d0000000659458001b71cefbd7dffe0000000000ffe0000000000f8df801fff012
  | 1, 10 => 0xf8df800fff010c89f7eaffbfd8f8df000ffb010f8df8009a60000000000659458ffe0000000000f8dc000fc00000000000efbd58
  | 1, 11 => 0xf8dffeaffffd8072001503b037fffffff9a6ba7f8dc7eaffbfd807207ff000feffffffff75d6da000036a000080001b71c8a2925
  | 1, 12 => 0x1b71cefbd7dffffffffc4fcac89f7fe9a2ba5f8df800fc400007207ff000fef001ffffffffff0000000000000ffe0001000002
  | 1, 13 => 0xffe0000000000f8df800fff010ffe0000000000ffffc95fff212c89c000ffb01007207ff000fef3760815004027f8dfffefffffd
  | 1, 14 => 0xfffb71c000000ffe480010400000000008a2925ffe48e3104282c89f7feffbffdffffffffffbb7ffffc95104202c89c7eafc0fc8
  | 1, 15 => 0x7207ff000feff8dc7eafc0fc8fffff9d9a6f6f000006200008000048e3104282c89c7eaffbffdf8dffeafe6fc8fffffffffffff
  | 2, 0 => 0xc880000000000fffffff10428200007ff000fefffe0000000000c89c7eaffbffd0000000ec0d48001fffffffffff8df800fffd7d
  | 2, 1 => 0x19010ffff800fff010c89ffeaffffd8ffe0000000000073fffffffffff8df800fff010376381501d0120000000efb010
  | 2, 2 => 0xffe071c000d6df8df800fff0100000000efb935ffe0801004002c89f000ffb01007207ff000fef0000000efbd7dffff801fff012
  | 2, 3 => 0x376381503f037c89c7ea7406c800003086594580000000efb010c89c7eafc0fc8f8df800fff010f8dc7eafc0fc8ffffffffc4fca
  | 2, 4 => 0x376381503f037001ffffffffffffffffffff292ffe000000000007207ff000feffffffffffffdaf8df815fff012f8dc7eafc0fc8
  | 2, 5 => 0xffe0000000000073b7ffefbfffc88000000000007207ff000fcafffffff104282c89c7eafc0fc8000036a6594d8f8df800fff010
  | 2, 6 => 0xfffffff1042a7ffffc95fffb37001b7ffefbfffffe4beb104282c89f7fefe2fedf8dffeaffffd8377ffffffffff07207ff000fef
  | 2, 7 => 0xee2d6dffe0000000000f8df800fff010fffffffffffda001b7ffefbffffffffeaffffd8ffe00000000003763fff004fef
  | 2, 8 => 0xffe48e3104282f8df800fff01007207ff000fef07207ff000feffffffff1042820720015000027f8df800fff010ffe4881104202
  | 2, 9 => 0x3b035f8dc000ffb0100720015019037ffe0000efbd7dffffc959a6b27001b414efbd7df8dfc949a6b25
  | 2, 10 => 0xf8df800fff45800007ea000fedffffc959a6202ffe0000000000c89f000ffb0103763815026027ffffc959a6b27f8dfffefffffd
  | 2, 11 => 0xf8dffeafe6fedc89c000fd9010072301503b037ffff815fff037f8dffeaffffd8f8c0000000000001fffffffffff8dffeafffffd
  | 2, 12 => 0x376381503f037ffffc95fffb3707207ff000ba7ffffc95fe6f6ff8df800fffd58ffffc959a6b27f8df814fff035ffffc959a6b27
  | 2, 13 => 0xc89c4809a2b25c89c7eafc0fc8ffff8001040000720001000002072079d000f6ffffffff9a6ba7f8df800fffd7d000036aefb4d8
  | 2, 14 => 0xc89c7eafc0fc8000036a0004c80000000efbd7dfffff1cfffd7df8df800fff010f8df800fffd7df8dffeafffffd07207ff0006ca
  | 2, 15 => 0xf8dfc14fff935001b000efbd7d000036a6594d8f8df800fff035ffffc959a6b270000000efbd7df8df80075d010ffe0000000000
  | 3, 0 => 0x25001ffff1042820018708efbd7df8dfffefe6fedf8c0000000000c89c7eafd9fd8001bf1deffd7fffe0000000000
  | 3, 1 => 0xc89c7eafc0fc8ffffffffff292c89c000ffb010fffffffffffff072071c000d6dffe0000000000073b7ff8a2fef0000000efbd7d
  | 3, 2 => 0x7207ff8a2fef0720015000027ffffc95fffb37001b71cefbd7df8df800fffd58376381503f037001b4148a2925f8df800fff010
  | 3, 3 => 0x36a659090cfbc7fffc0fefffff7eaffbfd8ffffc95fffb37f8dff1c1040000000000000000f8df7feffbffd3760015000027
  | 3, 4 => 0xfffb71cefbd7d001b7ffefbfffffe0000efb010fffff9dffff7ffffffffffffffffff7feffbffd0000000659d7dffe4881104202
  | 3, 5 => 0xfffffff104282ffffffffc4fca0000062efbdfdfffb71cefbd7d001b71cefbd7dfffff9dffff7ff8df800fff010fffffff104282
  | 3, 6 => 0x1b71cec0d48fffffeafc4fc8ffffffffff292ffffc95104202ffe48e3104282fffffff104282f8dfb6afff0900720000000000
  | 3, 7 => 0xfffffff9a6ba70003815004002ffe07ff000282ffffc95104202ffff800fff010f8dfffeffffd8cfbc7eafc0fc8ffffc95984b02
  | 3, 8 => 0xffe48e3104282fffb000efb01000007ff000feff8c48e2104280fffffff9a6ba70720015000002ffe48e3104282fffb708efbd58
  | 3, 9 => 0xffffc959a6b27001f800fff010f8dff1cfffd7df8dfffe1042800000000efbd7dffffffffffffffffff9dffff7fffff800fff010
  | 3, 10 => 0xf8dfffefc4fc8ffe40e2100280ffffffefffffd0000000000d6dfffffff1046caffe0000019010ffe4800104000fffff1cfffd7d
  | 3, 11 => 0xffffffffff292ffffffffffbb7ffffc95ffff7fffff800104000fffff9d9a6b27fffb71cec0d48fffff9dffff7fffffffffff292
  | 3, 12 => 0xfffc7eafc0fc8ffffc959a6b27ffe0000000000ffff800104000fffffffffffdaf8dfffefff290f8db000efb010cfbc7fffc0fca
  | 3, 13 => 0xfffff9d1042020720000000000ffff7fe100280fffc7ea100280001b71cefbd7d000381503f03700007ffefbfffffffffffff292
  | 3, 14 => 0x36a000080f8dfffefffffdffe48e3104282ffffffffe6fefffffffffff292f8dfffffff292fffc7eafc0fc8fffff9dffff7f
  | 3, 15 => 0xfffffff104282fffff9dffff7f07200e3000282fffffff11d292ffe4881104202fffb000000000fffffffffffdafffffffffffff
  | 4, 0 => 0xfffffffffffff0720495000b27c89c7eaffbffdf8df862fff090fffffffffffff0000000019010000036a6594d8c89f7feffbffd
  | 4, 1 => 0xffff800fff0100000000efbd7dffffc95ffff7fffffffffffffffffff9d104202ffe48e3104282ffe48e3104282f8dff1cfff010
  | 4, 2 => 0x48e3ffffffffffffffe6fef00048e3fffffffffb71cefbd7df8c4800104000ffff7feffbffdffe0000000000ffe0000000000
  | 4, 3 => 0xfffff9dffff7f001b71cefbd7dffff800fe600000048e3104282ffff7fefc0fc8ffffffffc4fcafffffff9a6ba70000000000000
  | 4, 4 => 0xfffffeaffffd8fffffffffffffc89fffffc4fcafffffff104282001b71cefb010000036a6404c8000000065901000000e3000282
  | 4, 5 => 0xfffffeafff290fffffffffffff07207ea000fc8fffc7eaffbffdfffffffffffff0000000659458c89f7feffbffdfffcfebfc4fca
  | 4, 6 => 0xc89c7fefc0fedffffcf79a6ba7ffffffffe6feffffffea1042800000000000000ffffc95ffff7f001b000efbd7df8dff1cfffd7d
  | 4, 7 => 0xfffb71c000000fffff1cfffd7dc89f494ffbb35fffffff1042820000014000025ffffc95ffff7fc89c7eafc0fc8fffc7eafc0fc8
  | 4, 8 => 0xffffffffc4fcaf8df8e3fff292ffff7fefc0fc8f8dff9cffff7dffff800fc4000fffcfebfc4fcac89c7eafc0fedf8c0000efbd7d
  | 4, 9 => 0xfffff9dfc4f4afffffffffffffc89f7feffb2900720000000000f8dff1cfffd7dfffffeafc4fc80000801004002fffffffffffff
  | 4, 10 => 0x62000080c89c7eaffbffdfffff1c104000073b71cefbd7dffffffffffffffffb000efb010ffe48e31042820000062000080
  | 4, 11 => 0xf8db71cefbd7dffe0000efbd7dffffc959a6f6ffffffff104282fffff1cfffd7d000036a6594d80720015000027ffff800fffd7d
  | 4, 12 => 0x3760801effd7fffe0062000080001fffffff292f8db71cefbd7d00048e3104282001fffffc4fcaffffffffc4fca001b71cefbd7d
  | 4, 13 => 0x376080103f037ffffffffe6282ffffc959a6b02ffffffffffbb7000036a000dedffffffffe6fcafffffff75d292fffff9dfffb37
  | 4, 14 => 0xffffffffffbb7fffffff104282fffff9d104202fffffff9a628200007ff000fef00000626594d8001ffeaffffd80000000000448
  | 4, 15 => 0xfffff9dffff7ff8dfffefffffdfffb414efb9350000000efbd7dfffff9dfff212001b71cefbd7dfffffff9a6fef0000000000000
  | 5, 0 => 0xffffffffc4fcaffff8e3fff292000036aefbdfdffffffffffffffffffea104280ffff7feffbffd001b77eefbdfdffffcf79a6ba7
  | 5, 1 => 0xf8c0000efb010c89c7eafc0fc8ffffc959a6b27ffe000000000000007ff000282ffe036a0004c8fffffeaffffd8fffff9d9a6b27
  | 5, 2 => 0xf8dfffefffffd0004fff104fefffffffffe6feffffffff104282fffffffffffffffffffffe6fefffffc959a6b27
  | 5, 3 => 0xefbd7d0000000efbd7d001b71cefbd7df8dff1cfffd7dc89c7fffc0feffffffffffffda000000003b035fffb71c000000
  | 5, 4 => 0x18708efbd7dfffff1c104000ffffc95fff212fffb000efb010fffffff9a6b82000000003b035c89c7eafc0fc8fffff1cfffd7d
  | 5, 5 => 0xfffffff104282fffffff1042820000000000d6d073b79defbf7fffffc959a6b27c89cfebfc4fcaffffc95fc4b02ffffc95104202
  | 5, 6 => 0xffffffffffffffffff9d9a6b27001b71cefbd7dffe0000000d6dfffffff104282c89c7eafd9fd8fffb71c000000000036a0004c8
  | 5, 7 => 0xfffffff104282001b000efbd7dffffc95104202ffff7fe100280000006200008000007ffefbffffffb71c8a2925f8dfb08fff458
  | 5, 8 => 0xffffc959bfb370000000000000ffffffffc4fca001b71cefbd7d000000001901000048e3104282ffff881fff212001b000efb010
  | 5, 9 => 0x36a0004c8c89c7eafd9fd8fffffff104ba7fffff1cfff010fffffffffffff001ff1cfffd7dffffffffffffffffb71cee2d6d
  | 5, 10 => 0xffff800104000001ff1cfffd7dfffff9d104202fffff9d9a6b27ffe000003b035ffffffffffffffffff9dffff7fffffffffe6fef
  | 5, 11 => 0x3086594580000062000080ffe0000659458ffff800fff0103760801004002ffffc95fffb37fffb71cefb0100000000efbd7d
  | 5, 12 => 0xffff8009a6000fffff1cfff010c89f7fe100280ffff7feffbffd000036a6594d8fffff9dfff212ffffffffffffffffffff104fef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 744 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 744 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 744 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 744 then wireAt i else 0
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
  | 5 => 29
  | 6 => 1887
  | 7 => 4644
  | 8 => 883
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa210620ee83ca36e47ad973dd1a5b1ccbbd23b8b6eed59cb5a82bdca7fed1d9a227e4fc9f36a40592dd1ac8912ef9c28ef611027ba2ee446403262857192591541d32ab502713244d0bc2944ba9d3943fdd962038b6d6a1377d550c32dec1332efa6a471976a9f918d8238e18636a940f47859b
  | 6, 0 => 0x77f82f30759a7c00740f164072b874506ddfe6606974e470684c6cb067eff1d060d28c7060d1ece05f3829805b67ab305b0ce0705a60b080573298d0567fa510559f6f2055323a5051c37b704ef634a04afd2ca049f899a043b31770434619d041b54f6040fa4b803fa53f803e114f803d201c103b7290e03a9ed5e039208d603849892037ac8dc03454ebf0307c99e02f4eecb02ddebce02ba592d02a700e90222ee540211667a01eae11801cfdee3019fe3bc019a0d4d0184870601766d810167c1aa015216f801129ce2010c7f3d00f8abef00c2068600bf18a70099314e0091daa40090f864007ed4ef007821f900598859003d46f100346c850017740d
  | 6, 1 => 0xffb10dc0fd44d100fb71aff0fb606520fb28dd10f6b2c8f0f52770e0efe0b3a0ef3b0d10eda8e100eccb7400ec8862d0e33c7b90e2146200dff31450d8147990d6e65f60d5babb30d5b38fa0d2510460d069ba00cf7765c0cea3ee90c8b94d40c86d19d0c76b2fc0c6858de0c4b6fa60c4514960c0bba520be6965e0bc595cd0b7d11210b741ce40b1fa8ff0b0e61600aeb2e650ab8d7b40ab1918c0aa1e3fc0a5cc6ef09fa4f0909d61b6709d5ab84097f4255096d5725095e84ee09410b66093731e709209a710918542608c5406308c070ee08770ba608703363085c73e408497536084687ce080ee65a0807682c07f31f2207f0940f07ed1c7c07d76952
  | 6, 2 => 0x1850c804182be3b6180126b817f8830c17f2837817ace86d1783e55117802805177c24c61765f31f17169161170c36f816b506d916ab8c8d16612fb9164e746c163ee1681615b491160be5361603466915d3fd2b15aa85e9158d7e83157a5f101561ff3b153dc90f152894da1469f1a5145691c61441ee7914230f881418d8901411bdaa1401f9ec138581fe1344de6f13184b0412e2b22b12cdd94b12aa2150129fea291263f20b1242351f12348d041216be4a1214f0d911692337116237f1111898751114e67511062ea810f7781810e6c21710dcc76910d2472810d1e37410c63b4a108dfb00108d2ef010886d1610737b161067322d10241e6c10229977
  | 6, 3 => 0x21d6d25821bdb79521a84b1b2177cca0216f05b0215654532110947b20d9556b20c2b35620b3056120929a79208a8efc201efaa420067cd61ff2102c1fdd18991fdbc3411fd528dc1f9bb4211f98ae2c1f90264b1f8f9bdb1f8b04051f22c1191f21d40d1eb0d6b31e90bd9f1e5c78671e46d4bc1e0b9a8c1e06cafd1dced36e1d7550671d4a39ee1ccc88a01cc77e8a1cb88b5f1cb356241c89f3191c89f04f1c78fc451c7212bd1c5e7dce1bb9f6c01ba9988b1b8bcb401b76a7e51b715f4e1ae554351aaedc731aace10f1a2c019b19b9c86819a4c687197e5ef619799bfd196ca7cb195c3283191c1d0918f3b45018e3578118d9fb1c18a28870185ae160
  | 6, 4 => 0x2bc7bccc2b8ad2742b8a4c822b80f2122b77b51c2b4fd7bb2b00ec7e2af417682aeafb3c2a60fae72a0c930729e086b329cea7ef29b9a4cd29b91f8b298caa25291dfbec291cc4a9290e5665288899a1286ceb26280c836027c91981272ee6e72709077926da533426d98f6026af087626871db6267bf338266d68fb2656274f26417fbf2618eeb52618229926135ace2612191226045e2925fe2e6a24fc96af24f7fe9d24df4e5224c94484248fac64241c10242417a42e241394c323f5c1e923e96baa23dd5eba23d8bccd23b904e722fa285722daec1522d1ce0822c3483722b4741e22856090226a0223225b92f7220977e721fd2f8721fbb8c821f40ce0
  | 6, 5 => 0x355255273541799934b9a36934b4ec9a34aec5c53498cb27348aea00340a1bd9340390f133f5467333d88edc33b796cd339a36b63388ca003387c5c4337cb72f336981e9334fa3ad33347131332ee49d330864a332546924324f8518323ceade32124cbd3204226431fe9b8531bfdf9c31b16a0b31a5304c3153de6431088d6930dfecad30c2e3c530b17a1b307fd5a42ff75b7e2fd2dc832fac02022f9cc8322f98c1712f6155352f4c27a32f1607bd2f1051e62e828bd72e4e3fca2e24c0572dc437312d7859662d6cc1652d50386a2d4ed0932d27a7602d05118e2ca7cc942c6f9da32c5e54df2c50ed702c05dd8b2bf9abf82bf0eb492bdf030a2bd18b0e
  | 6, 6 => 0x3e51fe3b3e32b2353e1d34483df7c99c3df477883dd67f2b3dbad3cf3d997e633d7b1e3a3d6e69073d44cfd23d22d0e43cecf5b13ce774a63ce2c1c13cd6190a3c85adbc3c394efb3c07c4dd3be6efd13bc0c3cb3bb056a63b2d0ade3aaaf6cd3a5309ac3a2c1a463a151ed13a140a0e39fb5db839f0f97f39b2d81e3994df69395f96ae395acc26393630d93932ec553925fe3a38e3714138c2cc7738bf632838bcea35388936d038650d42382c4779381aa4aa37e7eb9e37d1bf1f37c1dc2137aeca81379a7acf37908fd637178ada371275ec36cc1109365259a536499911362447b536214d0036082a8735d92fb935a13a27359b177d3591448235823129
  | 6, 7 => 0x4654f8f04644fb0d46341cd245f7fc1c45ce203a45c9a08d458eb14b456b353045356bba451a7cea4518752444fc22f344e2737744dda1c844d61e4244b5f23c448e92174484e4274459c9ea443756394435bf954421a80f441ceac043dbd8c143cfd02243bac60d43a5743a43a1de0c4390004643348b3c4330fd7e431786eb42bea5c442b2771e428c883442535d77424b102241c9291e41a5c980419c09a04197cdb1417ecd76417ae7e7417a81cf4133d041412982ce41204cd840ddeade40c06ec940710ef040413b4240405d43403c3ff54034b735402e5661401fce324016a8403fec79283fde26393f3923a63f25fd303f082ffe3e83a7693e58abd8
  | 6, 8 => 0x4df6cd324debc70e4de1bf624dc98a5c4d84e7074d7087394d5c4bda4d556cbf4d35b9f34d2a1ffc4ce4e4d04cd01e9a4cc9d5864cc6026d4cb302b94c91dafa4c2f60cd4c01b7b94bd0eb074bc910224ba753a64b70540d4b6882954b3f38e44b32e1e84b3060ba4b294c914b0b819b4b0b17e04b093a034acd27964ab096b74a55eed64a40e9ff4a1e474449a4ba1c499b524549904cc4497e066349734bf4497311934940b5f64923d2fb48facd0148deb89248893a7a4878fb4b486acab0481e8639481d910d48155d5247a379854789a6fd477263a3476c87f44745001346f9929746f8474e46e8148746d19a32466e6e5b466a846246604c0b465c9110
  | 6, 9 => 0x555b70a55554e747551cf90e550b727354fa7fb954ef863654b8be01547db4535470275c54472c41543154da5414502c5406794953ff44fb53de15c253da5ec753c7623e53c24f5553756a1e533535615317ee905306af2e52edf9b352c2d11b52adb8d2529a10bd5270636352475807524590805219976751c8cde05176c6155156732751551b20514d96cf5145547f5102660350fbe2dd50e55a4450dbac3650ce782350b372c7508cbf0e507c18da5073a573505c66ad505bfdf1504483b2501b42cd4fde0d8b4fa35e794f92f92a4f8a3cb44f8965244f85d0be4f5a6fd74f02fe524ef755754ec6057e4eb232304e838fd64e5a38bd4e4b60e54e2ee362
  | 6, 10 => 0x5e3917b65e2481445dfe03705df57b305daae2ad5da858db5da183575d900afd5d1f17925d132e8b5d0117be5cc125815cb7917b5cb6f9d75cb15bad5c86ba0f5c1eece45bfa05395bf0e2135be755de5bce51b95b8061ae5b7027a85b69abec5b4b99f45b1531f45ad1c1b55aada6eb5aa924fb5aa1ad105aa09d345a8a78315a54c0195a2cc3f45a24d2075a1567d959c3189a597f1c0e58f7281958bcfd2358a5bb28589e91c258755c2058575cbc58330b1f58316571580dbe8957ec096e57c8fdb757a245ae578794ff574e865e57180b2f570fdb9c56e453b8566688e15638a8ea563267f6562589e15613976855f2918a55c6f5f955a88e45557784d6
  | 6, 11 => 0x6728527a66b482ed664a7a6266427f57662662dd65fcb67365cca1a3657e37b6656c7857655ba449655a3d226553f23b65229c2664d017a26434111b641a541a641928ad6412375463f097a363eedb5963cbb92963b839f3635783f26341b5bf63388de6632b41c66327452262dd466262d8cb5d62c3f42d62ba083162adb87e628562b16283139e626a653862546d5562546621625429c76207639a61ebfcf861a85c25618902256167f145615d6b3f6145929d6136b106612d71526114ca0460ea01f160d5834a60c081b7605fd10560596506604f27d66013059f6005e0c45fae7b465fa5ca425f19c6fe5f07bf1b5f05291d5ec004205eb0fe595e46b531
  | 6, 12 => 0x70c44dfb70b2846f7069fae47045b5c470429d566ffdc76a6ff442ca6ff14a9a6f1a294f6f1230736ef65ea56e92c66f6e5c684f6e5459166e4d8bd16e4806806dc9282e6dc2aca36d601cda6d5776cf6d51f1806cc5d71b6cc220206cb14bab6cad05f76c91467e6c8913746c5a34c56c20a5576bf0de9e6bca71ef6ba2e3c56b862f1c6b8293ac6b565c8f6b2ed6a86b2ac9b66b1da7056aba7bd46a860ee16a7b82436a5370716a36bc496a1cc2606a10d72669fc64d76999f0b269904ec969631ecc69627b626910388368b265ff689eda766874bf0568571d05684e5a516842313067cb503567bb5db467a1484c67734ea9676b512f6733f57c6733223e
  | 6, 13 => 0x79f1d50a79cac48379bf63cc7998894b798a9fc4794ac51579419307792ad2ef79200ff079010d8978fae8b078fa52ae78eb4ea278c7d28f78425a95783e3a917830bf1a7808526f77f1366377efbb2077c4858f77a6465c778a1ccb7751c4e1770c55387706196e767f984c765293bc7620e91e76066d947603a2dd75e60b9275a04732756e7b68750dd57c74fba27874eac37674d8a36c742551f3740bdf8c73b74bd973a019677397d8a373903bd37318f06a7309227572f9122672f3ad0c72ef6dca72d76d65729c6145729acbe5729461e8723c68757221156d722046f471eb314e71a8d4f0713c9a2171174ea470fa58cb70eeb98c70dec19470dafdcc
  | 6, 14 => 0x82d62f5382c13d1182be7ae0828ebe068272df24826dc23682435b528235d442823172d882102af582064d6581bd1732818f753d817986fa8114d2c0810b896f80fdd74280e86ade80d5b09b80ad4d1480a89345808661d78085455380760ec6806b5bd7801b8af280090b597ffba2127fea7edb7fe6d7ab7fa08e237f85c0f17f67f59a7f5540ab7f39b5777ef826717ec498217ebbf5807eb988177e6b005c7e01bce67dc78b817dc282da7d4832e37d3e216c7d02a9027cd889d67caeffdd7ca423e57c06f5ba7be36d2d7be1e93c7bca27bb7bb1f6017b7902c07b2e1ccb7acc2fde7a91e41c7a6f5a907a6264637a54bee77a32935a7a2269da7a0a73b1
  | 6, 15 => 0x8a2f0bc18a29f09e8a1c6d558a18015f89ea70d589c682ed89b22b01897d0b8e897892908965372889601cb5895f2e50891bddfe890fb8be88fcfe5588d6051288d0fdae88c5b79a88340bd488272ad888263da4881f883d880feb42880c8fed87faf36c87b569308781cbe38779fbe0876e59548759faf88755af5187266b26870cce28869a78f58625a38e85c25d3885c249c085b7a7b2859e4785859e31c0859bce8f858ef5c1856a29a685281c198514512885046e9a84fccbd184bfbd7584a0f8848464003e83f7869883e750a883d1e64383d00cb783be636283b4104883a23d2d8376a16083742a3d8373aa1f83555074833937fe82f225d882e41c91
  | 6, 16 => 0x93a4b7de9391693f9350dccd93505b17931b7a5f92cfde1a92b1c299927bb89d9212309c9208fdc891de223791d7069f919ceebc9180cfe591662ced90f9298090dd9c26905ae4c090480c51902d5b0c8ff2b3db8fbe575f8fa1e4178fa1088c8f35e3838f2f69968ecbc10a8ea02d678e95d4808e953daa8e5d396f8e5858c68e40aeb68e33b0768e15b8678e13f7218de4435a8d927a558d7ea7078d5541328d26ad948d20a1288d1551f88d1450328d0791ba8cac4cf48c9621f18c95ff338c78e2518c7501948c58bf8e8c20e28b8c0b847c8bdce5058bc342ba8b8de4ab8b5047138b34a47b8b08084d8af066f98ad191888a855a0b8a4dc14f8a34f76c
  | 6, 17 => 0x9d6958ea9d62c2819d132a089d0174339cf9762e9cf3552c9ce633969cdd57e49cb0dbb69c71c38f9c1b53ef9ba183559b9907e59b8406529b721ad69b52b2589ab864a89a7a3df19a75c6029a54581c9a51ca099a0742b199b24a81998a7148989e750f9894342e9852c3d2981e60f197e1941497843901975b82aa96f0925796e6aef496ced10796aada79967355c09669206d9652bc13960d6e4695e9fdcf95e6e86595e4142b95da9f5395b0622e95ab19329579562a9570d31495521fb2950fa57494f8e30594dd2f2e94ab37b3949ff0ee948d87bb948022a494768f27945f6d9c94517a42944b700294425858942816da941051d893c6f49093c6ec7c
  | 6, 18 => 0xa5c54775a5c1ad00a579af68a5288388a4fc1fe6a4f0e312a4e9a4bfa4e3e54ca4cf7ffaa4c961dda4a48469a490d4dca40a7036a409a3e6a3f3f09da3ebee37a3e82594a3c1924fa346a2fda3334d37a28883b8a264cce7a258d055a23f2cb7a21979b7a204a732a1f77a17a1cae8caa181df95a180f17aa1698f59a1693c21a1186c0da10dfefda0d7918aa0bf761da09dbec3a09d2a89a08af818a041bc51a02c0f0fa019fb329fcbdfc19fc8f5f99fbd1c339fa6bf909f91c9d09f785cac9f6861d19f67cab99f55f36b9f4bb7529f2f49d29f0ff9689ed629319ea129fa9e6e1c509e2dbe589e1454459dfc12819dd91c739dccd3d09d8a0a049d7d7330
  | 6, 19 => 0xaee8852bae7e9ab2ae7a07f8ae6d575aae65ea58ae64ca25ade9db15add504f4add359e0adcd0e94adb2e2c5ad75e7d7ad5e5080ad40f3b4ad39b97bace9d961acd99b96acd284efacce0793acc03c9bacb565f8acaeb5e9ac9c3c41ac5d7629ac269518abacb8daaba7cf25ab99d814ab79491cab66b3b5ab4ae430aae6e9b2aae0e5feaad5b6c2aaccb4ccaa939139aa8e16c0aa025188a9fbfa02a9d212b8a9c20269a9b1273ca96993e6a8fc3611a8f90f3da8cc5a0fa89c4599a87024eaa8636d96a7f8c28aa7f58c16a7e64a35a7e17e9ca7d15083a776b124a772bcdea76b4f4da70c475aa6b9e07fa6768364a6666860a63fc380a5ff9715a5c5f9f0
  | 6, 20 => 0xb8860775b864fe22b862bbbbb80a3c48b7d4727fb7d1ae7cb7b15b21b787fed5b749d50ab7262f7cb71a1d14b711908ab70098a6b6f90fadb6cee6d0b6b2aa9eb66ca1a5b64a83dab6167561b612a53db5437567b53fea7ab53b688ab533f09fb51f585cb5164009b48a7b3eb461afb7b43a73b1b42fd091b42f8698b41dcea0b3eaedccb3c41c7cb377f020b36d0ab1b3667e10b3653950b33abd95b339ca9bb3120dd7b3096afcb2f27d32b2ef040ab2c54eaeb2c16a2ab2617938b242d147b1e46f6db1993bcdb18b9460b17a874bb15ad45fb14dced0b114bc38b0fb773db0d363f4b06e2521b0499080b03b1c5fafedb434af35d473aef03747aeef14f9
  | 6, 21 => 0xc062c9cfc04356e1bfec80b1bfb4dfb5bf8eb4d8bf65cd46bf625b31bf4a34c7bf2942c9bf2784d9bebd2cbbbeaf295cbea83fcdbe157cabbde10f89bd9fbf18bd434868bd376ba7bd31a824bd2ad776bd2750a1bd15572dbcdca96dbcd3af90bcc41876bcbc907cbcb8bbf6bc99a729bc695cbdbc52f9d8bc3f4db7bc2f1931bba463c7bb390764bb31b9d6bb0886efbae3eb25bacc42f9bab6ad22bab645c0ba9fd998ba86f9e0ba62196fba5bfb4eba5484b1ba53e8d4ba3ac52cba29ee53ba170c41ba0e68efb9d5c1adb9b92de4b9b32cc0b9a1b450b99d485ab97ec92cb9720104b9695cedb95247afb8e44ff7b8d91b38b8d6e888b8c66859b8b9f40f
  | 6, 22 => 0xc8e0a1d8c8d25efbc8d0c8dbc8bf4a13c83b95c5c82daa8fc82d8d10c827eabec81e3506c7dbf01bc7d2395ec7556f05c7448ec9c73c543dc7355bf4c720a11cc6f45050c6a28804c695a64ac60fb460c5fd5e6bc5bde594c54ff1cec54fc1a1c53adb66c52120bcc51aa750c4f23cc7c4d94de2c4d6fbcac4cb29b1c4acc54ec48f907ec47628b6c465b469c42d9269c40c756cc3f33c02c34e9aafc31c6290c2e30cd8c2d474bfc2b9afbdc2b1b8dec296b523c28cb7bec25cc397c251fac9c231b1bac2211295c2173f9ac203810ac1f2a3d0c1d012d9c1cc3a3fc1c565cdc1b1a64ec1ac3fd4c170d21ac162a17fc125c4ecc0ced793c0b43c51c06eb141
  | 6, 23 => 0xd102e522d0dc6e55d070eebfd053618bd0484447d0046688cfbe4e61cfa010a8cf994254cf85b1c2cf7f0bc8cf69d78fcf54d149cf4bcb17cefa6696ce8f36dcce8b9e8dce4cede2ce364cb6ce284f0ace090b49ce01bbc8cda8191ccda7723ecd949270cce6f5a6cca5937dcc87776dcc80ca5ccc795271cc72c7f8cc39c357cc22a61bcc10aa7ecbad99c4cb870a6fcb841649cb6e74b7cb5c4864cb5b9707cb560ff7cb150355cb03f638cad7f953cac56f99cab7d73dcab7206bca9741c3ca8c04abca7bf45cca1b1d52ca1127cfca011952c9dbdcc5c9d2b41ac9d24619c9ad13c5c9ac6cdec980a0a1c96b7c42c951cee2c943a257c9398b9cc8f91e14
  | 6, 24 => 0xda2702eada11d6acd9f9fb5ad9da68ccd9b46e59d9a47bd8d9930d2bd971f20cd9713666d96d85d5d96302e4d8ec4d9dd8c42e3bd89ca10ed8886d67d85bd01cd856e61fd84d8e9fd840a72ad83bcf6bd836fecbd810db96d8074790d7eecd68d7d064fbd7533556d74f4fabd749bb4ed708d53cd6d828a2d6a424b4d68c44acd6381cf3d5f2619cd5ede292d5d8e9abd5d00d53d5ce2eafd5c97183d5c6b10ed5ba5b61d5ace93ed55f296bd522cb00d4fef663d4f8d4aad4e37b60d4d1b38dd463d159d45ab8ffd41e9489d3b57f6fd379cbf9d3741d2ed3315ec6d31fcf2ad2e64723d2c44e36d2056e9dd1c5a1a2d19c6ca2d17399fcd169122dd1424602
  | 6, 25 => 0xe3c6f487e3bfbaace3bdf79ee3b173cee39955eee38a359fe35d883ae339482de3362f22e2e8daabe2c92bb5e2c64f63e2c117ece294d51ee286c68be24836b6e22ed3e8e21d5b25e1a70b6ce19e5793e18d0093e17cb0d7e1768978e153b965e10a630ee0b33483e087453fdffa09f8dfe8eb22dfd9be02dfcd501ddf96b229df598883df4942a5df3a5626df37acb4deb61762dea4ce9ede648a05de57cd66de3480bcde167681ddd2c9b3ddb0c131dd201725dcc9e4eedcb9649cdc6779cfdc4f5ac1dc496d0adc02a0d6dbe06c38dbcd1d99dbba730adb925220db7d508ddb4c0096db2c04c2db0dd160dac1edd0dab4de7ada84a5ebda383ba1da2e87d5
  | 6, 26 => 0xeb92a2b4eb865a11eb4100afeb1e8836eb140769eb01a236ead9a604ead0d0aaeaccb049eabf12ceeabbc5e9ea72c138ea23aeade9f17093e9bc24cae98f6480e961a733e95e0499e9472099e940361fe93d8c93e9128ac8e8d36d1ce8d302e8e8b5f3f5e8ad5fb0e8ad03d6e8800051e80a176fe7efa704e7e8f3aee7825f46e76dff88e752ee6de7107349e70e09f5e6ef03d2e6e8a458e6d5e531e6527f1ce651ebf8e5bd2872e5b9278ae5b4e768e5a9227ae59b1a55e59a4bdce54ede62e542f83be51701ade512c4d9e4e004dee4dccb30e4db98e8e4cca1b0e477a166e460b090e45f38b1e458c67ce44f8ac6e43905b2e4258699e4136412e3f7b61f
  | 6, 27 => 0xf46fda19f46fc605f46b5a0ff4447afcf433bdecf3ff75e0f3f86064f3ea2c49f3a7362bf39c9fd3f3728625f36d449cf33a2cc7f2f22c2bf2c30091f2764c7cf23f7728f22d40e1f1bfa95ef19cf3caf1954d76f1822d02f1750596f1419069f13d1e08f100293ef0e113eaf0af734ef09eb1f0f09e1d2bf0797c2cf06b47fdefbe2d73efad403aefa703a7ef75661cef60c6e6ef25d95cef090eb6ef0701eeeefc3385eef62032eeae7267ee807901ee5491ccee12c54deddb106dedbcac1eedb36c6aed97463ded8e5467ed7b9ae1ed41d198ed218714ed0655e2ed055d2dec911fa9ec532b31ec4582deebeb83dbebdb5e66ebd840d3eb9e1ad9eb9cda82
  | 6, 28 => 0xfcd192bffccdb276fcc34916fca4f3f1fc89b454fc7745b2fc2566b0fc02cecffbf027dffbddae59fba02467fb8694d5fb6ed06dfb59b414fb54698ffb3b3221fb2f6e18faf0e79efad50a40fad3ffe0faa90a06fa9321d7fa55c282fa343f33fa331e36fa12c50dfa114ba6fa02825ffa013b57f98ba92ff9701c44f94acfaef9400c56f91836a8f8e02fddf85db49af84d177af839c25df82b91c2f7b5ea12f79af572f790e489f78de7faf7560a7bf72ec5ebf701fa73f6b5bc52f62b4b74f617e1c3f61649e1f5ece40cf5e24043f5d67a05f5a67af9f55cc843f55cb6a8f52a0d03f4fecc89f4d94397f4b4db3df49d0d12f4998b8ef47b8bb1f473c11e
  | 6, 29 => 0xfff239c3ffdc09dfffd85ad2ffd1faa8ffc4aa8effb73292ffb7273fffa221e7ff6753f3ff4ea662ff39ad51ff240698ff0fcbb8feec4facfeae66dcfea95faafe1affcffe137799fdf9659afdbc5e20fda28674fd9144a2fd76da79fd3b5006fd29124ffd0d4081fd03f230fcf71076fcf6bb6dfce1276bfcd5b925
  | 7, 0 => 0x342ee7a0335143e03255ed002fbbdeb02f9ec8602f5fddb02dd53c802d9ded002d33fd402d338cd02c57eb202c4fbd302a4c08f02a36d9d028e484802828f6e026f38e50265ec620260ba9d02463e47023e56a5023de7c8022a77b50229321f021a30de02137a500213165e020a349501f9a20601f5c96901e7038d01cfdee301b3c5c501ace790019520ef018e690b0188bf7201766d81016dcd98016d7b82014657c001417d71012d94cb0129179e01189fc6010c7f3d00fda5aa00fb7f9100f903a300f8abef00d64fc300c5aea200bcc88900a8eff100a577670095b9cd0059d3fb004aa5ad003d46f1003a955e002f482700236822001c45a10010041b
  | 7, 1 => 0x68d4b130682030e0674bcee0672c3e8065b88aa06487f4b0634607c0626d8910612365d05f764e205e0f05005d2cb9505c6c8a205b8ad5a05aa94bf05a02dba059bca5b055450540544cdf60542e9340540afd105406a460533fba6052fb64a052c7938051860a3050deacb05050e0104e70ca904e6013d04ddb57304d064d104b1bc0e049fe5830499b2c1049176ec047e8d15046f3483046cf47e042978390405c082040486150402104d03fe5f7803ef618d03e863b503e0152903ddb4b703dc30aa03d42f3f03d0d83403bd0fa703afd08103ad654603ad58cf03ab96e403a9625c03a7a7ad039a82b7038d424b037feef90361e5ad035871b40354cea9
  | 7, 2 => 0x9a5801e09980d660993718c098a34cd097df1900975e90a09646595095537f9094b9571094b711c093db68009393060093426e00931d263092f65e90918ed400912ab75090422d808f2644d08bd92c008a6cd850895d51908915f04088ec9d50883b66b087d456408788030083884a1083591010828fed708165c68081475360801277907f8a01807f0940f07cb813407c8d1c207c6446507a1618d07a09209078e957407852a5a07850d32077a6c370758d02607540f08074e33b20749dc200740f978073f3580073e63370735b008073325e0072570d4072330e4071ebcc6070b6e2706ffc3e206e0c14b06dc1cba06da0c8306d33f7406afa0d906a6e2bb
  | 7, 3 => 0xcd3e9650cd3613a0cbb9b490cb2e1170c9f1b370c98d6550c9328990c91dae20c8fcf4b0c8c3c3f0c7515ce0c6a64f80c5be1980c4456cc0c38382b0c26e5a30c1f09b30c10da480bfacb4f0bf1fbec0bc595cd0bb7eabe0bb355150bb25d320baeb4de0bac83940b7a8be00b7770420b7680840b70e1e80b6bba220b619aaf0b4d58720b49210b0b4595710b2d9dd90b24a2690b2284d00b0d46330afaed940af848bf0af1588d0ae68dfb0ad8df7b0ad79ab60acc9fe20acbc8520aca6ef00ac78f9b0ab3f5760a75aa570a58eb470a51d1c70a49c2db0a4721420a28d6d90a1c88f40a0f27a80a0eeb570a01adfb09d41c9d09ca1cde09c8d28f09baeccb
  | 7, 4 => 0xfb89c5c0fb14d190fa349150f9f8c4e0f8f22d10f86cbb10f7d0cdf0f747f2a0f52f7e70f51ae2d0f44efe30f4449ac0f27162b0f232de10f1faec60efe0b3a0ee725f10edabba70ed778d70ed4fd100ed4b88e0ecd7e060eccb7400eb3ce750e8e44ca0e86711a0e82cf3d0e7b5b730e78c9aa0e66817f0e61175a0e4dee2b0e4d53920e499dbe0e4468b30e41de8b0e3e77060e3c2cda0e29ee160e0b84730dea41370de1f81f0de1de8b0dde4b6f0dcdde670dcca99c0db6ae630db3a33c0d98f2ff0d8687440d8147990d6a41550d5babb30d52fdb80d4b6ee40d4180e80d3734df0d359d660d31a8270d152e4a0d0bf7290d0b05da0d08dd900d036ca8
  | 7, 5 => 0x1387c0481383ce79135fcdb113495b611345c7c51332ca0113315a4f131d3b5413184b0412ed65f812e220cf12b5ce28128628ed12598b6612523eca12500195124c5a8312374acd1229b72712236202122211aa1218d9d31205328f1204974311f546a611e861ff11d9279b11c9fc5911b80c61119a205711932b791174cb24115c5878115a8b5e1158bc8d11514c771149f222113fcc38112d3dbb112034611117f300110addc810fafe6d10f7781810f31c5810dcc76910d730f710c9a576109aa94310987933108d2ef0108cbea2107e292e1077ed45106e2b61106602d2104dd56b10391595101cf3100fedd9da0fe704c20fe3bfab0fd4c59b0fb9c5eb
  | 7, 6 => 0x1798af281769b9701765f31f1747ce4017345874172babbb170706f51702826616e53d6716c7550716c4ecbb16a13f01168319a41674e95d1673e576166975831656f99b1635ced616202697161b6076161328e0160e5282160913421607502e15f6076a15f03c1c15dc7c8415c5698315befc2915b8d2ee159b56a61599514b1585bdc91585b98815613a26155737d015303b88152b3c711515e26114f8f9e214c25be714b7c4bd148d3aeb147be17a145be6f1145317e4144ddb3d1444561114236703141f8fdd141a49b21419704e1411bdaa140ddc32140984d71405c61e13ec0a3313e81e5613e34d8013d0d22a13c54b9e13ac2e7a13a6654e138bc72e
  | 7, 7 => 0x1b23c71b1b1a2c101b10f3781b0cee2b1b0c122d1b01564c1af7262a1af0de741ae554351ad3b1b61acbd2a21acb72991ac426e21aa0a2381a9d137b1a939d131a8dde0a1a7ee44a1a6b10fc1a63bf4d1a4ae68b1a35d2ba1a28899f1a0fd8341a09085a1a04f12c1a0397ba19dee4d419da568f19b9c86819b15e681987dcd2198257a319728323196926bf1968ee0f195e483819570811194a9f681923b8f518fafcac18f4e10a18f4153718ec5cbf18da7e6718cd0d0118bc18ae18b98c2018b2b605189eabce189246be186b8f5c184e84e31843d43e183e4131182077a417ebe64817ddab7317cf99f217c2485d17bee38a17bd685317aaac9617a485a0
  | 7, 8 => 0x1ec8cee61ec8b1a91ec8714f1ebc9cbe1eb180c41eb0d6b31eaefdcf1e9a33da1e99e7201e6e6ef41e5acd281e56cbc31e3357501e282b9f1e254cf11e1b2e8b1e0c97d61e0058df1df4fadf1df400891dd9276e1dc7c5df1daa88951da1c6791d9ebe2f1d7550671d714dfe1d3526381d2535041d1ff9bc1d1a31a91d134ea11d0c61251cfddd5e1cf060ab1ca7f7bd1ca711891c9fa8fb1c9476741c9385c61c92106b1c7f660e1c703f311c54452b1c39fa3c1c3932451c3444581c313daa1c1695531c166f5f1c1160c61c0377111c02e4e51bf4b44a1be8573c1bd07d241bc15bcf1bb425cf1ba9988b1b9b06e31b96e8611b67bfdb1b47721f1b2f1de4
  | 7, 9 => 0x2254b62c225227cd224e6b1f223fc74c222a6a2d222383cc2220166321f5914321f40ce021f0ebfc21e86b0521e55e3321da3c2021a29338218b094a218a64562181ace6216f8e38214d3e852133656e2132c46a212bd532212934402125b167211c3c79211ae7c321125065210940e42104da7b20fee97020dc7ec920da045020c55f8720bd10b420bb33b520b6d82820b45b6820b14afe208f13dc208cb324206d00e32051b98a20319d79202d969120044b421ff8840e1fcf74fa1fcef5c61fce055d1fcadddc1fc882a41fc1b3651fbd0bc71fb5a0c21f90ec081f72fc451f6d4c5a1f69c4671f5033921f3bbd681f2f304f1f21d40d1f17eaae1ecad99b
  | 7, 10 => 0x25ee678e25cd4ba525c5d19325c57f8825c5372925a2fee7259e3e1c259918d025836aef257d279f2579079a25720095256a2da725651281255eaa50254920962543845225271dcb25029ba324f7543824f1d90e24e5436124d5ba0324cb8b5524c4815c24bff09524bc32c9249b166e2485e17f248544a52466b75c2465f4e22461748c245dbecd2457de7a242a74e0241a19e724073ecf23dff6a623d298d423cc8ef023bebf2123bd856b23aa1339239ca069237e05212371f15e2363757d23602ca3235dd3e72358f6eb23450ca42343ced9233bab09232fdfb72328989d2305e8be2304dae022f2275b22e36ade22a39c5a2299efc4228611c72284b333
  | 7, 11 => 0x28f2496d28e6c93828e07b2128d0b9a828c3c87b28c3a7c328acf73c28ab8693289b7f93289b697328997e9b28992b9b2898a3ce289037b8288c532028874da72885da4d287632fc28707047286eb3dd286762dd285eafc828508030284b910f2841347c2838fb10281da14c28108f7127f2fc1927d6774d27d27a5a27c003a927b55b2627a98b802794709c27759b6a2761c81c273c4f3c2737a5c427375550273446c72730f4cd2726dd472724f3bb2716b42b2707962226f3c2d426de0b2926d06c1026c8b5c626c74c0626c65b7f26bbad5026bb68d426b6092926a6ede526a01525266d2ce426385dd626230e0926144d3626099ed525fd7cc625f197ff
  | 7, 12 => 0x2c311cba2c13df762c05dd8b2bf88c202bf0eb492be357312bdf030a2bc1b1ad2bb346102ba8843d2b9f72c22b93fd502b8818f22b67fde22b48fefa2b411ce62b3e9fc02b351a482b32a9b92b3290202b2a190d2b15f77a2b1178802b08aee72aff1c0f2afe093c2aecf3e82ae6ef722ae3339f2aca669f2ac5b9242abf74ef2aa950482aa75ad22a8116392a7f6c962a71985b2a7096fe2a6a8d172a5f79ad2a5af2ea2a3e98622a2f82d32a0e200a29ff93fd29f25eee29ebfa5729e3d32f29c9cb4929c9501129c62cd829bfe79b298caa25298901d7297cc0d4295b5b7b2959a0af293c0fd5293ba7982935e746293392ce2920d6ee291bc8c3290449ee
  | 7, 13 => 0x2faa7f832fa75c792f9ebac62f7e31ac2f5c210d2f56ff032f5034ff2f33f4072f2664432f244e602f14219e2ef5799c2ef501342ef0ffff2ee9e7722ec9d9302ea15e5e2ea07b222e93e9c62e80ed852e7627092e5ab8872e4f101d2e43c3c12e4116f72e11824d2ddbe4da2dcf806a2dca65fb2dbf2a542dba570b2db947482d9c7f642d9502332d81375d2d79626e2d6782ad2d1928f62d0065ab2cfda1512cf45da32cf146302ceb381e2ce31b062ce182462cd48a3e2cc710002cb128462ca863242ca651be2ca5acfa2ca016f22c9d909e2c93efd32c87d0ef2c7c11932c76a5b62c64bf532c5e54df2c4e3a172c498b2b2c4735cb2c42fb072c35d676
  | 7, 14 => 0x33513a603344a17a332ee49d3326806b3310d03b33036e7132dfd22e32dfb21b32ac8e81328aacd0327951d13276ea7c324f85183247800a3244612c32176792320b7a4e31eb022d31da1a7e31c32ec331b52cbf31756fc0316e3c873146060b31319405312d716f310838fd30fab30230f4cb8130f28d1230efd47d30ec4ec230e763cc30dae18130dac11430da716d30c2219f30b17a1b30af0b2730a9414830a1bc50309c69a13092a0e230914522308f3f3f308ead5a308ad23b307c5741306461c73062345c30523152302f8f99302c87ea302a880b302a0ae3301c9a44301414052ff39f242ff1bf382ff0c8502ff00c9c2fcef3112fb4080e2fb224de
  | 7, 15 => 0x36f1a5a336f03f6536d40a5d368987d2368845d536831daa36817d76368109a13664e72b3661bf25366071743620a0303601f30235e7bfcb35db239335ccf2f835bdc14735b6e27935937adb3592eb5735907712358f846f3579dda73578c84e3576bc213572de9c3564cd083551a029354c0f9d3545db6c353f367835389f973535d36d3509393735075c923502d30834ea9d8534d1c21a34d143a234c7ce2534c730bd34c3851934aeaf24348f1b31348ee9a3345c48993451beab344a0d6f344849423434cfff34310db2341b7b79340164af33fc20d133f5467333e033d933df7b7b33c0d8fd33b8069c33b3dc6c33ac4949339a4d6d3387c5c433725b2e
  | 7, 16 => 0x3aae5f1c3aa063f23aa0418d3a9e17353a9deb413a99cd023a987e5d3a89386b3a8927f03a8916763a7a6f103a6372fa3a5836753a5731083a5309ac3a46f6ad3a4223c53a1a85c339bb472c39bb217a39ae918a39ad638a39636ee83950403a3946c717393fefff392117af3909eeaf38e99df938e3137538de45a83899b8e13890da0d3889bf72387cf532386dc6753865c14c385db8093849e4bb38495668382d8f77382a570f381a47043816f1a838168c593809d1e037ffac0737fd8b9f37fd769b37f723b837f131a537e3137037b29af437b032a8378e7fbd376a4f6937460a9037410a95373557a137230ebd371be021370c89a936f8386a36f64b1d
  | 7, 17 => 0x3e19f81b3e066e433dccbcab3da80a963da7b1ee3da22b0c3d927cff3d92073c3d7b1e3a3d5db2783d4d45463d4d12c53d4cb9023d43831d3d35d18c3d2718ad3d21d1683d0ae1263cfa499c3cf888fe3cdef75a3cdd86b93cd921923ccbd3ca3cc98e253caa0b573ca51e343ca233863c83af333c8345b73c7eb0e93c6977bf3c62d64a3c5fea2a3c5cd0913c4dd98a3c4b2c0a3c3bbadc3c394efb3c1d557b3c1bc95e3c05e1c63bf8f7873bec9c393bdc24613bd58c493bd23dc43ba453603b9f59253b9f4fa53b9777a23b901f663b8ce1873b8c25f93b6c748c3b62a3043b58b4673b33f5c33b22fa393b1fa0fa3b0bddbf3ad8ad553ad03e583aca7385
  | 7, 18 => 0x417c5d424177f911417604ab4167ad0c41588a44413841894109df9d40e6327b40e06b1a40cbd03b40c1179640bd4a3540ba3bb340afbfe7409f8ab4408d440640811af0407c31f5407b21bb40587af640557fc2400b153240063302400220a3400015073fe1dd833fe11e263fd89f2f3fbcee743fbb12fc3f9fabee3f8bd5363f5b35893f4211b03f36e8fe3f25e83c3efbbcfe3ef2c9303eecfcd43ee60e733ee0591a3ed146d53eca17bc3ebf5c103eadf8b13e9bf4f73e9204e53e8c7c4f3e6eac763e6b2c483e686bb03e5c8dc83e51fe3b3e4480d63e4191e33e4085f23e3ebb453e3948983e2a98cc3e294fff3e24e9a83e2424c43e22f7d83e209aba
  | 7, 19 => 0x459ded53459b34fa459a7aba4590247d457ce1024559b20f455168174541e848452bb7f64520d30e4516de6e451526ee44e3171544e281d044b0b53e44aae862448b58424488eff6446609b644333198442d00d1442c5ec6441fad5c43f9671443e12dec43ceb0cb43ce667f43c11da543bdd24743bcd98743a5743a4398ddee4398b1694376329d435959b443524e704350b72e434d002343473b06433fa33f43327a6c432efcf8432629ee43174d5442fd434042f8136942d3da7d42bfc82842af24ac42a5c7fd429bb670426b824d4266f78e4258c7cf42588bbb424b72b24208476141eec1fc41d3439141a9c89f4194b895418491fc41842d454183d824
  | 7, 20 => 0x4940b5f6492ffa97492a2f2d48d4dd8348be36e948acad09489ad180488b4d574887d5014884aee54861424c485e935b485a83124852601f484a66674840f52b47f6dbed47ef23c547ea9e3847e5621747de67bc47c0936847a0981e4798a9824798997147960fd4479295b9478cd288478a6e5d4783ddaa477912bf47730c86476e0a9b474faf68473a9da347124188470f27ab470b4f574702e8f446f3f1d646da15bd46d9577146bc259e46b17d4546b099304697f60b4695a02f469151e1466cb1ec466a8462466217a9464f4406462698db4625d32f462101e5460ee11d460863bc45f4fb8345eb319d45e8270445de9edc45db640945bb88db45a4de7d
  | 7, 21 => 0x4d26bb934d20604a4d1a63024d121f5c4d10dd8a4d0e53624d08351d4cfebf194cfa2ad14ce69ba94ce12a5a4cd3f7294cb2d9fd4cae6cf64ca53e9f4ca3de694ca149aa4ca0b7c64c8d80f44c87034d4c7de44c4c50a0f34c46d9084c4435d34c36b62c4c2c62d34c1021324bef9b8c4bddeb9a4bafb81c4b9c124d4b9779ef4b8379624b6fa6144b6d7f204b550f714b2460544b2026574b0d46544ae0b3c94ad05e494acc8af24ac781234abb17904ab441164a9c663a4a93fdf64a8e4a264a74d1b44a4cd7ba4a4cbebc4a15e6ad4a1532c849f1948249d837ae49c6855349c137dd49b03c2b499102a1496e59f3496d8ee3495d70bd494f19304949f5b5
  | 7, 22 => 0x50dee51150d632f750d022c950cad4c950c1bb7d50a59c7250a187cf5073a0255047ce895047705c503e59fb503e3f225013ea85500d7a3150039fe04fe586c24fd966fc4fcdfcf24fc4320d4fc054254fbcef414f968dac4f961a4d4f85907a4f83d5dd4f74e1dd4f6b3fb94f67ad934f59dde94f47ef4c4f2fba634f25ad804f1c75a54f1775264f0a1a614ef1dd984ee29ddf4ee201a54ed160d14ec6057e4eba17464e8393474e828a574e8225634e3c11704e393e2c4e31041e4e2ff7f04e2ee3624e2e2ce84e1ca4aa4e10be834df6d1214defa2b84def43ed4deb64974dd9ec3c4dae62e54da171e74d9a7b164d7df7ce4d7c1ea04d6207e44d288524
  | 7, 23 => 0x553eb09b550f9dbf550d9549550243ad54f6b5bf54bb116254acc0f054a7a1f0548e179a5477e0bf5466d4b0544daeb95410031f53f8e5f453e05ed253c3f8a4539fb7ea539e2506539944a45387857053857156537f76e653623069535d66b75359b3fb5344c02b533d603a53272c7c530f7a3a530dd69552fe543752efc1b552e9b53252bc8da352b8d9aa52afc257528577355270ec6c526f455b526918bb525ccee85250435052481f37522d31bc5226ff28521c231652131f6c520c5f27520551e451e0511051cea8ce51c6070151c3d1ac51bb968e51affe5e5158431f5154e83451529dc4514d96cf5144eb74513f899f512fe88d5100548150fc0177
  | 7, 24 => 0x58a40ae158871ddb5878ed405874c9ef5874373a58737dd358612ef15858012e58558d3658543af7582571e658224c1558119e98580cf400580aba22580558f457f84be757e37e5757c41e7d57b9a52557a282125789f01b578258d057607d9f572f6f4b572d6c5b571af9ba571a96485718f8f756f3747f56d73f1f56d56a0656d3c25556cabbf056c6698056b838e556abf8c1569e151f569515865685c9dd5669189856590b9556498a45563d6c9d563a36375638135156337c84562b4476560409b255fdc57d55f8209255f2a27f55e3586255d9162255ca845455bf66c755abb4085593c9de5593c3105582580355733494555e780a5551391855440dc2
  | 7, 25 => 0x5b60eb4b5b5840ee5b4c7f215b26af105b212d615b1760205b10def85b0dbc325b0742dd5b0429155aef23a75aeb2e685ad82d655ad711ff5a96d7c95a96505c5a950a265a9189f85a910ab55a6f97535a6c9d4f5a64b4d15a5fdbb45a3cffa55a2cc3f45a24f22f5a1effc559f1917d59f0e1f159d88ff459cd3ac959cbf0e059cb464e59cb15b459c9959959bf3e1359b1825d599800ca599470e75992e51b598f6cca5982dca95975055f59716586595bb8d45949efae594545ac5943b16559378d3d5929fb8258fc5c9c58f9f4ac58ec85ee58e2186358d6963f58c7437a58c2ef5958bd7e3858bcfd2358b5a95e58acce9758a7d39958a7c81058a5bb28
  | 7, 26 => 0x5eb338c75ea4404d5e89062b5e88f3ec5e85061a5e7bfcba5e7b8a525e74deda5e7132cc5e6d15f35e61fff75e4f53365e4bf8bc5e3d32e05e3917b65e2e8c975e26fa185e0ae56f5e0700445e053f7f5e0044cb5df32cf65dee6b6b5dd5ab705dcce46e5dc0c5455db7a25f5dadfbca5da5e68a5da496675d93c7dc5d6ec0275d470a605d4631575d42352f5d3d8c4d5d317bad5d2bf11b5d1b392e5d1815015d132e8b5d05a0265d017f515cf0ba515cb8336e5cb2738c5c90af7e5c909c2f5c634e8c5c47f1045c4617e25c3510c85c30856a5bfa05395bf745775be1456b5bd5a65a5bd0ba145bcd8fcd5bb7f0d95ba41d8b5b9966485b8b47325b7034a4
  | 7, 27 => 0x61f7222a61eea8e661dee7bd61d77bfb61c37cf261b0ce8d61a7f2f161a590746197ab8e6184e8be6178d6cc61597ca7615159d76144815f6136b106610788a560fd5a8260e5b79460dd91ac60cfe67b60ce7e4960c081b760a9d917609ba7106098323b608f820d608f0109608a602b607ce25b605ea918605c2bfe603482b5602ebcf1602bde88601a2c656013f45560078b9c6006ceba6001d5a75ff7d54a5ff0d10e5fe54eea5fdec53c5fc8c0095f993e9e5f83829a5f7fb7645f6c6cfc5f6459b65f6310e05f48864b5f3975ba5f16df6a5f0fe0325f0b51575f084a655f00935f5ef7b5895ee0352e5ed1d7c75ed0c0195ebfc50c5ebaaa545eb35512
  | 7, 28 => 0x65df9c0165af630c659ce0e7658fd573658d8575657bce9e656b230a655e0be16539ae46651e7785651a0578650c780064ef0a7e64bb1a6864b7656c649f79ed6493563e64499c76643c9fe56430b85d642ae92c642996a763f84ee763ea40ce63e43a6763ccaf2163a5592a63a2263c639d7a816397fc726376351f63629167635783f26354dce7633cbe4b6336422f63303bd6632afeaa632a33a463287d8f63274522631a3e716319f45762fec6b962f9bd0962ee408a62ddcc1362d48ebc62b0a60762a89ff762a26b28629faa9d629b960b628c736e628be68f6287a97662616783624d94356245d47962415fa3623567bb623465e062125aeb620dd29e
  | 7, 29 => 0x684fbf5968377a746826a7526802b2e768025c1d67f8c41b67e36ec267d53e2767d44f0c67d1992867d0bec567bd3c8767ac52be67a62199679e3ab8679c45596793dcd0677d101467796d5c6773c1ad6772202d67712c0767700b0d676e5419676ae4a96767de4a67539f08673d759c672c09646722ad0067108e5267068df5670425a966f87fdc66e46e6666e015ce66d9ff5766d7641166c0728d668c78806684cbfb667cc29c66759eef667312616671fa7166704cbc66606e58665c40e96658320f6653a3d966531f0b664bccff664a2e4d66484c30664278a86616fde36608c4136603f6496602245b65fdfdb165f89ee365f614bb65f1537665e93dc0
  | 7, 30 => 0x6afca83a6afb3f026aefe1a56ad97ffd6ad8fe906accd4e26ac987926ac1261e6ac0491a6ab0f7fc6aa02f9d6a8a551b6a8a1f796a801d696a7bb2e16a698cb76a4b76f66a44ce196a41b0736a38ec4f6a2102706a0ced6c6a08220869f534ad69f45ddb69eca1bb69de091c69dafde769c1909169be6e3d69be0a3c69a97cd669a7bc72699d81266998b7a96991695b6990ddf969904ec9698d5dcb6985d502697e6e4569548d24694eff3a69431b19693b145f6930df5d690b0d3968ff83c268e6a22a68e6746468e057d568ddca6368c5faea68c3f13e68badc8d68a3fc9b689777d8688c5c72688509b6687ddba66874221a686734ab686021f6685576ae
  | 7, 31 => 0x6e28915f6e22d0096e21547c6e1abd2b6e0c2cba6e07b1dc6e060c2e6e05b5cd6df9a8166df1abd96df0fec26dea05066de2735a6dc766ec6dc5812b6dbdca856db0e72c6da3d86c6d980ae96d87aff76d567dbe6d4f0de56d2479296d2430ba6d1f9e616cfd717f6cdf4af96ccddb9f6cca26066cb455396c96dad26c873f416c85efd36c7692176c5e9d666c55ce416c4a4ff06c453e1d6c0ecbaf6bee9c076bdedd286bcc8d236bc7b2ce6bc738476bb9a9186ba70ca76ba0ff156b9d21576b9b9cb66b9783b06b6f4ef26b58ddda6b58ac7e6b5844706b54c9bd6b504f2a6b408f3a6b3af8516b38a08c6b3804a96b3017626b298e046b21f2666afd6496
  | 7, 32 => 0x7152b6dd7115b6e97114f9d6711403f87104ef8d7104af0870f3945670e551cc70e3dc6970cf873f70cbec1270be612170ac39d170827fab707dcbb8707653cd707543f1704a6590703978877032d0ab702fc123702759d970065eca7002bb136ff442ca6ff14a9a6fef05cc6fec830e6fde315f6fd9346f6fc727d96fb2fb396f93c2616f8f93f16f7696206f6d0f5f6f68f40b6f658ee36f1f7e7a6f1b3ddd6efc04706ee8d5556ee55b736edfe1eb6edf7c9c6e9fdaee6e9f61156e991aae6e8f07bc6e8d7ace6e83e6036e7b8b376e7696f56e74d7686e73d1506e6dbd796e69c7466e6656486e62f6746e62b4746e52abef6e42516e6e3d60666e3433cd
  | 7, 33 => 0x74e27ce574dd2a1a74d9cfda74cc570674a4fd867494708474730a65746f8f6a74653a04745db959745316af74391d8f74381a627429d84a7419a07b740bdf8c73ff5c9c73fdb2f273e7ee5673e5a4f873d9220e73d2f70573c4e75773b74bd973b7125c73ab9a8773a91b3e73a76150739f2b39739d6ef273964a89738b1b16738a87c7737229507370e283736c3eab736b23c97357c99473545ea8733689d5732b86d6732864177322a3cc731d845a72c7a5f272ba3b1172b32e9c727e079d7278be20724243a3722f6230722b99a171f2bb8171ebea7c71cfa26f71afb55271a8d4f07199924471964533717d774a7178456271686d2e715adeae71541dde
  | 7, 34 => 0x789de8b6788c2ff57887bc037881ab047862d689785978f078510b20784fc85f782718a178213713780bf5367806e9647803e34177f91bf477df76e277cbd18277c708b577c0a3b577b8817277af4c9f77ae613577993bb177863a78777d3156776bf48377496a09773d6e78773a3b4c77323623771e7005770282c076e3667f76bea11b76bdd7e276bbf7e376bbe04f76b7686576abcfae76a78de376a6eed2769f1642768d3e1e76883f0f767f0fcb767b2076766a83c47669dadc7655fd2f7629f688762971fb76113b6775ec322d75c0145375a337077594ba697594b5087579e848755f4484755e1631755497e5753c1a0574fb6bb774f8aee274f44fdf
  | 7, 35 => 0x7bb1f6017b8acdea7b8055d47b7c8fb07b6ea85d7b5f89e47b50240a7b32e8af7b28e4477b2874407b2108ee7afac6a87af742e37acc2fde7ac3e1087ab727927aade3e47aa4be5f7a9eb29b7a94e3487a8096417a6bf5b27a5931837a555d687a372d217a32e6c47a2269da79ff8fe979fd2fbd79fc07f679ef6f1079ee01c979e6d0c779d94eb879d5350479cc443a79c9e69c79c6ea4079c3821679b33d18799b0f3d7998894b798c309f798544d4797b37ee79732626796d3e7d796641d9795984b5795752d27956335e7941415e79200ff07913fea5790cff8978f708f978ec302a78ebe05e78eabf8178de9bf378d9e79778c6869578ba6f2e78ae1181
  | 7, 36 => 0x8032d812803070bd80231ba08019ed817ffd68267fe6321c7fe1132b7fd996ed7fcc2fbf7f89bf0c7f7439d97f31c35f7f2d59fd7f295a5c7f21f4997f08859f7eef988d7eeda02d7ede64a67ec9c7b37eb814087eb5102b7e9f37be7e9acbe47e9642097e84a2407e4c27237e37c5be7e296a9b7e04ecbd7dfebfe97de5e2f37ddb6c327dd7bdf57dc1594a7db0481d7da992dd7da5dec27d87da7a7d6ef37c7d6e9ad67d5b202e7d4847ff7d315dcf7d1bcfb67cf70da37cf4097c7ce182a37ce0aeae7cb55eb97ca36db37c9fbb307c9655797c3a52057c34d6c77c34289a7c2e85b57c25581e7c1ebfe47c11f4fd7c08c4527bde17317bd8a2127bd6da41
  | 7, 37 => 0x83e1371583b647ca83b31a7d83a7f6e483a64b198352a48683490ab0834833808342e145833dca22833c7e948320ada8831da5f983079e278302b3d682f7f5b382f798d582f711c782f3d04e82ca2daa82c9e5be82b6236a82b0af5c82a2a964828f7dcb828ebe06828ac9e3823fe56f8236f38f823070a88207050881e306fd81dc083d819c32b2819b4b08819ab9cc81975c23817986fa81741dcb81704eb88161385c81573a698157242d81450cb28130b34b8128f3f38119fa02810ac0a180ea1d7680e86ade80d5b09b80d3e75480b8c97c80b8801e80b43b2e80b185228099c133809566178084d4d28080ab1d806c43f7806943d1805199b4804f9fa3
  | 7, 38 => 0x87b698fb87ae25ae878389bf877e9cfb8778d8088778745f87749ead87693cd5875e584e875b92a9875065c1874f8de9873c288b8737715887276c6e870c485c86e1696f86c3604986bb989c86b04920869ca762868acfaf8687ba568682ca86866c953e865fd91e86485c5286453eb986355d73862ef221861a5c818618a37a860c2be685fefde185db428985cf5b4385c3ded685c3ca7585bbaa0485b3ccb185b33c3885b2a22d85ae8a6385a1f44d858ef5c1858d52c2857f37778577d8858568cd8f8563c33f850bebc384dc3cd984c8f40284b1beab8467a9d1844be85c844692f584366cf7841b456684135e9583f73f8a83f6625883e6370c83e19bc5
  | 7, 39 => 0x8b2f2b7f8b1d15ca8b1b39fd8b16173c8afb28808ae474e18addff2e8ac1d3288aa2abe88aa0b86d8a7ad5648a7535398a65435c8a58178c8a4dc14f8a47d7468a2f0bc18a1fe8d98a1656d289f3be1789dea0d689de612189dd480289dcda8889d0fe8389cb9dc289c21aea89bf680789a6227a8998ffc98997b887898c341e895dfe56895abefd895789e78952d794894e9e1a8944bb88892c6ec189284873891c294588ddb23a88d9841188c8f86088c8180d88b6d63c88aee93288a9727788a299c2889a43b0888b0dc6885bec33883cc48d8838fbc38833f55188320b9e8826a0348820d241880feb4287f2956287f2185f87db306f87d4a50f87c93d70
  | 7, 40 => 0x8e7da6948e7492bd8e6b87e68e68f6f78e6302838e61a9a18e4b49138e3d634f8e3270a98e26e5f78e1bc87c8dff31bb8dda56398dd098838dc02d048db99b488daae9008d9ceb668d8ecade8d8425078d7aed198d76345a8d3bd3218d10b4f58cf0a16a8cefa32f8ce6acb38cd297818ccad26d8cbc091e8cb905758cb5433f8cac4f718c9ed3b58c9dbddd8c86319f8c8473f68c7cbb378c7501948c5fd6378c4f1d258c491a168c095adc8c030e3a8bf16b828befc0048be58ad68bdc7e198bd60d088bb1328c8ba664528ba1dbf28b9a7c8c8b81f81c8b793b1c8b792e568b72b9708b6d2c9d8b6a2f168b414eb68b40d7fb8b3b80918b3625d88b33bd8c
  | 7, 41 => 0x91b1205b919509529194d78b91869cbe9180cfe5916f7d5c916199ba915985fb9155d7be9132cadd911bcb619119064191004ca190dec3a290d177e590cd29dd90ccfe8890bda49790aa020d90a76b7a90943691908d554b90880b6590861ac1908246cb907751c89061903f905127159041599190312b62902d5b0c902965a490269eb79021fca5902116719019f77c900e35ef9007e3a190023f998ff96af68ff6a4168ff3586c8ff0a8ab8fdac9c18fa4fb548f8b65ae8f6eb9328f69047f8f533e868f519c358f2f8aec8f215ec08f1133548f0950aa8f088a868ee6b5b58ed6728c8ed4acb68ecc8e8d8ec7b0ec8ec614628ec351418e95d4808e902fad
  | 7, 42 => 0x9492ddb29483cce3947cc7b29475b1e3945f6d9c945669b69437e563942d0a49941f7fc4940b25729408ca4793da0a2093d56e6b93d1892993cfe37993a98caf93a2254a9394ea4a938d5b47938b73e2938673f4935399559353153f935241a49350dccd9350940a934f2dc4934eabff9336a7449327034d9309a0c392fb6e8992f9ae4292f43bb592e53e3792ddd80692d7306992d1721092c8c63892acd3a9929274fd9291ef969274a528926dc3e9924e033292427637923d794b923619c092352ad9922628d2920b519791ffdd0791fddc5f91f26bdb91ecb7d991dab36f91d3f18391d39d7891cac90e91c65d4c91b813ea91b629f491b5b16291b41eab
  | 7, 43 => 0x9781008d977abe1e977746a6977745669773f442977361609767597b975793bd9747c874972d529c9729b94e971c5399971329b99709d55196fce5c696fae3b896f519d996e4c09796d72ef996d6aacc96b9c151967edfc8967c8c2e9677bd2a966e67f09667cfd89663bef3964ecda7964c72dd96305e1096134b2695ef59af95decefc95dd264195cdd5a695cc8b0495c8700795c7433b95c31af895aba284959ee858957a44279575de8b956af0e49556de689556175c95546bd09553881e954d6df6954c1bfa954a07bc952c1b279523604f95225003950fa57494ffe11f94f20c5594f0f1fb94ea215094e8795694dbd1b494b701b2949c57809493f2d8
  | 7, 44 => 0x9b3cd8b89b25ec229b1d4b609b0e75849af3a5179ae041d49ad9e68b9ad915579abdc1009ab8455a9ab0844d9aa8ebcf9a91b62d9a8bf7aa9a78a26b9a759f419a74fbb99a4815a89a399e549a31aaa69a1c8ce89a030f4099d7264b99d4553f99c5d28899bb987e99b7a33f99b2b20c99b262be99b1d5d8998e521e99729ca99972845b996bf05399542108995097ba9944d26b993ef4b599357d919933d0029929f731991a12f1990ffb6b990154d498c6cc9598ab536098a4197098a0d984989a6e7d9897bb25986e80b7986311b79851bf229839f57d9811f11d980f33cf9809b5f297fd6b5a97fc608297d861f897a3ebd597941ecf9791bdef9785ee34
  | 7, 45 => 0x9ec303e29eb1c3c19e99574a9e8fb9389e6f30de9e6e1c509e6a3a109e672afb9e60f45a9e56811f9e4ff7719e42fc499e36b0469e33d4ec9e31fd9a9e08ec0a9e08c21b9e08b2919e0665df9dfb72369deb9d439de491ff9dccd3d09dabcbb79da9a9399d7ab9039d7453f39d7137169d4f6b2a9d4e037f9d3f16bb9d36a0be9d246afc9d14bd429d132a089d0d80599cee05e09ce83a339ce2885c9cd5fbe69cc95d1e9caed7489ca6bdbc9c926e6c9c6a345d9c4f9bc39c44bee19c3461a49c26fc249c13384c9c0a3ca09c0635639c029e899bea9eb89bea8a5f9bca85189bc071759bab3d6d9ba8ca2e9b9703f59b8406529b65def89b4c7f429b483a23
  | 7, 46 => 0xa346a2fda33b69c5a32d150fa3268cfaa320cff4a2fae475a2f4105ba2e496eaa280c122a27497a3a2701509a26fa34ca26ac316a24d3e86a2428056a23d3a6aa22151bea21667e8a204a732a1f58948a1e7ef97a1e53f60a1d908d0a1bcf586a18b31eea1607947a15def42a14a8c27a14856ffa13e3f1ca12a82bba11bb6aaa10e618da101dc92a0e18795a0de5c31a0ca5129a0a63845a07a6a93a072054ba057b4f4a0522798a04acc1ea03392daa028cb9ca0230024a022680ca01eb416a0195ee59fd89fc89fbed9729fa6e6819f75beff9f6457389f56ae149f55c7409f2debc79f1dec7a9f1b26d59f0ee7459f0c24059ed629319ed42a8b9ecf60d3
  | 7, 47 => 0xa6e386d1a6d91c97a6bea662a6b0199ca699bdbfa697cd48a672bf8ba66aaf8fa65cb2a4a65ca9e4a65571c8a64e8b36a6375980a6365dcfa61a7f4aa5f87e3ba5ef21d7a5e766a1a5dd0329a5d302cca59d7b87a59d0498a59a240ca5999a12a596fabaa593fad9a57de989a57dc04fa54213c6a53f8738a51841d6a50bcd0ba50155e6a4d4300ea4d35194a4add89ba4a77657a4a18db7a4a067c7a4900469a47fefc1a473baa0a4626ff5a454edf6a4484375a429100fa427599ba42629e7a4234630a406231da3f6f2dea3f3bc78a3de66afa3dc3944a3d38329a3d1a40ca3bebdf8a3bd8ff3a3a3d1d9a3a12717a39c9fa5a38f5baea378ed08a35b4c3b
  | 7, 48 => 0xab65e7feab5d1858ab2fae5aab28cf69ab0dea2baadb85f3aabb0592aab28a67aaa40444aa939139aa82d705aa820f7faa6baa8ba9d49067a9ce7a41a9c34916a9c2e99ca99fc019a99d0106a9984c37a9851227a96fccbea967bb29a9536d8da946f7e0a9310977a917ebcda90c2ce1a8fc3611a8fa0dbca8cc5a0fa8c30515a8bd2881a8b4835da8aceb64a89c906ba894d850a8948f16a888922ba8866956a86f31f2a862bd1da8612d33a8583e27a843d86da84135a5a82101fba80a6233a808398da7de7870a7ca4bdba7ba6418a79c234da781c221a76cd643a76199bca74ac3dca74520ada73eccc8a73369e3a7070867a6f6df54a6f57586a6e55fc2
  | 7, 49 => 0xaf81c9c5af7e5c2daf78aea8af552038af368f00af20b614af0a244eaedd696eaedbeef0aeb8f7e5aeb1faadaeacd1bbaea90596aea402e0ae8c1e47ae65c038ae603738ae4d2233ae49084eae45eeb5ae448bcfae44786dae40f7faae3a7babae08364cadf473f8addc392fadcd0e94adb0dd5dada685f3ad9e6328ad880433ad81abe0ad74bff1ad4fb26fad400959ad1aed5fad1760b6ad02f475acfdeca1acf6fa26acf6494cacf2e6cbacebc603acd99b96acd6670daccfe86cacc1cb79acbdc9beacb391a9aca5b365ac8550d0ac7f8136ac584a90ac3db7aeac203c81abf9e0bdabea86aeabbb8f22abb8bae8ab94a992ab949502ab7c776eab7128a0
  | 7, 50 => 0xb275c1e6b274a0a9b26a3914b2466a4cb23ccd8fb22e5d43b21e20abb21cccbcb1f7fbadb1f1e989b1f004a8b1e9f931b1d56b86b1d2b0c0b1b90588b1b80fbab194a214b1918fb0b1838f47b17f7c7eb16daea2b165fce9b165918ab158ad0fb1526c2bb14a7c74b1498684b146c193b12e1caeb11cca9ab118dd33b104e2a9b0ecb274b0e9a2f8b0e55733b0e12fb9b0e0351cb0d33885b0d183e5b0c74a2eb0c4a235b0bf6537b0bd8805b0b8d335b09a7092b08e7f29b08e6291b086c2b3b08687b5b084e60eb0606c29b044ba39b01435a5afea3a03afcbe12cafbef052afbbda67afb5dacfafb22933afa392a4af9efe90af9eea97af9158dcaf8455b4
  | 7, 51 => 0xb62871f1b619a837b6187b80b5ff4747b5df9bc7b5ca4c10b5c668b8b5b461f1b5aa49adb58c339ab58b1f69b581834bb558942eb556e661b554a760b53b688ab532e0c3b52fe6ddb4fef0adb4fddd0cb4d28f2cb4b63368b4b08363b4abb72fb490eb65b4728320b4660b32b4603763b452d608b448d8a7b426fbacb41f3c63b4074905b40748eeb403b48eb3fa7eaeb3d1d119b3d08424b3c24a54b3971adbb3842a74b37940e4b36c5df6b3686ebfb3667e10b35f22cfb3510a55b341a868b33dffa7b33c0441b3246ad4b3215fadb313de72b3129c5ab2caf481b2c54eaeb2a359d7b2a00218b29fed24b29f6498b29c2681b299699db28f99edb27d87b3
  | 7, 52 => 0xb9695cedb9645222b959c6a4b954389eb95247afb94d0b18b93c9b53b924d9c5b91f90c3b91232bfb8fa157bb8e6cb82b8e01286b8db78a7b8c028f6b8b97ddfb8b93da7b8b56134b8b38436b8a23c8fb89f0619b8997bc3b864fe22b85802fcb826e967b8110090b802dc33b7fafb32b7f96484b7da88b1b7d97460b7d57de9b7bc432ab7b15b21b7a8f6efb7a54ad1b7a5073eb79ae05fb797754db793cbc6b791368db7794bf6b760e134b758a4ccb74e163fb749d50ab73f38ddb737b8cab72f4b60b72e5cb8b72bfc32b6f40975b6e2d1dcb6e02c80b6cf96beb6c4937ab6b24b4fb6b0f2bcb6af85aab6967739b65f9ed5b645a547b63e8ff7b6358400
  | 7, 53 => 0xbc4e049dbc3b9256bc2d75a5bc29ef1dbc1fcf15bc1d1430bc08914dbbfba6f7bbf2c6b6bbedd746bbebc4febbe8a43bbbe6e79bbbd43dd2bbc7133abbbf3c0ebbaadf54bba6a554bba3fbb2bb9f5d81bb92d206bb806acdbb7faa1fbb7c85dabb717984bb68a802bb5f66ffbb53be6abb389c78bb2157abbb091317bb067030bb047345baeb4c1abade97aebad421dfbabaebcfbab4727abaaddaadba98f8e2ba6ddb7aba606b29ba506113ba4dfb32ba47a138ba35e8acba301858ba2b822dba0e68efba042ecbb9f6f76eb9e99debb9dd9279b9d597adb9cd3fe6b9ca7d3ab9b21282b9a82248b99fd817b985498cb9839c69b97a58bbb9720104b9713336
  | 7, 54 => 0xc03f650bc02871dec026c9e4c00f909ec00e3379bffe53a6bfdb0e57bfd73578bfb0bb14bf851e63bf653cc4bf625b31bf52f044bf5270e8bf22da76bf1f1ad9bf1361a9befb92b4bef99761bee03f94bed6e330becb0aa5bec8c63dbec4c482bebd2cbbbebac425bea165c7be937088be82d9b1be769f18be54e56bbe390894be381453be29d51fbe274891be1e7e69be159bfbbe14a030be1300c5be04ba19be00032fbde6a956bdcd0c10bdb59ca2bd8cffe8bd63b217bd4f063abd31a824bd3004cebd2dda18bd1d9d66bd197d31bd189bfabd16353ebd15572dbd124211bcfe4169bcf80b4bbce0ee17bcd904bbbccbccecbcc92f26bc8cd216bc885194
  | 7, 55 => 0xc368bb42c3665b6ac35cbd48c35a0575c3583e79c356ce49c34cbe6cc34583f3c329ebf9c3254894c3101f35c30f82eac2f3dd45c2e7ba3dc2e58e15c2d474bfc2cc676dc2c4be0cc2c2898fc2bf3383c2b8271fc29ab5b4c26e9b1ec260275fc23da4f7c22b236ac2157f87c2023a04c1ffad26c1fd94bec1f7a3afc1ed227fc1ce592cc1c565cdc1b1df49c1b1aa5dc1b1a64ec18d7171c18b69a2c18ac36bc16eae9ec158b17ac1489010c124aa0ac10adb92c108c354c10593c9c0e86e36c0e7a473c0e5cef3c0c437dac0b58cbbc0ad9bb0c0aa5d7fc0a94172c09467eac091d8acc08bbe84c088584ac07672c3c06606e6c062bd7dc060915ac053e838
  | 7, 56 => 0xc708d5a6c707f8fbc706ddfec7049024c6fe3e7cc6e14c64c6d90c65c6d01dfac6b06b64c69c512dc69991a3c698a4f3c6936dd8c686c8f2c678f19dc677c7a3c673f56fc654fc98c64c00a3c62acd25c62abf24c629c73fc5f87b2fc5e70d4cc5dbc5b7c5d82793c5ca4838c5c197f6c5b84604c5aeb032c5945edcc58eebc9c58dfe2bc58557c3c5825014c5438e1ac53eb494c53da3a5c532c1fdc52e1fb3c524134fc51c6308c4f3c18dc4e571b1c4e3b321c4cf5180c4cca2acc4c331fbc4b98e87c4775350c476406ac4745e94c46e9559c46e2e25c46975e9c4575ea3c44c184fc43bc065c4359a57c4085248c406c3f6c405f0aac3d46081c3c63a60
  | 7, 57 => 0xca94fea2ca809efaca7074eeca5dda8dca54dc08ca546425ca4f6eeec9fb379ac9e8e892c9c45eccc9ad816cc9ac6cdec9a2c349c98e47ffc987d658c9791836c972257ac96fe6b4c966dd57c92b194cc90dcec6c90b667ac8f6461cc8ea1c45c8e2cba9c8da031cc8c1c799c8bad4eec8b2c915c8a7a978c89e0ee1c88e91adc88bdcdec8833829c87d6749c86e2702c86aea85c861da35c8607001c835b086c82a4e78c81b12f1c8144c74c8122111c80f6476c7eb7b10c7e56deec7e4a5b2c7c57366c7b9162ac7abb727c79e44c6c775e74ec75da8f3c758fffbc75463afc747f891c746e14dc73fbf98c73f73a1c72a8082c72a1e6ec71fc81ac7183362
  | 7, 58 => 0xceab25d1cea355f7cea14f3fce9d354ace924676ce846d20ce6b659dce5aae32ce4e34aece4ad0efce16f6e3ce07748ecdfbffc3cdefb0f9cdef810bcde6a237cdd100f8cd9720e3cd66305ecd58f545cd52d7cdcd4803e3cd43454dcd359d45cd0bb4e3ccffafb3ccf8af74ccf7e195cce6e03eccc274f0ccbc92c1ccbb04abcca0f096cc6e980bcc67d89bcc5b0663cc54468ccc4e89a5cc42fc48cc414862cc32a41fcc23c59acc231894cbfe47a3cbf50b6acbd6d1cbcb9f0c58cb914436cb7d8f0bcb7d4e04cb7c3922cb5b9707cb4caac0cb3a78bdcb275507cb24d235cb16b70bcafc3a61cae7dc61cae5370fcadfbd06cad1ba8acaa8f2f0ca9741c3
  | 7, 59 => 0xd271ba71d26b5dc2d2621a14d258f48fd257e8b9d2514b88d24ac501d24558f5d23c8d64d23889ebd234cc71d2310868d230adecd227a095d22379dcd21a4e1cd215ff26d2098388d207a687d1c7e360d1c6eaa5d1b1b30ed1b1315ad1a93217d1846669d17fd6a4d175aa0ed16ca0bed15dd047d1401ae4d11415f4d111535ad10eeb0ed1066093d0f86a60d0eed897d0d31777d0c114d9d0bc3a17d0b92cb0d0b2fbe9d07fa50ed06fa9abd06f0e94d062548ed0170cb9d000bef7cfffa44ecff609b7cfed2907cfe93710cfb83305cf9d6ffdcf8adf10cf6ae6fbcf5420d8cf2e0516cf215bcdcf0b150dcef74cf6cee55a3eced83503ced1b316ceb5bf2a
  | 7, 60 => 0xd5a17583d57fac65d560c7d2d558a97bd547dd01d5443201d53d1000d52c7513d52a553fd51f7162d4f0f799d4eb7512d4eb284ed4e7b833d4e60e6fd4dfb9a3d4cbda4fd4a7688bd4887a32d4847d5bd47ce68ad475a5e5d470aa0dd46f5a05d45b27ced43d5fdad43a869fd4362ac1d41e742ed41890d1d40806fed3ff0dd7d3f580b8d3ef151ad3e3e37ad3c82579d3c51035d3c35b2dd3b57f6fd3b4ff11d39eec29d394c8cad384b116d37d0310d36c2b26d35f5289d35d4250d358ca24d3488b73d342b7c3d32083d4d31fcf2ad31e59f0d30cb086d2f274dfd2d53f1ed2d4b27bd2a899a4d2a6e32cd290fa21d28c47b6d2824f4dd281ea23d2818fff
  | 7, 61 => 0xd95402cdd94804e8d93d87e6d90ccea5d8f58235d8efac19d8ed43cdd8df48fdd8d69c0bd8d63aa6d8c624d8d8bf10e2d8bef6d1d8b7b395d8b20ce6d8ac13ecd88137bcd873d567d871e3f2d85670a3d8316a54d823951fd8114742d80e38fad808765ed7f5b952d7f219efd7eea344d7e5e446d7dd9946d7c3a15ed7bd1fccd7b7ad4dd7ad4458d793416cd7809995d7806269d75e8d0fd759f9b3d74112a8d73f0427d71e836ad719f753d7120514d6ebfbb9d6e7a459d6e2b88bd6d8adc3d6a4388cd69896cdd687bc3ad66ef9a4d65e32c6d64732f5d6363344d61f368cd616fdb9d603585ed6005d53d5e6dcbdd5d51448d5cf0959d5ce2eafd5ba5b61
  | 7, 62 => 0xdd2c5403dd29ad5edd22f5f6dd1a26dadd193586dd076004dd06e3d7dcf66048dccae85cdcc9e4eedca985b1dc990143dc8c6496dc7a461adc6bdf6adc638a74dc580c1cdc56894adc54faf3dc4f5ac1dc270072dc0b8b92dc0788b6dc06615adbf3b568dbebff0fdbea5838dbcf7b96dbb5b57bdba90328dba270bddb7c6105db79602cdb48e004db38506adb2c04c2db27b5cbdb24685edafd40e0dae1e332dabcacbbdab6ff36daa7b70adaa45531da868036da803c01da753f05da61dd2cda53f26ada4f6143da41dd4bda40191eda2e87d5da067d68d9f339e1d9d3059ed9c9b650d9acb6abd98a0fc7d984ba31d982c8fbd95ef62fd95bb36bd95b6233
  | 7, 63 => 0xe1410c7ae12299e7e1120fd1e102d44ae0f9e26ae0f74a87e0e4ad7be0e0bbd7e0d17bb7e0addcd6e0991546e07f22d5e05da8a7e057fc0ce0500651e04d6edde04c5b18e04b75d7e03bd2b0e010dfbae0063acee00571fedffb16f0dffb111edfefc40fdfa83d6ddf96b229df85cadedf6e211fdf541160df4d26efdf4022ffdf3d93ebdf138139df130c3cdf0bc77bdf01c6fbdef54073deeb28eddea4ce9ede5587e5de53bb01de50ece8de4e3778de4dbcd2de41b497de3e9d1bde3480bcddff65f2ddf8560cddea6151ddde2f58dddb82e6ddda770fddd031a2ddb712d9ddb2f137dd5c7139dd5c2e0fdd4fc2c2dd4c907edd44ebefdd3b4b0add2f3f10
  | 7, 64 => 0xe50d18f3e50cd6afe4e004dee4db98e8e4b843a0e4a9c7bfe4966ad9e486cdb1e4844c2be47fbc49e46f7636e45de151e458c67ce44a5e60e4386609e42f31a7e414a759e4052d0ee3f2b4c2e3c3d82fe3b83e5ce3a38791e390b449e38df43de37f5dabe37e735ae37cbfd9e3412cc1e335bed4e3247725e31ed1ebe307bc93e2f59de5e2c64f63e2c0314fe2ba2073e2b50a36e2a13387e28a04cae27b5cc0e278fb6ee27552aee26d9beee2664f93e244b55ee23a18e3e221226ae21c76ede20b1b97e1fa81cde1f74cd8e1f09bdde1edd638e1e4d452e1ca8d02e1b9431ae19bfc9be197c5cbe183f5d5e173acfee1739e37e16bb0c1e166a00be1431b74
  | 7, 65 => 0xe8cf8ba4e8c7fbc5e8a202a5e89fb0f7e88b4498e885e39ae86005fbe85a7ff3e847af82e8336057e818f2fae80761dfe7e58adae7e40de4e7deeac6e7bd6f55e7bc1e00e7baf5ffe78ddb80e78c552be777b7dae74840b9e7410002e73ba6c9e731742de7311744e72c0a9ce72b167be7253829e7207330e7001d28e6ed781be6e3d5cfe6e3c11ce6d9f1c0e6c14971e6b6f618e69551c9e67c845ee634e7cde6343ff9e6341ff9e6318b73e625a1b7e6194c97e604fcffe5fb0077e5f93c5de5f37bbee5f2c308e5f263e5e5de7765e5c458a1e5aec729e5ad3492e59d96b3e59a4bdce5996144e5728106e54ede62e5419b8be529538ce52648e8e51e4760
  | 7, 66 => 0xebec8f1debd032e7ebc90001ebbf0700ebaed3bfeba52384eb9fe688eb9e1840eb9304d6eb905587eb883869eb7e1f2aeb706397eb5e58f4eb5c844eeb584f55eb49207aeb124f7feae36aa4ead8cca8ead54e4eeacca4d1eac36ef1eab44034eaafa4b9eaac3b0beaa60f99ea997467ea981764ea8f881aea8b3a97ea8706daea72c138ea5edef2ea5d0618ea41b05aea3d9d77ea38e683ea181b8bea159ccce9f914b3e9f6ac67e9f1eafae9ed8871e9e3dfc4e9d791d3e9c3c2e1e9a4ea40e9a376e3e9a0ee09e9942c9ce9840b59e97494e8e967877be964c3aee95e0499e94bd022e9430aa7e941461ce940361fe93d90ece9128ac8e9060583e8f3ed30
  | 7, 67 => 0xef2196a9ef0cfe70eee8ad45eeca28f2eec027a5eeb4623aeea663e9eea09446ee985603ee91d2c2ee769129ee5cbc09ee459ecdee35adf1ee33f0d4ee2d6990ee2bf35aee2350d4ee18b783ee12c54dee0b492fedf00c4cedecc577eddbee4dedd63798edc90ab4ed9f710eed90dda1ed8d83bded6973f8ed531e88ed41d782ed41d198ed2d3eceed27dc13ed26731fed25ffc0ed148f40ed13ceafed00522aecfead04ecf6989eece2a26cece2987aece046c1ecaefd5dec979766ec83f7cfec7c8a23ec72facaec6e369fec663512ec65e546ec4713e2ec41d777ec309f4aec20b13cec15bfe8ec1226f1ec0e5b5dec0e5227ec000843ebfd1c1cebf3dd49
  | 7, 68 => 0xf2d802c3f2d2b8d4f2d02965f2ccc65bf2c6f385f29bf981f27b317ef26c7b8af25261f5f24ee6cbf24e026ef21bf636f2119adaf207e5eef205c88bf1e406f9f1dfb028f1be5d64f1bbfcddf195bf85f156304df1479f2ef1411580f13d1e08f1350785f11de759f1195156f1167821f1160c4cf0faafcef0f9089bf0e80b01f0e4d49bf0ddb18af0d81ed1f0c1f175f07b02c5f072ab7ff071128bf06e53cbf06a7954f06840fef05e0487f05ab396f05897d3f04f03a7f04df3e5f041e202f02d76b9f019c018f015890befeabcc6efbd2c4eefaf0f89efae6c75efae69a2efa783c3ef7db586ef45f41fef37a9a1ef341603ef2ef44eef2e9b0fef2c4c96
  | 7, 69 => 0xf67ab570f65218f3f643ef68f62b4b74f61649e1f60f6f16f60f61a4f60e6587f6085d71f5ece40cf5d67a05f5b82fb1f599657ff5956cdaf58549d4f582842ff57ec544f57ec026f5570824f54df19ef54a0a26f542c7dcf52fd0f7f52de445f51f7575f517e2e5f50dc04cf4fa1d32f4f72eedf4f34cebf4e61d0ef4c930adf4b893baf4b2c32cf49f418ef490c481f48a3216f47dafc5f4782ca3f46a52edf469dc77f46969daf45dad56f45333b1f42435d0f4211c37f3f82decf3de0afdf3dc3983f3caa704f3a77070f3a1c7bcf39ec08ff37209e4f35d005ef356b38af346e419f32a4c71f325ddd4f31b8797f3117e40f308e7daf2f55546f2df2f8e
  | 7, 70 => 0xf9c44b15f98dea54f98630cef9745501f966a265f9669f98f9611aa0f955981ff9554771f9552142f9502422f93c1476f93a5051f92dd199f9208f7cf91f3fb8f9091736f8f8ac3af8f541e1f8ed3357f8ec2452f8dbc959f8b07366f88e5610f8810e90f874971ff85feedbf8561392f848f742f8456696f84408b9f833c14bf82ca004f82530ccf81733abf8037aa5f7f54a0af7f28f48f7dd01ccf7d3daa6f7c46fa3f7ab9a5ff79cbb55f794b8edf781aefbf7717167f7712f20f760f6a9f75ba0adf75095bbf747f5b3f721c153f71805b9f7061881f6f63604f6f4ac3ff6f4507cf6f0fbb0f6d62584f6d37512f6c05a35f69beb92f68f2ba7f68e4a3d
  | 7, 71 => 0xfddd6bbcfdb3f8dffdaefc54fd9d02e8fd90ee05fd76da79fd6ada13fd3ce5b2fd321fb9fcf71076fcef1659fcd4c3e5fccf7df9fcc3aa8ffcbd4b15fcaa14ddfc8bca0cfc89bda6fc4e4806fc30d494fc2978a8fc20dd5afc1ea315fbe1b6edfbdae3c7fbd7670bfbce9b1dfbc7748afbc60337fbc38f2dfbadfa39fbab290efba7f2a8fba57992fba17666fba0428cfb9c1d90fb898e25fb71c623fb6b568bfb68d46ffb555d47fb3e6e67fb31eed1fb2e4632fb2d2338fb26bad0fb10d8c8fafd96fafaf397f8fae83011fad3ffe0facfb439fa4e962dfa28cdd3fa25e2b1fa24d06bfa244db7fa218f09fa1fa7d8fa11d0d1fa10fd1df9f779d9f9f2d9ee
  | 7, 72 => 0xffff0634fffea3a6ffdc7f40ffb3f673ff9ff7b5ff945926ff919918ff7f6c7fff7d1322ff76b358ff640b3dff58e3f3ff57afedff570128ff4da10aff48690dff2e1a43ff1f3eceff1875cdff123350ff0402b5fef2921bfee73185febb539efe9066eafe846103fe82066dfe770e46fe6faf54fe5269ebfe3e6c4ffe236c5afe15900afdf4da4cfdf307a1fdf0164b
  | 8, 0 => 0x12d88d1712c7ac7e126ac74e12374acd122bc8a911c9fc5911afac1a117fcfcb116093e1111d5c611101c9f510eee49c10bcd6ce109989db108a8de80f88aeee0f52f7e70f1c517e0ed133ec0eb2ba8a0e62c7b30e532e160d359d660d31a8270d2c2e290cf6d6570cda57470cd29d6b0cc838990c9500f20c5bdf350c11c00d0bedd9ed0b8daa5b0b203b970aeb16150a5133e109c8d28f092808eb0907828d08cb2a3508719fb807e6419707a3890607852a5a07695452075d3abb0626d89105c078cc05a02dba0544cdf60426a5410402104d0346c6ec0327c54502f5fddb01dd076b019bcd0d0193adbd01737d880132a60a011dc737009cec3f002f4827
  | 8, 1 => 0x2238b79e2232fccd220a9a9b2205790021da3c2021d460ea21b4474221a9023c214b27412136416c212bd53220bd10b4204508b51feab86f1fbe639e1f96edc61f28e87e1e21c84f1da3c2791d43fbd41d291e511d22f2e51c91f0b51c8d2d2f1c7f660e1b9b06e31b36540e1a52295d1a51558f1a4426601a3039c419edd2a919e4b47719b15e6819959b0d1983ef5b19728323196926bf19570811194eea6e194d07b41917953718ed5c0818bc18ae18b98c20189246be18097fbf1803566017c2485d17c0281517a485a0178028051773f9151742223f1703b38d16c885cc169f5cd9159b56a6155b070714f312d4147be17a1444561113ec0a3312fd05a5
  | 8, 2 => 0x3a4a87f939a4d20d392a12193860df7e385db809380b1a5e37fc88ca37a1d1e436fa74a8368f6cac3661bf2536209e1535e8537e35a83339358f846f35895b043567276734d1c21a33833edf33740dd13354954533513a6032db8bcc32c96d1e327c9e7a3116eaad30a6803d3092a0e2307f0a6530797d6f300d39e92ee9e7722d7c3bfb2cf45da32c8995d12b7a0cc62b384c952ad2a9b42aa950482a9cb8fe2a5066c52a339e292990644b292e66d9292c0d972900b4f728f2496d28707047280d857f27d93e002639e61125e008592563fe1925029ba324c4815c24923197248349f2244d7067240356ad23fc0e4423d4986c23bebf2122f2b390226d9e5f
  | 8, 3 => 0x4b43cfa04b0d46544a93910d4a1cb69d4a0c99e049c137dd4937a4af490e14d748be36e9482cc71147e5621747aec13b479295b9470ecdb246d9577146ce9687465f78f845db640945d1eda145c57163458b61604541e84844efaef6449d41de448b58424488eff644333198440fed9243fdcee443ee7c43438a0115436b49e5434d744142ed440f42a809fe424b4c7341cd32dd41a234a6417604ab412582f0411da5b7409e34a43fd242ec3fc0243e3f9ad3953f643da43f521ef63f1911403e22f7d83e0da1cd3e0800243da3a9703da141243d9cd9ed3d084ce73ce7d84a3c8ae61d3c5cd0913c05e1c63b9517d93b8c25f93aefec363aa5adab3a97ffb8
  | 8, 4 => 0x5ab5abb15a5fb9955a44828159bf3e1359428c4e57c4634856cff38d56cdce4e56c66980567ab1f4567057c4564fc878564cc3ef563d6c9d563a3637562852a05619d07f560409b255e7a0d655bf66c755b00d5b552f3dc75516b86d54bb116253e3298153ad13b6538ed0be533d435d532b31af532569085310cae8526f455b52652dd552377d0751f0701b51bbbb7551a2f1b55164663951529dc45123e01950d632f750ba5f8b50a840dd509cfade506e3a1a505960925046c4424fc5f4ae4f85907a4f4e6d214f2308104f1c75a54f01e97c4ef5be6c4ed13bb34e31041e4def43ed4d476b1d4d2f3c8a4d26bb934cfebf194ca3de694c50a0f34b8b4c2a
  | 8, 5 => 0x6e05b5cd6e04382c6d42739e6ce0bd3b6cd46e566cb455396c96dad26c8cdfa26c7692176bf88c416bf5ec266bee9c076be3cd786bd02c766bbf6b7e6af4746f6aeac5db6a866f276a801d696a20792e6a0e5a806999900369904ec9690b0d3968f8c50e6874221a684ad96a67e36ec267a3692b679e3ab8679b211f664b1a33664a2e4d6640f86d6616fde36608c413655be55d64bb1a6863e020e463d8096f63ce0236630363cc62a89ff762615f4b621b7fc562125aeb620d6f8d60bf4dc960965ffb604bbc7e60364b425fecffb25faaa4325f6ce3e65eec2d245e6214035dfdbd4f5db7a25f5c5597f65c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac
  | 8, 6 => 0x8260f22981d2870381a2fbbd81477311813745fe8130b34b8129707a8124f5e780d29a3980b18522805efbd8804dee4d80067e947fbb0c1d7f82a65d7f2d59fd7ed5e67c7e2a903d7dcefbd27dc3c7c37c40e7c27c1b05047bdc910e7b84bff87af98ef17ac3e1087a7938dc7a5bb7ea7a5ac6337a076bf279ff8fe97937382479200ff078d7caf178ba6f2e78a9357977cbd182779b444e76e1ad9c76cf8eee7673e45e7663a7c676518918764d3db5764401fc75a33707759045d8751d0c7d749f06a7749a204b745985b3742c1b037414985b740279ad73be14ec73b74bd973793d2472f58c2c71801e44705b213270519bba6f321f156f1f7e7a6ebd7849
  | 8, 7 => 0x9542aab194ffe11f948431fc9452b81d9437159c94213f9093a06ffc93080b4c9301e1e192bd460992a93537928a05769244de839242763791869cbe91505196913e368f9097011990943691903af60b8ff96af68f9730f68f95124e8f8b65ae8f87e3d58f66a91b8f0252678ef8c9ee8e5c135a8e349d828dbf9f568d4f66ca8cb80d3c8c9dbddd8c90870c8c7501948c53b6888b9a7c8c8b659dc48b1d15ca8ac1d3288a3f96dd89941c668911bc2488f2ca41881c49d687a84624877f470c87263362868acfaf867440dc8646d6de85a3bc0f85823cea84d2c17584d0ab2d841693fa83b31a7d838f9fac836cb1a6836a9b7e831991368302b3d682f7f5b3
  | 8, 8 => 0xa42a80b8a404d723a3dc3944a3d3d878a38e18eda2729855a26835d3a203df1fa1f4e361a185d949a184c90da12b7e51a0e18795a0bdc985a07a6a93a05927dda04f7c21a022680c9f9b20929f574e1a9f36c9de9ee8568d9e34edaf9deb9d439de491ff9ddb52d89dd97e959dc6e8679cf9c3bc9c0a3ca09c08a19f9bed4a379bca85189ba44aeb9b87d20b9b4c7f429b0e75849a80d3c499f9d8c399d4553f99661cd8991cda3d98fd6fd798e639c898c8770b98a7fe43989ed4679839f57d97de4ccf97b7adba97b3be8397941ecf9790a9e0977c745d97181da9967edfc8966e67f0964fc4fc960bbbd995feb81b95cb9afe95b97c5095a70165959b5dd2
  | 8, 9 => 0xb9c192a0b99fd817b96ac126b9653685b93140c9b9046fc8b8b93da7b800f691b7acf0edb750509fb6e02c80b5f481dbb5e0fc76b5611d4db536f93db523cd87b51da5ecb41a71fab37b151bb35ff266b275c1e6b1f1f8aeb19f34c8b19e29acb158ad0fb14a7c74b0bd8805b0b62913b084e60eaff87daeafe37ca7afabcd08af7aafbbaf0a244eae6ff2a8ae5dd3faadf473f8ada97aa9ad48081dacab5189ac584a90aba98afbaba7945fab8e1314ab858806ab7128a0ab5d1858ab2b8525aa7319c3aa70fe3daa6baa8ba96bd003a8fdcabba8dc75baa7cbc393a7697e48a70cc526a6bea662a648124ca5c5513da57263d1a52b97c7a4a77657a451de4e
  | 8, 10 => 0xcacb121ccab0ad57ca965058ca94fea2ca93785dca8c625dc98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c87c4895c753aa54c74aa3c2c73f73a1c708d5a6c6dc9e7ac68acfd0c629c73fc613a061c5e70d4cc5ca4838c5af49adc5742e9cc4cca2acc43bc065c41fa15ac3e57ed0c33bcbb0c3101f35c18ac36bc169a7a0c1522335c11b76cfc0edcc81c0a94172c09467eac08ae272c088584ac060a091c02871dec02126d4bfeb7902bfd6d0e9bfb0bb14bfa320febf942fc8be2c3e52bdb79b24bd95ab3dbd4e9e51bd124211bc64b401bbc46b4fbb7faa1fbb67486ebb5f66ffba7a062eba53eca2ba322c81ba2b822dba11faf3b9fc0058
  | 8, 11 => 0xe010dfbadffd34dddf5c7d15df1b03fddeae0fc1de9c7c68de7c5035ddda770fddb2f137ddae2572dd5c7139dd21c15adc851221dc5b1b28dc06615adbff73e2dbe0235adb7c6105db4ac3addae1e332da70651bda5e734eda1ba67fda067d68d992242bd982c8fbd916e5cfd80e38fad7cf11d9d7c3a15ed7c1c93cd6d37c15d6a4388cd6494dafd5be2d13d58f793dd544585fd4c65289d4b4a79ed48d31c6d45050ead43a869fd428db12d4034cd6d3f99519d3f12e28d3ba0645d358ca24d2b37aa2d175aa0ed0c3bd27d0ab1f49cee4c42bcedaf033ceca0d03ceb7c1d8ce63f497cddc3d11cd9702facd79adfbcccd458fcca5cfb7cb884e68cb5da1a9
  | 8, 12 => 0xf1af9c79f198da04f071128bf05ab396f029aa86efb5a3deeee8ad45eee28738eeca28f2ee9b0dd6ee18b783ed71f1d3ed6973f8ed03ec8bece124ddeccf062fecc677f9ec85e6b5ec58a0dbec01c0ebebf3dd49ebeba476ebc5bbfbeb7d2b56eb6b0ca8eb5bd121eb5881baeb500845eb1c83beeacf38b1eac36ef1eaa4dc92ea5d6b67ea36d74ae9f6ba3be9e3dfc4e9b88a37e95ac8b5e8f3ed30e8a9e5dbe76e1fb8e7311744e7125d9fe6c3db03e6918e0be68136c5e62388c3e5f93c5de5f2c308e5856fa9e5685c65e5563db7e4ee680be45de151e4386609e3cc9162e3412cc1e337d007e286305de2760958e1f09bdde1edd638e0b0bd65e07b3ab3
  | 8, 13 => 0xff89d50dff652815ff33d146ff257e59fee73185febb539efe971ab2fe96364ffe87aae0fe5a0e72fe09dc14fdf7bd66fddc089cfd1304b1fcd4c3e5fbd97b37fbcfa734fbadfa39fba0a51cfb8cf931fb3c38d9fb25dc2ffa359d84f9d0f0ddf9554771f92dd199f7fa7a3ef7e5a0b6f7e1aeb9f7af6be0f7a272fef78cfa2ef75ba0adf6b22f67f6a010b9f5b49804f4c886ecf4b6683ef4643038f452118af42e45c1f36e4cfcf303e5cdf303c3f4f29f8f19f29bf981f2894adcf26d989ff24622c7f2084b3af1de1c4a
  | 9, 0 => 0xfe971ab2c68acfd09437159c8ff96af644efaef63d084ce7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2a0710280000018418000018220000000000000018a621028000002840c000000420600000021040021a8610280000048404004aa0840a002500e205001926410280000214400000021820c0045085205000140910280000048410000018a20800000000030000000003e1081028c14000001c200000000a1006c8a80518280000008400000000000c00000000010c928071828005402881800000000080000000002
  | 1 => 0x70808010402881400000922000035440205000008488300114314814000301440a003200e205001080910280000034400000001420c00500c5205001a82090280148314814000019020c000081220500202801028000001840c000501c40a0021002205000a80910280000038410000002420c0000000008000006488080006038814006481440a0000000005000000708300002028814006281440a000000e103
  | 2 => 0x1080310280081048814000020a2020005881205000000308200081300814004001c40a0042006205002828210280006048814000020820c00314022050012a2010280000310418002a01440a0000006100002120510280108038814000019020a0000085106001900310280000028404000702440a00000061010022a409028008120081400000142080000085103001080710280016210814004a00440a0035081205
  | 3 => 0x2128410280115018814006481c40a00254c0205000006008300000008418006402440a00315042050012a0310300006008814000018220600000841060018a4210280095018814000101c40a00415042050002c6490280104038814004a02440a0052105205001280290280144204814006218040c003550420500004031028011410481400001022080041006205000822010280085210814004000c40a00204c8205
  | 4 => 0x12a0710280040038814006280c40a00000491060028242102800c5038814000001c20a00324122050022a4210280095310814006000c40a003000e205002928610280094104814000b20840a0005909205000002888080000028414000010820a000500e205001020110280144324814000a01440a0042406205000000688180104008814008481c40a0000049103001826010280104210814000020820a0032406205
  | 5 => 0x62082800c1028814000008020a0000109105000000908180000434414000000c20a00000121050000020882800050108140084a0840a00204062050021201102800d5210814004081c40a001000a205001920110280095400814006282440a00250062050018005102800c0008814006a00a40a004500e205001aa409028011420481400a221240a002040a2050022a6490280109320814008482440a0032002205
  | 6 => 0xa801102800d402881400001822020030402205001880710280100028814008280c40a0021481205000008688180105038814002080440a0043406205000000208280000314414000000a20a004340e205000008408280000304414006a00440a0000002101000004088280000404414008081440a0000085105000008488180000324414000021820a00000c0105000004008280000008414000020a20a0000100105
  | 7 => 0x1880110280101038814008601440a0030406205001820710280055038814008280440a0035006205001a80910280000204404008680440a00424852050010a0510280041018814004282440a001040e20500000808818010c018814000a00c40a003100a2050021807102800c4048814008281440a004540e205002280310280105048814004280c40a004340a205000008288180054038814004281c40a0043412205
  | 8 => 0x20003102800c1048814008001c40a0021402205000820510280041048814008080c40a004500a205
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc0481c180d0303002000282c1408000240e07040140207030140803010000200
  | 6, 0 => 0xb01000150582c18140980402010282402040582c2405020041e110400416100303c1c05
  | 6, 1 => 0x148a04e2612850480011810020c1108430200f8781c1d0007036010c86800010c8602e01
  | 6, 2 => 0x1889050010582c4c28090c0460e048a81a011782c5c12058b8462d160385600150703028
  | 6, 3 => 0x58340c0c1a8e47024058dc18360082012051a8045a2800000362a1a0641c0b198c80a25
  | 6, 4 => 0x9081a4102014482320014161c0b0fc523e1e824500f0081478081d818023a000683810
  | 6, 5 => 0x89140241008385c2407814164c1f880961c2508c08492411c8c0c1391416392210c4601
  | 6, 6 => 0x940164c0c0d4a2280494016092782c9c2a24830444a060c052121a878300b049109a20
  | 6, 7 => 0x1185044242a83808261702ca81a198380c1e1a0204a53008f85c0b028040a52068045a02
  | 6, 8 => 0x100b4245d0597018040608c021c000a05044060e8b64411968b22a1b960084a148a4ae56
  | 6, 9 => 0x40a82a0406080c41a008043c6100048320530004be0f05810bc350902c340b0e010084c
  | 6, 10 => 0x9030020b0602c0a2716058240e020b48201058bc8a19140e400500f0141601048100a44
  | 6, 11 => 0xa01632020100e0005814ce243302c6e651f014520503130381c24038a064318148c51
  | 6, 12 => 0x1f804506c25000d60b09130620b1f880661c00020280b0002c086a2002cd209341307222
  | 6, 13 => 0x388d4e00b24824a06f0604c462f00038a0090a9b87e0b288c8162e009143c6d338a4c40b
  | 6, 14 => 0x14004020c1182c0016148803449061143009059cc001c058a0d872260680a16040588a0b
  | 6, 15 => 0x202c1e2d15004380b0e098080b2888c481c12080e23f288a868440582c18203a0248a73
  | 6, 16 => 0x20b81c201a8105a750483016300f15844181d0000a160d02c000e0f0585a1c228307c25
  | 6, 17 => 0x1c824a8263a8a00001061e4381c288e8161c1003048783b804ec2a0796c0a0b148040219
  | 6, 18 => 0x261c018011382cf80b02064727b0c014181e0487018002282c50082502c0a11041e86a1c
  | 6, 19 => 0xc02c000b0309c1811059fc46011502c54081a02c46343f05898010082cfa271a8dc0a1c
  | 6, 20 => 0x13804e8480b200704902824a2200082c24281d124460b1a91016011502c3868318900220
  | 6, 21 => 0x602c38450286c022013831040005890001a0c8146a2e0582c00244096c160b008389827
  | 6, 22 => 0x15130161a428204e0b3d210081c2e888981c189401e8305810004b148b458750089cac0b
  | 6, 23 => 0x128e43c71100a0462e060a8481c0593008140702c1e240b010381c250c8384507070164c
  | 6, 24 => 0x58a0180b058246a0b14001122905814162444038067f13010168709218442e0c848a04c
  | 6, 25 => 0x181a89818008140824058a8867b2788c4800450704800048a8242e23000180f14014364a
  | 6, 26 => 0x15110163f0b13038051201438010208c462c048a81650089e8b635280300019058347e82
  | 6, 27 => 0x68a816050b02c0a22121ec38090e08838010f22c000900860020c2792838362d858540c
  | 6, 28 => 0xc060022405914165b05a38940b090440a5b3186892044680400360608c508c3410c024c
  | 6, 29 => 0x49244020c00108300118078384c17070d4901501402010e04c0c1c0023c0c050e0301217
  | 6, 30 => 0x3a01416280286800210001054451f910120f418b8dc0410010160b26250ba7a00a4cac6e
  | 6, 31 => 0x221c621c0489c001a22140480531020562305810162a1a800025b0616c260c140681e7b
  | 6, 32 => 0x29c4181c2602c7e280c0a840960582c882d2d890220b03004124912064980b00a540222
  | 6, 33 => 0x1c8b40200028c8029a028a41c7a09a6438060e005300502954040c2d8640205028d52297
  | 6, 34 => 0x9e48822020000a1a05804085b4181046190202c380b4d94c52080e09d062f12038100e
  | 6, 35 => 0x5002c020c0003046092627c0a9e09004441a0e030680b0082c409d02038e41c4e0600057
  | 6, 36 => 0x13930540b0016c164450804164c290d46605121243605001300805060581a2714030940f
  | 6, 37 => 0x5289816000000422202293016010282c383529831480e1011058a300030243f21a88e41c
  | 6, 38 => 0xc0a8f601008254809048908a3036890167f00814085b388b8120b1682c185613868160b
  | 6, 39 => 0x1d02c720c1d08ca05507030183b0902d0e0e0209c6e05118480444228041609381fcfc34
  | 6, 40 => 0x1702c1c01061d44e0b380a8180b0a0484e2e2d80038150b0705c2813a0c48493d0f0ce0b
  | 6, 41 => 0x138048a374202c081c2b09d4c2414004161e1202c020b39014020e020140c7e220886a0c
  | 6, 42 => 0xb800ae2d2482c125d100905a7a538a80a2a1003046000086038244c81008352802c380c
  | 6, 43 => 0x208c480b070fc0a0505910182405870f03205848027205815504c3b98c1604141101804
  | 6, 44 => 0x587850aa19810161600871480b02000540c5482c721c2b004160547004725b0c9005004
  | 6, 45 => 0x150a40a3e3f02c261c0902cd00c1502c3832008a43805040a02401040702c24141146420
  | 6, 46 => 0x38918486e0e02c780c00010160856010180410080021c0d02c7c1b0d030005b558004028
  | 6, 47 => 0x2181000ad0c82c2e1c28010080503140980b22000541c0a940020b02810080c00838c416
  | 6, 48 => 0xe03016270e070161a0e0580a341102c38710c02c348109030ce2d1f0300c06230041e0b
  | 6, 49 => 0x14010120b370b45cae0284c160c3a02c36011089c1a0b20000160c021c08a0b2288c886d
  | 6, 50 => 0x1b8244c3428030c404028b8162422011062a028307a6738858240b1a814380504004a239
  | 6, 51 => 0x284854012b0d8043a02110900402110507a150610214002c01623058e55e1b0e090560c
  | 6, 52 => 0x580000a005860160c1a82c60240f1300a1c078680a012181000200614408182788c8a00
  | 6, 53 => 0xf064002a0018c480d2d868a401092c4ac2a02804001c2d80430510e038160b0c800c48f
  | 6, 54 => 0x5820e2443dac8160105940881300925322205858dc4a0210488011e030a05f029104639
  | 6, 55 => 0x60c850002205d06051584830203694c02040b16c72321a0141000062d01c530b16c50b3
  | 6, 56 => 0x140901e242d83c1c2005878081605880ce1c0283c4828468e84605290d4940b320803828
  | 6, 57 => 0x1406c40700080002190488c160b0d090025b1d8106c0c0092004b5318384000100142809
  | 6, 58 => 0x682c000b0a83c0b00814384c020a800b6520a41650462b408012406058290613c1604
  | 7, 0 => 0x2830c4050e0100ab7028151c1e228140a7012010460c049401a230e0811c20028900299
  | 7, 1 => 0x5d0709824060300c0c00a38021c1f82d720c4c87002b81401454080e0101a2a009d41601
  | 7, 2 => 0x60300a99170704813020149a04020bc0a045e0100a2a5d9341c18028b97204028700824
  | 7, 3 => 0x2d8a8a05b0b01438055f87402620e140380400830181c02af83801060497a280600416b8
  | 7, 4 => 0x2830380602a65840102aec38290288d821a0208d1a200b1e016b94ca3444c002a64a668
  | 7, 5 => 0x583018245c8440ab85e8158a5b00815885b2bb0c1824029400a0025010180424a389820
  | 7, 6 => 0xc802241701052700230440005e000b6206191572290e23838c25b8043c1c0b8101816
  | 7, 7 => 0x470705e0c2802c022302131625d0202d8e050284c18ba6302c34011202d322a00ae098c4
  | 7, 8 => 0xe3043248058140a0c102e49804008146a2a640140a4800870380100a65021c5c830880b
  | 7, 9 => 0x4a04380f060c8020c020b80a560b0658824468302cb922b18181c340b8e80c473080805
  | 7, 10 => 0x138151c050e0a8161c5b80038b841814024805ae4022446810180c3d0b4924c028a00005
  | 7, 11 => 0x572d00a0d023204804022e8480b2d804161c1231c100c2201030010c89032c205891700b
  | 7, 12 => 0x4c81438ba060005c192d86424b80e16c38b90e2dc020500ae00204060140a0100b24021c
  | 7, 13 => 0x40b080a392a9599428060a4520502804000c00920381e3d8101c1e028009a0400804182a
  | 7, 14 => 0x2014180c0b010f408473301805418017ab86587818042d82c182d0e0040824150d51c01
  | 7, 15 => 0x66b202417620a48c0e4c80498000e0055ec205870380c13810481b00804e20c060318401
  | 7, 16 => 0x6701196010c1d5721a0d23848cc5f8701831020311c16471151c7a2205178cc020000250
  | 7, 17 => 0x20046a0c5e004000c0e3400abb028908a0e00890080b678a802000e0040001098781005
  | 7, 18 => 0x2a380204020802aa124004882a05804023028014482005a643801008a80a1d1c8141635
  | 7, 19 => 0x1209000991230416205c861845d0289c0a2806070f4d20081408050b070ce6e008d5a204
  | 7, 20 => 0x26898180c00ac4fe043700438c20a8a038451a0100a1c0fa645a0b218d41804630c41808
  | 7, 21 => 0x2fd32191a804086d0d351a6050582d84b8008e18a055b8143cb90082ca04406024ca04
  | 7, 22 => 0xc01410811d16c484100071841c0287038000c81174d2150040a3c0282d1c010c114507a
  | 7, 23 => 0x60a0480c122041c12028980a044d13c18b8020a4882400838308d0e134feb8020704419
  | 7, 24 => 0x602d668e04030023f250e4383b00910120505b38020b02931aa0000811640b05a643819
  | 7, 25 => 0x68b8024c020140a054080474060c00416490f0b8484a122d024d6660003001118715e09
  | 7, 26 => 0xe09038241a804340502804182402ae4020c008905e744c8900a04268300ab80e014184b
  | 7, 27 => 0x22742c2406004380c3d07008010e004022e6220db01c00804480c00814128d2db5c9400
  | 7, 28 => 0x670100824120040001070fc181e0e0811c040086848b95d015701c470a57a7f06070321c
  | 7, 29 => 0x8b40a4a00a78082404870f4290e0059ed90933d901c0e090922a0e069320605b0d021c
  | 7, 30 => 0x318103804030300a0c0702584125d8a11cb53d88c4e0d02a380a1c14014a01c5c8a11a0c
  | 7, 31 => 0xd02018000e328188146a3440b8090901c0e02a34461c020309abf6286c02550e08c8ab8
  | 7, 32 => 0x61810ac0505814220c4703002b93d004160e008d4183526130167a028300a2c0b2f052cf
  | 7, 33 => 0x2815a41c0082c004d640706ab8021280224060040c011196d320c1031816450614416c2
  | 7, 34 => 0x99c18c226b15021c00810624c009100c0c632f418010201424046233c4c1c060600218
  | 7, 35 => 0x44824440c058100a0b06128020c40804f40c06020320c1403022245e82c180505a0408da
  | 7, 36 => 0x4691038011a814021c3280438011487048160e11102040609016040081490c502a380a1c
  | 7, 37 => 0x89018050c06048014c8100205613100801610497e280c810380e1183802990e0700205
  | 7, 38 => 0xe01424013a8bc4e1c06015840c0203186051033848014708c02db0e0701808073200a35
  | 7, 39 => 0x5c0451a014c89002991494c52065c0305cb8062e482042283008010e004482e04830180b
  | 7, 40 => 0xe014080567014082411810083500020ea0c06030484c000680a1c020b91c4411b180228
  | 7, 41 => 0x60717e0b5d8108824049419623228111c8e00ae416010209188040607008040415c480c
  | 7, 42 => 0x2010329902805700102814384500810020b40814bc122208c0a2a02b1402052b82c1c44
  | 7, 43 => 0x120146a1c0d0fca60400a38002402a39060c0e02d840422ae402011f890482002b484605
  | 7, 44 => 0x61038501c0f301020522b2da40b4701418090e070380f310680250060311c01023700824
  | 7, 45 => 0x26010024c0d0682c095c82dba20460300805220101847020187ec20e238ae5d190141a1b
  | 7, 46 => 0x8240a0b61060081c022911a1c0e06d8c0162004020b0282c3800022381804470145009
  | 7, 47 => 0x3308463f120901809170040a4d3d8140a460592808000200498b82409030040086432bc
  | 7, 48 => 0x5830020128114168d143081801028105401120581e120603090bc0e0200805063204805
  | 7, 49 => 0x20040271650ec0228008900a1c088300c230e130187a060040c0408af00213100a4508e
  | 7, 50 => 0x302c0204631a1841e05a340205628143c1c12070080c0082532de28071700c650140205
  | 7, 51 => 0x4704cf4490e32dbe0c0e0044c050e890127502048181c328145c04008159434468158005
  | 7, 52 => 0x60b8b632028703805060040a5a1207038050e02dc04d1d81408011282c081c0e0304835
  | 7, 53 => 0x1e23596bb0202c02bf02385702a0e82c188d00b01020e028e84068098a00a1e06264381c
  | 7, 54 => 0x4c830b820020042c20032e444052619c240424b5d1c3f5c804081a5e038081c008304804
  | 7, 55 => 0x5e010bcd200b10160600014381c02871840f710146e0402a3838b904099841c628a0e20c
  | 7, 56 => 0xe014400c028905a050e38c08791aa3848010e01502b803304940b02974121c2b2041815
  | 7, 57 => 0x70340506394005b5c89c0a240e3085405073900a240088c0a0b419ece04c5c0141828
  | 7, 58 => 0x3d2e07c8146910501a123080a5600ab532bf0f264081906060084c0080498052209c18c6
  | 7, 59 => 0x122dc0a0b00810180165814345000005720c030149a1c0e0917a04338b438b9028649019
  | 7, 60 => 0x1f080480002890883a120185028638251c9902805cc9900070520500804462702830180b
  | 7, 61 => 0x716e1e3a0140a0512004160109014382a0c82c163902ae80a15028143c1c0e3057044
  | 7, 62 => 0x4021c028702cb8020901863278311c041202c54010281898ce3d00438240c02c4801
  | 7, 63 => 0x90046201020041601008043c277402c38055109002cf14264380505805ce2a148300250
  | 7, 64 => 0x28143824002e4082a470300ab80e348168d3a84838121c93442c402aec160c02814381c
  | 7, 65 => 0x2b0018240087018057481566350c800020e02929846200b141601020905cb9002641024
  | 7, 66 => 0x40ae8020c148a0ca04028903829008040a5b4702ca0c412124181c06030ba992d8301809
  | 7, 67 => 0x2810021c18870a005062384eb8149b57e05670698a0b220900a24042f40201118900224
  | 7, 68 => 0x65804a04d0e064ea0c00944080b0201434012d8040ac2029e98c2a1f8140a34061419eca
  | 7, 69 => 0x62e40224032b030c20e09c0024291201c240602c026f06020521c0583c4001058a4488e
  | 7, 70 => 0x19010380c62070480102014160c02870000b0e0307400120483c050c02088b026308481c
  | 7, 71 => 0x890e2201a83002b9640046ace0583184050281410b505850160106114020c140a85a0b
  | 7, 72 => 0x20a448b80281000040e0103424060fd1c5000328b68e0282408090e004189906070020e
  | 7, 73 => 0x3d0a5d40106304180c120d4880c060143423020702eb75c03038012811032010600402d2
  | 7, 74 => 0x29af4380961070024d008a018c302a64380b008140299059111cc40083018005fb082e99
  | 7, 75 => 0x60a53233028040c01030705cb95d08018051200402cb0e1e82c1c408300aeb118140a01
  | 7, 76 => 0xc0146a0c0b014088e060304805022e418c20002c2c24028a47e1c060100ac2170140a08
  | 7, 77 => 0x670140a010007088055c8919601171e8381c008351c040e0140231003091c500281430d2
  | 7, 78 => 0x31004029977005860c240111a1c060d424060280038ed0c05c6a2876080021c0e0303829
  | 7, 79 => 0xe238181c3e0902cb961234020502234020502234320502070402400890404826020380c
  | 7, 80 => 0x2849de7d0f26448ca122fc020000a383805002f4081c4cb0d961c1200418000e0144023
  | 7, 81 => 0x603038450409c38160630802b80e0140823008b808160c03016240e0100a48021ec1635
  | 7, 82 => 0x77804300b250701624122e00a8e020908a0906110320c0083034011233838d2020100a2a
  | 7, 83 => 0x98c16014c80402010e02c9a2a008700a05060440a045d86c02c24681572000c2e00a68
  | 7, 84 => 0x47004522b4ca04380b000ed960c05ae40a16230fc18991a03090010c0143424248040228
  | 7, 85 => 0x24014480c0e130020502038982a0226418160e20038b90907048550096c3820008310226
  | 7, 86 => 0x13b08120c139c5a40c2d890027a601e9785006121980522308088106091841c100141635
  | 7, 87 => 0xb01418c40080400044c804000412030460000870104d0e0156e0602830380818081021c
  | 7, 88 => 0x2804180c2403002810082532042b00590042d820380002814a699220a8180c060040a01
  | 7, 89 => 0x17000380c0e2e40a0c0092048056222c16832b804542423070020c120b41604120103065
  | 7, 90 => 0x1e2ec023b020584867091f418094294de20407014481c5c080321806014162800bc18401
  | 7, 91 => 0x262380a48100300a5600ae44431020c11a1c0681170005d804180c5c014162a13858325b
  | 7, 92 => 0x1203c0a041c80418080082c0850032fc02b9020042c1d0e0043045122e448052d81034c4
  | 7, 93 => 0x6588c180c008040a01093c816056200402cb05890180b0083012051225002a82d870484c
  | 7, 94 => 0x60039320506130020c2d804460179911823b00a38900500830c601062000806610051024
  | 7, 95 => 0x40804484a0226418391487012cb11079020b0d30c7e1a09930a0242733c32010583c343c
  | 7, 96 => 0x10130383f0081190014a8a400011203810bf0e0140a010e070087a092fc9a1c173d0380b
  | 7, 97 => 0x38814380413a640a4406005321906031724a0b071a404020041823071d4344361014480c
  | 7, 98 => 0x8703801060700a16020301c4902304182a0e0a8b0f5060100a2e0200016010202c9a05
  | 7, 99 => 0x207034b80902d864a0e2380a0c02188381c1a8304c200e06038010e014180c5c2e5ec1c
  | 7, 100 => 0x32af0380c63010380100810180c0e014480402b5c02010ea343212140b4007112090080c
  | 7, 101 => 0x299d329f2507116bd059351a3f008143c0c05ae570120e2fdee011d8040822060b00205
  | 7, 102 => 0x2804165660930b600009101c50060804e2a50004022a12060b6014c870020b0e0588ab9
  | 7, 103 => 0xe02c1899008240a8e028100a050e0203201028702a050c00454010e0701801028040205
  | 7, 104 => 0x6010940100890760506304088e1701418c20417438010601418393382ca87005870464a
  | 7, 105 => 0x2000241c020042a007c814f40502be03804008304e1c058000232058703804630148a0b
  | 7, 106 => 0xe0300c700630818000c824b60b063e8b60c062f452b80e238a02f5c92018040082d320b
  | 7, 107 => 0x481502000e01002040e070180c1002d865b028700a3f0e1291c0500804020c062401604
  | 7, 108 => 0x82d700147014000c2226408cc060312601120300a500d0100a010e26416060e02c1804
  | 7, 109 => 0x1909038050002c6201020c1f6051709052c20602c180b22014082706110021c022643445
  | 7, 110 => 0x60145e12472f00ab81008c0a2906048e200252357818008a80a0528030080b0e0049a04
  | 7, 111 => 0x671ecf41a00030e80c0e23408000282cea1c028140224020305c0c029c41005220700a8e
  | 7, 112 => 0x122e5740e1202598051207016041a8051c05470300a8e4c800501c6583038245cb141881
  | 7, 113 => 0xb1818b7060718a28120100204260300a287e004388e5c2fd76050088048cb098909a00
  | 7, 114 => 0x1f814329760078886800bf4ce350601594b93d16d820e04031840526315de0c5c2581600
  | 7, 115 => 0x8140098282e048005c924400c11a3802c15c004181a5d8a4180c0d2e80a0409090028d
  | 7, 116 => 0x4708c1cc40602418240280594550e2047e294cae4480c00810380562b3974050589c1604
  | 7, 117 => 0x3a94c160505880180400830f4b90d03184c37f2351a1c5c82c6a23022e002040c8105cc4
  | 7, 118 => 0x1a95c507f2b02c323f22804f4347f848180c692380824120040a014707018c202004169b
  | 7, 119 => 0x7004160b47004022e8007002010003000ce0282c182d1403818b8020111c2602204021a
  | 7, 120 => 0x3d0f0020c06060080b180d4160c028fc0cc20485c38990f0718a0b0e0116e1c5c831061c
  | 7, 121 => 0x122e80a04268200a0c0f2e0f4050e00449011201184810587074751423848c3028fd768e
  | 7, 122 => 0x60141e0c0b8b9ba450480432245e2e0181c4c80016050582d32010080488b807030381c
  | 7, 123 => 0x1301204040088c461c1c9fd842400804381c00b0c3834150701c0c3d02c1801058a04805
  | 7, 124 => 0x60381605120042499148699c044c05802cc00831421c5c83002c328238383f008904806
  | 7, 125 => 0x5b88d1c001501170c4058101224022f1028e1d0714605120680a0108814184c068204401
  | 7, 126 => 0x63070b61c5d0211c0c0209002010301022050e0c51c28058049a015cb2c7e4c0e2e4184d
  | 7, 127 => 0x818100224260100a0c060247620090140850028ec18010000448000088018d2120140a5b
  | 7, 128 => 0x20101604428044a1c060241005318a4181c02030e2b912090880900830080113804020b
  | 7, 129 => 0x87002040611412270b0057024020680a050e33c6831031d4168d6506c0204409e8181c
  | 7, 130 => 0x1b91018000ca381605008a802010089002bd02890180c1201408b902810021c0e2f08c1c
  | 7, 131 => 0xe01818090083002b80283132810e010381c0d89032230600488ab02b000a291031002c2
  | 7, 132 => 0x8a018001aa6438012213018cf060b910042689d9606028040a0106030381c18004ce05
  | 7, 133 => 0x67a04d001610181c0b24054389902030182463030001c1507170054c82c020e028701c20
  | 7, 134 => 0x2070e0290e090ba27120a5a41c058300b042623984180e09d84082b0703804028100801
  | 7, 135 => 0x5e0000a8d062e4ce0c0d0313204610803201091d598040e011900b020704e0007a64021c
  | 7, 136 => 0x2804181c5c0117004000711ccf0e2e0a0b80289078050e02d90060607016050082c6a29
  | 7, 137 => 0x9fc1605078317a274c80002232208c085b1dae4001902ae4440c0f1641c200202c1c04
  | 7, 138 => 0x28144612610144ca702068023c1c8698c0c062fc16092208002a4008151a010e8300005
  | 7, 139 => 0x28104e1c00830f61c3a890020c6180572240e0884860008900a04000040a351d91002b8
  | 7, 140 => 0x30864182a1509024004c814081c20031909960010a00c0e0d408c20b004181c009e81705
  | 7, 141 => 0xe070300605871720b029e802040d09046050602c0001060200a04008fc0a054ca380200
  | 7, 142 => 0x5820000502090485b0e048a01c032f0122002318160c5c264482a028ac08c305844c60c
  | 7, 143 => 0x203185070e0040b06220303ccf6582c30994c87170450630002013da04128e26a340a01
  | 7, 144 => 0x2330846240030c54c85ca34020c02318385b2d81002c3008301c0b5c8040c242600402c2
  | 7, 145 => 0x4af02204
  | 8, 0 => 0x12030020c0e03018ca06004181c0e090380506010180100814020c0e004021c063180805
  | 8, 1 => 0x202da41c12309020102b2178ca0589018010232c021c02a3932050e000382402004480c
  | 8, 2 => 0x123080824028300804062e838055c03186bd120700224062dd961c06015900c5c2e418b9
  | 8, 3 => 0x5c0900a050287038c000b10028e062f57e24120051a0414090180c4707018d25c0141805
  | 8, 4 => 0x5814380402090380c5d3098024060701801008040a010201002240e2399ebf12004180c
  | 8, 5 => 0x20918cc1028140a0c0e0040ab940830381c12030088d67004181c008040a0c02b041801
  | 8, 6 => 0x6090484d0281018990587184c5008303804029357205028304899120300824028701805
  | 8, 7 => 0x122e19c050281408bc0e00402c802014080547318480402a6448000601408c2628317004
  | 8, 8 => 0x12004020c0e09002ba020700824028140a24062dc38c20602d9c0c008300224020317204
  | 8, 9 => 0x120141804620300a0b00b0c18bf028100a240289008bc46890182402a640205123291c04
  | 8, 10 => 0x60900201693083824020900a8d0083196010607194240e00448c30601438cf65010381c
  | 8, 11 => 0x82d70040e03002010089038040202c48bd120300a0c0e348488e61014000c062e418cb
  | 8, 12 => 0x1230048011231838040e3098a2402870480126b01020c0607038244c8717004022f40801
  | 8, 13 => 0x2830380c008140ace0603002240e3218c0c060100a244082c0a0c120300a04120700228
  | 8, 14 => 0x470709a2405a657e8e5c80450b90287182bc120140a1c0e010488e02a640a0160ae01805
  | 8, 15 => 0x601180051223448040080572ca02814020400b18380c12015742400af038055f8916eb9
  | 8, 16 => 0xe01448c20633c0a0c0200418c80081196056580588040e2e83805008300a1c0e0116e0c
  | 8, 17 => 0x89018b8120919e1c0e2f4380502810180400805880006030481c008700824020911ad2
  | 8, 18 => 0x200584c502b0c024d0201048054c8140ac01202c18c306030480b028900a045b8301804
  | 8, 19 => 0x2830482467010021c0e3480824123100a1c060140205028700a240080402240e0144801
  | 8, 20 => 0x6090481c02814180412090160c0e011720164030020c00b3c480106004081c1201438c1
  | 8, 21 => 0x8319401023191cb80e0703801022f5020c00870480564014480506004180c6181008b8
  | 8, 22 => 0x4c870501c008917e24028900a0c6907018c2022380acb008918c051207018015f8910204
  | 8, 23 => 0xb0c02245e014481c5c831968112090028e5c00418995e090020c5e804180c608911c01
  | 8, 24 => 0x12031320c00810080b058111aba122f0480c1207018045b8900a050230174245c8916e01
  | 8, 25 => 0x6781408040e0300ac40081438cf4c87184c5028904801008040a0c0e314088d2689170c4
  | 8, 26 => 0xe00418240601448050281172ce060303804023098a0c0e090084d0282c180c028158299
  | 8, 27 => 0x338380506004182400030080c022040a01008040a24
  | 9, 0 => 0x4824120904824
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 5 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 6 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 8 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 68 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 68 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1459 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1456 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1459 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432))) (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split z6_496 (range_split z6_512 z6_528)))) (range_split (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split z6_592 (range_split z6_608 z6_624))) (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split z6_688 (range_split z6_704 z6_720)))))) (range_split (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800))) (range_split (range_split z6_816 (range_split z6_832 z6_848)) (range_split z6_864 (range_split z6_880 z6_896)))) (range_split (range_split (range_split z6_912 (range_split z6_928 z6_944)) (range_split z6_960 (range_split z6_976 z6_992))) (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split z6_1056 (range_split z6_1072 z6_1088))))) (range_split (range_split (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 (range_split z6_1200 z6_1216)) (range_split z6_1232 (range_split z6_1248 z6_1264)))) (range_split (range_split (range_split z6_1280 (range_split z6_1296 z6_1312)) (range_split z6_1328 (range_split z6_1344 z6_1360))) (range_split (range_split z6_1376 (range_split z6_1392 z6_1408)) (range_split z6_1424 (range_split z6_1440 z6_1456)))))))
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
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2822 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 2816 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2822 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688)))))) (range_split (range_split (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864)))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split z7_1008 (range_split z7_1024 z7_1040))))) (range_split (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216)))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 (range_split z7_1280 z7_1296))) (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split z7_1360 (range_split z7_1376 z7_1392))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 (range_split z7_1456 z7_1472))) (range_split (range_split z7_1488 (range_split z7_1504 z7_1520)) (range_split z7_1536 (range_split z7_1552 z7_1568)))) (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648))) (range_split (range_split z7_1664 (range_split z7_1680 z7_1696)) (range_split z7_1712 (range_split z7_1728 z7_1744))))) (range_split (range_split (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 (range_split z7_1808 z7_1824))) (range_split (range_split z7_1840 (range_split z7_1856 z7_1872)) (range_split z7_1888 (range_split z7_1904 z7_1920)))) (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 (range_split z7_1984 z7_2000))) (range_split (range_split z7_2016 (range_split z7_2032 z7_2048)) (range_split z7_2064 (range_split z7_2080 z7_2096)))))) (range_split (range_split (range_split (range_split (range_split z7_2112 z7_2128) (range_split z7_2144 (range_split z7_2160 z7_2176))) (range_split (range_split z7_2192 (range_split z7_2208 z7_2224)) (range_split z7_2240 (range_split z7_2256 z7_2272)))) (range_split (range_split (range_split z7_2288 z7_2304) (range_split z7_2320 (range_split z7_2336 z7_2352))) (range_split (range_split z7_2368 (range_split z7_2384 z7_2400)) (range_split z7_2416 (range_split z7_2432 z7_2448))))) (range_split (range_split (range_split (range_split z7_2464 z7_2480) (range_split z7_2496 (range_split z7_2512 z7_2528))) (range_split (range_split z7_2544 (range_split z7_2560 z7_2576)) (range_split z7_2592 (range_split z7_2608 z7_2624)))) (range_split (range_split (range_split z7_2640 (range_split z7_2656 z7_2672)) (range_split z7_2688 (range_split z7_2704 z7_2720))) (range_split (range_split z7_2736 (range_split z7_2752 z7_2768)) (range_split z7_2784 (range_split z7_2800 z7_2816))))))))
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
private theorem z8_704 : ∀ i, 704 ≤ i → i < 713 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 704 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 713 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336))))) (range_split (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416))) (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512)))) (range_split (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split z8_576 (range_split z8_592 z8_608))) (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 38 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 38 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (2450521150111534280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [5, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 13]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129201__k11_aux

theorem PEqualNP.Outside.V_meta_129201__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450521150111534280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2450521150111534280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129201__k11_aux.upper, PEqualNP.Outside.V_meta_129201__k11_aux.lower⟩
