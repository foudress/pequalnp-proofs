import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101314__k11_aux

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
def goal_124 : Nat := 0xffff0000f0000000f000000000000000ffff0000f0000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffaa00f0000000f000000000000000ffffaa00f0000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc000f000c000f000000000000000ffffc000f000c000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffea00f000c000f000000000000000ffffea00f000c000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (44, 60), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (76, 92), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 112), (100, 116), (104, 120), (108, 124)]
def r1sG : List Nat := [28, 28, 44, 48, 52, 52, 56, 56, 76, 80, 84, 84, 88, 88, 96, 100, 104, 108]
def r2sG : List Nat := [60, 92, 60, 112, 60, 116, 60, 120, 92, 112, 92, 116, 92, 120, 112, 116, 120, 124]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [92582790839408]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb50c7429
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22002200220022002200220022002201010101010101010101010101010101088888888000000008888888800000004444000044440000444400004444000200020002000200020002000200020011111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0xcc71e8d37f03f03efb8041fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd75e9d77fabf7ffff8555fffaa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 60), (28, 92), (29, 61), (29, 93), (41, 105), (44, 60), (45, 61), (45, 109), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (73, 105), (76, 92), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 112), (97, 105), (97, 113), (100, 116), (101, 109), (101, 117), (104, 105), (104, 120), (108, 109), (108, 124)]
def r1sG : List Nat := [28, 28, 29, 29, 41, 44, 45, 45, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 73, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 97, 97, 100, 101, 101, 104, 104, 108, 108]
def r2sG : List Nat := [60, 92, 61, 93, 105, 60, 61, 109, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 105, 92, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 112, 105, 113, 116, 109, 117, 105, 120, 109, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [97982049185884, 111417045376112, 58400102445116, 58469091209276, 92582807682416, 111244841087081, 62798216065084, 49603876052028, 111279069543536, 58400371732540, 84788650799196, 49604278710332, 92587102583920, 93584743821404]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 54
  | 6 => 116
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x44825a47
  | 4, 0 => 0xa41df07e7518543e52dc397e44fb0f813e960c1010beaae9
  | 5, 0 => 0xefbe809bee37f117e65490dadf15f638d74b73fbc7c7f57ec024fd49be3b2638b402c0c8adafd494a496a5b88fcf7b0c8e46b6e78daf92f38a7a82cd81e3472a807e8897803e7b647b85cbc874f11e63705a41206f9f48466ea811cc654fd5f663e1dec662bf36f6613c96cc5aef761e5851d2e654199e1450700b214a71794d46e939d6463d8d4845df6d233e149f2836a50bc232f0c6b330071f522fe99b6728cb8c88228947ea1c32fd6a1a6bc49b17ff519015a8b189129e54f40cb1f48f0bc63bec0aa35eef09abec4c0668e7f80376ca1c00f8557f
  | 6, 0 => 0x731587a77151dd38706a28d46f59a2026ea831c66e8678806accefa6683d6be9668cf683663b838f6478d9876307640c62fb93fc62bf36f65b719aa558082a4957f7917056afb06e5323d706500a0f0c4f975d444c99fa3e488d192b470e2b1245c5aa0345881f9e44bcb20b4406d36a43459c033fe498da3e8d54623e73a5743b42634e34ca3c1f345f24ad331e630c3178ef1d2c07dfb32bfbe4872a0e0a4f2964535429605de028894ab427d1060b23d79c1322abcf352253daa82187f9741fd7840e1ec28b351b4021d01a3d0cf517f7c4d0171a6844159f1e9e102099030c33af110a89ffb009a8cf5e062260c704b6b3e704958a0f03ba8b1f00cc62f9
  | 6, 1 => 0xfa0dd59ef391662be9b1ff7ee9a5ec47e637040ae269e89ce1fafc93e15f7ebedd22299edad52ea2d8bc3bfed7d784a2d61221bdd09bba6ccfc91526cc8fa5d9c911c115c7d0af62c57e3c9cc54e5d6bbf0550d4bdc46414bc8bd3f4b786a194b77b577db5cae217b402c0c8ab927ca7ab643628a8e289bea5d9237fa426f42b9d952cbd9aceb85598534141974c202691a37d28912822ac904020af8b634550864b330985f13fbb81a304687d9d939f7d9a8d127d33b5df7a9f80fe79d3d58178a78b3974b4c9717451403e73bf584e
  | 7, 0 => 0xfe062aa8f2c48082e15f7ebed61221bdcfc91526cdd223a0cccb0285c3e03a50bdf27411b31c75feab927ca7a3933c6a90b8d5e98b6345508b1f343282fe925773bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d328aca9e3012a4f72b929a811a9e14f319fc30e9159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc030300000303000003030000030300000cccc8800cccc880000000000000000033330000333300003333000033330000c000c000c000c000c000c000c000c0033332200000000003333220000000000c0000000c0000000c0000000c00000033333333333333330000000000000000
  | 0, 1 => 0xcccc8800cccc8800cccc8800cccc88033002200330022003300000033000000cccc0000cccc000000000000000000033330000000000003333000000000000cccc8888cccc000000000000000000033000000330000003300000033000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333000000003333333300000000
  | 0, 2 => 0xcccccc0000000000cccccc00000000033002200330022003300220033002200c0c08080c0c08080c0c08080c0c080833332222000000003333222200000000c000cc00c000cc00c000cc00c000cc022222222222222222222222222222222880088008800880088008800880088003330333033303330333033303330333
  | 0, 3 => 0x4444cccccccc00004444cccccccf3333300333333000000000000000000cccccccc00000000000000000000000330033003300330033000000330000008800880088008800000000000000000030303030303030303030303030303030000cccc0000cccc0000cccc0000cccf3333333333300000000000000000000
  | 0, 4 => 0xcccccccc00000000cc00cc000000000303030303030303030303030000000000000000000000000cccccccccccccccf3003300000000003300330000000000cc00cc00cc00cc0000000000000000033003300300030003000300030003000c8008800c8008800c8008800c80088033332222333322220000000000000000
  | 0, 5 => 0xc0c0c0c000000000c0c0c0c0000000033333333303030300000000000000000888888008888880088888800888888022202220222022202220222022202220cc00cc00cc00cc00cc00cc0000000000033113300331133003311330033113300cc00cc00cc00cc00cc00cc00cc00ce2222222222222220000000000000000
  | 0, 6 => 0xccccccccc0c0c0c0ccccccccc0c0c0c11111111000000001111111100000000c0008000c0008000c0008000c00080033332222333300003333222233330000cccc0000c0c00000c0c00000c0c000033330000330000003333000033000000cccc0000cccc0000cccc0000000000000000000333333330000000033333333
  | 0, 7 => 0x888888880000000088888888000000011111111111111111111111111111111c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cf33322223333222233332222333322228888888888888888cccccccccccccccf333222233332222333300003333000088888888cccccccc88888888cccccccf0303030303000003030303030300000
  | 0, 8 => 0xc8c88888c8c88888c8c88888c8c888891001100110011001100110011001100ccccc0c0ccccc0c0ccccc0c0ccccc0c33303330333033303330333033303330cccccccccccccccccccccccc000000022332233223322332233223322332233cc00cc00c000c000cc00cc00c000c0033333333333333333300330033003300
  | 0, 9 => 0xc0c0c000c0c0c000c0c0c000c0c0c0033332222333322222222222222222222cccccccccccc0000cccccccccccc00033330000303000003333000030300000c800c800c800c800c800c800c800c80302030203020302030203020302030200c000c000c000c000c000c000c000c030303333303033333030333330303333
  | 0, 10 => 0x88880000888800008888000088883033333030333330303333303033333ccccccccc0c0c0c0c0c0c0c0c0c0c0c03030000030300000303000003030000cccccc00cccccc00cccccc00cccccc030303030303030303000300030003000000044440000444400004444000044473222222332222223322222233222222
  | 0, 11 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3333333222222223333333322222222c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3333333330033003333333333003300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x103c0804103848d4181c48b404284804101c305404101804
  | 5, 0, 0 => 0x20216128140040e24f805002050924794404064401d60020e0924354008080c01b500502070c0140082648c8050020216340140140e24c805003038924614017080c900500202162a014014081c180500202132401400808448005
  | 5, 0, 1 => 0x2021606014025101019150020207348140080858480500203861aa14008081caa050011389248d40040e9891d500202210c0140251010b09508904923a8d8002081c48050020222240140080804880500207870c01400808844805
  | 5, 0, 2 => 0x181c4923a3580040e2582050020207128140040ebc92e5002078a120140080644c80500202035a01400808384805002020358014004562491d5002020954014008085830050020209528140082c24c805002078406014008081c48b5
  | 5, 0, 3 => 0x202166a014034181c480500203b3240140324824900500c438924754014081c4a05
  | 6, 0, 0 => 0xf020712c0030008303897e018008081c4925cc01288081c4be6081d2092400eb801011e9252018008781038900c0040406480236002020734014300762020712018008741038900c0020712e580060020207704803006e103af24018008081c4b600c004310e249006
  | 6, 0, 1 => 0x2021234a403001010e09240180088a1c31200c0043c081c3006002024406480300861038924758008082612900c004040e2491e600f0a040e240300081d38924018008081c49230c0043c0e24c806002020952014300101208924018008090049246c0043c081c1806
  | 6, 0, 2 => 0x203c824640300113038924018008081c91000c004040e19f00600202077a480300101258924018008081e51200c004040e4a480600202079048030010103c7120180080e25f1900c01288081c4a860020207131803001010b0924018008082849100c004040e0df006
  | 6, 0, 3 => 0x9440412494b0010c838924018404482490046e004040f3c9006002020713380300101c49900a18008081ca9200c004040e0c02860010389600143009a3038924018008081c4c200c004040f1c3006002020722680300002021612014025101039234c20207124401d7
  | 6, 0, 4 => 0x21e042c240300101038924818008081c09200c004041249480610103862400eb80101c91a32018008181c31200c00008080c880500202074c48030010103d22401800808248a900c004040e180286002020713440308081c1920075c008094038900c004040e48d006
  | 6, 0, 5 => 0x20207064403004a2038924658008781039500c00414081c480600944040e0c93004a1038924c18000101038940a01288081c4926002022b124803001010312520180081e1038900c004040e5848060020492526403004a2020712458008a61019200c0040406494806
  | 6, 0, 6 => 0x202072558030010103be340180080e0c91900c004040e1890060021e0412a4030010103d52401820c0e249003ae004040e4aa006002038924640300101038622018008081c19200c004531424900600944040e189300101048322018008781039a00c004071244c806
  | 6, 0, 7 => 0x202097ca40300101c312320180080e24cd700c20607124800d7
  | 7, 0, 0 => 0x6e2020712480388081c4920075c404881c49200e202071248c80710103895e480380101038900a1a188081c49200f684040e249007101038924006b8010103897c0184040e9049200e202071218900710103d912480388081c4832401c008781038900d604040e249007
  | 7, 0, 1 => 0x10f0207124803801010386240180080e2491900c004040e0c9006114c20712480388081c4925201c008081c49200c202071248d0070020207124403004a2020712498445081c49200e2020714249007002020924a40308081c4926001e688081c49200e004040e48d006
  | 7, 0, 2 => 0x2025b0e249007
  | 8, 0, 0 => 0x4040e249006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03c0ff03fc000f003c0f003ffd0000000ffc3ff0fc0000e003bc000003ffd00000000003ffffffc0000
  | 0, 1 => 0x3ffdfff7c00f037c00f003ff000000000003ff000dbff00000000f003c00fce03ce0f3bfff0003fff0
  | 0, 2 => 0xf00000fffc000f037c0df0c03cc0f33c360003ffd0f0000f003fc36ccb732dc00300dc0370ffffc7ff10
  | 0, 3 => 0xf27fff000bfc0fffc0000ffc00000003c0f03fc00f00300d00000c7f0c7c310ffc00f003c3ffffc00000
  | 0, 4 => 0xffc000f03c3380f383ce0000000fffffc00003c0f0f03c0f00003c0003800ef00300dc037c36fff40000
  | 0, 5 => 0xce00000f383ff0f38000000332dccb7030cc3730dcf03c0ff03c3ff0fc83f200fc3f00fc0036ccb40000
  | 0, 6 => 0xffc3cefffffc90000cd2000000c0033c36ffc3ffdf0003c00f03c00f003ff0f003ff0ffc0000fffc000f
  | 0, 7 => 0xd8000ccb43c93348cd23cfc3fe0ffbc36fff7ffdf0db32dffffc36fff7ff0f0dbfffccb7f380f003cef
  | 0, 8 => 0xdb3edcfb7fc03008c023ce3ffefffbff8ff3ffcfffffffffffc03fcff73fdcf0000ef03ffffffffc0ff
  | 0, 9 => 0xc003ce0f3bc36fff732dcfffff0ffffc000f03ff0fc0300fc03ff300c3830ef303c01f0043ff0f3c3cff
  | 0, 10 => 0xd800d00343fff0ffc3f0ffc3ce0f3bc00f0c3c300f03ffffffff380f3800eff240020008036fcb7f2df
  | 0, 11 => 0xfdbf2ffcbffffccb7fffccfb3efcfbfffff03fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4bd4ff53fe285f197c6fffffffaae6aadffdbff6fc4154e553bfffaae7fff5801546551bffffffeab9a
  | 0, 1 => 0xfffffffffffd2f53fd4ffab7ff6aac2aadaac3ff65ffffffaae6a80f51bd46fce17ce5f3bfffaae7fff5
  | 0, 2 => 0xffeab9fffd7d2f53fd4ffce17ce5f3bfffaae7fff5d4954f553fd76ccb732dc54b10dc4370efaac6ab10
  | 0, 3 => 0x15460002bfffffeab9affeab9aae43d2f53fd4ff54b10d80260c7a0c6831054800900243fffffeab9a
  | 0, 4 => 0xffeab9fffd7385f397cef00000055197d2a027d4f5f4bd4fa026bd2f53fd4ffd4b54fd53fffffffeab9a
  | 0, 5 => 0xce02885f397fffffeab9a5db32dccb7172cc3730dcf4bd4ff53fc2d0ac02b000b42b00ac0176ccb62298
  | 0, 6 => 0xffffffffffe892240cd21c4154e553bfffffffffffab7ff6ffdbeadffdbff6fab7ff6ffdbc005518000a
  | 0, 7 => 0x5da229ccb52893348cd23cf57fe5ffbfffffffffff5db32dddbf7ffffffffff5db76fccb7b385f397cef
  | 0, 8 => 0xdfb7efdfbfe803108c423ef7ffefffbffaff3ffcffffffffffffd7fcef73bdcf4bd4ff53ffffffffffff
  | 0, 9 => 0xce17ce5f3bfffffffbbdeffffffffffeadffdbff6fd4b54fd53ff305d3974ef30a801a00437a5f3d7cff
  | 0, 10 => 0x54800900241d7a0e68390ffffffffffc85a0c28300fffffffffff385f397cef00000000003f6fdbff6ff
  | 0, 11 => 0xfdbf6ffdbffffeef7fffddfb7efdfbffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 92 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 92 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 92 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 92 then wireAt i else 0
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
  | 5 => 4
  | 6 => 21
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf66197a4e91a31b2db9cdaaa7d9d939f
  | 6, 0 => 0xf11d51c2d7801811c3e03a50c3c59946bff9652cb71e4c67b31c75feabdaa92196a7afdc954d41445c5491135ac2f5834feaa6fa46e10234328aca9e2034d4b71c61309212a98a23111bbd09083565f40656eec8
  | 7, 0 => 0xd19c27b99041d7e287b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8020100402008040100
  | 6, 0 => 0x200800000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 116 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 116 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (28, 60), (28, 92), (30, 62), (30, 94), (44, 60), (46, 62), (46, 110), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (70, 78), (74, 78), (76, 78), (76, 92), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 112), (98, 114), (100, 116), (102, 110), (102, 118), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 28, 28, 30, 30, 44, 46, 46, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 70, 74, 76, 76, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 98, 100, 102, 102, 104, 106, 106, 108, 108]
def r2sG : List Nat := [78, 60, 92, 62, 94, 60, 62, 110, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 78, 78, 78, 92, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 112, 114, 116, 110, 118, 120, 110, 122, 110, 124]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [94790437583984, 59572912812092, 63902038519868, 118876881697884, 92582822432368, 94687758938190]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 10
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe766fc34dee51871
  | 4, 0 => 0x8561f4ea63478ee33c64e19a0ea05dcd061e7a0a
  | 5, 0 => 0xf402dd65ea09aee9da5fda50c4b90b47ac9b56839a1faa0e8a80f07c7a2ebd1f639e433322c98885
  | 6, 0 => 0xf1c05751ef1d8f74c9dcc0d1bfe287be77c76deb4900c2cb3f07944f01993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555554000000015555555400000002aaa80002aaa80002aaa80002aaa800050005000500050005000500050005000aaaa8888aaaa8888000000000000000155540000000000015554000000000002800200028002000280020002800200055555555555555550000000000000000
  | 0, 1 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0001555400015554000155540001555680028002800280000000000000000004444444444444444444444444444444400000000aaaaaaaa00000000aaaaaaab55551111555511115555111155551112a8022002a8022002a8022002a80220055005500550055005500550055005500
  | 0, 2 => 0x282828282828282828282828282828280000000000000005555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x441988203
  | 4, 0, 0 => 0x508804124e04120e34314834314204
  | 5, 0, 0 => 0x40c5231405111805028483814062b1e0501945201406231c05018a93814c52300d6018a838d405231605
  | 6, 0, 0 => 0x315046018c83b1c063150c8818062918052a0ec581a062a0ec6289076018ca2a0e06
  | 7, 0, 0 => 0xc541d806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 34
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc703cd0f3ffff0003ffe0003ff0ffc7b00003000ff36bff300000000003ff000000000037ffffffc0000
  | 0, 1 => 0x3ffff3ffc03ff003c00e1c0000c00000dacc8f32d9003fff0007cdaffcfffdf303c02f037fe0f03bc0ff
  | 0, 2 => 0x38fc32f0c00000003ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd717cf5f3ffffaac3ffeaadfff8ffdfb48553d54ffffffffaae56b7aac3ff6ad2154f553fffffffeab95
  | 0, 1 => 0x2deab0aac0148001c0081d2154f00255dacc9f32d900154f00057fffffffffffa3d4ff53ffe8f53fd4ff
  | 0, 2 => 0x28e830a0c00000001546a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x7e76b2636c43d8354d7534e82ef31284
  | 6, 0 => 0xd37497c9a2731a4e83f0f7ea14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8020100402008004100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (41, 105), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (70, 78), (71, 79), (73, 105), (74, 78), (75, 79), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (77, 109), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 112), (97, 105), (97, 113), (98, 114), (99, 107), (99, 115), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (104, 105), (104, 120), (106, 107), (106, 110), (106, 122), (108, 109), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 15, 28, 28, 29, 29, 30, 30, 31, 31, 41, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 70, 71, 73, 74, 75, 75, 76, 76, 77, 77, 77, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 99, 99, 100, 101, 101, 102, 102, 103, 103, 104, 104, 106, 106, 106, 108, 108, 108]
def r2sG : List Nat := [78, 79, 60, 92, 61, 93, 62, 94, 63, 95, 105, 107, 60, 61, 109, 62, 110, 63, 111, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 78, 79, 105, 78, 79, 107, 78, 92, 79, 93, 109, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 112, 105, 113, 114, 107, 115, 116, 109, 117, 110, 118, 111, 119, 105, 120, 107, 110, 122, 109, 110, 124]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [65005862809660, 113486716288112, 95791582442062, 85037790687324, 65074833027132, 100257946811497, 100189698866254, 112520851188080, 113642004443241, 84796332981340, 95894260956272, 60676736184380, 59503941742908, 113504027439209, 100189695930460, 111417045376112, 112382906820976, 51811489242172, 95860301787214, 98101872184944, 58400137432636, 65006113550396, 116940373318768, 60608016707644, 99205679889776, 94687775781198, 109243792186480, 59572931881276, 65108942868028, 60607815381052, 60607582260796, 95895033564784, 111279100284528, 100309487336560, 118985212194876, 58469125344828, 100189698866268]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 3
  | 4 => 9
  | 5 => 107
  | 6 => 838
  | 7 => 2017
  | 8 => 831
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc9cc5ecfbb28c9b21634ffcb
  | 4, 0 => 0xeb2d19eedebc53cfd71dd3fd797753e64ba80ae02fe7f4a42d1f14012b24f4cb06173888
  | 5, 0 => 0x9edecd6e9e6f619e9dc756539c0a1901994a8ed0969679b69374ea44932a48bf93012de1924f7055904c81438bcc5ee7896be5c3893557608832569784f34faa83fd5d5381e9b1377fee0c497d019d677c96897479b114dd780d82d7739e1c5e6ed352cc6bd547a16a33f6e669a976d8682c2458666366d465539ae8650f2a946285cc6f620484ca617036d15d4e9c185bdba13258f7a6fe52d863724e6e4ed34a097dbf44d7e9a443320be441ac0dac415edad9361b88c435039df9347094f233d4837132ad93bb3263963131b46b2731b2673d2ece6d0925a4af35244514de199a359d16e70651108b27820e68e2060bcae367098037da07ad2e4f0604fa73
  | 5, 1 => 0xfe7528fffe65e338fe19aa8dfc9e3b22fa03cf46f835b25af7a490eaf6e03094f6a9a916f4d8bb1df3f55d66f361babaef9b21b8ed3d232cebb669d4eb1db476eaa4e732e8abcdd5e7c0ecfee0d9c856deb64556dd3794d3dc6eef2dd976d8d4d820b237d1fb51e4cc0e026fc96bb22ec643a3a8c5b8a4cbc5365b6bb77b4700b76c3c13b5dd55e8b3660305b2e75c7cb2486ea9ac496d78a9b73d14a990044da5e3b01ca110b3eea0ad7b4e
  | 6, 0 => 0x147bbd53145a21041453e0d413fd840713863b64137f6384136587f3133958aa12b3e27b12b26ad5126b207011e8a73311cc76e711bf8c551119b184105ae1af10459ded0fc615a70fa9a8ee0f87263c0f5f37010f4c60460e492eef0e228d240dfdc9e40dfbb8d40cf95e9b0b4a00f00b0690ba0a85b7b10a380ef109d5873b09b6c20209058dca08d0ddea089b8bd80783f89c0750ceff06ba9d90064141de062a8c4005f6bbac05bbe44105695ead05459692054043cf04fdce1104dc939904a7472e0484bae50457dc0b0453b61d0425aabe033fbd94030f926402bbbbc702941f4d025aaae9020acc9701e5ae7c01c6b552012dd40000c13622008059e5
  | 6, 1 => 0x2678fe5e25ed5917259ff8f22554cb7b255462ca24f8a97224f295d524cdd3102495a00a2459e5f92445b864242bc83323dca287239069dc23589b25230f210d22dfb6ad227cdd782264c6df21efb0e7216d0fbe213c20d720d58dc520c37624207173c1207120d22001e4a01f7ddd4b1f655a1f1f1dea851ea646cd1ea2d1041e798f1f1db701da1db26d451d7b666a1d59d9521d3fca581cff89621cef8e571ce9c0ba1c0b02c71bf8658f1bae58ca1b6400ec1ae8091f1ac877751a562b2918fe1a48186b6d16184ab14017f6bf5a17f1b276175fd78d17213bd3168b0583162200eb15e3fc8815dcdad6158aea671511e10714f2e7dd14d7b55c1486977c
  | 6, 2 => 0x37e1ea7f37d2952f37ccc28937b2460c37aecd14377a83083701c37136ca262336b399b9367d8b8736593525361414ea3611b66a35935608351a2db434e3dcaf34024ad933a4888733911ca5335b830f33354f043313d60732de056a32cd53bd32af5bd432ad93bb32a8b319322e71ef31accc2f31299c0630ba5a9130a996da3099fb2a307309c33070e04c2e8298612e24283a2e108af82dfdb43d2db092bb2d5ef7e62d57218b2d23ed9e2c9b5c252c81572b2c722a542c14dabd2bb455822b0c039e2ad1f9802a9cccb22a79049729c851fd29a04cfe298dfb4428d1534b289479ce28351231282603a928025a0b27f0c3462771a871274de05626919232
  | 6, 3 => 0x4eb692d24e9094d44e8d77f44e57642b4c9785b74c1573b74bc0970f4bb5eec24b6e659b4b3c41384afec7ba4a722e714a219f004a097dbf49f74f8049b5ba81491a439a48a0c92e487d011348761d8b46f5b4104606c09b458cfc77441ee503440f73d744073ca943ebabbc4331026e432493004292ffc0419817ec411f5d9740a38dfa40a0566c406b17813fc4d69e3f8ded173f89a7663f5e84a43ece97853e96ee653e5d51e53e18fce23e11dcd53dd9ec3d3d63938e3d59a9933ce114f33cb17ee43ca3435b3c637e093c14537a3bf11e4f3b8b1ec73ab1e9f33a7f17023a169e963a07901039f0d07a39d3a6b03979cb6c38caf9ba386e5ce637ea9a4a
  | 6, 4 => 0x637507aa6368470f6310d45162ed0c36625d20d16219c96a6178483161701468614196c160935df0607263b35fca10c35fbcea9a5f7eae535f6c19bc5f20eae75e9937f15dda439a5d31513a5ccc7ca65bd57d685b7996585a7f16b65a32e5145a0d639959c9893a59afb42359a5c11f597d508f594311d45912eafc591270ca5911bc7c5835374858150d4357d8c64657966314577ceab6572b2a7656b9523d55f978d355f7757a557cd8c55573283e5473df605456d5915421d35f53de97fc53b5d43d5344a9ed533260745318de44530836ec52ae7b5851748f085126daa9511aa85550f3694950c963c7508c0160504e26044f4b97374f2fe88a4f2c73cc
  | 6, 5 => 0x79cd74b178539555784c4c497845aabd777f0b29777b7202777144407748296276e68b3f75f94b5b75e2df4975acf21375ab413a75a916b5758e960b75349c29752128087504097274f37432742f804573187e0b7308298872a6bb4f729a8b3d728d3149724e7471714cac3770f87a4770b43eed70931e0b708625457013aba37009635a6ff76e716f6609b36f1395bd6d2a077e6d1752666cfcd7956c7441bd6adde75e6ace7dd16abd086c69e81bbd69a36d2a6987be996986089d68f9e9a568a8cb3368a7cee6686a4b6e6812a77f67bd7f8a66de7c4c6661aa9f661f824865eeb88d65b0510f655d0c4e64642ada6425a81963fabf3163cc861c63937f76
  | 6, 6 => 0x8cd22a018c4d49af8c3c3bf38c289b3f8c03d5198a9ae1d28a59df1489bfe84e89b9a845896e5c638956d8cc891c37a2890e09fe88b5194f87dc5ec087c2b5428770d2e9876a81638756b368871eb62d85c92c2a85c0e7b485b60a38858214c68531ec9b851a73008491c3b8845d9c6c836b2d9e83669dba835c6bb1833350d382dced808246d528823924008237481381c7f25c810ae0e48104405780abe4928082a38680511482803246518009a67d7fc6f6717f1f557d7f15b48f7edd2d267ea27e177e6e664d7e6629c17e6467b87e497ac17ce0433d7ccd322c7c27438e7be791757ba544237b8e5ec57aa696437a7fede97a392a687a1867147a11cc44
  | 6, 7 => 0xa03b9f6ea038174ba0117b579f8dd2c19f8617be9f33f77d9f06af359e95b1e69d5dc9f79d3a01dc9d25c26a9c6612699bac10fa9b800e539aa42b479a0784c19939140b991f833098ce021898c57d1398ae475198aa92bf987f83bc97d14eba9723d49f9700e681965048c596305f20960ce59f96048d1095f7e16b95d9fe4295ba8e2395932e60955784c49545c494953b0fd9950322e794aa9f5294193d6893f2853093b109d4936abecc92f328fc927aa5159222713691cf06cb91968da9910c389590f9bbb490952a709077ff1f906ec040904a4e398fd98b048fd583a48fc7cf128f3829738df247078de81edf8d1811298d0997eb8cf978fa8cdb9e19
  | 6, 8 => 0xb4c9ec92b4b715d7b45b4d00b431688cb430dc2ab37294efb36cc8c7b337a64fb31a9de2b2119820b1f6bee9b169cf96b14341cfb0ceb3ccb0a648deb0704765b069b989afbe915faf6be562aec237eeaea0480bae39ff0eae2cfa87ae1699a7ad743b45ad101839aced36a1aca7f892ac8d87b4ac5a2291ac2916e7ab7ed8a2ab053593aab9d2a0aa576c49aa11fcbfaa0902ada9d352cba9b7f14aa964d6dba92efbeba89735e2a803d58ba7ea53b9a7b8bd8ba7758228a76841eaa72cd026a6f66c21a6e6e3e9a693e75ba58fd4dfa56705e8a4eca9a9a48c99efa4416bbaa2f5bfbea2b3650ba27f05a0a27b76baa217f1b1a1bdea7ca171b1d1a106065c
  | 6, 9 => 0xc738eda3c73863a9c6f4f36dc6e7d77ec6d2baefc6aee0b0c66c783ec62a5cc8c571e7c3c520c3d7c4f17e39c4b985c3c49f83b3c3f61aa0c36a31edc33e15a2c33dede6c27e78b9c26684d5c259306fc18e893ec18e6182c16869dfc11ed75ac0e173cec0a7fe97c0635f55c00b2be9c0062f81bff358c6bf96a4f5bf778c79bf6d8a17bf2e0c2ebf2610d7bee1cd56be57dd98bdf8c20abdec0c72bdc05793bdbdd455bd948191bcdb2bafbbdb2620bb9ec7a7bb176660ba017312b9fbcf51b96108cfb946b902b9297969b891c247b877ed30b86dfa2cb868a769b83ef91db73efa59b72a41e6b6e106bab6c3b677b680695bb639a984b62983fbb5c34092
  | 6, 10 => 0xdc19fe4cdbf91601dbcbd794dbaf29badb656d4bdb5e2894db3af019dac790c0d9a1056ed88e0cb0d8701b03d76038f9d755e02bd7478246d5e3165cd5ddbf54d5ce323fd5a8caf8d53a691fd50c726bd403d7b1d3144097d2ebfd07d2b5387cd26ab654d20f20fbd1ef4e40d1d15d5bd1556a56d12d4ba0d10beb48d0f13856d0c9ad15d0578a59d0236fbbcfe5a7bccfd3d734cf9c6c73cf904ac1cf8ef8eccf71a7dfcf672fe3cf190bdfced40757ce2c89c7cdc0b020cda9f147cd7e540fcd7381e0cd60ab25cd18f7deccefdd00cc307adacbc1d730cab14746ca8f87acca7cb0f1ca2017aec9f52c19c9a8fbc6c94be7dec9439cb4c7cd16c0c7ac9cd5
  | 6, 11 => 0xea864c5dea8212b6ea47e70bea3e91b6e86049dbe83b0c22e82810efe824142ae7d1f96be7c2af07e7ac0757e793041ee74f12ace704dad0e68a1328e65df0cce62a4ff5e582e842e55d4664e55accb7e5408967e51ba887e508611de4bbe483e4975937e426bdc4e403a6d2e3f98f72e3d217cee392bed3e37c6ecfe3333bf7e3157cc8e3007142e2c38a2ce2bd823fe29fc211e21d60fae17f090be13b87ffe11c4e58e1194f81e106d764e0a272b6e05d2cebe04287ace00fae0fdff6dc35dff69881dfce5c8adfcd7da3df58fd85df4548b4deca5c6dde2fdf76de2c2ce8de15e203ddec45d7dd6d284fdd5f1ebfdd5a5194dd3c4a50dc21397ddc1bd68c
  | 6, 12 => 0xfede525cfec0b471fe409320fdf194acfdd95365fd2d8d62fd009d72fc4fae42fbbe1c20facd380efaa8fde2fa043e2cf9d6287af9cca946f9c18b22f9871a24f94cd436f93ca908f92afc55f9259fe7f9009b8bf8510499f744a425f7313fc6f6b22716f63c7341f5d78a13f560cce8f52af09ff490ecd5f48ff787f45b676df3e6424bf3ac7318f39412edf36fde00f35cf643f3284a41f25eb04cf231b960f1ca006ef1afe064f185ecf7f184c1bef1628940f10ab238f0f9d369f0f62d85f0d21ef2efbd3f3fef9b21b8ef73d456ee997e15ee8e3fabee64d3e3ee3e668fee39ddceed679388ec45317dec41a986ebb02745eb0d498eeaec39f0eace9d9f
  | 6, 13 => 0xffcf5291ffb3482effadbfc1ff68ba9eff1d9768feec28d9
  | 7, 0 => 0x898c72f0891d3ec08809e49084aa35d0827c1c508188a6807df2d3d07c812d807b3f6a5079c6dbe07986884076ca8b50752c675072b8fbc06eb86ba06e6a5af06e6829306931115067fba6506477c680630f1ee05f3d59705bb124b05a2884c058fd2730587632c056c0a58056a15c8054191a105382aab04daee2e04d04f7504c274a204b784ae04999e050409a9b203fadbe403d1c10603d14905039d893d03864bf003037fac02e3c52702d6b59702c36ffb02b3099f02af43b602941f4d02884e51025a12230217769f01db182601c0a2e701716bb2015e94f7012c01f600dc2c9a00ca600300bd337000b1af680090104f002734cd002483ea0016ae53
  | 7, 1 => 0xefe9d130e9ae28d0e7231730e6fa2b50e6595c50e617db40e150fb00d753e220d69f8b30d314a0d0ce5b7c40cdaac260cd661dd0cd142340ccacdd60c88f8110c52c6710c18f2de0c09eee00be626c50bda75390bd4b01b0b9faaee0b65848b0b5aefaf0b39e2650b37ca880b35b8ad0af91c830aef37990aec1de60ad222a80ad0f4b90a91bd830a8513cb0a614bb00a5bf8ed0a5779500a54bc5a0a5040dd0a43b18d0a3ba75e0a3338700a16031a0a0e18860a05f65d0a03ee0d09fcc31209e8b8d709d4292b099da51009928d3a09882cc4097a66210975d7d208ff05a508f32e1e08f199e808d2564308b8619108aec66908a9fb4608a75b8a089a90f1
  | 7, 2 => 0x162a77ff1626f008161fbdca15f2029c15e7beba15e1007b15c9631715bcb092157da31b153bfe361511e10714ea93a514e9bf2214c0bcb214a27132146ac20b143a56b4141e639313e604af13db80c413d8484413cca60e13cc4d6b13c0d07813a885501399e5af1385109f137d159a1364e40d13525e1412e3be4f1296e734128de7e8126d91141244acbc12275c79122445001220e4a111a83f7a11a7f589119d4f861198a3781184775f116fd0db10cb88ff10c2f50510a7b39f1092fa6510820ec2106f59aa1062d7fb1050cf87102d929410215d4f1019c3b40ffd0bac0fbec3860fba4e5f0f950e8e0f92de010f682ec40f51ff090f4dab8f0f00ef09
  | 7, 3 => 0x1ebb6f221e502afe1df8bd821df2033f1de50b0d1d79596f1d73a4101d63285b1d5524821d3c2d0e1cf129dd1caf01861c8e841f1c71e4881c4519d01c1b4f211bf5e1041be289bb1bd03fd31baa94c31b6db82a1b5065e51b45f92f1b1c2f171b072cbb1afada881ad7126d1ad130191abfa9ea1aa030a61a8af6b41a7a907b1a609bfb1a4dca101a1c587a19f6988819d2bfb619d173c119cc5417198234671980683a1931313f19233267190d62d619011df918f5ca47188ddd57188abbc4187b76141874ded01823ad111815c0da179eadf2175132011735268417261e40171c5af617115e69170c0ba616f48f3c16e5b9d0166030cc1651f184163d2d17
  | 7, 4 => 0x2738bc492699e792268b58172686edaf267858ab266ee02626668a4326653d7e265d7657263cde682634f4c425f32dae25d0e70c25c8bcd825b8ea7e25615580252fb73d251ff9a02490f636246cacb82457c97324547e98241e76af2413e44d23daaaca238c1e28231f235d231151c2231042d72303c0fb22dfb6ad22cbbd5722c9928a22853e742254bfff2225308921b8a3e121833ea1213dd0ff213c928e21168648210ae9a220cf6a4720c57e8d20a80a582095c482208cfc25205b4efb2052589320173dd72014f6c6200418632003596b1fdd55ed1fc4db351f8a97fe1f72cf5a1f4709081f384a711ef8e0651ef246871ec9a6f71ec773911ec6fe84
  | 7, 5 => 0x2fa1bc442fa12ac32f96fda92f8cbdb42f677db32f4f3ae72efc0c8a2edc79862e44bd4a2e2d98992e0e63d32dfeff862dcef4e22d8fa4172d7306ce2d72c6fd2d46e0c92d36a8552d2026de2cfc5ec32cd197e92cc663a72c9b5c252c8ff57a2c4f33532c46766c2c2bc37a2c1e15492bf013192bc41b672bbf38c12bba257a2bb31bf82b92157d2b895bc02b57f9062ae907422adb17f52ad6f7972acad5e52ab7031e2a5c92ff2a53970329fb7a3429e3487529b8cb4329930643293cc1c12931c02928fb3b4428c1248b28ab0abf28727a4428538302284d8d952831dca62829122c27f01d0327dfe2bf278b7ca527848d53275e02f42757fe68274327e3
  | 7, 6 => 0x36e9061036e3b34d36c9134d36c2c61036ae235836a54b32369e961b3698b3b8367d70b2365c1b033652973f364a8554361b784d3602158435fff72035eabe0035d7723735d2ac5935bd0c7535a76e1935a094a8357a787a3539ee0d352a871634fde58b34fd8f9434f5a8ff34dbcbf634d5f650347ab70e3429b5c1340361eb33c8214233aaa62733a2557d335a973e33575cb83352c3963331924833153461328181fc327dfa053233e70f322ea59131fa49f931e848ac31c0736031a30c97318250eb3146bc5e3124f00d30d7469130c1874830c0c03f306c4876305d900f301a41eb2ffe65202fd4f5c42fd35c222fb12da92fabdae62fa98a592fa364ae
  | 7, 7 => 0x3fd7371e3fd212853fcdf0de3f7e665d3f674cd43f61959f3f4384b93f0ca2f23f02dc7e3ee014d13ed82e5f3ec2225c3e96e1f93e18fce23e1330cf3e02b9c43df1af803de22c653d6d90453d57ec1e3d46296d3d27aa493d0b30453ced208a3ce114f33c766e513c763adf3c7613233c58ab683c26095c3bff9f2c3bdd40a63bdb2d253bb7bdcc3b8dcaae3b7d12d03b4a39333b3596cf3b3123a53af7f12a3aef7cbf3a15bdcf39f3234e39f0b0df39cae2fd39caa02339ac2e7f39a231d3398eef7039886664395d73d23927368d3904278738d0ce5138b4c60638b4604b389ff052389862be386169bc3846089137e3d60a37364ba437235dc3370cce2b
  | 7, 8 => 0x491cf7d248a6f85548a0f85a485b9b8f485aadf048471d16483e998a47bfe51347a1cc1a478b049c4776b23b47555d4e472c79c246dcc42c46a7880d46690a42462bf69345ea104045e9f25f45cebaee4598f8e7458405e845791cda45553f88454df6fc452fd3f8452b12f54482dbe7444248e8443b71ab442b17de43ed5e4243c390384361a93f434e2aa44345535f433f736f42eee0c342e5da05428bfec14284482442608009425b2d46424d1e514246cc51422a4e4241f71efa41e127b141dca50e41c1df4a41c196ce41ba6c9041b9b3a1417fc0944159779940fe280f40a42f69407c8821406ff8b6406732c9404f3bbe40195f753ffaff393fec9e6d
  | 7, 9 => 0x516870d550d1a3e05048b8cf5025c54b500991ba4fdc9dd44fd735c54fd24aa64fc893494f95f2914f902fbe4f464ae14f2f8ef04f2706004f10191a4eec50ff4eddeff44ec9c2a14e95a0e14e04f6154deb8f024daf738d4d993b704d964a314d9065bf4d2da6704cdeec904cbf4ce24c940c4e4c83a5fa4c76caea4c6223fa4c430bcc4c30b8a94bf834c04bef3d264be803844bd8e9f74bb054c54b6418664b5bdbda4b526d134b49022a4b38e61c4b0b215c4afec7ba4afb42544af7ca634ad77a584ab3b23d4aa167104a4e73654a476bf94a07da0049e29aeb49dd75b749d394c249c8cacf49af2347499967a8498c6bec496f69e7496638ed494aa0a1
  | 7, 10 => 0x59e6eac659c7dc1a59b96e7759a76ea15991b0c8597b1e44595d7527595a8fb5593432a1593190ac5913de8958fc3f3e585f81d55849e33e5834936258261b235821f3d6581f7268581dde9758150d4357efe95c57eebc4c57896fd05761663a57365bbb571ac8f057105f8756f8a74456b38935567f2d78567b129355e79f9b55e5f96d55e3890655999c045596417f552531245510b39e54ff352254ff0d66549851f0548f872c5476faa353fe502253de97fc53be1ef953b74a9a53874a47536a91e2533f520a533ce560532dee845302960f52cde0da52bede4352b2bba452b0354c52a49ade529eb812525c07005229e09251f84f4f51bd311251aa5b7b
  | 7, 11 => 0x61685c10615a61ae6133026661202bab6105ed1760ab469e60a3e9d1609a62fb60989c8260927ba8608021b6603d677f6039df886039612a60171ebd600c5bfc5ff631175fe860e75fd6dc105fd6473d5fa4a91b5f8d5de55f80e1005f7e4f5f5f57bf115f20ac6f5ee1b02f5ed23b835ec9c80b5e84028c5e7a70745e79d2f75e46cb835e21f32a5e0501665dfd2e695ddd122b5dd98a345dca229c5da43b845d9ce0895d81b6995d448e255d2039a05ccf3d1d5c8581a55c7829765c5f392f5c40e5725c13b8715bfa98755bee89055bc0aead5bbae5095b8875b95b72c7095b2f385c5a9e3d925a9269665a8edd5c5a82492a5a3f1ea55a1bbdbb5a04f2b7
  | 7, 12 => 0x6ac05b686a89e8e56a5e80fa6a5d6d8d69913fda6989a0f66983ba13695d184868f7627768c9207468c8312968b92df768afb55268a0dc1b6884795d68631a7e685f1858680b800c6809bf0f67ba188f679e9220679d2e7c67681402673ef01566e9484066ada6f26689ded766411bde662ec6246602d4796602c52a65f834e665f7add965a0717365905c47656adec965392d3d6526cf0a6507beae64e4a61b64bc79c5646933cc644556d46432002463f9c22763f6989a63d616fc63bc7298639357ba637cb390632c73bd62fa3f2962ed7ce962e9a1cf62d1bbfe629bae8562571286624e764d6236c44d62369c9161b8fef361b2090b61b05537617bcd02
  | 7, 13 => 0x725cb80172562a0c722e46e5721be5d971f0a60171ee1d66719899b9718f54167165b75e7145a06f713c407e7137565e711e87ac710a37f770f0696570b89b57709b34bc705baf72705a60a2705096567047e444703d20ac7001187e7000a1446fe36aab6fc629b76fbf24636fbc41e66fb786d66f1395bd6f0d31046ed9ebf36eabc5f96e93a4626e6c0d696e295eb96e10a14a6dee6d9f6de78ef06dd475796d9e203b6d2332576cf2dada6cf2899a6c9c42da6c89386a6c6c735f6c543ca86c4a3ae16c153e686c0ef7276bdbbe3f6bc734426b9e9aea6b956cd36b9178b06b7f01cc6b34f9f16b2975c86b2783e16b12ba756b04a4196aeacc3e6ac2dd03
  | 7, 14 => 0x7ba893367b8b765a7b87862a7b286e4b7b22aca07b2246947ae1834d7acfa6757a9af9cf7a280e457a09eccf79cd94e079bc33b479b41a4379945916792b006d790c87ae7907e91678ecf86978bfda437897571878804a33787a557c786ac26e78632f6478550142784d66bc78276393779190027753c4ef76e5e759769aab27768628ac7664c19b76402316762185d97603029975b65fd37578d26b7567283f74ffc07c74e005d274d73a4a74ac33e3746f70fc7415c8647404374373fad5ba73cf131873a5f5c373a2ad4573728860734e1a33732c3d9a7321822a731dec5973199b927318b35072f0c8e172df4f9f72bf3727729d4aaf7294d837726aa55e
  | 7, 15 => 0x83a36f5383a1def08395fa12836a57f883420aeb83089a6582f8317e8266625e82649a2082483f678246d52882433bf58218446381f5383481e3124981a2088f8150ff198141899c812d36fe81123de181039ef48100254080fa3ff28094519480607098802d20f97fefb15a7fdebf557f94711d7f6653577f480f877f4282d97f172dab7f0d5c5f7ef0b9af7eeebb767ebd748f7e92f75d7e8f65687e8830077e738c597e36f1407e2889a77e0913087dda7ac37dc86ce17dadb6747d8f9bac7d84755b7d7f39fa7d78da657d595e407d29f06f7d2177ed7cfc958b7cf3aa057ce243177caee35a7c8e66227c0960437bf5e21c7bf4613e7be6b32d7bd4fcb5
  | 7, 16 => 0x8a55d22689fc154189f3052f89b5f810897430fa8973e9a489717e80890a3ec588eb1ddf88dc4f8288d0d83988bb8eed88bac78d88ae4774889e29b888856b3a885e78c2884a06e7883188d28822531b880cee8687ef607b87e4af5d87c77d8587bd0df287acb57887a8c8a6875cc5a7875bae16871697bc86ef078086e9adc286d4761386d2dcde86b856108698f625869476eb868b433b868ac88b86798d9d864f6fe98645f25586359f828611d76785caad4c85c8c0fd857a9b808575eea3857278da85264d1984f56da284eed7ce84c8866884bc4dc284a1dbd0848f9194847892e48470c927844e15b2842d8d9384219e8283c1538f83bdb7d783af9dc3
  | 7, 17 => 0x915194519148ac6d913fc5b2911b07129112bb219112ac209110daea90fc68cc90faa97290e847ba90e37b619046f1219033c7bb903084ac90274c78901e67d39004c8ca8fceb74d8f7116658f212ce38f156fc48ed201e18ebddac68e78471a8e71c3668e70a8f48e51afca8e4e612b8e441ff08e1e8e358e1d882c8e1301d68e0c591b8deca7278de891008de81edf8dde53a18dc931fe8d8cb23a8d5a4e2c8d4c72af8d44168d8d391bff8d2b7cd68d2739828d1a424e8d0962348c8f94688c4661908c3351a28bee0bd78be421fe8bdc157f8bd4864e8bbf66068bb22fc58bb145458b9d7ae68b34b7658b3372418b00c48f8adf24788ac96ee18aa5a0ec
  | 7, 18 => 0x9980fa6c9926d70398f0df7498d826ea98ae4751989434b79886f9ef987ee8d797ec0a08979656a2976f57a39745dae597457b0a972ba97397047a5c96ec295d96c5a9eb969f2afe969ecea096908a209675137a9659883f95e6026195b6a3119592daf6957a44989575994b95738f3a956b361295607155955d90bf95567c7d950e31d494b45690947d252394492138942e9fbc941a97b69414be269401c94a93ff3e4593e5cbe993e0da4193c53f1393b4f316939971f6937bc7e4936d051b93646bf092f328fc92cbdb9a92b856d692addc8092a0c6cd928f3749928e11b59254013c922dcc259208ed7491d10b0191c74ca4919a97cf91755c6c9172b724
  | 7, 19 => 0xa2c6791ca2595a12a2417788a23591f7a20951b7a1bba7cca0f0a279a0801229a07a6f98a03c146ba03607f4a008a0bc9fac8b849f73dc8d9f473ef19f3571869f2dd7079f19e2ab9eb04ee49ea443139e9673539e7e74ea9e6b8d929e5a14da9e57715f9e522e459e4b06549e1e2fe69df6a5c29dab915d9d83418f9d59fc909d4c36309d1992939d1992669d0b531e9cf5ca789cf080119cc227399cbee8b19ca0039b9c35c9529c30737d9c1267809bdba5659bab27c59b69b2ca9b1fd6049b0d9c679ae143e99a74c3bf9a71029c9a5d01ff9a552cae9a3e72399a323d879a1ee6d799dcb4f399d39a8b99c2e0bf99a96ef699a7df6a9997dd09998ff080
  | 7, 20 => 0xab4a57d0ab40e85fab392a54ab2b35feab1e6490aafa63baaaf7b587aa91324faa2558cdaa0902adaa011079a9ff5d3ea9f43ad6a9f11df6a9d8b1f0a9b64408a9aa7a7fa991ef4fa964a337a951a90da93fb1fca92d2baba92d13a9a91a900aa8aa1022a8984b13a8929e0ca853accfa84b7043a7dcc229a76d6ab2a73eb1aba736751fa7243d11a6d67604a6b712faa6a8f0bfa699e0a7a696b787a62aa0f6a626a7f1a5fb676fa5fac5e0a5f962d5a5f12649a5ecd2b1a53e5d47a5196083a5131d6fa50529a1a500c3e0a4eca9a9a4d55030a4cde5cda4a1ccdca454e127a3ff56f5a3c6529da36da1b9a3120dc9a2ff69a9a2feb719a2d4b0bba2d128c4
  | 7, 21 => 0xb3a34628b358ba44b34f9867b2e090b8b2df2d80b2d0ee38b2b73e45b2b0923cb2789a5bb25f9167b24ac5edb2173e28b2115aa0b1e481e1b1c24a7fb1aaa775b1a96937b17c3b22b16bf22fb151df95b13403f7b11cd10cb0adb362b08b28f8b06b73f1b0121dedb0040d53aff6235bafc40f18afbf71ebafbc9eafafba7b93afae72acafa7a811af9cc6fcaf7c2f46af4ca8e9aef18a41aee51bb2aeb1f0d4aea20834ae57ae2cae536968ae1e1c33adfba401ade9067cadc0bf04ad97e07ead5428b2ad49e388ad083840ac9dfb1eac9d4b7eac65e7a8ac6165cdac5bd2c7ac564c50ac2d09c9ac2c6002abc4f88baba20c32ab8d39dcab88b128ab53a18e
  | 7, 22 => 0xbd635636bcdbee33bcb82618bcb499b3bcaa9f8cbca53cc3bc90d3d1bc83d1adbc5c52a1bc53f60abc4b637fbbcae68abbc3745abbc060fabba7e2a8bba71e6fbb70eca8bb3418a8bb08f23ebb0557aabae25455bace1b3bbabe8c3ab9d3c315b9bed186b9b383c1b955139ab94cd0e8b9381a76b9375b9fb918c9e5b9012b50b8e17e1bb8d0c4b4b89a4bd5b86bdc5eb84bc6d0b83022a8b7f16464b7d46b43b7abe818b7993085b78e6097b764878cb732f888b71576f0b710088cb6fad843b6b77083b6a0808bb63d3effb633bef0b60de1c1b5c10d88b5a4d64fb5504a53b54488cab5179399b50cda0bb4b86120b4acccbbb48a66c7b45d2689b4098ec8
  | 7, 23 => 0xc59afce5c5850d05c55a2346c537b917c53154c8c522a6e1c506b13dc5049210c4dc8a9bc4aab6ccc4a55fa2c4a27a40c47e3942c47709d4c4552337c4497720c42598aac3e35657c31e5a8dc31e1ff9c2d5e48fc2ac51bfc2aac395c2938dd3c2931cfdc25b691bc25696b2c24e5a2fc244f79fc242224ec1ef4465c1d83ae8c18604b2c17e92afc17a63ddc1609695c1322c55c10ff2eac0e62d03c0c99b53c0c41093c09b60e9c0979772c0659019c041c7fec029304abffec577bfe9d392bf9f4a40bf96f89dbf5e6533bf4c849dbf3fd4d6bf3a9d18bf127549bf071140bef72578bed35d5dbe8be309be874e86be44c167be1065d6bd8f8998bd67066d
  | 7, 24 => 0xce46616dce2a00c4ce229952ce21b9b5cdfef3fbcd88ff95cd88a925cd2dcdf1cd2792d6ccf20270ccb0237dcca371dacc9c318dcc88d239cc6d2b70cc493475cc057ca9cbeeca11cb82671bcb308965cb05e4b0caeb4cdeca9d5ba4ca4e20e1ca2017aec9f1aed5c9ba31ecc9b8d592c9815435c952d68ec952a32ec945605bc9434c31c90df1b9c8c84686c89102e4c88dad80c87af868c8753608c861f688c83e3575c825cba5c819e380c813aa97c8113e97c80901c9c7f61b65c7d6f5bac7d42ebbc7cd16c0c7a849aac7915981c73cdfefc719b769c6f4f36dc66feddcc639282cc620ae6ec61d2677c5fce653c5f95e5cc5c6048cc5bbbe75c59b4121
  | 7, 25 => 0xd615db83d6076318d600ba5dd5fe0f03d5b7f70fd568b0f1d53a691fd4fca1f7d4c61c2dd4ac1b9bd46da0e1d43ee6d4d42cc3efd41d58d6d417075ad3e51f19d3c8e790d39c51fed3984e2ad349a2bdd30e7a80d2e2b12bd2bf91f9d2b1965ad2abcf64d275bea4d2566eebd1cf9a3bd1b12bfdd17164efd16d7dc2d168923cd15ac8aad144a0a0d140a754d129873cd10cbcb7d0f9b3c2d0e8f49cd0e5cc5ed0e5aa67d0dbb2a3d0af28cfd0aad1dcd0a2f2ecd0942b99d067af74d045cd86d01d4626cfce2b98cfb41cb4cf8088dccf755041cf5840c0cf4c4c6acf407144cf39f344cf007eb0cefcf6b9cec931e8ce98c8f3ce85770ace7c240dce6bcf8a
  | 7, 26 => 0xdc3a75c6dc2a033fdc185a64dc0f8a94dbe64988dbc2816ddbbbd8b2dba99926db8b9fa6db8828b0db6cb036db57c61adb5596eadb2656a1db1f9f47db0cc88cdac23ca4da795a91da706628da665ff4da59e0a1da40abe1da222d67da17b84ad9ec8cf9d9c80dbad9c529f5d9baf25ad9a827dbd9893cb2d98405e5d969bdaed9657497d90c5cb6d8c49050d8b84927d899d53fd8233b4ed8124109d7f98b4dd7b888aed7b762f6d7ac0990d7a57b10d755e02bd74b9fccd74b3777d73a597fd739dc77d7276f5cd72631afd723b091d7221c99d6f55ebbd6df350cd6cee20ad670a0d3d66a4724d63f6913d63167d1d63069a2d62b2b33d6210114d61d082d
  | 7, 27 => 0xe36622a8e353a926e33adfc3e329c42fe31ab5a9e2f08521e2e37376e2a5312be293de15e2690cf4e25f5db5e243d4c0e2358846e2269ec9e2134819e2079320e1e899f6e1db0a1ce1d46842e1a4f3d6e18f4f1fe17f25fde13de105e0f8803fe0df838de0a04c60e07e1902e06c77bfe05786c3e02fe6a6e0297eafdfdd4bbcdfc005fcdf75648adf739917df56673fdf565032df55726ddf358e02dedfcd84de96f6d5de6f68a2de50faa1de409382de1e15cfde1622acde0c226bddf1c139dddf66b8ddb56808dd7ff49bdd777b33dd6ea5dadd5f9754dd455094dd3d3700dd2b985edd1f7e3fdd191330dcd3cf97dca10135dc9f5b07dc57c609dc40dd8f
  | 7, 28 => 0xeb50b2f4eb477ce2eab89a10ea993233ea8212b6ea5ac554ea4dbb54ea2a57a9e9f0726be991a7eee986cc0de98525dfe9615dc4e95de944e92cd22be908cbd6e8d49d57e8bdf12de8b7d65ee8773174e83f0724e824142ae7e1bd1ee7ce666ee7bf7392e7962871e7889a4fe776c717e74bdd42e74256dbe7391618e72676b9e6e9c486e6cc7cd7e6bc9ed9e69c1567e668c321e619fd63e603d098e5eb0704e5d3c32de5c06ca2e5abbc3ae5840e29e5714e56e5661d35e5340f8ee53031e4e52a800ee4fa7372e4f43369e4d20265e4ae3a4ae48c223be485ba91e47fdda4e43165f4e3f6a68ee3f062c0e3efa473e3e2b5b8e3e115d3e392bed3e37b7936
  | 7, 29 => 0xf264f621f26323a3f25e5fc3f2536c16f239e115f2366f09f234ecb7f22a0267f20accbaf1ee5b8bf1e57f38f19ff405f1940522f1825f0cf1474d74f11e3425f0e6f45bf0ca90eaf0804fb8f0759afdf05630cdf033ef0af008d9a9f00646fbeffe0a6fefd50b66efc75da9ef728f91ef2bee39ef189e53eece64ceeeaa9cb3ee9f484bee9ecfa0ee99326fee936416ee893859ee70aa8cee67cfafee5ea42fee5c41c7ee587d50ee39ddceee26a438ee0badebedde4b17edb1d2a7ed861738ed235c24ed231b49ed22a832ed0991efecea6ecdec63bf3bec48cf8fec20b726ec1a5c24ec175343ebcdba36ebadf43beba62559eba35667eb8a2c20eb795483
  | 7, 30 => 0xfad4f1fafacdb0a8fac0a2e2fa979d7ffa73d564fa6d2ca9fa67561afa034d49f9dc8960f9d88315f9c1622cf992519bf9573119f94cd436f926833ff906bdb1f905cab7f9009b8bf8d54773f8aa079bf87c35dcf8604d8ef85763bff853768ff7bb82e7f7aedcd5f7ae3510f7a652a3f7a09d8df785e04af76bee8ef766e720f7610cd8f7481018f6ccd831f6be1b59f6ba9977f6ae02aef67b1b51f665e77af6606554f607d149f574474bf523895df51b9b1bf4ddef32f4dc82a0f4d3bca8f4c4b163f4b52652f48dc47df481db33f4694b06f43424c9f431a81af4216b0bf40ddffff3e928d1f3c3f0e4f3ba0ee0f345da00f3257a5cf2967310f2669c4f
  | 7, 31 => 0xffe836c7ffcfb59fff8e117aff27f417ff0e5f39ff07b797fed42663feb05e48fe8e9fb3fe6a0aaffe49696bfde2aba2fdd7a6affdac0e7dfd9c6aa0fd3d5f87fd1e2335fd0006f6fc792c06fc5978d2fc585a69fc34924efbb3eaeffb9fd784fb7b65c8fb763187fb70e3a1fb58285ffb3400ebfb0291e7fafeb6b5faf178c3faebec65
  | 8, 0 => 0x13172ba712d340b41297dbf8127e0843121250461203cd3d11984aaf10fb98ac10cf47f7105fae6e0f6354fd0f4b63b70e0815b50d82bce40d1f0d050d0d0f390ce9471e0cd5cba30ca67d530c96cc030c8c6ab90c3965cf0b0609310b006cfe0adca4e30abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c15650a1fa6d609c00ece09bf261d095975070958a757093852f109362f25090539cd08132e7707db97c806f8520306eb5efe0630f1ee05dedabf05133d1404f0cf2c04c06354048b09aa0455b23903b7b653039fa6b5033fbd940335e21d030b9f2e02b2e7c001dbcf08018e46f8012c952501203cb50028e6e600274461002734cd000825aa
  | 8, 1 => 0x26e82b01263c19f42629e4ba2603f20d25b8ea7e258b0893252c39f924bbdf5924b67c9024582c84242898c823d8dc0a23c8f7f12374e49923511c7e22cbe4a52276c64521491ba6211ed87820d53b2f20d44a1520413c611f7a0c981f6c42e51f598dcd1f233dd11f1de2f31ec5cdd51dedaf2f1d6cc1251d29cf891d12c60c1cb620801c4397801bfa5e071b5837d81b2c93f61ab270b81a8a871e1a69146e1a64ce491a19358c19cec22119adf713198c7073194af0fa191da05118d249fc1884162217f479d317d0b1b817beeb92179e9253168f19c1165c071915ecdf7b14e4c6381472a59a143b447a13e03d4013d5d67113b9b2991398ef5013525e14
  | 8, 2 => 0x39a231d33969f3d63958a0f3394fb8b4394f0793392c4c5d38b5980337db8c59379bce5137839df33758d8c136703f89362d840b360b263135ca05f635a63ddb357b37053539ee0d351f28e73517af4535099d5034fd8f9434f2412834ee810e340a2dc333fa8a6f3380ffa7330faf92326090e2322fe9df321af59831e4c1ee31b11721315b8c383157935130f8a7682fd2b83c2f407caf2efb36e42ee480802de250752dba14ed2d964cd22d8fa4172c6d94d32c6412602c54b4db2c3f58a52b7606152b6edaf12b61d0852b57d14a2adb030f2a23fcd82a134ad92a03bd0c299e18fb294880552946da27292cd5a028f77bf628e43b1e283e1289278bc274
  | 8, 3 => 0x4d654bd94d625a1e4d0926484c976bcf4beff0934bb054c54b7de2204a46c8134982a83a497468f248c49ed048812873485d335648262bfc4824f9f147aa86504747e7a84745eed146a7880d462e36a1460f732745c4a49d4553225e455186bb454ab35b451c491b44fac76444cc3312446905d64464ac9d431145a443007ac44273a13c41f729fd41dca50e41bedf3841579f7d4129e34b40cb005240bb73744097b5904005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f465bba3f3c68383f22939f3ef727893ea9d6383e95daab3e8e344a3e70b6583d156d413ceb48163c9cdd8f3c82caf53c1a0eb13bef7fd43b7a38d33b6409d33a909cad39a40a08
  | 8, 4 => 0x61cbcfb8619d587e6151ec7461437d3a612176f45ffebdc45fe8db155faa0f485ee1b02f5ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5d16d8ca5cd9d4965ccd19515c99a7b05c83f2055c5f392f5c5a729c5c2887bf5b4e31865b104e755b0a368f5b03cc9f5abc8ed05ab1743c5aa50f235a659f5159ad0f6d58d9d41758afec955863acf8583fe4dd57b36da45709eed656f6dacc56bc14ea55802c595566f34b555817c955432b3055229a3553af9a6d536d36bc52ffcd5b52f4ce40526dcb4f5263dbb45259d3f652307e33520cb61851b693ab5169f3c250cbe8454fd860234fb656414f3dc68f4f23b3f54ef8d9b44ea4dd98
  | 8, 5 => 0x7289c442728000f8726fb1a87265fc27724be98d71ed8a39712eded371246430709007b36ffb47d66fe334a96f96aa0c6f7703606f3bee466f18262b6efb5b9c6ecbe70b6e9f6f316def1a866ddf391b6dc9ac696d9049156d7021b16ce1db266ccea5ed6caaddd26c7230226c21c35c6be59fe46bdfc9916bc50eb06ba28d866b6945db6af684036ad2bbe86a865dcd69a020e9698745fb6905f1de68f9e9a568cac957686b79bd6865a0126810f87c67fe436467fd978d67d1ec9567c38335679d2e7c6718f76466a00faf669636966633c4bb661c891c65bf9eef65a3f96a65a07173659bd6d46589e6d0657e3cb1648b31c7642c250c6342d33f6256236e
  | 8, 6 => 0x86a9c1b585d3cf8785618e7785096e75848e733984554d618379858d8335bccb8324efd28319792382f60cfb82d244e08245fc6c81a96b4a80bf2f297f4e6f717f1aac2e7e29b6107e29734e7dc3de7e7dbe67387caee35a7c6652a27be224367be06ce07ba151157b71e4607b6994847b4f81ea7b0410d47a73dcc57a72d5957a55ec897a32246e7a0189a879eed83c79eac4a4796de2c7790c87ae78f08c7778684b4e781bbe88781b5a2d7761408c775fe21d7703944876ce8273768084537656ba3b7610422375ae762f75a33844757c98e97506df3b74e40e3c7433b9e77432ac4a74202eff73f2d57473d6544573c806ee737eae2a730253f472de8bd9
  | 8, 7 => 0x9a74c3bf9a24df759a1ae87b99563c299953801d98a02c33980b9786973ed5bb973ed327971b78fa971b0b0c95f617029575775e9535e3b294c20398942285489403e07a93ef512a93b4f3169247594f92271bc392251e7692239134916cbbed913ca0a8913b18399117501e90f3b9b090e1f93d90bb5efa9016997d8fd5b8278f7e85b78f50254b8f2bc7448f07ff298ebfc4d98e51afca8dc667328d0962348cf5db518ca08ee28c11d1b58bfe1f158bd5dd3d8b313f378b0f80e88aebb8cd8addefd28abc432d8a80765f8a59084f8a4c21108a31c075891d8b73890a1709890870db887fc317887d9a7e87eccaff878f7c00873abcfc873a781286df1b5f
  | 8, 8 => 0xafe6373aafb0dd90ae0840e0adeac070ade478c5adb40031acd12ef0aba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaaa085ec7a9167427a86d7689a7da70eca7b6a8d1a787170ba7451c10a7325707a729c84aa6c36e48a69ea38aa676e48fa641cd3da6132c8fa570bcdca53e5d47a51d260fa5131d6fa503ab16a4c972f6a37e26e0a2dc573ea2bcd0bba2856c09a23a47c4a22ad984a1dd5d1fa1227608a0580e3aa02f27bea01ea3699fdffdca9f7083209f665d639eb37de09e7fde839e6b37349e57715f9e5286c59dbed3489d9b0b2d9d7dd3be9d74f3089d5b548d9d31aa1e9c702a6a9bdba5659b35b8879b2729919af4a6149ac5a49b
  | 8, 9 => 0xc1c7c6d9c1905420c15b53dbc13ca045c1162fb5c0b1d38bc01f313fbffa6377bf45b7d7bf344d4bbf043721bef6fdbcbe9151c1be3cff8dbd919daabd29a123bceb6dddbcd86f7ebccc0212bca76cc7bc96a868bc61b383bc493651bbec2fc5bb73ec4ebb4b2d4bbb314856bb004d94baf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eaba193071b917cd8fb91526ddb8a6039ab873dd03b7f3667ab77b7096b7304f88b6e81122b6b87180b6ad522db5f3d32ab5c96880b54ee1f2b3a73663b38bd90ab36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b270e6dfb21132e4b1c7f7b8b1b9b89cb1aaa775b1835a13b12b8a76b0ba412e
  | 8, 10 => 0xd64c5e49d621e117d5785759d513864bd4f48d21d4289873d4029aa7d3261dd9d303e22ad2ffd68cd2ef3c3dd2e7ae7fd220727dd2093797d170931fd134612bd0a58c92d0a04b2ccfe6e6c3cfe6bf07cf7e006acf5840c0ce88a557cdfdc547cd8669b3cd75390eccaea0ebcca371dacba16045cb56f0a8cb29cfb9cb22ca65cb0bf4d2caea6e3dcaada87dcaa8a944ca5fb61aca4e20e1ca247a61ca0f6bfbc9eba3e0c95ae30ec93813c2c87dfbd2c8056c20c7d6cdfec7ca2bc0c78ef939c74fc98cc749d4ecc6d9260ec5d12534c5abd254c57678aac4c3a943c3db673fc3c94e1ec397ce49c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc2054b3f
  | 8, 11 => 0xe9c11186e9ac4e8ae98d012ee956365ee955a311e90c618ae7b46f4be7a23e5ee7489cb8e715d5c7e6c9add1e6b6c017e646e807e60659a2e5d309aae5b3348ae56d3d5be548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e2e68686e25122e0e2079320e1b418c1e144e1cae0d994a5e02ff8c6dff6d8e6dfdc66f4dfdbee33dfc0728cdf7e4a35df632782df3590d5df333469deea97d0ded08536de635fcdde2301cdde1a2cf5dd836026dcdb46dbdc63cb42dc400327dbfc84aadb9cc1d4db6181a4db194a79da67937eda3bba91d96314cbd92f797bd909a4cbd8bf007fd8a058a1d871b4d9d8233b4ed7575791d7202886d702bf77d6901927
  | 8, 12 => 0xffdd1f43ffdc5800ff6babe3ff27f417ff1600c5fea82cddfe1aa226fe120a71fe02d276fd7c02acfd22c8dffc1715cdfbb7c077fba678c4fb8c9ad2faea3f8cfa551912f83aaf27f8213c27f7e43a7df7cd2e3af7c4f1aef7705476f6ba45b7f65a6128f65271f2f5fca222f5d284e5f589f083f4eb2b32f4a87c20f43ab31cf412b20ef2d80fa1f2806609f2301733f16dda4df1585dc2f0fd7c3cf0cb414af0c136c1f09d6ea6f063219ff02010b5efced22eef83ac5cef56e089eeed5df8eec995ddee9ef714ee936416ee5c5056ee43f5cfedc89cd9ed87fde6ed235708ec4d3744ec49cb77ec02065ceb6e52dfea8212b6ea5ac554e9ece1f0
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c45d8fa7c439c78cc2f82f95b777c4cfac905a35aa83b7faa11191f4904481bd8e70a8f47be7163e6aa615616992b6f75e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe83dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000f000f000f000f000f000f000f000f000ffffccccffffcccc0000000000000000ffff000000000000ffff000000000000fa00ea00f000c000f000c000f000c000ffffaa0000000000ffff000000000000f000c000f000c000f000c000f000c000ffffffffffffffff0000000000000000
  | 0, 1 => 0xc000c000c000c000c000c000c000c000ffffaa0000000000ffffaa0000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffccccffffccccffffccccffffccccfa00ea00f000c000fa00ea00f000c000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffaa00ffffaa00ffff0000ffff0000ffffffff00000000ffffffff00000000
  | 0, 2 => 0xff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000ffffaaaaffff0000ffffaaaaffff0000ffffeeeeffffcccc0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00fafaeaeaf0f0c0c0f0f0c0c0f0f0c0c0f0000000f0000000f0000000f0000000
  | 0, 3 => 0xaa00aa00aa00aa00aa00aa00aa00aa0000000000ffffffff00000000fffffffff0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccf0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0aaaaaaaa00000000aaaaaaaa00000000f0f0c0c000000000f0f0c0c000000000fffffffff0f0c0c00000000000000000
  | 0, 4 => 0xffffffff00000000f000f00000000000f000f000f000f000000000000000000000005555ffffffff00005555ffffffff0000000000000000fffffffffffffffff0f0e0e0f0f0c0c0f0f0e0e0f0f0c0c0fa00ea00fa00ea00fa00ea00fa00ea000f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3fffffaaa000000000ffffaaa000000000
  | 0, 5 => 0xaa00aa00aa00aa000000000000000000ffffaaaa00000000ffffaaaa0000000000ff00ff00ff00ff00ff00ff00ff00ffff00ee00ff00cc00ff00ee00ff00cc00ffffaa00ffffaa00ffffaa00ffffaa00f000f000f000f000f0000000f0000000aa00aa00aa00aa00aa000000aa0000000000ffffffffffff0000ffffffffffff
  | 0, 6 => 0xaa00aa00aa00aa00aa00aa0000000000ffffffff000000000000000000000000ffff0000ffff0000ff000000ff000000f0f0c0c0f0f0c0c0f0c0c0c0f0c0c0c0ff00ff00ff00ff000000000000000000ff00aa00ff000000ff00aa00ff000000faf0eac0faf0eac0faf0eac0faf0eac0ff00fa00f000f000f000f000f000f000
  | 0, 7 => 0xffffff00ffffff000000000000000000ff00aa0000000000ff00aa0000000000ffffffaaff00ff000000000000000000ff00ff00f000c000ff00ff00f000c0000000ffff0000ffff0000ffff0000ffff0fff3fff0fff3fff0fff3fff0fff3fffaaaaaa00aaaaaa00aaaaaa00aaaaaa00f000f000f000f000f000f00000000000
  | 0, 8 => 0xffffeaeaffffeaea0000000000000000ffffffff00000000f0f0c0c000000000f0f0c0c0f0f0c0c00000000000000000aaa0aa80aaa0aa80aaa0aa80aaa0aa8005ff15ff05ff15ff05ff15ff05ff15ffff00cc00ff00cc00ff00cc00ff00cc00ff00ea00ff00ea00ff00ea00ff00ea00ff000000ff000000ff000000ff000000
  | 0, 9 => 0xaaaaaaaaa0a08080aaaaaaaaa0a08080ff00aa00ff00aa00ff00aa00ff00aa00f0f0c0c0f0f0c0c0f0f0c0c000000000ffffeeccccccccccffffeeccccccccccff00ff00ff00ff00ff00aa0000000000ffffaaaa000000000000000000000000ff00ff0000000000ff00ff0000000000ffffaaaa00000000ff00aa0000000000
  | 0, 10 => 0xfff0fff0fff0fff0fff0fff0fff0ffffafaeaeaf0f0c0c0fafaeaeaf0f0c0c0ffffffff00000000ff00ff0000000000fafaeaea00000000fafaeaea00000000ffffaaaa00000000ffaaaaaa00000000ffffeaea00000000ffffeaea00000000f0f0a0a000000000f0f0a0a000000000fffffafaf0f0f0f00000000000000000
  | 0, 11 => 0xf000f00000000000f000f00000000000fffffffff000f0000000000000000000000055ffffffffff000055ffffffffffffffaaaa00000000ffff000000000000ffffffffff00ff000000000000000000ffffff0000000000ffffff0000000000f0f0f0f0f0f0f0f0f0f0a0a000000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 12 => 0xf0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0ffffeeeeccccccccffffeeeeccccccccccccccccccccccccffffffffffffffffff00ee00cc00cc00ff00ee00cc00cc00fa00ea00fa00ea00f000c000f000c000aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffaaaa00000000f0f0a0a000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 13 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfaa00aa00aa00aa00ff00ff00ff00ff00aaaaaaaaaaaaaaaa000000000000000055555555000000005555555500000000f0f0f0f0f0f0f0f0f0f00000f0f0000055555555555555555555555555555555ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ffff000000000000
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffff0000ffffffffffff0000ffffffffffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0f0f0f0000000000000aa000000aa000000aa000000aa00ffff0000ffff0000f0000000f0000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888
  | 0, 15 => 0xfafaeaeafafaeaeafafaeaeafafaeaeaffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000ffffffcc00000000ffffffcc00000000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffffff00ffffff00ffff0000ffff0000
  | 1, 0 => 0xf0ffc0fff0ffc0fff0ffc0fff0ffc0ffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00ff00ff00ff00ff00ff00ff00ff00ff0ff00ff00f000f000ff00ff000000000000000000ffffffffffffffffffffffff00ff00ff00ff00fffffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0
  | 1, 1 => 0xaaaaaaaaaaaaaaaaffffffffffffffffff00ff0000ff00ffff00ff0000ff00ffaaaaaa00aaaaaa000000000000000000aaaaaaaa000000000000000000000000ffffccccffffccccffccccccffccccccffff0000ff000000ff000000ff000000ffffff0000000000ffff000000000000f0e0c0c0f0e0c0c0f0e0c0c0f0e0c0c0
  | 1, 2 => 0xfafa0000fafa0000fafa0000fafa0000fffffafaf0f0f0f0fffffafaf0f0f0f005051515050515150505151505051515ffffcccc00000000ffffcccc00000000ff00ff00ff00cc00ff00ff00ff00cc000a0a2a2a0a0a2a2a0a0a2a2a0a0a2a2aff00ff00ff00ff00ff00cc00ff00cc00ffffaaaaffffaaaaff00aa00ff00aa00
  | 1, 3 => 0xffffccccffffccccff00cc00ff00cc00ffffccccffffccccccccccccccccccccf0f0c000f0f0c000f0f0c000f0f0c000ff00aa00aa00aa00ff00aa00aa00aa000f000f000f000f000f000f000f000f000f3f3f3f0f3f3f3f0f3f3f3f0f3f3f3faaaaaa00aaaaaa00aaaa0000aaaa0000fa00fa00fa00fa00fa00fa00fa00fa00
  | 1, 4 => 0xf0f0c0c0f0f0c0c0f0f0c0c0c0c0c0c0ff00ff00f000f000ff00ff00f000f000ff00aa00ff00aa00ff000000ff000000ffffffffffffcccc000000000000000000000000ffffffff0f0f0f0fffffffffffccccccffccccccffccccccffccccccffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000
  | 1, 5 => 0xff00ff00ff00ff00f000c000f000c000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffaaff00000000ffffaaff00000000fffff000fffff000fffff000fffff00055555555555555550000000000000000ffffff00ff00ff000000000000000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0f000f0f0f000f0f0f000f0f0f000
  | 1, 6 => 0xffffccccccccccccffffccccccccccccffff0000ffff00000000ffff0000ffffaaffaaffaaffaaffaaffaaffaaffaaffffffccccff00cc00ffffccccff00cc00ffffffffffff0000ffffffffffff0000fff0aaa0fff0aaa0fff0aaa0fff0aaa0000055550000ffff000055550000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 7 => 0xcfffcfffcfffcfffcfffcfffcfffcfffff00ff00ff000000ff00ff00ff000000aaaaaa88aaaaaa88aaaaaa88aaaaaa88aaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0aaaaaaaaaa00aa000000000000000000ffff0000ffff0000f0f00000f0f00000fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 8 => 0xff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0faa00aa00aa00aa00ffffffffffffffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00000055ff000055ff000055ff000055fffaaaeaaafaaaeaaafaaaeaaafaaaeaaafff0fff0fff0fff0fff0fff0fff0fff0ffffaaaaffffaaaa0000000000000000
  | 1, 9 => 0xaaaaaaaaaaaaaaaaa0a08080a0a08080ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff00ff00ff00f0000000f0000000ffffeeeeccccccccccccccccccccccccffff0000ff000000ffff0000ff000000f0f0f0f0f000f000f0f0f0f0f000f000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaa00aa00aa00ffffaa00aa00aa00
  | 1, 10 => 0xffff0000ffff0000aaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00ff0f0c0c0f0c0c0c0f0f0c0c0f0c0c0c0fffff0f0fffff0f00000000000000000f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0ffffaaaaffff0000aaaaaaaa00000000f0fff0fff0fff0fff0fff0fff0fff0fffffffafaf0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 11 => 0xff00aa00ff00aa000000000000000000ffffffffffffffffffffaaaa000000000000aaaa0000aaaa0000aaaa0000aaaafffffff0fffffff00000000000000000ff00ff00ff00ff00ff00000000000000faeaeaeafaeaeaeafaeaeaeafaeaeaeaf0f0f0f0f0f0f0f0f000f0000000000000000000ffffffffffffffff00000000
  | 1, 12 => 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaa00ff55ff00ff55ff00ff55ff00ff55fffffffafafffffafa0000000000000000fc00cc00fc00cc00fc00cc00fc00cc00ffffeeeeffffccccffffeeeeffffccccfafaeaeafafaeaeaf0f0c0c0f0f0c0c0ffffffffffffffffff00ff00ff00ff00ffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 1, 13 => 0xaaaaaaaa00000000a0a0a0a000000000aa00aa0000000000aa00aa0000000000fcfcccccfcfcccccfcfcccccfcfccccc0000ffff0000ffff00ffffff00ffffffffffeeeeffffeeee0000000000000000ffffffffffffffffffff0000ffff0000ffffeeeecccccccc0000000000000000aa00aa00ff00ff00aa00aa00ff00ff00
  | 1, 14 => 0xfcfcececccccccccfcfcececcccccccc0000ffffffff00000000ffffffff000000003333000033330000333300003333000000000f0f0f0fffffffffffffffffccffccffccffccffccffccffccffccfff0a0c080f0a0c080f0a0c080f0a0c080ffffeeeeccccccccffffcccccccccccc000000ffffffffff000000ffffffffff
  | 1, 15 => 0xffffffff00ff00fffffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffff00000000ff00000000000000ffffffffffffffffffffffff00000000000000ff000000fffffffffffffffffff0f0f0f0f000f000f0f0f0f000000000aaaaaa00aaaa0000aaaaaa00aaaa0000
  | 2, 0 => 0xf0ffc0ccf0ffc0ccf0ffc0ccf0ffc0ccaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0ff00ee00ff00ee00ff00ee00ff00ee000000ffff000000000000ffff00000000ffffffff00000000f0f0000000000000ff00ff00ff00ff00f000f00000000000fffffffff000f000fffffffff000f000ffffffccffffffcc0000000000000000
  | 2, 1 => 0xffff00000000ffffffff00000000ffffffffffaaffffffaa0000000000000000ffffccccffffccccffffcccc00000000ff00aa00ff00aa00aa00aa00aa00aa00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffffffff00000000ffff000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaa00aaaaaa00aa00aa00aa00aa00
  | 2, 2 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa0f003f000f003f000f003f000f003f00aaa0aaa0aaa0aaa0aa00aa00aa00aa00ffff0000f0000000ffff0000f0000000ffffffffff00ff00ffffffffff00ff00fff0ffc0fff0ffc0fff0ffc0fff0ffc000005555ffffffff0000fffffffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 2, 3 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaaaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a000ff00ff00ff00ff00ff00ffffffffffffffaaa0ffffaaa0ffffaaa0ffffaaa0ffffaaaa00000000fafaaaaa000000000f0f0f0f0f0f0f0fffffffffffffffffcf00cf00cf00cf00cf00cf00cf00cf00ffffff00ffff0000ffffff00ffff0000
  | 2, 4 => 0xaaaaaa00aa00aa00aaaaaa00aa00aa00aaa0aaa0aa00aa00aaa0aaa0aa00aa00fafaeaeafafaeaea0000000000000000ffcceeccccccccccffcceeccccccccccf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000000000ff00ffffffffffffffffff00ffffff00ffffff00ffffff00ffffffffffeeee00000000ffffeeee00000000
  | 2, 5 => 0xff00fa00f000f000ff00fa00f000f0000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffffaa00ffffaa00aa00aa00aa00aa0000ff00ffffffffff00ff00ffffffffffffffff0000000000ff00ff0000000000ffff0000aaaa0000ffff0000aaaa0000aa00aa00ffffffffaa00aa00ffffffffffff0000ffff0000ff00000000000000
  | 2, 6 => 0xff00fa00ff00fa00ff00fa00ff00fa00fa00aa00fa00aa00fa00aa00fa00aa000f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffaaff00ff00ffffffaaff00ff00f0f0c0c0f0f0c0c0f000c000f000c000ffffffff00000000ffffcccc00000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 2, 7 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa00000000aa00aa000000000000ff33ff00ff33ff00ff33ff00ff33fffffffffffffffffff000f000f000f000fcccccccfcccccccfcccccccfcccccccf0f0f0f0f0f0f0f0f000f000f000f00000ffff0000ffff0000ffff0000ffff00ffffeaeaffffeaeaffffeaeaffffeaea
  | 2, 8 => 0x5555000055550000555500005555fffffffffffffffff0f0c0c0f0f0c0c0f0f0c0c0f000c000f0f0c0c0f000c000aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0aaaaaaaaa0a0a0a0000000000000000000001111333333330000111133333333ffaa0000ffaa0000ffaa0000ffaa0000ff00ff00ff00ff00ff00aa00ff00aa00
  | 2, 9 => 0xf0ff0f00f0ff0f00f0ff0f00f0ff0f0aa00aa00aa00aa00a000a000a000a00055005500550055005500550055005500faf0aa00faf0aa00faf0aa00faf0aa00ffffaaaaffffaaaaffff0000ffff0000ffffffff0000000000000000ffffffffaaa0aa00aaa0aa00aaa0aa00aaa0aa00ffaaaaaaff000000ffaaaaaaff000000
  | 2, 10 => 0xf0f0f0a0f000f000f0f0f0a0f000f000fffffff000000000fffffff00000000000ff00ff00ff00ff00ffffff00ffffffffffaaaaffff00000000000000000000ffffaa00ffffaa00000000000000000000ff00ffff00ff0000ff00ffff00ff00fafaeaeaaaaaaaaafafaeaeaaaaaaaaaff0000ffff0000ffff0000ffff0000ff
  | 2, 11 => 0xaaaaaa0000000000aaaaaa0000000000f0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c00000ffff0000ffffffffffffffffffff0000ffff0000ffffffff0000ffff0000fafaaaaaf0f00000fafaaaaaf0f000000f0f0f0fffffffff0f0f0f0ffffffffffffffffff0f0c0c0fffffffff0f0c0c0fafaeaeafafaeaeaaaaaaaaaaaaaaaaa
  | 2, 12 => 0xaaaaaaaaaaaaaaaaa000a000a000a00000000000ffff000000000000ffff0000ffffff00ffffff00ff00ff00ff00ff00cfcfcfcfcccccccccfcfcfcfcccccccc55005500550055000000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff00000000333300003333ffffffffffffffff
  | 2, 13 => 0xfcfcccccfcfcccccccccccccccccccccaaaaaaaaafafafafaaaaaaaaafafafafffff5555ffff0000ffff5555ffff0000ffffffccffffffccffffffccffffffccffffff00ff00ff00ffffff00ff00ff00a0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaaffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaa
  | 2, 14 => 0xfcfcccccfcfccccc0000000000000000aaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccffffccffffffccffffffccffffffccffaaaaaaaaffaaffaaaaaaaaaaffaaffaaf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f000f0f0f0f0f0f0f000fafafafafafafafafafafafafafafafa
  | 2, 15 => 0xffffaaaafafaaaaaffffaaaafafaaaaaffffffffff00ff00ff00ff00ff00ff00ffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ccccccccffffccccccccccccffffcccc000000ff000000ff000000ff000000ffccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000
  | 3, 0 => 0x3300000033000000330000003300cc00cc00cc00cc00ff00ff00ff00ff00ffffcfcfffffcfcfffffcfcfffffcfcffffffffff0f0f0f0fffffffff0f0f0f0fffffafafffffafafffffafafffffafaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0a0000ff000000ff000000ff000000ff00aaaaaaaaa000a000aaaaaaaaa000a000
  | 3, 1 => 0xcfcccfcccfcccfcccfcccfcccfcccfccffffccccffccccccffffccccffcccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaa0000000000000000fff0fff000000000fff0fff00000000000f000f000f000f000f000f000f000f0f0f0f000f000f000f0f0f000f000f000
  | 3, 2 => 0xcfcfcfcfcfcfcfcf0000000000000000fffffffffffff0f00000000000000000ffffccccffffcccceeeecccceeeeccccffffccccffffccccffffccccccccccccff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ccffccffccffccffffffffffffffffffffffffffffffffffffff000000000000
  | 3, 3 => 0xffff5500ffff5500ffff5500ffff55000000ffff00ffffff0000ffff00ffffffaaffaaffaaffaaff00ff00ff00ff00ffffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ffffffaaaaffffaaaafafaaaaafafaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 3, 4 => 0xaaffaaff00ff00ffaaffaaff00ff00fffffff0f0f0f0f0f0fffff0f0f0f0f0f0fff0ccc0fff0ccc0fff0ccc0fff0ccc0fffffffffffffffff0f00000f0f00000ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ccfcccfcccfcccfcccfcccfcccfcccfcffffccccfcfcccccffffccccfcfccccc
  | 3, 5 => 0xafafaaaaafafaaaaafafaaaaafafaaaaffffffff00005555ffffffff00005555aa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aff00ff00ffffffffff00ff00fffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000
  | 3, 6 => 0xf000f0f0f000f0f0f000f0f0f000f0f0aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffffffff00000000ffffaaaa00000000fffff0f000000000fffff0f000000000aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 3, 7 => 0xaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff0000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fcfcfcfcfcfcfcfcfccccccccccccccccffffccccffffccccaaaa8888aaaa88880000ffff0000ff000000ffff0000ff00
  | 3, 8 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffaaaaff00aa00ffffaaaaff00aa00ffffaaaaffffffffffffaaaaffffffff55555555505050505555555550505050f0fff0fff0fff0fff0f0f0f0f0f0f0f0
  | 3, 9 => 0x55555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500faaaaaaafaaaaaaafaaaaaaafaaaaaaa00000000ffffffff0000ffffffffffffff00cc00cc00cc00ff00cc00cc00cc00aaffaaaaaaffaaaaaaffaaaaaaffaaaafafaaaaafafaaaaaf0f00000f0f00000
  | 3, 10 => 0x5555000055555555555555555555ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa0000aaaa0000aaaaffffffffffffffffaaaaaaaaaaaaaaaaff0fff0fff0fff0fff0fff0fff0fff0f00333333003333330033333300333333fffff0f0fffff0f0ffff0000ffff0000
  | 3, 11 => 0xffffaaaaffffaaaaffffffffffffffff5500550000000000550055000000000000ff00ff0fff0fff00ff00ff0fff0fffffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00fffffafa00000000fffffafa0000000005ff05ff05ff05ff05ff05ff05ff05ff
  | 3, 12 => 0xaaaaaaaa00000000ffffffffffffffffccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffff0000ffff0f0fffff0000ffff0f0fffffffff0000ffffffffffff0000ffff
  | 3, 13 => 0xffffffffffaaffaa0000000000000000aaffaaffaaffaaff0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000fffffff0fffffff0fffffff0fffffff0aaffaaffaaffaaffffffffffffffffff55555555000000000000000000000000cccccfcfcccccfcfcccccfcfcccccfcf
  | 3, 14 => 0x555555005555550055555500555555fffffffff0f00000fffffffff0f00000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaaaaaaaaaaaaaaffaaffaaffaaffaaccffccffccffccffccccccccccccccccffaaffaaffaaffaaffaaffaaffaaffaaccccccccccffccffccccccccccffccff
  | 3, 15 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000f0f0000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccff00ff00ff00ff00ffffffffffffffffccffccffccccccccccffccffccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0fffcccccfffcccccfffcccccfffccccc
  | 4, 0 => 0xffffcccccccccccc0000000000000000f000f000f0f0f0f0f000f000f0f0f0f0ffeeccccffeeccccffeeccccffeecccc00003333000033330000000000000000ff00cc00ff00cc000000000000000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd
  | 4, 1 => 0xfffffffffffffffff0f0f0f000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffffccccffffffffffffcccc
  | 4, 2 => 0xffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffccccffffccccfcfcccccfcfccccc000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0
  | 4, 3 => 0xff00cc00ff00cc00cc00cc00cc00cc00ffffccccffffccccffffffffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaafffafac8c8fafac8c8fafac8c8fafac8c80f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f0000fa00fa00fa00fa00fa00fa00fa00fafffffcfcfffffcfcfffffcfcfffffcfc
  | 4, 4 => 0xffffffffffffffff0000000000ff00ff555555555555000055555555555500000f0f0fff0f0f0fff0f0f0fff0f0f0ffff0f0f000f0f0f000f000f000f000f000ffffffaa00000000ffffffaa0000000000000f0f00000f0f00000f0f00000f0fffffaaaaaaaaaaaaffff000000000000f0f0f000f0f0f000f0f00000f0f00000
  | 4, 5 => 0xffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaa00003333000033333333333333333333ffff0000f0f00000f0f00000f0f0000000005500000055000000550000005500f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000ffff0000f0f00000ffff0000f0f000003333333333330000333333333333
  | 4, 6 => 0xffff0000ffff0000ffffffffffffffffffffccccffffccccffffffffffffffff000000ff000000ff0000555500005555ffffffffffffffffffffffff000000ffffffffff000000fff0f0f0f0f0f0f0f0f0f0f0f0f000f000ccffccffccffccff0000000000000000f0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 4, 7 => 0xff00ff00000000000000000000000000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffaacc88ffaacc88ffaacc88ffaacc88f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffaaffffffaaffffffaaffffffaaffaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaffaaffffffffffaaffaaffffffffffffff0000ffff0000ffffffffffffffff
  | 4, 8 => 0xffff0000ff000000ffff000000000000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0fcfcccccccccccccfcfcccccccccccccaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000
  | 4, 9 => 0xffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f0000000000ffffaaaa00000000ffffaaaaccffccccccffccccccffccccccffccccffff5555ffff5555ffff0000ffff0000fffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00ff
  | 4, 10 => 0xffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000fffffffffffffff0ff00fff0ff00fff0ff00fff0ff00f000ff00f000ff00f000ff00f000ff00ffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0f
  | 4, 11 => 0xffffffff00000000ff00ff00c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f00f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffffff0fff00000000000000000ffffffffff00ff00ffffffff000000000f0f0f0f0f0f0f0f0fff0fff0fff0fffffffccccffffccccf0f0c0c0f0f0c0c0f000f000f000f000f0f0f0f0f0f0f0f0
  | 4, 12 => 0xf0f00000f0f00000f0f00000f0f00000f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f0ffffaaaaffaaaaaaffffaaaaffaaaaaa00000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 4, 13 => 0xffffffffffffffff00000000ffffffff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ffffcccceeeeccccffffcccceeeecccc00003030000030300000303000003030aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f
  | 4, 14 => 0xff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000ccccccccccccccccdddddddddddddddd00000000ffffff0000000000ffffff00fefeccccfefeccccfefeccccfefecccc55555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa00ff00ff0000000000ff00ff00000000
  | 4, 15 => 0xaaaaaaaaffffffff00000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff
  | 5, 0 => 0xfafaaaaaaaaaaaaafafaaaaaaaaaaaaaf0f0f0f0f000f000f000f000f000f000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000
  | 5, 1 => 0xff00ff00f000f000f000f000f000f000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 5, 2 => 0xffffffffffff00000000000000000000ff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffccccccffccccccccccccccccccccccffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ffffeeeeffffeeeeffffeeeeffffeeee
  | 5, 3 => 0xf0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000fafaaaaa00000000fafaaaaa00000000ff00f000ff00f000ff00f000ff00f000ffffffff00000000ffffffff0f0f0f0fffccccccffcccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 5, 4 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa00ffaaaaaa00000000ffaaaaaa00000000ffffffffff000000ffffffffff00000000005555000055550000ffff0000ffffccddccddccddccddccddccddccddccddffffffffffffff000000000000000000ffffccccf0f0c0c0ffffccccf0f0c0c0
  | 5, 5 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffaaaaffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaa0000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000
  | 5, 6 => 0xffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00fa00fa00fa00fa000000000000ff00ff0000000000ff00fffff0fff0fff0fff0ff00ff00ff00ff000f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000
  | 5, 7 => 0xff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a0000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f0f0000000f0000000ff00ff00fa00fa00ff00ff00fa00fa000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 5, 8 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffff00ff00ffffffffff00ff00ffaaaaaaaa00000000aaaa000000000000ffff0000ffff0000fafa0000fafa0000aa00aa00a000a000aa00aa00a000a0000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000
  | 5, 9 => 0xffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccfcfcfcfcfcfcfcfcfffffffffffffffffffff0000f0f00000ffff000000000000ffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 5, 10 => 0x555500000000000055550000000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000ff00ff0000000000ff00ff00ff00ff00ff0fff0fff00ff00ff0fff0f
  | 5, 11 => 0xffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 5, 12 => 0xafafafafafafafafafafafafafafafaff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000aaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff0500ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff
  | 5, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffffffffff0fff0fffffffffff0fff0ff000000ff0000000000000000000000faaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa000000000000000000000000555555550000000055555555f0f0000000000000f0f000000000000000000000000000005555555555555555
  | 5, 14 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaafffff0f0ffff0000fffff0f0ffff0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafa
  | 5, 15 => 0xfff00000fff00000fff00000fff00000ffffffffffffffffffffffffaaaaaaaa00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaf0f0f0f0f0f00000f0f0f0f0f0f00000fafafafa00000000fafafafa00000000
  | 6, 0 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000f0f0f0f0000000000000000000000000fffffffffffffffffffff0f0fffff0f0ffff0000000000000000000000000000fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffff00ffffffffffffff00fafafafafafafafa0000000000000000
  | 6, 1 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000f0f00000f0f000000000000000000000fffafffafffafffafffafffafffafffaffffffff00000000aaaaaaaa00000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201805301003000c02004003
  | 4, 0, 0 => 0x1012044004020090180540381003c004038070040040100b034004030020180040100b028004020090040040200700c004
  | 5, 0, 0 => 0x480d0682800140e01c0607000501c270701f0994070480d0940050200708801001424020070880d5050040482300140801c22084005080070181c0014070041f078005010120341606140e074060700050101206c1a00140704819058185020170341605541401012028135
  | 5, 0, 1 => 0x10320181c00140801c310040050b8070c01c00140801c060142f50b807048010014240b8070480d5020070881b00142e01c12084005020070041f001408030090180050b8070342d00140801022034005050040b00a00140801c120440050202b01c010014080a81c0a4155
  | 5, 0, 2 => 0x38071080a00140801c410340050b8400281c0fd42e01c1206c00501c3e0281c0f54040f00d0580050200702c0a0014080880d0ec0050200707c3a00142e010120340050b8350281c0cd40801c010e400501c38070370d940e018100700050b8070480a04d4080d434058335
  | 5, 0, 3 => 0x2007004160fd4070e01c07c3650b8120343b001424038070181c5020070480d11d40801c0b03400501c121181611540c03807018005038070480d0014070880d078005050040480d0014081001b0583f5020070044400142e05c0a070155020070344300142e01c1208c005
  | 5, 0, 4 => 0x10121500d0014080100107c00514c350281c0cd45201c1203400501c121441c1414040480d13c0050200713801001424020070041f501c12134160d9407008060700051300e01c0600140801c010002f501c4b0281c1294041240105800501c480281c0cd42e01c2c028005
  | 5, 0, 5 => 0x1c5c0480a01542e01c1203400501c490341616d45a01c0105800501c121641c1294040480106800502035034160cd424010120341a5038060703b00142e01c060703f501012068210014071600d0583650380707057001404048560280050100d0682d0014071540d058335
  | 5, 0, 6 => 0xe1000607000502040034160fd407170120340050b8071900600140801c0d18c0050200107c3b0014040480d18800501c121841c1814040485603400501c5f0701f1794070181c174005
  | 6, 0, 0 => 0x80480a0ec051b5800020070480d1b00060000c010120181a001800020171ac1c058156000071540a0706a0cd800020070181c07c006000081a44006c16001800020420281f0ec0060000805c0a07016055800020070480d13c006000240b8120281c0ed80001c580181c058366000681600a070160d98000900801c1219c166000660b8070480600180019424020070181f6
  | 6, 0, 1 => 0x801c1c15c000bd800020750480d0580060000801c0d0041f0018000207401c060703f60004c038070480a00180001c121cc1c1a83660000801c060707200180002006070160ec3f60000802871070160cd800020070480d1c00060002e01c120286f0018001680c01c060580060005a01c060701a001800168070480d0580060000801c121a8210018000900801c6e0181c6
  | 6, 0, 2 => 0x8201c121cc1c059800204080d40a070166000800b8120741c0018000900801c120346a6000080480d0ec001b5800020121fc0d0ec00600024168070181c059800020350181c058336000071f87d070161818001f0071080a0580060007b0487a070161e5800020070480d058796000081e006070160558000200c01c1f15c0060000704877070160d9800020070480d1d8006
  | 6, 0, 3 => 0x801c1221c1600180002007048540340060000801c12034860018000200713885070006000081000a070390fd800020070a81c07c00600024020070701f15d800020070701621000600007124060701616d80001c830281c0583660000801c120046a0018000200c0181f0ec0060000716073070160d9800020120341f0ec006000080181c0ec000bd800020070f806070006
  | 6, 0, 4 => 0x801c900281c0cd80023c0801c120340060006601c120282500180001c8e0281c0580060000801c060703f23580001c121cc1c0d88c60000822c35028160cd8000208a0281c058336000081a4070041600180001c890181c0580060000801c4e0705700180002007048880580060002e01c120181c0018000b8680480a0700060000801c060041f00180001c580281c1a8366
  | 6, 0, 5 => 0x801c061bc1f00180001c73070160b4366010490740607016001c00208071600a0701660000801c01058000cd8000204e0181c0ec0060007c01c1203416001800020070480d2540060000801c0d0682d0018002500724c0a05800600007048480281c00180002007048212480060000801c160842d001800020072440a05805600024020060701f0ed8000b8070480a0705b6
  | 6, 0, 6 => 0x801c06070390018000b8070481c26c00600008010120346a0018000202b01810070006000071080a07c1e00180001c550281c0cc2f600008030070880a001800020350281c1a83360000801c120589a001800020061c41c07c0060000801c0607099001800020072600d0580060002e048970281c00180025807048510700060009401c120341a001800010120280d068006
  | 6, 0, 7 => 0xa001c120281c0018000900801c0d0582d60000801c910341600180001c490281c1a85b60000801c9f028160cd8000b80704873070006000070181c0581e0fd800010120289e068006000071600a070362318080b8070181c0003370000801c122741600180002007270060700060000810006070160fd80001c5c04806070006000070480a078051b58000200704856028006
  | 6, 0, 8 => 0x801c1229c16001800020072980d0580060000c01c121cc160d980001c121cc1c068366000660b8070282d00180001c120e01c0583660000801ca50181c00180002007004160b40060009401c120281629180001c120701628c6060000801c1206821001800010a20480a0680060000801c1702816015800030071540a058336000071540a0701a0cd800020a101012034006
  | 6, 0, 9 => 0xc01c0607c1e0018000487a070160ec796000070480d07c1e001800020ac0401c07c006020070401c07c00099c0001c120341e0006d6000070487f0341e001800020680181c07c0060000c0100a0682d001800020070480d000ab60000805c060701605580001c120281c0940060007b2987a07016001800020070181c058aa60000805c0a070a90558000b807048a8070006
  | 6, 0, 10 => 0x40480a070b1001800050040481c2c00060000801c1206c6a00180002007034af0580060000704873070ae0d9800020070181c07c5b6000080486b070151b58001d0070487a07079600024020070480d0698000000e01c060700050000801c17034160018000b8071600a070006000ad01c0a0702d0018000900801c120582160000801871070160cd8000b80712406070006
  | 6, 0, 11 => 0x121f8b907016181800030071600a0583660002e01c122e01c1818002dc1401012028006000071600a0701a0d980001c121f81c07c606000080480a070162d980002007034b50b4006000040480a06800015800020400281c1a83f60000e01c12070b00018002d0071240a058006000b301012034160018000200704801068006000070487e070601b5800020072c806070006
  | 6, 0, 12 => 0x801c06070c00cd800020072fc1f15c0060000801c3807037001800038120281c0ec00600007138060701e001800010be0181c0580060000801c42028bd001800020402a01c0583f60000801c0d1f41600180001c12034bc0780060002e01c120281c0fd80001c7e0181c07c0060002401c060701f07980002004034160b4006000070481c058bb00180001c490281c16cba6
  | 6, 0, 13 => 0x140480a0702800180014c120d40a070006000071600a070ae0d9800020170281c1a8156000241982e01c120298000202b01c4202800600008030070880d001800020070480d310006000240200704801059800020070181c30c0060002e01c0a0702d00180002007048c2004006000080d40a070330bd800020170a81c0581560002e01cc10181c00180001c121f81c058606
  | 6, 0, 14 => 0x805c0a07029055800030071240a0585b6000071240a0701a16d8000b8070480a0703d600007048550341600180001c530480a07000600008010120341a00180001ca61e81c0587960000803035028160cd8000200404816084006000080d40a0701a0cd8003140801c0607000600024030040480a069800020070480d1880060000801c121580d0018000b812070b00ec006
  | 6, 0, 15 => 0x80302b01c060018000900801012034166000080ac070480d0018000b8070f806070006000071700a0702d00180032c493281c0580060000801c12034c9001800168070701615c00600008320070181c00180002007048220340060000c0b8070480a0018000200731c0a07016600007048c6070160018000000801c0107c0050000801c1b0582d001800020070480d2f4006
  | 6, 1, 0 => 0x40480a070d20018000b8073441c0b40060002e01c123401c00180016806070160ec0060000c0101202862001800020070181c07c3f6000080101200416001807010060701f0003670000801c12034cf0018000201401c120281360000801cce0480d0018000200a3341c0581560000801c060703f1b58000b8070480a330006000070480a0705d001800020070181c0a4006
  | 6, 1, 1 => 0x832c12354160018000201c07c570ec0060000801c06070160fd8000b80704864028006000240202b01c060718001d02e01c12034006000070480607025001800020070481b068006000690b8070181c001800020120741c3506d6000081a01229c160018001687401c06070006000070480a1841c001800020120346a0ec0060000801c1234c160018000902e01c120281c6
  | 6, 1, 2 => 0x801c060700037d800378070480a0704a60002e01c06070000cd800020120343b3740060000801c0607016371800020070480d0581860000836c0a0701605580002007048da06c00600007048d9070160d98000200c1000a0583f60000e048400281c001800020400281c0683f60000c01c5c0480a001800360070480a0701660002e0480a070d7001800020073581c058006
  | 6, 1, 3 => 0x2e01c120281c395800020073900a07c006000080301702816055800020170281c0681560002401c5c0480a07180038c14010120280060000832c120341600180701006070160d833700007010120341a00180002007048d50580060000801c123880d00180001c490281c0585e600024020070481b059800020073840d0583360000801c2a0702900180002007048e0070606
  | 6, 1, 4 => 0x2e01c060702d001800020070480d3b800600004048ed0281a0018000200721c160b4006000080281c058ec0cd800020070480d058eb60002e01c121080a0018000b8ea0480a0701560002e01c12028003a5800020070880a034006000070181c3a01e001800020070181c39c006000080486b070a905580002012034b90580060000801c06070e6001800020120d40d058006
  | 6, 1, 5 => 0x120281c058f60018000b8070480a3d4006000071541c058b00cd80002007138060700060000801c12034bc0018000207401c0d0b4006000f401c121e81c0598000b8070480a3cc0060000801c123c8160018003c4071701202800600008034160b43b00180001c06070163c00060000e0480a0741c0018000302e01c12034006000070487e070ef181800020070480d058006
  | 6, 1, 6 => 0x550281c0583b0cd800020070480d0146d60000801c7f0880d001800020071080a0e40060000801c420341f00180001c120346a0780060000801c380701f001800020040481b058006000fa020400281c059800020070181c0e43f60000716038070160d980001c123e41c0583660005a10006070160018000201401c1208c0060000801c06070f80018000b807048f7028006
  | 6, 1, 7 => 0x70281c058ff0cd8000207401c12084006000121cc1c0583b0d980002007048fe070c06000080480d0683b0018001d0071540a0703360000803007018fd001800020070480d3f4006000070701f15c1e00180002012058210ec006000073f00a070160cd804124060401c058007000fb01c060701f0d9800020691000d0580060000c0b807048060018000b87b0480a070006
  | 6, 1, 8 => 0x660b807048b00018000902e01c120181c6000650b8070480a001800000040480d068005000060701f0ec1e00180001c121e81c07c7960000801c220341600180001c1240c1c0586060200703406058000cdc0001c0a4081c0583660000801c120c40d0018001d00704873070366000070487a070791b58004040717c1c07c0060000801c420281640180001c121f81c1a8606
  | 6, 1, 9 => 0x240207401c1203580001c121e81c0587960000c01012068b000180002007049070580060008f0900801c1203580002007048060146d60000801c0607106001800020074140d0580060002402012034160ed8000900801c06070fd6000070281c0b42500180001c1217c1c0585e6000071601c058b00d9800020071080607c006000080480d05904001800020ea0181c07c156
  | 6, 1, 10 => 0x70487a07016179800020070480a014c060005a100a807016001800020070484d0580060002e01c123281c0018000207401c120040060000801c4e2a01c0018001600a070160ec3660000801c063cc1f001800020070480d4240060000801c06071080018001982e0480a0ec00600007124ca0701616d80002012004160ec006000080300701839001800020070480d0e4006
  | 6, 1, 11 => 0x2e01c120281c1e58000201401c2c02800600024020070181c0e58000b8070480a0710e6000080d41c058b00cd800434070480a058366000071240607016179800020070181c43000600007428060701f00180001c0d0582d0780060000801c1242c1c395800020070480d0590060010a05c0a07016055800020070181f3d40060007401c580281c0d9800020070480a2a4056
  | 6, 1, 12 => 0x5c0480a07000055800020070181c454006000071241c058b016d80001c7e070160b460600114124060701600180044c071240d0580060002e01c120280d001800090a001c120281c60000801d1200416001800030120281a0a0006000081ec060701f001800038070480a0700060000c01c120282500180001c120281c44400600008049100701600180043c120281c058006
  | 6, 1, 13 => 0x81d0040480d001800168400281c0583f60000801d1905857001800020070181c1a83f60011801006070160018000202b01c1c15c00600007048160841e001800020740d40a0703360000801c4e0281c0fd8000200705c0a070c06000081a012034160018000b8070481c2c00060000801c12034a9001800020070480d000c06000070181c45c1e0018000200704816458006
  | 6, 1, 14 => 0x2e01ca20480a001800468070487e0701660000801c120341616d8000b807048fe0700060002e0480a0703b0018001d0071240a0705b60000801c06070e8001800020070486705800600065020070181f0018002dc2e01c12028006000490281c0583b16d80001c120341a07800602004018100701f001c000b8070480a2780060002401c120281c09580002007018bf07c006
  | 6, 1, 15 => 0x801c060711e00180001c0a0701647436600008470070181c00180001c121f80d0580060005a01c060701f001800090070480d0581e6000070491b0281c0018000302e01c0a0b40060000c01c121f81618180001c121f81c0686060005a01c06070001b58000202b0181c0ec006000071600a070370d9800020071b806070006000080480d058280018000491b028b9070006
  | 6, 2, 0 => 0x2e01c12034160018000207401c1206c0060002e01d240480a001800020070181c07c7960002e01c1248c1c001800168070181c058006000080481b0583b001800488071240a0701660000801c12034440018000200a070164843f60012001c12034160018000211f0d40a07033600007048010581e00180002040070162c03f60000717012070b00018000b8072600a070006
  | 6, 2, 1 => 0x805c1c058b0055800020070181c07c5e600008284070480d001800020070282d0146d60000801c1c07c57001800020741000a0703f60000801c0607127001800020071080a0583f60000801c0607126001800020070340607c0060000828840028160fd8000b8070480a0000560000801cd30582d0018000902e01c0a0702d60000801c1203400495800170120281c0ec006
  | 6, 2, 2 => 0x41244202816001800020b701c0607c006000074ac0a070160cd800020070189e07c0060000801c12034dd0018000212a0480d0580060002e01c121bcb0001800020170289e0581560000801c320181c0018000b80713806070006000070181c4a41e001800020122e41c218606000c50900801c060718000b8072980a07000601c040480a05836015c00021280281c058336
  | 6, 2, 3 => 0x801c0d0b4001b5800020071fc0d0b4006000240302e01c12029800020070480d4c00060002e01c170281c0018000b8074bc0a0700060000801c124b81c059800020070181c4b4006000081d0170281c05580001012034160780060000801ca20181f00180001c0a070164b05b60000736c0a070160d9800021140181c07c0060000801c58034160018000d40a07016078336
  | 6, 2, 4 => 0x801c0a070164d18004cc070f80a070006000081000a0703f2358000200c01c060583f60000e01c120181c001800020070181c0683f60000801c12034160fd8000b80712c0a0700060000801c124c816001800020070341f0b400601c040480d058000d9c000202e01c12034006000080181c3b83b001800020070480d0008c60013101c12028160158000500404806070006
  | 6, 2, 5 => 0x4048490341600180001c550281c0cc6d60005a01c0607039001800020074d806070006000070481c059350d980001c490281c3105b600024020071080a07d800010120c80a0700060000801c1c3f45700180001c1209c1c0582660000801c12034920018000b8070481c15c0060002e01c0a1f41c0018000ac070181c078006000080ac400181c0018000b80704885070006
  | 6, 2, 6 => 0x70481b0581e0018000b8074dc0a0700060000801c1207c2100180001c121cc1c0d86d6000550d40a070160cd80001c550281c07c336000e30b8070480a001800428121ac1c0581560013101c1203416001800020070181f0000560000801c421380a0018000b807028f30b40060000801c12084001b5800020070487f0840060000c010490181600180001c121e81c1a8796
  | 6, 2, 7 => 0xc0b8040480a0018000200901c06070006000071540a070160cd800020072610b0700060000702827070160cd800030040480a0008c6000084e0070480d0018001000a070160783f600000020070880d00140002006070fd0ec0060000801c060711700180001c121cc1c07c3660000801c3c034160018000200c01c0107c0060000803007018000bd8000b8120181c0ec006
  | 6, 2, 8 => 0x801c12004001b5800020070487f004006000240200c01c0607d8000900801c120341f60000801d3b0181f001800020070486b070c06000071553a070160cd8000900801c120346d600024020070487f03580001c121cc1c058366000080ac1d0181c001800020070703915c006000040480a058360158000200a070164e40060000801c1205821001800020740480d0ec006
  | 6, 2, 9 => 0x8010420281f0018002cc040181c07c006000071540a0713e0cd80001c12034460580060000801c120041f0018000ac0e01c0607000600008030071380600180001c580281c0d86d6000170281c0581e055800020070484e034006000074ac0607016001800020070281f4f40060000801d3c0701f0998000900801c06070e76000081000a070162a980001c121e81c4c0796
  | 6, 2, 10 => 0x801d070582d0018000b9410480a0700060000801c120041600180001c12070b0094006000040480d058000d9800020075000a070c060000e01c0a0181c001800020040480a0146d6000082e47d07016181800020070480d2b8006000071600a0701f0d980002007048c2034006000fa020070181c059800020070481c0593f6000080181c0e43b0018000200701816014336
  | 6, 2, 11 => 0x801c12518161158000200704945058006000080d40a070331b5800020070181c510006000fb01c12034160d980032c490181c05800600008050070480d0018000480a0703b0940060002e01c123b40a00180001c121e81c1e54360002402007138060718000b8070480a070506000071600a070160d98000b8070480a508006000750480d0581e00180001c7a070160b4796
  | 6, 2, 12 => 0x8030040181f0018000214b01c1202805600008010120341f001800020071080107c006000070480a07016529800050040281c0b40060000801cce0481b001800020350281c07c336000ad01c120281c001800020070181c5240060000801012034001b5800011480480a07000600008010121fc0d001800020070480d51c0060200703401058000cdc0001c490281c058aa6
  | 6, 2, 13 => 0x71540a071090cd8000b8cb0480a0700060000c01c121e8161e580001c490281c07c5b6000070487a0701a1e5800168070181c1a80060000e01c0a0702d00180001c550181c07c00600008338400281c0fd80001c0609c1c07c0060002e01ce10281c0cd80032c490281c0585b6000071240a0705b1b580002007530060700060000801c0607129001800020120d434058006
  | 6, 2, 14 => 0x801c4e0281c4398000b812028b90700060000801c120d016001800020170281c3241560000801c93034160018000b8120d40a070006000080481c0594f00180001d0a0480a058056000083a8120341605580001c1209c1c05860600012034160ec1e001800020070181c538006000070181c3f41e001800020350281c0583360000801c120354d001800020070480d2d4006
  | 6, 2, 15 => 0x852c070480d0018000b8070480a0700060000801c0a0041f001800020070181c0015360000801d3742c1c00180001c121f81c2186060200701801058000cdc0001c490281c0585b6000071240a070ee16d800194240b8070480a6000070281c059520018000200704951034006000080d53a070160cd800021500281c0580060002e01c1c2c02d0018001d0070480d078006
  | 6, 3, 0 => 0x801c490041600180001c0607039078006000000b8070480d00140001d0a0480d0580060000801c1206c001b580002007019190580060000c038070480a0018000b8070493a070006000080ac070181c0018001d0070487e0706060002e0281c0b43b0018000b8070486b0700060000c050040480a0018000487e070160ec606000080281c05955055800010120281c001546
  | 6, 3, 1 => 0x81000a0701f0fd8000207b0480d0580060002e01d400281c0018000302e01c122c0006000070481c0595a1e5800204071540a0701660000801ced0181f00180056407048190580060000801c1203416291800020070480d560006000081000a0703f1b580001c550181c0583360000701827070160cd8000b807049570700060000801c1206c1f001800558070181c058006
  | 6, 3, 2 => 0x81000a070160fd800564040480d0580060000c0b8120283b0018000b8070480a57800600007170120281c001800030040480d06800600024038070480a0718001a42e1000a0700060015d020170281c059800168071080a05800600008570120281c0598000101256c0a07000600004048420281a0018001a0121cc1c05836600024050040480a071800168070181c0583f6
  | 6, 3, 3 => 0x801c1c058570fd800010120281a3d4006000082e4060701f001807010120281c0004a7000080d4060701f001800020170281c07c1560000801c4207cb00018000902e01c12070b060000832c060701f001800020170281c0546d60005a01c060715f00180002007048160e800600008038070181c0018000b807048590700060000801c0d1a82d001800020122e41c1806d6
  | 6, 3, 4 => 0x160020070480a1b5800020350281c4243360002e01c123441c00180002007139230700060000801c120287601580002007048b00146d6
  | 7, 0, 0 => 0xb30b8070480a0700070000c0b8070480a058007000070481c05857078007000070287d07016078007000085880a070165840070000801c120280d0006d70000801c121fc0a03400700008048ed028160ec007000fb01c120181c0583670000801c120281c07c797000fb1a0120281c058367000080500704806070007000740b8120281c0ec0070005a01c120281c058007000080481c2c03b374007000081987401c12028007
  | 7, 0, 1 => 0x801cb8070160b46070000801c0a0702d0008c700007010120701a2c00070000801c121f81c05860700008030070280607c0070000801c120280d07c0070002401c120287e0701670000801d650181c058007000081d007048ed0280070000801c12590162c00070000801c120281c0016370000801ce1070162c033700081020070181c0580070000801c120181c51c0070000801c0a071300b400700000020170281c058156
  | 7, 0, 2 => 0x801c0a070160b43f7000070480a070c407800700007049680281c07800700007028f30582d0780070000801c120281c0587970000801c120181c59c00700008030a101c12028007000070480a0701a5980070000803007048a80580070000801c120281c0590e70000801c122a01c0680070010101c1217c1c058007000080b8070281c0b400700024020070481c0589b7000083a8070480a0580570000832c12070162c0007
  | 7, 0, 3 => 0x82dc070480a0006d7000083840a070160ec337000085b4070480a0700070002e01c121380a070007000070480a07129078007000085b0071080a0580070000801c12034163d4007000c50900801c120281c70002402007048730701670000801c120289e0006d70016b01c490281c0580070000801c121cc1c2b800700008048b9070162c0007000080480a0716a0ec0070000804835070162c00070016901c120281c058007
  | 7, 0, 4 => 0x70480a071730780070000801cd10706a0b4007000080312a0480a058007000650900801c12058b070000801c1202972058007000120181c0583b0780070000801c125c41c058007000083a8120281c2a41570000801c120181c5340070000801c060701f0006070000801c125c10b0700070000801c120296f0580070000801c120c80a0700070000801c120181c2d4007000b701c040480a0680070000801c120281c5b8007
  | 7, 0, 5 => 0x801ca20480a0006d7000b3010120281c1880070000803007124060580070000801c490181c0680070000801c121240d058007000070480a07062078007000040480a0701a0ec0070000801c121080605800700008588070181c058007000080480a2e41c2180070000801c120281c5d800700175020070480a058007000083a8120181c058157000085d0070480a05800700008030070480a3740070000801c120289e07c007
  | 7, 0, 6 => 0x801d7e0281c058337000085f4071380a07000700008030071600a0580070000801c580281c0680070000801c120281c5f00070007401c120181c078007000070480a5ec160780070000801c06070165e80070000801c120281c0585e7000240b8070480a0701670000801c1202979058007000081a4071380a070007000082dc070480a07c0070000801c120281c5e0007000081d0073840a0703370000801c1202816001777
  | 7, 0, 7 => 0x801c12071822c000700024020a101c120281c70000801c120281c4b40070002402007048a8070167000080181c0583b6040070000801c120181c60000700008070162c02d0ec0070000c01012028160780070011a02007048b80701670000801ca20480a07c007000081d0cb0480a0700070002402007028060701f700069168400281c0580070010101c121e81c058007000085fc7b0480a070007000081a4070181c1a8007
  | 7, 0, 8 => 0x801c12070bc2c0007000081d007070b00b40070000801c12018f30580070000801c0a1f41c53800700008030070282d0006d7000080480a0703b1c80070018401c121e81c0587970000852c0704806070007001830b8070480a0700070010101c490181c05800700008030070480a4c0007000083a8070480d058007000081d012028b90700070000801c4e0280607000700065090080480a0583b7000081d0120d40a070007
  | 7, 0, 9 => 0x8030070281f0b40070000801c4e0281c000337030070101202816000368000080302e01c120280070000801c123f81c05800701c040480a0701a0003680000803007048b805860700065090081d0070480a700008030070480a0008c7000070480a0701a0a00070000801c122e01c06860700008450120281c0580070000801c126180a058007000fb01c121cc1c05836700008614070480a0580070006523c24020070480a7
  | 7, 0, 10 => 0x801c12028160d8057000140b8070480a0700070000801c12018163d400700007428120281c2a40070000801c122e00d058007000080486b070160ec00700008030070480a0583f70000801c060706a0003370000801c120281c0683f70000801c126201c058007000070480a070c9078007000fb01c120281c1a83670002402007124060701670008f020070480a07000700024020070480a070dd70000801c120281661c007
  | 7, 0, 11 => 0x81d00a0702d0ec007000081d0070486b0700070002e01c120281c51c00700008638cb0480a0580070000801c0a070165540070000801c1207016634007000080493a070160ec0070000801c120281c6300070000801c120281c0018b7000080ac121000a070007000000b8070480607000600007428120181c05800700024020071600a0701670000801d8a0181c0580070000801c580281c2b80070000801cd107016624007
  | 7, 0, 12 => 0x801c121fc0d05800700024020070480a071307000081d0070493a07000700008640120281c0581570000801c121000d0580070000801c1263c1626c0070000803007304060580070000002012034160ec006000085b0070480d0580070000801cc10181c0680070000801cc10480d05800700000020070181c3f4006000240b8070480a070007000070481c1a8b00780070002b01c120281c078007000080480a070bc0ec007
  | 7, 0, 13 => 0x5a01c120281c0e40070000801c12029950580070000801c124d80a070007000081a40a070164840070000801c060401c07c00700008650070480a0580070000801d930181c0580070000801c12028000146d7000000207401c120340060000801c126481c058007000081ec120181c05800700024020070281c0b46d7000081a440070162c000700191020070480a05800700007338120281c0780070000801c125180d058007
  | 7, 0, 14 => 0x1840487a070160ec0070000801c120281f0000570000804999028b90700070000801c0a071980b400700024020070281c07c2d70000801c12058b0001977000b3020070181c07c0070000801c06070160003f7000240202e01c120281c70000803012058b00ec007000080481c068b00ec0070000c010121240a0580070000801c493281c0580070000801c12070fd2c00070000801c120281c0599670000801c120281c3506d7
  | 7, 0, 15 => 0x8670120281c058007001841d0070487a070007000fb01c580281c0583670000801ca60281c0006d70000801c4e0281c0b4007000081d0075000a07000700008638070480a0580070000847c120d40a070007000080307401c122c00070019b020070480a0701670000801c121080a1a8007000083a8120281c1a815700008668120281c058007000823ec070480a0701670000c4c4070480a058007000120281c1a83b078007
  | 7, 1, 0 => 0x801ca60281c07c00700008030070480d1a8007000240200730406070167001a301c120281c058007001a201c120281c05836700007048ed028160780070000801c121bcb00006d70000801c12029a105800700008680070480a058007000081a4a21000a0580070000801c060706a0b40070000867c070480a0700070000801c1203416000367000080480a070166780070000801c0a0719d0b4007000081a4070181c0583f7
  | 7, 1, 1 => 0x801d1f0480a070007000070480a1e81c0587970006502007048060580070000801c121bc1f2c00070000801c0a071a70b400700008698120741c05800702004048060401c0580080000801da50480a058007000081a4741000a0700070000801c12018bf0580070000801c126640a070007000080481d07016000d47000081a4071080a0580070000801c126901c0586070000801c0a070ae0b4007000080480a070fd0ec007
  | 7, 1, 2 => 0x80ac120281d0700070008f0900801c12070b07000120281c0ecdd078007001b0020070480a0700070000801c12071af2c0007001ae01c120281c51c0070000801c12071ad2c0007000076b006070160780070002402012070162c03b7000fb01c120281c0d88c700008049ab0741c05800700008049aa070166a400700008030740480a0ec0070000801c12028f31a800700000020070181c0e40060000801c120281c001a87
  | 7, 1, 3 => 0x8048d1070160ec0070000801c126dc1c0580070000801c12070392c00070000801c120286a3d40070011301c493281c0580070000801c4e0181c05800700008049280281c058007001b6020070480a070007001b502007049b4070167000746cc070480a070007000240207401c12070b07000240200c01c120286d7001b201c120281c0680070000801c170281c0006d70000801ca60281c0580070000801c126c40a070007
  | 7, 1, 4 => 0xb3010120281c0006d700024020070480a070e770000801c123b5680280070000801c12070166ec0070000801c12071092c0007000240200c01c120281f70000801d480480a0700070000801c12029ba0580070000801c170281c07c00700004048400281c0680070000801c420281600033700007428120281c1a800700024020070480a0702f70000801c12028166e4007000080480a070166e0007000073840a07016078337
  | 7, 1, 5 => 0x24021bf01c120281c7000b3010120281c07c0070000801c12070166f8007000120d40a07016078007000086f4120281c0580070008f090080480a0703b70002b038070480a07000700008030070484e0280070005a01c120181c05800700008049bc0281c058157000070492b0281c0580070000801c120181c1b0007000fb01c0a070160b436700008050070281c0b4007000081d007048d1070007000cb0480a07016078007
  | 7, 1, 6 => 0x80480a1bc160ec0070000801c0a1f41c0006d70000803007344160b40070000801cd10701a0b40070000801c124ec0a05800700007070162c02d0780070000001c120281c094006000fa020070480a0701670000801dc0070160b4007000080480a070390ec0070000801c12028160143370000803007048061a800700024020740480a0703b7000081ec120281c1a800700012028b9070160780070000801c0a0702d51c007
  | 7, 1, 7 => 0x18401ca61e81c058007000081d0070480a1bc0070000801c0a1f41c07c0070000803007049c40580070000c01012028160003670000801c171ac1c0580070000801c123281c0585b70000870c070480a0700070000801c123641c058007000080480a071090ec00700008708070480a07000700065090070480a0581e70000801c120281c7040070000801c170281c0580070000801c12070570006d700008030070480a2b8007
  | 7, 1, 8 => 0x24021c701c120281670000c1d41202816078007000fb0b8070480a0700070000801c06070000cc2f70000801c0a070167183370000801c120181c058797000070480a070ee0780070000801c120281c059c5700101020070181c07c00700008028b91f41c058007000081a40c01c060580070000801c120701f15c007000081a4070181c068007000081a4070480d058007000081000a0701605433700024020070181c07c007
  | 7, 1, 9 => 0x801c120340605800700024020070484e0281c70011301c49070162c00070000801c122141c0580070000801c42028160b40070000801c120281c7240070002e01c120281c2c0007000083a80a070160b41570000a070160b43b078007000070486b070160780070000832c120281c3100070000801c12029c80700070000801c0a0714d0b40070014b01c5c0480a0700070002e01c120281c0940070000801c0a3cc2d0006d7
  | 7, 1, 10 => 0x1c12034160780060000801c12070a92c00070000801c120281c0015470200701006070160003380000860c070490b0700070000801c12070b0000c070000801c120701615c007000070480a0701672c0070002402007048060706a70000801c0a1f41c05800700065020070480a1a80070007401c0a0702d07800700008048060703b0006d7000070493a070160780070000801c127280a0580070000801c0a3cc1f0b4007
  | 7, 1, 11 => 0x801c060701a0003370000801c1203416000337000fb030070480a058367000081a012070162c00070000801c120281c73c007000fb01c120281c068367000080301401c12028007000cb048490281c0580070000803007034160b40070000801c120281c73800700024020070480a070ae70000801c120281c7340070000801c127300a070007000081e0070181c05800700024020073441c0582d70000801c120181c0585e7
  | 7, 1, 12 => 0x8200740481d070007000070481c068b0078007001131240a070160ec007000080480a0703b7500070000852c070281c0b400700008030040480a0006d7000240206901c060701670000801c120281c74cc0700008030070480a51c0070000801dd20701f2c000700007384550281c0583370000801c1202816744007000040480a0741c06800700008048060701f0ec00700008740120741c058007000080300701816000337
  | 7, 1, 13 => 0x113020070480d058007001131d0071240a070007000080480a070a90ec0070000801c125300a0700070000801c120281c4a4007000080480a0703b000c0700008030040480a07c0070000801c12029d6058007000082dc070480605800700007048550281c0006d70000801c120189e0580070002402007049d5028167000081ec120281c4c00070000801c120181c2180070000c01c12058b00780070000801c125a00a070007
  | 7, 1, 14 => 0x74280a070160b40070008f0200704806070007000691000a070160780070005a01c120281c1a80070000801c0a070167600070000801ca2048060580070000801c120281c5cc0070000801c0a0582d3d40070000001c121f81c0586060000801c120281c75c00700012154350281c05800700007048550281c07c0070000801c123281c1a80070000801c12070162c05b700008450120181c0580070000801d370281c058007
  | 7, 1, 15 => 0x83a8120281c0681570000801c12034160000570000801dda0281c058007000240201401c120281c70000c0480a0583b078007000fb01c120281c2b8367000120281c0683b078007000070480a070fd078007000960b8070480a07000700008030070480a534007000081d0680480a0700070000801c120297b05800700008030070480a2d4007000000b8070281c0b4006000661d02e01c12028007001d901c120281c058007
  | 7, 2, 0 => 0x7048550281c058007001df020070480a0700070000c1d0070480a078007000070480a09c1c05800700008030070481608400700024020070480a0714770005a01c122a01c0580070000801c120281c778007000080300724c0a0580070000801c0a0701677400700008770120281c058007000070480a0701676c0070000801c1256c0a0700070000801c121080a06800700008030ea0480a05815700024020070181c058337
  | 7, 2, 1 => 0x801c0a070167940070000801c120281c1a87970000801c120281c7900070000801c0607016001e3700008030070480d068007001e2020070480d058007000070487e070162c00070002401c12070162c01e70000803007018160b40070000801c060701a0b40070000801c12034160b400700008784120281c058007001e00480a0701a0ec007000081ec0a070160b400700007010490181c058007000080480a070160ec5b7
  | 7, 2, 2 => 0x801c12028f306800700007048d107016078007000080314b01c12028007000070480a1f81c21800700007048554e81c0580070000801c580e01c0580070000801c120281c001537000750480a07016598007000070487a070160007970000801c123e41c0580070005a01c0a0181c058007001e70900801c120281c700008650680480a058007000081d0070480a0705b700159020070480d0580070000801de60480a058007
  | 7, 2, 3 => 0x2402007048420281670000801c120281c059ef7000120287e070160ec0070000801c0a0702d001ee7000087b4120281c058007000240480a070160ec1e7000087b0120281c05800700024020070480a0714d7000087ac070181c058007001ea020070480a07000700024020070480a070b570000801c120281c001e970000801c12029e80580070000801cd1070b50b40070000801c120281c3240070000801c120280d1a8007
  | 7, 2, 4 => 0xc01d0a0480a05800700007428120281c068007000241d0070480a0701e70002e01c12070162c00070000801c0a0701f15c007000080481c0589b0ec007000fb020070181c07c007001e00480a07016410007010120281c058000d81580000801c12029190580070000801c120281a3d40070002e01c040480a0700070008f090070480a0701e70000801c121e81c0587970000801c12029f0058007000081d01225c0a070007
  | 7, 2, 5 => 0x240200c01c120341670015601c120281c058007000070480a1bc160780070000801c060701f2c00070000801df30480a0700070000801c12018160000570000801cce0480a07000700024020070181c0582d70006502007028160b40070000801c0a7c8160b40070000801df11380a0700070000801c123b40a0006d700007048550281c4f8007000000302e01c120280060007401c120287e070007000070480a07039078007
  | 7, 2, 6 => 0x81d00704873070007000240214b01c120281c70000801cd13cc160b4007000087d4120281c0580070000801df40281c05800700008284070481c2c00070000801c123b40a07c007020071000a070160d8338000082dc070480a1a800700008030070480a058a47000070480a0710907800700007048550281c0583370000801c120289e1a80070000804873070160ec0070000801c121e80d058007000081d0070481c26c007
  | 7, 2, 7 => 0x801c120281c4c07970000801c490701615c0070000801ca60181c0580070000801c120281c7dc0070002e0480a070160ec0070000801c0a4081c058007001f6010120281c05800700122020070480a0701670000801ca20480a1a80070005a01c120281c0583f700008198070480a05800700008030070480606800700024020070480a3cc167000080300704801058007000080307b0480a058007000081ec120281c068007
  | 7, 2, 8 => 0x8284120281c0ec00700008048a8070160ec007020040480a070000546d8000080480a6901c0581570000801c0a0706c0b40070000801c120181c000ab70000801cca070160b400700024020070480a058f570000801df90181c05800700008200070480d0580070000801ce10281c0cc6d700008050040480a0700070000801df80480a0580070000801c12070b0374007000082dca101c1202800700008028060701f0ec007
  | 7, 2, 9 => 0x800481d070160780070005a01c120281c57c007000081d007048a80700070000801c12029fa05800700008030070286a0b400700008038070480a07000700008384350281c0583370000801ce10281c07c3370000832c120281c0006d700000020071080a07c0060011301c0a070164b00070000801c58070162c0007000000902e01c120281c60005a01c0a070160b40070002401d0a0480a07016700007048060701e0006d7
  | 7, 2, 10 => 0x801c1c2c02d0006d70000801c170181c05800700065020070480a06800700000020070181c0583f6000240207b0480a070167000085ac070181c0580070000801c12071302c00070000801c124ec060580070000801dac0181c058007000080480a2e41c0006d70000801c170281c2a40070000832c120281c07c00700008048350281c0006d7001fb0900801c0607016700000020070480a0146d600007048060701f078007
  | 7, 2, 11 => 0x70480a0701e000c070000801c0a070160b4797000081600a070160ec007000081d12a0480a0700070000801c12070b00008c7000080480a2e41c07c0070000801c124f01c058267000650900801c120286d70002e01c120281c74c00700024021fd01c120281c700008048350281c07c0070000801c127f0162c0007000081a4ce1000a070007000240200c01c120181670000812406070160ec0070002402007048060701a7
  | 7, 2, 12 => 0x801c06070b50b4007000081d0071600a07000700008010121080a0580070002e01ce10480a0700070000801c12070162c03f7000650900801c120281f7000b3010120181c0580070000801dff0181c058007000680480a07016078007000080480a7f81c0580070000801c1202964058007000081d007124060700070000801c1c07cb00b4007000070480a070a9078007000080b8070481c2c00070000801c12028164f4007
  | 7, 2, 13 => 0x2dc0701012028160003680000801ce14e81c05833700024020070281c1a82d700007048550281c424007000080281c0b43b0006d70000801c121ac1c0006d70000801c0a071760b40070000801c1202a00058007000085d007028160b40070000801cc10701615c007000080480a071300ec00700007048580281c0583670000801c0a034160b40070000801c122e01c2186070000801c120281c1e54370000832c120281c058007
  | 7, 2, 14 => 0x80300704a0205800700008030070480a1b0007000080b8120281c0ec0070000801c124e81c0006d70000803007048ca0580070000801c7d0181c0580070000801c123281c0680070000704806070bc07800700008048b8070160ec60700008030040480d058007000080480a2e41c05800700008434070480a05800700008200125a01d07000700008804070480a07000700008048350281c0580070000801c120286a000057
  | 7, 2, 15 => 0x801c125c00d05800700008030070480a1c000700000020070480d0006d600000020070487f0340060011301c490281c3100070000801c12730060700070005a030070480a0580070000801c1202816002037001ae1d0070480a070007000070480a070160785b70005a01c120281c068007000080281c07c2d0ec0070000801c121ac1c07c0070000801c060701660400700024020070486e0281c70000801c12028f32d4007
  | 7, 3, 0 => 0x20070480d07c0060000704a06070160780070000801e050480a0580070000801c0a278160b400700000020070181c0002f60000801ca60281c1a80070000801c0a070860b40070000801c0a4f01c0583370000801c040181c07c0071d007010120281c00036800008048354e81c0580070000801c124e81c07c007000082b0120741c058007000081d007048b80706070000801c1202816002047000080480a070160ec3f7
  | 7, 3, 1 => 0x208020070480d0580070000801c121ac1c0580070000801012028163d40070002e01c120281c00015700008030070480a1d80070000801c12028160020770000803007048b00006d70000830406070160ec0070000801c121bc6a2c000700008030750480a0580070000801c120181c3100070000801c125a0060700070000801c063cc160b4007000082dc07028160b4007000081d0070480a0703f7000000200c01c0607c006
  | 7, 3, 2 => 0x801c170a81c0580070000801c12028160840070000801c120181c188007000080480a0720a0ec0070000801c128241c0580070000801c124e81c05800700008030070481f2c0007000081d007304060700070008f020070281c0b400700008030070480a0587970000801c120281c068797000081e0120281c0581570000801ca2028160b40070000801c120281c0004a70018401c121e81c0006d7000ea428120281c058157
  | 7, 3, 3 => 0x801c170281c1a80070000801c1210801058007000070480a1cc1c058367000088300a070166040070000801c120280d0680070000801c120281c3105b700024168070480a07016700008048350281c0583370000801ca61e81c058007000081a4400281c0006d700024020070480a0706c7000070481c0589b0780070000801c120701682c007020071241d0181c0580080002402007048ca0701670018401c121e81c07c007
  | 7, 3, 4 => 0x70480609c1c05800700008168070181c0580070000801c0a0702d8440070000801c128401c0580070000801c1283c1c05860700069168070181c0580070000801c120f80a070007000070287e1f41c05800700008838120281c058007000070487307016078007000081a4400281c07c0070000803004048060580070000801c1202a0d058007000081d012070b00ec007000240200c01c120286a700008030120283b0006d7
  | 7, 3, 5 => 0x801c12034160006070000801c120281c8580070000801c1202a15058007000b3010120281c1a80070001401c040480a07000700007048490281c0585b700024020070481c2c06d70000801c128501c0580070000804a13028b905800700008030120281f0ec0070000801d400281c058007000070480a07016848367000000900801c060701f6000de0b8070480a07000700007048550181c058007000080480a0703b0002f7
  | 7, 3, 6 => 0x83a8070480a070c0700007028060701f0780070000801c120701686c007001a201c121e81c05800700024020070481c07cb070000801c12070168680070000801c0a070168640070002e01c12028510700070000801c580281c0dc00700008860070480d0580070000801df10480d0580070000801c120289e06800700008030070480a218007000000200713806070006000080480a0701685c00700007640120281c058367
  | 7, 3, 7 => 0x801d23070160b4007000b3284040480a0700070000801c0a1f41c1a8007000a101c120281c07800700007048a8070160780070000801e210480a0700070000801c128801c0580070000801c1202a1f0580070021e020070480a0580070000801c123441c0006d70000801c120281c8740070000801c120181c32400700007224120281c0580070000801c128700a0580070000801ca60281c4c0007000082dc070480a068007
  | 7, 3, 8 => 0x8f0200c01c120280070000801c123441c07c00700024020120281c0ec6d7000245d40801c120281670000801c06070164b00070000801c120281c0fc8d70000801c0a684160b40070000801c128901c058007002231d0070480a070007000080481d070168880070000801ca20480a0680070000801c12028160019770000801c121381c2c00070000801c1284c0a05800700024020070480a0341670000801c120706a15c007
  | 7, 3, 9 => 0x801ce10281c424337000070480a070dd0780070000801cce04806070007000081a4070701615c00700024020120281c07c3b7001b301c120281c0580070000801c12028010580070000801c12070ae2c00070000801c120281c8980070000801c0a0582d0000570000801c060701f15c0070000801ce10181c07c0070000801c0a070164740070000801c170281c0a4007000080ac07048060700070000801c1207016894007
  | 7, 3, 10 => 0x801c123441c058007000080480a070168a4007010121240a0741c05800800024020070480a27816700024020070480a0708670000801c12028168a0007000080484e0281c0ec007000071600a070160780070007c030070480a058007001840b8070480a07000700008030070281a0b400700008200123b41d0580070000801c120281c05a2770000801c120286f0006d70000712406070160780070000801c0a3cc6a0b4007
  | 7, 3, 11 => 0x80480a8b01c0580070002e01c120281c0ec0070000801c0a3341c0580070000801c120281c8ac0070000801c6f058b00b4007000080480a070ae0ec00700008030072600a058007000083441c0582d0ec00700008048350281c4240070002402007049860281670000c250070480a06800700008048060706a0ec00700024020b701c120281670000801c120286f07c0070000801c128a81c058007000071240a070160d8337
  | 7, 3, 12 => 0x81a406070160ec0070000704a2f0281c0583670000852c120281c0001570000801c1c05857000337000081d0073441c0b4007000680480a07016000367000088b8070480a070007000740b807048060700070000801d3c0181c07c0070008f0900801c120281c7000070281c0b41e0006d70000801c12028168b4007000070480a071300780070002402007288120281670000801c120281c6bc0070000801c0a0702d000ab7
  | 7, 3, 13 => 0x8048400281c0583f700007048550281c1a80070000801c120281c2c4007000070281c07c2d078007000fb01c12070162c036700008050070481c2c000700234020070480a0700070002e01c120281c0780070023301c120281c0580070000801c128c81c0580070000801c060701f00015700007048b8070160786070000801c120281600231700008030040480a1a80070000801c128c01c0580070000801c123b406058007
  | 7, 3, 14 => 0x240200c01c0a0582d700008200120741c0006d700024020070281c0682d7000080480a1c41c05800700008030072440a058007000b3020070480d058007000088d8070480a0580570000801c12070b051c007020070101202816000058000070480a070160783f70000801c124f01c058607000081a47401c060700070202e01c120281c0003380000801c122700a0700070000801c120281c05a357000080300704923058007
  | 7, 3, 15 => 0x88ec070480a07000700008200120741c07c0070000730406070160780070011301c490281c0006d70000801c0a0723a0b40070000801c120281c8e4007000081d0120281c35c0070010a0480a0701600015700238022370480a0701670000801cb81f41c0586070000001c121e81c05879600008048060703b374007000085fc070480a07000700008030a10101202800702007010120281c001a880000801c120281a000057
  | 7, 4, 0 => 0x8010120280d058007001330b8070480a0700070000801ce10181c0583370000801c12808163d40070000801c122940a070007000080181c0583b0003370000801c06070160023f7000b30100a070160b4007000fb0480a070160ec367000080300704a3e05800700008050120281c0ec0070000801e3d0480a0580070000801c128f01c05800700024020072600a0701670000801c124e81c4240070011332c490281c058007
  | 7, 4, 1 => 0x801c120714d2c0007000fb1d0070480a07036700007010120181c06800700081020073840a0701670000801c12034160840070000801c12070b52c0007000081a0120281c0006d70000801cbe0181c058007000080480a0703b51c00700240010120281c05800700008030072980a0580070000801ca60281c0680070011301c490281c07c007000070480a0701628c0070000801cdb0281c05800700008250070480d058007
  | 7, 4, 2 => 0x8048170281c0581570000801c120281c9100070000801c12108162c00070002402007049230701670000801c1290c1c058007000083a812070162c01570000801c121bc1a2c00070000801c1263c162c00070000801c120281c9080070000801c120281c058aa70000801c1c0585726c0070000801c129041c05800700012070162c03b078007000081d0070181c0003370000832c120181c0580070000801c0a071c90b4007
  | 7, 4, 3 => 0x801e4a0480a070007000071540a070160003370000801c0a071ce0b40070007401c12070b00780070000c01c120281e0006d700008924120281c05800700008048b90181c05800700008048350181c058007000081a0120281c07c00700008920120281c0580070000801c1c058570b40070000891c120281c05800700008030070480a000ab70000801c1202a460580070000801c129140a058007000070281c2f02d078007
  | 7, 4, 4 => 0x80480a070b50ec0070000832c120281c0585b70000801c120281c16c6d70002e01c121240a0700070007401c120281c9340070000c01c120281f0780070000801c1202a4c058007000088d8070480d058007000650900801c1201816700008010120289e0580070000892c070480a07000700000050040480a070006000083a8120289e0581570011301c490281c3b8007000081a4400281c0e400700024020070480a058057
  | 7, 4, 5 => 0x80300705c0a0580070000804842028160ec0070000801c170281c06800700000038070480a0700060000852c070481c2c0007000246c00801c120281c7000660b8070480a058007000081d0070480a070e570000801c0a070c40b40070000893c120281c0580070000801d680281c0b40070000801d3c0181c0583370000704873070160003670000801c12070169380070000801c120281c000c07000080480a0714d0ec007
  | 7, 4, 6 => 0x81d0ea0480a0701570000801c1202816000457000740480a0703b0780070000801c121ac1c2a400700024020072980a07016700008010a20480a0580070002402007049b10281c7000080ac07028060700070000801c06070160543370000801c120181c058007000081a0120281c0580070000801c120281c07c5b70000801c123cc162c00070000801c120181c3b80070000801c550281c058337000240200c01c120281a7
  | 7, 4, 7 => 0xb3010120281c0680070000801c121cc1c0583670000801c120281c0025270002e3a8070480a0700070000803012034160ec00700184020070181c07c0070000801c0a070620b400700008944070480a070c07000070487a0701694000700024020070486f058b07000081ec120281c058797000081d00704842028007000080181c0582d0ec0070000801c123b40a1a80070000801dd20281c07c0070000801cb20480a070007
  | 7, 4, 8 => 0x801e550181c058007000000b8070481c2c00060000742812070162c00070000802a54070160ec007000070480a1f81c0006d70000801c120181c2f00070000801c12070164d4007000081d0070181c0b40070002401c120281c0786d70000803007028b50b40070000822c120d40a0580070000894c120281c0580070000801c12058b03d400700024020070480a070ab7000b3030040480a058007000080488a0281c058007
  | 7, 4, 9 => 0x70480a1f81c07c0070002401c120281c07c1e70007401c120281c0940070000801c060701f0ec0070000803004028160b4007001e001c120281c0680070000801c120709b0006d70000801c1203401058007000080480a3cc160ec0070000801c122400a0700070000801c129601c0580070000801c120281c05a5770000801c120281c0585b70000852c120281c0ec007000080480a07016958007000080307401c12034007
  | 7, 4, 10 => 0x4048be0281c0580070000801c128181c0580070000801c120281b0580070000801c121cc1c0006d70000801c120701f26c007000081d0070480a3cc0070000801c1202a5905800700008030070481615c0070000801c120701a15c00700008030070287d058007000120287e2e41c058007000071540a070160b40070000c01c12028bc0780070002e01c122e00a07000700024020070480d0580070000801c0a1f41c068007
  | 7, 4, 11 => 0x73441c0582d0780070002e01c121000a0700070000801c121cc1c07c007000071240607016000367000000b8120281c0ec0060002e01cc10480a0700070010a0480a070160ec00700007048060706a0780070000801c120281c3003370000801ce10281c1a83370000801c8b0480a0580070000801c060701f0780070000801c1207016968007000070484e0281c078007000081ec12070162c0007000240200705c0a070167
  | 7, 4, 12 => 0x24020070281c2d42d70007401d0a0480a070007000070480a1f81c0580070000801c7d07016000607000071600a07016000367000242cc040480a0701670000801c0a070c90b400700008030070480a310007000080300704968028007000081d0070480a3d4007000070480a070ae0780070000801c0a3cc1a0b40070000801c120281c05a5c70025b01c120281c0583670000801c120281c30c0070000832c120281c1a8007
  | 7, 4, 13 => 0x801c122a01c0006d70000803012018160ec0070000801c1c1a8b00b4007000080ac070281c0b400700008048060701a0ec0070000801c120341905800700208250070480a0580070000801c120181c3f4007000070480a0701697c0070006901c06070160780070000801c1202a5e058007000080480a2e41c1a80070000801c120701626c00700008048350281c1a80070000801c1207016974007000081a4400181c058007
  | 7, 4, 14 => 0x70480a07016988007000081d07b0480a0700070000801c120a81c0580070000801c120281c34800700024020070481c0585770000801c580281c058367000c5020070480a07000700024020070287d0701670000801c121cc1c058007000650900801c120286a70002401c120281c2f01e7000070480a0726107800700008030070480a188007000080300704816980007000080101202816000057000081982e01c12028007
  | 7, 4, 15 => 0x2402007028f30582d70000c01c121540a0580070000801c490181c0006d700007048550281c0680070000820012070169980070026501c120281c05800700008030040480a0680070000801c0a070169900070002e01c120281c0003670000801c1227c0a0580070006502007048162c00070000801c12018010580070000801c122a01c07c007000080307401c120180070000801cce0281c0b40070000898ccb0480a070007
  | 7, 5, 0 => 0x801c122a01c0580070000801c121001b058007000070480a0714707800700000168070181c05800600008594400281c0580070000801c124e81c1a80070000801c490181c07c007000089a0120701699c0070002e01c120281c0004a70000801c580281c0006d7000070181c0581e00033700024020070480a070c470001401c120281c0780070002402007049680281c7000080281c1a82d0ec0070000801c121ac1c1a8007
  | 7, 5, 1 => 0x6523c0801c1202800700008030070480a32400700024020070480a0706270000898c070480a07000700008320070480a070007000080d40a070160003370000801ced028160b400700000020070480d1a80060000801c580281c07c0070000801c120281c9a8007000740b8070281c0b400700024020120181c0583b70006502012028160ec0070000801c1202a6905800700008284070480a07000700008030070480a2f4007
  | 7, 5, 2 => 0x801c120186f0580070002e01c120f80a0700070000801c122e01c1806d70000801d120480d0580070000801c12028169ac0070000801c0a7e8160b4007000083a8170281c0581570002e01c120281d0700070000801c120181c0e40070005a01c12070162c00070000801c0a0181c3b8007000240207401c120181c7000650207401c120280070000801c120706c2c0007000088b8680480a0700070008f0900801c120181c7
  | 7, 5, 3 => 0x80281c0b43b374007000070480a0714d0780070002401c121540a070167000071240a070160005b7001df0900801c120281c70018401c121e81c1a8007000070480a070b50780070000801c120181c424007000086807b0480a05800700000020070701f15c00601c040480a070000d86d800008030070486a2c0007000240200c01012028167000080302b01c12028007000083a8070181c07c0070000801c490181c3b8007
  | 7, 5, 4 => 0x8048ca070160ec0070002402007798120281670000838c1401c12028007000070484202816078007000081000a070165e8007000070480a070169be6e701c040480a0701f000368000ea0480a07016078157000080480a070169b400700008030073381202800700008048b82e41c0586070000801c122e01c07c60700008048061c41c0580070000801c580281c0580070000801c120281c0fc6d7000089b0070480a058007
  | 7, 5, 5 => 0x81d007048ca0700070000801c129cc0a058007000fb020070480d0580070000801c120281c9c80070000801c490281c0585b70000801cc10181c0006d7000070181c0582d078007000070480a072710780070000801c12070162c07970000801c12034160004570005a0480a070160ec0070000801cb80181c07c0070000801c06070169c00070000801c120281c07c3f7000081a4400281c1a8007000080480a0706c0ec007
  | 7, 5, 6 => 0x801c12034162c0007002510b8070480a07000700000020060701f0ec0060000801cc10181c07c007000690b8070480a070007000070480a070169d00070005a1d0070480a0700070000801c12029fc058007000081eca60281c058007001ae01c120281c05800700024020070480a070c970000832c0a070160b40070000c01c1203416078007000070100a0701a0b40070000801d3a0701600033700008030120286a0ec007
  | 7, 5, 7 => 0x801c0a3ccb50b40070000801c123b40a0680070000801c120281c0583f70000c1d02e01c1202800700024020070481c1a8b07000240202b01c120281c7000080481c2c03b0006d7000070480a3cc1607800700008028b9070160b40070000801c1202a750580070014b01c120281c0780070017d0b8070480a070007000080d40a070160b40070000801c400181c07c007000081a4402a01c058007000080b8070480a070007
  | 7, 5, 8 => 0x81d0070480a0707970000801c1202a790580070000801c123441c1a8007000070480a058f5078007000081d0070480a0710e70011301c490181c0580070000801c0a070169e27770002e01c120280607000700024020077cc120281c7000080481c07cb00ec0070002402007338120281c7000650900801c0a0582d70000801ce10281c0cc2f7000089d8070480a070007000080480a070160ec79700007428170281c058007
  | 7, 5, 9 => 0x81a0120181c058007000082dc07048162c000700024020120281c1a83b70002e01c120281c0003370027c01c120281c05800700008030120283b3740070000801c120181c2a40070000801c12278162c00070000801c12070862c00070000801c120181c000c070000801e7b0281c058007000080480a034160ec0070000801c0a0181c3f40070000801c121bc1626c0070000801c120281c058dc70000801c12028169e8007
  | 7, 5, 10 => 0x7b0480a070160780070000801d3a070160b40070000801ca2048162c00070011301c490281c0585b700008030073840a058337001fb020079f80a0701670000801ce10281c0683370000801c120281c000df7000081d0070480a034007000082b0120401c0580070200704810070160002680000801e7d0281c0580070000801c060701f0003670000801c6b070160b40070000861407048162c00070018401c121e81c4c0007
  | 7, 5, 11 => 0x1130b8070480a07000700008030cb0480a0580070000832c120281c0680070000801c12028e007000701c040480a070160d83380000c01c040480a0680070000002007034160b400600008030070487f0280070002402007048ed028167000081000a070160003f70000801c120286f1a80070000c01c12018160780070008f020070481c2c0007000241d02e01c120281c70000801c0a070bc0b400700007048060701a078007
  | 7, 5, 12 => 0x704a820281c05800700007a04120281c0580070000803012028b90580070000801c122a01c0e40070000801c12a000a070007000080480a2e41c068007000070480a0701e0027f70000801c120281c39800700008030120d40a05800700008048350281c068007000082dc12028160ec0070000801ca20481b0580070000801c120181c0585b70000801cd10181c058007000080480a278160ec007000080480a070860ec007
  | 7, 5, 13 => 0x70281c1a82d0780070008f020120281c0ec007000650900801c120281a70018401c7a070160b40070000704a841e81c05800700024020120281c0ecdd7000082dc7401c120280070000801e830281c0580070000828812028160ec00702007124060401c058008000070480a070e80780070000803007058b00b40070000801c1c068b00b40070000801c5c0480a070007000081a4400281c0583f7000081d0070480a278007
  | 7, 5, 14 => 0x70480a072880780070002e01c120281c0b4007000081d007288120280070000801c0a0181c0e40070000801c98070162c00070000801c12a1c0a070007000081d007048fe070007000081d0120281c0ec0070022301c120281c0580070000801c12a181c058007000086fc070480a0700070025b01c490281c058007000083a8120281c32415700008030070480a058eb70000801c0607016a140070000801c1d0181c07c007
  | 7, 5, 15 => 0x82b0070181c07c0070002401c040480a0701a700007a38120281c0580070000801c120281ca340070000801c120281ca30007000070480a070163c00070000801cc10181c3f4007000070487e0181c0580070000801cd10702d0006d70002401c120181c0581e70000801e8b0480a0580070006501c12028160780070000801c120281ca28007001e20b8070480a07000700008048b907016000607000070480a07289078007
  | 7, 6, 0 => 0x801c122fc1615c0070000002007048160840060000801c0aa3c1c058007000081a4070181c0006d70000801cd10701f0b4007000070480a1f81c3bc0070000001c550281c0583360000801c350281c05833700008200120741c1a8007000080300a0582d0ec00700008030070486b058007000080281c0682d0ec0070000801c121ac1c0680070000801c0a070fd0b400700024020cb0480a0701670000805c0a07016000157
  | 7, 6, 1 => 0x20040481d0181c0580080000801c120281ca44007000081a0121cc1c058007000082600a070160ec00700008030070480a2f0007000080307401c0a0b400700008a40070480d0580070011301c490281c1a80070002402012028b90701670000871c070480a05800700008030070493a0580070000801c120281c6600070000801c040480d0580070000801ca60281c0587970000801c124e81c06800700024020120d40a070167
  | 7, 6, 2 => 0x7048ca070160780070005a048400281c058007000081a0120281c1a80070000801c120281c6740070002e01c120281c000c07000081d0072600a07000700160020070480a0580070000801c121380a0700070000001c121cc1c058366000081a4070181c07c0070000801c12058b00000570000801c1202a940580070000801c06070160d833700000020070480d0680060029301c1207016a480070002402007070162c02d7
  | 7, 6, 3 => 0x184030070487a0580070000801ca6070162c00070018401c121e81c0680070000801c120281c69c0070002e01c120287a0700070000801c120281c0e43f70000801dd20701626c0070000801c12a601c05800700008030070481a2c00070000804923070160ec007000040480a070160029770000801cd1070160b40070000801e960281c0580070000801c120281ca540070002e01c120181c058007000070480a0706c078007
  | 7, 6, 4 => 0x1c060701f0780060000828407048060700070000801c120281c3006070000801e9b0281c07c007000080480a0583b000057000081a4070181c058007000081d007049230700070029a01c120281c05800700008010123b40a058007000240200a070160b43b700024020070486b0701670000801c06070000cc6d70000801c1202816002997000fb01c120281c0d86d700008030071080a07c0070000c01c120286a078007
  | 7, 6, 5 => 0x240207401c0a0702d70000801e30070160b40070000801c120281c9840070000801c060701f000337000081a40c1000a05800700024020070493a070167000081a4400281c068007000fb01c120281c07c3670000801c120281c1a85b7000081d0070480d0580070000801c12070b0000ab70000801c12a700a0700070000801c126e8162c00070000801c127540a05800700008030070480a0146d70008f0900801c0a0702d7
  | 7, 6, 6 => 0x70481c07cb00780070015d020ea0480a0701670000801c0a071090b40070000801c1202a9f058007000070480a0701607879700008030120281a0ec0070000801e9e0480a0700070000801c0a1bc160b400700008030070480a3f40070000801c0a07016a74007000000900801c12034166000081d0070480a0000570000801c0a070390b40070000801c0a0582d00231700024020070480a070bc7000070481c2c01e0006d7
  | 7, 6, 7 => 0x70480a0341607800700024020070481c068b070000801c17070162c0007000081a0580281c058007000080486f058b00ec00700007010120281c1880070000002007048010580060000801c123281c31000700008049b7070160ec0070000801c120281ca8c0070000801c1202aa20580070000801c120281c05aa17000800b8070480a07000700008a80070480a0580070000801c120181c374007000082980a070160ec007
  | 7, 6, 8 => 0x81e0400281c05800702007028060701a00033800024610070487a070167000120281c0ec1e0006d7020070480a03416000338000081d00713806070007020041000a070160003380000801e2f0281c0583370000801ea50480a070007000080480a0703b000ab7000081d0072980a070007000001982e01c12028006002a4010120281c058007000240200c01c12058b0700113020070181c07c0070000801c580181c058007
  | 7, 6, 9 => 0x801c123441c0680070000801c120706a26c0070000801ea60281c0580070000801c127001c058007000070487a070160d86070000801c120281c51c007000081d0070486f2c00070000801c121080a0006d70000801e3c070160b4007000083a8120281c0546d70000801c12035d3058007000070480a1f81c1a80070000001c580281c0583660002401c120281c1a81e70200c01c0a01816000338000088ec070281c0b4007
  | 7, 6, 10 => 0x21e0900801c120281670000803012028164100070000801dbc0281c0583370000801ce10480d0580070000801c121080a07c0070000801c060702d0006d70000801c1c2d4b00b4007000083a8120281c07c15700024020691000a07016700000030040480a0680060000801c1207016a9c607000070480a40c1c0580070000801c120181c4c00070000803007048d1058007000120281c07c3b078007000b301012070162c0007
  | 7, 6, 11 => 0x80b807048060700070000801c400281c0583f7000070480a0708607800700008030074140a058007000240200c0480a0583b700024020120281c0683b70000805c0a070160ec007000075f8490281c05800700024020070480a070fd70000801c121cc1c1a800700008aa4070480a0701670000801ea80281c058007000070480a07016934007001e7020070480a07000700008030070480d0006d700008030070487f034007
  | 7, 6, 12 => 0x801c120181c0583f7022ac01c120281c00036800008030070480d07c007000b32dc040480a0580070000801c7d070162c0007000070481c2f0b00780070000801c12aac1c058007000b701c12028160780070008f09008030070480a7000070480a1f81c058607000080480a072aa0ec0070000801c120281c058e570000801c060701f0b4007000082001d070160b400701c040480607016000368000070480a27816078007
  | 7, 6, 13 => 0x704ab207016ac40070000728812028160780070000801c120286f0680070000801c120298f0580070000801c0a930160b40070000801c0617c1c07c007002b0010120281c0580070018401c120701656800700008030070480a0e40070000801c121dc1c0580070000801c120281cabc007000240200c1d0070480a70000801c0607016ab8007000081d00705c0a0700070000801c12028f30006d70000801ead0181c058007
  | 7, 6, 14 => 0x81a00a070160b40070000801cf3058b00b40070000801c120281c9c4007000082d0070480a0580070000801c12028f50006d7000b31d0040480a070007000083a8121ac1c0581570000801c0a070a90b40070000801c060701626c0070000801c0a0702d000c0700008030070480a4240070000801c12028f307c0070000801c0a1f41c2180070008f01c120281c07800700008460070181c058007000080281c2d42d0ec007
  | 7, 6, 15 => 0x80481c058570ec0070000801c0607016002777000a10b8070480a070007000080287d070160ec007000120281c2f03b0780070002e01c125c00a0700070000801c1207016acc007000080480a070163b000700007428120281c0006d70002402007048d10701670000801c060701f0002670000801c122a01c1a800701c041240a0181c0580080000801c12070c42c00070000801c125a01c2c00070000801c06070160b4007
  | 7, 7, 0 => 0x10101c490281c0580070000801c120281c43000700007428120281c07c0070000c01c0a0582d078007000070281c0682d0780070000801c0a9501c058007000071240a07016ad400700008030070480a0590070000801eb40181c058007000070480a070160940070000801d650281c0583370000801c120281f3d40070000801c1203416000157000081d0070488507000700000020350281c0583360000801c120281c16cba7
  | 7, 7, 1 => 0x801c830281c058007000081ec120281c0006d70000801c7a0181c07c0070000801ebb0281c058007000b30480a070160a0007000080480a07016ae80070000801c581cc1c0580070000801c12070622c0007000080480a07016ae4157000081d0070481c15c0070000801c120281cae0007000081d0070287d0700070000801c170281c058157002b70b8070480a07000700000020040480d0580060000801eb60281c058007
  | 7, 7, 2 => 0x801c12af01c0580070000801c580281c1a80070000801c120181c0002f700024020070480a1bc1670000801dda070162c00070000001c490281c0585b6000080480a070c40ec00700008049680281c0ec00700007048b81f81c05860700008028f30582d0ec0070000801c12a101c05860700024020070480a0703970000801c0a070160b45b7000072600a070160780070000801c490181c1a80070000803007048060006d7
  | 7, 7, 3 => 0x2c1020070480a070167000080480a07016b000070000801c0a07016afc0070000801c12070b0af8007000000b8070480a07000600007428120281c0580070000704855070162c0007000080480a07016af4007000081d007028f30b4007000081a4070181c0e400700008030070480607c007000082000c0481d05800700008200120741c06800700024020070480a071097000081ec120281c07c0070000803004048162c0007
  | 7, 7, 4 => 0x81d0120181c0ec007020070181007016000338001fb020070181c058007000070480a0711707800700008200070181c07c007000081d0074dc0a07000700007428120281cb1000702007010120281c000c0800007428121ac1c058007020070480a018160000580000804ac30281c05800700113030071240a058007000080480a070620ec0070000704923070160780070011301c490281c0680070000801ca60281cb08007
  | 7, 7, 5 => 0x801ec90281c0580070002e01c120290b0700070000801c123900a058007000081ec120281c058007001d91d0070480a070007000080300704ac8058007000080300704ac7058007000070480a0701eb180070000801c122e01c1a8607002c501c0a070169c0007000000202b01c06070006000070480a0581e000057000070287e070160b400700008030070480a2a40070002401c0a070160b41e700008030070480a000c07
  | 7, 7, 6 => 0xf4020070480a07016700007048fc0281c0580070000801c120281c1a83f700118010120281c05800700008b2c120281c0580070002e01c120281c000607000121540a070160ec0070002402007048060706d700065020070480a0006d7000087f4070480a0700070000801c0a978160b40070000801c1c0589b0b40070000801c120281c002ca70000801c12070c92c000700008030680480a058007000081a0120281c068007
  | 7, 7, 7 => 0x24020800481d0701670007401c121540a07000700065020070480a07c0070000801c1202acf0580070000801c12464162c00070000801ece0281c0580070000801c120281c0027f70000801c120289e32400700024020070480a9181670000801c73070160b4007000080ac070481c2c00070000801c1202acd0580070000c01c120281a078007002cc020070480a0580070002e01df10480a070007000080307401012028007
  | 7, 7, 8 => 0x801c120281c001ee7000070480a070163fc0070002444c071240a0701670000801c122a01c0583f7000070486f058b0078007000040480a0701a00015700008030070480a0585b70000801cce0481c2c00070000801c120281c0685b70000801cc10181c1a80070000801c120281c0940070000801c120281c3a00070000801c123441c2d400728407010120281c000368000072980a070160780070002402007048060701f7
  | 7, 7, 9 => 0x801c123281c0006d70000801c120281ca2000700184020070480d05800700024020070480a070a970000801c121b80a070007020040480a0401c0580080000801c12028bf05800700024020070480a070c0700000020070481b0580060000803012028160a00070002e01c0a070160b4007000070480a83c1c058367000070480a0701e000ab70000801c12138060700070000801ed00281c058007000080480a070c90ec007
  | 7, 7, 10 => 0x801c1207016b4ed270000001c5c0480a07000600008284070281c0b40070000801ca8070160b4007001841ec121e81c0580070005a01c120281c0006d7000076b00a07016b440070000801c0a0181c0583f70000801c12029f2058007000080481c1a8b00ec00700024020680480a0701670000832c123281c058007000080ac120281c0ec0070000801c120181c2b80070000801c120281ca24007000081a0120281c2b8007
  | 7, 7, 11 => 0x740b8070481c2c0007000070480a1f81c0680070005a01c120281c07c00700024030070480a0581e70002401c120281c0681e70000705c0a070160780070000801ca2338120280070000801c12034160ec00700008338120281c0ec0070000801c0a0701f6240070000801c123281c07c0070000801c0a0726a0b40070000801c120281cb5400700000020400281c0583f6000085ac400281c05800700024020070480a072d47
  | 7, 7, 12 => 0x801c1203416078007002deb74070480a070167000040480a07016b7000700008030070481626c0070000801c120701a26c0070000801c12b6c1c0580070000801c120281cb680070000801c12b641c0580070000801c12b601c0580070000801c123b4162c00070000801c491080a0580070000801c120281cb5c0070000801c120281cb580070000801c12344f30580070000c01c120287e058007001c201c120281c078007
  | 7, 7, 13 => 0x801ee20281c058007000081d1410480a0700070000801c123281c0580070000801c0a07016b8400701c040480a070000d88c80000803007048730580070000801c121cc1c068007000070281c2d42d0780070000801c120281c1e46d70000801c121080d05800700120030070480a0580070000801c120e01c058007000080486b07016000157000080480a07016b82df7000240200704a580701670000801c0a0702d374007
  | 7, 7, 14 => 0x70487e07016000607
  | 8, 0, 0 => 0x20070481c2c0001b5c00020a101c040480a0700080000801c1202ae60701600200044c070480a07016078008000000000801c060701f001800020070480a07016002e580000801cce0480a07016002000020ea01c120281c0006d8000080480a072e40583b00200000008030070480a1a80070000801c12b8c0a07016002000020070480a070169bc0080000801c040480a0706a002000020070281c058b00b400800000168070480a07016001c0002007048060701615c008
  | 8, 0, 1 => 0x8048b8028b9070160020001d02e01c120281c0580080000801c120181c0580005600002007048b80281c07c00800000020070480a03416001c00020070480a070169c00080000801c121540a07016002000020070493c0181c0580080000801c120293a0701600200002007048b80281c0006d800000020070481c07cb0001c000000801c120281c0587970000801c120286b07016002000020ea01c120281c07c0080000801c121240a070ee0020000200704970070162c0008
  | 8, 0, 2 => 0x801c120281c068b00020000207401c125c00a07000800000020120281c07c3b001c0044c0801c120281c3100080000801cc10480a0701f002000020ea01c121ac1c058008000080480a070160ed040020003ec08030070480a058008000fb020070480a0701a00200002007048400281c0006d8001e201c120281c0581e002000020125c00a070160ec008000000900801c120281c1a9c00000080480a0703b0006d70000801cc10480a070001b600001c120281c0582d078008
  | 8, 0, 3 => 0x801df10481c058b0002000020075c0980281c05800800000020072881202816001c0002007384120281c1a80080000801c120281c000361b6000020070481c058b00006080000801c123b40a0741600200044c07048490281c0580080000801c120281c05ab9002000000082dc070480a05800700000020070480a27816001c00adc081d0070480a0700080018401c120287a07016002000020070480a072e70580080000801c121000a0701f0020000200c01c12028162c0008
  | 8, 0, 4 => 0x81d0070480a42c1c0020000000803007028160b400700000020070281c0682d001c00020120281c0583b0006080000801c120281c05800a5e000020070100a070160b40080000801c1202ae9070160020000900801c120281c058b080000801c120281c05a50002000020070480a0701f000368000070480a1e81c0581e002000090fb020070480a070168000b301c040480a07016002000020070480a07016ba0008000fb020070480a070ae0020000008f020070480a070007
  | 8, 0, 5 => 0x801c12bb00a070160020006100801c120181c0580080000801c120281c1a80005600002007748120281c058008000081d0077c4120281c002000020070480a0741c0006d80000801c120281c05800bae000200070480a0701607800800000020072600a07016001c000207401c120281c00060800008049aa0281c0583b002000020070480a07016ba8008000081d02e01c120281c00200002007048d10281c0580080000801c120281c05ae0002000021f10480a070160ec008
  | 8, 0, 6 => 0x801c120181c0581e0020000000801c1202816000057002a4020070480a070160020006d40801c120281c058008000000900801c0a070160b5c0002007304120281c3f40080000801c120181c0583b002000020070480a070bc058008000081d0070281c0582d0020000200704a7e0281c0580080000801c120281c05a920020000000801c1248c1c05800700293020070481c058b0002000020073840a070160003380000801c120281c05a85002000020070480a0741c07c008
  | 8, 0, 7 => 0x801c1202806070001b6000020ac01c120281c0580080000801c0a071d30582d00200009008b74070480a07016800000020072980a07016001c00020077c41248c1c058008000081a4070480a0701f002000020070480a070160d8338000000200c01c120281a001c002cc0801c12070162c0008000650900801c120281600200002290030070480a0580080000801c120281c05a780020000200c01c040480a0580080000801c040480a0701a0020000206901c120281c0006d8
  | 8, 0, 8 => 0x85f4070480a07016002000020070480a07016002ed8002380900801c120281c05a000000070480a0701f07800700008944070480a07016002000ac00801c120281c058008000b3020120281c0583b002000020070480a070000cc6d800008830120281c0583b002000020070480a0181c07c00800008200120281d0701600200001c125c00a070160780080000001c120281c078001b5c00020073840a070160b400800000020070480a070002adc000000801c121bc162c0007
  | 8, 0, 9 => 0x20070281c2d42d001c0044c0801c120281c07c0080000801c121600a07016002000000b3010120281c0580070000801c12124060701600200044c0832c120281c05800800113020070480a070001b60006100801c120281c1a8008002de020070480a07016002000000240200c01c12028167000000900801c120281c069c000000801c170281c058007000b30207401c120281c002000020070480a0701f0003380002402007010120281c05a0000200c1d0070480a058008
  | 8, 0, 10 => 0x801c120281c0b4001b60000000801c120701615c007000240207401c120281c05a000020070480a0706a078008000083a80704806070160020000000801c0a1f41c05800700184020070487a07016002000000070480a070bc0780070008f0900801c120281c05a000020ea01c120281c2a400800024020078dc120281c05a0000200c01c12029d30580080000801c0a070160b4000560000207401c121380a0700080000801c120281c1a83b00200002007504120281c058008
  | 8, 0, 11 => 0x2007049680281c001c000000801c0a3cc160b40070000801c120281c05aae00200001c120281c0581e5980080000801c122e0060701600200002007ab4120281c05800800024020070481c058b0002000020070480a0701f0b40080000801c120281c05a2200200001df10480a070160780080000801c120281c05aa700200001c120281c0581e000608000070480a1e81c058000da0000900801c12029b40701680000803007384120281600200002007384120281c068008
  | 8, 0, 12 => 0x801c120281c06800056000000081d007048060700070002402007384120281c05a000020070480a1cc1c0580080000801c120281c058009de000090080480a070160ec0080000801c1210006070160020006100801c120281c4c000800000020120181c0583b001c0002007304120181c0580080000801c120281c0589b0020000900801c120281c74c1680000801c120281c05a660020000211801c120281c0580080000801c120281c0ecdd002000021831d0070480a070008
  | 8, 0, 13 => 0x801c121240a0706a002000020070480a1e81c07c0080000001c121540a07016001c00020070480a2e41c0580080000801c120d40a07016002000020070480a07016848008000240207401c120281c002000bb80801c120281c058008000000200c0101202816001c000207401c120281c51c0080000801c120285f0701600200023c24020070480a0700080000801c120287a070001b600002007ad0120281c05800800008030070480a058000560000200732c120281c058008
  | 8, 0, 14 => 0x801c120281c05adc0020000200704aec0181c05800800000020070480a070c9001c0002007bc4120281c0580080000801c12bc00a070160020000208001c120281c0006d800007048b80287e07016002000020070480a2a01c05800800184020070281c0582d0020000200704a840281c0580080000801c120281c05aef0020000206901c120281c0e40080000801c120181c058000da000020070480a07016000c080000801d900480a07016002000020070480a07016000268
  | 8, 0, 15 => 0x801c12bc80a07016002000020071240a070160003380000801c120740607016002000020120281c0583b6a40080000801c122e00a0706a0020000000801cce0480a0700070000801c0a070160b41e002000020071240a0181c05800800000020070481c1a8b0001c00000080ac070480a070007000b301c120281c0581e002000020070281c0582d0ec008001fb020070480a070160020000900801c120281c05815800008200070480a0701f002000020ea01c120281c1a8008
  | 8, 1, 0 => 0x2007048ed02816001c003ec0801c12070162c00080000801c123441c0582d002000000740b8070480a07000700113020071240a0701600200061008030070480a05800800184020070480a0701a0020000200704a2f0281c0580080000801c122e00a07016182000020ac01c120181c058008002f5020070480a0701600200002007048400281c1a800800000020120281c1a83b001c0002007304120281c1a8008002f4020070480a07016002000020070480a07016bcc008
  | 8, 1, 1 => 0x8030070484202816002000020071240a070160b4008000fb020120281c0583b0020000200c01c12028160780080000801c120281c0681e002000000080480a0703b3740070000801c120281c1a8000da000020073040a0181c0580080000801c120281c0580016e0002cc0801c120281c18800800008030070480a0583b00200002007049bc0281c0580080000801c120281c0683b0020000206901c120181c0580080000801c120281cb90160020000206901c400281c058008
  | 8, 1, 2 => 0x81d0070480a070b0002000020070480a070164100080000801c0a070160b670002000020a101c120281c0580080000801c120281c058361820000000832c120281c0580070000801c120181c058000ce00000007010120281c0680070000001c120181c0581e001c0009184020070480a070168000fb0207401c120281c002000020040480a07016000158000080480a070162c03b0020000200704a9b0281c0580080000801c400281c058000ce0000000801ce10281c058337
  | 8, 1, 3 => 0x801c120281c000601b6000020070480a1f81c058008001130200704806070160020000900801c120281c0581e80000019424020070480a059c002080801c120281c0580080000002007070162c02d001c00020070480a0741c1a80080000002012028b907016001c0002007594120281c058008002b7020070480a0701600200000008048350281c05800700024020070480a070160ee000020ea01c0a070160b400800081020070480a07016002000090070480a07016078008
  | 8, 1, 4 => 0x20070493a07016001c00020070480a070000d88c80000801c120281c0597a00200044c0801c120281c0585b8000070480a07016078009ba000020071000a070160b400800008030070484902816002000000080281c0582d0ec00700000020070486b07016001c0002007048490281c0680080000801cc10281c0582d0020000216201c120281c05800800008bd8070480a07016002000020070480a0701f00060800008030070480a058f5002000020072e00a070160b4008
  | 8, 1, 5 => 0x801c040481c058b00020000200c3a8070480a058008000083a8070480a0701a002000020070480617c1c058008000080480a070160ed81002000020070481c058b0002d28000080b8070480a0701600200000000020070480d0580060000801c120281c059610020000226801c12070162c0008001e20200704806070160020000000801c120281c2f0007000000207401c0a0702d001c00020070480a42c1c0580080000801c120181c0582d0020000206901c120281c1a8008
  | 8, 1, 6 => 0x801c12be00a070160020000900801c121240a0701680000001c120281c1a81e001c0096c0801c120281c05800800000610070487a07016001c000200704806070160002680000801c0a070160b4000da000020073440a070160b4008000000200c01c12058b0001c000000801c120701a2c00070000801c120281c0596600200002007bdc120281c05800800008200070481d07016002000020070480a0181c1a8008000081a407048a80701600200002007049aa0281c058008
  | 8, 1, 7 => 0x200c0480a0583b001c000216c030070480a05800800008030073041202816002000000080480a0701a0ec0070000801cc10480a0701a002000020070487a0181c0580080000801c680480a07016002000020040480a070160ec00800000020691000a07016001c0002007628120281c0580080000801c1202af9070160020000206901c0a0181c058008000082dc0701012028160020000200c01c122e00a0580080000801c122e00a0701a002000020070480a0706a000338
  | 8, 1, 8 => 0x801c120281c058000fe000020070281d070160b4008000000900801c12070162c1c0002007be8120281c05800800293020070480a0701600200002007049930281c058008000000200c1d0070480a001c000207401c12070162c00080000801c122e01c058001820002cc0801c120281c0006d800113020070480a0706a002000090083a8070480a0701680000801c12070162c2670020000207401c040480a0700080000803007048400281600200002007048400281c068008
  | 8, 1, 9 => 0x8030070480a058000da000020070480a0701a000368000081a4070480a070160fe000020740480a070160ec008002fc020070480a0701600200001c120281c058b00780080000002007048d107016001c0801c040480a070160003690000801c120281c058280020000900801c122e00a070168000082000704806070160020003ec070480a070160780080000801c0a070169e02d002000bec0801c120281c0580080000801c0a0181c058000ce0002cc0801c120281c07c008
  | 8, 1, 10 => 0x20070480a1bc16001c000206901c0a070160b40080000801c12029a407016002000000240207401c120281c70000801ce10481c058b00020000008f0900801c120281c7001840207b0480a070160020000900801c121000a0701680000801c120281c05afd00200002007048970281c0580080000801e0c0480a0701600200000024020120281c0583b70002402007304120281c05a000020070481c74c162c00080000801c120281007016002000020070480a0706a0b4008
  | 8, 1, 11 => 0x200704806070001b5c000207401ce10480a0700080000801c0a070160b4000ce000020070480a070166240080000801c120287a0706a002000000070281c0582d07800700008384120281c0583b0020000900801c120281c05836800008030070480a034160020000207401c120281c74c00800008030070480a07416002000020070480a0741c0680080000801c0a0181c0582d002000020070484e0281c058008000080480a071d30583b00200001dac0480a07016078008
  | 8, 1, 12 => 0x24020070480a0701f0020000208001c120281c1a80080000801eff0480a0701600200044c0801c0a070160b40080000801c120289e058000560006d424020070480a0701680000860c070480a070160020000000801c120181c07c00700000020800481d07016001c000900801c129f80a07016800024020070480a070001b6000020070481d07016000608002fe020070480a07016002000020070481c058b00001580000801d7e0480a0701600200002007049700181c058008
  | 8, 1, 13 => 0x801c120281c059470020000207401c120281c00015800008030070480a01816002000020070480a0181c06800800008010121000a07016002000000081a0120281c058007020070101202806070160024000000801c120281c000c07000080480a070160ec00056000021b201c120281c0580080000801c120281c000330be000020074a8120281c05800800024020070480a0741c05a0000011301c490281c058007000081a40c01c12028160020000206901c120281c068008
  | 8, 1, 14 => 0x184020070480a070161e6000090081a4070480a07016800000020070480a0701616dc000200c01c12028160003380000801c120281c05800c02000020070281c0582d0027780000801c120281c068000ce0007880801c0a070160b4008000081e0070480a070160020000000c01c12028160780070000001c120281c0681e001c003a807428120281c05800802007010120281c058000ce4004040801c120281c0580080000801c120281c05ab500200001c040480a07016078008
  | 8, 1, 15 => 0x1c120287e07016001c006100801c12070162c000800000090070480a07016079c00020070480a070160026e8000fb01c120281c058000da0001d0070480a0701607800800024020070480a0181c05a000b7824020070480a070168001130200c01c1202816002000c040801c120281c05800800113020070480a0701a002000b140801c120281c0580080000801c120281c2d416002000020077c4120181c058008020070480a0701600036056400020070480607016000608
  | 8, 2, 0 => 0x801c120281c0580078e000020070480a070166a400800000020070487307016001c0078808030070480a05800800008030070480a0582d002000020070480a0701a0b4008000070480a0701607ab10020003ec0801c120281c0583680000801c12070162c03b00200001c04048490281c058008000080480a070160ec00b7e0000000801c120701626c00700008030070480a058000160000900801c120281c0583380000801c0a1e81c0582d0020007d80801c120281c058008
  | 8, 2, 1 => 0x801c120281c2c0001b60000000801c0a0181c07c007000087ac070480a070160020003ec0801c120281c0006d8000083a8120281c05800056000610081d0070480a07000800007384120281c0581e0020000002e01c120281c05800700008200070281c0582d002000020070481c058b00780080000801c122600a0701600200009113020070480a07016800184020120281c0583b00200001c120281c74c160780080000801c12028ca07016002000020040480a0741c058008
  | 8, 2, 2 => 0x8030070480a1e816002000020070480a1e81c0680080000801c1207016b4cb000200001c12ac80a07016078008000247880801c120281c05a000020070480a0701f2c00080000801c120281c1a8001820000900801c120281c0582d8000b3020070480607016002000020070480a07302058008000080480a070160ec1e0020000207401c120281c0ec00800000020a101c120281c001c003ec0801c120281c07c0080000002007048a807016001c0002007048060401c058008
  | 8, 2, 3 => 0x801d700281c0582d0020000000801c0a0702d0006d7000082000c01c120281600200002007049f90281c05800800008200070480a0701a0020000200704849070162c00080000801c121e81c05800182000020070480a07016718008000070480a07016078000560000000801c580281c0580070000801c122980a07016002000020121000a070160001580000801c120281c05800c0e0000000801c490181c058007001e0020120281c0583b0020000207401c120281c078008
  | 8, 2, 4 => 0x7501c120281c0581e0020006100801ca60281c05800800008048490281c0583b00200002007048170281c05800800000020070480a070160fdc0001ce1048550281c058008000085ac070480a07016002000020ea01c12070162c00080000801dac0480a070160020000000801c0a0701f0b400700007010120281c058000da0007ec24020070480a070168000000202e01c120281c001c0002007428120281c0580080000002007048b807016181c000900801c120287a070168
  | 8, 2, 5 => 0x2012070162c03b001c000200730412070162c00080000801c122e00a070860020002cc0801c120281c1a800800008588070281c0582d002000020ea0480a070160ec0080000801c120281c0595a0020000230401c120281c0580080000801c120281c2d42d00200002007048b8070162c0008000240208001c120281c05a0000000801cc10181c0580070000801dff0480a07016002000020070481cb9c162c0008000081d007048490281c002000020070480a0701635c008
  | 8, 2, 6 => 0x8048b80281c0583b002000000081d0070481c2c000700008030070497002816002000022dd01c120281c058008000000200c01c12028001b5c00020070281c0582d5840080000801c120281c05800c16000020070480a070164840080000801c120281c059810020004040801c120181c0580080000801c040480a070001b6000020743a8070480a0700080000801c121001c058b00020000900801c120181c0580080000801c120287d07016002000020120281d07016000158
  | 8, 2, 7 => 0x70480a070160ec1e002000020070480a070c9000158002080200c01c120281600200002007288121000a0580080000801c120281c05800b4a000020121000a070160ec00800008304120281c0583b0020000226801c120281c058008000081d007048b80281c002000020070480a3cc160b40080000801c12029230701600200000008030070480a07c0070018401c120281c0581e002000020077c40a070160b40080000801c040480a0701f002000020070281c0582d000608
  | 8, 2, 8 => 0x8168070480a07016002000020120281c05ae00ec00800069168070480a070160020004680801c120281c0580080002402007049700281c05a00000024020070480a0706d700306020070480a0701600200801c121240a0741c0580090000801dd20481c058b000200001c120281c0581eb44008000081d007048400281c002000000081d0120281c0ec007000081d007304120281c002000020ea01c120281c0581580000801c12070162c0000da0008e00801c120281c058008
  | 8, 2, 9 => 0x801c120281cc2016002000020070481d070162c00080008f020070480a0701600200002007c1c120281c058008000081d0070480a070000da0000000801c121380a0700070000801e370480a070160020000200c01c12028160006080000801c120281c06800182000020070480a83c1c0580080000801c120281c058001e600801c121000a07016000369000080480a070160ec000da00000024020070480a0701f70000801c120286f058b0002000020070481c058b0a48008
  | 8, 2, 10 => 0x80480a0741c0583b002000020070480a07016ac400800008384120d40a0701600200002007384120281c07c008000b3020070281c0582d002000000081a4070181c0580070000801c120281c0592c00200001c120281c05a6f0780080000801ce10480a070001b60000900801c120281c1a80080000801c12029b4070160020000000801cd1070160b40070000002007048060706a001c00020070480a0701699c008000088600c01c12028160020000200c01df10480a058008
  | 8, 2, 11 => 0x3ec070480a070160d9c0000008050070480a0700070000801c120281c058570020003ec0801c120181c058008000fb020680480a07016002000020ea01c170281c05800800024020077c4120281c05a000020070480a07309058008000081a4070481c058b00020000207401c120281d07000800024020070480a070161820005740801c120281c05800800007048490281c0581e00200044c0801c123281c0580080000801c7b0480a070160020000224001c120281c058008
  | 8, 2, 12 => 0x7048b80281c0581e002000022511d0070480a070008000081a47401c120281c0020000200704ab20281c0580080000801c12070162c0000ce000020070480a0701f0001580000001c12070162c01e001c0002007384124e81c058008000081a4120281c0583b002000020070281c0582d624008020070480a0741c058000da4000000801c120281c51c007000ea01c120281c0581e0020000200704806070162c00080000801c120281c000151b60000000801c0607016000337
  | 8, 2, 13 => 0x801cb80287d070160020000000801c121080a05800700000020ea0480a07016055c0001c121000a07016078008000081d0070480a0181c00200044c0801c12070162c0008000000480a070160ec1e001c0001cc10480a0701607800800000020070480a0714d001c00020070480a07016c2800800000020070480a070b5001c00020070480a4f01c058008000080480a0181c0583b0020002cc08030070480a058008000b3020070480a0701a0020000217d1d0070480a070008
  | 8, 2, 14 => 0x214b01c120281c001c00020070480a07016000d48000242cc0801c120281c05a0003ec0801c121cc1c05800800113020120281c0583b002000020070481c058b026c00800024020070281c0582d00200000008030070480d058007000081d0070480a070000ce0000000801c06070160b40070000801c122f80a070160020000007401c120281c078007000080309401c120281600200002007384120281c058338000080480a070160ec000ce000020070480a070160023f8
  | 8, 2, 15 => 0x801c120281c1a8b0002000020070480a07016054338002c5020070281c0582d0020000000801c12028163d40070000801f0b0480a07016002000020070281c2d4160b4008000fb020070480a0706a00200002007049ab0281c058008001130207401c120281c00200002236030070480a058008000081d4070480a0701600200001c120281c0581e000368001e2020070481c058b0002000021a601c120281c05800800000020070480a3cc16001c00020070481c058b00b4008
  | 8, 3, 0 => 0x200c01c1201816001c000000801c120181c0680070000801e550480a07016002000000081ec120281c058007001e20207401c120281c002000020070480a07016002df8000081d0070480a0702d00200002007010120181c0580080000801c120281c0ec001b60006100801c120281c07c008000070480a070bc0581e002000788080480a070160ec008000080480a070160b43b002000000000b8070480a0700060000001d0a0480a07016001c006100801c120281c0006d8
  | 8, 3, 1 => 0x1a2020070480a0701600200001c121240a070160003680030e020070480a07016002000020070480a0701f078008000fb020071600a0701600200002007384120281c4240080000801f0d0480a0701600200002007049680281c0580080000801c120281c05800c3200009008030070480a05800800024020070480a0701a00200801c120281d070160003390000801c120281c078001b6000020070487a070162c00080000801c120281c07c3b00200001c120281d07016078008
  | 8, 3, 2 => 0x1e0020070480a0701600200002007338121000a0700080000801c125a00a0741c0020002cc08010120281c058008000081d0070480a1e81c002000000240200704806070167000001940801c1202816001c001a4070480a070160780080000801c120281c05ad100200002069048400281c058008000081d00704806070160020000208001c12070162c000800008c3c070480a07016002000020120287a070160ec008000081d0070480a070003020000000801c0a0706a0b4007
  | 8, 3, 3 => 0x2007384120181c0580080000801c121240a0701f0020000000801c120281c1b00070000002007048ca07016001c00020070480a07016b4c008000070480a07016078000ce0003ec0801c0a070160b4008000082007401c120281c002000020070480a070c90580080000801c121240a070001b60000200704806071d30580080000801c120281c2f01e002000020800480a070160ec00800008740070480a0701600200001c120280607016078008
  | 9, 0, 0 => 0x20070480a070160b400844c0801c120281c058008020070480a07016000338000070480a07016078007020070480a0181c0580080206901c120281c058008020070480a0741c058008020070480a07016000368000081d0070480a07000702007048400281c058008000080480a070160ec00702007304120281c05800802007048b80281c0580080000801c12070162c0007020ea01c120281c05800802007048490281c058008
  | 9, 0, 1 => 0x2007010120281c0580080000801c0a070160b4007020070480a070162c00083ec0801c120281c0580080000801c120281c1a80070900801c120281c0580080000801c120181c0580072cc0801c120281c058008020077c4120281c058008020070480a070160006080000801c120281c07c00702007049700281c0580080000801c120281c0006d70208001c120281c058008020070480a1e81c0580087880801c120281c058008
  | 9, 0, 2 => 0x20070480a07016078008020070480a070160ec0086100801c120281c058008020070480a0701600015802007384120281c058008020070480a071d305800800024020070480a0701670207401c120281c05800800008030070480a0580070000801c120281c068007
  | 10, 0, 0 => 0x801c120281c058007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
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
  | 0, 0 => 0x7ffff800fffff007f9c000000000f8000001fcffc73c71ffffe0ec00000000000000000000007ffff80000000000000000000000f07fe0000000000001ffffe00000000000000000000003c1fffffffffffffff8000000000
  | 0, 1 => 0xf07860000000000001fffff9b00003c0001fe000c03fc3c1ff8e78e3ffffc1dffffff8bff0000000000000cc000fdfffc1fc000ff0f8601fe1fcffc00001fffffcd3ffffc01fe7ffffc00000007ffffffc00
  | 0, 2 => 0xff0007f8007fcff000007f8019b6ccccae6d999959bcc800001ffffe0000000000000066dbffffc007ffffe6ffc1cfdf7ffff83b0000000001fe000ff000ff9fe001ffffc03f6c01fe000c03fc3c1ff800000000000000000003fc
  | 0, 3 => 0x66000734cc000cde6400000fffffffe0000000ffc0000001fe000003fc001fe0e78e3c3c301df878678bc300f000078000300f00f07fe019b600000001999959b00003c000000000003fc3c0007ffffc03fc0018000000000
  | 0, 4 => 0xfffff8000000000000fe001c000000000f800000000003fcc93fffffffc00000c9ff80000000000007fffffffff00fc0007f800300ff0fc7fe00000cc000e6998001fbffffc3fffe01fff3fc03c3e0000660000000007ffffe6c00
  | 0, 5 => 0x660007340000000000019b600000001fffff9b00003ffe01ffe00c03ffc00000e0003fc0001c7f8007efff000007fffff34fffffcdffdc000000000f800000000ff00000198001cd33000001987ffffffffffff800007ffff
  | 0, 6 => 0x66000734cc000cd801fffff00000000000000000000001ffffe003fc00001fe00780003fc00180780783ffff0007f8007fc000000000000000ff000001fe0019bff003c0199fe1cdf33fc3f7fff0000000003e0000007f3ff
  | 0, 7 => 0xff0007ffffffc00000000000000000000001fe0019b003ff36dfe001ff00000000007f800000000007f8007fffffffff800007ff00000ff807fffffffffffffffffe1f0000000199995cd33332b379970000000003e0000007f000
  | 0, 8 => 0xfdb7fffff370000000001fffff0000000001fe1e000003c0001fe000c000000000006003333039b6666066f32fffff99fff8cb33fff0200038000ff000071fe001e2ffc00001fe001cd3fc003f7ff800003fc000007f800003fc
  | 0, 9 => 0xcdb00660002ccccacde6400000ff000e69fe0019bff803c0001fe000c03fc3c0000e78e3c3c301dffffffefc3ff0007f8007fcff000cd800019b6000000000000000003fc00000000003fc003fe000066d800000007f80066c00
  | 0, 10 => 0x1fffffffff83ffffff0180001fb600ff000799ff5fbfffffffe00000003fc003fe00007ed80000000667fd7ec0000cdb00000000ffccacd80001fb600000001ffffffb000033000000000003fc33000707fd803fc3e18000000000
  | 0, 11 => 0xe00000000000000000fe001fffff00000f800000000003ffffffffffffc00000c9ff8066d800000007ffff80000fffffff8007fc0000000001fe00000000001fffffff00383f8001fe1f0c03fc330007f8003fc003fe7f8007fc00
  | 0, 12 => 0xf00007f800300ff0fe7fe39fbef0f0c077ffffffbf0c73c71e1e180effffffffff8e0003c00001c7f8007efc3000006600073400000f07fe019b6cccca001999959bcc00336c0000000003fc33000707f0003fc3e18000000000
  | 0, 13 => 0x1ff1ffff8783ffff0ff1f8600000cc000e69fe001ffffc0336d99995cd80000000007f992400000001999a99000e0fe0007f87c300ff0007f9fe649333351926666a64337fc001fffffff3fffffffff800003ffffc007ffff80000
  | 0, 14 => 0xe0fe0007f87c300ff000000019b6ccccae6d9999582cc800001ffffffffffffc01ff8066dbfffff9b7ffffe6ffee0fe0007f87c300ff0fe0000000000000e68000019b00800001ffffe0000000001fe0066db33328196666566f32
  | 0, 15 => 0xfdb667fd737ccffafdffffffff0000000001fe1fc003fc001fe001ff000003f9fffff8e000000007ffffffc0000000007f8000fffff007f9c1fc00000000001fe1fc003ffffe01fe1f0c0000000007f8003ffffffe7ffff803fc
  | 1, 0 => 0xfff807ff80300ffff07fe019b6ccccae6c0198198ccb8330001fe1f0803fc3f9ff8fff03fffc01fffff800c00ff000000007c0ff000ff80000000fffffffffffffffffc03ffe01ffe00fffffffffff07f03fffffe1fffffff3ff
  | 1, 1 => 0xcdb66665736fffffffffffe00000fff007fe001ff0000000199995cd00000000000066d8000000000000000001cf1c7ffff83bfff0cf17fe00000ff000001fe00000ff3fc00000000003ffffc000000780003f0001807e0783ff
  | 1, 2 => 0x667fd000ccffa007f9c1ff600ff0f87fffffffffffc0926600a320cc01408000e78e000000007fffff8800ff0007f800038ff000ffffe001b6cc00ae69980141b003fc001fe001ff3fc003c5ff8066dbfffff9b7f80066ffe
  | 1, 3 => 0x1cf1c7ffff83bff000f17fe39e38fffff077e1e19e2f0c0000001fe000003fc3c1ff800003300039a7f80066f321f0007f80003cff00001801fe1ffff0ffff9fe1fe1f0000000199995cd333328019870000330003fa660007ffff
  | 1, 4 => 0xf00007f800300ff0f0787fe00000000f81fe001ffffc00001fe001cd3fc00001fe7fffffffffc1d8000000000000007fffffffff00f01ffe39e38fff0c077ffe19e2ffc0336d99995cdbfffff37990066d800000007ffffffc00
  | 1, 5 => 0xff0007f8007fc00000f07fe019b6ccccae6d999959b00003ffe00000003fffff3600700003fffffe07ffffff3ffff3249999a8c90000000001fe000ff000ff800000000000336d99995cdb33328019870000003fc3e0007f87f3ff
  | 1, 6 => 0x1cf1c7878603bffffff178600000fffff00000001ff00c03fff99fffcdf33fff37990e78e3fc0001c7fffff8bffffffffffff800fffffffff801980ffff0e6dfffe19bffbfcc9200001ffc00000c8018f80fffc03c1e7f80780c00
  | 1, 7 => 0x1fffffffff83fffffff1f87fe000ff000001fe001ffff00306199995cdb3332b37990066dbfffffffe666566fff1f01f807f87c3ff00f01ffe019b6cc000e68000000000000001ffffe00003fc001fe7ffffffffffff807f87f3ff
  | 1, 8 => 0xfff807ff803ff000fffffc1fc0ff00f07801fe1fc0000000198001cd3fffffffff8066db300039a6666566f32fffff800000cb0000032002019b6ccccae6d99995fbffffff81fffe1ffffffc3ffff8066dbfffff9b0000000000
  | 1, 9 => 0xcdb6666573600cc0c0664019b6ffccae6dff9959bffbfc001fe001ff00000001fe0e7efbc3c301df878678bc3000007f800000fffff007f9c1fc000000f8001fe1fcffc0336dfffffcdb3332b3799000003300039a7ffffe6f32
  | 1, 10 => 0x7ffff800cccca00661c003f0000ff800001ffcffc03c0001e0000c03fc3c1fff07f03fffffe1800000000000fe0007f800300ff0f07fe019b6fffff001999959b00383ffe01ffff0c03ffff9fff07fd803fc3e1807f87f3ff
  | 1, 11 => 0x7f8007340000000001ffffffffffffffffff9b0000336c00001cd80000336017fff03fffffff8000000000ff0007f8007fcff0000000001fb6ccfcae6f99f95fbfff83f8001fe1f0c00003f800000003ffffffffffffffc00
  | 1, 12 => 0x66000734ccccacde65fffff00fff19601ffe6400783fedffffffdc0000000000e0003c00001c7800078bff1cfdf7ffff83bffffffdffe01fb6ccffae6e01fe1e0fffffffffffffffffc003ffff8066dbfffff9b007f8663fe
  | 1, 13 => 0xcdb0000000000cc0cc0000000000000001980019b00073c71e1ff80efc3ff3c5fffffffc00003ff807ffffc031cfdf7fffff3f0000000001fffffffffffffffffe00ff073f7de1e180ec000000000000003fc003fe6600066fff
  | 1, 14 => 0x1cfdc7878603bf0ffcfd787ffffffffff00000001ffff38c38e00001f10000003a00000003fc03c1e7fffffffff1cffff87ff83bf0ffff17860180000cc000401981e0ffc73f7de1e180effffffc5e1807ffffffffff80000003ff
  | 1, 15 => 0x7fffffff00fff007ffc1fc000ff0f8601fe198ff80330199981cdb3330337997ffffc00000007f80000000ffffffffffffffffffff80001fff00000007ffffffffff83f8000001f0003fc3f80000000333328006666566f30
  | 2, 0 => 0xf1c007ff80300ffff07fe01980cccc0e6c0198198cc870001fe001cf3fc003f7fffffffc0000000000007fc00fffff8000000000ff000001fe000ff000ff800001fc003ffffe00001f03ffffffffffff8e3fffffff8000000000
  | 2, 1 => 0x7fffffff00007ff9b6fffffffc000000000073c71ffffe0effffffc400000003fc0039a6600066f3200cc0007f870200ff0cc7fdfffff00000001ffffe000000336d99995cdb3000337990000033332b9a6600066f32
  | 2, 2 => 0x66665736cc000cde65fe000ff000ff9fe0001f0000330199981cdb30003379900000000000007ffff803fcfffffff8007fcffffffffffffe00ffff0ffffffe1ffffffcc93fffffffc00003ffff8f80fc03fc01e007f800ffc
  | 2, 3 => 0xcdb7fffff36ffccacdffc0198000cc0e05999819bcc803ffe01ffe00c03ffc01ff806603fffff9b7ffffe6ffe00cdb00000000ccffacd8003e03fff00f079fffffffffc7c001fe0000f3fc003c7e1ff8003ffffc007ffffffffc
  | 2, 4 => 0x66000734ccccacde6401980cc000e69999819bcc803f6d99ff5cdc0000000000e78e3c3c301dfff867efc3e0cc0006607c200cc0fe7fe0000000fff007ffffffffffffffe01fffffc03ffffe018e7ef800000007fffffec00
  | 2, 5 => 0xe0000000007c0ff000ffffe3e03fff00f07801fe1fcffc00001fffffcd3300033799007ffffffffff807ff803ffff00000000000ff000ff80000000cccca001ffffe00cc000001ffffffff3000337ff800003ffffc007f80000000
  | 2, 6 => 0xe00007f8007f4ff000ffffe00000cc000e69980019bff87c07ffe01e0f3fc03c07ffff8003fc003fe007ff80000ffcdb7f8007fcfffffffffe01e0000ff000600001e0fffffffe00000003fffffc4000066d803303816666566f32
  | 2, 7 => 0xe0fe0007f87c3ff00f01800019b600000001980019b0038fffe01ffff1c03ffc3a007ffffffffffff800007f3ff1cf1c7878603bf0f0cf17ffc1fc000ff0f8600001fcffffc00001fffff003ffffe01807edbfffff9bffffffefff
  | 2, 8 => 0xff324800000c90000032003ffffffffffffe01fe1e0ffc03c000000000003fc3c1ff8066033332b9b6666566f3200cdb006607020000000001c60410f0f3f8800000040f000001ff994003ff32801fe7f8003fc003fe7f80066ffe
  | 2, 9 => 0xe0fe07f807fc3ff00ffe00600000cc000e680000198ccbfc00066000320cc000c86680000333fc39a667f866ffe00cdb7fffff36fffff007f9fffff000000000000000ffc0000199981cd33330337990066dbfc000007fe6566ffc
  | 2, 10 => 0xe0cc0000007c000ff0fe7fffffc000000001fffffff00003ffe01ffe00c03ffffe018066dbffffc000000000000000007fffff34000000000001fffff000ff801ffe00ffc03f6d99995cdb33febf799007ffffc00001ff800003fc
  | 2, 11 => 0xccccacd80001f8000f0000601fe1f8f0fffffe00001fffffffffffffffffc00003fffffff803fc00cdb007f8000ccffacdff83e03ffffffffffe01e03fffffffe01fe000ffffffffff807edb33feb9be666566f32
  | 2, 12 => 0xcdb6666573600000cc66400000fffff0000000000ff3fc001fffffff3fc003ffff8ff8ffc3c301dfff87f8fc3ff000198000c8000000000001ffffffff007ffffe00ff00000001ffe00003ffc000071871c00003e27fffffffff
  | 2, 13 => 0x1cf1c787fe03bf0f0cf1786019b6ffccfe7d999959bccbfcc93ffffe003ffffcc9fe7ff8e3fffffffffffffffffff0007f8007fcfffffffffe019b600cc0e6c019819bccbffffe00000003ffffffe018066db33feb9b667fd66ffe
  | 2, 14 => 0x1cf1c787fe03b000000000001fff0000000199fff9b00073c71e1e180effffffffe18e7fffffffc1dffffff8bff00cdb7fe657feccccacdffe01e0000ff000601e01e0f0f83f8001fe1f0003fc3f9fff07fdb33febfbe67fd7ffff
  | 2, 15 => 0xcdb667fd736fffffcdffdfffffff000ff9fe001fffffff36dfffffffbfffffffffff9900cccc06499998190cd1cf1c7ffff83bf0f0cf17fe01fff00000006000000000073c71e1e180efc3c33c5ff8066d800000006666566c00
  | 3, 0 => 0xe3000000007c4000000e80038000f0000071fe001ffffc7fc7fffffe0fffffffc7fffffffc03fc3e1ffffffffffe0ffb7ffffff7fffffffffe019b6cc00a069999959b003fc00000001ff000003fe018066d800003806666566f32
  | 3, 1 => 0x1ff1c7ff8603ffff0cf1f8639e38fff0c077fffffe2ffc7c07ffe01e0f3fc03c06000066db33feb9b6666566f3200cdb667fd7360000000001fffc000000001fffe1ff00003f8001fe000c03fc0000070000000003e0007f87f3ff
  | 3, 2 => 0x1ff1ffff8783f0000000001fffffffffff86000000000073c71ffffe0eff3f3bc5f98e78e3ffffc1dffffff8bc3ff00066000734ff000ffe65c1fc000ff0f8601fe1fcff073fffe1ffe0effffffffffffffffffffffffffff80000
  | 3, 3 => 0xff0007ffff8c8fffff327fbfffff00fffffe00001ff00c03fff99fffcdc03ffc000000000333fe8007ffff803fc0000000000000fffffffffe00000fffff007ffffe00ff00336dfffffcdb33feb37ff007fff33fff9be666566f32
  | 3, 4 => 0xfff807ff803ccfffcd801c1fc000ff0f87ffffffcffc73c01fffe00effffc3c5fffffffffffffff807f8003fcfffff80000000fffffff801fffff00ff0f87fffffff00073ff1e1ff80efc3ff3c5e18e78e3c3ff01dffffff8bff
  | 3, 5 => 0xcdb7fe67f36ffccfcde65fffff00000193fffffff0040006d98015cd33002b37997f8003fffffffff8007ffffe0fe07fffffc300ff0fe7fffffff00ff0ffe01fe1fffff83f8000001f0c00003f8018066db3332b9b0000000000
  | 3, 6 => 0xe0fe0000007c300000fe7fe019b6ffffffffffffffffff83f8001fe1f0ffffffffff8000000000000007f87f3fffffff80000000fffffcd801c1fc000000001ffffffc0000336d99995cdb33febffff8066db3332b9b7fffffff32
  | 3, 7 => 0xcdb00000000fffffff8003e03fff00f079fe01e0000000001ffffe003fffc001fe7ffffffffffffff800003fc1f33fff99f83dff33f018003fe3ffff0f07fe1e19e2f0c73c71ffffe0ef3332b05997ffffc00003fe000007fc03
  | 3, 8 => 0x1cf1c7878603bffffff17fe000000000000001ffe00003fffff99ff5fdc000000000707f0003fc3e1807f8783ff00cdb7f800734fffffcdffc019b6fffffffffffff9bffffcc9200660304cccd4c866f07ffc03fffe1807f87f3ff
  | 3, 9 => 0xff3249999a8c9330003219a01fffccccae6d99fff9bccbfcc9266000320cccd4c8668066db3332b9b6666566ffe000007fffffff00000ffffe38000f0000071fe001e2f0c0336d99fffcdb33fff37990066db33feb9b007f8003fc
  | 3, 10 => 0xff324800000c9333353219a39e38f0f0c077e1e19fff0c73c71e1e180efc3ff3fdff8066db3332b9b0000066c02fffffffffffffccccacde65fe03fff00fff9fe01ffffff8c38e001e7f10003cc3a00707f03fffffe1fffff803fc
  | 3, 11 => 0xcdb7fffff36fffffffffffe00000000000660006400003fffffffe0fc03ffc0000000003ff328007ffff803fc000007fffffff00000007f9fe000ff00fff9fe01ffffff83fec00000003ffffffe000ffffccfffc0599fff80000
  | 3, 12 => 0xcdb00000000fffffffffe39e38f0f0c077ffe19ffffc03ffe01ffe00fffffc06000066db3332b9b667ffe6f32fffe07fff87ff0000000001fffffccccae6dfffffffcc800001ffffe0f3ffffc01fe7ffffc00003fffffffffc03
  | 3, 13 => 0xfffffffe657fe000000000001fffccfffe6e000000000000001ffffe003ffffc0198000003fffc0007ffff803fcfffe07ffffffffffffffffe01fffccfffe6ffffffffffffcc92000000000000000000ff8ffc3c301ff878678fc3
  | 3, 14 => 0xff3248019a8c90033532003fffff00ff0001fffffffff000001ffffe003ffffc01fe7f8003fc003e07f8007ffff00cdb66665736ffccaffffe39ffff0fff077e1e19e2f0fff36dff995ffbff32bffff8e78e3c3ffc1df878678bc3
  | 3, 15 => 0xfffe07f8007fcffff0ffffe00000fffff00001fe0000000336d99995cdbfffff37ff0e78e3ffc3c1dfff87f8bc3ff0007f8007fcfffffffffe39ffff0f0c077e1fffe2f0ffff81fffe1ffc03fc3f9ff8e78e3ffff01dffffe78bff
  | 4, 0 => 0x1cf1c7878603b0000000001c000000ff0f8600001fcffc73c71fff9c0effff3bc5fff1871c00003e200000000001c0007f8000380000000001c7fc700ff0f8e01fe1fdffc0336c01fe1c0bfffff37ff0ff8e7cfc341df9f86f8bc3
  | 4, 1 => 0xfffffffffffff00ff0fe00000000fffff001ffffe00ff073c71e1e180efc3fffc5e1fffffffc003ffff8007ffff1f01b7f80503cff00a01800019b600000e6d999959b00b83f8001fe1f0c03fc3f9ffffffffffffc1dffffffffff
  | 4, 2 => 0xfffff800007ff00000ff806019b6ccccae6d99995ffccc73fffe1e180efc3c33c5e1f07f0003fc3e1807f87f3ff1cf1c7ffff83bf0ffcf17fe00000000000000000000ffc0336d99995cd8033280000707f0003303e1007f87f3ff
  | 4, 3 => 0x1c0007f800038f0000f178639e38fffff077fffffffffc03fff99995cdf3332b37990078c333fe819e67fd78bff1f0007f80783cff00f018003e03fff00f079fe0000300003fec01ff400c03fe800007e7fe3ffffffdfffffffbff
  | 4, 4 => 0xfffffffffffff0000000001fe649333350006666a643307fffffe01e0fffc03c060070000003fc3e0000007f3ffffcdb00000000fffffff8003e03f0000007800000030000336d99995cdbffffc000070000003fc3e0007f8003fc
  | 4, 5 => 0xfffffffffffffff000ff800019b6fffffe6dfffff9bccb8c38e00001f103c3cc3a1e00000003fc000007f8003fcff000000000c80000032003c1fc000ffff8601fe1fcfffffffe00001f0c00003fe01f1871c3c3cfe2000000743c
  | 4, 6 => 0xfffff007f9ffffffffffffffffffe2fffffffffffffffc0000000007f99240000064fffffffffffffff80000003fffffff801c1fc000ff0f8601fe1fcffc73fffe1ffe0ec000000000707ffc03fc3e1807ffff3ff
  | 4, 7 => 0xff000000000000000000001c1fc000ff000601fe1fcffc73061ff9940ebff32bc5fff07f0003fffe1807ffff3ff00fffffffff37fffffcdffc019b600cca005999959b00003fffffffffff33fff37ff800003ffffc007fffffffff
  | 4, 8 => 0x7f800000fffff0000001e0000f0000601fe1fcffc73c71e1e180efc3ff3c5e18066ff3333f9b66667e6f32e0fe0007f87c300ffffe7fe019b6ffccae6d999959bccb83ffe01fe1f0c03fc3f9ffffffffffffc007ffff803fc
  | 4, 9 => 0x7ffff800ffcca007f83e03fff000079fe01e0300000001fffffcd80000001ff0e78e3c3ffc1df87fff8bc3ff324fffff8c9fffff007f8019b6ffffae6dffff59bff800001ffffe003ffffc07fe000003ffffc007ffff803fc
  | 4, 10 => 0xfffffffffffff0000000001fffff00000ffe00001ffffffc001fffe1ff3fffc3ffffff800000003fe000007ffff000007ffff800fffff007fffe649000001920000000003ffffffffffffffffff37ff000003fc03c1e0000000000
  | 4, 11 => 0x7fffffff00000007fe01fc000ff000601fe1e0f0c7c07ffe01e0f3fc03ffe01fffffffffc3ff8000000000fffffff8007fcfffffff8003e03fff00f079ffffe0300073c71ffffe0ec03fc3c1fff0000000003e0007f87f3ff
  | 4, 12 => 0x7f807800ff00f00001fffffff00fffffe01fff00fffffe00000003ffffff800007ffc03fc001807ff8000000cdb7fe65736fffffcdffc00000fffffffe0000000ffc0336dfffffcdb3332b37ff0e00e3fc03c1c7f80780800
  | 4, 13 => 0xfffffffffffff00000007fe00000fffffffe0000000003ffffe00001ffc00003f8018e78e3f3f381dffffff8bf3e00e0000007c0000000e00001ff6ccffae6f99ff59bcc873c71ffe1e0ffc3c33c5e18f80ffffffc1e7ffff80ffc
  | 4, 14 => 0xfff807ff8030000000000019b6fffffe6dfffff9b00073c71e1e180efcfcf7cde7800003ffffffe00000003ff1cf1c7e7ff03bfcffef17fffe6493333519200660643340336d99ff5fdf3332b37ff807ffc0000000007ff80000
  | 4, 15 => 0xcdb7fffffff00000000000000000000001fe001ffffffc001fe001ff3fc003fffffffffc00000007ffffffc00ff0007f8007fcff000fe7ffc61c70f003f881e0061d00073c71e1e180efffc3fc7e1fffffffffffff807ff80000
  | 5, 0 => 0xcdb66665736ccffacde65c1fc000000f8000001fcffc0007e0001e0000003c00007ffffc03fc3e1807f87f3ffff0007f8007fcff000ffffffffff0000000199ff5ff003ffffe00000003ff32bfe000066dbff32b9b7f800003fc
  | 5, 1 => 0xff000000007c000000fe7fffffff00000001fffe1ff0000336d99995fff3332b37998066db3332b9b6666566f321cf1c7878603bfff0cf1787fe6493333519200000643340336dfffffffc0000001ff8066dbfffffffe666566f32
  | 5, 2 => 0xffffffffff8000000000001fe000ff000ff9fe01fffffffcc926666a324cccd4c8000e78e3ffc301df878678bc3fffffff80783cfffffff8003e03f00000001fe01e03003fcc926600a324cc014c8008e7efbfffff9fffffffefff
  | 5, 3 => 0xf000078000300ff0f0786019b6ccccae6dff9959bcc803ffe01ffe00c03ffc00000066d80000000667fd66c00e00007f8007c0ff000fe7fffffff00000001fffffff00073c71ffe180ec000000000707f0003fc3e1807f87f3ff
  | 5, 4 => 0xff00f01801fe000ff000ff9fe001ffcc80336c00000003ff32b36007ffffffc000007ffffffffcff324800000c900000ff80639e79f0f3d077e1e7be2f0fffffffffffff00000000000e78e003fc001ffffff8bff
  | 5, 5 => 0xcdb66665736ccccacdffffe000ff000ff9980019bccbfff8001fe1f0ffffc3ffff8066dbffffc007ffff803fce0fe0007f87c300ff0ffffe019b6cc000e6d980019bcc80000000000003fffffffffff8003fc003fe7f8007fffc
  | 5, 6 => 0xfffffffffff36fffffffffdfe000ff000ff998001ffffc0000001ffe00c0000000007fff03fffc3ffff8007ffff1f01ffffff83fff00f01801c1fc0fffffffe01fe1fcffc0000001fe1f0c0000001ffffffffffffc007ffffffc00
  | 5, 7 => 0xfff807ff80300fff00000019b6ccccae6d9801403003ffffffe01fffc00003fe01f07f0003fc3e180000003fcff000660007f4ff000ffffffffff00000ffffe01fff00c000000000000000003fe018066db3332b9b7fe67e6f32
  | 5, 8 => 0xe0f00007f87c300ff0fe7fe019b6ccccae6c0000000ccbffffe01ffe00fffffffe000066d800000006666500000000007ffff800ccffa007f80000000000e01980019bcc80000000000003ffffffffffffffc00003ff800007fc00
  | 5, 9 => 0x1cf1c7878603bf0f0cf1787fe000ff000ff9fe001ffffc73c7fe1e1e0efc3c3fc5e18ff8ffffc3c1fffffffffff00000007f8000fffff00000019b6ffccae6c0000000003fc001fe001ff3fc003ffff807e0003fc381807f87e3ff
  | 5, 10 => 0xff324800000000000032001fe000333351906666a643340336d99fffcdf3332b37990066d800000006666566f32fffffffffffffff00f018003e03fff00f078000000000000001fe001ff00000001ffff8003fc03ffe7f8007ffff
  | 5, 11 => 0xfffff800007ff0000000001fffff00000001fffffffffc0000000000003ffffffe0000000000003ff8000000003e0fe0007f87c300cc0fe7fffe649333351926666a0033383f8001fe1f0c03fc3f999707f2403fd7e1807faff3ff
  | 5, 12 => 0x1fcdfffe67f3effccfcde65c1fc000cc0e0401fe1fcccbfffff99995cd80000000007fffff3332bffe66657ff33e0ffb66665736ccffaffe65fe009ff005ff9fe00bffffc03ffe01ffe00c03fc000007ffffffffffff800007fc03
  | 5, 13 => 0xe0fe0007f87c300cc0cc665fffffffff0ffffffffffffc00001fe0000000000000007066db3332bfb666657ffffffcdb7fe657fe000000000000000333351920000000334000000000000003fc0000000000000000001999a990cd
  | 5, 14 => 0xffcdb66665736ffccaffe65c1fc0fffff001ffffffcff3fffffffffffffffffffffffffffffffffffffffffffff1f0049980280833005000000000000000001fe0000000383f81fffe1f0ffffc3f9fffffffffffffffe67fd7ffff
  | 5, 15 => 0x7fff8000ffff0007f9ffffffffffffffffffffcc800c920066a00400cd400007fffffff32bff7ffffffffffffffe67fd7f7fffffffffffffffffffffffff995fffff83f8001fe000003fc3f9fe707fd80000000667fd7fc00
  | 6, 0 => 0xfffffffffffffffff0fffffffffffffffffffffffffff383f80000000000000000007fffffffffffffffffff3ff00000000000000000000001c1ff6ccffafef999959bccbffffffffffff3ffffffffff07fdb33febfb8000000000
  | 6, 1 => 0xffffffffffffffffffffffffffffffffff87ffffffffffff36c00000003ff32bfe0000000003fc0000000000000ffffb7fffd7ffffffaffffffffff00000001999959b003ff36dff995ffb3332b37997fffff3332b9b6666566f32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92ab6fffffa80fffff567f9d0a8055550fb6aaaa1fcfff7befbffffefeeaaabe8555c955b6aaabc007ffffab154ed5496eaa87ffdd550fffff6fdffaaaaf849fffffbf55321400aaaa0f6d55543d9fffffffffffffffd5557d4eab
  | 0, 1 => 0x485002828015b50500f07876fdffaaaaf849fffffbf55323e80abfe0f6d57fc3d9ffef7df7ffffdfdffffffbbffed5496eaa87ffdd550fffffd1fc055ff0fb6abfe1fcffedfbfffffffedbfffff7fff7ffffeaaabe127ffffffd54
  | 0, 2 => 0xff5497faa87ffff550ffffe4b9b6ccccae6d999959bcca4aadbffffea02aaabc01545bf7fffffff527ffffefffcfffffffffffffaaaafa9d57fea92ff550ffffeaa1fffffb7fedbbff5fff77febffffc0000155541402aaa82b3fc
  | 0, 3 => 0x2544966220736cc440cde6400000555507b60000000aae02a80abfe0a0157fc159fe2e78e3c3c30bdf878678bc3c8f002afa83db55f50f67fe4b9b68888a849999959b44323e800154000157fc3d8aa7ffffffffffffd5557d4eab
  | 0, 4 => 0xfffffd5557c24fffffffaa9d0a8055550fb60000150aad20400aaaa0f6c00000815580000000000002aaa82b154e8fe02aff87db55ff0fe7ffdaa92dd550fffbaaa1ffffcdc17f5401f092a803c26005bf7feaaabe127ffffefd54
  | 0, 5 => 0x25449662207368800089c456fdffaaaaf849fffffbf55002ada0155e00002abc00007faa4bfd543ffffaa87ffffb7effffffffb6fffffdfffdd0a8055550fb6aaaa1fcffc9512598881cdb31103379936aa4955543ff8000054eab
  | 0, 6 => 0x2544966220736cc440cde65fffffaaaaf8495555f530024aadbffffea03ffffd59fe647d0157fc1edaaff87b3ffff5497faa87ffaa000a9d576e892ff550d49feaa1bfff3b7fa5bbfe1fff77fc3ffffffaa4bfd543ffffaa87ffff
  | 0, 7 => 0xfffffffffffffaaaafa9d576e892aa000849feaa1bf553ffffffffffffeaaabea755ffaa4bfd543ffffaa87ffff6d5490000057f00000a98066f5ffaaaaf8495555e130009736d99995cdb3332b3799742a0155543edaaaa87f3ff
  | 0, 8 => 0xfffffffffffffaaaafa9d57fffffaaaaf849fffffff55323e80abfe0f6c02a82815592e64b333039b6666066f3212ab69155780022aaf00001bca10ff5507f7feaa1eeffffd525feaa1ffffd543ffffc90003fd541407faa82b3fc
  | 0, 9 => 0x25cdb66665736ccccacde656e892ff550f6dfeaa1bfffb23e80abfe0f6d57fc3d9ffffffffebebebfffffffffd7ff5497faa87ffff550fffff6fdffaaaaf8495555f13003fd52554001093fd543feaa5bf7feaaabe127ffffefd54
  | 0, 10 => 0x17abfd5557824aaaaf01801dbff6ddffafffbbff5ffffffffff5555f093ffffffeaa76ffda22aaa126effd7fd54b7effd5557c24fffffdfaa9fffffaaaaf849fffffff55283b800154100157fc378aa7ffffffffffffd5557d4eab
  | 0, 11 => 0xe85400000040055550fe2a9fffffffffffff5555f53aad20400aaaa0f6c000008155dbf7feaaabe127ffffefd54fffffffffffffaaaafa9d57fffffaaaaf849fffffff553a3f80abfe1f6d57fc3f9ffffaa4bfd543ffffaa87ffff
  | 0, 12 => 0xc8fa02aff83db55ff0f67ffffffffafafaffffffffff5d73c71e1e185efd7d73ddebffaa4be9402bfffaa87ffd7ed5496eaa87ffdd550ffffe4b9b6ccccac49999959bcc2dfbff5555f093fffff7eaa747f0157fc3ed80550542ab
  | 0, 13 => 0x5ff1ffd78797ffaf0ff1f864a892cc440e6dbaaa1bfdd89736d99995cda2222a27116d192488894001999a99044e8fe02aff87db55ff0fe7ffb4649333351926666a64337ffffffffffffffffffffffc955b7ffffd407ffffab3fc
  | 0, 14 => 0xe8fe02aff87db55ff0fe7fe4b9b6ccccae6d999959bcca4aadbffffef6fffffd59ffdbf7fffffffdb7ffffefffee8fe02aff87db55ff0fe7fe4a89200000a6c000011300a4aadbffffea03ffffd59fe12e6db3332b9b6666566f32
  | 0, 15 => 0xedffb6effd7ffddffaffffffffffaaaaf849fffffff553fd525feaa1ffffd543fffffffffeaaabe127ffffffd5492ab6fffffa80fffff567f9d1fc000aa0800abfe1fc553ffffffffffffeaaabea755fffffffffffffffffffffff
  | 1, 0 => 0xc8fb6aafffbdb55ffff67fe4b9b6ccccae6d999959bccba3f80abfe1f6d57fc3f9ff8bd54aaaa80125555000c00ff5497faa87ffff550ffffe00000555507b6aaaa0acffc02ada0155e00157ffd58aa7d7fb7fffffedfffffff3ff
  | 1, 1 => 0x25cdb66665736ddddadfeedfea92aa000849feaa1ff5509736d99995cda2222a271112e6da2222a124444544c00defbefffffbfbffffff77ff2556dfffff501ffffeacff3fffff5555f093ffffffeaa647c0157f41edaafe87b3ff
  | 1, 2 => 0x80ab26effd280ddffa567f9ffffffffffffffffffffffc480124400a0008801400006f7df6aaabc107fffffb954ff5497faa87ffff550ffffe4a0b68800a8491001413003fd525feaa1ffffd543ffffdbf7fffffffdb7ffffefffe
  | 1, 3 => 0xdefbefffffbfbffffff77ffbdf7dfffff7f7f5f5fe2faf23e80abfe0f6d57fc3d9ffdba24bb91039b7faa86ff761700955000024aa000018006e1ffaa0af8495415e130009736d99995cdb3332b379976aa4b75543ffeeaa87ffff
  | 1, 4 => 0xc8fa02aff83db55ff0f67fffea92ff550ffffeaa1ffffedd125feaa1edbfd5437fff7ffffffffffffd5557d4eab000002aaa83db0000000557bde38fff5c7f7ffeb9eeffedfbffddddfcdbfffff7fbb5bf7feaaabe127ffffefd54
  | 1, 5 => 0xff5497faa87ffff550ffffe4b9b6ccccae6d999959bccadfbff5555f093fffff7eaa7d7fb7fffffedfffffff3ffda3249999a8c92222520113fffffffffffff5555f53aac9736d99995cdb3332b3799747f0157fc3edaaff87f3ff
  | 1, 6 => 0xdefbefd7d797bffffff77af2556dfffff5015555e00aa097bff99ddfcdb33bbf37996f7df7ffffdfdffffffbbffffffffffffea4fffffffff96fdd2ffff0f6dfffe1bfff9204000000056c0000080018b80fea803c125500780c00
  | 1, 7 => 0x5ffbffd7d797ffafaff1f87fea92ff550d49feaa1ffff09736d99995cdb3332b379912e6db7776bffe666566fbb1701fffaafbffaa00f01d564b9b6ccccae6d111151388a4aadbffffea03ffffd59fe7ffffffffffffffffffffff
  | 1, 8 => 0xab68055780055fff562a9d1fc000aa0800abfe1fc5509512598881cdb755437fbb12e6db3332b9b6666566f3248100000000490000020003dbbb6ddddafffbbbb5ffffffffa5fffe1ffffffc3ffffdbf7fffffffdb55557c4eaa
  | 1, 9 => 0x25cdb66665736ccccacde656f9b6ffddaf6dffbb5bfffbfd525feaa1ffffd543ffffffffffebebebffd7d7fcfc392ab6fffffa80fffff567f9d1fc055ff0fb6abfe1fcffedfbfffffffedbbbbbf37dd5bf7ffbbbbf9b7ffffeff76
  | 1, 10 => 0x92ab6fffffa80eeeef44771d0aad5555ffb6aaabffcfff23e80abfe0f6d57fc3d9fffd7fb7fffffedd5557d42abc8fa02aff83db55ff0f67ff6fdfffffffd49ddddf9bee3a3fdaabffff6d57ffff9fffffffffffffffffffffffff
  | 1, 11 => 0xb74497faa87b6aa00089d55ffffffffffffffffffffffc95124000014d80000226017ffffffffffffd5557d4eabff5497faa87ffff550fffffdbfb6ddfdafffbbfb5fffffa3f80abfe1f6d57fc3f9ff80000155541edaaaa82b3ff
  | 1, 12 => 0x2544966220736cc440cde649176d00aaf0920155e40007ffffffffffffeaaabea755ee2843d5541fdfaaa87bbfffffffffffffffffffffffffdbff6ddffafffbbff5fffffffffffffffffffffffffffdbf7fffffffdb7ffffefffe
  | 1, 13 => 0x25cdb44445424ccccacda204a89288000849988819b44373ef1ebff8fefd7ff3ddffb6aa4800002bf8000054c03fffffffffffffaaaafa9d57fffffffffffffffffffffffffffff5f5f5feaaabea74192a24b75543ffe622066fbb
  | 1, 14 => 0xfcffc787d657bf5ffcff7aedaa9255550d480000153aa0841040000101000000220000000000000002aaa82b1545cfbef87d797bf0faff178791b0055dd07b6abba1ecfffffffff5f5f5fffffffffeb80000155541ed80000002ab
  | 1, 15 => 0x2aaa83db0000000557d1fc055ff0fb6abfe1fcffc9732599981cdb3330337997ffffeaaabe127ffffffd54ffffffffffffffffffffffe0000000000000aaaa0ac553a3f80abfe1f6d57fc3f9ff92e6db3332b126666566f30
  | 2, 0 => 0xc8fb6aafffbdb55ffff67fe4b992cccc0e6d999819bccbfd525feaa1ffffd543ffffb6aa4800002120000054c00fffffd5557c24fffffffaa9fea92ff550ffffeaa1ffffffffffffffffffffffffffffffffffffffffd5557d4eab
  | 2, 1 => 0x92ab6d555795bfffff562affffffffffffff5555f53aaf7befbffffefeffffffddffdba24bfd543db7722066fbaa0ee02aff879255ff0de7fdfffffaaaaf849fffffff5509736d99995cdb3332b379912e6db3332b9b6666566f32
  | 2, 2 => 0x2544966220736cc440cde646e092aa00084954000130009732599981cdb3330337994955b7ffffd407ffffab3fcffffffffffffffffffffffffffd2ffff0ffffffe1ffffd20400aaaa0f6c000008155c2d54957fc1522aff82bffc
  | 2, 3 => 0xb7effffffffb6fffffdfffc4b992cccc0e6d999819bcc802ada0155e00002abc00005bf7fffffffdb7ffffefffeb7effd5557c24fffffdfaa82e03faa00f049feabeaf5517d425f4a005ffe9403c7e1fffffffffff527ffffffffc
  | 2, 4 => 0x25cdb66665736ccccacde644b992cccc0e6d999819bccbb7fedbbff5ffe22aaaa755fffaebebc32bffffae7ffd7e8dc02aee87db55dd0fe7fe0000000000000aaaa0ac551b7ffe0155f5fc02abea601fffffeaaabe127ffffffd54
  | 2, 5 => 0xff5497faa87ffff550ffffe2e03faa00f049feabeaf552dfbfffffffedbbbbbf37dd0055b557ffded80557802abfffffd5557c24fffffffaa92556deeeef401ffffeacdd095125baaa1fff3110337ddc955b7ffffd407ffffab3fc
  | 2, 6 => 0xff5497faa87ffff550fffff4a892dd550f6dbaaa1bfff85c07f5401e092a803c06007faa4bfd543ffd500054eabfffffffffffffffffffffff91f4055ff07b6abfe1ecffffffff5555f093ffffffeaa12e6db3332b9b6666566f32
  | 2, 7 => 0xe8fe02aff87db00aa0a85564b9b68888a849999959b44086bde0155f01002abc22007ffffffffffffffffffffffdcf1c7afae3fbf5f5cf77ffd1fc055ff0fb6abfe1fcffdb7ffe0155f5fc02abea601fffffffffffffffffffffff
  | 2, 8 => 0x48100000000490000020003fffffffffffffffffffffff23e80abfe0f6d57fc3d9ff92e6db3332b9b6666566f3225cdb666657368888a89c44000000505050000000000a24a249ffbb4a03ff76959fe7faa4bfd543ffffaa87ffff
  | 2, 9 => 0x7a556d5007d5baa00fa80064a892cc440e6d988819bccb6840066220324cc440c866d2f74b77fc3db6eff86fffeb7effffffffb6fffffdfffdfffffaaaaf8495555f530009732599981cdb3330337995be6dbff76b527feed6fffc
  | 2, 10 => 0xe8fe02aff87db55ff0fe7fffffffaaaaf849fffffff55002ada0155e00002abc00005bf7fffffff5255557c4ea8b7effffffffb6aaaaf89d540156d55fff7b60155e00aafb7fed99dd5cdb77febffbb490003fd541407faa82b3fc
  | 2, 11 => 0x25cdb44445424ccccacda21d1fc050fa0ab6abfe1fcf5db5524000015fd55543feabb6aa4800002bfaaaa87fd57a5efb6effd6a4ddffadfff82e03fff55f7ff5401e03aaffffffffffffffffffffffff6ffdb77febffe677576fbb
  | 2, 12 => 0x25cdb66665736ccccacde6400000555505000000000aa3ffffffffffffffffffffffaff8ffebc3cbffd787f8fc3da100198880c922000201132556dfffff501ffffeacff002ada0155e00002abc000010820800002022aaa82f554
  | 2, 13 => 0xdcfbc7affe3fbf0facf17d64b9b6ccccae6d999959bccb6aedbffffea03ffffdd9fe7ffffffffffffffffffffffffffffffffffffffffffffe4b99244cc0e6c899819bccbfffff5555f093ffffffeaa52f7db77febdb6effd6fffe
  | 2, 14 => 0xdcfbc7affe3fba0aaca15564bdff88aaf84999ddf9b44173c71e1e185efd7d73ddebef7df7ffffdfdffffffbbff25cdb6eeed7ffccccacdf7791f4055ff07b6a1f41e0fafa3f80abfe1f6d57fc3f9fff6ffdb77febffeeffd7ffff
  | 2, 15 => 0xb7effffffffb6fffffdfffdfffffffffffffffffffffffffffffffffffffffffffffed1900cccc06499998190cd5cf1c7afae3fbf0f0cf17d60000000000000000000000173c71e1e185efc3c33c5e1dbf7feaaabe1277777e6d10
  | 3, 0 => 0x21041000004040000008800b8a10f05002f7eaaa1eef5f7feffffffeffffffffdffffffffffffffffffffffffffffffffffffffffffffffffe4b9b68888a849999959b441b5524000015fc00002a60192e6db3332b9b6666566f32
  | 3, 1 => 0x5ff1d7d78617ffaf0cf1f87bdf7dfffff7f7fffffeeffc5c07f5401e092a803c060052f7db77febdb6677566fbaa5efb6effd7b688aaa89d55fffd2aaaa0849fffe1ff55002a800154000002a800000747f0157fc3edaaff87f3ff
  | 3, 2 => 0x5ff1ffd78797faaa0fa1d07fffffffffffff5555f53aaf7befbffffefeffbfbfd5fdef7df7ffffdfdffffffbbffff54977220736ff550ffeedd1fc055ff0fb6abfe1fcffd73efbe1f5e5efd7fffddebfffffffffffffffffffffff
  | 3, 3 => 0xdabb6fffffac9fffff767fadaa9200000afe000015300c97bff99ddfcda22abe27114955b7ffffd407ffffab3fc000000000000055550562a92556dfffff501ffffeacff2dfbfffffffedbfffff7fff12f7ff33bbf9b66777e6f32
  | 3, 4 => 0x25effc4557c24cceefcda21f5fedffffffb7ffffffcfff7bea1fffe0feffffc3ddffffffffffffffffffffffffffffffd5557c24fffffffaa9ffffffffffffffffffffffd73ef1e1f585efc3eb3c5e1ef7df7ffffdfdffffffbbff
  | 3, 5 => 0x37cdff7667f36eeccfcde65fffffaaaaf8dbfffffff5549516d98895cdb3112b37997faa4bfd543ffffaa87fffffaff6ffffffdbffffffe7ffdbfd255ff0ffeabfe1ffffda15000000156c00002a001dbf7ffbbbbf9b55557c4e22
  | 3, 6 => 0xe85402aaa87db55550fe7fe4b9b6ddddafffbbbb5bffffa3f80abfe1f6d57fc3f9ff80000000000002aaa82b154fffffd5557c24fffffffaa9f5fedaaaaf801ffffffc5509736d99995cdb7776b7fbb12e6db3332b9b6eeed6ff76
  | 3, 7 => 0x25cdb44445424ddddadfaa82e03faa00f0495401e030024aadbffffea03ffffd59fe7ffffffffffffffffffffff1723fd5117824aa22f01800bfe3ffaf0f2fff5e1fe3f0f7befbffffefefbbbbf95ddb6aa4800002bf8000054c03
  | 3, 8 => 0x5cf1c7878617bf5f5cf77ae00000000000000000000003ffffffffffffeaaabea755f47f0157fc3edaaff87f3ffb7effffffffb6fffffdfffd6fdfffffffffffffffbffff68c926666a324cccd4c866f47fb557fffedaafffff3ff
  | 3, 9 => 0xda3249999a8c9333353219a4bdffcceefe6d99ddf9bccb68c926666a324cccd4c866d2e6db7776bdb6eeed6fffe000002aaa83db0000000557bca10fa5002f7feaa1eef5c97bff99ddfcdb33bbf379952f7db77febdb6effd6fffe
  | 3, 10 => 0x4810000000049111103208ab9e38f0f0c2f7e1e19e2f0d73c71e1e185efd7d73ddeb92e6db3332b9b4444544e22fffffffffffffeeeefedf77feabfff55fffffeabfffffc8438e001470100028c22007d7fb7fffffedfffffff3ff
  | 3, 11 => 0xb7effffffffb6fffffdfffdb420022000000662206411002ada0155e00002abc00004955b7ffffd407ffffab3fc000002aaa83db0000000557feabfff55fffffeabfffffffffff5555f093ffffffeaa0955b48aabc001155780000
  | 3, 12 => 0x25cdb44445424ddddadfaa8b9e38f0f0c2f7ebeb9eef5c02ada0155e00002abc000012e6db3332b9b6666566f32fffe97fff87ffaaaa0a9d57fffffeeeefe6dfffffffdda4aadbffffea03ffffd59fe7ffffeaaabebffffffffd57
  | 3, 13 => 0xfffffffffffffaaaafa9d564bdffcceefe6d1155f1388a4aadbffffea03ffffd59fe4955b7ffffd407ffffab3fcffffffffffffffffffffffe4bdffcceefe6dbbfffbfddb68c924444a0008889480002ef8ebc3c30bff878678fc3
  | 3, 14 => 0x48324801128490022520003ffffffffffd49fffffffff24aadbffffea03ffffd59fe7faa4bfd543ffffaa87ffff25cdb66665736ddddadfeecb9f7df0faf2f7e1f5fe2f0fff76dffbb5fffff76bffffae78e3c3c30bdf878678bc3
  | 3, 15 => 0xfffe97fff87ffffff0fffff2556dfffff501ffffeacff09736d99995cdb7776b7fbb2f78f7ebc3cbdfd787f8bc3ff5497faa87ffff550ffffeb9f7df0faf2f7e1f5fe2f0ffffa5fffe1ffffffc3ffffef7de3ffff1fdffffe7bbff
  | 4, 0 => 0xdefbefd7d797baaaafa1507d0a8055550fb6aaaa1fcfff7be79fffbcfeffff7bddff90820800002020000004400de5087faa83fbaa000a1557d3fc255ff0fbeabfe1fdffedfbfffffffedbfffff7fff2f78e7cbc34bdf9786f8bc3
  | 4, 1 => 0xfffffffffffffffffffffff2556dfffff501ffffeacff173c71e1e185efc3c33c5e1ffaa4bfd543ffffaa87ffff1701b55005024aa00a018004b9b68888aa6d999959b44ba3f80abfe1f6d57fc3f9fffffffffffffffffffffffff
  | 4, 2 => 0x6d5490000057f00000a98064b9b6ccccae6d999959bcc973c71e1e185efc3c33c5e1fd7fb7fffffedfffffff3ffdefbefffffbfbffffff77fe000000000000000000000009736d99995cda2222a2711747f0157fc3edaaff87f3ff
  | 4, 3 => 0xde5087faa83fbfa500f17d7bdf7dfffff7f7fffffeeffc9736d99995cdb3332b3799667dd377fe9fdeeffd7bbff1701fd5007824aa00f018002e03faa00f0495401e0300002ac80155400002aa800007f7ff7ffffffdfffffffbff
  | 4, 4 => 0xfffffffffffffaaaafa9d57b4649333351006666a643305c07f5401e092a803c0600747f0157fc3edaaff87f3fffffffd5557c24fffffffaa80a012000000480000003002dfbffddddfcdbfffff7fbb747f0157fc3edaaff87f3ff
  | 4, 5 => 0xfffffffffffffffffffffff6fdffffffff6dfffffbfff88410400001010141403a0a4955b7ffffd407ffffab3fc48100000000490000020003d1fc055ff0fb6abfe1fcffdb5524000015fc00002a60190820814143420000004428
  | 4, 6 => 0x55550562a9fffffffffffffffffffffffffffffffffffeaaabea755a408000000024aaaa83b155fffffd5557c24fffffffaa9d1fc055ff0fb6abfe1fcffd73efbe1f5e5ee82abe8541f47fb557fffedaafffff3ff
  | 4, 7 => 0xff54955000424aa000a9801d1fc055ff0fb6abfe1fcfff7b669ffbb4fefff76bddfff47fb557fffedaafffff3ffb7effffffffb6fffffdfffc4b9b68888a849999959b44097bffbbffffff33bbf37ddc955b7ffffd407ffffab3fc
  | 4, 8 => 0x92ab6fffffa80fffff567f891e0050f002b6abea1ecf5f73ef1e1f585efd7ff3ddeb92e6ff3333f9b66667e6f32e8fe02aff87db55ff0fe7ff6f9b6ffddaf6ddd9959beeba3f80abfe1f6d57fc3f9fffffffffffff527ffffffffc
  | 4, 9 => 0x92ab6fffffa80fffff567f82e03faa00f0495401e0300000000aaaa0e480000001552e7df7c3ebcbdf87d7f8bc3dabb6fffffac9fffff767fb6fdf6ffffaf6dffff5bfffa4aadbffffea03ffffd59fe4955b7ffffd407ffffab3fc
  | 4, 10 => 0xfffffffffffffaaaafa9d56daa9200000afe000015300ffffa5fffe1ffffffc3fffff6aa4955543ffaaaa87ffff92ab6fffffa80fffff567f890200000000920000040007ffffffffffffffffffffff80000000000000000000000
  | 4, 11 => 0x2aaa83db000000055691f4050fa02b6a1f41e0f0c5c07f5401e092a803c06007ffffffffffffd5557d4eabffffffffffffffffffffffe2e03faa00f0495401e030037befbffffefeffffffddfff42a0155543edaaaa87f3ff
  | 4, 12 => 0x12016d5007800aa00f00000feabfaa00faff5401f5300ffffff5555f093ffffffeaa0055b402abc000055780000b7effffffffb6fffffdfffc00000555507b60000000aac9736dbbbb5edb3332b37dd0b00f6a803c105500780800
  | 4, 13 => 0xfffffffffffffaaaafa9d5600000555507b60000000aadb5524000015fc00002a601ef7df7fbfbdbdffffffbbf7200400000040000000080004bdf6cceeae6d99dd59bcc973c71e1e185efc3c33c5e1cbd5ffffffd527ffffabffc
  | 4, 14 => 0xab68055780000aaf000016fdffffffff6dfffffbfff973c71e1e185efc7c73cde380000155541ed80000002abdcfbe7efff3fbfdffef77ffb4649333351926666a643349736dbbbb5fff3332b37dd8055b402abc000055780000
  | 4, 15 => 0x25cdb6eeed7ff8888a89d560000000000000aaaa0ac553fd525feaa1ffffd543fffffffffeaaabe127ffffffd54ff5497faa87ffff550ffffe460870a003808140061100173c71e1e185efc3c33c5e1fffffffffffffd5557d4eab
  | 5, 0 => 0xa5efb66775736ddffadfeedd1fc055ff0fb6abfe1fcffc0005a0001e0000003c00007ffffffffffffffffffffffff5497faa87ffff550ffffffffffaaaaf849fffffff553fffff5555f093ffffffeaa5be6dbff76bdb7feed6fffe
  | 5, 1 => 0xff5497faa87ffff550ffffffffffaaaaf849fffffff5509736d99995dff3332b3799dbf7ffbbbbf9b77777e6f32def1c7d78617bfff5cf77ae902001111019200000402249736dbbbb5ffe2222a275592e6db7776bffe666566fbb
  | 5, 2 => 0xffffffffffea4aaaafa9d51fea92ff550ffffeaa1fffff68c926666a324cccd4c866ef78e3ffd71fdfd78678bebfffffd5557c24fffffffaa82e03faa00f0495401e03001684124400a124880148000fffffffffffffffffffffff
  | 5, 3 => 0xc8fa0287d015b55ff0f67af6f9b6eeccae6dffbb5bfdd802ada0155e00002abc000052f7da22aaa126effd6fd54fa5407faa87dbff550fe7fffffffaaaaf849fffffff5537bc71ffeb8feeaa8328555f47f0157fc3edaaff87f3ff
  | 5, 4 => 0x1fea92ff550ffffeaa1ffffedf36d55115093ff76b7eaa7ffffffffff527ffffffffc48100000000490000020002b9e79f0f2d2f7e1e5be2f0fffffffffffffeaaabea755ef7df7ffffdfdffffffbbff
  | 5, 5 => 0x25cdb66665736ccccacde65fea92ff550fffdc881dbeeffffa5fffe1ffffffc3ffffdbf7fffffff527ffffefffce8fe02aff87db55ff0fe7fe4a892cc440e6d988819bcc800000000000015554158aa7faa4bfd543ffffaa87ffff
  | 5, 6 => 0xfffffffffffb6fffffffffdfea92ff550ffffeaa1ffffc00000000000000000000007fff4bfffc3ffffff87ffff1701fd5007824aa00f01801d1fc055ff0fb6abfe1fcffc00000aaaa0f6c000000155fffffffffff527ffffffffc
  | 5, 7 => 0xab68055780000aaf000004b9b6ccccae6d1111513889b5524000015fc00002a601f47f0157fc3edaaff87f3ffff5497faa87ffff550ffffedaa9200000afe000015300c000000000000000000000012e6db3332b9b6666566f32
  | 5, 8 => 0xe8fe02aff87db55ff0fe7fe4b9b6ccccae6d111151388bfffff5555f093ffffffeaa12e6da2222a126666566d1092ab6fffffa80fffff567f84a892cc440e6d988819bcc800000000000015554158aa36aa4800002bf8000054c03
  | 5, 9 => 0xdefbefd7d797bfafaff1787ffffffffffffffffffffffd73c7be1e1e5efc3c3fc5e1aff8ffebc3cbffffaffbfd792ab6fffffa80fffff567f96f9b6ffddaf6d5511513aabfd525feaa1ffffd543fffff47f0157fc3edaaff87f3ff
  | 5, 10 => 0x48100000000000000020001b4649333351926666a643349736d99995cdb3332b379912e6da2222a126666566d10fffffffffffffaaaafa9d562e03faa00f0495401e0300000000aaaa0f6c000000155ffaa4bfd543ffffaa87ffff
  | 5, 11 => 0x6d5490000057f00000a9807fffffaaaaf849fffffff55000000000000015554158aa00000000000ad8000000003e8fe02aff87db55ff0fe7ffb4649333351926666a64337a3f80abfe1f6d57fc3f9fff47f2557fd7edaaffaff3ff
  | 5, 12 => 0x37cdff7667f36eeccfcde65d1fc044ee0e24abfe1fcddbfffffddddfcdaaaabea71136eedb3332bbfe666576f33edffb66775736ddffaffeedfea9bff555ffffeaabffffc02ada0155e00002abc00007ffffffffffffd5557d4eab
  | 5, 13 => 0xe8fe02aff87db44ee0ec777ffffffffffffffffffffffe48001feaa0a02a8000015476eedb7776bffeeeed7ffffffddb7feed7ffaa88aa9d560000011110192000000022602a800154000157fc158aa00000000000000888809044
  | 5, 14 => 0xffddb77665736ffddaffeedf5fedfffffd01ffffffcff3fffffffffffffffffffffffffffffffffffffffffffff1200491002800220050000124000aa000001feaa0ac553ebf81fffe1f6ffffc3f9fffffffffffffffffffffffff
  | 5, 15 => 0x92aa07fff8280ffff0567f9ffffffffffffffffffffffc008920044a0000089400007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa3f80abfe1a0157fc3f9fe76ffda22aaa126effd7fd54
  | 6, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffa3f800154100002a82a0007ffffffffffffffffffffff92ab6d5557800aaaaf00001dbff6ddffafff99dd5dbeeffffffffffffffffffffffff6ffdb77febffc455554eab
  | 6, 1 => 0xffffffffffffffffffffffffffffffffffffffffffffffff76d55115093ff76bfeaa40550157fc14000550002a8ffffb7fffd7ffffffaffffffffffaaaaf849ddddfdb443ff76dffbb5fffbb32bb7ddffffffbbbbf9b77777f6f32
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 784 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 784 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 784 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 784 then wireAt i else 0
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
  | 4 => 1
  | 5 => 26
  | 6 => 337
  | 7 => 1213
  | 8 => 591
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x42f8615
  | 5, 0 => 0xf47d532ceee29c58e99a31f5e9973b3ce9072f53dfacfbfec571e7c3b10d4d7ab0f7d54d92aa1e108fd4d6328ad1f8e882654e867e6467b86e3638816b4b3aae6590293060934adb4f1df4eb4bf7d24c47c4bd9d476a57381de27aee1db96010132529c10eb58f82
  | 6, 0 => 0x35b7eedc34e409ad3485aa1234431617334a799e30e3552e2fcbabee2fcb057b2e6c024b2d70f4f92cd81e9a2cc470a82caf03bc29c282942868bc6c277a1cc4270d9af6260ab77c260033f725d51cc525103f7b24bd3c5a2388e114234c6368221cb35c21b7d7221fd500f11dab332e1c8bfb3f1c212e0519e4ccb419da1b2319d7d2791980683a18aa20c117261e40170e011016dc6ffc16acae381605267d15ae576d14820ea513ee82851152e2bb0f01ab7d0da4120c0cde007d0c47d89e0c449e520ba5eaec0acb36360a57333709932c00095f087e0937515f086ef330085434c0072c99b906e76257047c4d10035107b00164c8280123acfa00a68ee7
  | 6, 1 => 0x5c8ff9e15bd947e35bbe0abb5a7e06c25a69aca759c9e3a959a3fe58595609c858bb2dbc58af8863567b129355b599ea54c2e86d548f872c527d3402524bda185189dc655156849b509a85cd5031afdf4fb7de504f9ae58b4e7cffe54da1b48b4d0331b24ca619354b3e9d3f49dfc73649048f0148b85656489c325f487fd16d4732b86c465e42fb4601829145b50381459011d145821b86457ae7c64554ad2c44d4bd194441ba77442f1a9044169499438a9acc4220107b41c11710413c40103ffd82de3f8ac88b3f65e7f43ebb40d53df198993dc53ec43a39cd8139fe346c39d10b2e396ce822393373623929f3173828e4cc37dbcef535d7723735bfb221
  | 6, 2 => 0x8a8d2cdf89f7d1be88c4b2de875e0c5e873be07d8709e46086c6255e86b3ee7f84c738cd82015d0e817bd17a812efffb810cb5e880f3d90c8079e4b7800c6c327f54d1e87de191a77d5803057cfb40037c5316f07c4178027bea158a7a879e31793e80fe791d061277ac8df577672ddd7760554a76e08272765b8c9875dd18ce733bb1a07324aeaf72977178720a766e71b0ba0670d9a7496d76b1276c99978d6bd8c21e68e1cc7568d0e9c468589069680a6c7467bc39d967baf87d66bc691a66ac4a076683cde964cceaec64c99bd2639357ba62ed7ce961f278926133026661202bab60f5a0e760cce5f660726b075e72647d5e685b735e62a3b85e4dbcaf
  | 6, 3 => 0xb980bd87b96faa80b889273cb72dd5e8b661ce22b5eacb2db4e6d22bb46c44ecb43d4681b3a25d56b2a537b4b07e9806b0397270b0099d3fafed39c5af1d79d9aeed18b3ac51d227ab81b9b1aafb15e4aa9c3a83aa77a414aa1e1788a9f3d39ba99c9a41a824e7a0a7ccc80ea75b784ea62aa0f6a5c99a1da5627e44a52fdadba52699f1a5267c08a3e17beca39652c7a2cdfd3aa16eb0f0a13f706ca042f4f39f395bfc9f10b2649e7621af9e2e21019d84e3ab9d7b12599d7a1f5f9a7f5d0d9938f22899259f9c97ef140e955448fb939db20993719ac691fc2bdc91ed059790be1fe78e427e658dd0b7ad8c98cfbe8befd71f8bd1ffd18b3372418ac8214c
  | 6, 4 => 0xee29b779ed734f7cecf496f5eafbfc99e866021ce591a773e5340f8ee4af761ee48e3903e3c38a0ee387fa5fe2aae3c7e0c9961be0754e6fdf68e9fddd9fd9aadd14f813dc1f38eddaeb2d0cda278e90d9cc54e7d9c80dbad8c44eadd6e1a078d690940ed674c702d63167d1d531bd52d4c3268dd33d12c6d2566eebd23e51bbd1fe8ff3ce66b984cde12d76ccfc804eccc02013cc5b6996cc4a022fcbfe7f41cb78c11ac9ce824dc952d68ec882f4b2c84dee38c7e7eeb0c575afe5c463debec341170fc3354ef2c2dbc266c2ad72aec289b0abc24d49b5c0f3cf32bf40d2fabecb5088bdeaaff3bc90d3d1bc78b6a1bc53fda5bb40ceb2bb1c93a7bad05afc
  | 6, 5 => 0xffe8bc53ff64e739feb0d464fd110ed6fcf167bbfc8134ecfb7065a6f9c0bd78f8fca233f6606554f5059b1cf4a46474f4119779f3cdb32df28e4b8ef0295605ee6b1b96
  | 7, 0 => 0xda8d0900d8014360d3d499b0cf334f70cb169890c902a490c8af2c10c51f0e90c3989910c19d8830bffd62a0bf902b20bead1950be23e080baad0170b691bf30b5267ab0b4e86960b4428630ae507220ae0e5860ac65b250a448bfe0a35e04f0a27a3d70a04f85209c352630990f8f6095079ee093852f108c604af0877477e085434c0080ed2800769d0c807682a9a072a050b067c257e06702c4b062a64c9061fa53005f4b6be05adbcb60593684105097b7404f27c6e0469870f03ac647f039d8bc8032be6350307533202b50720029cf2ff0285c8da02364a0801d9bbc601c8edaf0195f83c0162624000e3454100c6e6fa006f4674006a65ff0061072c
  | 7, 1 => 0x1a05dbac19edad7f19b537b4199b894619832d15195f3bea1935201218ee90b718d47d7e18d2771918c41f83188e4ccf187aa23a18780cfb180efdfb17c643f8179f56e0178e88c9175808f016fee69616d9da4616d5794f16672ff015f90cac15ce4e6915be183f15670eae15323cde152e337514fe3c5e14e2356714e04d8314c20e4a1467593814339b25134bd7691347375a131525f912d65d86129de70a1285c3ea1281e0131268610c124b489e123acfc012344f221218bded1214acd5120d0f3e11bef23911baf47f11523d8b110d860010cb24df10c14a931090d4930ffd77280ff995ac0fd0eae90f7fbddb0f7709dd0ea00bde0e9bbe830dd65cfc
  | 7, 2 => 0x25489d9f252e773f24dbb8c024b64aa323f78d4323bd7fd6239e170623977c0c2378220f2372d72e233d998e22f80cc922e324e622b8d0112271615e220049b521dde09f21b89a8621aab8b821811b9d21491ba620cdd00120b16fa020ae55402057ef31204a2fe5203d16de202c095d20086c121f47c6a71f0ffb8b1efd96b61eeae19e1ec5cdd51ea4bd111e89ccb61e6fda161e4bb9171e2ef8a01e164d8a1df847301dc68fde1db0efb71d9037e61d2d173c1d1df0f71cd38c101cb72b1e1c9097a41c8d0fad1c5b2ca51c355ec21c0f84c21be5404a1bb5f8361b591b101b17bd011b06643c1aeea2231acd78dd1a7d1fc81a64ce491a48c7521a3b5f24
  | 7, 3 => 0x3070eca33065364c3027b17730166e86300a61342ff925e82fce003c2fbed9f72fab20bf2f996bda2f8b44352f3605002eecde952ea2529b2e8bd2fe2e7a9d432e51cea52e1b1a982e17c79a2e10974f2dd1e7c02d82a3da2d3c4e342d0d3d162c9b14692b9b32122b6264c42b2ee6b12a9d14172a523aa32a05234829ffda8d29ecf39b29e0b7ed29d8b8d129ce02d529bbf25329a144a8296ceded29529a6128e7344628b5cf0b2899f5ac287f38ec28681886284b5f04283e128928370b7227daf6192795f4ba279266f9278bc274277ca5ed2773b8db277030e426cf67d32690bff92647d3f22616ccf42604191425d99be225b09a14259602d1254d36b0
  | 7, 4 => 0x3ff1df053f939def3f8e0aaf3f8a892c3f341a963f0028873ec8625a3e87bd2c3e8150a83e7ea2cb3e795b943e4b1ee13e4151ca3e06d4c33dcb5fbb3da1925e3d965fef3d3953f53d1524cf3c04213f3b56b80b3b41eb9b3b38293d3adc471f3ac8ab9f3a39cd813a12801f3994500d3969f3d63926d0fb38dddf43386fe1ce3782deef377e35a036e9b4de3524f82635182b3f35001e8d34ee810e34b1ebf234b07cb8347febe2346607f8343c79b93435bb9833d34bc1339b81943355d30033444f00330fd5ca32607e9c325fc724325632be3254bfcc31cb1f3231bf4deb31b1172131af522630fdb59830fc9c9530ea050630cc821c30be633530b8cf8c
  | 7, 5 => 0x4f9b58fd4f794c924f29e0d14f2366ae4f10b6a24edfaee24ed921a54e944edb4e663a524e0cadc64e04851c4db7fa7f4d95b4044d5727714d00fea84c9ddf6c4c0fbdc54bf172314bc22b444b032b994af02cde4ad9d67a4ad8304c4ac5b9a74aa191504a77870c4a011a0449fd5f1949c3ddf949767a6a497468f2495f0b0c495d7fa1490f5ab548eba98648d1af4748addaa0487981264803ee5847da95af4784e905463687bd4634331746250cd2461ee800453e4e0444f49c9a44b4b444446036eb43f6006e43d6326943c02be143544937432d4a3a4238d4a842281bed421ddd7141f4c3ec4173eeaf40f347924097b5904062af313ff6b5433ff50f15
  | 7, 6 => 0x5c4483305c2afb815c19f3645bffbba95bf9ce315bf87bce5bf685265beaa7ec5bd7019d5b5bdba75af9d14a5a6ac51a5a25d20559fde2ca5991bd9f58ff5b2158c9fb5958952d3858384a3757bbc01057b36da45795859a5790f394578f333a5756bf3656b3e7e056a9b72a56a319c95682f50d55e8acb95584b287555b6abc55440f995506e36754efd2e654c5c3a154ac180854819ad6544f6d305442c4755431929653f4d42853da855c53d69f4a53a9b55e53877f1852f7785f52f635d452e70f8f52c8439f5263dbb45225c30b51f0fd5b51bceae651b27c0b516161f9515f6346511fbe8b510786b550a69b45506bb8a350216f3b4feffdfe4fdeef98
  | 7, 7 => 0x6889e0736841a67f681828b06810f87c67887f6667886c83678286006770f194675ff004670e1cb866e2dce066dbb401669d7bca66991e53668d86cd65cee4de65a550f9655879f0654de65164cd68a3646eaf9763e0daa363ccf71a63ad1c9063a8c23d638ebfe463522ea4630f3999630a18df62ccf2c46279d8166221ed7b6220231a620cfb8261f528b461cd611161644d16612176f46107235260f4fd0160f3955360b4ef9f60ad96c660674cdf602730d05fc444005fc198275fa49b895f4ccf1d5f24a6265ec9502f5e7eeda35e7a48b85dde03f45dce8e755dab64d65d9fa41b5d85eb5f5d4a518f5cc3198c5c79e6b45c75eba05c6f06355c5e381e
  | 7, 8 => 0x784311967825825578005bb377f5cd54776d562d775bb9297713c9a176d780d676abe47e76547652762e75cc762ce7f9761865427570a549751f57d873e0f25573dafdd973c50db87397b729737a66e6730835df7300c12772fb49e772226be571f1dd7f7188c43a71809d01716ac3be70c292d3708c04e07029b86d6f7558536e872d706e7d88a06e6463096da50fba6d5cf94d6d294f9c6d1b0e596d0f56f16cf31dd56ce793366c99d2e26c67603c6c4707fb6bd81e386b606f4e6b2186926a77f3216a7398016a3c36a16a367b926a1c89146a09992e69f72db069e2c96069d17f0b68fdd11e68f9e9a568e1cc7568c73c9868ba7f1368b495f2689745af
  | 7, 9 => 0x8639d35d85c57529854b18bd85325e8684f1a8d884b54a5f84a63bd98490abad84634d4484518e92842f58ea83d5cc5e83d55b4e83b5fb2483b2da7b8390101482eac369829bc4ac828dfe7f8251b45281f16497819f77538168d1ec813abf1b80b0623380ae20f780980f6f8031dae580295af17f7740317f6643967f1ebabe7f1aac2e7f16c98d7f0181c57ec36c387ea82eef7e86ee8c7e5022147dfe23147dcb65a27dbea5f77d8aee9c7d87add67d573e807d4e079d7d475ee27d2c5a757cd4ce537c7c8b577c6316e47c4de4f57bad60697b3c6fc47b2cdee67b205a2c7b0f8c157af6e92c7abdbb327a7fcc4f79802c0d78ef5fed78af36c1788830f1
  | 7, 10 => 0x91efb2f691b217d391a1805b91945fd991853520916f5921915e5491914b90ad91280031912358239117501e90f27a0090ab79299085ce4d904d26f9901c17b58faa386b8f9cdb348f9568fc8f4736618f43dacb8f0fd9888f0d1f5a8eebe2598eaee2548e73314b8de4625f8db6e1138da15e9c8d7cb7618d711fb68d38fc838d32f1478d0e7f518cd964bb8c54985a8c1de0528befe1b18bd8affb8bd1ffd18bcc62508b41cc588b0637128b05909f8afb01f28ab1aaa88a6c67b38a11c34589da4aa789a8159289a68d6f898c180c8959ec9e88d88a2d88cdd0f988a5e1be8812a9be87e6404787b2204c8778908f8746381b86a6bff6868e90528644defa
  | 7, 11 => 0xa00a0aa49fe9ec669f73db939f5f43ea9f3403d49ef5815a9ee8402f9e5c51569e5494c79e3937269d693aad9d2c109c9d2587949ca7fd439c76cb349c6c5b109c59db959c542b6c9befbcf09b680f909b65e7b79b53d81d9b201eb59b0f5f309b0e5f319aff38ec9a9a9c9d9a5a1d339a53094c9a3a2cdd9a1675e09a02ed7e99f2fabf999572f6993a6305992c23bd98f4315a98e705cf98c4880898a64574985fd89898318004981c1dba97f1a08897ed280797a2982a97826af9977856cc973bf67296d6d64c966ae86f965f42d8965daa8996306b7795d7360a954ffe079506cb2f94a40e8993da54a19394e275938c8ace938aa13593745b2a92184db7
  | 7, 12 => 0xac52b293ac523555ac51d227ac2a84c5ac16f3faac013418abf60691abef5dd6abe0428aab951a5aab658904ab05ec51aa66fef0aa5056b2aa1d5a1ca9b78b09a9873909a978411ba93d05c2a8dc3fafa86871caa84c7657a833c942a7d3d57ba76b286fa75735b5a73cfccca6eb05f3a6daaecca6a29fa0a69dcc48a6971700a67bea5ba5b63417a5a8c2cda5800250a541e7aea4e9eed6a4b936b7a43e0b09a418a43da3f4557ba3d75291a323c780a314a13ba2e7a993a22fb625a21b967fa1dd5d1fa1b94fa8a16eb0f0a14e09a6a147638ea11191f4a0ef8ea5a0d8e4b1a0c97d86a0bca6aaa0ba5741a0b572eaa0761805a04373e3a0331f3ea02e964c
  | 7, 13 => 0xba1b9cc9ba1050b3b99d2edcb99cedabb98de3f4b98847d3b95c4acbb951b987b9113bbdb89c9b0fb846c6edb801eb92b7c8b347b7b5fe2fb777c4cfb754e947b727f27fb725aa10b713d307b693054cb678c9cab6783b91b6584a1db6149251b5f12616b5c738d6b59b7a3ab55bb435b5582c3eb3f5b8e0b3e0c6e7b3a760c3b399a7ccb35d4953b34e3acdb2de4f3db2cbb00fb2ab3aa7b21132e4b1e2c690b195638cb12126ffb1209a82b0b93c27b099554eb0632387b055437ab03607c1b01f7f16b010d0e0afa095e0af586127aec6dd05aec08c48aeb9cc74aeac7f4fae996afaae88d311ae46bcf3ae322b3fadf88a58ad4d9ebcad2eddccac910fbf
  | 7, 14 => 0xc7e261f9c7e16c4fc7d422b1c76058dbc67ed741c65ac91bc5c1ba04c5aec93ec57678aac56630fac53386e3c50f7d05c50741ccc492bbcfc45d8fa7c45af3f8c439c78cc412c2bac40b74e8c3f6374ac3931b8dc2a5a972c232667bc21e179cc21db6f2c1f6f43ec1816788c15ab574c13b6b54c132c639c11c134cc0f7b388c0b3447cc047c27ec03c5ecdc03691f8bffe1095bfee87bcbfaf7f29bf9eb5febf7ad17dbf16cc31be28080dbe0edd4dbdd7fd38bdc39371bda6d551bd816734bd7b3ee4bd56e148bd3c256ebd343ab3bd1d9028bd0f724abc62989dbc150371bb77a7e4bb1f6992bafc974ebade98cdbaa2c51eba48ed3eba2c5bceba28122b
  | 7, 15 => 0xd7b78622d79fc674d749c4a7d6617c80d65bff9ad654ba97d621e117d6132763d5f55755d5cb5d14d5c22955d5b26c0fd5723b89d5221d85d4f9c91cd4a27a0dd45cea96d40fa247d40d082cd4035e0ad39c43abd39c40ead3885ee8d263a3ccd202a09cd1a91410d1516c83d140bed0d1326df1d10f5981d0e504acd0c39573d0b306e6d008803ed0070b00cebd4ff2ce763cc4ce592518ce4fd9a5ce428ef9cd9d804ecd7b9949cd7830fccd6bcaf0cd3d5fe9cceb452acc669e25cc5b6996cc478247cc3dd6abcc15e770cbedf5bbcbc0b069cb214f4fcb03894cca3efc4eca100e84c9ca2314c8c44279c8bb1e6fc899b818c871f6cbc8024131c800b15f
  | 7, 16 => 0xe3a2571ce36cade1e353efe6e316bd54e30f56ece2a40986e287cdf2e2446f84e2409462e13c0a65e123dac1e0cf0ae9e0958d46dfe41a30dfcc4edcdfc0728cdf6f9a27df5e8ecfdf2ab0c3df0e1470df06cba6de7f64e2de635fcdde4894d4de1a2cf5de096a95dd87a3d8dd48edc6dd4169eedd34b4b2dd188955dcda2a33dcc11cffdca64ce1dca588b8dc9a36badc944d12dc3ecb7bdc348dbadc2f9540dc1e7956dbb49797dbb46fdbdbb068d3db80ec10db640746db2d59dedb126aabdae8fa02dabef2eeda88417eda3b0116da208f12d9c766add9adeb45d9a07129d963865ed9541a87d8d29febd8c55910d8c1d1d4d8c02ba6d8b3a6c1d7c0e84f
  | 7, 17 => 0xf323f456f3006995f2c866d9f2411646f19517eaf160cdedf10d2761f0c5b5e6f0b3f493f0af8180f08ed00df05a6807efa14faeef660c43ef5f6388eeefc172ee0f2c2aed853575ed36b700ed2790bbec95637bec4ed445ec3446d8ec296628ec268c47ec1a55b1ebea2dceebdb1f48eb936030eb7388ebeb5b6847eb1ba777eb0a9791ead661aceac73b67eab87239ea2c7e8aea0dd1fae9d2a346e97ea80fe97b99cce8b96856e89db55be7e61875e7e545a2e7c40904e788a9efe6d02b6de670b23be65dfd23e602ac70e5fce83be5d309aae5cd9ef2e591038de56d3d5be4d7559fe482eb0ce47c4251e4069780e403b329e4002b32e3ec191ce3d1af63
  | 7, 18 => 0xffed5e5cffdf9f6affd52eb8ffc26c52ffa51c9eff6babe3ff68985bff02a931fefc7330fe6c9d00fdb3b671fd942647fd3b8b21fc23983dfc1f910ffbae2ffffb7d8017fb762a92fb71f144fb7065a6fb48ea22fb44f4a7fb34167ffb0e9d19fa96f7fdf9deadd5f9c94e43f9c01992f9ba22c1f968ac25f8d3c12bf8c94348f8bf6ecff7f01294f7c4f1aef76c416df73f9542f709ad7ef6cd4f05f6be407ff6a56695f68d021cf674c7e6f65f197bf5ef30d3f5e3c5c3f5c9ffdaf55cc17ef55246cef4f61812f4cad83af4737d4cf473714bf4628877f40e2feef3b3c8cff3897bc9f380d692f35e7998f337f597f335e1ab
  | 8, 0 => 0x1e1f0c7f1de9b2d51cf51ab41cca14431c4f9d401b7a5e6c1afe2ed51aea0a4d1a0a904719056fde1795e897158378621566e6f213f182571383d22813741cbf133beb481306919e12dcf80212afea6012034bf411aa665d1134d98b11337061100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f3ad1d20f3808bd0f1efb710f0eb80d0ea43b7c0cd062b30c773f860c5d09e50c0d30c80bfe0a830a7084620a39349c09de22d1092d7b5908f35af2089092cb085d45d507c4f17b072f7f9a069910f8068a02260611f02b060e483704d9263804782a1603976f44029f3d0302364b0c0225911702073845011ae94c00e490f200e34df100ddf2a3009aa86a
  | 8, 1 => 0x37599ab236b8da2f367490733670394336650291360eea8235d77e8e35758c3a346df1223415ef4933c66001330fd5ca32f7a62632ebe77732d3b47831cd2cc2316461b02ed6cecf2ecb0af82eada9342e8161812e5ad0f42e4d59812dbc729b2d9c2f0a2d616a342d0125432c76797b2c75d4d22c1b908a2c07c3d52b745f432b6276682af013f42a709c152a4383fa29cf964b29c146902993b03c298a64c928e371b928d33cda281f54352795f4ba2770017727335ae826404a9025c7729b254a64ef25050bbd247c3e7f2417f12f2406283b23d66c0123d4433c237cdf75224ab5592192b39b213adaef209f6777207f55312073dbac204a08291f714bb3
  | 8, 2 => 0x5a079d6d59e10fc7598a1078586cdc5d5843cc1457fe302e56e8bb2354faa4b6548865cf547a381d53ad0ab153a138d552d9dbb352c743405288adbf528778155214412e51e8ca485146eedb50f2b44d504068654f47666b4d1f0d0a4c197ce34b9d19a84b8bd0864a65ae6f4a225d6048729a87479eb2bf47311ff74729fcca4719203d46710d20455d472e44bce07c44a1f91242a966054299814b4210a9cf416b83fa4157e95441082a1640fbaa5140656172404f1c0b3ef803273e26646d3e050c1e3dc259163db6d5af3d79f0be3d4653de3d421e443cecc7523b6203c23ac240543a93fdb639b9f00639b5888338e13390386f3fd6378e462f375cae67
  | 8, 3 => 0x73d84285739aba4d7349f806723112c2722f1a60716e180b70c409cc701cc08b701382ee6ff842d26fdeeb236e99fac66e6463096e6019a66ddf9bf86dbc6b376db8b9526c6fb5386c53776b6c3fb0cc6c2af9786aad1ab56a37b70669b050426990f250696c7d4d687be4eb6820446d67887f66670c27f9668492776673a3f3653f8376650d018564fe0ced641f140363e0daa3638ebfe4637cf86f6379968f62e4a82462e1516562df2e22623d59bb61c4ca0961aab76f61705634611f4c9560e2837260de9ed760b4fdac5f42f66a5f0070025ecd2f0b5e76f40d5d9313835d2960755d2251fb5c09abb45c0969285b642e405ad971495a9e160e5a3189ca
  | 8, 4 => 0x8e53f6198d9263128d8d8c8c8d6196138d1ef3018cf9d90f8c39ef2c8bf9ac1f8bf8ef468af104c38ab1aaa8897f98c888d988be87d44ae6878bfb7786ca8c49869920c38679d8ee863e8dca860986fd84c7ef0684515c628429fe2383a2a3aa82fcaaae82bdd06b82af41db82912c5381825f1680f86743808328c380761e008059a252800163fe7fd0a08c7f3218677e66cd0b7e439ce07e22d36f7e1a41d17df89e587d8efbe07cd1c3137c5139427b42f7367b34b1e67b2665c67b0689127a915ed17a4a86af79e4cdcf79478440789c2ad676f5200b769239d8765248257646b1b375f504477583527675799391740d023d73f5bfea73f1f2d173e2a59b
  | 8, 5 => 0xac905a35ac857047ac36fad4ac0707d9ac03c689abd6dc81abd1ae2fab658904aaab0016aa0ea173a9dcb0daa9873909a8f285a3a8a06769a87d0737a854886da7d86a90a7d6ccb2a7b45779a624e046a6233895a4b1058ea4219285a3bc95ada381d7eaa250b03aa1f93924a0d911b6a09966279f796eda9f697f699ea809f79e2ebeaa9ddc40279d99e6009d4346a79c2db84899f3538199e605dd9980045f988a940b9856c76d9838f144971d1063971576b396d0746a96bfd52d9676bde995b644f095a5e4029501a08594964da39462b9ff936e5d7d92c712f792b76c1d924c0e4490e558af906cc8fd9052b663904481bd8f532f108f0d1f5a8e617454
  | 8, 6 => 0xc8d4d1d4c88e04d1c7b2b977c7a1eb60c712a95cc6961c3bc665ab70c65c11b6c5bd75a7c5abd77cc57e8c6bc57106b6c541960cc4a0b612c401c7bcc3fbbc62c35c2706c33e8f23c31a71ffc319c056c28895cfc2838668c1c961a3c1a17268c1666d39c007f3c7bf932072bf203be4beeed9bebeaa9bedbe46a967be28080dbda79e73bd343ab3bcb2b5c1bca839f7bc358b80bc2f8825bbe65413bba1d803ba9b07fdba5dd02cb9b6b765b95c4acbb94a71c2b8e99161b8d96746b893fc46b6b9fdb8b521d7e2b38388a0b288bb04b1c03c6db1209a82b07988ffb02a5e0aaf1e1cf4af18598aaed3962eaec60e88ae42d19aae320383ad2b887fad0ecbff
  | 8, 7 => 0xdf80c0bcdf752a01df3041e7de2863bfdd82e64bdd4e61d9dd2676c2dcda0277dcae7700dc11c6f9dba8f6f6db22e5a3daaf06cdda79ad23da3e4308d9d7a6ccd9ce1a0cd98aad38d980a4dad965f631d8a178c2d866e599d85ec19bd76b586dd744e4e4d70629ebd6d9413cd63718a9d6069045d56e1b5dd513ef94d4a765cad4555e61d3dcceafd3c2bc15d33ae6d7d3360f72d2ef6187d2cc32a8d20732cdd18f0176d12c9509d0c5d5bfd08ef8b3d037d80ccf2bfc21cee4c0d7ce21b05acdaa8891cd2c68a3ccf611f9cc498e70cbf8a2e1cbeb459bcb9ed109cb644391cb53f772caff024acacc134fca6f605dc9f94dbac9723d2ac8f9ad78c8df9ade
  | 8, 8 => 0xfa8ae9a3fa46cffdfa3b72c5f891dd94f7e6f7f4f7984b9cf6b1a46cf649ea54f6288c93f5c820e0f4ea3e47f4e5aef1f4d53b27f4c26ffbf42ebc7ef42190f3f3f7ad9df3e99500f3af6996f39a63bcf29f9c74f29d48ebf28e22a6f2721ab8f1c13b9ff1551f9cf110d2ecf0c94cbff07ed1b1effe5403efa70086ef463ff4edd61869edaebc5ded4cb68cecd2ff23ec628b55eb9a0147eb693e5bea52f08fe905cf20e8b74285e8a34a82e7f270b6e7ab016fe79942e3e7919837e7484ecae682d354e642a797e5b9d19ce59bb07ae4f1973be4c3df4fe4491768e3693597e2b31bb3e2a438f4e2699555e17f6a1ee1693461e11b01c6e052c65fdffc3c88
  | 8, 9 => 0xffa59132ff4ee851ff42f187ff26a433ff11ddb5fe4a5a22fe2600bafdae81a5fcfd74c7fc481500fbd7cab9fb7f6cb6fb7dff07fb692170fad91c3e
  | 9, 0 => 0xfbb07c3ff98822dee2409462ddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faaa179779a31aba409222e77085e9baae7b9511f563e0daa3586cdc5d4328eb013f2081f1343d60ba2efa422725b09a141acd78dd15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2710c610c1400
  | 5, 0 => 0x1088e1b240200f210c36500401422386c900803d4430d940100508ea1b240200801c4620c130000138c09886031c210d9201004004e30860980374d8200844016a2386c828802c8470d9201005088e1b2402008010c400c4301422386c9008020043184304c000086308609800010c650c130000388c41826000043184304c02406e90062200801c43050c30000108861826000043184304c0000ec1824218000188430c1300
  | 6, 0 => 0x3088a22a60200000c1310804000ab286098080000038c42010001c8c1826020007918304c04004a2304a98080100430c43010002c8c1826020045184454c0400000344210000006460c130100108ca19260200720c1204c040000308609000011c36480301003a8609286020021080048c04000b2306098080185460c1301002186ca006020015518304c04004a2304a980801844511530100000422104000000184304800004001c421808018c45115301001ba401886020071188304c00004001c42180801d441504301
  | 6, 1 => 0x4202c40000470c1454c0400ea1b280180801d430406301001286c12a60200720c1210c040040108071808000021012200001084002c60200001943048000000182421000011c3049430100000c21824000037480210c0400400344218080118624c130100228c422a60200470c1210c0400e4182421808009436095301000a8ca1826020007094210c04004202c4018080118210c9301001082a9006020062114454c0400421000918080000620c1200003a882a0860200700c9210c040042328649808001c25084301
  | 6, 2 => 0x32a4010860200320d9200c0400ca100421808000025084200000a88c1826020020094210c040000108429000009446095301002386c90060200750d9200c04004a2304a980801d441504301000006490840000430d9400c04000001c4210000000430842000001c8c182602004218c424c04008e1926418080000604c4201001ba4010860200720c1324c04008e1b2801808000e650c1301003906ca006020062118304c0400ea20a8218080015460c130100000c21824000042194424c040000024621008010c610c1300
  | 6, 3 => 0xca1824000021118324c04002a2302a9808000e460c1301000000b1084000037059450c04000031060900001c8354d4301001000710860200750c1048c0400000286a1008011462115301002386080c602000008032080400c010842980801c8354d430100000609084000021194324c04008e18242180800003050c200002386c9006020003918304c040042100091808008420115301002186ca006020000184304800004e302621808011c30406301003a86499060200470d9050c04006a2188a1808011461115301
  | 6, 4 => 0x10007108602000001a21080000e0192421808011c304c5301000000b1084000027059038c0400ea20a821808008436480301000344010860200470d9400c040000182421000008003884301002386088260200470c1254c0400843188498080084460c9301003004210a6020042194424c04000b310609808011c3048430100000401884020000094210800004a1b04a98080000050c420100000c0988402002001a210c04004a1b04a9808000021012200003928c18260200700c9210c040000192421000008015084301
  | 6, 5 => 0x1b04010860200750c1354c04008c1284a980800002108520000238609886020021080048c0400e41824a180801c0420843010020a8c18260200750c9320c0400c4312609808011c354d4301003088a22a60200720d5350c0400401084a980801c830484301002386a9a86020025118254c04000f3286098080195650c13010003c8c18260200350d9050c0400c62288a98080000038842000023084982602000010c30480000ea192641808010865109301002386c8286020042194424c0400001886a90080000610c1200
  | 6, 6 => 0x3aa8c18260200210d9200c0400e41820318080016460c13010000060a1840000470d9400c0400c010864980800002110c20000000071084000042194424c04000e1284218080084460c9301001084020a6020065518304c04000003442100000943609530100000420244000045188454c04002a2302a980801802108530100108ca19260200470c1210c040042212401808008420012301000004a1084000062114454c04008e18205180800544605530100228c222a60200750d9050c0400000008608000084200c5301
  | 6, 7 => 0x3906a9a860200001943048000000328609000000021085200003a86090860200720d9050c04000001c4210000000310c520100000c41824000020518304c04000e1284218080000610c1200003a8649906020037480210c04008e1b20a1808000006884200000004221a40000470d9400c040000328609000001e460c1301003906090860200470c1354c040042a30609808010865109301003906081c6020021016200c0400423286498080000430c120000000011884020027059450c04004a1b04a9808001c25084301
  | 6, 8 => 0x3a882a08602000011921080000c010842980800002111520000230c2182602000008402880000001080b1000011c30484301003288621a6020065118304c0400002006210080000324842000039060824602006210c434c04008c90042180800d4620d530100000c218240000210d5200c040042908401808009c1640e301003906a9a86020000184304800000018286100001c042084301003906090860200000122108000000014621008011c3040a301001080b1006020046054154c0400ea192641808011c36414301
  | 6, 9 => 0x1c8c18260200720c1210c04004001c4218080084058803010001c8c1826020006880210c04000021862100801c03248430100000c218240000470c1324c04000f230609808011c3040630100108ca1926020021118324c0400ea182051808011c364803010038a8c182602000018430480000861b28018080080364843010038064908602000010c40080400c0108429808011c30484301003004210a6020021194324c0400002306090080000048842000003c8c1826020000188304800000002c6210080016460c1301
  | 6, 10 => 0x11c3040a30100228c422a6020015118154c04008e192641808000005884200001084019260200720d9200c04000d1004218080000620c1200000004c18840200470c1028c0400422306498080000210c1200000a88c0aa60200750c9320c04000f310609808001e460c1301
  | 7, 0 => 0x108200000010541080400001084010080000314c420100000011084020000100250804000010842900800000080e201000000a814402000000003840000000000000080000018c920100000420284020000000000000000000000000000004609520100000000000020000000210400000032864900800000281220100000c09904020000000000004000000086080000004540a2010000040014402000000021040000002306090080000150552010000060908402000000201880400000304a1008000036480201
  | 7, 1 => 0x609924020000181320804000023060900800000380a20100000c622a40200000c10188040000230609008000000806201000002a0aa4020000099018804000000003080000002104120100000c4182400000000030440000001084a90080000650c1201000000100c402000000e32480400001b240100800000000000100000649084020000000000004000000005080000000180e20100000000000000000000210400000018a621008000042508201000008c1824020000000310404000002c4210080000064d4201
  | 7, 2 => 0x2c2000000000000000000023060900800006310920100000c2182400000010c4008040000310869008000000084100000002a0144020000000210400000000000000000003040e201000004202440200000000000000000128421008000065109201000000701440200000000284000000000070800000025095201000000101c402000000002840000000000000080000314c4201000000002c202000000603880400000000000000000058942010000009200402000001803880400002008a90080000650c1200
  | 7, 3 => 0xc41824020000109420804000001c8010080000068c4201000000c01c40200000002104000000000030800000061095201000008c0aa402000009421080400000008608000000610c1200000000b02440200000000000000000182071008000000000001000000b22a402000001620080400003008a90080000000841000000000000002000000a01880400003288690080000210c5201000006c0aa40200000d821080400001b04a9008000000000001000000b028402000000021040000000004208000000620c1201
  | 7, 4 => 0x6081440200000002104000000000608800000061095201000006a900402000000225480400003188490080000200852010000086200402000018432480400000006088000000028842010000084908402000008404880400002186a1008000061115201000000501c402000018435480400000b2051008000025095201000006a8284020000016054804000010a0a1008000000884201000006090840000000003044000000308609000000000000001000000002c20000000002104000000128421000000026006201
  | 7, 5 => 0x4210040200000004304000000004091008000041504201000000b1084000000000000000000030286100800000190020100000c282c402000018432480400000b28a100800006510920100000000000020000016038804000032884900800000000000000000421004020000006028804000000000000000000000000000000001a8202000000000000000001b02a9008000045115201000000010820000000d82548040000230609008000000000000000000010820000000544008040000192421008000006412201
  | 7, 6 => 0xc422a4020000019048804000000000000800003040a2010000000218200000000000000000003084a900800004000e201000000302440200000844148040000004629008000000000001000008410840200000540588040000000000000000000000000000000d182402000000000000000000006208080000000061010000064990402000000e02880400003086a9008000000000000000000002c20000000942108040000000000008000045115201000006ca00402000000000000400003086a9008000000006100
  | 7, 7 => 0x40014402000000002840400002188a1008000000000001000008c182402000005902880400002120110080000008122010000000000000000010541080400000a82a90080000354d42010000000000000000000e04880400000000000000000019002010000000000000000009800880400003002a9008000002814201000000c81440200000000000040000000000008000000000001000000b00c402000000000000400000000b0800000015406201000000001420000001002108040000000000008000032412201
  | 7, 8 => 0x18220000000160188040000000000000000036414201000004210a402000000a1048040000032091008000002895201000000b1824020000000038400000001c0910080000614c1201000008001c402000000021040000003020b100800000588420100000608aa402000000000000000000000000080000324c8201000000b01c40200000002104000000300429008000002884201000000c81440200001943248040000000000008000030412201000002a81c4020000000000004000002c0910080000460c1201
  | 7, 9 => 0x18220000000c1058804000000042080000006500e201000000000000000000c502880400001004210080000000000010000080108402000018105880400001300710080000631052010000040190402000000000000400000046210080000000121000000042028402000001603880400000000308080000650c9201000000120a402000000a048804000018203100800001640a2010000000000002000011830480400002306a90080000460c120100000000142020000000000000000000c071008000061081201
  | 7, 10 => 0xc020a402000000043040000000000b080000000001610000000c418240200000840508040000024801008000021006201000000b1084020000016200804000021205100800000281220100000c2182402000018c45480400000004208000000460c120100000010144020000194304804000002c0a10080000000000010000000218200000019430480400000000000000000000000000000084a10402000000000000000002004a900800003040e2010000000218202000000005840000001004210080000314c4201
  | 7, 11 => 0x2a82440200000000000040000000000008000046002201000000000000200001844248040000328609008000001894201000006a908402000008421480400003088690080000210c9201000004201c40200001803548040000212841008000000084100000008c1824020000000000004000020062900800001640a20100000001082000000080210804000018a62100800000584120100000ca212402000001625480400000044210080000460c1201000002c81c4020000080210804000000000000000000000a100
  | 7, 12 => 0xc222a402000011903880400001084a10080000058c5201000008a22a40200000d940080400001280710080000018142010000005188402000000000000000001302a9008000000006100000008c1824020000000000004000010042100800004250020100000092004020000098018804000023060900800000008410000000001082000000105028804000000000000800004605520100000c49824020000000000004000002c0910080000464842010000000000002000018c45480400001824210080000460c9201
  | 7, 13 => 0x8c0aa402000018143080400000280910080000610c9201000000b2124020000000000004000000042080000000581220100000000000020000000028400000002a031008000021080201000000b004402000000e0508040000000070800000000000000000008c182402000009831080400001004210080000200c9201000000001c200000000021040000001084090080000018122010000000000002000000645480400001824a1008000020006201000000d18240200001944148040000328849008000032414201
  | 7, 14 => 0x10820000000990388040000000000000000003806201000000d108400000000005840400000046a900800004208420100000801884020000015038804000000442900800002100a20100000c222a4020000000000000000001c0a1008000030412201000000001c200000000005840000001828a9008000040105201000004002440200000d5350804000000000000800002600620100000001082000000184304800000001c091008000026002201000000c8144020000000000004000001c8a900800002000e201
  | 7, 15 => 0x30440000000a82a9008000006412201000000001c2020000100028804000002c829008000000000001000002a00c40200001814308040000308649008000000000001000000502840200000000184000000000000000000000000000000000000c20000000d92108040000108401008000020084201000008c182402000000000000400001b20a10080000460c120100000000000020000000000000000031060900800003041520100000c082c402000000000000000003108a900800002000e201
  | 7, 16 => 0x20000184204804000000005080800002108520100000c422a402000008440080400000a807100800000000000000000c620a40200001950488040000000420800000020084201000004202440200001082108040000000070800000000084100000000000000200000000000040000328649008000020084201000004c0824020000099048804000002c62100800003040e2010000064990402000008002880400000006208080000460c12010000007108400000011835480400002188a10080000460c1201
  | 7, 17 => 0x24200000000e2108040000000420800000065002201000006a81440200001803248040000014429008000000084100000000000c20200000842148040000000070800000005884201000000001c2020000188414804000032864900800002000a201000002c01c40200000c101880400002188a10080000460c12010000001014402000009404880400000a82a900800000000e1000000000108200000000031040400000140a100800000180e201000000d108402000001602880400000004208000000150c1201
  | 7, 18 => 0xc20200000000000040000000000008000005880201000006080c40200001183248040000000420800000000012100000008c00440200000d81548040000000000008000061109201000002a900402000001640080400003106a900800002008420100000861884020000000000004000002c0a100800000180e201000000000000000000000000000000000050800000004915201000004002440200000550508040000000420800000030484201000006081c40200000000000040000028091008000021085201
  | 7, 19 => 0x70244020000000000004000000c40100800000000e100000000d10840200000981548040000032091008000065105201000006081c402000018835480400001aa801008000040085201000000000c200000000000000400000b205100800001640a2010000003028402000000000000400000044210080000460c12010000000000002000008420080400000320510080000620c1201000008621a40200001843048000000014409008000000000001000008c1824020000000018400000002a091008000000084100
  | 7, 20 => 0x6a82c40200000d9400804000002c42900800000388420100000c4182402000000000000400000000000080000650c1201000002a024402000000000000000001000710080000000121000000000000000000000001840400000000000000000000121000000003082402000000000000000001000b100800000189520100000c0988402000018c414804000002c011008000003814201000000018220000000000184000000192421008000021012200000000b02840200000000284000000000050800000032484201
  | 7, 21 => 0x60882402000018105880400001824a9008000046095201000000010820000001843048000000000000008000000084100000006490840200000c1430800000000009080000000001610000000c21aa4020000000000000000000000000800000181220100000000000000000000000004000001c20900800000389520100000c420a402000001a30480400000000b080800000000000100000609084020000059028804000030884900800000010c100000000001c20000000942108040000004421008000045115201
  | 7, 22 => 0xd182402000000e31480400000040310080000364802010000005108402000008021080400001302090080000350c4201000004a10840200000c104880400002288a9008000036500201000004c082402000008405080400000000708080000000c410100000c2182400000008404880400001aa6a10080000064d4201000000b1024020000100028804000001c091008000026002201000000c8144020000000000004000000c629008000000084100000000018220000001143508040000000608800000003884201
  | 7, 23 => 0x2000001902880400001aa6a1008000026055201000000b0144020000002038804000000000000000002501420100000c21924020000000018400000000000000000000000000100000c210240200000942548040000000860800000000016100000006c828402000000005840000001826290080000604c8201000000000000200000002104000000000608800000021080201000008480c40200000060488040000000090800000000084100000000119240200000000000000000000860800000021080201
  | 7, 24 => 0x8a8284020000100210804000001442100000006310520100000ca1824020000000000004000000407100800000000000100000c420a402000000003840000000144210080000424c12010000060824402000000043040000000000000080000460c12010000000218200000000000000000002306090080000354d4201000008c1aa40200000020288040000000000000000000000001000008481c4020000080250804000001c09100800000000000000000ca20a40200000002104000000130011008000000084100
  | 7, 25 => 0x24200000000e41480400002306090080000460d520100000c62124020000000000004000002c8010080000620d52010000086200402000000202880400000000000000000210122010000000000000000011835480400001284a9008000020012201000000c01c40200000d80188040000100421008000020115201000000010820000000000000040000308609000000000000001000000c01c402000001404880400001b20a1008000020084201000000000000200000000000040000328011008000001905201
  | 7, 26 => 0xd1084020000098154804000003209100800000001210000000c418240200000000000040000000050800000000000001000000702840200000c131080400000000000000000028c92010000080108402000018c414804000030242100800000000610000000000000020000019028804000000c05100800004310d20100000071884020000000430400000002c421008000030505201000006c0aa40200000000000040000024209008000036095201000004a824402000008415480400000300710080000650c9201
  | 7, 27 => 0x20000000000004000000000000000000588420100000000000000000054200804000000000000800004605520100000ca81c4020000000048400000018a0910080000604c4201000000c82440200000c1028804000001c051008000061095201000002a028402000000002840000002306490080000450c4201000000001c20000000020288040000230011008000061109201000000001c2000000000000004000023060900800000380a20100000c21aa40200000800388040000000000008000000000000
  | 7, 28 => 0xc482c40200000c932080400002304a900800000000000000000c420a4020000002154804000021042100000000000000000000848244020000118254804000000000000000006540a201000004000c402000008431080400000040910080000415042010000064a0040200000c1210804000013020900800000000000000000ca20a4020000000000000000000c8010080000000841000000003028402000000e02880400001080710080000460c1201000000000000200000002104000000100421008000000000000
  | 7, 29 => 0x100c402000010003880400001b24010080000654c1201000000b19240200000060508040000230609008000000000001000000002c200000001601880400000000b0808000020084201000000c9a84020000080210804000000000000800000000a100000000000000000000000000000000000608800000000000000000004001c402000000004840000001080a100800001640a201000008001c40200001183248040000000000000000005802201000008c004402000000e0508040000000000008000061109201
  | 7, 30 => 0x4a10840200000541548040000000030800000002900201000004001c40200000802108040000108429000000000000001000000101c40200000163048040000024621008000000000001000000b024402000000005840000003020b1008000000084100000006a80c4020000002058804000001c0a100800000188520100000000000000000016038804000002482900800006041620100000c0990402000011830480400000b2051008000020006201000006490840200001804248040000000000000000065105201
  | 7, 31 => 0x2000009425480400000b205100800002101420100000c09884020000055028804000000000000000000600e201000000010820000000d4050804000000007080000006108120100000031024020000181058804000000000000000000001210000000609aa40200000000000000000014091008000030485201000004010840200001884548040000000000008000065484201000006a81c402000000e21480400001302090080000000c110000000ca1084020000059038804000002c0710080000460c1201
  | 7, 32 => 0xca18240200001844548040000310829008000000884201000000000000200000000000000000130209008000000000001000000000000000000d825480400001004a9008000000084100000000000c2000000000000000000001c4090080000000000000000084a10402000018c4248040000218801008000032484200000000002c2000000019038804000010809100800004000a20100000861a84020000095050804000022a421008000025095201000004010840200000c531080400003188a900800000580a201
  | 7, 33 => 0x62828402000019442480400000044a100800001550020100000000000020000016028804000010042100800002001220100000000000020000000038400000000007080000000490020100000c2102402000001404880400000000000000000000c810100000000142020000000000004000032801100800000010c10000000421004020000080210804000000000000000000180a201000000c814402000018c45480400001824090080000150c4201000006c0aa4020000000210400000002a421008000036095201
  | 7, 34 => 0x320040200001090508040000028091008000000000001000008c0aa4020000194008804000002c091008000015084201000000010820000001844548040000032051008000061081201000008621a40200000002104000000310829008000000000000000000c82440200000c1028804000010062900800006109520100000000142020000000210400000021042100800000000000000000c212a402000001640080400003106a900800002604120100000070144020000184354804000001c421008000000000000
  | 7, 35 => 0x200000840288040000218869008000021085201000008c1824020000194414804000000042080000004000e201000006a82440200000000284000000302621008000021412201000008c182402000001640080400003106a90080000324c820100000c222a40200001883548040000212401008000020012201000000000000200000020488040000000000000000041504201000000d108402000005505880400001302a9008000006412201000004c00c40200000024548040000000000000000063109201
  | 7, 36 => 0x8c192402000001431080400002304a9008000020105201000002c81c402000000005840400000b2051008000061109201000000d108402000009815480400000320910080000610c1201000000101c4020000000000004000020a0a10080000621152010000060908402000000043040000000b209100800000000a10000000c0a184020000184324804000000009080000000000000000000ca80c40200000160188040000328609008000003884201000000c81440200000002104000000218801008000021080201
  | 7, 37 => 0x12100000000002c200000000004840000001088010080000000000000000000000000000000a050804000003007100800000000a1000000007108402000000000000400000326a1008000060095201000000b1824020000054008804000000042080000000010c10000000000000000000181310804000031060900800000000000000000c422a402000008031080400003020b10080000460c1201000000910240200000160388040000210421008000002894201
  | 8, 0 => 0x1c20000000000584040000000420808000000016100000000010a2020000000000004000000009080800000010010100000000042020000000210404000000082080800000000000000000000000020000000210404000000000000000000000a101000000001c200000000002840400000000000000000000141010000000000002000000031440400000006088000000000021010000000000002000000020040400000000908080000000121010000000000000000000000000000000000308000000000c4101
  | 8, 1 => 0x82202000000005040400000000b0808000000000000000000002c2020000000304404000000001080800000000000000000001882020000000028404000000000000800000000000000000001002020000000400404000000086080000000001610100000000822020000000050404000000000000000000010c1010000000192202000000002840400000000b08080000000000010000000024202000000040440400000000000000000000c5101000000000000200000000000000000000800808000000000000
  | 8, 2 => 0xa820200000000184040000000090800000000015101000000021820200000000384000000000400808000000000000000000022a20200000003504040000000000000000000000000000000002c20200000000504040000000420808000000100101000000002420000000002544040000000608808000000084101000000000c20000000000000040000000648808000000000001000000002a202000000020440400000000a880800000000a10100000000a820200000004504040000000400808000000002101
  | 8, 3 => 0x28202000000000840400000000000000000000c1101000000002c202000000000000000000000508080000000000000000000108202000000003840400000004088080000000000000000000000000000000000000000000008688080000000000000000000014202000000020040400000000b080800000000000000000001a82020000000018404000000001080800000000000000000000aa20200000004004040000000000008000000014101000000010220200000000000000000000640808000000084100
  | 8, 4 => 0xc20200000000000040000000420808000000000000000000001c20200000000000000000000800808000000109101000000020a20200000004304040000000000000000000006101000000010820000000000384000000000000000000000100101000000010820000000002004040000000868808000000000000000000000000200000000284040000000000008000000014101000000010220200000000184000000000400808000000000000000000000420200000000000000000000000008000000000000
  | 8, 5 => 0x21820200000004004040000000420808000000002101000000001c202000000000840400000000000000000001081010000000000000000000002840000000004a8808000000000000000000001420200000000484040000000030808000000095101000000002c20200000000384040000000070800000000015101000000010820200000000284040000000050808000000041101000000002c202000000001840000000000708080000000c11010000000024200000000004840400000000b0808000000016101
  | 8, 6 => 0x5840400000000000000000000c11010000000000002000000000000000000000308080000000c1101000000002c202000000000840400000000000000000000c8101000000001c202000000021440400000008a880800000000e1010000000000000000000043440400000000000000000001041010000000024200000000021040400000002a880800000000000000000001a820200000000000040000000030808000000100101000000000c202000000021040000000006088080000000d5101
  | 8, 7 => 0x3840400000000708080000000c4101000000000000000000000084040000000000000000000000000000000020a202000000004840000000000000000000000c11010000000014202000000001840400000000308080000000000000000000108202000000031040400000008a880800000000e101000000000420200000003144040000000420808000000084101000000022820200000000284000000000000000000000000000000000001c20200000000284000000000030808000000000000
  | 8, 8 => 0x4202000000000000000000000908080000000161000000000108202000000015440400000000a08080000000000000000000000000000000030440400000000b0800000000002101000000000000000000000384040000000800808000000000000000000002c2020000000324404000000086080800000000a101000000002c202000000004840400000000000080000000c11000000000024202000000030440400000000000000000000061010000000128202000000000000400000006088000000000c1101
  | 8, 9 => 0x1822020000000304404000000080880800000000000000000000aa202000000002840400000004a880800000000e101000000020a2020000000048404000000003080800000001510100000001aa2020000000028404000000000000800000000210100000001aa202000000042440400000000308080000001001010000000218202000000000000000000000b080800000010810100000001082000000000000004000000060880800000000a101000000012820200000000384040000000400808000000012101
  | 8, 10 => 0x15040400000000b08080000000c5101000000000000200000002544040000000090808000000000000000000000c202000000005840400000008a080800000009510100000002082020000000000000000000005080800000000000000000001a820200000000000040000000000000000000100101000000002a2020000000250404000000060880800000000a101000000002420200000003204040000000070808000000085101000000002c202000000040040400000000b0808000000000000
  | 8, 11 => 0xc202000000005840400000006088080000000411010000000014200000000003840400000000a08080000000000000000000024202000000030440400000000708080000000000000000000192202000000041440400000000b080800000001610000000000000000000000000000000000007080800000008410000000000000020000000200404000000003080800000000e1010000000200202000000005040400000000308080000000c410100000001a820200000004004040000000000008000000000001
  | 8, 12 => 0x282020000000000000000000042080000000000000000000002022020000000420404000000003080000000000a10100000001082000000000204404000000009080800000000000100000000a820200000003044000000000000008000000000000000000001c20200000004244040000000828808000000000001000000000000000000000000000000000420808000000094101000000002420200000000000000000000090808000000000000000000000000200000002004040000000000000000000084101
  | 8, 13 => 0x4840400000000000080000000801010000000210202000000000000000000000908080000000000000000000208202000000015440400000008488080000000801010000000028202000000015040400000000708000000000000000000000182202000000001840400000000108080000000000000000000000002000000000000000000000b080000000000e10000000001aa20200000002004040000000000008000000000000000000000000200000000000000000000030800000000000000
  | 8, 14 => 0x19020200000000384040000000428808000000000000000000000000000000000000000000000000008000000000000000000010a202000000000000400000008a08080000000551010000000000000000000002840000000000908080000000061010000000108200000000000000000000000000000000000d51010000000000002000000031440400000008688080000000000000000000182202000000000000000000000000000000000d5101000000010820200000003204040000000070808000000085101
  | 8, 15 => 0x18220200000000000000000000840808000000084101000000010820200000000000040000000070808000000080101000000000c202000000030440000000008a080800000000a1010000000082202000000005040400000000308000000000411010000000000000000000000000000000000508080000000c4101000000000000000000002004040000000000008000000006101000000020a202000000000000000000000000000000000c1101000000002820200000000484040000000628808000000084101
  | 8, 16 => 0x42440400000000708080000000c1100000000019220200000000184040000000000008000000000000000000010220200000002504040000000420808000000054101000000002420200000000504040000000030808000000002101000000000000200000004004040000000050800000000084101000000002c200000000030440400000006208080000000841010000000024200000000000000000000000708080000000c9101000000000000200000000000040000000090800000000016101
  | 8, 17 => 0x2000000043440400000008a8808000000109101000000002420200000002104040000000050800000000080101000000020020200000000000000000000070808000000115101000000000000000000004044040000000050808000000080101000000000000000000000504040000000608808000000094101000000018220000000000000040000000090808000000000000000000002820200000000384040000000000000000000002101000000010820200000002104040000000608808000000016101
  | 8, 18 => 0x404404000000000000800000000a101000000008220200000000284040000000820808000000000001000000001420200000004544040000000030808000000012101000000002c20000000000000000000000000000000000000001
  | 9, 0 => 0x200000000000040000000000008000000000001000000000000200000000000040000000000008000000000001000000000000200000000000040000000000000000000000000000000000000200000000000000000000000008000000000000000000000000200000000000040000000000008000000000001000000000000200000000000040000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 107 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 107 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_832 : ∀ i, 832 ≤ i → i < 838 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 832 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 838 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400))))) (range_split (range_split (range_split (range_split z6_416 (range_split z6_432 z6_448)) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)))) (range_split (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720))) (range_split (range_split z6_736 (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832))))))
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
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2017 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 2016 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2017 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480))))) (range_split (range_split (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608))) (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)))) (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))) (range_split (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)) (range_split (range_split z7_944 z7_960) (range_split z7_976 z7_992)))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 z7_1120))) (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184)) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312)) (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 z7_1376))) (range_split (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)) (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 z7_1504))))) (range_split (range_split (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632))) (range_split (range_split (range_split z7_1648 z7_1664) (range_split z7_1680 z7_1696)) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)))) (range_split (range_split (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 z7_1824)) (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 z7_1888))) (range_split (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 z7_1952)) (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 z7_2016)))))))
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
private theorem z8_816 : ∀ i, 816 ≤ i → i < 831 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 816 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 831 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340281920782204492195406630627171106816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 11]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101314__k11_aux

theorem PEqualNP.Outside.V_meta_101314__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920782204492195406630627171106816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281920782204492195406630627171106816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101314__k11_aux.upper, PEqualNP.Outside.V_meta_101314__k11_aux.lower⟩
