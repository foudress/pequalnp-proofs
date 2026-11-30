import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101027__k11_aux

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
def goal_94 : Nat := 0xffffc0c0ffffc0c0c0000000c0000000ffffc0c0ffffc0c0c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffc0c0c0c0f000f00000000000ffffffffc0c0c0c0f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffff0000aa00000000000000ffffffffffff0000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfa00f000c0000000fa00f000c0000000fa00f000c0000000fa00f000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffff0000fa00f00000000000ffffffffffff0000fa00f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffc0c0f000f000c0000000ffffffffffffc0c0f000f000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffc0c0fa00f000c0000000ffffffffffffc0c0fa00f000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (14, 30), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (64, 80), (66, 70), (66, 82), (68, 70), (68, 84), (72, 88), (74, 78), (74, 90), (76, 78), (76, 92)]
def r1sG : List Nat := [6, 14, 14, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28, 64, 66, 66, 68, 68, 72, 74, 74, 76, 76]
def r2sG : List Nat := [70, 30, 78, 80, 82, 84, 30, 86, 88, 30, 90, 30, 92, 80, 70, 82, 70, 84, 88, 78, 90, 78, 92]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81475766470224, 81424428191814]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9b11a992
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x282828280000000028282828444444440000000044444444aaaa000000000000aaaa000154015400000000015401540202020200000000020202020555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (12, 44), (14, 46), (14, 78), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 104), (74, 78), (74, 106), (76, 78), (76, 108)]
def r1sG : List Nat := [6, 12, 14, 14, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 64, 66, 66, 68, 68, 72, 74, 74, 76, 76]
def r2sG : List Nat := [70, 44, 46, 78, 96, 98, 44, 100, 46, 102, 44, 104, 46, 106, 96, 70, 98, 70, 100, 104, 78, 106, 78, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [81527308692576, 46240864034860, 81424697548870]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555000000000000555500000000aa000000aa000000aa000000aa0141400001414000014140000141422220000222200002222000022225555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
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

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(16, 80), (17, 81), (24, 88), (25, 57), (25, 89), (32, 96), (33, 97), (40, 104), (41, 57), (41, 105), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (64, 80), (64, 96), (65, 81), (65, 97), (72, 88), (72, 104), (73, 89), (73, 105)]
def r1sG : List Nat := [16, 17, 24, 25, 25, 32, 33, 40, 41, 41, 48, 49, 49, 56, 56, 64, 64, 65, 65, 72, 72, 73, 73]
def r2sG : List Nat := [80, 81, 88, 57, 89, 96, 97, 104, 57, 105, 112, 57, 113, 57, 120, 80, 96, 81, 97, 88, 104, 89, 105]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [80372414636112, 80440865673312]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x49460cd3
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c02020202020202020202020202020202c0c0c0c000000000c0c0c0c000000030300000303000003030000030300008000800080008000800080008000803030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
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
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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

namespace S_63
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (22, 30), (23, 31), (25, 57), (26, 30), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (36, 44), (37, 45), (38, 46), (39, 47), (40, 44), (41, 45), (41, 57), (42, 46), (43, 47), (43, 59), (49, 57), (51, 59), (52, 60), (53, 61), (54, 62), (55, 63), (56, 57), (56, 60), (58, 59), (58, 62)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 22, 23, 25, 26, 27, 27, 28, 28, 29, 29, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 49, 51, 52, 53, 54, 55, 56, 56, 58, 58]
def r2sG : List Nat := [44, 45, 30, 46, 31, 47, 30, 31, 57, 30, 31, 59, 30, 60, 31, 61, 44, 45, 46, 47, 44, 45, 57, 46, 47, 59, 57, 59, 60, 61, 62, 63, 57, 60, 59, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [47343881231916, 29751963626526, 47395217747001]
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
  | 0, 0 => 0xfffff0000ffc00ffc0f03f0ff3f0f00ff0ffccb8c0efc0af6acdb2
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffa92bffe40ffd4fffffffffaf1bff6ffccb8c5efc5af6acdb2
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 40, 44)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (12, 44), (14, 30), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 30), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108)]
def r1sG : List Nat := [6, 12, 14, 14, 14, 16, 18, 20, 22, 22, 24, 26, 26, 28, 28, 28, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 64, 64, 66, 66, 66, 68, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76]
def r2sG : List Nat := [70, 44, 30, 46, 78, 80, 82, 84, 30, 86, 88, 30, 90, 30, 60, 92, 96, 98, 44, 100, 46, 102, 44, 104, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 80, 96, 70, 82, 98, 70, 84, 100, 88, 104, 78, 90, 106, 78, 92, 108]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [83683379660368, 15643517544492, 81596261355618, 81596764672070]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 2
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb1bc1dcc7d0ad8a4
  | 6, 0 => 0xfb022fcef5aa3706d37497c9d208be0ac9dcc0d16d2b30af4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a141414141414141414001400140014002222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000140014001400140014001400140014002020202020202020202020202020202055555555555555550000000000000000
  | 0, 1 => 0x2a802a802a802a802a802a802a802a911111111111111111111111111111110a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b555555555555555554015401540154000000000000000002aaaaaaaaaaaaaaad5005500550055005500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x436505432105
  | 6, 0, 0 => 0x4375d0643725064387c0643871064385b0643a75069438756
  | 7, 0, 0 => 0x4387506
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
  | 0, 0 => 0xe0e00f03ce39fe0e000000e01e1c1cccb321b5d0000fffff00000000ffc00ffe0e00000000e01e00000c030031dffff000000000
  | 0, 1 => 0xff0fc3f03e1e3e3334cde4a21f1ff0fc31c60fffff03c0fc1e0000fffffffffff00f03c0fc1e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4e45f17ceb9fe4e45f17ceb9f3c3cccb323b5d9292fffff400a4949ffc00ffe4e40055154e91e24244c1302b1dffffaaeab96f1
  | 0, 1 => 0xff0ac2b02e1c3c3334cdc4a21b1ba0e831460fffffffffffff000055154690eff00f53d4fd1e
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74ade52d548bfa14a277c76deb14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xe
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (12, 44), (13, 45), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 81), (18, 82), (19, 83), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 106), (43, 47), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109)]
def r1sG : List Nat := [6, 7, 12, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 41, 42, 42, 43, 43, 43, 48, 49, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 56, 58, 58, 58, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77]
def r2sG : List Nat := [70, 71, 44, 45, 30, 46, 78, 31, 47, 79, 80, 81, 82, 83, 84, 85, 30, 86, 31, 87, 88, 57, 89, 30, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 44, 100, 45, 101, 46, 102, 47, 103, 44, 104, 45, 57, 105, 46, 106, 47, 59, 107, 112, 57, 113, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 57, 60, 120, 59, 62, 122, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [84787203032656, 47343881231916, 84899107066950, 82713205366864, 30847752165662, 82648312458344, 31035888711980, 82700319612998, 81527325535584, 63836824087582, 47395217747001, 82712936927328, 84727308374086, 84848342362156, 45204987649580, 31951558168606, 73903759040081, 82700570353734, 82700320464976, 82579592978008, 82700084727904, 31951558168620, 83795300536646, 29752501358622, 29752503062585]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 64
  | 6 => 665
  | 7 => 2055
  | 8 => 958
  | 9 => 58
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x99eac97a0f75dbae
  | 5, 0 => 0xfccd782aea9bf240e4a0a21ee2bf920be0199c9ddaf4c428d891b02dd20b8f82d1d70d57cd09caa2c9fa9ec2c97bf1d1c87db6c0c4dab5bcc1b2b8bac1149354bf2c8105b4407706b4043c1fb342685db154d9c2ad968579aa53c1aea7e9653fa17563db9f129d609cb7380e9772cc41927d4895927d20d9916014408e947ae48dbc437d85abdbb183823263837f74a08105f1d87cbb9df17a740e0b79f4612d75df7d2f744c846f71bd913c63b101c5631ab42262a72198609e197c5bc2ba1446318d6f439a9fe936746d83320705693094e8a82d7ba20e2b697d1729a7770224e94bf21f91015d16f30abf16807e020eca4e170d4a729c0d289a6d05d89573
  | 6, 0 => 0x17f963e517f6bf5a1792f8381727f956170f9a5f1704ce53170420af16d1a955165781a41620ea9f157a80651565475414a5c97e1483cc58135d12e3131f4d2912c37e3712ac04041239ed7c1157c2f81135b87b10d895e50fa1a4da0f8857ab0f865a3d0ee44ed60e9869ed0e8bfe3a0db84e1c0cd35b910c7aa1cd0c14b7660c148faa0be51d870a455a0e0a3b12ef098c2b800978b8540950291308bd1d900802acd607fae19b07ec62a406ffc2ae06639c35066157610652c321062c9d0c05df436604e3e72004d665f3049e41980470c84c046e629b044cb3cc044a98c303eb20ac03b0db51037338c202eb2274014ff85f00e1c77400618a990049ff3e
  | 6, 1 => 0x3360deee334cebe1327537d23267af853073c539302150a52fe70c722fcbabee2f45acbd2f29cfb42e5bf54a2e1861c02dd4e77b2d9baaf02d533cf02d461aa62cebe20b2c584b1f2c2425a32c23fde72b2ae26e2b1357842ad5858c2acb6e5b2a816c99292b24b828eef70c2889195127981e9b279185352720f59f261a2a32250be1d5248a2e0a248a064e2451cc0223fa328623737510234d801a22ff153e2203f3df21d233c121a0cd74216d52f420278c5b20148ca7200866b01f2cefd11e79e7ec1e68dfb11d7f92da1c603aed1c1dc3f11be984721be5af1f1b5b351119f515ab19e1aea0199d2229195f690c1953550e19513bd01908e0ad18cc45c1
  | 6, 2 => 0x4b66ebee4b62f61e4ac5c2e54a219f0049ffef9e49ee62e449e3a40c48db6aad489fd6e0489cf7d348151a3b47b122ea47b0fb2e47ad34a646b3144146b1b24c468c7e4f4611219445e5f5a545c8f01e45c8c86244f09993443c1da9438674af434c1daa427aef0a4206c64441fec98f41f34c554191fa0b413d3c9741062c1a41054e4b4052216b404348043f713aaa3f21cb0b3f1397123ec016093e8a769e3e2e59313e0197193dd772d83db66e923d9efd013d8c4dca3d2f7e003d08c6953ceaef9f3cc557c13ad6a221394c72bc38d1ba4c37bb68b6370d8c763701c37136d4e1c6350b9b29348c67ad3471648c3417139f33e6088d33e5e0d133bb33e6
  | 6, 3 => 0x60972b8f608ffdb55f1cf7b05edee0ee5ea105c75e2fc5715da319b15d3e598d5d3a68625ccce4c15c5407bc5c0f06105bdaea035bab90bf5b46e62a5b22d1cf5acc24975acbfcdb5abbce7359f2fdcc59b8a0cf59a691fb59a66a3f597e54e8597578d359537bad591270ca590c8be75822fa9f57fbbaa257fa34ed56c7240f562648845608e31e559d6d6a558eafaa556cfc17551e62295463c42b5449acd753985d58537f9fa7535036e3534f6595534d157e52c8679652b08ab952a2317a51cad179517c9ede51775ac55170634450b4ccdc4fdd6a844f6aa4cd4e7cffe54dd4eec54dab192d4d178d194cd25c2b4cb1dd434c594bac4c0490e74bc68041
  | 6, 4 => 0x7a923dc17a5f9abe7a36e58879a44e4078fe2a20789afcba7826ccca7804cfa477e64b4c7730ecb2772574f476bd1757768759c7767d2a0d75f2aaad757e55b574d71f6c73d5ac767399066d737498d972f9c2a272a720b6729e57be7292da657219a2d671a0851d712001ad70aec5386ffa91c36fc3affc6f6f9bba6f6620d36eb06af06e249d4f6e0e2eaa6e0e06ee6e02b6ec6dfad40d6dd410b86dbfce0d6d63add46cfa54176c74f2946c632fed6c61348a6c350c4a69aea202698462ae69381674685499f7679daa51674fe3a866c5d7b96501d3a964e6d5ba644b000c63388f06632ef545630983e06286a004622411566109ab9860ed7346609e197c
  | 6, 5 => 0x93a5e6349143aee990babb059030df6a901ebe0d8fe2fe718f95723a8f9522348f8d2a638ebe12398e94bae48e536a118e2ab51b8dbdcd138dbda5578cf978fa8cdb9e198c5a2a6e8c48be5a8b1288818af62baf8ad96edd8a9877b78a7916528a48446a89935718880959f987b037a5878d9f5a86a3b996866fb4aa865cd9e685eadf0485cc59958585619385314e5a842a2a98840586cc8399abd282dea461826eac568228cb0781e9e2fd81bd1fa0819f9f0f816ca9d780f7b1de7f9ec73d7f91ec267f2708557e918fd77e15b7f17da169a17d95f99a7d8ca2467d242fcf7d2315b57cb38e017c9032ff7c5318217baed76d7b9672c27b2d85857b1f974e
  | 6, 6 => 0xad6f6630ac9b5603ac34a13aac1f92fdab5d4139ab494438ab29dd55ab274712aaceb0e5aa54cfa3aa4f8a7ea949f36aa949cbaea934d94fa8db01a6a8c392ffa78a8b3ea608fdbea5fae254a5cc402aa560e1f0a5228525a4136fd1a406890ca3e50755a370b51ca330517ea3269299a2a8f802a120004da05776a69f3828bd9f28229a9f1192599dcef5139d70db159c52bd989b9334189b5459809b3b9eb39ad892739ac021bf9aae89d39a1882b099e8e5a099a55fa5994391b89854b29e97dba3e197af7e1797a13bbb97803a0e9761857797316cc196ed79f896eb611296d045899676870d951d741e94de28cb94d354bf94060d6193db530b93c3405a
  | 6, 7 => 0xc744cb87c72eb090c7066d56c6fcb192c6f87a5cc6255191c56b639ac5409890c4e90347c405e489c3b072c2c28dea8fc22bc48bc2220913c1da9c48c14644edc12b07f0c0662217bfda5db8bfce9f72bf657779bec7f37dbebbf161bd721edfbd09ba46bb91db44bb48a983bb26dcbdba683543ba680d87b9a6cec1b989e66ab96108cfb8118c6bb7845ef3b6e9522bb6d4968db6cec4dcb6abe16ab674125fb6703472b5df477bb5c1c70eb50c5a6bb487c0dbb3dc171fb38adc33b2d2298cb2790738b23e4226b1fac98bb1f97d19b1c02771b1454f7fb12e33d6b0b5161db0a5502ab0549f18afa5c880af44c09daf3ce038ae46c631ad968579ad707a02
  | 6, 8 => 0xdc6dce7cdc6c6ad8dc407cfcdc011c16dbf7f569dbef28cddbaec291db434b02db0bf9dedaf4056fda83e243d8ff7143d8ef011bd8ab0260d85822b8d853525ad84e7ab2d84ac266d7fecb94d7483a83d722280fd705d8edd6a25088d6686236d645fdc1d5a299cfd59aa622d5919190d5750786d5481c01d5431d6ad4f6224dd4818c7bd44277bbd4327d24d3d4551bd3cd85c2d35c4658d2cc6ac5d28f9552d27bb063d12d4ba0d074d91fd05aad93d0172e87cf7b6191cedec320cedc0d8cce38e904ce0f6823ce08a236cdd0402acc660926cbfe7fcbcb01a3c9cad1f585cad0e6f4cabc8961cab6b028c990c2fec8fd1bc0c8935042c8695b27c7521b17
  | 6, 9 => 0xf61f826df4c85106f45f3a6af41b933cf3e61cb1f3dc98bbf37847aef27292d5f23d11bcf2176bfff10e0e19f0a3483ef029c7f7f02114c4efddee96efdb1409ef76ec00ef680235ef47644aeef20231eec19a54ee8dd3a0ee843f1fee49542bedc626eded7fdb5fed0c3b79ecac5dd8ec24f400ec0932f2ebf4cb54ebf24e75eafbfc99eaf66373ea7b9d41ea458708e8838d9be838a294e778a757e71aaf1ee704dad0e6e0180de66872f1e63b45bae5a9ce53e4eef6c6e34db345e2f342e1e269f9f7e1d5a347e1bd8902e0e69d5be07250cae043ab03df4548b4df17760edea6f372de13410dddf12853ddbc1001dd12dfd1dce38613dcd11e1fdc7f2d6c
  | 6, 10 => 0xffef50eefef41777fee02e64fec9a49cfe724246fdffbd8cfd86c214fd2bd103fd06412efcff56c3fc8817d8fc8770ccfb882d25fb7aae9afb532e0dfb526668fb43c1b4fab2700dfa92c56bfa705fbafa451e10fa352f0ff88cf433f7bf096cf6c92c6e
  | 7, 0 => 0x819f547080e649b0769d0c8075b23c207392e7e072f7f9a0728576d06f9416206f3af7a06eb86ba06d3820c06d0221406a58873067fba6506795472065e0f15061c45b505fc727d05cd0c7905b0d54a054c2f75053431580511a7ed04f161ca04cf7e7604c274a2049e4094049ddfeb049521790490ad91046b9328045ad5920416435003e90c9103daa9df036ac188034829b803037fac02f837d302f3ef2a02d6b59702c3ed5002b5072002af43b6029be8b6025100570230888001ff728b01c8edaf01c0a2e701bf5ad5017362d0016b7ff100fd3ff500fcbcf600d459b800c659e600b2724200af411500a6187500a4a32e0075077b005d10490033d29f
  | 7, 1 => 0xf951dac0f8792400f8507840f7888db0f7709dd0f3ec5f50f1efc4f0ef5d93e0e8515790e5087eb0e1e793d0e150fb00e0908ff0df55ab60de7e27f0dd046a20d6c20160d1c85c60d13e27d0ce84b330cdaac260c8a99430c63c9de0c53cede0c495abd0c3c827c0c33e2950c0fd0530bffd62a0bf766050bda75390bc6899d0bc14fd20bb538790ba6353d0b7a9a260b6c7e5f0b6370810b13688d0b0786ce0af09fa90aef4fad0a9c659f0a9620d80a8a9ccb0a503fce0a35e04f0a15f3e70a10275909edd5f109e8b8d709a42ae609a2783c0990f8f609451ef708c5f60d08bd1d90089a90f10897378e0891d3ec085b41480854b334084e437e0843ffd7
  | 7, 2 => 0x17b89e1b17b3d7d0178e88c9175f864b175e0d31173fb09717329ac617115e691706bbbc16fa15e016f9ee2416f4d72516a7009316a10851169a057a168b241c166030cc163d2d17160187df15fa42c915de72ac15d145f615c9631715a94cee158ea45c157a2934155b231b1545b6f714d1eced14a557e0146ac20b14415da4142c76a41419f0941414971e13fdc17713f61b8c13870ab21385109f1360813613593a4e13502a15134c178f134094ce132ddf4e12903fdc1269d43e1239ed7c12373fbc1217d21811afeca811ae482d1184775f1181a7f21135b87b11212935111ba5e11091180410820ec2105286ac101a348c10037fff0ff491300fa1a4da
  | 7, 3 => 0x2078754520784d8920525893201cd3e82014f6c61ffdbfd21f7f4fe31f0aba111ef403fe1e6fda161e54eed61e4bb9171e42d59d1e40051e1e164d8a1d05ce711d04ddf91cfaceec1cf51ab41cdfae901cd9d5571cadccc41c9ac4421c82a3bd1c60800f1c5e583b1c1b4f211bf5e1041bdec9bd1bbad30e1baa94c31b6db82a1b69c1021b61e0a31b5f839e1ae869901ae3db291ad7126d1ab409c31aa030a61a42a17d1a3d268c1a3b5f241a20e2ee19fa848c19cfb5731979665919574436193869ac191fe157191b9f8b1901e0c219011df918f1611218de6b0e18cc45c118c2ec08187aa23a1874ded0184b5e311837f0ce17f82e6017f3691517dcf0d8
  | 7, 4 => 0x28b46a2128a985ec2899f5ac2891e9e228727a4428681886285c4dd928557edd28453d9728276180281857b928182ffd27f0a73527e6dd3527af3d69279c0d67274327e32719477c27085b0226fd19a026b8d8fd268b5817268122ff267a268c266ebc60264359e62637f0272604191425dedf7425dd33b025b8ea7e255ab8c62557a55d25444ead252081eb2519c382250832b524fb646024b2ba81249ed59223daaaca238f69f1235c0837233d998e22bfdaee227764612253364322504032222d056d2225308921f97daf21b8a3e1214d3cad21377990212b7e1e20d44a1520cd21e820beddf120bbe78c20b904b82091723720909de8208e2214208cfc25
  | 7, 5 => 0x3070eca33032fbe930298b25300dcf042fe70c722fa77c282fa1bc442f96fda92f6a5a242f5f39e72f3605002f1cdf502ef0477e2ec5834e2ea2529b2e52f8d12e3b9e252e22eb642e1b1a982df3b1b72dd4e77b2dd1e7c02dcef4e22da28bf22d7ec1e82d7813492d475e712d46e0c92d25b5b72d20ab452d160b892d10bf462d054bb12cf7359b2ce0e2382cd3970b2ccd9d472cc663a72c8ed7c32c5fa0942c5edd722c11c3112ba9d5592ba205482b57f9062b41ce8e2b00135a2a7ecdc52a6e6cd02a23f4e02a11410629e3487529bb752129b65cf029a0a3a4299b334d293bf0c2291c0d9829118cb7290193c529018c1128e7344628c747de28c575b7
  | 7, 6 => 0x390735c53904d84038dddf43388b98203881096a386169bc38087fa737ccf382373f368237253f04371bbcba371851393704460636fcb22836ae235836ad3e363684790b367e9fd2367b7c0b36785fad367181b03652973f364a85543622a179361f61a73619a3e635eac76035d77e8e35d2ac5935d0566135aacd8b3582d56735736796354007b03524c51435001e8d34f8f66034ceb49e34b1ebf2347ab70e34726fcd3456b3bf33a2557d338d7ef433386e2b331ca41b3315346132c06a06328181fc3245056c323d5847323c2d9e32385ea931fa49f931d426d331cb1f3231b1172131752b67313b15c130f34d8830f1a08730ea050630e893b330c18748
  | 7, 7 => 0x412de94d4128b858410b6a3e4109846a40e2dda140be11f740bd809d40b0f8cf40a8b003407c8821407773e1406d017d405f465d4011d0f53fe620f33fbea8f13fbaa9753fa53f6b3f7bf80a3f70eb983f66c3a93f4384b93f3f760b3f0028873ee490dc3ec2541a3e9706b43e5784fc3e43a00d3e24fb953e1573a43e0eeced3e0175443d6d90453d46296d3d306db33d0b30453cfe7afe3ce05d593cd1237f3cc63f523cabcc2d3c763adf3c6ac7813c0b48e53bdd40a63bdd2c653bac22e33b6fa6533b56b80b3b1b696c3b0f6b8c3af7f12a3ae7903a3adfe3693ad6b3e03a6769953a64419f3a14a5ed39886664395d73d2394c72bc39170136390a1faa
  | 7, 8 => 0x495d7fa148be5a61489cf7d3489aa3a848471d164842a79c483633aa48171bd14800850a47c6280d47c39e7f47c2e0ae47bfe51347be38d747abc88e478518f74776b23b472c79c246f854c64699e124466fb4c2463687bd46115abb4603dc3045e80e1b45ccef4a45aeee0a459b6cdd4598f8e74575c7ca45381c6444c5664a44b5fb6344b37bcb449aec0f44902830446036eb4458916443ff596443f0fb0443c891a4434e2aa4434c028143322d3f42d0432442b7951a42a5c06b428bfec1428814b94286ca784283469f427d6d00425cbab84251943e4234e4024208802a41ff68cf41f503d841f4a30541ee1c4e41ce606a41c9faa241802cd74173eeaf
  | 7, 9 => 0x5127d96850fcf2f150f6596350767cff4ff6c5804fad27fb4f9b58fd4f7935564f30dcbe4f2366ae4f0922304ef790314ee0a3f94edadf1c4e7fcf4a4e3a08e74deb8f024dd8e1274dd8b96b4dcfdff64dcd86d54dab52544d9dd3c94d974eeb4d66e6e34d5727714d39769e4d178d194cb435194cafc42b4c63f2f74c2ad3174bfae40b4bf834c04bc22b444b9d19a84b87ad844b8645984b81d44b4b7e2cae4b64531b4b55cbb84b4903c74b4226204b2021784b032b994b01ae4b4afb74aa4af492384ae1b0824ada54534ad32cd44ac5b9a74abafacf4aa28d594a8bac234a77870c4a1c8d4e4a0af3574a011a0449f3b1cf499f4b434991c11b497a9c3e
  | 7, 10 => 0x575c892757542c315746a60f57211ea6570ec13857070c4f56d22b9056cf2e8f56b5b48c56b4d74f56a319c9569187ca56832d61566e4b1d563d0efb563011c755e5f96d55c1467055b87fe25599bb5c556ef3b35561a41a555573fe554ac3b7553f8e7b5533c8e454ff352254ff0d6654c5c3a154c4408554ac1808549bb3d45473a4ae546fb41b545f48fe543b8d5a53e2c52953ba0d8353b31556535ab9755346d486534169155340aefa533f4b565320374053100bff530a146a5302960f52c314aa52bc5a99528bda6c526d246d526492c8525274c6523555fe5230629b51d60f3151bceae651aa5b7b518a81b5517d032a5172d6705171bdfd512a4ed8
  | 7, 11 => 0x5fee74ea5fe8db155fe1b2e85fb94ce95fab53705f57bf115f4037585f337e7d5ea479365e7eeda35e7334735e21f32a5e1f4b115e0842b65e0819015e0501665e040a535dfe07f85dde03f45dd1373a5dca229c5da43b845d73a8115d4a518f5d35319a5cc5affb5cc31b125cc3198c5c79e6b45c6f7e7f5c64ed535c5ebee25c5e68305c5e381e5c0ede545be9bf4c5be1c1aa5bdf3d865bc1c96e5b91b1505b77f64b5ae63bb05adb56825aaf4dde5a9addfb5a82492a5a7aa1765a2ad2705a25d2055a1e2c7e5a0cd13059e3e2aa59e265be59913760596bc94359328e7358fc3f3e587d3034584cfaac57ba3e1f578f333a57896fd0577b60b0576d74ab
  | 7, 12 => 0x67501ccf6747949567429e4467339714670bb15e66f2077666cc128066c92d0466c40086668774f66674f2766672b208665c3713665459e0663d16a966366cee661f6e2b6613ff3365a3f96a659cd13d65953af26546d6d464e4a61b64cc844664c9200f64c6542264bc79c5647e4341646f49c6645d12ab64271bc163f6989a63e896a263da6966638adff9636865346355735763336e26630f96c5630e568b630983e062fa3f2962e9a1cf6282917b6236c44d62369c91620cc67461e7721761e64d7161c4ca09618d4e456181971b6175703f61509309610e0eaf6107235260e0af3a60ae44c560ad96c66083448560674cdf603d677f6029312a600d08be
  | 7, 13 => 0x6f5fd4b16f58f7c36f41c2ea6f0d31046ee49ddb6ece9a516e93a4626e91e9ea6e5fed456e3170506e0f47026dfca2a66df490486dd6adb06d9f73646d7205746d501f986d294f9c6d06753f6cfe579d6cf2899a6cc004516cbd72986cb71cf26cb6ebe16c3955c36c183ada6c11d7556bc3fe3e6ba88bf96b828e3b6b68de716b2507356b12ba756b105ed16b00bbd16af397156aef6af06adc270e6abcc9086ab8e6676ab70fe66aaf79396aa1c1416a7750716a2a681b6a1c891469fa57be69d90e1a69cebe9e69bc5eab6937a9b76931d896692745de68f996fa68f20d4768da22de68d9138c68c83129683aaafd67cdcc3e67886c836782860067626fc1
  | 7, 14 => 0x767f722f7679e2cb76548cff7653c782762ce7f9762c3d857613468f7603029975ca7dde75b4100475ae762f759c851a75990a0b75969a3f759330d2758df98c757ec6317570a549756ed0747567283f754a326c752fe18f752e34e675220ce474ffc07c74fe44c974dd188574bf1ee974aa8db5747f6695747e6c5c746a552e74436bd173ec8ea573c7988b73c3aba073af0b60737498d973728860735509027347d38f7318b350730835df720bcf6a7208d99171d4fb0671d18b3771b043b371865e39713c407e712f4fe970f0696570efcd9c70abd6ca70a03734708c04e0706e7105705baf727047e444703d20ac7001187e6fbaedab6fb1d58c6f61bd9c
  | 7, 15 => 0x7e59516f7e44617c7e3cba347e3b5cd77e1af66f7e0ebedd7e0913087e01dd267dd476297dd165517dcb65a27d967b3d7d6c15fc7d58310d7d573e807d4e079d7d367cb37d172f8c7cf068a87cb96cf87caad4247caaac687c5351487c45d2bd7c0ee5d77c0960437bcad19b7b9c8d817b6994847b5428607b4e07a07b3c80897b22aca07b0fbf7b7b0f8c157b0c71ee7ae9533b7ac9fa527a5ea1907a59f0d07a5645987a49cba17a12264779f31e1879ceda5379c1189579bc33b479b41a43797babda7915f6877903b2ed78e6336778c7fc7178804a33785591a8776d562d7713c9a176f61fc276f60c5376f2570576edce1f76eaa690768628ac7684d747
  | 7, 16 => 0x86d4761386b926c886b3d984868b433b86815118867f20358637cc5d8611d767860495ee85eadf0485bd055585af0b43858dc14c854b18bd853986be85056fa584eb44ee84a63bd98494ef12848f9194847892e484554d61844ba75f842f58ea842f35f48413f42283d5cc5e83c1538f83bdb7d783b3d1098395fa1283631c42834dc40283420aeb8334e44f83134f6282efcd1082ebb00982e797e482de065382cc1059822613d181fd568a81bff505819f7753817ed1328168d1ec816145a28159c9f0813bbc6e812d36fe8115236180b06233809a223980761e0080462b638021e1647fd2a2f77fcfd85c7f2708557eeebb767ebd748f7eb23ee67e90890a
  | 7, 17 => 0x8f3b64ba8f156fc48f0e14ce8ee76eb08edb91a18ed7b53c8ec594d28ec54b3f8ebddac68eb428be8e1bccad8e112fb38dd917598dd7aed18d7648468d4c72af8d391bff8d32f1478d31ab898ce480b68cd964bb8cb041aa8c8f94688c6ed1b08c4661908c3f7de58c3df0498c0c10e38bd8e1a98bce22d18b9dc2248b2fb5508b0637128a93fed68a4501af89f3052f89926ebf8972a068896d434e8949439f890b578788dc4f8288db1f0e88cdd0f988c8444a88beec0688856b3a88816c498876fd14884a06e7884634b088422075880cee8687f66cde87ef607b87e4af5d87c77d8587741d35875bae16874d449f86f7343186e9adc286e0833686db1858
  | 7, 18 => 0x980446f197ed280797cf44d297b63d4197a0baaf979656a29787e530977eb8ed975b89c19749932f9748622597258909971b8fdd970011f096db472e96cecf1f96c8486896c5f825965f42d896416d5296306b7795ec23b49582dc1d95738f3a94c26a9994b95f9b94b4569094aef7e79452735893f252719305119f929e47d1923a5080923a28c49210642891bbdcff91b934fc91a06b6c91945fd99163212f914fc5009144f39b91238f3e9113a2ba9112ac209110daea910cf41090faa97290e847ba90e33b3890961f7f90864efd90779954907002a7906cc8fd90243caa8fe0a3e08fd751e68f9568fc8f8198448f6d2afa8f52b4578f4736618f3d7c9e
  | 7, 19 => 0x9f4836289f3ab2489f3403d49f25729f9ef5815a9eeddbd39eecf1c19ed2da6d9eb763869ea627909e54c8589e4b06549e31c7ae9e1e2fe69e176ecb9dfe9e7c9dede79d9dd643149dbfc3e49d6834e89d4cdf899d39b84f9d1992669d12b76f9cfce74e9cc42ee09ca0039b9c89ed749c8707669c83ed149c1dcc969c00885b9b78c7539b7673659b5d0e889b3dfa729b0d9c679b0cbe509afabf3e9ac039ce9aba76649a552cae9a3e72399a383f6a9a2a8d2f9a1ae87b9a057c5799f3d26399d4481999d4205d999aa732999769e4999572f6998e81dc99891073996a544a9969f8b9993a6305991a769d98e9397c98c4880898c009e398980c919871d748
  | 7, 20 => 0xa7c9973aa7a0505aa77c3381a72a4aaaa6d67604a6b7216ca69833a6a6778070a664adcfa6572f44a641fffca620425ea5ecd2b1a5eb437ea5ce3509a5905320a54b9c4ea53a7ac2a5277123a5079c5ca4d3afe8a4cde5cda488fc3ea47c2b62a441ce65a43f1543a43e9933a4375f37a418a43da40fe6ada40e901ba407a841a407827ea3f43a8ba3ede3aaa395b97da37e4e9ca3248fb8a3190697a312b97ca3120dc9a2feb719a2fcfb56a2fbb8eea2f70621a2d7f20ba2d4b0bba2c013dda2889841a2836283a209c314a1c4a359a17cfcbda15051a5a13bc272a12ecd69a0fc0317a08d7b9ca08cbf2ca0801229a062c501a01590729f8d98769f73db93
  | 7, 21 => 0xafbaf55fafbaf1aeafaeec05afa095e0af9c5338af750a15af6a57a8af586127af4ae345af2f93d3af1e1cf4aec5fbf8aeb1f0d4aea53828ae46bcf3ae34a141ae322b3fadf88a58adc1bc9cadbd74a8adb39d25ad97e07ead977fb2ad911e86ad789949ad06c62facd913d2ac9d4b7eac76ca47ac5bd2c7ac523555ac1622fbabf60691abde7ba7abdbc5feabc4f88babb50135aba17a17ab5b74a9ab494438ab40e85fab392a54ab391577ab2fb116ab274712ab267fe8ab192b4baaf7b587aab8e90baa9420a4aa8805b3aa757a37aa1d5a1ca9e134e3a9b78b09a9ac6137a92d2baba8f88e46a8b2df49a883b697a8184d96a8069e47a7dcc229a7d8b92d
  | 7, 22 => 0xb8ca109fb8c43766b8adcae5b89a4bd5b8982ed3b84bc6d0b846c6edb8160f6db8154242b7d46b43b7c8b347b7a1f54db78e6097b777c4cfb725aa10b6ec5d83b6c19e31b6abe16ab6a0808bb6925245b5b165e7b5a4d64fb5a174f8b57cd63cb55d571cb55bb435b530286ab5179399b50c5a6bb506019ab4c8a104b43b05b8b3dd09e5b3c1440ab39f40f0b398383fb3791294b378ead8b34e3acdb32dd002b3225e76b30ac071b2df2d80b2c13eabb2b322e4b27856c8b2115aa0b2050e1db1a32fb5b17be717b16276e4b1556ce9b151df95b1144080b111bd77b0fc4020b0e19e3db058ed4db010d0e0aff5525cafe82386afe00e26afdf39f1afc067ca
  | 7, 23 => 0xc1498822c1275bc5c09dc5c3c09d1c90c0979772c047c27ec041c7fec03c5ecdc033dd35bffe1095bfee87bcbfdc2143bfce9f72bf8b3a2cbf4999e1bf2c940bbf16cc31beccbb3cbeb54e79bea16afebe86551cbe34ffefbdddba75bdd6c696bdcc3961bdb613c2bda6d551bd9f2fcabd9c8963bd482c64bd3c256ebd1c07fbbd166e26bcafb1cdbc9bd09cbc8cd5b6bc7cbc86bc62989dbc4b637fbc42ac35bc21c0afbbd9aa7dbbc40b66bba811cdbba7e2a8bba4b099bb5b3ba3bb3b416bbb3418a8bb30dd3ebafc974ebac6341ebabe8c3ababc7905ba83bf59ba7fb0abba7e2584ba282891ba2102eeb9ef4e69b9be1247b90aaf0db8f1c043b8d0c4b4
  | 7, 24 => 0xc8a5f2a2c89102e4c87c470dc87c1f51c7f61b65c7e261f9c7d6f5bac7b683f0c7a59af4c79bbfaec756b471c7568cb5c70134b2c6b48785c61fa058c5fce653c5f8d7a5c5c6048cc5c38ed1c5baed76c5809079c5687563c56630fac5464492c537b917c50741ccc506b13dc5054226c4d47b91c4d19655c4b92c15c4972eefc463f80ac43be9b6c42d7bd6c4273835c42598aac403ad38c3eaac78c3a8c66bc38757b6c33a5035c3031b4ec2e1893ec2d5e48fc2d18c7bc2c13aa4c27469e5c2392c1fc220d8d2c21e179cc21db6f2c1ef4465c1e6d52bc1e0a159c1dcdf04c1ce5d28c1c18f9ec1b77b09c1af5cdcc19019f2c1894602c18604b2c1609695
  | 7, 25 => 0xd0298d22d027902ad01cb6e7cff37eb9cfb91ec9cf92f234cf8fac33cf8088dccf753506cf38cdaacf007eb0ced644e2ceb75b5dce9f144ace91621dce7c4248ce675148ce4ff5bace474e05ce30afc8ce2a00c4ce21b9b5ce143b7dce08cc85cde2b13ccdd53e1bcdd1fc9ccd9d804ecd679067cd1e72efcd0b513bccbd1ea0ccb2b244ccb1f89dccb0ea26cc88d239cc731093cc660926cc5c9d4fcc446739cbfc2d62cbb81a26cb80df74cb214f4fcb1388dccb03894ccaf61bb6caeb4cdecad67017cad1f585cad1201bcac3a190ca8cb4aaca7fe95aca1b19bcca057ca7c9f7080bc9bc49cfc963e4c0c95992afc957393dc945605bc906c22ac8e03e5e
  | 7, 26 => 0xd721fc4ad70b5b35d6ecf6dfd6e35804d6d1ebf0d6899badd6751751d65b3f0fd654ba97d61f72c4d6076318d5efd82ed5b7f70fd59440b6d5880b4cd544ecead502a5efd50243e8d500061ed4f3ebffd4e71ac7d4d97a80d4d17200d4a41cafd475fa2fd44bf036d44277bbd40d082cd40b140fd3e51f19d3c8e790d3b75591d3ab40f6d3984e2ad37baedcd31ed56bd2e1e68ed2c617f7d2b1965ad280a71fd202a09cd1fb2282d1d4c5dad1bba3cbd1b51155d1b12bfdd1a91410d19f0515d19870f5d17ff0ffd16d7dc2d1465216d144a0a0d126340dd10f2d3ad0f9b3c2d0f8e240d0e6077cd0b8e0d9d0a890fed0a2f2ecd07f39a9d0797279d0563805
  | 7, 27 => 0xdd0fc000dcf620c1dcda2a33dcd5e1dddca5f28adc9f5b07dc6c6ad8dc6c431cdc6b6999dc63c412dc5e3c52dc4e494fdc40dd8fdbfed891dbef145fdbc2816ddbbe72bfdbb49797dbb46fdbdbaaf683db8b9fa6db620d20db57c61adb4c28afdb3e4505db33a2eadb2f55cddb2e107ddb2d4183db1de08adae8fa02dad3b4f7dac2c7c8dabe21efdaa84752da83c4f2da7d8061da6c0c5eda4d867dda49790bda222d67d9ffd5b3d9ec8cf9d9d7b00ad9c529f5d9adeb45d98405e5d969bdaed9653f2fd92f797bd9005009d8dc97a7d8c55910d8b3e2b1d8b3461ad882a68fd82b1f97d7c7e918d7b888aed7afbafdd79fc674d7547389d74b9fccd72631af
  | 7, 28 => 0xe4ae3a4ae4a1b046e4a0859ae485ba91e4721336e471bdbae441dd62e403b329e3e840e8e3e02e5be3d9d697e3ce679fe3c85480e36fac04e31ab5a9e316bd54e29b2344e24b12eae2443485e241f56be238abade2269ec9e223b97fe21090ece20967a4e1fee47de1ee79a3e185ceece182e072e17c80c5e176a78ee1693d9fe15b21d8e0f8803fe0cf0ae9e0bf6817e091dd9ee057432ce04dda4ae02ea024e0277a65dfdd4bbcdf739917df675661df56673fdf565032df50ce6cdf11c67edf0df2f6deea97d0dee297f6de8d753ade6be389de50faa1de4894d4de1a2cf5ddf24ff3ddf1c139dda7b50cdd8c6fafdd749ccbdd5f9754dd35b4f6dd1950de
  | 7, 29 => 0xed11c5d7ecea6ecdece089b5ecac5dd8ec4ed445ec494dd3ec484955ec1a55b1ec0c0acfebf02b58ebe9a055eb9bea12eb795483eb59dbd0eb0dc8bdeb0a9791eb0a8804eaf3ab7deae07d5bea72985bea4dbb54ea033a97e9d2a346e9c81d94e9a35f3de99c96b3e99abfefe995b463e98835d8e95de944e9540573e9109f27e8dda7fbe8d3dd55e8a85c02e892bc86e87e4c4ee8773174e84f7ceae83af8b5e81538b7e7d97a98e7c77049e779f7cae776c717e75607c9e74256dbe7014dfae69c1567e670b23be64d13a5e61c61aee602ac70e5f107d1e5eb0704e5dd8716e5d3c32de58bbf71e53a925ee53031e4e52a800ee51ad043e4e10f28e4d5976a
  | 7, 30 => 0xf6103414f60933aef55daa45f5448081f50333f7f4fcfb72f4dc82a0f4959a9af494a606f48dc47df4694b06f412e784f40e2feef3ff4328f3e928d1f3ba0ee0f3b2c976f2f19ae5f2f16e5ef2d47587f2bc6806f2967310f28da394f28d7bd8f27ed3e3f264f621f24f0b79f2467e6df1f5de14f19ff405f11a2739f0f635b8f0dc726cf0c5b5e6f0b3f493f0b3b958f0ab1446f08ed41ff05a6807f03144f6f0179891f008d9a9efeb3a30efc08131ef7bc3b0ef59e4f5ef57b508ef485ecbef189e53eeefc172ee9f484bee5c41c7ee587d50ee42a838ee27e5b4edc258afedb65947edb1d2a7ed8889f2ed828e9eed755617ed55f665ed2e5410ed23f03d
  | 7, 31 => 0xfed01455feae41b9fe8e9fb3fe611dbdfe578b65fe0093cffdf35e62fdaf2c18fd8d0b63fd75bc15fd520982fd4ed7b7fd3f3366fd3b8b21fd29e40ffd115b82fcb2b799fc79fb90fc6db308fc5978d2fc4d47a0fc29c4fafc01cb48fb9fd784fb965278fb914d86fb6fff00fb619c8bfb0291e7faa06856fa920a63fa73d564fa2ef616fa0eb0fff9f3480af9f2a4c5f9d88315f9c94e43f9b1d145f992519bf973ffa9f96f133ef9573119f9494da8f93ef24ef9337a90f8bf6ecff8b68fc1f88aecd1f874c9fbf8727f8df8489a2df83e27e8f8333437f810ae04f7fd7f57f7f9a798f7f40dc3f7b7c216f7aedcd5f76c416df70fa131f6d24ef4f6be1b59
  | 7, 32 => 0xfff8423cffcfb59fff958801ff939f31ff71ab92ff3a73d5fed634b2
  | 8, 0 => 0x13a622901398ef5013741cbf13172ba712d340b412afea60127e0843120d0f3e12034bf411f2fca411afeca811aa665d10fb98ac10cf47f710bf0189105fae6e100673930fd78a7a0f6354fd0ebf39420ea43b7c0e5087eb0e1b74d10dcb36fc0dc84fe20dadfa5a0ce9471e0cd5cba30cd062b30ca67d530c96cc030c8c6ab90c5d09e50c578abe0c51f0e90bfe0a830b0609310adca4e30a7b81a90a79ceff0a6e173a0a39349c0a1fa6d60958a757072f7f9a0703f3cf06eb5efe06d9ccff0681adb40650719206313f6305133d1404e2615e04c06354040b579703c5ab72039fa6b502c61e3b02b569a2029f3d0301b3d98b01701e9d011ae94c00274461
  | 8, 1 => 0x25b8ea7e257f0c5b252c39f925050bbd24582c8423d66c0123c8f7f1237cdf752353bc6422e2f89f227c5c6322643afd224ab55921fceae3211ed87820e87c6920d44a15209f67772073dbac20413c611fdf7d941fdcceb81f714bb31f62a8161f598dcd1f233dd11ee09f861d6b14241d29cf891cf51ab41cb620801c60800f1c4397801bcad3701b7a5e6c1b37b0251afe2ed51ac0a6871ab0bdc01a9c5f011a69146e1a64ce491a512f1a196f8b13194af0fa19056fde18d249fc182316f117d0b1b817beeb92168f19c1166078f41634e8be15ecdf7b155b231b1526407d14e4c63814a557e013f1825713e066d313e03d4013b9b29913b6b7da13b0aa69
  | 8, 2 => 0x33fa8a6f33dd33093380ffa7333debc032ffd8c232c6f13132624d2e326090e231b11721316461b0315b8c383157935130f8a76830ef0df930be63352efa42272ee480802ed6cecf2ecb0af82ecb07db2e8161812e1d54c32dc2dfc42d9c2f0a2d964cd22d85324f2d7ec1e82d616a342cfa0dc62cf9bc572c6412602c54b4db2c07c3d52c05ae5b2b7606152b57d14a2b1fd4852adb030f2a92cbe42a68cb132a4383fa2a23fcd82a134ad929cf964b29bd37e22993b03c2977ee9b29488055292cd5a028e43b1e28e371b928d33cda27b71d74278bc2742770017726e769e826c7b764263c19f42629e4ba2617efd52603f20d25eb3ab625dedf7425c7729b
  | 8, 3 => 0x45d30e8d454ab35b451c491b451b37f944cc331244a1f91243ce3f714328eb01431145a44299814b4210a9cf41dca50e416b83fa4157e954412b806d4129e34b40bb7374404bf1993fa2db913f6bf1183f565a033ee651823ea9d6383e70b6583e26646d3dc259163d421e443d4090303d0801793ceb48163c82caf53c7335f03c1a0eb13bef7fd43b772aa23b6409d33ac240543a9af68e39d18c6139b9f00639a231d33992875d3958a0f3394fb8b4392da8b6392c4c5d38fa1ff638e1339038b5980337db8c59379bce5137839df33758d8c136c21e2336703f8936650291360b263135fd664935d77e8e35a63ddb351f28e734ee810e346eef693415ef49
  | 8, 4 => 0x562090c755802c59555817c9551bf51d54faa4b654e7127f546fb41b53ad0ab15398c6f2533f4b5653203740530624a652f4ce4052d9dbb352c743405297923152877815520cb61851b693ab50f2b44d4fd860234fd5168d4fd261444f82f77d4f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d6518eb4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934b9d19a84b8cf7014b7de2204a80849f4a46c8134a3e12424a225d604a1c8d4e4a1c659249d14abc4982a83a48c49ed0488128734824f9f147f169e847aeab8247aa8650479eb2bf4763d5124747e7a84729fcca46a7880d467d24f3465f8381465611ed462e36a1460f7327
  | 8, 5 => 0x661c891c65ac0cb865a9e55465a3f96a6589e6d0657e3cb1655ad617650d0185648b31c7642c250c640b0b2163e72fb7635573576341849a630983e062fb681962e4a8246256236e623d59bb61da8d7c61c4ca0961aab76f6175703f616e6cfb615fcb716145551e61437d3a60de9ed75fe8db155ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5d2be6265d2960755d220a4f5cf92bd15ccd19515cc31b125c5e68305c2d31435c240b335c09abb45c0969285be9bf4c5b77f64b5b104e755aec5f875abc8ed05ab1743c5aa362225a659f515a3189ca5a2ad2705a10bfd658d9d41758afec95582b812f57f54dac57897d1856dcfc745648323b
  | 8, 6 => 0x768084537646b1b3763302ef7610422375ae762f75a33844756a51b3744b2fc67433b9e773f2d57473effae773d6544573c806ee739aba4d7349f806733d97b772f0848b72ddcc4d72b08f167265fc277261ed79724be98d71d18b37718bd788716e180b709f29e0709007b3701382ee700d6a296f18262b6efb5b9c6ece9a516e9f6f316def1a866def14606ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86caaddd26ca5b7746c3fb0cc6c2af9786bdfc9916ba5f3e66ba380d86b6945db6aef6af06ad2bbe86aad1ab56a971b296a1f299669a020e96990f250698745fb6810f87c67c38335679d2e7c6789331866a00faf668492776633c4bb
  | 8, 7 => 0x855fe17684a4eb098494356b845f52cd84554d61843c13038418d0d183a2a3aa838f11738379858d834f78638319792382bdd06b82b4986e82912c538245fc6c81fd568a81ae02be81825f1680f8674380bf2f29808328c380761e008059a2527f1aac2e7ee8f9c37edfe1557eb1fcf27e5546467e439ce07e29b6107e29734e7dbe67387cc55b347c64df8a7c5b23ec7c5139427be7163e7be224367be06ce07b6994847b4f81ea7b34b1e67b0410d47ae5581c7a7d51517a72d5957a4f05177a4a86af79eac4a479e8677d79925e63796de2c778dc2667789c2ad6781bbe88781b5a2d77d546257761408c775fe21d771805597703944876f5200b76ccd572
  | 8, 8 => 0x94ba15be94a40e8994964da39430861d93ef512a936e5d7d92e0a5cc92b76c1d925f47ca92586433924c0e4492251e7692239134916cbbed913ca0a89117501e90e558af90bb5efa90961f7f906cc8fd9052b6639016997d8fb8059a8f76f72b8f532f108f07ff298f0439188eb428be8e9eb3de8d8d8c8c8d2ca4e58d1ef3018cf9d90f8cb3aece8ca426748bf9ac1f8bf8ef468bd5dd3d8b46ae338b44b64e8b313f378af104c38aebb8cd8addefd28abc432d8ab1aaa88a59084f8a2e6d01891d8b73890870db88d988be887fc3178836d17687d44ae6878f7c00873e4523873abcfc873a781287229b29869920c38679d8ee863e8dca8595705b85618e77
  | 8, 9 => 0xa69ea38aa6980beaa641cd3da6132c8fa5979a20a54897d8a51d260fa4f402a5a4dddfcfa477a994a46d1040a381d7eaa37e26e0a2dc573ea22ad984a1227608a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9f796eda9f7083209f3ab2489ee876949dfe9e7c9d9b0b2d9d99e6009d7dd3be9d5b548d9d4346a79d1ccf2c9c702a6a9c5450049af4a6149ac5a49b9a6fb1559a24df759a1ae87b99f3538199eba47299e605dd99d191d8999769e49958e45c98a02c339856c76d9838f1449832770f980b978697a0baaf974b55c39749932f971b78fa971b0b0c96bfd52d969dce769625d4d495f6170295b9b45395a94f0e9579d74f9575775e95244d06
  | 8, 10 => 0xb77b7096b777c4cfb7709ca2b764c07bb7304f88b6e81122b6d8d75bb6b87180b6ad522db68da774b64ac61eb5ae34cbb521d7e2b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b30751c1b2eae545b2c3d893b2716118b21132e4b1b07a29b12b8a76b110a28cb0def860b0ba412eb02a5e0aafe6373aafdf0f0dafdbe466afb0ccd5af3dcd76af1e1cf4ae9a4c6fae320383adeac070ade478c5adb40031ad59fbe6ac857047ac6a2aeaac4113c9ac0707d9abfe9dd5abb93d63aba938e9aba72f48ab8343f3ab5143c1aaab0016aa83b7faa9dcb0daa9b5990ba90a9eb1a8fc6209a8f285a3a81cf1a1a7b45779a7325707a729c84aa6c36e48
  | 8, 11 => 0xc9dc7472c96f945ec963e4c0c95ae30ec949d226c89dcc01c88e04d1c8056c20c7d6cdfec7a1eb60c78ef939c6ff1725c6160ec4c5c05a0ac5abd254c56e85b2c520b378c4fea445c4c3a943c44606acc404d970c3a8c66bc397ce49c35c2706c31a71ffc3031b4ec24a4dcbc1d0a481c1c7c6d9c188a4c0c01f313fc007f3c7bea0b357be91cc00be9151c1be3cff8dbe351768bdadf2e6bd29a123bcfa3e40bceb6dddbcb47917bc99bf6dbc61b383bc358b80bc1bf5eebbfe3380bba1d803bb73ec4ebaf6b536bac7e909ba7e2584ba6412eaba5dd02cb9a9397fb9a197a3b917cd8fb91526ddb8df7cc3b8aa9a25b8a6039ab89cf869b816bc4ab7f3667a
  | 8, 12 => 0xdf3041e7deea97d0ded08536de635fcdde1a2cf5ddcd7784dd836026dd55e609dd2676c2dcdb46dbdcda0277dc73032bdc400327db9cc1d4db22e5a3db1011a3daaf06cdda3bba91d9d7a6ccd9d02d79d980a4dad92f797bd90dbaecd909a4cbd8bf007fd8a058a1d866e599d86244efd76b586dd7618cb1d7575791d744e4e4d64c5e49d61f72c4d56e1b5dd56a2110d54d50f2d513ef94d4e71ac7d4029aa7d33a43c5d3261dd9d303e22ad18f0176d157a9bfd134612bcfe6e6c3cfe6bf07cf7e006acf1e1ca8ce077de0cde2b13ccd75390ecd3d5fe9cd27f3c5ccbd1ea0cbeb459bcb9ed109cb10881bcb078035caa8a944ca6f605dca30b375c9eba3e0
  | 8, 13 => 0xf0c1a738f0af7675f09d6ea6ef8f5aa1ef56e089ef463ff4ef20aaeeeee682d4ee9ef714ee5db8d9ee573222ee18f3a5ed4cb68ced11c5d7ece089b5ec4d3744ec02065ceb9a0147eb96dffceb94363ceb6e52dfeb693e5be9c11186e98d012ee955a311e92f5526e90c618ae905cf20e8d3dd55e81538b7e7b46f4be7a23e5ee7529919e65117a9e646e807e642a797e62d067de60659a2e605e7c2e5b3348ae5439b84e52a3fb8e4ee52bee48b24f7e3db6be9e38914cee28d7487e2699555e2409462e231d891e1e9a166e1b418c1e19a597ce174a1bfe1693461e1424fc0e11b01c6e08c5b21e02ff8c6dffc3c88dff6d8e6df7e4a35df632782df333469
  | 8, 14 => 0xff958801ff6babe3ff42f187ff26a433feda9194feb4916afea82cddfe27bbcafe2600bafe1aa226fdf39789fde618fefdaf2c18fdae81a5fd95197efd6648a9fcfd74c7fc53be82fc519ce6fbd7cab9fbb7c077fba678c4fb8c9ad2fb615ed6fa7fc083fa61561cfa46cffdfa3b72c5fa15893bf9305a69f88aecd1f7f40dc3f7705476f6ba45b7f65cc7a3f65a6128f649ea54f61bebd9f5fca222f5e3b212f5d284e5f589f083f52ca743f50052a3f4ae1d67f4abbd70f4a87c20f4a756a7f498f3c6f43ab31cf37db4a2f2d80fa1f2a17b2cf2355aabf1b3c92ff1714c2bf16dda4df1551f9cf0fa02bdf0f93e04f0e506c5f0c94cbf
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eac905a35abfe9dd5aa83b7faaa179779a4f402a5a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e4f82f77d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000ffffffffc0c0c0c0ff00ff00c000c000fffffffffffffffff0f0f0f000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffffffffffff0000ffffffffc0c0c0c0ffffffffc0c0c0c0fa00f000fa00f000fa00f000fa00f000ffffffffffffffff0000000000000000
  | 0, 1 => 0xfa00fa00fa00fa00fa00fa00fa00fa000000ffff0000ffff0000ffff0000ffffffffffff00000000fafaf0f000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fafaf0f0fafaf0f0fafaf0f0fafaf0f0ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000fafafafa00000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 0, 2 => 0xf0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c0fa00fa00ea00ea00fa00fa00ea00ea00ffffffff00000000fa00fa0000000000f0f0f0f0f0f0f0f0f000f000f000f000cccccccccccccccccccccccccccccccc0000000000000000fffffffffffffffffa00fa00f800f800fa00fa00f800f800ffffffff00000000ffffffff00000000
  | 0, 3 => 0xff00ff00ff00ff00fa00fa00ea00ea00fffffffffffffffffa00fa00fa00fa00aaaaffff00000000aaaaffff00000000ffff0000ffff0000fafa0000fafa0000fafafafac8c8c8c8fa00fa00c800c800f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000ffffffffff00ff00ff00ff00fa00fa00fa00fa00
  | 0, 4 => 0xfa00fa00f000f000fa00fa00f000f000fa00fa00c000c000fa00fa00c000c000f0f0f0f0c0c0c0c0f000f000c000c000aaaaaaaa88888888aa00aa0088008800ffffffff00000000ff00ff0000000000ffff0000ffff0000ff000000ff000000f0f0f0f0c0c0c0c0f0c0f0c0c0c0c0c0ffff0000ffff0000fa000000fa000000
  | 0, 5 => 0xfffffffffffffffffa00fa00ea00ea00fa00f000ea00c000fa00f000ea00c000fa00fa00fa00fa00fa00f000fa00f000ff00ff00ff00ff00fa00f000fa00f000fffffffffffffffffa00f000fa00f00005ff05ff05ff05ff05ff05ff05ff05fffaf0faf0c8c0c8c0faf0faf0c8c0c8c0f000f000f000f000f000f000f000f000
  | 0, 6 => 0xfa00f000f000f000fa00f000f000f00005ff05ff15ff15ff05ff05ff15ff15fffa00fa00c800c800fa00fa00c800c800ffffffff00000000f0f0f0f000000000eaeaeaeac0c0c0c0eaeaeaeac0c0c0c0ffffffffccccccccfa00fa00c800c800fafafafaeaeaeaeafa00fa00ea00ea00aa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 7 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0fa00f800fa00f800fa00f800fa00f800ffff0000ffff0000fafa0000eaea00003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f05ff0fff05ff0fff05ff0fff05ff0fffccccccccccccccccc800c800c800c800aaaaaaaaaaaaaaaaaa00aa00aa00aa00f0f0f0f0c0c0c0c0f0f0f0f0c000c000
  | 0, 8 => 0xfafafafafafafafafafafafafafafafa0000000000000000ff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff00fafaf0f0fafaf0f0fa00f000fa00f000f0f0f0f000000000f0f0f0f000000000ff00f000ff00f000fa00f000fa00f000eac0eac0c0c0c0c0eac0eac0c0c0c0c0fafafafafafafafafa00fa00fa00fa00
  | 0, 9 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8fff0fff0fff0fff0faf0faf0faf0faf0ffffffffffffffffaaaaaaaaaaaaaaaac8c8c0c0c8c8c0c0c8c8c0c0c8c8c0c0cc33cc33cc33cc33cc33cc33cc33cc33fafafafac8c8c8c8fafafafac8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8aa00aa00aa00aa00fa00fa00fa00fa00
  | 0, 10 => 0xccccccccccccccccc8c8c8c8c8c8c8c8ff00ff00ff000000ff00ff00ff00000033333333333333333333333333333333ffffffffccccccccffffffffccccccccfaf0faf0faf0faf0faf0faf0faf0faf0ffffffffccccccccccccccccccccccccfafafafaeaeaeaeafafafafaeaeaeaeaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 0, 11 => 0xffffccccffffccccccccccccccccccccff00ff00ff00ff00f000f000f000f000ff00ff00cc00cc00ff00ff00cc00cc000f0f0f0f0f0f0f0f0fff0fff0fff0fffffff000000000000ffff000000000000ffffffffffff0000ff00ff00ff000000fafaf0f0c8c8c0c0fafaf0f0c8c8c0c055555555555555555555555555555555
  | 0, 12 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffff0000ffff0000aaaa0000aaaa000000ff00ff00ff00ff00ff00ff00ff00ffaaaaaaaa00000000aaaaaaaa00000000fafafa00fafafa00fa00fa00fa00fa0000000000333333330000000033333333ffffccccccccccccffffccccccccccccaaaa0000ffff0000aaaa0000ffff0000
  | 0, 13 => 0xaaaaaaaa88888888aaaaaaaa88888888ffffffffffffffffaa00aa00aa00aa00ff00ff0000ff00ffff00ff0000ff00fffffffa00fffffa00fa00fa00fa00fa00ff00ff00f000f000fa00fa00f000f000ffffffffffff0000ffffffff00000000f0f0f0f0f0f0c0c0f0f0f0f0c0c0c0c0aa00aa0088008800aa00aa0088008800
  | 0, 14 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffccccccccff00ff00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0fffffffffa00fa00fffffffffa00fa00fa00fa0000000000fa00fa0000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafaf0faf0eac0eac0faf0faf0eac0eac0
  | 0, 15 => 0xfafafafafa00fa00fa00fa00fa00fa00eeeeeeeecccccccceaeaeaeac0c0c0c0000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f000cccccccccccccccccccc0000cccc0000fafafafaf0f0f0f0fa00fa00f000f000aaaaa0a0aaaa8080aaaaa0a0aaaa8080fffff0f0fffff0f0fafaf0f0fafaf0f0
  | 1, 0 => 0xffffffffffffffffff00ff00cc00cc00ffffffffcccccccc0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffff0000ffff0000eeee0000eeee0000cccccccccccccccc8888888888888888fffffffff0f0f0f0ff00ff00f000f000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffccccccccaaaaaaaa88888888
  | 1, 1 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffeeeeeeeeaaaaaaaaaaaaaaaa0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffffffffccccccccfafafafac8c8c8c8fffffffffffffffff000f000f000f000aaffaaffaaffaaffaaffaaffaaffaaffff00f000ff00f000ff00f000ff00f000fafafafaf0f0f0f0fafafafaf0f0f0f0
  | 1, 2 => 0xffff0000ffff00ffffff00fffffffeccfeccccccccccfeccfeccccccccccff00f000ff00c000ff00f000ff00c000ffff0000ffff00000000ffff0000fffffffff0f0ffff0000ff00f000ff000000fffffa00fffffa00fffffa00fffffa00fa000000fa000000fa000000fa000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 1, 3 => 0xcccccccc00000000cccccccc00000000fafafafafafafafafaaafaaafaaafaaa151515153f3f3f3f151515153f3f3f3ff000f000f000f000fa00fa00fa00fa00fafafafac0c0c0c0fafafafac0c0c0c0fffffffffa00fa00fa00fa00fa00fa00ffffffffffffffffaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000
  | 1, 4 => 0xaaaaffffaaaaffffaaaaffffaaaafffffffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaafafaf8f8fafaf8f8fafaf8f8fafaf8f8ffffffff00000000fff0fff000000000aaaaaaaa00000000aa00aa0000000000fafafafafafafafafaf0faf0faf0faf0
  | 1, 5 => 0xeaeac0c0c0c0c0c0eaeac0c0c0c0c0c0ff00ff00fc00fc00ff00ff00fc00fc00fffff0f0ffffc0c0f0f0f0f0c0c0c0c0ffffffffffccffccff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffffffffc8c8c8c8ffffffffc8c8c8c8ffff0000ffff0000eaea0000eaea0000
  | 1, 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaa8888888800000000000000005555555555555555f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f00000000000000000ff00ff0000000000ff00ff0000000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff000000000000000000
  | 1, 7 => 0xc0c0c0c0c0c0c0c0f0f0f0f0c0c0c0c0ff00ff00ff00ff00fa00fa00f000f000fafafafa00000000fafafafa00000000fafa0000eaea0000fafa0000eaea0000333333333333333333ff33ff33ff33ffcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdffffffff00000000ffccffcc00000000fa00fa00fa000000fa00fa00fa000000
  | 1, 8 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000eaeaeaea00000000eaeaeaea00000000c0c0c0c0c0c0c0c0c000c000c000c000ffffffffffffffff00ff00ff00ff00ff0000000000000000fa00fa00fa00fa00fff0fff0ccc0ccc0ff00ff00cc00cc0000000000ffffffff00ff00ffffffffff
  | 1, 9 => 0xcccc3333cccc3333cccc3333cccc3333ff00ff00fa00fa00fa00fa00fa00fa00fafaf0f0eaeac0c0fafaf0f0eaeac0c0c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0ffffc0c0ffffc0c0ffffc0c0ffffc0c0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0000000003333333300ff00ff33ff33fff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 1, 10 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8fffffffffffffffffafafafaeaeaeaea00ff00ff00cc00cc00ff00ff00cc00ccff00ff00ff00ff00aa00aa00aa00aa00ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0aaaaaa00aaaaaa00aaaaaa00aaaaaa00f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffffffffffffaaaaaaaa88888888
  | 1, 11 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000000000000000000005ff05ff05ff05fffafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fffff0f0ffffc0c0fffff0f0ffffc0c0ff00ff00ee00ee00ff00ff00ee00ee00fffff0f0ccccc0c0f0f0f0f0c0c0c0c00000000000000000aaaaaaaaaaaaaaaaffffffffffffcccc0000000000000000
  | 1, 12 => 0xffff0000ffff00000000000000000000aaaa0000aaaa0000aa000000aa000000ffccffccccccccccff00ff00cc00cc00fefefefeccccccccfefefefeccccccccfafafafaf8f8f8f8fafafafaf8f8f8f8f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffffffffffffffffffafafafafafafafa
  | 1, 13 => 0xf0f00000f0f00000f0f00000f0f00000050505050505050505ff05ff05ff05ffffffffffc0c0c0c0eaeaeaeac0c0c0c00505050515151515050505051515151505050505050505050505050505050505ffffffff00000000ffffff0000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffccccccccffff0000cccc0000
  | 1, 14 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f032323232323232323232323232323232aa000000aa000000aa000000aa00000000ff00ff33ff33ff00ff00ff33ff33ffff00ff00ff00ff00ff00ff00cc00cc00d5d5d5d5c0c0c0c0d5d5d5d5c0c0c0c0c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5fffff0f0fffff0f0ff00f000ff00f000
  | 1, 15 => 0x5ff05ff0fff0fff05ff05ff0fff0ffffffffffffffffffffa00fa00f000f000ccccccccc8c8c8c8ccccccccc8c8c8c8fafa0000fafa0000fafa0000fafa0000ffff0000ffff0000fff00000fff00000ff00fa00ff00fa00fa00fa00fa00fa00aaa0aaa0aa80aa80aaa0aaa0aa80aa8005050505373737370505050537373737
  | 2, 0 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c000000000cccccccc00000000ccccccccff00ff00ff00ff0000ff00ff00ff00fffff0fff0fff0fff0aaa0aaa0aaa0aaa0c8c8c8c8c8c8c8c8c800c800c800c800fafafafafafafafa0000000000000000ffffffffffffffff05ff05ff05ff05ffcccccccccccccccc3333333333333333
  | 2, 1 => 0xfac8fac8c8c8c8c8fac8fac8c8c8c8c8aa88aa88aa88aa88aa88aa88aa88aa88ffffffffccccccccffccffccccccccccffccffccccccccccffccffcccccccccccccccccc33333333cccccccc33333333ffff0000ffff0000ffff0000ff000000ff00ff00c000c000ff00ff00c000c000fffffffff0f0f0f0fffffffff0f0f0f0
  | 2, 2 => 0xeaeaeaeac8c8c8c8eaeaeaeac8c8c8c8cccc0000cccc0000cccc0000cccc0000ffffccccffffccccaaaa8888aaaa8888aaaa8888aaaa8888aaaa8888aaaa8888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f55555555444444445555555544444444aaaaaaaa33333333aaaaaaaa33333333cccccccccccccccccccc8888cccc8888
  | 2, 3 => 0xff00ff00ff00ff05ff05ff05ff05ffffffffffccccccccffffffffcc00cc00cccccccccccccccccccccccccc00cc00ffffff00ffffff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffffffffff00000000ffffffff000000000000000000000000faf0faf0faf0faf0fa00fa00fa00fa00
  | 2, 4 => 0xfffffffffffffffffafaf0f0fafaf0f0000000003f3f3f3f000000003f3f3f3fffff0000cccc0000ffff0000cccc0000ffffffff0000000000000000ffffffffff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f000f0f0f00055005500550055005500550055005500
  | 2, 5 => 0xfff0fff0ccc0ccc0fff0fff0ccc0ccc0fafac8c8c8c8c8c8fafac8c8c8c8c8c8aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffffffffffff0000ffff0000ffff0000fa00fa00fa00fa000000000000000000ffffffffffffffffaaaaaaaa000000005555ffff0000ffff5555ffff0000ffffff0000ffff0000ffff0000ffff0000ff
  | 2, 6 => 0xfafafafafafafafafafaf0f0fafaf0f055550000555500005555000055550000faaafaaafaaafaaafa00fa00fa00fa00babababa30303030babababa3030303005050f0f05050f0f05050f0f05050f0ffaaaf000faaaf000faaaf000faaaf000050f050f050f050f050f050f050f050fff00ff00ff33ff33ff00ff00ff33ff33
  | 2, 7 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fff0fff0fff0fff0ff00ff00ff00ff00fafffafffafffafffafffafffafffaffaaaaaaaaaaaa8888aaaaaaaaaaaa8888ffffffffc0c0c0c0f0f0f0f0c0c0c0c0
  | 2, 8 => 0xcccccccccccccccccc88cc88cc88cc88fffffafafffffafafffffafafffffafafafaaaaafafaaaaafafaaaaafafaaaaafffff0f0ccccc0c0fffff0f0ccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaafffffffffffafafafafffffffffafafafacfcfcfcfcccccccccfcfcfcfccccccccffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 9 => 0xffffc0c0ffffc0c0c0c0c0c0c0c0c0c0aaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffff00ff00ffffffffff00ff00aaaaaaaaafafafafaaaaaaaaafafafafeeeeeeeeccccccccaaaaaaaa00000000fffffffffafafafafafafafafafafafacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffaaafaaaf000f000faaafaaaf000f000
  | 2, 10 => 0xffffffffffffffffffaaffaaffaaffaaffffffffeeeeeeeeffffffffeeeeeeeefafafafafafafafafafafafa00000000fffff0f0ffff0000fffff0f0ffff0000ff00f000ff000000ff00f000ff000000aa00aa0000000000aa00aa0000000000ffffffff33333333ffffffff3333333355505550555055505550555055505550
  | 2, 11 => 0xffffffff00000000aaaaaaaa00000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaffffffffaaaaaaaaffffffffcc00cc00cc00cc00cc00cc00cc00cc00fff0fff0fff0fff0fff0fff0fff0fff0ccffccffccffccff00ff00ff00ff00ffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 2, 12 => 0xeaeac0c0eaeac0c0eaeac0c0eaeac0c0aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000000000000f0f0f0f0f0f0f0ff0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f00000000000000000f0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaaffffccccffffccccffffccccffffcccc
  | 2, 13 => 0xf000f000f000f000f000f000f000f00aa00ff00aa00ff00aa00ff00aa00ff00fafafafaf0f0f0f0aaaaaaaa00000000ccccccccccccccccccc0ccc0ccc0ccc0fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0ff0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff00ffffff00ffffff00ff00ff00ff00
  | 2, 14 => 0x55555555fffffffff0f0f0f0f0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaa0000000030303030303030303030303030303030fffffffff0f00000fffffffff0f00000aaffaaffaaffaaffaaaaaaaaaaaaaaaa0a000a000a000a000a000a000a000a0000ff0fff00ff0fff00ff0fff00ff0fff
  | 2, 15 => 0xfffffffffffffffff0f0f0f0c0c0c0c0ffccffccffccffccffccffccffccffccffffffffffffffffff00ff00f000f00055555555555555555500550055005500aaffaaff00ff00ffaaffaaff00ff00fffffffffffffffffffafa0000fafa0000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaa00a000aa00a000aa00a000aa00a000
  | 3, 0 => 0xffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000050505050f0f0f0f050505050f0f0f0fff00ff00fa00fa00ff00ff00fa00fa00ffffffffffffffffff00ff00ff00000055554444555544445555444455554444ff33ff33ff33ff33ff00ff00ff00ff00aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 3, 1 => 0xea00ea00ea00ea00ea00ea00ea00ea00ccccccccccccccccccffccffccffccff00ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe00ffffffffffffccccffffffffcccccccc33333030333330303333303033333030aaaaaaaaaaaa0000aaaaaaaaaaaa0000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 3, 2 => 0xfffffffffffffffffafafafa00000000fafafafaaaaaaaaafafafafaaaaaaaaaff05ff05ff05ff05ff05ff05ff05ff05fffafffafffafffafafafafafafafafafcfcfcfcccccccccfcfcfcfccccccccc3333333333333333303030303030303055555555505050505555555550505050fffffffffffffffffaaafaaafaaafaaa
  | 3, 3 => 0xffffffffffffffffeaeaeaeaeaeaeaeaccccccccccccccccccccffffccccffff00550055005500555555555555555555000000000000ffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0fffffffff0f0f0f0fafafafaf0f0f0f0fafafafafafafafaaaaaaaaaaaaaaaaa55555555550055005555555555005500
  | 3, 4 => 0xff00ff00ff00ffffff00ff00ff00ffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaeac0eac0eac0eac0eac0eac0eac0eac000ff00f000ff00f000ff00f000ff00f0ffccffccffccffccff00ff00ff00ff00ff00fa00ff00fa00ff00fa00ff00fa000000000000000000fafafafafafafafa
  | 3, 5 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffffff00ff00ff00ff00ff00ff00000000000f0f0f0f0f0f0f0f0f0f0f0faaa0aaa0aaa0aaa0aa00aa00aa00aa00fafafafafafafafafafa0000fafa000000ff00ff0fff0fff00ff00ff0fff0fffffffffffffccffccffffffffffccffccfffafffafffafffaff00ff00ff00ff00
  | 3, 6 => 0xffaaffaaff00ff00aaaaaaaa00000000fffffffffffffffffff0fff0fff0fff0cccccfcfcccccfcfcccccfcfcccccfcff5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0ffff0000ffff0000ffaa0000ffaa0000ffffffffffffffffaaffaaffaaffaaffff00ff00ff00ff00aa000000aa000000
  | 3, 7 => 0x15151515151515151515151515151515fefefefefefefefefefefefefefefefeaaaa000000000000aaaa000000000000000000000000ffff0000ffff0000ffffaa88aa88aa88aa88aa00aa00aa00aa00ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3
  | 3, 8 => 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa55555555000000005555555500000000fffffffffffffffffafafafaf0f0f0f0ff00ff00ff00f000ff00ff00ff00f000eeeecccceeeeccccaaaa0000aaaa00000000000000ff00ff00ff00ff00ff00ff00003333000033330000333300003333fafaf0f0fafaf0f0aaaa0000aaaa0000
  | 3, 9 => 0x5000500050005000500050005000500fffffafafffffafafafafafafafafafaffffffffcccccccceeeeeeeeccccccccafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaff00ffaaff00ffaaff00ffaaff00ffff00f000f000f000ff00f000f000f000fffffffffffffffffaf0faf0faf0faf0
  | 3, 10 => 0xf0f0f0f0f0f0f0f0f000f000f000f0000000000000000003333333333333333000f000f000f000f00ff00ff00ff00ff0000ffff0000ffff0000ff000000ff00ffffffffffff0000aaaaaaaaaaaa000000000000000000000505050505050505cfcfcccccfcfcccccfcfcccccfcfccccffffffffffffccccffffffffffffcccc
  | 3, 11 => 0xee00ee00ee00ee00aa00aa00aa00aa00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00aa00aa0000000000eaea0000eaea0000eaea0000eaea0000ffffffffccccccccffffffffcccc0000feccfeccfeccfeccfeccfeccfeccfeccaaffaaff00000000aaffaaff00000000fffffffffffffffffcfcfcfcfcfcfcfc
  | 3, 12 => 0xc0c0c0c000000000c0c0c0c0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffffffffffffffffffff00ffffff00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeffff00ffffff00ff00ff00ff00ff00ff333333333333333333003300330033000000000000000000aa00aa00aa00aa0000000f0f0000ffff00000f0f0000ffff
  | 3, 13 => 0x1111111111111111555555555555555500fa00fa00fa00fa00fa00fa00fa00faffffffffccccccccffffffffc0c0c0c0ffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffffffff000fffff000fffff000fffff000
  | 3, 14 => 0xfffffffff0f0f0f0ffffffff00000000555555555555000055555555555500000a0a00000a0a00000a0a00000a0a0000ccccccccccccccccffffffffcccccccc00000f0f00000f0f00000f0f00000f0ff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000ff000000
  | 3, 15 => 0x33003333333333003300333333333300003333333333330000333333333333ffffffffccc0ccc0ffffffffccc0ccc033333333333333333333000033330000ffffffff00000000ffaaffaa00000000ffffffffff000000ffffffffff000000ff00ff00cc000000ff00ff00cc000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 4, 0 => 0xffffff00ffff0000ffffff00ffff0000ffaaffaaffaaffaafaaafaaafaaafaaaffffffff00ff00ff00ff00ff00ff00fffaf0faf0faf0faf0aa00aa00aa00aa00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f500003333000033333333333333333333ffffffffccccc0c0ffffffffccccc0c0ffffffff00000000ffffffff00ff00ff
  | 4, 1 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffffffff0505050505050505ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffffffaaaaaaaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaffffffffffffffff0a0a0a0a0a0a0a0aff0fff0fff0fff0fff00ff00ff00ff00
  | 4, 2 => 0xff00fc00ff00fc00ff00fc00ff00fc00fff0fff0fff0fff0f0f0f0f0f0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaafac8fac8fac8fac8fac8fac8fac8fac8aaafaaafaaafaaafaaafaaafaaafaaaf00000000ffffffff00000000ff00ff00cfcccfcccfcccfcccfcccfcccfcccfccaaffaaaaaaffaaaaaaffaaaaaaffaaaa
  | 4, 3 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a05050505050505055555555555555555ffffffffffffffffffccffccffccffcc000000000f0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00c8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0eecceecceecceeccaa00aa00aa00aa00aaaaaaaaaaaaaaaafafafafafafafafa
  | 4, 4 => 0xff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa003300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0caaaaffffaaaaffffaaaaaaaaaaaaaaaaff00ff00ffffffffff00ff00ff00ff0000000f0f00000f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0aaaaaaaaa0a0a0a0
  | 4, 5 => 0xfa00fa00fa00fa00aa00aa00aa00aa00ffffffffffffffffffffffffff00ff00cccccccccfcfcfcfcccccccccfcfcfcfffffffffffffffff5555000055550000000000000000000055ff55ff55ff55ffaaaafafaaaaafafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaa88aa88aa88aa88ffffffffffffffffffffffffcccccccc
  | 4, 6 => 0xffffffffffffffffffff00000000000055445544554455445544554455445544aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000fffffffffffffffffffafafafaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaccffccffccccccccccffccffccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0
  | 4, 7 => 0xfafafafafa00fa00fafafafafa00fa00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffaaff00ffaaff00aaaa0000aaaa0000ffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcf00ff00ff00ff00ff0000000000000000aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
  | 4, 8 => 0xf000f000f000f000f000f000f000ff5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0ffffffffffffffffeeeeeeeeeeeeeeeefff0fff0ffc0ffc0fff0fff0ffc0ffc0aa00aa00ff00ff00aa00aa00ff00ff00003300330033003300ff00ff00ff00ffaaaaaaaa80808080aaaaaaaa80808080ffffffffffffffffff00f000ff00f000
  | 4, 9 => 0xaa80aa80aa80aa80aa80aa80aa80aa80aaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555ffffffffccccccccf0f0f0f0c0c0c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
  | 4, 10 => 0xff000000ff00ff00ff00ff00ffffffffffffffffff5500550055005500ffffff00ffffff00aaaaaa00aaaaaa00ff00ff00ff00aa00ff00ff00ff00aa0055555555555555555555555500000000ffff00ffffff0000ffff00ffffff0000fafafa00fafafa00fafafa00fafafa00ffffaaaaffffaaaaffffaaaaffffaaaa
  | 4, 11 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ffccffccffccffccaa88aa88aa88aa88ffff0000c0c00000ffff0000c0c00000fffffffffcfcfcfcfffffffffcfcfcfcfafac8c8fafac8c8fafac8c8fafac8c8f0fff0fff0f0f0f0f0fff0fff0f0f0f0cfcfcfcfcfcfcfcfccccccccccccccccaabbaabbaabbaabbaabbaabbaabbaabb
  | 4, 12 => 0xccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050ffffffffcc00cc00ffffffffcc00cc00ff00ff00ff00ff00ff00ff00ff000000ffffffff00ff0000ffffffff00ff000000ff00ff00ff000000ff00ff00ff0000
  | 4, 13 => 0xffff0000ffffff00ff00f0000000ff00ff00f0000000fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555fffff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffffffaaaaffffaaaa
  | 4, 14 => 0xffffffff30303030ffffffff3030303033303330333033303330333033303330000000000000ffff000000000000ffffaa00aa00a000a000aa00aa00a000a000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0fff0fff0fff0ff00ff00ff00ff00fffffafffafffafffafffafffafffafffa00000000333333333333333333333333
  | 4, 15 => 0x550055005500550000ff00ff00ff00ff55ff55ff55ff55ffcccfcccfcccfcccfcccfcccfcccfcccfaaff0000aaff0000aaff0000aaff0000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000cccccccccccccccccccccc00cccccc00
  | 5, 0 => 0x55555555555555555555000055550000aaaa8080aaaa8080aaaa8080aaaa808055555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030fffffffffffffffffafaaaaafafaaaaaff00ff00ff0fff0fff00ff00ff0fff0f
  | 5, 1 => 0xffffffccffffffccffffffccffffffccffffffffffffffffcccccccc00000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ccccffffccccccccccccffffccccccccf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f00f0f0f0f000000000f0f0f0f00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 5, 2 => 0xffff0000ffff0000ff00ff00ff00ff00ff00ff0000000000ffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000ffccffccff00ff00ffccffccff00ff00
  | 5, 3 => 0xfffffffffffffffffffffffff0f0f0f00000f0f00000f0f00000f0f00000f0f0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000
  | 5, 4 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f000000000000000000000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffaaaaffffffffffffaaaaffffffffffffffffff00ff0000000000
  | 5, 5 => 0xfffffffffffffffff0f00000f0f0000000550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaa0000000000000000cccccccccccccccc0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc000033333333000000003333333300000000ffffffffff00ff00ffffffff00000000
  | 5, 6 => 0xf0f0f0f000000000f0f0f0f00000ffff0000ffff0000000000000000ffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000cccc
  | 5, 7 => 0xff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff0011111111111111111111111111111111ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00
  | 5, 8 => 0xffffffffcccc0000ffffffffcccc000033333333333333330000000000000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00
  | 5, 9 => 0xfffff0f0fffff0f0ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1c0601404400c02004004
  | 5, 0, 0 => 0x4007078080014070580806400501c0a0201d0014100281c0200050400706c1a00140703c08064005040070600800141001c0f05c005040160200e0014070541404c0050481001c0103141001c110200050400f0200e0014070280d03000500c020280b00140702809020005
  | 5, 0, 1 => 0x40070b40c00141001c2c030005040070ac0c00141001c080a8005040070a42800141001c2702000501c010301900141001c2602000501c230940400141001c25090005040200501300142308821010005054200681300141001c1f0200050400703c080014100040c038005
  | 5, 0, 2 => 0x1c150683a00142308808010005040070943900140708c38010005040070dc0c00141001c01030005040070203600141001c350200050081001c01001407028340cc005040070c81a00141001c31020005040220940400141001c250c0005040070bc0800141001c2e020005
  | 5, 0, 3 => 0x8071140501141001c44030005028080740e001403040010300050481001c1602140701843010005040071080c00141001c28104005040071000800141001c010200050481001c0f02141001c010fc005040070f80c0014100283d020005040070043c00141001c0c0ec005
  | 6, 0, 0 => 0x1001c451440800180004007028081400060001001c0f0684f00180000c100041a04c0060001001c4e0a01300180004007114081340060001001c010684c001800040070680c0a80060001001c1a12c04001800040070284a0200060001001c1a1242a0018000481001c480681360000a0701a04c1900180001c2311c1404c00600002028430100e0018000481001c46020046
  | 6, 0, 1 => 0x1001c130c05c0018000481001c0a11c0860005b1681a04c040018000400a020300380060000201c0a10c4d00180004007028590680060001001c4509404001800040070281a0cc006000120400702808161800040070601a15c0060005401c2305004001800008071581a010006000230881a010550018000400703c1a0e8006000540400714c280018000400703c1a148006
  | 6, 0, 2 => 0x1a04c601941900180000c07028081900060001001c5d020040018000400718c1a04c0060001003c1a04c0e0018000400703c1a18800600010028080100e0018000406101c0f0680060000708c14010550018000281a18055064006000100281c068570018000400703c1a17c0060001001c5e0303000180004007174080c00060001001c44068130018000402204c04170006
  | 6, 0, 3 => 0x1001c0f0200400180001c6d0681301000600054040070041a001800040071b01a04c0060001001c6b0681300180008c22068131900060001001c0a14c080018001a807028690100060001001c5d020680018000400711417010006000070781a04c19001800040070206419400600012040070280b031800048540400703c1a60001001c0a19c330018000405606813198006
  | 6, 0, 4 => 0x1001c0a020770018000481001c080106560001008847050130018001501001c40068006000120400703c1a15580004007174081bc0060001001c760107500180004007050131d00060000711408010190018001cc071c81a04c006000100881404c5800180004007028081c40060001001c0a1c0080018000400a0206f0380060001001c280306e0018000400702808134006
  | 6, 0, 5 => 0x1001c7f068130018001501008814010006000540400705030001800040070281a1f80060001001c400685500180004007020041f40060001001c7c020040018000400703c1a1ec0060001001c7a0681300180004007028081e4006000101d81a0100e00180004007028780300060000708c1404c64001800040450701a04c0060001208c2206813011800040070041a154006
  | 6, 0, 6 => 0x1001c89220130018000400721c1a010866000100881401055001800040070503015400600012040070280819180001c4508c08010006000102140703c0c001800040071d81a134006000100281a210830018000480708c1404c046000072084304c040018000480a068131801960001001c2704c750018000481001c530a0136000070280906881001800040071741a200006
  | 6, 0, 7 => 0x1001c0a0040c00180004007028280cc0060001001c0a1608d001800040070288c0680060001001c8b0303000180000c5b03c1a04c0060000703c1a04c1900180004028030300380060001001c08228650018001500a0681d0380060001001c131d42a00180004007058080100060001001c18068130018000400704c391700060001009c1a04c0e001800040070281a104006
  | 6, 0, 8 => 0x1001c0826065001800040220501319000600023068130109700180001c230688f01000600012040070041a04d800040072580f0680060001001c95020040018000400a068130109460001024c1a04c0400180008c220680c010006000102489106813001800040071749001000600010068130a80e00180008c220688f0100060000708c1a23c300018000400702808238006
  | 6, 0, 9 => 0x708c0f0681300180001c76068040640060001001c4a0686500180001c0a08c080100060001001c0a26c1a001800040072681a04c0060001001c0a0209900180008c22068132600060000708c140300400180300807028080100070000201c4510c0400180001c1e0541a04c00600012040071001a04d8000281a030600640060001001c0f0685700180001c230508f010006
  | 6, 0, 10 => 0x1001c0f298130018001501001c140e4006000100681318065001800048100881404c0460001204007050130c1800040a501c0f04c0060001001c0a020a400180004007028a3030006000072881404c0400180001c230688f284006000100281a18055001800040072801404c006000071d81a27c0400180001c232781404c0060001001c0a0689d0018000481001c9c068136
  | 6, 0, 11 => 0x1001c0a2b404001800040072b008010006000120400703c1a03180001c0a2ac130100060001001caa0a0040018000481001c0f068496000a90400703c1a001800040070108d194006000100281a2a00c001800040070781a04c006000100280829c0e00180004045088080100060001001c450203000180001c23050132600060001001c450e004001800040071d825010006
  | 6, 0, 12 => 0x1001c4006849001800040071001a23c0060001001cae0200400180001c7608c1a01000600010028470200e001800040071d81a0900060001001c5d0205800180001c28030300640060001001c010680c00180004007050391540060001001c45020040018000400a020580380060001001c1806881001800040070781404c0060000709c1a04c19001800040070280b204006
  | 6, 0, 13 => 0x1001c0a26c080018000481001c0a1281a60001001c0a1908d00180001c0a0246704cb460000708c1a23c39001800008072cc280100060001001c0a020b2001800040b102808010006000540400703c75001800040070781a04cb060001001c0a068af0018000400a0701a2040060001001c5d11c0800180001c1a04c2a064006000120400702808261800040071001a030006
  | 6, 0, 14 => 0x100881403004001800040070500c0c00060001001c0a020b700180004007028082d80060001001c0a22008001800040220508f0100060001001c1423c300018000400715808010006000100280b0300e0018001501003c1a0380060001001cb504c040018000400711c0f0200060000703c150681300180001c0a0241a1540060001001c45020042c180004007114081bc006
  | 6, 0, 15 => 0x1005013010970018001a80702808010006000230881301075001800040070181a010006000120400702804235800040222781404c006000100880f0681300180004007028bc0200060000708c1a010bb0018000400703c1a2e80060001001c1a0cc650018000400a08808010006000070241a04c65001800048100281a04c606000072e41a23c04001800040072e01a04c006
  | 6, 1, 0 => 0x1001c4502039001800040071181a04c6e60000a04c601d4190018000481001c1404c3960001001c0f0501300180001c230a00c0100060001204007028bf011800040220501326000600010020041940e001800040072f81a04c0060001001c0f0681300180000807028bd0680060006a01c0f068130018001501001c110680060001003c1a1540e0018000001001c0f020005
  | 6, 1, 1 => 0x1001c1804cc8001800040c731808010006000101d82206804001800040071d81a0c0006000230881a04c4d00180008c1404c040380060001001c5102065001800008070281a3140060000708c1a3100400180004007068131b8c360000201c0a0d004001800040070204d1940060001014c2804c0e001800040073081a04c0060001001cc1068040018000881a04c04300006
  | 6, 1, 2 => 0x120400703c131d580004007050131b80060001001c0a33408001800040071d81a0100060001001c27068cc00180001c1404c0430000600c0232c0a06804001c00040071740819000600012040070281a0cd80004807028090681360000708c14310040018000400a0680c18000600010028081900e00180004007028083280060001001c1a010c900180001c0a11c08064006
  | 6, 1, 3 => 0x120400f0681303980001c2311c1a23c0060001001c5d344040018000400702808340006000120400a020040398000400a068cf010006000070280b030190018001500703c1a0640060001001c0104c75001800040071d8140100060000708c1404c4d0018000001001c160200050001001cce0681300180001c230688f16000600054040070601a0018000081001c280c0006
  | 6, 1, 4 => 0x1001c0a020d40018000400709c1a04c0060000334c0a068040018000400705c04194006000100041a04c0e00180004007028080e40060001001c1806855001800040071d81a1bc0060001001c0a2608d00180004007100131d4006000540400a0701a001800040070500c0e40060001001c0a020d20018000481001c5d0200460001001c1423c39001800040070606704cb46
  | 6, 1, 5 => 0x1001c1a04c2a00180001c0a0241a1240060001001c0a368040018000400702808364006000100281c06855001800040071741a010d860001204007028510218000400703c1a35c006000101001a04c0e0018000481001c0a0204d60000702004194190018000400a0706704cb4600010088280300400180004007028d60200060001001c08010d500180001c0f06855064006
  | 6, 1, 6 => 0xe10281a04c0400180004007028082000060001001c0a3800800180001c530a0130640060001001c0a020df001800040070681337800600010050130c00e001800040071d8080100060001001c450205800180001c090601a04c006000100701a04c65001800040073741319400600c103700a02004001c0001c0a0241a0300060001001cdb020040018000400721c08010006
  | 6, 1, 7 => 0x103a00a0680439d80001c0a0246703000600054040070781a001800028090701a04c006000230881a04ce60018000401e0801a04c0060001003c1a0300e001800040071d81a0e40060001001ce5068040018000400f068490380060001001ce403c1a00180004007028e30200060001001c4511c0800180004022050c40100060001001c14310300018000400a38813010006
  | 6, 1, 8 => 0x103c0ef04c0400180004807028080101960001001c1a04cee0018000400a020980380060001001c53050130018000481001c180681360001001c4602004001800040071140b0300060001001c0a068ed00180004007028083b00060001001c0a1287500180004007028083ac006000ea0881a04c04001800040073a4133500060001204007028170118000402205013134006
  | 6, 1, 9 => 0x2040070280b00180004007020043d0006000120400a0701a04d800040071744a068006000070041a04c19001800040070200430c0060001001cf302004001800040070281a3c8006000100284a0680e0018000400a04c601d40060001001c0a068f100180004007174082600060001001c0a020a700180001c230688f1900060001201c0f06813065800040070781a154006
  | 6, 1, 10 => 0x1001c2c0681300180004007174042340060001001c0a020f90018000080710c041940060001001c2b06813001800040070a00c3500060001001c0a068f80018000400703cf704c0060001001c0f04cc80018000400a0108d0380060001001c4a03c1a001800040070a00c0e40060001201c230688f01180001c40068130640060001001c0f068f600180004007050133d4006
  | 6, 1, 11 => 0x703c1a12419001800040070284d2340060001001c180680c0018000401404c390380060001001c1806849001800040070280b0300060001001c0f068fd0018001501001c0f068006000450681318019001800040070d41a04c0060001003c20068130018000881404c0406400600007050130c01900180004085028fc030006000103ec1404c04001800040073e8a604c006
  | 6, 1, 12 => 0x1001c0a3740c00180001c231001a04c006000100281c068490018000481001c1e0681360001001c0a0680440180008c22068130c00060001001c0a0cc7500180001c0a024131d40060001001c760685800180004007068133fc0060001001c080c06500180004007050c40e40060001001cfe0681300180001c0f0680c06400600000040070040c0014000400711408190006
  | 6, 1, 13 => 0x1001c1a04c04415800040070a0134100060001001cce3dc130018000400a068330380060001001c1819c0c001800040071001a40c006000230881a04c040018000481001c450200460000a0241a04c0e001800040220501339800600010070180681300180004007020041940060001001c7611c1a001800040070781a04d0260001001c1a04d010018000400a0701a030006
  | 6, 1, 14 => 0x708c1a23c980018000405d02004038006000230881a04ca100180001c23050130100060001001c0a02c3c00180001c0903c1a04c0060001001c081bc650018000400a070670300060010804007004130018000480201c0a10c0460001001c5d41c0400180001c0f06819418006000230881404c0400180001c23050130c00060001003c131d40e00180001c0a1281a064006
  | 6, 1, 15 => 0x540400709c1a001800040070280b0fc0060001001c0104c0c001800040070781a03000600010028081340e001800040070781a1240060001204007028080c1800040073e81a04c0060001001d0c03c1a00180001c0a0690b0100060010a08c1a04c04001803008074241a010007000540400703c0800180001c0a0108d0640060001001c0a3f0080018001501001c16068006
  | 6, 2, 0 => 0x1001c0b0040c0018000400a0691019800600054040070682a001800040070290f068006000120400703c1a04d80000c020281a2600060001001c5d144080018000481001c0a02004600007050130e419001800040070280b0200060001001c0a0210e00180004007174081340060000708c1404ca10018000408501c2704c00600010028510200e001800434230881a010006
  | 6, 2, 1 => 0x1204007028081bd800040071001a04c0060000201c0a01404001800040070281a45c0060001001c76068640018000400a06916454006000230881a04c3900180004007028084500060001001c8902004001800040070281301113600007434230500400180004007028084480060001001c450140c011800040070281a4440060001001c2706855001800040221001a04c006
  | 6, 2, 2 => 0x1001c451281a0018001501001c160200060001001c400501300180001c230691d010006000a901c0a2f41a00180004022050130c00060001001d1c0200400180001c2346c130100060001001c1804c7500180004007068550a8006000070281a0cc190018000481001cc20681360011a01c0f068134658000081001c0f0680060001001d18068130018000400711408260006
  | 6, 2, 3 => 0x100892104c0400180004022050130100060001001c0a0a41a00180004018068130380060001001c0a0212000180001c23050130e40060001001c0a0208a0018000400717417010006000100281a1ec66001800040070681347c006000071142308404001800040074601404c0060000702834030640018000400a05c040380060000703c131d4190018004780708c1a010006
  | 6, 2, 4 => 0x7028090685700180004007028171340060000708c8f010750018000400711404234006000030400a02c0c0018000400703c1a23c006000070281a04c0449180001c5d02004064006000104880f0681339d80003c1a04c0e064006000101141a04c600018000400748c08010006000104880a0200439d8000400a070131d400600012040071d81a011800028080100e064006
  | 6, 2, 5 => 0x12040070a00c0c18000401c03c1a04c0060001001c4a0d41a0018000400702808010d86000120400709c1a04d8000281a04d29064006000230688f0100e00180001c0a14408064006000104a01a04c0400180004007144160200060001001c0a03c08001800040070292703000600007028081341900180001c0a10c04498006000104940a0680436180004007068130ec006
  | 6, 2, 6 => 0x708c130105c001800040074bc280100060001204007068130a9800040070292e0680060001001c7c02c130018000481001c0a020d960001001c0a0212d0018000400703c1a4180060000201d0910c040018000412c03c1a04c0060001001c1e068134ad800040070284a068006000070688f010c00018000400703c670300060001001c1e0683a00180004007028084a8006
  | 6, 2, 7 => 0x1001c4702065001800040070280c4cc0060001001c4506833001800040072244703000600007114090681300180008c22068131600060001001c0a0206e0018001501001c350680060001001c081606500180004007029320300060001001c1e04c7500180001c230688f1340060001001c2804d3100180004007050133280060001001c0a0c08d001800040074c008010006
  | 6, 2, 8 => 0x708c1404c5800180004007114210100060001001c0a0580800180004007028081980060001001c0a02136001800040071d81a2600060001001d35068130018000404502004038006000070601a04c19001800040070281a4d00060001001c4206813001800040b10281a010866000101681a04c9800180004022050130e40060002308847068130018000401e06813038006
  | 6, 2, 9 => 0x4007050133500060001001c0a1bc8d0018000400702c0c1940060005408c220680400180004007028084e40060001001c0a4e0040018000400709c1a0300060001001c0a4dc0c0018000400742408010006
  | 7, 0, 0 => 0x1001c1a0c055194007000104f41a04c044f000700054040074ec1a010007000101142206813134007000101141404c04038007000121501001c450680470001001c0a19c040f00070001001c45068c40100070001001c0a068131b8b0700007028470241a04c00700002040070282801000700012040070281a04ceb70001001c0a4e81a04c0070001001c230688f0100070001001c0a0680c350007000540400702808160007
  | 7, 0, 1 => 0x5404007028470200070001001c4703c131d40070000708c1a04c041f40070014201c0a2f41a04c007000120400a068132600e70001001c0a504041d40070001001d400681335000700012040070281a0304d70001001c4504c041d4b070001001c0a02013260007000070680c010650640070001001c1a04d3f194007000540400a01075038007000030400a02c1a04c0070001001c56068134f80070001001c0a02c1a130007
  | 7, 0, 2 => 0x1001c0a1281a04c0070001001c0a0680c36400700010510070281a01000700012040070281a04ca770001001c1a04d431f40070005404007174041d40070001001c4514c1a04c0070001001c0a09c1a04c0070001001c0a04cb61d40070001001c6704c04194b470001001c0a068b21880070081032c070281a0100080001001c0a220131d40070001001c45050c40100070001001cb303c1a04c0070001001c5604c041d4007
  | 7, 0, 3 => 0x1001c0a49c1a04c0070001048807028080100070001001c0a0a00c0c0007000120400706813010c370001001c0a5281a04c0070001001c1a010551940070001001c0a2f41a1540070001001c0a069492600070001001c0a5201a04c007000100282204c041d40070001001d0c028470680070001001c0a06947134007000105180a3f01a04c00700007029450681306400700012040070289004c0470001001c0a24013438007
  | 7, 0, 4 => 0x304089068130100070001001c450688f160007000070281a04d4e0640070001011c0f06813038007000104880703c1a04c0070014d01cb30680c01000700054040070686f1940070001001c0a19c3f01000700000040070281a0cc0060001001c0a0681353000700012040071141a010557000101141a04c04038b070001001c0a0681352c007000070281a260550640070000301c0a2f41a04c0070000001c0a0241a04c006
  | 7, 0, 5 => 0x1001c0a0680c37c0070001001c0a068130a8007000ea01c4506813010007000000400703c131d40060006a01c0a04c041d40070001001c0a068081bc0070001001c450680c1600070001001cbd068131940070001001c0a0694f010007000540405d068040380070001001c0a068812600070001001c4505013134007000100281a04cb6038007000100288806813038007000100280415475038007000101581a04c04038007
  | 7, 0, 6 => 0x15604007028080100070001001c0a5541a04c0070001001c0a3801a0300070001001c45068133d400700012040070682804c3070000304045068132600070005404007028fc0680070001001c0a19c080100070001001c0a068301880070001001c0a3801a1240070000706813260650640070001055153068130100070001001c0a04d521d400700151040070281a2600070001001c0a0681354000700054040070284d1d4007
  | 7, 0, 7 => 0x706804194194180070001001d5b028080100070001001c1a04c045680070001001c450687b010007000070281a030640640070001001c5d068130c00070001001c45069590100070001001c4511c1a0300070001001c4504c755600070001204007028470681370001001c4511c1a1240070001004c041d465038007000070281a04c990640070001001d57068133500070001001c0f19c1a04c0070001001c4511c1a23c007
  | 7, 0, 8 => 0x100295e030040380070001001c89068131600070001001c0a068041880070001001cc603c1a04c0070001001c0a19c13190b47000540400a0684d038007000000400f068130380060001001c4510c0c0100070001001d5b03c1a04c0070001034c070281a0100070001001c0a04d5d1d40070001001d0c0695c0100070001001c0a318080100070001001ce00601a04c007000121501001c0a068307000000400a02004038006
  | 7, 0, 9 => 0x12040070296203004700054040071741a1340070001001c4504c391d40070001001c0a3f01a1540070001001c0a4c81a04c007000100296106813038007000070281a04ca40640070001001c0a134551d400700010580450691601000700002040070281a1600070001001c0a068134100070001001c56068131340070001001c45524041d40070001001c0a030981d40070001001c450681357c007000000400717408010006
  | 7, 0, 10 => 0x70281316075064007000100281a04d5d0380070001001c0a04c6f1d40070001001c8911c1a04c0070001001c0a06967030007000100282206813134007000100281404c040380070001001c0a0680c3ac007000100281a04d660380070001001c0a03004594007000121501001c0a06804700054040070280b0680070001001c0a068493ac0070001001c5d068130100070001001d6404c0458c00700007028a604c04064007
  | 7, 0, 11 => 0x1001c460680c0100070001001c0a3806703000700012040070281a0c05570011a01c0a11c1a04d1970000a0681329c0e0640070001001c13134751940070000204007028470680070001001d5b0a0131900070001001c0a5a404188007000450881a04c04064007000071141a04c30064007000105a01a04c040380070001001c0a068134cc00700010028e00701a04c007000540400702004194007000103ec4506813010007
  | 7, 0, 12 => 0x12040071141a04c6470001001c0a068135b4007000100281a134550380070001001c0f068130011970001031cc604c041d40070000304056068132600070001001c450696c0100070000004007028081340060001001c5d068131a00070001201c0a0680c01019700012040070281a04d3f7000100281a030980380070001001c1a04c8a30c0070001001c0a5ac1a04c0070001001d6a068130100070001001cfc06813194007
  | 7, 0, 13 => 0x1001c0a04c755c40070001001c0a5780c1340070001001c0a0686f1880070001001c1a04c045c000700054040070281a4480070001002813190750380070001001c0a0680c29c0070001001c0a04cca1d4007000070284704c750640070000004007028510200060001001c0a030045bc0070001001d1c11c1a04c0070001001d3b06813190007000101141a04c390380070001001c0a068135b80070001001d0c06804194007
  | 7, 0, 14 => 0x54040072241a01000700010068131346503800700012040070281a0105570001001c0a02c1a1540070001001c0a0690e1540070001001c0a069751540070000316c45068130100070001001c0a068985d0007000071141a04c040640070001001c1a0300430c0070000a068131600e064007001080284304c040380070001001d6103c1a04c00700173150070281a0100070001001c1a04d721940070001204007068130c0657
  | 7, 0, 15 => 0x100881a04c041f40070001001c1a04c301f40070001001c7c068130c0007000071141404c04064007000120400756c2804c0470000a11c1a04c0e06400700054040071141a260007000121501001c0a0686f70001001c0a050131340070001001c0a0687b0c00070001001c5d068131bc0070001001c0a0688f1600070001001c89068135e00070001001c0a068135dc0070001001c0a069590c0007000120400702976068137
  | 7, 1, 0 => 0x1001c0a0683304c0070001001c0a524301d40070001201c0a068132601970001001c1a04d7b1940070005401c0a010750640070001001c460681326000700054040074701a0100070001204007068130106570001204007028bd0681370001001c0b068131940070001001c0a5e81a04c0070001001c1a04d0e194007000104880a11c1a04ce77000071141a04d5d064007000100281a5e4130380070001001c1a04d75194007
  | 7, 1, 1 => 0x1001c45068136000070001001c455141a04c0070010801c0a10c131340070001001c0a5fc080100070001001c0f2441a04c0070001001c0a240132600070001001c0a069141540070001001c8906804154007000120400a04c041d40e70001011422068133980070005404007028081900070001001c0a3dc0c0100070001001c1a04c0430c7d7000105f81a570040380070001001d7d068130100070001001c45068135f0007
  | 7, 1, 2 => 0x71141a04c04064b070001001c4506898154007000540281a0100e06400700003008070281a0100070001001d83068130100070001001c0a04cd21d400700054040070281a4800070001001c0a068136080070001001d81068041540070001001c470601a04c00700054040070281a2280070011a01c0a068041551970001001c1a04c041f40070001001c1a04c9830c0070001001c7c068130100070001201c0a06804065067
  | 7, 1, 3 => 0x1001c0a02004188007000540281a27c040380070001001c0a069881600070001001c1a04d141940070001001c0a04c391d40070001001cb30a00c0100070001001c0a069870c18670000711c0f06813064007000540400748c1a0100070001031c07028080100070004508c22068130100070000711423068130c00070001001c0a068136140070001031cc6068131340070001001d8411c1a04c00700054041220281a010e77
  | 7, 1, 4 => 0x1001c0a04cd41d40070001001c0a068046280070001001c0a19c0c1600070011a01c1a04c041951970001031c0703c1a04c0070000204007068041940070005401c5d068040640070001001c1404c041f4007000070281a04cb60640070001001c4506813624007000100280804c040380070000702888068130640070000316c5606813010007000070280415475064007000071581a04c040640070001001d1c06804154007
  | 7, 1, 5 => 0x1204007028131347570018b040070281a01000700010028470701a04c0070001001c1a04c046340070001001c45068132640070000704c041d4650640070001001c0a02187010007000121501001c0a0200470001001d8c068130100070018b1a8070281a0100070001001c5d020130100070001001d7e0695c1340070000a0881a04c040640070005401c5d0689f0100070005404007028d1010007000000400702817010006
  | 7, 1, 6 => 0x1001c450680c1900070001001c0f0698704c0070001001c0a069201540070001001c0a11c6703000700000040070601a04c0060001001c0a0688a1540070001001c0a068136440070001204007028fc0681370000711423068130100070001001c0a0680c4fc0070001001c0a6401a04c007000100281a524040380070001001c0a0698f0300070001001c0f1c81a04c0070001001c450688f1900070001001c1a638041f4007
  | 7, 1, 7 => 0x1001c1a030301940070005401c0a0684d064007000100281a04cd40380070001001c0a04cd91d40070000001c0f068130640060001001c0a068046480070010801c7c10c130100070001001c1a178130c0007000104b00a11c1a04c0070001001c0a02004000b07000104880a06804154e7700012040074300a0680470001001c450681350c0070001001c8809c1a04c0070000a068041540e0640070000001c0a02004064006
  | 7, 1, 8 => 0x1a04c041940e064007001510400a068040380070001001c0a6501a04c0070001001c0a020131340070000702961068130640070001001c1a04d201940070005401c0a0689f1340070001001c0a069593280070001001c1a04c8a1940070001001c4564c1a0100070000711423050130100070001001c0f06813000b0700054040070280f068007000100281a20404038007000070295e030040640070001001c1a04c041f4b07
  | 7, 1, 9 => 0x1001c456581a04c0070001001c89068131900070001001c4504c581d40070001001c1a124041940070001001c0a2f41a12400700054040070281a010d870001001c1a23c04194007000070281404c04064007000000400a0701a04c0060014d04007028080100070014d01cb304c041d40070001001c0a068580f00070001001d95068133ac007000030400a06813198007000104881a04c04194e77000120400a068131340e7
  | 7, 1, 10 => 0x12040070280b06813700012040070281a04d0e700054040070281a4a800700002040070281a1900070001001c0a0694913400700012040070281a04d7570001001c0a06813660007000101141a04ca70380070001001c0a65c1a04c00700012040071141a23c0470014d0400703c1a04c0070001001c1a030041940070001001c0a04cdf1d40070001001c0a2f41a0300070001001cc60a00c0100070001001c5606813624007
  | 7, 1, 11 => 0x1001c4511c131d4007000105500a06813134007000100280c010750380070001001c0a03c1a154007000071141a04c39064007000071142306813010b07000070281a04c04670007000070281a1345506400700012040071141a0300470001001c0a380131d400700054040070299b0100070001001c0a6681a04c00700054040070281a664007000070281a030980640070001001c0a068135f0007000071142306813284007
  | 7, 1, 12 => 0x151040070281a1340070001001c0a0683f1600070001001c45069470100070001001c0a0699f0300070001001c0a0699e0100070001001c1a0a0131b8007000101141a04c580380070001001c0a020041940070001001c0a0681367400700054040074c01a0100070001001c0a068811340070000702813190750640070014d2cc1a04c040380070000001c230688f010006000121501001c0a068d970001001c0a19c13260b47
  | 7, 1, 13 => 0x54040070281a1b8007000c73181a04c040640070001001c1a04c040a8007000100281a04da60380070001001c0a06813538007001a50400703c1a04c00700010028e0068130380070001001c0a069a404c0070005404007068581940070001001c1a04c0468c0070000a08c22068130100070001001c0f068131940070001001da2068131600070001001da1068130100070001204007029a0068137000070681313465064007
  | 7, 1, 14 => 0x1001c0a04c753ac007001a90400702808010007000120081001c0a0680470001001da811c1a04c0070001001da7068130100070000a068131900e064007000070281a5e4130640070001001c1a620041940070001001c0a068081600070001011447068130380070001001d5b0a01326000700012040070281a04d14700012040072241a04c047000074344508c1a0100070001001c0a0692a154007000104b00a06804154007
  | 7, 1, 15 => 0x1001c0a6ac1a04c007000075f81a570040640070001001c470781a04c0070001001c0a068c50300070001001d9511c1a04c00700012040071141a04c9870001001d7e0280801000700012040070281a364557000540400711c1a1940070001001c1a04c046a80070001001c670300419400700c0201c0a06813010008000102140a3bc131340070005404007114041d400700012040071181a04c5870001001c0a0d00c010007
  | 7, 2, 0 => 0x14d01cb3068131340070001001c0a069af1540070001001dae11c1a04c0070001001c1a04d991940070001002813260750380070001001d7e03c1a04c0070001001c0a04c046b40070001001c0a0304d1d40070001001c1a04c391f40070001001d3b068136b00070001001c1a04d2a194007000104b01a04c041940070001001c0a3f01a1240070001001c4604c041d40070001001d3b068132600070001001c0a0688f190007
  | 7, 2, 1 => 0x1011422068130c00070001001c0a069b3010007000106c80a068131340070001204007068133646570001001c1a160551940070001001c1a5e40c1940070001001c0a14c2804c0070001001c0a068136c40070001204007118470681370001001c0a0681350c0070001001c0a1e01a04c0070001001c0a068136c0007000100281a011740380070001001c1a010654180070001001c0a3f01a0300070001201c0a04c041d4197
  | 7, 2, 2 => 0x12040070281a04c8a70001001c0a069b501000700054040076881a0100070001001c0a6d01a04c0070001001c130107530c00700012040070281a03030700054040070281a19800700054040070281a4d800700c1032c0a0680c0100080005404045068040380070001001c451001a04c0070001001c0a0686e154007000070282305013010007000100281a04ceb0380070001001ce003c1a04c0070001001c0a04ca71d4007
  | 7, 2, 3 => 0x1001c0a0683f4fc0070001001c0a068136dc00700000040070781a04c0060001001db605013010007000120281a04c040381970001001c47068551940070001001c0a528f704c0070001001c0a11c1a1480070001001c45068132d80070001001c452201a04c007000100281a0304d038007000070280804c0406400700012040070281a04d2070001001c451181a04c0470001001c45010551d4007000101181a04c04038007
  | 7, 2, 4 => 0x1001da2068136ec007000540400702808260007000106e81a04c041f4007000121501001c4606804700012040070281a124047000a9040070281a0100070001001d2f0281a010007000100281a2101313400700012040070281a23c0470001011422068130100070001001db904c041f40070001001c0a0a00c1600070001001c1a0103c1940070000711423068130e40070001001c0a6e0130100070001001c1a04c6e194007
  | 7, 2, 5 => 0x1001c0a0684d5d0007000070281a524040640070001001c0a0698819000700012040070281a0300470001001c0a02c1a0300070001001c0a068137000070001001c0a0680c4380070001001c0a0680c6fc0070001001c0a068134c40070001001c0a0680c5d4007000100289004c040380070001001dbe03c1a04c0070001021407028080100070001001d64030041940070001001c1a04dbd194007000100281a04c046f0007
  | 7, 2, 6 => 0x1001dc4068130100070001011422050130100070001001c45050130c00070001001c0a0681370c0070001001c0f068133ac0070001001c0a068661540070001001c0a069361540070001001c1a04c04708007000101141a010550380070001001c0a0687b37c0070001001c0a19c0c190007000000400711408010006000102140703c1a04c007000100281a458047040070001001c4506813010c370001006813010c3038007
  | 7, 2, 7 => 0x1001dae068041540070001001c455841a04c0070015101c0a068040640070001001c0a11c1a17c0070001001c0a2201a3300070001001c455780c010007000070281a20404064007000072e445068130100070001001c45068135480070001001c0a069c61540070005404007028301d400700054040071141a1340070001001c0a06858188007000070281a04cd40640070001001c0a7141a04c00700054040070284a068007
  | 7, 2, 8 => 0x1001c0a11c1a1880070000708c1a04c8f010007000121501001c0a06858700012040071181a0105570001037007028080100070001001c1a22c130c000700000008070284301000600012040070280f0681370001001c5d068131600070001001c1a0fc04194007000100682804c300380070001001c1a04c661940070001001c1a04d361940070001018407028470680070001201c0a068131341970001001c1a04dc7194007
  | 7, 2, 9 => 0x1001c0a240131340070005404007028041d40070001001d25028080100070001001d3a068131940070001001cae068130100070001001dc9068130100070001001c45068135740070001001c0a0680c4500070001001c890680c010007000730400703c1a04c0070001001c45484130100070001001c45050130100070001002847068130380070001001c0a7201a04c00700010028f704c040380070001001c1a04dc6194007
  | 7, 2, 10 => 0x85028ef04c040640070001001c450680c2600070001001c5d11c1a04c00700002468070281a0100070001001c0a0681372c0070001001c0a068137280070001001c1a04c4d30c0070001001c1a020041940070001001c0a0041a04c0070001001c5a06813010007000101142206813010b070001001c45068130c0b0700012040070281a620047000540400a068300380070011a01c0a0680c0111970001001c450688f260007
  | 7, 2, 11 => 0x54040071741a0c00070001001c0a0681373c0070001001c0a738a604c0070001042845068130100070001001c0a069cd1340070001001c0a068501540070005404007028042340070001001c0a068132c80070001001c0a068640f00070001001c450698e0100070001001c0a0c0551d40070001001c450684d1540070001001c56068130c0007000121501001c0a11c1a70001204007028670300470001001c0a04dcc1d4007
  | 7, 2, 12 => 0x12040070281a16055700012040070281a5e40c70001001c0a1001a04c0070001001c0a11c080100070001001c0a06813748007000071141a04c580640070010801c4510c130100070001001c45068131bc0070001001c0a744041d400700012040070281a0110670001001c4504c641d400700012040070281a04d2a7000070280c010750640070001001c0a04d3f1d4007001d0041250281a0100070001001d1c0680c010007
  | 7, 2, 13 => 0x1001c0a068132d8007000100281a0c0550380070000004007028080c00060001001c5606813010007000070281a04da60640070001001c4504c0475c0070001001c0a0680475986700007028e0068130640070001001c4703c1a04c0070001001c1a04c501940070001001c1a04c04754007000101141a04c047500070001001c1a148041940070001001c130c0751940070001001c0a0681374c007000540400a06804038007
  | 7, 2, 14 => 0x1001c450697904c00700002040070281a260007000104880a0680c010e770001001c45068133280070001001c1a04dd91940070001001c0a068ba0100070000711447068130640070000a0680c0100e06400700003150070281a1900070001001c890681326000700054040071741a0100070001001c0a0680c4800070001001c0a0680c2280070001001c89069880100070001001c0a7600c0100070001001cf006813010007
  | 7, 2, 15 => 0x5404007068641940070001001c13010751940070001001c0a2f4131d400700012040070281a0103c70001001c0a1381a04c007000100286704c04038b4700012040070281a04c6e70001001da2068131900070001001c0a5780c0c00070001001c0a0683f190007001d004007028080100070001001c4505013010b0700054040070286f1d4007000120400702847068557000101141a04c64038007000120400706813160657
  | 7, 3, 0 => 0x1001c0a069dc030007000100281a01055038007000540400702853068007000070281a011740640070000004007028080100060001204007114130107570000702813260750640070001001c0a0687b16000700054040071741a1a0007001db040070281a0100070001001c0a069591600070001001dda03c1a04c0070001001c280300419400700010068130c0650380070001001d0d1141a0100070000708c1a05013010007
  | 7, 3, 1 => 0x54040070281a1c4007000540400a0686f0380070001001c0a0681377c0070001001c0a069de15400700054040070281a1340070001001c0a068137740070001001c1a04c581f400700012040071181a04c647000000400703c1a04c0060001001c1a17c041940070001001c7c06813160007000540400703c1a0100070001002822050130100070001001c0a050130c00070001001c0a06808190007000120400711c1a04c657
  | 7, 3, 2 => 0x5401c450689f0100070001001c450681356000700010068130106503800700010028bd068130380070001001c45068047880070001001c1a010651880070001056c2804c0403800700012040071181a04de17000100281a04c047800070005404007028510680070001001c0a524581d40070005401c450680406400700007028041d4194180070001001c5d06804154007000070281a04ceb064007000101840706804194007
  | 7, 3, 3 => 0x12040070281a04c6670001001c1a04dde19400700012040070281a04d3670001001c0a03c1a0300070001204045068130100e70001001c47068131f40070001001c7c11c1a04c0070000a068132600e0640070001001c0a2206704c0070001001c4502013010007000070281a0304d06400700054040071741a1bc0070001001c0a03c1a1240070001001c1a04c0478c0070001011422068130e4007000071181a04c04064007
  | 7, 3, 4 => 0x1001c4546c130100070001001d4003c1a04c0070001001c45068133480070001001c0a5a413010007000070281a04ca70640070001001c0a14c1a1540070001001c0a0688f260007000121501001c1a0106570001001c0a3801a15c0070001001c0a0680449800700012040070281a04dc670001001d4002808010007000104ec1a04c040380070001001c1a1905519400700012040070281a0fc0470001001c0a06813598007
  | 7, 3, 5 => 0x4007028081bc0060001001c0a0698e01000700012040070281a0200470005404007028755600070001001c0a069871618670001001c0a0684d1540070000706813010c30640070001001c45069490100070001001c450691d0100070000708cc6068130100070000711423068131600070001079422068130100070001001c1a04de41940070000a06804038194180070001001c0f06804154007000070289004c04064007
  | 7, 3, 6 => 0x1055045068130100070001001c0a0a00c1900070001001c5306813194007000070281a04dea064007000070281a04c047a51970001021407028470300070001001c0a0680c4a80070001001c0a3f0131d4007000104b00a0680c010007000107a0c606813010007000071141a010550640070005404007029070100070011e040071141a010007000070281a0101979c0070001001c0a068711540070001001c0a79804154007
  | 7, 3, 7 => 0x1001c45050130e400700012040070281a030d970001001c0a068137b0007000100281a04c047500070001001d7e0695c0c00070001001c1a04c4d1940070001001c0a068137ac007000071142311c1a04c0070001001c45068810100070001001d0c028041d40070001001d5b0a0131340070005404007068041f40070001001cbd03c1a04c00700054040071f01a0100070001001c45068133500070001001d8c11c1a04c007
  | 7, 3, 8 => 0x5404007029f20100070001001c0a068137c4007000540400a020040380070001001c7c068134fc007040072cdf00681301000800012040070281a04c507000030400a068981540070001204007068041546570001001c0a068137bc007000070682804c300640070001204007028130c07570001001c0a04c0475c0070001001c1a04c047b800700151040071141a010007001ed040070281a0100070001001c1a04c71194007
  | 7, 3, 9 => 0x1001c0a0680c1b8007000104300a068040380070005404007174080100070001001c0a7381a04c0070001001c456e41301000700000040071d81a010006000127d01001c0a068047000070281a134194180070001001c0a0698826000700010028ef04c047cc0070001001c1a030581940070000316c0a11c1a04c0070001001c0a0686418800700010028131347503800700007028470681306400700002040074241a010007
  | 7, 3, 10 => 0x1001c0a020130c00070001001c7c068041540070001001df9068130100070001001c0a04d751d40070001001c45068137e0007000547dc070281a0100070001001c4523c041d400700010580071741a0100070001001c0a068137d80070001001c5d068131900070001001c1a04cf51940070001001c0a19c0c26000700010214453bc13010007000030401a04c98194007000106e845068130100070001001c0a04c757d4007
  | 7, 3, 11 => 0x1001c0a0695f1540070001001c131d558194007000030400a068132640070001001c45030041d4007000120400702828030047001420400703c1a04c0070001001c4706849194007000120400a068130c00e70001001c0a0680c6f4007000121501001c0a0686470001204007028130107570005401c4508c1a0100070001001c0a02c131d40070001001c1a010551f40070001001c0a04d0e1d4007001fa01cb306813010007
  | 7, 3, 12 => 0x304007028080100070001001c43030041940070001001c450681337c007000106c845068130100070001001c0a068047fc0070001001c0a068047f80070001001c89068131400070001001c1a1ec041940070001001c1a56404194007000070280906813134007001fd040070281a0100070001001c0a068047f0007000077ec0a068131340070001001c470680c1940070001001c45068130e4b070001001d0c1741a010007
  | 7, 3, 13 => 0x1001d4901075194007000030400703c1a04c007000070281a0c05506400700012040070281a010627000101141a23c040380070001001cfc03c1a04c0070001001c1a04d5f1940070005404007028081340070001001c453801a04c0070020001c1a04c041f4007000102cc22068130100070001001c0a0680478800700054040070688a19400700d1a01c0a0680c010008000120406101c0a0680470001001c0a069490c0007
  | 7, 3, 14 => 0x711423068041540070001001d0c0281a1340070001001da111c1a04c007000071141a04c64064007000100881a050130100070001001c1a050130c00070001001c0a0680c1980070001001c0a0680c4d8007000101141a030040380070001001c0a0680480800700054040070285102000700201040070281a010007000120400a068130100e7000100280b06813038007000105801a458041940070001001c5d06804000867
  | 7, 3, 15 => 0x1001c47068130a800700054040070281a2380070001001c0a068138100070001001c0a068980f00070010801c0a2f41a04c0070001001c1a04db130c007000070286704c04064b4700012040071741a04c0470001008c22068130100070001001d090680c0100070001001c0a0680c7180070001001c0a80c1a04c0070001001c0a04d141d40070001001c8904c041d40070001001c0a068810c000700012040070281a190557
  | 7, 4, 0 => 0x1001c1a61c041958670001001c0a8181a04c00700012040070681319065700012040071181a0300470000316c0a068041540070001001c1a04c04814007000070281a010550640070001001c45068045d00070011e040070281a0100070001001c4504c981d40070001001dae0680c010007000000400709c1a04c00600007068130c0650640070011a01c0a04c041d519700151040070281a0c00070000204007028041d4007
  | 7, 4, 1 => 0x20b01c0a0681357c0070001001c1a04e0a1940070001001cb305013010007000102241a04c04038007000070282311c1a04c0070001001c45068133ac0070001001c4504c041700070001001c0a04c758240070001204007028530681370001001e0804c041d40070001001c0a0681335000700054040070294506800700000040070a00c0c00060001001d1c04c041d40070001001c1a228551940070001081cc606813010007
  | 7, 4, 2 => 0x1001c1e03c1a04c007000070281a574550640070001001c0a020131bc0070000316c1a04c041940070011a0281a04c04039197000070681301065064007000020400a068040380070001001c0a0687b1900070015101c0a068041880070001001c450688f1340070001001c0a06959190007000120400703c1a04c0470001001c0a050130e40070001001c1a834048300070000756c2804c040640070001001c1a04c04354007
  | 7, 4, 3 => 0x1001c0a04d201d40070001001da2068132600070001001c0a2202804c0070001001c0a04c8a1d40070001001c0a04c0483c007000074ec1a04c040640070001001c1a04c641f40070001001c7c068131900070001001c0a0683f2600070000004007068130a80060001201c45068130101970001001c0a0680c140007000101141a04c980380070001001c0a030301d40070001001c450680c1340070001001c0a06813838007
  | 7, 4, 4 => 0x1001c0a11ca604c0070001001c0a0681384c007000105180703c1a04c007000071141a04c048480070001001c0a6e4130100070001001c450681329c007000104880a04c041d4e770001001c0a524641d40070001001c0a844041d40070005404007068981940070000a04c041d40e0640070001011422068131600070001001c23050130100070001001c1a04e101940070000708c1a0a01301000700010294070284704c007
  | 7, 4, 5 => 0x100281a0303003800700012040071181a04c9870001200c100281a04c9870001001c1a04e151940070001001c0a068082600070001001c0a068134540070001001c0a0698015400700054040070281a2640070001001c45068131d0007000106e80a068130100070001001cdb0681301000700012040070281a0305870001001c87068130100070001001c45240130100070000706813574650640070001001c0a8501a04c007
  | 7, 4, 6 => 0x1001d450681319400700012040070281a1ec0470001001c0a069891540070001001c760681301000700012040070281a5640470001204007028470680c7000100281a04d200380070000708c1a04d5c010007000100281a04c8a0380070001204007028131d55870001001c89068131340070001001c0a8580c010007000120400702847068497000a904007028470680070001001c4006813010007000101142211c1a04c007
  | 7, 4, 7 => 0x1204007068130107d700012040071f01a04c0470001001c1a260551940070001001c0a068138640070001204007028430300470001001c0a069881400070001001c0a0681320000700054040070281a290007000120400702a180681370001001c0a3801a04c0070001001c0a069871918670001001e170681301000700012040070280801000700007114230681319000700002040070281a1340070001001c1a04d80194007
  | 7, 4, 8 => 0x1204007029490107570001001c0a068991540070001001c4511c1a04c0070000702813134750640070001001cc6050130100070001001c4505013160007000100281a0300403800700012040070281a04d5f70005401c0a020040640070001001c0a0681386c007000100281a124040380070005404007028a6010007000120400703c1a04c0070001001c0a14c1a868007000100281a23c040380070001001c0a068305d0007
  | 7, 4, 9 => 0x54040450881a01000700054040071141a0c00070001001c0a0680c7780070001001c0a06813878007000102480703c1a04c0070005404007028581d40070000702823068041540070001001e1d0688f0100070001001c0f068130010270001001c0a03c131d400700007028fc0681306400700012041600281a45804700108040070a0130c00070001001c1a04d891940070001001c0a068ba3ac007000070284304c04870007
  | 7, 4, 10 => 0x104b00a04c041d40070001001c0a068138800070001001c0a068a41540070000a068131340e0640070001001c1a0306419400700054040072b01a0100070005404007028471d40070000708c1a04c041940070001001c1a04c991940070001001c0a04c7587c0070001201c0a068130c01970001001c0a0a00c2600070001001c4511c1404c0070001001c46068130c00070001001c5d0680c010007000540400a068a7038007
  | 7, 4, 11 => 0x1001c0a174080100070001001c0f068490100070001001c0a14c1a0300070001001c0a240130c000700054040071141a0100070001001c4506813160b070001001c1a04db11940070001001c0a0696704c007000540400a068580380070001001c0a068133ac007000078881a04c040640070001001c0a04c048840070001001c0a29804154007000100280f068130380070001201c4508c1a04c0470001001c0a04d2a1d4007
  | 7, 4, 12 => 0x1011422068041540070001001c4506830154007000071141a23c040640070001001c0a0680c134007000100281a620040380070001001c0a068981880070000708c22068130100070001204007028133647570001001d93068041940070001001c0a160551d40070001001c56068131600070001001c0a1780c0100070001001c0f0680c0100070001001c0a068491340070001001c1a04c3030c0070001001c0a0688f134007
  | 7, 4, 13 => 0x1001c4511c1a04cb07000100281a04e23038007000540400711414010007000540400a11c1a0380070001204007068132286570001002867030040380070001001ca604c04194007000071141a030040640070001001c45068134fc0070001200c5b0281a04c0470001001c1a04ca4194007000100281a29c550380070001001c0a0680c1c40070001201c0a06813010197000070280b0681306400700054040071741a160007
  | 7, 4, 14 => 0x1001c1a570048940070005404007174470680070001001cf3068130100070001001d9606813194007000100281a0100e418007000121501001c0a0689870001001c1316075194007000100281a04d990380070001001c5611c1a04c0070001001c0a04c04890007000070281a04c04848007000100281a04d2a0380070001001c18068131340070001001c5d06813260007000032ccc60681301000700054040072b81a010007
  | 7, 4, 15 => 0x30400a0680c2600070001001c450680415400700012040070680c010657000120400a068133640e7000100281a16055038007000100281a5e40c03800700054040070281a2c800700054040b10281a0100070001001c0a11c1a2e80070000004007028081600060001001c0a04c6e1d40070001201c0a068135741970001001c1a050130e4007000070281a04e26064007000100681329c650380070001001c1a04c0430c007
  | 7, 5, 0 => 0x40070284702000600054040071141a010b07000070281a04c60064007000072241a04c040640070001001c1a04c043d000700054040071141a1bc0070001001c0a5780c1600070001001c0a068043d80070001001c4704c7519400700228040070281a0108670001001c0a068330300070001001c1a04c0489c007000034680a068132600070001001d3006804188007000100282211c1a04c007000104880a0687b010e77
  | 7, 5, 1 => 0x54040071581a010007000100281a04e2a0380070020001c4506813010007000540400711c0f068007000100881a0a013010007000100281c068131340070001001c1a23c041f40070001001c452f41a04c00700012040070281a04d8070001204007029450681370000201c0a068040640070001001c45068138a40070001001c45050041540070001002847068550380070001006813160650380070001001c0a06988134007
  | 7, 5, 2 => 0x1001c0a068138b00070001001caa0281a0100070001001c0a0680c57c0070001001c0a068138ac00700012040070281a2605570001001c0a05013160007000100281a0103c03800700054040070281a2d8007000540400702888068007000071141a04c980640070001001c1a030041f40070001001c0a19c0c1340070001001c7c0680c010007000100281a04c6e0380070006a01c0a11c1a04c0070001001c0a1281a010007
  | 7, 5, 3 => 0x1001c0a068138bc007000071141a010194180070001001c0a0140c0100070022e01c230681301000700012040070281a04d8970001011c1a04c65038007000540400a0881a0100070001001c0a0684d4180070001001c0a04c661d40070001001c0a04d361d40070011a01c0a0681357c0070001011413010750380070001001c0a06a2d010007000074701a04c040640070001001d0c0281701000700010214070288804c007
  | 7, 5, 4 => 0x7114230688f010007000100281a04e3203800700012040070281a04c9970001011422068131900070001001c4506804154b070001001dae04c041d4007000070281a030300640070011a0400703c1a04c0070001001c1a8c4041940070001001c1a04dca1940070001204007068132606571a81001c0a0680c0100080011a04007028080100070005404007010751940070001001c0a04dc61d40070001001c0a3de30010007
  | 7, 5, 5 => 0x12040070281a03064700007114230680c0100070001001c0a2201a1540070001001c0a19c130c0b470001001c0a0687b2600070001001c56068041540070001001c0a0695926000700000040070280b030006000070281a04d200640070001201c0a08c1a04c047000077ec45068130100070001001c4703c1a154007000001501001c0f068006000120400711813010757000541a8070281a010007000070281a04c8a064007
  | 7, 5, 6 => 0x100282206804154007000070281a23c04064007000540401a010650380070001001c1a04c981f40070001001c0a0684d0f0007000100281a04dc60380070001001c7c068132600070001001c0a3801a204007000540400702961068007000106881a04c040380070001001c8206813010007000103181a04c048d00070001001c0a8cc1a04c007001220281a04c04064e77000100281a0fc040380070001001c0a068b6154007
  | 7, 5, 7 => 0x1001c88068131940070005404007028140100070001001c452801a04c0070001001c0415475194007000106b81a04c040380070001001c0a148041d40070001001c0a524981d40070000316c0a0680c0100070001001c4504c4d1d4007000120400702993068047000070281a030040640070001001c0a0698f04c007000070281a04e35064007000540400711408010007000070281a12404064007000100281a04c1d038007
  | 7, 5, 8 => 0x1031cc611c1a04c0070001001d7e0695c1600070001001d0c1141a0100070005404007029690100070001001d5b0a0130c00070001001c47068137b8007000038dc0a068130100070000728845068130100070001204046068130100e70000201c0a2cc1a0100070001001c1a0308a1940070001001c1a04cb61940070001001c453f01a04c007000100281a020040380070001001c0a068138d80070001001c0a04c501d4007
  | 7, 5, 9 => 0x120400a0681329c0e700054040071141a0e40070001001c0a0601a04c0070001001c450501319000700012040450881a04c04700012040071141a04c307000070281a0315d064007000120400702996068137000070280919c1a04c0070001001c0a3a413134007000120400702813160757000000400703c1a1540060006a01c0a068041540070001001c5d06808010007000100881a04c04194007000100281a04e38038007
  | 7, 5, 10 => 0x12040070284704c7570000008c22068130100060001001c0a06a3a0100070006a01c1a04c04194007000070280f068130640070001001c1a04c0430e3970001001c0a069872618670001001c0a0683f134007000071142306813260007000100680415465038007000100281a1480403800700010028130c075038007000000400702004194006000101141a04c4d0380070005404007028641d40070001001d3b068130c0007
  | 7, 5, 11 => 0x1001c4502c1a04c0070001001c450681343800700054040c73181a010007000120400a068131600e70001001c45068135d40070020001c0a06813010007000070281a620040640070001001c0a020131600070001001c0a0680c6000070001001c0a17c041d40070001001c0a0695d1540070001001d5e030041940070001001e3b068130100070001001c1a04c041940070001001c1a04d5219400700054040070684d194007
  | 7, 5, 12 => 0x1001c1404c041940070001001c0a069a40300070001002828030040380070001001c0a068138f40070001001c4506813190b0700108040070280b04c007000540400a0686403800700054040070281a5e4007000100281301075038007000108f045068130100070001001c0a010751880070005401c0a11c1a0640070000702867030040640070001001c0a068081340070001001d61068131940070001018407028041d4007
  | 7, 5, 13 => 0x1001c5d04c041d40070001001c0a0699f04c00700012040071141404c0470001001c0a8fc1a04c007000120400a11c1a04c0e70001001c0a190551d40070001001c0a069491600070001001c56068131900070001001c0a04dde1d40070001001c0a0680c624007000070281a04d990640070001001c0a0223e0100070001001c1a04d5d1940070001001c0a22c0c0100070001001c4506839154007000070281a04d2a064007
  | 7, 5, 14 => 0x7028230688f01000700c0201c0a0680c01000800002040070281a9040070001001ce80281a0100070001001c1a13455194007000000400714c2804c0060001001e40068130100070001201c0a06813364197000121501001c0a0107570001001c1a03098194007000070281a16055064007000070281a5e40c0640070005404007028080c00070001001c0a0686f1540070001001c0f06a3e04c00700054040071741a190007
  | 7, 5, 15 => 0x151040070281a1600070001001c1a04c6f1940070001001e44028080100070001001c4506813450007000070281a04e430640070001031cc6068041540070001001c131907519400700007028230680c0100070001001c1a04c049080070001001c7c0683f0100070001001c0a06881160007000100281a0100e1880070000001c23050130100060001001c0a0680c2640070001001c2205013010007000000281a04c60064006
  | 7, 6, 0 => 0x1001c0f068130a80070001001c5b03c1a04c0070001001c1a92004194007000100281a190550380070001001c2804c0491c0070001001c0a068ca1540070001001c0a14c131d4007000100281a04dde03800700000040070280819000600002040071141a0100070001001c0a9181a04c007000104880a068131980070001001c0a06a4520c0070000702847068550640070000706813160650640070010801c4304c04194007
  | 7, 6, 1 => 0x1001c0a5780c1900070001001c0a04c711d400700054040070281a3400070001001c0a0a00c134007000070281a04e4c0640070001001c0a0681392c0070001001c0a06a4a0100070001001c0a04c4d1d400700012150100281a0100e7000070281a0103c0640070005404007028080100070001001c0a29a490100070001001c0f04c041d4007000101741a04c04038007000070281a04c6e0640070001001c5d06804188007
  | 7, 6, 2 => 0x1001c1a5e4131940070001001c1a04cca1940070001001c0a2980c01000700012040070281a04cb670001204007028880681370000711c1a04c6506400700012040070280415475700012040071581a04c0470001001c0a068139340070001001c0a0680c2900070001001d5b0a0133280070001001c1a0a0130e4007000120400711c0f0681370000711413010750640070001001c0a02c13030007000540400703c1a04c007
  | 7, 6, 3 => 0x1001c0a0680c93c0070001003c1a04c0403800700010114220680c0100070001001c450680c0c00070001001c0a050131900070001001c0a030581d4007000120400a0881a04c04700010184070281a134007000100281a04d6e03800700010028530681303800700010114220688f0100070001001c450688f0c00070001001c1a0a0133500070001001c4506813938007000121501001c5d068047000100681319065038007
  | 7, 6, 4 => 0x1001c0a0680c904007000000481001c0a020046000070281a04c66064007000070281a04d3606400700045068130100e0640070001001c0f068130012b700054040070281a3500070001001c4506813480007000100281a04c710380070001001c4506813228007000100281a04c4d038007000030400a04c981d4007000109400702808010007000120400704c041d46570001001c0a0684d188007000100281a030a7038007
  | 7, 6, 5 => 0x5404007028081bc007000121501001c0a0684d70001001c471001a04c0070001001c0a0681394c0070005401c1a01065064007000000481001c0f068136000109481a04c041940070014d01cb311c1a04c0070001001c5d06813134007000076881a04c04064007000540400706804354007000120400a068041540e7000102140a3f01a04c007000070281a0fc040640070001001c0a9441a04c007000109400703c1a04c007
  | 7, 6, 6 => 0x1001c0a0781a04c0070001001c13010751f4007000101141a04c0425c0070001001c0a069101340070001001c7c04c041d40070001001c0a068135ec0070005401c1a27c041940070001001c1a04d581940070001001c450680c0100070001001e54068130100070001001c0a068d2154007000100281a0305803800700012040070295e0300470001001c0a068136fc0070001001c45068490100070001001c450688f010007
  | 7, 6, 7 => 0x1001c1a04c0495c0070001001c0a0204d0100070001001c0a068139580070001001c5303c1a04c0070001001c0a068391540070001201c46068130101970001001c0a380133200070001001c89068130c000700000040070041a04c0060001001c0a04d5f1d4007000120401a04c041940e70001001c0a0681395400700012040070296106813700054040070280483c007000070281a020040640070001001c0804c04194007
  | 7, 6, 8 => 0x1001c0a1440801000700010028470680c03800700012040070281a04d5d70001001c452781a04c0070001001e5a04c041940070005404085028ef01000700010028131d55803800700012040070281404c047000540400736c1a010007000540400721c1a01000700002040070281a0c00070001002847068490380070001001c0a964041d40070001001c0a390470680070001001c450508f0100070001001c0a06813960007
  | 7, 6, 9 => 0x1002843030040380070001001c1a04c3919400700012040070281a0309870001001c0a96c1a04c0070001001c45028080100070001001c0a068134480070001001c1a524041940070001001c0a6801a04c007000100281a1ec040380070001011422068132600070001001c0a068585d00070001001c0f068131340070001001c0a068d41540070001001c1a04cd2194007000100281a564040380070001001c450500c010007
  | 7, 6, 10 => 0x1001c452781404c00700054040071d81a01000700012040071141a04c397000100281a04d5f0380070001001c89068130100070025c040070280801000700054040071141a1600070001001d7e0695c1900070001001c4503c1a04c00700012040070281a13455700000040071001a04c00600007068041546506400700010068130107d038007000101f01a04c0403800700007028130c075064007000071141a04c4d064007
  | 7, 6, 11 => 0x54040070281a6980070001001c450698801000700012040070281a04c6f700054040070281a2000070005404007028e00680070001001c46068131600070001001c5d068040018670001001c0a068139780070001001c1a2040419400700002040070281a010007000120400702813190757000071142304c041d40070001002949010750380070001001c1a04cd41940070081001e5d0281a010008000105501a04c04194007
  | 7, 6, 12 => 0x1a9040071741a0100070000702813010750640070001001c4703c1a1240070005404007028e30680070001001c450680c010b070005404007114470680070001001c1819c1a04c0070001001c4519c0c0100070001204007068131346570001001c0a02c6704c0070001001e5f04c041940070015104007068041940070001001c450688f010b070001001c0a068d91540070001201c0a0681316019700012420070284304c047
  | 7, 6, 13 => 0x1001c45068044180070001001c0a0680c2d80070001001c1a04c049800070001001c0a2201a0300070001001d7e1741a0100070001001c4611c1a04c0070001001c0a240131600070001001c560680c0100070001001c13228751940070001001c45068134a800700012040c73181a04c0470001001c4703c1a0300070001001c0a04c04594b470000702828030040640070000a068130c00e0640070000316c0a04c041d4007
  | 7, 6, 14 => 0x12040070281a5e413700010028220688f0100070001001c0a0688f0c00070004508c1a04c0403800700012040070281a04cca70001058007028080100070001001e62068130100070026101c1a04c041940070001001c0a020131900070001001c1a04cd91940070001001c1a04c5830c0070001201c0a11c1a04c1970001001c0a0687b1340070001001c45050132600070014d01cb3068041540070001001c0a06959134007
  | 7, 6, 15 => 0x1001c7c06813134007000105800703c1a04c00700010028220680c0100070001001c0a10c0c1340070026301cb30681301000700010214ef04c041940070000004022050130100060000004007050130c00060001001c45068581540070001001c45069790300070001001c0a02004000e770005404007028981d4007000070281a17c040640070001001c0a3806704cb47000100281a61c04039867000120400a068131900e7
  | 7, 7, 0 => 0x105800a069161340070000a068130100e0640070001001c0a5244d1d4007000070281a010191880070001001c0a3801a1540070001001c0a068139980070001001c0c010751940070001001c0a068132280070001001c0f06813000e770001001e650a01301000700012040075f81a5700470001001d7e0695c4380070001001c0a068139900070000702813574750640070001001c1a04c4d1f40070001001c0a068df154007
  | 7, 7, 1 => 0x6a01c0a0680c0100070001001c1a04cdf194007000070281a19055064007000020400702867010007000000400703c1a124006000071141a04c043000070001001c4511c1a154007000070281a27c041880070001001d23068130100070001006813228650380070001001c0a0694919000700054040070281a3ac0070001001c0a06a110100070001001c1a99c04194007000100281c19c1a04c0070001001c470681330c007
  | 7, 7, 2 => 0x1001c1a04da61940070001001ce0068131940070001001c4506813260b070001001c0a11c1a3d800700012150070281a0101970001001c0a04d801d40070001001c459a413010007000109a00a06813198007000540400a068980380070001001c45068040f00070001001c0a0680c5480070001001c45068131b8007000071741a04c040640070001001c0a0200400086700054040071181a010007000000400703c1a030006
  | 7, 7, 3 => 0x7068131906506400700054040071741a26000700002040070281a5e4007000072cc1a04c049b000700054040070281a29c00700151040070281a19000700012040070280804c047000100680c010650380070001001c0a260551d40070001001c0a068139ac00700012150070281a27c04700012040070281a04d5870001001c56068132600070001001c0a068139a80070000a068135740e0640070001001c0a06881190007
  | 7, 7, 4 => 0x1001d84068130100070001001c0a0680c57400700007028530681306400700054040070680430c0070001001c0a069880c00070001001c0a11cf704c0070001001c0a04d891d400700054040073cc1a010007000100281a04c049bce770001001e6e068130100070005404007028900100070001001c18068130100070026d01cb3068130100070001001c0a11c4a0680070001001c451d81a010007000071142306813134007
  | 7, 7, 5 => 0x1001c450688f0e40070001001c0a03c1a04c007000070281a04c710640070001001c1a04c049c80070001001e7103c1a04c00700012040070281a5240470000316c0a068131340070001001c1a01174194007000070281a04c4d0640070001001c0a068049c00070001001c13260751940070001001c0a19c0c0c000700012040070281a04cd270001001c453a4130100070000703c1a04c040640070001001c0a068553ac007
  | 7, 7, 6 => 0x12041540281a04c0470001001e730a0130100070001001c1a04ceb19400700007028e00241a04c007000070282304c041d40070001001c450680c0e40070001201c0a068041541970001001c450683f010007000100281a260550380070001001c0a04c991d40070005404007068043d00070001001c45068131980070001001c45068134d800700012040070281a04c3970000004007028082600060001001c4606804154007
  | 7, 7, 7 => 0x54040070284706800700010214070a0130c00070001001c0a19c0c01000700000040070284a068006000070281a03058064007000100281a04c989d40070001001c0a0681387c00700012040070281a2040470001001c0a068a71540070001001c0a0680c1bc0070001001c0a5780c2600070005404007068280c00070001001c7c068139d000700012040070281a04cd470001001c45068137180070001001c0a030641d4007
  | 7, 7, 8 => 0x1001c0a04ca41d40070001031cc60680c0100070001001e7b068130100070001001c0a19c13160b470027a01c1a04c049e40070001001d53068130100070001001c4506a7801000700277040070281a0100070001001c1a0105530c0070001201c1a04c041941970001001c0a068049d8007000100681326065038007000125441001c0a0680470001001c45068080100070001001c1a0304d194007000020400702808010007
  | 7, 7, 9 => 0x1080400703c1a04c007000100281a03064038007000070281a1ec040640070001001c9004c041940070001001c45068042ec0070001001c0a0680c328007000070281a5640406400700007028470680c0640070001001c0b0041a04c0070000a08c1a04c040380070001001c1a04ca719400700007028131d5580640070001001c0a05013260007000070284706849064007000100281a04c99038007001080400702808010007
  | 7, 7, 10 => 0x1001c0a068139fc007000100281329c750380070001001c45068131400070001001c0a068139f800700007068130107d064007000071f01a04c04064007000101142204c041d40070001001c4504c301d40070001001c0a020040380070001204085028ef04c047000000400a068131800060001001d30068130100070001001c450680504c0470001001c0a06a7d0100070001001c1a04e7c1940070001001c0a068300f0007
  | 7, 7, 11 => 0x12040071141a04c5870001001c0a19d880100070001001c0a068571340070000004007028042340060001001c0aa041a04c0070001001c0a068645d00070001001e80068130100070001001c0a3dc04154007001600281a4580406400700012534072cc1a04c0470000702949010750640070001001c0f0681303800700012040070280c0107570001002993068040380070001001d5b0a0131600070001001c0a0681390c007
  | 7, 7, 12 => 0x1001c47068131940070001001cf704c041940070001001c450a00c010007000101141a04c30038007000070281a7a819418007001d0040071741a0100070001204007028e006813700010029960681303800700054040071141a1900070001001c4504c041d40070001001c0a02c2804c0070001002813160750380070001001c0a5900c0100070001001c0f068130640070001001d3b0681316000700012040070281a04cdf7
  | 7, 7, 13 => 0x54040070683019400700010214893bc130100070001001c0a3801a04d0270001204007114470681370001001c1a04c3058c007000120400a0680c0100e70001001c46068131900070001001c1a04e841940070001001da2068130c0007000030400a3f01a04c0070001001c0a06813a0c007000540400702867010b470001001c0a1d81a0100070000702823068131340070001001c0a0683f0c00070001001c0a06804a08007
  | 7, 7, 14 => 0x1001cb30688f0100070001001c0a0680c3480070001001c0a06813a200070005b0281a04c049d40070001001c0a068080c00070001001d7e0695c26000700010184071141a0100070001001c0a06813a1c0070001001c0a0680ca18007000100284704c750380070001001c46068137840070001001c0a19d790300070001001c0a06813a14007000070281a61c040658670022804007028080100070001201c0a06813190197
  | 7, 7, 15 => 0x1001c0a0693f1540070001001c0aa281a04c0070000706813228650640070001001c0a0680c0e40070001001c1a04c6430c00700012040070281a0117470000004007050130e4006000101141a04c040380070001204007028132607570001001c0a240131900070001001c450680418800700012040071181a04c3070001001c0a03004a240070001001c0a0688f0e40070001001c0a64c1a134007000070284706819418007
  | 7, 8, 0 => 0x1001c1e068130100070001001d95068130100070005404007068041940070001001c45068641540070001001d0906813010007000100281aa2c04038007000540400756c28010007
  | 8, 0, 0 => 0x54040070284706813002000040070286704c0c01000800054040070281a8f8040020000412201c0a068130c000800010214070281a04c4d002000040070284704c041d40080001001c5b028470681300200000c1001c0a068132600080014d01c0a0681301019002000040070281a04c04704008000000481001c4606813011c001501001c0a0681316000800000040070281a02004001c000001001dae06813010007000070281a04d5c01019002000040070681301075194008
  | 8, 0, 1 => 0x1001e8d0281a04c0400200000054040070281a19000700000040070281301075001c0001c0a0681301019001868000100281a04c0403a8c0020004681001c0a068131900080001002847068130100e0020000412201c0a06813010008000000481001c0a06813161c00040070281a04c58154008000070281a04c04194190020000400702867068130c000800000040070680415465001c000001001c0a068520100070000004007028130c075001c000001001c4506813134007
  | 8, 0, 2 => 0x75f80a06813010190020005581001c0a0681301000800000040070281a17c04001c0004007028670681301000800012040070281a030040020000001204007028470681370001001c45068ef04c04002000040070281a8f8041540080001001c0a5781a04c98002000040070281a04e8e0100080001001c0a06813190750020000425001c0a11c1a04c00800000040070282803004001c00000100281a04c300380070014d040070281a04d800020000400756c0a068130c0008
  | 8, 0, 3 => 0x1001c0a11c1a04c4d0020004681001c0a068135d400800012040070281a04d16012000040075000a04c041d40080001001c4703c1a04c040020000400716c0a068041540080001001c450281a04c58002000000100281a04c0403800700010a3c070281a04c040020000400756c0a0681301000800000040070281a01062001c000400706a3e04c041940080014d01c0a2cc1a04c04002000040070281a04c049bc0080001032c070281a0300400200000010184070281a010007
  | 8, 0, 4 => 0x40070681319065001c000400a068130100e000b480001001c5b0681301065002000040071140a11c1a04c0080001031c071141a04c040020000481001c0a068130107580000004854040070281a011c001501001c0a068041540080001001c0a068130121c0020000001001c5d0681301000700000040070281a19055001c0015010940070281a010008000124681001c0a06813012000040070281a04c042d800800c1001c0a06813030040024000001001c0a06813778007
  | 8, 0, 5 => 0x108040070282804c040020000001001c0a068131c400700010940070281a010550020000001001c0a0681313400700010580070281a04c5800200004007a400a0681301000800054040070281a13404002000040071141a61c130100080008501c0a06813010190020000001001c0f068130100070001001c450682804c040020000001001c0a14c1a04c0070001001c0a5901a04c040020001501001c1a04c04194008000105000a068130100e0020000481001c0a06813260008
  | 8, 0, 6 => 0x481001c1a04c04195c000400706813010551940080001001c0a0685204c040020000400756c0a068133280080001001c450681357004002000040070284706813000e7800000040070281a03058001c0097054040070281a01000800010940070681301065002000040070284606813010008000105800702847068130020001501001c450281a0100080001001c0a068130124700200000012040070281a0105570001001c0a5841a04c04002000000071141a04c04064007
  | 8, 0, 7 => 0x40071f01a04c04001c000001001c0a10c0c0100070001031c070281a04c30002000040071140a06804154008000030400702813010750020000001001c0a0687b0100070001001c0a06813010c30020000001001c0a069590100070000004007028470680c001c000001001c0a04c7556000700000040070284706849001c005341001c45068130100080001001c0a0684d01055002000040075000a06813134008001fa040070281a04c04002000000030400a06813260007
  | 8, 0, 8 => 0x7028470681301019002000040071141a04c041940080011a040070281a03004002000040070281a17c1301000800000041600281a45804001c000001001c0a524041d400700012040070281a8f8130120001501001c0a06804000e7800000040070281a04d5f001c00041e801c0a068130100080001001c1a04c4d01065002000040070281a04e92010008000120429101c0a0681301200015010580070281a0100080000004007068130107d001c001501001c0a06813190008
  | 8, 0, 9 => 0x1001e940281a04c040020001501001c0a0680400086800010a4c070281a04c04002000000070281a04c300640070001001c0a06813010620020000426801c0a068130100080001031c070281a04c04002000040079c40a11c1a04c0080001001c0a06a4504c040020001a81001c0a06813010008000030400a068130100e0020000406101c0a068130100080001001c0a0697904c04002000040070281a61c130c0008001a5040071141a04c04002000040070281a0a0130c0008
  | 8, 0, 10 => 0x108040070281a04c58002000040070281a04d5c0c0008000121501001c0a06813012000040075f845068130100080001001c0a068041540039e000040072ccc60681301000800000040070281a61c04619c00040070286706881010008000000481001c0a06813191c000416001c0a068041540080000001c4508c1a04c04001c00040070281a04c641540080001001d570281a04c4d0020000400711422068130100080001001c0a068130c0002c20000481001c5b0281a04c048
  | 8, 0, 11 => 0x10488070281a04cdf00200000054040070281a2600070001204007a5c0a0681301200000c1001c0a068131340080001001c450684304c040020004201001c0a11c1a04c0080011a040070281a04c98002000040070681301065000e7800000040070681322865001c000416001c1a04c041940080014d040070281a04c300020000400702a96068130100080000000c5b0281a04c04001c00a541001c0a068130100080000001c0a0681301019001c00040070281a61c13010008
  | 8, 0, 12 => 0x12040070281301075002000040070281a04c301940080001001c0a06813011f300200001d400281a04c040640080001001c0a06813011650020005341001c0a06813010008000070281a04c04064002d20000481001c0a0681301055800012040070281a5881301200004007028470681303800800000040070680c01065001c00040071140a06813190008000120425001c0a06813012000000070281a04d5d0640070001001c0a06813260750020000400a5781a04c04038008
  | 8, 0, 13 => 0x1001c0a068130116f0020000481001c0a0681313404800000040070281a26055001c000420701c0a068130100080001001e990281a04c040020008b81001c4506813010008001081501001c0a06804002000040070281a04c3000186800000040070294506813001c0004007028e019c1a04c0080001001c0a06813010d400200001c0a0681301019a6000800010214071141a04c04002000040079940a068130100080001001c0a11c1a04c19002000040070281a04c0c160008
  | 8, 0, 14 => 0x29b040070281a04c04002000040070281a01055a6800800003041220281a04c04002000040074ec0a0681301000800000040070681326065001c0082c1001c0a0681313400800012040071140a06813012000048100281a04c0403800800010580070281a04c64002000040075f80a068130c00080001001c0a0681301065002000040070295e0681313400800054040070281a0100e0020004201001c0a068134fc0080001001d5b0282804c04002000040070281a8f80c010008
  | 8, 0, 15 => 0x40070299306804001c004201001c1a04c041940080001001c0a3dc1a04c040020008a054040070281a0100080001031c070281a04cd2002000040070281a0105503800800054040070281a03004002000040075f80a068130100080001001e370281a04c040020000001001c0a0680c190007001a9040070281a04c0400200000007028230681301000700108040070281a010550020000400716c0a0680c01000800000040070281a04c99001c00040070281a04c047a4008
  | 8, 1, 0 => 0x301c0a068130101900200004007068130106503800800010214070281a04c30002000040071144706813010008000030400a3181a04c040020000412201c0a068131600080001001c0a06804154190020000001001c0a298130100070001001c0a068130127500200004810580070281a04c04800000040070281a04ca4001c000429c01c0a068130100080001001c0a068136980400200004007028b311c1a04c0080001001e730281a04c0400200004007028e006813010008
  | 8, 1, 1 => 0x54040070281a04c98002000040070681327c04194008000100281a04c0403a9e00200004007029be068130100080001001c0a19c1a04c5800200000012040070281a03004700010488070284706813002000040070681301065064008000000400a0681329c0e001c00040072cc1a0a0130100080001001e9d0281a04c040020000425001c0a0680c01000800000040450881a04c04001c000001001c45068130c000700000040070299606813001c000001001c0a04c581d4007
  | 8, 1, 2 => 0x1001c450281a23c040020004201001c0a068131900080001001c0aa801a04c04002000040070281a0304d0100080029f040070281a04c04002000040072cc1a04d5c0100080001001c0a11c67068130020000001001c45068130100070001001c1a04c0c01065002000000100281a04c580380070001001d5b0281a04c580020008b81001c0a0681301000800010580070281a04d14002000040070281a04c043ac00800010214070281a04c040020000001001c0a11c131d4007
  | 8, 1, 3 => 0x301c0a2cc1a04c0400200000c1001c0a068136240080001001c0a7c01a04c0400200000012040070281a04c9870001001c0a2cc1a01055002000040070281a04c98154008000001501001c0a01075001c00040071140a0680c0100080001001c0a31847068130020000001001c4505013010007000000400a11c1a04c0e001c000400756c0a11c1a04c0080011a0400702813010750020000400706a0d04c04194008000070295e068130101900200015010488070281a010008
  | 8, 1, 4 => 0x124201001c0a06813012000040070284706813001198000100281a04c041d40e0020000400702889068130100080005404007028c6068040020000001001c4506813010b0700010488070281a01055002000000540400a06804038007000540400756c0a06804002000040072cc1a04c041940080011a0400a068130100e0020000408501c0a19c13010008001561501001c0a06804002000040073181a0a01301000800054040070286706804002000040075004506813010008
  | 8, 1, 5 => 0x1001c0a19c1a010550020000481001c0a068130100e800010488070681301065002000040071140a068132600080001001c0a0680c0100039e000048070281a04c040640080001001c0a06813011d60020000400706813010659e4008000001501001c5d06804001c000001001c0a068132d800700010580070281a030040020000001001c0a2201a04c00700000040070280415475001c00040070281a04c0c19000800000040071581a04c04001c000001001c4703c1a04c007
  | 8, 1, 6 => 0x12040070281a04c9f0120000400719c1a04c041940080001001c0a3181a010550020004681001c0a06813134008000000400a068041540e001c000400756c0a06804154008000000001001c0a02004001800040070281a04d161340080001001c0a06aa204c040020000400755c450681301000800012040070281a04c040660007401001c0a06813010008000000400704c041d465001c00040074700a06813010008002a1040070281a04c04002000000100282206813010007
  | 8, 1, 7 => 0x1001cc606813010650020000416001c0a068132600080001001c0a06813a8c040020000001006813010650380070001001d5b06813010650020000413d01c0a0681301000800000040070296106813001c000481001c0a0681303004800010550070281a04c04002000040070281a04c30000b4800000040070295e03004001c00040070281a04c4d1d4008000001501001c0a0684d001c001501001c0a06808010008000000001001c0f068130018000006a01c0a06813010007
  | 8, 1, 8 => 0x1001c5b02813010750020000001001c0a0684d15400700010488070281a04c64002000042a701c0a0681301000800054040070281a3bc040020000001001c0a0680c260007000100281a04c0403aa6002000040070281a010550011980001001c0a04c041d400a960000001001c0a068135740070001031c070281a04c580020000001001c0a0501301000700003040071141a04c04002000040070281a04c048d00080001001c0a8f8130107500200001c0a0681301019002a48
  | 8, 1, 9 => 0x1204007028b306813012000000070281a04c5806400700002040070281a030040020001501001c0a04c041d4008002a8040070281a04c040020000010801c0a10c130100070001001c1a04c0419400466000040075901a04c041940080001001c0a06813012250020000001001c0a04c641d40070001001c0a06813134660020000400a06a3e04c040380080001001c0a0698704c58002000040070281a0a0131600080001031c0702847068130020000001001c45068130e4007
  | 8, 1, 10 => 0x1001c0a06813aa804002000040070284706813000b0800054040c701c0a06804002000000100281a04c6403800700000040070281a5e413001c000400756c0a068131900080000001c0a11c1a04c19001c00040071155e068130100080001001c0a0681357058002000040070281a01055aa400800000040c73181a04c04001c004201001c0a0680c0100080001001c0a11c1a61c130020000400702867068131900080001001c0a06813160002c20000001001c1a04c4d194007
  | 8, 1, 11 => 0x3040070281a04c30002000040070281a0300406400800054040071741a04c0400200004007068ef04c04194008000000481001c0a04c041d5c000400755c0a068130100080001001c0a06a3e04c4d0020000001001d7e0695c010007000109400702813010750020005341001c0a0681316000800003040071581a04c0400200004810488070281a04c0480001001c0a04c041d6ab002000150100281a04c040380080001001c0a0680c0100e0020001501001c0a06804188008
  | 8, 1, 12 => 0x1031c070281a01055002000ab41001c0a0681301000800054040070281a010002c20004201001c0a06813260008000070281a04c041d4190020000005401c0a0680406400700012040070281a04eac0120000481001c0a19c1a04c04800010214070282804c040020005341001c0a11c1a04c0080011a01c0a06813010190020000400706813010c319400800054040070281a61c040020005081001c0a06813010008000070281a04d16010190020001501001c0a06828010008
  | 8, 1, 13 => 0x1001c4502813010750020001501001c0a068131340080001001d7e0289004c040020001501001c0a0695c0100080001001c0a068131600061a00000c1001c0a068130100080001204007028c606813012000040070281a04c04ab800800000048100281a04c04039c000481001d5b0281a04c048000100281a04c041540e0020000400702813134041d400800000040070280804c04001c000005401c0a0689f0100070001001c0a06813160650020000400716c0a06813134008
  | 8, 1, 14 => 0x40070281a04cd4001c00000105500a068130100070001001c0a06804154002c20000400a068130100eac0008000100281a04c4d0100e002000040070295e068130c00080000001c0a0680415419001c00040075f80a0681316000800000040070281a52404001c006941001c0a11c1a04c0080014d1501001c0a06804002000040070281a61c041540080001001c0a11c1a04c6500200004007029d8068130100080001031c070681301065002000040070281aabc13010008
  | 8, 1, 15 => 0x54040070281a01065002000040076880a06813010008000000481001c0a06813135c00040070281a04c4d1540080000001c1a04c0419419001c00040075f80a11c1a04c008000005441001c0a06804001c0004007028b30680c0100080001001c0a0681303098002000040450281a04c040380080001001c0a06813134830020000425001c0a0681313400800000040070281a20404001c0000c102140a068130100080001001c1a61c1301065002000040070682804c04194008
  | 8, 2, 0 => 0x10518070281a04c04002000000102140a3bc1301000700010488070281a030040020000481001c0a1181a04c04800263040070281a04c040020000400706813570041940080020b040070281a04c040020001501001c0a068040018680001001c0a04c041d40039e000040076b80a068130100080001001c0a3804706813002000042b101c0a068130100080014d040070281a010550020000416001c0a04c041d40080001001e1d1141a04c04002000040070681301065000b08
  | 8, 2, 1 => 0x1001c0a06804154650020000001001c45068131600070001001c450281a04c4d002000041600281a04c0403800800108040070281a0fc040020000481001c0a068ef04c04800054040075f80a06804002000040070281aac81301000800000534072cc1a04c04001c0001c0a06a3e04c040640080001031c070281a04c640020000481001c0a068130c000800010214070281a04c580020000001001c0a030041d40070014d0400706813010650020006a454040070281a010008
  | 8, 2, 2 => 0x1001c0a3181a030040020009b41001c0a0681301000800000040071144706813001c00000100281a030040380070001001d5b0281a03004002000040070281a04c049b00080001001c0a11c1a04ceb0020000416001c0a069870100080001001c0a0698704c64002000040070281a0a01319000800000040070281a04da6001c000001001c0a3801a04c007000102140702847068130020006941001c0a068041540080001001c0a6f8470681300200004007028670680c010008
  | 8, 2, 3 => 0x10580070281a570040020000001001c0a068045d00070001001c0a06813570640020000001001c0a04c981d400700012040c701c0a06813012000040070281aad0130100080001001d7e0281a010550020000400706813010650018680001032c070281a04c040020000412201c0a068132600080005401c0a06813010190020000400706813010650023980001001c0a06813190002c20006941001c1a04c0419400800010acc070281a04c04002000000070281a04c64064007
  | 8, 2, 4 => 0x1001c4506813010750020000481001c0a0682804c048000001501001c4506804001c00040071141a04c041f400800000040070281a04ceb001c00ad41001c0a068130100080014d040070281a04c64002000040075f81a04c041940080001001c0a19c1a04c980020004681001c45068130100080027a040070281a04c04002000040071141a04d16010008000540408501c0a06804002000040070281a04c4d57c0080001001c0a06813228040020000416001c0a06813134008
  | 8, 2, 5 => 0x100281a04c0403800ada0000001001c0a0681329c0070001001c1a10c13010650020005cc1001c0a068130100080001001c0a1741a04c040020004201001c0a04c041d400800000048070281a04c04065c00040078740a06813010008000000400a068132600e001c0001c0a06813010550640080001001d5b0281a04c980020000001001c0a0680c13400700000040071181a04c04001c00940070281a04c0406400800012040070281a61c13012000040070281a03004001198
  | 8, 2, 6 => 0x1001eb80281a04c040020000400702813010750640080001001c0a03c1a04c040020000494d040070281a04c048001080400a068130100e002000040070281a04c64001868000070281a04c4d010190020000001001c450680415400700054040074940a068040020000001001c1a04c0430c0070001001c0a06813190650020000481001c0a06813570048000070281a04c04066b700200004007028130107503800800010214070281a010550020000001001c0a24013010007
  | 8, 2, 7 => 0x12040070281a04c0419600000054040070281a0c00070001001c0a06813664040020000400a068130100e0640080001001c0a06813aec04002000040070281a04c04ae80080011a040070281a04c300020000001001c0a11c1a04c0070000004007028f704c04001c00040070281aa480c01000800054040070284706804002000040075f80a0681319000800000040070682804c30001c00042b901c0a06813010008000071140a06813010190020000408501c1a04c04194008
  | 8, 2, 8 => 0x1001c0a068130107d00200001c0a0681301019000e780001001c0a1f01a04c04002000042bc01c0a068130100080016001c0a06813010190020004681001c0a06813010008000100281a04c0c0100e002000040071141a8f81301000800108040070281a04c4d00200074054040070281a0100080001031c070281a03004002000040070281a5e40c010008000100281a04c9f0100e002000049a5040070281a04c0480001001c0a068130c075002000040070281a04c58000b48
  | 8, 2, 9 => 0x40071141a04c64001c00040070281a04c04af40080001001c0a0681313419002000000070281a030040640070001001c5b1141a04c040020000001001c0a068301540070001001c0a8581a04c040020000408501c0a068131900080001001c0a2cc1301075002000040070281a61c0c01000800012040075f80a06813012000040075f80a068134380080001001c0a068131340e002000040070284706804154008000001501001c0a06804001c00040075000a11c1a04c008
  | 8, 2, 10 => 0x1001c0aafc1a04c0400200001c45028230681301000800010af8070281a04c04002000040070281a04c0c134008000104880702813010750020001501001d400281a0100080001031c070281a04c980020000001001c1a04c3019400700054040070281a010002d20000001001c0a19c13010b4700054040071141a04c04002000040070281a04c9f13400800012040070281a10c13012000040070281a03004000b080001001c47068130106500200004007028472f41a04c008
  | 8, 2, 11 => 0x1001c0a06813228650020000001001c1a04c041940070000004007028bd06813001c000425001c45068130100080001001c0a19c130107500200004810214070281a04c0480001001c0a0698704c980020000001001d5b0a0130100070001001ec00281a04c04002000040070281a0a0132600080001001db61141a04c0400200000054040070281a1bc0070014d040070281a030040020000001001c0a0680415400700108040071f01a04c040020000400a2cc1a04c04038008
  | 8, 2, 12 => 0x1001c0a06813012a600200004007028c604c041d40080001001c0a0685e04c040020000001002813010750380070001001d5b0281301075002000040075000a068041540080001001c0a06813260002c20000001001d3b0681301000700003040070281a04c580020000413d01c1a04c04194008000000481001c4506813011c00040071141a04c04154008000104880a068130100e002000000070281a04c9806400700142040070284706813002000042c101c0a06813010008
  | 8, 2, 13 => 0x14d040070281a04c980020000408501c89068130100080010801c0a0681301019002000040075001a04c041940080001001c450681313404002000042c201c0a068130100080001001c1a04c04194002d200000c1001c0a11c1a04c0080001002867068130100e00200004007028473f01a04c0080001001c0a2cc1a04c4d0020000400706813010654f0008001a5040070281a03004002000040070281a04d5c2600080000001c0a0680406506001c00040070281a03004194008
  | 8, 2, 14 => 0x1001c0a0681326065002000040070281a01055002c68002c5040070281a04c040020000001001c0a3f01a04c007000031501001c0a068040020000001001c0a04c4d1d4007000070281a04c04066c4002000042c301c0a068130100080001001c0a5781a04c580020000005404007028080100070001001c0a04c041d4004660000412201c0a06813134008000070281a04c0403819002000040075f80a0680c0100080001056c0a068130100e0020001501001c0a068130c0008
  | 8, 2, 15 => 0x1001c0a3181a04c4d0020000416001c4506813010008000000400a068131340e001c00040070281a014130100080001001d5b0281a04c4d00200004007a740a0680c010008000070281a04c0c010190020000400a068130100e001198000000481001c0a068130c1c00040070281a04c301540080001001c0a04c041d689002000040070281a04c980018680001001c0a19c1a04c4d0020000001001d0c0281a010007000120400702847068130120001501001c0a06813010008
  | 8, 3, 0 => 0x30400706813010650020001501001c0a068131bc00800054040070295e068040020000001001c450680c01000700012040070281a04c5800200000012040070281a04c04700000040070280b06813001c000001001c450688f01000700010214070281a0300400200000c1001c0a068041540080001001c0a06813134b6002000040075f80a068132600080001001db60281a04c040020000412201c0a0687b01000800010518070284706813002000040070281a04c64000b48
  | 8, 3, 1 => 0x468070281a04c04465c0000002040070281a010007000070281a04c04065060020000408501c0a068132600080001001c450281a04c040020000408501c0a0698801000800000040072241a04c04001c000481001d400281a04c0480001001c0a11c1a04c0040a000040070281a04c710100080001031c0702813010750020000400756c0a06959010008000120400702847068130020000412c01c0a06813010008000101140a0881a04c04002000040071140a068130c0008
  | 8, 3, 2 => 0x1001c0a11c1a03004002000040070281301075000b080001001c0a11c1a12404002000040070281a3bc131340080001001d5e068130106500200000007028130107506400700000040074701a04c04001c00040071140a050130100080001031c0a068130100e00200004007068130106558c00800010580070281a04c3000200004854040070281a0100080001001c0a61c13010750020000001001c45068132600070012201c0a06813010190020009701001c0a06813010008
  | 8, 3, 3 => 0x1001d0c0281a04c040020000000a068130100e0640070000756c0a06813010190020000001001c0a0681348000700000040070281a04c8a001c000416001c0a068130100080001001c0a0688b04c040020004201001c4506813010008000100281a61c130100e0020000400a0682804c0403800800000040070281a03030001c001501001c0a0201301000800003040070281a04c6400200001c0a19c1a04c040640080001001c1a04c041960c002000b1c1001c0a06813010008
  | 8, 3, 4 => 0x40070281a03004001c000426801c0a068131340080001031c070281a04c4d0020000400702856068130100080001001c0a06a4504c4d002000041e501c450681301000800000040070281a12404001c00040070284703c1a04c00800000040070281a23c04001c00040071141a04c040380080001001c450281a04c042c20000481001c0a06804154008000100281a04c04038002c2000000104880a06813010e7700007028c606813010190020005341001c0a04c041d4008
  | 8, 3, 5 => 0x1001c450681303004002000040070281a61c13134008001a5040070281301075002000040070295e068131900080001001c450681323c04002000040a501c0a068130100080001001c0a0682804c4d0020000400702813010751940080001200c1001c0a06813012000040071141a04c9f0100080014d0400a068130100e0020000400702813010755bc00800012040070681301065002000040071141a04c0406400800054040070285d068040020000400a0681357004038008
  | 8, 3, 6 => 0x1a50400a068130100e002000040075f80a04c041d40080011a040070284706813002000040070281a04d5c134008000100281a04c041940e0020000001001c0a069880100070001001c0a06813160750020009e81001c1a04c041940080001001e710281a04c0400200000054040070281a1600070001001c1a04c8a01065002000040075000a0680c01000800000040070280f06813001c00000070281a04c4d0640070011a040070281a04c5800200004007028a606813010008
  | 8, 3, 7 => 0x40070281a5e40c001c00040070281a04c4d35000800012040070281a04c640020000081001c0a06813010008000070281a3bc13010190020000481001c0a5781a04c04800000040070281a01106001c000001001c0a068136640070001001ec80281a04c040020000001001c0a068134a8007000000412c0281a04c04001c005341001c0a06813134008000100281a04c040380061a00000054040070284706800700000040070286703004001c004201001c0a068130c0008
  | 8, 3, 8 => 0x40070681316065001c000400711423068130100080001001c0a06813134650020007dc1001c0a068130100080001001c450681404c04002000b241001c0a06813010008000544681001c0a068040020001501001c0a0691601000800108040070281a04c04002000040070281a04c98000b480001001c450281a04c390020000417e0281a04c0403800800010214070281a04c5000200000012040070281a04cd970001001c452cc1a04c040020000001001c0a06858154007
  | 8, 3, 9 => 0x400711c1a04c65001c000001001c4504c041d4007000c701c0a0681301019002000040070281a04c04b1000800000040070281a0103c001c00040c7028c6068130100080001001c0a06813030300020000412201c4506813010008000102140702813010750020000001001c0a068131b800700010794070281a04c040020000400a0684304c04038008001a5040070281a04c4d002000040070281a01055ae800800054040070281a010750020000001001c0a11c1a154007
  | 8, 3, 10 => 0x1001d5b1141a04c0400200004007028e00681313400800228040070281a04c040020004201001c0a19c130100080001001c0a06813134c800200001c0a0698704c04064008000102140a068130100e002000042cb01c0a06813010008000070281a0a0130101900200000d1a01c0a068130100080001001d7e0281a04c4d00200004007114670681301000800003040070281a030040020004681001c0a068041540080001001d7e0281a570040020000400702aca06813010008
  | 8, 3, 11 => 0x1501001c1a01065001c000001001c0a068137180070001001c0a06a0d04c04002000040070284706a3e04c00800000040076881a04c04001c00040070281a10c13134008000070281a04c04064002c200004007114c60681301000800000040070281a0fc04001c004681001c1a04c0419400800000040070281a04c66001c000001001c0a068134d80070000004045068130100e001c00040070681345804194008
  | 9, 0, 0 => 0x40070281a04d5c010008040070281a04c04000b08000070281a04c04064007040070281a61c13010008040070281a0a013010008040c701c0a06813010008040070281a3bc130100080001001c0a06813134007040070281a04c0400119804007028c606813010008000100281a04c040380070400756c0a068130100080400702867068130100080001001c0a04c041d40070412201c0a0681301000804007028b306813010008
  | 9, 0, 1 => 0x481001c0a06813010008040070295e0681301000800c1001c0a06813010008040075000a06813010008040070281a04c04000b480001001c0a068130100070001001c0a068130c00070400702847068130100080001001c45068130100070408501c0a06813010008040070281a10c13010008040075f80a06813010008040070281a04c040018686941001c0a06813010008040070281a04c041940085341001c0a06813010008
  | 9, 0, 2 => 0x40070281a04c4d01000800012040070281a04c047040070281a04c041540080425001c0a068130100081501001c0a068130100080001001c0a068131900070400716c0a06813010008040070281a8f8130100080001001c1a04c041940070001001c0a06804154007040070281a04c041d400800054040070281a0100074681001c0a06813010008040070281a04d160100080001001c0a11c1a04c0070001001c0a06813160007
  | 9, 0, 3 => 0x40070281a04c0c010008040070281a04c9f010008040070281a04c04064008040070281a04c040380084201001c0a068130100080001001c0a068132600070001001c0a0680c010007040070281a04c04000e780416001c0a06813010008040071140a06813010008
  | 10, 0, 0 => 0x1001c0a06813010007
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
  | 0, 0 => 0xfffff000003fffffc0000000000fc000ffc000000003f0ffffffff03fc0003fc000000000e38ce38c03336e7332b8e6cab8a00000000ffffffffffffffffc0000000000ffffffffffc000f03f3fc00000000000000003fe6003fcffffffff0000000000000000000
  | 0, 1 => 0xff8c000000000e70003fe6003fcffffffff00000fffffc000003ff0000000003ff6003fc0000000000000000003c00003c00000f03f3fc00fc0003ff6003fc3fe6febffffff0000fc000ffc003fff003fc0000000003ff6e73fe8000000000000000003fc0003fc0000f03f3
  | 0, 2 => 0x3c00003c00000f03f3e38c000000000e700038e6003f80000000000000e7000000000000fc00fc0000000000003f00003fc03f003f0e3c38f83c300f8f33f300000000fffffffffffffffffffff80000000000e70003fe0003fc00000000ffffffffffc00000000
  | 0, 3 => 0xffff000000000e700038e6003f8ffffffff00000e70003fe6003fc0000000003336fffffc000000000000000003ff6000003fe6fe8000380038000000e700000e0003f0fc00fc0003fc0003fc3f00fc3ffffffffff00000000003ffffffffffff000000000e70003fe6003fc
  | 0, 4 => 0xfc00000000000e70003f00003fc0000000000000e70000000003f00000000000000000000000003f00380038000000e700000e00038000000000fc000ffc0000000000000000000fc000000003fff000000000000003c00003c00000f03f30000000000000000003fe600000
  | 0, 5 => 0xffffffff00000e700038e6003f800000000000000000038e6003f0ff8c000000000000003fe6003fcffff000000000000003fe6003fcffffffff00000000003fe6003fc0073fffffffff18fffc019ffc030380000003fc0e73fc00e0f03f3fc00000000000000003f00003fc
  | 0, 6 => 0xfc00000000000000003f00003fc1c73fffffffff18fffc719ffc070380000000000e700000e0003f00000000003fc0003fc0000000000000000003f36e73f28000f03f303f003f000000e700000e0003f0e38ce38c00000e700038e6003f8e38c000000000e700038e600388
  | 0, 7 => 0xe3c38f83c30000f03f3ff80000000000e00003fe6003fc0000000003ff60000038e6fa800fffffffffc3ffffc3fffff0fc0c03ffffffffffffffffc019ffc0303f003f000000e000000e0003f0e38ce38c00000e700038e6003880000000003fc0003fc0000003f0
  | 0, 8 => 0xff8cff8c03ff6e73febfe6febff00000000fc000ffc003fff003fcfffffffffc000ffc003fff003fcfc00fc0000000000003fe6003fc0000000003fc0003fc000000000fc00000000000000003fe6003fc0000000003c00e73c00000f03f3ff8cff8c00000e70003fe6003fc
  | 0, 9 => 0x3f00380e3c30f83c200f8f23f3fffffc0003fc0e73fc3fe6fc3ffffffffff03336e7332b8e6cab8a0000000003c30003c000e0f23f303f0fc0fe03c7f803cc0f80cff00380038003ff6e73fe80e0f23f30380038003c30e03c200e0f23f3e38c000000000e70003fe6003fc
  | 0, 10 => 0x3f003f003c30e03c200e0f23f300000000fc000ffc003fff00000fc0ffc0f1c3c707c3cff070cc0c03f003f0ffffffffffc0f8f33f3ff8cfc0003fc0e73fc3fe6fc3ff03f003f0e3c38f83c300f8f33f3e38ce38c03ff6e73feb8e6fabfbe000e000033360033038e6cab8a
  | 0, 11 => 0x3f003f0e3c38f83c300f8f33f3ffff000000000000003f00003fc03f00000fc000ffc0000f8003f003ff03ffffffffffffc0ffffc0300000000fffff0000000000000000000000fc000ffc003fff000000000000003ff6003fc00e0f23f31c731c73fccc918ccd471935475
  | 0, 12 => 0xffffffff03fc0003fc3f00fc3ff00000000033360000038e6ca8000000ffff03fff003ffc000ffc030000000003336e7332800000000ff8c000000000e70003fe6003fcfc0ffc0f00000000003f070cc0c03f003f0ffffff83c300f8f33f30000000003336000003fffffc00
  | 0, 13 => 0x380038003336e733280e0c2382ffffffff00000e700038e6003880000fffffc000ffc000000ffc03ff8c000000000e70003fe6003fcfc00000000000e70003f00003fc00000000ffffffffffc000000000000000003fc0003fc0000f03f30380000000000e700000e000380
  | 0, 14 => 0xe38c038003336e7332b8e6c238a03f003f0fc000ffc0000f8003f003ff03fffc03fffc03c0ff03c00e38ce38c03300e733038e6c838aff8c0000ffffffffffffe6003fc0000000000000e7000000000000ffffe38c03336e7332b8e6cab8ae38c000003fc0e73fc38e6f03fb
  | 0, 15 => 0xff8c000000000e70003fe6003fc03f003f003f36e73f28000f03f30000000003fff003ffc000ffc03fc000000fc000ffc003f00003fc03f003f0e3c380000000f8f3000fc00fc0000000e70003f00003fc00000000033360033038e6cab82fc00fc0003ff6003fc3fe6febff
  | 1, 0 => 0xfffffffffc000ffc0000f8003f003f003f00000000000000000000fc00fc00fffff003fc3ffffffff00000000e3f3e0000038fefb80003f003f003030e030200e0c2382fc00fc00fc000ffc003f00003fc03f003f003c00003c00000f03f303f003f003336e733280e0c2382
  | 1, 1 => 0x3f003f0e0000f800000f8003f0e3fce3fc03336e7332b8e6cab8afffffffffc03fffc03ffff0fc0c03f003f003ff6e73fe80e0f23f3ffffffff00000000003f00003fce38cffff03fffe73fff8e6fff8bfc000000fc000000003fff003fcfc00fc0003ff6e73febf00fc3ff
  | 1, 2 => 0xffffffff03ffffffffc000fffff03f003f0e3c38ff3c300f8f33f300000000fc000000003fff003f00000000000000fffffc000003ff00000000fc000000003fff00000ff8c0000fffffe70003fffffffc0000000000000000003fe600000fc00000003c00003c03f00f03ff
  | 1, 3 => 0xe3c38f83c3000000000ff8cff8c03336e7332bfe6cabfefffffffffc0c918c0d7fff0fc0cfc00000000000e70003fe6003fc0000000003ff6e73fe8000f03f3ff8c000000000e70003fe6003fcffffffff033360000038e6ca80000000000033360000038e6ca800
  | 1, 4 => 0xffffffff03336ffffff8e6cabfffc00fc0003fc0003fc3f00fc3fffc00fc00fffff003fc3f00fc3ffe38ce38c03336e7332b8e6cab8aff80ff8003ff6e03fe3fe6febff00000000fffc0ffffc0000000000000000000000e7000000000000ff8cff8c03fc0e73fc3fe6fc3ff
  | 1, 5 => 0x3f36003c00000f03f3fff00000fc000ffc003ff8003fc0000000003fc0003fc0000f03f3ffff03f0fc000ffc003fff003fc03ff03ff03fc0003fc00ff03c0000000000ffc00fffc00000f03f303800380ffffffffffc0e0f23f30000000003f360000038e6fa800
  | 1, 6 => 0xe38ce38c03336e733280e0c238200000000fccc918ccd471935475fc0003ff0003f00003ff0003ffcfc00fc00000000000000000000000000000fc000ffc00000000000ff8fff8f03336e7332bfe7cef8e00000000fffff0000000f8f3000ffff00000000000000000000000
  | 1, 7 => 0x3fc0003fc0000f03f3ffff000000000e70003f00003fc0000000003ff6e73fe8000000000000000003ff60000038e6fa800fc0ffc0f1ffff07fffff07ffc0f03f303f3ffc39f8fc340f9f37f300000000ffc38fffc30000000000000000000000e70003fe600000
  | 1, 8 => 0xffff0000fffffffc003fffffffc00000000fc000000003fff000000000000003f36e73f28000000000000000000000000000000003f0ffffffff03fff003ffc000ffc030000000000000e70003fe6003fc03f00000fc000ffc0000f8003f0ffffffff03fff003fffffffffff
  | 1, 9 => 0xfc0ffc0fe3c3807c3cc0f8f300cff8c000000000e70003fe6003fc0000000003ff6003fc38e6fabf30000000003c30e03c20000f03f300000000fffff003c03fffffff3e38ce00003300e733038e6c838afc0ffc0f03fff003ffff07ffc0ffc00fc0003300003303800c838a
  | 1, 10 => 0x3800380e3c38e03c200f8f33f3ffffffff03ff6e73feb8e6fabfb000003f003fff003ffc000f3003ffff000000000e700038e60038800000000fffff003c00000f03f3e38c000003336e700038e6cab88fc00000003fc0003fc3f00f03ffffffffff03336e733280e0c2382
  | 1, 11 => 0xe38ce38c033360000038e6ca80000000000fffff18fffc019ffc03fc00fc0003ff6003fc3f00fc3ff00000000fffff003fc3fffffff3e3fc0000fc000ffc0038fe003f80000000003fc0003fc0000f03f30000000003336e7332b8e6cab8a03f003f00000000000000000000
  | 1, 12 => 0x38e60000003f003f0fc000ffc0000f8003f003f003f0e3ffeff3ff80f8f33f3ff80ff8003ff6e73febfe0fe3ff03ff03ff03fc0ffc03ff00fc000fffffffffffff000000000003ffffffffff03ff6e73febfe6febff
  | 1, 13 => 0x3fc0000003f00fc00000730073fffff18fffc019ffc030000000003f36e73f28000f03f31c731c73fc00918c0147190540400730073fc00918c0140190140000000000fffffffc00000000000fc00fc0003300003303f00c83fe03f003f0fffff0000000f8f3000
  | 1, 14 => 0xfc00fc0003fc0003fc3f00fc3fffc0cfc0c003c60703cbf060c80c00000000000000000038e600000fc0fffff03fff003ffff07ffc0fffff0000fc000ffc0000f8003f000000000ffcc918fcd4000f03f300730073ffc0918fc14019f17f3fc00fc00fc000000003fff003fc
  | 1, 15 => 0x3fffffffffff18fffc0ffffc03ffffffff00000e70003f00003fc03800380e3c38f83c300e0f23f30000000003ff6000003fe6fe80000000000fffc0000003ffffc000ff8c000000000e70003fe6003fce38c000003300e733038e6c038afc7ffc7ffc00918c017f1f0dc0c
  | 2, 0 => 0x3fc0003fc3f00fc3f303f003f0000000000000f8f33f3ffff000003fff003ffc000ffc03fffffc0003300e733038e6c838a0380038000000e000000e0003f0ff8cff8c0000000000000000000fffffffffffff18fffc019ffc0303f003f01c3c707c3cff070cc0c
  | 2, 1 => 0x380038003c30e73c200e0f23f3e38c038003030e730238e6c238a03f003f0ffc38fffc300f8f33f303f003f0ffc38fffc300f8f33f3fc0ffc0fe3c38f83c33f070cc0c00000000fffff000003fff0000000000000fc000ffc000000003f0fc00fc00ffffffffffff00fc3ff
  | 2, 2 => 0x380038003f36e73f280e0f23f300000000e3c380000000f8f300003f003f003336e030238e6cab820380038003336e030238e6cab82fc00fc00fc03fffc03c0ff03c0000700070fccc918ccd401831071fc0ffc0f03336e7332bf070cc0c03f003f0e3c38e030200f8f3382
  | 2, 3 => 0xfffffffff18fffc019ffc0303f003f0ffffffffffc0f8003f003f003f0e3c38f83c300f8003f0ffff0000fc000ffc003fff003fcfc00fc0003fc0003fc3f00003fcffffffffffffffffffc00000000000000000000000000000000000ff8cfc0000000e70003fe6003fc
  | 2, 4 => 0xffffffff03ff6003fc3fe6febffffffffff00000000003fff0fc0c00000000fffff0000000f8f30000000000000000000003ffffffff03f00000fc000ffc003fff003f0fffffffffffff000003fffffc00fc00fc0003fc0000003f00fc3fc1c730000fc00018c00071900074
  | 2, 5 => 0x3f00000fffc0ffffc00f8f03f30380038003ff6e03c200e0f23f3e380e38003336e7332b8e0ca38a00000000fffff000003fffffc00ff8c00000000000000000000000ffffffff03336e7332800000000fffffffffccc9fffffc000003ff0000fffffc000003ffffff00003
  | 2, 6 => 0xff8cff8c03ff6003fc3fe6febff00000000fccc900000071935400ff8ce38c00000e70003fe6003fcfc00fc00033f6e733ebf000c00c03ff03fffc009ffc03c01901400fc00000003336000003fe6cabfc007303fffc03f18c03c01903c00fffffc0ffc000ffc003fff0cffc
  | 2, 7 => 0xe000e00003336e7332b800c838a0000000000000e700038e6000000000fffffffff003ffffffffc030000000003fff000000000ffc00fffffc00fc000ffc003fff003fcff8cffff03fffe73ffffe6fffff0380038003336e7332b8e6cab820000000003fc0003fc0000f03f3
  | 2, 8 => 0x3f003f0e3030f830200f8c23f2ff8cff8cfffffe73febffffffffe38ce38c03ff6e7332bfe6feb8a00000000fffff003fc00f8f33f3e38ce38c03fffe73fff8e6fff8bff8cff8cffffffffffffe6febff03f003f0ffc3ffffc3c0f8f33f3ffffe38cff336fff32bfffcabfe
  | 2, 9 => 0x3c00003c00000f03f3ffffe38c03336e7332bfffcabfeffff0000ffffffffffffff003fce3ffe3ff03336e7332b8ffcbf8a03f003f003336e7332800000000ff8cff8c03ff6e73febfe6febff03ff03ffffc3ffffc3c0fff3ff3fc00000003336e7332bf00003fc
  | 2, 10 => 0xffffffffff336fff32bfffcabfee3fce3fcfffffffffff8fefbbfbff8cff8c03ff6e73fe80000000000000000fffff003fc3fffffc0000000000fc000000003fff000000000000000000e7000000000000fc0ffc0fffffffffffff070cc0c1c731c00fccc018ccc071934075
  | 2, 11 => 0x3336e7332800000000fff0fff0e3ff8f83ff3ff8ff3ffffffffff03336e7332bffffffff03f00000e0000f800000f8003f0fffffc00fffc0ffffc3ffffc3ff03f0ffff03fff003ffc000ffc0303f00000e3c00f83c000f8f03f3038c038c00036e700280e602800
  | 2, 12 => 0x3f36003c038e6fabf3ffffe38c03336fff32b8e6cabfe00000000fc03fffc03c0ff03c00fc00ffff03fff003ffff00fffff0000fc0003fc0003fc0000fc0030000000003fc0003fc3f00fc3ffff8ce38c03336e7332bfe6cabfe03f003f0ffffff83c33fffffff3
  | 2, 13 => 0x3ff0000fc000ffc0000ff00000ffff000000000ffc0038e6003fcfc00fc0003336e733280000000003f003f0e3c00f83c000f8f03f30000000003ff6e73febfe6fe800ffff03fffc000ffc03ffff003fcfc0ffc0f03fc0003fc3f07fcffffffffffffc000ffc003fff003fc
  | 2, 14 => 0xfccc918ccd7fffffffffc00fc0003ff6e73febfe6febffe38ce38c03336e7332800000000fc00fc00003c00003c3f000c00c00000000ffffffffffff00fc000e38cffff03336e7332b8e6cab8a038c000000000e700000e60000003ffffff03ffffffffc000ffc03
  | 2, 15 => 0xffffffff03fc0003fc0000f03f3ffff03f0ffc38fffc33ffff33fffffffffffc000ffc003f00003fc1c731c73fc00018c000719000740000ffff03fffe73ffc000ffc03ffffffff03ff6000003fe6fe800e38ce38c03f36e73f2b8e6fabfbe0000000000000000038e600388
  | 3, 0 => 0xffffffffe3c38f83c300f8f33f303f003f0000000000000000000003ff03fffc00918c0140ff03c00ff8c0000fc000ffc003fe6003fcfffffffffc000ffc003fff0000000700070fccc9180c1071935471fffffc0ffc000ffc003fff003fce38c000003336e7332b8e600388
  | 3, 1 => 0xe38c000000000e700038e6003f803f003f0e3ffff83ffc0f8ffff3ffffffff03fff003ffc000ffffffffc0000e0000ff0003ffe003fc03f003f0ffffffffffc0f8f33f3fc00fc001c3c70003c3f070cc0c0000000003336e7332b8e6ca80000000000e3c38003c000f8f33f3
  | 3, 2 => 0xffffffff03ff6e73fe800000000e38ce38c03ff6e73feb8e6cab8affff0073fc009ffc017fff017fcffffff8c03ff6e73febfe6febff03f003f0e3ff8f83ff00f8f33f3fc0ffc0f003c00003c3f000c00c1c001c00fccc918ccd470034075ffffffff03336e7332bfe6cabfe
  | 3, 3 => 0xffffffff03f36e73f2b8e6fabfb03f003f0e3c38fffffc0f8f33ff00001c73fccc918ccd471935475ffffffff00000000003fffffffffc00fc0003fc0003fc0000f03f3fc00fc0003ff6e73febf00fc3ffff8cff8c03336e7332b8e6cab8a1c730000fccc918ccd471900074
  | 3, 4 => 0xfffffffffc000ffc003fff003ffe3fce3fc03336e7332b8e6cab8ae38ce38cfffffffffff8e6cab8ae38c000003c00e73c038e6f03fb0000fc0003fff003fc0000ffc03ffff03f0fc000ffc003fff003fcff8c0000fc000e70003fff003fc0000000003ff6e73febfe6febff
  | 3, 5 => 0xff8fff8f03336e7332b8e6cab8affff0000fc000ffc003fff003fc03ff03fffc03fffc03c0ff03c00e38ce00000000e700038e600388ff8cff8c03ff6000003fe6fe80003ffffff03fff003ffc0ffffc03ffff03f0fffffffffffffff33ffffffff8cfc000ffc003fff003fc
  | 3, 6 => 0xffff000003336e7332800000000fffffffffffc0ffffc3ffffc3ff03ff03ffe3c38fffc3c0f8f33f3fc00fc00fffc9003fc3f19fd7ff0000000003c00003c00000f03f300000000ff336000003fffca800ffffffff03fffe73fff8e6fff8bffff0000000000000038e600000
  | 3, 7 => 0x1c731c73fc0c918c0d471905404fffcfffce3ffeff3ffbffeffbff000000000333600000000000000ffffffff00000fffffc000003ffe38c038000000e700038e60038800000000fffff003ffffffffc03fc00fc0003fff003ffff00ffffffc00fc0f03fc7003fcff00fcfff
  | 3, 8 => 0xe38c0333600332b8e6ca80200000000fccc918ccd400000000ffffffff03ff6e73febf00fc3fffc000000fc000ffc003fff003fc03f003f0033360000038e6ca8000000ffff03fff003ffc000ffc03fc0ffc0f0000007c3cc0000000cfc00fc00033360000038e6ca800
  | 3, 9 => 0x730000fc00018c00001900000ff8cff8c03ff6e73febfe6febff03f003f0e3f3eff3f380f8f33f3e3ffe3ff03336e7332b8e6cab8ae3ffe3ff03336fff33f8e6cab8a0000ffff03fff003fff8e6ffc03fc000000fc000000003f00003fcffffffff03fc0e73fc3fe6fc3ff
  | 3, 10 => 0x3ff03fffc000ffc0000ff00000000000001c3c707c3cff070cc0c000003ff03fff003ffc000ffc03ffffffff00000ffc000000003fc0000000003336e7332b8e6ca80000000000fc00918c0140190140003f003f0ffc3ff83c300fff3ff303f003f0ffffffffffffffffff3
  | 3, 11 => 0xe3fc000000000e700038e600388e38ce38c03336e7332b8e6cab8affff000000000e70000000000000000000003f360000038e6fa80003f003f0ffffffffffc0f8f3000fffc03f0e3c38ff3c33ffef33ff0000000003fffe73ffc00000000ffffffffe3ff8f83ff3ff8ff3ff
  | 3, 12 => 0xf03f3fc0ffc0f03fc0003fc3f00fc3fffffffffffffffffc003fffffffce38ce3fc03f3ee73f3b8e6fbb8b0000ffff03fff003ffc000ffc03fc0ffc0f1c00007c003f070000c0000000000000e700038e600388ffffffff00000ffc03c000003ff
  | 3, 13 => 0x1c031c03fccc918ccd4719354750000ff8c03ff6003fe8000fe80303f003f0ffffffffffc000f03f3fffffffffccc918ccd400000000e38ce38c03336ffffff8e6cabffe3fce3fc03336e7332b8fefbbfb0000000000000000003fffffffffc000000fffff000003fffffffc
  | 3, 14 => 0xfc00fc00ffffffffffc0000000000000000fccc918ccd47193540000000000000360000000e60280003f003f0ffffffffffc0f8f33f303ff03ff00000ffc03c00000000e000e00003fc0003fc3800f83fbe38cffff03336e73fff8e6cab8bfffffffffc000000003fff00000
  | 3, 15 => 0xfc0ffc0f003c70003cff070cc0cfc0ffc0f0000007c3cff070cc0c03f00000ffffffffffc0f8f03f3fc0ffc0f1c3c7000003f070cc0000000000ff336fff3280000000000000000ffffffffffffff0000000000000fc000ffc0000f800000e38ce38c03336e700038e6cab88
  | 4, 0 => 0xfffffffc003fffffc00ffffe38c03336e7332bfe6cabfe0000ffff03fff003ffc000ffc03ff8cfc0000000e700038e600388fc00fc00fffc918ffd7f19fd7fffc0ffc0f1c3c707c3cff070cc0c00000000ffffffffffc0f8f33f300000000ffffffffffc000ffc03
  | 4, 1 => 0x3f003f0fc03fffc03c0f803000fffffffffc00918c0140190140003f0ffffe3ffff83ffc0f8ffff3000003f003c38003c30000f3003fffffffffffffffffff8e6cab8a0000e38c03336e73328000ca802ffffffff00036e700280e602800ffff03fffc000ffc003fff003fc
  | 4, 2 => 0xfff00000fc000f80003fff003fcfffffc0003fc0003fc3f00fc3ffe38ce38c03fffe73fff8e6cab8aff8c038003c30e73c23fe6f23ffe38ce3ff0333fe7333f8e6cbf8affffffff00000000003fff003fc03ff03f0ffc38fffc300fff33f3e38ce38c03fffe7332b8e6fff8a
  | 4, 3 => 0x3ff03ff00036e700280e60280000730073fccc918ccd471935475ffffffffffc38fffc33ffff33ff03ff03ff000000000000ff03c00ffff000003336e7332b8e6003880380000003c00e03c000e0f03f3e3fc03f000000e700038e600388e38ce38c03ff6e73febfe6febff
  | 4, 4 => 0xfc0003fff003ffc000fc003e38ce38c03336e7332bffffff8a0000fc0f003c70003cc0000cc0003ff03f0fc038ffc0300ff03000ffffffff03336e7332b8e6cab8afffffffffc000ffc003fff003fc03ff03fffc03fffc03c0ff03c00fc00fc0003336e7332b800c838a
  | 4, 5 => 0xff8c000000000e700038e600388ffffffffffffffffffffff003fc03ff03ffe3c38f83c300fff3ff3fffffffffccc90000007193540000000000fffff18fffc719ffc77ff8cff8c03336e73feb8e6cabffe38ce38c03030e730238e6c238affffffffffffffffffc0f8f33f3
  | 4, 6 => 0xfffffffffffff000000000000001c730070fcc0818cc1071931075ff8cff8c03336e7332bfe6febff0000ffff00000003ffc00000003ffffffff03ff6e73feb8e6cab8ae38ce38c03336ffffff8e6cab8a03f003f0e3ffff83ffc0f8f33f30000000003c00003c00000f03f3
  | 4, 7 => 0xff8c000003ff6e73febfe6003fce3fce3fce3f3eff3f3b8fefbbfbffff0000033360000038e6ca80000000000ffc38000003ffff3000ffff0000fc000000003fff003fc03f003f0ffc3ffffc3c0fff3ff30000ffff0000000000000000000e3fce3fc03336ff3f3b8e6cabfb
  | 4, 8 => 0x3ff0003f00003c00003c00fc73fc00fffc018ffc3f19fc3ffffffffffe3f3eff3f3b8fefbbfbffff0000fffc0ffffc3ffff03ffffff000000000e70003fff003fc0000fc0f03fff003ffc000ffc030000000003336e73328000c0382fffffffffc000000003fff003fc
  | 4, 9 => 0xe38c000003000e730038e6c038ae38ce38c03336e7332b8e600388ffffffff03336e7332b8e6cabffffffffff03336e7332b8e6cab8a00731c73fccc918ccd40193540103f003f003fc0003fc0000f03f30000000003c00003c00000f03f3000003f003c38003c30000f33f3
  | 4, 10 => 0xffff03fff003ffc000ffc03fffffffffc00018c00071900074ffff000003336e700038e6cab88e38c0000fc000ffc003fff003881c731c73fccc918ccd40000000000000000fffff003ffffffffc00ff8c000003ff6e70003fe6febfce38ce38cfffffe7332bffffff8a
  | 4, 11 => 0xfc00fc0003fff003fc3f00fffffffff03f003030e730238e6c238a00000000fffff000000000f0000fff0fff0fffffffffffff8ff3ff0380038003ff6e03c23fe6febf3fc00fc0003fff003ffff00fc3ff03ff03ffe3c38f83c300f8f33f3e38cff8f033f7e733ef8e6cef8a
  | 4, 12 => 0x3f003f0e3ffff83c300f8ffff3e38ce38c03336e7332bfffffffffc00fc00fffc0ffffc3f00fc3ff1c001c00fccc9000cc07193547503f00000ffffffffffc0f8003f0ffff0000fc000ffc003fff0000000000000ffffffffffc000ffc000000000003fff003ffc000ffc00
  | 4, 13 => 0xfffffc000003ff00000000fc000ffc003f0000000fc000000ffffffffffff00003fc0000ffff00000000000000ffc03fc00fc00033360033038e6cab8a00000000fccc9fffffc719357fffc00fc0003c00003c03f00f03fffffffffffffffe7332bffffff8a
  | 4, 14 => 0xfc00fc00ffffffffffff000c00cfc0ffc001c3c007c3c3f070c00cffffffff00000000000000003ffe000000000000e7000380000388fc00fc00fffc0003fc3ffffc3fffc00ffff03fff003ffc000ffc03ffffff8cffff6ffffebffffebfffc0ffc0f1c3c707c3cff070cc0c
  | 4, 15 => 0xfc00018c000719000740000fffffffff18fffc719ffc7703f003ffe3c3ff83c3c0f8f3ff30000000003fff0000038e6ffc00ffff0000fc000ffc003f00003fc0000ffffffffffffffc000ffc030000000003fff003ffc0000000003f003f0e3c38f800000f8f33f0
  | 5, 0 => 0x1c731c73fccc90000007193540000000000033360030038e6cab821c730000fccc918c00071935474e38cff8c03ff6e73feb8e6feb8be38cffff03336e7332b8e6fff8bfc00fc001c3c707c3cff000c00cffffffff03ff6e7332bfe6feb8affff03fffc000ffc003fff03ffc
  | 5, 1 => 0xffff03f0ffffffffc33ffffffffffffffffe3c38f83c3000000000fffffff0ffff8fffff3fffff3ff0000000000000fffffc0000000003f003f0e3c38fffffc0f8f33f3fc00fc00fffc918ffd7f00fc3ff00000000fc03fffc03c00000000ff8fff8f03336e7f3ef8e6cab8e
  | 5, 2 => 0xfffff000003fffffc00ffff0000fc000ffc0000000000003f003f0ffffffffffc0000000003f003f0ffc38f83c33ffff33f3ffffe38cffffffff32bfffffffeffffffff03c00003c00000f03f300000000ffffffffffc00000000ffff0000ffc38fffc33fff003fc
  | 5, 3 => 0xffffffffffffffffffff00fc3fffc00fc0000000003fc0000003ffffff0000ffc00fffc03ffff03ff03f003f0fffff000003fffffc00fffffc00fffffffffffffffc3ff000000001c3c7000003f070cc00ffffe3fcfff3effff3bffffbbff0000000000000000003fffffc00
  | 5, 4 => 0xfff0fff0ffffff83ff3ffffffffffff000000000ffc000000003fc03ff03ff0000000000000000000ffffffff0000000000000000000ffff0000e0000f800000f8003f0e3fc0000e0000ff00038fe003f8e38ce38cfffffffffffffffff8afffffffffc000ffc00000000000
  | 5, 5 => 0xffffffff03fc0000003f00fc00000001c7300cc9000cd400035401ffffe38cffffffffffffffcabfe00000000e3c38f83c300f8f33f300000000fc03f0000000ff03c00ffffffffe3c380000000f8f3000000000001c3c707c3cc00000000ffff0000ffffffffffc00000000
  | 5, 6 => 0xfc00fc0000000000003f00fc3ffffffffff0000000000000000000ffff0000ffffffffffffffffffcffff03f0e3c38f83c300f8f33f3ffff0000fffff000003fffffc00e3fce38ce3336ff332b8fecabfaffffffffffffff83c33fffffff303f003f000000f83c30000003f3
  | 5, 7 => 0xffff0000fc000000003fff00000ffff0000fffffffc003fff003fc1c031c031c0c100c0c47010440400000000ffffff83c33fffffc00ffffffffe0000f800000f8003f0fc0f00001c00007c003f070000cfffffc00fffffffffc3ffffffffffff0000ffc38ffc003ffff33fc
  | 5, 8 => 0xffffffffffc0f8f3000fc0ffc0f0000000000000000000ffffffffffffffffffffffffc00ffff000000000000003fff003fce3fce3fcfffffff3f3bfffffffb03f00000ffffff80003fffffff0fffffffffffff003fc3ffffffffffff0000fffc0ffffc3fff003fc
  | 5, 9 => 0xfc00fc00fffff000003fffffc0003f00000fc000f80003fff003f0fc00fc00fffffffffffffffffffffff0000fffc0ffc003ffffc3fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49254925fffff420003fffffc90b6dab6daffffffffffdb6af03ffffffffffdbfedbdffff695aff6fe38ce38c27336e7332b8e6cab8adb6fdb6fffffffffffffffffdbcb6dab6daffffffffffdb6af03fffd9400006d5526b5543fee503fcffffffff92aad94aabe495afe43
  | 0, 1 => 0xff9c00006d552ef5543fee503fcb6dab6da00000bdfffc0000036f924a924affffffffffd2420012c2490249043c00283c00928f03f3fd94fd946fff66b7fc3feefebffffff0000fd552ffd543fff503fc924a924affffffffffd2420012cb490b4904bfc0297fc1b28f03ff
  | 0, 2 => 0xb49024904bd40297d41b28f03fff79c00006d552ef5543bee503fc924a924affffffffffd2420012cfc90fc904bfc0297fc3f28fc3ff27f027f0e3c38f83c309f8f33f3000000006d5526b5541b6a501bcff9800006d552ef5543fea503fc924a924affffffffffd2420012c
  | 0, 3 => 0xffff0000fd552ffd543fff503fcfffffffffffffffffffffffffff924a924a27336fffffd0420012c49254925fffff420003fffffc90b798b7986fff6ef7fe9beaf23fffc90fc904bfc0297fc3f28fc3ff6db56db500000000002dbdffed3ffff0000fd552ffd543fff503fc
  | 0, 4 => 0xfe9800006d552ef5543f6a503fcb69800006d552ef5541b6a503fcb490b4904bfc0297fc1b28f03ffa388a38827336e733298e2c238a924a924affffffffffd2420012c49254925fffff420003fffffc90b490b4904bfc0297fc1b28f03ff49254925fffff420003fffffc90
  | 0, 5 => 0xffffffffffffffffffffffffffff59400006d5526b5543bee503fcff9c00006d552ef5543fee503fcffff0000fd552ffd543fff503fcfffffffffffffffffffffffffff0063ffff92aad10aabc011afc03b798b4906ffd2ef7fc1beaf03fffc90000049540295543f28503fc
  | 0, 6 => 0xfc9000006d5526b5543f6a503fc0863ffff92aad10aabc411afc03b79800006d552ef5541bea503fc924a924adbfedbdfffd2000012ca698a69867f36ef3f2996af03fbb7fab7faffffffffffdbfaf33fff79cf79c6fff6ef7febbeefabffe38c000025112e711038e640388
  | 0, 7 => 0x26d026d0e3c38f83c30968f03f3ff9400006d552eb5543fee503fc49254925fffff420003fffffc90db6fdb6fbc3ffd7c3ff6d70fc0c026bffff92aad94aabc011afc0327f027f0e3c38f83c309f8f33f3e38ce38c27336e7332b8e6cab8ab490b4904bfc0297fc1b28f03ff
  | 0, 8 => 0xff9cff9c6fff6ef7febfeefebff000000006d5526b5541b6a501bcffffffffffffffffffffffffffffd94fd946fff66b7fc3feefebff900090004bfc0297fc12000012cfdb50000fd5526b5543fff503fca698249067d12ef3d0196af03fbff9cff9c6fff6ef7febfeefebff
  | 0, 9 => 0x27f02790e3c30f83c209f8f23f3fffffc90fffd2ffffc3ffffc3ffffffffffb7bbff7bbbfcf7effcb2590259063c30683c009e8f23f327f0d80fe1695f8168c9f85cff0b798b7986fff6ef7fe9beaf23ff2790279063c30e83c209e8f23f3e38c00006d552ef5543bee503bc
  | 0, 10 => 0x27f027f0e3c38f83c309f8f33f3db6f0000fd552ffd543fff501bcd80fd80f1c3c707c3cf6070cc0cb7fab7faffffffffffdbfaf33ffff9cfc906ffd2ef7fc3feefc3ffb7fab7faf3ebdfcbebc9f8f33f3f79cf79c6fff6ef7febbeefabffe184e184273366333038e6cab8a
  | 0, 11 => 0x6ff56ff5f3ebdf83c32dfdffff3ffff0000d9540bdd543fbd503fcb7fa0000fd552ffd541bfa503fc036f036fb403fd6803c0d703c0000000000fffff42000124200000db6fdb6fffffffffffffffffdbcb590b5906fff66b7fc1beaf23ff1c731c73d8cc918ccd471935475
  | 0, 12 => 0xffffffffdbfedbdfffffbdfffff49254925b7bbf420003cf7efc800000ffff02aad002abc000afc038208820827336e7332904200108ff9c49046fff6ef5543feefebfc48054805000000000024050cc0027f027f0ffffffa3c31bfaf33f34925492527336420003dffffc90
  | 0, 13 => 0xa388a38827336e733298e2c238affffffffb7bbff7bbbfcf7effcb924a6db5fd552ffd541242afd2fffbd4925fffffef5543fffffffcfeda0000fd552ffd543f6a503fcdb6fdb6ffffffffffff6d7afd2cfc90fc904bfc0297fc3f28fc3ffa388000025112e711018e240388
  | 0, 14 => 0xe38ca38827336e7332b8e6c238ab7fab7faffffffffffdbfaf33ff036f036fb403fd6803c0d703c00e38ce38c27336e7332b8e6cab8affde924affffffffffffee503fc920800006d552ef55412420012cffffe38cb7336f7b32bcf7cabcaf79cb4906ffd2ef7fc3beef03ff
  | 0, 15 => 0xff9c92086fff6ef7febfee503fca7f8a7f8e7f3eff3f399faf33fb000000000000000000000000000feda0000fd552ffd543f6a503fc27f027f0e3c38d028309f8f32d3fe98fe986fff6ef7febf6afc3ffe184e184273366333038e6cab8afdb5fdb5fffff6b7fc3ffffffff
  | 1, 0 => 0xfffffffffffffffffffffffffffb7fab7fa92aad94aabc090a3243fdb5fdb5fffff6b7fc3ffffffff49254925f7fbf420003dffffc9027f027f0a3838f038308f0e33c3fedafedaffffffffffff6afc3ff27f027f0c3c28b83c309b8f33f3b7fab7fab7bbff7bbbd8f2e33cb
  | 1, 1 => 0x27f027f0e3c38f83c309f8f33f3f7fef7feb7bbff7bbbf8f6ebbcb4b6f4b6fb403fd6803e4d70fc00b7fab7faffffffffffdbfaf33ffffffffffdbfedbdfffffbdfffffe38cffff27bbfe73bbf8e6eff8bfdb50000fd5526b5543fff503fcfe98fe986fff6ef7febf6afc3ff
  | 1, 2 => 0xb6dab6da00000bdfffc0000036fb7f827f0efd7aff7d71bfaf33fffdb50000fd5526b5543fff503fc4925492592aad295542495afd2cd925d925fffff6b7fc3fffffdbcffbd4925fffffef5543fffffffc490400006d552420003fee50090fc9024904bd40297d43f28f03ff
  | 1, 3 => 0x2400240e3c38f83c3004000120ff9cff9c6fff6ef7febfeefebff59675967980c910c0d66950fc04fc9000006d5526b5543f6a503fcb698b6986fff6ef7fe9b6af03ffffde924affffffffffffee503fcffffffffb7bbfd6aabfcf7efec341044104273364200038e6ca880
  | 1, 4 => 0xf7def7de27336ffffff8e6cabeffdb5fdb5dbfed297fc3fbdffffffc90fc90fffff6b7fc3f6afc3ffebadebadb7bbfe7332bcf7eff8aff94ff946fff6eb7fe3feefebff924a924affffffffffd2420012c8208820827336e7332904200108ff9cff9c6fff6ef7febfeefebff
  | 1, 5 => 0x2490249067f366a3c0196af03f3fffa0000fd552ffd543ffa503fcfdb5fdb5dbfed297fc3fbdfffffffffb7fafffffffffffffff33ff912591254bfc0297fc129503d2cb6da2490ffd52fffd41b6af03ffb7dab7daffffffffffdbeaf23ff49254925f7fbf420003dffffc90
  | 1, 6 => 0xe38ce38c27336e7332b8e6cab8a000000004844008444030810034fc90036f4956d29557ff2853ffcfc90fc9002a80002a82400ac243924a0000fd552ffd5412420012ceb8deb8d27336e7332bce7cef8a49254925fffff420003fffffc90ffff00009000094800249500240
  | 1, 7 => 0x249024904bd40297d41b28f03ffffff0000fd552ffd543fff503fc920892086fff6ef7fe92420012c410441046fff6420003beefa890d80fd80f1c3c707c3cf6070cc0c27f327f3f3c39f8bc349f9f37f3924a924affffffffffd2420012cdb0c00006d552ef5543fee501bc
  | 1, 8 => 0xffff4925fffffffd543fffffffc49250000fd552420003fff500908208820867f36ef3f29042001282490249043c00283c00928f03f3ffffffff92aad94aabe495afe43000000006d5526b5541b6a501bcb7fab490fffd2ffffc1bfaf03ff6db56db500000000002dbdffed3
  | 1, 9 => 0x912a912ae3c3845c3cc9f8f309cffde0000fd552ffd543fee503fcf594f5946fff66b7fc3beefabff2690269063c30e83c20968f03f36db56db5fffff6a3c03fffffff3e38ce08027312e733038e6c838a48054805000000000024050cc00fc90fc9003b80213b83c20ec3cb
  | 1, 10 => 0x27b027b0e3c38e83c209f8f33f3fffffffffffffffffffffffffff0000b7fa02aad002abc000a3003ffff0000b5112f79103cf7403c824902490fffff6a3c01b6af03f3e38c410427336e711038e6cab88fc90b4904bfc0297fc3f28f03ffffffffffb7bbff7bbbfcf7effcb
  | 1, 11 => 0xe38ce38c27336c6222b8e6caa82000000000000000000000000000fc90fc906fff66b7fc3f6afc3fffdb5fdb5fffff6b7fc3fffffffff7fe0000fd552ffd543bfe503fcb5b0b5b0dbfed297fc1bb8f33ff000000002511263110186240188ffffffff92aad94aabe495afe43
  | 1, 12 => 0x4925492592aad000002495afc0041044104273364200038e6ca880b7fa27f0ffd7afffd71bfaf33ffb7f8b7f8efffeff7ff9bfaf33ffff98ff986fff6ef7febfeafe3ff4a4a4a4a4bfc094803ff28fc09024902490fffff42000124200243fffffffffffffffffffffffffff
  | 1, 13 => 0x480048004bfc0000003f28fc090006300639000910801401101400b6dab6daf7fbfffbfbd96af03fb086308639000910801441105400006300639000910801401101400924a924affffffffffd2420012cfc90fc904bfc0297fc3f28fc3ffb7fab7fafffffd6aabdbfaf32d3
  | 1, 14 => 0xfedafedadbfedbdfffff28fc3ffd80cd80c0c3c60743cb6060c80c41040000251124200038e6400804805ffff02aad002abe405afc03ffff0000fd552ffd543fff503fc34d234d2dbcc938fcd4b28f03f724f324f3d3c0938bc14939f17f3fdb5fdb5fffff6b7fc3ffffffff
  | 1, 15 => 0x167ffff92aad10aabc095afc03fffffffffffffffffffffffffff27d027d0e3c38f83c309e8f23f3490449046fff6420003feefe89049254925fffff420003fffffc90ffbd0000fd552ef5543fff503fce38ca08027312e733038e6c038a48674867900091080164150dc00
  | 2, 0 => 0xfc90fc904bfc0297fc3f28fc3ff25b025b0000000000009b8f32d3ffff00009000094800249500240fffffc90b7b92f7bb83cf7ec3cb2790279063c30e83c209e8f23f3ff9cff9c02aa4842aaa484aea43ffffffff92aad94aabe495afe4327f027f08e96a936971292a324f
  | 2, 1 => 0xb79827906fd72ef7d61beaf23ffe38c238027132e731238e6c238ab7fab7faffffffffffdbfaf33ffb7fa27f0ffd7afffd71bfaf33ff4a454a45e3c38f83c324450cd2049254925fffff420003fffffc90b6da0000fd552ffd541b6a503fcfedafedaffffffffffff6afc3ff
  | 2, 2 => 0xa798a79867f36ef3f299eaf23fb01200120e3c384000009f8f30906ff56ff5b7bbff23833cf7effc36384638427336e230238e6cab82fc90fc9026a92422a82442ac24314721472d8cc918ccd431831075ca0dca0d27336e7332b4470cd0827f027f0e3c38f038309f8f33d3
  | 2, 3 => 0xffff02aad002abc000afc03b7fab7faffffffffffdbfaf33ff27f027f0e3c38f83c309f8f33f3ffff4925fffffffd543fffffffcfc90fc904bfc0297fc3f28fc3fffffffffffffffffffff6d7aff6f924a924a92aad94aabc00000000ff9cfc906ffd2ef7fc3feefc3ff
  | 2, 4 => 0xfffffffffffffffffffffffffff49254925000000000024950fc0001200120fffff420001bfaf3090924a924a92aad94aabc92850090ffff0000fd552ffd543fff503fcfffffffffffffd6aabffffffed3fc90fc904bfc0297fc3f28fc3ff1c730000d844018c44071910074
  | 2, 5 => 0xb7fab490fffd2ffffc1bfaf03ff279027906fff6ea3c21beaf23f3e388e38827336e7332b8e2ca38adb6fdb6ffffffd6aabffffffc90ff9c00000000084000248400240ffffffffb7bbff7bbbf4d7aff4bb6dab6dad8cc9bdfffc2000036f4925b6dafd552422abffff50093
  | 2, 6 => 0xff9cff9c6fff6ef7febfeefebff08210821d8cc900000071935410ff9ce38c6f776ef776bfeedabfeda08da082f3f6e773eb6420c10c026b026b9000994803c01101400fd9441046f7766b5543feedabfc0063036f9002d10803c01103c00ffff4805fd552ffd543fff5cffc
  | 2, 7 => 0xe288e28827336e7332b862c838ac30c000025112e711038e6401884925fffffffff422abffffffc930000492502aad000000000afc00fffffc90fffd2ffffc3ffffc3ffff9cffff6ffffef7ffffeefffffe38ce38c27336e7332b8e6cab8ab6dab6dadbfedbdfffdb28f03ff
  | 2, 8 => 0x27f027f0e3c38f83c309f8f33f3ffbdffbdfffffef7febffffffffeb8ceb8c6fff6e7332bfeefeb9ab5b0b5b0fffff6b7fc1bfaf33ffe38ce38c27336e7332b8e6cab8affdeffdeffffffffffffeefebff27fa27faf7c3ffebc3c9faf33f3ffffe38cff776fff76bfffdabfe
  | 2, 9 => 0x6db56db5d3ead283c02dbdffff3efbde38c27336e7332bdffdabdaffff924affffffffffffff503fce3ade3ad27336e7332b8f7cbf8aa7f8a7f8a7b3ef73b390d2a334bffdeffdeffffffffffffeefebff27ff27fff7c3ffebc3c9fff3ff3fe9882086f776ef776bf6a503fc
  | 2, 10 => 0xffffffffffffffffffffffffffff7fef7fefffffffffffbfefbbffff9cff9c6fff6ef7feb6c6aeb6fd925d925fffff6b7fc3fffffdbcd9250000fd5526b5543fff501bc8208000025112e7110104200108da4fda4ffffffffffff6470cd2c1c731c10d8cc018ccc071934075
  | 2, 11 => 0x924a924ab7bbff7bbbd04200108fff0fff0ebff8f97ff3ff8ff3ffefbdefbd27336e7332bdfffffdb27f00000e1410f814009f8503f0fffffc90fffd2ffffc3ffffc3ff27f0ffff82aad902abc090afe4327f02490e3c10f83c009f8f03f3030c030c24036c600280c602800
  | 2, 12 => 0x6594659467f366a3c039eefabf3f7dee38c27336fff76b8e6cabee000000002401242000004200000fc90ffff4bfed297ffff28fffff0000fc9002a80002a80000ac0030000000049540295541b28501bcff9ce38c6f776ef776bfeedabfe6ff56ff5ffffffa3c33fffffff3
  | 2, 13 => 0x36f0000b4012d680000d700000f7de000025112ffd5438e6403ecfe98fe9827bb6e73bab442ac34b27f027f0e3c38f83c309f8f33f3db0cdb0c6fff6ef7febfeefe9bcffff024afd552ffd57ffff503fcfc95fc954bfc0297fc3f2dfcfffffffb6dafd552fffffffff503ff
  | 2, 14 => 0x48440084440b28500b4fc90fc906ffd26b7fc3f6afc3ffe38ce38c27336e7332b0c68ab0ad800d800083c00143c36000c00cda4ada4affffffffffff6afc1bce38cffff27bbfe73bbf8e6eff8b030c000024012c600000c600000024affff02aad94aabc000afc03
  | 2, 15 => 0xffffffffdbfedbdfffffbdfffffffff27f0ffd7afffd73ffff33fffffffffffffffffffffffffffff1c731c73d8cc918ccd4719354758208ffff27bbfe73bbd042afd0bfffffffffffffd6aabffffffed3e79ce79c67f36ef3f2b9eefabfbe1840000251126311038e640388
  | 3, 0 => 0xfffffffff3ebdfcbebedfdffff327f027f082828902830090a3243016701679000910801409503c00ffde0000fd552ffd543fee503fcfffffffffffffffffffffffffff0c710c71d8cc9180c1071935471ffffd80ffd7d7ffd7cffff5cffce38c820827336e7332b8e640388
  | 3, 1 => 0xe79c000065512ef15039ee503f827f027f0e3c38f83c309f8f33f32490ffff02aad002abc000afe43fffc0000ed552ff5543ffe503fcfffffffffffffffffffffffffffd805d8051c3c70343c36070cc0cc30cc30c27336e7332b8e6ca98825b025b0e3c38683c009f8f33f3
  | 3, 2 => 0xfffffffffffffffffff6d7aff6ff38cf38c6fff6ef7febae6cabaeffff0063fd55bffd557fff517fcffffff9cffff6ffffebffffebffb7f0b7f0ebff8f97ff1bf8f33ffd80fd80f183c505c3cf6050cc0c1c521c52d8cc918ccd470834075fffffffffffffffffffffffffff
  | 3, 3 => 0xfffffffff7fbfffbfbfdffffffb27f027f0e3c38f97d709f8f33ff00001c7348cc9084cd4308354352490249000000000000928502d3fc90fc904bfc0297fc3f28fc3fffedafedaffffffffffff6afc3ffff9cff9c27bb6e73babce6eebcb1c731042d8cc918ccd471910074
  | 3, 4 => 0xffff2490fd552ffd543fff503ffe7fce7fca7b3ef73b3b8f6ebbcbf3cef3cefffffffffffae6cabaee79c249067d12ef3d039eef03fb0000fdb502aad002a80000afc03ffff27f0ffd7afffd73ffff33ffffbd0000fd552ef5543fff503fc000000006d5526b5541b6a501bc
  | 3, 5 => 0xfb8ffb8f373b7e7b3afce7cef8affff924affffffffffffff503fc01250125240124200000d703c00e38ce08027312e733038e6c838aff9cff9c6fff6c62aabfeefead30125ffff02aad002abc095afc03ffffb7fafffffffffffffff33ffffffff9cffff6ffffebffffebff
  | 3, 6 => 0xffff8208b7336f7b32b4d700348fffffffffffffffffffffffffff27fa27fae3c38fcbc3c9f8f33f3fcb1fcb1dbfc9297fc3f39fd7ffb6dab6dad3eadbcbebc928f03f349254925fffff420003fffffc90ffffffffb7bbff7bbbfcf7effcbffff0000b5112d68003cf7402c0
  | 3, 7 => 0x18631863980c910c0d461105404fffcfffcefffeff7ffbffeffbff00000000273364200010420000024902490000002955400000036fe38c238027132e731238e6c238a49254925fffff420003fffffc90fc90fc904bfc0297fc3f28fc3fffc90fc9f4bfc5297fcff28fcfff
  | 3, 8 => 0x4104e38c2733642222b8e6ca88210421042d8cc918ccd420000024fffffffffffffffffffffffffffffff0000fd552ffd543fff503fc67f467f4a7b3ed228338f6ebac300006db500000000000000afc03900a900a0000005c3cc0000000cfd94fd9427bb6422a83ce6eeac3
  | 3, 9 => 0x6300009000010800001100000ffbdffbdfffffef7febffffffffb7fab7faf7fbfffbfbd9faf33fbe3efe3efb733ff7b33f8f7cbf8ae3cee3ce27336f7b33f8e6cab8a4104ffff27bbf422abf8e6efc83fc900000fd5526b5543f6a503fcfffffffffffffffffffffffffff
  | 3, 10 => 0x36f036fb403fd6803c0d703c00000000000c1420341412020000c0000036f0002d00003c00003c00b6dab6da00000bdfffc0000036fdb6fdb6fb7bbff7bbbfcf7efd8800000000000000000000000000027f527f5f7c3ffa3c309fff3ff3fffffffffffffffffffffffffff
  | 3, 11 => 0xe7fc0000a5112f711038f6403c8f3cef3ceb7bbff7bbbf8e6cab8affff0000b5112f791034d7003484104410467f364200039eefa890b7fab7faffffffffffdbfaf33fffffc27f0efd7aff7d73ffef33ff8208924a27bbfe73bbd04200108fffffffffbffdfdffffffdfffff
  | 3, 12 => 0x2490249000000000000928f02d3fc9ffc9f5bfc52dffcff2dfcffffffffffffffffffffffffffffffe38ce7fc27b3ee73b3b8e6ebb8b4925ffff92aad002abe495afc03d80fd80f1c3c707c3cf6070cc0c00000000251126311018624018826da26da0000094803c00000243
  | 3, 13 => 0x18031803584c108c4c4709144340000ff9c02aa4002aa8000ae803b7fab7faffffffffffdbfaf33ffffffffffdaeed9ceefe695afe67e38ce38c27336ef776b8e6cabaee7bce7bc27336e7332b9fefbbdb000000000000000000092850090fdb54925fffff6b5543fffffffc
  | 3, 14 => 0xfedafedafffffffffff642ac36f18631863d8cc918ccd47193543401040104240364200000c60280027f027f0efd7afb7d71bfaf33ff024a024a0000094803c00000000f490f4904bfc0297fc3b28f83ffe38cf7de27336e73bbf8e6cab8bfffffffffffffd6aabffffffed3
  | 3, 15 => 0x4805d80f0028500028e4050cc00d80fd80f0000005c3ce4050cc0cb7fab6daffffffffffdbfaf03ffd80fd80f1c3c706828f6070cc00924a924affffffffffd2420012cdb6f924affffffffffffff501bc936a0000fd552ffd541bfa501bce38ce38c27336e7332b8e6cab8a
  | 4, 0 => 0xdb6f4925fffffffd543fffffdbcffffe38cff776fff76bfffdabfe924affff92aad94aabc000afc03ff9cfc9027b92e73b83ce6ec3cbfc90fc904bfc0297fc3f28fc3ff900a900a0c14207c3cd2020000cb7fab7faffffffffffdbfaf33ff924a924affffffffffd2420012c
  | 4, 1 => 0x36a036ab403fd6803c0d203000ffffffff92aad94aabe495afe4327f0ffffe3ebdf83ebc9f8ffff3000027f002828002830000a3003fffffffffffffffffffef7effef8208e38c27336e733290428a90affffffffb6abfd6aabe4d7afe43ffff036ffd57fffd57ffff53ffc
  | 4, 2 => 0xfff50000fd552fb5543fff503fcfffffc90dbfc0bdffc3fbdfc3ffe38cf3ce27bbfe73bbf8e6cab8aff9c27906fd72ef7d63feef23ffe38ce3ef2733fe7333f8e6cbf8a6db56db500000000002dbdffed327ff27f0f7c3afebc309fff33f3e38cebad27bbfe7332b8e6eff8a
  | 4, 3 => 0x36f036fb403fd6803c0d703c0000630063d844918c45431911434fffffffffffffffffffffffffff012501250000000000009503c00ffff924ab7bbff7bbbfcf7403c82790249063c10e83c009e8f03f3e7fc27f0a793af739338f6e33cbe38ce38c6f776ef776bbeedabbe
  | 4, 4 => 0xfeda02aad002abc000ac003ebadebad27336e7332bdfffff9a0000d80f0028500028c0000cc00036f0360b403ad680300d703000f7def7de27336f7bbbf8e6cabcbffff6db5fd552ffd543ffffffff024a024a24012d6803c04200000fedafedab7bbff7bbbfc62ec3cb
  | 4, 5 => 0xff9c000025112e71103ce6403c8fffffffffffffffffffffffffff27f527f5e3c38f83c309fdf3ff3ffffffffdaeed94aabe79dbfe53000000004844008444030810034f79cf79c27336ef7feb8e6cabefe38ce38c27336e7332b8e6cab8afffffffffffffffffffffffffff
  | 4, 6 => 0xfffffffffffffd6aabf6d7afe431c730470d8c4818cc5071931075ef9cef9c27336e7332bdeefebdb0000b6da00000002abc00000003fffffffffffffffffffef7effeff3cef3ce27336ffffff8e6cabae27f0b7fae3ebdf83ebc9f8f33f326d026d0c3c28b83c30928f03f3
  | 4, 7 => 0xff9c92086fff6ef7febfee503fce7fce7fce7f3eff3f3b9fefbbfbffff4104b7336d68003cf7caac049254925fffff420003fffffc90ffff0000fd552ffd543fff503fc27f027f0e7c3afa3c309faf33f30000ffff02aad002abc000afc03e7dce7dc27336ff3f3b8e6cabeb
  | 4, 8 => 0x36f0002d00003c00003c00fcf3fc90dbfc039ffc3f39fc3fffffffffff7fbfffbfbfdffffffbffffb490fffd2ffffc3ffff03ffefbd000025112e71103dff503d80000d80f0028500028c0000cc00a288a28827336e73329862c038afffffffffffffffffffffffffff
  | 4, 9 => 0xe38c208027112e731038e6c038ae38ce38c27336e7332b8e6cab8ae79ce79c27336e7332b8e6cabcbefbdefbd27336e7332bcf7effcb00631c739088910889401125401b7fab7fadbfedbdfffdbb8f33ff25b025b0c3c28283c009b8f33f3249027f043c28283c30928f33f3
  | 4, 10 => 0xb6da00000002abc00000003ffffffffdaeed9ceefe79dbfe77ffff4925b7bbff79103cf7effc8fbef0000fd552ffd543fff503bc1c731c73d8cc918ccd4611254654925db6ffffff422abffffffc90ff9c49046fff6ef5543feefebfcebadebadfffffe7332bffffff9a
  | 4, 11 => 0xfc90fdb54bfed297fc3f28fffffffff27f0b793af7b933cf7e33cb00000000fffff420001b6af0090fffafffafffffffffffffaff3ff6f946f946fff6ea3c23feefebf3fc90feda4bfed297ffff28fc3ff27ff27fff3c3dfcbc3c9fdf3ff3e38cfb8f273b7e733af8e6cef8a
  | 4, 12 => 0x27f06ff5e3ebdf83c309f8ffff3e38ce38c27336e7332b9eedab9afedafc90fffd2ffffc3f6afc3ff1c311c31d8cc9084cc071935475b7fa924affffffffffdbfa503fcffff0000fd552ffd543fff503fc924adb6fffffffffffd242afd2c0000db6f02aad002abc000afc00
  | 4, 13 => 0x2955400000012cda4a0000fd552ffd543f6a501bcfeda924affffffffffff6a503fc00006db500000000000000afc03fdb5fdb5b7bbf633b83cf7effcb00000000484402955403081013cfc90fc904bfc0297fc3f28fc3ffffffffffffffff7bbbfffffffdb
  | 4, 14 => 0xda4ada4afffffffffff6420c12cd80fd8001c3c207c3c36070c00c249024900000000000000000243e288000025112e7110386240388fdb5fc90fffd26b7fc3ffffc3fffc90ffff02aad002abe400afe43ffffff9cffff6ffffebffffebff480548050c1420341436070cc0c
  | 4, 15 => 0x48440084440308100340000ffff4aeed086efc308bfc3727f027ffe3c3df83c3c9f8f3ff34104492527bbf4200038e6efc80ffff0000fd552ffd543fff503fc924affffffffffffffd242afd2f0000924a02aad002abc0000000027f027f0e3c38f83c309f8f33f3
  | 5, 0 => 0x1c731c73d8cc91088947193545161846184273366230038e6cab821c730821d8cc918c44071935474e38cff9c27bb6e73bab8e6eeb8be38cefbd27336e7332b8e6eff8bd80ad80a1c3c707c3cf6020c00cffffffffffffff7bbbfffffffdbffff0125fd552ffd543fff53ffc
  | 5, 1 => 0xffff6ff5ffffffffd73fffffffffffffffff3ebdfcbebe4d5aff63fffffff0ffffafffff3fffff3ff924a924a00000bdfffc0000012cb7fab7fae3c38fdfffc9f8f33fffcd2fcd2dbfc939ffd7f28fc3ff024a024ab403fd6803c04200000f38ef38e27336e7f3ef8e6cab8e
  | 5, 2 => 0x6d552420001b6a50090ffff0000fd552ffd5436d70036cb7fab7faffffffffffd2d2a336f6ff527f0ffd7afa3c33ffff33f3ffffebadffffffff76bfffffffeffffffffd3eadbcbebedbdffff3000000006d5526b55412420012cffff0240ffd7afffd73fff503fc
  | 5, 3 => 0xfffffffffffffffffffffffffffb490b49000000297fc00000036fffff2490ffd52fffd43ffff03ff6ff56ff5fffffd22833fffffed3fffffedafffffffffffffffc3ff480548051c3c70200036070cc00ffffe7fcfff7effff7bffffbbff4925492500000000002dbdffc90
  | 5, 4 => 0xfff5fff5ffffffb7ff3ffffffffb6da000000000bdd5400000036c036f036f9002d94803c09503c006db56db500000000002495afe43ffff0000f1410fc9402dfd503f0e7fc0000e5512ff15039fe503f8fbeffbeffffffffffffffffffbefffffffffffffffffff6d7aff6f
  | 5, 5 => 0xffffffffdbfed94aabffbdffed300001c730088900089400025401fffff3ceffffffffffffffdabfe0000000061410681400968501b001250125b403f4200000d703c00fffffffff3ebdd4aabedfdffed3900a900a1c3c707c3cd2020000cffff924afffffffffff6d70036c
  | 5, 6 => 0x6c906c9000000000002d28fc2d3b6dab6da0000094aabc00000243ffffdb6fffffffffffffffffffcffff27f0f3c38fcbc32dfdf33f3ffff4925fffffd68003fffffed0e7fce38ce7736ff372b9fedabfaffffffffffffffebebffffffff326d026d000000b83c3000000363
  | 5, 7 => 0xffff0000fd552d68003fff502d0ffff0000fffffffd543fff503fc18031803180c100c0c4601044044b654b65ffffffa3c33fffffdb0fffffffff3ebdfcbebedfdffff3d80f00001c14207c1436070000cfffffdb5fffffffffc3ffffffffffff0120ffd7affd543ffff33fc
  | 5, 8 => 0x936a936affffffffffdbfaf31bcd80fd80f1028504828e4050cc00fffffffffffffffffffffffffff6db5000000000000002dbd502d0effdeffdfffffff3f3bfffffffb6ff54925ffffffa1403fffffff0fffffffffffffffffffffffffffffff9000fffd2ffffc3fff503fc
  | 5, 9 => 0xfdb5fdb5fffff422a83fffffed36ff50000fd552fa1403fff503f0fffffffffffffffffffffffffffffff4800fffd2ffd543ffffc3fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 716 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 716 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 716 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 716 then wireAt i else 0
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
  | 4 => 1
  | 5 => 10
  | 6 => 204
  | 7 => 1234
  | 8 => 672
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xefb676b9
  | 5, 0 => 0xf46d29beb122dfe28c3b315881b5fee676bd175762ffd18e515dff3b4af1032812e628c30a8c2799
  | 6, 0 => 0x4abb23554a7b262d4a6c64564a0b4bf4496d74c149410503446b5cf44346ee893c94b9ae3b0e865a3acb31b33a6e66233a6cceab3825c61738028fc7378053da374a1e1f3736c76f36c5067d368cab0d3657a88334726fcd34194d7934182933328316aa318a558331450d0f2f2922292eebc6c22e8d3d042e52f8d12ceb89012aa6b3f92a7ecdc528ec66e62868bc6c27ea600526dfc6b126b46bb125f6bfc125a26230252a8a5625183bda24a7b598245c4d0023022f1022a588b2213d545d1edac3f51e7d12051e3ab9851dae0c391b5b1a021a6f62a01a3d268c19a84a2017f56a3c17b71bdf0decbaba0bf90bf00b7a9a260843ffd70559871700dc82c8
  | 6, 1 => 0x95bbaa94955448fb93ccb7c693487e00920a1ad58f660d4f8eabe5ba8c98ceb48ad7baae8ac8214c89da53e5890a74fc8902f3e488c5d4d388311a188701323a86b3ee7f83417a0e81e679a880fd9b197ec8e7807c1fb6f27abe5f627abacebf7ab001597a0e015979a5fa8e7155dbb870027e196ff683156f6ce1206e95811f6e589f686d6b677e6cf255a66b91f5c76b83b0226b2507356a26413c6923f42468c0ccc067af8516668559936593046764fe450862ef6bb362461b3c61e807f66175703f6123558060b668d45ff6521a5c0ede545b3254f15b10f767586d509756226b9854908872523555fe5061c3094ff2c4c34ccec4134bfb95894ace2992
  | 6, 2 => 0xf2798b03f24f0b79edd6c0a1ec7b1870ebf6fb41eb015155ea91e798e9540573e196985be180ba48e1693d9fe091dd9ee0836519dd09bf9ddc6c431cda13eb32d8ecad24d690940ed3e0f3e5d322abfed1eb2a93d131a578cf753506cef2d369ca8aa795ca401d21c8e4d031c8d88206c864a081c78df739c4ebd212c34b7719c2dbc266c2d66e47c1ce5d28bf2c940bbe34ffefbb45b1aab9a3b10eb7362d3fb6318e05b505323eb32e3473b2c13eabb28e42e7b25d62f9b05433b3ae19e0e5ae0c36cead88ff24acacef26ab214feda9834894a8fa1ea0a587ef1ea4dd36b2a2889841a19f06f9a112bc7ca07f44069ea627909d84e3ab9c4578699c281227
  | 6, 3 => 0xfdf35e62fd4ea9f7fd00417ffc6f2730f75c5657f5c062c2f58570e0f5448081f4ff59bbf4bec5faf3cb96d8f28becc7
  | 7, 0 => 0xbf9682a0b9cd77b0b6f7c740af91c830aef37990ac65b250a91bd830a6e173a0a5779500a448bfe0a3338700a27a3d709fcc312098c97f209882cc40959526e09380fd408ff05a508f199e808d256430827c1c5080ed28007f001d107cc565d076cf04a07682a9a074f5184073101d60703f3cf06ec477606eb5efe06d9ccff0693111506702c4b060df97305adbcb60536ccb80508f76c04f27c6e04ddda7904bc78390469870f03c64b4d035deb4a0313303702f1115b02d77f8702b569a20285c8da025be68501cb171101b3d98b019d61e401701e9d01520e14010131ed00fe0bba00fc454700e3454100ddacaa00babb9b00173993000dbc7d00086ca6
  | 7, 1 => 0x1964fc9e195deabd193520121931313f18fa936918ee90b718734bb3185335d217d0b1b8176dcd21174f9ed61749637516d9da4616aed34e165ad6cc163e723d15f90cac153fddbe15323cde1513d52b14fe3c5e14c20e4a13f1825713b0aa6913b00445137d159a136dfdc7136a28bd13381194130fd46b12b0971f129de70a1268610c124f981e12468c3812344f2212210860120d0f3e11bc74d311baf47f116c38d111279cb41109d36910e7060f10d0e7411090d493105fae6e0fd0eae90f6354fd0eda3acc0eb4685e0e657e930e4a5e270e3a65150e2f667c0dcbec5d0d69f8b30d63f2d70cd2b54b0cd062b30ca67d530c578abe0c51f0e90c2733d3
  | 7, 2 => 0x267147bd265d7657261946f3257f0c5b254d36b024e08d7224d28dbb23f4142323d66c01237cdf752372d72e236221852353bc64231151c222fe1ce922ee679722e2f89f2280519e227c5c6322508b89222e29c821dde09f21a2013420ec95f420e87c6920e55250207154e2205b4efb20187a70200ded93200418631fc9a97a1f83d1e61f714bb31f545e271f051b731e99ebb21e99c3001e7de7211e6a217b1e17dfef1e1458bc1d3f06c81d18c2e81cf3364a1cbc460c1cb72b1e1caf01861c9b82401c71e4881c5720691bcad3701bbca6341b7c88eb1b5175891b37b0251ad303bf1a8af6b41a64ce491a523d9b1a1cd7b01a1c587a19f69888196f8b13
  | 7, 3 => 0x3249a4e731ddb2e431d1f65630f8a76830be6335306c48763033d2f030166e862fab20bf2f8b44352f547a8d2f3b37e52f2ce4cc2ec2fd5d2e2d98992e2af0ab2df7d7e62df55b692dd7bb7d2dc2dfc42d964cd22d3c4e342ce16d0d2cbc75032c93d0b12c89e7172c7c665d2c76e7bc2c6000622c51623f2c46766c2c43a7dc2bd10ca12ba14e5f2b92157d2b87e9732b609f562b57d14a2b2ee6b12ae907422a9d14172a5c92ff2a52b6292a1f190429d8b8d129c542c329a144a82992d30e29689b07295b615628f5d42028b5cf0b289e16f428370b7227fca41c27b71d742795f4ba2792ed33278bc274270442b326cf67d326c7b76426bde4b626b72d6c
  | 7, 4 => 0x3f565a033f3928bc3f0ca2f23ea0d5ee3e9e3d9f3e87bd2c3e80882b3e64f3fa3e492b2e3e1cca2a3e06d4c33da1925e3d79f0be3d53b7463d1524cf3cb5178d3c785e163c766e513c7613233c3132a73c1464d73c0ba7ee3b8dcaae3b772aa23b6a675d3a98b8af3a6dfa2b3a13611739b5888339a231d3399b3f9c399419c33966a7d5393070e13926d0fb390d6cb538fac1bc38b4604b389862be3801516237ed4d173798d13937754f5e376fefa536e9b4de36d57e9336a54b323674f55436523b4d35c8ed5935bce91335182b3f35179ab534fe19b334ee810e34001f3133f4f10c33dd330933ad0e69336609f73347b6d53305f1ec328ee98532607e9c
  | 7, 5 => 0x4d9065bf4d6518eb4d5c95d24d4045134cdeec904cbfb1264c940c4e4c76b6584bf7bf074bef3d264b4d97c54b0b215c4afd6da54af7ca634a80849f4a476bf94a4638e34a1c659249dd75b749d14abc498de1cf4982a83a495f0b0c494aa0a148fb6fdc48f656a548eba98648d1af4747896f154763d512474f6aeb47227eea470492d146c0e4b846a7880d46866525461b34f445d30e8d45553f8844f25184449cab7f4434ab2043eeb5a243dcc8b443c02be1434c347643258224431c03ea42c7018d4299814b426a403241fd432741dca50e41c2214a416478b3412b806d40fe280f406c7ca24062af31401969123fedb9963fd7371e3f8887513f61959f
  | 7, 6 => 0x5c6626a65c51a3b65c34b5515c240b335c09abb45bce6d9b5b5bdba75aa9b1995a9eb6445a659f515a3f1ea55991bd9f596ccb5f5913de8958e63e3958b173cb586b5a9a5843081a57e3f66c57b3b7685795859a577cac4656b5173b566f3aeb564a2530562a450e560171f955a240695565e3aa55601229551bf51d54f92f2554ab2a7e547a41505476faa354096d6653f4d42853d69f4a53ba1c82539ee276530f619e5282debb50afb9de508cb8125052a9ec4fe2b4ad4fbbe0534f82f77d4f8217a04f7997d74f794c924f6d14b64f3dc68f4f29e0d14eb01f0b4e9d84f34e924c5f4e8b8b504e0cadc64e04f6154e04851c4de38ab54dcababa4d9eef3e
  | 7, 7 => 0x6b2975c86acca3e36a5d6d8d6a1f29966963f18b6947c99569063f9b6903158268ca457668bb6034689eea766889e07368825ff868631a7e683716da6810f87c67fe6ecb679e9220679d2e7c675ce0b8675cdf6967274c9366dbb4016692345d664a0c8165cee4de655ad61764e9940364e7d4c564900777647e4f7463e67dd563e0daa363d7187c62fb681962ccf2c462afc3ac629ec877627501436212ade96200f11861c90b86614d25566105ed1760ec502060c7496560c2b5c85fd8f5d75fc444005f58cc9f5f24a6265ec9c80b5e7a70745e7a48b85e73693b5e5e75555e2af37d5dfd2e695dd4e3c05d94d62e5d81b6995d448e255d2738d75cd78c06
  | 7, 8 => 0x78dc266778bfda4378898ae97843119678273e6277ed71b47752afe9774daf8576ff402276abe47e769cb79f76547652763e52c07635c7567542fefd753367917516bf66750eb978744b2fc6744069cd73dba2437375947c72f8aabc729ab36a728c1df772723b477265fc277261ed79722f1a6071bb686171b92228717cb6c070fde92470f86d2570b89b57709007b3708d871c70607915703652457029b86d6fbc41e66fb3b7ec6ee57a966ed607c66e872d706e843f0f6e295eb96def1a866dd17aba6dc9ac696d9e99316d9071996d6340dd6d463c936d0f56f16cd6c8606cc13a4b6caaddd26c99d2e26ba53ddb6ba380d86b91a0936b7f01cc6b71051d
  | 7, 9 => 0x8494356b846045eb844e253484408b86842ce8478418d0d183b60a8a83b5fb2483af0ef983a1def0837e504a832734518303c5de82f8317e82bdd06b82af60f182a48f0e828bbd5d82649a2081d34bb581ae02be814e34138031dae5800163fe7fefb15a7f7740317f570ff07f1aac2e7f19fcc57f16c98d7f0d5c5f7f0181c57e36f1407e1a41d17ddc08ac7d87add67d7f39fa7d3a4b537d3698b97d0d2faf7d0c44407c4770d37c14b8b77bf5e21c7b873a9a7b6057077b4e4f277b3c6fc47b2cdee67b2246947b1569587ae5581c7abdbb327ab7fc4d7aa655f27a9af9cf7a7d51517a71e2597a68497c79f6d084798b3f53796f77757929a79179166a9a
  | 7, 10 => 0x90f27a00907ffca99066cae39064906e90274c788ff1716e8fe4f7088fb77d0c8f0439188ef38f198eebe2598ee289038deb1aab8da333cb8da15e9c8d6196138d44168d8cc75b0d8cb3aece8c5bedf68b96d4848b313f378b00c48f8adf24788ac96ee18ab1aaa88aa6c8a88aa2b39f8a6c67b38a6a919c8a35996589fa684089e1cbbf89da4aa789a81592898c180c8985c13e896c9c9e8959ec9e894eb3d1890870db88e82bac882df267881bae0988100a5d880948ff87fa661787e64047879cb8be8739ef8786e6368f8698f625868e90528676cf718624ab3a861c2e0f85d7f94485caad4c8597b3f085666c8385325e86852758b6851263eb84948c63
  | 7, 11 => 0xa0517a1aa02c1f6a9feba5b79fe3b1b99fdbda659fa5e8189f774de49f62832c9f6208409ef1b5419ee8402f9ecddde99ecb03679e3937269d833d0d9d693aad9d2587949d1cd3b69d1ccf2c9ccda7509ca3b05f9c5450049c542b6c9bab27c59b0f5f309a8f70539a3a2cdd99ffa31e99d39a8b998905879966806a9958e45c9932bd7e98dce24798d14287983e43a297acbdb19791c13497807e099757991a97457b0a9741ea319730e2089707a5de96d51fb796952d769582e9cd957ad503956f33f794a40e899430861d93da54a193c78d859334d6a192c9a7e9929de29c91ef0dee918535209181ceca91607a0091519451914b90ad9126458f91109a7f
  | 7, 12 => 0xaedcd46bae532b4aae320383adda73bbadc0bf04ad8ac0eaad87244fad5da18fad3c9579ac876746ac65e7a8ac52b293ac1fcc24ac124d99ac013418abfe9dd5abb90372abac8316aafa63baaacff15eaaab4b85aa66fef0aa24efd1a94040b6a8b0567ea8a488f4a8929e0ca84df81ca84c7657a80442f3a7d3d57ba7bcc1fba7ac2d15a74ba7daa6980beaa6971700a64064c5a62bfb76a5fb1a82a5f5ae79a5b70c88a5ae07a4a596f8baa56db6dba544fc09a4f402a5a4dddfcfa4d55030a49e2640a48c7509a46037bda454e127a3f4557ba37e9414a28cf627a243637da23591f7a20951b7a1d88848a1bba7cca142b25ea11191f4a0af4fdca0ab992e
  | 7, 13 => 0xbbf8801ebbacd4a2bb907953bb65c3acbb34bab4bace1b3bba7b8fd8ba4cdd92ba0c3f24b9a197a3b99d2edcb9012b50b8e1ccfeb8df7cc3b8d73c9cb8c6f41fb89cf869b89c9b0fb888e3f1b8326cf4b81bab46b801eb92b7ae08a2b7902aa0b7709ca2b7599c14b754e947b6b87180b697a195b690892eb6316716b60cddb8b5f12616b5e76f9bb5c72fceb5ae34cbb5a40fa5b57b861fb55e57c8b54ea8cbb51290e2b399a7ccb398956eb3467aafb21bc137b21132e4b1575fe5b14d27d4b12b8a76b0c05a58b087ad96b07fffe4b03607c1b02ebbaeb01f7f16b01c31fdb0040d53affadb47afdbe466afcdf249af95b2a8af7d8e39af18598aaf12edf9
  | 7, 14 => 0xc9bb3a42c9bb2ccdc9b7449fc952a32ec90df1b9c8c49cb4c8bc96b5c890acabc861f688c831047bc81f2730c7d6cdfec71ad989c6ba2a7fc639282cc6380503c61e73d1c5f7f547c5c05a0ac55a2346c52bf8d3c4c92326c48290e4c45af3f8c4484cb1c44606acc439c78cc41bf71ac3d0f86dc3545502c30144a4c2c12ac0c2a9caabc2a846c5c2a5a972c28fa58bc28dedf6c28aa2a5c244f79fc219e298c219a844c1ee7b23c1bd966dc1816788c1384c06c11c134cc08cc531c07bc497c059c81fc03691f8c02e5159c02dd430bf9f4a40bf96f89dbedeba0fbed35d5dbe8be309be5ac951be1ecd1cbd8f8998bd816734bd5deb7cbd0f724abbfe3380
  | 7, 15 => 0xd5f297e5d5c22955d5b7368bd57f5945d53a5323d52c3a82d4faffb6d4f9c91cd4c3fe82d4a27a0dd46a395dd42cda16d411b917d3e17c61d3bc891dd3a750bdd3a72901d39c51fed34f0269d349a2bdd3162454d2a1eb78d28a48fcd18a5fd0d165bd89d0e8f49cd0e5cc5ed0aad1dcd02833bad008803ed0070b00cfba7bf0cf7262f4cf6c9496cf426a46ce860bb7ce4da72fce229952cdb5eb8acdb430fbcdb1a3c1cd88a925cd3d5fe9cd27f3c5cd221a8cccf611f9cceb452acc57ed5fcc493475cc478247cc312688cbf93ee8cbedf5bbcbc4d2aacbc0b069cb503a95cb20670fcaf4f3c1caed72a9cabd3711ca9d12e7ca3cff01ca1b98ddc9cbc5f0
  | 7, 16 => 0xe2e25028e2a5312be2409462e2134819e20e9720e206efa7e1d906c6e1a18727e16a3dbae1693461e14ef3e7e13c4d92e123dac1e11b01c6e08e32fbe0656ffee01c9ac7dfcc4edcdfc005fcdf7e4a35df6be908df5e8ecfdf4694d9df2f56a6dedfcd84debbf3e3de98d7abde635fcdde511edfde2ff72edd777b33dd3d3700dd375138dd0386cadd008727dcda0277dcb7d5a5dc9b5adedc48edbadc1e7956dc02a276dba99926db4e918ddb126aabdad63e3ada889faeda208f12da17b84ad9f94efcd9aee5d4d9351350d9245769d90dbaecd8c02ba6d81cba07d7eff94dd7c9d0fdd7b78622d7618cb1d71e4fb4d6724d8dd64c5e49d633f60ad600adfe
  | 7, 17 => 0xef20aaeeef03871eeefdf988eee682d4eee42dfdee5db8d9ee573222ee4b3756ee4424d3ee23b6ebee232b98edc604fbed970bf3ed145c1aed10be9eecfba301ecd489f7ecb0f16cec3446d8ec296628ebcdba36ebbf6fd7eba62559eb8a2c20eb8207cdeb693e5beb5b6847eae20535ead9fd4deab87239ea86bbddea8323d5ea724ce4ea04f79ae9ba1903e97b99cce9615dc4e9608915e92f5526e8f0a037e888e5d8e835be74e83190e8e7e1bd1ee7ce666ee75ca57ce74ea068e6c04563e6b13fbde690109fe668c321e65905a8e5fce83be5cf861ae519b546e4fa7372e4d7559fe4cb9d88e43165f4e3d1af63e3ba8fd6e38693b2e30ce0f9e2fbd3a6
  | 7, 18 => 0xfbb3eaeffb762a92fb21f6f2fb1d43cffb0571d7fad9257cfacdb0a8fab4bfa5faa106b5fa82cad5fa01c57bf9b12052f94511dbf92eead1f90d2aacf90d0fe3f905cab7f8b10098f8b0cc1bf8718d19f86e9ce7f860be5ef85763bff8076cb5f7db01daf7cb9982f7c7322ff78595cbf7361cbcf72cb833f71cb87af6819ca5f65cc7a3f5e3b212f5aa601df5a8419df59009adf57b8d90f55246cef4d3bca8f4b52652f4abbd70f4a87c20f49dd205f4737d4cf3a53ff6f3834c36f3670e55f335e1abf2c921e4f2a610a9f273bf4af25c94edf2426102f23eb278f22a66b7f0f93e04f0efa983f0c94cbff0c1a738f0af8180f01e2c64efea4737ef23c38b
  | 7, 19 => 0xfffc5d93ffd52eb8ff8e5fd4ff6babe3ff52c743fefc7330fef5b678feda9194febaaa94fe2600bafdf39789fde618fefd9c6aa0fd9364acfcead502fc86c718fc792c06fc098cb2
  | 8, 0 => 0x11a74fbc1148f4dd1134d98b113370611082a12f0fccaf800fc3b1df0f3fa5900f3808bd0f1efb710f0eb80d0ebc67fb0e1ba54d0e0815b50dd52f760d82bce40d1f0d050c773f860c61d3620c0d30c80b15f2c70ab35a530a944c7d0a7c280e0a7084620a332f510a318f1509de22d109d68ccf09b19a3509362f25090539cd08f35af2089092cb0833f08107db97c807c4f17b074f616d074f5184069910f8068a02260611f02b05dedabf057b545f0542e9eb053879fc04f0cf2c04d926380449746d03b7b6530335e21d030b9f2e02aad2c502364b0c022591170207384501dbcf080177affb012c952501203cb500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x2de250752dbc729b2d5db3a82d4e2c012c1b908a2b6edaf12b61d0852af013f42ac29ecb2a709c1529c14690299e18fb298a64c9294fefd22946da2728c93b4a28775138281f54352795f4ba26404a90254a64ef24ebbc022406283b23511c7e2337f35b22fecb4122a83ace227957f7217a73ff21462e5920e98c7920e76f1520d53b2f1f6c42e51f1de2f31e6c691a1dedaf2f1d6cc1251d12c60c1cca14431c4f9d401bfa5e071b5837d81b23c1681aea0a4d1a8a871e19d9378519cec22119adf713191da051179e92531795e897165c071915d5932115c9f8f4158378621472a59a143b447a13d5d67113753dcd12dcf80212859ef01203cd3d11f56dd8
  | 8, 2 => 0x43007ac44273a13c426ce24241f729fd41bedf3841a5e61041579f7d4127055141082a1641063c8740fbaa5140e84f8e404f1c0b4004bb263ff68f7c3f3c68383f22939f3f2081f13ef803273eeef4383e95daab3e8e344a3dd5d1c13d79f0be3d5b38783d4653de3cecc7523cc3a4413c5a87423bec44403b7a38d33ab903833a9b4ae03a93fdb63a5d6d8d39b58883393070e1386f3fd6378e462f375cae673739210536b8da2f36a4a3bc3674907335d682b235758c3a353ad8eb3517af4534f24128343d60ba340a2dc332f7a62632ebe777321af59831f62cad31e4c1ee31cd2cc231caa44b31a908833152d1b930290db42eaf12402e5ad0f42e4d5981
  | 8, 3 => 0x5f0070025e7a48b85dfdfb1f5df356535df314645d9313835cd9d4965c99a7b05c4f4d0e5b9300ff5b642e405ad971495ad63cb15a718fc259e10fc7586cdc5d5843cc14583fe4dd5709eed657071c3856f6dacc56e8bb2356cab36256be7b5a56bc14ea5682191155ca6f1f55432b305534d3d1548865cf547a381d53f686ff53af9a6d53a138d5536d36bc5288adbf5259d3f651e8ca485169f3c25146eedb4fb656414f8c4ec84d654bd94d60ad1d4b8bd0864b68370a4ad6c4c94979bcf2493fdda948729a87485d335648262bfc479b573f475dbbe84732c7a14719203d46710d2045f21165455186bb4518904744fac76444bce07c4464ac9d440ef937
  | 8, 4 => 0x7546e97a7506df3b74b531aa7432ac4a73f5bfea73d8428572de8bd9723112c2722f1a60712eded37124643070c409cc701cc08b6ffb47d66ff842d26fe334a96fdeeb236fc23a426f7703606ecbe70b6db13d6a6d9071996d097f346c7230226c6fb5386c21c35c6be756ea6be59fe46ba28d866aa615616a49ed7c6a43e0666992b6f7696c7d4d6905f1de68cac957687be4eb686b79bd67fd978d67372ecf67226952670c27f966a83bea6673a3f3659bd6d4658d4dec653f8376652ae40364fe0ced63e0daa3638ebfe4638c7ff9632cf89862fdb38361f6fab761ea5a3f61acaf40619d587e611f4c9560e2837260800df65ffebdc45faa0f485f42f66a
  | 8, 5 => 0x8d6196138d217f1f8cf5db518ca08ee28c564a1f8bfe1f158a80765f8a4c21108a31c075896c9c9e8870e3ea879cb8be878bfb7786ca8c4985f394f385e9baae85096e75848e7339847d64f5847427a684515c6283f51b858335bccb8326c83f82d244e081a96b4a8166b8128065600a805cdfa18033a9f3800163fe7fd0a08c7fc58d287f4e6f717f3218677e66cd0b7e1a41d17df89e587dc5044a7d7af2fe7cd1c3137cc8d37b7bf5a68f7be69e977ba151157b9511f57b71e4607b560a617b42f7367b0689127a915ed17a73dcc57a71e2597a32246e79eed83c78bbf1df78684b4e77e7dc9d769239d87656ba3b75835276757c98e975799391755088bc
  | 8, 6 => 0xaa179779a9167427a87d0737a854886da8249728a7d86a90a7d6ccb2a7b6a8d1a787170ba7451c10a4b1058ea44f8f04a4219285a3bc95ada390573ea31aba40a2856c09a1f93924a1b7ccb9a11191f4a0d911b6a08a9f8f9f665d639ea809f79e9534d49e937c8b9e7fde839e6b37349e2ebeaa9ddc40279d88b8ae9d74f3089c2db8489b2729919a6434249980045f99563c299953801d988a940b973ed5bb971576b396d0746a96207c3895cf9faa95a5e4029510fdda94354ce09422854893ed392e92e93b1e92271bc39222e77091d4f78c90bdf752904481bd8fd5b8278f7e85b78f7b7f1a8ed83cbc8ebcd71a8e6174548e2c693f8dbb17a38d705020
  | 8, 7 => 0xc5b466f5c57106b6c439c78cc401c7bcc3c94e1ec3b2d527c32161ebc319c056c2f82f95c28895cfc2838668c25b793ec24ca125c23db30dc2054b3fc1c961a3c1a17268c1905420c1162fb5c0b1d38bbffa6377bf932072bf5373f7bf203be4bf043721beaa9bedbe46a967be137c31bd919daabd803bb0bcfc50b1bca839f7bca76cc7bc493651bbec2fc5bbe65413b94a71c2b8d96746b8acea46b87c35b6b873dd03b7687b7fb5f3d32ab54ee1f2b4005fd8b3a73663b2f317fab29d1a79b270e6dfb1c03c6db1b9b89cb1835a13af18598aaec60e88ae13f666ad2b887fad0ecbffac905a35ac03c689ab658904aaa5def9aa913bfaaa8f5ebaaa57ed2b
  | 8, 8 => 0xd843c6d2d7202886d70629ebd6d9413cd6cc961cd5a17579d5785759d4faffb6d4950c5cd46d5c29d3803890d33ae6d7d3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd170931fd1300d07d12c9509d0a58c92d0a04b2cd037d80ccfeaf2a6cf3c511ccf2bfc21cee4c0d7ce88a557cdfdc547cd2c68a3cd221a8ccd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb644391cb56f0a8cb4cccc0cb0bf4d2caff024acaea6e3dcad798a1cacc134fcaada87dca6bc390ca247a61c9a9074bc93813c2c8d4d1d4c7ca2bc0c7b2b977c74fc98cc749d4ecc6fce2b0c6961c3bc665ab70c65c11b6c5d12534c5bd75a7c5bc8b76
  | 8, 9 => 0xf42190f3f412b20ef4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf284aa95f2806609f2721ab8f1585dc2f110d2ecf0fd7c3cf0cb414af0ca0198f09436ceefced22eef83ac5cee43f5cfedd61869eda38237ed407379ecdca221ec49cb77ebbf6fd7eb937f53eb387d72eb2abf7bea52f08fe9b49d18e9b0e5b2e92179cde7f270b6e7919837e7484ecae6c9add1e6b6c017e682d354e5b9d19ce548998ee4f1973be42de242e3e7eb29e39c45fae2b31bb3e1daa23be052c65fdfdc66f4df752a01dec9a6b6de2301cddde4342cddcd5c28dd4e61d9dcae7700da67937eda40aaa2da3e4308da1a38e2d9ce1a0cd98aad38d96314cbd8a178c2d85ec19b
  | 8, 10 => 0xffdc5800ff4ee851ff175aa7ff1600c5fe02d276fdcbb131fc481500fc1715cdfbb07c3ffb7f6cb6fb7dff07fb692170fb443382fb10db2cfaea3f8cfad91c3efa8ae9a3f9f4cbb4f9cf5244f98822def83aaf27f8213c27f7e6f7f4f76ac41ff6b1a46cf6775773f6288c93f60d202bf5c820e0f4ea3e47f4d53b27f4985f28
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x80202000004010100000200800000010040000000802030d6110130200000200808000010040000000802000000040101
  | 6, 0 => 0x800000000040000008200000004010100000000018000010040400000802020000004100000000000080184404808000000820000000401010000002080000001004040000080202000004010000308809010000001040000000802000000000001000000000180000000000000000000200611012020000000001800000000040000080202000004010100000200808000000000000c22024040000040101
  | 6, 1 => 0x8042101001844048080000000000000000410000000000008000000000000201084040000000003000002008080000010400000008020000000000030000000000000000000040000008200000004010100000020800000000000400c2202404000004010100000000008000000000c000000000400000401010000002080001844048080000000000000000000000000000008000001040000000802000000040101
  | 6, 2 => 0x308809010000010040400000802020000000001000000208000184404808000008020200000000010000020080800000104000000000000006110120200000200808000000000400c212a4040000000000003088090100184404808000000000200000401010000020080000001004040000000002000000000100308809010000000000c0000000002000000000000000000000000010040000000802000000000001
  | 6, 3 => 0x200808000010040400000802020000000001003084a9010000010040000000082000000000001000000208000000100404000008020200000401010000020080800000104000000080202006110120200080421010000010040400000802020000000000000000000180000000004000000000000000000010030880901000001004040000080202000004010100000000008000000000400201084040010084202
  | 6, 4 => 0x20080800001004040000080200000000000000000420810018425480800000802020000000001000000208000000010400000000000000000401010000020080000000104000000080202000000000000000000008010d4048080000008200000004010100000000018018440480800c212a40400000000010000000000800000000000000080202006109520200000200800000010040400000802020061101202
  | 6, 5 => 0xc00000802020000000001000000000000184254808000008020200000401000000020080801842548080000080202000004010100000000018018440480800c212a4040000040100000002008080000100404000000820000000000030000020080800000000040000108204000000000300000020800000000000c00c2202404000004010100000000008000000000000000000060000000001
  | 6, 6 => 0x3084a901000001004040000008200000000000100000020800000000000c0000080202000000000100308809010000010040400000000060000040101
  | 7, 0 => 0x40000024204000000000500000000000000000001400000000040000000005000000000100000000008000021a20400000000050000000000000000000000000008200000000000400000000028000000000000000000060000000001000000000000000000010000000000000000000000000000001000000000080000000002000000000200000000000000040440800000000020000000000
  | 7, 1 => 0x4a881000000000080000000002000000000300000000018000000001400000000060000016102000000000000000028408000000000000000000020000000001800000000000000000002000000000100000090810000000000c00000802020000000001000000000000000000004000002c204000004010200000000020000000000400000000040000000002000000000200000000010000000c2040000000004
  | 7, 2 => 0x1000000000100000000002000000000200000000010000000000c0000000008000000e10200000000000000000000c00c220240400000000030000000002000000000040000000006000000000200000000020000000001000000000020000000001000000000080000000010000012a20400000000010000000002000000000140000000000000000000100000070810000040440800000000020000000002
  | 7, 3 => 0x200000100400000000c2040000000001000000000080000000004000000000400000000040000005081000000104000000000006000000000400000000028000000000000000000060000000003000000000080000000000000000000a00000000000000042081000000584080000004204000000000400000000010000000000000002022040061101202000004a8810000000000000000000000000084102
  | 7, 4 => 0x10040800000000020000000001000002008100000254408000000000a0000000000000000000080000000000000000000200000000000000020081000000000040000000002000000000300000000028000000001000000000000000000004000000000180000000004000000000200000000020000000000800000000100000108204000000000400000000010000000000c00000000060000000002
  | 7, 5 => 0x20000000001000000000000000000001000000308100000000014000012a20400000000010000000002800000000140000000002000000000200000000008000000000c0000000008000000000100000030810018440480800000000020000000003000000000080000100404000008020200000000010000086881000000000080000080204000000000300000200800000000000400000000000000000001
  | 7, 6 => 0x280000000014000000000600000000000000000002800000484080000000002000000000300000050810000000000c0000000004000000000100000000028000010040800000000040000000003000000000080000000010000012a2040000000001000000000180000000008000012a20400000000050000000001000004044080000000002000004010200000000010000000000000000042040000000004
  | 7, 7 => 0x2000000184080000000002000000000300000090810000004840800000000020000000005000000000100000000004000002c204000000000500000010810000000000c0000000006000000000100000010810000000000c00000802020000000005000000b08100000000014000000000800000000000000086881000000000040000000002000000000300000000000000000000000000000060000000001
  | 7, 8 => 0x1800000000080000000004000000000000080421010000000001000000802020000000001000000000180000038408000000000200000000010000000001000000000040000000000000000000000000000008000000000c00000000060000000001000000000100000000014000000000000000000010000000001800004044080000000002000004010100000000010000000001000000000020000000005
  | 7, 9 => 0x5081000000000040000000000000000000000000000008000000001400000000060000000004000002008080000000004000000000a00000121020000000001000000000080000000002000000000100000000000000000000c00000000000000000004000000000080000000004000000000600000021020000002080000000000140000000000000000000200000000010000000000400000000020000000000
  | 7, 10 => 0x308100000000004000000000800000401010000020080800000000040000000000000000000100000000010000000000000000000020000000000000000000280000000004000000000800000000000000000000800001004080000000008000000000300000000000000010040800000000020000000002000000000000000000000000002c204000000000000000000008000000000c00002022040000000000
  | 7, 11 => 0x180000000004000000000000000000030000000000000000384080000000006000000000200000000000000010040400000000000000000000000000000000000000000000000000600000401010000000001000002544080000000006000000000100000000000000001840800000142040000000003000000000000184404808000002c204000001610200000000000000000001000000000000000002102
  | 7, 12 => 0x20000000000000000000000000000001000000000100000018408000000000200000000030000000001800000000000000000008000000000500000000000000040440800000000020000000004000000000000000000000000000000a0000000000000000708100000000014000000000000000000040000000002800000000000000000002000000000300000000008000000000400000000040000000000
  | 7, 13 => 0x4a8810000000000c00000000080000000002000000000080000000000000001420400000000050000000000000000000100000000000000000e10200000000008000000000c000000000a0000095102000002008080000000010000000000000000000040000042081000000084080000000006000010d10200000090810000000000800c22024040000000003000002008100000000014000002c2040000000003
  | 7, 14 => 0x10000000000000000000080000000002000002008000000000000000000000600000000010000000002000000000000000000006000000000000000000018000005840800000000080000000001000000000100000000008000002c2040000000001000000000180000000008000008020200000000020000000000000000000000000080204000000000300000000008000000000c00000000040000000001
  | 7, 15 => 0x1800000000100000000006000004010200000000000000010040800000000000000000000000000000080000100404000000000200000000020000000002000000000000000000008000000000000000000010000000000400000000020000000000000000000180000000004000000000a00000000010000042081000000000080000000002000000000100000000018000000000400000000020000000005
  | 7, 16 => 0x10810000000001000000000060000000003000000b08100000000010000000000800000841020000000001800004044080000000000000000000100000000028000000000c00000000060000012102000000000200000000004000000000a00000000020000000000800000000040000000004000000000200000000000000001840800001082040000000001000004a8810000000000400000000060000012102
  | 7, 17 => 0x10000000000000000121020000000002800000000040000000004000000210200000000000000000000400000000000000000001000000b0810000000000000000042040000000003000000000000000254408000000000a00000000030000000002000000000000000000004000000000100000000028000000000c000001c2040000000005000000000100000000000000000000a0000000002
  | 7, 18 => 0x800000000080000000000000000000100000000000000000001400000000040000000004000000000000000000000000000000a00000000000000000000800000000140000000006000000000200000050810000000000c00002022040000000001000004208100000000000000000000800000000030000000002800000000080000000000000000000500000000000000000001000c22024040000000000
  | 7, 19 => 0x20000000000800000000000000000005000000000000000000014000000c204000000000500000000018000000000c0000000002000000000300000000000000000000c000000000a000000210200000000000000000000000000000080000000000000000000080000404408000000000a00000000020000000000800000184080000000008000000000100000000008000000001400000000000000000005
  | 7, 20 => 0x2800000000040000000004000000000100000000028000000000800000000020000000000000000000080000008408000000000400000000030000000001800000000000000080204000000610200000000010000000000c00000000020000000004000000508100000000010000008020400000000040000020080000000000000000000000000004010000000070810000000001000000802020000000003
  | 7, 21 => 0xb08100000000010000000000a000000000400000200808000002840800000000020061101202000000000280000000000000000000a0000000000000000000080000000010000001c2040000000002000000000180000028408000012a20400000000050000000000800000000000000000008000000000000000000018000000000400000000000000016102000000000100000000014000012a2040000000000
  | 7, 22 => 0x80000000000000000000600000000030000000001000000000040000000002000000000100000000008000000000c000000000a000009510200000000020000000000400000000020000000003000000000100000000004000000c2040000000001003084a9010000000000c000000000600000000000000000000000002104080000000002000000000200000000018000021040800000000040000000000
  | 7, 23 => 0x28000000000c000000000600000000000000003081000001004080000000000000000000000000000018000000001000000000040000000001000000000280000018408000000000600000000020000000000800000000040000000002000000000400000030810000000000c000002c20400000000030000020080800000000080000000004000000000000000000000000000000400000000040000000004
  | 7, 24 => 0x800000000040000202204000000000100000000000000000000000000000000000040102000000b08100000000010000001c204000000000200000000000000000000800000000080000000003000000000280000000004000000000a000000000100000070810000000000c000002c20400000841020000000000000000000040000000000000000000000000000008000000000800c22024040000101102
  | 7, 25 => 0x8000000000800000042040000000000000000000180000000000000000000200000401000000000001000000000040000000000000001210200000000018000000000c000000000a0000000000000002008080000404408000000000000000000010000000000800000000080000000002000004010100000000008000000000800001082040000000003000000000280000100408000000000a0000000003
  | 7, 26 => 0x708100000000000000000000a000010110200000000028000000000c00000000020061095202000000000080000000004000000000a00000021020000042081000000284080000080204000000000200000000020000000001000c22024040000040102000000308100000000000000000000a0000000000000000000200000000008000012a204000000000000000000018000000000c00000000040000000002
  | 7, 27 => 0x800000000080000000002000000000300000000000000000001000000000020000000000000000000200000000010000000000400000000000000080881000000000100000000006000000000400000090810000004840800000802000000000001000000000180000000004000000000000000401020000000000000000000080000000002000000000100000000000000000000000000000080000000000
  | 7, 28 => 0x254408000002420400000000000000003081000000000000000000008000000000500000000028000000001000000000020000000002000000000000000000014000000820000000021020000000000000000000080000000000000000000100000000000000000000000000000000000000003000000000180000000010000000000a000000000300000000008000000000400000000040000000000
  | 7, 29 => 0xc000000c204000000000100000000018000000000c000000000a00000000000000000000000000000040000000000000001610200000000020000000001000000000060000000000000000000000000000008000000000000000000000000000000800000000040000000006000000a10200000090810000000000c0000000004000000000300000000008000000000c00000000080000000001
  | 7, 30 => 0x70810000000000000000000060000000003000000000000000000000000000000a000000000200000000000000000000400000000080000000002000000000100000000008000002c204000000000400000000000000000000400000802020000000002000000000080000000004000000000400000000020000000002000000000040000000002000000000100000000008000000000000000000020000000000
  | 7, 31 => 0x800000384080000000002000000000000000000028000000000c0000000004000000000200000000010000004840800000000060000000000000000000200000000000000021a2040000000003000000000180000000010000000000000000000010000000000800000000080000000008000010110200000000008000000000c00000000000000000003000000000080000000004000000c2040000000000
  | 7, 32 => 0x8000002840800000000000000040102000000000180000000010000000000a000000000200000200810000000000000000000040000000002000000000000000000010000002c204000000000300000000020000000000c0000000000000000210200000000020000000000400000000020000000005000000000100000000014000012a204000000000500000000008000000001000000000020000000003
  | 7, 33 => 0x8000000000c000000000a000000000100000000000000000000000000000020000006102000004a88100000100408000000000000000000020000007081000000000140000000000000000000000000000020000000000800000000000000000004000000000000000000014000000000200000000030000000000800000000140000000008000000000200000000000000000000400000000060000000000
  | 7, 34 => 0x4a881000000000040000000000000008410200000000018000000000400002022040000000000000000000100000000008000000000200000000030000000001800000384080000000006000000000300000808810000000000c00000000060000000003000000000080000000004000000000800000000030000000000800000184080000000002000000000200000000008000000000c000012a2040000000000
  | 7, 35 => 0x2800000000040000000002000000000400000000018000000000800000000080000002102000000000080000000000000000000a000000000000000000018000000000400000000000000000000000000000080000000010000000000400000000010000000001800000000080000000006000000000000000000018000000001400000000040000000003000000000180000000014000001c2040000040102
  | 7, 36 => 0x280000000008000000000a0000000000000000000180000010400000001420400000000030000000000000000000040000014204000000000300000090810000000000000002022040000095102000002008080000058408000000000800000000010000020080000000000040000000002000000a102000000b0810000000000800000042040000000005000000508100000000008000000000a0000040102
  | 7, 37 => 0x800000000080000000000000000210200000000020000010040400000000000000000001000000000000000058408000008020200000000000000000000800000000000000000006000000000300000000008000003840800000802020000000000000000000180000000010000000000000000000000000000001800000000040000000000000000000400000000000000000001400000000020000000001
  | 7, 38 => 0xa00000121020000000000000000000080000000008000000a102000000000100000000014000000000800000000050000000001800000000080000000006000000000200000000000000000000400000000080000000000
  | 8, 0 => 0x100000000014000000000a00000000010000000001000000000140000000004000000e1020000005081000000000080000000002000000000400000000000000000000800000000000000000005000000000080000000004000000000800000000030000001081000000000140000000004000000000000000000018000025440800000000000000000000000000000100000000008000000c2040000000003
  | 8, 1 => 0x800001004080000000008000000000500000200810000000001400000000040000000005000000000100000000008000001c2040000000005000000000080000000004000000000400000000010000000001800000584080000000004000000000500000000000000000000000000000060000000003000000000180000000000000000000a000000000100000000008000000000000000000000000000000
  | 8, 2 => 0x2000000000000000000000000000000200000000008000000001000000000060000000002000000b0810000000000c000000000200000000010000000001000000000100000000008000000000300000000000000000000c00000000080000000005000000000080000000008000000000800000000020000000000000000000000000000006000000000200000000010000000000c00000000020000000005
  | 8, 3 => 0x2000000000080000000006000000000100000000010000000001000000000080000000001000000000200000048408000001c20400000000030000000001000000000040000000002000000000100000000028000000000800000000040000000001000000908100000000008000000c20400000000030000000002800002544080000000002000000000100000200810000000000800000000080000000000
  | 8, 4 => 0x8000001840800000000020000000002000000000100000000008000000000a000000000200000000028000000000000000000040000000002000000000080000000008000000000400000000000000000000000000000140000000008000000000200000000010000000000c000000000600000000030000000001000000000100000000006000004010200000000008000000000400000000020000000002
  | 8, 5 => 0x200000000000000000000600000000000000000001800000000000000000006000000000500000000010000000000800000000020000000005000000708100000000000000000000200000000030000000001800000000140000000004000000000100000000008000000001000000000040000000002000000000080000000014000000000a000000000100000000010000000000400000000020000000004
  | 8, 6 => 0x1800000000080000000006000000000100000000000000000000c0000000002000000e102000000000180000000014000000000600000000000000003081000000000140000000006000000000200000000028000004840800000000080000000004000000000200000000004000000000a00000000010000000002800000000080000000002000000000200000000008000000000800000000080000095102
  | 8, 7 => 0x9081000000000080000000008000010110200000000008000000000800000000000000000003000000000100000404408000000c204000008410200000000020000000000800000000000000000002000000000180000000000000000000000000000050000000000800000000080000000006000000000500000000020000000000c0000000004000000000300000000020000000000800000142040000000004
  | 8, 8 => 0x200000028408000000000600000000030000000001000000000040000000002000009510200000000000000002840800000000060000000002000000000000000008408000000000400000000010000000001000000000080000000004000000000100000010810000000000800000000000000000005000000000100000000000000001c204000000000200000000010000000001000000000060000000001
  | 8, 9 => 0x200000000000000000000a00000000040000000002800000000080000000006000000000100000000010000000000c00000000060000000002000000000100000000000000002420400000000010000000001000000000040000000006000000000000000000020000000000800002022040000000003000000000080000000000000000000a000000000300000000018000000000800000000040000000005
  | 8, 10 => 0x2c2040000000001000000000100000000008000012a2040000000005000000b0810000000000c00000000000000000004000000000180000000008000000000600000000010000000001000000000080000000008000000000100000000010000000000000000000060000000000000000000180000000014000000000a000000000400000000010000000000400000000020000000001
  | 8, 11 => 0x1000000000000000000006000000000000000000010000000000c000000000600000000040000000002000000000080000000002000000000200000000028000000000800000000000000000001000000000080000000000000000000400000000020000000001000000000140000000008000000000000000000018000000000c0000000000000000000200000000000000000000400000000040000012102
  | 8, 12 => 0x280000000010000000000600000000020000000002000000000100000000002000000000400000000008000000000800000000080000000002000000000280000000008000008020400000000010000000002800000000080000000008000000000200000200810000000840800000000080000000000000000000180000000000000000000a0000095102000000000100000000014000000000a0000000001
  | 8, 13 => 0x28000000000c00000000080000016102000000108100000000008000000000400000000000000000000800000000000000000006000000000400000000008000000000c000000000a00000000020000000002000000000040000000000000000000200000000008000040440800000000020000000005000004a8810000000000800000000080000000001000000000100000000004000000000a0000000000
  | 8, 14 => 0x100000000006000000610200000000008000000001400000000040000000005000000000080000000010000000000200000000030000000002000000000000000000004000000000500000000000000000000800000000080000000000000000000100000000008000000000200000000020000000000800000000040000014204000000000200000000008000000000c00000000080000000003
  | 8, 15 => 0x1000000000080000000004000000e1020000000000800004044080000000002000000000200000000018000000001400000000040000000003000000000200000000014000000000800000161020000007081000000000100000000008000000000300000000008000000001400000000080000000002000000000080000000008000000c204000000000200000000018000000001400000000080000000002
  | 8, 16 => 0x1000000000140000000004000000000200000000008000000001400000000040000000002000000000180000008408000000000000000000020000000000800000000080000000004000000000400000000020000000000c00000000080000000004000000000100000000004000000000a00000000000000000001800000000040000000004000000000000000000010000000001000000000020000000004
  | 8, 17 => 0x86881000000000040000000004000000000200000200810000000000400000000020000000002000000000200000000004000000000a000000000200000000010000000000800000000080000000004000000000280000000008000000000000000000030000000002000000000140000000006000000000100000000010000000000c0000000000000000a10200000000000000000000000000000000000000002
  | 8, 18 => 0x800000000040000000006000000000000000000000000000001400000142040000000004000000b0810000000000800000000080000000001000000908100000008408000002420400000000040000000001000000000100000000000000000000400000000010000000001400000000020000000000000008088100000018408000000000a000000000200000000010000000000c00000000040000000005
  | 8, 19 => 0x4000000000200000000010000000001400000042040000000002000000000000000000008000000000000000000020000000001800000000100000000008000000000300000000008000000000c00000000080000000002000000000080000000014000000000400000000000000000001000000000140000202204000000000100000000010000000001000000000060000000004
  | 8, 20 => 0x14000012a2040000000001000000000180000000004000000000200000000000000000002800000584080000000004000000000200000000010000040440800000000060000000005000000000280000100408000000000a0000000005000000000080000000000000000000000000000020000005081000000000100000000004000000000500000000010000000000c00000000040000000004
  | 9, 0 => 0x80000000004000000000200000000010000000000800000000040000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_656 : ∀ i, 656 ≤ i → i < 665 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 656 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 665 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2055 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 2048 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2055 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))) (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520))))) (range_split (range_split (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048))))))))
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
private theorem z8_944 : ∀ i, 944 ≤ i → i < 958 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 944 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 958 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))) (range_split (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880)) (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 58 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 58 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938164791709228322202320896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [11, 6]⟩, ⟨.and, [11, 3]⟩, ⟨.and, [9, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101027__k11_aux

theorem PEqualNP.Outside.V_meta_101027__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164791709228322202320896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938164791709228322202320896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101027__k11_aux.upper, PEqualNP.Outside.V_meta_101027__k11_aux.lower⟩
