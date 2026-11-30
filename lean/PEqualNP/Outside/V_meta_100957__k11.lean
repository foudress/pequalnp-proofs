import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100957__k11_aux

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

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xeccceccca000a000c000c00000000000eccceccca000a000c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0a000f0f0a000ff00000000000000fff0a000f0f0a000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccf0f00000ff00c00000000000fffcccccf0f00000ff00c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcecccf0f0a000ff00c00000000000fffcecccf0f0a000ff00c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_111
def pairsG : List (Nat × Nat) := [(13, 77), (14, 46), (15, 47), (15, 79), (34, 98), (35, 99), (38, 46), (38, 102), (39, 47), (39, 103), (42, 46), (42, 106), (43, 47), (43, 107), (44, 46), (45, 47), (45, 109), (66, 98), (67, 99), (69, 77), (70, 102), (71, 79), (71, 103), (73, 77), (74, 106), (75, 79), (75, 107), (76, 77), (78, 79), (78, 110), (96, 98), (97, 99), (100, 102), (101, 103), (101, 109), (104, 106), (105, 107), (105, 109), (108, 109), (108, 110)]
def r1sG : List Nat := [13, 14, 15, 15, 34, 35, 38, 38, 39, 39, 42, 42, 43, 43, 44, 45, 45, 66, 67, 69, 70, 71, 71, 73, 74, 75, 75, 76, 78, 78, 96, 97, 100, 101, 101, 104, 105, 105, 108, 108]
def r2sG : List Nat := [77, 46, 47, 79, 98, 99, 46, 102, 47, 103, 46, 106, 47, 107, 46, 47, 109, 98, 99, 77, 102, 79, 103, 77, 106, 79, 107, 77, 79, 110, 98, 99, 102, 103, 109, 106, 107, 109, 109, 110]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [78233086013026, 42946574246446, 111218938162786]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2af6e4df
  | 5, 0 => 0x7dd88e6e2e84daa0
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000cccc0000cccc0000cccc0000ccccff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0f0000000f0000000f0000000f000cccc000000000000cccc00000000aaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3bc42d8885
  | 6, 0, 0 => 0x3d9886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc001fff00037763ffef83f81fc0fc73879c3cfc03801c00f0000003ff03686edb32dfffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe557fff69bf776fffefc3fa9fd4fe73af9d7cfe43aa9d54f9be556fff6769eedb32dffffff2ab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 7 := by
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

theorem low_111 : Lower dom_111 roots_111 goal_111 7 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (20, 84), (21, 85), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (40, 56), (41, 57), (44, 60), (45, 61), (45, 109), (48, 56), (49, 57), (52, 60), (52, 116), (53, 61), (53, 117), (68, 84), (69, 77), (69, 85), (73, 77), (76, 77), (76, 92), (80, 84), (81, 85), (88, 92), (88, 120), (89, 93), (89, 121), (100, 116), (101, 109), (101, 117), (104, 120), (105, 109), (105, 121), (108, 109), (108, 124), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [13, 20, 21, 24, 25, 28, 28, 29, 29, 40, 41, 44, 45, 45, 48, 49, 52, 52, 53, 53, 68, 69, 69, 73, 76, 76, 80, 81, 88, 88, 89, 89, 100, 101, 101, 104, 105, 105, 108, 108, 112, 112, 113, 113]
def r2sG : List Nat := [77, 84, 85, 56, 57, 60, 92, 61, 93, 56, 57, 60, 61, 109, 56, 57, 60, 116, 61, 117, 84, 77, 85, 77, 77, 92, 84, 85, 92, 120, 93, 121, 116, 109, 117, 120, 109, 121, 109, 124, 116, 120, 117, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [58469089367096, 111175988492372, 111176123168845]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3fdf7dce
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30303030303030303030303030303030cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000330033003300330033003300330033008888888888888888888888888888888b0303030303030300000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2358d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7037f39e7ffffff00000fff000ffe00f00fc0fc1fe0f8f3803ff9c36c8ecb5950c703700000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5d75fff39e7ffffffa2147fffa00ffeb8fadfe5fdffeafaf3a5fff9c76c9ecb5955d75ffa2147
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (20, 84), (22, 86), (24, 56), (26, 58), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 46), (38, 102), (40, 56), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 98), (68, 84), (70, 86), (70, 102), (74, 106), (76, 92), (78, 94), (78, 110), (80, 84), (82, 86), (82, 114), (88, 92), (88, 120), (90, 94), (90, 122), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [14, 20, 22, 24, 26, 28, 28, 30, 30, 34, 38, 38, 40, 42, 42, 42, 44, 44, 48, 50, 50, 52, 52, 54, 54, 66, 68, 70, 70, 74, 76, 78, 78, 80, 82, 82, 88, 88, 90, 90, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [46, 84, 86, 56, 58, 60, 92, 62, 94, 98, 46, 102, 56, 46, 58, 106, 46, 60, 56, 58, 114, 60, 116, 62, 118, 98, 84, 86, 102, 106, 92, 94, 110, 84, 86, 114, 92, 120, 94, 122, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [85891467065428]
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
  | 0, 0 => 0xffc0007fff80380fe01fc01fe1e3c7800fc7e46601dde30de700336ee63be57fffffe000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea4cffffae7d4fecdfe51fe9e3c782bfd7e56657dde32de72af36ee67be57ffffff508b46
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(13, 77), (14, 46), (15, 47), (15, 79), (20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (38, 46), (38, 102), (39, 47), (39, 103), (40, 56), (41, 57), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (45, 47), (45, 61), (45, 109), (48, 56), (49, 57), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (66, 98), (67, 99), (68, 84), (69, 77), (69, 85), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (73, 77), (74, 106), (75, 79), (75, 107), (76, 77), (76, 92), (78, 79), (78, 94), (78, 110), (80, 84), (81, 85), (82, 86), (82, 114), (83, 87), (83, 115), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 98), (97, 99), (100, 102), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 120), (105, 107), (105, 109), (105, 121), (108, 109), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [13, 14, 15, 15, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 38, 38, 39, 39, 40, 41, 42, 42, 42, 43, 43, 43, 44, 44, 45, 45, 45, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 66, 67, 68, 69, 69, 70, 70, 71, 71, 71, 73, 74, 75, 75, 76, 76, 78, 78, 78, 80, 81, 82, 82, 83, 83, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 100, 100, 101, 101, 101, 104, 104, 105, 105, 105, 108, 108, 108, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [77, 46, 47, 79, 84, 85, 86, 87, 56, 57, 58, 59, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 46, 102, 47, 103, 56, 57, 46, 58, 106, 47, 59, 107, 46, 60, 47, 61, 109, 56, 57, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 98, 99, 84, 77, 85, 86, 102, 79, 87, 103, 77, 106, 79, 107, 77, 92, 79, 94, 110, 84, 85, 86, 114, 87, 115, 92, 120, 93, 121, 94, 122, 95, 123, 98, 99, 102, 116, 103, 109, 117, 106, 120, 107, 109, 121, 109, 110, 124, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [100189426573908, 49716148713518, 78199229593685, 57296060113720, 47671153677368, 111287657639522, 55157166787896, 99085620044628, 78457934264404, 100292304458850, 47413676226606, 115832170894904, 91496416751444, 78199397824589, 49664406413870, 85895778809948, 118877419885624, 47517124540462, 47670367631458, 60607479767598, 56467132992824]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 181
  | 7 => 1670
  | 8 => 1179
  | 9 => 62
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe9cdffcba9df6b9032f8e08a
  | 6, 0 => 0x4c68bc324b5ddd1b4a722e714a4026af4a219f00496e207348401b454713d67947022a4744a1d4f3441ee50343fef2f74346252741a5d81440628d063ac814093ab1c221386e5ce63701c37135aeaaf634e3dcaf33530b4d3211281830d6b87e2f40d9a02f20ca2a2e47e6f32cdff24c2c0753bf2841108f246bf6d5227f91d7226a25fc20bda9d51fc38fb41d633a601ce117df1b363e011a2fc7fb1a1aea64194644c41826aeb817f6bf5a17c1076b16a6f98a1697420c1689663013fd8407133958aa11cc76e70fce64420cf95e9b0cdfe9350afd6ddb0af80ebb0a5c09f509adeeda09925fae09480535089d18870549c06c04a43e4e03eb20ac01c6b552
  | 6, 1 => 0xadf4fb33abf512ffab9d519faa4dd8f6a632c59ea564fc6ca0a35733a035da68a035b9909ddb6f969c2076fd9c10e4039bf890259af4a253987d4f70964db5df93c13eca93810ff39120ba9f8f3d1d678f122ead8ece897f8ead95518cf978fa8cdb9e198c9b60248b72df238a3b499b89997383874ac22a85b60a3882e3f6ce829d247a81cf94a3816a23fc81688fdc806943d27ff3c7527abd5a7a79c0850c78c10bcb789afcba77a6a45775b99ee172ddb3b56747b99c6695fd5f65c52a70625ad8f061f71ba260cce5f6601bba915fd23ad55e0cd01e5ab6fbef59bfba9c594311d4591270ca56654e8f546cde844f30967e4ec0c3434d94b7174d7172ea
  | 6, 2 => 0xffa6533ffed3f6a6fcef3ac7f8668596f83c762cf6c955dbf491dbe0f490ecd5f332014bf207aa31f19eeec4ec7e8c0aeba1261eea48a910e86049dbe7e853bce7ac0757e704dad0e5a9c753e34971ffe088c4aadf4548b4dd4cfec5dd418858d791e070d618592fd5b0a034d356563ad12d4ba0d08418cecab14746c8a01c90c7c79299c44d9194c405e489c34f7e96c333a278c1bdee8fc18e893ec001035dbc8cc38db9f81189b96108cfb7ede1d0b761248fb5c54178b3d276a7b36cc8c7b1fa92a4b1c02771af9a3d50af8a6babaf322db4
  | 7, 0 => 0x998f671098f4acd097f32020975d7d209717e680940c29209380fd4092e377c090bc32608ff05a508ec05ad08d25643089a90f10891d3ec0863fbfc080ed28007c812d807b3f6a5077c039807778738076ca8b507689f950758499e072f7f9a06eb86ba06eb5efe06931115067fba6506702c4b0630f1ee05f4b6be053fd1390538722e052b3200052519cc04c8ed3704c274a2048b09aa0484cc9b0453a716043937500409a9b203b66013037b898702e3c52702d6b59702af43b602a5da0702741778027125bd0268c7ad02225ac90218019b0210f54d01d9bbc601c8edaf01c0a2e70104198300e3454100ca600300bd3370008cadbf005a07ef002483ea
  | 7, 1 => 0x149189b6146ac20b13f370721385109f137d159a13525e1412e3be4f124bebdf124b489e12373fbc1217d21811bef23911b81b06118dea88117e74511105c6a51101aadf10ffcc9c10cb24df10c2f505106f59aa1063ffc61059e5a610215d4f1019c3b40f9bb3750f51ff090f3ec5f50e9ae28d0e7231730e6fa2b50e41ea2f0e150fb00de89fb60ddfc2d80d69f8b30d3721ed0d314a0d0cebf57e0ccb350e0ca67d530c902a490c7135af0c51f0e90c27589d0c18f2de0bda75390bd97f010bcbc8620b9faaee0b9a2f320b918e6c0b4507a70b37ca880b35b8ad0aec1de60ad0f4b90a8910280a6e173a0a4627ff0a448bfe0a43a2c80a35e04f09c70349
  | 7, 2 => 0x1e4bb9171e42d59d1e2997161e14bd7d1e0e51b91df8bd821df2033f1de50b0d1d48f2521d3c2d0e1cf51ab41cd9d5571cbc460c1caf01861cadccc41c71e4881c1b4f211c0da5871bf9dfd31bf5e1041baa94c31b6db82a1ae869901abab8251aa030a61a8ed1bd1a8af6b41a1c587a1a05dbac19fed26a19edad7f19a37236195e111b193520121931313f190d62d619011df9188ddd571874ded01823ad1117f3691517e67a6017bf34b4179f56e0178e88c9175808f01666cf1b166030cc1656649f165248d91651f184162a77ff15e1007b15c96317157da31b1549c6d4153e33c3153bfe3615383566152e3375150382cc14e9bf2214e04d8314a27132
  | 7, 3 => 0x268b5817265d76572650a4c82634f4c42604191425fbf88525ea264325c807b925be996725b8ea7e25615580254d36b0252a219f252993fe251ff9a0250a137524d1ae5b24a7126b249ed5922490f636246cacb82457c973241e76af23dc85f723daaaca23daa7b423ae3ad0235fd2db2304fb0d22ee679722cbbd5722bed46022a62f722290d028228314d1227764612273fc402272eecd22508b892182218f2180fbc12175bda5214a7dcd20d44a1520b904b820ae554020a9d5a3208cfc252086e9f02078117a205b4efb205258932014f6c6200418632003596b1ff036351fdd55ed1fb56d7a1f53d4e01ef8e0651ed15e401ec773911e8a09ba1e502afe
  | 7, 4 => 0x2e4893422e44bd4a2e2d98992e2bc1752e1b1a982e17c79a2df7d7e62dd1e7c02dcef4e22d9f33e42d62ead42d457aa52cd9ad822cc663a72cbc7aba2c76e7bc2c6d3d172c5b9b5e2c46766c2c1954252c0bc31d2bf013192be875e42be83dee2bc41b672bba257a2bb3d4342bb16ccb2b92157d2b8c9e672b6264c42b57f9062b57d14a2b4fb9e82b46e2812b2ee6b12b03cfe62adb17f52a9d14172a994cca2a7f57d22a6230c02a23497e29e348752931c02928fb3b4428f77bf628e7344628a985ec28727a44285c4dd9283e3326283e12892822d25f28124cda27db75e527daf61927c49a3a278a5c5027848d53274327e3273ffb7f26bde4b62690bff9
  | 7, 5 => 0x3904278738b4604b386bca8c386169bc3846089136c2c61036b585e236ae2358367e9fd2366f70bd365c1b033652973f364a85543633f71235e429ae35d8f16f35d2ac5935a094a8357ec456357a787a356bab403524f82634dbcbf634b1ebf2347febe2347ab70e33af252d33aaa62733a2557d335a973e33444f003315346132efd1de328181fc322ea5913204fa4d31fa49f931b11721318250eb3164e7e8313877ee3104722e30fc9c9530ea050630e893b330c1874830be633530773b9f305d900f301b0d462fce003c2fb9dcdc2fa77c282fa1bc442f8cd8d72f45eb3b2f3605002f2ce4cc2f20ca2a2edc79862ea3725f2ea2529b2e8eee022e5e8733
  | 7, 6 => 0x448c154e446036eb4424224d440e2e5c43f9addb4361a93f4357b9f7434e2aa4432daa8d42abbf97429614b6428bfec142652395424d1e51422a4e4241ebe01041dca50e41c1df4a41af5a8141add908417fc0944128b85840f555e240ace5ed407c88214062af3140383abf3f61959f3f521db63f0ca2f23ef440913ecaee313e9a097c3e7a741d3e4b1ee13e43a00d3dab0aa53da1925e3d6d90453cabcc2d3c766e513c763adf3c7613233c74cccf3c2e3a943c1464d73bf15eaf3bdd40a63bcf2e143bb7bdcc3b8dcaae3b7d12d03b56b80b3b3596cf3ae7c3353a5f686b3a5a8dcf3a15bdcf39cae2fd396b9b11395d73d2393e297539260b2a390fcfdc
  | 7, 7 => 0x4f7e7cf44f3dc68f4eddeff44ec9c2a14ebea1d94e50438c4dec75334deb8f024daf738d4d993b704d3320ad4cdeec904cd089404cafc42b4c83a5fa4c68bc324c350c634c34361f4c1276ec4bf6ce9c4be803844bcddd2b4ba9c4c84b49022a4b38e61c4b04e2a14af7ca634abd17144aa582d64aa167104a77870c498c6bec4982a83a4974c047497468f2496f69e7496638ed495d7fa149597aea494dc8ea493fe198492d7257491384b748eba98648d1af474890b207485b9b8f484b38dc48471d1647cdac8a47bfe513478b049c4776b23b472b46ac46ef871d468b8dc14685813f4634331745e23fe94598f8e745791cda45553f88450e38bb44a83e89
  | 7, 8 => 0x59fde2ca59e6eac659c7dc1a59b96e77593190ac5913de895913636a58990b0c586e969a5821f3d65801c42a57efe95c57bd690357896fd05785f1eb577cac4657070c4f56fefd6556b3e7e056b3893556a319c956832d6156650c99563011c75627727b55e8acb955e5f96d55deb7e255d15a3455999c04556ef3b35566d9d9554d3e5654ff352254ff0d66548765b65476faa3546c8100545a9bac5442c47554357bce5410e65d53fe502253e2c52953ba0d83537e628e533f520a533d8a49529eb8125283bea7522f72ed521abe4551f84f4f51f3d5ae51bceae6516870d5511e7b2550ffbcde5025c54b50163bdf50145d9c4fc893494f9b58fd4f9572af
  | 7, 9 => 0x62f9466b62e9a1cf62d1bbfe62c2cbd06261d50e6236c44d62369c9161f1b53461c56d4a61c4ca0961b8fef361b2090b61a5612861a49db96145a5536105ed176062d4eb603d677f60171ebd5fe8db155fd6473d5f7e12cc5f57bf115ef28c9d5ece81bf5ec9502f5ea479365e849fe05e84028c5e21f32a5e0501665dfd2e695de5ef405ddd122b5d81b6995d7c42285d448e255d3e28165c8581a55c7829765c6f06355c5e381e5c4423e25c13b8715c09abb45bf9ce315beec3b25bc1c96e5bb5aa935bac8a5f5b5bdba75b2f385c5b21f82e5b0e71645ae63bb05ae54a305acaf7bb5a9ac02b5a82492a5a659f515a51b0685a518d535a3f1ea55a25d205
  | 7, 10 => 0x6cf2899a6c8448876c543ca86c3955c36c0ef7276bc734426bb9b00a6b73e6246b606f4e6b34f9f16b2975c86b12ba756b04a4196af397156ad8341f6acac4746a9942516a77507169bac97769840b4f68e1c6ae68c92074687dea2568631a7e67fe436467f50e07679e9220679d2e7c6782860067607f7d673ef015672a9d2f66fe057966fc8cd366e9484066991e53669225b2662ec624662772626623482a6609cdbe6602c52a66028f3c65fb578f65a550f965a3f96a657a267a6566451d655390656524d4b46522b22b6520fc5c650c1ec564e7d4c564e4a61b64ccd9fd641f14036401096263e7f16763d7187c63d02d0763a10d956370652b630a18df
  | 7, 11 => 0x7907e91678af36c178975718787a557c786ac26e785591a8783dceec77f5cd5477805b8c77658d67774daf8576cf6a3a768628ac76658cb37664c19b7603029975ae762f759330d2758401bd7570a5497567283f7516bf66750cc31e7480cfe8746f70fc746f14e673fad5ba73a2ad45731dec597318b35072bf372772b66a1272a0694972226be5721be5d9720a9f8c71f0a60171ee1d66718e1014713c407e70f0696570dfdc7e70dab2b370d40c7e70abd6ca709b34bc708c04e0705a60a2705096567047e444704013f5703d20ac6feafa706fe36aab6f2fc79b6f0d31046ee49ddb6e93a4626e295eb96dff6f096def1a866de78ef06dc9ac696d2c8b80
  | 7, 12 => 0x82649a208168d1ec8159c9f08141899c80c26a0880b062338094519480761e007ffa9d427fefb15a7f880dc17f7740317f6653577f0d5c5f7f0c73637eeebb767ebd748f7eb5b3787e8f65687e89b94e7e5e499c7e5bbcb07e36f1407e1641fe7e09bf007e0913087e0543c57dc3de7e7d996a0c7d7fd5b67d7f39fa7d78da657d58310d7d573e807d3b79e17d17b4527d0a8db37cc503b47caee35a7c8e66227c5e952b7bfd909a7bf5e21c7bf4613e7bd4fcb57b92d5907b6994847b4e4f277b4e07a07b3f20127b35cfc17b2cdee67b286e4b7b2246947b205a2c7b0f8c157b040a537af6e92c7acfe91f7ab75ba97a9af9cf7a11fe8b79f31e187911f3f0
  | 7, 13 => 0x89fc154189f3052f89d827e989b5f810898c180c897e9e5c896d434e8959ec9e8951777288f3d1a288eb1ddf88ddddb188dc4f8288db1f0e88d88a2d888951478874acec884a06e7880cee8687ef607b87e6404787c8eeca875cc5a7875bae1686e9adc286d4761386d2dcde86a6bff686a577988698f625868e9052868b433b868ac88b867d885d864f6fe985caad4c85ad787d856d995c85325e868505c93884c88668848f9194847892e484554d61841b5931841b1ca4840328a083fc51d983d55b4e83bdb7d783b3d10983a36f5383a1def0839770f68395fa12838fa9fc8386b1e2836a57f88338b34d8322bf5c83134f6282c7909582af60f18268524c
  | 7, 14 => 0x95cf48e895774b2a95738f3a94b8725694b45690943f0d8693e5cbe993dbdd1893c53f13939971f693646bf0928f374992581d029254013c9213dceb91d10b0191a1805b919a97cf91945fd99148ac6d913fc5b29113a2ba910866ae90fc68cc90faa97290f27a0090e37b6190c20f4b909eb996907f14049079741d903084ac901e67d38ff1716e8feda4478f89be728f7116658f4736618f156fc48ebddac68e446f9c8e112fb38df3f5888deb1aab8dde53a18dc931fe8dc54ae68da15e9c8d8fe7568d4c72af8d391bff8d0962348c8f94688c4661908ba7fbe18b7232308b4ec28a8b34b7658b313f378b05909f8b02c9b08ac96ee18abe55c88a11c345
  | 7, 15 => 0x9dede79d9dbfc3e49db3b2ca9d94ea5e9d68ba619d65f69e9d4c36309d2030b59d1992669d0baa739d0b531e9ca4ddc49ca0039b9c9face29c6c5b109c60dd669c542b6c9c4501d19beccdd89bab27c59b8ef1369b6fb6219b680f909b6496b69b0e5f319b0d9c679adddd159a9a9c9d9a8db0ae9a5d01ff9a552cae9a3e72399a1f04419a1ae87b9a0adbb499ffa31e99f0740999d39a8b99cef8a799b1f7a499a96ef69997dd09998be1649966416899410154993a6305992c23bd991dcefd98f0df7498e7a1de98c5d5839876011e97fff7a597bb0c7997ad9c0c979656a297457b0a972ba97397047a5c96c3850396908a20965f42d8962e593b960ed426
  | 7, 16 => 0xaa1d5a1ca9be5ca7a999d69aa964a337a9497ebba948bfcfa8dc3fafa8338574a7df69cca7a52599a78f31a8a76b286fa7506f60a71f4004a6a8f0bfa6971700a696b787a67bea5ba66ecf14a6672961a626a7f1a610798ba5fb676fa5ecd2b1a5df2d46a5b70c88a541e7aea52edc54a5131d6fa500c3e0a4cde5cda4a9a228a47572e7a454e127a3cd5518a3c6529da355d875a323c780a3120dc9a2feb719a2d4b0bba23cb56ba1f04adca1d49452a1c4a359a1bba7cca17419bfa13bc272a1237ddaa0c97d86a0801229a0761805a024f5469fdc60179fc3045b9fac8b849f473ef19f215fbd9ef5815a9e9ddfd89e9bcccd9e6b8d929e57715f9e1e2fe6
  | 7, 17 => 0xb21132e4b1d82ae6b1c24a7fb17be717b16d63a3b151df95b12b8a76b0f0de3ab0a26912b0a24d24b08c44deb06b73f1b03607c1b032b5edb00e470fb0040d53afe89d7eafdf39f1afc067caafb0dd90afa095e0af7c2f46af667fe5af473628af2f0684af2ac814aef18a41aedc33f9aec2a81daeac7f4faea20834ae322b3fae320383adf88a58ade8777fadc0bf04adbefb81adadf1bbad3a037dad3007c6ad062a91acf8b329acf5c393acc4bd5cac9d4b7eac65e7a8ac5bd2c7ac52b293ac523555abf13d3aabd1ae2fabc91156abc4f88bab8d39dcab54532fab4a57d0ab40e85fab392a54ab2b35feab1e6490aafa63baaaf7b587aa95e791aa85986b
  | 7, 18 => 0xbb424277bb3418a8bb08f23ebace1b3bbaa00935ba7e2584ba51b58ab9ff00ceb9d3c315b966b376b9344ae2b9012b50b8c36772b89a4bd5b84bc6d0b7fe05cdb7b5fe2fb7ae08a2b7abe818b7a1f54db78e6097b777c4cfb761248fb754e947b739b4d9b71603e4b6fad843b6b87180b6b77083b6a0808bb69bac16b5f18713b5f12616b5f03dbbb5ece8e1b5d99231b5a4d64fb5a3bbd3b57b861fb574d8fab55bb435b54488cab537b285b5179399b50cda0bb4eb239fb4cd11d0b4acccbbb48a66c7b45d2689b43b05b8b413a0f0b3cdb8f7b363f10bb2e5cbcfb2df2d80b2de4f3db2d0ee38b2b73e45b2b65ccfb2a1d77eb28ace4bb24ac5edb2115aa0
  | 7, 19 => 0xc5abc950c57678aac5688aebc56630fac55a2346c54c0438c53766f3c506b13dc4e86bb0c4a1cf13c47e3942c47709d4c46b04dbc45af3f8c3ec82f8c3246cf4c2dee86bc2ac82fec24e5a2fc214691dc1ef4465c1e6d52bc1cd4310c18604b2c17e92afc16ce0f6c1609695c10ff2eac0c99b53c0aad342c07bc497c05b82abc047c27ec00391debffe1095bfee87bcbfba1f23bf96f89dbf83f7c1bf7ad17dbf4c849dbf3fd4d6bf2d29afbf16cc31bf071140beb062d7be14056cbdd2b3b4bda6d551bd816734bd67066dbcf52ed7bcd86f7ebcb499b3bcab394cbc7c18cebc6486b8bc5c52a1bc346a2ebc1a0e58bbc864ccbbc3745abb8b5491bb70eca8
  | 7, 20 => 0xd045cd86d02833bad008803ed0070b00cffcd5c1cfdb168ecfcce651cfb91ec9cf8088dccf1008b0cf007eb0ced100d5ce9b3c12ce85770ace2a00c4ce143b7dcdf4766dcde4a846cdd53e1bcdd1fc9ccd97494dcd88a925cd7b9949cd679067cd3d5fe9cd2dcdf1cd203388ccd6c374ccb0796dcc88d239cc669e25cc63f5ddcb9de560cb82671bcb761153cb7526edcb308965cb214f4fcb03894cca4e20e1ca148ff1c9e68fbfc9c9b956c952a32ec945605bc90df1b9c8c84686c8844109c871f6cbc8677298c861f688c813aa97c80901c9c7e7b523c7d6f5bac7d6cdfec7ac598cc6745f39c639282cc61e73d1c5c6048cc5c0a6e7c5ba0898c5ae8edb
  | 7, 21 => 0xd9ec8cf9d9c529f5d9bfbde0d98405e5d969bdaed9541a87d92f797bd8c49050d8c02ba6d8b3a6c1d8ab8c6dd85153c2d8233b4ed7b762f6d79fc674d74fbb92d74b9fccd73a597fd72631afd723b091d6e6c563d6cf9d79d6cee20ad69cffafd69cd7bbd66a4724d654ba97d64c5e49d63f6913d633f60ad5fe0f03d5c22955d5669d3bd56132d8d4e71ac7d4ac1b9bd4a27a0dd4550fcad43ee6d4d42cda16d40d082cd3eace02d3e51f19d3c8e790d3984e2ad30e7a80d2f06e18d2b03036d25ed2d9d240b5b8d23315a7d22c0c31d1b12bfdd17678aed168923cd15ac8aad14c61b5d130158dd0f9b3c2d0e5cc5ed0d10c6cd0c9ffecd0af28cfd0563805
  | 7, 22 => 0xe330be7de24d3f82e243d4c0e2269ec9e2134819e1e899f6e1db59c8e16b748fe163807ae144e1cae13c0a65e123dac1e0f8803fe0f0d7fce0d06929e0a04c60e02fe6a6e02ea024e01c9ac7dfdd4bbcdfc005fcdf75648adeea97d0dedfcd84dede61eadebaa27bde83f0e0de6b731ade635fcdde50faa1de495e59de1a2cf5de096a95ddf1c139dda7b50cdd8c6fafdd749ccbdd23eededd1950dedcc11cffdc9f5b07dc9a3549dc8abbcedc3e8f5edc203b73dc198727dc185a64dbef145fdbb49797dbb46fdbdba99926db8b9fa6db8828b0db80ec10db57c61adb424db0db321b75daf1cd85dae8fa02dab1d0d2dab1a916da222d67da208f12da17b84a
  | 7, 23 => 0xec953893ec63bf3bec1a55b1eb795483eb7388ebeb6727f9eb477ce2eb31f22aeb10593eeaf3ab7dead661acead19e9beab89a10ea993233ea86bbddea72a264ea4dbb54ea267ae4ea010cc7e9d6bf0ce9d5f3dbe9d2a346e95de944e92cd22be8bdf12de8b96856e8975068e875cb50e8314373e7e1bd1ee7889a4fe776ca17e776c717e7759e87e73c13c8e6e9c486e6cc7cd7e69c1567e67c1493e603d098e5e5d6b4e5d3c32de5ba54d6e5abbc3ae592816be56d3d5be5661d35e52a800ee4fa7372e4d7559fe4d3fea7e4cb9d88e4b06ecde485ba91e435a3c2e43165f4e42b15fce3fec1e6e3fe676ce3e115d3e3d9d697e3d48edae3aa4360e36e83d1
  | 7, 24 => 0xf665e77af6650233f65f197bf64e45d9f6495ee9f5ef30d3f59c2682f55246cef51b9b1bf4f61812f4dc82a0f4cad83af4c4b163f4b52652f4a87c20f494a606f48dc47df4752f4af4737d4cf4216b0bf41d8411f3e928d1f3e0c51df3d3eb8bf3340a00f31cbe89f2a5904bf2967310f264f621f26323a3f25056e8f1fdc921f1fa5ccff1ee5b8bf1e5d68df1e57f38f16413b5f0f52b22f0e6f45bf0c94cbff0af8180f008d9a9efd58197efaf3afbef3c85c6ef2bee39ef189e53eefdf988eeedbd98ee9f484bee667abeee5ea42fee5c41c7ee587d50ee0f2c2aedc280a3edb5ee6dedb1d2a7ed4b5bdbed36b700ed0991efecfb6a2aecc76811eca7257e
  | 7, 25 => 0xff7013abff6b44a2ff68985bff5593b2fed01455fe9888c1fe8e9fb3fe6a0aaffe3e28e3fd3b8b21fd1e2335fc792c06fc72b043fc6a6169fc5978d2fc38c45cfc09642efbb3eaeffb9fd784fb7b65c8fb70e3a1fb50a668fb4c067bfb48fb2efb44f4a7fb3c0fc5fb3a3182fb394d56fb0291e7faa06856fa7ade33fa51a22ffa16eee0fa0eb0fffa0e9511f9ff19d6f9fb3edcf9a492cff992519bf973ffa9f9573119f95093e6f93ef3d4f905cab7f8e643b8f8d54773f8bf6ecff8b68fc1f8aa079bf87c35dcf85763bff7b57b24f7aedcd5f7ae3510f7a0f4e2f7a09d8df7826cdbf766e720f75ce064f75b0221f6eebc07f6be1b59f6ba9977f6819ca5
  | 7, 26 => 0xffef333fffed5e5cffdf9f6affd52eb8ffcd14e3ffb09ff9
  | 8, 0 => 0xd1f0d050cd5cba30ca67d530c96cc030c8c6ab90c7be21b0c773f860c5d09e50c51f0e90bfe0a830b0609310af4c63f0abeb7b10ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109d68ccf09b19a350958a75709362f25090539cd08f35af207db97c807c4f17b078c230207778738074f5184072f7f9a072b442106f8520306eb5efe069910f8068a02260630f1ee05dedabf0542e9eb05133d1404c06354048b09aa0449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c0029f3d030225911702211b0c02073845012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x1bfa5e071b7a5e6c1b5837d81b2c93f61b23c1681afe2ed51ac0a6871ab270b81a8a871e1a69146e1a19358c19d9378519adf713198c7073194af0fa19056fde18f6971718d249fc1884162217beeb92179e9253168f19c115ecdf7b15c9f8f41526407d14e4c6381472a59a1467593814577e26143b447a13e03d4013b9b2991398ef50137f559c13741cbf13525e1413172ba712afea601297dbf8127e084312125046120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc118dea881134d98b10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f4b63b70f3ad1d20f0eb80d0ebf39420e5a47ce0e0815b50dcb36fc0dadfa5a0d82bce40d3268a6
  | 8, 2 => 0x2a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e22993b03c294880552946da27292cd5a028f77bf628e43b1e28d33cda28c7ba93283e128927b71d742795f4ba2788a41f2770017727335ae826e82b0126bb1858263c19f42629e4ba2617efd52603f20d25b8ea7e254a64ef252c39f925050bbd247c3e7f24582c842406283b23c8f7f123771c9922cbe4a522a83ace224ab559216a7a5e211ed87820fe59dd20e76f1520d53b2f20d44a15209f67772073dbac20413c611f6c42e51f598dcd1f521a9e1f3737ef1f233dd11f1de2f31dedaf2f1d6cc1251d48f2521d29cf891d12c60c1cf51ab41cca14431cb620801c4f9d401c429a3b
  | 8, 3 => 0x36c21e2336b8da2f36703f893670394336650291360eea82360b263135d682b2357b3705351f28e7351a71ab3517af4534fa3e9534f241283415ef49340a2dc333fa8a6f33af252d3396ca933380ffa73320e7c3330fd5ca32f7a626326090e2322fe9df321af59831caa44b31b1172131a90883316d48f4316461b0315b8c383157935130f8a76830ef0df930be63352efb36e42efa42272ee480802ed6cecf2ecb0af82eaf12402e8161812e5e87332e5ad0f42e4d59812de250752dc2dfc42d9c2f0a2d85324f2c76797b2c6d94d32c6412602c54b4db2c1b908a2c07c3d52b7606152b61d0852b57d14a2b1fd4852adb030f2a92cbe42a7f57d22a709c15
  | 8, 4 => 0x44a1f9124464ac9d4424224d43ef3faf4328eb01431145a443007ac442a966054273a13c4210a9cf41f729fd41dca50e41a5e610416b83fa4129e34b41082a1640fbaa5140cb005240bb7374404f1c0b404bf1994005044c3ff68f7c3fb6052e3f96d4a93f6bf1183f2f8ff33ea9d6383e95daab3e8e344a3e70b6583dd5d1c13dc259163d5b38783d421e443ceb48163c82caf53c5a87423c5548163c1a0eb13bef7fd43b6409d33b6203c23ac240543ab903833a93fdb63a5d6d8d3a4adc8f39def1f939b9f00639b5888339a40a0839a231d33958a0f3394fb8b4392c4c5d38e1339038b59803386f3fd637db8c59379bce5137839df337599ab23758d8c1
  | 8, 5 => 0x52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f651b693ab5184b1505169f3c250a4bc874fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44eca5aec4ea4dd984ddd2f934d8b8bdc4d625a1e4d1f0d0a4d0926484c976bcf4c3413564c197ce34beff0934bb054c54b8bd0864b7de2204a46c8134a3e1242498946894982a83a4979bcf24974c047497468f248c49ed04881287348729a87485d335648262bfc4824f9f147fa03ff47aa8650479eb2bf475dbbe84747e7a84729fcca4719203d46a7880d467d24f3466ebc01465f8381462e36a1462a81b7460f732745c4a49d455186bb454ab35b451c491b44fac76444cc3312
  | 8, 6 => 0x61c4ca0961aab76f619d587e615fcb7161437d3a6123ef47611f4c9560de9ed7606bdc575ffebdc45fe8db155faa0f485f42f66a5f0aed525f0070025efc72495ed814615ec4e5225e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c4f4d0e5c19f3645c09abb45b642e405b4549cd5b104e755b0a368f5b0107145abc8ed05ab1743c5a659f515a3189ca5a04d7e258d9d41758afec95582c6ced57b36da457897d185709eed656fefd6556f6dacc56e8bb2356bc14ea5627727b55b5695755b0691a555817c954faa4b654b439e8548865cf547a381d52ffcd5b
  | 8, 7 => 0x6fe334a96efb5b9c6ecdba586ecbe70b6e9f6f316e99fac66def1a866deb298d6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916bd100ab6bc50eb06b6945db6aad1ab56aa6156169a020e96992b6f76990f250698745fb696c7d4d6905f1de689a8b93686b79bd6820446d67fe436467fd978d67c38335679d2e7c670c27f966a00faf668492776633c4bb661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665386bc5650d0185648b31c7642c250c641f1403640b0b2163edca6b63e0daa36379968f632cf89862e4a82462df2e226256236e623d59bb61cbcfb8
  | 8, 8 => 0x7c6652a27c5139427c35fc257c29ac4f7bf5a68f7be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4dbe1a7a4a86af7a11fe8b79eed83c79eac4a4796de2c778bbf1df789c2ad6781bbe887806fb347761408c775fe21d7703944876f5200b768084537656ba3b7610422375f5044775ae762f75a33844757c98e9757993917546e97a7506df3b744b2fc67433b9e77432ac4a74202eff741e585273f2d57473e2a59b73d6544573c806ee739aba4d72f0848b72973ea3723112c2722f1a60716e180b71219ea570c409cc709f29e0709007b3706ee5426ffb47d66ff842d26fe72bac
  | 8, 9 => 0x890870db88f3d1a288d9bf0888895147887fc317887d9a7e8836d17687d44ae6878f7c00873abcfc873a781286b12f5d869920c38679d8ee866a8faf863e8dca85e9baae85d3cf8785a5fba685618e7785096e7584cb225e84a4eb09848e733984833e2e84554d618379858d8338b34d8335bccb8319792382bdd06b82912c538245fc6c81cb3c7181a96b4a81825f16817a4a498160916380f8674380bf2f29808328c380761e00805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677f19460a7f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7e1a41d17ddf8e827dc3de7e7dbe67387d8efbe07cd1c3137caee35a7c9d6db9
  | 8, 10 => 0x980b9786973ed5bb971b78fa971576b396f806e596bfd52d9676bde9961097e395f6170295beaa369575775e9501a085943c37c0942285489415222e9403e07a93ef512a936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76920cf37f9176e311916cbbed913ca0a890bff9e990bdf75290bb5efa909eb996904481bd9016997d8fd5b8278fac9e2b8f7e85b78ebcff4e8e53f6198e51afca8e446f9c8e2a5d028d8d8c8c8d7d2b808d7050208d6196138d0962348cf9d90f8ca08ee28c11d1b58bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38addefd28abc432d8a59084f8a31c07589e55ab8896c6154891d8b73
  | 8, 11 => 0xa6132c8fa5e1048ba5b90342a5979a20a595d4a4a54897d8a53e5d47a51d260fa5131d6fa4c972f6a4b1058ea4219285a3a5a005a2dc573ea2bcd0bba2856c09a250b03aa23a47c4a22ad984a1f93924a1798e48a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f9d36f59f7083209f665d639ed6f20d9eb0b8559e7fde839e6b37349e57715f9e3da5289e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cc887c49c702a6a9b2729919af4a6149ac5a49b9a6fb1559a24df759a1f04419a1ae87b99f3538199e605dd99a889eb9980045f99601a5b99563c299953801d98a02c33988a940b9856c76d
  | 8, 12 => 0xb270e6dfb21132e4b1b9b89cb1835a13b12b8a76b0ba412eb0a24d24afe6373aafb0dd90afb0ccd5af18598aaedf1bd4ae42d19aae320383ae13f666ae0204a9adeac070adb40031ada8e087ad3efc7bacf5c393acd12ef0ac905a35ac857047ac6a2aeaac36fad4ac0707d9ac040c56ac03c689abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1ab31a285ab24231eaae6729eaaab0016aa83b7faaa0ea173a9dcb0daa9873909a8b166afa87d0737a86d7689a854886da850758ba8249728a7d86a90a7d6ccb2a7b45779a7a52599a7a34756a787170ba7451c10a7325707a729c84aa707e295a6ca2c42a6c36e48a69ea38aa641cd3d
  | 8, 13 => 0xbe447e4cbe3cff8dbe33af47be28080dbe137c31bdadf2e6bda79e73bd919daabd343ab3bd29a123bceb6dddbcd86f7ebca76cc7bc61b383bc493651bbe65413bb73ec4ebb314856bb004d94baf6b536bac7e909ba7e2584ba6412eaba5dd02cba51b58aba193071ba0fad65ba0d321fb9797ea2b94a71c2b9344ae2b917cd8fb91526ddb8acea46b8a6039ab893fc46b873dd03b7f3667ab77b7096b777c4cfb7304f88b6e81122b6c6f64cb6b87180b6ad522db64c94f2b6074455b5f3d32ab5c96880b574d8fab4cd11d0b4bc9425b428e0a8b3a73663b398956eb38bd90ab36f1e86b359fd8cb3491b5db3294770b2fefee4b2f97e81b2eae545b2840b19
  | 8, 14 => 0xcd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77ccf611f9ccaea0ebcbc2a3a1cb9ed109cb644391cb4cccc0cb0bf4d2caea6e3dcacc134fcaada87dcaa8a944ca5fb61aca4e20e1c9c2ec3ac95ae30ec93813c2c9317ce4c88e04d1c8056c20c7d6cdfec7a1eb60c78ef939c74fc98cc665ab70c65c11b6c5d12534c5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c4724e40c401c7bcc3fbbc62c3c94e1ec397ce49c3951c46c35c2706c31a71ffc2938dd3c2797b39c24a4dcbc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c05ae385c01f313fc007f3c7bffa6377bf604b5fbf45b7d7bf043721be91cc00be9151c1be46a967
  | 8, 15 => 0xdd2676c2dcdb46dbdcae7700dbfc84aadb9cc1d4db6181a4db22e5a3db1f1e4fdb194a79db1011a3dac79d07dab1a916da67937eda3e4308da3bba91d980a4dad96314cbd92f797bd909a4cbd8bf007fd8a058a1d886ad6cd866e599d85153c2d8233b4ed76b586dd7575791d744e4e4d7202886d70629ebd702bf77d6d9413cd64c5e49d6069045d5a17579d5785759d56e1b5dd54d50f2d4f48d21d4e71ac7d4a43cbbd4950c5cd46d5c29d4029aa7d3c19d67d3360f72d3261dd9d303e22ad2ef6187d2ef3c3dd292fa8ed220727dd134612bd0cad57cd0a04b2ccfe6e6c3cfe6bf07cf7e006acf2bfc21cf0f4546cee4c0d7ce88a557cdfdc547cd8669b3
  | 8, 16 => 0xe98519f3e955a311e90c618ae8975068e815afe5e7b46f4be7a23e5ee79942e3e7919837e7489cb8e7484ecae6dd75bfe6c9add1e6b6c017e6666fb2e646e807e60659a2e5ca1755e5b9d19ce5b3348ae56d3d5be548998ee5439b84e4fa4eb6e4f1973be4ee52bee4c3df4fe48b24f7e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e25122e0e24d3f82e1daa23be1b418c1e18cd7c5e145aa89e144e1cae11b01c6e0ad28e6e079795be052c65fe02ff8c6e0183b01dffc3c88dff6d8e6dfdc66f4df995cf2df80c0bcdf7e4a35df752a01df632782df3590d5df333469df3041e7deea97d0ded08536de635fcdde2301cdde1a2cf5ddcd7784dd836026
  | 8, 17 => 0xf8213c27f81e769cf7e6f7f4f7e43a7df7cc7253f7705476f6ba45b7f6b1a46cf65a6128f649ea54f5fca222f5d284e5f589f083f50052a3f4eb2b32f4e5aef1f4a87c20f43ab31cf42190f3f412b20ef3f7ad9df3e99500f3af6996f2d80fa1f2d2750bf2cdd8a2f29d48ebf2806609f2721ab8f2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0f52b22f0ca0198f0c94cbff02010b5efced22eefa70086ef8f5aa1ef83ac5cef602a22ef56e089ef463ff4ef3c85c6ee9ef714ee936416ee5c5056ee43f5cfedc89cd9ed4cb68ced235708ec4d3744ec49cb77ec02065ceb9a0147eb6e52dfe9ece1f0e9c11186e98d012e
  | 8, 18 => 0xffdc5800ff42f187ff1600c5fea82cddfe9888c1fe2600bafe1aa226fe120a71fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fcd07d12fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb692170fb443382fa3b72c5fa15893bf9305a69f886cad6
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d593211467593813753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffccccc00000000fffccccc00000000fff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000ffffffff00000000ffffffff00000000ff00f000ff00f000ff00f000ff00f000fcfcccccf0f00000fcfcccccf0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ccccccccccccccccccccccccccccccccffffffff000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffcccccc00000000ffcccccc00000000ff00ee00aa00aa00ff00ee00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xaaaaaaaaaaaaaaaa0000000000000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ff00ff00aa00aa00ff00ff00aa00aa00cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa00000000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 3 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8fcfcfcfcfcfcfcfc00000000000000000000000000000000ffffffffffffffffff00aa00ff00aa00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ccccccccc0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f00000000000000000f0f00000f0f00000f0f00000f0f00000
  | 0, 4 => 0xf0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ccccccccccccccccc0c0c0c000000000aa00aa00aa00aa00aa00aa00aa00aa0000ff00ff00ff00ff00ff00ff00ff00ffff00ff0000000000ff00ff0000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xff00aa00ff00aa00ff00aa00ff00aa00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccccccccccc0000000000000000ffff0000f0f00000ffff0000f0f00000
  | 0, 6 => 0xffffaa00ffffaa00ffffaa00ffffaa0000000000ffffffff00000000ffffffff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fff00ff0000ff00ffff00ff0000ff00ffffeeeeeeaaaaaaaaffeeeeeeaaaaaaaaf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0eeeeeeee00000000eeeeeeee00000000
  | 0, 7 => 0x55555555555555555555555555555555eecceeccaa00aa00eecceeccaa00aa00ffffffff00000000ff00ff0000000000f0f0e0e0f0f0a0a0f0f0e0e0f0f0a0a0ccccccccccccccccc0c0c0c0c0c0c0c0cccccccccc00cc00cccccccccc00cc00ffaaffaa00000000ffaaffaa00000000a000a000a000a000a000a000a000a000
  | 0, 8 => 0xf0f0f0ff0f0f0f00f0f0f0ff0f0f0f0ffff0000ffff00000000ffff0000fffffff00000f0f00000fff00000f0f00000fff0aaa0fff0aaa0fff0aaa0fff0aaa0ff00ee00ff00aa00ff00ee00ff00aa00aa55aa55aa55aa55aa55aa55aa55aa55f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5
  | 0, 9 => 0xffffaaaaffffaaaaffffaaaaffffaaaaf0f0f0f0f0f0f0f0f000f000f000f0000000ffff0000ffff0000ffff0000ffffff00ff00f000f000ff00ff00f000f000ffffeeeeffffaaaa0000000000000000a0a0a0a0a0a0a0a0000000000000000033333333333333333333333333333333fffcccccfffcccccfffcccccfffccccc
  | 0, 10 => 0xffccffcc00000000ffccffcc00000000cc00cc00cc00cc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88ffffcccc00000000ffffcccc00000000ee00ee00aa00aa00ee00ee00aa00aa0000ff00ff00ff00ffff00ff00ff00ff00ccccccccccccccccc000c000c000c000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 11 => 0xff00ff00ff00ff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaa55555555aaaaaaaa55555555aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00a000aa00a000aa00a000aa00a00000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f00ff0fff00ff0fff00ff0fff00ff0fff
  | 0, 12 => 0xf0f0f0f0f0f0f0fffffffffffffffffffccffcc00000000ff00ff0000000000ffff000000000000ffff000000000000cccc3333cccc3333cccc3333cccc333333333333333333333f3f3f3f3f3f3f3ffffaaaaafffaaaaafffaaaaafffaaaaaffff0000ffff0000ff000000ff000000cccccccccccccccccc00cc00cc00cc00
  | 0, 13 => 0xa8a8a8a8a8a8a8a80000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555000fffff000fffff000fffff000fffffaaaaaaaaaaaaaaaa8888888888888888af00af00af00af00ff00ff00ff00ff00fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 14 => 0xfffff0f0fffff0f0fffff0f0fffff0f033333333ffffffff33333333ffffffffffff0000f0f00000ffff000000000000ff00ff00f000f000ff00ff0000000000cccccccc88008800cccccccc88008800a0a0a000a0a0a000a0a0a000a0a0a0000303030303030303ffffffffffffffffaa00aa00aa00aa000000000000000000
  | 0, 15 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00ffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333fff00000fff00000ff000000ff000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3aa88aa88aa00aa00aa88aa88aa00aa00
  | 1, 0 => 0xff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00ff00cc00cc00ff00ff00cc00cc00cccccccc33333333cccccccc33333333a0a0a0a0a0a0a0a0808080808080808099999999999999999999999999999999
  | 1, 1 => 0xaaaa5555aaaa5555aaaa5555aaaa555500ff00ffffffffff00ff00ffffffffff55ff55ff55ff55ff55ff55ff55ff55ffcccccccc00000000c0c0c0c0000000000fff0fff0fff0fff0fff0fff0fff0fffcccccccc88888888cccccccc88888888ff00fa00ff00fa00ff00fa00ff00fa0000ff00ffff00ff0000ff00ffff00ff00
  | 1, 2 => 0xcccccccccccccccccccccccc00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff000000000000aaaa0000aaaa0000aaaa0000aaaa00333333ffffffff00333333ffffffff
  | 1, 3 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeecccc8888cccc8888cccc8888cccc8888ff00000000000000ff00000000000000ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff0033333333000000003333333300000000
  | 1, 4 => 0xffff5555ffff5555ffff5555ffff5555000055550000555500005555000055555500550055005500ff00ff00ff00ff00afaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafafffffffff00000000f0f0f0f00000000055005500550055000000000000000000ffffffffffffffffff00ff00ff00ff00
  | 1, 5 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0aa00aa00aa00aa00ffffffffffffffff5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5faaaaaaaaaaaaaaaaaaaaaaaa00000000eeeeeeeeaaaaaaaa0000000000000000fafaaaaafafaaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 6 => 0x88888888888888888888888888888888ffffaaaaffffaaaaffffaaaaffff0000ccccccccffffffffccccccccffffffffffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000fafafafafafafafafafafafafafafafaaaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 7 => 0xffffff00ffffff00ffffff00ffffff00ffccccccffccccccffccccccffccccccaaffaaffaaffaaffaaffaaffaaffaaff33333333333300003333333333330000ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffaaaaffffaaaa0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 1, 8 => 0xffccffcc00000000ffccffccffffffaaffffffaaffffffaaffffffaa55505550555055505550555055505550ffff0000cccc0000ffff0000cccc0000ccccccccffffccccccccccccffffccccffffeeeeffffaaaaffffeeeeffffaaaa11115555111155551111555511115555ccccccccccccccccccccccccffffffff
  | 1, 9 => 0xffffeeeeffffeeee0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f05050f0f05050f0f05050f0f050500000aa000000aa000000aa000000aa00ffffafafffffafafffffafafffffafafffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00cccccccceeeeeeeecccccccceeeeeeee
  | 1, 10 => 0xffffccccffffccccffffccccffffcccc50505050505050500000000000000000ffff5050ffff5050ffff5050ffff5050f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0afafafafafafafaf0000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 11 => 0xaaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000ffffffffffffffffcccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000fafaaaaafafaaaaa0000000000000000
  | 1, 12 => 0xffccffccffccffccffccffccffccffcc00000000ffffffffffffffffffffffffffccccccff000000ffccccccff000000aaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000fa00aa00fa00aa00fa00aa00fa00aa00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 1, 13 => 0xfffffffff0f0f0f0ffffffff00000000cccc0000cccc0000cccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfccccccccccccc0c0c0c0ccccccccc0c0c0c0cffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ffffffaaaa00000000ffffaaaa000000000000000000000000fffffffff0f0f0f0
  | 1, 14 => 0xffffffffccccccccffffffffccccccccffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffaa00ffffaa00ffff0000ffff0000cccccccc00000000cc00cc000000000000000000ffff000000000000ffff0000ff00ff00ff00ff00ff00cc00ff00cc00ffffffff00000000ffffff0000000000
  | 1, 15 => 0xaaaaaaaaaaaaaaaafafafafafafafafa05050505050505050505050505050505fff0fff000000000fff0fff000000000cccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0adddddddd55555555dddddddd55555555
  | 2, 0 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0055555555555555550000000000000000ffffa0a0a0a0a0a0ffffa0a0a0a0a0a0ff00ff00ffffffffff00ff00ffffffffffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0eeccaa00eeccaa00eeccaa00eeccaa00
  | 2, 1 => 0xff00ee00ff00ee00ff00ee00ff00ee00ffffaaaaffffaa00ffffaaaaffffaa000000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0a000a000a000a000ccccccccddddddddccccccccddddddddffccaa88ffccaa88ffccaa88ffccaa88ffffffffffff0000ffffffffffff0000aa00aa00aa00aa00aaaaaaaaaaaaaaaa
  | 2, 2 => 0xffffaaaaff00aa00ffffaaaaff00aa00a0a0a0a0a0a0a0a0ffffffffffffffffff005500ff005500ff005500ff005500f0f0f0f0f0f0f0f0f000f00000000000af00af00af00af00af00af00af00af00550055005500550055005500550055001111111111111111111111111111111155555555505050505555555550505050
  | 2, 3 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff0000000000000000fcfcfcfcfcfcfcfcfffffffffafafafa0000000000000000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a033333333333333333030303030303030ccccccccffccffccccccccccffccffccffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 4 => 0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffffffffffaaaa0000000000000000ffffaa88ffffaa88ffffaa88ffffaa88fffffafafffffafafffffafafffffafaffffaaaaffffaaaaffff0000ffff0000fafaaaaafafaaaaaf0f00000f0f0000050505050505050505050505050505050
  | 2, 5 => 0xff00ff55ff55ff00ff00ff55ff55ffff00ff00a000a000ff00ff00a000a000faf0aa00faf0aa00faf0aa00faf0aa00eeeeeeeeaaaaaaaacccccccc00000000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffaaaaaaaaaaaaaaaa0033333300333333003333330033333355555555555555555500550055005500
  | 2, 6 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a000ff00ff0fff0fff00ff00ff0fff0ffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0fffffcfc00000000fffffcfc0000000000ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555e0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a003030303030303030303030303030303
  | 2, 7 => 0xfcfcfcfcf0f0f0f000000000000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0ffff0000ffff0f0fffff0000ffff0f0ff0f0a0a0f0f0a0a0f0f00000f0f00000ffffaaaaffffaaaafffffffffffffffffffff0f000000000fffff0f000000000fefefefefefefefe0000000000000000
  | 2, 8 => 0xaaffaaffaaffaaff0000000000000000a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaffaaffaaffaafffffffffffffffffff0f0f0f0f0f00000f0f0f0f0f0f000005f005f005f005f005f005f005f005f00ffffaa00ffffaa000000000000000000ffff0000ffffffffffff0000ffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 9 => 0xffffffffffff0000000000000000000000003333000033330000333300003333f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0ececececa0a0a0a0ececececa0a0a0a0aaaaaaaaaaaaaaaaffaaffaaffaaffaaffffffff00ff00ffffffffff00ff00ffccccccccccffccffccccccccccffccff00000000000000005555555555555555
  | 2, 10 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00ff00f000f000f000ff00f000f000f000ee00aa00ee00aa00ee00aa00ee00aa00a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa00555555005555550055555500555555ffffeeee00000000ffffeeee00000000ff00ff00ff00f000ff00ff00ff00f000
  | 2, 11 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffff00ff00ff000000ff00ff00ff000000afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaffcfca8a8fcfca8a8fcfca8a8fcfca8a8cccccccc80808080cccccccc8080808000000000ffffcccc00000000ffffcccc
  | 2, 12 => 0xfffff000fffff000fffff000fffff000ffffccccffff0000ffffccccffff0000aa00aa00aa00aa00ff00ff00ff00ff00ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0aaaaaaaaa0a0a0a0000000000000000000000000000000003333333333333333ffffa8a8ffffa8a8ffffa8a8ffffa8a8ffeeffee00000000ffeeffee00000000
  | 2, 13 => 0x55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaa5f5f5f5f5f5f5f5f0000000000000000ffffaaaaffffaaaaffff8888ffff8888ffffffff00000000ffccffcc000000005050505050505050f0f0f0f0f0f0f0f0ffffaaaaffffa0a0ffffaaaaffffa0a0f0f0f0f0f0f0f0f0c0c0c0c000000000
  | 2, 14 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aafffffffffffffffff0f0f0f000000000ccccccccccccccccccffccffccffccffbbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeef0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffff00000000ffff00000000000000005f5f00005f5f00005f5f00005f5f
  | 2, 15 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00ffffccccffffcccc0000000000000000aa00aa00aa00aa00aa00aa0000000000ffccffccff00ff00ffccffccff00ff000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffff
  | 3, 0 => 0xaf0faf0faf0faf0faf0faf0faf0faf0f00ff00ff00ff00ff00ff00fffffffffff0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0f0000aaaa0000aaaa0000000000000000ffffaaaaaaaaaaaaffff000000000000f0f0a0a0f0f0a0a00000000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 3, 1 => 0xfcfcfcfcfcfcfcfcccccccccccccccccf0f0f0f0f0f0f0f0c000c000c000c00000005500000055000000550000005500333333333333333333003300330033000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f011111111555555551111111155555555f000a000f000a000f000a000f000a000
  | 3, 2 => 0xccccccccfcfcfcfcccccccccfcfcfcfc0000555500005555ffffffffffffffffff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0f000f00000ff00ff0000000000ff00ff00000000ffffffffffffffffff00ff0000000000afafafafafafafafffffffffffffffffffffff0000000000ffffff0000000000
  | 3, 3 => 0xccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffaaffffffaaffffffaaffffffaaff5555555555555555ffffffffffffffffffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fffffffffffffffff000f000f000f000ff00aa00aa00aa00ff00aa00aa00aa00
  | 3, 4 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaffaaaaaaffaaaaaaffaaaaaaffaaaa00ff00ff00ff00ffffffffffffffffffff00ff00ff55ff55ff00ff00ff55ff55ff00aa00ff00aa00ff000000ff000000eeeeaaaaeeeeaaaa0000000000000000ffffffccffffffcc00000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 3, 5 => 0xff00ff00aa00aa00ff00ff00aa00aaffff5555ffff5555ffff0000ffff0000f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00aaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 3, 6 => 0x5555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaacccccccc88888888cccccccc00000000ff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0a000f0f0a000f0f0a000f0f0a000
  | 3, 7 => 0x3333ffffffff00003333ffffffffffffffffaa00aa00ffffffffaa00aa00ffccffccccccccccffccffccccccccccffffaaaaffffaaaaff00aa00ff00aa00ffffffffffffffff000000000f0f0f0ffff0ff00fff0ff00fff0ff00fff0ff000f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0000ffff0000ffff0000ffffffff
  | 3, 8 => 0x33333333330033003333333333003300aaaaaaaaaaaaaaaa8888888800000000ff00a000ff00a000ff00a000ff00a000fffffffffff0fff00000000000000000000055ff000055ff000055ff000055ff000050500000505000005050000050500f0f0f0f0f0f0f0f0fff0fff0fff0fffcccccccc00000000cccccccccccccccc
  | 3, 9 => 0xff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa00000000ffffffff00000000ff00ff00afafafafafafafaf0f0f0f0f0f0f0f0fff00ff00aa00aa00ff00ff00000000000000a0a00000a0a00000a0a00000a0a0aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaa
  | 3, 10 => 0xf0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000aeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00ff00ff00f000f000ff00ff00f000f0ffff5555ffff55550000000000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033
  | 3, 11 => 0xffff000fffff000fffff000fffff000f55ff55ff55ff55ff0000000000000000ffffeeeeaaaaaaaaffffeeeeaaaaaaaaffffaa00aa00aa00ffffaa00aa00aa00fffcfffc00000000fffcfffc00000000aafaaafaaafaaafaaafaaafaaafaaafacccccccccfcfcfcfcccccccccfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0f
  | 3, 12 => 0x55555555555555555050505050505050ececa0a0ececa0a0ececa0a0ececa0a0000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000000ff00ff0000000000ff00ff00ffffffffff00ff000000000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 3, 13 => 0xff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000fff0fff0fff0fff0ff00ff00ff00ff00fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0cccccccccccc8888cccccccccccc888800000000555555550000000055555555f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a055445544554455445544554455445544
  | 3, 14 => 0xccccccccffffffffccccccccccccccccff00aa00ff00aa000000000000000000ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333cccccccccccccccccfcfcfcfcfcfcfcff0f0a0a0a0a0a0a0f0f0a0a0a0a0a0a0ffffffffffffffff00ff00ff00ff00ff
  | 3, 15 => 0xff55ff00ff55ff00ff55ff00ff55ffffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffa0a0ffffa0a0ffff0000ffff0000ffffaaaaffffaaaaffffaa00ffffaa00ffffffff00000000ffffcccc00000000a0a0a0a0a0a0a0a0a0a0a0a000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 4, 0 => 0x330033ffffffff00330033ffffffffffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff00000050005000500050005000500050005000
  | 4, 1 => 0xf0f0f0f000000000f0f0f0f0000000005055555050555550505555505055555ffffffffffffffffc0c0c0c0c0c0c0c000000000cccccccc00000000ccccccccffffffff00000000fff0fff00000000000005555555555550000555555555555ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 4, 2 => 0xfcfccccc00000000fcfccccc00000000aabbaabbaabbaabbaabbaabbaabbaabbf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000ffffffff0f0f0f0fffffffff0f0f0f0f
  | 4, 3 => 0xf0f0f0f0f0f0f0fff00ff00ff00ff00ff00ff00aa00aa0033333333222222223333333322222222fffcfffcfffcfffc000000000000000000005555000055550000ffff0000ffffffffffffffffff000000000000000000ccccccccccccffffccccccccccccfffffffffffffcfcfcfc0000000000000000
  | 4, 4 => 0xaaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f055555050555550505555505055555050ffffaaaaffffaaaaffffa0a0ffffa0a05454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000
  | 4, 5 => 0x333333330000000033333333ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f00f0f0f0fffffffff0f0f0f0fffffffffffffccccccccccccffffccccccccccccffffa000ffffa000ffffa000ffffa000
  | 4, 6 => 0xffffffffffffaaaaffffffffffffaaaafffffffff000f000fffffffff000f000ff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ffafffafffafffafffafffafffafffafffababababababababababababababababffffffff00003333ffffffff00003333ffaaffaaaaaaaaaaffaaffaaaaaaaaaa
  | 4, 7 => 0xff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff00000000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0acccccccc00cc00cccccccccc00cc00ccfffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00fa00fa00ff00ff00fa00fa0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 4, 8 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaaffffffffffffffff0303030303030303aa00aa00aaaaaaaaaa00aa00aaaaaaaaaa00aa00a000a000aa00aa00a000a0000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 4, 9 => 0xeeeeaaaaeeeeaaaacccc0000cccc000000aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffff000000000f0f0f0fffffffffffffffff00550055005500550055005500550055ffffa0a0ffffa0a0a0a0a0a0a0a0a0a0ffaaaaaaffaaaaaa0000000000000000
  | 4, 10 => 0xffffaaa0ffffaaa0ffffaaa0ffffaaa055555500555555005555550055555500ffccffccffccffccff00ff00ff00ff00aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000033333333303030303333333330303030f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0
  | 4, 11 => 0xffffa0a0ffffa0a00000000000000000fffffcfcfffffcfc0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a055555555555555555555000055550000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
  | 4, 12 => 0xfcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa0000000000000000eecceecceecceecceecceecceecceeccfafafafaaaaaaaaafafafafaaaaaaaaa50f050f050f050f050f050f050f050f0
  | 4, 13 => 0xffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000
  | 4, 14 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccfaaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffaaffaaffaaffaa0000000000000000
  | 4, 15 => 0xffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ececececececececececececececececffffffffccccccccffffffff0000000044444444444444444444444444444444ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000
  | 5, 0 => 0xffffffffffffffffffff000000000000f000f000f000f0000000000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000f000f00000000000f000f00000000000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffff00ffff0000ffffff00ffff0000
  | 5, 1 => 0xffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 5, 2 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fcfcfcfcccccccccfcfcfcfcccccccccffffffffa0a0a0a0ffffffffa0a0a0a0ffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffff000000ff000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fffffffffffffffffffffffff0f0f0f0
  | 5, 3 => 0xfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00ffffffffaaaaaaaaffffffff00000000ff00ff00ff00ff00cc00cc00cc00cc00fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 5, 4 => 0xffffffff00000000cccccccc00000000fffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa33333333333333330000000000000000ffffffffffffffffcccc0000cccc0000fafafafa00000000fafafafa00000000eeeeeeeeeeeeeeee0000000000000000
  | 5, 5 => 0xffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaa
  | 5, 6 => 0xfafafafafafafafa0000000000000000ffffff00ffffff00ffff0000ffff000022222222222222222222222222222222ffffaaaaffff0000ffffaaaaffff0000fcfcfcfc00000000fcfcfcfc00000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa
  | 5, 7 => 0xfff0fff0fff0fff000000000000000000000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00ffccffccffccffccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 5, 8 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f0f000f000f0f0f0f0f000f000
  | 5, 9 => 0xffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffffffffffffffaa00aa00aa00aa00
  | 5, 10 => 0xffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0000000000000000000000000ff00ff00ff00ff00f000f000f000f000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff000000ff000000
  | 5, 11 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 5, 12 => 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffffffffcccccccc0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000
  | 5, 13 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000ffffffffc0c0c0c0ffffffffc0c0c0c0fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeecccccccccccccccc
  | 5, 14 => 0xffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb0280902000501c060140100140400c02004005
  | 6, 0, 0 => 0x100b034010b400602c0e0b00d0040c60100b06c2b0a82960a01b09c0d0042660100b06c25004196010030600d09000602c0a0200108c00602c22020120840060100b06c2007c1e60740402c1c0200d60100b06c1a004196010030600d000176010160540d05000602c13020120440060100b0201000400603c0e0200d0040c6
  | 6, 0, 1 => 0x100b06c3c0480060740b0281b0200160100b06c3b0901960100b06c3b06417602c220203a08400602c390201209000602c22020120e00060dc0b0880804800601805034010d80060100b06c010d429602c340200d00400602c330281b0200060100b06c320041e60100b06c3103400602c13020300340060100b0bc2e034006
  | 6, 0, 2 => 0x10480180500400602c1b0340111c0060101b0200d004466010450140d0040060100b110050340060100b10c08034006010060140d0e00060100b0200d1080060100b06c410ec00602c220201209000602c0a06c080a80060100b06c200fc1e60100b06c0d100006010160540d0fc00602c220203e03400602c3d0bc08034006
  | 6, 0, 3 => 0x10060140d00400602c22020530480060100b148080340160100b06c5100419602c1b1400d0040060104f02c1b0ac2960100b0bc4e0340060101b0ac01134296010060140d090006010060140d00017602c4c09c0d0042660100b06c080484b60100b0800108c1e602c220203a0900060100b06c3b0644a60101605401124006
  | 6, 0, 4 => 0x100b06c3b0fc196010160540d0a800601061020600045f6010030600112400602c0a06c0117800602c1b0200d174006010060140d170006010030600d16c0061680b06c080340160100b1640d0040060101803401160006074040581503401602c570205615400602c2202012050006010030600d0fc0061500b06c080041e6
  | 6, 0, 5 => 0x100b1a4080340061501b1a0080040060100b00c4103400619c0402c1b0ec01602c660200d0900060740402c1b0c40d60dc6506c080480060740400c180340160100b0ec0108c1960101b020640040060100b06c0118c19602c2205412004006010620180503400601016054120040060100b06c200a81e602c1b0ac010d8296
  | 6, 0, 6 => 0x2c22020730900060100b06c2b0902960100b06c2b0a4176010160540d1c80061c40402c1b08001602c22020120007060100b06c200786f60101b1b80d0040061b41b0200d00400601003060120040060100b06c080346c601005034011ac006010060140d0fc006010030600d0a80060100b0bc150340060100b06c2b1a8296
  | 6, 0, 7 => 0x100b06c7900400602c22020121e00060107706c0200400602c22020241d80060100b06c3c0340061d41b0201200400602c220203e0480060100b070080340060104f02c1b0801e60101b080011341e601006014011240060100b06c3b0a819602c740201200400602c220bc080480060740b088080482460100b02408034006
  | 6, 0, 8 => 0x100b0bc081800060f4610200d0045f60100b06c0820000602c1b080010d81e601016034011fc0060100b0200d0047e605815034010d800602c0a06c080040060740401805034016010030600d1f40060100b06c7c03401602c0a06c080900060100b06c080047b602c0a06c080001760100b10c080480060107a0140d004006
  | 6, 0, 9 => 0x2c1b0200d004866088080482413400600c18034010d800602c22048241780060100b06c2b0fc2960104f02c1b0ec1960101b0ec011341960100b06c0d0048560100b06c3b21019602c3d1380d0045f601006014120040060100b06c080344b602c830201209000602c1b02082004006010060140d0a80060100b06c2b204296
  | 6, 0, 10 => 0x100b06c8c00419602c0a06c080fc00603c1b0b00d0040c6010060340122c00602c1b0ec010d819602c130208a0440060100b0ac0108c2961500b024080340060100b06c200901e60100b224410340060100b06c2007817602c0803401220006010870200d004006010160540d090006010160540d00017602c5702056090006
  | 6, 0, 11 => 0x2c1b020012400060101b0200d23c0060104f0180503400602c080482423800602c2202012234006
  | 7, 0, 0 => 0xb06c9c020120040070000b08808048010005f70000402c9b06c080340070001d0100b06c082680d70009902c220200d0a80070000402c1b020242600070000402c0825c0108c0070000402c080904908c0070000425808034012540070000406c082500d1340070000402c1b24c011241970000402c1b0200d0902670009203c1b0200d0040c70000b02012004230d80070000402c1b020411240070000406c0d1784d244007
  | 7, 0, 1 => 0x403c1b0200d0a80070000406c080482a1340070000402c1b294080340070000402c1b0200d2900070000402c930340108c1970000402c1b0345e0001770000b15c1b020011240070000406c08034a31340070000402c081040d08c0070000402c1b2880d0041970000402c1b004761780070001d0100b06c0d0ac0170000402c1b0200d000a170000402ca0034011785f70000402c080349f08c007000042780b06c08274007
  | 7, 0, 2 => 0xad0740402c1b0200d70001d0100b06c2c0340170000402c1b034ac1780070000402c1b020012600070000402c1b0b00d2ac0070009902c22020120040070000402c1b0200d000aa70000402c080044908c0070000406c61034011780070000402c1b034241780070000b06c08034210d80070000b06ca90200d0d80070000402ca8014011240070000402c1b0200d0042670000429c1b0200d298007000041dc1b06012004007
  | 7, 0, 3 => 0x402c1b020122cc0070000402c1b020012f0007000bb02c1b0200d0040070000402c1b2e80d0040070000406c08004761340070000402c1b02012000b970000b06c082e0b70d8007000042d80b06c080340070000b020b5004230d8007000042d01b0200d2ccb270005402c1b020011240070000402c1b2c4410340070000402c1b0200d2c00070000428008034011345f70000b15c080340108c007000af02c1b09cae004007
  | 7, 0, 4 => 0x413c0b06c081d80070000b06c0830c010d80070000b06c660200d004007000043080b06c080340070000402c1b0200d3040070000402c1b020c0004007000042fc0b0bc080340070000413c0b280080345f70000402cbe06c080001770000403c1b020120040070001d0100b06c080343f70000406c080344d0001770000402c08034bd0900070000402c1b0208a0fc0070000406c011245e1340070000402c1b0200d078177
  | 7, 0, 5 => 0x403401178231340070000b088080480108c0070000402c1b02049000707000670100b06c930340170000406c08034ac1340070000402cbe06c080900070000429c0b06c081240070005402c080340108c0070000406c08034241340070000413c0b06c491780070000b06c080340131c0070000402c1b034011780070000402c1b0200d0901e7000043180b0bc080340070000402c1b0200d3140070000b3101b02012004007
  | 7, 0, 6 => 0x1d02c1b0200d0a83670001d0100606c080340170000429c0b0200d08c0070009202c1b0b00d0040c70000413c0b0345e08c00700000010030600d0040060100b06c05048010001980000406c080344d330007000af02c1b09c0d0042670000432c0b06c0d1780070000402c2f020050340070000402c830200d0900070001d010ca02c1b0200d70000402c1b0200d3240070001d0100b06c150340170000b06c08320010d8007
  | 7, 0, 7 => 0x413c0b06cce0800070000402cd40340134c0070000402c1b0200d000d270000b06c08034d10d80070009202c1b0200d0fc0c7000d00100b06c080340070001d0100b06c080349170000413c0b06c08034cf70000413c1b020491340070000406cce080011340070000402c030200d0fc0070000402c08034230007070000402c1b338200041e70000402c1b0200d0041e70000402c1b020cd0340070000402c1b0342b0a8007
  | 7, 0, 8 => 0x402c1b0482b0040070001d02c1b020120043670003702c1b0200d0d80070000413c08034231340070000402c1b034013640070000406c4e034011340070000402c1b0200d000d87000d702c5706c080040070000402c1b0b00d0a8007000040dc1b058080340070000402c1b0200d000d670001d0100b06c08124177000043540b06c080340070001d0100b038080340170000402c2f0200d1580070000402c0e0200d2ac007
  | 7, 0, 9 => 0x402c1b034010d40070000413c1b034df1780070000402c1b3780d0040070001d0100b0200d08c177000042fc16034011780070000b3741b0200d0d80070001d0100b06c080349f70000413c0b06c4e0340070000402cdc0200d004007000db02c1b0200d0040070000402c1b020da1a82970001d0100b06c0825c0170001d0100b06c080904970000402c1b020972ac0070000b06c08034380d80070000b06c0d0fc5e0d8007
  | 7, 0, 10 => 0x1b0200d0fc4d0d80070000402ce506c080040070000402c1b0540d0a8007000af06c27034011340070000402c08034e408c0070001d0100b0200d0902370000402c08034011600070000b06c080346a0d80070000402c1b0345c1780070000402c1b0b0120040070000402c1b0200d004e370000402c1b388080340070000402c1b0bc081240070001d0100b06c081040d70009902c220203a0040070000402c1b38401380007
  | 7, 0, 11 => 0x402c1b020600fc0070000402c030200d16c0070001d02c5706c08034017000e902c1b020120040070000b15c1b0200d1540070009202c0e0200d0040c70000402c4c0200d0001770000402c2f0200d08c0070000402c1b020120fc007000e80100b06c080340170001d0100b06c080044970000402c1b020551240070000402ce715801178007000042d01b0200d0fcb270000402c1b020ab124007000e62480b06c08034017
  | 7, 0, 12 => 0x402cf10200d0040070000b1941b048011780070000406c080345c1340070000402c4c0200d0900070001d0100b2a005034017000f002c1b0200d004007000ef02c1b0200d0040c70000435c1b020ee0001770000b06ced020010d80070000b06c082500d0d80070000402c1b3b001178007000043ac0b06c080340070001d02c1b020b50043670000402c08034ea08c007000040181b0200d0a8007000af13c0b06c27034007
  | 7, 0, 13 => 0x402c082501208c0070001d1500b06c080340170000402c22034241780070000439c08158011340070000402c0e0200d0a8007000043d00b06c080340070000435c1b020ee0900070000b06c3d020f30040070000b06c08048013c8007000043280b06c080480070000402c1b054120040070001d0100b0200d0042370000402c080345508c0070009202c1b020970040c70000402c082280108c0070000402c08034ab08c007
  | 7, 0, 14 => 0x413c0b39c081580070000402c1b3f0011780070000402c03020011240070001b0200d134910d8007000fb0100b06c080340070000402c1b034fa1780070000402c1b034f91780070000b06c080482a0d80070001d0101b034011784d7000040181b020120040070001d02c1b088080480170000402c1b020f80480070000b06c08034a30d8007000f702c1b048011780070000402c1b0200d000f670000402c1b3d40d178007
  | 7, 0, 15 => 0x402c1b03414178007001020100b06d010340170000402c1b0341f1780070001d0104f02c1b0345e70009202c1b020011240c70000402c1b020da0a41770000402c1b021000340070000402c1b020b50fc0070000402c1b020122440070000402c4c0200d0040070000402c1b3fc080340070000402c1b0342a3f8007000000100b06c3b0041960000402c1b020970a8007000d00740402c1b0345e70000b3f41b02012004007
  | 7, 1, 0 => 0xf706c08048011340070000402c1b035071780070000402c1b020da0902970000408808034241340070000402c1b0200d0010670000b06c08004760d80070000402c1b24c0d0a8197000044140b06c080340070000402c1b020492980070000402c0e020120040070000402c1b0345e0004a70001d0100b06c080347070000b28008034010d85f70000402d040200d0900070010302c1b020111240070001d010a702c1b0200d7
  | 7, 1, 1 => 0xb06c08034240d80070000402c1b0201227c0070000402c1b1380d4300070000402c1b0ec01178007000f713c0b06c08048007000d00740406c080344d70010302c080341108c0070000402c1b0210b0040070000402c1b0202a1240070000406c083f0011340070000402d0a06c080340070009202c080340108c0c7001091941b0200d0001770001d0100b06c080350870000b06c08034360001770000b06c011245e0d8007
  | 7, 1, 2 => 0x402c130200d0fc0070000b06c082d42a0d80070000406c08034141340070000413c0b43c080340070000406c080341f1340070001d0104f06c080344d70000b06c08034ac0d80070000402c0804823000177000040a01b0200d0fc0070000402c08034232980070000b15c1b0200d0a8007000044380b06c08034007001091941b0200d0900070000402c1b0200d07c1e7000d00100b06c080350d70001b18408034010d8007
  | 7, 1, 3 => 0x402c080482408c0070000402c1b4500d0040070000406c08035071340070000402c1b0200d44c0070000402c1b021121240070000402c1b0203b2100070000402c1b020b74440070000402c1b020bd1240070000402c1b0200d4400070000402ca80140d0a80070000402c1b24c120041970000406c080344d0004a70000402c1b020410480070000b03401178230d80070000413c0b06c083f0007000041dc1b0600d1f4007
  | 7, 1, 4 => 0x402c1b0200d0051c70005402c1b0200d0a80070000402c1b0203a0fc0070000402c1b0211b0340070000402c1b02001468007000af02c4c09c0d0040070000402c1b021190040070000402c060140d004007000042d01b02001124b270000402d18020241240070000002c22020120900060000445c0b06c08034007001160100b06c080340070001b020011244d0d80070000402c1b454080340070000402c080342a08c007
  | 7, 1, 5 => 0x402ca801412004007000080340108c4d0d80070000402c1b021210340070000402c1b021201240070000402c080351208c0070000402c08034bd08c0070001d0111f02c1b0200170000406c0d0a85e1340070000b06c22020120a80070000b15c1b020120040070004f02c1b020490d80070000406c080ec011340070000b06cce080010d80070000402c08034014785f70000b06c08034010d80070000402c1b47408034017
  | 7, 1, 6 => 0x402c1b034b31780070000448c0b06c410340070000b06c22020011d80070000402c1b0345e000b970005402c1b02012004007000044880b06c081240070004f02c08034230d80070000402c081800108c0070000406c08034df2980070000b06c4e034010d80070000402c080480108c0070001d0100b06c2f0200d70009902c22034011780070000402c1b0b80d0040070000413c0b06c080ec007000042d0080340108cb27
  | 7, 1, 7 => 0x44880b0200d08c0070000402c1b0200d4a8b970001d0100b06c082501270000b2803d0200d0045f70000402c1b020014a40070000403c1b034011780070000406c120045e1340070000402c1b0200d4a00070001d0100b06c080345570001d0100b06c082280170000402c1b0200d49c0070001d0100b06c08034ab70000402c1b0200d4980070000413c0b06c080352570000402c080352008c007000044900b06c08034007
  | 7, 1, 8 => 0x402d2e0200d0a80070009913c0b088080340070000406c08034b31340070000402c1b4b4080340070000402c1b020ae0fc0070000406c080344d000b970000402c1b0212c0480070000402c1b020120007070000402c03034010001970000b06c3d0200d000177000040a01b0200d27c0070000429c0b06c080480070009908808034011340070000402ce74ac080040070000402c1b0202b0042970000413c0b06c12178007
  | 7, 1, 9 => 0x402c1b0343b0041970000413c0b06d35034007000040a01b020011240070001d0100b00c080340170013402c1b0200d0040070004f06c08034df0d8007000bf05808034010d80070000402c08034014cc0070000402c1b0200d4c80070001b0f4610200d0040070000b06c3d0200d0900070000402c1b021310340070000402c082d40108c0070000402c1b080014c00070000402c08034014bc0070000402c890200d004007
  | 7, 1, 10 => 0xb06c3d0200d0040070013a0100b06c080340070013902c1b020120040070001d0100b06c080481770001d0100b06c08034a670000b39c08158010d80070000402c1b0200d005387000044dc0b06c081240070000402c08034014d80070001d40c0b06c080341170010302c1b0208a0440070009202c1b0200d2ac0c70000402c1b020730900070000b06c080345c0d80070000402c13020011240070000413c1b02012134007
  | 7, 1, 11 => 0x44dc0b0200d08c0070000402c080fc4908c0070001d0100b06c080342a70001d0100b06c080482470000402c1b0208a0a80070000402c1b0200d0fc2670000402c08034242380070000402c1b0200d5000070000402c220200d2340070000402c1b020120053f70000402c1b0200d4f80070001d02c1b034011783670000402c1b020124f4007000044f01b0200d004007000040a0080340108c0070000402c1b0213b034007
  | 7, 1, 12 => 0x1d06c08034011343670000402c1b0200d5180070001d0100b06c08035127001450100b06c080340070001d0100b06c08034bd70000b06c083d40d0d80070000b08808034240d80070000402c1b5100d0a80070000402c1b0bc080480070000402c080e80108c0070000402c1b0200d50c0070000b06c3d1380d0040070000402c1b0200d0014270014106c08034013c80070000402c1b008080040070000402c1b0203f260007
  | 7, 1, 13 => 0x402c1b0343f1780070001d0100b06c08048017000040dc0b06c080340070000402c1b09c0d0042670000402c1b021490040070000402c1b020ae27c0070000402c1b02012154007001091941b020fc0040070000402c1b0540d1c80070000402c1b020122ac0070000b06c083f0010d80070000402c1b0200d5201770001d0100b460080342470000b08808034120900070000402c08034230014770000406c0d0ac01134007
  | 7, 1, 14 => 0x402c1b0200d5340070000402c1b0203e0480070000402c1b0214c0480070000b06c08034360004a70000402d4b06c080340070000402c030200d0a80070001d0100b06c080352070000402d180bc080340070000402c1b3b4080001770014a02c1b020120040070000b06c08034140d80070000b06c080341f0d80070000413c0b06c0d0ac0070001d13c0b06c080343670001d0100b06c08180017000d00740b06c08034367
  | 7, 1, 15 => 0xb06c83020120040070000406c080343f1340070000413c0b06c2c0340070001d0112202c1b0200d70000402c1b0200d0fc1e70000402c1b28c491780070015113c0b06c080340070000402d500200d004007000043280b06c0d1780070000402c1b3b4080900070009202c1b0200d0a80c70000b06c08035070d80070000402c1b0200d53c1770000406c083b8015380070000406c2c0340113400700000010060140d004006
  | 7, 2, 0 => 0x402ca00200d17c1770009202c1b020120040c70000402c0d28c5e08c0070000402c1b021540340070000402c1b0345e2440070001d0100b06c082d40170000402c082b80108c0070000402c1b0200d27c2670000402c03020120040070000b06c08035530d80070000402c1b0200d5480070000b06c0d0a85e0d8007000040181b034011780070000402cbe06c080fc0070000b06c080ec010d80070000402c130200d044007
  | 7, 2, 1 => 0x402c220200d08400700004280610200d0045f70000402ca00200d0905f70000402c1b568080340070009902c08034012380070000402c1b021590a80070000402c1b020122980070000402c1b1245e0001770000b06c08034015600070001d0100b06c0855c0d70000402c0e034011780070000402d560200d0040070000402d550200d0040070000402c1b020760001770000406c15034011340070010302c1b02012044007
  | 7, 2, 2 => 0x402c1b0207d1240070000402c1b020120a80070000402c1b25c011780070000406c610200d0001770000402c1b090491780070000402d5d0200d090007000042d01b0200d0a8b270000402c1b0355c1780070000402c1b0200d28c0070000402c1b020011242670007706c18034010d80070000402c1b020241d80070001b0200d0a84d0d80070000413c0b06c150340070000402c1b0200d56c0070000b06c120045e0d8007
  | 7, 2, 3 => 0x406c081244d0001770000b06c0803436000b970000402c080340108c2670000403808034011340070001d0115f02c1b0200d70000406c610200d0900070000402c1b1040d1780070001d0100b04c080340170000402c130208a0040070000402c0d178230001770000402c1b020600a80070001d0102806c080340170000402c1b0200d5780070000402c1b0349f1780070000402c1b020121e00070000402c1b0212a124177
  | 7, 2, 4 => 0x42d01b02012004b270000402d18020120900070000402c080352a08c1770000f06c08034010d80070001b020120044d0d80070000402c080049808c0070000402c080347d08c007000045840b06c080340070000b5801b0200d0040070000402c1b020124480070000402c0d0905e08c0070000402ca00200d0045f70001d0113702c1b0200d70000402c1b020122f40070000b06c08034b30d80070001d0100b06c080fc497
  | 7, 2, 5 => 0xb06cb50045e0d8007000040200d08c4d0001770000402ca80340122c0070004f02c1b020120d80070000406c080349f1340070000b15c1b034011780070000402c1b24c0d2101970000402c1b0200d0996370000406c0825c011340070000406c08090491340070000402c1b338200001770000413c0b038080340070000402c1b004491780070001d0100b06c080e80170000402c1b0ac010002970000402c1b02001588297
  | 7, 2, 6 => 0x1661941b0200d004007000040200d090231340070001d0100b06d650200d70000402c0d0045e08c0070000402c1b1380d0001770000402c1b020b50a80070000406c93034011341970000402c1b020841240070000406c081040d1340070000413c0b06c0825c0070000402c1b338200900070000402c1b02012480007000045900b06c080340070000402ca01380d0045f70001d0100b0200d0fc2370000b06c3d0200d41c007
  | 7, 2, 7 => 0x5706c08034011340070000402c4c0200d0fc0070000402c080348408c0070000b06c22048011780070010302c130200d0440070000406c611380d0040070000402c1b1380d0900070000402c1b049680040070000402c1b0200d004cf70000406c08004491340070000459c1b0600d0040070000413c0b06c930341970005402c1b03401178007000044880b06c080480070000402c1b020011241e70009902c220200d084007
  | 7, 2, 8 => 0x4f02c5706c080340070000402c080340108c1e70010302c1b020300340070000402c220200d0e0007000040dc0b088080340070000435c1b020ee0fc007000042a005034011340070000402c1b0200d0016d70000413c0b06c081240070000402c1b3682b004297000045b00b06c080340070000b5ac1b0200d0040070000402c1b0216a0340070001b020b50044d0d8007000045a40b06c08034007000d00100b06c08124007
  | 7, 2, 9 => 0xb1941b020940480070000b06c0d0ac010d8007000d00100b0200d08c0070000402c1b0345e0007070000b5c41b020120040070000402cbe0200108c0070000402c390200d0900070000402c130200d0a80070000402c1b0200d5c0007000af02c1b09c0d0001770000402c1b0200d5bc0070004f02c1b020b50d80070000429c0b06c0d178007000040200d00423134007000040a01b0200d0a80070000402c1b0356e178007
  | 7, 2, 10 => 0x402c1b021741240070000402c080357308c0070005413c0b06c080340070000402c1b0203a0a80070000b08808034240000c7000042fc160200d0001770001b0880804801134007000af02c1b09c0d0900070000413c0b0200d08c0070001d0100b06c0d28c5e70000402c1b5c80d0040070000402c1b1380d0040070001d0100b06c082b80170005406c08034011340070000413c0b2a0050340070000432c0b06c08034007
  | 7, 2, 11 => 0xb06c08034015e00c70000402ce7020560001770000406c080344d0007070000459c160200d0040070000402c08034235dc0070000402c1b5d80d0041970000b15c1b020560040070000402c13020120040070000429c1b0200d1340070000b06c2c034010d8007000042fc160200d0900070000402c1b021750040070000413c1b0345e1340070000402c1b020da0fc2970004f02c1b08808048007000040a01b02012004007
  | 7, 2, 12 => 0xef02c1b09c0d0040070001d0100b06c0d0905e70000b1941b020120001770000402c1b034015f80070000402c1b0200d5f41770000402c0e0200d5f00070000b5ec220200d0040070000406c08034015e80070000402ce7020560900070000402c1b0200d5e4007001091941b0200d0fc0070000402d2b0200d0900070000b06c080343f0d80070001d0100b06c0d178177000af02c1b09c0d004007000044dc0b06c08048007
  | 7, 2, 13 => 0xb1941b020120900070000406c080344d001837000ca02c1b0200d0d80070000435c0b06c080041e70000b06c15034010d80070000402d8206c080340070000402c1b0200d0018170000402c1b0200d6000070000402c4c0200d27c0070000402c080483f08c0070000406c160540d0040070001d0100b06c080049870001d0100b06c080347d7000042d00b06c08034b970001d0100b020011242370000402c1b034015fc007
  | 7, 2, 14 => 0x1d0100b06c0d0045e70000402c1b034551780070000402c1b228011780070000402c4c020011240070000402c1b034ab178007000f702c1b020120900070000402c1b020ae0a80070000606c08034010d80070000402c08034016180070000402c1b020fc0001770000402c1b034011fc0070001d0101b0200d1341770000402c1b6140d0040070000406c18034016100070000402c1b0bc0d178007000f702c1b02012000177
  | 7, 2, 15 => 0x406c08034016280070000b06c08124360001770001d0100b06c080348470000406c2f0200d1340070000b03808034010d80070000402c030200d1f40070000402c1b0200d6240070000402c1b020490010670000402c1b250121780070000402c1b021880340070000402c1b0208d1240070000402c1b020fc0900070000402ca00200d41c5f70000402c1b035871780070000b06c08034910d80070001d0101b0200d0904d7
  | 7, 3, 0 => 0x435c083b80108c0070000406c08228011340070000402c1b0358e0040070000402c080348d08c0070000402c1b0200d6340070000406c08034ab1340070000b06c0825c010d80070000b06c08090490d80070005402c1b020010002970000402c1b0203b0001770000402c1b048a31780070000402c1b020530340070000406c610200d41c0070000402c220200d0900070000402c1b020016300070000406c080340162c007
  | 7, 3, 1 => 0x402c03034011780070000402c1b0203b0900070000406c08250121340070000402c1b0200d0a8267000d71501b020ee004007001910100b06c08034007000d00740402c1b0200d70000b0200d08c360001770019002c1b020120040070000402c1b63c200040070000b06c080349f0d80070001d0100b2f81b0200170000402c08034230010670000402d0f0200d0040070001d0101b0200d0044d70000406c0803455134007
  | 7, 3, 2 => 0x9202c1b034011780c70000b06c0865c010d8007001960100b06c080340070000402c0a06c080040070000402c1b0202a2600070000413c0b654080340070000402c1b6500d0040070000402c080a84908c0070000402c1b3382007c0070000b06c93034010d81970000402c080342464c0070001d0104f02c1b0200d70000413c0b06c082280070000b06c081040d0d80070000b06d920200d0040c7000044881b0200d000b27
  | 7, 3, 3 => 0x19b0119a06c080340170000402c082f44908c0070000402c083680108c297000041dc1b0600d0001770000402c1b0485e000177001091941b020011240070000402c1b0345e2980070000b06c08004490d80070000402c1b0200d030b970000402c1b6640d0041970000b2f80a06c080040070010302c1b034111780070000402c1b660080340070000b06c3d0200d0fc0070005402ce706c080040070000b0200d090230d8007
  | 7, 3, 4 => 0x402c1b034a36800070000402c1b1380d41c0070000402c0867c01678007000046740b06c08034007000041dc1b0600d0900070000b06c08048012380070000b2a005034010d80070000402c1b02012000aa70000402c1b020121f40070009902c220200d0001770000402c1b0342a1780070000402c1b048241780070000400c08034011340070019c0100b06c081240070000402c1b2c42a1240070000402c1b02012004267
  | 7, 3, 5 => 0x403c1b0200d0001770000406c080484d0001770000406c080344d2980070009902c220200d0900070000402c1b0200d0052570000413c0b00c080340070010306c08034111340070000402da40200d0040070000402c1b68c0803400700109194080340108c0070009206c08034011340c70000b0200d004230d80070000402c1b0342b1a80070000402c1b0200d001a270000402c1b0200d005a170000402c1b020124a8177
  | 7, 3, 6 => 0x402c1b0200d0a81e70000402c1b0200d6a40070000402c1b6a00d004007000042d01b03401178b270000402d1803424178007000043080b06c080480070000402c1b69c0d0040070001b034011784d0d80070000402c08035a608c0070000402c1b035121780070009213c0b06c080340c70019c0100b0200d08c0070001d0100b06c080483f7001a50100b280080340170000402cb10342a08c0070000402c1b034bd178007
  | 7, 3, 7 => 0xb0f408034010005f70000402c080352708c0070001d011ad02c1b0340170004f02c1b0345e0d80070000402c1b180011780070000402cbe06c080a80070000402c1b020211240070000402c1b2a4081240070000402c1b6b00d0040070000406c080342a1340070000403c1b0200d0900070000406c0804824134007000046ac1b0200d0040070000402daa0200d004007000040a01b020ae0040070000402c1b04801178007
  | 7, 3, 8 => 0x402c1b021b00340070000402c080342108c0070000402ca90200d08c0070000402c1b0200d000b970000406c08035121340070000406c08034bd1340070000402c08034016bc0070000402c1b0201221000700004058080540d004007000046b80b06c080340070009902c220200d0040070000b06c08034360007070000402c1b33832004007000042fc160200d0500070000402c1b03520178007000a702c1b0200d0d8007
  | 7, 3, 9 => 0x402c4406c080340070000402c082e0b708c0070000402c1b020200041e7000d00100b06c080480070004f06c080344d0d80070000406c08180011340070001d0100b130080340170001d0100b06cff0200d70000406c08048011340070000402db20200d0040070000402c1b4d40d0040070000402c1b6c40d004007000044880b06c0d1780070001d3ec0402c1b0200d70000402c1b020120041e7000044600803424134007
  | 7, 3, 10 => 0x413c0b06c081800070001d0100b06c080350670000b06c3d020011240070000402c1b0b00d0040c70000402c1b0200d001b770001d010d706c083b80170000402c1b2d401178007000046d80b06c08034b970000b06c27034016d40070001d0100b06c080348d7000040a01b0200d0042670001d0100b06c08035b470000413c0b06c080480070000402c1b021b30001770000406c08035201340070000402c1b3b4080fc007
  | 7, 3, 11 => 0xb06c08034016fc007001be02c220200d0900070000b0f4080340108c0070000402c1b0342b0900070001d02c1b0200d0903670000b6f41b020120040070000402c1b6f0080340070001d0100b06c080a84970000402c1b0200d005bb7000044881b0200d1340070000402dba0140d0040070000402c1b034016e40070000402c1b0342b0001770001d02c1b0200d0d81770000402c13020b8034007000046e01b0200d004007
  | 7, 3, 12 => 0x402c1b0b00d090007000000100b06c2b0042960000402c1b0209a0340070000402c1b0203f1d8007001160740402c1b0200d70001d0100b0200d0a82370000402c13034011780070000402ca00200d0fc5f70000402c1b034017040070000b06c2f0200d0d8007000040a01b034011780070000406c082d4011340070000402c1b0b00d0001770000402c1b020d11240070000406c030600d0040070001d0100b06c08700017
  | 7, 3, 13 => 0x402c1b0342b0040070001d02c1b0200d0043670000402c1b020127180070000b06c08034550d80070000b06c08228010d80070000b06c08034ab0d80070000402c1b714080340070000402c220200d0500070000402c1b0200d005c470000402c1b0200d70c0070000402c1b0200d708007000044dc0b06c0d1780070000402c1b020381240070000402c1b0fc49178007000040dc0b06c081240070000413c0b06c082d4007
  | 7, 3, 14 => 0x1d0100b06cb10342a70000402c1b035cc1780070000b06c08250120d80070000406c610200d0fc0070000402dcb0200d0001770000406c080344d7280070000402cdd06c081240070000402c080354608c0070000402c1b0e8011780070001d0100b0200d2f4237001be02c220200d0040070000b06c08035c97200070000402c1b0200171c0070000b03808034010000c70001d4246506c080340170000402c08034d108c007
  | 7, 3, 15 => 0x402c08158017400070000402dcf0200d0040070000402c08035ce08c0070000402c1b0206a1240070000404c08034011340070015102c1b0200d0040070000402c1b0540d0001770000402c080343808c0070000402c0d0fc5e08c0070001d0100b02012004237000040dc0b0200d08c0070000402c1b0218f0042970000b06c08034017340070000402c4c0200d0a80070019c0740402c1b0200d70000402ca80140d0e0007
  | 7, 4, 0 => 0x402c1b035d41780070000406c080e8011340070000402c080340174c0070000402c1b020ae0042670000402c1b0200d001d27000040181b0200d0001770000413c0b04c080340070000402c1b0540d0900070000402cdd0200d08c007000044dc1b0200d1340070000406c080fc491340070000435c1b020ee0a80070014a02c080480108c007000ad0100b06c080340070000402c1b0b00d0040070000b06c08035d10d8007
  | 7, 4, 1 => 0x402c1b02012001067000047601b0340175c0070000402c1b020122340070000402c0e0200d0001770000402dcb0200d0040070000413c0b06c080e80070001d0100b06c080342170001d0100b06ca90200d7000040200d0fc23134007000040181b0200d0900070000402c4c020120040070000402c1b034017580070000b00c08034010d8007001d502c1b0200d0040070000402c080346a08c0070000402c1b338200fc007
  | 7, 4, 2 => 0x402ced0200108c0070000402c1b020970001770000402c082500d08c0070000b0e41b020120040070000402c0e0200d0900070000b76c1b0200d0040070000402c1b0200d7680070000402c1b021d90040070000402c1b020a31240070001d0100b06c082e0b770000402c1b0200d2e42970000b06c08048360001770000402c1b0540d0040070000b06c08034a60d80070000402c1b1380d0fc0070000402c1b020da0a8297
  | 7, 4, 3 => 0x402ca0020011245f70000402c08034a308c0070000477c1b0200d0040070000402c1b24c0d064177000ef02c1b020120040070000b06c22020940480070000402c1b020970900070000402c1b1040d080007001091941b0200d0a80070000b06c080342a0d80070000b06c08048240d80070000406c081244d2440070000402c1b0200d001de7000047740b06c08034007000047700b06c080340070000402c1b2b801178007
  | 7, 4, 4 => 0x406c082b8011340070000402c1b0211b0480070000402c1b020490001770000b06c08048017880070000402c1b24c0d0901970000402c0e0200d0040070000402c080355e08c007000040200d08c4d2440070000b06c08035120d80070001d02c1b0f4080340170000b0880803401001e170013a0740402c1b0200d7000af02c1b09c0d0fc0070000b06c08034bd0d80070000402c080482a08c0070000413c0b06de0034007
  | 7, 4, 5 => 0x402c1b020241240070000b06c08180010d80070000402c08048bd08c007000042fc160200d0fc0070000402c1b0200d5700070000b06c082d4360001770000402c1b034a4178007001091941b020120040070000b15c1b0200d0001770000402c1b021e60340070000b06c08048010d80070000406c0d28c5e1340070000405808034017940070000b06c0803401791e37000b406c08034010d8b270000b46008034240d8007
  | 7, 4, 6 => 0x402c1b004981780070000402c1b0200d7a00070000402c1b0347d1780070000402c08034230001770000402c011245e08c0070000402c1b0200d79c0070000b15c1b0200d0900070019c0100b06c080480070000402c1b2c4120a80070000b06c08035200d80070000402ca80140d0001770000402c080047608c0070000402c1b020ac1240070000413c0b06c082b80070000402c1b034011782670000406c6102001124007
  | 7, 4, 7 => 0x402c080342408c0070000402c1b02197004007000042fc160540d0040070000402ce7020560fc0070005402c1b0200d0001770000402ca80140d0900070000402c1b24c0d004197000710100b06c080340170000400c080600d0040070000402c1b020410340070000402c1b0200d0786f7000040a04c0200d0040070000402c1b0352a1781770000402c1b021e90340070000b06c082d4240d80070001d0100b06c08034d17
  | 7, 4, 8 => 0x47b80b06c080340070000406c08034011342670000402ded0200d0900070000402c1b7b00d0041970005402c1b0200d0900070000413c0b06c087ac0070001d0100b06c080343870001d0100b06c0d0fc5e70000b06c08034117a80070001d0103702c1b0200d70000406c0d1784d0001770000402c1b080010001e70000402c08034ac08c0070000b06c22020120001770012202c1b0200d0d800700004184080340108c007
  | 7, 4, 9 => 0x406c080352a1341770000402ca00bc080340070000402c1b020120840070000402c1b2a4080480070000402c08034017c1ef70000406c08004981340070000406c080347d1340070000b06c082d4010d80070000402001124231340070001d0100b52c1b0200d70000b1941b020120fc0070000406c0d0905e1340070001d0100b3741b0200d70000b06c22020120900070000b15c1b0200d0040070000402ca00200d17c707
  | 7, 4, 10 => 0x413c0b0204908c007000f702c1b020120fc0070000402c1b034841780070000402cce0800108c0070000402df40200d0040070000402c080340108c0070000002c0a06c080040060000402c1b138011240070001d0100b06c080346a70000b06c082d4120040070000402c1b020017cc0070000402ca80140d0040070000413c0b06c080342670000402c1b021f20040070000402c1b021f1034007000040181b0200d170007
  | 7, 4, 11 => 0x402c1b24c410340070000402c4e0340108c0070000402cbe06c01178007001f90100b7e0080340170000b06c087dc010d80070000406c0d0045e1340070000b06c22020120040070000402c1b034011781e70000402c1b0200d001f670000402c1b020fc0fc0070005402c1b0200d004007000af02c1b09c0d27c0070000b06c3d0200d0a80070001d0101b0200d0fc4d7001f502c1b0200d0040070000413c0b06c08260007
  | 7, 4, 12 => 0xb06c080fc490d8007000af02c1b09c011240070000406c08034841340070000402c1b0200d5b80070000413c0b06c0d1780070000402c1b021fe034007000047f40b06c08034007000047f00b06c080340070000402c1b0345e000d270001d0100b06ced0200170001d0100b06c082500d70000b04c08034010d8007001fb02c1b0200d004007000d00100b06c0d1780070000402c1b0b00d7e80070002806c08034010d8007
  | 7, 4, 13 => 0x42fc160200112400702c1b08808048010001980000402c4c020ae0040070000402c1b0203b0fc0070000406c08034011341e70000b8081b0200d0040070001d0100b06c08034a370000b06c080e8010d80070000402c1b0540d0500070000402c1b804080340070000402c1b0200d8000070000b06c3d020600040070000402c1b0200d7fc0070000402c1b0200d4b00070000b06c3d020120040070013702c1b0200d0d8007
  | 7, 4, 14 => 0x402c1b020123440070000b06c080340181c0070020602c220200d0040070000413c0b06c080341e70000402c05034018140070000402c1b0205c1240070005402c1b338080040070000b0200d0fc230d8007000d00101b0200d1340070000402c1b8100d004007000af02c270340108c0070001d0101b0200d1349170000402e030200d0040070000402c220540d0040070000413c1b020df1240070001d0100b06c080482a7
  | 7, 4, 15 => 0x40dc0b06c080480070001d0100b06c080341770000402c1b0203b0041970001d0100b06c011245e70000b82c1b0200d0040070000402c1b0208a0001770000b39c57020560040070000402ca80140d1700070000402d2e0200d0040070001d0100b06c080047670000402c1b0200d828007001033a40b06c080340070000402c1b0342b2040070000413c08034df08c0070000402c1b0200d8240070000402c1b0200d820007
  | 7, 5, 0 => 0x402c1b0203a0840070001d0100b06c08034ac70009902c220200d0fc0070000402c1b0200d3900070000402c4c0200d0042670000402cdd06c080480070001d0101b184080340170001d0100b06c080342470000402c1b0208a0900070000402c1b0200d0053f7000041dc1b0600d0fc0070000b06c082d4018300070000402c080345c08c0070000402c1b020120e00070000402c1b0483f178007000040dc6506c08034007
  | 7, 5, 1 => 0xb194080480108c0070000403c1b0200d0fc0070000b06c0d28c5e0d80070000406c080483f1340070000402c1b0200d3a80070001d0101b020011244d70000b06c082b8010d80070000402c1b0bc080340070000402c1b020121a80070000402c1b3b4080a80070000402c22020241240070021002c1b0340183c0070001d0100b034011782370000402c1b0200d8380070000403c1b0b00d0040070000402c1b0360d004197
  | 7, 5, 2 => 0x402c1b0200d61c0070000402c083d40d08c0070000402d950200d0040070000402c1b020141240070000402c1b0201f1240070000402e140340184c0070001d0104f02c1b0204970001d0100b06cce0800170001d0100b06c080340170000402c1b8480d0040070000402c030200d0001770000b06c220203a004007000044dc1b020180340070000402c1b0200d844007000d00740402c1b0204970000402c1b24c0d0644a7
  | 7, 5, 3 => 0xd00740402c080342370000435c1b3b8011780070000402c1b24c3b0041970000402c1b0348d1780070000402c1b0203e0340070000402c1b0214c0340070000402c083f00108c0070000402c1b021071240070000402c030200d0900070000402c1b8540d0040070001d010080340108c4d70000402c1b020490004a70004f3a40b06c080480070009202c1b0200d0301770000402c4c03401178007000f702c080480108c007
  | 7, 5, 4 => 0x402c1b0201228c0070000402c1b02219004007000040181b0140d0040070000402c1b0202a1d80070000402c080341408c0070000402c080341f08c0070000b06c0d178360001770001d0104f02c080342370000402ca00200d0a85f70000402c1b0200d0061870001d0100b06c4e0340170009202c1b0200d0900c70000b0281b0200d0040070000402c1b85c080040070000402c1b0345e0010670000402c1b0200d858007
  | 7, 5, 5 => 0x402c1b0200d0061c70000406c610200d0a80070000402c030200d0040070000402c1b0200d86c0070000b06c080352a0d81770000b06c08004980d80070000402c1b0200d0061a70000b06c080347d0d80070000b02001124230d80070000406c080484d2440070000413008034011340070000b06c0d0905e0d80070000402c080350708c0070000b06c08034010d82670000402c1b0a8491780070000402c08034230004a7
  | 7, 5, 6 => 0x1d02c1b0200d0fc367000046740b0200d08c0070001d2bc0b06c270340170001b0200d134360001770000402c1b020018740070000402c0d0a85e08c0070000402d920200d0045f70000402ca0020120045f70000402c1b035131780070000406c080344d0010670000402c080ec0108c0070009202c1b0200d0040c70000413c0b130080340070000402c1b368011782970000403c0e0200d0040070000406c080348d134007
  | 7, 5, 7 => 0x1d010bf058080340170000402c1b0340187c1970000402c220200d0007070001b0200d0904d0d8007001091941b034011780070000402c1b020600001770000b06c0d0045e0d80070000402e1e0200d004007000041dc1b060011240070000403c1b020970040070000406c080a8491340070000402c1b020120001770000402c1b0200d298007000042d01b0200d2c81770000402ca0020600045f70000402c1b0342b0fc007
  | 7, 5, 8 => 0x406c61020600040070000402c1b020600900070000b884220200d0040070001d0100b06c080345c70000402c1b0b00d0fc0070019c0100b06c0d1780070000402e200200d0040070000402c1b020122b00070000402c1b104050340070000402c1b338200a80070009902c22020011240070000406c61020120040070000402c1b020120900070000402c0d2f45e08c0070001d0104f06c08034df7000042d01b0200d090b27
  | 7, 5, 9 => 0x403c1b020011240070000402e260140d0040070001d0100b39c081580170000402ce7020561540070000402c1b0200d894007000048900b06c080340070000402c1b020b31240070000402c1b02049000b97000041dc180340108c007001661941b02012004007000040200d0a8231340070000402c1b0200d88c0070000402c120045e08c0070000402c1b020018880070000b06c08034840d80070000406c0836801134297
  | 7, 5, 10 => 0xd002c1b0200d0d80070000b06c08048018bc0070022e0100b06c088b4017000040200d2f4231340070000b06e2c034018ac0070000b2f81b020010d80070001b0200d0044d0d8007000af02c1b034018a80070022902c1b02012004007000048a00b06c080340070000402c1b1380d0a80070000b06c08034010d81e70000402c1b0200d4480070000402c1b0200d89c0070000413c0b06c083682970000402c1b0200d2f4007
  | 7, 5, 11 => 0x402c1b020b50900070000402c1b0200d4800070000402c1b0540d0fc0070000402c1b034211780070000402c1b2a40d1780070000403c080340108c0070000402012004231340070023102c1b0200d0040070001d02c6506c080480170004f02c1b0200d0d80070019c0101b0200d1340070000406cb10342a1340070000402c08034b308c0070000402e300200d0900070000402c1b020b50001770000402c0803423000b97
  | 7, 5, 12 => 0x402c1b0200d8d40070000402c1b13860004007000040181b0200d0fc0070000402c1b2e0b7178007000af02c1b09c0d0a80070000b08808034018d00070000413c0b0201208c0070000402ded0140d0040070000402c1b034a30a80070000402c1b0200d8cc0070000402c1b0200d8c80070000413c0b06c2e0340070001d3dc0b06c080480170000402c1b138120040070001d0100b06c083d40d70001d0100b08808034247
  | 7, 5, 13 => 0x1d0100b06c080341470000402c130200d0001770001d0100b06c080341f70000402c740200d004007000040a01b0200d0001770000402e3a0200d0040070000b08808048010900070000402c0e0b00d0040070000402c220bc080340070000406c08034018e4b270000402c1b035680040070000402c1b0200d8e00070001d0100b06c083f0017000044880b06c08034007002373a40b06c080340070023602c220200d004007
  | 7, 5, 14 => 0xb06c3d034011780070000b06c080483f0d8007000af02c1b09c120040070000402c1b0ac011240070000402c130200d0900070001d02c1b020011243670001d0100b06c08035077000040a01b0200d0900070000402c0e0200d0fc0070000402c1b0b0970040070000402c1b020b50040070001d0100b06c080344a70000402c1b0ec010001970000406c08034211340070000402c1b8ec0d004197000042fc160200d0a8007
  | 7, 5, 15 => 0x1d0100b06c0d0a85e70000413c0b224080340070001d0100b06c080ec0170000402c4c0200d9080070000402c1b020970fc0070000b5ec22020120040070000406c08034019040070000402ce7020560a800700000010160540d0040060000402e400140d0040070000402c1b0203a0001770000b8fc08034010d80070000402c08034018f80070000402c1b0345e8f40070000406c082e0b71340070000402c088f00108c007
  | 7, 6, 0 => 0xb1941b020120a80070000402e460200d0040070000402c1b020121700070000b06c08034369140070000402c1b24c0d0fc1970014a02c080340164c0070000402c1b0b0011240070000402c1b021f70040070000402c0d0ac0108c0070001d02c080340108c3670000402c1b0200d0064470000402c1b0203a0900070000b06c08036430d80070000413c1b0201237c007000042fc160201200400700004018080140d004007
  | 7, 6, 1 => 0x402c1b034381780070000402c2c0340108c0070001d0100b06c120045e7000040dc0b06c0d178007000f702c1b020120a8007000044dc0b06c080340070024b0100b06c080340170000402c1b0203f1240070000402c08034249280070001b0f408034011340070000402c1b0200d924007000000100b06c200041e60000402c130200d0040070000402c1b0200d0024870000402c1b034d11780070000402c1b91c0d004007
  | 7, 6, 2 => 0x1d2640b088080340170000402c1b020126240070000b06c080348d0d80070000402cdd06c0d1780070000b41008034240d80070000402ca80140d0fc0070000402c1b09c410340070000402c1b0200d7300070000b1941b020011d80070000402c1b020fc0a80070000b06c082d43f0d80070000b13008034010d80070001d0107706c180340170004f02c1b0f4080340070001d0101b0200d0a84d70000b15c1b0200d0fc007
  | 7, 6, 3 => 0x1d0100b06c08034b970005402c1b0200d0fc0070000402c1b020ae0001770000402c1b0346a1780070000402c22020120900070000402c0e020970040070000402c1b0200d93c0070000402c08034bd9380070000b06c0803436001067000043280b06c081240070000402e4d0200d0040070000402c1b054011240070000402c1b0200d0014770000b06c08034019300070000402c080343f08c007000d706c083b8010d8007
  | 7, 6, 4 => 0x402c150340108c007000af0a01b09c0d0040070000b41008034017880070000406c08034381340070000406c0d0fc5e1340070001d0100f06c080340170001d0101b020120044d7000040dc1b0200d1340070000b06c22020120fc0070000403c1b0200d2ac0070000b06c080a8490d8007000040181b020011240070000402c1b020530480070001d0100b06c08034b370000402c1b594080340070000402c1b9400d004007
  | 7, 6, 5 => 0x402c1b0201207c007000041dc030600d004007000041dc0b06c410340070000402c1b7800d0040070001d0104f02c1b0201270000402c1b0203b0a80070000402c08035da08c0070000402e550200d0900070000402c1b0200d9500070000402c1b0c80d0a80070000402c1b020492440070000402c1b0340194e527000d00740402c1b020127000043280b0200d08c0070000402c1b020ae0900070000402c1b02001944007
  | 7, 6, 6 => 0x406c080346a1340070000402c1b9680d0040070000402c1b0200d9640070000402c1b9600d0040070000402c1b3b4011780070000402c1b020120004a70000495c0b06c080340070000402c1b2500d1780070000402c0e020011240070000b0200d0a8230d800700004018080340108c007000bf02c22020120040070000402c1b0200d9580070000b06c08368010d8297000042a0060140d0040070000402c1b02012050007
  | 7, 6, 7 => 0x402c1b0482a1780070000402c1b0200d0025f70000402c08124230001770000b08808014120040070000402c1b0209f1240070000402c1b034a31780070000b0200d2f4230d80070000402c1b0200d0981770000402c1b0200d0065e70000402c1b0206041c0070000402c08034232440070025d9700b06c08034017001dd1500b06c080340070000b06c08464010d80070006506c080340196c0070000402c1b0201241c007
  | 7, 6, 8 => 0x41dc1b0600d0a80070019c02c1b0200d0d8007000d00100b06c080341770000b06cb10342a0d80070000402c1b0200d9800070000402c1b02098000177
  | 8, 0, 0 => 0x9902c1b0200d004360020000100b06c08034010026380000402cdd06c08034010020000100b06c0803401538008000042d00b06c080340005e0003dc0402c1b0200d0fc0080000402c1b02262034240020000100b06cce020120040080000402c1b020b5034010020000100b06e610200d0040080000402c1b0200d005e400200002c1b0200d158010d80080000402c1b034010fc5e0020000103702c1b0200d0040080000402c6506c080343f0020000100b0200d0045e08c008
  | 8, 0, 1 => 0x100b06c0800498001c000000402c1b0200d1f4007000000100b0200112423001c000740402c1b0200d0a80080000402c1b24c080340005e0000000402c1b034241780070000406c08034010fc4d0020000100b0200d004b708c008000000100b06c0803401099c000100b06c089940d0040080000402c1b0880803401002000010b402c1b0200d0900080000402c1b2c40d0045e0020000000402c1b0345e0001770000402c1b33808080010020000100b06c089900d004008
  | 8, 0, 2 => 0x740402c1b0200d0fdc000000406c080344d0001770000402c1b0200d0fc490020000100b06c082500d0040080000402ca806c080340005e00002c1b0200d004230d80080000402c1b99c08034010020000100b06c089980d0040080000402c1b02030034010020000100b06c930200d0900080000402c1b0200d005930020000100b06c3d0200d0040080000413c0b06c080343f0020000100b06c081380d004008000000100b06c080352a05dc000100b06c089880d004008
  | 8, 0, 3 => 0x402c1b05808034240020000104f02c1b2c408034008000000101b0200d0904d001c002640402c1b0200d0840080000402ca806c08034240020000740402c1b020120040080001d0100b06c080340137e0000100b9a41b0200d004008000000100b06c0d0045e001c0002c1b0200d004360002980000406c08034011366800200402c1b08808034010001990000402c1b058080340005e00040c0b06c08034010d80080000406cb10200d0044d002000010b402c1b0200d004008
  | 8, 0, 4 => 0x22e0100b06c08034010020002640b06c220200d0040080000402c1b0200d0063900200002ce706c08034010d80080026c0100b06c08034010020000100b06c080352a0fc008002370104f02c1b0200d0020000000402c1b0200d2100070000406c0803401134910020000100b06c930200d0040080000402c1b020120042a0020002bc0b06c0809c0d0040080000402c1b020b8004490020000100b06c080366b0040080000402c1b0200d28c010020000100b06c089a80d004008
  | 8, 0, 5 => 0x920100b06c08034ab0020000100b06e6e0200d0040080001d0100b06c08034ee006000000d00100b06c080340070000402d1806c0d0045e0020000100b1941b02001124008000000100b2f81b02001001c000100b2801b0200d0fc0080000402c1b0200d0000c05e0000000406c08034011340070000402c1b03401178000660000126d02c1b0200d0040080000402ca806c08034010020000100b020b80340108c0080000402c1b7b008034010020000000402c1b0200d0041e7
  | 8, 0, 6 => 0x402c1b020da0346a0020000111806c08034011340080000413c0b06c081040d0020000101b0200d0044d0001980000402c1b0200d0040053e0000100b194080340108c0080001d0100b06c080340117a0000100b06c08034010026f8000f70100b06c08004490020000100b06c08034016d40080000402c1b0200d090000320000000413c0b06c080340070000402c1b020050343800200002c1b02027034010d80080001d2480402c1b0200d0060000100b06c0803401520008
  | 8, 0, 7 => 0x402c1b0200d0fc002ca0000104f02c1b020011240080000402e1406c08034010020000104f02d1806c080340080000402c1b0227103401002000010d702c1b0200d0fc0080000402d7b06c08034010020000100b06c080600d0001780000402c1b0200d004009c20001dc0b06c08034010d80080000413c0b06c08034000660000100b06c08034010000c80000402c1b0200d005ea0020000104f3a40b06c080340080000402c1b35008034010020003dc0402c080340108c008
  | 8, 0, 8 => 0x402c1b0200d724010020000104f02c080340108c0080000402c1b02012004df0020000113702c1b0200d0a80080000402c1b7e008034010020000100b06c080340183c008002100100b06c0d0045e0020000100b28008034010005f8000000100b06c080483f001c000100b06c08034018140080000402c1b02018034240020000001d0100b06c080044970000402c1b0200d0fc0041a0000100b06e730200d0040080001d0100b06c08034012de0000100b06e720200d004008
  | 8, 0, 9 => 0x1090100b06c0d0045e0020000100b06c0d004111780080000402c1b0200d005f00020000100b06c080342a178008000042fc0b06c080340005e0000100b06c080c80d0040080000402c1b0212a004490020002480402c1b0200d0a8008002750100b06c08034010020000100b06c08034ee0a80080000402c1b0200d004980020004080402c1b0200d004008000000740402c080340108dc000100b0200d0044908c0080000402c1b02274034010020000100b2a01b0200d170008
  | 8, 0, 10 => 0x10d706c083b801001c000000402c1b0200d234007000045980b06c08048010020000740402c1b020b80340180000402c1b020da0340005e0000100b06c080140d000178000920100b06c08048010020000116702c1b0200d0040080000402c080352a004230020000100b06c080360d0040080001d0125c02c1b0200d0060000000402c4c0200d0040070000b06c08034010fc36002000010bf02c1b0200d0900080000402ca006c08004490020000104f02c1b0200d274008
  | 8, 0, 11 => 0x402c1b02279034010020009e00402c1b0200d004008001090101b0200d0044d0020000100b06c080340017c178000048a40b06c08034010020000101b0200d004111340080000402c1b02277034010020000100b06c083680d0900080000402c1b02005034240020000107706c080600d0040080000b06cb10200d004360020000000b06c08034360001770000402ca00200d004230020000100b06c089d80d0040080000402c1b020120045e0020000000402c1b0200d001067
  | 8, 0, 12 => 0x402c1b24c080ec01002000010d702c1b020011240080000402c1b0200d1580005e0004240413c0b06c080340080000402c1b0200d0900017e0000740402c6506c080340180000413c0b06c08034110020000100b2f81b0200d004008000043180b06c080340100200066c1d0100b06c080340180000002c1b0200d09036001c000100b06c08034018bc008000046d80b06c0803401002000010bf02c1b0200d004008000000100b06c080a849001c0002c1b0200d00436720008
  | 8, 0, 13 => 0x402c1b0380803401002000001091941b0200d0040070027b0100b06c08034010020000000b06c08034010d8007000990100b06c080340005e0000100b06c083680d004008000af0100b06c080343f0020000100b06c08034560900080001d3dc0402c1b0200d0060000100b06c080140d0040080000402c1b02001124002ca0000000402c080342a08c0070000402c1b3380d0045e0020000100b06c080343f9e80080025d0100b06c08034010020000000402c1b020da004297
  | 8, 0, 14 => 0x42d00b06c08034b30020000000402c080480108c0070000402c1b338080340107a0000740402d9a06c08034018000d71500b06c08034010020000019c0100b06c08034007000000100b06cb10342a001c000100b0200d00423000b280000413c0b06c2f0200d0020000100b06c080343f1340080000402c1b0200d0040017e0000000402c08034bd08c0070000402c1b020f5034010020000100b08808034010900080000435c0b0200d004230020002640402c1b0200d090008
  | 8, 0, 15 => 0x990100b06c08034010020000100b06c08034120fc0080000b06c08034010d8000660000104f02c1b338080340080001d0100b06c080340112600040c0402c1b0200d0001780001d0100b06c084040d0060000100b06e7d0200d0040080000402c1b0200d08c0005e0000740413c0b06c080340180000402c1b0227c0342a0020000100b06c080343f0d80080000402c1b020b80342a0020002bc0402c1b09c0d0040080000406cce0200d0044d0020003401d0100b06c08034018
  | 8, 1, 0 => 0x402c6506c080342a0020000100b06c0803424000298000000100b06c0803421001c000112313c0b06c08034008000000100b06ca90200d001c000100b06c08034019f80080000b06c08034010d8f20020000100b8981b0200d0040080000402c1b0200d0803f0020000740402c1b03401178008001030100b06c08034240020000100b06c080342408c0080000402c1b0200d0058400200002d1806c08034010d80080000402c1b0200d0002905e0000100b06c080340187c008
  | 8, 1, 1 => 0x402ce706c08034240020000100b06c08a040d0040080000402c1b0200d004230020002bc0402c1b0200d27c0080000402ca806c05034010020000000402c1b020b82dc007000f70100b06c080342a0020000100b06c080340184c0080001d0100b06c080352a0060000128002c1b0200d0040080000402ce706c080340005e0000100b9fc1b0200d0040080000402c1b0200d004005f60000100b06c0d0042a1780080000402c1b0200d0ac010020000100b06c082e012004008
  | 8, 1, 2 => 0x402c1b3840d0045e0020000740413c0b06c08034008002840100b06c08034010020000101b0200d0042a1340080000402c1b02001126830020000104f02c1b0200d2980080000402c1b02282034010020003401d0100b06c080340080000402c1b020270340005e0000100b7b41b0200d0040080000402c6506c08048010020000740402ca006c080340180000402c1b0202c034010020000100b06c0803401001ef80001d0101b0200d0044d00200040c0402c1b0200d004008
  | 8, 1, 3 => 0x402c1b020011244d0020000100b06c0803401000b98000000740402c1b0200d0a9c000100b06c080342a1240080000402ce706c08034010020000100ba1c1b0200d0040080000402c1b0200d00400a1a0000104f02c1b0200d0a80080000402c1b088080343f002000a140402c1b0200d0040080000402c1b02027034240020000000b06c3d0200d004007000f70100b06c08048010020002bc0402c1b020011240080000402c1b0200d005780020006f80402c1b0200d090008
  | 8, 1, 4 => 0x402c1b0200d0065b0020000740435c0b06c080340180000402c1b03401178e00020000000402c1b0200d34400700004a2c0b06c08034010020006f80402c1b0200d0040080000402c1b0200da28010020000100b9001b0200d004008000042fc0b08808034010020000100b06e890200d004008000041dc0b06c080340005e0000100b06c080540d004008000af0100b0200d004230020000100b06e3b0200d0040080000402c1b0200d00688002000010bf02c1b0200d050008
  | 8, 1, 5 => 0x402e8c06c08034010020000000402c1b0200d0e0007000000100b06c0d0fc5e001c000100b06c080352a0a8008000000740402c1b02012005c00000040dc0b06c080340070010902c1b0200d004360020000100b0200d004231340080000b06c0803401044360020007e40402c1b0200d0040080001d0100b06c08034012ca0000107702c1b0200d0900080000413c0b06c0804801002000010b402c1b0200d0fc0080000402c1b02001124360020000100b06c0809c0d004008
  | 8, 1, 6 => 0x28f0100b06c08034010020000100b06c080492a0040080000402c1b0200d004fe0020000000402c1b0200d1a8007000041dc0b06c08034010020000100b08808034010005f80000402c0803412004230020000100b06c180140d0040080000406c08034011368e0020000100b2801b0200d0a80080000402c1ba3408034010020000100b06c930200d0fc008000000100b3741b0200d001c000100b06c0d004df1780080000402c080340108c360020000100b088080140d004008
  | 8, 1, 7 => 0x920100b06c0d0045e0020000100b0219f0340108c008000000100b06c082500d001c0002c1b33808034010d80080000402c1b034ee0045e0020000100b2801b02060004008000990100b08808034010020000100b06d920200d0040080000402ca006c08048010020000100b06c930200d0041980000402c1ba440804801002000a400402c1b0200d0040080000402c1b058080343f0020000100b0200d0800108c008000000101b0200d0fc4d001c000100b2a01b0200d0fc008
  | 8, 1, 8 => 0x101b0200d13491001c000100b058080140d0040080000402c1b0200d0fc000320000000402c1b020120a80070000402ca802005034010020000100b06cb10200d0900080000402c1b0200d004007860000000402c1b0200d28c007000042a00606c08034010020000100b06c080342a000b280000402c1ba4808034010020000100b06c22020011240080000435c0b06c080342a0020000100b06cb10200d0001780000402c080340108e4e0020000000402c1b3b408004007
  | 8, 1, 9 => 0x402c1b2c408034010020000000402c1b0200d000177000000100b06c011245e001c000100b06c0d004b7178008000000100b06c0800476001c00074af0100b06c08034018000920104f02c1b0200d0020000100b06c0804801000b280000406c08034011784d0020000100b06c030200d004008000000100b280080340117dc00010b402c1b020011240080000435c0b06c08048010020000100b088080340108c008000920101b0200d0044d0020000100b06c08036930a8008
  | 8, 1, 10 => 0x402e9406c08034010020008dc0402c1b0200d004008000000101b1840803401001c000000402c1b0200d0900070000402c1b24c08004490020000740402c1b0200d0044d8000042d00b0200d004230020006940402c1b0200d0040080000402c1b0200d005300020000740b06c08034010d80080000413c0b06c080345e0020000100b06c08034015880080000402c1b0200d006680020000100b0200d0042364c008000043280b06c08034010020000100b06c0803401030198
  | 8, 1, 11 => 0x101b020011244d001c000100b2a01b020011240080000402c1b020a2034010020000100b06c08a640d0040080001d0100b06c08034010da0000100b06c0d080010001980000406c08034012dc4d002000a600402c1b0200d0040080000402e9706c080342a0020003980402c1b0200d004008000000100b0340117823001c000100b06c080600d0fc0080000402c1ba5808034010020000000402c1b0200d2b00070000b06c08034010a836002000a540402c1b0200d0a8008
  | 8, 1, 12 => 0x402d1806c08034240020000100b06cda0342b0040080001d0100b06c08034200060000129b02c1b0200d0040080000402c1b0200d090000660000000413c0b06c08124007000000100b06cce08001001c000100ba681b0200d004008000000100b06c0803401001c000104f02c1b0200d2dc0080000402c1b020011240005e0000740402c1b0200d0480180000402d1806c080340005e0000100b24c080340108c0080000402c1b05808004490020000100b06c0803400064178
  | 8, 1, 13 => 0x47600b06c0d0045e002000a740402c1b0200d000178000000104f02c0803423001c000100b06c081040d004008000042fc0b06c080343f0020000000402c1b1380d0040070000402c080340108c0005e0000100b06c08034017940080000402c1b2e00d0045e00200002c1b0200d00436001e380000402c160200d004230020000100b06c080369c00400800000010080340108c4d001c000100b06c08004241240080000402ca80200d004230020000109602c1b0200d004008
  | 8, 1, 14 => 0x406c082e00d0044d0020000100b06c083680d0fc0080000402e3006c08034010020000100b06c080140d0fc0080000402c1b0200d0a84d002000010bf02c1b0540d0040080000402c6506c0d0045e0020000129f02c1b0200d0040080000402d1806c08034010020000101b0200d0044da780080000402c1b0200d004000660000100b06c08004490000c80000402c1b034011780094a0000100b0200d0042408c008000043a40b06c08034010020002bc0402c1b0200d0a8008
  | 8, 1, 15 => 0x402c1b02144034010020000100b06c080343f0005f80000402c1b0200d0a8360020000100b06ea10200d0040080001d0100b06c220200d0060000104f02c1b020b80340080000002c1b0200d0fc36001c002bc0402c1b02012004008000f70100b06c0d0045e0020008180402c1b0200d004008000002bc0b06c2703401001c000100b06c0803401002a080000402c080340108c000320000100b350080340108c0080000402c1b0200d005d00020000100b06ced0200d004008
  | 8, 2, 0 => 0x1d010b402c1b0200d0060000100b06c0d0045e75c008000f70101b0200d0044d0020000100b06c08036a20040080000402c1b0200d0802a0020000100b06c0806001124008000000100b06c080345c001c000100b06c08034560fc0080000402c1b020120044d0020000000413c1b0200d37c0070000402c1b0200112498002000000042fc160200d0040070000402c1b0200d0482a0020000100b3f41b0200d0040080000b06c080340137c36002000a740402c1b0200d004008
  | 8, 2, 1 => 0x402c1b0200d00400a960000100b020180340108c008000f70104f02c1b0200d0020000001d0100b06c0d0045e70000402ea406c08034010020008400402c1b0200d0040080000402c1b034011245e0020000100b06c0803401002a380000402c1b04c08034010020000000402ce7020560040070000413c0b06c0d0045e0020000100b06c9303401000198001090100b06c080340005e0000100b06c08048010d8008000990100b06c080343f0020000109e13c0b06c08034008
  | 8, 2, 2 => 0x402c1b0200d0fc230020000000402c1b020f5034007000042fc0b06c08004490020000000402c220200d0900070000413c1b0200d0044d002000aa00402c1b0200d0040080000b06c0803401178360020000100b06c08036a70040080001d0100b06c080362d0060000740402c1b24c080340180000002c6506c0804801001c002480b06c08034010d80080000402c08034017c023002000a980402c1b0200d0040080000b06c08034ee004360020004240402c1b0200d090008
  | 8, 2, 3 => 0xaf0102806c08034010020000100b06c080343f000298000000100b06c083f001001c000100b06c220200d0a80080000402c5706c08034010020004240402c1b0200d0040080001d0100b06c160200d0060000100b06c0803401928008000000740406c0803401135c000100b06ea90200d0040080001d0100b2a01b0200d0060000101b0200d00449134008001030100b06c080343f0020000100b06c0d4a8011780080022e0740402c1b0200d006000000f702c1b02012004007
  | 8, 2, 4 => 0x100b06c0803400129c00ab00402c1b0200d0040080000402c1b020da004490020000100b06c08014011240080000402c1baac0803401002000010bf02c080340108c0080000402c1b022aa034010020000100b06cce0200d000178000000100b06c0803414001c000000402c1b0200d07c007000000740413c0b06c08035c000100b2801b034011780080000413c0b06c08034490020000740402c1b0200d004178000003401d0100b06c08035c000100b06c082d4010d8008
  | 8, 2, 5 => 0x402c080140d004230020000100b06c08034010642980000402c1b0bc08034010020000100b06c08004490005f80000402c1b0880804801002000010b402c1b0200d0a80080000406c0803401136ad0020000101b0200d4a8011340080000402c1b33808034240020000000b06c08004490d8007000041500b06c08034010020000100b39c1b0200d0fc008000000100b06c0803507001c0002c1b0200d004b70d80080000b4101b0200d004360020000740402c1b0200d004248
  | 8, 2, 6 => 0x402c1b33808034010020000104f02ca006c080340080000402c1b24c080342a0020000100b0200d004230005f80000402c1b0200d004d30020000100b06c08034000644a80000402e5506c08034010020000100b06c0809c0d0fc0080000402c1bab808034010020000000b0200d004230d8007000042801b0200d0044d0020000000402c1b0342a1780070001d0100b06c08034010320000104f02c1b0200d4a8008000000100b06c080ec01001c000100b020da0340108c008
  | 8, 2, 7 => 0x107706c1803401001c000000406c080342a1340070000402ca806c080342a0020000000402c1b048011780070001d0100b06df80200d0060000740402c1b0200d000178002b10100b06c08034010020000100b0200d1580108c008002b00100b06c08034010020000100b06c0d0045e000b280000402e2106c0803401002000010b402c1b0201200400800004abc0b06c08034010020002640402c1b020011240080000402c1b0209404801002000010d702c1b03401178008
  | 8, 2, 8 => 0x44e40b06c08034010020000100b06c080340017c7080000435c1b0200d0044d0020002bc0402c1b020ae0040080001d0100b06c080600d0060000100b06c08ac80d004008000002640b0880803401001c000100b06c93020120040080000b06c082e00d004360020000740402c1b0200d090008000041dc0b06c080343f0020002640402c080340108c008001020740402c1b0200d0060000100b06c089ac120040080000402c1b058080342a0020000112302c1b0200d004008
  | 8, 2, 9 => 0x1d0100b06c08034010020000100b06c08034018d00080000b1941b0200d004360020000100b06c08048010001780000402c1b0200d004a60020000100b06c16020120040080000435c4f02c1b0200d0020000000403c1b0200d004007000000101b020120044d001c000100b2a01b02012004008001030100b06c0800449002000012b402c1b0200d0040080000402c1bacc08034010020000000402c1b0200d2cc007000000100b06c08034002e5c000100b06c080044908c008
  | 8, 2, 10 => 0x1d010bf02c1b0200d0060000100b06c08ae40d0040080000402ce706c08004490020000100b0200d0042300029800004ae00b06c08034010020003dc0b06c08034010d80080000402c1b0200d00400ade0000100b0200d00423001ef80000402c1b020120042400200002c6506c0803412004008001030100b0200d00423002000012b602c1b0200d0040080000402c1b0200d0a8000320000100b06c0800449ad4008002360100b06c08034010020000000413c0b06c08048007
  | 8, 2, 11 => 0x1d0100b06c080140d0060009741d0100b06c08034018002bb0100b06c08034010020000100b06c0809c011240080000402d7b06c08048010020000100b39c080340108c0080000402eba06c080340005e0000100b06c08048010000c80014a0100b06c08034010020000100b06c08034014480080000402c1b0200d2f4010020000112202c1b0200d000178001090100b06c083f0010020000100b06c05034010001980000b39c5706c08034010020002bc0402c1b0200d004268
  | 8, 2, 12 => 0x402c0809c0d00423002000af40402c1b0200d0040080000402c1b20c08034010020002bc0402c1b03401178008000000100b06c0d0ac01001c000001d02c1b0200d0043670000402ebc06c080340100200002c1b0200d004490d80080000402c1b0200d005200020000100b06cb10200d0fc0080000402c1b020180342a0020000100b06c0803401001e380009202c1b0200d0040003200013c0b06c08034010d80080000402c1b020e1034010020000740402c1b020da034018
  | 8, 2, 13 => 0x402c1b0200d28c5e0020000100b06c08060120040080000402c1b0200d00400afe0000100b06c0803401a38008000000100b06c2c03401001c000100bae81b0200d004008001030100b06c08034110020000100b06c0863c0d0040080001d0100b06c080345600600002c1b0200d004368ac008000920100b06c08034010320000100b06c0d0045e134008000041dc0b06c08004490020000112202c1b0200d0040080000406c080340113400afa0000740402c1b0200d0045f8
  | 8, 2, 14 => 0x402c1b0200d3b80005e0002bc0413c0b06c080340080000b2801b0200d004360020000100b06c0d04801178008000042fc0b06c080342a0020000107702c080340108c008000000100b06c080343f001c000100bb081b0200d0040080000402c1b03401178360020000100b06ec10200d0040080001d2640402c1b0200d0060000100b06cce0200d07c008000af0101b0200d0044d002000010d702c1b020010002980000b06c080352a004360020000100b06c08b000d004008
  | 8, 2, 15 => 0x406c0803401134360020000100b06c083680d0a80080000402c1b0200d006c60020000100b06c08036c50040080000402c1b020050342a0020000100b06c0803401b1000800000010ca02c1b0200d001c002480402c1b0200d090008000000100b06c1503401001c000100b06c080345e0001780000402c1b0200d3b8240020000100b06c0d080011780080000435c0b39c1b02001002000012c302c1b0200d004008000920100b06c080340005e000010b406c0803401000b28
  | 8, 3, 0 => 0x44dc0b06c08034010020000100b06c080043f1240080000402c1b0200db20240020000100b4601b0200d0fc0080000406c08034120044d0020000000b06c080342a0d8007000000100606c0803401001c000100b06c0d006531780080000b06e2c0200d00436002000075030100b06c080340180000402c1b0200d0905e00200040c0402c1b0208a004008000042fc0b06c08048010020000100b06c080343f0001980001d0100b06c080340108e0000100b06c08036c7004008
  | 8, 3, 1 => 0x100b0380803401001c000100b06c4c0200d0040080000402c1b0200d006c90020000116602c1b0200d0040080000402c1b020da048010020000100b06c08034560a80080000402c1b020050480100200035c0b06c08034010d8008000920100b06c08034010020000104f02c1b0200d0480080000406c08034200044d0020000000402c1b0200d2440070000402c1b0200d0a80017e0000740402c1b0200d0042980000413c0b06c08034360020000740402c1b0200d0050d8
  | 8, 3, 2 => 0x402c1bb2c08034010020000100b06c2203401178008000990100b06c080342a0020000100b06c0803401b200080000002c1b0201200436001c000100b06c27034010001980000402c1b0200d0045e0020000740402ce706c080340180000402ce706c08034550020000104f02c1b0200d0800080000402c1b2c40800449002000012ca02c1b0200d0040080000402c08034010fc230020000000402c1b020490001770000402c1b0200d0051e00200002c1b0200d00436000b28
  | 8, 3, 3 => 0x402d0406c08034010020000000402c080342408c007001f90740402c1b0200d0060000100b5c41b0200d004008000000100b06c9303401065c000740402c1b02027034018000000100b06c081040d001c000100b2c4080340108c008000000100b0200d08c0005dc000100b06c0803401444008000000100b06c080349f001c000100b06c08b340d004008000000100b06c0825c01001c000000402c1b020241240070000402c1b0200d006cc0020000100b06c08048010005f8
  | 8, 3, 4 => 0x413c0b06c220200d0020000000b06c082d4010d80070000002c5706c0803401001c0040c0402c1b0200d0a80080000402c1b0200d0a8230020005040b06c08034010d8008000000100b06c0800449001c002bc0402c4c0200d0040080000406c220200d0044d0020000100b06ed00200d0040080000b2801b0f40803401002000012cf02c1b0200d004008000041dc0b06c0d004000660002640402c1b02012004008000042d00b06c0d0045e0020000100bb381b0200d004008
  | 8, 3, 5 => 0x42580b0200d004230020000100b06c082e00d090008000042d01b0200d0044d0020000100b06ed40200d0001780000402c1b0200d0062a002000012d302c1b0200d0040080000402c1b0200d2f4230020000000402c080340108c0070000402c1b24c0d0045e002000074041dc0b06c080340180000402c1b0200d006d20020000000402ca80140d0040070000402ed106c08034010020000100b06c082e00d0001780000402c1b0200d0a8000a60000100b06c0d28c01178008
  | 8, 3, 6 => 0x402c1b0200d0069e0020000100b1941b0200d0001780000413cb402c1b0200d0020000100b06c16034011780080000402c1b022d5034010020000000406c0d0045e1340070000402ca806c0d0045e0020000100b4601b020011240080000002c1b0880804801001c000100b06c930200d2100080000402ce706c080342a00200040c0402c1b020120040080000402c1b02012004230020000100b06c0800449000198000001500b06c0803401001c004240402c1b0200d0fc008
  | 8, 3, 7 => 0x402c1b020270342a0020000100b460080340108c0080000402c1b0227c034010020000000402c1b0200d0007070000402c1b020b803401002000012d702c1b0200d004008000f70100b06c080340005e0000100b1941b0200d09000800000010a702c1b0200d001c000100b0200d004230001980000406c930200d0044d0020000000413c0b06c0d178007000049700b06c08034010020000100b0200d004232540080000402c1b0200d00400b5a0000100b06c0d0045e000178
  | 8, 3, 8 => 0x402c1b034011780003200066c0402c1b0200d0040080001d0100b06c08034010fe00002c1b0200d0044d0d80080000406c08034011340005e0000100b06c08034010025280000402c1bb500803401002000010a806c0803401134008000f70100b06c0803424002000011d802c1b0200d0040080000402ce706c08048010020000104f02c1b24c080340080000402c1b022d8034010020000107702c030200d004008000af02c1b0200d004360020000100b06c0d00424178008
  | 8, 3, 9 => 0x990100b06c080e8010020000001d0100b06c08034177000f70100b06c08034010020000100b06c08034490001780000402c1b0200112400a8e000b640402c1b0200d004008000041dc0b06c080342a0020000101b0200d004241340080000413c0b06c080340005e0000100b8501b034011780080000b06c08034010d9e20020000100b06c0809c12004008000042780b06c08034010020000100b06cce0200d0fc008000000104f06c080344d001c000104f02ca806c08034008
  | 8, 3, 10 => 0x413c0b06c08034000320000000402c1b0bc08034007000041dc0b06c08048010020000100b06c085d80d0040080000402c1b0200d0040009a00040c0402c130200d0040080000b06c0803420004360020000101b0200d0044d0000c8000000740402c1b0200d091c000100b06c08034241240080000402c1b0340117a0f0020000119002c1b0200d0040080000b06c0803412004360020000104f02c1b0200d090008000670100b06c08034010020000740402c1b2c408034018
  | 8, 3, 11 => 0x1d0100b06c080343f0020000001d0100b06c080340170000402c1b0200d4a8240020000000402c1b0200d154007000000100b06c0822801001c000000402c1b0200d2ac0070000402c1b02101034010020000104f02c1b0200d004008001090100b06c08004490020000100b06edc0200d0900080000402c1b02001044490020000100b06c08036db0040080000402c1b0600d0045e0020000100b06c080352a000178000d00100b06c08034010020000100bb681b0200d004008
  | 8, 3, 12 => 0x402c1b0200d0fd120020000740402c1b0200d0041980000402c1b0200d4a80100200002c1b08808034010d800800004b740b06c08034010020000100b06edc0200d0040080000402c1b0200d0062b002000010a006c610200d0040080000402ca006c08034240020004240402c080340108c0080000402c0803401044230020000000402c1b020940480070000b06c082d40d004360020000100b06c08034012380080000b06c0803401790360020000100b2801b0200d000178
  | 8, 3, 13 => 0x2480b06c0803401031c00010d702c1b0200d0001780000402c1b33808004490020000100b06c080340122c0080000b06c08034010da0c0020000100b2801b0200d004008000920100f06c08034010020000000402c030200d0040070000402c1b020120043f0020000100b06c08034010001e80000402c1ba4408034010020000740402d1806c080340180000b06c220200d048010020000100b06cb10200d0a80080000402c1b0200db7801002000010bf02c1b03401178008
  | 8, 3, 14 => 0x402c1b0200d090002ca0000000b06c0d0045e0d80070000402ca006c4e03401002000010bf06c08034011340080000402c080340108cd30020000100b06cb1020120040080000435c0b06c08034240020000000402c1b02012000177000000100b06c08034a6001c000100b06cda03401178008000b402c1b0200d00436002000b7c0402c1b0200d0040080000402c1b0140d0045e0020000010302c1b0200d0440070000402c1b0200d000b205e0000100b06c080343f480008
  | 8, 3, 15 => 0x406c083680d0044d0020000101b02005034011340080000402c1b034560045e002000010c613c0b06c080340080000b06c930200d00436002000011b613c0b06c080340080000402c080340108d9e0020000100bb841b0200d004008000042fc4f02c1b0200d002000b800402c1b0200d004008000000100b06c080342a001c000000402c1b020120900070000402c1b8b008034010020000100b06c0d0045e6800080000402c1b034011780017e0000100b338080340108c008
  | 8, 4, 0 => 0x402c1b0200d00400b8e0000100b06c08034010010680000413c0b06c083680d002000000042d01b0200d004b27000000100b4600803424001c0002c1b05808034010d80080000413c0b06c080140d0020002640402c1b034011780080000402dbd06c08034010020000001b0200d0044d0d80070000b2a01b0200d004360020000000402c1b0200d4480070000402c1b0200d006e20020000000402c1b0200d2f40070000435c0b06c08034010020000100b06c086640d004008
  | 8, 4, 1 => 0x406c08034560044d0020000104f02c1b0200d0005f8000000100b06c0803520001c000100b06c080042a1240080000402c1b57408034010020000100b4601b0200d0a80080000402c1b0200d006930020000004f02c1b0200d0d8007000000100b06c0818001001c0040c0402c1b020b80340080000402c1b0200d0a80006600002c1b0200d004360001780000402ca006c080340117e0000000402c1b020120040070001d0100b06c08004490020000101b0200d0044d0005f8
  | 8, 4, 2 => 0x4b9c0b06c08034010020000100b06c08048010001980000402c08034010a8230020000100b06c0d0045e08c008000000112202c1b0200d001c000100b06c0803401002e680001d4240402c1b0200d0060002480402c1b0b00d0040080001d0100b06c08034010460002640406c08034011340080000413c0b06c08034560020000100b06c0d0045e84c0080000402c1b0200d00400b960000740402c080340108c0080000402c1bb90080340100200002c1b0200d004240d8008
  | 8, 4, 3 => 0x402e9706c08034010020000100bba81b0200d0040080000402c08034bd004230020000000402c1b020b5004007002950100b06c08034010020002480402c1b0200d0fc0080000402c1bba408034010020000100b06c08ba00d0001780000402c1b03401178000a60002640413c0b06c080340080000402c1b0200d3b83f0020000100b4601b02012004008000045040b06c080340100200002c1b0200d004360000c80000435c0b06cce0200100200040c0402c1b03401178008
  | 8, 4, 4 => 0x100b04c0803401001c000100b6e81b0200d004008000000102806c0803401001c0040c0413c0b06c080340080000402c1b0200d00400afa0000104f02c1b0200d08c0080000406c0803401134000a60000100b06c080344d000178000af0100b06c080342400200002c1b0200d724010d8008001030101b0200d0044d0020000100b39c1b034011780080000406c080340108c4d0020002bc0402c1b0200d0001780000402c1b0200d0fc5e0020005280402c080340108c008
  | 8, 4, 5 => 0x402ca006c08035070020000100b0e41b0200d0040080000439c1b0200d0044d0020000100b06ca90200d004008000041dc0b06c080347d002000000044dc0b06c080340070000402c1b020da004000a60000000402c1b0203f1240070000402c1b0200d0d80005e0000100b06c27034011780080000413c0b06c08034000a6000bac0402c1b0200d0040080000402c1b0200d0904d0020000100b06c08ba00d0040080000b06c080600d004360020000740402c1b33808034018
  | 8, 4, 6 => 0x100b0200d0fc23001c003bc0402c1b0200d0040080000402c1b0200d0482400200002c1b08808034010000c80000402c1b0200d0fed20020000100b06c08034200001780000413c0b39c1b0200d002000bb40402c1b0200d0040080000402c1b0200137c490020004240402c1b0200d0a8008000000100b06c080e801001c000100b06c08034240d80080000402c1b0200d0feec0020002480402c0e0200d0040080000402c1b0200d0480005e0002bc0402c1b0200d004008
  | 8, 4, 7 => 0x1090106506c08034010020004240402c1b020120040080000402c1b0200d004360020000104f02c1b020270340080000402c1b02012004110020002fc0b06c08034010d80080000402c1b0200d005e20020000100b0200d004df08c008000042fc1b05808034010020000100b06c0803420090008000041dc0b06c0d0045e002000012ee02c1b0200d0040080000406c0809c0d0044d0020000100b06c0800449b100080000413c0b06c08034002e60002480402c1b02097004008
  | 8, 4, 8 => 0x402c1b088080340005e000bc80402c1b0200d0040080000402c1b338080342a002000bc40402c1b0200d0040080000402c1b020011245e00200002c1b020da034010d8008000041dc1b0200d0044d002000012f002c1b0200d0040080000b06c080140d004360020000740402c1b0200d0042a8000040dc0b06c08034240020000100b06c082e00d0fc008000920100b06c08004490020000100b39c1b020560040080000402c1b4ac08034010020000100b06c0803401bbc008
  | 8, 4, 9 => 0x100b06c220200d0900080000402c1b0219f034010020000100b06c080340194c0080000b06c08034010d80017e0000000402c1b034a3178007000000100b06c082b801001c002480402c080340108c008000041dc4f02c1b0200d0020000100b06c08034d10040080000402c1b02001126cc0020000100b0200d3b80108c008
  | 9, 0, 0 => 0xb06c08034010d80070100b06c083680d0040080100b06c080140d004008010bf02c1b0200d0040080100b06c080600d0040080100b06c08034010000c80100b06c08034010900080000413c0b06c080340070100b06c08034010001780100b06c160200d0040080000406c08034011340070100b2a01b0200d0040080100b06c930200d0040080000402c1b03401178007010b402c1b0200d0040080100b06c220200d004008
  | 9, 0, 1 => 0x100b4601b0200d0040080100b06c08034010001980000402c1b0200d0040070000402c1b0200d0900070100b06cb10200d0040080000402c1b0200d0001770100b06c08034010fc0080107702c1b0200d0040080100b06c0809c0d0040080100b39c1b0200d0040080100b06c080340100029840c0402c1b0200d0040080100b06c080340108c0082640402c1b0200d0040080100b06c08034560040080100b06c08034010005f8
  | 9, 0, 2 => 0x3dc0402c1b0200d0040080100b1941b0200d0040080100b06c082e00d0040080000402c080340108c0070000402c1b020011240070100b06c08034012dc0080100b06c08034011780082480402c1b0200d0040080100b06c08034ee0040080100b06c080340137c0080000402c1b0200d0fc0070100b06c08034010a80080740402c1b0200d0040080100b06cce0200d0040084240402c1b0200d0040080100b06c0803401044008
  | 9, 0, 3 => 0x100b06c08034200040080100b06c08034120040080100b06c08034010d80080100b06c08034011340082bc0402c1b0200d0040080000402c1b020120040070100b06c0803401000b28010d702c1b0200d0040080000402c1b0200d0a80070100b2801b0200d0040080100b06c080352a0040080001d0100b06c080340170100b06c08034011240080104f02c1b0200d004008
  | 10, 0, 0 => 0x402c1b0200d004007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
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
  | 0, 0 => 0x3ffc07e7e0000000000ff0000007f8000003fffc00e0000007c0000003e0007f807fffffc00000001ffffffff00000038007f81f0000000f8001ffe1e00000000000007ff80fcfffc3c381ce59990379acccb9c5966556fffffffffffffe0000000000000
  | 0, 1 => 0xfc0007ffe00003fff000000000007f80ff03fe000001fff000000000001e1e73be3f0f01f9ff86677ffffc000000000000000000000fc0007ffe00003fff00001fffe0000000000000078780fcfc0000001c019800340000039fc06650681c1f0000f87f9fe07c03cff0ff
  | 0, 2 => 0xe073966640de68000000000000000000ff000000000000003ffc000e0000007c000ff03e0007f87ff038033320680199973880ccaad03fc066000d000000fff819941a000000000000078780fcfc0000381ce400000000cccb9c59000007e01ffc03e70381e183f00f0c3e
  | 0, 3 => 0x3860600ce6b330e70659915a0707cf0f3fdff800000000000000000000000000fffffffffffff803803fc0068000007ffc0fff0f03fc07f81ff000000fff81ffe1e00000000381f07800000f3c03380e0f80007c3fc000000000000000000000000001fe000000ff0f0
  | 0, 4 => 0x383e000000003fc0f807800001fffff0003e1fe0000000000000000001e1e73be3f000001e000000038033000680000073880cca0dfc03f807e00ffffff0007e001e007f80000000000001fff000000381ce598003400cccb9c5966506800000000e07c1e000003cf00ce
  | 0, 5 => 0x7007f800d000000e7101ffe1a070700003e1cc7f81f00c3fc3fc01ff9fe003ffcff001ffe007f801c1f0000f87f9fe07c03c000000383e0001f0ff3c0000079e019c00070000001cc6601c00c3302b400001e1e73be300000000000007e000000000001fff80000ff0f0
  | 0, 6 => 0xfc7007ffe0d003fffe7101ffffa00000ffffffff800000003ffffff1f07fff83c030fffffe187f9881fe0003f007fe0007ffc0000f0e073966640de6bf3ee7f7f9955a00000000381f07f80000f3fc3f8000e000000398ff03e01e7f87ff039c800000001f9f73fbf00000
  | 0, 7 => 0x1f8c6999bf2194ccd18e9a66aa400e00cc001a007879cfeff32837ffffe000000000003ffe0000000001c000000731fe07003cff0fd000007879cef8fc0000079e019c00000f0039c0078780fcffc303b8ffe400000000cccbfff9000000000000000000000070000cc00d
  | 0, 8 => 0xfc7c18001f0ff003f07f87fe1fff8000fffc00000001ffffc0003c0000000000000ff0000007f8780039c3fc006f31fe0738b0ffffd007007f800d000000e7f01ffe1a38e0dcc341a32999bce23732974000e000000398ff0380187f87e8e07c4ccd01733986f0771cc5ad
  | 0, 9 => 0xfc7397ffe0de6bfffe7165ffffa0707c0003e1fe0001f0003fc03c0fffe0007ffff0003ffff8000781fe00000f80000007ffc0ff00ffc7397ffe0de68000000000000000070000001cc00000000000003ffffe1e18c41c0f0fe06007998800003ffce77c7ffe03f3fffffe
  | 0, 10 => 0x3fc0000000003c3cffffe0000000000f0039c0000000fc03c303801c0199803782c0c39c5966546fe000000000001fff83f3f000000070066000d000000e7f019941bf807f00fc01ff8001fff03ffc3c00001e1e73be3000000007800701c1f3fff07807fe07c03c00f00
  | 0, 11 => 0x3fc07f81ff0000000000000001f8f83fffc1e01807e0ff0c03c0381ce4666fc865cccb9c5919aa90039c330006f31980738b0ccaad00000660000000000e00019941a00000ffffffffffffffffc00003fe00601ffc00300ffe001ff807fe3ffc03f07ffffff83fff000f0
  | 0, 12 => 0xfc7c1fffe0f00fffffffffffffe07f80000000000001fff0000003f000000000000fffc00000000001ffffc3c18839e1e7c0c0f0cc1fffff8786310703fffff861fe63c0e72ffc81bcd7fe5ce2cbffff7f0001fff80000000000007ff80000003c3ce77c600003f00f0c0e
  | 0, 13 => 0x3860600ce68000000000000000f8300001e01ff800ff0ffc3c3f00000007fffffffc000000007f039cb33206f346668c74d33552fffff807fffffc03fffffe0001fc0e72ccc81bcd60600e0cb0223001f01fe003c000003ffe07ff87800003c3c00001ffe00000ffcf0
  | 0, 14 => 0xff83e7ffff0ff3ffff8079ffffffffffffffffff8787f0303ffffff000000000000fffc00000000001fe00000f80000007ffc0000000000060000c003c3c07e7f8101800000000000006601c0003302b7f1f061e180400fffffffffffff803803300068000000000000000
  | 0, 15 => 0xfc7fffffe0fffc03f07ffe01e0007f80ff03fe007ffe000fc003c3800e199900398cccb801866556fe3e0ffff07807fe07c03cff0ff000007879cef8c3c3f81801e66200000ff000000000000003ffc03f1f061e1f07e0f00c007e781e700380330006801818738b2cca0d
  | 1, 0 => 0x3fff8000ffc0000007fffe01fffff00000000000000003ffffc0e0f80007c3fc00fc1fe1807807039cb33206f3598070030cc0ad03fc07801ce000000fff81e181c000000f0c620e78780fcfc3ccc4000e000000398c0000018600460fc6370f11e70d8788f872c399c
  | 1, 1 => 0xe38c6e665f219733218e9b99545f807ffffffffffffe000ffffffffe3fe67ffcbfffffc63bf99af900000000000001e000003c00000fc7fffffe0fffffff07ffe01fe000000c0c019c178780fcff022300fc01fe07f4000003fc407ff87fe01fffc0ff801fff8003ffff0f
  | 1, 2 => 0x7879cef8fc3c07e7e00001f807ffffc01fffffe000fffffc3f000001f80000fffc0000000787039cb33206f35f9f73fbfccaadfffffffffffffffc0f8079fe1fffffffffffffffffffffffc0000001ce40000379a00039c5900006fffffffffffffe1e1fc0c0fffff
  | 1, 3 => 0xe0739000000e63332e71659815bf8e72ffff9ffdffffcfeffffffc00001e1e03382f0f01c1978666000000000000000000000000000000387f8000e63300e0061fff5a00070000001cc7f81f00f3fc3ffffffffe07fc00fffffffffff87fffffc000000001e1fc0c000000
  | 1, 4 => 0xff8c6fffff2197fff18e9bfffe40718d0003e432800031d34000080e3006607c8000003ffe07ff87f03fcbff207f3599973ff2ccfadfc7f9fffe0fe6f33fe7fe799f5bfffff000000007f81f00f0000000e3006607c80000000000000007ffffffffffffe0007ffc0fff0f
  | 1, 5 => 0xfffff8001f0ff3fffffffffe1fe00000000381f078780fcffc033801c0198003400ffffffffffffffffe3ffffff8ce67f8ffcf33f52e073966640de6b332e716400001c0e72ccc81bcd0000000000000381ce59990379affcb9c597fd7e81fff3fc0ffff9fe07fffcfffff
  | 1, 6 => 0x60600ce0b0300706581119f8e72fffc1bcd7fffce2cbfffc000001fffffffff0f01f9fffffffffffffffffffffff80000ffff0e073966640de6b3320000199541f8000fffc0000000000000000038fcfd9997f7feffcbfc5f7fd7ff039cbfff07f37999738b2ccfad
  | 1, 7 => 0xfffc07fffff003ffffff81ffffe00000fff39df1f8780fcfffff3bf1cff99f837ffffff9c5fe657efffffc3c3000001e1fc0c00f330fffff800600073fffffffe000600707c0003e0007f81f00f3fc3fff1ce5fff8379a00000000000007039cbf3ee7ff7f9f73fbffceef
  | 1, 8 => 0x7ff9fff8c00000001fff9fffff2ffffffcd7ffffffcbffffc0e3186607c864330063a619aa97e0003c3c00001fff80000f0cc0000007fffcef8fc3c07e7fffffdf8e72fffc1bcd7fffcfeffffff47e31a060fc865030463a681889000003c3ce77c7e1e03f3ffffff
  | 1, 9 => 0xfc7397fffcffec00000000000000707cf0f3fdfffff9ffcffff3fc0e0180007c064ff0060067f87900380000006800000738800000dfc7f9fffe0fe6ffffe7fe7ffffbf8e72ccc81bcd7fffce2cb32ab7f1c01fff8340000039c4066506800003f3ee7ff7e1e03f3ffceef
  | 1, 10 => 0xfc0007fffcef8ffff07e7fffffc0700c0003e03200000000000003fe019ffffc064fffc60067fff97fc1fc03ff87ffffffc03fff0ff0003e000000ff3fc000078001e1f8ff3fffc1fcd80000000000003f1ce5fff8379acccb9c5966556f039cb33206f35fffffffffffff
  | 1, 11 => 0xe000066640000333200001995400707c0003e1fe7f81f00f3fc3c381ce5ff90379acccb9c597ffd681fe0ffc0ff8060007ffc3fff0ffffc0000000003fffffffe00001ffffffffffffff8780fcffc333bf1f07fff83c0300fc1fe1800007039cb33206f340000000000000
  | 1, 12 => 0x3fc07ff9fff8fc3cffffffff9e00000fffffffffffffffffffffc00001fe000000f0f01f9ffff807e39ff33f06fff999738b2ccaadffffffffff0ff0000000000000000e00cc001a000001ce203fe837f1f07ffff3fe3f0fc1ffff87e7000003c3c0700601e03f0300c00
  | 1, 13 => 0xfffff8001f0ff3fffffffe0000000000f0f00000787800003c330000001e1e73be3fff01f9fffe7f000003c3c07007e1e03f3f00c00ff8c07ffff2003fff18e81fffe5f8e7fccfc1bfffffe000fc003c3f1ce400000000ffff9c590000000000000000001ffffffffff0ff
  | 1, 14 => 0xffffff879cef8fffffffffe199df8e72ccc81bcd0000000000000381ce5f9f0379afcfb9c597e776fe3803fff06801fff80000ffff00000000000000000007e000000000000fffc0000000000003fffc00ff01fe07fc0000001f807ff877ffffc00000001ffffffc000000
  | 1, 15 => 0xe073966640de6bff2ff17dff5fe3818133340400801a01d04014000fff800000000ff03fffe00000000003c3c00001e1e03f3ff0cc0e073966640de6bffffffff9955bf8e72fffc1bcd667fce2cb33eb781c059990340200cb9c41665068fc634ccdf90cbe7e8ff7f33552
  | 2, 0 => 0xe073966640de68000e71019941a3f18d3337e43280000000000003f00e000000398ffff80186605681fe03fffffffe0007ffc0ffffffffffe6640de6bffffffff9955a0707c0003e1fe7ffffffffffffc0000000000000ff03e01e7f87f803803f3c06801e1e73880fcecd
  | 2, 1 => 0x7007f81cf000000e7f01ffe1ff8e72fffc1a007fffce2cbffff40000000000000cccb9c59665568001c00000073000070000cc00d0000079fbfef9fc3c07e7fe7bbc00e00fff01bc17879ce2cbfff37ffffffff80000ffffffffffff800380330006801999738b2ccaad
  | 2, 2 => 0xfc7397f800d003fffe7165ffe1a00070000001cc7ffffffffffffc0e301fe07c800000063a07ff8101c1f0000f87f80007c00000000007c07f800f000000e7f8199e1a071803303e400000031d00cd4087e31a0608c00403046020018880fc634000f80c86668c74d33052
  | 2, 3 => 0x7879cef8ffff07e7fffffc00000000000007ffe000fc003c00000000000000fff3ff9fffe7fffffff332feffc000000000000000038000000e63f00e00799815bfffff0f0c620e0781f00003c0c400001ffe7ffe3f0f01f9ffffe7f1ffcbff2fff359997fff2fffaf
  | 2, 4 => 0xfc73fe6640de6bfffe717f9955a3f18d3303e400199a31d34cd40bffffffff8379a00000000000007e3803fff06f05ffff38b2ffffdfff3f7ffffdffbfffff17dffffff8e72fffc1bcd7ffe00003fffc381ce59990379aff0000007f87801c030000f80c86600c00c33052
  | 2, 5 => 0xfc03f99fff2ffffff0007e66be407f80000000000001fff033003401c0198003400ff039c407fd7ef039cb33206f35e1e03f3f00000000007f81ce00000007e01ffe1dfffffffffffffe665ce2cb32ab7ffffe0018c41c0f0fe060000188fc634ccdf90ca0000c74033502
  | 2, 6 => 0xfc0387ffe00e63fffe0061ffffbf807ffffc1ffffffe000fc03fc0000e0000703f8ff03801e7f87fffc1f000000001ffffff3f00000fc03e007e00ff3fff00078001e00718d0003e432999a31d34cd548000e000000398fc0380187e076fe3e0c3c300800001800c000300
  | 2, 7 => 0x383e0001f0ff00000000000001fff8ffffffe33807e3ff3c03c08000e000000398ccc39c1966056fe0003fff07807fff80000ffff000038000000e63fc000001fe1e1f8e72fffc1bcd7ffffffffffffffe0f800000000ffffe01e0000071f9fbf3effffe0000000000000
  | 2, 8 => 0xfc73fe67e0dffc00000000000000007c000001fe7f81c00f3303f7f1cff99f837fffffffffffffff81c1f000000001fe07c03cff0f003fc07f81ff0000001ff8067e05f8e00fffc1a0000000000000003f0001fffffffffffc00007fffff039cb33206f35ffff38bfccafd
  | 2, 9 => 0xffffffffe00000000000000000007fff0000620e0001f030000004000e000000398cc038018660568001c000000731f9e73f3fcc0ade073966640de6b332fffe5fff5ffffff00fc01ffffffffffc003c000001e1ff3bfff0f01f9ff867f000000000000006668c74d33552
  | 2, 10 => 0xe073966640de6bf3ee7f7ff9dde07f80f003fc000001fff03ff03c0e0000007c0000003e0007f807803803f000680000073880fce0d0003866640de6b300e00619955a3f18d0037e432999a31d340014bf1ce400000000ffff9fdf8000001fe03fc0f80000007ffc0fff0f
  | 2, 11 => 0xe073966640de6bfffe7165ffffbf807f00fc01ffffffc00ff303f40ff01fe0000000003ffe07ff807e3fcffff07f37999738b2ccaade07f9e6640fe6f332e7fe79955a00070f0f019cd7ff9ce0cbff3f40000000000380f0f01f9fe0046000003fffe77c600000000ffffe
  | 2, 12 => 0xff8007ffff0003ffff8001ffffff8000fffc00007ffe0fcfffffc001c01980034000003ffe07ff87fe39c800000731ffff38b2ff0fde0739000000e60000000000000000000000000000787f03003ccc7f00e1fff8339affff9c197fffef1ffc800000001f9f7ffff00000
  | 2, 13 => 0x1f8c6999bf2194c0c00e1a60885f8ff3ccc81bcd667fcffcf32ab7fff1ffffffc6700000000000007e39cbfff06f35fff83832ffffcfffff800000003c3cffffe000000700c0003e0327f81f00f3fc3fff1ce5fff80398ffff9c597fffe81c1f0000f87f9e000003c00000
  | 2, 14 => 0xe073966640de6b3320006400141fffffffffffffff81f00f00000000001e1e73be3fffc1f9ff867f7e39cb3f306f359f9f38b2cfbbde0739667c0dfeff3ee717f995da0707c0003e1fe7f81f0003fc3ffffffe00000000fffc00000000001fe3c000ff8ce0000ffcf00002
  | 2, 15 => 0xfc7c07ffe0f00003f07f8001e01f8f83fffc1e0180000ff0003c03f0001ffff3be3000000000000000380330006800000738800000003fc07f81ff003c3cfffffffe1e07fff0003ffff8001fff000003f81ce59990379acccbffffe65578000000000000000000000fffff
  | 3, 0 => 0xfc7c1fffe0f00c03fe7f8799e1bf807f00fc01fffffe000ffffffc0e0000007c0000003e0007f807803e0c0000780600003fc3000000073900000de680000000000001f8e72ccc81bcd7ffe0000000000000e00000039800000000000007039ff33206fff999738bfccaad
  | 3, 1 => 0x383e7879fefffc3c07e7fe199c0707c0003e1fe000000003c00380e3000007c800000063a0000017ffffc3c3188380007c0c00f30103ffe0001ffff0000ffff80001e07fff0003e1fe0001ffffc0003c7e31a666fc8650304602019aa90000000000000000070000ff00d
  | 3, 2 => 0x7879fefffc3c07e7fff9fe0718d0003e432fffffffffffffc0ff01fe0034000003ffe07ff8681c1f0000f87f9fe07c03cff00ffc03f800000003fff0007e00001fffffffffffff8001fff0000003f1fe7fff83f9bffffffffffffffffe0000000001ffffffc000000
  | 3, 3 => 0xfc03ff87fceffffff07e7fe19fc0000000f001f1f878000fc00303f1cfffff837ffffff9c5fffffe8fc634ccdf90cbffffffffffffffc0007ffe00003ffffffffffffe00000000000007ffe00003fffc3fffffffffffff0003e0007f8078038033000680000073880cca0d
  | 3, 4 => 0x383f8001f0ffffc0f807ffe1fff8e72ccfc1bcd7fffce2cb32bf7f00fe01f803fffffffffffffff81fe03fcdff8ca0007ffc0fff5f007007f800d00000000001ffe01c0e72fcf81bcd00000000000003fff01ffffffe3000000000000070380b332068040190388200a00
  | 3, 5 => 0xfc03f806400e6bfff0007e00141ff18dffffe432fffe00003fffc00e0f80007c3fcffffe01e7ffff81c1f0000f87f9fe1fc0fcff3fffc0007ffe00003fff0007ffffe007f80fc039e000001fff03f383ff1ce799f8379bccff9c59e655681c1f0000f87f9ffffc03fff0ff
  | 3, 6 => 0x38c68001f21940000000000001fffffffffffffffffce2cbffff400001fff83c0300000000007800001c000000731999738b2ccaad0000060600ce0bc3c07e7e0000007000ff03fc000001ffc03ffc3c0e0000007c3e0ff03e01e7f87f80000000000001fe070000ff0fd
  | 3, 7 => 0x3fffffffffffc000f8181ffffffffffcc001a007ffffffff328340ff01e1e73be3f0f3fffff86677e39cbfff06f3400073880fff0dfffffffffffffc0000000001e0007f80ff03fe007f81fff03ffffff1f07fff83c0300fc1fe1ffffffe0003fff00001fff80000fffff
  | 3, 8 => 0xfffff8780310003c3f81801e603c0e72ccc81bcd60600e0c80000000001fe000000000380007ff86fffffffc0ffff80000000000000038ff8001f2ffc00018efe000040700c0003e0320000300300000bf1f07fff83c03fffc1fff807f800000000000001e1e03f3ff0cce
  | 3, 9 => 0x3fc07f81ff000000fff81e181dc007200c801cd6665c00cb302b400001ffffffff000000007ff87fe3fcffff07f3601f83fc300f0003fc066000d000000fff800000000070000001cc0001c00c00003781ce5ffffffffcccb9c597ffff80000333206f3400000000ccaad
  | 3, 10 => 0xfc0007ffe0000003f0000001e01f8f83fffc1e0180780fc0c03003ffffe00000000ffffe01e000007039cbf3e07f3799f73fb3cceadfc03f800000ff3fff0007e001e1ff18dffffe4328000000000000381ce5fff8379acccb9c597fffefe01fc003000381e18000000030
  | 3, 11 => 0xfc001fffe0000ffff00007fffe1ff1ff33ffe5ff80000000000003f1ce59990379affff9fdfe6556fe380330006801ffff3880cca0d03ffe000000003ffcffffe00001c0e7eccc81bff7fe5ce2fb32bf400001ffff3fe3f0f01f9ff87e77e3e0ffff07807fff83fc3ffff0
  | 3, 12 => 0x1f8c6999bf2194cc018018660a400070f0f001cc7e79c00c3f33b4000fe000003ff0000001f800007ffffffffffffe00000000fffff000007fffffffc000000000000000000ff03fe00000000003ffc3fffffffe07fc00000000000000001c1f000000731fe07c03cff0fd
  | 3, 13 => 0xfc03f807e00ffc0000000000001f8e72fffc1bcd7fffce2c8000000fff9fe07fffc0003ffe07ff8781c1f3c3cff7fffe07c03cff0ff0000078780ce0bc3c07e7fe1998000003337e432800000000cd548000e000000398cc0380187f85681c600cccf90c26060c74d33542
  | 3, 14 => 0x7ffffffffc3c07e7fe199c00e00ff001a0000000000000003ffffe00000000ffffffff8007801fe03fc0ff8000007c000fff0ffffff878631070003f81800060200000f0f39df1f87e0ffffc3f38000e000000398ff03801866056fffffffffffffffff8003f000f0
  | 3, 15 => 0xff8ff807ff2ffffff18efe001e5f8e72fffc1bcd7f81c00c3fc3f7f00e1fff80398fffc00007fff87e39cbfff06f35ffff3880ffffdfffff800000003fff07e7e0000000070000001cc6601c00c0000000ff01fe07fc00fffffffffffff800000000000000007ffc0fff0f
  | 4, 0 => 0xfc03fffffffffc3c300001ffffffffffff03fe007fffffffc00003f000601f8000300fc00018000001c1f0000f87f9f807003cfc0ef03fc07f81ff000000fff81ffffffffff000000006665fffc80000381ce5ff90379a000000007ff8001c000000f80000000c00033002
  | 4, 1 => 0xfc7c180000000003f07f86000003f18d3337e432801a31d340140bffffffffffffff000001e78067000003c3ce77c600000000f0ccefffff800000003fc0ffff8000000718d3337e432800031d34cd54bf1ce5fff8379af0f01c19786667039cb33206f359f9ff8f2cfbbd
  | 4, 2 => 0x3ffc07e7e00001f8e7fcccc1bcf67e7ce2cb32af40e0f80007c3fcff00001e7f87f7ffe0ffffff80601ffffc3fff0f007c07f800f00000007f8001e000707c0003e1fe7f81f00f3ffffc7e31a666fc865333463a6800007ffffffff07807ffffffff00f00
  | 4, 3 => 0x3f07f8601e0007f80ff03fe000001fff0332837ffffe181004180f0fe0600611081fff3ffcffffe0000000000000038c68001f2194000ffffe0001fffffffffffe000000000000000000001e1e7fffff0f01f9ff8667ffffffc3cff7fe0000000000000
  | 4, 4 => 0xe073966640de6b332e7165ffffe07ffc0003e1fe7f81ffff3fc3fc7e018666fc0643334600619aa97e39cbfff06f35ffff0030ffffd038061819f2194ccc18e1a668a5fffff0f0c620e0787f030000003ffffffe07fc000003ffe07ff8781fe03fc0ff8000007ffc0fff00
  | 4, 5 => 0x78631070000000001e66200000f0f39df1fffffffffffffc0000000000000f0f01f9ff866701c1f3fffffffffe07c03cfffff000000001f0ff000000001fe1fff8f83ffffffff807e0ff0fffffff0001e1e73be3fffc1f9ff86677e0003fff00001ffff0000ffffd
  | 4, 6 => 0xffffffffe0de6bffffffffffffbfffff0003e0007fffffffffc03c01c01fe00340000039c406650680000003f007fe00000000000f0fc7fffffe0fffffffe7fff99ffbf8ff3cfcc1bcd6667ce3cb32eb7ffffe0000c41cffffffff80000f1ffcb33206f359997fff2ccaad
  | 4, 7 => 0x3fc07fffff000000fff81ffffff807f00fc01fffffe000fc0000381ce59990379a00c81c410050000000003c007c7e1e03f3f000c0fffff8001f0ff3fc0f8079fe1fe07f80cc03fa000001fff03fe83c00000000000000003ffff80007f039cb33206f3599ff3ff3ccfad
  | 4, 8 => 0x383e0001f0ff3fc0f8079e019c07f80ff03fe000001fff03fc03f81ce59990379a0000000066556fffffffffffffe001800c0003000070066640de68000e71019955a00e00000000000001ce203300340fffe0007ffff0003ffff8000001c1f3fc0f87f9fe07c03cfffff
  | 4, 9 => 0xe07397e7c0de6bc3c00001e1981c007200c801cd6664000c8002800ff01fffffc030003ffe07ff87800003fffffffffff8003ffffff000007ffe0f00fffffffffffffe3800d00340032999a0003400143f00e1fff80398cc03801866056f039cbff206f340000000000000
  | 4, 10 => 0xfc7387ffe0de63fffe7161ffffa3f1803337e400199a31d00cd5480ff01ffe7ffe30003ffe07ff87f039cb33f06fff999738b2ccafdfffffffffffffc03f07f8601e01f8f83fffc1e0180000000000003ffffe0000c01c0f0fe0600781881c1f0000f87f9e007c03cff0cf
  | 4, 11 => 0xfc0387ffe00e600000000000001ff07cfffffdff80000000000003ffffe00000000fffffffffffff80000000000001ffffffff00000000000001ffffc000000000001e0707c0003e1fe6601f00c3fc2bc7e31a666fc8653334000019aa801c1f0000f87f9fe07c03ccc0ad
  | 4, 12 => 0x38007879fef8fc3cffe7fff99e00070000381fc7e01c00f3f03bc0e0f80007c3fcff0000007f87801c1f000000731fe07c03ccc0adfffffe6640de68000000000000000e00fcf39ff1f879cfefff3b3f8fcfd9990379affcbfc5f6655681c1f0000f87f9fe00c03c330f2
  | 4, 13 => 0x3fc07ff9fff8c0000000000001c7e7e0003e1fe7fe5fe2fbfc3fffff01ffffffe3ffffffffffffffffffff3ee7ff7fffffffffceefffffffffffffffc3c07e7e00001c0000fcfb9df1fe7c0fcfff3bb80fff9ffe7fffffff3fffffffff81fffc000000000007ffff00000
  | 4, 14 => 0xe07396665cdfebf32e717df95dff8000ffff9df1f8780fcffc333bffffffe000000fffffffffff807fffffc3ce77c7e1e03f3ff0ccee3f396665fde6b332ff165ff55e0707cc0c3f9ff7fe1fe0fbfe3fc0e0f8000703e0ff03e01e7806771ffcbff2fff340000000000000
  | 4, 15 => 0xe3ff97ffdfffeff3effffffffde07f80ff03fe000001ce203328340e0f9e1e7c3fcfff3e01e7fe7f8001c3c3ce77f7f9e73f3ffccefffffff879cef8ffffffffe000000000030338430981801c34c110bffffffffffffffcfb9fdffe777fffffffff00001ffffffff00000
  | 5, 0 => 0xfffffffffffffffff0000000000070000003e00000000000000003fffffffe7ffe3fffffffffffe7fffffffc0ffff9ffffffffffffffc0000786000003c3000001e66007000000000000001f0000000000e0000007c3e0f003e01e7f867fffe03fff00001ffffffc0ffff0
  | 5, 1 => 0xffffffffffffffffffffffffe1e0707c0003e1fe0001f00f00003f8fcfdf9f7fffffffbffdffff7f81fe03fc0fffc1e007fffcfffcffc0007fffcef8ffff00001fffe1c0e72fcfb9ffde665ce2cb32ab7fffffffffffffffcbfc5f7fd7f81c1f0000f87f998070030cc0ad
  | 5, 2 => 0x3ff87f81ffe63300fffe1fff5e0707cf0f39df1fff9ffcffc333bffffe00000398ffffffffe6056fffe03fffff8000007ffc0fff0fffffffffffffff300e00619815bfffffffffffff800000003ffc000e0f80007c3fcfff3ff9fff87fffffffffffffffffffffffff0ff
  | 5, 3 => 0xff83e7ffffeffffffffe7fffffe07f800003fe000001fff000003ffffff9990379affffffff8000001fe03fc0ff80000003f00f0c0eff83e7ffe00003ffff8079fffe007f80ffc3ffc16061fffcbffe3c01c01f8073c0000039fc07e707fffffffffe77c7ffffffffffffe
  | 5, 4 => 0xfffff800000003c3c07e7e00001fffffcccbfbff7fffffffffebfffff01fffffc0000000000000007fffffffffffff9997fff2fffaffffff8786310700000000000001ffffffffffffff87800003c33038fcfc00000000ffcbfc5f000007039cbf3ee7ff60000000000000
  | 5, 5 => 0xfffffffffffffffff07e7fffffdc707ccccbe1fe7fe5f00f3febfc0000000073be300001f9f800077fffff03006705ffffffffc088cffffffffffffffffcffe7fff9fffffffffffffffff8000003fc3c00e0f9e007fbfcff03ff9e7fe7fffffffff2fff35fffffffffffaf
  | 5, 6 => 0xe3f3f6665fdff80000000000001fff80fffffe007ffe00003fffc381ce4181004180c0b804006110fe39cbfff00001ffff38b2ffff00383e000000003ffcffe7e00001c0e72fccb9fcd6665cfecbf3abffffffe0073800fffffffff86077fffffffffffffffffffffccaad
  | 5, 7 => 0x3ffe7f81ffff0000000000000007fff0003ffff80000000000003ffffe00000000ffffffffff8787fffffffffffffe1e7fffffffcffffffffffff003fffffffffffffc7ff2ffcbffcd0001fff03ffc3c0ff01ffe7ffe3f0f01f9ff86677e0003fffe07c1fff8003cffffe
  | 5, 8 => 0xe3f3f6665fdffb332e71659955bfffffffffffffe665ce2c800003fffffffffffff00001f807860701fe003c0188000007c0c00f301ffffe7fffffff3fffffff9ffffe07f80fff3fe007879fff03fff3c0fc019807f4000003fc407fd0781c1f0000f8001fe07c03cff00f
  | 5, 9 => 0xfffc07f81ff003ffffff81ffe1fc7ff2ff03fe006665fffcbffc3f81ce5e1e73be3fcfb9fdff866701c1f0000180381e07c0000f03103ffe7f81ffff3fc0f8079fe1fff8000fffc19c17ffe0e0cbffff3fffffffffffffc0c01c19604467ffffffffffffe00073880cca0d
  | 5, 10 => 0xfc0007fffce003fff07e01ffffc0707c00000000000000000000000ff01fe07fc000003e0007f807f1f9fb332feffdfe07c03cff0ffffffffffffffffffff8079ffffe3f18d00000000199a31d34000000fff9fe07fc00ff03fffe7ff8781fe03fc0ff80000000000fff00
  | 5, 11 => 0xffffff879fefffffffffffff9ffc7ff2ffcbffcd6665ce2cb32ab7ffffffff80000fffc00007fff801f9f3300feff9fe07f8bcffafffffffe6640de6b332e71659955bfffffffffffffff81ffff3ffffffffffffffffffffffffffffff801c1c0000f87319807c030ff0af
  | 5, 12 => 0xff83e0001f0ff3ffff8079fe1ffff07cffffe1fe00000000000003fffffe1e73be3000000000000001c003c00ff0000007ff00ffc0f03fc00000000000000000000001fffff000000006665ce2c8000038ff01ff97fc00cccbffe07ffd7ffffffc3c00001fffffffff0cc0
  | 5, 13 => 0xffffffffffffff3320000199541ffffffffffffffffffff03ffffffffffffffc3fcfffffffffffff8e0000ccd000006668000033550fffff8001c0f83ffffffffe019dc7ffeffcbffff7fe5ffffbffffffe0f9ffffc3fcff03e01e7f87ff039cbf3ee7ff7e1e03f3ff0cce
  | 5, 14 => 0x1ffffffffffffffffffffffc333bfffff99900000ffffffffe65507fc1f3ffff87f9fff80000ffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff5efd5510a90ffff7fffeabe0db4948ff5d409a7faea4b03fffc00e840aa07d4885503e48a7f807fffffeaa885487ffffffff55f0693e907f81f5221557fb7a9ffe1ede2dff5ff55bbfff8ffcffff3db83ce59991779acccb9c5966556ffffffffffffff5544242baa0f9
  | 0, 1 => 0xfe4a47ffea04d3fff52581fffe127fa0ff03fe442aaffff53ffc3c9452fe1e73be3f0f0bf9ff86677ffffeaa8854875544242b00000fe4a47ffea04d3fff52581fffe16eb97aaa21521fafeffffd57c1a4ff41dc057c88555fffea6ef87a5d1f1557faff9fe07c93cff0ff
  | 0, 2 => 0xe0f3966645de6a220840451015324900ff0140002aaea4b03ffc012e8d0aabfd5bcff03e48a7f87ff079833322eb3199973890ccaad93fd077015f221557fffa9bbe1e4a297a0a21521f8785fcfd4301b83ce511002202cccb9c5922502248b23c03e7128b4a17f14f0c3e
  | 0, 3 => 0x60b3962645de6b330e70659915adf6fff5ffffffd551090aea83e40000000000000555dedea2af83497c83fc07e910aabffbd4fff0f93fd07f81ff221557fffa9ffe1e4a297f0f39df1f8505b4ffc03392e8f8aabfd7fcaa0200145507ca5012155750269fe028000ff0f0
  | 0, 4 => 0x4ba3e000100903fc0f9278aa00dfffffffffffffd551090aea83e49452fe1e73be3f0a0b69ff80674078833002e91088973890cca0d6c02f807e00ddeaa800056001e127fa0aa0214002aaffff5157c1b83ce59901768acccb9c5966506808051414e27c1e001493cf00ce
  | 0, 5 => 0x92f907f80fd221557f75a1ffe1a97478555febde7f81f24d3fc3ff617b954b82b74aa5c1b74007f825d1f1557faff9fe07c93cff0ff4ba3e2aaff5ff3e80a9279f41fe814704448abcc6601c20c3302b49452fe1e73be3a0a01215d00647f2523fff50269fffa92c0ffff0
  | 0, 6 => 0xfefb47ffefd6f3ffff75a1ffffa00000555deade000000002a83e6d17075540280305fd5b6182f8049fe82a9785268aabfffd455ff6f7ffbf7755ff6ff7ffffffbbf5e9605c555fc9fa7f80f24f3fc3f92a8f0aabbd7bcff03e49a7f87ff2fbdea2885487f9f77fbf54e06
  | 0, 7 => 0x1f0c6999ba2194ccd18e9a66aa54beb7eca2bf65fa7ddfeff7383ffffff55442a43ffffffffaaf8325d1f1557faff9fe07c93cff0ff2514bf879cef8fc282da7fe019c4a297f0a39d61f8785fcffc303bcffe555042a02dddffffb2af830050811002a91088070810cc00d
  | 0, 8 => 0xb45c1fffeff6fc03f06d8755ff3fc948fffd409a555052452a83db69291feba8134ff5d49607fff86d7de3fd77ef79febfbaf0ffffd93fd07f81ff221557fffa9ffe1f19e2dcc34ba76b335ce267329752a8f0aabbd7bcff03c4187f87eaa57c599a2bf33986f0e71cc5ad
  | 0, 9 => 0xfefbd7ffefdefbffff75e5ffffa9747c555febfe7f81f24f3fc3fc06d6e00057ecb0002b69f80007c9fe83fc0ff910aabfffd4fff0ffffffffffffffeaa884857541f2814704448abcc440100082202a76bad01e18c41c0f0f406007998ffaf7fffff77effffbffffffffe
  | 0, 10 => 0xb7fdbd5510a90fd7fffffeabe0c02280f0039c4028285fc53c303a83c659981778ac4cb9c5966546ffaf7eaa885487fffbffff55f0681f5076015f221516eff29b9c1ed805f00fc01bbfffef6ffd57fd89452fe1e73be3f0a0b69ff806725d1f000080481fe07c93c55006
  | 0, 11 => 0x93fd07f81ff220000848015401368b83aaa01401807e0db0c03c0383ce5332aa226cccb9c593352a6079c33122ef31989738b0ccaad80e10660055221112e31219941a00000555deade2aaef6f53ffffc9e846ab47d48b55a3e48bff807b60b7c03f056ef5540242b000f0
  | 0, 12 => 0xb45c1d5500a00d57f7ffaeabe0d6ffb7aaa21521faffffffd57c1bf929155400000fffd49602af80125083c3c48a51e1e41200f0cc1daeb40786310703d7d25801fe63f5f7affddfbdf7fefeebcbffff7f9291fffa8134fffd49607fff8128a5fc3ce77c7e1e17f3ff0cce
  | 0, 13 => 0x60b3962645de6a2208404510152942cb555d549bff80a900ffc3c3f929155415488fffd49602af84f079cb3322ef35332ce366995ab25b5b80515fb2c028ada7e0001fc1e72ccc8bbcd64614e0cb222b643f41dc017c88555fffea6ef87b70123d7f50269ffe29200ffcf0
  | 0, 14 => 0xffebe7ffff5ff3ffffb7f9fffffb5d685f5deade0787a0302bcfe7f9291fffa8134fffd49607fff849fe83fc0ff910aabfffd4fff0f2514bf0514eb0fc3c2fe7fa181c814604448aacc6601c2043302b64120014000000555dedea2af834078833002e9100004200088009
  | 0, 15 => 0xb45cbd5500a90c03f06dd601e0127fa0ff03fe44000109002a8027838e199915798cccb8c5866556da2e0eaa805006ab43ed17550062514bf879cef8e96b549d74a791b4948ff5d409a7faea4b03fffc245228b4a713e0f00ca4fe781e75078cb3202ed15899738b2cca0d
  | 1, 0 => 0x9248bff80a090d557525d7ffe01fffffaaa21521d551090ac000012e8f8aabfd7fcaa5e0974557fcf079cb3322ef3599072832cc0ad93fd07d01ce201557fffa9ebe1c4a297a5ae772ff8785fcfd6b0dd028e088915798c8028418640569d0c6b0f13670d8789b872c399c
  | 1, 1 => 0xe1462e665025473324ab1b99544d805f55fdebffd550000aea83e5fc3be67fe8b77bbb463b799af9128a5e82885487e1416d3f50006fc5efd57e0addeabf06dd601fe04a297e0e29de1f8785fcff4323a4fe41fe07f488555ffdea7ff87b6017d5687ad975540002baa009
  | 1, 2 => 0x2514bf879cef8fc3c2fe7fe199dfc95ffffd41bbfffea4baffffc1b009001f80134aaa000000007872fbdfb3aaffb7f9f77fbfdceaffffffffffffffffe8fda7ffe1ffffffffffffffffffffffffffffc02c640001768a0002941900006a451a15577ab7814040000aa0f9
  | 1, 3 => 0xe0f3966645de6b332e71659955bffffffffffffffffffffffffffc90425e1e333a2f0f09d1978666492402a8000000aaba92c055f00d2eb87fa4f5e63757f35e1fff5a814704448abcc6e81f24d3742bffffffff47fecbfffffffffff87ed75a0280000001e1e80c005300
  | 1, 4 => 0xff4e6ffffa25d7fff5af9bfffe40208500020420800011434000084c30066068800555defea3bf83787fcbbb22ff3599bf3ef2ccfadf4ff9f7745fe6f33fe7de799f5bfffffaaa21521ffd1fb4fd540184c3006606880000000200110007ffffffffffffffffffffffffff
  | 1, 5 => 0xffffffffffffffffffffffffffe4a297f0f39df1f8785fcffc333a03c4198017488555ffdea6ef87dfae3eeedd50ce67f8f7cf33f52e0f3966645de6b332e71659955bcbef7eceabfedd451090ae202a7abcf5bbbbf7beffcbdc597fd7eedfff3fd7ffff9febffffcfffff
  | 1, 6 => 0x2010960604ce0b0302706581119fdf7afffdfbdf7fffeebcbffff49452febfffffff0f0bf9ffd67ffffffffffffffffffeb6ebffff9e0f3966645de6b332c614599553fc948fffd409a555000002a83c3afcfdbbbff7feffcbfcdf7fd7ff079cb3322ef35999738b2ccaad
  | 1, 7 => 0xffff47fffff6f3ffffffa9fffff6eb97fff3ddf1fafeffffffff3bb3cff99f977ffeeeb9c5de657eed75a03c3100281e1e80c00f330fffffd5570a95ffffffffeabe6c9747c555febfe7f81f24f3fc3fffbef5fffbf7beaaa210115507cf2fbdff3eefff7f9f77fbffceef
  | 1, 8 => 0x2aa8f56a00000000154193ffffaffffffdf7ffffffdbffffc6c318662e8864331463a619aa97f2523ebc40241fffa92c0f5fc02514bfaffeefdfc3c2fe7ff59fdffffffffffffffffffffffffffc6c31a060c8845030462a681889128a5fc3ce77c7e1e17f3ff0cce
  | 1, 9 => 0xfffffffffffffeaa884857541f2df6fff5fffffffff9ffcffff3fd2c098aabe8174ff0160867f8790058800002e910000528100000dfeffdfffeffeffffff7de7ffffbfdf7aeee8bbcd7fffeebcb77eb7fbed1fffbf5bceeeb9c487757e928a5fd3eefff7e1e17f3ff8cef
  | 1, 10 => 0xff5efffffeefdffff7ffffffffc1600c1117403211000002088143fd299fffe8174fffd69e67fff937d1fd57ffafffff47c93fff0ff4802e002e00dd2a8000050001e1e9ff3eee8bfcdc4510908e202a7fbef5fffbf7beeeeb9c597757ef079cb3322ef35bbbffbf6ddfaf
  | 1, 11 => 0xe042066640044333242101995409747c555febfe7f81f24f3fc3ffcbee5ff93f79adddfdd797ffd6c9fe8ffc0ff916aabfffd7fff0ffffffd5510a90ffffffffeabe0dffffffffffffffd795fcffeb3fed17075540280300fc1b61807807579eb7777ef7d55042022aa0f9
  | 1, 12 => 0xb7fdbfff9fffafd7fffffffff9e00000555deade2aaef6f53ffffedd72fff46aa43f5fdfffffff837679ff33f2efffddd738bbccafdfffffffffffffeaa884857541f305e20dd01fa442aa5ee243fe836d572ff5e73be3f0fcbffff87e7120a0e8280500601e0360300c00
  | 1, 13 => 0xffffffffffffffffffffffffffe48000f0f10090787804803c3301bc5bfebffbbf7fff1ff9fffe7f128a5e82885487e1e17f3f50c06ff4e47fffa24d3fff5af89fffe5d9e7fccfcbbffd551080ae203e7fbef555402202ffffdd792af8200000000000000aabbdbd455f06
  | 1, 14 => 0xffffffd79cef8fffffffffebf9dfdf7aeee8bbcd55510808a202a793ce5f9f377bafcfb9d597e776ff7da3fff7eb79fffeb2c0ffff92514bd0510a90fc3c2fe7ea180c00000555d409a000000002a83c24ff41fe07fc88555fffea7ff87fffffeaa885487ffffffff55f06
  | 1, 15 => 0xe0f3966645de6b772ff36dbb55e2818122200400801a01904014036fff954042a40ff5ffffe2af83128a5fc3cc56c7e1e17f3ff0cc6e0f3966645de6b777ff7edbbf5fe9f72eee8bbcd667fcebcb33eb683c459901748a44cb9c49665069f8e7ecedd54cfe7e9ff7f73d56
  | 2, 0 => 0xe0f3966645de6b332e71659955a3e18d3337443291100102488143fbaf1ddd15798ffffcd786efd6c9fe83fd7ffb78aabfffd4fffffffffff7755ff6fffffffffbbf5e9747c555febfe7faff6ff3ffffc00000000000005501e48a2a803527883f3c6eb51e9f73a90fcecd
  | 2, 1 => 0x93fd07f81ff221557fffa9ffe1ffdf7afffdfbdf7fffeebcbffff4000000000000044498c48225022051c11122af3198070830cc0ad2514bf8fbeef9fc3c2fe7fe59bd6df32fff1fbd57affeebcbfff37ffffffffeab77ffffffffffffb4078833002e91088973890cca0d
  | 2, 2 => 0xfefbd7fd0fda2bffff75e5ffe1a814704448abcc6eaff6fd377ebe4d301fe068800555d6be27ff8125d1f1557faff9fe07c93cff0ff90fd077005f221117e7da199e1a2618033034400088a31d10cd408682100608800403044020018880f8634ccdd10ca6668c74d33552
  | 2, 3 => 0x2514bf879cef8fd7f7ffffebf9c00000000000000000000000000000000000000005551ed8a2ae037fffffffffffff5544242baa0f941a3a222555f63f00e9279b815fb5d680f0c620e0781a00003c0c49452febe7ffebf0f0bf9ffd667f9ffcbff2fff35bbbffff6fffaf
  | 2, 4 => 0xecf3fe6745df6fbbae71779955a3e18d33234420999a31d34cd40bfffffffffffffaaa21215d507cff7debfff7ef7dffffbaf2ffffdfffbf7ffffdffbfffff7fdffffffdf7afffdfbdf7fffacb8bfffe7abcf5bbbbf7beff8350117f87c858030445d00c86600c10c33052
  | 2, 5 => 0x6c02f88fea0ddeaa800056441e127fa0ee02be442aaffff5377c3f2bcd1babbf5bcff4bdc487fd7ef2fbdfb3aaffb7f1e57f3fd8caf935c07f81ee2015577ffa9ffe1dffffffffffffff775cf2efbabf5228d00018441c0a020000000188f8634ccdd10ca6668c74d33552
  | 2, 6 => 0xfeebc7ffef5ef3ffff35e1ffffad805f00fc01bbd550000ac003c12e8f8aabfd7fcff03e49e7f87ffffffeaa885487ffffffff55f066c02e007e00dd2aa800050001e00208500020420888a31d3445409028e0a8b357b8fc0384187e076c8240028000000001800c000300
  | 2, 7 => 0x6fb7ffaffffffeaa884857541f36ab87aaa21421807e1df3c03c0982ce58991779accc39c1966456ff2523fff50269fffa92c0ffff04aa3c2aaef5ef3fc0d0041fe1f3fdf7afffdfbdf7ffffefdbfffffffaf955440240ffffedfe2af8377fbfff7ffffff5544242baa0f9
  | 2, 8 => 0xecf3fe67e5dffeaa884057101f29147c445cabfe7701c20e3303f7b3cff99f977fffffffdffeefffa5d1f1557d06e9fe07c93cff0f6935c05d81aa0004571ef8867e05fdf68fffdfade555108002a83e7f9291fffbd5bcfffd49607fffcf079cb3322ef35999738b2ccaad
  | 2, 9 => 0xfffffffffaaddeaa884857541e00142000002204000100000000052a8f0aabbd7bcee0384187707eb2dbdf93aaffb7f9e77f3fdccafe0f3966645de6b777ff7edbbf5ffffffaafe15bbffffffffd57fd89452fe1ff3bf7f0f0bf9ff867f000000000000002228c34411502
  | 2, 10 => 0xe0f3966645de6b736ef76db9d5f27fa0ff03fe442aaffff53ffc3e4fa41fe07d488555fedea7ff87c07883f006e910a8b73a90fce0d40a38222455e63300e10619815a1a08d003604329110114340014bfffff55442a43ffffffffaaf8349fe83fc0ff910aabfffd4fff0f
  | 2, 11 => 0xe0f3966645de6b777f75e5bbf5ad947f44fcabfff751c20ef303f64ff41fe06a800555fffea7ff837a7fcfbba2ff3799d73cb3ccaade0f79e6645fe6f332e79679955add67af5fdfbdf7ff9ee8cbff3f49452fc1c53bc3f0f0bf9fe86470000015577236800000000aa0f8
  | 2, 12 => 0xffeb47ffff56f3ffffb7a9ffffffebdfffff55bbfffeffffffffda03c4198017488555ffdea6ef87ff7debfff7ef7dffffbaf2ffffde0f3966645de6a220840451015200000000000000286a030014c03fbef5fffbf7beffffdd797fffefbffdeaa885487fbffffff55f06
  | 2, 13 => 0x1f0c6999ba2194c8c08e1a648a5e9ff3eee8bfcde67fcfbcf33eb6fd71f776ea86722a01205910287f7debfff7ef7dffffbaf2ffffdfffffd5510a90ffffffffeabe0c1600c111740323b80f2471dc15bfbef5fffbf7beffffdd797fffea5d1f1557faff9f405493cfa0ff
  | 2, 14 => 0xe0f3966645de6a2208404510153fffffffffffffffd1fb4fffc3fc9452fe1e73be3f0f0bf9ff86677d7deb3f33ef3d9f9fb8f2cfbbde4f3be67c5dfefb3ae7177995da9747c555febfe7f81f24f3fc3fffffff55442a43ffff5b75aaf80008a1c000850860000650f00002
  | 2, 15 => 0xb45c055500a00003f06d8001e0168b83aaa01401807e0db0c03c03fd7bfffffbbf7aaa01215d507c4078833002e91088973890cca0db7fdbffd1ffb2fd7ffffffffe1e036b70002bf6580015b4fc0003f83ce59991779acccbbcdb66557800000000000000000000000000
  | 3, 0 => 0xb4fd1f7505f22d13fe7da799e1ad805f00fc01bbd550000ac003c12e8d0aabfd5bcff03e48a7f87f800a0c00005006000024030000000b1900005da280008404400013fdf7aeee8bbcd7fffacb8b77ea52a8f0aabbd7bcaa0200105507cf079df3322efb7999738bbccaad
  | 3, 1 => 0x6fb7ffafffffffebcafe7ff59fe9747c555febfe7d01524f3e83fc041000004080000002282000016d75a03c3188381e1e80c00f33101b5a00015fb20000ada780001e036b70002bf6580015b4fc0003c68210262a802403044020118a80150815407a910aa078810ff00d
  | 3, 2 => 0x2514bfafffffffc3c2fe7ff59fe0208500020420aaaef7f7557c1a4ff41fe07fc88555fffea7ff87a5d1f1557faff9fe07c93cff0ff6c02f80500090eaa80005600001fffffffffffffffffffffffffffd3fe7ddd17f9bddfffffbeefd7ffffa2aa885001ffffffd455f06
  | 3, 3 => 0x6d16ff87fcefdfebc2fe7fe19fc4801700f001b1d050000ac00303fbefffffbf7ffffffdd7dffffe8f8634ccdd10caeefbdfdd77f56fe4a47ffea04d3fff7b7a9fffec00000000000002aaea4b0157c03fffffffffffffffa3f69fff87fc97c83b802e910aabfbad0ddf0d
  | 3, 4 => 0x4ba3faaaff5ffffc0f927ffe1ffd9e7accfcbbdf7775ce2cb32bf5b00be01f80377fffdedffaaffb49fe83fc5ff958aabfffd4fff5f92f907f80fd221557d6581ffe13c9e72fcf9bbdd54510808aa03a7fffffffffffffaaa21215d507cd0280a220040040190308200a00
  | 3, 5 => 0x6c02f807400d4eaa80005600141fe9cdffff44bafffea5b27fffc12e8f8aabfd7fcff5fedfe7ffffa5d1f1557faff9fe1fc9fcff3fffe4a47ffea04d3fff52581fffe127fa0fe03be442aaffff53f7c3f93ce799d1779bcceb9c59e6556a5d1f1557faff9fe07c93cff0ff
  | 3, 6 => 0x10428001021040000081200001fffffffffffffffffefbefffff4000000000000000000000000002051c11122af31989718b0ccaad2514bf0714ef0fc3c2fe7fa191d27fa0ff03fe442aaffff53ffc3d2e8f8aabfd7fcff03e49e7f87fa551a15577ab79fe078810ff0fd
  | 3, 7 => 0xa102aaef56f000080001541f3fffffeea2bf65fffffffff77c3edff6ff5e73be3f5fffffffafe77f7debfff7ef7dffffbaf2ffffdfffffffffffffeaa884857541f3b7fe8ff5ffede7faffff53ffffed17075540280300fc1b61807807f2523fff50269fffa92c0ffff0
  | 3, 8 => 0xdaeb40780310203c3d01801e603c1e72ccc8bbcd64614e0cb222b64ba41fe03d488555fcd687ff86ffffffffffffff5544242baa0f90104b80010290c00008a5e0000402004000200200000104300000ad17075540280300fc1b6180780128a5e82885487e1e17f3f50c06
  | 3, 9 => 0x93fd07f81ff221557fffa9ffe1ec147244c8abcd6641c20cb302b400000aabbd5bc000000005507cfa7fcfbba2ff3711fc36e388fa993fd077015f221557fffa9bbe1e014300000ab440001420c00003783ce5bbbbf7becccb9c597757e8000011122ab3000000000880a9
  | 3, 10 => 0xb448055500000003f0258001e0168b83aaa0140180780d80c03003fffff55442a43ffffffffaaf83727bcfb3a2ff3799f73eb3ccead6c02f807e00ddeaa800056001e1fe9cdffff44bad55001026a83c383ce5bbbbf7becccb9c597757ea40120003000281400000000030
  | 3, 11 => 0xfe4a5fffea04dffff52587fffe0fe1df33ff45bbd550010ac883c3fffffddd57fdbffffffffeefd7ff7da3ba82e911ffffbad0ddf0dfffffd5510a90ffffffffeabe0dd1e7eccdcbbff7765ce2eb32bf49452fe1e73be3f0f0bf9ff86677f2f2ffff5526ffffab6c3ffff0
  | 3, 12 => 0x1f0c6999ba2194cc818a1a660a4c9470f4f9abdc7e79c68c3f33b40002e0000024300000015800007fffffffffffff5544242baa0f9000002aaef56f000000001541f2000005501ea44000000002a8027fffffff47fecbaaa21215d5004a5d1f1557faff9fe07c93cff0ff
  | 3, 13 => 0x6c02f807e00ddeaa800056001e1fdf7afffdfbdf7fffeebcbffff76fff9febffffcff5ffffe7ffffb7dbffd7ffffffff47ed3fff0ff2514bf879cef8fc3c2fe7fe199c0000011154012000000000881410a8e0aa93d798dd03c4187f8568b8614cccd10c26268c74d33542
  | 3, 14 => 0x2514bfafffffffc3c2fe7ff59ff25f20ff01fa44000108002a8027fffff55442a43ffffffffaaf8349fe83fc0ff910aabfffd4fff0f90e9005001102000380180006024a297f0f39df1f87e5ffffc3f392a8f088915798ff03c4186e856ffffffffffffff5544242baa0f9
  | 3, 15 => 0x6d06f807f02ddeaa808a5e001e5fdf7afffdfbdf7fd1ea0cbfc3f7fbaf1fffbd7bcffff49707fffcff7debfff7ef7dffffbaf2ffffdfffffd5510a90ffffffffeabe0c814704448abcc6601c20c3302b64ff41fe07fc88555fffea7ff8780000000000000aabbdbd455f06
  | 4, 0 => 0x480242aaef56f028000001541f3fffffffa3ff65fffffffffffc3c900060140000300a000018000025d1f1557faff9fc07493cfe0ff93fd07f81ff221557fffa9ffe1ffffffaaa21521ffffffffd57c1bcbee5ff93f79adddf59717ffd4818000440d00002200c10433002
  | 4, 1 => 0xb45c1d5500a00c03f06d8601e002a18522220420801a11d340140bffffffffffffffaa2b69ffd07f8000014146234000000000a00c8fffffd5510a90ffffffffeabe0c02085111744328000114348814bfbef5fffbf7befaf29d197d67ef079cb3322ef359b9fb8f2cdbad
  | 4, 2 => 0x6f16fd0510a90fffc7fe7eab80dd1e7accccbbcf6765ce2cb32af52e8f8aabfd7fcff03e49e7f87fdbfe8ffe8ff916abffffd7fff0f905c055000a00001706d8001e009747c555febfe7f81f24f3fc3fc7c31a666e8865333463a699aa97ffffeaa885487ffffffff55f06
  | 4, 3 => 0x170258001e0127fa0ff03fe442aaffff53ffc3f6bad01c1044180f0f406006990ffffffffffffff5544242baa0f90104280010210400029a3a0000dfffffffffffffd551090aea83e49452fe1e77febf0f0bf9ff8667ffffffffffffff5544242baa0f9
  | 4, 4 => 0xe0f3966645de6b332e71659955bb7ffcff5ffffe7fafffff3ffffc7c218666e8064333461a619aa97f7debfff7ef7dffffbaf2ffffd0f046989ba2194ccc18e1a668a5b5d680f0c620e0787a03003ccc7fffffff47fecbfffffffffff87c9fe83fc0ff910aabfffd4fff0f
  | 4, 5 => 0x2863107000000000140624a297f0f39df1fafefffffd7f3800000000000005050ad8a2860325d1f1557faff9fe07c93cff0ff000002aaef56f000000001541f368b83fffdfedf807e0db0eabfe7fd7bff5e73be3fffdfffffafe77f75a3fff7ab79ffff9ad0ffffd
  | 4, 6 => 0xffffffffffffffffffffffffffffffffffa3ff65fffffffffffc3e4be41fe03f488444b9c48775068000000170026800000000000f0fcffff77e5ffffbbfe7df799ffbe1f72cec8bbcd6667ce3cb32eb7fffff55446e4bffffffffaaf83f9ffcbbb2aff35bbbffff6ddfaf
  | 4, 7 => 0x93fd07fafff6f1557fffa9ffffed805f00fc01bbd550000ac003c383ce59991779a88ca185144554928a5e83c856c7e1e17f3f50cc6fffffffffffffffe8fda7ffe1ff27fa0ff03fe442aaffff53ffc3c00000000000000000a48a000037079cb3322ef3599bf3af2ccfad
  | 4, 8 => 0x4ba3e2aaff5ff3fc0f9279fe1ff27fa0ff03fe442aaffff53ffc3f83ce59991779a8882101144054ffffffffffffff555c24ebaa3f980f1066245d661112e71219955b01e20cc00ba442225ce2433283406d6e00057ecb0002b69f80007edf5f3fd7faff9febfdbfcfffff
  | 4, 9 => 0xe4f397e7cddeebe3c86445f19d2c005200c80189444000088002824ff41fe07fc88555fffea7ff878000015577ab7800000000aa0f9000000000000015577b7a8abe0c1800d0034003291100002400143fbaf1fffbd7bceea384187707ef97dcbff27ef3511042022aa0a9
  | 4, 10 => 0xfefbc7ffefdef3ffff75e1ffffa3e18833374412199a31d10cd54adff6fffe7ffebf5fffffffffe7f079cb3372ef7d999738b2ccafdfffffffffffffeabf86dd755ff368b83aaa0140180500900c000036bad01e18c41c0f0f406007998a5d1f1557faff9fe07c93cff0ff
  | 4, 11 => 0xfeebc7ffef5ef2aa880041541f3fffffffffffffd551090aea83e7fffff55442a43ffffffffaaf8300000000000000aabbdbd455f060000000005522000000000000129747c555febfe7f81f24f3fc3fc7c31a666e88653334432499aa825d1f1557faff9fe07c93cff0ff
  | 4, 12 => 0x27b5bfaf9fffafd7cffe7fff99e83474545babfc7e01d24f3f03bd2e8f8aabfd7fcff0340147f87ca5d1f1112aafb1fe07c93cdd0afffffff7755ff6eaa884857101534beb7fcf3bff5fa7ddfefff3b3fafcfd999577daffcbfcdf6ed57a58170457d06e97600c12c330f2
  | 4, 13 => 0xb7fdbfff9fffae8288485754193d7e7edddffbff7fe5fe6fbfebfffffffffffffffffffffffffffffffffffbeefff7fffffffffdfefffffffffffffffebcafe7ff59ffcaad7fcfb9df9fe7cdfefff3bbbffffffffffffffffffffffffff80dadc0008548600056d3f00006
  | 4, 14 => 0xe1f3b6e6dddfebf32ef37df95dffebdfffffddfbfd785fcffeb3fbfffffff46aa43fffffffffff837fffffebce77c7f5e57f3ff0ccee3f396ee5fde6b772ff36dff55ed767ed5dffbff7fe1fe4fbfe3fd2e8f8a0a713e0ff03e49e7a86779ffcbff2fff3511042422aa0a9
  | 4, 15 => 0xf7ffbfffdfffeff7fffffffffdf27fa0ff03fe442225cf243ba835be8f9ebffd7fcfff3ed9e7fe7fb2dbdfd3eefff7f9e77f3ffccefffffffd79cef8fffffffffebf9c0a08530330430981811c34c110bffffffffffffffefbbfdfff77ffffffffffd56efffffffffffff6
  | 5, 0 => 0xfffffffffffffffffd6dd7ffff2074205503ea44000100002a8027fffffffe7ffebfffffffffffe7fffffffffffffffffffffffffffda4a40786200503c3501801e66007420000200002a81f2451540180e868aaa7d7e8f503e49e7f867ffffa3fffd5269ffffffd4ffff6
  | 5, 1 => 0xffffffffffffffffffffffffffe034340002ab640001524f00003fbfdfffbfffffffffbffdffff7fc9fed3fd4fffd1eabffffcfffcfff5efffffeefdffff56dd7ffff1cbef7fcfbbffdf675cf2efb2bb7fffffffffffffffebfedfffd7fa5d1f1557faff9dc070838ee0fd
  | 5, 2 => 0xd3ff87fa5ffe63757fffe9fff5edf6fff0f39df1fff9ffcffd733bfffffddd57fdbffffffffeefd7ffffa3fffffb79ffffffd4fffffffffffffffffffba8e5877dc1fbfffffffffffffffffadbaffffe5bedffebfffffffff3ff9fffe7ffffffffffffffffffffffffffff
  | 5, 3 => 0xffffffffffffffffffffffffffe036a00002be4400015b4500003ffffffddd57fdbffffffffeefd7c9fe83fc0ff910a0a57f14fac0fffebe7fffa0dd3ffffb7f9fffed67fb2ffc3ffc56aeffffdbffe3e07d41f8077c88545bbfca7e707ffffffffff77efffffffffffffe
  | 5, 4 => 0xfffffd5510a90febcafe7ea180dffffffffffffffffffffffffffffffd1fffffdbcaaa212005507cfffffffffffffffffffffffffffdaeb40786310702808000014063ffffffffffffffd790d8afeb3e7afcfd11042242ffcbfcdf2ad0372fbdff3eefff75144242ba80e9
  | 5, 5 => 0xfffffffffffffffffffffffffffd7c7cdddfebfe7fe5f66f3febfc0452e00053ac30000b69f800077fffffab8a7787ffffffffd5f8effffffffffffffffcffe7fff9fffffffffffffffffd1a90affc3e52edf9eabffffcff53ff9e7fe7fffffffffafffb7fffffffffffaf
  | 5, 6 => 0xebf3f6eeffdffaaa084055541f3fffe8fffffede7fffadb03fffe7038c0181044180c0b004006110ff7debfff5466dffffbaf2ffff46fb7fd0510a90fffcffe7eab80dc3ef2fccbbfcd6e6ddfedbf3abfffffff5473ac3fffffffffaf877ffffffffffffffffffffffffff
  | 5, 7 => 0xdbffe7fafffff2a8084851541f2036b70002bf658001090ac00027ffffffffeab77ffffffffffffb7fffffffffffffffffffffffffffffffffffffffffffffffffffffe7ff2ffcbffcd6eeffffdbffebedff6fffe7ffebf0f2bf9ffd667ffa573ffff27e9fffbdbfcffffe
  | 5, 8 => 0xebf3f6eeffdffbbb2e7175dd5fbffffffffffffff775cf2efbabf7ffffffffffffffaf2bf9ffd67fc974803c0188100a1e80c00f301ffffe7fffffff3fffffff9fffff6ffa0fff3fed47afffff53fff3e0fc41ba07f488554bfcca7fd07a5d1f1540fad91fe07c93cff00f
  | 5, 9 => 0xffff47fd1ff223ffffffa9ffe1fe7ff2ff83ff456eeffffdbffc3f97deff1e73be3fcfbbfdffa7672551a0143188381e0680000f031dbffe7fafffff3fc0fda79fe1fffcb5afffdd9db7ffeeebcbffff3fffffffffffffeae29e1df547effffffffffffffddd73cbbeeafd
  | 5, 10 => 0xff5e47fffee6d3fff7ffa9ffffc9747c000201205501000a0000024ff41fe07fc885503f68a7f807f5f9fb777feffdff07e93eff0ffffffffffffffffffffffffffffe3e18d22220420999a31d344540b6fff9fe07fec8ff5ffffe7ff87c9fe83fc0ff910aabeb6c0fff09
  | 5, 11 => 0xfffffffffffffffffffffffffffe7ff2ffcbffcd6665cf2cbbaab7ffffffffeab77ffff5b75ffff865f9f3757feff9fe97f9bcffaffffffff7755ff6fbbae79779955bfffffffffffffffffffffffffffffffffffffffffffffffffffffa1d1c1552faf31ba07c934ff0af
  | 5, 12 => 0xffebe7ffff5ff3ffffb7f9fffffffd7cffffebfe5551000a2a83e7ffffff5e73be3aaa21215d006401da83d40ff910aaa7ff14ffc0f93fd055010a0000008480000001fffffaaa21521f775cf2ed12813cffc1ff97fd98dddfffea7ffd7ffffffebcc56c7fffffffff5fc6
  | 5, 13 => 0xffffffffffffffbbac6957dd5f3fffffffffffffffffffffffffffffffffffffffffffffffffffff8f0420ccd500486668824033550ffffffd79cef8fffffffffebf9df7ffeffdfffff7fefffffbfffffffaf9ffffd7fcffa3e49e7f87ff2fbdff3eefff7f1e57f3ff8cef
  | 5, 14 => 0x1ffffffffffffffffffffffffffffffffddd42b53ffffffffeefd37ff5f3ffffaff9fffe92e8ffff9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 755 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 755 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 755 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 755 then wireAt i else 0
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
  | 6 => 25
  | 7 => 420
  | 8 => 261
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff82f27efa1fc9e5efaf3afbeb10593ee62556f6e482f273d2dfd360c0ea7e5bbbb17a2cb91b2828a495afac9b96d7d399c75a9398e7a1de9476ea138f36f28282b0d25b79fe6d5e6b6dc93c67e7a324658d592a2964e0a2252a219f1063ffc603cb6e3c
  | 7, 0 => 0x26332fcf2616ccf424e08d72249f76b323bd7fd623981680231151c222ad9193228d49a2220049b521833ea121811b9d2116864820e5525020cdd001202c095d1f4709081ebb6f221dd37b561d63285b1c70dd7c19f6988818780cfb1815c0da1677a176165ad6cc1634d81614cb53df146759381424bc5813a9910b130cb9c81297dbf812344f22120d0f3e11ed677b101631ce1012983e0f3ad1d20f352e630f00ef090db22c3a0ccacdd60c7697f70b20270b0a8dbed60a6cb8d8091f22d8091783d6080d9ecc07c4f17b074f51840644aa03060a6a3f0508f76c04f27c6e04bc78390469870f03864bf002df34f902dd72760285c8da012c01f600fe0bba
  | 7, 1 => 0x460049f444b8afa1449cab7f447f081143c02be1438657244238d4a842281bed421dfd1941c9edef3fa462ac3f341a963ed82e5f3e2400eb3e06d4c33d459d153c7aba583c5a87423b7ba0d23b54e5a03a13611739b5888339a231d3398eef703976f41c3926d0fb3757743e36fff84636e9b4de349c32e334169700341521d8330fd5ca32f7a62632607e9c3202a67731e4291430fdb59830f8a76830cc821c2e8bd2fe2e51cea52dc2dfc42dc2b55f2db8c1c32d7716ed2d3c4e342cb24ee02bb7946e2ba14e5f2ae907422a5c92ff29a144a828d8faf3288d79c92879f2b528370b7227b71d742795f4ba278a8ea827658a0527531fb926cf67d326668a43
  | 7, 2 => 0x6a5d6d8d69745b966889e0736770f19467506bad66dbb40164b2fce3640b0b2163e67dd563e0daa362ccf2c461f528b4617e618d60fd27c85fec8ce45fc444005f0aed525ec9c80b5e7a70745e7a48b85e542e935e253fc65d8b50955d2738d75c19f3645b4549cd5b2b97465aa9b19959b50b9859a76ea1585f81d55829c5eb57b36da456b5173b54907275545d04a753c2497f53877f18536a91e252ffcd5b52d7e4e851b27c0b51234980508cb8124fee32ef4fd735c54f794c924e04f6154ddd2f934d599d444d51dbb64be2eb4c4bb054c54a4638e34a3c54124a1cc89e49dd75b74989468949632c64495b22a5494aa0a1485aadf0483e998a46a7880d
  | 7, 3 => 0x93066217913362cd90e9361a901edd429004c8ca8eac1c1c8e51afca8e2cdb3d8d6196138d44168d8c9120fe8c5bedf68b4205528b41cc588a6c67b389a815928955c375890870db887a3a6287c41d7085d32e1385345395846045eb8422344c82f8317e82bdd06b81ab1ba08146080f8114bdd581104681800163fe7f19460a7f16c98d7ef40c837e1a41d17ddf8e827d6d98b07c35fc257bad60697b3c6fc47b2df68d7a7d51517a4dbe1a79f6d0847966c62c787d4dbb7827639378273e627806fb3476e2be9a758fe13d744b2fc672ba791d72562a0c722f1a6070c409cc709007b37050e3036fea429c6da735336cd6c8606b7f01cc6b56c2126a739801
  | 7, 4 => 0xbe31eb63be28080dbd343ab3bd0f724abc09f5bcba28122bb9647dd8b7a087e6b7599c14b73af671b678c9cab5c738d6b5c72fceb44b4698b3a760c3b398956eb28eac9cb25789bbb1bad7c1b14e9730affadb47aff90b2baf18598aae42d19aada54cd5ad3c9579ac013418aaa477dfaa66fef0a9873909a9430d46a890d603a84c7657a7d3d57ba7a34756a7732e94a76d6ab2a728727da668c145a5d11986a53e5d47a4d55030a49e2640a46037bda28f9fb3a257c8cfa20951b7a11191f4a0b572ea9f19e2ab9ee8402f9ec525f09e2165459db7aeba9d693aad9d3f32d69845fb4397acbdb19751a6df97332a1497033c9d96dbb83895ec4d45937bc7e4
  | 7, 5 => 0xea27aeb4e804970ae7ce666ee668c321e5fdd998e5fb1fdbe575d4bfe3d1af63e2a5312be2989782e270f368e17f25fde11b01c6e0943642e0183b01dfcc4edcdf9f142bdf7e4a35df752a01df358e02debad3e1dd85be9cdc3ecb7bdc2f9540dc1e7956db89aee9db640746db57d808db4e918ddb126aabdaeafa2fdac79d07d8bcdf0bd83d9c09d7c9d0fdd70629ebd5f63ab4d53a5323d4f9c91cd3a96ad8d39c51fecffe75a4cf0f4546ceb9b6ddce860bb7ce183ed9cded8847cdb5eb8acd221a8ccd12eb77ccf611f9ca0578e5c8894cafc62dc337c412c2bac3f6374ac31e5a8dc2938dd3c244f79fc11c134cc0c41093c03691f8bf9f569dbf9eb5fe
  | 7, 6 => 0xffa51c9eff8e117afef5b678fe2600bafd9c6aa0fd5d2f32fcef2995fcd4e632fb762a92fb48ea22f9dc8960f88b93dff72cb833f6851e78f5fe56ccf5aa601df53ae9b1f4d3bca8f494334ef477ebd1f3412ecff2eaf353f29d48ebf0efa983f05630cdefc8a02fee936416eda1b045ed438186ec3446d8ebf8ab0bebc13645eb5b6847eab87239ea43a18aea2a57a9
  | 8, 0 => 0x3ef803273ebff62d3d4653de3cecc7523b7a38d33a909cad378e462f375cae673674907335758c3a353ad8eb343d60ba31e4c1ee31cd2cc22f2a78582eada9342dbc729b2b6edaf129d9da5e299e18fb298a64c928c93b4a281f5435264ef7d724ebbc022337f35b227957f71aea0a4d1a017ca419cec221191da0511795e897166637bb165c071915d593211583786213d5d67113753dcd12859ef01207000811f56dd811984aaf113370610fccaf800f3fa5900ebc67fb0e0eabe20dd52f760c0d30c80a944c7d0a7c280e09cffd82089092cb0833f081074f616d060e4837053879fc04d926380455b23902aad2c502364b0c01dbcf0800e490f200e34df1
  | 8, 1 => 0x7b9511f57b71e4607a73dcc578684b4e77e7dc9d77cb5356769239d8762e800a7583527674b531aa748f851c73f5bfea73ce2ab6737eae2a712eded371246430701cc08b6ffad12e6fdeeb236dbc6b376c7230226be59fe46ba28d8668cac957687be4eb6673a3f364fe0ced62c0d36d61ea5a3f60e2837260b4fdac5d9313835b03cc9f5a9e160e5985c237586cdc5d5843cc1457071c3856cab36255eec6f455ca6f1f53af9a6d53a138d5536d36bc53064a7251e8ca485146eedb50a5f51e4d654bd94b68370a4999d4f8493fdda94732c7a146710d204518904744bce07c426ce24241bedf3841579f7d4127055141063c8740c7e7073f3c68383f2081f1
  | 8, 2 => 0xc13ca045c0b1d38bc0847af0bf932072bf203be4beaa9bedbd803bb0bbec2fc5bb57e24fb8d96746b8c5c946b87c35b6b54ee1f2b5416367b2f317fab1c03c6db074c118aec60e88ad8c860fad5b52d7ad2b887fab2c30bbaa913bfaaa8f5ebaaa179779a9167427a570bcdca3bc95ada390573ea31aba409eb37de09ea809f79db428559d88b8ae9c2db8489b53d30196d0746a95cf9faa95a5e40293ed392e92e93b1e9222e7708f50254b8ed83cbc8e6174548dbb17a38d6ad0bf8d4cfa1f8cf5db518cbc55858c564a1f8bfe1f158a80765f8a5c0031878bfb7786ca8c498552cf17847d64f584515c6283f51b857e6dab6a7df89e587d7af2fe7ba15115
  | 8, 3 => 0xfa8ae9a3fa551912f9cf5244f98822def83aaf27f60d202bf4ea3e47f4d53b27f4062968f3b5d1abf3481209f27bd459f11ca230f110d2ecf0ec9208f0cb414af09436cef08bbb4af023cf4bee40ed3bed407379eb937f53ea6b2033ea52f08fe9b0e5b2e87f2d23e6c5ad87e682d354e2a438f4e04b7191def13f23dec9a6b6dd4e61d9dbe4cf51d9ce1a0cd98aad38d8a178c2d85ec19bd3803890d33ae6d7d2ffd68cd2e7ae7fd2cc32a8d20732cdd170931fd12c9509d0a58c92cf539ec1cd087d4bcbf8a2e1cb56f0a8cad798a1ca247a61c7b2b977c749d4ecc6961c3bc57106b6c30c1d85c2f82f95c28895cfc2838668c25b793ec23db30dc1905420
  | 8, 4 => 0xff4ee851fbb07c3ffb7dff07faea3f8cfad91c3e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8c10082080150405902008c1002a080b2040118200541016408015040590200c81002a080b2040118200541012a0809504060820104100460801504059020054101
  | 7, 0 => 0x80000000001000004104000000400002000000000080000000001000010000080000054101000010000080000400002000010000080000200002000010000080000000002000008000040000000002
  | 7, 1 => 0x820800000040000200002000010000080000000002000010000080000000002000000000080000400002000000000000000400000000010000000000400000000010000000000400002000004104000000200002
  | 7, 2 => 0x10000080000200002000010000040000000001000010000080000200002000014104000000200001000010000040000000000000010000060820000000000010000040000400002000010000080000400000
  | 7, 3 => 0x10000040000400002000008000040000400002000010000080000200002000000000040000200001000010000080000400002000010000080000000000000010000080000400002000010000000000200001
  | 7, 4 => 0x1820800000040000000000000008000040000200001000010000000000200000000010000040000400001000000000080000200002000000000080000400002000000000000000000000
  | 7, 5 => 0x4000040000100000000004000040000100000800008000040000200001000008a820200002000010000000000000002000014104000000200002000010000040000400001000010000000000000000
  | 7, 6 => 0x8000080000400002000010000040000400002000010000040000200001000008000080000000001820800000040000400001000010000000000400002000000000080000200002000010000000000200001
  | 7, 7 => 0x640800000000000000001000000000080000000002000010000000000400001000010000080000400002000010000000000200001000010000080000400002000000000040000000002000010000040000400002
  | 7, 8 => 0x8000040000000002000000000080000000002000000000000000200001000008000040000000002000010000000000400002000010000080000400002000008000080000200000000010000040000000000
  | 7, 9 => 0x100000800004000020000080000a0820000002000010000080000000001000008000040000400001000009504040000400002000014104000000400001000008000080000200001000010000080000200002
  | 7, 10 => 0x10000000000400002000008000040000400002000000000080000200002000000000019020000001000010000040000400001000010000080000400002000000000000000000001000000000080000400002
  | 7, 11 => 0x1000008000000000000000c104000000000002000000000080000400000000008000080000200002000010000000000400000000010000040000400001000010000080000400002000010000080000400002
  | 7, 12 => 0x40000400002000010000080000000001000008000040000400001000008000000000400002460800000080000200002000000000040000000001000010000080000400002000010000040000400000
  | 7, 13 => 0x10000000000400001
  | 8, 0 => 0x10000000000400002000000000080000000001000008000000000200001000008000040000400002000008000000000000002000008000040000200002000010000040000000001000008000000000400002
  | 8, 1 => 0x10000040000200001000000000000000200002000010000080000400001000000000080000200002000010000000000400000000010000000000400001000010000040000000002000010000000000000001
  | 8, 2 => 0x200002000000000040000000002000008000000000000000000010000000000000002000000000040000400001000008000040000400002000000000000000000001000010000080000000001
  | 8, 3 => 0x10000000000000000000008000080000200002000010000040000400001000010000000000000000000010000080000400002000000000000000000000000010000080000400002000008000080000400002
  | 8, 4 => 0x10000040000200002000010000080000200001000010000080000000001000010000040000200002000000000080000400000000000000080000200002000010000080000400001000008000080000200000
  | 8, 5 => 0x200001000010000080000200000000008000040000400001000000000000000400002000008000080000400002000010000080000000000000008000000000000000000008000080000000001
  | 8, 6 => 0x8000080000400002000010000040000200002000000000000000200002000000000040000000002000008000040000000002000000000040000000002000010000000000000001000010000000000200000
  | 8, 7 => 0x8000000000200001000000000040000000002000010000080000200002000008000080000200000000000000080000400000000008000040000400002000000000040000400001000010000080000400000
  | 8, 8 => 0x1000008000080000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 181 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 181 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1670 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 1664 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1670 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704))) (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)))))) (range_split (range_split (range_split (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)))) (range_split (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 z7_1232))))) (range_split (range_split (range_split (range_split z7_1248 (range_split z7_1264 z7_1280)) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 (range_split z7_1360 z7_1376)) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 z7_1440)))) (range_split (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552))) (range_split (range_split z7_1568 (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664)))))))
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
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1179 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 1168 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1179 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 (range_split z8_848 z8_864))))) (range_split (range_split (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928)) (range_split (range_split z8_944 z8_960) (range_split z8_976 (range_split z8_992 z8_1008)))) (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 z8_1120) (range_split z8_1136 (range_split z8_1152 z8_1168)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 62 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 62 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340266400619283239007847890305735983104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100957__k11_aux

theorem PEqualNP.Outside.V_meta_100957__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266400619283239007847890305735983104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266400619283239007847890305735983104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100957__k11_aux.upper, PEqualNP.Outside.V_meta_100957__k11_aux.lower⟩
