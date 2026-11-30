import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100378__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c0c0c0f0f0000000000000ffffffffc0c0c0c0f0f0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff000000fff0000000000000ffffffffff000000fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff008800ff00000000000000ffffffffff008800ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0c0c0fff0000000000000ffffffffffc0c0c0fff0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0c8c0fff0000000000000ffffffffffc0c8c0fff0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (20, 52), (22, 54), (22, 86), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (48, 52), (48, 112), (50, 54), (50, 114), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 20, 22, 22, 32, 34, 36, 36, 38, 38, 48, 48, 50, 50, 64, 66, 66, 68, 68, 80, 82, 82, 84, 84]
def r2sG : List Nat := [70, 52, 54, 86, 96, 98, 52, 100, 54, 102, 52, 112, 54, 114, 96, 70, 98, 70, 100, 112, 86, 114, 86, 116]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [90323535934560, 55071451013172, 90255285051462]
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 52), (24, 56), (24, 88), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 96), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 88), (80, 112), (84, 92), (84, 116)]
def r1sG : List Nat := [20, 24, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 68, 72, 72, 76, 76, 80, 80, 84, 84]
def r2sG : List Nat := [52, 56, 88, 60, 92, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 96, 100, 88, 104, 92, 108, 88, 112, 92, 116]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [83752337814624, 92480044818520, 92549236154420, 52898232284216, 83683884425304, 79337111696480]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff6e461b
  | 5, 0 => 0x966cf63a965ff8fb93649d7e883076ed6946ba645075020d2dd146e5
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8880888088808880888088808880888444400004444000044440000444400022000000220000002200000022000001010101010101010101010101010101088888888000000008888888800000004440000044400000444000004440000220022002200220022002200220022011111111111111110000000000000000
  | 0, 1 => 0x1111111100000000111111110000888800008888000088880000888c444444444444444404040404040404000000000000000022222222222222220110011001100110011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x614c05314b05361a05936145364805367105365405
  | 6, 0, 0 => 0x361405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf87eff81c07c00003d990cd9003ff0600007c3c1e3dff8000
  | 0, 1 => 0x1ff801f0fc7f07fe336400ffffe1f0e1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdf9feffa9d57d544a3d991cd9aafff5ea8d57d7c5e3dffcab4
  | 0, 1 => 0xaa00140ac5507ff7bf4006a9741d0e1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf477b17d
  | 5, 0 => 0xdda2075ab49fe53cb29681240db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 75), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (64, 96), (65, 97), (66, 98), (67, 75), (67, 99), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (74, 75), (74, 90), (74, 106), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115)]
def r1sG : List Nat := [11, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 64, 65, 66, 67, 67, 72, 72, 73, 73, 73, 74, 74, 74, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [75, 56, 88, 57, 89, 58, 90, 59, 91, 96, 97, 98, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 96, 97, 98, 75, 99, 88, 104, 75, 89, 105, 75, 90, 106, 88, 112, 89, 113, 90, 114, 91, 115]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [91478967203936, 47396194639928, 91445008031819, 80381039294552, 56192455434296, 80440899357536, 81544706996576]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x854fd76
  | 5, 0 => 0xfb5c8ea6f15ec343eea2d498cbce39e2bf3040f18f08449c7ae0c8df6629a672
  | 6, 0 => 0xd717d1f4cd1a0691ca5e17e69f9a64968519e59a739f5dad569c0c2d41e4e9c0
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f0000000000f0f0f0f000000000f0f0f0f808080808080808080808080808080800f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f0008000f0008000f0008000f000800f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0000000f0000000f0000000f000000f0f08080f0f08080f0f08080f0f0808f000c000f000c000f000c000f000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f080808080f0f0f0f08080808
  | 0, 2 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x70c472a8ce56814676140a3588e051894902a0623814472980a3114805
  | 6, 0, 0 => 0x70c477a58677a5a0619d8f48187111d20600c4728160311de0611de93018627a4806
  | 7, 0, 0 => 0x623bd206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0007f87ffffffe00001ffc000c60604607fc03ffe01e00000007ffff803fc001fe001fe00000006007ffffffe0000000
  | 0, 1 => 0xf0e0e7878678400001fffffff00fff807ff8040000000001feff00c7fe047fc0380001e01ffcc1cd6666566700031fffff81
  | 0, 2 => 0xffe0e7ff867ff30735fffff99
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55ff42aff87fd55b500000155c024c60604606a802f5401e00aa92bfffffaabfd241feaa1fe556d42aea87fffffff5555f55
  | 0, 1 => 0xf0e4e7878678400000aaaa0aa00b6f8055780555240aaaa1feff6dc7feac7fd57b50abea1ffcc3cd66665667aadbffffffab
  | 0, 2 => 0xffede7ffae7ffbafbffffffbb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x7c69cd65
  | 5, 0 => 0xeb1a1275eaabac3bd7c05a15aff4d64675ad10a21f14a971
  | 6, 0 => 0xc71ce7d460d528e8595bf14b530637b920203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x401000000000000000000000
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (20, 52), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 52), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 14, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 48, 50, 50, 50, 64, 66, 66, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 78, 52, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 98, 52, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 52, 56, 112, 54, 58, 114, 96, 70, 98, 70, 100, 88, 104, 78, 90, 106, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [90375209759840, 81493484658776, 55105845474360, 81493551767622, 55174397183540, 90289645051992, 92574971224116, 92557792534580, 83752369145440]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 43
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd3069ffe
  | 5, 0 => 0xe4b32c2cd8ce8bd2c856ce249c193cbc61786a495eae91e0339a662332b1bf29
  | 6, 0 => 0xfe916982fdfd1678f77c9c79eed5a2e6eb478e99e20582fbd7e49649d53f521ed13923f7b6213bcdaffe837babe7c392a91deb29a5fb77a3a419e321a0aa4f929406effe93a27af190c14e0788224fa472b754086be1709762e181015de930955204903b4f3ab7d23e29456d37c11af02f2285752d59dd0c2cc3c19829f9e92f2863fb7d24ddc68924d1f13f233de51b20b6c2f51498809610cc2e1b0e0255b20bd32a630474f4880114de3f
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad8994c9dcc0d1c4b9451aafb03a38ade52d549f0900429eb586be9ea5623e9629d1cc91edaff877c76deb74fd95827435522363fab46e635d6ed14900c2cb45cf79b5407e183834e3af2317d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888800000000000000015555555555555556a802a802a802a802a802a802a802a8050505050404040405050505040404040aaaaaaaa00000000aaaaaaaa0000000155540001555400015554000155540002aa828282aa020202aa828282aa0202055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa0001555400015554000155540001555602020202020202028282828282828285050505050505050505000005050000000000000aaaaaaaa00000000aaaaaaab55555554000000015554000000000002a8000002a8000002a8000002a80000050505050505050505050505050505050
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000155540001555400000000000000000002a802aaaaa802aaaaa802aaaaa802aaad5555555444444445555555544444444aaaa0000aaaa0000aaaa00000000000155555555111111100000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000000000000000000000
  | 0, 3 => 0xaaaa000000000000aaaa00000000000155555555555400015554000155540002aaaaaaaa82828282828282828282828555544444444444455554444444444448888888888888888aaaaaaaaaaaaaaaa000000004444444400000000444444442828282828282828282828282828282d5500000555000005550000055500000
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155554141555541415555414155554142aaaaaaaaaaaaaaaa82828282828282855555555444444444444444444444444aaaaaaaaaa00aa00aa00aa00aa00aa0001540000015400000154000001540002aaaaaaaaaaa80002aaaaaaaaaaa800055550000550000005555000055000000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0155555555540154015555555554015402aaaaaaaa82828282aaaaaaaa828282855505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xc210f01431443805183085354324c1c0508510b0143089100528920701460c21445
  | 6, 0, 0 => 0x6c308520061830881cf60c214868060851d92c060c224764060d81481c0608a1481c0650308510061831481ce60d71481d660c25481c065021482c0650308920060d31481c060c214801264421481d06
  | 6, 0, 1 => 0x1821481cb618308920760e01481c060c51d938060df2481c065030883c060de1481c060c215d1c0650314838060d72481c066c60c2148650308564060881cf2c061481ce2c060c920738060dc0852006
  | 6, 0, 2 => 0x308510051830851d960c214890060d520738060c28c81c061940c214860892072c060c81cf38060c2207880685f1481c060c21d93c06
  | 7, 0, 0 => 0x140c214801830ab1481c070c21481c059ea0c21481c07a4308520701c309f1481c070021481cb01800c22481c060c2a0520701c35c21481c070e708520701c018308520760e608520701c3085207380744308520701c30859481c07
  | 7, 0, 1 => 0xc22073c060031481ce01a10c21481c070c21481cb01c00c2147640618308520701c30852070107
  | 8, 0, 0 => 0xc21481c06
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
  | 0, 0 => 0x1c1c371999666c00001ffffffff00ff001fe07f88000000787981b000007ffff8003fc001f8001ffc0000001e1e7fefffffe00000000
  | 0, 1 => 0xff00ffe01f807403ffe07ffe0030000001e1e787f8383000001e1cfffff800007ffc00001f800000000000000007f838383007879e1f
  | 0, 2 => 0xffffffe0007ff3fc0000000000000fff81fffff8c7070dfffff99bff0007e00000007070c00000000ffffffffff80000000000000000
  | 0, 3 => 0x7e0000003fc001f8001ffce0e0c01e1e787c7070dfe66599b1c1c37ffffffff8f8f2000006641f1f3fe1e187838000000001ffc
  | 0, 4 => 0xffff07ffe07ffbff831ff879ffffffff81e1e787c7070dc666599b00ff001fe07f8bfc001f800001cff0007fffffff000001f8001fe0
  | 0, 5 => 0xfffff81fe07f8803fc1ffffffe2e0e0c7fffff87f83ff007ff9fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c3c771999666c00000daaa8aac49ff025fe07f8a929344f879a1f9292afffffaab3fd241faaa9ffcededd37ebe7ffffffff25557553
  | 0, 1 => 0xb600fda01f807402dbe055560032424513a1a687f939344f879e1f6d6d500000554e4a4abffffeaac4949024aa07f83939344f879e1f
  | 0, 2 => 0xfffffffffffffffd2412000155049fffa5ff5ff8efafbffffffbbfff4907eaaa7ff2fafbf25557113fffffffffffffe4a4ab25556000
  | 0, 3 => 0x920007eaaa2ab3ff6ebfffffffcf6f6fdbf5ff87ef8f1dfeeedbbf3c3c777bbb6efd05040000004401b1b2ec1e18783b5240daaa9ffc
  | 0, 4 => 0xffff07ffea7ffbffb75ffaf9ffffffffdbf5ffd7efafbfe777799bdbffaedff5ff8ad80016802801cffdbaffffffff36d241faaa9fec
  | 0, 5 => 0xfffffedff5ffcf6ffebffffffeef6f6fffffffaffb7ff4dfff9fff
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
  | 5 => 5
  | 6 => 48
  | 7 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfd4dc103e5dee21cafc49d1b9436787d3e395786
  | 6, 0 => 0xfb95f3c1f14685fadd97778add1fa5e3d6936ff5cf097fc5b9965a73b82a80b4b2630033b07a5041ae5a0ed7adb1ba19ac45e05a9f37adce97485f958eac80a88d5c9d228894dcf88870eb7686a2d2a28329b9df7cb03c9e78a8109f7829dace721a0e6b6806fd8b60b214fe576f6dfb49292ca147d0e34d45a37942427ffe9d365b989034efbed1345918ca3391c0273225e668321fc6b12c0bc92f29bc49471f376cbd1c041e2e154a00fa14e06d240794ed70062913b1055a1b15029042ac
  | 7, 0 => 0xffa47019d37497c9d208be0ace630649ce5d6c26be7047f6a95904f9a6db6515a2731a4e8ed503768a8e20287d9312506b3ea21160b05f565f44859744996c483b20f4e12faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x25041201000000000000000
  | 6, 0 => 0x610100008404000000200000000000a10100000004000000000000008000000000000008000210100000008000000200000000000000100038404000e101000000000084101002104040000002000000040000001000000080000001000384040000001000484040012101000384040084101
  | 6, 1 => 0x104404000000200000008004010000048404000000000018404000610100000004000000200000008000a101000284040011101000000040000001
  | 7, 0 => 0x1000000040000000000000040000001000000080000002000000040000001000000000000000000000080000001000000040000001000000040000001000000040000002000000080000001000000040000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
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
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 43 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 43 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (11, 75), (14, 78), (15, 79), (20, 52), (21, 53), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101), (72, 88), (72, 104), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [6, 7, 11, 14, 15, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 65, 66, 66, 67, 67, 67, 68, 68, 69, 69, 72, 72, 73, 73, 73, 74, 74, 74, 74, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [70, 71, 75, 78, 79, 52, 53, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 96, 97, 70, 98, 71, 75, 99, 70, 100, 71, 101, 88, 104, 75, 89, 105, 75, 78, 90, 106, 78, 92, 108, 79, 93, 109, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [56209634123828, 91591609435723, 84796332455000, 81561954891104, 91462187638854, 51811488392244, 56243843389492, 91393472084056, 93652285539936, 55105862317368, 93678928814132, 81493568610630, 51811437797428, 84881963365472, 56209668846648, 92557842932020, 91427494705248, 56209483118647, 56209483128887, 84856194610784, 93583901876824, 41047527143520, 81584301236280, 55174397183540, 56209635952180, 56209635886644]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 11
  | 6 => 240
  | 7 => 1111
  | 8 => 577
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff73a835fa133ff0f19b6282bd4176dcbc91759caa95a7c4857500a6553fae0e39b925b424933e6a145bb478
  | 6, 0 => 0x4a825cb648599ce0483cd3db4651b5ae46435e3c431875924267b6d241c463bd4196a3d9418be50141773684414fcab9404348043dbac5273d0225f83cac987d3c79ee663aebd7b93acdbf393701c37136bd170835e641c735b736013512a0e432ae2ad831e1b69f30996909305f99e930331c872fc12ba82bd108bf26d327e0257bc07124c6d4af2471af5a2463631d228c48842092aea62073550b1ff19ae71f09713017f715fc17f6bf5a14705970141bb80711cc76e7119b943110f357850d2b097d0aa8067809d6b75e09925fae08140ade07c1776f067c5ea3061a405d04bf2b3f047c4d10047958ca041fcc3e0279a264020a4ffb01c2c97000fd2301
  | 6, 1 => 0x812efffb800112e07ff8deca7fd678f87f54d1e87efa5e287e5740ad7c1d80d57c140f7a7bea158a7ba40f607ba217f97abdd5447a86e556779cbb537449653871ba493170fa96907009635a6fb00c236ef49c936e96e2516e7e27716c8ef2326c3eb2786c1cdcaa6b0aef246631ae7d64f673c564dd002d6458e7ed6360bd34630cbe4b6278b65a61190ac960bc0d856047f7d0603d38f85fd7e59a5f1af2665e97b6e45e026ef55d6039695c0c814d5bba091b5b8844e55adebec1599d2bb0597f1330594311d458eb675c5683684256594c9c565162f85608e31e54f0e02a549143af547ebf1f540ea5b5515f7ecf515e4e8c4f62bd2c4f1d40b14e8f628f
  | 6, 2 => 0xd3d96679d3310f6fcfc397b7cefa1eebcc9fb96fcc66596ccb78c11acafdb21dc79d2df2c4a6284dc1bdee8fc1837241c0ed302ac02136febf8d8499beeb09f8bbbdb603b9d26644b989e66ab96108cfb8faffc7b82ae85ab7008ac7b6ef4b12b49fa948b4844177b47fbb78b1bbaaa7b1035779b087d4a9aec49d23ab1af015a5ab598aa517a725a45716bea3a60817a2d21e4aa2993d11a13e27f3a133691ba101eba29ca120499c796d9e9bac5bda9b41eb6b9b21124d9ad8927399cd5d7a995ea6fc9938394d9800291393a5e634915396899021ed858ee5be638cef75218cdb9e198c5255388b788cd988f472968846341f8580cc9884f88cb8815a7afd
  | 6, 3 => 0xfe78322efd98077dfcbc35acfb0c773cfa80168dfa76ed8cfa451e10fa0a2e38f82212e5f77cc70ff725b6bdf61c2864f5fe0fe4f5d78a13f3bcb36cf2dcf5f3f2c731c9f252d971f1029b37ee819f74edde7b83eb945ae4eb774c0fea458708e7a6e098e768ec66e704dad0e701596ae6f69a92e60dd748e391c077e3577c44e34db345e1adce11df9e8421df4548b4ddbc1001dc775de9dbb4633ada39c1dbda2e6970d9d68d29d867de77d849b323d4dd6650d490bb00d481b5a8d439b108
  | 7, 0 => 0xdaa57250d8014360d634f9d0cf472090cea597a0ce5b7c40c902a490c5d80320c4572430c3c827c0c18f2de0b8b2b4e0b7defd80b37ca880b35b8ad0aec1de60ac3c2f00ac27edd0ab151050a731c6f0a35e04f0a16031a0a106d070a03363809928d3a0891d3ec0877477e07f0224907c8a35407c60d1107b3f6a507392e7e0703f3cf06efe27e06e6a5af06d3820c065ea586065386dd064eee3f05c958040585680904f632b004d04f75049e4094047e33be044817e303d63cb3036f2d9903688d650350ee2d02d6b59702bd11b1029be8b6027f7625024a68570217f6ea01eef99d01d9bbc60184448501701e9d01520e1400bd337000a618750016ae53
  | 7, 1 => 0x1c2440a01bd7173a1bce40da1baa94c31a5e9e631a3cd7d11a05dbac19f6e38119e0043c19a027c119011df918b82046188ddd57185335d21815c0da179f56e017650aec175f864b174963751706bbbc169a057a1679f3b216672ff0162a77ff1626f00815f2029c15e1007b15c215b015a62dff1527cf5b14eff6b114e9bf2213cca60e13a74aa01385109f133f340b12c0fb8f12a0fbbf126be413124b489e1218da5a11afeca811a7f58911614ffe115dfe3110ffcc9c10f0ded710d0e74110c61fff10c2f5051092fa65107ee145106f59aa105fae6e0f9d2ef00f951dac0f6004aa0f4dab8f0f4c529b0f03be340e9ae28d0e3a65150e262e370e150fb0
  | 7, 2 => 0x29c92c4f299da0842962a4fc293cc1c129118cb72904cf2528e7344628b48a2f28b46a2128453d972814a99327e6ad5c27daf619279c0d672773b8db2757fe68274327e327085b0227081a18263cde682637f0272634f4c4263428a326041914255ab8c625592b36251ff9a025079966246cacb8245d917e24226c1b2409cb5223ec7f8923daaaca23cbd7ca22e9948c22cbbd5722c9928a222f34b621b89a862192358f2179fbd5214d3cad2116864820cf6a4720ae554020917237204dcd232040fe80200418631ffdbfd21f83d1e61ec9a6f71e6a217b1e2ef8a01e22fe391e15127d1e0eed781df8bd821d79596f1d73a4101c8e841f1c71e4881c355ec2
  | 7, 3 => 0x377e35a0371bbcba36c2c6103674f554365c1b03357a787a353188ad352a871634dbcbf634ceb49e34b1ebf23449995d33d4889233abf1fe33aaa62733a2557d33a14aa8337549813352c3963315346132f95b2332f05017328181fc327dfa0532788886325fc724318250eb316806b730fc9c9530f1a08730ea050630c187483096061d305015182fa77c282f6a5a242f54374e2f4f3ae72f3605002f3496002f1cdf502edc79862ea2529b2e802f4d2e62bb862e2e78a52dfeff862dd1e7c02cfe0c6a2cc663a72c5fa0942c1954252bf013192bba257a2b895bc02b6ded562b6bd6b12b00135a2ae907422adb17f52a79db8b2a23497e29e3487529ce02d5
  | 7, 4 => 0x497461a64966a104485b9b8f48471d164842a79c483e998a483633aa48171bd14800f8fb47c2e0ae4776b23b471a17ac46eb99b446cafe8146250cd245d1dfad4575c7ca45553f88442856a0436df6ca434e2aa442b7951a428bfec14283469f426d23c94234e402421a610e4214259341ee1c4e41c1df4a417fc09440a8b003406732c9404389863f939def3f8ec7693f67d1eb3ed82e5f3ec585cf3e7ea2cb3e7a741d3e0eeced3df1af803d6d90453d3953f53d30a39d3d2edc593cd70c963c766e513c09677a3bb7bdcc3b614e5e3b3596cf3b1ec6503af7f12a3adfa4843a18d2d13a12801f395d73d2393cb7cb38d819b03846089137f4cfd037e1a2ad
  | 7, 5 => 0x56b5173b56764bea56719112566e4b1d5596417f5595cf545584b287556ff94e55645e6454d6a6b054adaf9554907275541c01f053fe502253d021ab53b74a9a53ab03fa5392541d536a91e2530a146a52c314aa5230629b51faa84251bd311251bb169f5172d6705127d968510e3f3a508f844a502950cc50216f3b4fdab0ff4f9b58fd4f4a9ac84f475a144eddeff44ed921a54ebf7f264e3a08e74e13becf4e04f6154deb255e4de81f684daf738d4d974eeb4d7ce0cc4d6c88044d00fea84c83a5fa4c574a4d4c1f5fb94c0247bc4b8650974b5bdbda4b4d97c54afd9c0d4afb74aa4aa28d594aa167104a77870c49dd75b749a8dea7498de1cf498c6bec
  | 7, 6 => 0x6a2a681b6a09992e69c0783c69944ca769837526697306c769395a2a6937a9b768f20d4767bf8cc667506bad67479495673f4c28670e1cb866e9484066b49a3c66ad9f40668ca777661cab1865f834e665cb6ba36546d6d46526cf0a646f49c664271bc163f6989a63686534630a18df6309a56b62f2ad8e6275014361e7721761d0533a60f3eff560c2b5c860171ebd5fa1511e5e7334735e0842b65d378f395cf5910d5cf3b5ca5c8a03075c6f06355c5f392f5c13b8715beaa7ec5bce6d9b5ba7b3515b7021465b2f385c5abda2825a9addfb5a91c5055a18f8a059e6eac659b96e77593190ac58924e1e587d30345829c5eb57b3b768577b60b056cf2e8f
  | 7, 7 => 0x76b37fda769638647646d89f7613468f75be4e0675ad6749754e146e74d11cd374977acb748714507481677e7480cfe87447234b73ec8ea573dba24373c3aba0738999e37372886072e9199272cd55e772bf3727728b6a447263c02c72562a0c721be5d9720bcf6a71bb686171a4de58713c407e712f4fe970e76e8670dd3c9570b0c74f709b34bc708c04e070607915702172806ef1ab4c6ed9ebf36ea2cc196e9fc14b6e93a4626e354fdb6e3170506e2ca7766dd47e7a6dd475796d5cf94d6cf2899a6ce793366c84b2156c79c3e76c1996f76c11d7556bd7c96d6b7f01cc6b3c4b4b6b34f9f16b1610486b12ba756b04a4196af45aa56acca3e36a5d6d8d
  | 7, 8 => 0x845e76be83f37ebe83bc0cd483bb23a983af9dc3828287ca8278d83b8266625e82649a208259ad8b8218446381a40185817809508168d1ec80dbab6280b06233809451947ffcc4f07fee75a57fa543ec7f7b54437f570ff07ef8e5e47ebd748f7ea82eef7ea358697e8f65687e70ae527e5bbcb07da4d4247d8f8cfc7d475ee27d2177ed7d0d2faf7cff4c067cfc958b7cf068a87cc47f257c4de4f57c09507f7bf4613e7b643d287b205a2c7b0c71ee7afe81e17aa2c48d79f31e1879ceda5379bc33b4796f7775794318fc79166a9a7911f3f078dc266778c7fc7178a437e778804a33787a557c78756459786ac26e776d562d7713c9a1770960d076f25705
  | 7, 9 => 0x9392007b937bc7e4936a6f3e935fb0669329b46892cbdb9a929de29c91eef7d391e919b991d10b01917a4b4e91594fe8913fc5b290fc68cc901e67d39004c8ca8fe0a3e08f7116658f4736618ef38f198ec54b3f8eb62a0d8e8f31768e51afca8dc931fe8d32f1478cd964bb8cbfa31e8ca18a9e8c85d2718c4661908c1de0528be6761c8bd8e1a98bce22d18b26a4c38a891d648a55d2268a3541e589f3052f89b5f810892ffc6e89253eea88f805f588bb8eed884a06e7883da61f883a1e28880948ff87ef607b875bae1686e9adc286d2dcde868b433b868151188645f255861c2e0f85c8c27184f4cfc884a701bb848f91948481f63d847892e484634d44
  | 7, 10 => 0xa39b1c5ea314a13ba30fcab5a2d7f20ba2836283a2349ef6a1bba7cca14e09a6a11e80c9a0ba5741a08d7b9ca03607f49fe9ec669f73db939f7181e09f3571869eecf1c19eddb0b79ed2da6d9e9fc99c9e2701e89e1e2fe69e0341399d7f04d19d7261319d4cdf899cea299f9cc20a7c9cbd756f9c8b4a339be130f59b92527f9b7a60479b78c7539b75d31c9b680f909b3dfa729b0d9c679aff38ec9ae143e99a552cae9a3e723999f2fabf99a96ef698935c5e9886f9ef984822e4981c1dba980446f197558bde972ba973970011f096ec295d96c8486896673857965f42d8962701a795ffada995c3dd109537cc96943b823793f85ae693e5cbe993ce17f7
  | 7, 11 => 0xb1a32fb5b1556ce9b13fee63b0eb5c7fb026f193b01c0696b0040d53aff6235bafa095e0af9c5338af82b266af750a15af6debc9aee092f6adf88a58ade04cb2adcaebecadc1bc9cadbe34a5ad7b7eb6ad49e388ac9d4b7eac82173dac65e7a8ac5bd2c7ac2a84c5ac16f3faab1e6490aaf7b587aabf32c1aa9420a4aa706fdcaa660666aa5056b2aa1d5a1ca9f31830a9e134e3a9bea70da999d69aa92d2baba92d13a9a881cff4a84b7043a8069e47a7a959eca76d6ab2a736751fa71f4004a6eefa16a6b7216ca6b712faa611727ba5f12649a56f79faa52e01a8a51d4be4a5037e37a500c3e0a4f6b60ba4dddfcfa49337c9a47cfc61a3ff13cfa3b43106
  | 7, 12 => 0xc0f11e14c0e62d03c0c99b53c0c41093c047c27ebff03c62bfdf6843bfdc2143bf6c937fbf57f4fcbecc7e94bea16afebe8be309be70644dbe140749bdfe8e3fbdcc3961bcf51866bcb499b3bcb49530bc7cbc86bc21c0afbbc864ccbbc3745abb878fc6bb83c426bb34bab4bb174d9cbb08f23ebace1b3bba5aac42ba2102eeba0d184db9ef4e69b94cd0e8b9375b9fb9113bbdb8d0c4b4b8adcae5b8a17599b80069d2b7b5fe2fb78a7264b7078d65b6d3c395b6a0808bb6225a98b60561f4b5f03dbbb5e996d6b5b165e7b55bb435b54488cab5371cfab530286ab50cda0bb4b86120b48a66c7b47928f6b4098ec8b2ff64dbb20a6775b1f69d32b1a6cc0f
  | 7, 13 => 0xd0a890fed0a6de54d0563805d045cd86d020475cd01ebc8fcf765337cf64d7cccf007eb0cefcf6b9ce9f144ace98c8f3ce7c4248ce4da72fce26e691ce183ed9cd886acdcd7c0294cd7b9949cd2dcdf1ccb0237dcc731093cc669e25cc446739cbaf31f0cb6ff940cb37e1d1cb214f4fca8794b4ca78034cca3cf40bc945605bc8c84686c8897a0ac873b82fc825cba5c813aa97c805a4b1c7778c84c5e1a1b0c5d810bac5bbbe75c5ab5ab7c5687563c56630fac55a2346c53386e3c53154c8c4cca68cc4a27a40c47e3942c4198dc8c3ec82f8c3eaac78c38757b6c33fde0ec3246cf4c31e5a8dc2aac395c244f79fc2366b3dc1dcdf04c1894602c17e92af
  | 7, 14 => 0xdf8a22f0df75648adf675661df358e02de97e035de8d753ade50faa1de297fe9de1622acde096a95dd777b33dd455094dd3d3700dd17d239dcc2863adcc11cffdc198727dbbbd8b2dba22632db620d20db357291db354156db2e107ddb2135bedae8fa02da222d67da010b13d9ec8cf9d969bdaed9653f2fd8b3a6c1d8b2ae45d889e4bdd8465216d83a1e93d79fc674d66f72fcd654ba97d63069a2d600bbaed600ba5dd5fe0f03d58d2b10d58069dad55aab20d5272566d5221d85d46a395dd40d082cd3e17c61d39f0defd39c51fed34f0269d295f810d28a48fcd275bea4d256b5f8d202a09cd1d9204fd1a91410d15ac8aad140a754d10f5981d0c6a752
  | 7, 15 => 0xee573222ee0d9087edb1d2a7ed8889f2ed853575ed5c2079ed11b001ecfba301ecf4ddb2ecb0f16cecac5dd8eca9b022eca061deec63bf3bec1a5c24ec1a55b1ebc656c8eb477ce2eb22e140eb1cbbc8eae07d5beac536a7eab89a10ea5ac554e9d2a346e9b23a08e913cc9ce8a59ddce89f8a0fe87fa702e85a06bfe7d97a98e702f557e6753491e668c321e604cd1ce603d098e5f107d1e5dd8716e5d3c32de5abbc3ae59cc803e575d4bfe5661d35e485ba91e45caeaee441dd62e4205b86e2ee97e9e2a40986e238abade2279065e1e899f6e17f25fde17c80c5e13de105e10ba643e0a04c60e08e32fbe062fcdbe02fe6a6e00646dadfdd4bbcdf95f9bf
  | 7, 16 => 0xfae57e8cfa7c244efa6d2ca9fa06cc4ff9dc8960f9b12052f9573119f93ef24ef926833ff8f9f519f8e60afef8d54773f874c9fbf85763bff7f7b3a0f7c4f1aef7ae3510f75b0221f7215584f6eb728af68a280df6767b64f665e77af5ffd47cf5ef30d3f5e99d22f5a78820f55cc17ef4f61812f4d3bca8f4c4b163f4ba3161f4959a9af48dc47df483539cf44badfaf4216b0bf3aafd0ef380d692f306b760f2c866d9f2affc07f295e96df273dbfef2536c16f2366f09f1ee5b8bf19ff405f197618bf10f8f43f0bfdb39f0bb5d0ff0b3f493f0934123f06eead0f05a6807efd50b66efc2b789efc10a88ef875debef62260bef5f6388ef59e4f5ef189e53
  | 7, 17 => 0xffdea565ff797c13ff3a73d5ff206256fe8e9fb3fd9c6aa0fd31deb4fd115b82fcef2d78fcead502fce43c25fc792c06fc6db308fc67ec09fc5978d2fc1d4b35fbc92630fbc6e395fb5e3d05fb44f4a7fb3a3182fb0084e5fae72b8d
  | 8, 0 => 0x242898c8227c5c6322643afd211ed87820d53b2f20d44a152073dbac1fdcceb81f62a8161ee09f861d6cc1251d6b14241d29cf891cf51ab41a80a4a91a69146e19cec221198c7073191da05119056fde179e92531783eafc177f261c168f19c1166078f415c9f8f4155b231b14e4c638144d75e413e03d4013d5d67113b0aa6913525e1412afea601297dbf812034bf411afeca81134d98b10cf47f7105fae6e100673930f5b4b4d0f4b63b70e5087eb0c5d09e50c3965cf0b15f2c70b0609310a7c280e0a1fa6d609362f25090539cd072f7f9a0703f3cf0681adb40455b239040b5797039fa6b502c61e3b0207384501701e9d0163536b01203cb500672439
  | 8, 1 => 0x3fb6052e3fa2db913f3c68383ea9d6383e8e344a3e70b6583db6d5af3d0801793c72e43a3c47a3c83b6409d33acd677c3ab9038339d18c6139a40a08394fb8b4392c4c5d38fa1ff638b59803379bce513758d8c13670394335fd6649351f4ba534a6bbf3348ca9593415ef493380ffa73271372f326090e2322fe9df31b11721316461b03158e5f730f8a7682f407caf2eeb9d9e2ecb0af82e8161812de250752d9c2f0a2d8fa4172d137bb42c6d94d32c54b4db2c07c3d52c05ae5b2b61d0852b1fd4852a68cb132a23fcd82a134ad92a0de9f829cf964b299e18fb28e43b1e28d33cda27dc96a026e769e82603f20d25eb3ab625cf8ed225050bbd24582c84
  | 8, 2 => 0x5aa362225a659f515a3189ca5a2ad2705a126cd75a10bfd6595bcad858afec9556dcfc7456cab36256bc14ea55b56957555817c954faa4b6546fb41b546451005398c6f2536d36bc53580fea5320374052f4ce4052c7434052979231528778155259d3f65214412e51e8ca4851b693ab5193eedc4fd860234ef8d9b44d7b386b4d60ad1d4d2c78994bda97b44bb054c54b8cf7014b7de22048c49ed048812873485d3356484a46c948262bfc479eb2bf4747e7a84729fcca46a7880d465611ed462e36a1454ab35b451c491b451b37f944a1f9124483c76c431145a44210a9cf41bedf38416b83fa41579f7d4129e34b40cb005240bb73744005044c4004bb26
  | 8, 3 => 0x712eded371246430710a5196709007b370253891700d6a296ffb47d66f7703606e9f6f316ddf9bf86ddf391b6d7021b16ccba2d86c7230226c53776b6ba5f3e66ba28d866b70b38d6b6945db6aad1ab569a020e96990f25068cac95767fe436466c3c21666a00faf6633c4bb65c297b665a3f96a6589e6d0641f14036256236e6252acaa623d59bb61f6fab761c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155fdbcaf95f9c88fb5f09e6af5ed814615e76f40d5e46c38d5e10b92b5d220a4f5cf92bd15cd9d4965ccd19515c851c6a5c5f392f5c09abb45bd7019d5b5f44915b104e755b0a368f5b03cc9f5aec5f875ad63cb1
  | 8, 4 => 0x8ca08ee28bf9ac1f8b46ae338b313f378a80765f8a59084f8a31c0758a2e6d01887fc317873abcfc873a781287229b29869920c38679d8ee863e8dca85d3cf87855fe17684c7ef0684554d61843c13038379858d8335bccb8326c83f82912c5381825f16815e91d780761e00805cdfa17f4e6f717edfe1557e5546467e439ce07e29b6107dc3de7e7dbe67387caee35a7bf5a68f7be224367b71e4607b6994847b4f81ea7a915ed17a4a86af79e8677d7947844078dc266778bbf1df78684b4e781bbe8877d546257761408c771805597656ba3b75f5044775ae762f73e2a59b73d65445739aba4d737eae2a736600f4733d97b772ddcc4d72b08f1671d18b37
  | 8, 5 => 0xa9167427a8fc6209a8836763a86d7689a7a34756a7699ab9a7451c10a69ea38aa6132c8fa5efcd55a570bcdca53e5d47a4dddfcfa44f8f04a3bc95ada3a5a005a2dc573ea2856c09a23a47c4a22ad984a1227608a0996627a0580e3aa01ea3699fdffdca9ee876949e80c2f39e7fde839d74f3089d5b548d9d4346a79c8471599c702a6a9b2729919a1ae87b99f35381999d40fd99563c299953801d98ede3119856c76d97a08bf09749932f973ed5bb971d1063971b78fa96bfd52d95a94f0e93ef512a936e5d7d924c0e4492251e76913ca0a890f3b9b09016997d8fd5b8278f50254b8f0d1f5a8ebfc4d98e53f6198e51afca8d0962348cf9d90f8cf5db51
  | 8, 6 => 0xc749d4ecc712a95cc5c05a0ac4c3a943c404d970c397ce49c30c1d85c3031b4ec2938dd3c2797b39c25b793ec24a4dcbc2054b3fc1c7c6d9c1905420c0b1d38bc01f313fbfa849dfbf6fd654bf45b7d7be9151c1bdab94d2bcfc50b1bcfa3e40bceb6dddbcd86f7ebca76cc7bc61b383bbfe3380bb6cf243bb004d94baf6b536ba7e2584b9b6b765b8a6039ab816bc4ab7f3667ab7687b7fb6e81122b6b9fdb8b5c96880b4c678f3b3a73663b38388a0b36f1e86b3294770b2eae545b2de2e72b2c7bb5ab270e6dfb1c7f7b8b1b9b89cb1835a13ae97cbcaadeac070adb40031ac857047ac65906aaba938e9aba72f48ab8d39dcaaab0016aa8f5ebaaa2928b5
  | 8, 7 => 0xdf632782df333469df3041e7deea97d0ded08536de1a2cf5dd2676c2dc73032bdbfc84aadba8f6f6db9cc1d4db6181a4db194a79dacbd15ada67937eda3bba91da117184d980a4dad92f797bd8bf007fd86244efd8233b4ed76b586dd7575791d744e4e4d64c5e49d6416443d63718a9d6324223d4f48d21d4555e61d4289873d3dcceafd3c2bc15d303e22ad2e7ae7fd220727dd1c2410ad18f0176d170931fd157a9bfd134612bd08ef8b3cf7e006acee4c0d7ce984a8ace21b05ace077de0cdfdc547cd1d64afcc498e70cb9ed109caa8a944ca78034cca6f605dca5fb61aca4e20e1ca30b375ca247a61c9a9074bc93813c2c87dfbd2c8056c20c74fc98c
  | 8, 8 => 0xff8781e4ff11ddb5fea82cddfe1aa226fe120a71fcfd74c7fc566e63fc53be82fbd7cab9fbb7c077faea3f8cfa3b72c5f891dd94f88aecd1f8213c27f7e6fda7f7c4f1aef7705476f5d284e5f4eb2b32f4e5aef1f4abbd70f3af6996f39a63bcf2d80fa1f2a17b2cf28e22a6f2301733f1551f9cefd70c9eef463ff4ee573222ee43f5cfedc89cd9ed529dd5ed11c5d7ec628b55eb9a0147eb96dffceb6e52dfea5ac554e9b0e5b2e8d3dd55e8083267e7a23e5ee7489cb8e6c9add1e6b6c017e60659a2e5b3348ae591dc4ae548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e28d7487e25122e0e144e1cadffc3c88dff6d8e6df80c0bcdf7e4a35
  | 8, 9 => 0xff958801
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eabfe9dd5aa83b7faa4f402a5904481bd867a875885e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a1419d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0faf0ffc0eac0fff0faf0ffc0eac0fff0faf0ccc0c8c0fff0faf0ccc0c8c0ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fff0fff0fff0fff0fff0fff0fff0fff0ffc8c8c8ffc8c8c8ffc8c8c8ffc8c8c8ffffffffffffffff0000000000000000
  | 0, 1 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffff0000ff000000ffff0000ff000000fff0faf0fff0faf0fff0faf0fff0faf0ccccccccccccccccccccccccccccccccfff00000fff00000fff00000fff00000ff00aa00ff00aa00ff00aa00ff00aa00ccc0c8c0ccc0c8c0ccc0c8c0ccc0c8c0ffffffffccccccccffffffffcccccccc
  | 0, 2 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8ff00fa00ff00fa00ff00fa00ff00fa00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccc0ccc0c8c0c8c0ccc0ccc0c8c0c8c0ffffaaaacccc8888ffffaaaacccc8888f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fff0fff0faf0faf0fff0fff0faf0faf0fff0fff0c8c0c8c0fff0fff0c8c0c8c0
  | 0, 3 => 0xff55ff00ff55ff00ff55ff00ff55ff00000000ffffffff00000000ffffffffffff0000ffff0000ffff000000000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 0, 4 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccc8c8c8c8c8c8c8c8c8c8c8c8ffffffffffcccccc00000000000000000000000000000000ffffffffffffffffff00aa00ff00aa00ff00ff00ff00ff00fafafafafafafafafafafafafafafafaffc0ccc0ffc0ccc0ffc0ccc0ffc0ccc0000f050f000f050f000f050f000f050f
  | 0, 5 => 0xff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000ff000000ff000000ff000000ff000000fafafa00fafafa00fafafa00fafafa00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ccc8ccc8c8c8c8c8ccc8ccc8c8c8c8c8
  | 0, 6 => 0xff00ff00ff00aa00ff00aa00ff00aa00ccccc8c8ccccc8c8ccccc8c8ccccc8c800ff00ff00ff00ff00ff00ff00ff00fffa00fa00fa00fa00fa00fa00fa00fa000000ffff0000ffff0000ffff0000ffffff00ff0000ff00ffff00ff0000ff00ffffff0000ffaa0000ffff0000ffaa0000ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 7 => 0xfaf0faf0faf0faf0fff0fff0fff0fff000000000c8c8c8c800000000c8c8c8c8fffffffffa00fa00fffffffffa00fa00c8c8c8c8c8c8c8c8fafafafafafafafafffffafaccccc8c8fffffafaccccc8c8ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffffff0000ffff0000ffff0000
  | 0, 8 => 0x33333333333333330000000000000000ffff0000ffff00000000ffff0000ffffffffff00ffffff00ffffff00ffffff00fffffffffffffafa00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffcccccccc0000000000000000ffffaaaaffffaaaa0000000000000000ffffeeeeccccccccffffeeeecccccccc
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000f000f000f000f000f000f000f000fccccccccccccccccffffffffffffffffffffffffc8c8c8c8ffffffffc8c8c8c800000000373737370000000037373737ff00ff00ff00ff00ff00ff00cc00cc00fafafafac8c8c8c8fafafafac8c8c8c833333333333333333333333333333333
  | 0, 10 => 0xff00aa00ff00aa00ff00aa00aa00aa00000f000f050f050f000f000f050f050fffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffff00aa00ffffffffff00aa00ffffffffffffffffffffffff00000000ffffffffff00ff00ff00ff00ff00ff00cccccccccccccccc0000000000000000
  | 0, 11 => 0xccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0fffa0000fffa0000fffa0000fffa0000ffff0000aaaa0000ffff0000aaaa0000ff00ff00ff00aa00ff00ff00ff00aa0000000000ffffffffffffffff00000000ffffffff00000000ffffaaaa00000000c8c8c8c8c8c8c8c8ffffffffffffffff
  | 0, 12 => 0xff00cc00ff00cc00ff00cc00ff00cc000000ffffffff00000000ffffffff0000f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0ffccffccffccffccffccffccffccffccfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffc8c8c8c80000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffccffcc0000000000000000
  | 0, 13 => 0xffffffffffffaaaa0000000000000000ccc8c8c8ccc8c8c8ccc8c8c8ccc8c8c8ffff00000000ffffffff00000000ffffffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffffffffccccccccff00ff00cc00cc00cccccccccccccccccc008800cc008800ffffccccccccccccffff000000000000
  | 0, 14 => 0xcccccccc00000000ccccccccffffffffff00aa00ff00aa00ff00aa00ffffaaaaff00aa00ff00aa00ff00aa00ffffff00aaaaaa00ffffff00aaaaaa00ffffc8c8c8c8c8c8ffffc8c8c8c8c8c8ffffffffff000000ffffffffff000000ffffffffccccccccffff0000cccc0000ffffffffccccccccffffffff00000000
  | 0, 15 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffff0000000000000000000000ff00ff00ff00ff0000ff00ff00ff00ffffc8ffc8c8c8c8c8ffc8ffc8c8c8c8c8ffffffffff000000ff000000ff000000ffff0000ff000000ffff000000000000ffffffffffffffffffff0000ffff0000c8c8c8c8c8c8c8c8cccccccccccccccc
  | 1, 0 => 0xffffffffffffcccc0000000000000000ffffffff0000000000000000ffffffffff00ff00ff00cc00ff00ff00ff00cc00ffccccccffccccccffccccccffccccccffffffffc8c8c8c8c8c8c8c8c8c8c8c8fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffcceeccffcceeccffcceeccffcceeccffffffffffff00000000000000000000
  | 1, 1 => 0xff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000333333330000000033333333ffffccccccccccccffffccccccccccccfff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffffffccccccccccccccccccccccccff0000ffff0000ffff0000ffff0000ffffff0000cccc0000ffff0000cccc0000
  | 1, 2 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffcccc00000000ffffcccc0000000005050505050505050505050505050505ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffff0000cccc0000c8c8c8c8c8c8c8c80000000000000000cccccccccccccccccccc8888cccc88880000ffff0000ffffffff0000ffff0000
  | 1, 3 => 0xffffffff00000000ffffffff0000ffffffccffccccccccccffccffccccccccccfffffafafffffafaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffaaffaaaaaaaaaaffaaffaaaaaaaaaa000f0f0f000f0f0f000f0f0f000f0f0fffffffffffccccccffffffffffccccccffffffffccccccccffffffffffffffff
  | 1, 4 => 0x555555550000000055555555ffffffffffffaaaaffffaaaaffffaaaaccccccccccccccccffffffffccccccccfffafafafffafafafffafafafffafafaffffaaaaffffaaaaaaaaaaaaaaaaaaaafffffafaaaaaaaaafffffafaaaaaaaaafffffffffafafafafffffffffafafafafffffffffafafafafafafafafafafafa
  | 1, 5 => 0x55555555ffffffffffffffffffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffff0000ffff5555ffff0000ffff5555fffffffffffffffffafafafafafafafaffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaccccccccccccccccccccccccffffffff
  | 1, 6 => 0xcccccccc0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffffffffaaaaffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffccccccccccccccccffffffaaffffaaaaffffffaaffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 1, 7 => 0xffff0000ffcc0000ffff0000ffcc0000fffffafafffffafafffffafafffffafa05050505050505050000000000000000ffffffffffffffffffff000000000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffccccffccccccffffccccffcccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0
  | 1, 8 => 0xffff00ffffff0000ffff00fffffff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ff00ff00ff00ff00ff00aa00ff00aa00ffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffffff00ff55ff00ff55ff00ff55ff00ff55aaffaaffaaffaaffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffaaffaaaaaaaaaa
  | 1, 9 => 0xffff00ffffff00ffffff0000ffff0000fafafafafafafafa0000000000000000ffffaaaaaaaaaaaa0000000000000000ffffaaaaffffaaaaffaaaaaaffaaaaaaffffaaaaffffaaaafafaaaaafafaaaaa00ff00aa00ff00aa00ff00aa00ff00aa00005555000055550000555500005555ffffffff00000000ffffff0000000000
  | 1, 10 => 0x333333330000000000000000ffccaa88ffccaa88ffccaa88ffccaa880000fafa0000fafa0000fafa0000fafafffafffafafafafafffafffafafafafa0000ffff0000ff000000ffff0000ff00aaffaaffaaffaaffaaffaaffaaffaaffffeeaaaaffeeaaaaffeeaaaaffeeaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 11 => 0x33333333333333333030303030303030fafafafafafafafaffffffffffffffffffffaaaaff00aa00ffffaaaaff00aa00fffff0f0fffff0f0fffff0f0fffff0f0ff00ee00ff00ee00ff00ee00ff00ee000f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffff0000ffff0000fff00000fff00000
  | 1, 12 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0aaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000ffffffff0000ffffffffffffffffffffffffaaaaffffffffaaaaaaaafffffffffafafafaaaaaaaaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff
  | 1, 13 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555fffffffffafafafa0000000000000000ffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffff00333333003333330033333300333333
  | 1, 14 => 0xffffffffccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00ffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff0000
  | 1, 15 => 0xffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffffaaaa00000000ffffaaaa00000000aaffaaffaaffaaff0000000000000000ffff0000fff00000ffff0000fff00000ffffffaaaaaaaaaaffffffaaaaaaaaaafffffcfcccccccccfffffcfccccccccc
  | 2, 0 => 0xffff0000ffff0000ffff0000f0f00000ffffffffffaaffaaffffffffffaaffaaffffffffffffaaaaffffffff000000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaf0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e000000000555555555555555555555555
  | 2, 1 => 0xccffccffccccccccccffccffccccccccffffffffff00ff000000000000000000ff000000ff000000ffff0000ffff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffc0000fffc0000fffc0000fffc000000000000ffff0000ffff0000ffff0000fffffffffafafafaf0f0f0f0f0f0f0f0ccccffffccccccccccccffffcccccccc
  | 2, 2 => 0x55550000000000005555aa00aa00aa00aa00ff00ff00ff00ff00ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaa0000ffff0000aaaa0000ffff0000aaaaffffffffaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffcccc
  | 2, 3 => 0xcc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffccccffffccccffffccccffffccccffcc0000ffcc0000ffcc0000ffcc0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffcccccccccccc0000000000000000ffffffff0000ffff0000ffff0000ffff
  | 2, 4 => 0xfffffffffffffafafffffffffffffafaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffff0000ff000000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ccccccccccccccccccffccffccffccffffff0000ffff0000ffff0000aaaa0000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00
  | 2, 5 => 0xfffffffffafafafaffffffff00000000ffffffffff00ff00fff0fff0ff00ff00aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 2, 6 => 0x3333333333330000333333333333fffafffaaaaaaaaafffafffaaaaaaaaa33333333333333333333000033330000ffffff00ffffaa00ffffff00ffffaa00ffccffccccccccccff00ff0000000000ffffffffaaaaaaaacccccccc88888888ffffffffccccccccffccffccccccccccfffffafafffffafafafafafafafafafa
  | 2, 7 => 0xffffaaaafafaaaaaffffaaaafafaaaaa0000555500005555ffffffffffffffffffffaaaaffffaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaff00ff00aa00aa0000000000fafafafa00000000fafafafa333333333333333333003300330033000000fff00000fff00000fff00000fff000330033333333330033003333333333
  | 2, 8 => 0xaaafaaafaaafaaafaaafaaafaaafaaafffffffff00000000f0f0f0f0000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffccccccccccffffffccccccccccffffffffffffaaaaffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000
  | 2, 9 => 0x5555000055550000000000000000fff0aaa0fff0aaa0fff0aaa0fff0aaa0ffffffff00000000ff00ff0000000000ffccffccaa88aa88ffccffccaa88aa88ff00ffffff00ff00ff00ffffff00ff00fffaaaaafffaaaaafffaaaaafffaaaaaf0f00000f0f0f0f0f0f00000f0f0f0f0ffffffffccccccccfcfcfcfccccccccc
  | 2, 10 => 0xfffffffffff0fff00000000000000000ffffffffffaaaaaaffffffffffaaaaaafff0fff000000000fff0fff000000000ffffffffff00ff00ffffffff00000000ffffaaaaffffaaaaff00aa00ff00aa000000ffff0000ffff0000ffffffffffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff
  | 2, 11 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffccccaaaa8888ffffccccaaaa8888ffffffff00000000fffff0f000000000ffffffffffffffffffffffffccccccccffffaaaaffaaaaaaffffaaaaffaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaa0000000033333333ffffffffffffffffffccffcccccccccc0000000000000000
  | 2, 12 => 0xffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa00000505000005050000050500000505f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000fffffeeeeaaaaaaaaffffeeeeaaaaaaaa00000000555555550000000000000000000f000f0f0f0f0f000f000f0f0f0f0f
  | 2, 13 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaffffaaaaffffaaaaffffaaaa00000000fffafffafffafffafffafffafffafffa000000003333333300000000ffffffffccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff
  | 2, 14 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00fff0fff0aaa0aaa0fff0fff0aaa0aaa0ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccfffcfffcccccccccfffcfffccccccccc00000000ffffaaaa00000000ffffaaaacccccccccccccccccfcfcfcfcfcfcfcf
  | 2, 15 => 0xff00ff33ff00ff33ff00ff33ff00ff33ffffaaaaffffaaaacccc8888cccc8888ffffffffccccccccf0f0f0f0c0c0c0c0aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffffffffffff00005555ffffffff00005555ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffff00000000ffffcccc00000000
  | 3, 0 => 0xfffffafafffffafaffff0000ffff0000ffccccccffcccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffff0000aaaa0000fffffafafffffafaf0f0f0f0f0f0f0f0ffffffff00000000fff0fff000000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00005555555555550000555555555555
  | 3, 1 => 0xfffffa00fffffa00fffffa00fffffa00ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffccffccffffffffffccffcc0000ffff0000ffffffffffffffffffff0000000005050505000000000505050500ff00ff00ff00ff00ff000000ff0000c0c0ccccc0c0ccccc0c0ccccc0c0ccccaabbaabbaabbaabbaabbaabbaabbaabb
  | 3, 2 => 0xfffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00ff00ff00cc00ff00cc00ff00cc00ff00ccffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 3, 3 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00000000f0f0f0f0c0c0c0c0f0f0f0f000000000fffffafafffffafa0000000000000000000000003333333333333333333333330000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 3, 4 => 0xc0c0c0c0ccccccccc0c0c0c0ccccccccfffffffff0f0f0f0fff0fff0f0f0f0f0ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccffffffafafafafafafffffafafafafafa333033303330333033303330333033300000ffff0000ffff0000ffff00000000
  | 3, 5 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0c0ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 3, 6 => 0xffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffff00aa00ff00aa00ffccffcc00000000ffccffcc00000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff
  | 3, 7 => 0xf0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc000000ff00ff0000000000ff00ff0000000000003333000033330000333300003333ccccccccffffffffccccccccfffffffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3
  | 3, 8 => 0xf0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffffffffeeeeeeeeffffffffeeeeeeeeffffccccffffccccccccccccccccccccf0f0f0f0f0f0f0f0fffffffffffffffffffffffffcfcfcfcfffffffffcfcfcfcf0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffcc0000000000000000
  | 3, 9 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000
  | 3, 10 => 0x330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000ffffff00ffffff00ff00ff00ff00ff0000000000000000003333333333333333ffffffffffffffffff000000ff000000ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000
  | 3, 11 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fffff0f000000000fffff0f000000000ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000
  | 3, 12 => 0xfffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000
  | 3, 13 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffff0000f0f00000ffff0000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x101c1106001408030801400a040181c180050202c0a090028100606050014080e0103c00a0407034180050202c1409002820080303801408030301400a040180802005
  | 6, 0, 0 => 0x100629028a000c000200c0a271300180004018142a1b12b00048040188c2a0c60001016051106000c000200c42150d8018000401828182000300006150607c3c0060000c04050787800c000e8142a1c0d86980004018282a19003000080305054300060001006020285c00c000200c2c150780180004018440a1400300008130181424006
  | 6, 0, 1 => 0x101c021103000c001e810060206001800240200c0a3c0ab000083b018142a006000101c050a83c00c000200c7415078e5800041c0dc2a0c00300008030a8d86a006000100434060cc00c000200c1a0a048018000319054181b003000083118054180060009008030682818c00018bc5c0c0d8698002d160282a0c003000082b1505418006
  | 6, 0, 2 => 0x10060a0a8008ec00020440a0c1980180008020282a3300300008050a83036466000108a2b0a83c00c000200c0a1506111800240200c0a151b300010040182886006000102c15060cc00c00020740a150d90980004018142a4220b000080e18054180060001080030505400c0012010063f02831800040a83c6a3300300006050a8787c006
  | 6, 0, 3 => 0xc2a0f1a87800c00290e0a2150606d80004018542e3500300008030b0540050600010060a2783000c000200c0a0f27001800040505490330030009a240200c141560009008050a83c66c00260100a151980180004018142a4b003000080325054364260001006490a8d400c0001808680c0f00180004070282a0c00300008030512086006
  | 6, 0, 4 => 0x20060a0a87800c002d00c0a150606d80004068281833003000080d058141800600164060a0a83000c0012010060a0610d800240200c0a490ab000b0240200c0a156000103a570a83000c00020740a15078018000401814185600300006160a8303c0060015406540a83c00c0029810060d0600180004018bc2a1b21300008030881400506
  | 6, 0, 5 => 0x10060a2f03000c000200c1a05240018000305054901e0030000803010ac1e0060009006050a83c3cc002600c0a150f001800550200c1a0c0030000803148141e0060002008032d85400c001201006050a85d800042e8142a0f0030004804050541833600010b85b0a83000c000200c141206001800080200c1a050030000611028303c006
  | 6, 0, 6 => 0x10062f0a83c00c000200cce120d801800050a83036660030004804018282a506000103a0a0a83000c000200c146506001800040181418200030000803068280050600010060d3203000c000200cc6050780180004018144e0f00300008032d854900060001006050a800c4c000200cc2150d98180004018282a36003000080305054be006
  | 6, 0, 7 => 0x1b00a150d9aca0c000200c040f000e580004018340a0900300048040196c2a0c6001b00a150c86cd6c000200c142e0600180004019a82a1b1cb0004804018340a0c60001006340613800c000e8142a1b0d141800040102c0a0f003000080305054d200600090060a0a8303cc00020142a36198018000306828181e003010d0051585436007
  | 6, 0, 8 => 0x10e6030285400c00018142a360f0018e42c028543600283800087102854366b6001c006051386c00c000200c0a153794180004018282a1c003000080331814dc006001b40a150606c00c000200c02050a80180004018081e3500300008030a9203e00600010160a0a83000c000200c142706001800550200c040f0030001004018543e006
  | 6, 0, 9 => 0x10f2050a83cd6c00028541e330f00180004018582a3600300010040182824006000100a150b8cc00c001201006150607d800240200c040507b0009804018080a00600090080302854f0c00018282a1e3b80180052018142a0f0d300008033b054180060001006750a83000c000202818431980180004029242a3300300008741585418006
  | 6, 0, 10 => 0x200c0a150d9f8a0e000182818430f00180003029242a1e00300008030a830367d6000200803010d000c000200cf8050a801858053d854181b003800a40305054181a600010040b1a03000c00020e00a15078018000405054660028300008030505412006021e804150606c00e00019b00a15078018000401828860028300008030505400426
  | 6, 0, 11 => 0x1006054103c00c00018282a1e0014180004018282a77003000083805054180060002008030b05400c000200c1a81060018002c028543680283000066c05054180060001006510a83c00c000216c2a0c1980180004018282a7f00300006050a85c3c006000101a05060cc00c00021e41415061ad8000a0a830661e00300008032d83086006
  | 6, 0, 12 => 0x1110050a86d0ec000200c18430f8018000306814181e00300006050a830368660001006850906c00c000200c22052400180004018090822003000480401808680c6000100602028d800c002a8100611060018004d0200c141500300008032d854005060002008030881400c000200c1a050014180004018142a8300300008030b05490006
  | 6, 0, 13 => 0x10060a4703000c000200c141546801800044600c1415003000080d05828180060009008030b05418c002c01006050a8018000401a2c0a220030000803028483687600010060a0aa2800c0002054181f198018000444854181b0030004804018541e3560013008030a8d400c00020080a0f198018002d1616c2a0c003000065b0a8303c006
  | 6, 0, 14 => 0x390b004150606c00e0012010060a0a921800242601006050ab00008030a87c005060001006020292400c000200c1a0a2400180004498142a1b21300008030a8d400926001c008030505400c000200c1415488018002d160142a0f0030004804018440a0c6000901004018282ac00022400a150606d8000401a3c2a0f00300010040183414006
  | 7, 0, 0 => 0x1026030285418007002640803028543600700010063a0606c8639700260080302854360070002008050d90c66007000100602028889000700090080314814181b70025c087902854186b70200c0a7b0a830360080001006150e06c6a0070025c0a15060cc3c0070001006510a83036007000212c030285436007001483a050a830361a70009008030285418957000108094018142a007
  | 7, 0, 1 => 0x1006050aa28360070014c080305054180070027c06050a8303600700010069e028882a007000100602110306a0070000008030505400506001c006050a86c001a7000200803028c02a0070001006050a8313a0070002008940181486007000101c050606c860070001006050aa711a00700010069b02854900070001006050d90c004770001006050606d340070001006050a83c6a007
  | 7, 0, 2 => 0x1006050610d4e00700154080318054180070002008940285466007000114c380285418007000100a1b2410c6600700294080302854360070001006a40285418007000100a150d8cc0047700134480401814364370001074150606c663970001006050aa8c005070001144030285418007002840803028542e007002841004018142a007000900803028b8181b70001006055005418007
  | 7, 0, 3 => 0x1006050a8015c5070001006ad028540050700010060518054900070025c066c0285418007000115803028541800700011280e0285418007000112803029208600700011280302854004770001006023208818007000100605558541e0070001154030505418007000100605110540042700011520305054180070001006050aaa036007000108a0305054180070001128031d05418397
  | 7, 0, 4 => 0x916804018142a0c700148060517030361a70013566240200c0a157000100a15060cd4e0070001128030610c6a007000111803028543600700010060a0aac8180070000c2a1b1a878ee0070028408030285490007001344804028543633700090080331814181b700011620302854180070009008b0018142a0c70009008030289c181b7002bc0803028541800700010181b218d466007
  | 7, 0, 5 => 0x100a4f0606c660070001006055c06c004770000c0a150628c3c0070028408030a8306a00700000080306814180060001128030682818007000200803028282a0070001128050a920660070000c0a150d87800b770001006050a86d1a0070013448044a00c0a15700000060a0a8303c006002d008032d8541800700090080b02854181b70025c083802854180070001006055b03036b57
  | 7, 0, 6 => 0x1540803050541800700148060511054181a700148060513830361a70001006055d86d1a0070002008030906c6a0070000008032d854180060001006050a86d00507000112815060d4660070001128030293c1800700011740e02854360070001006050606d72007000900894018282a0c700020080302854366070025c06050a87800507000100a220a8cc0050700090080317854181b7
  | 7, 0, 7 => 0x90080301014440c70001006670606c860070001128036105418007000100615063046a007001352e04018142a0070001006c0028541800700010060505054900070002008bf02854360070002008be018142a0070001006050a83000bd7000108a2b0606c860070000c0a150607800ae70000d5a050a8303c00700010f2050a830368070001178050a830366b700090080302854381b7
  | 7, 0, 8 => 0x20080302855920070032006050a83036007000144415060cc3c007000b4d8050a83036007000100a150606d8e00700020a40302854361a7000101c050a86c005070009008034d8142a0c70025c080302b18180070001006150d8d40042700148062f0a830361a7000112803628541800700011740302854360070001188050a830360070030ca40302854181b700010063a0a86c72507
  | 7, 0, 9 => 0x11280333854180070009008050606c8633700010066405054180070002008030285400ce70001006050a83000cd70001006cc0285418007000212e04018546a00700010061b218d40050700010ce150606c66007000117c0302854900070002006050d90c3c007000108a94158541800700010060565854180070014806050a870361a700010f20511054186b70001128030a83194007
  | 7, 0, 10 => 0xc74150606c3c397000200a150d8cc3c007000900803028c02a0c700250b203028541800700020080302855a400700090089401814184370001006d102854180070014806050a86c901a70009006050a86c3c777000117c030a8306a007002cc4804018141843700010060a0a830004170034008030285418007000119e150606c6a0070001006050aa9c005070025c08032885418007
  | 7, 0, 11 => 0x25c08030a9206a0070025c08030285514007000212803028543c007000380a150606c3c007000100a120606c66007000914204018142a0c70000c0a1b2410c3c0070000c0a150d878004770001006050906d1a0070002008034285436007000100a15060cdaa0070001006d402854180070001006050a9219200700020087902854366b7000102a1b1a8cc00507000100a150606da6007
  | 7, 0, 12 => 0x10061102854180070000c181b218d43c00700090100401814241b70001128036d854180070009008940285418337000100615060d5920070001006050606db40070000cd8051105418007000112803028481800700020080302b643600700011b0050a83036007002cc480402854183370001006050a86c00d770001006d602854180070014806150606c6a1a70001128030a8d400507
  | 7, 0, 13 => 0x100a5e0606c66007000100602028881e0070001006050a86dbe0070001070051105418007000107005138303600700010068f278303600700010f2050a86c906b7003784804018142a0c70009008034f0142a1b700011ba030285418007000142a1b240cc3c007000b408032d85418007000100615060d400ce700011b803050541800700134480302854361e70001006050ab4890007
  | 7, 0, 14 => 0xc0a220a878005070001006050a831c60070001006050a831c400700010f2150606c6a6b70025c088c018142a007000112803029781800700054181b1a8cc3c0070000c0a4f0606c3c00700020066c0285436007000108a2b0a86c005070009008e1018142a1b7000100a2b27830360070025006050a9203c007000200803028d02a007000100a152f86c660070001006150606dc0397
  | 7, 0, 15 => 0x9008030286c8650700020080302b9c36007000103a050606c8600700020083802854360070001006050a831cc0070001006050610c004170025c0803420142a0070000c0a150606dca007002500615060d43c00700020080302854368770001006153f86c6a0070025c0803028551a00700090080302854364270039008030285418007000900803028282a0c70015406540606c86007
  | 7, 1, 0 => 0x1006050a831d80070001006050a83000eb70015528032a054180070001006057505436007000100a15060cc004170009008be018142a0c70001006050aba43600700010060242054360070025ce004018142a0070000cd8050a86c9000700154a8150606c660070000008030a8303e006001340803028882a0070001006050a86dd00070009010970200c0a157000000803010141e006
  | 7, 1, 1 => 0xc0a150606de00070000cce150606c3c007000900894018142a507000912e04018142a487002d00803050541800700011281d02854180070001006050abbc18007002cc4804018142a50700011280302994180070001070050a86c900070000cd8150606c6a0070011456150606c3c0070009008050a86c66507002840803028541e0070001006050606ddc00700011da030285418007
  | 7, 1, 2 => 0x100a150625466007003d80a150606dea0070009008030285418ce7000912e0401854183570001006050a831e80070001006150d8d4ee0070009006050606c861e7000100651110541800700010065113830360070001006050606de60070000de4150606c3c007000b40803028541e0070001070150606c6a007003c4080302854180070009008030285418c97000200803110546a007
  | 7, 1, 3 => 0x11280314814180073901006020a83036008000100615060d400fb7000900a150606c661e70001006220a9206a00700011f4050a830360070001006055009c18007000100605110551400700010060513a28360070000c0a120606c3c0070009008030285418d270001052050606c6600700011f203028541800700011f00302854360070000c2a1b1a87800507003dc066c0285436007
  | 7, 1, 4 => 0x100a2e0606c6600700010062b0a860360070001006a431814180070025c080302c0418007000200813018142a0070013408030a86c6a0070001006050a8320000700010060d0505418007000100a150606dfe00700010068b028543600700091280302854181e700090080302854fe1b7003f80a150606dfa00700011f80305054180070002008032885436007002cc480302854181e7
  | 7, 1, 5 => 0xc0a152f86c3c007000117c03028541e0070000c0a5e0606c3c007000112803028b8180070001006050a800825070001006051120818007000200803029242a0070014808030285436427000120e050a830360070041808031805418007004140803028541800700011600302830860070001006150606e080070040c4804018142a0c700010060581054180070015406540a86c00507
  | 7, 1, 6 => 0x100684028882a007000b52e2c02854180070001160050a83066007000100a270606c66007000100605110551a007000900803028d02a0c70001214050a830360070001118b0018142a0070001006058485418007000111803028882a0070001006510a86c900070001006050ac2036007020b00a2b0a86c005080025c08034785418007000103a050a86c00507002d008030283086007
  | 7, 1, 7 => 0x1126050a830360070001128033181418007000900803028541e00700090100401814441570001006050ac3c36007002d008050a830660070001006050a86e1c507000121a050a830360070001128030289c18007000112803050308600700010060513832180070001216050a8303600700010c6050606c6600700010062f0606c8600700010e803028541800700090066c02854181b7
  | 7, 1, 8 => 0x100a15060ce26007002cc1004018142a007000740a150606c3c0070001006290286c005070001006154506c6a00700011280a0a8306600700448066c02854180070000c0a150607800417000105e150606c66007000900911018142a0c7001c00803028882a007000900803028543677700011280b028541800700090083802854181b700440088802854360070001006050a83138007
  | 7, 1, 9 => 0x1006050a8322e00700010040511030660070014870050a830361a700090080302c582a0c700010071502854180070044008030284836007000900803028882a48700010069b02830860070001006050ac50180070001006d41481418007000b408030505418007000100a150e06c66007000101c050a8303600700011280317854180070009006050a86c3c5070002008030285618007
  | 7, 1, 10 => 0x1006051386c0050700010060a8d054180070001006051803086007001e4d8050a830366b70000c52050606c3c0070001006150d8d51a0070001006050a86c011970000c0a1b21878ee0070000c0a15062543c0070001118030a86c6a0070001006050ac3090007002cc080302854900070025c083102854180070001136050a83066007000100a150606e300070009008031105418357
  | 7, 1, 11 => 0x142a1b19878ee0070000c0a158f86c3c007000117c0305054180070000c0a158f06c3c0070009008038e814181b70001016050a86c00507002d0080302854005070001006055d8303600700090100401854363570001006630286c0050700012391b0285436007000100615064306a0070001016050a860360070001160030285400507002cc08030a8306a0070025c08030881418007
  | 7, 1, 12 => 0xc0a150606e521a70000c0a150d87a500070025006050a878ee0070049c08030285418007002604804018142a1b700020080302c9836007000100a300a83066007000124a050a8303600700090080302c90181b70000c0a2e0606c3c007001c008030a86c6a0070001006050ac8c360070001128050610c660070025c0922028541800700090080328854181b70001242150606e40007
  | 7, 1, 13 => 0x1480803028541e00700010f20302854184170009008030a86c9035700090080302855141b700010060a0a831920070014c080302854180070000d78050a830361a700010068f1105418007004b0080302854360070001006050a83256007000112803050540050700010069e0286c8600700011b8030b054180070028408050a83066007000100605950303600700010062f0a86c00507
  | 7, 1, 14 => 0x2008940181424007000914a04018142a1b70001006050d90c004270000cc6050606c3c0070001006050503086007004bc080302854180070001006020288830007000b5602c0285418007002c006050a8303c007000b4580511054180070000c0a270606c3c00700010072e0a830360070001006050a8325a0070002008050906c660070009008030505418007000000803010d018006
  | 7, 1, 15 => 0x126803028541800700010069b02854005070001128034f0142a0070001006220a83c6a007000100605998543600700020080347854360070001006050a83264007000e0d8050a8303600700010060202888005070001007310285436007002d05a2c02854180070002c0a150606c3c007002d006050a8303c007000113c050a86c660070014806510a830361a70001006059805418007
  | 7, 2, 0 => 0x90088c018142a1b70014806050aa28361a700250060a0a8303c007000b4102c0285436007000100a150606e720070002006050a86c3c0070001006050a86e70007000100a150d8cc004270001006050a86e6e007000100a0a0a8306600700010073602854180070000c5e150606c3c0070001006150c86c6a0070001006150c06c6a007000212e0401814860070001006050a86e6a007
  | 7, 2, 1 => 0x740a150606c001a700090080302854190c70025c08031d05418397000127a0302854180070001006161105418007000212e040285466007000100a1b218cc005070001006059e05418007000900803420142a1b70000c0a150607a760070000c0a150e06c3c00700090080302854368d7000112803028540042700011280306814180070001006050a86e740070002008030ab486a007
  | 7, 2, 2 => 0x1006050610d92007000114c030285418007000117c050a830660070000c0405110303c007000100605180540050700010063a0a830370e70025c080e02854180070014806050606c861a70001128030290c005070025c08030292086007004f8080302854180070025c080302854004770001128032d854180070000008030a83c6a0061601456150606c001a800010068f0a86c90007
  | 7, 2, 3 => 0x25c08050a92066007000100681050541800700012860302854180070013448970200c0a157001541c540a830360070025c08030610c6a007005080803028542e007001b00a150606c006b700504094002854181b70001006050a86c846b7000127e0302854180070000d36050a8303c0070028408030285400507000100615691206a00700090e004018142a1b7000b458050a86c90007
  | 7, 2, 4 => 0x5080605a30303600700010f2050606c866b700014181b218cc3c007000100615063886a00700149280302854181a700010060506348860070001006050606e8a007000e058050a830360070014806050a832181a700012880302854360070002008ed018142a007000101c020a83036007000b458150606c6a0070000008030b05418006001480a150606c661a70001128050a8cc00507
  | 7, 2, 5 => 0x1070510a83036007000900803028882a0f7001300803028882a00700148080305054180070000c0a300a8303c00700010074a02854180070000c0b490606c3c007000100615063986a0070025006050610c3c007000100605a40543600700010062c028541e007000100a15060cc00ce700010f4050a830360070001006050a8328e0070025c0815060d4660070025c08030293c18007
  | 7, 2, 6 => 0x2006050906c3c007002500a15060cc3c007000100a153f86c6600700154074d0a83036007000200803028554600700010074c02854180070001296150606c66007000103a050a8303600700091a004018142a0c700090080302854321b700090080302854301b70000008030881418006000001004018282a0060028406050a8303c007000100a1506348660070001006050505400507
  | 7, 2, 7 => 0x117c030285400507000100a150606ea4007000004804018142a0f6000009804018142a0060025c084515854180070000cd8050606c860070000d3c050a86c3c0070001006672f030360070001006050ad441800700012a0050a830360070001070050aa28360070001006050a830006f70001006050a830014f7000115203028541841700010074e028541800700011287902854186b7
  | 7, 2, 8 => 0x10060530848360070000c0a150d878004270000c0a0a0a8303c007000100a340a8306600700090080347854181b70001070050606c8600700508075502830360070001006050aa8c90007aa01006020a830360080025c0803338541800700134080302c903600700508080b028303600700000080305054900060002008030285400ae7000100605a985418007000200803568142a007
  | 7, 2, 9 => 0x10063a028541e00700010063a1105418397000212e03028543c0070001006ad028549000700020080511054660070009008030a831a43570000c0a1b218780050700250066c0285418007000905a2c02854181b70001006150628c6a0070001006050ab24005070001006050a830375770055808030285418007001b00a150606c66007000912e0401814184370014806050a86c34507
  | 7, 2, 10 => 0x200803028553800700011283802854180070002008930285436007002f806050a8303c0070001070050a832180070000c0a15065683c007000912e0402854183370025c08030284818007000101c051105418007000100a150d8ccee00700010060511054004770056408030285436007000f4080302854180070001006050a86c015870025c08030a8d4005070001006050a92000ae7
  | 7, 2, 11 => 0x10062c05054180070025006050a878005070025c06050a9203c007000100a220a920660070002008031d0543639700134480401814441570057406050a8303600700010f2050a86cd65070001128030a8303e007000142a1b198780050700570080302854364270013408030286c860070001006050ab480050700010f2050a864366b7000100615060d400ae700012b60e0285418007
  | 7, 2, 12 => 0x25c0615060d43c007000104415060d46600700012b603028541800700020080305054180070013408050a86c660070001006050a830016170001006050606ec0007000100602028312a0070025c080302978180070000c0a15063243c0070001006050a83c006b700010060513830360070001006510aa283600700020080e028543600700012be03050541800700012bc030285418007
  | 7, 2, 13 => 0x1006050a832ca0070000cd8050a8643600700010063a0a86c90397000100b640606c660070001006510606c86007000117c030b0541800700012c6050a830360070001006158786c6a00700010f28f0a830366b70001006680285436007001340894018142a0070002008030d90c6a0070000c0a150607800ce7000127a1d0285418007001356604018142a00700012c4030285418007
  | 7, 2, 14 => 0x1552e032a054180070002008150d8d4660070002008030293c360070001006050a83226007000900803b58142a1b70001056150606ed4007005a408030285418ae70000c0a150606ed1677001e40a150606c3c6b70000cd8050a86c00507000101c050a86c90007003c44804018142a0c70000c0a15063483c0070000008030682818006000100a150659866007000200803028554e007
  | 7, 2, 15 => 0x108a2b110541800700020080302aec360070001006510a832180070025c081d02854180070001070050a86c00507000200894018546a0070009008030285418a37000101c150606c6a00700010061b2410c6a00700010a2150606c6600700010076d028541e0070001006054506c860070001006150d8d4004770001006050a86ed80070000c0a153f86c3c007000004804018282a0c6
  | 7, 3, 0 => 0x10063a0505418007000100615060d54e0070000c0a340a8303c007000102a1b240d466007000900803b78142a0c70009008030285418ae7000100a154506c66007000900803568142a0c7001344804018543635700012dc03028541800700010066711054180070000cd88f0a8303600700010060d02854180070001006050a9214e0070001128032885418007000912e04018142a507
  | 7, 3, 1 => 0x1007750285418007000200605110543c0070001007740a8303600700010064f0606c6a007000100a150d8cee60070001118030286c86007000200845158543600700010077202854360070000c0a150607ae20070001128030a9206a0070001128030285514007020b0042b0a830360080001006050aa2a180070001006050adc036007001b00a2b0a8303600700011b803028546c007
  | 7, 3, 2 => 0x90100401814364370200c0a150606c007e80001006050ade418007000912e0302854181e700090080511054183370001006050643086007005e006050a83036007002cc080302830860070025c080314814180070002008033385436007000e00a150606c3c0070001006050a83c660070001006840286c86007005dc0803bb054181b70001006220a8d4005070001006050d90d1a007
  | 7, 3, 3 => 0x25c0803028b818007000111894018142a00700010077b0a830360070001108050a86c66007000108a2b0a86c90007001c008030286c86007005e808030285418007000100a150d8cd1a00700010060a0a830006b700011ee03028543600700090090d02854181b700010067102854360070001118050a86c6600700012380305054180070001006050a83c3c007000100605110309c007
  | 7, 3, 4 => 0x2cc48080200c0a1570013406050a86c3c0070001006050a8330000700010077f0a830360070001006050a832fc0070001006050adf43600700090100402854363370001006510a86c005070001006050a832f8007000112803420142a00700011280302a381800700010f2050a831466b7000112803028551a007000100a1506430660070000c0a220a9203c007002cc08050a83066007
  | 7, 3, 5 => 0x103a0517030360070025c08033181418007000100605c18541800700011c20302854360070001006050a83182007001c00894018142a0070025c08030289c180070009010044a00c0a157003780803028541800700090080e02854181b7001c008050a86c660070000c4415060d43c0070009008030286c904370000f04050a8303600700090080302854364770001006050a83302007
  | 7, 3, 6 => 0x1006050a830366070028408030101418007000900894018142a487000100605c283036007000b00a150606c008070002006150d8d43c007002cc4804018142a48700154065411054180070009008030285418a770001006052a0541e00700010078402854180070009008050a86c9033700020080302978360070001006050a86c004270025c080b02854180070009008030606c86357
  | 7, 3, 7 => 0x100a220a83c6600700010f203028541e0070001006050a83310007002cc48040185418357000900803028882a507000130e0302854180070014808030285418ae7000103a0511054180070009008150606c6a3370009008030293c181b70002008030286e8a0070001006050a86c018670001006120606c6a0070000ca2150606c3c0070025c0803178541800700012940b0285418007
  | 7, 3, 8 => 0xc2a1b240d43c0070000c0a154506c3c007000122403028541800700630087902854181b70015410032a054360070001006050a833160070001006050aac8364270001006150606f140070050808030505418007000100a150c86c66007000117e050a83036007000100a150c06c6600700090089401854183570001006050a832b4007000100a15c486c66007000119e050a83036007
  | 7, 3, 9 => 0x10060a0a8303c00700010ba0511054180070000008050a83c6600600010063a0a9fc3639700020081d02854360070001006152f86c6a007001c858050a8303600700010065e0606c6a00700010068f0606c86007000103a2f0a8303600700010060a0a830660070001006050ac30005070001006050a86c843970002008030285400417002cc080302854005070001238880285436007
  | 7, 3, 10 => 0x1006050a86f22007000111e150606c6600700010060215888180070001238030284836007000100605c805418007000131e03028541800700090060511054181e70001006050a8331c0070015406540a86c9000700010060c6910c6a007000100629028881800700090084515854181b7000b458050606c860070063408033085436007000103a050a87036007000100605158541e007
  | 7, 3, 11 => 0x1006c20a831920070000d08050a86c3c007000200803028552a0070065058050a830360070025c06050a878ee0070000c0a150d8791a0070001006050a8332600700508e00302854360070001128034785418007000103a050a86c90007000b5182c0285436007000100605c9030360070023006050a86c3c0070025c08050610c6600700090080333854181b70001006050a92000417
  | 7, 3, 12 => 0x3901006050a86c005080009008030a86c6a50700090100302854361e70001006150606f2a007000103a150606c6a007000b5282c02854180070001006050906c0042700010f20527830366b70002008031481436007000100615060d4004170000c0a15064303c00700010074b0a83036007002cc06050a8303c0070001006050a83c001a7000102a0c690d466007000117c030101418007
  | 7, 3, 13 => 0x1006630288818007000200803028b836007000b40a150606f34007001540803148303600700010062f17030360070001006051109c180070002008032505436007000100a150606f326b70001006050a83330007000212e040181424007000100a150606f2e007002d1f80302854180070000ca8150606f2c007001c006050a86c3c00700090080302848181b70040c08030285418007
  | 7, 3, 14 => 0x90080302978181b7000100a150606f400070001006050a832e200700010f2030505418007000100615062546a0070001006050ae7c004770001006150606f3c0070000cd8050a830360070009006050a86c901e700010c60b0283036007001c0080302e74360070001006290286c900070001006020283000ce70001006050a830019c70025c08034f0142a0070001006050a86f36007
  | 7, 3, 15 => 0x1070050a8303600700020080331814360070009006150606c6a1e70001006050a86f4200700010068f0a864360070002008b0018142a0070025c080302854004270002008030289c3600700000080305030860060001006050a83036877000000803029242a006002d0085c028541800700010062f11054180070001128030b054180070000cd805278303600700090080302854be1b7
  | 7, 4, 0 => 0x117c03028546c00700011b80b0283036007000108a03028541e0070025c08030290c005070000c0a150c86c3c00700013440302854180070025c08032d854180070000c0a150c06c3c00700012220302854180070001016150606c0039700020080b0285436007002d01004018142a00700010060a5b0541800700010068f0a86c005070000c0a220a83c3c0070001006050628c86007
  | 7, 4, 1 => 0x1006051386c9000700090aa032a054181b7000200894018282a0070001006050610c00ae70001006ad02830860070002008031785436007000100615690d4005070015408033183036007000b458050a86c0050700000080a0a8306600600010060205054180070001007a602830360070001006050ae94360070001007a40a8303600700010062e0606c6a0070001006050ae8c36007
  | 7, 4, 2 => 0x90081d02854181b70001016050a86c90007002d0080302854900070000006050a83c3c00600010040b02888180070025c08050a8cc005070009008030285418417000100605d40541800700010062f0a870360070015407550a830360070001006630286c900070000c0a15d386c3c0070001160030285490007000100a150628c660070001006050a83000fb700154080b0a83036007
  | 7, 4, 3 => 0x200803010144400700010060a0a830001a70000d1e150606c3c007000100a15060cc00ae7000115a050a830660070002006050aeb8360070001006050a8335a007000100605350543600700013582b0a8303600700011180302eac360070025ca40302854181a70001160030a8306a0070001006270606c6a0070000f54150606f520070001006050a83c003970013408030285436007
  | 7, 4, 4 => 0xc0a220a878ee007001540803028541e0070002007b402854360070002008034d8142a007006cf640302854181b70001006050a833620070001006050a832cc007000b00a150606f6000700011280305054900070025c06050610c3c007000100605b2030360070025c0803d78541800700010062f0a86c900070001016150606c6a007002d008030a8306a0070001006021103000397
  | 7, 4, 5 => 0x15408030108818007000100605dc03036007000100a158406c6600700134480401816481b70000c2a0c690d43c007000100a150606f6fb670001007b50505418007
  | 8, 0, 0 => 0x1006050a833781b00400006050a83036350f00200004018142a0c0deec010000200c0b4d0a830360080000008030a86c90350038000004018142a8a0d801c00080200c0a220a83001000022c0062c028541800800010062c028882a0c004000aa0302854181b0f00200004018142a0c0dee8010000200c0a15dc8303600800000080328854181b0038012e04018142a0c001ae00004018142a0c0dda0010004b81238030285418008
  | 8, 0, 1 => 0x16604018142a0c0038000803160142a1b24002000000200d08050a86c00e00026f806050a8303600800000080302854368d0038009a04018142a0c0d80200004018142a0c0de640100000011180302854360070000cc8050a830361e00400008dc018142a1b00142000b40225006050a83001000000900803028882a0c70001007bd02854181b0040000879018149e0c0d802000080200c58050a86c01000020142a0c0d8cdfa008
  | 8, 0, 2 => 0x100bc10a830363300400008947e00c0a150600200004018142a0c0dedc010000401006150606c6a0080001006050a83036004040012e04018142a0c19802000003801006050a86c00e000200c58150606c6a00800010063a028882a0c004000080302854181b00702000001202008030285436e000200c0a150606f7e008005092e04018142a0c00400048520200c0a150606e0002d018b00a150606c010000001006050a83218007
  | 8, 0, 3 => 0x1344804018142a1b004000000401814441507801c00550200c74150606c010003901006050a830360080070c080302854181b00400000240200c2a0c0d8d5c0004018142a8a0606c010000200c0a220a830006b8007081004018142a1b004000091c0181444150600200004018e82a0c0d8007300004010063a02854360080001006050a830364e00400000240200c0a150d921c00970200c0a1506078010006e00c0a150606c3c008
  | 8, 0, 4 => 0x1006050a830368d0040000803b6814441506002001940200c0a150606c01000168100a150606c66008000000004018142a0f003000088c018142a0c0d80200004908142a0c0d8cc010000200c74150606c6a0080001006050af10181b0040012e0401814a81506002000080200c0a150d800d700012013640302854181b800020091c018142a1b0040012e04018142a0c002ba00004018e80a150d920010001681006050606c86008
  | 8, 0, 5 => 0x1238030a83036350040012e04018156c150600200000168b00a150606c00e002a8101c050a83036008000012e0401814184300380048080200c0a150606e00004018142a1b24000d7000d981006050a830360080001006055b054be1b004000000401a3c2a0c0d801c0097021e406050a830010001681128030285418008000900803160142a0c0dc0000803420142a0c0d802000080200c0a150d80085000a0890080302854181b8
  | 8, 0, 6 => 0x10062902854181b0040000803028882a0c0f002000240200c0a0c0d90c010000200c0a150606f8e0080001006050a83037c600400008940181634150600200004018144415060cc010004b81006051585418008000012e040285418330038012e04018080a15060020000402c682a0c0d8cc0100012010074002854181b8007152e04018142a0c00400008030a8303635001ae000044a00c0a0a0a83001000000100615063486a007
  | 8, 0, 7 => 0x2cc4804018142a0c0040005a043c8142a0c0d80200004018380a150606c0100012010063a02854181b80001006050a8303600e54000480402854181b198020002d0200c0a150d800a10000401006050a86c660080025c08030285418000d40012e04018142a0c5380200004e480c0a150606c010000200c042b0a830360080001006050a8303600e4400284080200c0a150d802000045f25006050a83001000018142a0c0d879ea008
  | 8, 0, 8 => 0x10066302854181b004002840401854181b1a80200004018144e150606c01000ae020080302854360080001006050a86c903300400000000200c1415060018000401af00a150606c01000c681006050a830360080001006050af34181b0040028404018142a1b24002000040181798150606c010000200c0a150606e52008000900894018142a0c0040039604018142a0c0d802000044a00c0a1506324010000401006050a86c3c008
  | 8, 0, 9 => 0x200803029502a1b0040012e042280c0a1506002000000200c0a15060015ce000001006ad028541800700010f203028882a0c00400008030a83036350f0020002d018142a0c0d878010000200c2a0c0d8d466008005dc080302854181b00400000970200c0a1500141c00240200c0a150606cd70000200c0a150d9203c0080001006050a83037b000400048048e00c0a150606e000000200c0a150628c00e000200c0a541105418008
  | 8, 0, 10 => 0x100605158882a0c0040000845018ac2a0c0d802000004b80c0a150607800e00000100a220a8306600700148080302830364300400006058d054181b0f00200008021e406050a86c010000200c74050a9fc360080015408032a054181b0040004804018142a1b001420000402857a20c0d8cc010000200c0bd00a830360080025c080302855640c0040039e04018142a0c0d802001ce0200c0a150606c0100050d0808030285418008
  | 8, 0, 11 => 0x200803028ac2a1b0040000004018e82a0c0d8e5c00043c80c0a150d920010000002008050a86c660070001006020a83036001cc0001004018080a150d802000554b81006050a83001000290100a150606c6600800020080302ad82a1b0040000803440142a0c0d80200004018142a0c0d8021d0000200816050a83036008000100605e9054181b0040000803029502a1b24002000000401006050d90c00e004b81006050a83000398
  | 8, 0, 12 => 0x90080302854181b19c000087901854181b1a80200024018142a0c0d878010000200c0a150606fa60080001006050a83036fd00400008030a8303635dd802000000401128030285400e00000101c050a830360070000008030286c90430038000004018142a1b0011dc00046e00c04050606c0100012508080302854181b8001480894018142a0c004000082c02854181b001ae0000401814441506000350000200c0a270606c001a8
  | 8, 0, 13 => 0x8030285418a70038000803028ac2a1b24002000080200c0a150d80035000000100a150d920660070001006020285436480040000803028568c0c0d802000240200c0a150606c3d000001344804018142a1b700440080302854181b0040018604018142a0c0d802000000200c181b218d400e004b81006050a8306a00800154080315854181b004000aa04018082a0c0d8020000401f500a150606c010000200c0ab60a86c90008
  | 8, 0, 14 => 0x100605e0854181b0040000803011902a0c0d80200004018b00a0c0d90c010000275806050a83036008000100a150606c672000400008030285436480006a00004018142a0c0df54010000001128030a8306a007000000803028882a00283800080302854181bb50020000302854181b0f002cf0004b810066402854180080000008150606c6a33003800080301054181b1a802000000225006050a92000e000200d6c150606c6a008
  | 8, 0, 15 => 0x10061d02854181b004000082c02854181b1980200803160080a150606c01200000108a2b0a830360070025c08dc018142a0c0040000803028882ab2060020000401d540a150606c0100002230062c0285436008000900803029502a0c0dc000100401814181b21802001540200c0a150606c010000200c2a0c0d8d4001a80001006050a83037d7004000080302854181b7a802000520200c0a150d800a10000211406051105418008
  | 8, 1, 0 => 0x90080302ad82a0c0dc000aa040181444150600200052018142a0c0d878010000401006050aac8360080001006050a8303600ec400010044a00c0a1506002000001201006050606c86e000257d28030285418008000900879018142a0c0dc000100402854181b19802000044a00c58050a830010000001006670a8303600700020080302854368d0040000803028882a0c000e6000080211406050a86c010000000c0a220a8303c007
  | 8, 1, 1 => 0x108a030a830363500400000240225006050a831c0004018e80a0c0d90c01000002cc4804018142a0c70001007b402854181b00400048040181456150606e0000401c840a150606c010000009008050a83036337000900803010142a0c0dc0009a240200c0a150606e000042280c0a150d920010000401006050a86c003980000008030a86c6a002838000008018142a1b0f001c0004018142a0cd706c010000200c0a150606f34008
  | 8, 1, 2 => 0x2008030285436350040000803160142a1b001420000001854181b1a87800e000200cc80511054180080001074050a83036330040004804018142a0c0d86a00004018142a1b0f1dc010000200c2ab20606c6a0080001006050a86c90001cc00168970200c0a150600200000018142a1b2407800e000225806050a830360080000f54050a830361e004000aa080200c0a150d80200004018144415060d4010000200c0bd90a83036008
  | 8, 1, 3 => 0x13b60302854181b004000091c02854181b19802000080200cc8050a86c010000015406540a8303600700010060b02854181b004000aa0401854181b1a802001c31201006050a83037000c68200803028543600800090080302dd82a0c0dc0000803028303643001ae00004019440a150606c010000200c0aab110541800800013b40302854181b004000aa04018142a1b24002000048e00c0a0c0d90c0100002250063a0285418008
  | 8, 1, 4 => 0x900845018142a0c0dc000080302857ba0c0d80200008018142a0c0d878010000200c2a0c0d8d401ca800013b80302854181b004000f203360142a0c0d80200004018142a0c0de5801000018b00a150606c3c00800011280302854180035c00000240200c0a150d941c00041601456150606c01000024712803028541800800000081d02854181b0038000004018142a0c00105c0004018142a1b240d401000020142a0c0d8cc006b8
  | 8, 1, 5 => 0x100a150606c6600db40004804018142a0c0d8e6000001200c0a150606c3ce000200fbe050a83036008002852e04018142a0c004000080302854181b0059e00052018142a0c0d80035000000100629028303600700090080302855640c0dc0012e0401814601506002000000200c0a150625400e00d9890080302854181b800010063a028543600284003bc04018142a0c0d80200004019902a0c0d8d40100004011b8030285436008
  | 8, 1, 6 => 0x13c20302854181b004000087902854181b001ae001420225006050a83001000018e80a150606c3c00800011b8030a83036350040000803028543600359420000401814181b218780100012154080302854181b80050808050a8303633004000100401a200a150d8020002d4b81006050a830010000200c0a150606c01e0800148080302854181b0d4000080302830364319802000046e00c0a150d920010008325c08030285418008
  | 8, 1, 7 => 0x3f808050a830363300400220080200c0a150d802000970200c0b1a0a830010000225006050a8303c00800000080b02854181b00380000b40200c0a1506001c000302f882a0c0d878010001201006050a83036358000100a150606c661e00400000040198c0a0c0d801c00044a00c0a15060cc0100000011600302854180070000008030289c181b003800083802854181b0006a00004018142bd10606c010000247006640285436008
  | 8, 1, 8 => 0x80301014440c0038000803d50142a0c0d80200003160142a0c0d80035000bb890080302854181b800010066c02854181b0040012e04019700a1506002000040181504150606c010000200c0a540606c86008000900803320142a0c0dc00000044a00c141506001c0004018142a0c0db8001000018142a0c0d878006b800000080317854181b003802380302854181b0f00200004018142a0c0d803c7000b4a5c08030285418008
  | 8, 1, 9 => 0x8050606c8633003800080302854361e00142000043c8142a0c0d8cc01000508100605110541800800013c80302854181b004000080328854181b0006a000240237006050a830370000200c0a150d8cc00508000112803029502a0c004000000401a6c0a1506001c00f6018142a0c0d87801000a101006050a86c00508000100a540a830363300400009ac018142a0c0d802000043c80c0a0c0d90c010001225c08030285418008
  | 8, 1, 10 => 0x1004050a830363300400000a10200c0a1506001c00b41681006050a830010000225006055b054180080050806050a830361e004000000401814601506001c0004018142a8a0d800350001681006051105418008000100ab60a830363300400000044a00c0a0c21801c0004d900c0a150606c010000200c2a0c0d8d7aa0080000006050a86c3c7700380008be6e00c0a1506002000044a1e406050a830010000200c0a2b0606c86008
  | 8, 1, 11 => 0x100a150606f6e330040000803029502a1b00142000000200d3c050a86c00e00f281006050a83036008000b41004018142a1b00400006050a830361ed4802000044a00c0a2b0a8300100000020080302848360070000008940285418330038000894018080a1506002000043c80c0a150606cd70000200c0a0c0d90c001a800504080302854181b00400006050a83036330f00200004018142a0c51800d70000201456150606c66008
  | 8, 1, 12 => 0xc0a150606ed01e0040012e520200c0a1506002000043c80c0a150d800a10001681006050a86c900080001007e702854181b0040000004018142a1b00109c00043c80c0a150c86c010000225006050a830001a8000000803028282a0c00380008be018144415060020000401d000a150606c010000200c0a1506430001a80001006050a83036005ac010060515854181b0006a4000402854181b19800350000279806050a83036008
  | 8, 1, 13 => 0x8050a86c66002838000803010142a1b00142000042280c0a0c0d90c01000c601006050a830360080000c0a540a830361e00400000045f00c0a1506001c0004018080a150c06c010000200fd0050a83036008000900803028882a0c0040000838018142a0c0d80200004018156c150d800a10001681006150606c6a0080000c0a15dc830361e00400000084b81006050a801c00000200c0a1b21800a0e000401006058d05436008
  | 8, 1, 14 => 0x12e0401854183500380008038d054181b1a8020000001814181b2187800e00021140a150606c66008000901004018142a1b0040000004018142a0c64801c000401815640c0d90c010003c80c0a150606c3c00800708080302854181b0040000052018142a0c0d869c00043c81456150606c010000001128030285400507000012e04018142a48003800a4040e8142a0c0d802000040181456150d800a1000021e4068f0a83036008
  | 8, 1, 15 => 0xc0a2b0a830361e004000aa0401814181b218020000401a780a150606c01000000142a0c0d8cc3c0070000c04050a830361e0040000004018142a0c69001c000402855640c0d8cc010000401006050903036008000115494018142a0c00400008030285436000d1420000302ad82a0c0d87801000022a528030285418008000108a94018142a0c0040000004018142a0c00339c000401817c4150606c010000200c0a0c0d90c00398
  | 8, 2, 0 => 0x13d40302854181b00400008030283036431a802000970200c58050a830010000200c0a150606c01e98000905a04018142a0c0dc000a404018145c0c0d80200055020142a0c0d8cc010000200c0a150606c004280009008030a8303635004000100401814c2150d802000044a00c0a1506000730000025006050a8303c00700090080302854364800400008050a8303633000e6000044a00c0a15590300100000010f2050a830366b7
  | 8, 2, 1 => 0x1006050a8303600db40000894018142a0c1a802000048e00cce150606c01000000200803028882a007000108a03028543600284000080332014181b21802000520200c0a220a83001000020142a0c0d8d46600800000066c02854181b00380008038d8142a0c0d802000000200c0a340a83000e000425c08030285418008000100605f5854181b004000aa044a00c0a1506002000047b00c0a150606c01000018142a0c0d878001a8
  | 8, 2, 2 => 0x9a04018142a1b0038008a0302854181b0f00200004f680c0a150606c010000225006050a8300041800148080302854381b004000000401814441524001c00044a00cc8050a830010000200c0a150d80072508007b0080302854181b00400010520200c0a150d80200000018142a1b0f000a0e0029010062f0a8303600800010c8050a830363300400000244b81006050a831c00240200c0b1a0a830370000001070050a83036007
  | 8, 2, 3 => 0x508080301014181b0040000803028543635001420000302854181b0f000730002901006150606c6a00800011b894018142a0c004002b804018142a0c0d802000048e00c0a5e0606c01000a101006055b030360080000c0a1559030361e00400008dc02854181b19802000fe0200c0a150606c010002901006050a86c900080015408030285436002840000004018882a0c1a801c002d020b00a150606c010004b810063a0285418008
  | 8, 2, 4 => 0x2008030a86c6a007
  | 9, 0, 0 => 0x200c0a150606c6a0082a81006050a830360080200c0a150606c003980000c0a150606c3c0070200c0a1559030360080211406050a830360080001006050a86c005070200c0a150606c001a800011280302854180070200c0a2b0a83036008000100a150606c660070200c04050a830360080200c0ab60a830360080001006050606c86007021e406050a830360080200c0a540a83036008
  | 9, 0, 1 => 0x247006050a830360080200c74050a8303600800090080302854181b70401006050a830360080200c58050a830360080001006150606c6a0070001006050a86c9000700020080302854360072901006050a8303600800010060511054180071201006050a830360080025c080302854180070200c0b1a0a830360081681006050a830360080237006050a830360080200cc8050a83036008
  | 9, 0, 2 => 0x200c0a150606c3c0080200c0a150606c66008a101006050a830360080200c0a150606c006b8
  | 10, 0, 0 => 0x1006050a83036007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xe038000003ff33fc3ffffcf80000000000001ff99fe1e1e1e7c0003fff800000ffff000ffff03800000000007fffffffff8000000ffff0000003ffc0000003fffff07e007ffff00001fffffe1ffffffc0e00000070e00f0c0f08fffff3fffffffffff80000000000000000
  | 0, 1 => 0x38000001c3803c303c23c303cf80000000001ffe0000001fffe003f003f0e780000ffccff0ffffffe07e007803e7e07878786787879ffc0000000000000000003fffff00000701c0000019998001fffe0500000000000000f0c0f00f0f0f3e07e007803e7ffffffffff87879f
  | 0, 2 => 0x38000001c3f03c3c3c33c303cf80007e1c000001ff98001fffe073f003f00780000ff00ff0ff00ff600000000000007878780786079f03f000001c3fff333332bc3c3cb00000000000001fe01fe1e001e6ff003f0e780000ffffff0ffccffe00000000000007fffff8786079f
  | 0, 3 => 0xffff1fc7fffffccccfffc0003f5ffffffffffe0000000001ffffffffffc000000fff0000000000000007e007803e7e078787860000000e38ce0399cb8e3333332b33332b00000000000000000000000000000fc00f007cfc00000000f0f0f0000000780000007878780787879f
  | 0, 4 => 0xfc00fc01e00003fc03fc3fc03fd81c000000e1c01e181e11e181e7c0fc00f007c0000000000000000000000000007ffffffffffffffff0000e038000003fffc003fffc0e7fc67e1cfe5c71ff99ff5ff99ffc00000f0000000f0f0f00fffff3e07fe078c3ffff80198078000000
  | 0, 5 => 0xfffe000003fffc0000000007e007e00f00001fe01fe00000003fffc000000fffffffffffffffc000000000007ff80000000000000000000000000000000003fffc007fc67e1c001c71ff98001ff99ff3f003f00780000ffffff0ff00ff607000000387007878784786079f
  | 0, 6 => 0xe0380000033330003fffc0a01f800000e1f81e181e11e1e1e7ffffc0007fffff0000fff0000fc60001f870000007fe60007fe601c0000ffffffc003ffffffc00000fffff8000ffe001fffe0000001f8f8e30000000fff0000000ffffc800001c070000007fff8006666014
  | 0, 7 => 0xfc00fc39e00003fffffc3ffffff81c000000e00000000001e181e7c0003f0e000ffffffffffffcc038070000003871c7fe67fd7fe67ff03f000001c3fffff33febc3c3cfffffffffffe001fffe001fffe0700003fff80000000000000000001fffe0000007ff80000007ffffe0
  | 0, 8 => 0xfc0ffc3fe0c00000000000000007fff8000000001ffffffe000007ffffffff800fffffff000ffffff9fffff873f90000000000000000003ff03fe1ffffc03fc03c03fc0201f801e00f800000000000000003ffff80e6720000000000000000007e007803e7fffe7e7e7787879f
  | 0, 9 => 0xfc00fc01e000000000003fc03f001ff80000ffffe000001e00000000fc00f007cffffffffffffffffe07000000387ffffffffff86079ffc7fffffe3c00000000003cfc3000007fff000001fffe001e1e00700e00000070e38ffccffaf0c0f3ff81ff87fc181f87878798787860
  | 0, 10 => 0xe038000003333000333300a01ff81e30ffffe000001e00660000003fff800ffffffffffffff03800000000000007fff80000000000000e038003fffffffffffffc0a7fffffffffffffffffffe00000000003fff800000ffff000ffff03807e007803e00000000000000000
  | 0, 11 => 0x3f003c01f0003c003c03c003cdfe000000000001e001e01fe01feffe30000000e380000000fffffc1c7180000007ff800000066666400000e038000003fffc003fffc0a7fffffffffffffffffffe00000000000000000fffcccccca000000007000000387ffffffffffffffff
  | 0, 12 => 0x3c0000003c3c0003fffc0e7fff8000000001ffffffffffff83f003800600000fc00fc0ff00ff607e1fffc3e7e07ffff867ffff9ffc00fc01e00003fc03fc3fffffd81c000000e00000000000000000000000f0000000ffff000f0f003807e1fffc3e00000000000000000
  | 0, 13 => 0xffffe0399c8000000000000000001c000000e1c01e181e11e1e1e7c0003fffffffff0000000000003e00000000007ff80000000000000ffff0000000000000000000000001f801e00f8001fffe001e1e00700fc00f007c000c0c0000f0f002807e007803e7ff80000000000000
  | 0, 14 => 0x3f003c01f00000000003c3c3cf8000701c0000019998001fffe050000380e000000cccc000ffff029c719c070007ffffff8006666654038000001c3fffc303c23c303cf80000000001fffffffffffffe0000fc00f007cfff0000000f0f0f0007e007803e7fffffffff8000000
  | 0, 15 => 0x3f003c01f0003c3c0003c3c00e00000000000000000000000000000003fff800fff0000fff0000fc607000000387007ffff84786079f000000000000000000003fffc0000000000001ffe00000000000003fffffffffffff0000000fffffc007000000387e07878786787879f
  | 1, 0 => 0xffff03c01f00000000000000000000000000000000000001ffffffc00000f0000000ffff000ffff03807e007803e7e078787867ffff9f038000001c3803c303c23c303cffe007ffff00001fe01fe1fe01fec0fc38fe07cfc0fcfcf0cfffff3ffffe00000000000000000000000
  | 1, 1 => 0xfffe0000000000003fffc007e007e00f000019801981fe01fcbf03ff0ff8300000000000f0f0c007e007803e7fff878786787879f000003c0000003fffffc3c3c3cf81f801e00f9f81e1e1e19e1e1e7c00000007ff0000000fffffff00607e00000007ff80000007878780
  | 1, 2 => 0xe38ce0399cbffffffffff33332b00000000001fffe1e1e18000000001cc0f180d1c700330050033001ffffc073397ffe6666657fffff6ffff0000003ffc0000003c3c3c001c000000e0000000000000000000fc00f007cfc0c0c0c08f0f0f2c0001fffffffff80000007ffffe0
  | 1, 3 => 0x3fffffffffc00000f81f801e00f9f81ffffe19e1e1e7ffffff0e7f2e38ccccccacccccadff1ff87ff9f1c666666567e7e76e38ce0399cb8e3ffff32b33332b01ff81ff0ffffe01fe01e00000100fc00f007cfffffffffffffff3e07e007803e7ffffffffffffffff
  | 1, 4 => 0x1c731fc66340000000000ccccd4fffff01cce5fff9999995fffffd80fc00f007cfffffffffff0f0f3fff19f873f971c7fe67fd7ffffffffffe0399cb8e3333332b33332b71c6701cce5fffff99ff5999995bfe33f0e7f2ffffffffffffccfffff19f873f971c7fe67fd7fe67ff
  | 1, 5 => 0x1c731fc6637fffffffffffffffff1c6701cce4000000000000000038e3380e672e38ccccccaffffcadfffe3f8cc6fff80000007ffffe9fffffffffff8e3ff33febff33ffffffffffce5fffffff995ffffffbfffffffffffffccccccafffffec07e007803e7e078787867ffffff
  | 1, 6 => 0x3f003c01f000000000000000007fffffffffe001fe01fe1fe01feff003f0078000000000000000001ffffc073397fffffffffffffff6e38ce0399cbffffffffffffffffffffffffffff81e1e1e19e1e1e7fffff80e672fffffffccafffffedc719c073397ffe6666656666656
  | 1, 7 => 0x3f00000003ffc0000003ffffc07ffffe1cfe5fffff99ff5ffffffc01cc0f180d00000000000000001fffffffffffff80000000000000fc0ffc3fe0c003fc03fc3fc3ffd81f801e00f9fffe1e1e19ffffe7c0ffc0ff87ffff00ff00f0000001f81ff87fc18007f807f87f807fb
  | 1, 8 => 0xffffffffffc003ffffffc0003fffe007e00f00001fe01fe198019480003fff800000cccc000ffff029fffe0003fffff80000007ffffe3fffffffffffffffffffffffffff80007fff31a001fffe66bfffe077ffff80e7ffe38ccccccacccccadc719c0733971c7fffe656666656
  | 1, 9 => 0xffff0001fffffc0000003fffff07fc67e1cfe4000000000000000038e3380e67200000000000000001ffffc0733971c66666657fffe56ffffe0399cb8e3333332bff33fb7fff8000ce5ffe00019940001f8800007f198d0003333335000001200000000007ffffff8000000000
  | 1, 10 => 0xfc0ffc3fe0c000000000000000001f8701c0e1f819999811ffffe580003f0e7f2000ffccffa000003fff19f873f971c7fffffd7fe67ff0000fffe000003ffffffc00000e7ffff01cffffff9999fff9999fdf8ff380e672ff8ccccccafffffadc719c073397fffffffffe666656
  | 1, 11 => 0xfc0ffc3fe0c0003c003c03c00307fc67e1cfe5ffffffffffffffffc000380e000fffccccccaffff029fffff803c07ffff807f87fffffb0000e3f8000003f3f0003fffc0e01ff81ff0ffffe000000001fe0000003f00000000ff00ff0ff00f37fffe00000000000000007ffffe0
  | 1, 12 => 0xfc00fc01e00003fc03fc3c003cdf1c6701cce5fff9999fff999995bffffffffff000ffffffffffffffffffc073397fffffffffe666656ff8cfc39fcb8e3333332b33332b7ffff01cce5fff99999959999fd80fc00f007cffff0f0f0cffffffe00000000007ff80007ff80007e3
  | 1, 13 => 0xe38ce0399c8003fc03fc330032901ff81e00f9ffe01e001801fe0138ff380e672fffccccccafcfcfac00003f8cc68e3999999a99999a9ff8cfc39fc8000000000000000001f801e00f80000000001fffe0000fc00f007cfc0ffffffff0f0f3ff81ff87fc181f87878798000060
  | 1, 14 => 0x3f003c01f3fffc3c3c33c3c3cffffffffffffffe0000001ffffffffffc0000000000000000fffffc1c719c073397ffe6667ffe6667f703ff03fe1ffffc03fc03c03fc0200007fff0000000000001fffe073ffff80e672fffffffffffffffffffffffffff80000000007ffffe0
  | 1, 15 => 0xffffffc003ffffffc00000f80007fffffffffffffffe000007c0000000000000fffffff000000000000000007ffe6666650000000ffffe039ffc00000000000000007e000000001ffe0000001fffff838e3380e672fffffffccacccccac07e007803e7fffff87fe787879f
  | 2, 0 => 0xffff0000003ffc0000003fc03f071c67fffce5ffffffffffffff97bffff80e672ffffffffff0000001fffe0003fffff80007ff80007e3e38ce0399cbfffffffffffffffff1c6701cce5c71ff99ff5999995b8003800600000ff00ff0fc00fb638e63f8cc68e3999999a99999a9
  | 2, 1 => 0x3f003c01f3fffc3c3fffc3c3cf80007fff000000000000000000000000000000fff0000000fffffc1c719c0733971c66666656666656fff00000003f000000003fffff07fff8000001ffe0000001fffff83fe33f0e7f2000ff00ff0ff00ff607e007803e7e07fffffff87879f
  | 2, 2 => 0x1fc663400000000000000048000701c000001fffe001fffe0738e3380e672ff8fffffcecccccadffffc073397fc66666657e7e7d60000e0399c8003ffffffc00000b71c6701cce5fff9999995999995b8e3380e672fffccccccafffffedfffe07803e7ffffffffffffffff
  | 2, 3 => 0x3f003c01f0003c3c0003c3c3cf81f801e00f9f800000001e1e1e7ff003f00780000ffffff0ffffffffffe07803e7fff8787867ffffff03f00000003f000000003ffffc07ff87fe0ff9f81ffe1ff9ffe1ffc0fc00f007c000000000000000000001ffffff8007ffffff800001f
  | 2, 4 => 0xfffffc39fcbfffffffffffffffffe000000000001fe01fe1fe01feffffc000000fff0000000ffff00000000000000007f807f87f807fb03f003c01f3fffc3c3fffc3c3ffffff8000001ffe000000199999000003ffffff000fffffffffff03e0001fffc000007fff800000001c
  | 2, 5 => 0xff8cfc39fcbfffffffffc00000000007fff000001fffffe1fffe0738e3380e7ffe38ccccfffcccccaff81ff87fc1ffffffffff8000000e38ce0399cb8e3fffffff33332ffe007e00f00001fe01fe1fe01fec00000000000000000000ffffffe07e007803e0000000000787879f
  | 2, 6 => 0xfc0ffc3fe0c0003c3c3cc3c3c3071c6701cce5c71ffffff5999995bf03ff0ff8303f00000000f0f0c1ffffc070007ffffff8007fffff403f003c01f0003fffc00000000071c6701cce5f81e1e1e1981818580fc00f007cfc0fffff0cf0f0f3ffffff873f971c7fe67fd7fe67ff
  | 2, 7 => 0xff8ce0399cbfff333332bff33fb00000fe331bfffffffffffffffffffff80e672fffccccccacccccadc719c073390007fff8006666014ff8cfc39fc80000000003ff33fffe07fe1ff060001e1e0001e1e0000003ffff80000ffffff0000003ff81ff87fc181f80000798787860
  | 2, 8 => 0xe3ffe0399fffff333333f33332b00000000000001fe01fe000000000fc00f007cfff00ff00f00f000807e007803e7fffffff86787879fffffe0399cbffc0000003fffff07e007e00f01fffffffffffe01feffffc000000ffffffffffffffffe00000000007ff80000007ffffe0
  | 2, 9 => 0x1fc663400000000000000007e00701cc000019999981fffffd80000000000000ffff00000000000701c070387e07ffff8666666160000fffe000003ffffffffffc0e7fc6701cce5c719999995fffffdbf003f007800000000000ff00ff607e007803e7e07ff87fe787879f
  | 2, 10 => 0xfc00ffffe00000000000000000071c6701cce5ffffffffffffff9580000000000000ffffff000000000001fffc007fffffffff8000000ffffe0399c80033330003fffc0a00007fffffe001ffffffffffffff8e3380e672ff8fcfcfcecccccadfffe0000007ff80000007ffffff
  | 2, 11 => 0xffffe3f99fbffff3f3f3bfffffff1c600000e1fffe1e1e1999999580000000000fffff00ff00000001fffffffffffffffffffff87879fe38ce0399cbfff333332bffff2b7ffff01cce5c719999995fffffdbf03ff0ff83ffffffffffffffffe07e007803e00000000000000000
  | 2, 12 => 0xffffffffffc000000000000000071c6701cce5c71fffffff999995800000f180d00000330050000001f801f803c00007ffffffff807fbffff00001ffffc000003ffffff071c6701cce5ffff9f9f9d999995871cc7f198d0000000000000000007fe07fc3ffff8000007807f804
  | 2, 13 => 0xe38ce0399cb8e3ffff32bffff2f7ffff01cce5fff99999940000003fe33fffff2e38ffffffaffffffff81ff87fc180000000007ffffff03f003c01f3f03ffffc33ffffcf80000000ffe0000001ffe000000fffffffffffffffffffffcccccadffffffffff80000000007ffffff
  | 2, 14 => 0xfffe003ffffffffffffffff80000000000001fffe001fffe073800380e600000ffffff0cccccac0001fffc000007ffffffffff81f03f003c01f0003c3c3c3000000f81f801e00f9f81ffffff9e1e1e7fffff80e6720000000000fffffec07e007803e7fff87ff87f87ff9f
  | 2, 15 => 0xffffe0c003fffc3cffffc0e7ffff01cce5f818181811e1e1e580fc00f007c000ff00ff0f000f37c719c0733971fe7e7e7de7e7e760000fffe000003fffc003ffffff80000fe331bfffffffffe0000027ffff80e672000cc00cc0ff00fe400000000007fff8787860000000
  | 3, 0 => 0xfffffc39fcbffc0000003fffff001f801e00f800000000000000003f003f00780000ff00ff0fffffffc719c073397ff80000006666640fffffc39fc8003fc03fc3fc03fd80000000000001fffffe000000038e3380e672e38ccccccacccccac38e63f8cc6800199999a99999a9
  | 3, 1 => 0xfffffc38003fffff30003fffffe7ffff01cce5c71999999599999580fc3fff87cfffffffffffffff3e0001fffffffffffffffffffffff007303c6034000000000000cc007fff8000fffffe00000000001f8000000f007c000f0f0f0cf000f3fff1fc073f9f1fe66667de666676
  | 3, 2 => 0x3ffffffffffffffffffc00000fffff8000ffe00000000000001f8ffffc00007cfff0000f0c0000fc7fffe0000007fffffffff8000000e38ce0399cb8e3333332bfffffffe007e00f00001ffffffffe01ffff03ff0ff8303f0f0f0f30000001f8e7ff8fc68007f807f87f99ffb
  | 3, 3 => 0xff8ffc3ffcf8e3333332b33332b7fff8000fffffe0001ffe00000000000000000000ff00ff00000001fffff873f900000000000000000fc0ffc3fe0c0fc3c3c3cc3c3c307fffffffffe001fffffffffffffc0000000000000fffffff000003fc719c073397ffe67fe67e67fe56
  | 3, 4 => 0x3f003c01f0003c003c03c3c3cffe007e00f00001fffffe1fe01fec0fc00f007cfc0f0f0f0cf0f0f3e0001fffc000007fff8007fff81c03ff03c01fffffc3c3c3fc3c3cfffc67e1cfe5fffff99ff5ff99ffff003f0ff800000f0f0f00f0f0c00001ffffff8007ffffff8000000
  | 3, 5 => 0xfffe000003fffc00333300a00000000001f81e1e1e180000003ffff80e7ffe38ccccccaccccfee0001fffc007ffffff8007fff81c00000000000003c003c03c003cdffffffffffe001fffe001ffffffc0003fff8000000000000ffff039f801ff8fc68007f99ffaff807fb
  | 3, 6 => 0xffffffffffc003ffffffc00000f80007fffffe00000000000000003ffffffffff000cccc000ffff02800000000007e07ffff86000000000000000003ffffffffffffffff80000000001fffffffffe00000038e33f0fff3e38cfcfcfbcccccac0001ffffff8000000000000001f
  | 3, 7 => 0x3ff03fe1fc000000000003fc027fffffff0f9fffffffe19fffffffffc3fffffcfc0ffffffcffffffffffe0000007e00000000787878000000000003ffc0003ffc00000000007e1ff060001e1e1e60000003fffffffffffc0f0f0f0cffffffff801f87fc18007f87ff9ff807fb
  | 3, 8 => 0x3fe1fc00003fc03c00000200000000001ffe01fe01e01fe0138ff38fe67efffffffffffcfcfbffffe07803e7e07878786787879ffc00fc01e03fffffffffffffffffff87fe0ff9ffffffffffffe1ffff003ffffff000fffffffff00ffe07e1fffc3e00000000000000000
  | 3, 9 => 0xffffffffffffffffffffffc03fdffffffffffffffffffffffffe073fffc0000000000000000ff00fc1fffe00000000000000007fff800fc00ffffe03ffffffffffffffffffff8000ffe00000000000000003fffc000000fffffff000fffffc1fffe07803e00000000000000000
  | 3, 10 => 0xfc0f0001e0c0fc00003cc0000307fffffe0ff9fffffe1ff9ffffffffffc000000fff00000000000fc1fffffffc000007fff8007fff81c000000000000fc3c3c3cc3c3c307fffffffffe0000000001fffe0000fc3fffffffc0ffffffff0f0f3fffffffffff8007fff8000000000
  | 3, 11 => 0xffffffffffff03ffffc33ffffcfffffffff001ffffffffffffffff00fc3fff87cfc0f0f0f0cf0f0f3ffffffffc007ff80000007ffffe000000000003ffffc03fc00000007fffffffffffffe1e1e19ffffffffffffffffffc0fff0ffcfff0ffffffffffc0000000000000000000
  | 3, 12 => 0xffffffffffc003fffffc3ffffff80000000001ffffffe0000000003fffffffffffffffffffffffffc1fffffffffffffff807f87fffffb0000000000000000000000000007fffffffffe001fe01fe1fffffffffffffff80fffffffff0ffffffff801ffffc000000000000000000
  | 3, 13 => 0x3fffffffffffffffff000ffffff9fffff803c07fffffffffffffffbfffffc01e00003fc03fc3fc03fdfe007e00f01ffffe01fe1fe01feffffff0078000000000000000001f8000000007ff80000007f807e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfdb5fdfbed1b6fff77fc3ffffffdad85af4f68db7ffbbfe1ebebffd2497fff820492ffff000ffff0392495244aa5ffffffffffaaaaae0ffff4912003ffd5555543fffff07edafffff68db7fffffe1ffffffdbed5b76af4ed2f5d5f08fffff3fffffffffffc925555557d55551f
  | 0, 1 => 0x279024c8bd3903c303c23c303cfedb7a489001ffeaaaaaa1fffeb83f6d7f7efb46dbffddff0ffffffe4fe04f917e7e07878786787879ffdb54912001b6d5555543fffff02492f4bd040925bbba001fffe05096c09722b46c0f0d0f00f0f0f3f6ff56fdbfffffffffffffafafff
  | 0, 2 => 0x27d026c8bf3f03c3c3c33c343cfa492fefd040925ffba001fffe073f243f20794249ff00ff0ff00ff64b204d915a3607878780786879fb7faa1699cbfff777776bd7d7fb5a485a40f28493fe01fe1ea01feff653fbf7b46dbffffff0ffddfff6b216ddbda36dffffff87aeafff
  | 0, 3 => 0xb6da1685f7edb4888bffc0003f5b6dab6ed5680000000001555547ffffd244800fff5555550fffffc04fe04f917e7e07878786787879fe38ce0799cb8e3333332b33332b49254912a97249555555e00000009fc09f22fcfc0f0f0f0cf0f0f3e4b604f915a3607878780787879f
  | 0, 4 => 0xfedafea5f7edb7feabffffc03fd93e813645f9e81e1c1e19e181e7fffffffffff924aaaaaafaaaaa3e000000000036daaaaaa82aaaae04925e97a08124b7774003fffc0a7fce7e7cfedcf3ff99ff5ff99ffdb6d5bf6ab46d2f5f5f00fffff3e0494040825c9200110078000000
  | 0, 5 => 0x4925fffe08124bfffc003fffc0e7e487e40f28493fe01fe1fe01fefffff6cdd4bfffffffffffffffc124940000007ffaaaaaa82aaaae0492549120012495554003fffc007fce7e7c041cf3ff98aa1ff99ff3f243fa97946dbffffff0ff55ff64f204d917a7607878784786879f
  | 0, 6 => 0x4925fb7e08124bfffc003fffc0a13f812e45e9f81e1a1e11e1e1e7edb680007dfb6d0000fff0000fc69209f9f0102087fe60007fe601c0000b6edffc002aaaaabc00000f92484912528925fffe000aaab40fefbd244800fff5555550ffffdc08209e4f8102497fff8006eee814
  | 0, 7 => 0xfd94fcf9ed1b6fff77fc3ff77ff92c812645680000000001410147f6d3bfbf56bffffffffffffdd5f84f2049917a72cfae27ac7ae27ffb7fab5e9fdbfffff77febd7d7fffffffffffffb6dffff55fffff47d2497fff820000aaaa000aaaa039ffffb66ea5fffffffffffffffe0
  | 0, 8 => 0xd80fd83740c090282828c2828007fffa48900124800000015555403fffffff820fffffff550ffffff9ffffffffffc925555557d55551f036f037e1af6d803fc03c03fc025bfd5bf6fff249555555f414147fffffa5ee72924888888aaaaaa2d6ff54fd37f7fffefefef7afafff
  | 0, 9 => 0xfc90fc81e50927fc03fc3fc03fd81250000097248000001e00000009fc09f22fcfdbf5f5f5cf5f5fff6fb56ddbfffffffffffffaeafff48254912000000000000028a8002492ffff040925fffe001fffe072de62d3a7f6e79ffccffaf5c4fffb01fb06e8181f87878798787860
  | 0, 10 => 0x4925e97a08124b7774003fffc0a01358081097248000001e00440036dbffffd6bffffffffffffff5f800012448002497fff8002aaa800db6ffb7f5affffffffffffffd7a7fffffffffffffffffffffffffff6dbffffd6bdb6ffffaafffff0384fe04f917e4805050506505051f
  | 0, 11 => 0x27f027c8bf2d03c283c33c283cffe483640528493ea01ea1fe01feffef5244800efb5555550fffffc1e79c8020007ffaaaaaa86eeeee04925fb7e08124bfffc003fffc0a36dab6ed568db6aaaaaa1ffffffe492a48954bffffffffff55555c04f2049917a76dfaeafac7aeafff
  | 0, 12 => 0x49256fda08124bd7d4003fffc0e36daed9ba96001555555f5555403f243b20694249fd00fd0ff00ff6dfebfffd7e7e97ffff867ffff9ffdb5fd93e51b6ffd57fc3fffffddbed5b76fff249555555f410147c0482dfb020492ffff000f5f5039ffffffffffc925555557d55551f
  | 0, 13 => 0xfffffb7fdee492aaaaabeaaaa8b13d812e45e9d81e1a1e11e1e1e7e49289322b4fff555555055555ff2495244aa5ffffffffffaaaaae0ffff49120024900000002aaaa805bfd5bf6fffb6dffff55febeb47c9fc09f22fcd80f0f0a0cf0f0a3f6ff44f917e7fffafafae7afafff
  | 0, 14 => 0x25b025c8ad0000000000282828fedb7fdbfad7b6dffff55ffffe0536dbfa5ec62db6dddd88affff029e79de4f8107ffffffaa86eeeef4b7da24c8bd3fffd757d63d757ffedb7ed9ba97fffffffffffffeb82dfeadfb7fffffffffffff5f5fff6ff56fdbfffffffffffffafafff
  | 0, 15 => 0x27f027c8bf3603c3c2833c3c28fedb7ed9ba97249555555f55540012497fff820249aaaa550aaaa5f84f216dd97a7697ffff847aeaf9fdb6fdb3752f6dbfffeabffffc006db7a489001ffeaaaaaa1fffeb83ffffffffffffffffffffffffffe4f2049917a7607868784786879f
  | 1, 0 => 0xffffffffffe492aaaaabeaaaa8fc9254912a97249555555e00000012497fff820492ffff000ffff038dfeadfb57e7e97afaf867ffff9fb7dab6edfffd93ebabebfc303cffedafffff68493ff55fe1ff55ffdbfd7bfeafcfd2fdfdf0cfffff3fffffb66ea5c925555557d555500
  | 1, 1 => 0x4925fffe08124bfffc003fffc0e7e487e40f28493fe01fe1fe01fed201520480000000000000a0a0016ff44f917e7fffafafae7afafffb5b0b7eded1b6ffffffc3d7d7ffdbfd5bf6ffffc9f5f5f5fe1e1e7d2495244fdf4925555aafffff0076ff40200007ffaaaaaa87afafe0
  | 1, 2 => 0xf3cef27ddefffffffffff77777b49250100091fffebebeb8aaaab80018c0c180918600330050033001ffffd2f7397ffeeeeeed7fffff6ffff4912003ffd5555543fffff013c812645e90014101411410147c9fc09f22fcfc0f0f0f0cf0f0f3e00016ddbffb6dfffffffaaaaaff
  | 1, 3 => 0x924a922552ffffffffffd55557013f85bf65f9fa5ffffe19ebebe7ffffff7eff6f3ceecceeaeeeeebfd71bd0f73971c66666656767656e38cf27d9cbaebffff32b77772b012501360d7248015401e0000013fffffffffffffffffffffffffff6ff56fdbfffffffffffffafafff
  | 1, 4 => 0xc310d822100000000000888884fffffdbfef7fffffffffffffffd89fc09f22fcfdbf5f5f5cf5f5fffff7bfbf7fb77dffeeffd7ffffffffffe97b9cbcf3333332bbbbbab79e7783cee5fffffbbff5bbbbbdbff7bfbf7ffffffffffffffddfffffbdfdfbfffbefff77ffffe67ff
  | 1, 5 => 0xc310d82211b6d5555541ddddf4f9e7793eef7249555555f111105baeb7a5ee72ebaddddccaffffcadfffe9b24427ffaaaaaa87ffffe9fffffffffffdf7ffbbfffffbbffffffffffce5fffffffbb5ffffffbffffffffffffffffffffffffffe4fe04f917e7e07878786787879f
  | 1, 6 => 0x25b025c8ad0000000000282828ffffffffffff6dbff55fffff55ffffb6bfa97df924aaaaaafaa00a37fffff6ffbdffffffffffffffff6e38ce0799cbbef777776b77777b7fffffffffffc9f5f5f5ff5f5e7fffffedfe72fffffffddafffffede79dc0f3397ffeeeeeed6eeeef6
  | 1, 7 => 0xffff4912003ffd5555543fffff07ffffefdfedfffffbbff5ffffffc018c0c180910400220050022001ffffffffffffffffffffffffffffc95fc93e50927fc03fc3fc2bfdffffb7ed5f9fffebebeb9ffffffc0dbc0df86bdb600ff00f00ff009f93ff96fcb936ff857f9ff857fb
  | 1, 8 => 0x2490b6edffc002aaaaabc00028ffe487e40f28493fe01fe1fe01fed2497fff820492ffff000ffff039fffe92254a7ffaaaaaa87ffffe36db56ddaad1b6d5555543ffffffa492ffff35a925fffe44bfffe077df7b81e7fff3ccccceefcccceafe79de4fbbdfdf7ffff77eeeee56
  | 1, 9 => 0xffff4913f7fffd5557ffffffff1ffce7e7cfed0415511555551147fcf3b81e672924888888a888882dffffd2f7397df6eeee657ffff56ffffe97b9cbdf7773376bffbbfb5b6d0000ca56da0001bb40001f8800005a118d000222222500000132495244aa5ffffffffffaaaaae0
  | 1, 10 => 0x48054812000000000000028280037faf4bd4e1fa5bbbba11ffffe580002d3a7f6000aa88aaa000003fff39fdfbfb77dffffffd7feefff0000b6ed5ac002aaaaabc00000e7bef703cfffefb9999fff9999fdfbff7a5ee72ffadddddcafffffadc719c0f33977deeeeeed6eeeef6
  | 1, 11 => 0xd80fd83740c0b43c283cc3c28307fce7e7cfeddf7ffbbff5ffbbfff6dbfa5ec62fffddddddaffff5e9fffffb27ca7ffffaaff87fffffb4925effa08124bf7f4003fffc0e01b781bf0d7b6c01fe01e01fe013f243f20794249ff00ff0ff00ff7fffe9224007ffaaaaaa87ffffe0
  | 1, 12 => 0xfc90fc81e50927fc03fc3fc03fdf9e7703cef7efb9999fff9999bd9b6d5b76ab40000000000aaaaa3ffffff6ffbdffffffffffffffff6ffdefefdfffcf3bbbbbbfbb33affbef703cce5efb9999bb59999fd89fc09f22fcfdbf5f5f5cf5f5ffe000000000012480002a800002e0
  | 1, 13 => 0xf3cef27ddeedb7feabfff76237b01b781ad0d1b6c01ea01801fe013dffb85e672fffddddddafdfdfec00002d08c6861999999a88888a9ffdefefdffe492aaaaabeaa228fb7fab7ed5f9b25ebeb419ffff47c9fc09f22fcfc0f0f0f0cf0f0f3f2015204a8181685050798000060
  | 1, 14 => 0xb7fab7edfffffffffffffd7d7ffffffb6ed569ffeaaaaaa1ffffffdb6d52448000000000000aaaaa01c719c0f33973ce6666ed66666f60125015a081248015400003fc022492b6ed040924aaaa001fffe073ffffa5ee72fffddddddafffffecdb6adbb55a0000000000555551f
  | 1, 15 => 0x24c8ad0000000000000000fc9255b76ffffffffffffeaaaabfc000248954b000aaaaaaf000000124950042217ffeeeeeed2aaaae0f7dee079ffe4922222abe22228bffffa489001ffeaaaaaa1fffff83cf3bc9f672fffffffddaddddded6ff56f93fe7fffffaffe7afafff
  | 2, 0 => 0xffff4912003ffd5555543fffff07df7ffffef7ffffffffffffffbfbffffedff7bfffffffffffffffec492000014a12480002a800007e3f3cef27ddefffffffffff77777b79e7793eef7efbffddfffbb99bdbd243d20794249ff00ff0fd00ff618621b0442061888888819999a9
  | 2, 1 => 0xb7fa27c9ffffb7c3c3fffc3c3ffedb7ffffad7249555555f555407124952448006db5555550ffff5c1e79de4fbbdf9e7777777e666656fff54912003f6d5555543fffff036daa489000db6aaaaaa1fffff83ff7bfbf7ffb6dffaafffff88ffe4fe16fdbfffe07d7d7d7f87879f
  | 2, 2 => 0x4802100000000000000004a082703c040925bbba001bbba0538f33c9f67affafffffcedddddadffffd2f7397fe6e6e6e57f7f7d60000b26ddec002aaaaabc00000b79e7793eef7ffffffffffbbbbbdb8e3381e672efbddddddadddddedfffffffffffffffffffffffffff
  | 2, 3 => 0x25b027c8ad1203c3c0003c3c28f93f812e4569f80a0a0a01e1e1e7ff243f207946dbff55ff0ff55ff7fffedfb57e7fffafafae7ffffff6ff54912003f495555403ffffc07ff87fe4ff9f93ffe1ff9ffe1ffedfe89f22fc924a0a0a0ca0a0a3f24956ddbffc925555557800001f
  | 2, 4 => 0xffffffffffffffffffffffffffffe487e40f28493fe01fe1fe01feffffd244800fff5555550fffffc0492049014a124fa807a87a807fb27f027c8bf3f27c3c3d73c3c3ffffffa489001ffeaaaaaa1fffff812497ffffff492ffffaafffff03e00016dd8100005555000000001c
  | 2, 5 => 0xffdefefdfffffffffffffff77ffedb7ffffad7fffffffffffffebf38e3381e7ffe38cccceefcccccafb49fb46ea5ffffffffffafafae0e38ce0799cb8e3333332b33332b7f6d7e40f296dbfe01fe1fe01fec0000000000000000000000000004fe04f917e4805050506505051f
  | 2, 6 => 0x4805d83740c000282828c28280079c6793eee5df7ffffff5bbbbbdb603f60dd0303f0f0f0f30f0f0c1fffff6fc107ffffffaa87fffff427f0b7ecbf364bfffe833d7d68ff9e7793eef7fc9f5f5f5fb1b1a5adfeadfb7ffff6fffffaff5f5f3ffffffbf7fb7beffe67fd7ff77ff
  | 2, 7 => 0xffdee8799cbfff777776bff77fb00000b4231adb6eeeeeeaaaaaba7ffffa5ee72fffddddddafffffede79de4fbbdedb7fffd57eeeec166d946cd8ad00000000002aa228fec07ec1ba0606c1e1e1461e1e0000002dbb7b4000aaaaaa0000003fb01e90268181680000798505060
  | 2, 8 => 0xe3cee0799efcf3333333f33332b49254912a976dbff55ffeaa00b800da80db06bdb600ff00f00f50096ff56fd97e7fffffffae7afaffffffffb7fdeffffffffffffffffb7f6d7f52fbffffffffffffeabfeffffd244800fff5555550fffffc0000000000036daaaaaa82aaaae0
  | 2, 9 => 0x16846340008888894000004fedaf4bdc60db7bbbbba1fffffda492a48954bdb6ffffaaf5555000c789e4f93c7e97ffff866eeee964925ffff5ad24bfffeabffffc0e7fdef4bdce5df7bbbbbb5fffffdbf241b202942495500550ff00ff76ff56fdbffff6fffd7fffaf87ff
  | 2, 10 => 0xffffffffffe492aaaaabeaaaa8ffdf7fdbfef7ffffffffffffffbda40024895006dbffffff055555c1b6dffffeb5ffffffffffffffafcffffe97b9cb6db777622bfffe8b00005b76ffe001555555e000007fcf3bc9f77bffcfefefefdcdcdadfffe9224007ffaaaaaa87ffffe0
  | 2, 11 => 0xffffeffbbfbffff7f7f7bfffffff9e7312c4f1fffebebeb9bbbbbda492a48954bffffffffff55555c1ffffffffffffffffffffffffffffbefe97b9cbfff777776bffff7b77def4bdce5c719999995ddddd5920152048006db55555505f5f5c04fe16fd97e4805555506505051f
  | 2, 12 => 0x6db56ddaad00000000002aaaa8ff1c6793eef7c71ddddddf9999958000008100900000220050000001f921fd4bef924ffd57ffff807fbffff491212fffd555557ffffff079e7713ccf5ffffbfbfbdbbbbbd830c43608840000000000222221206de02b435c9200000078055004
  | 2, 13 => 0xe38ce0799cbaeb777732b77772b7ffff4bdce5fffbbbbbb5fffffdbfef7fffff6efbffffffaffffffe900a9024000000000000050500027f027c8bf3f4bd7d7c33d7d7cf80000000fbe000000155e000000ffffffffffffffffffffffffffffffffffffffc925555557d55551f
  | 2, 14 => 0x4925fffe081b6ffffd543fffd7e00000000000924aaaa000aaaa003c613c9f7306dbffffff0dddddec924bfffc102497fff8007fff81c27f027c8bf2402828283282828fdbf85bf6ff9fb7ffffff9ebebffdb6d5a56a300000000000aaaaa2c4fe04f917e7e9787af86787af9f
  | 2, 15 => 0x4925ffff48d24bfffc28ffffc0e7ffff4bdce5fc9b1b1b15f5f5e5adfeadfb7ffb6dffaaffff5a0fffc719c0f33971de6e6e6d66e6e764925fffe08124bfffc003fffc0e49254b52b9ffffffffffeaaaaba7ffffa5ee72b6ddd88ddaffaafed2495244aa5ffffffffffaaaaae0
  | 3, 0 => 0xfffffdfbfdbfffff77febffffffb7fab7ed5f92014141419555547ff243f20794249ff00ff0ff00ff7e79de4fbbdffffffffffeeeeef6fffffdfbfdadb7fe23febfeabffc9254912a97fffffffffeaaaab83cf3b81e672f3cccccccacccccac18623f0cc680011111129111109
  | 3, 1 => 0xfffffdfa083fffff75543fffffe7ffffdbfef7e79ddddddfddddd5bffffffffffffffffffffffffffe00016ddbffb6dfffffffaaaaaff0021010200000000000000088005b6d0000fbf6da0001ffe0001f8c92409b22fc240f0a0f0cf000f3fe71dc0f3b9f1ee66667de666676
  | 3, 2 => 0x24ab6edffe492aaaaabc00000f924800005280000000000000140edb680002dcb6d0000f5c0000fc7ffffb66ea5fffffffffffffffe0e38ce0799cb8e3333332b33332b7e487e40f28493fe01fe1fe01fef603f60dd0303f0f0f0f30f0f0c1f963fb07ca124ff807f87f917fb
  | 3, 3 => 0xfb8ff87fdcf8f33b3b3af3b3b2b5b6d0000fbf6da0001ffe0001f8ed242d20794249ff00ff0f500ff7fffffbf7fb4925544555555551f4805481200006c14141403c3c3036daffffffe001555555f555547c000000000000000000000000001c719c0f33975d666ee65666ee56
  | 3, 4 => 0x25b025c8ad0903c003c03c283cfff6d7f52fbffffffffffffeabfeedfe89f22fcfe4f0f0f0cf0f0f3fb6dffffc106db7fff8007fff81c27fa27c8bfff93c3c3c3fc3c3cfffef7e7cfedfffffbbff5ffbbfff601760dd0001b0f0f0f00f0f0c000016ddbff8005555557800001f
  | 3, 5 => 0x4925fffe08124bfffc003fffc0e49254912a97fc9f5f5f5ea0a0a039e7381e6f6e38ccccccacccceafb6dffffc107ffffffaa87fffafcb4902480a50927d403d43d403fdb6daffff568925fffe001ffff47d2495b768200000000000aaaa039f921fd0bce924ff917faff807fb
  | 3, 6 => 0xffffffffffe492aaaaabeaaaa8f80005b76ffe001555555e000007fffffffffffdb6ffffaafffffa3e04812448247e97ffff862aaaa80924a922552ffffffffffd55557000000000000db6aaaaaa0aaaab838e33c1f773e38cececebcccccac000049915a0000000000000001f
  | 3, 7 => 0x125015a080000000000002a8027fffffff5f9fffffffeb9fffffffffd7fffffcfdbffffffcffffffffffe9224007f228282807d7d780924a000152edb40003ffc00017000004812a0600014141460000001bfd5bf6afcfc0f0f0f0cfafaf3ff921f94bcb924ff857f9ff807fb
  | 3, 8 => 0x26c1ac00002a803c0000020000000000092400aa00000aa003dffbdff7fffffffffffffdfdffffffedfb57e7f278787867d7d79ffc90fc81e51b6ffd57fc3fd57fdfffd7ff6fffffffffffffffebffff243fbb7ff249ffaafffff00ffedfebfffd7e4805555506555551f
  | 3, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd244800b6d5500550ffaafc1fffe9224006db2aaa8007fffd00fffffffffffffffffffffffffffdb6d0000fbf248000155e000140fffff6cd800fffffff550fffffc1fffedfb57e4925050506555551f
  | 3, 10 => 0x900a000140c0b400003cc0000307fffffedff9fffffebff9ffffffedb68000000b6d00005500000fc1fffffffc106db7fff8007fffd1c0000000000006c14141401414307ffffffffffb6dffff55fffff47c9fc2dfb7fffc0fafafaff0f0f3fffffffffffedb7fffd57ffffd1f
  | 3, 11 => 0xffffffffffffdbffffebfffffcfffffffffad7ffffffffffffffff1bfd7fffafcfc0fafaf0cfafaf3ffffffffc107ffffffaa87fffffc924a9001403ffffd57fc15555707ffffffffffffffffffffffffffffffffffffffedfffaffffffaffffffffffc104925555000555551c
  | 3, 12 => 0xfffffffffffffffffffffffffffc9254912001ffffffeaa0aaaab83ffffffffffffffffffffffffffffffffffffffffffffffffffffff924a000000249000000000000007edafeedf68493fe01fe1ff55fffffffffffb4fffffffff0ffffffffb6bffffda0005555550555551f
  | 3, 13 => 0x3fffffffffffffffffffffffffffffffff6fefffffffffffffffffbfffffd93e52db7fc03fc3feabfdff6d7e40f29ffffeabfe1feabfeffffff64f94924aa00aa0aaaaa37fdb49000007ffaaaaaa87faafe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 494 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 494 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 494 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 494 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 177
  | 7 => 1005
  | 8 => 646
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc6298c19c5ecbce5bca089ea3c0213b0
  | 6, 0 => 0x592eb28557d69f4757c4d9b7549f78a74e6c99324cc34d594ae0826f460eaa5944adf7ea449634f64483c76c3d1483b33d093e9e3be3069c3bdb85843bd0c6ac3b9b66673b00e13839931049393cb7cb38e289d138cd269938028fc737a5665c373429b434972aaa32acfc0631d2c3b830794167303c72332cf30c832cbc1e872bcd80c82af16f382a206e882a0de9f829b05f14291d5f2b275d5662261d6b822615ea6a2188b68c21327d251f8354b01ea083ca1dffcd7519bd737519513bd016a92db21679f3b212c0fb8f11614ffe1129a4fe108acb890fcfc9520e65cc8d0c04c1040b375bdb085a0a3d065386dd0612a22405d6ca4e04c9485503b0db51
  | 6, 1 => 0xbebbf161bcf38e7abcb0bba9bb152a14ba2f0b1db9653da6b59a0df6b446fcc1ade04cb2aaf8147eaabf32c1aa642ddfa9a98c75a82a65eea75897c8a66346d3a6371b57a5187692a4136fd1a3e31daca20b8c9fa035da689f7823209f6409e89f5c88d09c0554f49a44d4f599c4b34c965bd351960a36fb95fcfd8c951d741e943b823793be97b9935fb0669255aef291ce773f915f5996914d7e718f71a4c18f11dd5b8de4a6018cbfa31e8ca18a9e8692ba1e8481f63d80b2b5f180ab34d97b34caad7aea77787990cfda7350cc9e69ab5da46657e5bb65dd9fa66593046764bbbd9a648480b4632c46d36288e8735b203e1a5ae06bc25a87322a59f59f4e
  | 6, 2 => 0xfefe2cf3fe8efeaafe8ebb75fe724246faaa03b7f7a67c23f6b97b85f33ac8c1f2affc07f18246f3f0339f1beef20231ee659653edc31b4aecf4ddb2ecac5dd8eabd6192e983565ce5f80545e28da70de207d4a9e10e99b1e05a3a0be0568d4add689e08dbd89dc3db3f6172dac73649d81e010fd722280fd6804541d4df1351d4818c7bd42be51ed28f9552cf063c7fcdd0402acd3da889ccc80bf3ca45c703c9ab014cc8e8dc92c690e8efc609ebbfc5411694c360cc60c1b38483c14ee4f9c094f760
  | 7, 0 => 0xd1f9b0c0d1c85c60d16ba5e0cbe7aec0c51f0e90c495abd0bb538790b9cd77b0b5267ab0b1cf3e20af91c830ae507220ad0f4b90ac65b250a61ec200a606dbb0a4c4fb20a448bfe09ff173d09e905690955fa5609451ef70908571508ff991c08ff05a50898c72f085d631f0846faa107a8ba9d076ca8b5072b8fbc06a588730693111506702c4b0645cb3f061c45b505f4b6be05cb050505b5f86d04f27c6e04c274a204bc783904b838b3044f8bc20416435003b4ae7b039d8bc80393a405038ed979036ac188031c44c00313303702f1115b02a5da070285c8da01dfc60501c8edaf01c0a2e7019d61e400e3454100ddacaa00a4a32e0033d29f002483ea
  | 7, 1 => 0x1aa0e7c51a42a17d19f6988819832d15196f8b13195744361931313f190d62d618fa9369178e88c9177f261c175808f0166030cc165ad6cc160187df15e7beba1557faf4153fddbe152e33751513d52b14e04d8314d1eced14a27132149189b61467593813fbf5b413db80c413b89b31137d159a13525e141320877212f79db512e3be4f1297dbf8126d911412373fbc12344f2212189431120d0f3e11cfb3ee11ba57a311ae482d11427efe111ba5e1110d860010931955105b5a6710315fad10215d4f0ffd77280ff491300fca442a0fb83edd0f944e600f63c4990f51ff090f34d85c0e657e930e15d18c0ddfc2d80d943bdc0d8acb3d0d65691d0d314a0d
  | 7, 2 => 0x2891e9e2287f38ec28727a44283e12892800a8b1278b7ca527848d53277030e4276fbca3274343c826cf67d3268b5817265d76572608a2b825f6fac725de2d2b25c8bcd825b09a14259602d124d1ae5b2490f63623f4142323bd7fd6231151c222ee679722e8322522e324e622861e722280519e22776461222e29c8221d024921811b9d2141864720e5525020b904b8208cfc252086e9f0205b4efb202c095d2014f6c61fc36eba1f4709081f3d62c71f0aba111e9c7e4d1e7de7211e502afe1de50b0d1d74b63d1d18c2e81d172a851cbc460c1caf01861cadccc41c1b4f211c0c404f1bf5e1041bd8fca61bbca6341b8667f21b6db82a1b5f839e1abab825
  | 7, 3 => 0x393e2975393070e13927368d390d6cb5388b9820373c43c536e9b4de367e9fd23652973f35d2ac5935ad2d6435a094a83580e82b3535c06534fe19b334f8f66034f5a8ff34e5111d349f4f66343e2e1c343c79b933fed9d1338ca33333444f0032607e9c3245056c3233e70f31fa49f931d1db6931cb1f3231b117213177996530e893b330e2f8b830cc821c30be633530a4d5ff30898c363033d2f030166e862fc5c9d62fbfc64c2fbed9f72f996bda2f3b37e52f30353c2eecde952e8bd2fe2e2d98992e17c79a2d8fa4172d3c4e342d2583f22c89e7172c46766c2c0bc31d2b92157d2b87e9732b03cfe62a838c252a57f2012931c02928fb3b4428a985ec
  | 7, 4 => 0x4f0922304ee0a3f94ea8df604dd8066a4d9065bf4d5727714cdeec904cafc42b4ca8ccdc4c7b214e4bda97b44b1078e34af7ca634ad8304c4abd17144a50ca294a35a3c04a1e2fb049ff5948497468f24924730148fb6fdc48a08456487a7262481ce81546c0e4b8467018b64640145346168c2a45d30e8d45c9e80e453b51c8449cab7f4483c76c446036eb4434ab2043442cca4238d4a841d1236f41ce606a412de94d4128b85840b572d73fea01423fbaa9753f61959f3f5a3a443f0ca2f23ea0d5ee3e87bd2c3e5784fc3e47ef593da6c0433d7fd1de3d6b85a73cc63f523c94d2bd3c6ac7813b8dcaae3b8770e43b5279633a6dfa2b39c351b3398eef70
  | 7, 5 => 0x5e0501665ddd122b5d774cf85d2a089a5d2738d75c75eba05c5e381e5c35b7855c19f3645bd7019d5bc1c96e5bbae5095aba0e3c5a9eb6445a82492a5a3f1ea55a25d2055a0cd13059fde2ca595a8fb5594ce299591952a058ff5b2158d12854585f81d558542b185821f3d657b36da45758950457542c3157105f875705487256f8a74456d22b9056b3e7e056a319c956706fb255e5f96d54c4408554afdd6d5498acb3549851f0548765b65476faa35463fdb55442c475543b8d5a54323c2254101a5e529eb812528bda6c5263eb315235187251f84f4f51d1fa4751518a8a50ffbcde50f773b750f65963505c8c795025c54b50145d9c4fc893494f315584
  | 7, 6 => 0x72fb49e772bd698a729ab36a72226be5719f943271809d0171153f2870e66c697047e4446fe36aab6f14064c6ed607c66e295eb96e0351376df22b9e6de78ef06c895a616c543ca86be08eaa6b9f19b56b56f87a6b2507356b141f176b00bbd16ac6aa1c6ac05b68697ec2f1694baf006903158268ca457668c920746889e073681960256807888b67ba188f679e92206748e19f673ef01566991e53665c3713662ec624650b8bc764f20fea64e9940364e4a61b63e0daa363da696663abe7b762d1bbfe62ccf2c4628ff35b622ef63a61b2090b612176f46105ed17603d677f602730d05fd8ab745f58cc9f5f57bf115ef28c9d5ec9502f5e7a48b85e1f4b11
  | 7, 7 => 0x837e504a836a57f8833ce7a08327345182fb099982be7317828bbd5d8211b84281d34bb581bdfde081b2eb5a81ab1ba081a629c48159c9f0809a22397ff7c77e7f6653577f19fcc57f16c98d7eeebb767e36f1407e0913087d6c15fc7cfa965e7caee35a7c8e66227c5bf14e7bcad19b7b4e4f277b4e07a07b3c6fc47b286e4b7b2246947b0f8c157a33cbf27a33575079e874f879751757793121c778af36c178975718788830f177454c1d77353d2376a18abe768628ac7679e2cb7664c19b76547652761b00327603029975fda0f1759330d27567283f753cd87c746f70fc744c28c07415c86473e0f25573a2ad457375947c736600f47318b350731551ac
  | 7, 8 => 0x974c7aef9714bc0196e4dc7b95faf2c59582dc1d94b45690938751269254013c91a1805b91a06b6c919a97cf9181ceca9144f39b9126fbd29113a2ba910cf41090faa97290bc7cdf9063591e8ff34ee78f97414e8f7be49c8f212ce38f1371988f0d1f5a8ec5d16a8e112fb38deb1aab8d4c72af8d3346fe8d0962348c3f7de58b9b95078b05909f8afb01f28ac96ee18aba84428a6c67b389a8159289a68d6f898d9a64898c180c8985c13e8977fe13896d434e88eb1ddf88816c498746381b86a4b7d68698f625868ac88b867a8758864f6fe9860e2510857a9b808494ef128492fcc7846045eb842f35f48422344c8418d0d183b60a8a83a36f538395fa12
  | 7, 9 => 0xa6f4aca9a6b39975a6b27d86a673440ca637c91aa5efcd55a5577d20a544fc09a4f402a5a4e9eed6a3fa86d9a3c6529da3120dc9a2d4b0bba23cb56ba1d88848a17419bfa0fc0317a0b572eaa0a291f7a0893b6aa00a0aa49fdc60179fd19a899fd130d69fa729839f774de49f473ef19f347fa69ef5815a9ee8402f9ee1b6779ebae6bd9e6d2d9b9e522e459e28e6169dede79d9de5a7b69dbfc3e49d693aad9d2c109c9d1cd3b69d1992669d16fe069d16f8909cb6c4159c9b90cb9c61175d9c444d279c115c8e9b0985389ad556c599ffa31e99d39a8b998ff080993a63059927118b9907b8ee98ede31198840e3197acbdb1979656a29791c134975b89c1
  | 7, 10 => 0xbb3c340fbb3314deba4cdd92b9d3c315b98de3f4b9042b79b8f93c85b89a4bd5b88be143b88b3d03b81bab46b7e0d884b7a1f54db7a087e6b78e6097b777c4cfb7599c14b739b4d9b6c19e31b697a195b6783b91b60cddb8b5f18713b5e76f9bb5a4d64fb5a40fa5b57f6ee2b55e57c8b5582c3eb5179399b50b2473b4acccbbb4374c41b3a760c3b398956eb2df2d80b2b73e45b29efa65b253f4acb1d6f7a8b0d92a91b096b845b01c31fdae86b496adc0bf04adab6a14ad121609acda571babfe9dd5aba21d90ab8d39dcab4a57d0aaa39cc6aa7b3ef3aa4ecee6a9873909a96d16baa966df96a868787fa84c7657a816a15ca7a34756a76b286fa7699ab9
  | 7, 11 => 0xc81f2730c7ac80f8c76058dbc6db6c58c6ac3bd8c675d919c65ac91bc6380503c61e73d1c5fd51b4c5c6048cc5c05a0ac5bf53d9c57678aac56497b8c5469705c52bf8d3c5117161c4c92326c473b8cdc3f6374ac37cf984c31dbbbfc2cd0c77c2b11c0dc2a30e25c24e5a2fc1ef4465c1e6d52bc1dd8b94c1ae50e5c18604b2c1609695c1384c06c12b4a28c1275bc5c11c134cc10ff2eac0babac4c0ad224fc059c81fc03e47a5c03691f8bfe32be9bfa849dfbf9eb5febf40bc43bf071140bdf972cbbdb64b1ebdab94d2bda6d551bd9c8963bd816734bd67066dbd57b953bd3a3532bd343ab3bd0f724abc9c0c5fbc8cd5b6bbfe3380bbf8801ebb907953
  | 7, 12 => 0xd6cee20ad633f60ad61e9a62d5f633f0d57f5945d5492b22d4f9c91cd4ec4897d4eb6a13d4d97a80d4b9852cd45cea96d4279a42d40fa247d4035e0ad3c8e790d3c5372bd3984e2ad31ed56bd2f411f7d2868156d27f003ed1c2410ad1b12bfdd17678aed168923cd126340dd10f2d3ad10a9143d0e5cc5ed0dc7e4fd02833bad008803ecffe75a4cfb91ec9cf7276c2cf1008b0ce9ae0cdce85770ace763cc4ce143b7dcdf784aecdd1fc9ccd679067cd654347cd3d5fe9ccb2b244cc5ab0bbcc478247cc3dd6abcc15e770cbc5e90bcb82671bcb321656cb09da04caf61bb6caf4f3c1caed72a9ca4e20e1c9911ba5c96a27d9c8bb1e6fc8af9a56c861f688
  | 7, 13 => 0xe4107ca4e3d9d697e3ae8bf7e32084a6e2e25028e2bad37ce293de15e26fa990e241f56be2269ec9e20e9720e172a024e13c4d92e10d5344e0f8803fe0c3e70de0a2eb0ae02ea024e0277a65e01c9ac7dfcc4edcdfc005fcdf6a9961de6f68a2de635fcdde495e59de1a2cf5dda7b50cdd99ddf7dd53bd86dd1950dedd191330dc9f5b07dc71d6f2dc536908dc3ecb7bdc1e7956dc185a64dc16dd87dbef145fdb8b9fa6db57c61adb126aabda7d8061da706628da2b0fa7da17b84ad9c529f5d98405e5d9521e35d8c02ba6d83d9c09d8200bf9d7b762f6d7afbafdd7989f31d74b9fccd743ead6d73a597fd739dc77d72631afd723b091d70c6e5bd6ecf6df
  | 7, 14 => 0xf473714bf4162c1df3cf99bdf383f695f342bbfbf3288bb9f264f621f25e5fc3f21c923ff1e1c55ef1c5bab3f1aa0670f1a4fc3bf0efa983f0eb88a8f0b138d6f040f900effe0a6fefc08131ef55f99cef2bee39ef20aaeeeefdf988ee9f484bee5ea42fee587d50ee558c4cee0f3d88ee0f2c2aedaa811fed755617ed2790bbed1e88abed145c1aed10be9eed0991efec84cd3dec26a709eac73b67eab87239e95de944e8f0a037e8bdf12de8b96856e8b66f58e8a6674ce87e4c4ee7e1bd1ee776c717e73c13c8e7014dfae6904ae3e685ffaae5e5d6b4e5ca9898e56d3d5be5272d10e51ad043e4fa7372e4f43369e4d3fea7e4b2b810e4802607e44924d3
  | 7, 15 => 0xffdf9f6aff68985bff3d0c90fed634b2fe5521f7fd5aec58fd3b8b21fd1e2335fcef2995fc098cb2fc09642efc05117dfb914d86fb8547f4faa06856fa7ade33fa2ef616f9fde3c6f9f3480af9ceb346f9a9375ef986b781f9494da8f93ef3d4f92eead1f900f0f7f8d869e2f88b93dff8230059f7cea0c2f7aedcd5f79fce03f766e720f6e9d742f6be1b59f6ba9977f6a7960af6a6a6fdf64e45d9f5ef83e5f527517cf4dc2195f4a8c1edf4a5e9aff494a606
  | 8, 0 => 0x13e066d3139e092c1398ef5013741cbf13172ba7127e08431212504611f56dd811aa665d1133706110fb98ac100ddd370fd78a7a0f3fa5900f3ad1d20f0eb80d0e1ba54d0e0815b50d1f0d050ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565098434f40958a757092d7b59091c8009089092cb084ce4640833f081082f42f207db97c806f8520306eb5efe069910f8068a02260650719206313f6305dedabf053879fc05133d1404f8aa7204d92638048b09aa0449746d030b9f2e02b2e7c0029f3d0302364b0c01dbcf08011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2adb030f2a709c152a4383fa2a03bd0c29c146902993b03c298a64c92946da27292cd5a028f77bf628c93b4a27fb74ab27b71d742770017727335ae8265163082629e4ba254a64ef252c39f924ebbc02247c3e7f2406283b23d66c0123c8f7f123ba19b0237cdf752337f35b22e2f89f22cbe4a522a83ace224ab559209f6777204a082920413c611f6c42e51f598dcd1f233dd11e4a28f41e1f0c7f1dedaf2f1de9b2d51da0ad9c1c4f9d401c21cf931bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1ab0bdc01a3c9bce1a19358c194af0fa18f6971718d249fc188416221849a47e17beeb921795e897165c071915ecdf7b1526407d1472a59a143b447a
  | 8, 2 => 0x43ce3f7143b590c3437dd1d543007ac44273a13c423aaae841a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3ef803273eaffdf93e95daab3dc259163d64d1663d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53bef7fd43bec44403b6203c23ac240543a9b4ae03a909cad3a5d6d8d3a4ff2593a3de66b39b5888337db8c59378e462f37839df3375cae6736703f8936650291360b2631357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f32c6f131321af598315b8c38315793512f2788eb2efb36e42ee480802e5ad0f42dc2dfc42d85324f2c75d4d22c6412602b7606152b6edaf12b6276682b57d14a
  | 8, 3 => 0x5df314645d9313835d2578a05d17cb925d16d8ca5c99a7b05c2d31435b9300ff5b642e405abc8ed05ab1743c5aaf22835aa50f235a9e160e58d9d4175843cc1457f54dac57b36da45709eed657071c3856f6dacc56d70d6f5628883b549491a2547a381d53f2a6e153af9a6d530624a652d9dbb35288adbf5169f3c25148bef55146eedb4fd261444fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54ee79c974ddd2f934d654bd94d6518eb4d625a1e4d1f0d0a4c976bcf4c197ce34beff0934b8bd0864982a83a487a726248729a874824f9f147b97a1f47aa86504732c7a14719203d4674aa7a460f732745c4a49d455186bb451304ac44cc331244bce07c
  | 8, 4 => 0x75a3384475846a727583527675799391755088bc744b2fc67433b9e77432ac4a74202eff73f2d57473c806ee731551ac723112c2722f1a60709f29e06ff842d26fe334a96fc23a426efb5b9c6e6019a66def1a866dc9ac696d9071996d097f346d0443e06ce1db266c3fb0cc6c2af9786c21c35c6be59fe46a971b296a2305c369f7689d698745fb696c7d4d687be4eb686b79bd67c3833567226952670c27f9668492776673a3f3661c891c65a9e55465a07173658d4dec657e3cb1650d018564f452d764ea79b1640b0b2163e0daa3638c7ff96341849a632cf89862e4a82462e1516561ba2ea6611f4c9560e283725f0070025ec4e5225dfdfb1f5df35653
  | 8, 5 => 0x8ca131358c564a1f8c2c63ac8c11d1b58bd5dd3d8af104c38addefd28abc432d896abc1d891d8b73890870db887d9a7e8870e3ea87d44ae6878f7c00878bfb778754b390873e452385f394f385618e7785096e75847d64f584515c628418d0d182bdd06b8269d1828245fc6c8162dfe380f8674380bf2f29808328c38059a2528033a9f3800163fe7fd0a08c7f3218677eb1fcf27e66cd0b7e22d36f7e1a41d17ddf8e827d8efbe07d7af2fe7cd1c3137c5b23ec7b34b1e67b0410d47ae5581c7a7d51517a73dcc57a72d59579eed83c79eac4a4796de2c7789c2ad677666fac775fe21d7703944876f5200b76ccd572769239d8768099a47680845376104223
  | 8, 6 => 0xaaa5def9aa3c91deaa0ea173a9dcb0daa9c4022ca9a9ef92a9873909a87d0737a854886da8249728a7b45779a787170ba7325707a6980beaa6762c30a637c91aa51d260fa46d1040a437b696a408e3d7a2bcd0bba230c1eda1f93924a08a9f8f9fe86e8d9fabd1cf9f9d36f59f7083209f665d639f1e214a9e6b37349e57715f9d99e6009d7dd3be9cf9dcd99c2db8489af4a6149a6fb1559a2e810c9a24df7599e605dd98a02c33980b9786971576b395f6170295a5e4029575775e9462b9ff93ed392e92e0a5cc92b76c1d916cbbed90bdf752904481bd8fb8059a8f9deae28f7b7f1a8e9eb3de8dbb17a38d9263128d8d8c8c8d7050208d6196138d2ca4e5
  | 8, 7 => 0xc6b13515c6961c3bc665ab70c5abd254c57678aac4fea445c401c7bcc3c94e1ec3b2d527c35c2706c31a71ffc249bed2c1c961a3c1a17268c13ca045c11ea7c2c007f3c7bf932072beaa9bedbe46a967be3cff8dbe28080dbda79e73bd919daabd29a123bcb47917bc9a7581bc493651bbec2fc5bbe65413bb73ec4ebb314856bac7e909ba6412eaba5dd02cba193071b94a71c2b917cd8fb91526ddb77b7096b7304f88b6b87180b5f3d32ab5ae34cbb359fd8cb2c3d893b21132e4b1b07a29b1902a73b12b8a76b0ba412eafe6373aafdf0f0dafb0dd90aec60e88ae42d19aae320383ac905a35ac6a2aeaac36fad4ac0707d9ac03c689abd1ae2fab8343f3
  | 8, 8 => 0xe2b31bb3e2699555e1daa23be1b418c1e1424fc0e11b01c6e052c65fe02ff8c6dfdc66f4df3590d5dd4e61d9dcdb46dbdcae7700db22e5a3dadfddefda40aaa2da3e4308d9ce1a0cd96314cbd8a178c2d8a058a1d866e599d7a55292d702bf77d6069045d5a17579d56e1b5dd544fd3ed4faffb6d4f91132d4950c5cd4029aa7d3770f2dd33a43c5d3261dd9d2ffd68cd2ef3c3dd2cc32a8d0a58c92d0a04b2ccfe6bf07cfa4eee7cf2bfc21cf2a06eacf1e1ca8ce88a557ce791111cd8669b3cd75390ecd221a8ccd087d4bccf611f9ccb1442eccaea0ebcb4cccc0cb0bf4d2caada87dc9819739c88e04d1c8755623c7d6cdfec7b2b977c78ef939c6fce2b0
  | 8, 9 => 0xfdae81a5fd7c02acfc481500fb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa551912fa15893bf9305a69f7e6f7f4f7e43a7df6ba45b7f6b1a46cf65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4ae1d67f4a87c20f3481209f2d2750bf2becd6af2806609f2355aabf16dda4df110d2ecf0cb414af0ca0198f0c94cbff07ed1b1f02010b5efa70086efa22a00ef83ac5cef56e089ef20aaeeee40ed3beda38237ed4cb68ced407379ed235708ec4d3744ec49cb77ec02065ceb387d72eb2abf7be9ece1f0e98d012ee955a311e92f5526e90c618ae7b46f4be7919837e646e807e5b9d19ce5427ecae4f1973be4c3df4fe48b24f7e4491768e39c45fa
  | 8, 10 => 0xffdc5800ffa59132ff4ee851ff42f187fe02d276fdcbb131
  | 9, 0 => 0xfbb07c3ffb97cd91f98822ded292fa8ecd087d4bcbc2a3a1be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x20080900d8214c0000000000020000000001
  | 6, 0 => 0x86a901460c8354c000000000006001000e200000000000180000210410004201c4000000006104000140210100000000010000000000600000000030000000001800000000100000000009840390130000000000020000000000c000000000600048c82000000000000800000000040000024208000008410400108641010000000000c000010820800050c820000000420820000000000c00001082080061101200
  | 6, 1 => 0x420820018830480800c4182404000000a104003106090171101028c000000000008000488520000310609010000000000400000000060000000003000000000000000048410000b00840400464042020030a641000001421480000001082080000000003000002088200180214803080920260000000000040000000001800000000040000000003846510130000000000008000010441000c418240400000c0104
  | 6, 2 => 0x4641000000000000c0000000008000000000300310609010000010441388c082c60000320c9200000000000200188304808000000000600404c82000030a641000000000000c0000014208000100e2020000000002000000000100000000006000000e10400310609010000000000c000000000984621013000000042082000044548080000000009c44041630000000420820000000000c00000000060000000004
  | 6, 3 => 0x530880980000d821480000000000060000000001000006008200000100404000000000600000411040002c641000000a01080800c29904000046404202003106090100000000013888081c6000000000003c21906a9800000000000c0000000002000000000300190429000000000000c0000000006000000e10400008091010000000000c0000000006000000000400000200808000000000c00000000060060105202
  | 6, 4 => 0xe23020b18000000000010000b10a40000000000030000000001800001044100000000006000000000100108401020000030041388c0a18600000000000400000000008000000000400000000061661101300000000000271101304c000000000006000000000100000400820000a214803888c82860000000000040010a011000000000000f8880824600006110120000000000018000020041000809084000000000001
  | 6, 5 => 0x320d520000014021010018440480b08c6a02601c46041630000000000020004021480000c099040000038c8200003086090100000000010000000000200000000010000000002000c801880000000000020000000003
  | 7, 0 => 0x248490000000018408004a202400000000000100000070800000000000c00000000060000000000000000508100000000000000000000800000000030000082881000000000100000000008000000000300190861000000000000400c418240400000000030030284100000000000100000000008000000000200014011000000000000c000ca28400000000610200000000000000000000c00c2202400000180e200
  | 7, 1 => 0x200000000004000019020400000000000000c0b1000001a404800000000000600000000000000c0a1000018830480000c0a184000000000004003026410000000000010000c81c400000000000300000000018000002840000c082c400000690120000000000020000a40480000000242080000000000001a86a90000181430800000000000600320c9200003288090000184454800002c81c4000000000001
  | 7, 2 => 0x2c071000000000000c0000000006000000e102000000000000119050800000301c400000000000000000000020000000000c000000000600000801020001c0a10000101048800000001c2080000006104001300710000000048410008082c4000000101100002320a1000001205880000c418240400620c1202000002a0810000000000400000000080025002200002020b10000000010408000302c40000604c8200
  | 7, 3 => 0x2000000484080000000006000381420000000000000000000000c00000000040002816200000000000100016008800000000000800601152000000c0910000000028410008080c4000000000003000000708200101204800000102c400004550120000000420820000000000400c422a40000000c110200000000000000000000c008c1aa40000000041020022a8a10000000058400000702c4000000000000
  | 7, 4 => 0xe0488000000000000002040a2000022a051000000000000c000710a4000000000000000000b0810000021041000000000060000000002002020b10000000000000000000000800000c1102000000000180000000004008098240000000000040000001082000d4354800008a80440000038122000001409100000000384080000000002004040e2000000c0910000016028800000d2024000004815200
  | 7, 5 => 0x146090000000000010000312a4000000000000003106090100118354800004a02c4000000000001000000000100000214400000000000000018c9200000000b0810018c45480000000242080000000002003106a90000006050800000000000200000000040001c09100000000000080000000000000000e1020000001082001084248000000000008000000000400308809000000002841000000000080000000003
  | 7, 6 => 0x908100000000008000000000800048022000030a841000000000000c0000000008000000000400190031000000001040800090284000000054102000000000200000048400000000000000000000000012a0710000180154800000000000600000000040000000002000000084100007192400001040e2000021886900000d94508000000000008000000000100000000020010c43480000c482c400000000a104
  | 7, 7 => 0x18000000000000ca81c4000061501200000000000080000210410000000000000204162000022a0b10000006354800000020220400000c110200190071000000021041000000000080000000001003020b10000012050800000000000800000000000000000002000142148000000000006000000000400000000020000002841000c6212400000000a100000240b1000018021480000000142000006012200
  | 7, 8 => 0x32040000050044000006514200003108a90000000000000004a8284000000000001000000000080000038410000000c20800050c9200000000308000115450800006c10a4000004885200001328a10000000000010000b18240000000121040030a641000000000000000000000080002901200000b28a1000000000000c006a81c4000000000004000000000200101048800000000000400000c1102
  | 7, 9 => 0xc809000001a4048000003024400000000a104003028610000180354800004a824400000000a1040000c8090000000000008000022820000320d52000002464900000001504080020824400000000000400310609010000000000c00000000080000000000001900a1000018d40480000c418240400000000040000001082000000000100000000008000008010400000000020000000000800000000020000000004
  | 7, 10 => 0x3188490000000414408000000000200018022000032801100000000484080007202400004641420000000420820018c4248000000000002000000000300024071000000600880000000000060032012200003280110000095250800008082c40000039012000000c071000000603880000000000060000041104000b20910000000210410000001c208000000000400000000018000032040800c09904000035414200
  | 7, 11 => 0x140b1000000a03880000c0a1040000000841040000000000000000000100007004400000000000000000000000000000001000000242080060416200003088090000099450800000301440000354122000002c01100000000000040007004400006041620000000000018000000000400000000000000000004000000000180000000004000500c400000000e100002022a9000000000000c00c41aa4000000000003
  | 7, 12 => 0x8088100012050800008c81c4000000000002000000000000000304408000312840000000000010000000001800000084100000000008000000000400000070810000000000000072024000000000004000142a90000000000000006421240000651012000000060881001810588000084212400000380a20000000000008000000000c0000000000000000e102000aa011000000000001000000000000001901200
  | 7, 13 => 0x2a081000000104080003004400006500e20000000000000000a050800000920240000018122000000c0b10000188454800000000000800000000040021886900001154508000000000004000181620000000070820000e250800000502840000620c1200000280710000184404800000000000800019012000000005082001883548000000000008000000000100312809000000000001000641924000000000000
  | 7, 14 => 0x22a0710000012008800000000000600000c110200000000008000002840800000000000004802200000aa0b10000000150408000000000800350d52000001c0910000095250800000500c400000480e200000004208100181058800000702c40000260122000000c409000011501880000000000060000000003000000000200188354800000a0144000003816200000248090000000210410000001c2040000012100
  | 7, 15 => 0x1001084248000000028204003040e200000000000200000018410000920240000460d5200002028490000000000010000000000800000c8102000280b10000000018410000000000600250142000000000001800000000100000000008000480a20000000000010000004840800031824000000000004000000b0800000a04880000ca20240000001051020001c409000000001841000000000000000000003
  | 7, 16 => 0x200094048800000000000000320c9200000004208200000000000000000000000050162000000000002000000000040000000008000000e10400212011000018c4548000000000002000501620000000808810000000000c00c622a40000000000000000007080000d945080000000000060061101200000006088100000000000000001c208000000000000000000020000001840000000000060000012102
  | 7, 17 => 0x20205100000000184100000000008004041520000000828810001205880000c2a104000004816200000000000200006404800000002c20000000c010400000400810018542080000000242080000000001000000908100018048800000020220400604c820000000000020018105880000c21aa40000000000000000009082001150508000000000006000000000200212051000018830480800001a82000001816200
  | 7, 18 => 0x328a1000009903880000c082c40000614c820000000030820000000000c00000000060000000000000000000200000018408000500c4000000000004000b28a1000000000001000000000020000105102000000000180000018410006410a400006510120000102091000011504880000c62124000001802200001328a100001940088000000000006000001210400000000000009525080000000000020003901200
  | 7, 19 => 0x19064900000000000080000000008000000000400000000000000000000c00000000080065501200000000000000000000010000000000800621152000002c849000000a038800006c10a40000048c1200000140a90000000028408000000000000604162000030a6410000000000010006c10a40000650122000001c8090000000000010002ca28400000000000300000640810000e00880000000000000000000004
  | 7, 20 => 0x300910000000000000000b00440000018162000000c071000000000000c0000000008000001210400000000020018830480000c42024000000000001001906490000000210410008082c40000000121040000c80900000004044080000000006000280e20000000000008000000001000c0990400000000000000000000000001a404800000000000200000000040030286100000003204080007004400000010d100
  | 7, 21 => 0x3088090000012404800008090a40000000000030000000000000000000000000000008000381620000000000000000a05880000c0a18400000000410200000050810000000000000000000060002802200000000000000015058800000002c2040006012200000140a10000012404800006c10a40000001051020000000001800000000100000108200000000000400000000008000603880000000000060025494200
  | 7, 22 => 0x5081001814208000000000008004040a20000000000020000e0588000003028400000641220000302841000000000000c00000000000000000004000008288000000000000000020220400000000030030284100000000000000000210200000480220000308809000000001840800070aa40000000000020000000002000000000000000000000000001210000000000008000003841000000000040000000004
  | 7, 23 => 0x12a80900000000000000000000008003641220000014091000000e050800000302840000404c9200000000708200101104800000510a4000000000003002320a10000000058400000000000400620d520000000000020019440480000000000080000000002000000000000000000008000010820800048022000032880900000000504080000000006000000a10200004429000000010040000000000080002812200
  | 7, 24 => 0xa208100000000000004a8044000032101200000000000100000000010008aa2840000038142000000003082000000000000001192400000001610200000000020001600880000c2202400000000000400000000008001405880000070284000000000003003188a900000000000100000000004000000000100000000020000001040800001902000000101102000000000080006050800008621a4000042109200
  | 7, 25 => 0x18000000841000c2a104000000000004001aa809000000000001000000000000000004102000000000200000414408000000000200000000040032880900000000000000000000008000181220000000808810009502880000000000020000000000000000000200000010408000018a20000028c9200000142090000006048800000020a204000180e200000aa0a1000011545080000000000080000002104
  | 7, 26 => 0x50810001205880000c418240400000000000000000000000550488000000000006000000a1040002c429000000000000c00000000000000000003000000000180000210410006a1aa40000000161020001c0910000000404408000000c20400000000040000002081000d4354800000000c2080000002104000240b1000000000001000000000060000000003000000b0810000e04880000640044000040416200
  | 7, 27 => 0x200000048410000019020000614c820000000000010000000000c008c1aa4000000040100000000000080006424800002ca2840000000c810000000000000000000000c00051aa4000000000000000328a10000000038410000000000600000121040000000000000000484080000000004000000000200000000000000000001000000142000000012104001b00510000000028410006a804400002640e200
  | 7, 28 => 0x20000000001000000000060026412200000000000180101018800000902840000000000040012a0b100000d945080000c422a4000000000001000006408100000010408000000000200039092000002c64900000410588000000000002003651420000000000018000000000c00000000080000000000000240a10000000000004000000000600460d5200001b0429000000605080000c418240000620c1200
  | 7, 29 => 0x18c424800000000000000610c1200000000308200000320400000002c20400604162000012a4a1000010103880000c418a404000000a1040020207100000000000000000004208003201620000132071000018105880000030244000000000004000000000180000000010000000000400000000030032a091000000000000c0009202400000000000300000000008000000000c00000242080004814200
  | 7, 30 => 0x2120a100000000384100000190204004040a200000000000000000000004000502440000265142000000000001800004144080007004400000601220000000000020018105880000000000080000000004000148090000006038800000500c40000631152000000060881000d505880000000000060000000003000000508200006054800000900440000000000040000002081000000000000000000008000000e104
  | 7, 31 => 0x16100000140110000019450800000020a2040006012200000140710000180254800000501c4000000000000001328a1000000e054800000001c208000000e102
  | 8, 0 => 0x10000015440000000a8204000000000400000000020000000001000000000080000014100000000000100000154400000000c200000000e1000000005080000000000080000202200000000000200000000000000035440000000000080000000004000000308000000000008000019020000000d5100000008088000000000010000001c200000000e1040000000000000000184000000218200000000a102
  | 8, 1 => 0x8088000000434400000022a200000001210400000030800000025440000002282000000000004000000508000000000010000000000600000000020000080880000000000100000000000000000e1000000000002000000000080000190200000000e100000008488000000214400000002c200000000000400000070820000032040000000242000000000004000000708000000058400000001c2000000085100
  | 8, 2 => 0xa080000002144000000024200000000a10000000000018000040440800000282000000000002000000a08000000104400000002c2000000000004000006a08000000008400000000000400000c1100000000000000000404400000002820000000c1102000000000180000054400000001c20000000c1102000000a0800000003840800000000080000000002000000b0810000000001000002282000000012102
  | 8, 3 => 0x6a88000000048400000002a20000000941000000007080000000544000000000000000000000200000090800000004840000000000020000016100000000000200000058400000002a200000010110200000050800000004840000001922000000000000000000000200000018400000000000800000000030000000002000000000100000000008000000610000000648800000000000800000042000000006104
  | 8, 4 => 0x28400000000000800000121000000000000000000484080000024208000001610200000050800000000000000000000000000016100000000908000000000008000002c20000000d510000000000010000003840000002122000000000003000000000200000424400000020a20000000000020000000002000000000100000028200000009410000000648800000000000c00000a82040000012100
  | 8, 5 => 0x828810000040440000000000080000000002000008408000000454400000000000800000000040000000001000000384000000000008000000000200000000000000032040000000000040000081100000000a080000000000080000000008000000a100000000000200000000008000000000400000161000000000002000002044000000102200000000000400000070800000000000800000000060000012100
  | 8, 6 => 0x7080000000000080000190200000000a102000000708000000028400000010a20000000c110000000000000000000000c00000000040000000003000000308200000038408000008220000000551000000003080000000184000000000008000001210000000628800000000001000001aa200000000000400000000010000000001000000aa20000000c510000000000010000040440800001922000000000000
  | 8, 7 => 0x8000000000000002022000000084104000006088100000430400000018a20400001011000000003080000000384080000000006000010c1000000000001800000000100000000006000000a1040000080880000000384000000228200000000210000000000010000000001000000000060000000003000000508000000050400000001c200000000000200000000018000000841000000000040000101102
  | 8, 8 => 0x8088100000000008000001420000000000000000000001000003244000000000006000000a1000000003080000000000000000000006000000000300000000010000000840000000000060000016102000000b080000000504000000000004000000000000000000010000041440800000042000000012104000000a08000000000010000001c200000000000000000090800000043440000000000060000101100
  | 8, 9 => 0x4a8800000030440000000000000000002104000000000200000000010000000c200000000000200000868800000042440000000000040000012100000000308100000000000000000000800000121000000000001000000000080000128200000005410200000090800000000000800000000000000101100000004a8800000000000c000001c2000000015100000008408000000000008000020a2040000085100
  | 8, 10 => 0x200000000000000002420000000161000000000002000000184080000082200000000000000000000000000000001000000000040000016100000000000200000028410000000c20000000000020000000002000000000080000014200000000e10000000848800000004840800000242080000000002000000000180000414400000001c2080000105102000000000200000350400000021a200000000a102
  | 8, 11 => 0x70800000000000000002022040000094100000000b08100000048400000002c20000000c510000000828800000031440000000000040000016100000000000100000018410000022a200000000000400000640800000000001000002022000000000003000000000100000000000000000000000000000040000000002000000000080000014204000000000400000050820000003840000000822000000081100
  | 8, 12 => 0x9082000000484080000210200000000000400000050810000000000c00000a82040000000002000000708200000048400000002c204000000610200000000018000000001000000142000000014100000000000200000000010000000c208000000a100000000108000000058400000000000200000121000000082881000000000080000000008000001410000000010800000000000400000000000000000001
  | 8, 13 => 0x1000003204000000000008000000e10200000070800000021440000000000000000012104000000b0800000000840000000142080000000002000000b0800000040440000000aa2000000000000000008a8800000040440000002022000000006100000008a88000000354400000000420800001011000000020880000000000100000000008000001210000000000010000000001000000000040000000002
  | 8, 14 => 0x1800000000080000004200000005510000000030810000043440000000000060000000003000000000100000000008000000c200000010110000000000018000040440000000142000000105102000008a08000000000008000002c204000000a10000000000008000002840000000000000000000004000000108000000018400000010220000000c110200000010800000002840000000042000000000003
  | 8, 15 => 0xa88000000000000000001c2080000016100000000b08000000000010000001c2000000000002000008088000000304400000008220000000c9100000000b0800000003840000000000060000000004000008088000000000010000000000000000061000000005080000000000000000202200000010c100000000508100000000004000000000800000000020000000001800000184000000000006000010c100
  | 8, 16 => 0x200000000004000012820000000c1102000000b08100000000010000001c2040000000002000004a880000000504000000014200000010110200000808800000000000c00002122000000095100000000b080000000000000000004200000000000000000000020000000000800000042000000114100000000b0800000025040000000242040000012100000000b0800000000001000000000040000000002
  | 8, 17 => 0x90800000002841000000042000000000003000000000080000000010000002420000000000030000000001800003044080000000008000000e1020000001082000000184100000102200000010110000000030800000000000000001a82000000000000000000508100000304400000002820000000d4100000006088000000000010000001c208000001410000000000000000002840000000000020000016100
  | 8, 18 => 0x2a0810000004840000000000080000000004000000708000000048408000000000800000c81020000000001000000284100000000008000000e100000008288000000048400000001c200000010110000000000020000041440000000000060000085100000008088000000028400000022a2000000002104000000308000000028400000018a200000001610000000000020000000000800000a82040000000003
  | 8, 19 => 0x308200000420400000000c2040000012102000000b080000004044000000000008000000000300000000020000000000c000002420000000c110200000000018000002840000000000060000000002000000708100000000010000001c2000000000000000008288100000028400000000000800000021000000000002000000484000000000008000009510000000000000000000000800000000080000002100
  | 8, 20 => 0x210200000001410000000000020000000000c00001a82000000006102
  | 9, 0 => 0x200000000000000000001000000000000000000004000000000000000000000000000000000000000020000000002000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000001000000000100000000000000000000400000000010000000000800000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z6 : ∀ i, 0 ≤ i → i < 240 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1111 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 1104 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1111 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672))) (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))))) (range_split (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 (range_split z7_1088 z7_1104)))))))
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
private theorem z8_576 : ∀ i, 576 ≤ i → i < 577 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 576 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 577 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920862040244432947719945846784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100378__k11_aux

theorem PEqualNP.Outside.V_meta_100378__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862040244432947719945846784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862040244432947719945846784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100378__k11_aux.upper, PEqualNP.Outside.V_meta_100378__k11_aux.lower⟩
