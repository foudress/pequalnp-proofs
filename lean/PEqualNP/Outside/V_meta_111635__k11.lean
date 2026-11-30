import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_111635__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfffffffff0f0f0f0f000f00000000000fffffffff0f0f0f0f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffffff0000cccc000000000000ffffffffffff0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffff0000ff00000000000000ffffffffffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xfffffffffaf0faf0f000f00000000000fffffffffaf0faf0f000f00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffffff0f0cccc000000000000fffffffffffff0f0cccc000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffff0000ffcc000000000000ffffffffffff0000ffcc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffffff0f0ff00f00000000000fffffffffffff0f0ff00f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffffff8888cccc000000000000ffffffffffff8888cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffaa00ff00000000000000ffffffffffffaa00ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfffffffffaf8faf8f000f00000000000fffffffffaf8faf8f000f00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffffff8f8cccc000000000000fffffffffffff8f8cccc000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffffffaa88ffcc000000000000ffffffffffffaa88ffcc000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffffffaf0ff00f00000000000fffffffffffffaf0ff00f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffff0f0ffccf00000000000fffffffffffff0f0ffccf00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffffaf8ffccf00000000000fffffffffffffaf8ffccf00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(4, 68), (12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 68), (64, 96), (72, 76), (72, 104)]
def r1sG : List Nat := [4, 12, 12, 32, 36, 36, 40, 40, 64, 64, 72, 72]
def r2sG : List Nat := [68, 44, 76, 96, 44, 100, 44, 104, 68, 96, 76, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79217050804292, 79319660250208]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

def isoMv_114 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

def isoMv_120 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_iso isoMv_120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

namespace S_109
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (32, 96), (33, 97), (36, 44), (36, 100), (37, 45), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (64, 68), (64, 96), (65, 69), (65, 73), (65, 97), (72, 73), (72, 76), (72, 104)]
def r1sG : List Nat := [4, 5, 9, 12, 12, 13, 13, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 64, 64, 65, 65, 65, 72, 72, 72]
def r2sG : List Nat := [68, 69, 73, 44, 76, 45, 77, 96, 97, 44, 100, 45, 101, 44, 104, 45, 105, 68, 96, 69, 73, 97, 73, 76, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [71524781154372, 71627392494688, 71524714038345, 79217067641156, 71627862256708, 45136908141612]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb16a6a8d
  | 5, 0 => 0xbab1f136acbe758074434ece25001bc8
  | 6, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc000000cc000000cf3000000330000003300000033008888000088880000888800008888000000033330000000000003333cccc000000000000cccc00000003300000022000000330000002200c0c00000c0c00000c0c00000c0c3333000033330000000000000000
  | 0, 1 => 0xcccc0000cccf333000022220000333300002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x936155836105315705615405
  | 6, 0, 0 => 0x361505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f0fc1f0781f07332cdfe007f00ffc00078190003cf7fe0000
  | 0, 1 => 0x3fffe39ffe6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x170ac1f47a9f0f332ccda005792ffd4547a9b1157cf7ff55d7
  | 0, 1 => 0x154517dffee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xce06159480d9b6207abcb1bf6f2d88bc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 7 := by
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

theorem low_109 : Lower dom_109 roots_109 goal_109 7 := S_109.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 64, 68)] (by decide +kernel) (by decide +kernel) low_114

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4040404040404040404040404040404, 48, 50)] (by decide +kernel) (by decide +kernel) low_120

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x10101010101010101010101010101010, 40, 44)] (by decide +kernel) (by decide +kernel) low_120

def isoMv_115 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_115 : Lower dom_115 roots_115 goal_115 7 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

def isoMv_121 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]
theorem low_121 : Lower dom_121 roots_121 goal_121 7 :=
  lower_iso isoMv_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109

theorem low_111 : Lower dom_111 roots_111 goal_111 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccc0000cccc0000cccc0000cccc, 65, 67)] (by decide +kernel) (by decide +kernel) low_109

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 64, 68)] (by decide +kernel) (by decide +kernel) low_115

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 48, 50)] (by decide +kernel) (by decide +kernel) low_121

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x30303030303030303030303030303030, 40, 44)] (by decide +kernel) (by decide +kernel) low_121

namespace S_126
def pairsG : List (Nat × Nat) := [(4, 68), (6, 70), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 50), (18, 82), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 50), (34, 98), (36, 44), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 56), (48, 112), (52, 54), (52, 60), (52, 116), (64, 68), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [4, 6, 12, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 48, 48, 48, 52, 52, 52, 64, 64, 64, 66, 66, 66, 72, 72, 72, 74, 74, 74]
def r2sG : List Nat := [68, 70, 44, 76, 46, 78, 80, 50, 82, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 50, 98, 44, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 50, 56, 112, 54, 60, 116, 68, 80, 96, 70, 82, 98, 76, 88, 104, 78, 90, 106]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [81493417025604, 72662897542224, 81587704972384, 79285803967044, 81493350309968, 81527776763972]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x77c76deb6d2b30af4900c2cb4121a499
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab11111111111111111111111111111112aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaaaaaaaaaaa22222222222222255555555555555550000000000000000
  | 0, 1 => 0x2aaaaaaa800000002aaaaaaad5555555555555555500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4326906548260675432665432106
  | 7, 0, 0 => 0x5432606
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffffffffffe38038e6ccdb2000fffff00000000fc000fffc0fc003f00ff03c000e00f8f0e3ffff038e6ccdb2fff0000000000
  | 0, 1 => 0xfff00000ffffffff03f00ff03c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6db6a55494e38278e6ccdb2924fffff55494492fd242fffc0fc04bf28ff03c249e09f8f0e3ffffb7cf7eeffbfff92495aab6b
  | 0, 1 => 0x6db00000aab6bfffdbfbdffb7f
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
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74d37497c9c9dcc0d1a17fd5a88afe4f4e777b35663134806914e06d241007ca6d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x27416
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
def pairsG : List (Nat × Nat) := [(3, 67), (4, 68), (5, 69), (6, 70), (7, 71), (9, 73), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 68), (64, 80), (64, 96), (65, 67), (65, 69), (65, 73), (65, 81), (65, 97), (66, 67), (66, 70), (66, 82), (66, 98), (72, 73), (72, 76), (72, 88), (72, 104), (74, 75), (74, 78), (74, 90), (74, 106)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 9, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 64, 65, 65, 65, 65, 65, 66, 66, 66, 66, 72, 72, 72, 72, 74, 74, 74, 74]
def r2sG : List Nat := [67, 68, 69, 70, 71, 73, 75, 44, 76, 45, 77, 46, 78, 47, 79, 80, 81, 50, 82, 51, 83, 84, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 50, 98, 51, 99, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 80, 96, 67, 69, 73, 81, 97, 67, 70, 82, 98, 73, 76, 88, 104, 75, 78, 90, 106]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [71636652016707, 71653462393952, 47447599039532, 58408355192882, 81493350302800, 79285820670788, 58459457465400, 81587721814880, 81532088508484, 71602292278339, 58442714927154, 47413392329772, 45308705326124, 71696413569632, 81480482440272, 58459895189560, 46309585208364, 43015345295410, 72662914384720, 43015192797228, 81527793599300]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 68
  | 7 => 637
  | 8 => 412
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd41cc5a9c6a10053210bf5c71cbcf2e0
  | 6, 0 => 0xf1c3d049ea4b25b8e942b744e8a01bbedf4548b4dea2c776dd90ea33c968cc95c3018d04c1ad3afdbeb28a1dbc171f8bbb3ff649b62dd9fcb558db85b3a87088ac69de969ff517ce9f93406b9eeacebc9e0d3c669c6f6cd59a266689948665b08ef2907e8693314784bc536281f87e177fe631fe7f5289b47bd9a4037b9e6a037a0fe6e77379725e6df0d4c36decb17c65b44e5960e85f0a6011e76f5c305762594311d451fca1044ded72124cd7147e48599ce04223cac23f111a3b3a8c391a3a70f3bd36add573360c98b435e641c732a0926e326051b031c6fab5237276cb205faeac1f0a3c9718d9ded111d47ec00e606b250d3cf79f0a6fd177094fce9f
  | 6, 1 => 0xfee04a8dfc557e7bfad26babf3c96089
  | 7, 0 => 0x1abab8251a9649ed1a3cd7d11a364f4719a027c11930386b190d62d618f54d5418b82046185335d2181272f7179f56e0175f864b17496375166030cc15e1007b152e33751515ef1014e9bf2213b0aa69137d159a13525e1412a45baf11b2c035115dfe3110f0ded710d0e74110c61fff10c2f50510b361a1107ee1450f944e600ee2c0970e3a65150e262e370d9438bf0cea597a0c22cb6f0b37ca880ac3c2f00a731c6f0969881f091491cc08ae8b7408439c0e07f0224907b3f6a5075d989807392e7e0703f3cf067e8d7005856809053ecb6c046c56c7043d1c7b03e2399001f8293001d9bbc60187ef960184448501701e9d00bd337000b9ea4b00a61875
  | 7, 1 => 0x367e9fd2366f70bd3652973f35e053f135aeeea3357a787a34dbcbf6347d704f33c7430733754981335929dd32c545dc328181fc31ebeeef317ba95930e4f3ac2f6a5a242f6984fa2f54374e2f3496002f30353c2ddee2702ce16d0d2ca18c992bba257a2b87e9732adb17f52a994cca29f2bae429e3487529c92c4f29af40fd299da084290b1ed12904cf25282ad52b26fe60752634f4c4260419142579799f251ff9a0246cacb824582867243819472409cb5223daaaca237db9712248501022340cba21e866892141864720ae554020a9d5a32039438d200418631ffdbfd21fb8a6361f83d1e61e2d3a7e1e15127d1df8bd821c71e4881c1b4f211b8667f2
  | 7, 2 => 0x4d6c88044d58c6b54d32f97f4cdeec904c83a5fa4bfc563f4bda97b44b94d3bc4b4d97c54afb74aa4adc668a4aa16710498c6bec491308d948471d16483633aa48171bd14800f8fb46eb99b44575c7ca446036eb4434ab20442856a0439c06ff436df6ca434e2aa443438258428bfec142870bdb4283469f426d23c94234e40241ee1c4e41eaaf0b41c1df4a417fc0944141bd05412677a8411993224002d3a33f8ec7693f61959f3efdd7d53ef440913ec585cf3ea0d5ee3e64f3fa3e14c40d3e0eeced3de670753c09677a3b1ec6503af7f12a399419c33943548b3904278738ed7a2d384b60d237f4ccb337c37a0f377e238236e1106436c2c61036ae2358
  | 7, 3 => 0x64271bc163d7187c63686534630a18df62d9b3b16252acaa61d0533a618ded4660fcf78960c2b5c85ff310fc5fd7cb9f5fa1511e5f8e52905ec767eb5e0501665dff6d5a5ddd122b5d358d865d1cf2565cbea6015c619dc95c13b8715b427a685b2f385c5b192a585a9addfb5a3f1ea55a25d20559e6eac659b96e7759091d7258990b0c586e969a57bccfd857b3b76855645e6454adaf95548e528e53da5f2753580fea530a146a52f0f79352e18ab5528bd74f526be109521ad36151bb169f515c6a365127d96850ffbcde50703bbc5009142e4fdab0ff4f8194784f3b394e4ef1aff64eddeff44ec9c2a14de81f684dce60824db3d8414d974eeb4d7ce0cc
  | 7, 4 => 0x7ebd748f7eb7a5447e9c5fe77e6409c47e5bbcb07d0d2faf7cc401a27caee35a7c8e66227c09507f7bd4fcb57b643d287b32b7c17b32273d7b205a2c7b08434f7a513b99798cf91f796f777578af36c178975718787d85aa786ac26e77f5cd54775e60db75f567b075b76272754e146e7546423074871450744c28c07447234b73dba24373a2ad4572dac8d2728b6a447263c3e3725c1e6271bb686171aa5a76708c04e0706079156f6568216ec573236e93a4626de78ef06dd47e7a6dd17aba6dc9e4816d41c33a6cf2899a6c79c3e76b5e63d26b34f9f16af45aa56acca3e36ab608506a409202694200a46747949566e9484066b815de66028f3c643aed97
  | 7, 5 => 0x9dfb63cf9d68ba619d16f8909cc802e89cc457d79c2486ca9b92527f9a89a3539a1ae87b99ffa31e99f0740999d39a8b984822e496c84868962e608695bef7c69546dfa1944352c793fd4e3493a294989254013c91e919b991d10b0191a80fb1919a97cf917a4b4e91594fe8913fc5b2908c724c8f967dc68ef38f198eb62a0d8dde53a18dc931fe8d3a47a58c85d2718be6761c8ba7fbe18ba4d5568b4ea12b8b34b76589b5f810895afd8988f805f5883da61f880cee86880948ff875bae1686d2dcde861c2e0f85ab3a86856969d58505c938848b0e3d847892e483bc0cd483ad5b2583779b3f809451947ffcc4f07f708b5d7f570ff07f363b107ecb9a33
  | 7, 6 => 0xb78a7264b77241e9b75b6273b739b4d9b72bcdb7b6d3c395b5e996d6b5e60bd4b5af351fb5371cfab530286ab50ca888b430c5d5b42f5aa3b3bb917db30c7f63b2df2d80b2b73e45b24ac5edb21c0fe5b20a6775b1f69d32b13fee63b0eb5c7fb0560262afdf39f1af9c5338af7c2f46af750a15ae41a896ae399f34ac82173dac65e7a8abbef497ab74cbc3ab4565dcab1e6490aa660666a9e134e3a7d15241a7a959eca79f75eda75ba966a71d0a4ba6eefa16a6addebba56f79faa500c3e0a4dddfcfa4c2c051a49337c9a3eec838a36ba4d3a30fcab5a2d4b0bba1bba7cca1134c319fc3045b9f7181e09ef1b5419eddb0b79e9fc99c9e2701e89e034139
  | 7, 7 => 0xcf64d7cccf007eb0ce85770ace529c19ce4da72fce45ef90ce26e691cdc1954ecd2f2893cd2dcdf1cd19a312cc88d239cc669e25cc432170cbc6fe9bcbaf31f0cb84bd7ecb37e1d1c941ff93c8c84686c873b82fc7778c84c748471ec6db6c58c6ac3bd8c61b2b47c5eadf37c5e19e93c5d810bac49fd20fc4449004c3875499c3246cf4c2cd0c77c1dcdf04c18604b2c17e92afc0f11e14c0c99b53c0ad224fc0026716bfd1185dbfc350b4bf5c3e7dbda6d551bcb84041bcb49530bc9cfae4bc8a20bebc819999bc7cbc86bc464da1bc21c0afbc1a0e58bbc3745abb3dd324bb34bab4ba8d4357b9f711bab9a18576b8c43766b89a4bd5b87b23b3b80069d2
  | 7, 8 => 0xe5f107d1e5abbc3ae4205b86e3b08f7ce3873068e238a890e20e9720e1e899f6e106b178e0b5db1ce0a04c60e08e32fbe08672f7e02fe6a6deea4e4adeb3bb0dde50faa1dd17d239dce9a11cdc81d057dc71d6f2dc668afadc3351e5dc198727dc185a64db357291db2e107ddb2135beda656d29d988d2ead92a8695d8708d07d860e58bd7bd0ddcd7835ce7d74b9fccd73642d7d723b091d6e6c563d66a4724d64c5e49d6159a45d5fe0f03d5dd21aed48e1c56d411b917d40d082cd3fd2036d3e1dad9d3e17c61d39f0defd295f810d28a48fcd168923cd15ac8aad12fb3d4d0dc7e4fd0af28cfd0563805d0463fbbd045cd86d01ebc8fd01e5080cf765337
  | 7, 9 => 0xff68985bff3d0c90ff034b2ffcead502fc792c06fc56c853fbc92630fbb119f0fb9fd784fb5e3d05fb44f4a7fb0084e5fa7ee474fa7e6a0efa06cc4ff9b12052f9a9375ef9807218f91d257df8e60afef874c9fbf800df15f7aedcd5f7ae3510f78595cbf6be1b59f6941e5cf665e77af5ef30d3f51b9b1bf4959a9af44badfaf3d24e53f32aeefaf27eb5ebf06eead0effb71ffefd70c9eeecfa477ee5ea42fee573222ee163b0aedb1d2a7edae57cded0991efecf101e3ec3abf8bebb707f5eb477ce2eb27efb9eaf44f31eab89a10e9d2a346e9c4ab8de95de944e8f75c4ae87fa702e80c1189e7d97a98e6904ae3e5fd3d0d
  | 8, 0 => 0x20d53b2f20d44a152073dbac1f6c42e51f598dcd1eb998df1cf51ab41bff427b1b2e88f71b2c93f61a80a4a91a69146e19d9378519adf71319056fde18f6971718d249fc179e925316a9a7d61634e8be15c9f8f4155b1ffe14e4c638144d75e413e03d4013b9b29913b0aa6913a622901398ef5013525e14127e08431212504611d6327b11aa665d1147512f1134d98b10cf47f7100673930fd78a7a0f4b63b70e5087eb0cd5cba30ab35a530a7b81a90a6e173a0a4627ff090539cd08ff991c07e8d250072f7f9a0703f3cf06f85203048b09aa03adfa42039fa6b50335e21d02b2e7c0029f3d030207384501701e9d015fae6701203cb500e40cbc009a68d5
  | 8, 1 => 0x4747e7a8460f732745c4a49d451c491b4210a9cf41cdcf1041bf3ebf41533fe14129e34b40cb00523fb6052e3fa2db913ea9d6383e70b6583c72e43a3c47a3c83c44578e3bef7fd43b6203c23b20111c3ac240543a3de66b39a40a0838fa1ff638b59803379bce5137839df33758d8c1351f28e73517af4534a6bbf3340a2dc333fa8a6f32a3cb593271372f3158e5f730be63352efb36e42eeb9d9e2ee480802ecb0af82ecb07db2eb4e17b2de250752d137bb42b7606152b61d0852b1fd4852adb030f2a4383fa292cd5a028f77bf6283e12892770017727335ae82629e4ba2603f20d25cf8ed225050bbd24582c8422cbe4a522643afd224ab55921f21be5
  | 8, 2 => 0x7433b9e774202eff73f2d57473d6544573254b11731551ac71d18b37712e11c77108e7e3705be07b702538916def1a866d7021b16ccba2d86c2af9786aa09af06990f25067fe436467c3833566e9ba7566a00faf6633c4bb65c297b665a3f96a63457f726252acaa619d587e61437d3a5ffebdc45fcb7c025ec4e5225e10b92b5d220a4f5cf92bd15b104e755b0a368f5aec5f875ad63cb1595bcad858afec95582b812f5709eed656bc14ea561caa3e535bbafb53580fea5320374052f4ce405193eedc4fd860234f3dc68f4ef8d9b44d7b386b4d2c78994c52afd94beff0934bda97b44b8cf7014b7de2204982a83a48c49ed0485d335647aa8650479eb2bf
  | 8, 3 => 0x9953801d98a02c33986b230f9856c76d975d65059749932f973ed5bb971b78fa93ef512a9315886a92fa430d924c0e44919acc22916cbbed9121e4c8904481bd9016997d8d8d8c8c8d3fc2168d0962348ca08ee28b46ae338af104c38abc432d8a31c075891d8b73887d9a7e878f7c00874219ae873a781287229b29867a87588679d8ee85d3cf8784554d6183eba4b28379858d8335bccb8319792382912c53815e91d78108163e80bf2f2980761e008059a252802e66107f4e6f717ee8f9c37dc3de7e7caee35a7bf5a68f7b6994847b0410d47a915ed17a2aab2279eac4a478bbf1df781bbe887761408c77180559770394487656ba3b75ae762f75a33844
  | 8, 4 => 0xc5abd254c57678aac4c3a943c24a4dcbc2054b3fbfa849dfbf6fd654bf45b7d7be9151c1bdbf2075bda79e73bcfc50b1bcfa3e40bceb6dddbcd86f7ebca76cc7bb6cf243ba7e2584ba5dd02cba193071b917cd8fb88be143b816bc4ab7f3667ab7687b7fb6e81122b4125d4eb3a73663b2eae545b2de2e72b270e6dfb1b9b89cb1835a13afb0dd90ac857047ac6a2aeaabd1ae2faba938e9aa83b7faaa2928b5a86d7689a7699ab9a7451c10a7325707a707e295a6132c8fa5bb94fba5863b51a4dddfcfa44f8f04a2bcd0bba23a47c4a22ad984a0580e3aa01ea3699fdffdca9f7083209e80c2f39d74f3089c8471599a1ae87b99f35381999d40fd99563c29
  | 8, 5 => 0xec02065ceb96dffcea7dd9e1e9ece1f0e8083267e7b46f4be7489cb8e6c9add1e6b6c017e646e807e56d3d5be548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e144e1cae0ad28e6dffc3c88dfb16006deea97d0de2301cddbfc84aadba22175db9cc1d4db6181a4dacbd15ada67937eda3f81b9da117184d9b0c9aad92f797bd8233b4ed7e537bfd7db7475d7575791d64c5e49d6324223d60cd6cfd4f48d21d4029aa7d289d360d1c2410ad157a9bfd134612bd051f780cfe6cf45cf7e006acee4c0d7cdfdc547cd8669b3cd75390ecd3d5fe9cd1d64afcb0bf4d2caada87dca5fb61aca30b375c9a9074bc93813c2c9317ce4c8056c20c74fc98c
  | 8, 6 => 0xfe1aa226fcfd74c7fc53be82fbd7cab9fb615ed6fa3b72c5f7e6fda7f7e6f7f4f7705476f6968bb6f5d284e5f52ca743f4e5aef1f4d26aa8f4a87c20f3efffe7f2d80fa1f2301733f16dda4df0c94cbff02010b5efd70c9eefac982cee604a92ee5c5056ee573222ec49cb77ec489f2b
  | 9, 0 => 0xf7e6f7f4f1b3c92fd54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2be137c31b777c4cfb398956ead4d2290aa83b7faa4f402a5a11191f4904481bd867a87587be7163e6aa6156163e0daa35c4f4d0e5c19f3644d8b8bdc4328eb013dd5d1c136c21e2330be63352efa42272a92cbe429b9032419d9378514675938120d0f3e0ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccffccffccffccffccffccffccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccfac8ffccfac8ffccfac8ffccfac8ffffffff00000000ffffffff00000000ffffff00ffffff00ffffff00ffffff00fffff0f0fffff0f0fffff0f0fffff0f0ffccffccaa88aa88ffccffccaa88aa88ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f000000000fffff0f000000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccfffffffffffff0f00000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffffff00000000ffffff0000000000
  | 0, 2 => 0xffff0000ffffaaaaffff0000ffffaaaa00000000ffffffff00000000ffffffff55555555555555555555555555555555000000ff000000ff000000ff000000ff0000000000000000ffffffffffffffffff00ff00aa00aa00ff00ff00aa00aa00cccccccc88888888cccccccc88888888ffffaaaaffffaaaaffff0000ffff0000
  | 0, 3 => 0xffffffffffffffffffff0000ffff0000fffffafafffffafa0000000000000000ffffffffaaaaaaaaffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaffff0000aaaa00000000ffff0000ffff0000ffff0000ffffff00ff00aa00aa00ff00ff0000000000cccccccc88888888cccccccc00000000
  | 0, 4 => 0xffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00fffffafafffffafafffffafafffffafaaa88aa88aa88aa88aa88aa88aa88aa88fffffafafffffafaffff0000ffff000000000f0f00000f0f00000f0f00000f0ffffffffffffffafa0000000000000000
  | 0, 5 => 0xffff0000ffff5555ffff0000ffff5555ffffff0000000000ffffff0000000000ffff0a0affff0a0affff0a0affff0a0affffffffffffffffff00ff00ff00ff0000000000ffffffffffffffff00000000aa88aa88aa88aa88ffccffccffccffccffffffffccccccccccccccccccccccccffccffccaa88aa88ffccffcc00000000
  | 0, 6 => 0xffffffffffffffffffffff00ffffff0000330033557755770033003355775577ffccffccffccffccffcc0000ffcc0000fffff0f0fffff0f0ff00f000ff00f000aa00aa00aa00aa00ff00ff00ff00ff008888888888888888ccccccccccccccccffccffccffccaa88ffccffccffccaa88ffccaa88ffccaa88ffccaa88ffccaa88
  | 0, 7 => 0xffffffffffffaaaaffff0000ffff0000ffffffff0000000000000000ffffffffffffffffaa88aa88ffffffffaa88aa88ffccffcc00000000ffccffcc00000000ffffffffaaaaaaaaff00ff00aa00aa00ffffffff00000000ffccffcc00000000fffffffffffff0f0fffffffffffff0f000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 8 => 0xffffaaaaffffaaaaffffaaaaffffaaaacccccccccccccccccccccccc00000000ffff0000ffff0000ffff000000000000ffffffff0000000000000000000000000505050505050505050505050505050500330033003300330033003300330033ffffffffaaaaaaaaffffffffaaaaaaaaffff5555ffff5555ffff0000ffff0000
  | 0, 9 => 0x33333333333333333333333333333333fffffafaaaaaaaaafffffafaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f000000000fffffffffafafafafafafafafafafafaffffffffffffccccccccccccccccccccfffffafafffffafaaaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccffccffccffccffcc0000000000000000
  | 0, 10 => 0x55555555ffffffffffffffffccccccccccccccccccccccccffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000555555550000000055555555ffffffffffffaaaaffffaaaaffffaaaaffffffffffff0000ffffffffffff0000fffffffffafafafafffffffffafafafafffffff0fffffff0ff00ff00ff00ff00
  | 0, 11 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffaaaaaaaa0000000000000000ff00ff00ff00aa00ff00ff00ff00aa00fffffffffffffffff0f0f0f0f0f0f0f0fffffffff0f0f0f00000000000000000ffffffffffffaaaaffffffffffffaaaa00000000aaaaaaaa00000000aaaaaaaa
  | 0, 12 => 0xffff0000ffffffffffff0000ffffffff05050505050505050000000000000000fffffffffffff0f0fffff0f0fffff0f0ffffffffffff00000000000000000000ffffffff00000000ffff000000000000fafafafafafafafafafafafafafafafa0f0f0f0f0f0f0f0f0f0f0f0f00000000ff00ff00ff00ff00ff00ff0000000000
  | 0, 13 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaafafafafafafafafa0000000000000000ffffffffffccffccffccffccffccffccf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a000000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaa8888888888888888ffffffffaaaaaaaaffaaffaaaaaaaaaa
  | 0, 14 => 0xfffffffff0f0f0f0fffffffff0f0f0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00fffffffffffff0f0ffffffff00000000fafafafafafafafafffffffffffffffffffff0f0fffff0f0000000000000000000005555000055550000555500005555fffffafafffffafafffff0f0fffff0f0ccccccccddddddddccccccccdddddddd
  | 0, 15 => 0xccccccccccccccccccccffffccccffffffffffff00000000aaaaaaaa00000000ffffffffffffaaaaffffffffffff000055555555555555555500550055005500aaaaaaaaaaaaaaaaaaaaaaaa00000000fffffffffffff0f0ffff0000ffff0000ffffaaaaffffaaaa0000000000000000fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 0 => 0xffff0000ffff0000ffffffffffff00000000ff00ff0000000000ffffffaaaaaaaaaaffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fffffaaaaffffaaaaffffffffffffffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0fffffffffafafafa0000000000000000
  | 1, 1 => 0xffffffffffffaaaaffffffff00000000ffffffffffccffccff00ff00ff00ff00ddddddddddddddddcccccccccccccccc555555555555555500000000000000000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaa00000000555555555555555555555555
  | 1, 2 => 0x55550000000000005555ffccffccffccffccffccffcc00000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffccccccccffffffffccccccccfafafafafafafafaf0f0f0f0f0f0f0f0fffffffffafafafaf0f0f0f0f0f0f0f0a0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaff55ff55ff55ff55ff00ff00ff00ff00
  | 1, 3 => 0xfffffffffff0fff0ff00ff00ff00ff00fffffffffafafafaffffffff00000000ffffffffffffffffffccffccffccffccaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000fffffffffffffffffffffafafffffffffffffafaffff0000ffff0000ffff0000aaaa000055555555555555554444444444444444
  | 1, 4 => 0xffffffffffccffccffffffffffccffccaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f000000000000000000000ffff0000ffff55445544554455445544554455445544ffffffffaaaaaaaacccccccc88888888ffffffffccccccccffccffcccccccccccccccccccccccccccccccccc88888888
  | 1, 5 => 0xff00ff00aa00aa00ff00ff00aa00aaf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffffffff00000000f0f0f0f000000000fffffcfcfffffcfcccccccccccccccccff00ff00ff55ff55ff00ff00ff55ff55fffffffff0f0f0f0fffff0f0f0f0f0f0ffffffffff00ff00000000000000000000000000fafafafa00000000fafafafa
  | 1, 6 => 0xffffff00ffffff000000000000000000aabbaabbaabbaabbaabbaabbaabbaabbfffffffffffff0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffffffffffffffffaaaa000000000000000000005555000055550000000000000000ffffffffff00ff00ffffffffff00ff00
  | 1, 7 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ff00ff00ee00ee00ff00ff00ee00ee000000050500000505000005050000050500000000555555550000000000000000f0f0f0f0fafafafaf0f0f0f0fafafafaffffffff00000000fffff0f000000000
  | 1, 8 => 0x88888888aaaaaaaa88888888aaaaaaaaff00ff00ffffffffff00ff00ffffffffffffffccffffffccccccccccccccccccffffffffffffff00ff00ff00ff00ff00ffccffccff88ff88ffccffccff88ff8800000000ffffaaaa00000000ffffaaaaffffffffffccffcccccccccccccccccc55555555555555555050505050505050
  | 1, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000fffffffffafafafafffffffff0f0f0f0fffffafafffffafaf0f0f0f0f0f0f0f0aaaa0000aaaaaaaaaaaa0000aaaaaaaa000000005555555500000000ffffffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffff
  | 1, 10 => 0xffffffffffffaaaaaaaaaaaaaaaaaaaacccccccccc88cc88cccccccccc88cc88ffffffff55555555ffffffff0000000033333333222222223333333322222222fffffffffffffffffffff0f0fffff0f0ffffffffaaaaaaaaffffaaaaaaaaaaaa00000000050505050000000005050505ffffffffcccccccc0000000000000000
  | 1, 11 => 0xfffffffffcfcfcfccccccccccccccccc00000000333333333333333333333333aaaaaaaaaaaaaaaaafafafafafafafaffffff0f0fffff0f0fffff0f000000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff00000a0a00000a0a00000a0a00000a0a33333333333333333333333300000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 1, 12 => 0xffffffff00000000cccccccc00000000ffffffffffffffffaaaaaaaaaaaaaaaaff00fa00ff00fa00ff00fa00ff00fa00aaaaaaaaaaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa000000000000000000ff00ff00ff00ff0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 1, 13 => 0xffffffffeeeeeeeeffffffffeeeeeeeeccccccccffffffffccccccccffffffffffeeffeeffeeffeeffeeffeeffeeffeeffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000ffffaa88ffffaa88ffffaa88ffffaa8855555555555555555555000055550000ff00ff00ff00ff00ff00ff00aa00aa00
  | 1, 14 => 0xffffffffffffffffeeeeeeeeeeeeeeeef0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffaaffaaffaaffaaffaaffaaffaaffaa000000000f0f0f0f000000000f0f0f0f00000000000000005555555555555555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffff
  | 1, 15 => 0xff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000fffffffffffffffffffffafafafafafafafa00000000000000000f0f0f0f0f0f0f0fffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffff00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaa
  | 2, 0 => 0xf0f0f0f0fffffffff0f0f0f0ffffffffffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffffffffffaaffaaffffffffffaaffaaffffffffffffffffffaaffaaffaaffaa00000000000000003333333333333333fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 1 => 0xffffffffffffffffffffffffccccccccfffffff0fffffff0fffffff0fffffff0ffffffccffffffccffffffccffffffccffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x7034180b05025800080101c0c00500010060202801400040180802005
  | 6, 0, 0 => 0x1006020388c00c0002008440c0580180004080301621003000080d0603c1620600010041f0602c3cc000e834181c05801800040106c180b00300008010603c34006000101a190786000c000105c180b0b0018000208030161600300008020801c180060001006020385400c00020080e060a0018001302034240f08b00008030801c1e006
  | 6, 0, 1 => 0x4c080d180301ec00020085e0c058018000d0903c2216003000082e0101c0c006000105a0c0588400c0002034022c07801800080681c1e06003010040d0602c14097000ac1a0c0782c0cc00098101a2a0603d80027130301e29033000080d140301e0060009c4c250782c0cc0006804180f0b001800040189004070030002604018080e066
  | 6, 0, 2 => 0x1c8381a0c0580012e000200c680b03001800040104016380030381a0c05818000a70000c04070305800c00020dc04070300180004068301e360030003a0d0603c52006000741a250782c00c0004008180b0300180004010d41806003000080d038d00c006000101a33078c800c00020081a0c058818001d130301e0b003000080d188301e006
  | 6, 0, 3 => 0x1004400602c00c00020087e0c058018001302034660f193000080d150301e00600034180f058187cc00098101a010603d8000d180301e1600300008030101c0009600010040d0283000c001e834780c078018000401034020c003000080d038ec1e0060001006070308400c000200c1a01078018001302008200c05b0001a3a0603c46006
  | 6, 0, 4 => 0x9c1a250e02c0cc0002034602c0780180004018080c420030008204018080e006
  | 7, 0, 0 => 0x101a0c2603c16007000101a0c078a40c007000101a0c0792c0c007000101a0c0782c9400700010480d0602c42007000101a0c079240c487000101a071603c0c487000108e0d0603c840070007408020683016007000101a0f230187000700010180f031083400700104180f058682c007000101a250782c0c0070009c8a0c0782c0c4470004c080d0602c0c2170004c080d0603c16437
  | 7, 0, 1 => 0x4c080206830160970004c080d06070160670015c080d0603c16007000101a071603c00097000105e0d0603c1600700074080d0782c70007000101a0c079580c007000101a0c05954a800700010a6260603c16007001483a0d0603c160070014408020683016007000101a500782c0c00700074080d0603c9e007000109c0d0603c160070004c080d0613416067000105c0d0383c0c007
  | 7, 0, 2 => 0x4c080d0603c9e097000100e0c07854340070004c080d3003c16067000101a0c0782cbe0070009c1a0c0782c2a44700178080d0603c16007020081a0c05818005a8000101a070603c005d700164080d2e03c160070010408260603c16007000101a0c2d82c0c5a70004cb204068301e0b70009c1a0c2682c0c44700000080d180301e00600010180f05868a80070004c080d0603c16587
  | 7, 0, 3 => 0x34180f059a42c0070014808100603c16007000101a680603c1600700008ce0c058182c007000101a0c0782c00667001041a070603c2c0070004c080d0782c7009700010ca0d0602c0c00700034180f05858005d7000103e0c0782c0c6470001004630602c0c0070004c080d0603c8c0670009c1a0c3103c164470009c1a0c0e02c0c44700034180b0a9542c007000101a0c05818c2007
  | 7, 0, 4 => 0x101a6c0603c0c0070004c3a04068301e0b7000301e0b0d058b00070009c1a0c079180c447000101a0f088187000700034180f031082c007000201a0c0782c0c00700030c40f058682c0070009c040d0602c0c44700148c60c0782c0c007000101a350603c0c00700104080d061ac160070009c1a600782c0c447001a84e0d0603c16067000301e0b0a8682c00700034180b2a858b0007
  | 7, 0, 5 => 0x104080d0603c52007000101a0c079c0a80070004ca204068301e0b7000101a070603ca8007020081a0c05818000a80004c084706830165570009c1a0c078189e447000101a6f038301e0070017826040683016557001b8080d0603c160070009c1a0c0e02c0c00700010040d0602c006d700104080d1283c160070004c080c05818aa1a70010408020682c7000700178080d0603c64007
  | 7, 0, 6 => 0x104c0c3103c1600700010041f0602c0c737000104c0c0e02c0c007001d02604068301e0b700034180f05858a8007000105c020602c0c007000101a0c2d82c0c737000101a010603c0c007000101a0f058e0e4007000104c0c0782c2a0070017826040603c161a7000101a0c079c00c00700010e20206830160070009c1a0f058187044700104080d0793c70007000340e3a0603c0c007
  | 7, 0, 7 => 0x4c080d0603c162370004c080d0603c220670004c080d0603c167b7000106e0d0383c0c00700010f40c0782c0c007000101a0c05954007970011c1a0f058e02c0071c810040d0602c00098000340e0c078542c007000101a0c0782cf00073b810040d0602c0009800164080d0903c160070003c16061c0682c00700010040d0602c001e7000101a071603cec007001d41a0c0782c0c007
  | 7, 0, 8 => 0x104c0c078189e007000083e0c058182c007000101a0c0782c008070004c0824068301e0b7000101a0c079fc0c007001041a0c0782cfc0070004c820401034180b700010200d0782c70007000340e0c07858b0007001f4080d0603c1600700104080d038b01e0070001004260602c0c0070000c1a07078182c00700010041f038300c007000108a0c05818aa007000101a0c0782cf8007
  | 7, 0, 9 => 0x104c0f0581870007000101a0c1a02c0c00700208080d0603c160070004c080d0603c167270004c08070603c0c1a7000100e0c0788c34007001782604068cc1e0b7000081a07060182c0070004c8204068301e4f70009c1a0c0782cf6447000101a2c0781884007000101a12078189e007000101a0c07a0416007000101a250782c2a007000101a2c0782c0c48700010040d0585470007
  | 7, 0, 10 => 0x101a0c3103c52007000101a0c0e0a40c007000110a0d0603c1600700010180f0590c34007000101a0f0a93c70007000101a0c078a42a0070004c080d0603c166d70004c08470681c180f70004c82040683c16387000101a0c0782d0800700104080d07844700070004c1a0c05818aa1670017826040681c180f7000101a253103c16007000101a250e02c0c007000101a0c0581906007
  | 7, 0, 11 => 0x101a0c4483c160070001004670602c0c00700104080d0603ce000700034180f059d82c00700010184d05818340070000008020803016006000101a0c0782c005d7000101a0c0790800097000101a0c0782d1000700010180f058190e00700010040d1282c0c0070004c8e0d0603c1616700178260d0603c16167000101a074303c0c0070004c180f0581834167000101a0c2607016007
  | 7, 0, 12 => 0x109c020683016007000101a25078189e00700034180f05a442c00700010040d060a40c007000f4080d038301e00700164080d0602caa007000101a900782c008c700104080d008301e00700010040d0602c94007000108e0d06134160070004c0810068301e0b70023c080d0603c16007000101a8e0782c0c007000101a0c07a34008c7000101a0f0581916007002282604068301e0b7
  | 7, 0, 13 => 0x4c080d0903c16067000101a12078440c0070004c080206830c40b70004c08260603c16067000108e0d0607016007000101a0c0e02cbe007000101a07008301e0070004c08020683016157001041a0c0782c2c00700010181c0581834007002503a0d0603c16007000101a070603c00797000101a071603c2a00700010040d0624c1600700010040d2802c0c007000101a0c4903c16007
  | 7, 0, 14 => 0xc040c058182c007000101e0b1c06800097000101a07060184200700010040d0602cbe0070017808020683016007000106e020602c0c007000108e0d3003c16007001040802068481600700114180f058182c007000103e0c0581842007000101a0f148187000700034180f05a542c0070004c080d0603c2a4f700034180f058580079700010c00f05818340070004c8204068301e117
  | 7, 0, 15 => 0x34180f0590c2c00700034740c0782c0c007000101a0c0797c9e00700178080d0603c9e00700010060d0383c00097000101a0c0782ca8007000101a0c0782d2e00700104080d0903c9e00700074080d0602caa0070009c4c0c0782c0c4470004c1a070603c0c167000340e0c0788c2c007000101a6f0603c16007000101a960603c0c00700010040d038b00c0070004c080d0782c2a387
  | 7, 1, 0 => 0x20381a0c058180073800164080d038301e00700034180f058193644700268080d0603c1600700010040d038300009700034184d058182c0070010408990603c160070004c080d1283c16067000101a07060700c0070004c08020682c0c38700010041f0602c00097000101a0f0597c7000700178080d0782c7000700074080c0782c34007000101a0c0782d3000700034180b030842c007
  | 7, 1, 1 => 0x9c1a250782c0c4470004c080c0782c34097000101a9f0782c0c00700278080d0603c16007000081a0c05858000970004c080d0624c1e0b700034181c058182c00700010040d0602c008c70004c080d078189e3870004c080d0603c52067000101a9d0603c0c4870001048020682c70007000101a0c0782d380070004c080d0602caa09700144080c0782c340070009c4c0c0782c0c007
  | 7, 1, 2 => 0x1d4040d0602c0c0070029c1a3c0603c0c0070009c1a0c078a40c44700034180f27858000970004c080d0603c16a67000101a0c5283c1600700034c00f058182c007000101a0c0793c008c700010040c058194800700104080d0603c84007000101a070603d46007000101a0c0782d4400700000080d008301e006000101aa10603c0c00700104080d0603d40007001641a0c0782c2c007
  | 7, 1, 3 => 0x9c1a0c05818aa4470004c080d038b01e067000101a071603c4600700074080d038301e007000108e0d2e03c160070004c080d0603c165f70001006021602c0c007001782604068301e0b7000341e0b1c05800097000101a0c1d83c16007000101a0f058e0008c700034180f05859500070004c8204068481e0b700010060c058184200700034180f230182c00700104080d0903c22007
  | 7, 1, 4 => 0x9c8e0d0603c164470009c1a0c0782cbe4470009c1a0c0782c0c5a7000741a0c0782c2c007000101aab0782c0c0070004c082401034180b70009c180f0581834447000107e0d0603c16007000101a0c07ab00c007000101aab0782ca8007000101a0c05954e400700010a60d0603c1600700011540d0602c0c007000101a2c0782c0ca97001dc3a0d0603c16007000101a0c0792446007
  | 7, 1, 5 => 0x10200d0602caa0070004cdc04068301e0b70010408030681c1e007001441a0c0782c2c007000104c250782c0c007000101a0f058195e007001782604068301e3270004c080d038301e09700010800d0603c160070011c1a0c059542c0070001006020602c0009700010180f05868006d700104080f058e034007000101a0c5702c0c007001dc1a0c5682c0c0070003016062a8682c007
  | 7, 1, 6 => 0x10040d0602c005d700010060d0781884007000101a0c5a82c0c0070010408020f830160070004c1a0c0782c2c097000101a0c07ad01600700011660c0782c0c0070004c080d1983c160670004c080d0603c168c7000104c0c078a40c007000101a0c0782c00b27000101a0c0782c00b17000101a0c0785484007000101a0c0588400097002c01a860782c0c007000101a010603c16007
  | 7, 1, 7 => 0x101a070603ce400700010240f0581834007000101a0c0e02c0009700010040d060188400700104040d0602c2c0070009c1a070603c0c447000101a0c0793c005d700010041f0602d2a0070004c1a0c0782c0c16700034180f0588c2c00700034180f088182c00700034180f059ec2c0070004c82040683016557000104c0c05818aa007000101a070603d6c0070010408020681c18007
  | 7, 1, 8 => 0x101a0c0e02c0c0070001c180f030682c007000101a25078a40c0070003418b90782c2c00700010ca260602c0c007001041a0c0793c2c007000101e0b0a8e034007002e01a0c0782c0c00700000080d0903c22006000108e0d0903c16007000101a0f058e0005d7000101a2c0782c0cb77000108e260603c16007000901a0c0782c2c007000104c0c0782cbe0070004c82040603c161a7
  | 7, 1, 9 => 0x34180f058197cbd700010040d0602ca800700104080d5e03c1600700010200d038301e007002082604068301e0b7000101a0c0782d76007000101a2505818aa00700010060d0383c2a00700034180f05858006d700104080d5583c16007000741a0c0782c004470011c1a070603c2c007001041a0f058e02c007000101a070781828007000101a0c0782c00ba700034180f059c82c007
  | 7, 1, 10 => 0x4c080d0602c2a55700010180b2a86800097000401a0c0782c2c00700010041f0618816007000101a0c0793ca8007000108e0d1283c16007000101a250782cbe0070010408450603c1600700010040d038302a007000101a0c0782d46007000104a0f0581834007000101a0c0782d80007000101a0c14818aa00700104080d0782d5e00700010041f0602c2a007002fc080d0603c165d7
  | 7, 1, 11 => 0x108e0d0603c52007000101a0c07b040c007000081a0c058542c0070004c080d0603c166970001018930782c34007000101a0c078a4be007000101a0f058e0a800700268080206830160070004c82040681c180f70004c080d0603c165d700010180f1481834007000101a0c07844005d7000e41c0d0602c0c007000104c070603c0c0070010408030103016007001dc1c0d0602c0c007
  | 7, 1, 12 => 0x1041a0c078442c007000081a0c05858b00070004c080c3103c161a7000101a0c07b140c007000101a0c0597caa00700034240f058182c00700178080d0602caa007000081a0c3102c2c00700098180f058182c007000101ac40782c0c00700104080d0602c4200700104080d618301e007000101a2c0782c460070004c080c0782c2a1a70005c1a0c0782c2c00700034180f0585984007
  | 7, 1, 13 => 0x101a0c0782d9200700034180f27858b000700010180f0597c34007000341e0b0a8e02c00700178080c0782c3400700104080d0613416007000101ac80782c0c00700034180f05b1c2c0070010408120782c34007000101a0c07ad884007000101a6c1283c0c007000340ec6078182c00700034180f0a93c2c0070004c080d0603c0c4270004c820d0603c16167000101a0c0788c84007
  | 7, 1, 14 => 0x101a0c07844a8007000101a1b0603c160070001006100603c16007000108a0c2682c0c007000101a0c6603c1600700104080d0607016007000101a071283c0c00700034180f05b2c2c007000341e0b1c058b000700178260401034180b7000101a0c0782d94007000108e0d038b01e007001d0080d0603c1600700010041f0581870007002c03a0d0603c16007000100e2c0781834007
  | 7, 1, 15 => 0x108a0c3103c160070004c080f05818701a70009c1a0c0782c880970001006020602c2a007000344a0f058182c007020081c0d0602c0009800104080d3003c16007000081a0b030e02c00700010040c0581828007000101a0c6782c0c00700010040d062b00c007000101a0c0782d9c007001782604068301e4f700334080d0603c16007000101a3c0603c460070004c080d0603c16547
  | 7, 2, 0 => 0x10060d0383c4600700034180f148182c00700011a40d0603c16007000101a0c0782da2007000101a0c079240cd0700034180b2a858000970004c08470683c163870000008030101c0c00600104080d0603c8c007000101a0c05954008c7000101a0c0782d6c0070004c080d038301e1570017826040683c1638700010440d0603c16007000100e0c07868000970009c080d0603c165d7
  | 7, 2, 1 => 0x104080d0603dac00700178080d1983c1600700354080d0603c160070004c1a0c0782c2a167000101a120782c005d7000301e0b0d05800097000101a0c07819a800700010180f05868008c70009c1a0c0782c0c44700011a60d0602c0c737000108a600782c0c0070003418930782c2c007000101a0c05854420070009c1a0c0782c0c647000341e06278e02c0070004c08030681c1e067
  | 7, 2, 2 => 0x101a0c0782db600700104080c0595434007000101a0c05885b40070004c08020681c180670004c1a0c0782c2c58700010040d03830460070004c080d0603c64067000101a0c07819b200700034180f05a982c007000101a0c6c03c160070004c1a0c3103c16167000101a0c0782dae0070004c08020f83016067000101a070603cbe00700178080d038301e007000101a0c3102c42007
  | 7, 2, 3 => 0x101a0c3107016007000101a0c0782dba00700228080d0603c1600700011b80d0602c0c0070004c040d0602c0c167000340e2c078182c007000101a0c0e02c2a007000108a0f05818700070001048020681c1800700010040d0602c86007000101a0f058e00079700034180f0597c2c00700010e20d0603c16007001781a0c0782c2c0070001048020f83016007001041a120782c2c007
  | 7, 2, 4 => 0x74080d0603c300070001004100603c16007000101a0707819c400700010180f05819c200700009700d0602c0c007000101a0b030e042007000101a0f05819c00070004c1a0c078189e167000101a9d0603c460070004c080d0603c16767000101a0c07b7c0c007000101a0c0782c001e700090040d0602c2c007000101a0c07819bc007000104c0c0782c00097000103e0c0782c0c737
  | 7, 2, 5 => 0x34180f05858008c7000101a0c0e0189e007000101a0c05954005d700010040d0602d7600700010480206b9416007000101a076303c0c00700104080d2e03c16007000101a07180301e0070004c8204068301e0b7000340e0c078580009700034180f05859c8007000104c0c0782c0c007000101a070603c008c70004c1a0f0581870167000101a120782ca800700034180f05b8c2c007
  | 7, 2, 6 => 0x4c0803010301606700010180f05868005d7002501a0c07b9c0c007000101a250782c0009700104080d0603da800700010040d058e000097001044e0d0603c16447000101a1c058187000700074080d0c83c1600700010180b0a954340070004c08450603c16067000101a0c0782dcc5d70004c080d0603c16957001dc080d0624c160070004c080d0603c16797000101a60079180c007
  | 7, 2, 7 => 0x101a0f278e000097000101a0c078a4000970001006240103016007002501a3c0603c0c007003b1d60d0603c160670004c080d038301e237001041a0c059542c00700011d40d038301e007000101a0c0782dd200700104080d7403c16007000101a60078189e00700164080d0782c700070010408070603c34007
  | 8, 0, 0 => 0x538101a070603c0c008000101a0f0313c70007000101a0c078a40c00702034185b0782c00098000101a0c0595400097208101a070603c0c00858034180f058182c00802034180f05818005d80207c1a0c0782c000984a0101a0c0782c2a00802034180f7702c0c008000101a250782c0c0070234c040d0602c0c00802034180f058197c00800010040d058187000702035da070603c0c008
  | 8, 0, 1 => 0x104080d0903c16007020341ef10581870008020083e0c0782c0c008780101a0c0782c0c00802034180f05819480080681c180f058182c008778101a0c0782c0c0082c8108e0d0603c160080004c080d061881e0b70211c1a0c3103c1600820834180f058182c00802030c40f05818340080004c080d0603c1615700010180f05868000970203418860782c0c008000101a0c4983c16007
  | 8, 0, 2 => 0x23d0180f058183400802034180f05818006480004c080206830160670200c1a2c0782c0c00802034180f0581800488000101a071603c0c00702034180f05819e60083b904080d0603c160080989c080d0603c1606802034180f05819e4008000101a0c0782cbe0070203418620782dcc008138101a0c0782cf600800178080d0603c1600702034580c0782c2a00802034180f0580088098
  | 8, 0, 3 => 0x7b0101a0c0782c0c0080004c080d0782c0c38702034180f1482c0c00802034180f05bd40c0080211c1a0f0581870008020081a2c0602c0c0080004c080d0603c0c4f7020081a0c05b980c00800010480206830160070211c1af40603c16008208101a0c0782c2c00801034180f058182c00802034180f058180044802034180f05818a80084a0101a0f058187000802034180f2482cd2008
  | 8, 0, 4 => 0x23e01a0c0782c0c00802034180f7b82c0c00806830c40f058182c00800034180f0585800097000101a0c0782c008c7098101a0c07bc41606802034180f2482c00098020341e0b730187000809811d60d0603c16068208101a0c0782c005d802034580c078189e008290101a0c05818aa0080200c1a0c0782c00098580101a2c0782c0c00802034180f730189e008000101a070603c00097
  | 8, 0, 5 => 0x207c1a0c0782d2a008020340e0c078188400877904080d0603c16008208101a0c2d83c1600800034180f058182c007580101a0c0782c0009800104080d0602caa0073b8101a0c0782c2a00809a50080d0603c16068020340e2c0782c0c008020081a0c0581800738760101a0c0782c0c008208103e0d0603c16008023ec1a0c0782c0c0087d04c080d0603c1606802034180f05819f2008
  | 8, 0, 6 => 0x1c810040d0602c0c008098101a0c0782dcc068020340e0c0782c000983b810040d0602c0c00802035da0c0782c0c00802034180f05858b0008020908e0d0603c160080203418620782c2c008098101a0c05818aa00802034180f058184200806bd0180f058182c00802034180f05819f8008098108e0d0603c1606802034180f058542c00800104080c0782c340072f04c080d0603c16068
  | 8, 0, 7 => 0x2034180f05819fc0080203418fd0782c0c008020081a0c0782c0009802034181c0782c0c008538101a0c0782c0c008020340e3c0603c0c008290101a070603c0c008020081a0c058182c00802034180f0581936008098108e0d0603c160082f04c080d0603c16008290103e0c0782c0c008098101a2c0603c1606809810180f0581834008208101a0c0782c00448208101a0c0782ca8008
  | 8, 0, 8 => 0x208101a0c0792416008808101a0c0782c0c00800010180f0585434007800101a0c0782c0c008289dc080d0603c1600820810060d0603c1600800104080d038301e00702034185b0782c2a008000101a0c0782c005d70207c1a0c3103c16008020341e0b030e02c008000101a0c05854aa00729034180f058182c0087f8101a0c0782c0c0080207c1a0c0782c2a00802034180f0313c2c008
  | 8, 0, 9 => 0x9834180f058182c00802034180f0581a04008099dc080d0603c16068138108e0d0603c160080203418620782c0044802034181c058180044858104080d0603c1600813810180f0581834008020081a0c2d82c0c00802034180f058540044802034180f0581800a98098101a070603c0c008000101a0c0781884007001041a0c0782c2c0070001018620782c34007138101a0c05818aa008
  | 8, 0, 10 => 0x2034180f0313c00448000108e0d0782c700070200c1a0c0782c2a008000101a070603c2a00702034180f0581828008068301e0b0305800bd8208101a070603c16008000101e0b030e034007020081a0c0581800448000101a0c0782ca800702034180f5682c0c008098101a0c0782c0c168350101a0c0782c0c008020353a070603c0c0082c8101a0c0782c0c0080207c1a0f0581870008
  | 8, 0, 11 => 0x211c1a0c05818aa008290101a0c0782c00098580101a0c0782c2a008098103e0d0603c1606800010040d038300c00700034180f05858b00070003418620782c2c0073b89c1a0c0782c0c00800010041f0602c0c007138101a070603c0c00820810040d0603c1600800034180f058542c007020341e0b030e00044802034180f058188400802034180f2482c2a00800010060d0383c0c007
  | 8, 0, 12 => 0x4c0847068301e0b7001782604068301e0b702034780c0782c0c0080004c080c0782c0c1a702034180b73018aa0087804c080d0603c16068000081a0c058182c007820101a0c0782c0c00802034180f05b9c0c008098101a0c2d83c1606813834180f058182c0084a0101a0c079240c008288101a0c0782c0c00802034180f0581800b780004c080d0602c0c55702036060c0782c0c008
  | 8, 0, 13 => 0x580101a0c078189e0080211c1a2c0603c16008000341e0b030e02c007020340e0c07bc40c008020b0180f0581834008098101a0c0782c0c4480211c1a0c0782dcc008020341e4905818700082c904080d0603c16008020081a0c0581842008020301e0b730183400800034180f0313c2c007020340e0c0782c2a00858010040d0602c0c00806b18180f058182c008208101a0c3103c16008
  | 8, 0, 14 => 0x2034180f0581a0a008208101a0c078189e008208101af40603c16008000101a0c0782c00797020381a0c0782c0c0084a0101a070603c0c008068301ef1058182c008020081a0c0782c2a0087b04c080d0603c16068020901a0c0782c0c008098101a0c0782c000985f8101a0c0782c0c00820810040d0602c0c008020344a0c0782c0c0080203418fd3103c1600800104080d0603c16007
  | 8, 0, 15 => 0x13834180f058180044823834180f058182c008020340e0c07b980c008098101a0c0792416068000101a0c0581842007000101a0c0782c860077604c080d0603c16068830101a0c0782c0c00809810060d0603c160680004c080d038301e067000101a070603c460074a034180f058182c0080211c1a070603c0c008208101a0f05818700080001006020602c0c007098101a0c0782c0c008
  | 8, 1, 0 => 0x101a0c0e02c0c00702098180f0581800448138101a0c0782c000983b8108e0d0603c16008068b0180f058182c00802034180b031542c00809ac0080d0603c160683b810180f0581834008068301e0b730182c00829104080d0603c16008138101a0c0782c0c44882104080d0603c160080004c1a0c0782c0c167020353a0c0782c0c00828904080d0603c1600802034180f0581800bd8
  | 8, 1, 1 => 0x2034c60c0782c0c008000101a0f058e000097098101a070603c16068020340e0c0782c46008000101a0c0793c0009702034180f05819c4008138101a0c0782c0c0085f904080d0603c160080211c1a0c0782c2c00800164080d0603c16007068320e0f058182c00809904080d0603c16068208101a0c078440c008020301e0b030682c008020081a0c3102c0c00800010040d0602c00097
  | 8, 1, 2 => 0x2090040d0603c1600800010180b031543400702035e80c078189e00802034185b0782d4c008290101a0c0782c2a00800074080d0603c16007288101a0c3103c160080234c1a0c0782c0c008020344a0f058180044809810040d0603c16068020081af40602c0c00833834180f058182c0080207c1a0c05818aa00809904080d0603c16008020358c0c0782c0c0087f84c080d0603c16068
  | 8, 1, 3 => 0x98101a0c3103c160680004c080d0603c16097840101a0c0782c0c00802034180b03154004487d0101a0c0782c0c00800144080d0603c160072c948080d0603c160080211c1a0c2d83c160083b834180f058182c008020340e0c078182c0084a0101a0c0782c0009802034180f1481800448290101a0c3103c1600802030b60f0581834008000108e0d0602caa007023ac1a0c0782c0c008
  | 8, 1, 4 => 0x290101a0f0581870008068301eee058182c008068301e0b032f82c00802034580c0782c00098098101a0c0782c2a0080004c080d0603c160672089c080d0603c1600802034180f0597c0c0082f0101a0c0782c0c0080211c1a0c0782c00448020901a0c3103c1600802034180f0597c0044802034180f05818005a8208101a120782c0c008020301e0b0306800448020b81a0c0782c0c008
  | 8, 1, 5 => 0x34180b031542c007000101a0c0782ce4007000100e0c0781834007024241a070603c0c0080f834180f058182c0080009c1a0c0782c0c44700104080d0603c9e007020081c0d0602c0c008138108a0c0782c0c008098101af40603c1606802090040d0602c0c00800010480d0603c16007098101a0c3103c16008020981a0c0782c0c0080207c1a070603c0c0080010408020683016007
  | 8, 1, 6 => 0x98101a0f05818700080011c1a0c0782c2c007208101a0c07bc416008098101a0c078189e008020340e0c0781800448000301e0b030682c00702034180f05818fc008023ec8e0d0603c16008020340e0c078180048806830b60f058182c008023e08e0d0603c16008000101a0c0782c006d70203419070782c0c008000108e0d038301e00700104080d0782c7000709810040d0602c0c008
  | 8, 1, 7 => 0x20810180f0581834008138101a0c3103c1600800010040d0602c2a0073b8101a0c0782c000984a104080d0603c16008138101a0c0782c2a008580108e0d0603c160080219c1a0c0782c0c008068301e0b0305800448208101a0c05818aa00800010200d0603c1600702034180f058180073809948080d0603c16068138101a0c2682c0c00858010180f058183400802034180f0581800d08
  | 8, 1, 8 => 0x138101a0c079180c008020340e0c079240c008000101a0f058547000713810040d0602c0c0081c8101a0c0782c0c008138101a600782c0c00802034580c0782cec008000101a0c078549e00702034180f05858000980004c8204068301e0b700104080d0603c2200700010040d0618816007208108e0d0603c16008000104c0c0782c0c007068301e0b7a8182c00802428040d0602c0c008
  | 8, 1, 9 => 0x138101a0f0581870008858101a0c0782c0c0083b8101a0c2d82c0c008068301e49058182c0082909c1a0c0782c0c008138101a0c078189e008208101a2c0603c1600802034180f058182c00801834180f058182c008000340e0c078182c007020dc1a0c0782c0c008208101a0c0782dcc008
  | 9, 0, 0 => 0x203418620782c0c008000101a0c0782c00097020081a0c0782c0c008020340e0c0782c0c008208101a0c0782c0c008580101a0c0782c0c00800034180f058182c00702034180f2482c0c0080200c1a0c0782c0c008000101a070603c0c00702034180f0581800448000108e0d0603c1600700010180f058183400702034185b0782c0c008000101a0c05818aa0070207c1a0c0782c0c008
  | 9, 0, 1 => 0x2034180f05b980c0080004c080d0603c160670211c1a0c0782c0c0084a0101a0c0782c0c00802034180f7882c0c008000101a0f0581870007000101a0c078189e00700010040d0602c0c007138101a0c0782c0c008000101a0c3103c16007000101a0c0782c2a007098101a0c0782c0c00800104080d0603c16007290101a0c0782c0c00802035e80c0782c0c008000101a0c0782c0c007
  | 9, 0, 2 => 0x2034180f058182c0083b8101a0c0782c0c00802034580c0782c0c008
  | 10, 0, 0 => 0x101a0c0782c0c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 58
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
  | 0, 0 => 0xfff00000ffffc3cfffff3cfff2001f1c71c71c665999996599d4000000038e3f0c3ffffcf3ffc800007fffffffff80000000000ff000ffffff0000fffffffffc000001ffe001ff81ffffffffe7800000003ffff0f333330c3338fffff800000000000000000000
  | 0, 1 => 0xfc0000ffc0ff00fc0ff3c00001ffe001ff800000000000000003ffc0000003ffffffc0007f8000007ff80007fff8007fe0f0f00000fc0fc3cf0f0f3cf0b200000000000000000000000000003e000000000000000000000000007fffff800000000000000
  | 0, 2 => 0xf8fff0000000fffffffccebffffe0000000001fffffffffffffc1c71c71c7334ccccd34cc5007ff8000007fff8000000001f00000ffffffffffffffffffffe00000001ffe00019998001998000000003f03f0f303030c30288007c7ff80000007ffffff8000
  | 0, 3 => 0xffffffff0000000fffffff0000001f0000000000000000000000003e3fffffffffc0000000000000007e00007fe07f807e07f9e000f8fff0000000cccccb20001ffffe001ffffffe0000001fffc00000003ffc00000000000000000000007e07e1e00000000000
  | 0, 4 => 0xfffffffffffffff0000000000000001ffe0000001ffffffe0003fc000003ffc0003fffc003ff00007c7fff1c7ff97ffffffffff00000000e38e030ccccc30cce2001f1ffe0000001ffffffe0003ffffc003ffc00fc00000000308007c000000000000000000000
  | 0, 5 => 0xfff07fff0000000fffffff331400001fffffe000000000000000003e3fff8e000cbffffffc030fffff8007ff80007fff8007fe0fffffffffffffff0000000000000000001ffff879ffffe79ffe7c3c00003f03f0f3c3c3cf3c2c800000007fffe1e00000000000
  | 0, 6 => 0xfffffffffff0000fffffffffc1fffffffe0000786666679e663bffc000000000003ffffcf00000000000000000007fff8007f8000000000fff0000ffff000ffc000000001f81f879e1e1e79e16400000003ffff0f3ffffcf33388000000071c70187ffff9e6671
  | 0, 7 => 0xf8fff0000000fffffff0000000000000000001ffffffffffc00003ffffffffff33330c3338800000007fffe1e00000000000000f8000fff0000cccc000ccc000000001ffff8780000000000000003ffffffffffffffffffcf007fffff8007fff80007ff801f
  | 0, 8 => 0xf8fffe38e332fffffffccebe1e00001f81f8780000000000000003ffc0000000000000000000000000000000000000000000fff070071c7000d003300d0000001ffffe000078600001860018003e3ffffffffff33332cb33afff83fff80000007ffffff8000
  | 0, 9 => 0xf0fffff03f03c30f0f0c30f4c001f1fffc71ffe5999996599d400003f00003ff0000000000000007c7fc71c7ff97fe67f97ffff0f00000fc0fc3cf0f0f3cf0b2001f1c71c71c665999996599d7ffffc003f03f0f3c3c3cf3c2cfff80000000000000000000000
  | 0, 10 => 0xfff07fffffffffffffffffffffe1e00001f81f879fffffffffffffffc0ffffc00fc03fc0fc030fff83800000000019999a6998a000f8fffe38e332fffffffccea00001ffffffffffffffffe0000003e3ffffffffffff33fcbfffff8000007ff80007fff8007fe0
  | 0, 11 => 0xf8e38e38e332cccccb2ccea001f1ffffffffffffffffffffc003e000000000000000000000000000007ff80007fff8006660ffffffc0000ffc0ff00fc0ff3c00000000000000000000000000003e3fffffffffffffffff33a8007c000000000066666596675
  | 0, 12 => 0xffffffff0000000fffffffffffffe0e00000000000000000000000003ffc003ff03ffffffffcf0000000000000000000000000000000fff000000000000000000001f1ff1c71ffe5ff99fe5ffffffffc0ffffc00fc00000000007f8000007ff800000000000000
  | 0, 13 => 0xf8e38fffff3ecccccb2ccea001f1ffffffffff999996599d4003e0000000000000000000007ff800007fffe1e7ffff9e7ff900000fc0000ffc0cc00c80cc29fffffffffffffffffffffffffc003e000380380c303030c30288007c71c7fff19966666596675
  | 0, 14 => 0xffffffffffff00fc0ff3c001f0001c7000019998001998000003fffffffffc00000000000007c7ffffffffffffffffffff00000000000000000000000001ffe0e00038e399a00000006628003e3ffc003ff03ffffffffcf7ff838007e07e1e79f9fbef9db
  | 0, 15 => 0xf0f00000ffffffff0f0f3cfffe00001c71c71c66400000000000003e3ffffffffffffffffc0007ff838000e3800019998001980000f8e38e38e3320000000000000001ffe0000001ffffffe0000003e0000000000000000000000007c71c71c719966666596675
  | 1, 0 => 0xfffff000fffffff0000000fffe00000001ffe000000000000000003e3ffffff8ccb33332cb33a8007c7fff1c7fffe6667ffe67ffffff03ffff003f00ff03f00c2001f1ffffffffffffffffffffc003e3f00003ff03300320330a0007c000000000000000000000
  | 1, 1 => 0xf8ffffffffff00000000001ffe00001ffe0001fffe001ff83ffc1c003f03f0f3c3c3cf3c2cfff8380000000000000000000000ffffff000ffff0000fff003e001f1ffffffffffffffffffffc003e3fe38e3ffcb33332cb33afff838e38e38e6699999a6998a
  | 1, 2 => 0xfff07000000000000000003315ffe00001ffff87800000000000003e38e0000000333332c8000787807ffffffffff87879e7859000f8fc0000ffc0ff00fc0ff3c001f1f80001ff81fe01f81fe78003e38000038c0333332cb33afff838007ff80007fff8007fe0
  | 1, 3 => 0xff000000fff0000ffff000ffc0001f1fffffffffe00000000003ffffc003ffff0f3ffffcf3ffc8007c71c7ffffffe6666597fff000000000000000ffffffffffe001f1ffffffffffffffffffffc00003ffc000000333332c80007ff838000e00e0618181861808
  | 1, 4 => 0xfff00fffffffffffffff3cfff2001f1c00001c60198019019853ffc1ff00003ff03fc03f03fcf000000007ffffff80000007ffffff000001c71c0c333330c3310001f0001f81f87981818618147c3c00003ffff0f3c3c3cf3c2cf87800007e07e1e60606186051
  | 1, 5 => 0xf8fff000ffff0000cb2002a00001ffe001fffffe01ffffe7c00003f00003ff000000000000787800007e07e1e787879e7859fff07000fff0000ffff34dffd400001ffe001ff81fe01f81fe7bfc000000000000000000000000007c00000000007fe67f97fff
  | 1, 6 => 0xff000000000000000000000000001fffffc71c7e799999e799dc00003f00003ff03fc03f03fcf0007c71c7fc7f9f6666659667500000fff0000000ffffffffffe001f0000000000000000000003ffc1c000000000000000000007f8007fffffffffffff8007fe0
  | 1, 7 => 0xfffffffffffffffcccccb2ccebffffe0000000001fffffffffffffffc00000000000000000000780000007ff80007e7e0007e60fff070001c7000d00000000001ffe0e000000000000000000000003e3f00003ff03ff33fcbfff800007ff8007fe000000000000
  | 1, 8 => 0xf8000e00e030cccccb2ccebffffe001ffe0001fffffffffffffc00003f03f0f3c3c3cf3c2cff8000007ff80007fff8007fe0ff000000ffffc3cffffc30ffe2001f00000000001fffffff99d7ffc00003f03f0f3c3c3cf3c2cfff838e00000e6019801a0198a
  | 1, 9 => 0xfc0000ffc0fffffffffffffe0e38e38e399a00000000000003e3fffffffffffc03f03fcf0007c7e00007fe07f807e07f9e000f8e380000000cccccb2ccebffe0e0000000001ffffffffffc003e3fff8ff8fcf3f3f3cf3fbff8000007ff80007ffffffffff
  | 1, 10 => 0xf8e38e38e332cccccb2ccebe0000001f81f879e1e1861e147ffc1ffffffffffc00000000000007c7ff81f81e186060410624ffffffff000ffc0fffffffff3c001f1fffc71c665999996599d7ffc1c000000000000cc03400078780000000000000000000000
  | 1, 11 => 0xf0f00000fc0fc3cf0f0f3cf0b21e1ffffe07e07861e1e1861e98003e38fffff8cff33ff2ff33a800007ff8007fe000000000000000f8e38e38e332ffffffffffe001f0001c700064000000001843c3ffffc0fc0f0c00000000007ff83fe00007fe07f99fe6ff9e
  | 1, 12 => 0xfc0fc3c00000000001fffffc71c71c665999996599d4000000038e00003fffc003ff00007c000000000066666596675000f8000e380000cccccb2ccea00001ffe001fffe0001ffe007fffffc003ffffffc0000000000007fffff8007fff80000000000
  | 1, 13 => 0xf0ff8fffffffffffcfcfbefcfbffffe001f81f879ffffffffffffffe38e3ffffcfbffffefbffe800007ffffffffffffffffffff00000ffffffffff0000000000000001fffc71c061fffffff99c7ffc1c71c0000000ccccd340007f8000007ff800066660006660
  | 1, 14 => 0xfffffe38ff8ff3efcfcfbefcfa00001ffffffffffffffffffffffffff8e38e38ccbffffffffffff87c71c7fff1997fffe597ff5fffff000000000000ff03f00c20000038e38e399a666669a662bc3fe38e3fe3fcfbf3f3efbf3ef87807ffffffffffffffffffff
  | 1, 15 => 0xff000fffffffffffffffffffffffffe00000000000000001ffffffffffe38e3ffcbff33fcbfff8000001ffff801f807f81f8061ff0f8ffffffe332fffffffffea00001ffffffffffffffffffffc3c3fc00000000003c3c30c3d37ffffffff1c71997ffffffe675
  | 2, 0 => 0xffffffc0000ffc0ffffffffffffe001fffffffffffffffffff8003ffc00000000000003ffc00fff87c7fffffffffffffe597ff5fffffe38fffe332ffffcb2ffea00001ffe07e07861e1e1861e9bffffffffffffffffc03f03fcf7ffffffffffffffffff8007fe0
  | 2, 1 => 0xffffffffffffffff0f0f3cf0b3fe001ffffffff81ffffffffffbffc03fffffff0f3fffffffffcffffffffffffffffffffff8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff286dbffffd7cfffff3cfff2223f1c71c71c665999996599d5ddca1b6fbeff5d3ffffcf3ffcc44427fffffffffaaaaa8a2a80ff462ffffff6d54fffffffffc0ccca7ffedb7ffa9ffffffffe7a664a1b6fffff5f377774d3778fffffc924924955d555575d57f
  | 0, 1 => 0x22211fc0249ffc0ff00fc0ff3c00001ffedb7ffa8aaaaa28aa011110bffd2492053ffffffc0007f8102497ff92a07fff8007fe0f0f08249fc0fc3cf0f0f3cf0b3dddaf249249255755555d75478447e2082082088a222228a23ac44427fffffffffaaaaa8a2a80
  | 0, 2 => 0x5557afff4924814fffffff88eaeeef6000000000155555d755ffbb81c71c71c7334ccccd34cc5005ce80000049558000000001f000006db6db6d545555514550132040925ffe4a81bbba001bb8242420927f03f0f343434d3428aaafd7ffe59651b7ffffffc475
  | 0, 3 => 0xffffffffdb6dabffffffffaafeeeff7249041254555555d755fe667f3ffffffffff77776db77ad554aff25b6fff5ff807e07f9e999fcfffdb6dabfdddddb688eb7777a0016db6fd60000001fffe6408124bffc9503777400377048484124fe07e1e686869a6851
  | 0, 4 => 0xffffffffffffffffffffffffff9998dfffb6db57fffffffe0003fe2936dbffedfaffffc003ff03bbfdffff7dfffb7ffffffffff11128618e38e130ccccc30cce2eeff7fff965b56dfffffff55fe666b000249000ac0000000030fffffc924924955d555575d57f
  | 0, 5 => 0x66643fff4924814fffffff221510001fffffedaa8aaaaa28aa01557abfff2c920dbffffffc030fffffedb7ffdbf5ffffd75ffff7777b6db6db6d54ffffffffffe22250db7df7dae9bbbba69bbc7e3e32db7f93faffc3c3cf3c2cccc9436dffffebe6eeee9a6ef1
  | 0, 6 => 0xfffffffffffffffffffffffffeccdaf24800005064444596443bffca1b6f6db60f3ffffcf2abcb3329edb36ddbe07fffd75ff9e11020492efb2540dddd000ddc020210493d81d869a1a1a69a147774a1b6fffff5f3ffffcf3778aaa9436df5d749a7ffff9e6671
  | 0, 7 => 0xdddfefffdb6dabffffffff88eb11109249249255600000000002666b3ffffffffff77774d3778c440036dffffebe2aaaa8a2a80999fcdb6fffb7ebdddd8a2ddeb11109fffffffffeaaaaa28aa03bbb5fffffffffffffffffffcf007efdb68006d5f80007ff801f
  | 0, 8 => 0x555fafffebaeb36fffffffccebe1e10493f81f879e1e1e79e1651110bffd2492053ffffffc00044442492492495580000000000ccc06007186000d003300d0000001af24800005060000186001a667f3ffffffffff77776db77af7723fffacb2c4efffffff910a
  | 0, 9 => 0xf0f7db603f03c30f0f0c30f4c223f1fffdf7ffedbbbbb6dbbd488847f00927ff03fc03f03fcf5ddfeffe7befffdffe67f97ffffcfceb6dfe4febffafaffff0b2eeff7e79c71e765dddddf7ddffffffedb7f93faffebebfffebffff94000492481455555145579
  | 0, 10 => 0x666036db6db6d54777775d7715e1e10493f81f879e1e1e79e167777b80ff6d800fc03fc0fc030b330180000000001111124910adddfeffffbefbbffffffffcceb9998dffffffffffffffffeaa02eeff7ffffffffffff77fdbfffffb39edb7ffdbe07fffd75fffe
  | 0, 11 => 0x999fcf3cf3cf3bbcccccb2ccea223f1df7df7deedbbbbb6dbbd6667f24924924aae222228a23aee8102497ff92a07fff8006ee0ffffffe4b6dffebffaafebffff5552b24924925575401581547b777fbfffffffffffffffff77a888bc000000000044444514475
  | 0, 12 => 0x7777bfff4924814fffffffaaff9980c008208001200440120003bbb5fffffffffffffffffffcf666634924924955d555575800088884fffdb6dabf55555140000667f3ff1cf3ffe5ff99fe5ffff777b80ff6d800fc03fc0fc030ff8102497ff92a07fff8007fe0
  | 0, 13 => 0x999f8efbfffff7edddddb6ddea223f1df7df7deedbbbbb6dbbd4ccfe64820824a8aaa22b8aabffffd67ffffffffffffff9e7ff922211fc0249ffc0ff00fc0ff3ceeef6db6db6daa9ffffffffffc447e28a388388cb23232cb23acccfe7df7fffbfdeeeee596ef5
  | 0, 14 => 0xaaa95ffffffffffff55fd4ff3c223f1861c714645999914599d7bbb5fffffffffffffffffffcf199fcffdf7dfffb7feeffb7fff666539240009280aaaaaebaa3d5540a00028a299200000006629ddfeffffbefffdbfffffffffffb785924fe07e1e79797bef95b
  | 0, 15 => 0xf0f08249fc9fd7cf0f0f3cf5b311109e79e79e77688888208803777fbfffffffffffffffff77af77038c30e38a649999924998a111f8e38e38e332cccccb2ccebdddaffffb6db57ffffffff5479557ea492082088aaaaabae23adddfef9e79e79ddf766779777f
  | 1, 0 => 0x3333900024925400000000ffff11109b6dfff6fd6aaaa000aa02647e3ffffffbddb77776db77a888fc73cf1c759b66666db66755556a01b492001400ff03f00c2aabf5fffdf7deedfffffffbbd6667f3f92db7ffaf762368b77adddfec924924955d544571557f
  | 1, 1 => 0xdddfefffffffffffffffffddebfff59b6dfff6fd7ffff451ffe7fbc3cd37f13f2f7cbcbdf7cadf770388208208449111124910a0075b24900048140000fff003f333f9ffffffffffbbbbb6dbbd6667f3ff3df7ffef77336cb77ab3301861861862219999a6998a
  | 1, 2 => 0x22201000000000000000002215ffe50db7ffffaf9ffffe79ffe4447e38e30c308cb33332ca23afc7c67ffffffffffafaf9e7ad9333f9fe0a69ffe2ff88fe2ffff777fbfc96dbffd7ff11fc5fffc445e38008238c03322328b33afff13acb7ff9ae4ffff924ffea
  | 1, 3 => 0xffab5db6fffb7ebffffac0fffd777fbffffffffffffbbfedfffffffffffffffffffffffffffff888fc71c73cf3b966666596ef500000000000000000000000001fffffffffffffffffffffffffd1110bffd2492053ffffffc000777038a28e20e4699191a6990a
  | 1, 4 => 0xfffacfffffffffffffff3cfff2223f1c41451c645991194599d7bb85ff10d37ff27fc8bf27fcf0000000012492a000000002a80eee000c31c71c4c333330c3311333f96dbfc9fd7fb1b1b6db1d7e3e33ffffffffffd7d7cf3d6cf8784124fe07e1e787879e7859
  | 1, 5 => 0x9dcb6d000dabf0000db6002a44423f92493ffa9fe01fa9fe7a22213f92db7ffad54014015407b7addb6fe07f5e7d7d7fffd5fff623492fff2540ffff249ffd55552bfffffffffffeabfa9fe7bfe2924924924aaeaaa8002ab0199bc80000000005544571557f
  | 1, 6 => 0xff4629249240000aaaaaebaac0223ffe79c71c76799999e799dfbbb5ff92db7ffaffeabfaffcf4ccfe7beffe7fdfee6e6db6e7544442fff4924814fffffff0001bbbfd249249255755555d711d6aa814000410422400000008857fc527fffffffffffffa8a7fe0
  | 1, 7 => 0xfffffffffffffffffffffffffffffff249249255755555d755fddddec0000000002aaaabaeabffc8102497ff92a07efe8007ee088804000104000900000000000ccc06000000000044444924428ccde7f00927ff03fe23f8bfffc44427fffffffffaaaaa8a2a80
  | 1, 8 => 0x11178208e00e030c8c8cb2c8ebfeef6925ffe4a81ffff5d7ffffffdaadb7f93f0f3ebebfffebcffe736db7ffdbf5ffffd75ffe0ff9286dbffffd7cffffd34ffe2aaaf4000000000155555d711d7ffeb2db7f93faffebebcf3ebcf77038e20a28e6499911a4998a
  | 1, 9 => 0x22211fc0249ffc0ff00fc0ff3dddc0e38e38e399a666669a662aeeff7ffffffffffff77fdbfffbbbfdff2534fff17fd57f5ffff11178e384104010cccccb288eaccc06000000000044444924428447e3aeb8ef8dcb37372cb37aff8102497ff92a07fff8007fe0
  | 1, 10 => 0xdddfef3cf3cf3bbeeeeefbccebe1210493f81f879e1e1a69e147bba1ffffffffffdddddd75dc50487a6db01f81e1868684106a4ffffffffffffffffffffffffff333f9ffff7df77fbbbbb6d99d511008000000000000880240007c7c64924924955d0505145059
  | 1, 11 => 0xfaf9db6dfe4febffaf0ffcfabe0e0e692403602801e1e1861e98447e38efaeb8cdb33772db33ab3329fffb6dffea7ffffffff9e111f8e38e38e332cccccb2ccea223500010400044000000001843c3df6d80fc0f0c3c3c30c3d333309fe0124ffe07f917e4ff9e
  | 1, 12 => 0x88884b6dfe4febf50505145001fffffe79e79e777dddddf7ddfddc08124bbec9503fffc003ff0088fc41041041114444451447511178410e382100cccc8a2ccea0000049200090280000a280002eeef4002db6dfac0000003fff807efdb68006d5f80007ff801f
  | 1, 13 => 0xf9ffcfffffffffffdfdfbefdfbefef6493f81f879f5f5ffff5fffffe3befffffdfbffffefbffec44427fffffffffaaaaa8a2a80000006db6db6d5455555145500aaad5fffd75d269fffffff99c7bb81c71c6186234ccccd348857f8102497ff92a07fff8007fe0
  | 1, 14 => 0xffffff7dffcffbffefeffffefe44423fb6db7ffa9feabfa9fe79ddfef8e38e38ccbbbbbbefbbfff8fc75d7fff3b97fffe597ff55556a000000000000aa02b00c200000186186188822222082203c7fe39e7fe3fcfbf3f3efbf3ef878436dfedfebe7afaf9e7ad9
  | 1, 15 => 0xff0206dbfff6d54ffff514ffc0666720000000000000000155fffffffff3df7ffefffbbfeffff8000000da49000a002a80a0000ff5faffffffef76fffffffffea88885ffedb6daa9ffffffeaa001c1cc0000000000282830c2937ffffffffdf7ddfffffffff77f
  | 2, 0 => 0x7777bfc0249ffc0ffaafebffffff9cdfffffffffffffffffff8001d6c00000000000002bac00fffcfe7fffffffffffffedb7ff5ffffffbeffff7fbffffefbfffe0000092403602800a0a0000a03fffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 1 => 0xfffffffffffffffffffffffffffece7ffffffffa9ffffffffffbffdabfffffff5f3fffffffffcffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 268 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 268 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 268 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 268 then wireAt i else 0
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
  | 5 => 7
  | 6 => 72
  | 7 => 789
  | 8 => 774
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf3383c94d1640970aab55cc6a230aca58ea55c055e0a4bd34338f19e
  | 6, 0 => 0xdca9d8bad6ddd330d6acfa0ad14db55fd023658bccd901e4cb78ace7ca44aa3dc8dd2c5cc7963c36c3cb86e3bfd86ed2bf5be598bedf963cba4a2058b92477e7b5768b85b3e64055acff319aac5900f2a7bd0231a7ac612ca38a829ca01156a29fe416499bb4110a978ca68190ddf80389c79990829e9da67fac048676582989754642307488861a7475c75a6b08397b6ad4f08c6914e1be644a4bcd5a1fa98e58317c1d57430d7755d7322355b73fc9519af96d4f3f80cc4b1a2d3949846277476ad9e5442643e23b3b347f3ab1e5792e8638c72c4b17741e5763c31dfc7cc71db75876178a53a2110782ce10ec3d7110b361a10d1ef11c0345dcf900a1ed53
  | 6, 1 => 0xf846eb4cf3c20a2bedc8251aedc35eabec6cae0eea7f941ee4dbb4d9ddfc6f11
  | 7, 0 => 0x16d351d116a9a7d6167f3364166259e6162a77ff1618271715c9631715b587c91526e4ae14a271321467593813b5581413978aee133f340b1311b13612f79db5122e4189120d0f3e11d6327b11cfb3ee10cb24df109bab8d1099bed0106f59aa0f6004aa0f5ad0bb0e5087eb0e2613790e150fb00de4d43d0d9376f60d1c85c60cebf57e0c902a490c51f0e90c18f2de0b1f45b30aec1de60a885b390a74d4000a6e173a0a35e04f09380fd40935c21c08ff991c08ff05a508dfc91e08d256430891d3ec0868d31f07c8a354076ca8b506a5887306a082a0060df97305f4b6be036ac18802f6ee5302dd72760285c8da022824ec0217f6ea00faa884002483ea
  | 7, 1 => 0x283e12892814a99327daf61927af3d692763609f27568a0e274327e326dda5a626bde4b62690bff926897c5b265d765725fbf88525771f2b25592b362557fce42490f63623abc9a6239e6b4b234391fb22f0cc67222cbc9921c1e7cd21c0613a218f833b218e6eda21811b9d2179fbd521517fac20e5525020d44a1520917237208cfc25207271d8202c095d1fbbfa2b1f9e8a101f435fe11e502afe1daf3f791d8b96251cf51ab41ce915e71caf01861cadccc41c0f84c21bf5e1041bd8fca61b2e88f71b2719851a42a17d193520121931313f191773d718fa936918f85fc118cccf8b18c949bb1823ad1117f512ec17bf34b41763cc9b175808f016d9da46
  | 7, 2 => 0x3b9a69de3b869eb03b6b59533b3596cf3b03a9783a98b8af3a3594ac39a231d339823dbe3966649c395d73d2393070e1392405743918e01938b4604b38a8cdb337ffac0337a9b3b8375409f4369c324d35d2ac5935ad2d6435a094a83524f82634fe19b334a6bbf3347ab70e343c79b933405d1233153461330fd5ca32607e9c30fe794130fc9c9530c1874830be633530b39345304fadc82f2ce4cc2eeb9d9e2ed985482ea2529b2e62bb862e2d98992dd66be52d121e5d2cc663a72bf013192b7c21eb2b6264c42b0f830c2ab129b72aa3ee312a9d14172a838c2529b90324298748792931c02928f77bf628e7344628e171ee28da5ab32856dfbd284b8a6b
  | 7, 3 => 0x5463fdb55442c4755429d84b53fe502253b26fec5392541d5339be9452d7e4e8529eb81251faa84251b9d85f51b27c0b515f634651313968509bc787505c8c794ea8df604e04f6154deb255e4dd767ae4d5727714cc975b84c52afd94c20f52e4bb054c54b49022a4b03f5024a2d75e24a1e2fb049d14abc4981728e494aa0a148eba98648d1af47485aadf04842a79c47e966d447e3e39a4763d51246a7880d467018b64666328c45c9e80e45c7f056458999a045553f884550b8f7442e6dcc426384a34255a6e041f734be412de94d4128b8584062af3140383abf3fbaa9753ed82e5f3ea6761b3e18055d3da1925e3d89d1b83d6d90453bdd40a63bb7bdcc
  | 7, 4 => 0x6c0ff19b6be9d66b6b7f01cc6b04a4196af397156ae643c26a9a707b69944ca768c920746819602567ea65ac679e92206748e19f66f5fa0d66b7ffca666162a16602c52a65a550f96522b22b6501cb2c64e99403643d9a89642f99e063e0daa3637cb39062fb681962ccf2c4627501436261d50e623591a861e7721761b2090b610723525fd6473d5fc5e48b5f7f5aa35f57bf115f310cdd5ec9502f5ea340ce5e8b0b645e0842b65d2738d75d21bbb05cecb17c5c9683485c8581a55c6f06355c19f3645bc1c96e5ba7b3515b5bdba759fde2ca59a76ea158b753e758a719bf5821f3d6577cac4656fa0d4956b5173b56b3e7e0566e480055e5f96d5595cf54
  | 7, 5 => 0x80564e057fee75a57f7740317f16c98d7ed72b9e7ea358697e8f65687e8816c47e36f1407e1303e07e0913087dc3de7e7d996a0c7d8a0d707d78da657d31c4957d1f84c27d1e32a57cff4c067cf068a87c7cab337c7c1db77c23b9497b6994847b3f20127b2246947a3357507a2aab227a0335a379fe75a079368b1578952a9f776d562d768628ac76689af475ae762f75890611758401bd7567283f7481677e7468dbe873a42e167318b350731551ac72d6cc9f72b66a1272397c5b72312b0472226be5720bcf6a71d18b37716e1d207165625d709b34bc702ab3f26fea429c6fdf32616ef370ce6e730c246e295eb96df22b9e6def1a866c8448876c6df3a3
  | 7, 6 => 0x939971f69329b4689315886a92e3cdbf92ce3a7a91568e0190fc68cc90faa9729063591e8ff1716e8f7116658ebd00e48e9086588e51afca8da15e9c8d32f1478d0962348ccb32d88cc75b0d8c4d99088c3f7de58aca0fdb8a9398608a6c67b38a6584e58a36db318a11c34589a8159289187f7188e82bac88db1f0e886bb65487ef607b86a6bff6868ac88b867a87588676cf71864f6fe985807260855f55c78549889385325e868492fcc7848f9194845e76be84554d618422344c83bdb7d783b60a8a83b5fb24836a57f8833ce7a0830c633482f8317e82c7909582b097ff829cb8ce828287ca8281704882649a208159c9f08141899c809a223980761e00
  | 7, 7 => 0xa67bea5ba637c91aa5cb811ca5b7b460a5b70c88a55672b6a53e5d47a4f402a5a4cde5cda4921b44a48c7509a3d56cc2a3d1e73ea3c6529da2d7f20ba28cf627a17419bfa16d9a7da113d58ea11191f4a0d8e4b1a0a3f9db9fe99a059fd19a899f9de55b9f6208409f0c4dd99f07a1fc9ef5815a9e57715f9e0e98239dede79d9dd8ccc79dbfc3e49d1992669d16fe069cde526c9cb6c4159c8c7f2d9c6c5b109c542b6c9b99000f9b86401d9ad50d409a9a9c9d9a552cae9a10188b993a630598aa0e7c985f9923981dae7297ad9c0c979a698b979656a29768aee09745669a96e4dc7b969f2afe96908a2095d69e25946ee2fd945e343893e5cbe993cfad2f
  | 7, 8 => 0xbc59c526bace1b3bba83340eba80a4a1ba4748c1b9ec1687b9042b79b88be143b7b5fe2fb7ae08a2b78e6097b777c4cfb7599c14b754e947b6c19e31b5f12616b5c738d6b55bb435b514ae47b4c678f3b48a66c7b4387313b40ce2ddb398956eb37d6ce8b363f10bb2de4f3db17be717b170af62b16a8b51b03607c1afa095e0af104157aead3e3dae91f8e0ae86b496ae42d19aae1cc239adcaebecadc0bf04ad4d2290acb99a9bac9d4b7eac5bd2c7ac52b293ac393ab1ac013418abed989dabb3c2f2aba21d90ab8d39dcab4a57d0aafa63baaa7b3ef3aa1d5a1ca9bea70da9adeff5a96d16baa964a337a84df81ca7aafd88a7699ab9a6f2a527a6b7216c
  | 7, 9 => 0xd04278c0cffe75a4cfe6cf45cfb91ec9cef2af38ced7c19dce9ae0cdce860bb7ce143b7dcdf784aecdd53e1bcd9d19fccd7b9949cd3d5fe9cd224311ccf611f9cc478247cb82671bcb214f4fca63322bca3cff01c9e265edc9911ba5c96dabebc96a27d9c95abd92c945605bc88d9223c8673e74c861f688c80eac0ac76058dbc730266bc6bc353dc639282cc61e73d1c5c05a0ac57678aac5687563c56630fac4f17584c4d5dc71c4c92326c4b2ba15c47709d4c45af3f8c3e25d53c2a30e25c1ae50e5c1a5fa8ec1894602c11c134cc11ae565c10ff2eac0c0a2aec03691f8bfdf6843bfa849dfbf40bc43bdcc3644bd67066dbd343ab3bcb499b3bc9c0c5f
  | 7, 10 => 0xe48b1455e485ba91e44caa7be444d4e2e42b8b35e3d9d697e326e885e23069f9e144e1cae13c0a65e123dac1e0f8803fe0dbc101e0d99f93e0c3e70de02ea024e01c9ac7dfc005fcdf6a9961df2f56a6deea97d0de096a95dda7b50cdd8c6fafdd8438efdd2152bcdcc11cffdc3d052adb8828b0db80ec10db57c61adb126aabdae8fa02dacbd15ada7d8061da208f12da117184d9ec8cf9d9c529f5d969bdaed92f797bd90dbaecd8c49050d8b3a6c1d8196692d7fe2135d7e9df34d7bdf7b7d7b762f6d7ae5afcd72631afd6848cf5d675aa21d6324223d4ac1b9bd4a27a0dd49d8724d428b06cd3c5372bd2f411f7d2350ccad1c2410ad10f2d3ad0f9b3c2
  | 7, 11 => 0xf85763bff7af1987f766e720f7215584f6e9d742f6d0cfe9f6968bb6f6819ca5f664d10bf5ffd47cf5ef83e5f5d7378cf53df61cf4f981c9f4c3c61ff48dc47df3cf99bdf37ced92f2d95ea7f28d37f9f264f621f1ee5b8bf197618bf0d5e2a6f0b3f493efc08131efb7bd87efac982cefa41107ef5f70faef55f99ceefdf988eee682d4ee9f484bee5c41c7ee1c3b25ee0f2c2aed6c2a85ed145c1aeca9b022eca061deec9982bdec63bf3beb7388ebeb22e140eae07d5beab87239ea9f9bb1e989b9d4e8bdf12de8b96856e75ca57ce7151fd0e7014dfae6bd7ad1e6ac7296e69c1567e6912d39e603d098e5d3c32de5cf861ae56d3d5be5661d35e4b8cef4
  | 7, 12 => 0xffefecafffed5e5cffdf9f6affd52eb8ff8e117aff089962fee3b517feda9194fc5978d2fbccd141fbb3eaeffb914d86fb90b969fb7b65c8fab6f2d2faa06856f9fde3c6f9f3480af9ceb346f8e7fe4bf88a04c2
  | 8, 0 => 0x12afea6012859ef0120d0f3e12034bf411f56dd811f2fca410fb98ac10a6b05d0fc3b1df0f3fa5900f3ad1d20f0eb80d0edacd9f0ebf39420e1ba54d0e0815b50dcb36fc0d35e4690c773f860c6477820c5d09e50c51f0e90c0d30c80bfe0a830b0c56a20b0609310abeb7b10a7c280e0a79ceff0a39349c0a2c15650a1fa6d609d68ccf09b19a35091c800908f35af2089092cb0833f0810816e3da07db97c807c4f17b077fc41e069910f8068a02260681adb4060e483705dedabf0542e9eb053879fc04f8aa7204d9263804c06354040b579703b7b653033360f9031a46c501dbcf080177affb0163536b011ae94c00ddf2a3006724390028e6e600274461
  | 8, 1 => 0x2a68cb132a134ad92a03bd0c29c1469029b90324299e18fb298748792946da2728e43b1e2835eea3281f543527dc96a02739bf7126e82b0126516308254a64ef24ebbc02247c3e7f2406283b23d66c012337f35b22e2f89f227957f72227758f209f67771fdcceb81fbbfa2b1f233dd11ee09f861e4a28f41e4504de1dedaf2f1d6cc1251cca14431c4f9d401c4397801c21cf931bfa5e071b7a5e6c1b23c1681afe2ed51ab270b81a8a871e1a19358c19cec221198c70731884162217beeb921795e8971783eafc168f19c11674c538166078f415ecdf7b15d59321152eeb8e1526407d14675938143b447a13d5d67113753dcd13741cbf1363b45d13172ba7
  | 8, 2 => 0x3f2081f13ef803273e95daab3e5686343dd5d1c13d5b38783d4653de3d421e443cc3a4413c5a87423bec44403a9b4ae03a5d6d8d3958a0f3394fb8b4393070e138e13390386f3fd637933a55375cae6737599ab236c21e2336b8da2f36703f893670394336650291360eea82360b263135fd6649357b370535758c3a351f4ba534f24128348ca959343d60ba3415ef493380ffa7330fd5ca32f7a62632c6f131326090e2322fe9df321af59831e4c1ee31caa44b316461b031604e143157935130f8a768307e3de22f6adf782efa42272eaf12402eada9342e8161812e4d59812dc2dfc42dbc729b2c76797b2c6d94d32c54b4db2c1b908a2a92cbe42a709c15
  | 8, 3 => 0x53e616ec53a138d55398c6f2536d36bc530624a652d9dbb352c743405288adbf5259d3f651e8ca485169f3c25148bef54fd261444fb656414f47666b4f23b3f54eaf31d84ea4dd984e456e254ddd2f934d8b8bdc4d6518eb4d1f0d0a4c976bcf4c197ce34bc1e32f4b8bd0864a558d764881287348729a8748262bfc475dbbe84732c7a14729fcca4719203d46710d20465611ed462a81b7455186bb4550b8f7454ab35b451cc42c451304ac44fac76444bce07c44a1f9124464ac9d4328eb0142f46acb42a966054273a13c426ce24241bedf3841a5e610416d3a76416b83fa41579f7d40fbaa5140bb7374404f1c0b404bf1994005044c3f96d4a93f3c6838
  | 8, 4 => 0x679d2e7c670c27f9668492776673a3f365a9e554658d4dec653f8376650d0185649c97a1641f140363e0daa3638c7ff96379968f632cf89862e4a82462df2e226256236e623d59bb61cbcfb861c4ca0961ba2ea661aab76f615fcb71611f4c9560de9ed760b4fdac5fe8db155fdbcaf95faa0f485f41db0e5f0070025ec0a0d45e76f40d5e46c38d5dd3a1255d9313835d16d8ca5ce185ba5ccd19515c4f4d0e5c19f3645c09abb45bf1e6dd5b79572b5b642e405b5f44915abc8ed05ab1743c5a9e160e5a85d80d5a659f515a3189ca586cdc5d57fb0ff157b36da457071c3856e8bb2356d70d6f56cab36255ca6f1f54faa4b6548865cf547a381d54645100
  | 8, 5 => 0x796de2c778cb407b789c2ad678668a14781b5a2d77d54625775fe21d76f5200b769239d87610422375f5044775799391755088bc7506df3b744b2fc67432ac4a73ff13d173f5bfea73e2a59b73c806ee739aba4d737eae2a72ddcc4d726882b6723112c2716e180b712eded370c409cc709f29e0709007b3700d6a296ff842d26fefbffa6fe334a96fc23a426efb5b9c6ecbe70b6ebce14c6e9f6f316e99fac66ddf9bf86dc9ac696dbc6b376db13d6a6ce1db266c7230226c3fb0cc6be59fe46bdfc9916ba5f3e66b6945db6acc2b266aad1ab56aa6156169f7689d69a020e96992b6f7698745fb6905f1de68f2e2c1687be4eb686b79bd6820446d67fd978d
  | 8, 6 => 0x8e9eb3de8e6174548e53f6198e51afca8dbb17a38d6196138d2ca4e58cf9d90f8c9532ee8c2c63ac8bfe1f158bd5dd3d8b313f378a59084f890870db88d05816888cc9de887fc3178870e3ea882cc929873abcfc86ca8c4986ae6631869920c3863e8dca85e9baae848e7339847d64f584515c62843c1303841082cd81a96b4a81825f1680f867438033a9f3800163fe7fd0a08c7f3218677eb1fcf27e66cd0b7e5546467e439ce07e29b6107e22d36f7df89e587dbe67387da9a8a77d8efbe07d4fed507cd1c3137c5139427be7163e7be224367be06ce07ba151157b9511f57b4f81ea7b36ec387b34b1e67b0689127a7d51517a72d5957a4a86af79eed83c
  | 8, 7 => 0xa9167427a8836763a87d0737a854886da8249728a7d6ccb2a7b45779a787170ba6c36e48a69ea38aa637c91aa570bcdca4f402a5a4c972f6a4a1cf37a41dbc29a3a5a005a31aba40a2dc573ea2856c09a250b03aa1f93924a1d9244aa1227608a11191f4a02f27be9f665d639f0c4dd99e57715f9e2ebeaa9d99e6009d7dd3be9d5b548d9d4346a79c702a6a9c2db8489b2729919b2579739af4a6149a6fb1559a24df7599e605dd9980045f980b978697a08bf0971576b396d0746a96bfd52d9676bde995a5e4029501a08593ed392e92e0a5cc92b76c1d92271bc392251e769222e77090ca03d590bdf7528fd5b8278fb8059a8f7e85b78f76f72b8f50254b
  | 8, 8 => 0xbf203be4bf043721beaa9bedbe46a967be3cff8dbe137c31bd343ab3bd29a123bcb47917bca839f7bc61b383bc493651bbe65413bb314856bb004d94baf6b536bac7e909bac266c8b94a71c2b91526ddb8a6039ab893fc46b78bf1b0b777c4cfb7304f88b64c94f2b5f3d32ab5c96880b54ee1f2b4bc9425b41962a2b398956eb36f1e86b359fd8cb2fefee4b2f317fab1c03c6db12b8a76b0e519a9b0ba412eafe6373aafdf0f0dafb0ccd5af890e33ae97cbcaae42d19aadb40031ad4d2290ad2b887fac905a35ac590283ac36fad4ac0707d9ac03c689abb93d63aba72f48ab8d39dcab8343f3aaab0016aaa5def9aa8f5ebaaa179779aa0ea173a9dcb0da
  | 8, 9 => 0xd2ffd68cd2ef6187d2ef3c3dd292fa8ed2353266d22a196ad220727dd20732cdd170931fd0a04b2ccf56029bcf2bfc21cf2a06eacdf784aecd221a8ccd12eb77cd087d4bccf611f9ccb1442eccaea0ebcbf8a2e1cbc2a3a1cb9ed109cb4cccc0cb1b126ccacc134fcaa8a944ca6f605dca247a61c9c5b1c5c88e04d1c7b2b977c78ef939c749d4ecc6fce2b0c6961c3bc665ab70c65c11b6c5b466f5c56e85b2c5535e2bc541960cc50159e2c4fea445c401c7bcc3fbbc62c3c94e1ec397ce49c35c2706c31a71ffc30c1d85c2f82f95c2938dd3c2838668c2797b39c267a10bc25b793ec1c961a3c1c7c6d9c1b2fdc6c1a17268c188a4c0c01f313fbf604b5f
  | 8, 10 => 0xe955a311e90c618ae8518078e79942e3e7919837e7484ecae682d354e5b9d19ce5b3348ae591dc4ae4f1973be4c3df4fe48b24f7e42de242e2b31bb3e2a438f4e2699555e25122e0e1daa23be1b418c1e1424fc0e052c65fe02ff8c6dff6d8e6dfdc66f4df80c0bcdf7e4a35df752a01df632782df3590d5df333469ded08536dec9a6b6ddcd7784dd4e61d9dd2676c2dcdb46dbdcae7700dbadbba2db8f2f5ddb22e5a3db194a79da3e4308da3bba91d980a4dad94d664ed909a4cbd8bf007fd8a058a1d85dc771d7cb2525d76b586dd744e4e4d70629ebd702bf77d6d9413cd6069045d58cc4afd56e1b5dd54d50f2d49761c3d33a43c5d3360f72d303e22a
  | 8, 11 => 0xfd7c02acfd04dd5bfc9a46a4fc5f5fe7fc481500fbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa15893bf98822def88aecd1f8213c27f7e43a7df7a2ccccf6ba45b7f6b1a46cf65a6128f5fca222f589f083f50052a3f4eb2b32f4ea3e47f4d53b27f4abbd70f4873ac1f4063ffcf3f7ad9df3e99500f3b5d1abf3af6996f383df66f3481209f2d2750bf2721ab8f2355aabf1c13b9ff1b3c92ff1585dc2f1551f9cf110d2ecf0ca0198f06af465efa70086efa22a00ef56e089ef463ff4ef3c85c6edc89cd9eda38237ed4cb68ced407379ed235708ec87022deb9a0147eb6e52dfeb2abf7bea52f08fe9c11186e9b0e5b2e98d012e
  | 8, 12 => 0xff26a433fea82cddfe120a71fdcbb131fdae81a5fd95197e
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6ddcd7784cd087d4bc2f82f95b2f317faac905a35aa179779a31aba409222e77085e9baae7b9511f56992b6f7586cdc5d475dbbe83f2081f13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x14430480000c018a402000000000300000000018014420480000000000040000000002
  | 6, 0 => 0x3088090280000038400000000c208006110120500300629008000000000800c218240a00060c520100000408800000003841000000142019c214c1307000306290080148304810000002020800510c120200000628808000000000c0000000006006210120600290609020018430481400000000060000000007002886090046518314c180000024200000004010000300629008014830481000000000040061101205
  | 6, 1 => 0x30014830481000000000040000006100000000708200000324414000000000400000c1100003088090280000008410000020020000621012060030062900800183148073842a0260e005108120000290609020000040041000001822080000000008000000000400000000008000001c20000600c520100000080800000004041000c018a402006110120500308809028000004041000a41824080062101206
  | 6, 2 => 0x208820000004841000c220240a00520412040000000001801483048100000004200000000a104
  | 7, 0 => 0x108500000204408000000000e00000c11050000064882800003044140000000004000000000b000000b08500000028408000002421400000c1100000000000500000500404006282840c0000000007000000708280000058418000018220400000000080000040880800003144280000024214000000e10a000000000400000000008000000000c00000000060000064882800004044040000000000000000a101
  | 7, 1 => 0x808000000058404000000000400000000030000007080800003144040000014200000001610100000808808000000002c0000000014000000000b0000005080800003044000000000000000000000a000000908280000000004000020220a000000000a000000508500000304410000001c20e0000081100000006088100000008400000002c20e0000000002000000508000000000028000018a2020000000008
  | 7, 2 => 0x5800003144280000000014000000000700000608820008530481c000018220e000000210a000006288080000058418004281c40e0000002101000000000480000040410000001c20e0000000008000004088080000314404000002420e000000610a000000000380000000000000000000e000000a10000000628808000000001c0000102200000001410700000a00830000031442800000000120000000006
  | 7, 3 => 0x50000020440400000042080000000000000000708200000204428000002420a0061101205000000108500000058428000000000e0000016107000000a083000003044100000102200000000000a00000090808000031440400000000060000081101000006488280000028418000000000a000001410100000010808000002842800000000140000081102000006288080000000028000002c20a0000081101
  | 7, 4 => 0x200000038410000002c20a000001210100000000008000000000000000042140000101107000000a080800000384100000020200000000000300000608828000000001c000001c2000000016101000000708280000058428000002c20a00000121010000000001000000284280000020204000008110a0000000000800000504040000024214000000e10200000628850000030440800000242020000000005
  | 7, 5 => 0x2442903800000484000000080200000001410100000208820000000001800000042080000000007003006290080118314818000001c20a000000000a00000628850000030441000000000060000000000000000000080000038400000002c214000008110a00000000040000040441c000018220e0000010104000000000300000404404000001c20000000811020018a809030000003840400000000140000000006
  | 7, 6 => 0xb08500000058428000000000200000061020010a4a903800000284040000000002000000000100000608820000030441000000000100000000001000000508080000048404000000000a000000000800000608800000040441c00000000000000000008000000908300000058428000020021400000021070000000000800000000140000000004000001210a000000a08280000048414000000000a00000c1105
  | 7, 7 => 0x18000004040800000000080000000000000000a0808000040440400000000160000000006000000a08280000000004002098a40c000000000600000000020000031442800000142080000101106000000000400000000004000020220a003140220600000800820000000002c000020220a00001011010000000002800000000140000182200000001210500000000028000000001c00000000140000000001
  | 7, 8 => 0x108200000040400000018a214000000000a0000007083800000000140000000008000000a10400000808828000004840800000000140000002100000000108380000040400000028020e00000000040000000005000000584180000202202000000a10a00000080820000000000400000202040000000003000000808000000008428000019220a0000000001000000000100000000000000002420e0000101101
  | 7, 9 => 0x5800000484180000000002000000a1010000001083000001044100000102202000000e104000000a0828000040441c000020220a000000000700000000050008505081c00000042020000012104000000a08380000018428000000001200000000070000000001000c50288180000000004000000000a0000007080000000000040000000014000000000100000840850000000001c000002420000000c1107
  | 7, 10 => 0x508200000500414000000c2140000016107000000a0828000000000800000000100000101101000000908200000324414000001c20e000001210a000000000300000050418000018220a00000c5101000000708500000204404000002420e000000000000000000028000005040400000802000000000006000000708280000018414000002820e0000002101000000000380000048428000002820c0000000007
  | 7, 11 => 0x508000000024404000000c2140000000006000000000500000304408000000000600604c5206000000000380000404404000002420e00000161010000000002000000000280000028202000000000b000006088200000038404000020220a0000000000000000808200000314428000001c214000001610100000000020000000000c000018220e00000121010018a0b1030000000001400000242020000000003
  | 7, 12 => 0x5080800000284280000000006000000000a000000000400000008404000018220000214c9207000000000000000038428000018220e000000e10100000608820000004841400000000140000100100000000308500000000018000002820a000001410700000408850000000000400000042140000081100000006288500000304400000000420a000001610100000050830000005041c000000000a0000012106
  | 7, 13 => 0xa08080000404414000002c20a000001610100000000058008540481c00000000060000012107000008088380000028428000002420200000c9105000000908280000000004000001c2140000012104000000a0808000000001c000001421400000c510a000000b083800000404080000102214000000000a0000000001000003044000000024214000000000a000000b08380000008428000000000a00000c5101
  | 7, 14 => 0x6088200000000014000000420000001011060000040885000000000180000102202000001610a000000b08500000000008000018a202000001210a000000908500000058404000002c202000000210200000010808001a21481c000018220400000000000000040880000000084140000102202000001410600000808830000000001c0000000010000000000b0000003080000000000100000000006000008110a
  | 7, 15 => 0x48000000002800000000020000000005000000b085000003144040000000002000000000a000000108000000050404000000000e00314d520600000648828000000002c0000014204000001610a000000000580000000014000000c214000000000a000000000300000040400000020220a000001210a002326290300000000004000000000c000000e10000000010820000000001c0000182208000000a106
  | 7, 16 => 0x708080000058414000008020a0000000008000000000300000028410000020220a0000002105000006288500000324414000001c20a000001210100000090850000000000c000000000c002140220700000000000000040441c000000000a000000e101000000108380000000018000000c20a0000081100000000708280000000028000002820e0000000001000000000100000404404000000c20a000000a100
  | 7, 17 => 0x10000005841400c420240c00000021050000060880000000504140000000014000000000a000000508200000008418000000000a0000000005000000000500000000008000002c20e000000e10a000000000300000028410000000000a0000000005000000000180000000000000018a202000000000600000408810000000001000000242140000002106000000a08380000038404000000c2140000006102
  | 7, 18 => 0xb08080000324414000000420e0000012106000000000280000058428000001c20000000121020000080883000000584040000000004000000000600000000018000002842800000242080000014107000008088300000404418000001c20400000000060000000001000000584040000000008000000000a00000000018000040441c000020220e00000000000000000001800000000280000000006000001210a
  | 7, 19 => 0x60883800000000280000202202000000000900000808808000004040000001822040000000001000000508300000000028000000000a000008110a00000090820000005841c0000000004000000000a00000000010000000000c00000242080000010100000000000400000038410000020220e00000000030000000004000002044040000024200000001610500000408810000000841400000000060000000004
  | 7, 20 => 0x30828000005041c000000000a000001610a000008088280000058414000002c20e000000a101000000908380000000004000000000a00000000040010a0b1038018021481c000001c2080000000001000000a08080000404414000002c20e000008110a000000a080800004044180000000006000001210a000006488280000048400000020220e000000000a00000000000000030441c000001c20e0000012100
  | 7, 21 => 0x808200000048414000020220a000000000a000006488280000058418000020220a0000000001000000908080000038428000001c214000000000b00000000030000000001000000000140000012106000000b0830000004841c000000000e0000000001000000908080000000010000002c20c00000801060002462903000c532481800000202080000002106000000000400000018428000000000a000000000a
  | 7, 22 => 0x380000000014000000420e000000000a00000000010000003841c0000000004000010110100000000000000004841c00001022000000000009000000000180000008400000000000c000000000400000010808000000002c0000000004000000e10a0000003082000000084080000000016000001610500000000028000010041400000000000000016101000000000380000000028000000000600000c9105
  | 7, 23 => 0x908280000000008000000000600000c1104000006088380000314404000002420a000000000700000090808000000000c000000001200000c11050000008082000000000000000182200000001610500000000050000003841400000000060000000001000000b083800000000000000102204000010110100000070820000004841c0000000014000010110600000000018000031440400000000040000000007
  | 7, 24 => 0xe10100000090850000005842800000242140000000001000004088500000008414000000000c000001210100000030800000000001c000001c20e00000c510a00000000038001a314818000002420c000000000a00000000040000000002c00001022140000000006
  | 8, 0 => 0x380000000024000020220c000000000a000000000300000000018000018a2140000000007000000000500000000010000001c214000000a10a000000000100000000028000000000e0000000005000000000500000000018000000000c000000000700000408808000000001c000010a20e0000000005000000000080000254428000020220200000121060000003085000003044100000004202000000a107
  | 8, 1 => 0x3080800000000140000000002000000000400000000030000000001c000000000a00000c51060000000005000000000180000000014000000e10a00000000020000000001c000008220c000000000700000000030000021441c000002c214000000000100000000010000000001c000000000c0000012106000000000200000000004000002820a000000000100000000008000000841800000202000000012105
  | 8, 2 => 0x280000000028000002c21400000000070000080883000000084040000000008000000000700000010820000005041c000000001600000c110700000000008000000000c000018220e000000e107000000000300000404404000001c20200000c510600000000000000005841c00000000140000000001000000000300000000004000002420e000000000100000000050000005841800000000000000000000
  | 8, 3 => 0x4000002820a000000e10a000000000280000000004000000000200000000070000000002800000000040000000014000010110500000000008000005041c000020220e000001210a000000000500000304418000000c214000000000600000000030000000001c000000000e0000000000000000508300000204404000000000e000000000500000000010000040441800001022140000000007
  | 8, 4 => 0x380000304400000000000c000000a102000000b08080000000028000000001400000000070000007080800003044140000004202000000000100000000028000002841000000000000000000005000000000080000000014000010a20e0000000006000000000380000000028000000c202000000000a000000000300000000028000002820c0000000001000000b08080000000028000000000a000001210a
  | 8, 5 => 0x300000000028000000000e000000000100000000050000000001c000000000c0000000005000002088300000000028000008220c00000411060000000003800000000140000024202000000000a0000001083000000000280000000004000000000a000000a08300000000014000000420c00000121070000040881000000584180000000014000001610700000408808000005041400000000140000101105
  | 8, 6 => 0x300000048410000000c20c0000000006000004088280000000014000000000e0000000005000000000000000314418000020220e000000000700000000050000001840400000000060000000006000006288300000000028000000420a00000000010000000000800000000180000102214000000000200000000008000000001c0000000000000000e10a00000000030000000000c000002820e0000000001
  | 8, 7 => 0x80000000028000010220a0000000005000000000380000000014000001c2040000006106000000000280000000004000000000e0000101107000000000380000008414000001420c0000002100000006488280000000020000018a20c000000000a00000000038000000001c000001420c000000e107000000000100000000008000000c214000008110a000000708080000048428000002c2020000000007
  | 8, 8 => 0x1000000584040000000002000000000a000006088380000314428000000000a000000000a000000000500000000008000019220a0000000001000000308500000000000000001c20e0000000005000006088300000000018000000000a0000000004000000000500000204428000000000200000000060000000005000004044180000000002000000000a00000030828000000002800000142140000101105
  | 8, 9 => 0x3800000284280000000004000000000a00000000028000000842800000000140000016106000000a8850000000001000000000140000000007000000000500000008428000002c20c000000000a000000000000000018414000002820e0000000004000008088300000000008000000000a000000e10a0000000002000000000280000000000000010110500000010838000031442800000242140000000005
  | 8, 10 => 0x30000000001c000000000e000000210500000000040000021441c000002c20a000000000400000000010000000001c000000001400000000090000000002800000000040000000008000000000700000010838000000000000000142020000000000000000000100000000028000020220e000000e10500000000038000000001c0000000006000008110a00000000050000000001c00000000140000000007
  | 8, 11 => 0x908380000204428000002c20c0000000004000000000380000000000000000000a000001210600000000030000002841c00000000080000006106000002088300000000014000000000c000000000700000000008000000001800000000080000000007000000000200000000004000010220a00000851070000003083800000084180000000002000000000a0000000003000000000140000000004000001210a
  | 8, 12 => 0x308280000038418000008220c000000000a000000908500000058428000000000c0000006107000004088280000000008000000000a0000010102000000000500000000000000018a20c00000c1106000000000280000058428000000420c0000000001000000b0828000000002c0000000002000000000a000000908000000324414000001c20c000000000a00000000030000000841400000000080000000001
  | 8, 13 => 0x380000000028000000000200000000010000000003000000000280000000004000000610500000000020000040441c00000000020000016107000000000280000000014000000000e00000c5101000006288300000058414000000000e0000085107000000508080000000028000019220a0000000004000000000100000000018000000420e000000000a00000000050000000000800000000080000000005
  | 8, 14 => 0x50808000000000800000000020000000006000000b08280000000014000001420e00000000050000000003800000484180000000014000001610700000808828000001841c00000000140000000005000000000500000000018000000001400000000060000000003000000284180000000010000000000500000000050000000001c0000004214000001210100000000040000000000c00000000080000000001
  | 8, 15 => 0x80000304408000002c20c000001610a000000108500000000028000001c20c00000000070000001083800000584140000000014000000000100000000038000005041c000018a20200000c910500000000020000000002800000000000000000001000000a08300000018418000018a2140000000000000000000500000000014000000000e0000000006000000000380000000028000002c20c0000012107
  | 8, 16 => 0x708280000000014000000000e000000000a00000000050000000001c000018a20c0000016107000000000000000000020000000001200000c5101000008088080000000018000001420a000000000100000000050000000001c000000000200000c110600000000010000002842800000000000000012101000000000280000000014000001c2080000000007000000000080000000018000018220c000000e106
  | 8, 17 => 0x50000000001c0000000014000000610a0000000002800000000280000000014000000a107000004088080000000028000000000a00000000070000003085000000504040000000002000000a105000000000280000314404000000c20e000000000500000000008000000002800000000000000000005000000000380000000028000000000e00000c110500000000008000000002800000000080000000006
  | 8, 18 => 0x380000000004000000000e000000000a00000090830000000002800000000140000000006000000000080000050418000018a2140000000006000000708500000000028000000000e0000012105000000000200000008408000018220a0000000001000000000080000000028000010220000000000040000000000800000584280000024202000000000500000070850000000001800000142000000000006
  | 8, 19 => 0x6088380000000028000002c20e000000000a000000000000000000000000002420a000000000a00000000008000000001c0000000004000000a10a00000808838000000002800000000140000000006000000000300000000028000020220c00000000070000000003000000000280000000008000000210a00000000028000000002800000000000000000004000000000080000000004000002420c0000000006
  | 8, 20 => 0x80000000018000000000c0000000004000000708380000018418000010221400000c510a000000508300000000004000000c214000000a10500000030810000020442800000000000000000001000000508380000000014000000000a00000000020000000001000000000280000028202000000000a000000808200000000028000002420c000000000500000000000000000002000000000140000000000
  | 8, 21 => 0x14000010a20e000000000a000000308300000008418000000000c000000a10a000000508280000404404000002c21400000c11060000000003800000000280000024214000000000a00000070830000030441400000042140000000005000004088280000048428000000000a000000e1050000000002800000000100000000002000000000a00000090828000030441c0000000000000000e100
  | 8, 22 => 0x500000000010000018a20c0000000006000000108500000000028000000000c000001410600000000038000000002c0000000008000000000a000000000300000000014000018220c0000101106000000908380000048408000000000a00000c1105000000000380000038418000000000c0000014101000006288500000000008000001c20a000004110600000000050000000841c00000000020000000005
  | 8, 23 => 0xa08280000000010000000000a00000c510a000000308380000000004000000000c0000012107000000b08500000000028000000000c000000000600000000030000000001800000000000000000001000006088380000000014000000000a000000a10a00000000028000000001c000001c20e00000000060000000001800000000040000000014000000000200000428838000000002800000000140000014106
  | 8, 24 => 0x40000012105000000000080000000018000001420c0000000000
  | 9, 0 => 0x300000000018000000000200000000010000000002000000000180000000002000000000a0000000003800000000180000000014000000000a000000000100000000028000000000e000000000a000000000380000000018000000000a000000000600000000028000000001c000000000e000000000a00000000050000000001400000000000000000005
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 2 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 3 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 4 => checkCutEntry dom_109 roots_109 7 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 7 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 8 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 9 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 10 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 11 => checkCutEntry dom_118 roots_118 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 68 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 68 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 637 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 637 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 412 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 412 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938439722400611751576993792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_111635__k11_aux

theorem PEqualNP.Outside.V_meta_111635__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439722400611751576993792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938439722400611751576993792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_111635__k11_aux.upper, PEqualNP.Outside.V_meta_111635__k11_aux.lower⟩
