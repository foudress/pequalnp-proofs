import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104866__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffff0000ff000000aa00000000000000ffff0000ff000000aa00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000ff00f000f0f0000000000000fffff000ff00f000f0f0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffccccff000000aa00000000000000ffffccccff000000aa00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff000ff00f000faf0000000000000fffff000ff00f000faf0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcccff00f000f0f0000000000000fffffcccff00f000f0f0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcccff00f000faf0000000000000fffffcccff00f000faf0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 88), (25, 57), (25, 89), (41, 57), (48, 112), (49, 57), (49, 113), (56, 57), (56, 120), (72, 88), (73, 89), (80, 88), (80, 112), (81, 89), (81, 113), (96, 112), (97, 113), (104, 120), (105, 121)]
def r1sG : List Nat := [24, 25, 25, 41, 48, 49, 49, 56, 56, 72, 73, 80, 80, 81, 81, 96, 97, 104, 105]
def r2sG : List Nat := [88, 57, 89, 57, 112, 57, 113, 57, 120, 88, 89, 88, 112, 89, 113, 112, 113, 120, 121]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89168641880152, 89271318435952]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x781f80f3ef81e3eb2377fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d1fafffff8bebeb2777ff55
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (20, 52), (24, 88), (28, 60), (28, 92), (36, 52), (44, 60), (44, 108), (48, 52), (48, 112), (56, 60), (56, 120), (68, 76), (72, 76), (72, 88), (80, 88), (80, 112), (84, 92), (84, 116), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 36, 44, 44, 48, 48, 56, 56, 68, 72, 72, 80, 80, 84, 84, 96, 100, 100, 104, 104]
def r2sG : List Nat := [76, 52, 88, 60, 92, 52, 60, 108, 52, 112, 60, 120, 76, 76, 88, 88, 112, 92, 116, 112, 108, 116, 108, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [61763380333620, 114470413677644]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xf80fe0078f1ec06cdd3610fbfff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd0feaafcf7ed2fcdd7635fbfffa95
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (34, 98), (35, 99), (41, 57), (42, 106), (43, 59), (43, 107), (48, 112), (49, 57), (49, 113), (50, 114), (51, 59), (51, 115), (56, 57), (56, 120), (58, 59), (58, 122), (66, 98), (67, 99), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (96, 98), (96, 112), (97, 99), (97, 113), (104, 106), (104, 120), (105, 107), (105, 121)]
def r1sG : List Nat := [24, 25, 25, 26, 27, 27, 34, 35, 41, 42, 43, 43, 48, 49, 49, 50, 51, 51, 56, 56, 58, 58, 66, 67, 72, 73, 74, 74, 75, 75, 80, 80, 81, 81, 82, 82, 83, 83, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [88, 57, 89, 90, 59, 91, 98, 99, 57, 106, 59, 107, 112, 57, 113, 114, 59, 115, 57, 120, 59, 122, 98, 99, 88, 89, 90, 106, 91, 107, 88, 112, 89, 113, 90, 114, 91, 115, 98, 112, 99, 113, 106, 120, 107, 121]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [91376288624728, 82648512419938, 115806467938416, 56192456087609, 81613696481624, 27939487572568]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 2
  | 5 => 6
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9538eeea0b0f3918
  | 5, 0 => 0xff4679d479bf7e286cd0785b4acd958730ea1f8603e933fa
  | 6, 0 => 0xd717d1f4d2ab8fe4cd1a0691b25c85779f9a64967dacd9be7d4e94aa599af9dd595bf14b569c0c2d41e4e9c000801e3f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0f0f000000000f0f0f0f00000000f0f0c0c0f0f0c0c0000000000000000f0f0c0c000000000f0f0c0c00000000f0000000f0000000f0000000f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0f00f000f000f000f000f000f000f000fa0a0a0a000000000a0a0a0a00000000f000f000f000f000a000a000a000a00f0f0f0f000000000a0a0a0a00000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000a0a00000a0a0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
  | 0, 2 => 0xf0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0000f0f00000f0f00000f0f00000f0fa0a00000a0a00000a0a00000a0a00005050505050505050505050505050505f0f0f0f000000000000000000000000a000a000a000a000a000a000a000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x288244188204
  | 5, 0, 0 => 0xa75300a33982053994b0294ca4814a81040a5398245
  | 6, 0, 0 => 0x58a73282c029ccaa81805328340300a732a606015073040c029cca9018a7328208b80a7128206014e65400c0399417818053a82e0300a7329a06
  | 7, 0, 0 => 0xa7328206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 39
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
  | 0, 0 => 0xff00ffc0ffc003f3c0f3fff0000ffff0003ffcc00000000000fffb00000003c003fccccca0db6dbfffffc00000
  | 0, 1 => 0xffff0000fc3ffc0c3f0c0cc00000db603c003f000d36ff00000db60003c3cf38ef800ff000d80d803ffcfffeff
  | 0, 2 => 0x3fffffffffff0db6dbfc03fc00fc000cc000d80d8ccccd7c9249ff000000000300032000d36
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaff5cffd4ffc157f3d2f3fffaaa3ffff4bfffffeadaedffaaa3ffff4a815573d253fccccca5db6dbfffffeadaed
  | 0, 1 => 0x555c0000b43ea80c2d0c0cc88825db64bc157f3d2f3fffaaa3ffff4957c3cf38ef8aaff5cffd4fffffffffffff
  | 0, 2 => 0x152512fffffffffffd54028c00ac088cc485d94d8ccccd689249ffaaa3ab6b0301132152d36
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc71ce7d460d528e8249a578420203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (20, 52), (21, 53), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 52), (37, 53), (41, 57), (44, 60), (44, 108), (45, 61), (45, 109), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (56, 57), (56, 60), (56, 120), (68, 76), (69, 77), (72, 76), (72, 88), (73, 77), (73, 89), (80, 88), (80, 112), (81, 89), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (96, 112), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 20, 21, 24, 25, 25, 28, 28, 29, 29, 36, 37, 41, 44, 44, 45, 45, 48, 48, 49, 49, 49, 56, 56, 56, 68, 69, 72, 72, 73, 73, 80, 80, 81, 81, 84, 84, 85, 85, 96, 97, 100, 100, 101, 101, 104, 104, 105, 105]
def r2sG : List Nat := [76, 77, 52, 53, 88, 57, 89, 60, 92, 61, 93, 52, 53, 57, 60, 108, 61, 109, 52, 112, 53, 57, 113, 57, 60, 120, 76, 77, 76, 88, 77, 89, 88, 112, 89, 113, 92, 116, 93, 117, 112, 113, 108, 116, 109, 117, 108, 120, 109, 121]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [115574104405068, 61763396385076, 93583868260428, 115815492629592, 115574034936920]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x94684d0c
  | 6, 0 => 0xd61221bdce189fc0ab927ca7a22344f88b63455033d087b3
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000000000000cccc00000000000330033003300330033003300330033008888888888888888888888888888888b3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00030303030303030303030303030303030cc00cc00cc00cc0088008800880088033333333333333330000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000cccccccc00000000cccccccc0000000000000003333333333333333cccccccccccccccc88888888888888880330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4625c063625b06a436256436290643258063762506
  | 7, 0, 0 => 0x4362506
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
  | 0, 0 => 0xff00003c000f383e7f3ccb3321ccd9abff0003fff800003fc0ff01ff03cf00c03df8ff0003c00c998bfffffc000000
  | 0, 1 => 0x3ff00fc03f803003fff0001ffc000003ffffffffffff1ccd9a83fff0c7c180c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaea80ff5eab3d455ffa3e7f3ccb3323ccd9abffaa03fffaacaaffe8ff5fff17cf05d17df8ff5157fa8e9dcffffffe4a8553
  | 0, 1 => 0x154005c02800300157f000154c000001b57aacffffffbeeddec2baa005c180c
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
  | 6, 0 => 0xf476c5d5c3e03a50b31c75feaed23dd273bf584e3d78b30f328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x6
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
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (20, 52), (22, 54), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 52), (38, 54), (38, 102), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 52), (48, 112), (50, 54), (50, 114), (56, 60), (56, 120), (58, 62), (58, 122), (66, 98), (68, 76), (70, 78), (70, 102), (72, 76), (72, 88), (74, 78), (74, 90), (74, 106), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 20, 22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 42, 44, 44, 46, 46, 48, 48, 50, 50, 56, 56, 58, 58, 66, 68, 70, 70, 72, 72, 74, 74, 74, 80, 80, 82, 82, 84, 84, 86, 86, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [76, 78, 52, 54, 88, 90, 60, 92, 62, 94, 98, 52, 54, 102, 106, 60, 108, 62, 110, 52, 112, 54, 114, 60, 120, 62, 122, 98, 76, 78, 102, 76, 88, 78, 90, 106, 88, 112, 90, 114, 92, 116, 94, 118, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [63970490207284, 94807616402544, 81734912724056, 81493688988748, 81493487662168, 61694156890676, 110201049068656, 94756076794978, 33115647140404, 81493688333388, 55140037446708, 63970993523764, 55346196532276]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 3
  | 5 => 15
  | 6 => 100
  | 7 => 41
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbcf738f8ab22cac890bf0d85
  | 5, 0 => 0xf027622dded29cd99a121a80959e1cba881ea88d850662b25df69ed35705c0aa4e56ae86394c9bbf29d6492c15b9ba6f142f55ed0ff80bd604136b7c
  | 6, 0 => 0xa419e321a3cadf7e9fe2d8ea9c47d3458f3913ab8e2ce43a8d5c9d228894dcf88870eb7687a198528329b9df7e25c1557cbc64d57cb03c9e7bbcf7f87829dace77c76deb721a0e6b712ef39770e476ec6d8128256be170976806fd8b67b02c5964803cb0646b093c60b214fe6085fd585de930955a0c8e9358781d43576f6dfb567c29555204903b4b190a204900c2cb47d0e34d3e29456d3960d27e37c11af0365b989035b99190321fc6b12f2285752cc3c1982a39445f29d6492c2619a14324ddc689233de51b20b6c2f51fd30ae51f376cbd1d503e851991586418d2a064139df4ce10878fbf0bd32a630794ed70055a1b150466d66f01993be90114de3f
  | 6, 1 => 0xfdfd1678fb022fcefaa842a3f7f4fd23f76ec4ddf14685faef1d8f74ee5d262be90c0443e7bafe93df64ab5bdf56c582dbd65e39d6936ff5d5a02b4fd53f521ecfcc128ccf097fc5cba6fcd3c9dcc0d1c7524398c6f37fa8c6003b02b9965a73b71210b9b6958f96b66e1552b6213bcdaffe837bae5a0ed7adb1ba19ac59e2bfabe7c392a5fb77a3a4a4584aa44baa91
  | 7, 0 => 0xffa47019fb022fceef1d8f74dd5a9d66d37497c9ce630649ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db6515a2731a4ea17fd5a89f0900429eb586be9ea5623e9629d1cc91edaff88ed503768a8e20287d93125077c76deb743552236b3ea21163fab46e635d6ed14900c2cb45cf79b544996c48407e18383b20f4e13960d27e34e3af232cdfff6127880699183a16db17d70c3014e06d2401993be9
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00000000000000000155551110000000015555111000000002aaaaaa22a802a80000000000000000055550000555500005555000055550000aaaaaa00aa00aa00aaaa00000000000141414141414141414141414141414142222222200000000222222220000000055555555555555550000000000000000
  | 0, 1 => 0xaaaa8888aaaa0000aaaa8888aaaa0001555400000000000155540000000000000000888aaaaaaaa80000888aaaaaaaa80550055005500550055005500550055aa00aa00aa00aa00aa00aa00aa00aa0000015554000155540001555400015556aaaaaaa800000002aaaaaaa8000000055554444555500000000000000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000001555555540000000000000000000000002828282828282828282828282828282d5555544550055005555554455005500aaaa888800000000aaaa000000000001555511115555111000000000000000000000000000000002aaaaaaaaaaaaaaac4444444444444444444444444444444
  | 0, 3 => 0x222200002222000022220000222355554141555541400000000000000002aaa80002aaa8000282800002828000055550000555500005555000000000000222222222222222222222222222222231111111111111110000000000000000000000002aaaaaaa800000002aaaaaaad5554444555544445555444455554444
  | 0, 4 => 0x88888888aaaaaaaa88888888aaaaaaab55555554000000015554000000000002aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000aa00aa00aa00aa00880088008800880155415541554155415541554155415542800280028002800280028002800280055554444555544445555000055550000
  | 0, 5 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a154014001540140015401400154014002a802a802a802a802aaaaaaaaaaaaaaa91111111111111110000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa01555511111111111155551111111111122222222222222222aaaaaaaaaaaaaaad5005500550055005500550000000000
  | 0, 6 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a141400001414000014140000141400002aaaaa802aaaaa802aaaaa802aaaaa8055000000550000005500000055000000a888a888a888a888a888a888a888a88801540154015401555555555555555556828282828282828282828280000000000004444000044440000444400004444
  | 0, 7 => 0x2222222200000000222222220000000141414001414140014141400141414002aaaaaaa80000000282828280000000055555500550055005555550055005500a0a0a0a0a0a0a0a0a0a00000a0a0000155555555414141415555555541414142828282800000000282828280000000054544444545444445454444454544444
  | 0, 8 => 0xaa00aa00aa00aa000000000000000155555555555555554141414141414142828282828282828000000000000000055555555555500005555555555550000aaaaaaaaaa00aa00aaaaaaaaaa00aa0154015400000000015401540000000002a802a802a802a80280028002800280055550000550000005555000055000000
  | 0, 9 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955555555111111115555555511111112aa22aa22aa22aa22aa22aa22aa22aa255555555550055000000000000000000aaaa8888aaaa8888888888888888888954015401540154015400000154000002aa222222aa222222aa222222aa2222250505050500050005050505050005000
  | 0, 10 => 0x55555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x24202101d400608082a0406080805
  | 5, 0, 0 => 0x20e04040076001820b2a0140140c101005001098b0401400908089075123c202001d80110c10582512101822001800608080075003c70b04014006082c100500105821a0144841608008600182021801400616085005
  | 6, 0, 0 => 0x1130b044003002224582202980094a2c11048c0048404411806002422242400300128020b04018009082c11f00c2420b044001e7002411014003b00122c11d20018009382c11000c00889082c11b600105823200d300082c10132018009301058200c00b8416088166
  | 6, 0, 1 => 0x2420b02540300160880a32018009082c10058c00889082c1106002422b04403b0012a820b0401800908088000ec01489082c10060010582366403002224c041609800908a011000c00889080880c600105902a640300082c127320180000c1058200a0049808080076
  | 6, 0, 2 => 0x105822064030012d5a0220018009082d98200c0190908088006004448404403b00524448416098009082d89000c0048b04298006006020b0464030012105af2001800908b811000c0048f082c10060010110186403005a242022001800908088160ec00484165401a6
  | 6, 0, 3 => 0x245902a280300301820b040180041609e9000c00202206400760025e04044003005a4448404418009082dd9000c00484043001a6002420b3654030012101011801803a082dc9000c0048416e01006002430416080300122c10a00698009160808a00c004b716d88006
  | 6, 0, 4 => 0x2420b049c030012101000e69800908080800ec00484046c6006001820b04400300126020b2a0184841c088000ee0220e1608800600242102a3003008612102200180091608d8a00c0048405048006004420b0440cb00130058220018009082c13f00c0048416f88006
  | 6, 0, 5 => 0x2420b052c0300121250220018009160880a00c0048420540076002424916080300126020218018009082e41000c00484160801260024c0b04280300222420b04698011121058202c0048220305006002420220023b0012105c6211580041c2c10100c004841640a806
  | 6, 0, 6 => 0x444841640ab00121011018018009082c11098c00484046c0076
  | 7, 0, 0 => 0x121058220003b894a105822001c4b5082c11000e00889082c110612dc20b04400389082e7822001c484160880a00f3848416088007002420220003b1712105822001c484160880c00e2420b04848007121268b04400389082e3022001c009082c11000c00498082c1006
  | 7, 0, 1 => 0x222420b04400389082c1100059c484170811000e2420b68088007002420b0400d300121058202018484562c11000e2420b04400247862420b044003ba12105822001c4841c2c11000e24c0416088007121058272400389082c1100115c004160881900c2422216088007
  | 7, 0, 2 => 0x2420b0440a807002420220300300122c1101401a209082c11000e004841608d80612105826c400389082c1502001c484160881900e004841640a806
  | 8, 0, 0 => 0x48416088006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe000f800000000000007fe7400e000f8000000000ff007f803fce000f87f800001cf007007bbcf0000006667400ffffff8000000
  | 0, 1 => 0xff007fe77fc0000007f80000ffffff8018bff1fff078783c0ce000f8787c3f3ff00ff807fc03ff00007fffc0000ff000000000
  | 0, 2 => 0xffffffffffc00ff00000000000e30ff8ff84430e000f87fff7f30000007f8000000ffe680000000000007ffffff00cce6e66772a
  | 0, 3 => 0xff001900188011cff07000000000ff0000003cc00ff007f80000ff331919988d500cce6800000000ffff80003ff00ffe6ffe77fe
  | 0, 4 => 0xffffe6677ffff00007f80000ffffffff803fc00ff000000000e000f86064322fcf0ff787fbff00000000783c300ffe6ff803fc
  | 0, 5 => 0x1cff07007bbcf00000078783f3e000f87ffffffff33190000000fffffff87c3f300cce6ffe772a00cce6fffffffe000f8787c000
  | 0, 6 => 0x1cff077ffbbff00f00000003cce0fff87ffc3ff00000078003f000cce6e67f7eb1fff07fffffff1cf007007b8000000e68067402
  | 0, 7 => 0xff0000199880000f00000783cfff0000007b800e000f87ffc3f31cf00700003ccfff0077ffffcf1c0000007b80000fce6e6677ee
  | 0, 8 => 0x1fff078000000ffffff807bbcf1cf0070000000ffff007fffffcff00f87fffff3e00000787c000e000f800783c30000007f803f0
  | 0, 9 => 0x1cfce7e67ffefffcce6fffff2ae0ccfefe7f7fbff00f8000000000ffe6e66772ae000f878003f000cce6fe677fa1c0000007bbc3
  | 0, 10 => 0xffffffe66772a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe855fb50542b3b7aa84ffefd4cffffffd5566b392ff507fa9bfcfafffb7ffdbff5cf02f2afbbcf258884e667508ffffffd5566b3
  | 0, 1 => 0xb7ffd4ffefffc92aa007fa994c48557b00102b317aa048783c0ce855fb787c3f36d00af8056403ffaa84ffffd4cb7ffd4d5466b0
  | 0, 2 => 0xfffffffffffffffaa84d556400a30fd0d504430fffffffffffffb7aa84ffefd4cb7fff6d5466b20000002aa994c25cce6e66772a
  | 0, 3 => 0x4800090010001deff7f55522b392ff507fa9bfc92ff507fa9bfcda331919988d525cce6c44662200557b00002b3b7fff6ffefffe
  | 0, 4 => 0x25ddffe6677bbffaa84ffffd4cfffffffffffff92ff5055002b0e855fb70743b3fcf5ff7affbff48502b28783c3b7fff6ffefffe
  | 0, 5 => 0xdeff7f7ffbbffc8557b78783f3e855fb7afdbffda33191110091fffffffd7e7f3b7eee6ffeff6e25cce6eeeff6ee855fb787c3f3
  | 0, 6 => 0xdeff7f7ffbbff10f0002aa9bccfafffb7ffdbff80555078283f06ddcefee7f7eb17aa04afabd4c5cf02f2afbbcf2500a68046402
  | 0, 7 => 0xda2200199884458f02b2af9bcfffaa84ffffd4cfafffb7ffdbff5cf02f2afbbcffffaaffffffcf5ca0042afb94c35fce6eeeffee
  | 0, 8 => 0x17aa048502400fffffffffffff5cf02f0052283ffffd4ffffffcfffffffffffffe80080787c140e855fb787c3f392ff507fa9bfc
  | 0, 9 => 0x7dfcefeefffefffeee6fffff6eedddfffe7f7fbffffffd5566b3b7fff6f7677bae855fb787c3f3a5ddf6fe6f7fa5cf02f2afbbcf
  | 0, 10 => 0xfffffff7777bb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 81 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 81 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 81 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 81 then wireAt i else 0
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
  | 6 => 22
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe0379701d37497c9cbfa0de6a2731a4ea17fd5a897485f958eac80a88d730a098d4c6ee478a8109f74da41bc672c3e165ea12fa059c88df7556cd20e535ce4494b8d866229bc494728dd5a3c1d37a65c1c041e2e14e06d24
  | 7, 0 => 0xbe7047f660b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 100 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 100 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 41 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 41 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (20, 52), (21, 53), (22, 54), (23, 55), (24, 88), (25, 57), (25, 89), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 52), (37, 53), (38, 54), (38, 102), (39, 55), (39, 103), (41, 57), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 114), (51, 55), (51, 59), (51, 115), (56, 57), (56, 60), (56, 120), (58, 59), (58, 62), (58, 122), (66, 98), (67, 99), (68, 76), (69, 77), (70, 78), (70, 102), (71, 79), (71, 103), (72, 76), (72, 88), (73, 77), (73, 89), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (96, 98), (96, 112), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [12, 13, 14, 15, 20, 21, 22, 23, 24, 25, 25, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 56, 56, 56, 58, 58, 58, 66, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 96, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [76, 77, 78, 79, 52, 53, 54, 55, 88, 57, 89, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 52, 53, 54, 102, 55, 103, 57, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 57, 113, 54, 114, 55, 59, 115, 57, 60, 120, 59, 62, 122, 98, 99, 76, 77, 78, 102, 79, 103, 76, 88, 77, 89, 78, 90, 106, 79, 91, 107, 88, 112, 89, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 98, 112, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [82837893624908, 82597309592664, 56449280259184, 54001887240756, 56278655972409, 111270510027376, 82597494928461, 95791515001432, 54071112256564, 95859898928226, 43255864121396, 56209701614649, 55140054289716, 93583901942348, 82666097620044, 78268048437324, 34219470512692, 94687711148364, 111425601296436, 56278721842228, 63901788228916, 49603841516084, 95859900953698, 50707648698676]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 23
  | 6 => 347
  | 7 => 1211
  | 8 => 599
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe9672903e642ba12e0879bbddf450f80d7c0ceb5ca83bd98c05aac41ab27bcb7a8eda474a1730abd7055f82f6f52381e69b86fdd549f2a904bed3624477cbeae3816857735bbbf2532d7668c26f3e1a02282dde914b1837d0db50934
  | 6, 0 => 0x2f3c89112ed9db832db3087c2cebedb02c0715882ad9d71b2a8b95a62a3aba842a337e56298d3aab27f0c346275f41cc2720f59f26a3d23c2696920e255462ca24d0775124b765b721961fe220db73b91f3e2cc31e2eed261cd5ff501b61d2971b3650ad1b0ff2dd1ae8091f19fdb5571943777018c840721873ced117f6bf5a17f56a3c17b86608157b325814881e97147d0d7613bbb6f611cc76e710caa32910591da60f8c32a00f6958e40f025dcd0e9869ed0e665fd20e0882450e0098a10d3fefbe0af391120adbe6b40920e84b0890ab2407fae19b0758b19b06300c4f05476d220520c85f0514166e04d38d1e047e0c7b01c6b552014ff85f00298f0e
  | 6, 1 => 0x5efa6c025d19fff05cb7d2775c6a72525c309c6e5be3b98e5bdaea035b87e26c594311d457fbbaa257f16cb257ae5bd2571b388756ebe03854c0723553da3f9b537f9fa7534f659552d047f651ae6d3d51866d544f9432cb4eabaf5c4df097a04dc6fb6c4cb1dd434b8d0e424b25d1724ab1b3d94a722e714a34104d4835794b46f2ed0e4694f40c4547e60544b851bd4418f5f242b73f0b3fcefa483f400a783dca5a8c3d653fe13ce0411d3b0b7c793a6e66233a21b14539e7a4a439d71feb38ff1d5638f9592738b6f0f438513b6a3826d6cb381685773701c37136a993d135a486ed357e178c34726fcd346e753333b6368d326d0aed3115b9d12fa98707
  | 6, 2 => 0x91a0aabc9030df6a901714208f03bfa28e519c7f8d3b99318cdb9e198aef6b5d8ae045188a0ff7cc89935718890e09fe8851f53d880959f98806151086640d0185c8855284e633c0847b6035842a2a988425e529841fdca8836b2d9e83475d74831a502e82ace7c6828b106f81a858d080e972da7ebaf18e7d8ca2467c7cc7dc7c5f610b7c209f1a7a186714796d243878acc69a77d06ca7773cba42755c976c7445402e737ed1487344c328726281e671a0851d71819bed7009635a7002b88b6e9e80bb6d949f836d714cbf6d0a1c126c2ef1216b494e3969732c7968c0b4db68a48e95675aa7b86673d2cc6382816762ab3fc6625508b661e807f6600190a2
  | 6, 3 => 0xc11ed75ac077bdcdbfe6b102bfb02566bde0deecbd72890dbcc1d6ddbc288e73bbb1fc73bb364e31b99b3e18b96108cfb78103a3b74d1ce6b6703472b66ffb0eb5c1c70eb5473d26b43762bcb2ffc1b9b29fec82b2032258b191fe91b0a9d02bb04f7254af2bfcb8ac739015aae9fe6aaab222b3aa766772aa0c47d9a8c392ffa8b1d0e0a7b5776fa786cbe3a6c8a562a68354fda5187692a3f480dea1905331a1900002a18781cca183f9d59fc9a9aa9e8710619e591c379e2b81c49dfc2c559dcef5139d3eb6529bcc63779b8e206c9a89d73a9a15b9619842c1919841f092977a168997316cc19678232c964927b395aa9ec094ef24d193cd883a92dd9c53
  | 6, 4 => 0xf34bf3bcf2922691f1695614efa4a6ecef640354eb015dd8ea544d0aea049e7de98870a8e9417c70e7cb6f04e7ac0757e770c23ee704dad0e5c6b88de5bbe651e5181cf2e442caf3e386cfb8e269f9f7e1c6e2b9e0f6a5d1e0d78b07e0acd062e0a272b6e05dcfc1dfb5f784df4548b4dd6914b1dc011c16daf4056fdaa2b16cda3af9c1d95f3dd1d837d866d666a158d658f735d63905ebd32d1b91d15ad593d11f36b1cff64b37cf987b78cd86d116ccab5fbbcbdd53ddca97b120ca3d3830ca35382cca13bf48c9f4b815c9cea30dc97127dfc959d2ddc94ac9dac9439cb4c78df739c6e34d22c60c375fc55f5f88c55628cac5409890c4ebd212c399a2b7
  | 6, 5 => 0xffdaa1d8ff8c4ecdff563dabff549a67ff3f1a36fe49c290fdf9306afdf293e5fc6308c7fc32fd15fbc5bd45fab2700dfa705fbafa16ec7bf9739966f9071211f739adcaf661ade6f6422f3ef5d78a13f5c062c2f4b15ba1f490ecd5f45bce26f429240ff35b4d31f3542504
  | 7, 0 => 0xcf334f70cd464e30cd2b54b0ccb350e0c52c6710c5044100c09eee00bb538790b9faaee0b37ca880b0786ce0af567840aef37990aeb891c0a8a9ccb0a8910280a35e04f0a3338700a16031a0a03363809e8b8d709928d3a098f4acd093394830929abb70920e84b090bc3260909518d089a90f10891d3ec0877477e0843ffd7081ffc5a08188a6807b3f6a507689f9507392e7e0728576d06e6a5af06d0221406ad35a006a58873061c45b505b0d54a058fd2730585680904daee2e04d04f7504cf7e76044817e3036ac1880313303702d6b59701d9bbc601cb171101c0a2e701520e1400cb95c900bd337000b2724200a6187500a4a32e008cadbf00086ca6
  | 7, 1 => 0x19011df9188bb06218784c761815c0da180bc52117f82e6017f3691517ed51a617e67a6017dcf0d8179f56e0175f864b175e0d31174f9ed6173fb09716a10851165248d9163d2d1715f2029c15e7beba15e1007b158ea45c15192c5f14eff6b114e9bf2214cde57614415da4143938b01424bc58141078c913feeb2a13fdc17713cca60e13b60eb11385109f1380f38d1360813613563346134c178f132dd71f1297dbf81250a6cc124f981e123adc0e11bc74d311ae482d1130d95410c2f50510820ec2105fae6e1012983e100cd41a10048b0e10037fff0ff995ac0fec53740f6354fd0f5e0e0a0f4dab8f0e6fa2b50e1b81cd0e150fb00df55ab60d1c85c6
  | 7, 2 => 0x27e6dd3527c49a3a2773b8db2757fe68274327e3267858ab264359e626332fcf2604191424c2bbb0249ed5922449b05c24257b6f23daaaca22f80cc922ee04ba22b8d0112290d0282271615e21b89a862180fbc121491ba621330ddb20cf6a4720cd21e820bbe78c20ae5540209172372086e9f02078117a200418631ffdbfd21fe19e721f72cf5a1f4709081edf54e81ed15e401ec9a6f71e43cd461e3bdd201e2ef8a01e2e27a11e1458bc1df8bd821d73a4101cfaceec1cf746f51c8e841f1c71e4881c4519d01c355ec21c0da5871baa94c31b2a1a5a1afada881ae869901aad2f181a8af6b419f6988819edad7f19d173c119796659191b9f8b1911519b
  | 7, 3 => 0x33a7fd0033a2557d33a14aa8339b8a6f338cd1a7337549813352c3963315346132c06a06328181fc327dfa05325fc724323d584732319b26318250eb30f34d8830ea050630cdc6a930c18748309e59c2307aa7fa30298b252fa77c282f8cd8d72f8cbdb42f5dd0b62f4f3ae72f3605002efc0c8a2ea2529b2dfeff862dd4e77b2dd1e7c02dc3a2622da28bf22d9751912d8fa4172d7716ed2d0d35552d054bb12ce16d0d2ce0e2382cc663a72cb4dc712c4f33532c2bc37a2b895bc02b6ded562ae907422a6e6cd02a695e602a6230c02a2a827c29e3487529e0b7ed29e099c429d01c1729aa786a295b6156293cc1c1293bf0c228e7344628b48a2f2896a42f
  | 7, 4 => 0x41af5a81412de94d4126724d407d670a406732c9400d907f3ffaff393fe026c93f674cd43ec2225c3ea9a69d3e96e1f93e80882b3e43a00d3df1af803dab0aa53d6d90453d3953f53d0b30453ced208a3ce05d593cabcc2d3c766e513c6ac7813c2e3a943c26095c3bdd2c653bac22e33b614e5e3af7f12a3a6769953a52722a3a14a5ed3a12801f39c3ebeb39ac2e7f39732b50395d73d2393e297538d819b0388b98203846089137ccf38237c2a592377e35a03718513936c9134d36c2c61036bd191836b585e2365c1b033649fda236269e4a361f61a73615600935eac7603563cfcb352a87163513e2cb34b1ebf234726fcd346607f833dabf4633ca8056
  | 7, 5 => 0x4df097a04deb8f024de6d4564dd685064dab52544da104644d6c88044d4045134d00fea84c9b77ea4c83a5fa4beab7e04b5bdbda4b4d97c54b1f58a54b0bc8984afd6da54adadd764ad77a584aa2c1a44a77870c4a43093d49dd75b7496638ed49509259494dc8ea49383166491384b74891edbb488aaf3a48471d164842a79c483e998a4835794b47d3edab4776b23b4763d51246f2ed0e46b6f1a64663f4dc465d57614634331746250cd245f0c4dc45a8854c459b451e4575c7ca45553f8844c5664a444248e843fe618743f0fb0443ed5e4243ce907843cd15fb4387f5ca434e2aa4434c028142d5da6c428bfec1428814b94281e26241e8299341e127b1
  | 7, 6 => 0x5c5f392f5c51a3b65bf9ce315beaa7ec5bb5aa935b91b1505b4a52075b2f385c5b21f82e5b0e71645ac427e85a7aa1765a518d535a0cd13059e265be59b96e77591952a05907a1d558bae34857e3f66c57542c315746a60f571b388756cf2e8f56b5173b55bcbfe755ae46e1559d21375584b287556ef3b35566d9d95506e3675476faa3543b8d5a54357bce53fe502253b93c0053b74a9a53ab03fa539ee276533f520a52bede4352b2bba45283bea75230629b5229e09251f3d5ae51bceae6518a81b55172d6705171bdfd512140b0511e7b255083e82f50767cff50216f3b500285444fd24aa64f9b58fd4f8217a04edadf1c4ed3e7264e6927524e04f615
  | 7, 7 => 0x6a5d6d8d6a2a848269b666e96963e9086931d89668da22de6884795d6782860067626fc167607f7d67506bad67501ccf6747949566ecf7c466e0d04a669225b266765446662ec62465f834e665b31ead659cd13d6599a71c658f825b6526cf0a6522f91e650b3db3644c991564271bc1640ea7736403b65763f6989a63a10d956368653462fa3f2962e40f5e625c43a8623649a862270064620cfb8261e7721761b0553761a56128612176f460927ba85fcb258c5fab53705fa4a91b5ed23b835ebee4765ebadde75e704c8d5e253fc65e240f755e0842b65de5ef405dd449385dca229c5dc0a8245d501d965cea680c5cafb2195c8022265c6f06355c69f2f1
  | 7, 8 => 0x7925a6a678bfda4378804a33786ac26e786a5d7378632f6477919002776d562d771bc92876f61fc276f25705769cb79f769c8be5767f722f7675243f761f99f675ba8bc1756f97c575336791751f57d874e005d274c24d2f746f70fc742d5f6d73c3aba073ae49c27372886072a5a685729d4aaf7289c44272723b47720bcf6a71f0a60171d4fb067165b75e713c407e70d40c7e70b3204d708c04e0708b2064705a60a27002b88b6f61bd9c6ed9ebf36ecd3cef6ea2cc196e93a4626e843f0f6e2065186dd475796dae2cad6d9f73646d5cf94d6d47ea126d0a1c126cf2899a6ce793366ccbae7c6cc13a4b6b828e3b6b7f01cc6b34f9f16b12ba756addca89
  | 7, 9 => 0x881bae0987ef607b87bd0df2875cc5a7875bae1687446c6886e9adc28698f625868b433b8645f2558639d35d861c2e0f8615c61d857a9b80857885dc852758b685056fa584a63bd9848f9194847892e4844e2534840328a083af9dc383af0ef9834dc40283134f62830d852c83089a6582a48f0e8266625e82649a2081e30ec38168d1ec8150ff19813bbc6e81039ef480fa3ff280b0623380a427427feaedc87f0c73637ed47d647ebd748f7e89b94e7ddaa5077d967b3d7d475ee27d2177ed7d0d2faf7cf068a87c5f610b7c5e952b7c4de4f57c4788747c0960437bf4613e7b205a2c7a5ea1907a2dbd727a2af7e779f31e1879bc33b47994591679405c13
  | 7, 10 => 0x971b8fdd970011f096ec295d96d51fb796c5f82596c3850396b6da389669c25c965f42d896416d52960ed42695e6026195cf48e8957ad503956b3612949e925d93d7ceca93b4f316937bc7e492cbdb9a922dcc2591d10b0191c74ca491c5569d91755c6c91238f3e91109a7f910866ae90f6c0a690864efd90391a6690243caa901b65d28fe80ac78fd751e68f4736618ec594d28e51afca8e2df5068e1d882c8e112fb38e0c591b8da333cb8d3c60b98d32f1478d1a424e8c4661908c3df0498c3351a28c1c911a8bbf66068b33a4318b00c48f8aa5a0ec8a87e8498a05eba189f3052f8972a068896f143e88bb8eed88856b3a88816c498876fd14884a06e7
  | 7, 11 => 0xa641fffca64064c5a5f12649a5ecd2b1a4a4135ba37e9414a3248fb8a2ff17c2a2d7f20ba2cbf171a2349ef6a209c314a1c4a359a1bba7cca1b19ad6a14e09a6a0c97d86a0ba5741a0ad0be0a03c146ba03607f49ffbf4c79fee25ea9fe9ec669fe3b1b99fc463059fad2b389f73db939e7e74ea9e4b06549e27bfa99e1e2fe69e176ecb9dbfc3e49d950c5d9d833d0d9d7261319d0baa739cea299f9cc227399c8707669c3d3e8a9b78c7539b7673659b0d9c679aff38ec9afabf3e9a8db0ae9a552cae9a3e72399a383f6a99d72d4099a96ef699a7df6a98dce24798db66099886f9ef9871d748981c1dba980233ce9787e53097826af9976f57a397258909
  | 7, 12 => 0xb30d6536b2d23b4ab22b59f7b1c24a7fb1a32fb5b125e16cb0c05a58b098762cb05ddf64b0040d53aff90b2baff6235baff5525cafe89d7eafa095e0af6debc9af58c04baf4ca8e9af1bc730ae34a141adf88a58ade8777fad911e86ad5ae6cdad5428b2ad49e388ad3007c6ac9d4b7eac65e7a8ac5bd2c7ac523555ac2a84c5ac1fcc24ac16f3faac1622fbac0bd50bab8d39dcab064891aafd39a3aaf7b587aadd1ef4aad7c162aaa39cc6aa9420a4aa5f31b0aa5056b2aa451f16aa1d5a1ca9f41e6da9e4f828a9c70475a92d13a9a8b027b2a89ba768a881cff4a84df81ca8001fc6a7e08a16a7243d11a7115bb4a6d22864a6b7216ca690a317a664adcf
  | 7, 13 => 0xc1af5cdcc1894602c0c99b53c0c41093c0979772c0659019c047c27ebfc356fabf7ad17dbf3f0888bece5cbabeb67797be8be309be86551cbe0edd4dbe02bc86bd8f8998bd767ab2bd3034d4bcdbee33bcdb1d34bc8cd5b6bc7cbc86bc21c0afbbc864ccbba7e2a8bb1f6992bb08f23ebb0557aabae25455bace1b3bbaa00935ba9cd7cbba83e1f0ba5aac42ba3ba995b9a4f6d3b98cfd61b94cd0e8b9375b9fb91a2336b9113bbdb8d0c4b4b7d46b43b7ca9ea0b7c8b347b78e6097b6a0808bb67ec999b633bef0b5b165e7b5a4d64fb5a3bbd3b57cd63cb574d8fab55bb435b4b86120b4b230d2b46086f6b4098ec8b3dd09e5b39f40f0b39cec44b3225e76
  | 7, 14 => 0xce675148ce30afc8cded8847cd886acdcd2dcdf1ccdd5265ccb0237dcc446739cc280a1fcc057ca9cb9de560cb61d204cb214f4fcb03894ccaf61bb6cae51e18cad1201bca9d5ba4c9f7080bc9eeb17ac9ba31ecc9b8d592c97b1a82c945605bc91085a7c8c84686c8c49cb4c88dad80c825cba5c813aa97c7dd3481c7b683f0c7a59af4c74c6499c6ba2a7fc6b7e4fdc620ae6ec61d2677c5bbbe75c5687563c56630fac55a2346c537b917c53386e3c53154c8c518da20c4a55fa2c4a27a40c43be9b6c42598aac39dfafbc39b3570c32d2581c30144a4c2e4ee56c2dee86bc295a66cc27ca925c24e5a2fc244f79fc222162cc1dcdf04c1d7e97bc1cd4310
  | 7, 15 => 0xd8b84927d8b3a6c1d8b3461ad89ff128d896998dd895c88ed82b1f97d79fc674d739dc77d6cee20ad69cffafd65b3f0fd654ba97d63069a2d62b2b33d600ba5dd5fe0f03d59440b6d58069dad57e535cd52c3a82d4f3ebffd4c81b18d46a395dd4550fcad44bf036d441a246d43ee6d4d41d58d6d40d082cd39c51fed33c15ccd31ed56bd2f483e6d280a71fd275bea4d24e403bd240b5b8d202a09cd1d9204fd1b51155d1a49f92d16d7dc2d140a754d10f5981d10cbcb7d107d568d0e504acd0a536ebd0563805d0497d0ad020475ccfcce651cf755041cf6c9496cf64d7cccf57979ecf4b4f55cf38cdaacf144095cf007eb0cefcf6b9ced644e2ce98c8f3
  | 7, 16 => 0xe5e80032e5ddae4ee5d3c32de592816be5784610e510ea6fe4fa7372e4e67999e4d20265e485ba91e47fdda4e4641298e44858dae411372be3e02e5be36cade1e31ab5a9e2a40986e27a0b8ee24b12eae21090ece1e899f6e1db59c8e1a4f3d6e16b748fe163807ae13de105e0d78b07e08e32fbdfdd4bbcdf87101adf75648adf565032df50ce6cdf358e02deb4d876de6be389de619599de50faa1de096a95dd9a92e1dd777b33dd5f9754dd5c091fdd455094dd3d3700dc40dd8fdc203b73dc198727dbe64988dbbc3bfddbbbd8b2db7b0d73db57c61adb3971b1db2e107ddb2d4183db2135bedae8fa02dac23ca4da706628da222d67d9ec8cf9d969bdae
  | 7, 17 => 0xf2536c16f2366f09f22a0267f1ee5b8bf1e5d68df1cfc02cf11a2739f0bad013f0b3f493efeb3a30ef5f6388ef5ca711ef30ddc2ef189e53eece64ceee9f484bee8de4b7ee67cfafee587d50ee26a438ee10966dee08eb95edc280a3edb1d2a7ed970bf3ed853575ed4a3ecaecc76e41ecc76811eca061deec1a5c24ec1a55b1ec0c0acfebadf43beb59dbd0eb50b2f4eb477ce2eb1ba777eb05faafeae07d5beac536a7eab89a10ea72a264ea72985bea5ac554e9ef556ce9d2a346e97db2a0e956365ee8a85c02e89776d5e8975068e87e4c4ee84f7ceae74ea068e74bdd42e734cc23e71c7d5ee702f557e7014dfae690109fe668c321e667405ce603d098
  | 7, 18 => 0xffb18372ff6ee95efedbb7f7fed42663febaaa94fe8e9fb3fe3e28e3fe34b6e8fd9c6aa0fd3d5f87fcd36892fcd10508fc792c06fc6db308fc6a6169fc67ec09fc5978d2fb44f4a7fb3de12afa979d7ffa6d2ca9fa4772e4fa009b7ef9f3480af9eac5a8f98c18b1f95a2fe5f9573119f926833ff8d4d25af8b68fc1f8aa079bf85763bff810ae04f7c64833f7c4f1aef7ae3510f7a652a3f7a0f4e2f7481018f6be407ff68800fcf64bfdecf5ef30d3f59009adf55daa45f4d3bca8f49dd205f48dc47df431a81af3ba0ee0f3b2c976f3a53ff6f380d692f35b4d31f2f19ae5f2e64f6cf2d47587f2c866d9
  | 8, 0 => 0x25050bbd24bbdf5924582c84242898c823c8f7f12374e49921491ba6212b6303211ed87820d53b2f20d44a152073dbac1fdcceb81f233dd11ee09f861d6cc1251d29cf891cf51ab41bcad3701a69146e19cec22119b0ffe6194af0fa191da05119056fde17f479d3179e9253168f19c1166078f415c9f8f414e4c63813e03d4013d5d67113b0aa6912afea601297dbf812034bf41134d98b10fb98ac10cf47f7105fae6e100673930f6354fd0f5b4b4d0e5087eb0c7be21b0c5d09e50c3965cf0b0609310b006cfe0a7c280e0a1fa6d609362f25090539cd07778738072f7f9a0681adb40570b7a904e2615e040b5797039fa6b502c61e3b0207384501203cb5
  | 8, 1 => 0x431145a44210a9cf41bedf38416b83fa41579f7d4129e34b40bb73743f465bba3f3c68383f2f8ff33ee651823ea9d6383e8e344a3e70b6583db6d5af3d4090303b6409d33ab903833992875d394fb8b4392c4c5d38fa1ff638b59803379bce513758d8c135fd664935ca05f634ee810e3415ef4933af252d3380ffa7333debc03320e7c3326090e231b11721316461b03157935130f8a7682f407caf2ecb0af82e8161812de250752dba14ed2d9c2f0a2d8fa4172d5db3a82d0d3d162cfa0dc62c54b4db2c07c3d52b6edaf12b61d0852b1fd4852a68cb132a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda26c7b76426bb18582603f20d25eb3ab6
  | 8, 2 => 0x5cf92bd15cd9d4965ccd19515c5f392f5c5e68305c09abb45bd7019d5b104e755b03cc9f5b0107145aec5f875ab1743c5aa50f235a659f515a3189ca5a126cd759ad0f6d58d9d41758afec955863acf8582b812f56cab36256bc14ea5566f34b555817c954faa4b65398c6f2536d36bc5320374052f4ce4052d9dbb352c74340528778155259d3f652307e335214412e51e8ca4851b693ab5184b1504fd860234ef8d9b44d654bd94d625a1e4bc1e32f4b8cf7014b7de2204a80849f4a65ae6f4974c04748c49ed048812873485d335648262bfc479eb2bf479b573f4763d5124747e7a84729fcca46a7880d465611ed462e36a1454ab35b451c491b44a1f912
  | 8, 3 => 0x712eded37124643071219ea5709007b3700d6a296ffb47d66f7703606f3bee466ece9a516e9f6f316deb298d6ddf9bf86ddf391b6dd68e346d7021b16ce1db266ccea5ed6ccba2d86ca5b7746c7230226c53776b6bc50eb06ba5f3e66ba28d866b6945db6af684036aef6af06ae51d006aad1ab569df908669a020e96990f25068cac9576810f87c67887f6666ecf7c466c3c21666a00faf669636966633c4bb661c891c65bf9eef65a9e55465a3f96a6589e6d0657e3cb16342d33f6256236e623d59bb61da8d7c61c4ca0961aab76f619d587e61437d3a612176f460de9ed75ffebdc45fe8db155ed814615e76f40d5e46c38d5e10b92b5dfdfb1f5d220a4f
  | 8, 4 => 0x8af699a08a80765f8a59084f8a4c21108a31c07588895147887fc317873abcfc873a781287229b2986b12f5d869920c38679d8ee863e8dca85618e7784c7ef068494356b84554d61843c13038379858d8335bccb82912c5381fd568a81825f16817a4a4980761e00805cdfa17f4e6f717e5546467e439ce07e29b6107dbe67387cc55b347c9d6db97bf5a68f7be224367bb465297b71e4607b6994847b4f81ea7a915ed17a55ec897a4f05177a4a86af79d6d6de7947844078bbf1df78684b4e781bbe887806fb3477d546257761408c775fe21d7656ba3b75ae762f741e585273d65445739aba4d730253f472ddcc4d7289c442728000f8726fb1a871d18b37
  | 8, 5 => 0xa0996627a0580e3aa01ea3699fdffdca9fc463059e7fde839dbed3489d74f3089d5b548d9d4346a79c702a6a9c5450049b35b8879b2729919a6fb1559a1ae87b99f3538199563c299953801d9856c76d976f10839749932f973ed5bb973ed327971d1063971b78fa96bfd52d96207c38961097e395f617029579d74f95244d06943c37c093ef512a93b4f316936e5d7d924c0e449247594f92251e7691e15be4913ca0a8913b183990f3b9b090e1f93d9016997d8fd5b8278fb8059a8f76f72b8f0d1f5a8ebfc4d98ebcff4e8eb428be8e51afca8e446f9c8e2a5d028d2ca4e58cf9d90f8cf5db518ca426748ca08ee28bf9ac1f8bf8ef468b313f378b0f80e8
  | 8, 6 => 0xc01f313fbe91cc00be9151c1bcfa3e40bceb6dddbcb47917bca76cc7bc99bf6dbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584b9b6b765b9797ea2b9344ae2b91526ddb8a6039ab816bc4ab7f3667ab77b7096b7709ca2b6e81122b6b9fdb8b574d8fab3a73663b38388a0b36f1e86b359fd8cb3294770b2f97e81b2eae545b270e6dfb1c7f7b8b1b9b89cb1835a13afdf0f0daf3dcd76ae0840e0ae0204a9adeac070adb40031acf5c393ac857047ac4113c9aba938e9aba72f48ab8d39dcab8343f3aaab0016aa8f5ebaa9167427a90a9eb1a7451c10a6ca2c42a69ea38aa6132c8fa3bc95ada3a5a005a2dc573ea2856c09a22ad984a1227608
  | 8, 7 => 0xda3bba91d980a4dad92f797bd8bf007fd76b586dd7575791d744e4e4d64c5e49d4f48d21d4e71ac7d4555e61d4289873d3dcceafd3c2bc15d33a43c5d303e22ad2e7ae7fd220727dd2093797d170931fd157a9bfd134612bd1300d07d08ef8b3cf7e006acee4c0d7ce88a557ce21b05acdfdc547cc498e70cb9ed109cb29cfb9cb10881bcaa8a944ca6f605dca30b375ca247a61c9dc7472c9c5b1c5c9c2ec3ac9a9074bc963e4c0c949d226c93813c2c8056c20c74fc98cc749d4ecc712a95cc6160ec4c57e8c6bc4c3a943c44606acc3a8c66bc397ce49c25b793ec24ca125c24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c15b53dbc13ca045c0b1d38b
  | 8, 8 => 0xf5d284e5f4e5aef1f4abbd70f498f3c6f39a63bcf2d80fa1f28e22a6f2301733f1551f9cf0c136c1f0af7675ef463ff4ee43f5cfee18f3a5ec628b55eb9a0147eb96dffceb6e52dfea5ac554e9b49d18e9b0e5b2e98d012ee956365ee92179cde8d3dd55e8975068e81538b7e7a23e5ee715d5c7e6c9add1e6b6c017e6666fb2e65117a9e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e231d891e1e9a166e1b418c1e19a597ce1424fc0e0d994a5e02ff8c6dffc3c88dff6d8e6dfdc66f4df7e4a35df632782df333469df3041e7deea97d0ded08536de1a2cf5dd2676c2dd076f96dc63cb42dba8f6f6db9cc1d4da67937e
  | 8, 9 => 0xff42f187ff11ddb5fea82cddfe1aa226fdf39789fd6648a9fcfd74c7fc32fd15fc1715cdfbd7cab9fbb7c077faea3f8cfa7fc083fa3b72c5f9305a69f891dd94f88aecd1f8213c27f81e769cf7c4f1aef7705476f6ba45b7f65a6128
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c45d8fa7c2f82f95b777c4cfb398956eaa83b7faa4f402a5904481bd85e9baae7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a141b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00aa00aa00aa00aa0000003333ffffffff00003333ffffffffffffffffffffffff0000000000000000ffffcccc00000000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffff0f0fffff0f00000000000000000
  | 0, 1 => 0xffffcccc00000000ffff888800000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffcccc00000000ffffcccc00000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000ffff000000000000ffff000000000000ffffccccffff0000aaaa8888aaaa0000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xff00ff00ff00ff55ff55ff55ff55ff0000000000000000ffffffffffffffffffff0000ffff0000fafa0000fafa0000ff00ff00ff00ff00fa00fa00fa00fa00ffff0000ffff0000aaaa0000aaaa0000aa00bb00ff00ff00aa00bb00ff00ff00ffffffff00000000ffffffff00000000ffffccccffff0000ffff0000ffff0000
  | 0, 3 => 0xffffffff00000000fffffffffafa0000fafa0000fafa0000fafa00000000ffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffccccffff0000ffffccccffff0000ffffcccc00000000fafac8c800000000ff00f000ff00f000ff00f000ff00f000ffffcccc00000000fefecccc00000000
  | 0, 4 => 0xffffffffffffffffaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffcccc000033330000ffff000033330000ffffff00ff00ff00ff00aa00ff00aa00ff00ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000cccccccccccccccccccccccccccccccc
  | 0, 5 => 0xaaaabbbbffffffffaaaabbbbffffffffffffffff00000000ffffaaaa00000000f0f0f0f0f0f0f0f0f0f0c0c000000000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffccccffffccccffff0000ffff0000ccccccccccccccccc8c8c8c8c8c8c8c8ffffcccc00000000ffffffff00000000cccccccc00000000cccccccc00000000
  | 0, 6 => 0xffffccccffffccccaaaa8888aaaa8888ff00ff0000ff00ffff00ff0000ff00ffcccccccccccccccc8888888888888888cccccccccccc0000cccccccccccc0000ff00ff00ff00ff00fa000000fa000000f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffff0000aaaaaaaaaaaa0000fafac8c8fafac8c8fafac8c8fafac8c8
  | 0, 7 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00ff00ff00ff00cc00ff00cc00ffffccccffffcccc0000000000000000aaffaaffaaffaaffaaffaaffaaffaaffffffffccff00ff00000000000000000033333333333333333333333333333333
  | 0, 8 => 0xcccccccccccccccc0000000000000000ffffffff00000000fafafafa00000000ffffccccffffccccff00cc00ff00cc00ff00ff00ff00ff000000000000000000fa00fa00fa00fa00fa00fa00fa00fa00ffffffffffffffffffffffff00000000ff00ff00ff00ff00ff00cc0000000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 9 => 0xfafafafafafafafafafafafafafafafa00ff00ff00ff00ff00ff00ff00ff00fff0f0f0c0f000f000f0f0f0c0f000f000ffff0000ffff0000f0f00000f0f00000ffffffffff00ff000000000000000000ff00f000ff00f000aa00a000aa00a000ffffffffffff0000ffff0000ffff0000ff00ff00ff00ff00ff000000ff000000
  | 0, 10 => 0xfffffcfcfffffcfc0000000000000000fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f000f000f0f0f0f0a000a000ffffeeeeffffeeeeaaaaaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbff00ff00ff00ff00aa00aa00ff00ff00ffff0000ffff00000000ffff0000ffffffffffff00000000ffff000000000000
  | 0, 11 => 0xffff0000ffff0000ffff0000aaaa0000ffffffff00000000aaaaaaaa00000000ffcc0000ffcc0000ffcc0000ffcc0000fafac8c800000000fafac8c800000000fa00fa00ff00ff00fa00fa00ff00ff00ffff0000ff000000ffff000000000000f0f0f0f0f000f000f0f0f0f0f000f0000000ffff0000ffff0505ffff0505ffff
  | 0, 12 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafff0f0f0fff0f0f0faf0f0f0faf0f0f0ccccccccffffffffccccccccffffffffcccccccc000000008888888800000000ccccccccccccccccdddddddddddddddd00ff00ff00ff00ffff00ff00ff00ff00cccccccccccccccccccccccc00000000ff00fa00ff00fa00aa00aa00aa00aa00
  | 0, 13 => 0xcccccccc000000000000000000000000ffffccccffff00000000000000000000ffff0000ff000000ffff0000ff00000000000000ffffffffffffffff00000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffccccaaaa8888aaaa8888aaaa8888fffffffffffffffffa00fa00fa00fa000000cccc0000cccc0000cccc0000cccc
  | 0, 14 => 0xffff0000ff000000ffff0000aa0000000000ffffffff00000000ffffffff000000003333000033335555777755557777ffffffffffff0000ffffffffffff0000ffff0000ffff0000cccc0000cccc0000ccccccccccccccccaaaaaaaaaaaaaaaafffffffffffffffffafafafa0000000000003333ffffffff0000ffffffffffff
  | 0, 15 => 0xaaaaccccaaaaccccaaaaccccaaaaccccff00cc00ff00cc00ff00cc00ff00cc00ffffffccffffffcc0000000000000000cccccccccccccccccc00cc00cc00cc00ffffffccff00ff00ffffffccff00ff00ff00cc0000000000ff00cc0000000000ffffffffff00ff00ffffffffaa00aa00ff00ff0000000000aa00aa0000000000
  | 1, 0 => 0xaaaaffffaaaaffffaaaaffffaaaaffffaa00ff00ff00ff00aa00ff00ff00ff00fefeccccfefeccccfafa0000fafa0000ff00ff0000000000ff00ff0000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaa00003333000033330000333300003333ffffffffffffffffffffcccc00000000ffffcccc000000000000000000000000
  | 1, 1 => 0xff00ff00ff00ff00fa00fa0000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffccccccffccccccaa888888aa888888ccccccccccccccccffffffffffffffffffffffff00000000fafa000000000000ffff00000000ffffffff00000000ffffcccccccccc00cc00cccccccccc00cc00f0f0f000f0f0f000f0f0a000f0f0a000
  | 1, 2 => 0xffffeeeeaaaaaaaaaaaaaaaaaaaaaaaa33333333000000003333333300000000ffff0000ffff0000fafa00000000000033333333333333332222222222222222ffffcccc00000000aaaa88880000000000000000000000005555555555555555ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffffff00ff00ff00ff00
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ff00fa00ff00fa00fa00fa00fa00fa00ffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffff00ffffff00ffffaa00ffffaa00ff000000ff000000aa000000aa000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0aaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 4 => 0xcccccccccccccccccccc0000cccc0000ff00ff00ff00ff0000ff00ff00ff00ffcccccccc00000000c8c8c8c800000000cccccccccc00cc00cccccccc88008800ffffccccffffcccceeeecccceeeecccccccccccccccccccccccc8888cccc8888ffffff00ffffff00ffffff00ffffff00ffccccccffccccccffccccccffcccccc
  | 1, 5 => 0xffffccccffffccccaaaa0000aaaa0000ffffccccccccccccaaaa888888888888fffffffffffffffffafafafafafafafaff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c000ffff0000ffff0000ffff0000ffff0000000000ffffffff05050505ffffffffffffccccffffccccffff8888ffff8888
  | 1, 6 => 0xfff00000fff00000fff00000fff00000ffffffff0000000000000000ffffffffff00ff00ff00ff00aa00aa000000000000ff00ff00ff00ff05ff05ff05ff05ffffffffccff00ff00ff00ff00ff00ff0005050505050505050505050505050505ffffccccffffccccfafac8c8fafac8c8ffccccccff000000ffccccccff000000
  | 1, 7 => 0xfafafafa00000000fafafafa00000000fffffcfcf0f0f0f0f0f0f0f0f0f0f0f0ffffccccffffccccfefeccccfefecccccccccccccccccccccccccccc88888888cccccccccccccccccc88cc88cc88cc8800ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffccccccffcccccceecccccceecccccc
  | 1, 8 => 0xcccccccccccccccc5555555555555555ffffccccffff0000cccccccc000000000000ffffffffffff0000ffffffffffffffffff00ff00ff00ffff000000000000ff00f000ff00f000fa00f000fa00f0000000ffff0000ffffffff0000ffff0000fffffffffffffffffafa0000fafa000033333333333333330000000000000000
  | 1, 9 => 0xfffffffffafafafafffffffffafafafaff00ff00aa00aa00aa00aa00aa00aa00fafafffffafafffffafafffffafaffffffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffccccccccffffffffccccccccfafffafffafffafffafffafffafffaffaaaaffff00000000aaaaffff00000000
  | 1, 10 => 0xffffffccffffffccffffffccffffffccffffffffff00ff00ffffffffff00ff00fffffffffafafafafafafafafafafafaffffffff00000000ffffffff0000ffffff00ff00ff00ff00ff55ff55ff55ff55fffffafafffffafafffffafafffffafafafafafac8c8c8c8fafafafac8c8c8c8fffffafafffffafaaaaaaaaaaaaaaaaa
  | 1, 11 => 0xcccccccc888888888888888888888888ffffaaaa00000000aaaaaaaa00000000aaffaaff00000000aaffaaff00000000ccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 12 => 0xffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaafafafafafafafafafafafafa00000000ffccfcccffccfcccffccfcccffccfcccffffffffff00ff00ff00ff00ff00ff0005ff05ff05ff05ff05ff05ff05ff05ffccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffff
  | 1, 13 => 0xffffccccffccccccffffccccffcccccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaff00ff00ff00ff00ee00ee00ee00ee00fff0fff0fff0fff0aaa0aaa0aaa0aaa08888cccc8888cccc8888cccc8888ccccfefeccccfefeccccfefeccccfefecccc
  | 1, 14 => 0xfffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffffffffccccffffccccffffccccccccccccaa00ff00aa00ff00aa00ff00aa00ff00ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000
  | 1, 15 => 0xffff00ffffff0000ffff00fffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc05050505ffffffff05050505ffffffffffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffffffffffff00000000ffffcccc00000000aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fff
  | 2, 0 => 0xcccccccccc00cc000000000000000000ffffffffff00ff00ffffffff0000000000000000ffff000000000000ffff0000ccccccccffffffff00000000ffffffffffffaaaaffffaaaafafaaaaafafaaaaaffffffff00000000ffffff0000000000ffffffffffffffffffffffffaaaaaaaaffffccccfcfcccccffffccccfcfccccc
  | 2, 1 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffcccccccccccccccc0000ffff0000ff000000ffff0000ff00ff00ff00ff00ff00ff00aa00ff00aa00
  | 2, 2 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaafffafffafffafffafafafafafafafafaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffcccccccc00000000ffffffff0000000033333333333333333030303030303030ccccccccffccffccccccccccffccffccfffffcfcf0f0f0f0fffffcfcf0f0f0f0
  | 2, 3 => 0xffccffccffccffccffccffccffccffcc00333333003333330033333300333333fffffffff0f0f0f0fafafafaf0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffffff00000000ffffffff0000fffffffffffffffffffffafafafaaaaaaaaaaaaaaaaa
  | 2, 4 => 0xff00f000ff00f000ff00f000ff00f0000055550000555555555555555555550000000000000000fafafafafafafafaffccccccffccccccff000000ff000000ccccccccccccccccccccffffccccffff00550055005500555555555555555555cccccccc00000000cccc000000000000ffffcccc00000000cccccccc00000000
  | 2, 5 => 0xccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaafffffff0f0fffff0f0fafaf0f0fafaf0f0ffffffff00003333ffffffff00003333fffff0f000000000fffff0f000000000fafafafafafafafafafa0000fafa000000000000ffffffff00000000ffff0000fffffcfc00000000fffffcfc00000000
  | 2, 6 => 0xffffffff55555555ffffffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000ffff0000ffffffffffff0000ffffffffcccccccc00000000ffffffffffffffffffffffffffffffffaaffaaffaaffaaff
  | 2, 7 => 0xfafafafafffffffffafafafaffffffffffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa000000000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 2, 8 => 0xffff0000ffff0000ffff0000cccc0000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000cccc00ff00ffffffffff00ff00ffffffffff00000000ffffcccc00000000ffffccccaaffffffaaffffffaaffffffaafffffffffcccccfffcccccfffcccccfffccccc0000000000ff00ffffffffffffffffff
  | 2, 9 => 0xccccccccffffffff0000000000000000fafafafafafafafafa00fa00fa00fa0000000000000000000505050505050505ccccccccffffffffffffffffffffffffffaaffaa00000000aaaaaaaa0000000005000500050005000500050005000500fffffafafffffafafafafafafafafafaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 2, 10 => 0xff000000ff000000ff000000ff00ffffcccccccccccc0000000000000000ffffffffffaaffaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00cccc00003333000033330000000000000000fff0fff0fff0fff0faf0faf0faf0faf0ffffccccffffccccffffcccc00000000
  | 2, 11 => 0xfa000000fa000000fa000000fa000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffffffffffffffffaaaaaaaaffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 2, 12 => 0x5050000050500000505000005050000ffffff00ffffff00000000000000000000ff00ff00ff00ff00ff00ffffffffffffffccccffffccccfcfcccccfcfcccccffffccccffffccccffffffffffffffffaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 2, 13 => 0xffffff0000000000ffffff00000000000000333300003333333333333333333333333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff00003333333333330000333333333333ffffffffffffffff0000000000ff00ff33333333333333333333000033330000fa00fa0000000000fa00fa0000000000
  | 2, 14 => 0xffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffaaffaaffaaffaafaaafaaafaaafaaaffffffffffffffffffffccccffffccccffffccccffffffffffffccccffffffffffcccccc00000000ffcccccc00000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ff00fa00ff00fa00ff00fa00ff00fa00
  | 2, 15 => 0xaaafaaafaaafaaafaaafaaafaaafaaafffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00ff00000000000000ffffffffffffffff0505050505050505ffaa0000ffaa0000aaaa0000aaaa0000aaffaaffffffffffaaffaaffffffffff
  | 3, 0 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa88888888ffffffff00000000ff00ff00000000000f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ccffccccccffccccccffccccccffccccfac8fac8fac8fac8fac8fac8fac8fac8
  | 3, 1 => 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a0cccccccc00000000ccccccccccccccccffffccccffffccccf0f0c0c0f0f0c0c0ffffffffffffffffaaaaffffaaaaffff0000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffffffff3333ffff0000ffff3333ffff000005050505000000000505050500000000
  | 3, 2 => 0xaaff0000aaff0000aaff0000aaff0000ffffffffffffccccffffffffffffccccaaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fffffffffff0fff0000000000000000000000000000000005555555500000000ffffccccffffccccffccccccffcccccc00000f0f00000f0f0f0f0f0f0f0f0f0f
  | 3, 3 => 0xfffffcfcfffffcfcfffffcfcfffffcfccccccccccfcfcfcfcccccccccfcfcfcf0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000ffff3333ffff3333ffff0000ffff0000aaaaaaaaffffaaaaaaaaaaaaffffaaaaff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 4 => 0xff00ff00ff00ff0000000000000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffccffccffccffcceecceecceecceeccffffccccccccccccffff000000000000
  | 3, 5 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff
  | 3, 6 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffff000000ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00cccccccccccccccc00cc00cc00cc00ccfafafafafa00fa00fafafafafa00fa00
  | 3, 7 => 0xff00ff00ff00ff00aa00aa00aa00aa0000333300003333ffffffffffffffffffccccccffcccccccccccccccccccccc00000000000000005555000055550000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc
  | 3, 8 => 0xc0c0ccccc0c0ccccc0c0ccccc0c0ccccaabbaabbaabbaabbaabbaabbaabbaabbffffff00ffffff00aaaaaa00aaaaaa00ffccccccffcccccc0000000000000000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff00000000000000000000fafafa00fafafa00fafafa00fafafa00
  | 3, 9 => 0xffffffffff000000ffffffffff000000ffff0000cccc0000ffff0000cccc0000ffffffffffffff000000000000000000ffffccccf0f0c0c0ffffccccf0f0c0c00000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000
  | 3, 10 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffff000000ff000000ffffff00ffffff00ffff0000ffff0000ffffffffffffffffff00ff0000000000ffccffccffccffccaa88aa88aa88aa88
  | 3, 11 => 0xfafa000000000000fafa00000000000000000000000000000000ffff0000ffffff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffccccff00cc00ffffccccff00cc00ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 3, 12 => 0xffff000000000000aaaa0000000000000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00cc00003333000000000000333300000000fffafffafffafffafffafffafffafffa
  | 3, 13 => 0x505ffff0505ffff0505ffff0505ffff00000000000000005500550055005500ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff0033333333000000000000000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000
  | 3, 14 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f0fafafafafafafafa0000000000000000ffffffff00000000f0f0f0f000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff0033333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00
  | 3, 15 => 0xfffcfffcfffcfffcfffcfffcfffcfffc00003333000033330000ffff0000ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 4, 0 => 0x333333330000000033333333f0f0f0f0f0f0f0f0ffffffffffffffffffffffffcccccccccccccccccccccccc000f000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0f
  | 4, 1 => 0xffffffffffccffccffffffffffccffccffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fff000000ff0000000000000000000000
  | 4, 2 => 0xffffff00ffffff00ff00ff00ff00ff0000000000000000003333333333333333ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0
  | 4, 3 => 0xffccffccffccffccccccccccccccccccfefefefefefefefefefefefefefefefefffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffff00000000cccccccc00000000fff0fff000000000fff0fff00000000000330033003300330033003300330033ff00ff00ff00ff00cc00cc00cc00cc00
  | 4, 4 => 0xff00ff00f000f000ff00ff00f000f000ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 4, 5 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 6 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccccccc0000000000000000ff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffccffccccccccccffccffcccccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc180540201540d0200205c0550580d0200201d40d00c15008055034080081201540d0201400805503c030081301540800812018055044100080701540d0200201c05503c080080701540400c0e0040550340c02c0101540a00c020240550200201c0601540400c02004005
  | 5, 0, 1 => 0x400c0204c0550340201c1d01540d0200707005506c0a0080701540800c1a008055020040080701540406402004055
  | 6, 0, 0 => 0xd020030b4010158000340800c2c004056000110980201c1d0158000580d02003008016000110ac030080100180004408050020a8056000160a40800c0200580002819008280040560000d00c0209c1d01580004426020070700560000a00c020042501580004408008200900560000d040030080101580008c220082000421600003054020801f0158000340800c1e008056
  | 6, 0, 1 => 0x1100c15038200158000200201c3507c056000110202005c1c015800044080083401c056000110203300820015800058110082001c1d6000080883208001085800034080640200405600008028020a00701580002803008200c40560001106c03078020158000340800c300080560001100c150082a0158000340800c020bc0560002e0200208007015800058110202001c1c6
  | 6, 0, 2 => 0x800c01070060158000340800c43008056000420400300801085800044080a0070700560000d020410080101580004403008370740560001100c40080130158000343f00c020043e6000110082005c1d015800044080083d01c056000110203c008010ed8000340800c020e80560000d02003008010e58000200201c3807c05600011020030dc1c0158000203600820004056
  | 6, 0, 3 => 0xa00c020a0130158000440800817014476000110ac03038010158000b8030082004c05600011020020800712d80004408008201280560000300801074060158000344900c020040560001106c0800807015800098080080707c0560001102048008010ed800058110200201c4760000800c460083d015800044230082001c056000110082801c1d0158000440811402004446
  | 6, 0, 4 => 0x560100300801015800044081542001c0560000d02003008540158000340800c0214c05600008008201481f0158000000d0200201c0550001100c0208001145800044080c82001c05600010140030080101580006c5000c020040560001100c15008200158000340813c021380560000800c0209c06015800058080082001c1f60000d02003134010158000441913020004056
  | 6, 0, 5 => 0x1b0280300801015800044080086101c056000080082801c1f01580004408008201800560005f00c020805e0158000345d00c020040560000d02003170020158000205b0082007c0560005a00c020a0010158000440802c2001c0560000800c020dc1f0158000340800c590040560001100c02080580158000340800c02004576000080082005c1f0158000340800c0204c056
  | 6, 0, 6 => 0x11020690082011180004403054020f405600011080070701d01580004408008071a00560000d02002080070158000340800c0219c0560001102003198200158000340300801074056000080086501c1f01580004408050020f4056000110980c02c010158000440800807190056000110200218c070158000440818802080016000160340800c4f0098000340800c01070056
  | 6, 0, 7 => 0x11040030086701580002003008011c0056000160340800801139800034080f002004056000110200201c051bd80002803008010146e600008118020804e0158000446d10c020800560006c020030082000580002003118020e00560000811802080070158000340800c021ac0560000d020030082701580002003118020d40560000f02003008270158000440800c021a8056
  | 6, 0, 8 => 0x420200208007085800034080083a138056000110200300809015800044080082005c05600011008070740511d80004408008201480560000d02048008010158000980800c460080560001102003008750158001d00400c0200405600011020070700511d80003403008730040560000d020030085e01580005811020030087260000800c71008200858000440800c400043b6
  | 6, 0, 9 => 0x800c0200406015800044030087f074056000110207e008011f5800044080087c01c0560000a00c0e0a0010158000443f0082001c3e600002080070741f0158001ec081e802004056000790200208078015800044770082001c056000080100313c020158000440816c020800560001602003118020818000202001c1c07c0560000300820004760158000440800c020dc056
  | 6, 0, 10 => 0x8010020044e01580004408008202180560000800c460082801580004403054020e0056000110200321402015800044150082001c05600008210590800112d8000340800c0e0040560001100c1500835015800020500082001c0560000d020030088301580004408008072080560001102002194070158002040800c0200480600011020140083801580004408050020d4056
  | 6, 0, 11 => 0x11020030088d01580000c46054020800560008c04408008070158000340313c020740560001109808050020158000200322c020800560008a00c0208001015800044080088901c056000080080707c0511d80008c030082017805600008118140082001580014048008200043e600011020880800701580004415008201380560001b0280313c020158000340300887074056
  | 6, 0, 12 => 0x1604403054020818000440800c0224c0560000d020010704e01580005808010030080160001b028020044e015800020030c8201780560000d1b403008010158000340800c0224805600011020590800701580005811020140082060001102002244070158000340824002004446000110208f008200158000442600c15008056000110208e080070158000440810c020804b6
  | 6, 0, 13 => 0x112740800807015800044080089c01c056000110fc03008011b9800034080082701c0560001126c020809a01580004408264430800560000d0200300898015800140030082004c0560000d0200300897015800034020044e0740560000d020031000101580004408008072580560001100c9500820015800044081982001c056000110200201c940158000a40800c02004056
  | 6, 0, 14 => 0x110541400820015800058110200201c3860001604408008070d58000440208024074056000110200228c070158000980d0200201c056000160340800c0107180004403054020a00560001606c0a00c0200580004408008a201c056000a10340c00801015800044082800201c0560000d0200209c4e0158000440827c2001c056000110201400828015800044082780e080056
  | 6, 0, 15 => 0x5000c40080010f98000580d020030082760000d02003008011f5800044080083701c0560000d02003008070158000200313c02018056000110200205c3801580004408008a701c05600011020020d4170158000442b06402004056000110200201c050ed8000440800820004a660000800c46008a50158000580d00c020041d600003118020801d01580004408008a401c056
  | 6, 1, 0 => 0xd08c030080101580002003118020144760000d020ac008010158000340800cab00405600011020030b0010ed8000440327c2004c05600074028020800701580004402080012a80560000800c02080a9015800044a80200201c05600016044260200201d8000442b0200201c0560000d020030083701580004408278020800560001100c1e038200158000440800837138056
  | 6, 1, 1 => 0xd020030c80101580005811020030083760000d0200300887015800058110200208017600011020020a807015800034082cc020040560000d02003008b20158000440800cb10080560000a2c00300801015800020020044e0180560000d020030080112d800044260200205c0560001102003008af0158000440800c022b80560000d020032b40201580001003008010143e6
  | 6, 1, 2 => 0x11020022e0070158000442b00c0204c0560000d2dc030080101580002003118020a805600016044080082801d8000340800c0b0040560000d0200313c020158000445f0082001c0560006d210020800112d8000100300801074056000110200e080070158000200300820004b660001102002080b501580004414008200740560001102002080b40158000200400c01070056
  | 6, 1, 3 => 0x11020070d41c0158000340800c0224c0560000d020032f80101580004408050020144760001b028030041c015800020030082f0180560001100cbd0540201580004408008bc01c056000080100300827015800044080082805c05600011020022ec0701580002002080012e80560000d0202200801015800044b900820004056000112a003008130158000580800c02004066
  | 6, 1, 4 => 0x8050020801f0158000440830c0208005600011008070e01d015800230160440800807600011008070d41d01580002003238201780560000d00c010701d015800044030540201447600011308030082000580004403304020803e6000111b4020800701580008c030c82000421600011020070e01c0158000440800807014c060000d020020044e0158000340800cbf008056
  | 6, 1, 5 => 0x440201c1d1a00560000d0200309c1c0158000440800c0231c0560000a00c02318010158000440d0200201c0560001b0280300827015800010030300200405600011020400800701580006c03008013140560001102002080070158083100300828004057
  | 7, 0, 0 => 0x11020030809207005700011020030041c014c07000cf020032fc020800570001102003008203380570001102090080010704470001102002184011380570001100ccd0082007405700011330020800132c057000ca0340800c02004057000160440800c020a02770004208c03008200042170000800c4f11802080057000160440800c02080b2700011020033240208005700008008280044e07c057000110200300820320057
  | 7, 0, 1 => 0x11098b700c020040570001135c081f802004057000160440800c32080017000d6020840082800405700011020033540208005700011020032fc020e0057000d402003008200040570001102003008bb09c05700011020d30082009c057000113480307802080057000110200334402080057000160440800c02080877000110980800c0b004057000110200300820340057000110fc0800c020043b7000111b40308001070057
  | 7, 0, 2 => 0x1100c010e01c074057000110200300820374057000dc0440800c020040570001100c020041d014c070000800c02080db07c0570008c05811020030041c7000110200300801368057000110200303801014477000110200300820364057000000580d0200300801600008008650044e07c0570001102003008bc09c057000110200300820360057000112400208001074447000110200300883014477000000200311802080056
  | 7, 0, 3 => 0x11020020044e1a005700011020e400c020040570001102003008201e00570000d020020800113805700011020e3008200044470001100c0221c1d0144770001109808088020040570001102003008203880570000800c023840107c0570001102003008e000405700011020bf0082013805700011020030086737c05700011020030082037805700011020032b4020a00570001100c02080920740570001108c0300828004057
  | 7, 0, 4 => 0x110200308098070057000112740800c020040570000a00c020a0010143e700011020033a01e00805700011020030082039c05700011020ad050020800570001100c010701d1a00570001102003008280044b700011020030089c004057000110340800c010700570008c0581100c020041d7000160440800c0b0800170001106c0a00c0200405700011080010704e07405700011020e60082001c057000110200339402080057
  | 7, 0, 5 => 0x1100c4008001074057000111b4030082009c0570000800c020808307c0570001102003008282c8057000110200309c38070057000110202009c070700570001102003008203a8057000110200300827014c0700011020a000c02004057000110200309c350700570001102090008201ac4470001100c0221ce907405700011020900082009c447000110200c10c020800570000d0209000c0200405700042020030c820004217
  | 7, 0, 6 => 0x1602003008280041f70001100c0208098074057000113bc6d00c020040570001102002080013b80570001102003080013b40570001100c02080ec0740570001103403008010740570001100c4f0081d0144770001604408088020800170002b0200400c020040570000800c0e0800107c05700074044080082001c05700008028030083400405700011020030080101480700011020023ac2009c0570001102003078020e0057
  | 7, 0, 7 => 0x112840c0800107005700011020030082821c0570008c0581102003008277000113cc03008200043e70001100c0209c3507405700011020033c80208005700011020f100820004057000110980800cbf008057000f00200300820004057000110201e00820138057000160440800c02184017000420200313c02080217000030082021c1d07c057000110200305402080057000110202009c1c1380570001100cad05402080057
  | 7, 0, 8 => 0xfb1080800c02080017000263e80800c0200405700011020900080111047700011020b000c020040570001102002080f91380570000d020031e80200405700011098030041c0740570001102002080013e00570000d02003008010143e7000110200300820004f770001128402080013d8057000d60208400889004057000113d40800c020040570001102003008203d00570001100c0209c38074057000110082009c07074057
  | 7, 0, 9 => 0x101044080082001c057000114000800c0200405700011284a0030020040570001100c0209c1d1a00570001602003008650041f70001100c02080013fc057000110340800c0209c05700011020fe0082001c057000111b403008010144770001102003008920144770001102003008203f4057000420202200820004217000113bc0800c02004057000110082009c4e07405700011020031002009c057000113f00300820004057
  | 7, 0, 10 => 0x160440800c02004687000160340800c020800170001102003008890044b700011020010704e0144770000800c020a0014140570001102003008010143b7000110200300801410057000110200340c02080057000160440800cbf008207000110200330402080057000420200300861004217000110fc0313c020803e7000110203c0082000405700008028030a0010700570010202003008200040570000313c020801d07c057
  | 7, 0, 11 => 0x112840c0082009c05700011020220082800405700011008011381d0144770001100c020800142405700008240020800107c447000d60208416420004057000110204f050020800570000a00c020a0010740570004202003008010e0217000110980800c1e0080570001102019008010e005700011021080082009c057000110980800c270700570001604403080010701d700011020030080112d077001060200300828004057
  | 7, 0, 12 => 0x1142c0300820004057000110200308007070057000110200313c022080570001100c020d00107405700011020030382020c0570004202002080011382170001102003008980144770001109803008270740570001b0200a00c02004057000110200313c0219405700011020030090a0043b70006d00c020800107c0570000800c020809207c0570000800c010e01c07c0570000800c020041f014c0700016044080082001c057
  | 7, 0, 13 => 0x11020030083a0e0057001100340800c02004057000160440800c1e0082070010f0340800c020040570001102048008200040570000800c020a0013140570002e020030082009c057000160440800c2009c1c70001102003438200040070001100c4f0540208005700008080010704e07c057000110200209c07014477000110210d080011380570001102003008010ec447000110200308001430057000081400313c02080057
  | 7, 0, 14 => 0x1100c020f4010740570000d0200300801074057000110200208001450447000110200209c4e0144770001144c0800c020040570001100c0208007074057000110200300801448057000110200300911004057000110980800c2c00405700008028030082809c057000110204810020004057000110fc03008010e03e70001102003164200044b700003008010e01d07c0570008c0580800c020041f7000000440805002080056
  | 7, 0, 15 => 0x11020032fc020a0057000d602084080010700570000800c4f0081f014477000110980800c3000805700011020030083409c05700011020030082046005700011020030082045c057000110fc02080011383e700016044030082009c1d700002080011381d07c0570000800c400800107c057000112840c00801014477000110200345802080057000000200400c02004056000160451502003008017000110204300820014447
  | 7, 1, 0 => 0x800c0209c3507c0570001100c280041c0740570001102003008204700570004202003008010846f700011020030082046c05700011020031c402080057000110200300820468057000d60440810c020800570001109808064020040570000800c02080014640570000d020031f80200405700011020021f00113805700000044030540208005600003008010746807c057000111582b00c020040570000d020030080107c057
  | 7, 1, 1 => 0x11020030083d09c0570000814003008010e005700008140030092100405700026020030041c07c057000110200300920004057000d62100208001074057000110211f1f8020040570008c0440800c4f008057000110200310c020e00570001102003008014780570000800c0209c3807c057000080082009c0707c057000160440800c01070477000110200347402080057000420980800c020042170001108c0308001070057
  | 7, 1, 2 => 0xa1030020800107c05700016044030080107447700011020030082036c05700011020020044e2080570001100cad0082007405700011020020800149c0570001102003008204980570001102043008201380570001102002194011380570001102003080010704b7000160440800d25008207000080082009c4e07c0570001102003490020040570001102003009230040570001102003008204880570001106c0800c01070057
  | 7, 1, 3 => 0x12b020030082800405700011020034a8020800570000d02003210020040570001102003078020a00570000800c02080014a40570001106c0300801074057000110983f00c020043e700011020030a0270700570002600c020041d07c0570001102003008e10040570000d0200300801208057000110980800c020e8057000110200300820268057000160440806402080017000081400208001138057001280200300820004057
  | 7, 1, 4 => 0x110200308087070057000113d42300c02004057001310440800c020040570001102003008204c0057000110212f00c020040570000a00c0c008280040570001102003008070144770001102003008010180570001102003008204b805700011020034b40208005700042044080082001c0570001602003080010701f7000d6020840082009c05700011020020800705c0570012c0980800c020040570001100c02080010744b7
  | 7, 1, 5 => 0x114cc0300820004057000000340800c0107005600011020d300820248057000160440800c020803a70001102003038200040570000006c0a00c02004056044083100300820004058000160440800c0209c4770000d0fc0800c0200405700011020022240113805700008008011381f0144770200a00c020a0010144480001108c030082009c0570001100c020a0270740570001100c02080b20740570013200c0208001414057
  | 7, 1, 6 => 0x1102003008204dc0570000004408008070d4056000260205000c020040570000d0200343802004057000160440800c021f00170001102003008c60040570013600c02080014d4057000110200300934004057000110980800c430080570007402803008340040570001106c0800c0209c0570000800c020d00107c05700026020030082707c057000110200313c022580570001600c02080010741f7000110204f00838138057
  | 7, 1, 7 => 0x340300801074056000110213d00820004057000d70340800c020040570000d0213c00c020040570001102003008130e005700011020020801301c05700011020034ec020800570001102003008204e8057000d602084008010144770001102003008130d40570001100c32080010740570000004408008070e00560008c04408008011380570001102003008204e40570001102003008204e005700011020030082009c4b7
  | 7, 1, 8 => 0x110200208013138057000112740800c4f00805700016020030082009c1f700011028190082000405700011020190082800405700011020032b402014477000110200313c022700570001108c0300801014477000110200300801094057001400440800c020800170000800c020f40107c0570000800d3f0082007c0570000800c020800707c057000110984900c020040570000d0200303002004057000114f80300820004057
  | 7, 1, 9 => 0xd6020020800151005700011020c9008201380570000800c020800150c057000110202208001070057000110200300820508057000160205000c0208001700011020a000c4f0080570001102003334020800570001100c0b08001074057000110205908001138057000160440800c02004827000420200300828004217000160440800c43008207000110214100c02004057000160440800c02194017000110200224401138057
  | 7, 1, 10 => 0x1102003008b2014477000110980813c021380570014c0440800c0200405700011020030082052c05700011020030082052805700011020035240e080057000000340800c0209c0560001102003008205200570001151c03008200040570000d020030080101421700011020030c82009c0570001106c3f00c0200405700011020030080112c4770001102003008205180570000800c280041c07c0570001100c0251401074057
  | 7, 1, 11 => 0x111b403008200040570001100c1e008200143e7000160440800c0222401700016020030080107c477000110fc03008280043e70000800cad0082007c057000110200a0082001c0570002300c020800107c05700003008280041d07c057000110200200496138057000260340800c4f0080570001102003008200c40570001102003008280e8057000110200353802080057000110200300820534057000110880208001074057
  | 7, 1, 12 => 0x1b020030080107c057000110980800c02004577000110980800c0204c0570013600c020a001074057000110200300887014477000160440800c4f0083870000800c650041c07c0570000800c020041f0154f70001102002080dd138057000ca044080082001c057000110980800c02150057000110980800c0214c05700000044260200201c0560001102002080071e00570001100c0218401074057000110200302c2009c057
  | 7, 1, 13 => 0x1102003008670e005700011020022700113805700011020220082009c057000110200313c020143b7000740442b00c020040570001102003008205500570001100c0254c01074057000160440813c020804e70001102003008010155270000d02003080010700570008c05811020030080170000800c020800107c4b70441b0200300801014448000110200354402080057000110980800c59004057000115400800c02004057
  | 7, 1, 14 => 0xa10340800c0200405700011020a0008011380570003f14003008200043e70009d0340800c020040570001100cbf0082007405700011020030086109c057000000581102002080076000110200300801015567000110400300801014217000110200310c020a00570000800c020a02707c0570000800c02080b207c0570001102003008873a405700011020030082055405700011274080080113805700003008650041d07c057
  | 7, 1, 15 => 0x11560020800155c05700011020030082719005700011020030086309c0570000d02003008010148070000800c020808707c05700011020032b4020a8057000160440800c59080017000160440800c022440170001102003008203b00570000d00c0208001074057000110985d00c02004057000160440800c02080137000110200208067138057000110340800c020040570012c0200300801208057000081400300828004057
  | 7, 2, 0 => 0x110ac0800c4f0080570001102003578200040570000d020030080101444700011020900082001c05700011020220080101447700026034080080113805700000044080082005c0560000800c02080015742170000800c020041f5700570000800c021942707c0570000800c020815b07c05700011020030086b0e00570001156803008200040570000800c320800107c0570001102003009590040570000d020030090a004057
  | 7, 2, 1 => 0x800c0b0800107c0570001100c2009c1c074057001630440800c02004057000110200300820588057000160440800c020049670001102003008271a00570001604408008010e04e70000d020030082009c057000110200308001584057000000440800c020dc05600011020020806b138057000083cc030082000421700016044260200313c027000110204813c02080057000110200300820580057000110200357c02080057
  | 7, 2, 2 => 0x11020030085e19005700011020030085e0d405700011020030082059c05700011020030080159847700011020020044e0143b7000110204f00828138057000110200208001594057000110980800c0219c0570001102003524020800570001102003008670146f7000163701102003008017000d60340800c020040570001102003590020040570001109803008010740570001100c1e00820074057000740280313c02080057
  | 7, 2, 3 => 0xd0200300801138057000160440800c022700170001102003008015ac05700008088020800107c05700000044080082801c056000f00980800c020040570001102003008200056a7000110200229c011380570001102002080070143e70000800c460082009c0570001102003008015a405700011020035a0020800570000d02003008010143b700011020030085e0e005700011020020805e01c05700011098080082001c057
  | 7, 2, 4 => 0x160440800c02080677000110217013c020800570000002003008010180560016f02003008280040570001100c010701d014477000110980800c021ac0570001102003008015b80570001604408280030080170000800c021840107c05700011020020805e13805700011028030082004c05700011020030082804c0570001102003008015b4057000160449d0200300801700011020035b02000405700011020032fc02014477
  | 7, 2, 5 => 0x11020020e8381380570001604426020020044e700011020035d40208005700011098080f002004057000115d00800c020043b70007402803008010e0057000110ac080080113805700173020030080107c0570000d0211f00c02004057000560280300828004057000420200308001070217000110217200c0200405700011020e40640200405700011020035c4020800570001102048008010e00570002300c0208001014217
  | 7, 2, 6 => 0x1102003008205e80570000800c022603807c0570007402802080011380570004200c02080010742170000800cbf0082007c0570001102003008200047d7000d61b484008200040570001102003008205e4057001010200300820178057000110640208001074057000160980d020030080170001102003008205e005700011020034fc020800570005000c02080010143e7001770457600c02080017000110200300853208057
  | 7, 2, 7 => 0x110980300873004057000110fc03080010703e70001102003008205f805700011020035f42000405700003080010701d07c057000110980800c021780570001102002081171380570017c044082400208001700011020030803a0700570004902803008200040570000800c020046807c05700042020030082019c217000110200307802014477000110217b00820004057000110200309c1c014477000160440800c020806b7
  | 7, 2, 8 => 0x111b403008200044b70000800d820800107c0570001102003009810040570001100c0209c1d014477000110fc030089c0043e7000160440800c020043b7000160440800c4f0082870010f044080082001c05700011020020811c1380570001102003008200dc057000560340800c0200405700011168030082000405700008008202604e07c057000110200360002080057000110200313c0e0800570001102003008205fc057
  | 7, 2, 9 => 0x11021870082009c05700011020030082819c0570001102003008206180570001100c021f0010740570001102003008206140570001108c030082000405700011020020800726805700011021840082000444700011020ac0082000405700011098081200200405700042020030082009c217000110200208007074057000160440800c0229c01700011020030800160c0570001100c020803a07405700011020190082009c057
  | 7, 2, 10 => 0x1102003008205544b70001102003008200044b70001100c020800162c05700008140030800107005700011098080083a13805700011628030082000405700011020030041c208057000116240800c02004057000740980a00c020040570000800c1e0082007c0570001102003008206200570001102003194010700570001102003008010154f70000800c2009c1c07c05700011020020800707c057000160440800c020805e7
  | 7, 2, 11 => 0x1102003038010e00570001100c4300820074057000160440812002080017000110fc030082009c3e700011020030082063c0570001100c0219401074057000110201900801014477000160442b020030080170001102003008830e0057000030082009c1d07c057000160440800c0263801700011020030098d0040570000800c02080010180570001100c020818c07405700026020030089807c057000810340800c02004057
  | 7, 2, 12 => 0x161d00a00c020800170001102002080831380570001100c0221c380740570001604513020030080170001102003008200059370010602003008200042170001102003008206480570000d02003008010180570005000c020800107405700011020030087c09c0570004202003008010844770001102003008281ac0570001102002081301380570001100c020041d208057000110219100c02004057000110200308001640057
  | 7, 2, 13 => 0x110082021c4e07405700011021980082000405700011020840082001c05700011020030082065c057000111b40313c020800570001604408008280044e7000110200313c02014c07001960340800c0200405700011020140082009c0570007b0340800c02004057000110209013c020804470001100c02081950740570001604408008200e84e70000800c010701f014477000110200e08001138057000110200300801650057
  | 7, 2, 14 => 0x1100c022240107405700003008010741f0144770001102003008272080570001102003114020040570008c0440800c010700570001100c0221c1d1a005700011020030086509c05700011020030083a01447700011020030082056c057000000340800c02004056000116680800c02004057000110fc03008a70043e70001102022008200042170001602003008202601f7001280980800c020040570000800c020819907c057
  | 7, 2, 15 => 0x4202003008201780570000800cbf008200142170008c044030080107405700011020030099e0040570000004408080070700560001102003008206740570001100c150082009c0570001102003008281780570001100c4f00838074057000110fc080082001c0570008c058110200313c0270000800c020819c07c05700008064020800107c0570019b020030082000405700008140030082009c057000110fc03008010f8477
  | 7, 3, 0 => 0x11020030088909c0570000800c0209c1f014477000110204800828004057000110fc48008200043e700011020026842001c0570001100c4f0081d1a005700011021a000c02004057000111580313020004057000110340800c4f008057000110980800c0e004057000110980800c0220c057000110210e0082001c0570001102003008010146e70001113c020804e0740570019f0340800c02004057000110200308013070057
  | 7, 3, 1 => 0x1100c0208013074057000111b403008010e00570001102003008920e00570001102002080072480570001102022008200040570001102003008352480570001109803008870740570000800c020803a07c057000110200300863248057000110200c0082001c057000110200310c020144770001100c02081a20740570000004402080070740560000814003008a7004057000110213c0082001c0570001102090008010e0447
  | 7, 3, 2 => 0x11021510082001c0570001102084008200044b70008c0440800c0209c0570001100c02080c80740570000800c021f00107c05700011020020a03a13805700011020032b4020f40570013105811020030080170001100c590800107405700016044084bc030080170007402803008280040570001103002080016940570000800c0208001691a370003f00c020800107c3e70001100c0224401074057000081400300801014477
  | 7, 3, 3 => 0x115cc0800c0200405700011020032382009c057000110200208007014217000112840c02c20004057000112840c13c020800570000800c020a09807c057000160440800c0e08001700079044080082001c057000110200369820004057000160440800c02080837001360200300828004057000111b4020800113805700011020020809213805700011020030049607005700011020010e01c13805700011020020044e014c07
  | 7, 3, 4 => 0x11020031642009c0570000800c020048207c0570000800c430082007c0570001102002080016a1a770001100c020049607405700011020030089109c0570000800c021940107c05700011008010e04e0740570008c05811020020044e700026020030080150c0570001102003008a304c05700008140480082000405700016044030082021c1d7000110200305002080057000110980313c020740570000800c4643802080057
  | 7, 3, 5 => 0x110200209c070e0057000110340800801138057000110204f0084e0144770001102003008540143b70000800c021949807c057000110200209c070d405700011021ac00820004057000110204008001138057000080280313c020a00570001100c020041d6ac057000112740800c01070057000110200327001070057000740340800c020040570001102003008980e005700011021aa008200040570001102003009a9004057
  | 7, 3, 6 => 0x1100c0227001074057000110200209c35138057000110200300827250057000110986d00c02004057000110980800c0224805700011020036c002080057000160440313c020801d7000110200308067070057000fa020030082000405700011020020809813805700011008011381d1a005700011020a000c01070057000d602084008200044b7000110980824002004447001af044086b8020800170000800c026b40107c057
  | 7, 3, 7 => 0x110fc030082004c0570000800c4f0083807c05700011021b3008200040570001128003008010740570000800c02081b207c05700011098080041c138057000112840c008010e00570001102003008130144770000800c022240107c057000110200360820004057000110200300827258057000080280300820178057000112740300801074057000110200209c3813805700011020020044e6c4057000000440800807014476
  | 7, 3, 8 => 0x11020030806b0700570000800c02081b707c057000110280303820004057000110200303828004057000116d8080082001c057000110fc03038200043e700011284080082001c05700011020030082820c05700011020026d42001c057001740340800c02004057001060208400820004057000110fc030082020c3e7000260340800c010700570001100c0208067074057001b402003008200040570000d020033f802004057
  | 7, 3, 9 => 0x1100c02080f407405700011020024282001c05700011020030089c09c0570001100c020a08707405700011098020044e074057000110980800c40004057000160446d00c020800170000813c020804e07c057000160440800c010e01c7000086ec03008200040570001102003008206e8057000160440800c02004c070001102003008206e4057000110ac03008010143e700011021b800c020040570008c020030080107c057
  | 7, 3, 10 => 0x800c020801307c057001be0440800c020040570001100c020806b07405700011020a000c0209c05700011020030041c0143b70001102003009bd004057000110200327c2009c0570001604408080010704e700000020020800707c0560001108c030c8200040570001102003008206f0057000110980800c02260057000114540800c020040570001102003008203e4057000260340300801074057000112740800c0209c057
  | 7, 3, 11 => 0x11020031a4020800570001102003008a209c057000110200c02c20004057000110200300820005c370001102003708200040570001126c080082001c0570000a00c0208001015c17000d60208413c02080057000160340800c020040570000800c590800107c05700008028020a00113805700011098080082701c0570001604403008010e01d70000800c022440107c0570001102003700020800570001102002080276fc057
  | 7, 3, 12 => 0x1102003008070d4057000110200300820718057000160440d02003008017000160440800c4f00847700011020020d0011380570001100c020041d0143b70001102003118020800570001108c0313c020800570001100c4f0082807405700011098080082713805700011020030805e070057000d6044080082001c0570001604402080011381d7000160440800c40080017000110200300820714057000110200300801015c47
  | 7, 3, 13 => 0x11020030c0020800570001106c0800c4f008057000110200349402080057000110200208001728057000260200313c0207c0570001102003009c90040570001100c0229c010740570001172003008200040570001102003008070e00570001102003008a309c057000160440800c020809870001102003008206640570001100c0271c01074057000112842603002004057000260340800c0209c057000160440300801074687
  | 7, 3, 14 => 0x1108c2200820004057000110200208007138057000110200300867014477000110ac0800c010700570001102003008206700570001100c020805e074057000110200313c020804b700011099ce00c020040570000800c020049607c057000160440800c0209c38700016044080082009c077000110200300820005cd7000117300800c0200405700008008010e04e07c057001cb0443f00c02080017000160440800c0209c357
  | 7, 3, 15 => 0x1102003434200040570001108c03008610040570001102014438020800570001102003008270143b7000111b4030082800405700011020030082824805700016044080082009c4e700011020900087c004447000117480c0082000405700011021d10082000444700011020900082800444700011020030082074005700011020020f401138057001cf02803008200040570001604426020030041c7000110204808001070057
  | 7, 4, 0 => 0x110200300801758057000160442600c020041d700011020020802705c057000111200208001074057000110211f0082001c05700011021d500820004057000110ac0300801074057000160200313c020801f70001102003008a709c057000110200300820750057000d602084008010e005700163058110200300801700011021d30082000444700011020200e81c13805700016044a103002080017000740280308001070057
  | 7, 4, 1 => 0x1102002604011380570001100c1543802080057001d902803008200040570001102003008270dc05700011020032b4020e005700011020ad0082001c0570001102003008207600570001108c03008010e005700011020030086b014477000742740a00c020040570000800c202601c07c05700011020032b4020d4057000110200375c200040570009d020030080107c0570000800c022700107c05700011020280041c138057
  | 7, 4, 2 => 0x3008202601d07c057000160440800801138477000110980800c0201c05700011020ad00820138057000116d8030082004c0570001108c020800113805700011008280044e074057000117680800c020040570012c0200300820004057000160200a00c020a0017000110fc03100200043e7000000340800c4f0080560000800c020806707c05700011008200e84e07405700011020194382000405700008280030080107c057
  | 7, 4, 3 => 0x112a00800c0209c05700011158080082001c0570001100c02080017783e7000160440800c020d00170001106c080080113805700016044260200300827700011020030082077405700011020480082009c05700026020020044e07c057000082100208001770057000110980800c020047d7000110ac0800c0209c05700011020030082826005700011020030080100047700011020030082076c0570001102003008010e04b7
  | 7, 4, 4 => 0x1102003008012080570000800c020806b07c05700011020030085e01447700011020030086500405700011021e010c0208005700074028030082009c0570001102003008206300570001102002080011384b70001b0340800c0200405700011020020a02701c057000110209900c4f0800570001102003008382c8057000110200377c020800570007400c0208001314057000420340800c0200405700011020220c820004057
  | 7, 4, 5 => 0x1102003008870e0057000d60980821002004057000160440800c02080077001e60440800c020800170001100c0208001794057000111b4030088900405700011020020a0271380570001102002080b21380570001102003009e4014c0700011020020800178c0570001102002788011380570000800cad11802080057000081400300820004057000110980800c020dc0570001602003008010e01f7000110200300801784057
  | 7, 4, 6 => 0x11098082b002004057000110980800cab004057001e902002080017a00570000800c020041f0143b70000800c020050407c0570000800c4f0082807c0570001102003009ad0040570001602002080011381f700011020030082079c0570001102048008a7004057000110200300820654057000110200300865260057000112840c00828004057000110202213c02080057000081400310020004057000160440800c020f4017
  | 7, 4, 7 => 0x1102003009ed00405700011021ec0082000405700011020030089c20c057000110203208001138057000160440800c280041c70001102003008871a005700011020020819713805700011020033a04f0080570000800c0229c0107c057000110200208087138057000110204800801014477000110200300801015eb7000110980800cad008057000110200308083070057000110982300c0200405700011021ea00820004057
  | 7, 4, 8 => 0x1102022008610040570001100c0e0800107405700011020030082a09c0570001100c02080830740570001102003008207bc057000163580821002080017000110980800c020044b70001102003008206c80570001102003008207b80570000800c020805e07c05700011020020e84e0144770000003408008011380560001100c2021c1c07405700011020030389c00405700011020030082005c057000740280300801014477
  | 7, 4, 9 => 0x1102003008207d0057000117cc0c00820004057000110ac03030020040570001102003008017c8057000110200b08001138057000087c402080017c0057000160440800cad008207000110980800c022c80570008c0440800c02004057000160442300c02080017000111b403164200040570001604403008280041d70001102003008206dc0570000800c022601f0144770000800c4f0086507c057000260200300801018057
  | 7, 4, 10 => 0x110980800c0221c057001fa7e40800c0208001700011020030082014c0570000800c024440107c0570001102003008206880570000a00c02080017e00570001102022008010e0057000160441b02003008017000160980800c020041f700008120020800107c0570000d0200313c020800570001100df70800107405700011020032b402081f670002b020030080107c0570200a00c027d420004058000110200400c02004057
  | 7, 4, 11 => 0x1117c030082009c0570001102003008017f80570000d0200a00c02004057000110980800c3200405700011020030382009c05700008008200e84e07c05700011020030082000457700011020030082801c0570001100c02080017f5fc7000160440800dfb080017000110200300820150057
  | 8, 0, 0 => 0x1100c020800107535016000108110980800c020040580001102003008201cc0101600002003008200044e07c058000110200300820005e80160000440800d8400820004058000000440800c0200496015c00000110200200438138057000ca0440800c4f00820016000000110980800c4f008057000111580800c0208027016000044080280313c02080058000d602003008200041f0160000440800c0208001208058000110200300865080010160000440800c0208001690058
  | 8, 0, 1 => 0x740200a00c020800101600000011020030082019c057000110200a00c020043801600000011020a000c020040570001135c0800c0208001016000230110200300820004058000d60200321002080010160000440800c0208001778058000000449d0200300801015c000211f00c020800107c058000000440800c0227001015c0004456020030080101447800000058110200313c02081c0005811020030082800405800011021ff00c02080010160000443f0200310020004058
  | 8, 0, 2 => 0x11020030082000604016000000160440800c02004387000000440800c020806b015c001580800c020800107c0580001100e03008200041d016000000260340800c02004057000110200380802080010160000440800c02080017f4058000ca04408008200044e01600000011098080080113805700011020030082000405706000044080280208001138058000110209000c4f008200160000440800c020800101601800011020030082000600016000058420440800c02080018
  | 8, 0, 3 => 0x110209000c02004380160000440800c0208001084448000740440800c200041c016000230160440800c02004058000110200300820005a8016000044260200a00c02004058000000440800c02004050edc00000110200313c020a0057001cf0440800c020800101600081811020030082000405800000058110200208001139c000440800c0281420004058000110200313c02080050fa0000440800dae00820004058000110980800c4f00820016000044082400208001014448
  | 8, 0, 4 => 0x16044080280300820006000044082800300820004058000110200300820004058220005dc160440800c0208001800011020030082000607016000044087800313c02080058001d90440800c02080010160001d01100c0208001074058000112740800c02080010160000455800c02080010740580001102090008200044e0160000440800c0227020004058000000440800c020805e015c0010811020030082800405800016045f90200300820006000328110980800c02004058
  | 8, 0, 5 => 0x260340800c020800101600004408008200044e0143e80000004408008200e84e015c0004426020020800113805800011020030880208001016000000740280300820004057000d60446d00c0208001016000058ca0440800c020800180001102003008010e0050fa0007e811020030082000405800000058110980800c02005c000440800d0e0083d00405800000044081200208001015c000440800c0208087074058000000442b0200300801015c0004408398030082009c058
  | 8, 0, 6 => 0x118300800c02080010160000440800c02080010143b800011020032b50e0082001600002003008200041f414058000110220b00c02080010160000440800c4f0082007c058000160440800c200041c0160000440800c0208001828058000110200300820006090160000440800c4f00820074058000110980824003008010160000000800c020809807c0570001100cfe008200041d01600000011020020a00113805700016044085d803008200060001d011020030082009c058
  | 8, 0, 7 => 0x11020f300c020800101600083c11020030082000405800011020030084c0800101600043c1102003008010e0058000110200383802080010160000440800c02080015740580020d0440800c02080010160000442602003008010143e8000110206d00c0208001016000044080280300828004058001010440800c0208027016000058110209000c020800180001102003008200040569e0000581100c0208001074058000740440800c020040511e0000440800cfe0082009c058
  | 8, 0, 8 => 0x58110200300828005c001d00800c020800107c0580001102002080011381d0160006bc110200300820004058000160440800c02080010fa0000440800c020043807c058000160440800c0208027016000000110200303820004057000110200300820005f8016000058110980800c02080018000000440800c0208083015c000440800c8413c02080058000110209900c020800101600043c110200208001138058000110200384002080010160000440800c0200438074058
  | 8, 0, 9 => 0x110209000c021f0010160003581102084008200040580010f0442602003008010160000581102003008010144780001100c02850200041d0160000440800dd100820004058000110209000c020a00101600084c110200300820004058002120440800c02080010160000440800e1100820004058000110208400820004051120000440847c033f802004058000110fc0800c4f0082001600004408008200044e07c05800000044030082021c1d015c000440800c020041d1a0058
  | 8, 0, 10 => 0x110980800c7e008010160000440821002080011380580004204403008200041d01600004426020030080107c058000111580800d0e080010160000440873803008200040580001102003008200040512e000044260200300801074058000110200374c02080010160000440800c84008010e005800011020030304f00820016000044a10200c00820004058000000440313c020801d015c001081102003080010700580001102002854200044e016000020033f8020800107c058
  | 8, 0, 11 => 0x110200300820006160160000440800c02080014d4058000110200208001139e8016000000111b40300820004057000000440800c0208092015c00000110200300438070057000000440800c0200405301c000590f0440800c02080018000110280300820004050fa0000440800c020a0010143e8000110200313c02080050860000440800c1900820004058000110200c0082000405112000000110209000820004447000110fc0800c0200438016000044084f00208001014448
  | 8, 0, 12 => 0x1102003030020043801600010811020030082009c0580000004403008010e01d015c00044084f003008010e00580001102003009f5080010160000581102003008200041f800000230160440800c02005c00658110200300820004058000fb0440800c020800101600000011020200041c138057000110221700c02080010160000440800d0e008010e0058000160440800c02080010760000443f02002080011380580017c0440800c02080010160000580800c020800107c058
  | 8, 0, 13 => 0x110200300820004cb01600000011020030082026005700000044030080107468015c00000110340800c02004057000000440800c4f0080511dc000440800c0208001694058000d60440800c020800112e00002003008200041f015a38000110200c008200044e0160000442602003210020040580001102003008208600101600000011008200044e074057000110213c008200044e016000044cc0200300820004058000110980800c0200482016000044084380208001138058
  | 8, 0, 14 => 0x4426020030041c015c000440800c020800186405800011020030082009c130160000440800c0208001414058000420440800c020040511e000044a10200302c20004058000112840800c4f008200160000440800e0300820004058000110200a00c200041c016000044260fc0800c02004058000000440800c0209c38015c0000011020020802701c0570001167c0800c02080010160000001102003008270d40570001100c0208001075570160000440800c0200438014218
  | 8, 0, 15 => 0x110202300c02080010160000440a00c02080010740580001102003008280041d016000000112840c00820004057000110200313c02428200160000440886803008200040580001127408028030080101600004426020034380200405800000044080082009c4e015c000581102003210020800180010f0440800c020a001016000328110200308001070058001060440800c02080010160110200a00d0e0082000405900011020020800113805086000044088080208001138058
  | 8, 1, 0 => 0x160440800d0e00820006000000080280300828004057000d60440800c4f008200160001080800c020800107c0580001102002080016a04e0160000440800c020800101566800000058110200308001071c000440800c020a00107c058000160443f02003008200060003281100c0208001074058000110980800c0c008010160000440800c4f00820014448000000442600c020041d015c00044d70980800c0200405800011098084f003008010160000000800c4f0082007c057
  | 8, 1, 1 => 0xca0440800c02080270160000440800c021940107c058000110221c00c020800101600005811020030300208001800000044260200300827015c00044085600300820004058000000581100c0208001075c00058110213c00c020800180008c058110200300820006000044260200300801014218000110200a00c0208027016000044a102003008010e0058000110200300801014211be00000011020020044e01447700011020030082086c010160000440800c0208001314058
  | 8, 1, 2 => 0x5811020030082009dc0000008008200044e07c057000110211f00c4f008200160000449000c0208001074058000160440800c0208001086000044080090a08001138058000000440800c0208007015c000440800c02004380144480001102003210020a0010160000000800c020043807c057000110340800c0208001016000021f100c020800107c058000110200313c020804e0160000440800e1d008200040580001128408008200044e016000044082400308001070058
  | 8, 1, 3 => 0x1102003438020a001016000044082dc0300820004058000d604408008200044e0160000440800c02270010143e80020605811020030082000600000011020030a001070057000160440800dae008200060000440800c200041c0143e800011020e300c02080010160000440800cad13c02080058000110fc0800c020a001016000045740200300820004058000d60440800c020043801600004426020030800107005800011020020800113805112000044080280300801014478
  | 8, 1, 4 => 0x5811020030080111dc000440a00c0c008200040580001102003030020a00101600000011020032b402080057000000442300c0208001015c000001100c020a001074057000110213c00c020a0010160000440800e1e13c020800580001102003008010e04e01600004403008200041d0143e8000110209000c02080270160000452b02003008200040580001109803008200041d01600043c11020030089100405800000358082100208001015c00044a10980800c02004058
  | 8, 1, 5 => 0x740440800c020d001016000058112840800c02080018000000440800c020800112dc000440800c0287c20004058000ca02003008200041f0160000442602003008010144480001102002080011380569e0000001106c0800c02004057000117480800c020800101600000026020030080107c0570003f0205000c02080010160110200a00c0208001014449000110200300820005dc0160000200a00c020800107c058000110200313c02080b201600004426020030090a004058
  | 8, 1, 6 => 0x110222100c02080010160000440800c0208001015a380004202003008200040508600005811020030090a080018000000440800c020a027015c000001102003008202c8057001fa058110200300820006000358110980800c02004058000110209000c020040511e000880110200300820004058000110211f008200044e0160000440800c02080270143e8000110200300828004050860007a411020030082000405800011020030082009c5e01600004426020030082009c058
  | 8, 1, 7 => 0x1102003008010143e11e0000440800c200041c07c0580001635811020030082000600043c1100c0208001074058000000000d02003008010158000440800c0208001016238000110980800c020044e0160001081102003008200042180001102003080010701d0160000445602003008010e00580001100c0208001074057f200000011020030082021c057000110980800c02004050ee000058110200300820004448000110200388802080010160000001602003008200041f7
  | 8, 1, 8 => 0x44080880208001015c000440800e27008200040580002602003008200041f0160000440800c02080010162680013604403008200041d01600043c11020030082009c0580000800e25008200041f016000044a10200300828004058000160440800c020800113a00004403008200041d07c058000110200300a1408001016000044260211f00c02004058000118900800c02080010160000443f00c02080010143e80000824003008200041f016000044560200208001138058
  | 8, 1, 9 => 0x110fc0800c200041c016000044087c40300820004058000080280300820004050860006bc160440800c02080018000110205000c02080010160000440800c4f2fc0208005800011020030082009c1f016000044560980800c02004058000110200300828004051120000440800e28008200040580001102003210200041c0160000000800c020a00107c057000160440847c03008200060000440800c02080270740580001102003008200051401600002003008200041f0143e8
  | 8, 1, 10 => 0x340800c0208001015c00044cc0200208001138058000110fc03008200041d01600033c110200313c02080058000118a40800c02080010160000440800c020803a138058000000440800cbf00820015c00058111580800c020800180001102003008010740511e0000000800c021940107c0570013202003008200041f01600043c1102003008010144780001100c84008200041d0160000440800c4800820004058000117cc0800c0208001016000358110200300828004058
  | 8, 1, 11 => 0x114f003008200041d0160000445602019008200040580010f02003008200041f0160001d0110200313c020800580001100d0e008200041d0160000440800c4f07802080058000117e40800c02080010160000440800c840082009c058000110200208001138cb0160000440800c02080013d8058000110200300820005570160000440800c0c08001070058000110200300a2a080010160000001100c200041c07405700011020030080107c0511e0000440800c020a001138058
  | 8, 1, 12 => 0x110200343802080270160003581102003008890040580022b0440800c0208001016000000110200307802080057000000440800c2009c1c015c0002003008200041f7c0058000110fc0800c02080010fa0000440800c0e080010143e8000110200308001070050860005dc110200300820004058000110fc0800c020802701600002003008200041d07c05800011020030082020c050fa000658110980800c0200405800011020a000c0c00801016000044030300208001074058
  | 8, 1, 13 => 0x11020030082009c92016000044088b40300820004058000110fc0800c0229c01016000044d20200313c02080058000110217600c02080010160000440800c0c0082009c058000111580a00c020800101600004456020030082800405800011020030082019c050860000001100c0208027074057000110213c00c02080270160000440800c02080010162c80001100c0208001074050860000456f02003008200040580001100c02080017f41d0160000440800c8400801014478
  | 8, 1, 14 => 0x1cb0440800c020800101600002003210020800107c058000d60440800c5908001016000044088b80300820004058000160440800c4f0082001600004449020030082000405800011020030082009c050860000440800d0e008010144780007404408008200044e01600002003008650800107c0580001102003008200054401600000011020030041c0144770000800c02080016901f0160000443f0200300801014478000740440800c02004380160000459f0980800c02004058
  | 8, 1, 15 => 0x11020030800107005112000044083f802080011380580000002003080010701f015c00044a100c02080010740580001102003428200041c0160000fc0800c020800107c0580022f0440800c0208001016000000420200300820004217000420442300c02080010160000001102019008200040570001102003030020040511e0000443f02048008200040580000004403008010740511dc00044084f00300801014478000110200313c02080057da000044a10200308001070058
  | 8, 2, 0 => 0x160440800c020043801600004403008200041d014448000110200300820004058c6000000110fc03008200043e70000800c0c008200041f016000358110200308001070058000110223000c020800101600000003008200041d07c057000084f003008200041f0160000001102003008200e80570001100c02428200041d016000000110200300827014477000740442602003008010160000440800c02004050844780000800d0e008200041f0160000440800e2500820004058
  | 8, 2, 1 => 0x11020030090a080270160000463402003008200040580001102003080010704e0160000440800c0208001014008000161d011020030082000600010811020030c820004058000d604403008200041d0160000440800c02080010163380001604408008200044e016000045b6020030082009c058000112840800c02080270160000440800e32008200040580001102003009b5080270160000440800c4f10c02080058000110980d0200300801016000044082400300820004448
  | 8, 2, 2 => 0x420440800c4f0082001600004403008200044e074058000000205000c0208001015c000440800c020806b014448000110205d00c02080010160007a4110200208001138058000000440800c0200482015c000440800c0208027014448000000440800c4300820015c0000011020030086500405700000020030082009c1f015c000440800c0e00820004058000115d02602003008010160000453202003008200040580000800c020800107c0508600004426020033f802004058
  | 8, 2, 3 => 0x118d80800c0208001016000108110200300861004058000000440800c4f00838015c000440800c02080271380580001102003008010144411e0008d411020030082000405800000020030080107c0511dc001081102022008200040580001147c03008200041d016000058110980800c0200405800011020030082009c0701600005811020033f802080018000110200300820004057f200035811020030082009c058000112840800c020040511e0000440847c0308001070058
  | 8, 2, 4 => 0x1102002080070158000440800c020809807c0580000800c02428200041f0160000445600c0208001074058001360440800c02080010160000440847c030082009c058000420440800c02004380160000440800c7e00820004058000d60440800c020040511e000000110204f00820138057000740440a00c02080010160001d011020030082800405800000230110200300801015c002840800c020800107c058000110200300820005f0016000044a100c0c00820004058
  | 8, 2, 5 => 0x440800c02854200040580001102003008011380511e00002003008200041f0144480004204408008200044e01600000011020030082004c05700011020032b402080270160008dc110200300820004058
  | 9, 0, 0 => 0x440800c02080011380583581102003008200040580440800c02080010144480000800c020800107c0570440800c0242820004058044a1020030082000405800011020030080101447700011020030082009c0570440800c02080010142180440800c0c008200040580001100c0208001074057044084f003008200040580440800d0e008200040580001102003080010700570443f02003008200040580440800c8400820004058
  | 9, 0, 1 => 0x440800c02080010143e8044260200300820004058044082400300820004058000160440800c02080017328110200300820004058000110980800c020040570440802803008200040580001102002080011380570001102003008010e0057108110200300820004058000110200313c020800570581102003008200040580440800cfe008200040581d01102003008200040580445602003008200040580440847c0300820004058
  | 9, 0, 2 => 0x440800c020800107c0580440800c020800107405843c110200300820004058000110200300828004057
  | 10, 0, 0 => 0x110200300820004057
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc000000ffc000003334033360affffffffffffc00003c433fffffffffffffffffc000000000000000000000000003fffc0000000000fc000000ffc03f003ffc03fff0f03f0ff00003f00003fc3f3fc0ffe38ccccce33280e733372b336aa03f0ffff003f000000000000000
  | 0, 1 => 0x3ffff033080000003f0ffff003f00003fc3f3fc0ff0000000000003ffffc3bcc000000000000000003f00000003fff000000ff00000000003fc003fc0ff0000000000003fffc00000000000000ffff000000e730330b336a00000ffff00003fffc00003ffff0
  | 0, 2 => 0x3ffffff003fffffcccbfccc9f50000000000003ffffffffffffff0000ffff000000e7000003ff6f0fc000000ffc000003ff403ff60f0000ffff000000e7000003336a0fc000000ffc0000033f403fff0fffff000000003ffffffffc000000000ffff00003fffc00003ffff0
  | 0, 3 => 0xffffffffc000000003fffff0000ffcc000000e7000003ff6f0ffff0000ffffc0003ffffc0000ffc0f00ffffc0ffffc03c0c03f000000ffff00003ffffc3bcfffff000000000000000e73c33c8000000000000000003f003fc003fff0f00000000000038ff3c3bcc00000
  | 0, 4 => 0xffffffffffffc0e733372b336aa0000fffffc3cfffffc3bcfffffcffff0000ffffc00003c4300000ffc000000ffc000003ffc033360f0000ffff00003fffc0000000000fc000000ffc03f003ffc0000000ffff000000000000000000000000000f0f0fc3cf8f83c3bcfc38cc
  | 0, 5 => 0xffffffffffffc0e733f73bfffffffff000000003ffff337280000003f0ff00003f00003c03c00000003f0ff00003f00003c03c3fc0fc0000fffffc3cffffc00003ffff00000f0f0fc3cc0e03c33cbc30cc0000000000003ffffffffc0000000000000000038f83c3bcc00000
  | 0, 6 => 0xfffffc3cc0e730330b336a8fc00ffff003fff003ffc00000f00000f0f0fc3cc0e030330b030880000f0f0000038f83c3bcfc38c0fc000000ffc00000000003ff60003f0ff00003f00003fc3f000000ffffffff000000e733372b336a00000ffcce03c80e73c33cbff6fc
  | 0, 7 => 0xffffffffffffffffc00003ffff00000ffff00000000000000000000000f0f0fc3cc0003c03c3c00ccfc000000ffc03f003c3803fff0c0000fffffc3cc00000000000000e3ffffffe33fc0fff337ff336fafc000000ffc0000000000000000ffff0f0f03c30707c3c4303c733
  | 0, 8 => 0xf0f0fc3cc00000000000000ffff0000000000e73ff7f8000000000fffffc3cff003c3803fff0cfc000000ffc0000000000000000e0000000e30000003ff403ff60ffffffffffffffffffffffc00000fc000000ffc03f003c38000000003f0ff00003f0000000003fc0f0
  | 0, 9 => 0xe3fcffcce33f80e73ff7fbff6ff03ffffff003fc0ffc003fc000f000000000000000003fc3c3fc00f0000ffff00000000000003fc0f0ffff0000ffc000000000000000000000000000000003300033360affffffff00003fffc00003ffff0fc000000ffc03f00000003fff00
  | 0, 10 => 0x3f0fffffc3fc0000000000000003f0ffff003f3fffffc3f3fffff03f00000000000003fc3f33000ae38cffffff3ec0e733372b336aaffffcccce3f380e733f73b336abfc000000ffc00000333403fff0f0000ffff000000003ffffc0000fffff000000003fffc0000000000
  | 0, 11 => 0xffff00003fffc00003336a0ffff0000000000e7333728000000000f0f000003ff8000003fffc000000000000000e73c33c800000e0000000ffc000003ff403fff0f0000000000003fffc000000000003f00000000000003fc3f3fc00fffff0000ffffff18fffffc0090f
  | 0, 12 => 0xffffcccce33280e733372b336aa03f0ff00003f00003fc3f3ff6ff0000fffffffff8f83c3bcffffff00000000000000e0303308000000000f0f0fc3cfff8fcfbdfcf9dd03ffffff003fff003ffc03fff0f0000f0f0fc3cf8f83c3bcc00000e0000000e30000003334033360a
  | 0, 13 => 0xffff00000000000000000000000000000003fffc00003fff000000fffffffffffffffffc00000ff8cccccfff280e733372b336aa0000cccce03080e730330b336a8ffffffffffffc0003ff403ff60f00000000fc3cc0003c3bcc0000c
  | 0, 14 => 0x3fffc0000333600ffffffff000000003fffffffff0ffff000003c33f18cfccf4cc957ffffffff00003fffffffffffff00000ffff000038f8000003c38c00000f0f0fc3cc0e733372b336aaffffffffffffc0e73ff7f800000ffffffffffffc0003ffffffffff
  | 0, 15 => 0xccccfc3cc0e73c3bcf336ac00000000fc003f003c3803fff0cfc00fffffffcc000000000000000000f0f0fc3cf8003c3803c380cfc000000ffc03fffffffcffff0f0000000000003f003c380000000ffff0000ffc03fffffffff3360afc0000000000000033340000000
  | 1, 0 => 0xffffccccffffc0e73fffff336affc000000ffc000003ffc03fff0f0000fffcfc3cc0e7000003ff6f0fc00000000003f003ffc0000000e38cffffe33280e733372b336aaffff000003c3000003c43000003fffffffffffffffffc3bcc00000000000000000000000000000000
  | 1, 1 => 0xfc000000ffc000003ff4000000003f0ff00003f00003fc3f3300aa0000f0f0fc3cc0e030330b336880000f0f0fc3cfffffffffffffffffff0000000000e70000000000000000000ffffffffc000000000f00000000fc0038f83c3bcfc380c0000ff0000000000330003fc0fa
  | 1, 2 => 0xe38ccccce33280e733372b336aaffff000000000707c3c430000000000ffff000000e700000000000ffff0f0f03c300070304203062200000000000000e7303308000000000000000003f18ccc8d4cc9550000f000003c38f83c3bcfc00ccffffffffffffff003ffc03fff0f
  | 1, 3 => 0x3f0ff00003f0000330323fc0fae0000000e30000003ff403ff60f0000f0f0fc3cfffffc3bcfc38cc0000fffffc3cf8f83c3bcfc38ccfc00ffffffc03ffff33403ffffa00000000000000000000033360003f0ff00003f3f003fc3f3fffffe38cffffffffc0e733372bfffff
  | 1, 4 => 0xf0f0fc3cf8f8000003c38c0fc000000ffc000ffc003fc000f000000000000000e03c33c80000000000000fc0038f83c3bcf030080000fffffc3cf8ff3c3bcff3eec0000f0f0fc3cf8f830330bc38c8fc00ffffffc03ffffffc03fffff0000f0f0fc3cfff83c3bcffffcc
  | 1, 5 => 0xfffffc3cc0e7000003336a00000f0f0fc3cc0e730330b03088ffffffffffffc0e73ff7fbff6ff00000000fc003f003ff803fff0f0000ff00003c00003fc3c3fc0fffc00ffffffc000fffffc00000ff0000ffffffffff18c00807fffff0000fffffc3cfffff0330bffff8
  | 1, 6 => 0xff0000003f00000003ffff0ffff000000000000000003ffffffc000000ffc000003334000000003ffffff003fffffc00bfc009f0fc000000ffc03f003ffc03fff0f1c0300331cc07f18c00804009000000fffffc3cc0e73c33cbff6fc0000000000003ff83c3bcffff00
  | 1, 7 => 0xe3fc0000000000e73ff7f80000003f0ff00003f00003fc3f3fc0ff0000fffffc3cf8ff3c3bcfffefc0000f0f0fc3cf8f83c3bcf030880000f0f0fc3cf8e03c3b0bc388c03ff0000ffc000ffc003fffff0f03ff0000003fff000003fffff000000f0f0fc3cf8f83c3bcff3ecc
  | 1, 8 => 0xf0f0fc3cff18ccc8d4cc9550000ffff000038f83c3bcc00000ffffffffffffc0003fffffffffffc000000ffc03fffc000000000000000000000000003fc003ff60fffff0000ffffffffc00003ffff0ffffffffffffc0e7000003ff6f0ffff0f0f03c3000000000000000
  | 1, 9 => 0xffffffcce33fbfffffffffff6fffc000000e30000003334033360affffffccffffc0e73fffffff6ff03ffffff003fffffc003ffffff00000ffff000000ffc00000000f0fffff0f0fc3cffffffffffc38cce3ffffffe33fc0fffff7ffff6ffffff0000000000e73ffffc00000
  | 1, 10 => 0xfc00fffffffcffffffffcffffffffff0000ffc03ffffffffffff0fffffffcce33f80e73ff7fbff6ffffff000000003ffffffffc0000ffc000000ffc03f18fffcd7fff5fe3fcffffe33fbffffff7fbfffffe3fcf0c0e03c80e73ff7fbc30cce3fcffffe33f80e733372b336aa
  | 1, 11 => 0xc0c0e03080e030330b03088e38c0000000000e733372800000e3ff0000000000fff337fc000000000f0f0fc3cffffffffffc38cce38cccccfff280e733372bfffafffff0f0f00000707c3c4303c730fffcffccffff80e733372b336aae38cccfffff2c0e733372b33faa
  | 1, 12 => 0xff8cfffffff280e733372b336aaffffffffffffffe73fff2bfffafe3fcffcce33f80e73ff7f8000000000f0f0fc3cfff83ffbcffffcfffff0000ffc03f003ffc03fff0f1fffffff1cffffffc00bfc009f00000fffffc3cf8f83c3bcfffffc0000f0f0fc3cf8f83c3bcffffff
  | 1, 13 => 0xf0f0fc3cfffffc3bcffffcc03ffffff003fc0fffffffc000fffc0f00ffffc0ffffc03c0c00000ff8cccccfff280e73fff2b336affc000000ffc038003f3c03f3e0efff0ff00ffff0000333723336aa0000c0c0fc3cc0e03c3bcf0308c0000fffcfc3cf8ff3c3bcfffefc
  | 1, 14 => 0xffffffff003f000000000000000ffffffffffffc0fffffffc000ff0000fffffc3cfffffc3bcfc38ccfc000000ffc000003ffc033360fffffffffffffffffc0000000000e3fcffcc000000e73ff7fbff6f0fc0f0000ffc0ff003ffc0ffff0ffc00000000003fffffffcc00000
  | 1, 15 => 0xffffffffffffc0003ffffc000ff03f0fff0fc3ff8f83ffbffff8ff1c03ffffffffff18c00807fffff0000ffff003fffffc00003ffff00000fffffffffffffffffffffffffff000000003ffffc3bcc00000e3ffffffe33fc0e733372b336aaffffffffffffc0ffc03ffc000f0
  | 2, 0 => 0xfc00000000000000000ffff0000ffc03ffffffffc000000000ffff00000000000003ffff00000ffffffffc000000003fffffe38cffffe33280e733372bff6faffff000000003ffffffc0000000ffffffffffffffffffffff336aa0000fff0fc3cfffffc3bcfff8fc
  | 2, 1 => 0xffffff00003f3ffffffffffc0ffffffffffffffc0003fc3f3fc0ff03ffffff003fc0003fc3f3fc0fffc0f00ffffc0ffffc0000003f000000ffff00003f00000003ffff0fffffffffffff8f83c3bcfc38ccffff0000ffc000003ffffc0000ffc000000ffc03f00333403fff0a
  | 2, 2 => 0xe38cffffe33280fff3372b336fafffcffccffff80e73ff7fbff6ff0000f0f0fc3cfffffc3bcfffffc00000000000000ffc003fc000f00000000000003ffffffffc00000ffff0f0f03c3000003c0303c0330000f0f0fffcf8f83c3bcffffcf03f0ff00003f3ffffffbfffc0ff
  | 2, 3 => 0xfc00f0f0fffcfff83fffcffffcfffff0f0f03c30007c3c43000033ffffff00003f00e73ff7fbfc0ffe3ffcccce33280fff337ff336aafffffcfcff3ec0e733372b336aaffffffffffffc0e73ffffffffff0000ffffffffc0003ffffffffffffffffcce33f80e733372b336aa
  | 2, 4 => 0x3f0ffff003f00ffc003f0000f01c7300001ccd7f18ccc8d4cc95500000000000000e73ff7fbff6ff0000f0f0fc3cff00000003fff000000f0f0fc3cf8f83fffffc38cf00733333000d7f18ccc8d4cc95500000000000038f80000000000000000000000038f83c3bcc00000
  | 2, 5 => 0xf0f0fc3cfff83fffcffffcfe38ccccce33280fff337ff336fa03f0ffff003f00e73fc3f3ff6ffffff000003c33ffffffffc0000303f0000000003fffffc3f000000e3fcffcce33f80e7000003ff6f00000ffffffffc000000003ffff003f0000000003ffffffbfc00000
  | 2, 6 => 0xffffffffff18ccc8d7fffffffff0000fffffffffffffc0000fffff0000000000003ffffc000000000fffffc3ff8f83c3bcfc38fc0000ff0000003fffc00003ffff00000ffffffffffffc00003fffff0000000000003ffffffffffffffffffffffffffc0fff337ff336fa
  | 2, 7 => 0xe3fcffffffffc0e73ff7fbfffff0000ffff00003fffc00003fc0f0fc00000000003f003ffc03fff0ffff0ff00ffff3f003ffff3fffffffffcccce33280e73ff7fb336aa0000cccc000000e7000003336a0000033331ccd7f18ccc8d4cc955ff8cfcfcfffec0e733372b336aa
  | 2, 8 => 0xffff00003fffc00003c38c0ff8fccccfff2c0e7333f2f336aa00000000fc3cf8f83c3bcc0000c03ffffffffffc0ffc003fffffff0000fffffc3cc000000003ffffcffffffffffffc0ffffffff336ff0000fff0fc3cfff83c3bcfffffc0000ffff003ffffffffffffffff
  | 2, 9 => 0xffffffffc00000000000000e3fcffcce33f80003ff403ff60f0000000000003f18c00804009000000fffffffffffffffffffffffff8c0000000000e7333728000001c0000001cc03f0000080000900e3fcffffe33f80e73ff7fbff6ffe38ccfcfe3f380e733372b3f7bb
  | 2, 10 => 0xfc000000ffc000003ffc000000f0000f0f0fc3cc00000000000000ffffccccfff280e733372b336aaff8ccccce33280e733372b336aa00000000fc3cf8003c3bcfc380cffff000003c3000000000000000fff0ff00ffff00003ff7f3ff6ff0000fffffc3cfffffc3bcc00000
  | 2, 11 => 0x3ff60003f0ff00003f00003fc3f3fc0ff0000000000000000000003fffff0000f0f0fc3cc000000003c38ccffffffffffffc0e733372bfffff0000ffff00003fffc00003fff000000f0f0fc3cf8fffc3bffc38fcffff0000ffffff003ffffffff0f
  | 2, 12 => 0x3300003f18c0000000900fc00ffffffc000000000000000003ffffff003fc0ffc003fffffff0000fffffc3cf8f83c3bcfff8fc0000fffffc3cfffffffffffffffe3ffcccce33fc0e73337ff336aafc0000ffffc03fffc03c0003f00e38ccccce33280e73fffff336af
  | 2, 13 => 0xfc00000000003ffffffc0000000ffff000003c30707c3c4303c733ffff0f0f03c3070003c4003c70303f0ffff003fc0003fc3f3fc0ffffff0f0f03c3000003c4303c733ffffffffffffc000000000000f0ffff0f0f03c30707c000003c730e0000000000000003ff40000000
  | 2, 14 => 0xffff00003ffffffffffffff0000000000003fffc00003ffff0ff8cccccfff280e73ff72bff6affffffffffffffffffc3bcfffffc0000fffffffffffffc3bcffffff0000000000003ff83c3bcc0000003f0ff00003f3f18ffcbf7fc9ffe0000000e3003f003ff403fff0f
  | 2, 15 => 0xe38fccffe332c0fff3372f336aae38ccccce33280e733372b336aa03ffff00003fc0003fc3fffc0ff03ffffff003fffffffffffffffffc000000ffc03f0000000000000ffffffffffffff18c00804009000000cccc000000e7000003336a0e3ffffffffffc0fff337fffffff
  | 3, 0 => 0xfc000000ffc03f003ffc033360affff0000ffc000e733372b3360afffff0f0fc3cc0e733372b03088ffff000000003f003ffc0000000fc0f0000ffc03fffc03c0c03f0003f0ffff003f00003fc3f3fffff0000fffffc3cf8fffc3bcfc38fce000f0c0e33c80e03ff7cbff6cf
  | 3, 1 => 0xffffff00003f00e733372b300aa00000000000038f83c3bcfc38cc0000fffffc3cc0003c03c3fc0fcffffffffffffc0e73fffff336afffff0000ffffc0003ffffffffff0000ffff00003fffc00003fffffffffffff00003fffc3c433ffff01c03000000003f18c0080400000
  | 3, 2 => 0xffff000000ffc00003336f0fffffffffc3cffffffffffffffcffffccccffffc0e733372b336aaffff000003c00707c3c4303c703ffffff00ffff0000000000000000000000000003f18ccc8d4000000000fffffc3cfff83c3bcffffccfc0f0000ffc0ffffc03c0c03f00
  | 3, 3 => 0x3f0fffffc3ffffffffbfffffff0000f0fffffcf8f83c3bcfc3fccffff0000ffffff18fffffccc95f0000ffff000000e7000003ffff0ffff000000003fffffc3f000000ffffffff03c33fffc00003ffff0e38cffffe33280e733372bffffafc000000ffc03f003ffc03c380c
  | 3, 4 => 0x3ffffff003fc0000000000000003f0ff00003f00003fc3f3fc0ff03ff0000003fc0000003fc00000ffffffffffffc000000003fffff0000ffffffffc00000000000000ffffcccce33280e73fffff336aafc00f0f0fffcf8f83f3fcff3ece0000f0f0fc3cffffc0000000000
  | 3, 5 => 0xfc000000ffc03ffffffffffffff0000000000003f003ffc03fff0f0000fffffffff8f83c3bcfc38ccfc000000ffc03f003ffffffff0f0000f0f0fc3cc0003c3bcc0000cfc000000ffc03f003fc003fff0f0000f0f0fc3cfffffc3fcfc3fccffffffffffffc0ffc003fc000f0
  | 3, 6 => 0xe38cffffffffc0e733372b336aafffffffffffffffff3372bffffafffffffffffff8ff3f3feff3eeeffff000000003ffffffffc00000fc000000ffc03f003ffc03fffffe0000000ffc00000333403fff0f0000f0f0fc3cc0f80003cc000c0e3fc0000e30000e73ff7fbff60f
  | 3, 7 => 0x3ffffff003fc0e7000328000a0ffff000003c33ffffffffffffff0000f0f0fc3cf8f83c3bcfc38cc0000000000003f18c00000cc950ffff000000003f003ffff000000e38cccccffffc0e733372b336afe38ccccce33280e733372b336aa0000f0f0fc3cfff83c3bcfc38cc
  | 3, 8 => 0xf000fc3cc0003c3bcfc00cce3ffcfcfe33380e7f3373b336bafc00ffffffc000e7333403336aa0000f0f0fc3cc00000000000000fffff0f0fffcc0000000000000003f0ff00003f00003fc3f3fffffffffffff0000000000000000000e000ffcce30000e73ff403ff6ff
  | 3, 9 => 0xffff000000003ffffffffffff000000f0f000003fffc00003c38c0ffffffffffc00000000000000000000ff00003c3ffffc3bcffc0fcffff0000fffffffffffffffffff03ffffff003fc0ffc00000000f00000f0f0fffff8f83c3bcfc38cf0000f0f000003fffc00003fffc0
  | 3, 10 => 0x3f0ff00003f00003ffffffc0ffffff0f0f03c30707c3c43000000fc000000ffc03f003ffc03fff00ffffffffe33280e733372b336aaffffffffffffff00000003fff00fc00ffffffc03fffc00003ffff0ffffffffffffff003ffc0000000fc00f0f0fffcc0e033370b3368a
  | 3, 11 => 0xe70000000000000000000000000003ffffc0000fe0000000e30000003334033360a0000ffff003fc000000000000f003f0ffff003f00e7330323336aa00000000fc003ffffc3bcffff0cffffffff00003ffffffffc00000e38ccccce33280e733372bfffff
  | 3, 12 => 0xe7000000000000000000000003ffffffffffff0fffff0000ffffc0003ffffc00000ffffcfcfe3f380e733372b336aa03ffffff003fc0ffc003fc000000000f0f0003cf8f83c3bcc000c0ffff00000000000003c43000000fffcffccffffbfe73ffffbfffff
  | 3, 13 => 0xffff0033ffffff18fffffc0090f0000000000003f000cc800cc9050000f0f0fc3cf8f83c3bcfc38ccfc000000ffc03f003ffc03fff0fffff00000000000000000000000fc000000ffc03f003ffc03fc00fffffffff003ffffffffffc000f003ff0000000000ffc003fc00000
  | 3, 14 => 0x3f00000003f00003fc3f00000fe3fcffcce33f800000000000000ffff0000000000003fc3f000000e38cffffe33fc0e733372b336fafc000000ffc03ffffffc03fff0fffff0f0000030707c3c4303c033fc00ffffffffff003ffc03fffff00000000ffc00000000003fff0f
  | 3, 15 => 0xfff0fff0fffffff83ffffffffffffff000003c300003ffffc0000fffffffffffffc0003ffffc0000fffff0000ffffc0000000000000000000000000000003fc3f3fc0ffffff000000003ffffffffffffff0000000000003ffffffffc0000000000000ffffc0000000000000f
  | 4, 0 => 0xf0f03c300000000003c73303f0ff00003f3fffffffffffffffffff0f0fc3cf8f83c3bcfc38cc000f00ff0000c0ffc0000c00000ffffff00ffffc0003ffffffc0ff03ffffff003fc0ffffc3fffc0fffc00f0f0fffcc00000000000000000000ffffc0c00000000003f00
  | 4, 1 => 0xfffff0f0fffcfffffffffffffcf0000ffff00003f00000003fff00ffffff00ffff3fffffffffffffffc00ffff00003ffffffc03ffff0fff0ff00003f3f003ffff3fc0fffc0f0000ffc0c000003c0c000000000000000003fffc03c0c03f00000000000000000000000000000
  | 4, 2 => 0xfc00ffffffc03f003ffc03fff0f0000000000000707c3c4303c73303fffffffc3ff8fffc3bffc38fcfffff0f0fffff8f83fffffc38cffffffffffffffffffffffffc0fffffffffffffffffffffffffff0f0000000000003f0000000000000ffffff00003f00003fc3f3fc0ff
  | 4, 3 => 0xfc00f0f0fffcf8f83c3bcfc38cce3fcfffcff3ff8ff3fffffffefffffffffffffff8f83ffbffff8fffc00000000003ff83fffcc00000ffff0000000038f83c3bcc00000fff0000000003f003ffff00000003ff0f0f00030007c0003000030fc000000ffc038003c3803c380c
  | 4, 4 => 0xfc00000000003f003ffc03fc00f00000000000000000000000000003f0ffffffffc0003fc3f3ffffffff0ffffffff3ffffffff3ffffffff0ff00ffff000000000000000fc000000fc003f003ffc03c380cfffffffffffffff83fffcffffcfffffffffffc03ffffffffffffff
  | 4, 5 => 0xfffffff0fc3fffffffffffff8ff0000ff0000003fffc00003fc0f0ffffffffffffff003ffff3fffffffffff00003f000000000000000ffffffffffffffffffffffffff0fc000000ffc000003fc003fc00fffffffffffffffffffc3f3ffffffff0ff00ffff00003fc3f3fc0ff
  | 4, 6 => 0xffffffffffffffffffffffc38ccfffffffffffffffffffc03fffffffffffff003f3ffffffffffffff03f0ff00003f3fffffc3f3fc0fffffff0f0fc3cc00000000000000fc00000000003f003ffc03fff00fc0000000000000000000000000fc00f0f0fc3cfff83fffcfc38cc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd205555ffd72d423bbc03bbf0f492055556fd70000028002aad0fffffffffffffe494aaaa8eaad0fb6dfaaaa9028fffffd7ffd552f0fd205555ffd73f423ffc03fff0f4bf0ff00257f12297fc3f3fc0ffe38ccccce33289e733372b336aadbfaffff6fff2494aa8282aad0f
  | 0, 1 => 0xb6dfaaaa9028fffffd7ffd552f0dbfaffff6fff36bdffc3f3fedffb6dfaaaa9028fffffd7ffd552f0900055554a803f42155403fff004b60ff00255712297fc173fc0ff924aaaaa00003fffd55571552f0b6dfffffdaa8edf7b93fafbbfa0924affff4a803fffd55573ffff0
  | 0, 2 => 0x2dfaaaa0028d2bdc443fc440f00000000000001b6b555571552f0924affff4a803fffd55573ffff0fd205555ffd73f423ffc03fff0f924affff4a802df7911523bbfa0e9205555efd7094233b403bbf0fffffaaaa9028fffffffffd552f0b6dfffffdaa8fffffd7fffffff0
  | 0, 3 => 0x55556fd70000000002aad0f8248ffcc42001bef555573ff6f06db50000b57fc0002aaa8c0000fb40f00ffda80edd6803c0c03f00b6dfffffdaa8fffffd7fffffff0b6dfaaaa9028fffffd7ffd552f0d92055556fd73f423fd403fff0fb6dfaaaa9028fffffd7ffd552f0
  | 0, 4 => 0xffffffffffffedf7bbbfafbbfafb6dffffffebcfffffd7fffffffc49200000255700000280000000ffd205555ffd72d423bbc03bbf0f924affff4a803fffd55573ffff0fd205555ffd73f423ffc03fff0fffffaaaa9028e494aaaa8c000002495f0f0fc3cf8f83c3bcfc38cc
  | 0, 5 => 0xebacddddeff789e733b72bbbfafffffaaaa9028fffffffffd552f04bf0ff00257f12297fc3f3fc0ff4bf0ff00257f12297fc3f3fc0ffb6dffffffebcfffffd7fffffffc2495f0f0fc3cf8f83c3bcfc38ccb6dfaaaa9028fffffd7ffd552f02495a0a09028f8f83c3bcd410c0
  | 0, 6 => 0xb6dffffffebcedf7b93fafbbfacfd20000090003f423ffc01552002495f0f0fc3ce8f0383b8f8388c2495f0f0d828f8f83c3bcfc38c0fd205555ffd73f423ffc03fff0f4bf0ff00257f12297fc3f3fc0ffffffffffdaa8edf7bbbfafbbfa0a2dcffcce63c9bef7d77fbff6fc
  | 0, 7 => 0xfffffffffffffffffffffffffff924affff4a802494800002aad002495f0f0fc3cf0b83c2bcfc28ccfd205555ffd73f423ffc03fff0fb6dffffffebce494a82a8eaad0ce3dfeeeee33ac9fff337ff336faffffffffffffe494aaaa8eaad0fdb6a0f0f03c30707c3c4303c733
  | 0, 8 => 0x2495f0f0fc3ce090282a8e8280cffffaaaa9028fffffffffd552f0b6dffffffebcffd6bd7e8ffff0cfd205555ffd724002aa802aad0fe9205544e7571b423ff403ff60fffffffffffffffffffffffffffffd205555ffd73f423ffc03fff0f4bf0ff00257f12297fc3f3fc0ff
  | 0, 9 => 0xebfcffcce77f9bef7ff7fbff6ff02dfaaaa0028c0bdc003fc000f04bf0ff00257f12297fc3f3fc0ff924affff4a8036bdd54173fedf0ffffffffffffe494aaaa8eaad0fd92055556fd72d423b9403bbf0fffffffffdaa8ffffffffffffff0fd205555ffd73f423ffc03fff0f
  | 0, 10 => 0xffffffffffffe494aaaa8eaad0fdbfaffff6fff3fffffd7f3fffff4bf0ff00257f12297fc3f3fc0fff7dfffffffbeedf7bb3fafbbfaeebaccccce37389e733b72b336abfd205555ffd72d423bbc03bbf0f924affff4a802494800002aad00ffffaaaa9028fffffffffd552f0
  | 0, 11 => 0x924affff4a803fffd55573ffff0ffffaaaa9028edf7bbbfad112a09000f5f54a803ffa155543fffc0a2dcaa8880289bef7d77f9552f0e9205555efd71b423ff403fff0f924affff4a803fffd55573ffff04bf0ff00257f12297fc3f3fc0ff6db50000b57fc0002aaa8c0000f
  | 0, 12 => 0xffffeeeef33aedf7bbbfaf336aadbf0ff556fff3f6b7fd7f3fffff2495f5f5fffff8f83c3bcfebdcf2495a0a09028e8f0383b8d010802495f0f0fc3cfaf87c7bdfc78dc02dfaaaa0028dbd695568d552002495f0f0fc3cf8f83c3bcfc38ccf9205555efd72d423bb403bbf0f
  | 0, 13 => 0x2495a0a09028e090282a8c00000b6dfffffdaa8e494a82a8eaad00924affff4a803fffd55573ffff0000055556fd71b6b555573fffffffacddddfff7ade73bbf2bbbfafb6dfeeeef238edf7b93faf336a8ffffffffffffffd6bffe8ffff0f24950000b43cc000282a8c0000c
  | 0, 14 => 0x924affff4a803fffd55573ffff06db55555daa8c0002aaa8eaad00492000000143120846c05044053ffffffffdaa8ffffffffffffff0924affff4a803cfc941143ebdc02495f0f0fc3ce9f3393faf93aacfffffffffffffffffffffffffff492055556fd70000028002aad0f
  | 0, 15 => 0xa69dccccf63cc9e7393faf336acb4005555fe943f423d7c03fff0cffffffffffffe494aaaa8eaad0f2495f0f0fc3cf8d03c3a8fc380cfffffffffffffffffffffffffffb400000090003f423d7c0155200ffffffffffffffffffffffffffffd20000090002d423bbc0111200
  | 1, 0 => 0xefbdccccf77fc9e73bbfaf336afed205555ffd709423bbc03bbf0fa6ddfffcfe3cfbff7d7fffffefcfd20000090003f423ffc0155200f3ceffffebb2adf7b3372bbbfaa492000000143000002800000003fffffffffffffffffffffffffffb6dfaaaa9028e494a82a8c00000
  | 1, 1 => 0xfd205555ffd73f423ffc03fff0f4bf0ff00257f12297fc3f3fc0ffb495f5f5febcedf2393f8fbbf8c2495f0f0fc3cfbfb7d7fffd7afcffffaaaa9028fffffffffd552f0924aaaaa25573fffd55571552ff2495f0f0fc3cf8f83c3bcfc38cc4b60ff00255712297fc173fc0ff
  | 1, 2 => 0xf7dfeeeef33aedf7bb3faf336aadb6a0a0a00000707c3c43014230924affff4a803fffd55573ffff0db6a0f0f03c3050783842038723b6dfaaaa9028edf7b93fad112a00000000000001208444050440502495f0a0b43cf8f83c3bcfc10ccffffffffffffffd6bffe8ffff0f
  | 1, 3 => 0x4bf0ff00257f12297fc3f3fc0fff9205555efd73f423ff403fff0fb6dffafafc3cfffffd7fffd7afcb6dffffffebcfcfcbc3bcfebdccff6affffffd73ffffffd73fffff900055554a802d42111403bbf00dbf0ff556fff3f6b7fd7f3fffffe38cddddeff789e733372bbbfaf
  | 1, 4 => 0x2495f0f0fc3cf8f83c3bcfc38ccfd205555ffd724296aa972aadff2495a0a09028f8f83c3bcd410c02495f0f0fc3cf8f83c3bcfc38ccb6dffffffebcfdffbd3feffbfec2495f0f0fc3cf8f83c3bcfc38ccff6affffffd73ffffffd73fffffb495f5f5febcfffa3d7fcffffcc
  | 1, 5 => 0xb6dffffffebcedf7b93fafbbfacb6dffafafc3cedf7b93faf93aacffffffffffffffffffffffffffffd205555ffd73f423ffc03fff0f4bf0ff00257f12297fc3f3fc0ff6f6aaaaab55700bdeaa970000ff000055556fd70000000002aad0fb6dffffffebcfffffd7fffffffc
  | 1, 6 => 0x9240ff554a803f6b555573ffff0ffffaaaa9028e494aaaa8c00000fd205555ffd72d423bbc03bbf0f02dfaaaa0028c0bdc003fc000f0ffffffffffffffd6bffe8ffff0f140300331880641080080400900b6dffffffebcfffffd7fffffffcb495f5f5daa8fffa3d7fcffffc0
  | 1, 7 => 0xebfcaa8880289bef7ff7f9552f0ffffffaab57ff6bdffebfffc0ffb6dffffffebcfffffd7fffffffc2495f0f0fc3cf8f83c3bcfc38cc2495f0f0fc3cf8f03c3b8fc388c02dfffff6fffc0bdc003feaadff909555554aa8ff4215568ffff00b495f5f5febcfdfa3d3fcffbfcc
  | 1, 8 => 0x2495f0f0fc3cf2986c6adec685cb6dfffffdaa8fcfcbc3bcfebdc06db55555ffffc0002aaa8eaad0fff6affffffd73ffffffd73fffffd92055556fd73f423fd403fff0f6db50000b57fdb6b7ffffd552fffffffffffffffffffffffffffffdb6a0f0f03c3040482800028503
  | 1, 9 => 0xffffffeef77fffffffffffff6fffd204444f3122d423bbc033360aeffdffccf77fdbef7fffffff6ff92dfffff4aa8ffffd557ffffff0024aaaaa000000bdc00170000f0fffffafafc3cffffffffffd7afcebffffeee77fdbfffff7ffff6ffefbd88889028c9e73bbfad112a0
  | 1, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeef77fffffffffffff6ffffffaaaa9028fffffffffd552f0fd205555ffd73f4a7ffc53fff5ffbfeffffefffbffffff7fbfffffebfcfac8e43c9bef7ff7fbd72fcfbfeffffefffadf7bbb7abbbfaf
  | 1, 11 => 0x2495e0e0f038e8f0383b8f03088f3ceaaaa8020adf7b33729112a0e3dfaaaa8028c9fff337fd112f02495f0f0fc3cfbfb7d7fffd7afce38cddddeff789e733372bbbfafdb6a0f0f02800707c3c4303c730fffcffddffffade73bbfabbbfafe38cccddebb289e733372b33faa
  | 1, 12 => 0xffeefffffff7adf7bbbf2bbbfaffffffffffffffff7bfffaffffafebfcffcce77f9bef7ff7fbff6fffdb5f5f5fffffffa3fffcffffcfffffffffffffffd6bffe8ffff0f16dfaabb18a8e4bdc00bfc009f02495f5f5febcf8f83c3bcfebdcc2495f0f0fc3cf8f83c3bcfc38cc
  | 1, 13 => 0xb6dffffffebcfffffd7fffffffc02dfaaaa0028c0bdc003fc000f0b40f00ffda80edd6803c0c03f00efacccccf77789e73bbf2b336affd205555ffd73d423fbc03fbf0ffff0ff55ffff2d633bbfa3bbfaf2495c0c0f43cc8e0383b8f0308ca6ddfffcfe3cfbff7d7fffffefc
  | 1, 14 => 0xffffffffffffe494aaaa8eaad0f6fffaaaab57fc0bdeaabfc000ffb6dffffffebcfffffd7fffffffced204444f75709423bbc033360ffffffffffffffffffffffffffffebfcffccc2289bef7ff7fbff6f0fd255555ffd7ff423ffc0ffff0fffffaaaa9028fffffffffd552f0
  | 1, 15 => 0x6db50000b57fc0002aaa8c0000f6ff5fff0fd7ffaf97ffbffff8ff140355777fd76410800806aad0f924affff4a803fffd55573ffff0000055556fd71b6b555573fffffffffaaaa9028fffffffffd552f0e3dfeeeee33ac9f7b337af336aa26dfaaaa9028c0bdc02bfc000f0
  | 2, 0 => 0x2495f0f0fc3ce090282a8e8280cfffffffffffffffffffffffffff000055554a800000000002aad002495f5f5ffffe090282a8eaad0ff3ceffffebb2bffff7777bffffaffffaaaa9028fffffffffd552f0fffffffffffffffffffffffffffb6dffffafc3cfffffd7fffffafc
  | 2, 1 => 0xffffffaab57ffffffffffffd2fffffffffffffff6bdffebfffedff4bffffaa257fd2bdffc3fffc0ffb40f00ffda80edd6803c0c03f00924affff4a803fffd55573ffff0fffffffffffffcfcbebbcfebdcf6db50000b57fc0002aaa8c0000ffd205555ffd73f423ffc03fff0f
  | 2, 2 => 0xe3ceeeeee33289fff3377b336fafffcffddffffbfef7ffffbfffff2495f0f0fc3cfbfb7d7fffd7afc0000000000000029400170000f02495a0a09028fbfb7d7ffd552f0db6a0f0f03c30605c3c0303c5332495f5f5fffff8f83c3bcfebdcfffffffaab57ffffffffffffd2ff
  | 2, 3 => 0xfdb5f5f5fffffffa3fffcffffcf4b6a0a0a01430005c2803000033ffffffaab57ffffffffffffd2ffe3dfeeeee33ac9fff337ff336fafffffefeff3eedf7bbbfafb3eaeefbdddddffffc9e73bbfafbbfaf000055556fd70000000002aad0fffffffeef77fedf7bbbfafbb6af
  | 2, 4 => 0x2daaaaa002800bdc003f0000f00c310000144d52084cc8d4440550000000000001b6b555571552f0b495f5f5febcffd23d7e8ffff0c2495f0f0fc3cf8f83c3bcfc38cc0053222200085218c440d4440502495a0a09028f8f83c3bcd410c0b6dfaaaa9028fcfcbc3bcd410c0
  | 2, 5 => 0x2495f0f0fc3cfbfa3d7fcfd7acce38ccccce33289ef73377b336fadbfaffff6fff3fffffd7f3fffffffffaaaa916bfffffffffd552f3dbfaaaaa00283fffffd7f1552f0ebfcffcce77f9bef7ff7fbff6ff000055556fd70000000002aad0fffffaaaa9028fffffffffd552f0
  | 2, 6 => 0x55556fd71208444052eed5fffffaaaab57ffffffffffd552ff6db500009028c0002aaa8c000002495f0f0fc3cf8f83c3bcfc38cc924affff4a803fffd55573ffff0924affff6fd73fffd55573fffff2495a0a09028fbfb7d7ffd552f0ffffffffffffedfffbbfffbbfff
  | 2, 7 => 0xebfcffddefff9bef7ff7fbfffff924affff4a803fffd55573ffff0fd205555ffd73f423ffc03fff0ffff0ff55ffff3f6b7ffff3fffffffffeeeef33affffffffff776fa924aeeee42002df7911523336a0000011110cc51208444050cc955ffbdfdfdffffedf73bbfafbbfaf
  | 2, 8 => 0x924affff4a803fffd55573ffff0e78dccccf332c9e7333f2f336aa2495a0a0b43cf8f83c3bcd410cc02dfffff6fffc0bdc003feaadff000055556e940000000002aad0cefffeeeef77fc9fffbbfff336ffb6d5fff5febcfffb7d7fffffffc0000000000001b6b555571552f0
  | 2, 9 => 0x2495f5f5ffffe090282a8eaad0febfcffcce77f9bc63ff68bff60f0000000000000000000000000002495f5f5fffffbfb7d7ffffffffffac88889020ade73bbf29112a0140000111880240000080000900fbfeffffefffbffffff7fbfffffe38ccdcde3f389e733372b3b7ab
  | 2, 10 => 0x6d200000b55700002aa8000000fb6dffafafc3ce494a82a8e8280cffffffffffffedf7bbbfafbbfafffacccccf332ade73bbf2b336aa24955050fc3cf8403c3a8fc380c492000000143000002800000003fff0ff55ffff3f6b7ffff3fffffb6dffffffebcfffffd7fffffffc
  | 2, 11 => 0x8000554442001b42155403ff600dbfaffaa257f36bdffc3f3fc0ff0000000000000000000000000002495f0f0fc3ce090282a8e8280cffffffffffffedf7bbbfafbbfaf924affff4a803fffd55573ffff02495f0f0fc3cf8f97c3bffc38fcfdb55555ffffff423ffe8ffff0f
  | 2, 12 => 0x100200330880241080000000900ff6affffffd72494aaa802aad0f02dfaaaa0028c0bdc003fc000f0b6dffffffebcfefdfd7bffffdfcb6dffffffebcfffffd7fffffffce39dcccce33ac9e73337af336aab40a00ffda802dd6803c0003f00e38ccccce33289e733372b336aa
  | 2, 13 => 0xff6aaaaa90003ffffffd71552f0492000000143030343c43014233db6a0f0f03c3070683c4003c7034bf0ff00257f12297fc3f3fc0ff4920050503c3000002800028503ffffffffffffe494aaaa8eaad0fdb6a0f0f03c30707c3c4303c733e920000080001b423ff40155200
  | 2, 14 => 0x924affff4a803fffd55573ffff00000000000001b6b555571552f0ffacddddfff7bfe73fff2bfffaffffffffffffffffffffffffffffb6dffffffffffffffd7ffffffffb495a0a09028fffa3d7fcd552c04bf0ff00257f12297fc3f3fc0fff9205555efd73f423ff403fff0f
  | 2, 15 => 0xe38fcceee332c9f7b3372f336aaf38cddddebb2ade733372bbbfaa4bf5ff00257fd2297fc3fffc0ff02dfaaaa0028dbffd557fd552f0fd205555ffd73f423ffc03fff0fffffffffffffe494aaaa8eaad0f9208dddd4a802de7111523bbfa0e3dfffffefffc9fff337ffbbfff
  | 3, 0 => 0xfd205555ffd73f423ffc03fff0fffffffffffffedf7bbbfafbbfaffffffafafc3cedf7bbbfaf93aacffffaaaa9028ffd6bffe8d55200b40f00ffda80edd6803c0c03f004bf0ff556fff12297fc3f3fedff26dffafafc3cf8fdfc3bffc38fce9b4f5c4e77f9bea3ff7cbff6cf
  | 3, 1 => 0xffffffaab57fedf7bbbfafb92af2495a0a09028f8f83c3bcd410c0b6dffffffebcf6bdfd6bfffedfcffffffffffffedf7bbbfafbbfaf6db50000b57fc0002aaa8c0000f924affff4a803fffd55573ffff0db6affff4a803fffd7d573ffff0140300221000641080080400000
  | 3, 2 => 0x824aeeee420009ffd11573336f0fffffffffebcffffffffffffffcefbdccccf77fc9e73bbfaf336afdb6a0f0f03c30707c3c4303c733ffffffffffffe494aaaa8eaad0f000000000000120844405044050b6dffffffebcfffebd7fcffffcc240500009000c942003c0c01200
  | 3, 3 => 0xfffffffffffffffffffffffffff2495f0f5febcf8f83c3bcfc3dcc6db50000b57fd2086eeadc4405f8208dddd4a8009e7111523bbfa0ffffaaaa9028fffffffffd552f0db6affff4bc33fffd7d573ffff3e38cddddebb289e733372bbbfaafd205555ffd73f423ffc03fff0f
  | 3, 4 => 0x2dfaaaa0028c09480028c00000dbf0ff556fff36297fc3f3fedff009500000028c00000028c00000ffffffffffffe494aaaa8eaad0f000055556fd70000000002aad0fefbdccccf33ac9e73bbfaf336aafdb5f5f5fffffdfa3fbfcffbfcfb6dffafafc3cfffffd7fffd7afc
  | 3, 5 => 0xfd205555ffd73f6b7ffd73fffff0000000000001b42155401552002495f5f5fffff8f83c3bcfebdcffd205555ffd73f423ffc03fff0f2495f0f0fc3ce090282a8e8280cfd205555ffd73f423ffc03fff0f2495f0f0fc3cf9fa3c3fcfc3accffffffffffffe4bdeaabfeaadff
  | 3, 6 => 0xe38cddddeff789e733372bbbfafffffffffffffffffffffffffffffffffffffffffdffbfbfeffbfefffffffffdaa8ffffffffffffff0fd205555ffd73f423ffc03fff0fe1005555efd70942333403bbf0f2495f0f0fc3ce0b8282bce828ccebfcffcce77f9bef7ff7fbff6ff
  | 3, 7 => 0x2dfaaaa0028c0b58003ac000a04920000001431b6b57d571552f3b495f5f5febcfcf83c3bcfebdcc000000000000120844405044050ffffaaaa9028fffffffffd552f0e38ccccce77789e733372b336aff3ceeeeee332adf7b3372b336aab495f0f0fc3cfffa3d7fcfd7acc
  | 3, 8 => 0x2495f000b43cd0283c2bcfc00cce3cececee33289e7f3373b336baff6affffffd72df7bbbd23bbfafb495f5f5febce490282a8eaad0cffffffffffffe494aaaa8eaad0f4bf0ff00257f12297fc3f3fc0ffffffffffdaa8e494aaaa8eaad00eb68ffcce7571bef7ff573ff6ff
  | 3, 9 => 0xffffffffdaa8ffffffffffffff0924afafa48003fffd55573d7af0ffffffffffffe494aaaa8eaad0fb6dfffaab43cfffffd7ffffd2fc6db50000b57fdb6b7ffffd552ff02dfaaaa0028c0bdc003fc000f02495f0f0fd7ff8f83c3bcfc38cf924affff4a803fffd55573ffff0
  | 3, 10 => 0x4bf0ff00257f12297fc3f3fc0ffdb6a0f0f03c30707c3c4303c733fd205555ffd73f423ffc03fff0ffffffffffbbaedf7bbbfafbbfaaffffffffffffffd6bffe8ffff0fff6affffffd73ffffffd73fffffffffffffffffffd6bffe8ffff0ffdb5f5f5ffffedf23bbf8fbbf8f
  | 3, 11 => 0x8248aa8800001bef555571552f0000000000000000000000000000f1005555eb922d42333403bbf0a000000000000000000000000000dbfaffff6fff2df7bb97a3bbfafb6dffffffebcfffffd7fffffffcffffffffdaa8ffffffffffffff0e38ccccce33289e733372b336aa
  | 3, 12 => 0x924aaaaa00002df7911521112a00000000000001b6b555571552f06db50000b57fc0002aaa8c0000ffbeecfcfe3f38de7b3b72b3b7ab02dfaaaa0028c0bdc003fc000f02495a0a09028f8f83c3bcd410c0492000000000000002800000000fffcffddffffbfef7ffffbfffff
  | 3, 13 => 0x7db70033bdffe410aaaa8c0090f000000000000120004400044000b6dffafafc3cfcfcbc3bcfc38ccff6affffffd73fd6bffc03fff0fdb6a0a0a0000040482800000000fd205555ffd73f423ffc03fff0fffffaaaa9028fffffffffd552f002dfaaaa0028c0bdc003fc000f0
  | 3, 14 => 0x4bf0aa00257f12297fc3f1540ffebfcffcce77f80842aa28aaa40fffffaaaa9028f6bdffebfd540f0e38ccccce33289e733372b336aaff6affffffd73ffffffd73fffffdb6a0f0a01430707c3c4303c233fd205555ffd73f423ffc03fff0f000055556fd70000000002aad0f
  | 3, 15 => 0xfff5fff5fffffffb7ffffffffff492000000143000002800000003ffffffffffffe494aaaa8eaad0f6db50000b57fc0002aaa8c0000f49205500255712297fc173fc0ffffffaaaa9028fffffffffd552f00000000000001b6b555571552f000000000255700000000000000f
  | 4, 0 => 0x50503c30000000000285034bf0ff00257f1b6b7fd7f3fd2fffffffafafc3cfcfcbebbcfc38cc000f00aa0000c09480000c000006ff5ff00b57fd2297febfffc0ff4bffffaa257fd2bdffc3fffc0fffdb5f5f5ffffe4902aaa8eaad0f000000554a80000000000002d00
  | 4, 1 => 0xfffffffffffffffffffffffffff924affff4a803fd6955403fff00fffffffffffffffffffffffffffff6affffda803ffffffd73ffff0fff0ff00b57f3f6b7ffff3fd2ff240500009000c00000280c00000000000000000094200140001200900055554a802400000002aad00
  | 4, 2 => 0xff6affffffd73fd6bffc03fff0f00000000000003034144301423026dffafafc3cf8fdfc3bffc38fc6db5f0f0fd7ff8f83ebbcfc38cfffffffffffffffffffffffffffffffffffffffffffffffffffffff9000000000003f4215540155200ffffffaab57ff6bdffebfffc0ff
  | 4, 3 => 0xfdb5f5f5fffffcf83ebbcfebdcfeffdfffcff7ffbff7fffffffefffffffffffffffefdfffbffffdfffdb5a0a09028fffa3fffcd552c0ffffaaaa9028fcfcbebbcd410c0fff0aa0090283f6b7ffff1552f0024a0a0a00000005c0003000030fd205555ffd73c403eb803ebd0f
  | 4, 4 => 0xfd205500b5573f423ffc03fd20f924aaaaa00002494800000000004bf0ff556fff12297fc3f3fedfffffaffffffff3ffffffff3ffffffff0ff55ffff24002aaa82aad0ffd205050fc143f423ffc03d7a0cfffffffffffffffebfffcffffcffffffffffffffffffffffffffff
  | 4, 5 => 0xfffffffafd7fffffffffffffaff924affaa00003fffd55573fd2f0fffffffffffffffffffffffffffffffffaab57fe494aaaa8ea800fffffffffffffffffffffffffffffd205555ffd736003fe803fed0fffffffffffffffffffffffffffffff0ff55ffff36297febf3fedff
  | 4, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbfaffaa257f3fffffd7f3fd2fffffffafafc3ce494aaaa8e8280cfd205555da803f423ffc03fff00fd200000900024002aa80000000fdb5f0f0fc3cfffa3fffcfd7acc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 568 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 568 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 568 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 568 then wireAt i else 0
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
  | 5 => 4
  | 6 => 137
  | 7 => 951
  | 8 => 617
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x8e128c10884c44947094d1e54c478828
  | 6, 0 => 0x7b1f974e7afc00717a3b0d5e795d7920786a5d7376f8cf20759910e5754df34272f43ea370e0b4ca6f6252776979d53468e030d6658f825b647572445ec681015d2ea3895d29b6bb5cafb219558eafaa53b43a1a526273254beab7e0497dace8491f834c488a05b547805fdd46519f9c4332d9e642d40d4a42cee760418c5b2340a0009b3cc1350c38525395334e4c8132319b26308c04822e2f3ae42dd4e77b2cdcc6662ccb093b27a2f8392484fed5215a934d1f5d135a13bb6ed812dbdb5f12cf73c3110c532a10a786e40abd6e760997b95d0905a2ee08d99a5b0843ffd7077d83d4061bcedb0470c84c043df63f03ba5660035737e502f078cd001d4fee
  | 6, 1 => 0xeaf6765be632b763e27d414de0cc94d4dcf51a56dce38613dcb84df4da7cd68ad645fdc1d5cf2cd4d49a3a2cd3904613d0140e7fced18242cdf46a7fc9451e75c91085a7c6150236c4ebf93dc3804120c0093fe6bf0abcb3be02bc86bd67d3cabbe4ec60bb860646babfd97cba10305ab9fdca33b990185cb94f9e5eb7c3edf8b32e3473b208cfa3b0b5161daf2a9c3cae498489ae12a2c2ace57136aa5f31b0a973f9fba88e6634a74bd9f7a4ffca84a4a4135ba0fad81a9fc463059f7248469e845a6a9c4642219a5dd11a96eb449c928a880f9225006490ff7d7f8b214ef189a79a228948a14d8566309c8423a45f81bd1fa0808033e17ec8e7807b39e265
  | 6, 2 => 0xfc5d2d93f8f88370f3f4aba0f3976c3ff29bf9e2edf4bb46ed79861eed0f12d8eafbe1ec
  | 7, 0 => 0xffd77280ff63e310f950e8e0f34d85c0e7682f00da73adf0d9fcfca0d4eb07c0d314a0d0cbe7aec0c51f0e90c33e2950bffd62a0be626c50bd97f010b9cd77b0b90e4b00b5267ab0af91c830ae507220ac65b250a91bd830a5779500a448bfe0a27a3d709ff173d09fcc3120998f6710997b95d0975d7d209717e6808ff05a508ec05ad0854b334080ed28007a62c0307807e4507778738076ca8b5073101d607166def06ce89bb0693111506702c4b05b10ddd053fd13904f27c6e04f1a1fe04c274a204bc783903d4191c03b66013039d8bc8034829b802af43b60285c8da02553d4c0210f54d01e4d96901c8edaf0126197400e3454100ddacaa001d4fee
  | 7, 1 => 0x202c095d2014f6c61f545e271e42d59d1db1811b1cbc460c1caf01861cadccc41c1b4f211bf5e1041be289bb1bbca6341b93884a1b80cfc91b6db82a1b61e0a31b37b0251ad7126d1a8ed1bd1a42a17d19bff11819b0ffe6198d37cb196f8b131931313f1919ad6d1874ded0182592c0178e88c917756428175808f01735268416ebb48e166030cc165ad6cc163044fe162304d0160187df15fa42c915cdc5e31557faf414a27132146ac20b144a6dfb13db80c413b004451399e5af137d159a130fd46b12f79db5129c1f4f128de7e81268610c12468c3812373fbc12344f221217d218120d0f3e11baf47f11a83f7a111ba5e1110d860010de88181067e67b
  | 7, 2 => 0x2f45eb3b2f3b37e52eecde952e7a9d432e4893422e30e5ff2e2d98992df55b692d9ecf902d72c6fd2d62ead42d3c4e342d3aff422d0d3d162cb24ee02c46766c2ba205482b92157d2b4fb9e82a4e6ff529a144a828fb3b4428a985ec2891e9e228727a442853830228370b722829122c2822d25f27f85c1027a6ab2b27a2f839278b7ca5277030e427658a0526cf67d326c7b764268b58172688cd3c2686edaf265d765725c807b925b09a14259602d1255e7f55252081eb24a7126b23aa1506236cd5f923622185231151c22307a13a22ee679722e324e622d1194922776461222e29c821f97daf2170eb1d214a7dcd20e5525020b904b8208cfc25205b4efb
  | 7, 3 => 0x43865724431c03ea4269b9eb425cbab841fd432741d1236f412b806d4128b8584112e01640b0f8cf405f465d403b1c193fea01423fd7371e3fbaa9753f8a892c3f61959f3f4384b93f0ca2f23e5784fc3d53b7463d536e2e3b8dcaae3a6dfa2b3a13611739886664393070e1379404a137253f0436e9b4de36a54b32367e9fd23652973f35d2ac5935c8ed59356bab403540b386354007b035179ab534f5a8ff34ee810e34d458c73435bb9833fed9d133b070ed336bcf103347b6d532efd1de32c021e832607e9c3233e70f31fa49f931d426d331b1172130e893b330cc821c30be6335306c4876300dcf042fbed9f72fab20bf2f996bda2f96fda92f547a8d
  | 7, 4 => 0x5a3f1ea55a25d205581dde9757e7792357105f8757070c4f56f8a74456e1b73756b3e7e056a319c956706fb2562a450e5600458e55e5f96d55cf12405525312454ff0d6654c5ed86547a4150545d04a753f4d42853877f1852ffcd5b52e70f8f51b91b835175f308512a4ed8511fbe8b506bb8a34fc893494f58c62f4f3155844f10b6a24f0acf314edfaee24dd2f6ac4d9065bf4d5727714d27f2064cdeec904cafc42b4c940c4e4bd466e34b01ae4b4af7ca634ad8304c4ab3b23d4a80849f49af2347496c782f495d7fa1492d725748f03d51487a726247227eea45911eed452fd3f844e27ca744a83e89449cab7f44902830446036eb440e2e5c43c02be1
  | 7, 5 => 0x6889e07368825ff86869785c683c854e6810f87c67fe6ecb67d0742167cc068867bc2ba967ba188f679e922067887f6667886c836770f19467681402675cdf6966e2dce066dbb40166c92d0465cee4de655a9fbd65392d3d64e9940364e4a61b644ac55363f3d62663e0daa363bbd2c662ccf2c4628166f96221ed7b61cd6111618665d9615a61ae610e0eaf6105ed1760c74965603d677f602730d05fe1b2e85f739b2f5f58cc9f5f57bf115e8bc3305e7a48b85e79d2f75e5ce0595e2af37d5e0501665d448e255d2738d75cc5affb5c75eba05c5e381e5c240b335bd7019d5bcd3a2f5bc1c96e5bbb63e35bbae5095b4549cd5ae63bb05a82492a5a705b71
  | 7, 6 => 0x7b2246947b0f8c157b040a537a6cb7da7a09eccf79b95a23788830f1785591a8784d66bc768628ac7679e2cb763e52c0761b00327618654276030299759330d27567283f74dd18857415c86473e0f25573a2247d7377417d7318b35072fb49e772f0c8e172a06949729ab36a72395a88720aae97719899b9717cb6c0716726357134cb9270fde92470e818fb70dfdc7e70b89b5770abd6ca708d871c7075e59c7047e4447020e91c6fe36aab6fc629b76fbc41e66ed607c66e295eb96e0f47026d309e626d2332576d0f56f16cb71cf26c4f90426b78404b6b2975c86aeacc3e6ac05b686a929aa26a77f3216a3df46769fb154c6989a0f669659e8c68ca4576
  | 7, 7 => 0x8de4625f8d6629ff8d4c72af8d31ab898c7ac9f98c3f7de58bd4864e8b02c9b08adf24788acb24f98ac96ee18aa2b39f8a6c67b389a8159289a68d6f898d9a64898c180c896d434e896c9c9e890e9ee688eb1ddf88ddddb1879cb8be86edd94586a5779885caad4c84dd550f84948c63846045eb83b60a8a83b3d1098395fa128386b1e28384563e835fada383420aeb8341444a832734518322bf5c81fd568a81c2e35d81a2088f8159c9f0812d36fe7fa386e27f34ac6f7f19fcc57f16c98d7eeebb767e36f1407e1af66f7e0913087d6c15fc7d58310d7d4e079d7d0a8db37ceb1ffd7c7c8b577bf5e21c7b5f54757b4e4f277b4e07a07b3c6fc47b354f7e
  | 7, 8 => 0x9e522e459df6a5c29dede79d9d7d8eb79d693aad9d1cd3b69d1992669c5871cf9c5450049c115c8e9b0e5f319a76712c9a5e12cf9a5dd11a9a3a2cdd9a323d8799ffa31e99eba47299d39a8b998ff080998af3f9996a544a9966806a993a63059907b8ee983e43a29832d57097acbdb1979656a29741ea3196dbb83894b95f9b94b45690945064bf9408121694029eb193e0da41926340b991e15be491da455091607a00915e5491915194519144f39b9126458f9117501e9113a2ba9110daea90faa97290c20f4b90bc028e8ff34ee78faa386b8f561c6c8f212ce38f0e14ce8f0d1f5a8eec82708ec5d16a8eb428be8e4e612b8e1301d68deb1aab8de89100
  | 7, 9 => 0xb5582c3eb537b285b5179399b4ebd24ab3e0c6e7b3cdb8f7b398956eb35d48eab34a013ab3467aafb2df2d80b2c8fd75b21132e4b1d6f7a8b00e470fafba7b93aedc33f9ade1cdefadc0bf04ada54cd5ad3c9579acf5c393ac124d99abae3017aa66fef0a9ff5d3ea9cdad30a9430d46a927b0daa8b2df49a84c7657a7bcc1fba78f31a8a6daaecca6d67604a6b39975a6899dc3a668c145a626a7f1a5b5c75aa596f8baa5763f59a56db6dba5196083a4f402a5a4d3afe8a4b936b7a46ae2b5a41daf15a3e997eaa3120dc9a2d4b0bba1d88848a18f951aa0fc0317a0a291f7a00a0aa49fdbda659fd30f079f25729f9f1a58fd9ef5815a9ee8402f9ed43a00
  | 7, 10 => 0xc580e533c4a1cf13c48290e4c45d8fa7c4484cb1c439c78cc40b74e8c3de79fcc21db6f2c219e298c1ef4465c1e6d52bc19019f2c18604b2c1816788c17a63ddc1609695c1275bc5c11c134cc0f7b388c0f303c6c041c7fec03691f8bf9eb5febf4c849dbdd6c696bda6d551bd816734bd492427bd2c47f6bd0f724abcb82618bc62989dbc2fee86bb907953bb8dba61bacb7a69babe8c3aba4e8a93ba307dcfba1050b3b9b1511cb99d2edcb98de3f4b95c4acbb93a8390b9344ae2b8d73c9cb89c9b0fb89a4bd5b81bab46b7a1f54db7789a57b777c4cfb7599c14b725aa10b71603e4b6c19e31b6783b91b5ece8e1b598aa21b57b861fb56e394bb55e57c8
  | 7, 11 => 0xd3baf971d3984e2ad3885ee8d2e2b12bd2cd0fbfd2abcf64d1b12bfdd153557bd10f2d3ad0e8f49cd0e5cc5ed0e5aa67d0c04e1cd02833bad008803ecffd2faecfb91ec9cf8fac33cf8088dccf7262f4cf426a46cf121335cf1008b0ce763cc4ce6bcf8ace46616dce143b7dce0d269dce066fd2cdd1fc9ccdb430fbcd679067cd3d5fe9cd27f3c5cd2792d6cceb452acc8f832ccc493475cc478247cc3dd6abcbc0b069cb82671bcb7526edcb503a95cb1388dcca1cc6bdc9b7449fc99c7949c91f10f5c8bb1e6fc871f6cbc861f688c839d281c820d431c7e16c4fc745e4adc70134b2c6db6c58c61e73d1c5fce653c5f7f547c5c6048cc5baed76c5ba0898
  | 7, 12 => 0xe2269ec9e1d7d1d1e13c4d92e0f8803fe0d4dae4e0cf0ae9e07e1902e02ea024e01c9ac7e0183b01dfe207a3dfcc4edcdfc62042dfc005fcdfafde5adf6a9961df0df2f6defe42a2dede61eade96f6d5de6f68a2de635fcdde1a2cf5dde8cb00dda7b50cdd4ce9d6dd1950dedd191330dd136f3add076f96dcf51a56dc9f5b07dc9a3549dc2f9540dc1e7956dbfed891dbef145fdbc2816ddb8b9fa6db33a2eadb126aabda78f9f4da17b84ad9c529f5d9aee5d4d9a07129d98405e5d8c02ba6d85fe81dd8071cd7d7c9d0fdd772a463d7547389d74b9fccd72631afd6ecf6dfd633f60ad6076318d4fca1f7d4f9c91cd4e71ac7d4c3fe82d42cda16d3c8e790
  | 7, 13 => 0xf1940522f0f93e04f0efa983f0eb88a8f06e3af4efc08131ef67149aef660c43ef55f99ceefdf988eed6a05ceecb8cf8eeaa9cb3ee9d5c85ee667abeee5db8d9ee23b6ebee0f2c2aedde4b17ed828e9eed2790bbed145c1aed0991efec48cf8febbf6fd7eba62559eb8a2c20eb5b6847eaf3ab7deab87239ea267ae4ea010cc7e9a35f3de98525dfe95de944e9000c28e8e23e30e8bdf12de8b96856e888e5d8e873e297e835be74e8196dc2e7e1bd1ee7c77049e776c717e6c04563e6264571e5fb1fdbe5eb0704e519b546e4f43369e4b2b810e4ae3a4ae43dce63e3efa473e3e840e8e3d9d697e3b596d1e3a3e955e330be7de315edcae2e25028e2443485
  | 7, 14 => 0xffe59068ffd147e4ff6babe3ff49b02fff3faf68ff002d24fed01455fdf39789fde618fefd9364acfd8d0b63fd3b8b21fc38c45cfc32fd15fba17b77fb914d86fb8547f4fb762a92fb2378b5facdb0a8faa06856fa82cad5fa73d564fa6f72cdfa685976fa51a22ffa0eb0fff9fde3c6f9f70493f9450ecff906bdb1f8b10098f88b93dff86e9ce7f84907b6f82972b5f7aedcd5f766e720f6be1b59f6a6a6fdf6650233f65173b6f5e3b212f4cad83af4ad3b21f494a606f473714bf40ddffff3412ecff3340a00f323f456f2a5904bf264f621f25e5fc3f23a48cd
  | 8, 0 => 0x1526407d1472a59a143b447a13f182571398ef5013741cbf136fccfe13172ba7127e08431207000811f56dd811aa665d113370610fd78a7a0f3fa5900f0eb80d0e5a47ce0e1ba54d0e0815b50dc84fe20d1f0d050d0d0f390ca67d530c96cc030c8c6ab90c773f860c0d30c80bfe0a830adca4e30ab35a530a944c7d0a7b81a90a6e173a0958a757092d7b59089092cb084ce4640833f081082f42f207db97c8074f518406eb5efe069910f8068a022605dedabf053879fc05133d1404f8aa7204f0cf2c04d926380449746d03c5ab7203976f44030b9f2e029f3d0302364b0c02211b0c01dbcf08018e46f8011ae94c00e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2e5ad0f42dc2dfc42d964cd22d85324f2c75d4d22c6412602c3f58a52b7606152b6276682b57d14a2adb030f2a709c152a4383fa29c146902993b03c298a64c92946da27292cd5a028c93b4a28c7ba9327b71d742788a41f277001772629e4ba25c7729b254a64ef252c39f924ebbc0224b67c902406283b23d8dc0a23d66c0123ba19b023511c7e2337f35b22e2f89f22a83ace224ab55921462e5920e98c79209f6777204a082920413c611f6c42e51f598dcd1f521a9e1e9031351e1f0c7f1dedaf2f1d48f2521c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a3c9bce18d249fc182316f117d0b1b817beeb921795e897165c071915ecdf7b
  | 8, 2 => 0x47b97a1f47aa86504732c7a14719203d4674aa7a460f7327455186bb44cc331244bce07c43007ac44273a13c41a5e6104127055140fbaa51407127ea404f1c0b404bf1993ff68f7c3f565a033f22939f3ef803273ebff62d3e95daab3e26646d3dc259163d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163cc3a4413c82caf53bef7fd43bec44403b772aa23ac240543a9b4ae03a5d6d8d39b58883394f079337db8c59378e462f37839df3375cae6736703f8936650291360b263135a63ddb3577b4ba35758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f330faf9232c6f13132624d2e321af598315b8c382ee48080
  | 8, 3 => 0x63e72fb763e0daa3638ebfe4638c7ff9632cf89862e4a82462e15165616e6cfb611f4c9560e283725f0070025ec4e5225df503545df314645d9313835d2be6265c99a7b05c2d31435b642e405b4549cd5abc8ed05a04d7e25985c2375843cc14583fe4dd57897d185709eed657071c3856f6dacc5682191155802c5955432b30551bf51d547a381d53f2a6e153af9a6d530624a65288adbf520cb6185169f3c25146eedb50d3f88950a4bc874fd261444fb656414f47666b4f3dc68f4f23b3f54ee79c974eca5aec4d6518eb4d4d1ae64d1f0d0a4c976bcf4c3c24db4c197ce34beff0934b8bd0864ad6c4c94982a83a487a726248729a874824f9f147fa03ff
  | 8, 4 => 0x7b0410d47a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a479925e63796de2c7789c2ad67703944876f5200b769239d876808453765248257610422375a338447583527675799391755088bc744b2fc67433b9e77432ac4a73f2d57473f1f2d173c806ee72de8bd97265fc27724be98d723112c2722f1a60709f29e06ff842d26fe334a96fc23a426f18262b6efb5b9c6e6019a66def1a866dc9ac696d9071996caaddd26c3fb0cc6c2af9786c21c35c6be59fe46ad2bbe8698745fb696c7d4d687be4eb686b79bd67f6d03567c38335670c27f966a83bea668492776673a3f365ac0cb865a07173659bd6d4658d4dec650d018564ea79b1640b0b21
  | 8, 5 => 0x92239134920cf37f9176e311916cbbed9117501e90ca03d590bdf752904481bd8fac9e2b8f532f108f2bc7448e9eb3de8dbb17a38d9263128d8d8c8c8d7050208d6ad0bf8d6196138d217f1f8c564a1f8bd5dd3d8af104c38aebb8cd8addefd28abc432d89e55ab8891d8b73890870db8870e3ea87d44ae6879cb8be878f7c00878bfb77873e4523866a8faf860986fd85096e75847d64f5845f52cd84515c62834f78638324efd282f60cfb82bdd06b8245fc6c8162dfe380f8674380bf2f29808328c38059a2528033a9f3800163fe7fd0a08c7fc58d287f3218677eb1fcf27e6dab6a7e66cd0b7e1a41d17d7af2fe7cd1c3137cc8d37b7c35fc257b34b1e6
  | 8, 6 => 0xb0def860b0ba412eafe6373aaf18598aaec60e88ae42d19aae320383ade478c5ad8f2f48ac905a35ac6a2aeaac0707d9ac03c689ab31a285aae6729eaaa5def9a9dcb0daa87d0737a854886da8249728a7da70eca7b45779a787170ba7325707a699b8eba51d260fa5131d6fa381d7eaa1f93924a1b7ccb99f9d36f59f7083209f665d639f1e214a9eb0b8559e6b37349e57715f9e5286c59d9b0b2d9d99e6009d7dd3be9c2db8489af4a6149a6434249a2e810c9a24df7599eba47299e605dd99d191d898a02c33980b9786971b0b0c971576b396f806e5969dce7695a5e4029575775e94ba15be9462b9ff9430861d93ed392e92e0a5cc92b76c1d92586433
  | 8, 7 => 0xcf2bfc21cf1e1ca8cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcb4cccc0cb22ca65cb0bf4d2cb078035caada87dca0f6bfbc88e04d1c7d6cdfec7b2b977c78ef939c6fce2b0c6961c3bc665ab70c5abd254c520b378c4fea445c401c7bcc3de79fcc3c94e1ec3951c46c35c2706c31a71ffc1c961a3c1a17268c11ea7c2c007f3c7bf932072bf604b5fbef6fdbcbeaa9bedbea0b357be46a967be3cff8dbd919daabd29a123bccc0212bc493651bbe65413ba6412eaba5dd02cba1050b3ba0d321fb9a9397fb95c4acbb94a71c2b917cd8fb8e99161b89cf869b7304f88b6d8d75bb6b87180b5f3d32ab4005fd8b30751c1b2716118b21132e4b12b8a76
  | 8, 8 => 0xf07ed1b1ef83ac5cef56e089eda38237ed4cb68ced407379ecd2ff23ec4d3744ec49cb77ec02065ceb94363ceb2abf7be955a311e90c618ae7b46f4be7919837e6dd75bfe646e807e642a797e605e7c2e5ca1755e5b9d19ce4f1973be48b24f7e4491768e39c45fae2b31bb3e2699555e1daa23be11b01c6e052c65fdd4e61d9dcdb46dbdcae7700dc400327dc11c6f9db22e5a3dab1a916da3e4308d9d02d79d9ce1a0cd96314cbd8a178c2d8a058a1d886ad6cd866e599d7a55292d5a17579d56e1b5dd56a2110d544fd3ed4faffb6d4a43cbbd4950c5cd4029aa7d3770f2dd3261dd9d2ef3c3dd2cc32a8d0a58c92d0a04b2ccfeaf2a6cfe6bf07cfa4eee7
  | 8, 9 => 0xffdc5800ffa59132ff4ee851ff27f417feb4916afe2600bafe02d276fdcbb131fdae81a5fc519ce6fc481500fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf7e6f7f4f7cc7253f76ac41ff6b1a46cf6775773f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f3481209f2d2750bf2becd6af29f9c74f29d48ebf2806609f16dda4df110d2ecf0fa02bdf0f93e04f0ec9208f0cb414af0ca0198f0c94cbff09d6ea6
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x851c9460c1401000c8460c5300784944310040100118320c5300
  | 6, 0 => 0x195460c130100118464c130100000650c52000010c460c1301000000010c1020011c3040a301001c5460c1301000002605520100118058c13010011c36414301001d9431003010011c3641430100000260152000000036015200000002601520200000460152000000026015202001c9460c130100118620c13010000026015202001d94310030100118204c130100115460c130100000460152000000026015202000002601520000000260152000001e460c130100118058c130100000650c52000000026015200001d943100301
  | 6, 1 => 0x26141200000002549420100016460c13010010d460c130100000400942010001e460c130100109460c1301000003601520000118058c130100000320c52000011c3641430100016460c13010011c3641430100000058942010000a460c130100006460c13010011c3040a3010011c304c8301000003049420100000461412000000a460c130100000260152020000025002201000002601520000000460152000011c3040e301001c1460c130100118058c130100118314c1301000000000000100006460c1301000d943100301
  | 6, 2 => 0x4601520000006460c1301000004601520000000000000020000e460c130100085460c130100000314c8200000000389420100118404c130100006460c1301000d94310030100000460c5200000000189420100094650c130100000460c520000108460c1301001c9460c1301001c8460c1301001d943100301000000010c1020011c36414301000d94310030100118058c13010011c3040e301001d5460c130100000460c520000006460c1301000d943100301000003614120000189460c130100000360152000011c3040a301
  | 6, 3 => 0x11c365003010001e460c130100094460c13010000026015202001d94310030100000360152000001e460c1301000d94310030100000260152000000e460c1301000dd4009430100185460c130100006460c1301000d9431003010000000000003000d5460c13010000004894201000002601520200000460c520000016460c130100000260152020011c3040e301000000509420100000250d520100095460c1301001d94309430100094431003010011c36414301000c9460c13010001e460c130100006460c13010011c3040e301
  | 6, 4 => 0x2601520200000000000030000026015202000002601520200000460c52000011c3040a3010001e460c130100000460c520000105460c1301
  | 7, 0 => 0x10c1020000004802201000000010410000000460c1201000000000e10200000000000020000061115201000000000000100000304942010000000000000000000490920100000000061000000043094201000000010410000000000000010000000000004000000000a1000000000000001000000590020100000000061020000000000002000000580e201000004140a201000000000000200000048c1201000004600220100000260152000000002802201000000500a2010000000006100000000000000100000460c1201
  | 7, 1 => 0x16102000000589420100000414c1201000000005410000000460c1201000000000a102000000000e102000000490020100000604c820100000000000010000005806201000000480a20100000420062010000062115201000000010c102000000000000100000431002010000001814201000006050c20100000000000020000000000002000004310d201000000490d201000000000a1010000000000001000006041620100000064d4201000003550020100000460c12010000000000000000000000e10200000354d4201
  | 7, 2 => 0x58142010000004806201000000000e1020000063115201000004000e201000000190120100000000c8100000000641220100000000121020000062115201000000000a10000000460c120100000460d5201000000000000100000000000000000045514201000004210920100000000000010000000015102000003040a20100000000000010000000041102000000000e102000000000000100000620c5201000000480e201000004200e20100000000c51000000000080100000000500e20100000460c12010000001900201
  | 7, 3 => 0x10000000016100000000000000000000620c52010000000012102000000000610200000354d42010000045402201000000480e201000000000e10000000650c1201000004040e20100000651092010000060416201000000580a20100000000151020000000000001000000180e20100000000000040000000012100000003650020100000460c120100000460c12010000000000001000000000000000000048c1201000000590520100000000c81000000005802201000000000a102000006011520100000000c5100
  | 7, 4 => 0x460d5201000000000000400000000000010000000000001000000011410100000018c9201000006241620100000068c12010000000016100000000641220100000000000020000000000004000004201420100000000151000000000000004000000000000400000000161020000000000001000000000e10000000460c1201000000000610200000000000020000040094201000000000e10200000000000040000004816201000000000000100000000000040000000000001000002040a201000004540a2010000003885201
  | 7, 5 => 0xc8100000000000000200000000000010000001814201000004000a20100000460c1201000000389520100000324c820100000204c120100000454c120100000001041000000000000002000000001610200000000000020000000000002000003240e2010000000015102000004310d201000004010520100000460c120100000000000010000062416201000000000e102000003040a201000000189520100000058c1201000000000000100000620d52010000000012102000006250c201000003641420100000460c1201
  | 7, 6 => 0x59152010000035406201000000580e201000000010c10200000620c120100000620c52010000000000001000006041620100000000121010000004900201000000500e20100000050852010000000000004000006211520100000000000010000000104100000000001510200000000000020000063109201000000000a1010000000015102000000000a10100000000121020000000000002000000480e2010000042012201000000580620100000048142010000000000001000000005410000000260552010000062016201
  | 7, 7 => 0x200000460152000000026015202000000180e20100000164d420100000050952010000000000001000000001210200000460c120100000058022010000000015100000000000000000000050c920100000354d42010000000006101000000000e1020000045514201000000480e201000000488520100000058c120100000000000010000006412201000003540e2010000004901201000000000000100000018122010000000000001000000010c1020000000015100000000000000100000455142010000005881201
  | 7, 8 => 0x2000000189420100000000000040000063115201000006050c20100000600d520100000260152020000004895201000000000e10200000064d42010000000000000000004300a20100000048c9201000000005410000000460d5201000000000e10100000068c120100000058142010000060105201000004550020100000064122010000000000002000004300220100000000941010000000000000000002601520000000460022010000000000001000000580a201000000080a20100000059002010000000000002
  | 7, 9 => 0x48d52010000005802201000006041620100000430c120100000620d52010000031402201000006310920100000460c1201000000000000400000018022010000065002201000000000000100000018142010000000012100000006010d201000003040a2010000025494201000000389420100000048162010000000000002000000000000100000000000020000000000000000000481420100000460c120100000058c1201000003640a2010000000000002000000000000200000604c820100000460c12010000035414201
  | 7, 10 => 0x460c120100000464c120100000048062010000042109201000000590c201000000380a2010000000000004000000010010000000000000020000000000001000000000e10000000460c5200000000000000100000650c120100000460c52000000045514201000000580a2010000003905201000000000000100000620c52010000000000002000000380220100000000000010000000000002000000010c1020000000016102000000500e20100000604162010000000000002000003140a201000000180a20100000068c1201
  | 7, 11 => 0x100000000151000000005094201000000000e10200000000121010000000000001000004600220100000314c12010000000000001000004640e2010000000000000000000000e102000000080a201000000000000200000018c120100000354d420100000000000040000000000002000000480e2010000000000001000002601520200000654c12010000000000004000000000e100000002601520200000650c52000000000000001000003641420100000000000010000000006102000000600e2010000000000004
  | 7, 12 => 0x68c120100000008c82010000005105201000004000a201000006050c20100000058c5201000006301620100000064122010000005806201000000010c102000006211520100000000c510000000064d42010000000041102000004310d20100000000151000000005900201000003040e201000000000000100000000c01000000000006102000000009410100000324c820100000058c120100000620d520100000460c5200000000000000200000364142010000063109201000006510920100000250c82010000000041102
  | 7, 13 => 0x4540e2010000004802201000000010c102000000481420100000460c120100000460c1201000000005410000000620c5201000003040a2010000025494201000000180a20100000000161010000060416201000000000e102000000580e2010000001881201000000191520100000028c820100000620d5201000000500a20100000431002010000004894201000000000e100000000005410000000604c82010000043100201000000180220100000460d5201000000000e102000000000000000000000000010000000015102
  | 7, 14 => 0x400c520100000460c120100000018c1201000004640a20100000460c5200000003040e2010000001900201000000009410100000304c820100000650c1201000000000a102000000580a2010000060416201000000000000200000000000040000000000002000000480a20100000000000000000000100100000000001210000000018c120100000000c81000000005802201000000010c10200000000000000000000000002000000490520100000000000040000003881201000000000a10200000000000010000000015102
  | 7, 15 => 0x40000036414201000004240a20100000434022010000036500201000000580620100000048c12010000000000000000004210920100000460c120100000324c820100000058c82010000000000001000000000000100000058142010000000041102000000000000400000424022010000000000001000003040a201000006311520100000039002010000000000001000000001210200000059002010000042109201000006041620100000164d420100000000000010000000006101000000000a1020000000012100
  | 7, 16 => 0x481620100000460c1201000004000a2010000026015202000000000000000000650c12010000000000002000002601520200000000000010000000000002000004310d2010000000080100000000000000100000000121010000000016102000004340a20100000000121000000061416201000000001210200000604c82010000000000001000004600220100000610d5201000000080a2010000000016102000000000000100000051152010000000055101000006510920100000058c1201000000000000000000620d5201
  | 7, 17 => 0x6041620100000434c1201000000000a10200000400c820100000000000010000000006100000000180a2010000000041102000000000e101000000000a102000000000000400000604c820100000460c120100000460c1201000000000000100000424c12010000004881201000000000e1010000004915201000006310920100000450942010000005806201000000000000100000018022010000065002201000006050c20100000460c12010000000000001000002549420100000064d420100000000000020000000015100
  | 7, 18 => 0x49002010000000000002000000590d201000000000000000000460c1201000000000000400000621152010000000000000000004300e20100000460c5200000000000000100000624c120100000000000010000005802201000000600e201000000000a10200000460c1201000006050c2010000005909201000000380a20100000048c120100000460c1201000000000a10000000604162010000000000002000000190c201000003040a201000000580e20100000019002010000003802201000000000000100000058c1201
  | 7, 19 => 0x40000043100201000000180e2010000036414201000000000000200000460c12010000004802201000006500a2010000000000002000004200220100000058062010000005814201000000000a10100000000161020000006412201000003040e201000000000a10200000000c510000000324c8201000000000000200000000000010000000012102000000000e1010000042094201000000000000100000018c12010000005900201000000000000200000650c1201000000580a201000000000000200000164d4201
  | 7, 20 => 0x180220100000650022010000000041102000004000a20100000260152000000025494201000002508520100000000161020000000000002000004010d20100000000000010000000000001000000600e201000000510c201000000010c102000004310d2010000000012101000000580e201000006050c201000000000a10200000460c1201000000380a2010000000000001000004200a20100000000121020000000016100000000500a201000004010920100000058c1201000003140e20100000620d52010000000041102
  | 7, 21 => 0x260152000000000016102000004310d20100000048c1201000000490c201000000000000100000420c1201000000000000200000038022010000000000002000000000a10000000008852010000000015102000000480a20100000000000010000060416201000000000a100000004040a2010000000000002000000000000400000460c1201000000180a2010000000000001000000000000100000610c92010000004816201000000480220100000000061000000000000004000006241620100000000000010000063109201
  | 7, 22 => 0x5806201000000000000100000018c120100000420162010000026015202000000001210100000000000040000005814201000000000000100000631152010000003900201000000000000100000000c0100000000009410100000018c8201000000010410000000050c520100000018142010000060109201000004210920100000460c12010000025494201000000600e20100000460c1201000002601520000000364122010000000012102000000380a2010000000000001000000288520100000000161010000001900201
  | 7, 23 => 0x460c5200000002540a2010000000000002000003040e20100000068942010000030485201000003240a2010000005900201000000180e20100000324c82010000045514201000006510920100000460c12010000000006102000000014410000000604c82010000025402201000000001510000000620c520100000038c820100000164d420100000365002010000000000000000000500e20100000048c120100000000c5100000000000a10200000404c120100000460c1201000003240220100000000000010000000016102
  | 7, 24 => 0x10c102000000000000200000000000010000000141100000000000e102000000580e2010000005885201000000580a2010000000000001000002601520100000354d420100000000161000000036015200000000500a201000000480e2010000000006100000004310020100000460c1201000000000000100000260152020000005802201000000481620100000000161000000005901201000000000610200000058062010000061109201000000000000100000000c8100000000000000100000048c52010000004806201
  | 7, 25 => 0x190920100000000000040000000000001000003540a20100000000411020000004802201000003049520100000000121020000000016102000000590020100000650c520100000000000010000042100201000000001210000000260152000000000000000000000001510200000460c1201000000010c10200000324c120100000000000000000000000001000000000a10100000018c1201000000001610200000260152000000035402201000002640e2010000036500201000000001410100000460c1201000000000a100
  | 7, 26 => 0x80e20100000000c510000000058952010000060416201000000190020100000621152010000000000004000000000000100000460c5200000000000000100000058c12010000003909201000000180a20100000058c920100000360552010000000000000000000010c102000000190d201000000001510200000460d52010000001814201000000480a201000006310920100000068c1201000000180220100000000161020000065002201000003040e201000000641220100000050c820100000000000000000025494201
  | 7, 27 => 0x48c120100000000161010000000000001000000000610200000000000000000004806201000000600e20100000058142010000000000004000000000000000000460c120100000460c1201000006311520100000039002010000040085201000000000000100000048c8201000000000000400000354c1201000000380a20100000048142010000000000004000002641220100000460d52010000000000001000004340e2010000042109201000000000000100000000c8100000000000000200000049002010000000104100
  | 7, 28 => 0x4000003040e201000003250020100000000c8100000000000000100000460c120100000000061020000064416201000000000e101000000000000200000324c8201000006341620100000614c1201000000180e20100000631152010000035416201000000000e10200000460c120100000250022010000000000001000000000000400000018c120100000000121020000000000001000006510920100000000c8100000000010c10200000000000020000006412201000000001610000000604162010000036500201
  | 7, 29 => 0x4310020100000000151020000000000001000000510d20100000460c1201000000000e102000004140220100000000d41010000000000001000000000000100000058062010000060095201000004009520100000000941010000000000002000000000e1000000005109201000000000000100000000411020000046055201000000001210200000640162010000005812201
  | 8, 0 => 0x16101000000005510100000000541000000000000002000000000000200000000000020000000014101000000000000000000000000010000000006101000000000e101000000000a1010000000000000000000000000100000000d51010000000000002000000010810100000000000020000000000002000000010d10100000000c110100000000c8101000000010110100000000000020000000000002000000000e10100000000c1101000000001210200000000000010000000006101000000010c101000000000a100
  | 8, 1 => 0x20000000114101000000001210000000000021010000000115101000000001610200000000c11010000000006101000000009510100000001001010000000000002000000000a101000000000000200000001011010000000000002000000000e101000000010010100000000411020000000000000000000004110100000000c810100000000c5100000000000e10100000001091010000000085101000000001610100000000000020000000012102000000011510100000000121010000000000002000000000e101
  | 8, 2 => 0x2000000010c101000000000000200000000061010000000000000000000000210100000000000010000000015100000000000a102000000001410100000000851010000000012101000000000a101000000010010100000000c1101000000001410100000000000000000000100101000000001610100000000d41010000000002101000000000000000000000c110100000000000010000000014101000000000e1010000000016101000000000a101000000000e100000000000000200000000000000000000016100
  | 8, 3 => 0x2000000001610100000000000020000000014101000000009410100000000c110100000000c91010000000054100000000001210100000000d510100000000121010000000015101000000000e101000000001510100000000000010000000000000000000001210100000000000040000000104100000000000000200000000000020000000016101000000000a1010000000101101000000001210100000000c9101000000000000100000000c1101000000000610100000000c11010000000000002
  | 8, 4 => 0x41102000000000000000000000161010000000041102000000000210100000000811010000000041102000000000000000000000000010000000000000000000000a101000000000000200000000121010000000000001000000001210000000000161020000000016100000000009510100000000c110100000000000010000000000001000000001610100000000121010000000000000000000001610100000000d510100000000c110100000000000000000000115101000000000e10100000001091010000000105101
  | 8, 5 => 0x200000000d51010000000000002000000000610200000000000020000000055101000000000000000000000c91010000000000001000000000000000000001081010000000000002000000000000200000000000000000000100101000000000e10100000000000020000000000000000000000a10100000000d410100000000000010000000000002000000000000000000000c110100000000811010000000000001000000001410100000000000000000000000002000000000a10100000000000020000000105101
  | 8, 6 => 0x16101000000000a1010000000014101000000000e1010000000000000000000000610200000001051010000000000000000000000e10100000000000020000000000002000000000000000000000c8101000000000a102000000000e101000000008510100000000c1101000000010010100000000000000000000101101000000000a102000000000e10000000000c1101000000004110100000000551010000000006101000000010c10100000000061010000000000002000000001210100000000c51010000000100101
  | 8, 7 => 0x151000000000000001000000000000100000000000000000000002101000000001610200000000141010000000015102000000000e10100000000000010000000012101000000010d1010000000094101000000000000400000000000010000000095101000000010c101000000000000200000000061010000000000002000000000e10000000000000020000000000002000000000e102000000001210100000000c8100000000011410100000000021010000000000000000000010c101000000010d101000000000e101
  | 8, 8 => 0x12101000000000000000000000000000000000055101000000009410100000000541000000000012101000000000000000000000000010000000006101000000000e10100000000151010000000108101000000000000000000000d51010000000000000000000000a10100000000000010000000000000000000010010100000000c9101000000000a10100000000d41010000000006101000000000000100000000c1101000000000000000000001081010000000002101000000001610200000000141010000000000002
  | 8, 9 => 0x610100000000000020000000000000000000000a1010000000114101000000000e1010000000109101000000010510100000000121000000000016102000000010510100000000121020000000000002000000010d10100000000c1101000000000a1000000000095101000000000000100000000061020000000041102000000000000200000000061010000000000000000000010910100000000c1101000000000000000000000c8101000000000e1010000000085101000000000610000000000000010000000000002
  | 8, 10 => 0x20000000000002000000010010100000000141010000000000000000000000000100000000151020000000000001000000001510200000000c510000000000c51000000000000002000000000a1000000000000002000000000e102000000000e1010000000041101000000008110100000000411020000000000001000000001210100000000121010000000016101000000000000200000000000020000000006100000000000000100000000000020000000016101000000000e1010000000000002000000000e102
  | 8, 11 => 0x941010000000100101000000010c102000000000a10100000000121010000000000000000000000210100000000161010000000100101000000001510100000000c51000000000000000000000000000200000000141010000000002101000000000000400000000000020000000000001000000010810100000000000010000000016100000000001210100000000c9101000000001610100000000c5101000000000000200000000c510100000000000000000000000000000000000a10200000000000010000000115101
  | 8, 12 => 0x200000001041000000000000000000000000000000000000c1101000000000a101000000001610200000000121000000000000002000000000a10000000000c810100000000000020000000000000000000000e101000000001210200000000851010000000012101000000001610000000001091010000000006100000000000000200000000551010000000000002000000000a10100000000000020000000014101000000000610100000000000020000000000002000000000a10200000000d5101
  | 8, 13 => 0x151020000000016100000000000a101000000000000100000000000010000000000002000000000210100000000c51010000000014101000000000610100000000811010000000002101000000000a101000000000000200000001041000000000000000000000000e10200000000161020000000016101000000000210100000000c5100000000000e1020000000000000000000001610100000000941010000000115101000000000000000000000811010000000006102000000011410100000000000020000000012101
  | 8, 14 => 0x1011010000000000002000000000000200000000c1101000000000000100000001091010000000006101000000000a101000000010c101000000000a10000000000c1101000000000000000000000061010000000000000000000000210100000000000020000000100101000000009410100000000000020000000006100000000010d10100000000c1101000000001210100000000000000000000015101000000000000000000000061010000000016101000000001510200000000c9101000000000a1010000000000000
  | 8, 15 => 0xa101000000010110100000000161010000000000001000000000210100000000000010000000000000000000000210100000000c110100000001141010000000081101000000001610100000000c510000000000121020000000016101000000000000200000000000000000000000000000000000000100000000121020000000016101000000000a1010000000000002000000000e10100000000000020000000000000000000010410000000000c110100000000411010000000016101000000000e1010000000000002
  | 8, 16 => 0xe1000000000006102000000010d10100000000c1101000000000a102000000010010100000000061010000000015100000000000000100000000d41010000000000001000000000a100000000010010100000000c110100000000141010000000000002000000001210200000000c5101000000001410100000000000010000000100101000000000000400000000161010000000000002000000009410100000000161000000000000002000000000e100000000000000000000000c810100000000951010000000014101
  | 8, 17 => 0x54100000000000e10100000000121000000000000000000000000e102000000000000200000000c110100000001051010000000012101000000000e101000000001510200000000411020000000085101000000000a1010000000115101000000000610200000001001010000000006101000000004110100000000151000000000104100000000000a10100000000161010000000000000000000005410000000000000040000000012101000000000e1020000000002101000000000000200000000121010000000000002
  | 8, 18 => 0x1510000000000061000000000012100000000001610100000000000020000000000002000000001210100000001001010000000000001000000000a10100000000151020000000000000000000000e1000000000000002000000000e1010000000000001000000000a10100000000000020000000002101000000000000200000000c1101000000000000200000000121010000000095101000000000000100000000c5101000000001610100000000000020000000000000000000000000200000000021010000000016101
  | 8, 19 => 0x1081010000000014101000000000000200000000000000000000015100000000000000200000000d41010000000000002000000000a102
  | 9, 0 => 0x20000000000002000000000000100000000000010000000000002000000000000100000000000010000000000001000000000000100000000000000000000000002000000000000100000000000010000000000001000000000000100000000000010000000000000000000000000100000000000010000000000001000000000000100000000000000000000000002000000000000100000000000020000000000000000000000000000000000000010000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 4 => checkCutEntry dom_121 roots_121 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 52 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 347 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 347 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1211 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1200 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1211 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200)))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 599 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 599 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282302032765012657098614469291933696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104866__k11_aux

theorem PEqualNP.Outside.V_meta_104866__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032765012657098614469291933696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032765012657098614469291933696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104866__k11_aux.upper, PEqualNP.Outside.V_meta_104866__k11_aux.lower⟩
