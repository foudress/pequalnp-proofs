import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104669__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xeeeecccccccc00000000000000000000eeeecccccccc00000000000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f000fff00000f000f00000000000fff0f000fff00000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfefeccccfcfc00000000000000000000fefeccccfcfc00000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaf000fff00000f000f00000000000fffaf000fff00000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcccfffc0000f000f00000000000fffcfcccfffc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeccccffcc00000000000000000000ffeeccccffcc00000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefcccfffc0000f000f00000000000fffefcccfffc0000f000f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (34, 98), (35, 99), (49, 113), (50, 114), (51, 115), (66, 82), (66, 98), (67, 83), (67, 99), (80, 82), (81, 83), (81, 113), (96, 98), (97, 99), (97, 113), (112, 113), (112, 114)]
def r1sG : List Nat := [18, 19, 34, 35, 49, 50, 51, 66, 66, 67, 67, 80, 81, 81, 96, 97, 97, 112, 112]
def r2sG : List Nat := [82, 83, 98, 99, 113, 114, 115, 82, 98, 83, 99, 82, 83, 113, 98, 99, 113, 113, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89349839479378, 106941757084258]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000f00000000f0000000f0000000f0000000f0000c000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07cc70e601fbcdb2d7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7e57ce75e737fbddb2d7ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (20, 84), (24, 88), (28, 60), (28, 92), (36, 44), (40, 44), (52, 60), (52, 116), (56, 60), (56, 120), (68, 84), (72, 88), (76, 92), (76, 108), (80, 84), (80, 88), (100, 108), (100, 116), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 20, 24, 28, 28, 36, 40, 52, 52, 56, 56, 68, 72, 76, 76, 80, 80, 100, 100, 104, 104, 112, 112]
def r2sG : List Nat := [44, 84, 88, 60, 92, 44, 44, 60, 116, 60, 120, 84, 88, 92, 108, 84, 88, 108, 116, 108, 120, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [61797874291756, 123266439326808, 123266506697812]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x65563edd
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22220000222200002222000022220001111111111111111000000000000000088888888000000008888888800000004400440044004400440044004400440202020202020202020202020202020211110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3a8c5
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
  | 0, 0 => 0x30c3cf7ff800fc0fc061d974334dde18000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3adfcf7ffd16fc8fd36ddbf5775fdf5bd16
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 80, 84)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (20, 84), (21, 85), (24, 88), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (36, 44), (37, 45), (40, 44), (41, 45), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 84), (69, 85), (72, 88), (73, 89), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 88), (81, 85), (81, 89), (81, 113), (97, 113), (100, 108), (100, 116), (101, 109), (101, 117), (104, 108), (104, 120), (105, 109), (105, 121), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 20, 21, 24, 25, 28, 28, 29, 29, 36, 37, 40, 41, 49, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 72, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 97, 100, 100, 101, 101, 104, 104, 105, 105, 112, 112, 112]
def r2sG : List Nat := [44, 45, 84, 85, 88, 89, 60, 92, 61, 93, 44, 45, 44, 45, 113, 60, 116, 61, 117, 60, 120, 61, 121, 84, 85, 88, 89, 92, 108, 93, 109, 84, 88, 85, 89, 113, 113, 108, 116, 109, 117, 108, 120, 109, 121, 113, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62901160793132, 89288567172209, 89185957981268, 89185890610264, 61797354263852, 115883877356588, 58400036706348]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2ccd2598
  | 5, 0 => 0xb581610b5b281999575f3ccb0e3729b908498a0f
  | 6, 0 => 0xce189fc0ab927ca7ab48fb9b73bf584e37fc57c620e0c8c4
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c8c8c800000000c8c8c8c8000000033333333333333330000000000000000cccccccc00000000cccccccc000000033223322332233223322332233223322cc88cc8800000000cc88cc88000000033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33330000333300000000000000000000
  | 0, 1 => 0xcccccccccccccccc00000003333333300000000333333330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00033330000333333333333333333338888888888888888888888888888888b3330000333300003333000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x219c05529b05a52195827165542105
  | 6, 0, 0 => 0x8219c66d58219605219055829b6658219065842166
  | 7, 0, 0 => 0x5821966
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0x19f00067ec00ffffff800000fff0007ffc001f9e7f7e7bfb1f90007e78001e007e7833f301e079878fcfe00f80000000
  | 0, 1 => 0x7fffff000fff8003fffe1f867870301ff07fffffff199e65666b2ae00f807fc3fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7bf8506ffd43ffffffd542bcfff8507ffd43bfbf7f7efffbbfb8507efd439ea57e7abff34be2f9afbfcff55fafd542bc
  | 0, 1 => 0x2abd430007af8002bcb41d065040300aa0502abd43399e65666b2af55fafffc3fc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd9850264963aff1d43bd525e19f38be9
  | 6, 0 => 0xc3e03a50aed23dd25c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x90100901009010090100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (20, 84), (22, 86), (24, 88), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (42, 46), (42, 106), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (66, 98), (68, 84), (70, 86), (70, 102), (72, 88), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 84), (80, 88), (96, 98), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 14, 18, 20, 22, 24, 26, 28, 28, 30, 30, 34, 36, 38, 38, 40, 42, 42, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 66, 68, 70, 70, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 96, 100, 100, 100, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [44, 46, 82, 84, 86, 88, 90, 60, 92, 62, 94, 98, 44, 46, 102, 44, 46, 106, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 98, 84, 86, 102, 88, 90, 106, 92, 108, 94, 110, 82, 84, 88, 98, 102, 108, 116, 106, 108, 120, 114, 116, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [64005489587244, 123481993925714, 85994343902306, 123275062815832, 123482060368980, 123482061035602, 123275129793620, 123481992997976, 46344584066092]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 5
  | 6 => 57
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe000af23d8c02cb5c216299c654aed52142b7c82
  | 6, 0 => 0xf0da0ac0ef1d8f74dae7ab24d6936ff5ce268448c9dcc0d1b6213bcdb08fb199b03bfec1affe837bafdfe764adb1ba19ac59e2bfabe7c392a83a19d8a419e3219fe2d8ea95b1f3728870eb768329b9df817553a18091dd527e25c1557cb03c9e7bbf91bd77c76deb721a0e6b712ef3976c6c48bf6be1709766e4770a60b214fe5f2f28d5576f6dfb5370c27752bfc12f5204903b4d54fdfa4b190a204900c2cb47d0e34d447971ea37c11af0365b9890321fc6b12f2285752cc3c198233de51b20b6c2f51f376cbd10878fbf0be9289f0bd32a630794ed70055a1b15025151a70114de3f
  | 7, 0 => 0xef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a6db6515a2731a4e9eb586be9629d1cc91edaff88ed503768a8e202877c76deb743552236b3ea21163fab46e4d54fdfa4900c2cb45cf79b5407e18383b20f4e134e3af232cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00015554000155555555555555555556828282828282828282828282828282855555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0014141414141414141414141414141416aaa80002aaa8000000000000000000044444444444444440000000000000000
  | 0, 1 => 0x2222222222222222222222222222222355555555555555540000000000000002aaaaaaaaaaaaaaaaaaaaaaa80000000555500005555000055550000555500008888888888888888888888888888888955555554000000000000000000000002aaaaaaaaaaa80002aaaaaaa8000000044444444444444444444000044440000
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00aa00015554000155540001555400015556aaaaaaaaaaaaaaaaaaa80002aaa800055505550555055505550555055505550a000a000a000a000a000a000a000a00155540001555400014140000141400002aaa80002aaa80002aaa80000000000000000000000000005555555555555555
  | 0, 3 => 0xaa00a000aa00a000aa00a000aa00a00151515150000000015151515000000000888888888888888800000000000000055555555555555555500550055005500aa00aa00aa00aa000000000000000001555400015554000111100001111000022222222222222222aaaaaaaaaaaaaaad5005500550055005500550000000000
  | 0, 4 => 0xa0a0a0a000000000a0a0a0a00000000155555555555400000000000000000002a2a22222a2a22222a2a22222a2a222255550000555500005555555555555555aaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000002a222a222a222a222a222a222a222a2250505050505000005050505050500000
  | 0, 5 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155551111555511100000000000000002aaaaaaaaaaa80002aaaaaaaaaaa800055550000000000005555000000000000aa00aa00aa00aa00a000a000a000a00000015554000155540000000000000002aaaaaaa80000000282828280000000055555555505050505555555550505050
  | 0, 6 => 0x55555555555555554444444444444444aaaa8888aaaa8888aaaa8888aaaa888955554141555541415555414155554142aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x90c50405103148054314704051840c501440c20405
  | 6, 0, 0 => 0x10314b68e664430314e630314f1ce610c6052ce64043052d763032c21ce64040c52d661150c52c1610c5132ce61031522ce610314f38161110c52ce640430314f630314738061032c2381634c0c52ca6
  | 6, 0, 1 => 0x30314b1ce61238852ce610c0e114e610314b281665010c0c5610c0e02ce610c7c52ce60040c5040510c0c238061840c52ce63037852ce60c52d61ce610314b381610c0c539d640430314b610c7052db6
  | 6, 0, 2 => 0x10c2c25ce691010314b610314f58e610c16b2ce640c0c52c7610314b3aa61032c258e63031692ce624c0c52ce610c0cf08e6a0c0e72ce64040c52c1610c0c52e6610c0e514e610315638069040c52ce6
  | 6, 0, 3 => 0x10c0c52ee610314b58e610314e0406404303140624314b381610c0cb08e6b6c0c52ce610c0c504060c52c73816
  | 7, 0, 0 => 0x10c0c59cb39c030314b1ce610c50314b39c430314b39b711530314b39c010314b381601010c0c52d84c8c0c52ce710c0c52d639f110c0c52ce734430314b39c430314b5ce710c0c54cb39c43300c52ce710c0ef14b39c010c0c52ce6
  | 7, 0, 1 => 0x40c52d639ad10c0c52ce700430314f39843031742ce710c0c52c739c010c0cb08e640430314b39c430314b38a710c0e214b39c010c0c5380610c0c52ce05e810c0c52ce710cb0314b39c4ccc0c52ce7
  | 8, 0, 0 => 0x10c0c52ce6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3fff80007ff1fc7fffffffff03878e078779bffc0007fff8001c07f078387e3fc7871f878864e03800000000000066d8000000
  | 0, 1 => 0xfff99219891a9ffffff8000000ffffffffff800e038007fc07fc00066de676e56ffc0000000000fff8007fff80000066de640654
  | 0, 2 => 0xe3f80f87c781c1fc7ff803f803ffffffffc07fc1f87fe7fbf7fb0007800000783e038000780798e038007fc00000000007ffffff
  | 0, 3 => 0x78078007e303800067f7800fff9920000000fffffff8387e31c07f00000000e03800664065400066dfffffff1c07f07838000
  | 0, 4 => 0x380000787000fff800000000000066de7f6fdee038007fffffffc3ff07ff87ff00000078007e00007ede676fd70380000787798
  | 0, 5 => 0xffffff878779be03e6d8000000fff8007fffffce000007fc00001c07f000007831fc7ff8000000ffc0000787000ffc78e7ffff9b
  | 0, 6 => 0xffffffe676e56e03e6dfff6ffee3bf8e7fc77ffffc66dffffe561c07fdfe7eff7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab6800057c0dc5492abfa834b978e2f9f79bffc5497fffa839d27f07abb7e3b46871d060864f23ab6d54057c24ce6dc464c54
  | 0, 1 => 0xdb319219891a9ffffffd564d7cffffffffffffff23ab6ffc07fc24ce6de676e56ffc5495564800fffffffffffff24ce6de664e54
  | 0, 2 => 0x62d80f854481c0dc549003f803ffffffffe4ffcdfb7fe7fbf7fb0907802a9b783f23ab6ffc07fcf23ab6ffc07fc0000002a9b283
  | 0, 3 => 0x9927b07a9b7e36fc5496fffa83db31921100128fffffffffffff9d27f05020560f23ab6f74077c24ce6deeffed79d27f07abb7e3
  | 0, 4 => 0x4b85082f9f283ffffffd564d7c66deefeff6fdef23ab6ffdb7ffff3ff6fffb7ff9022b07a807e02dcfedeefffd74b978e2f9f79b
  | 0, 5 => 0xffffffffffffff6feffd564d7cffffffffffffff200007fc02809d27f07abb7e30dc5490024800ffc5497fffa83ffd7cf7ffff9b
  | 0, 6 => 0xfffffff776f7ef6fefffff6ffefbbfbeffdf7ffffcf6dffffed7bdeffdfeffff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 53 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 53 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 53 then wireAt i else 0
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
  | 6 => 14
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbbcd95415f2f28d556539cc52db681ea084994e9
  | 6, 0 => 0xec6af062e0379701d37497c9a2731a4e8eac80a878a8109f74da41bc70fa736359c88df7556cd20e4b8d866228dd5a3c1c041e2e14e06d24
  | 7, 0 => 0xbe7047f660b05f562faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9010090100901009010090100
  | 6, 0 => 0x9010000000000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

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
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 57 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 57 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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

def isoMv_123 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_iso isoMv_123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 83), (20, 84), (21, 85), (22, 86), (23, 87), (24, 88), (25, 89), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (34, 98), (35, 99), (36, 44), (37, 45), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (41, 45), (42, 46), (42, 106), (43, 47), (43, 107), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 82), (66, 98), (67, 83), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 84), (80, 88), (81, 83), (81, 85), (81, 89), (81, 113), (96, 98), (97, 99), (97, 113), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 34, 35, 36, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 80, 81, 81, 81, 81, 96, 97, 97, 100, 100, 100, 101, 101, 101, 104, 104, 104, 105, 105, 105, 112, 112, 112, 112]
def r2sG : List Nat := [44, 45, 46, 47, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 98, 99, 44, 45, 46, 102, 47, 103, 44, 45, 46, 106, 47, 107, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 82, 98, 83, 99, 84, 85, 86, 102, 87, 103, 88, 89, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 84, 88, 83, 85, 89, 113, 98, 99, 113, 102, 108, 116, 103, 109, 117, 106, 108, 120, 107, 109, 121, 113, 114, 116, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [89367085470802, 65108773983276, 89495565390449, 87098167274594, 63901889811756, 89513113431128, 111391343202914, 89496000932948, 89495564463217, 123482010768722, 115686828954668, 60607649896492, 89401446195795, 123382520753268, 115883877356588, 89349905863762, 123399633513592, 64004967453996, 89401511652437, 65109295913004, 47447868266540]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 5
  | 6 => 107
  | 7 => 741
  | 8 => 429
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd9ba450181f93861558eb0394536ce153954d5de
  | 6, 0 => 0x6c5a31e869eb2818692586a968197aee66790604638b1476622bb4b85f0090775d438e72594311d45837f6c9543927a552156d804e44d7494d8cac274c71d1634be0c3984b9ab39a47321a0b466e3078426a073f41ec0e6c3f18c1643ceb1f663be758163b7b4a5c3a8c384139ee0f3937e1ea7f3701c371352bac0633cb847d33288aab3148fe662fe645152e1dcdd62c23e23c242e5c0721a5a8831e9148991b2988081a5dbf641a52723217f6bf5a17440a6c16bee7c615d683c11407c3a3115db22c1065c99410108a040ea0e1800df1aa980ccc32980bbbec0009f48b8a09f2270008a5c5de089d296508368c43049de71001c6b55201b1e6520134d5d8
  | 6, 1 => 0xfee53323fc2f10bef6bd15bcf5d78a13eed31d13ecf8ef00df4548b4d8a206fed0a5f6add0766c7acd8550f9cd16e3bfcbd1ca3bcbc2bbb5cba621b5c8ce934fc5b86fc9c5955ac4c05cd09abfdf6be3bc8729cebbb0a5a5b9ed4653b96108cfae62936eaa2698bba76f075ca39d44299db5efcb9d684e6d8f5f27788cf978fa8cdb9e198771bc538732e83885babd7b808a35037f7876007cd850b17b44dffb750e85da71a00c017009635a
  | 7, 0 => 0xb66c6c60b37ca880b31ff410b2989630b0786ce0ad222a80a8682730a7485a10a5460ed0a35e04f0a16031a0a15f3e70a03363809ecdd2d09e8b8d709e815d909dd284109928d3a098f4acd093deaba089a90f10891d3ec087b508f084e437e0820541807b3f6a50752c6750728576d06eb86ba06da9beb06cb4f9006a58873067fba6506702c4b061c45b505d5497305b0d54a0573648d05356f3f052e909a049cc46f047e33be044817e303f8ce1903d1490503ac647f036ac18802c3a51a02c0323a02a9928001db182601d9bbc601cb17110151c799012c01f600e3454100bd337000b2724200a61875008fd607008284670066f19e001c958600086ca6
  | 7, 1 => 0x1c2ddfdb1bf5e1041bd8fca61b7292f51ac96d751a8af6b41a42a17d19c3355719a027c1195cd32618d90b411885cd541881bb0a1815c0da17f82e6017f3691517e67a6017e63dee17dcf0d8179f56e0175f864b175e0d3116aed34e16672ff0163d2d1715e1007b15c96317158ea45c157da31b15622a0e14eff6b114ba80641441992f143cdd4213fdc17713870ab213675ed8130d36ff12bb50e51295148f11bc458511949130119315e1115b71501153214a1129b4bb10c2f50510a1038e1092fa6510820ec20fd843e30f4dab8f0f34d85c0f050e7a0e9bf3170e6fa2b50e150fb00dba13390d8014360d2627730d1c85c60c5044100ba10a2d0ba052fb
  | 7, 2 => 0x296ceded29018c1128e7344628ccdb7c28c747de28b5ac2028b48a2f289969d028115a822773b8db274327e3272ca486272a95882718bc6426ee0abc26668a4326653d7e265d7657263428a32604191425fe02b425de164a251ff9a024fefc2624a7126b249ed592246cacb823e7ab3f23daaaca231f235d231d34e3231151c2222e29c821b89a8621af3d4421aef5ac2174f911210621ad20cd21e820ae554020917237204a2fe5203b44382022f7f52014f6c6200418631ffdbfd21fe61bc21fdd55ed1fc8aafc1fb278471f65a81c1f5c86281f33d85e1ea56c551e40eba91e22fe391e1458bc1db97ebd1d8ba0af1c71e4881c60ea6b1c3f3a7e1c355ec2
  | 7, 3 => 0x3a67699539f0b0df393dcc74390150a338d819b0386169bc38460891377e35a036c2c61036823e5536630e693642a91836156009360c2dc6356865c8350338fa345fed0e33f4f10c33a14aa83382ae1f3315346132bf0662328181fc328060c9325fc72432385ea93226858531932a86318250eb31292e7f312906ef311da77830ea050630c187483084f21b300cc5472ffe65202ff0dabd2fa77c282f996bda2f5530392f3605002f3496002edfd7012ea2529b2dfeff862da28bf22d4018832ce0e2382cc663a72c8fca552c6000622bd80c312bc090202bb31bf82b57f9062b2ee6b12ae907422adb17f52a838c252a6230c02a5c92ff29e3487529e0b7ed
  | 7, 4 => 0x4b1f58a54a77870c49dd75b7498c6bec494dc8ea49372780491384b748a0f85a4884a17c48697c6e48471d164842a79c47fe183d47ea7494476700174734e518464e6ea4463fb21946250cd245b5c21a4598f8e74575c7ca45553f88454df6fc44c5664a448f6a41442856a043da3c2743a169a2436494dc434e2aa442e5da05428bfec142749ce741dca50e41ba6c90416399614157f2a1414eaa50412ec884412de94d40d2088b3fc23a413f66c3a93ea2494b3e9e3d9f3e956d863e7ea2cb3e2281c93dbcd7213d8a0a303d6d90453d4c1ae43d3953f53d2f48c03d1eba793cf23fa03cabcc2d3c763adf3c5936f63bc83d4c3bc6ce883b614e5e3af7f12a
  | 7, 5 => 0x64271bc163d7187c630a18df62f2ad8e61e7721761c4729c61b207b2612176f4602730d05fe1b2e85fc575fd5fa1511e5f24d4995efdb0f25e7af0d55e7a70745e5e39bd5e240f755e0842b65c6f06355beaa7ec5b2f385c5b1e81915a0cd13059cc6a3c59cac03a598fc8a5596704bc593190ac591952a05843081a5833e86857ef206b57e3f66c56cf2e8f56b5173b56996fef55eca327556ef3b354ff352254d16d1a5497707f5402e19b53da855c534878a1533f520a529265b750447e7d5025c54b50216f3b4f9b58fd4f7c39ac4ec40e8a4e61900b4e4bff764e04f6154cd215fd4ca12d4d4ca055284c83a5fa4c79eec84bec6c984bd606374b5bdbda
  | 7, 6 => 0x81a811558142ead881123de180b062337f19fcc57eb5b3787e7679057ddf644f7dbea5f77d870b357d7f39fa7bf4613e7b35e3317b205a2c7a219d0b79405c137923b56e788830f1776d562d76f25705763c333675336791751f57d874c34c0c743ee0ce737288607318b350730c334172d76e64727c2282721a85c3720bcf6a71f0a601708c04e0703e3a6a703d20ac6ff9f4c36f0d31046e93a4626e57fb536e379d406cf638bd6cf2899a6cec92016ce793366cb71cf26c218b996ba157646b34f9f16b12ba756a5ce90c69bbe9266931d8966929db1068b2210767b0686767506bad66e9484066e2dce0659cd13d6548fcf364e9940364e4a61b6482279c
  | 7, 7 => 0x9a9c48d39a552cae9a383f6a983c5c47981c1dba9709c67596ffd3bf95aa988194d02aed937bc7e49345921992e1d69b91d10b0191b509e091abe7fd91945fd99146956391109a7f90fb7e4b90faa97290f0952e909689db90611f768fd08eb88ebddac68ebb329b8e999fa78e51afca8dc931fe8d32f1478d2739828cb75a7a8bbe78ee8b5a6e378a99bfb089fc15418997c97e898c180c8959ec9e88dc4f8288a91eb6888803d688856b3a8879d7fe880cee86879f7bf186f21fde8687d54985c8c0fd84b54a5f84a63bd9848f9194847892e4840328a08395fa12833ce7a083337b9382efcd1082649a208255a15a81ff735b81ce560881c1eef581b21373
  | 7, 8 => 0xb3dd09e5b35a91ceb3370593b287db5cb1ea7882b1da3ee7b1227ec1b0b64245b0ad722cafa095e0af39fd97ae3e1debae34a141ae322b3facdaee41acc2a15dac65e7a8ac5bd2c7ac05a4c8ab5dfb1eaafffa6caaa37902aa9420a4aa6fcce5a9b0b1b9a9998792a959d997a8c8c70fa8c7374ba82e5aaba736751fa681b707a65c24f5a638dc61a5f12649a5ed39f8a44f2b4aa302407da2feb719a2d7f20ba2349ef6a209c314a14e09a6a0f7dba7a0ba57419ff4d8319fa7d0499f8d98769f73db939f3b1ca49eed522e9e9a6f8f9e5a14da9e4b06549e1e2fe69e176ecb9d12b76f9cea299f9ca0039b9c1b8ba89c1724929bd8e9f99b7673659b56ddee
  | 7, 9 => 0xcd368637cd092c9eccfa1e18cc669e25cb214f4fca05f5b2c98542edc945605bc8ed17fec8c84686c863d337c825cba5c7d6f5bac7929ddcc6ccbd27c6127289c5834ce7c55a2346c537b917c53386e3c5330afec4a27a40c42598aac403ad38c3487105c3246cf4c2b50eb4c25696b2c1f5c619c1894602c17e92afc167068bc1322c55c0f8377fc0c99b53c047c27ebf127549be844f39bdbe8c31bd816734bd4bc386bd492427bce80808bc8cd5b6bc7cbc86bbe2090bbbc40b66bbbb3b4dbbb2d512b9f8178bb951b987b9113bbdb908a40ab8ec665fb8c509b1b84bc6d0b7c8b347b76678ceb6c80653b5c9bb84b56f331db51290e2b50de9bfb500b7be
  | 7, 10 => 0xee0f2c2aedf84031edb4ffc6ed4a3ecaecc37b31ecb0f16ceca30d89ec581153ec0c0acfeba6de57eb5bf8a1eb477ce2ea61ecd6ea4dbb54e9d2a346e8b96856e7ce666ee690109fe668c321e63a5bb8e5d3c32de592816be31ab5a9e2fbba84e2a5312be02fe6a6e0268d43dfc005fcdf358e02de50faa1de096a95dc68b887dc198727dbb81640db2e107ddb2290d7d9ec8cf9d8b3a6c1d8444f58d72631afd624b7ebd545c405d52c3a82d5221d85d3cffe8dd39c51fed31ed56bd2866056d2514c02d240b5b8d202a09cd1b04c1cd1adceddd16d7dc2d140a754d0d19668d0aad1dcd020475cd008803ecf64d7cccebead1bceb75b5dce4e4622ce3ec4ab
  | 7, 11 => 0xfed7e13afd9c6aa0fd667321fcd3c5d1fc792c06fc6db308fc67ec09fc5978d2f92d13fef8dae737f880d5c3f7f624edf7f4781ff7c7322ff7c4f1aef7ae3510f76ec7a4f7481018f6be407ff47c8197f46e1d1ff3e29ea7f3ca1819f3667e36f2ec0243f2c866d9f234ecb7f1a6c6a7f0b3f493f087580bf00a7f76efd50b66ef55f99ceefe3d26eee42dfdeed31d13ee5d5774
  | 8, 0 => 0x263c19f42603f20d25050bbd24b7414724582c84242898c8211ed87820d53b2f20d44a152073dbac1fdcceb81ee09f861ebe6d631df557b81d6cc1251cf51ab41bcad3701a69146e19cec221191da05119056fde17beeb92179e9253168f19c1166078f415ecdf7b15c9f8f414e4c638143b447a13f2b34813e03d4013d5d67113525e1412f6841612afea601297dbf812034bf41134d98b10cf47f7100673930f5b4b4d0e5087eb0c6a0e1c0c5d09e50b8bc3500b66c6c60b0609310a7c280e0a1fa6d609de22d109c00ece09362f25092d7b59090539cd072f7f9a06e1b5240681adb4040b5797039fa6b5030285c302c61e3b02073845019e540101203cb5
  | 8, 1 => 0x431145a4429afbc4428f55044210a9cf41dca50e416b83fa41579f7d4129e34b411db98440c24e1740bb73743fb6052e3f3c68383ea9d6383e8e344a3e70b6583db6d5af3cff9faf3b6409d33ab9038339fd135939a231d3394fb8b438fa1ff638b59803379bce513758d8c136703f89362d840b360b263135fd664934fd8f9434f2412834ee810e3415ef493380ffa7331bd8e232c6f131326090e231fa58a8316461b030f8a7682ecb0af82ecb07db2e8161812e5ad0f42de250752d9c2f0a2d5db3a82c54b4db2c07c3d52b6276682b61d0852b1fd4852a68cb132a23fcd82a134ad929f9383f29cf964b28e43b1e28d33cda28c93b4a28501ec7279ef905
  | 8, 2 => 0x61437d3a612176f460de9ed75ffebdc45fe8db155f42f66a5ed814615ec0a0d45e7a70745e46c38d5e10b92b5df314645d7a22bc5d220a4f5cf92bd15cd9d4965ccd19515be9bf4c5bd7019d5bbbe13e5b104e755b03cc9f5aec5f875abc8ed05a659f515a4f1bf45a3189ca58afec9556cab36256bc14ea555817c954faa4b65497707f536d36bc5320374052f4ce4052564fcc5214412e51e8ca4851b693ab4f8361d94f67b15a4ef8d9b44d5b0f1f4c976bcf4bc1e32f4ba432784b8cf7014b7de2204a80849f49d14abc48c49ed04884a17c4881287348262bfc479eb2bf4747e7a84729fcca46b54ddb4553225e454ab35b451c491b44a1f912449bf73f
  | 8, 3 => 0x7faddb687f4e6f717e66cd0b7e439ce07e29b6107caee35a7bf5a68f7be224367b6994847b4f81ea7adff66a7a915ed17a8977857a4a86af79fcbc397947844078bbf1df78684b4e7824a81777b1e1af7761408c7656ba3b75d9148e73effae773d6544573c806ee739aba4d71d18b37712eded371246430709007b37014b70e700d6a296e9f6f316e6019a66ddf391b6dc9ac696d7021b16d58edfc6c9dac1a6c7230226c53776b6bc50eb06ba5f3e66ba28d866af34b8969f477736990f250698745fb68cac9576810f87c66c3c2166633c4bb66337e2b65cf86ba65a3f96a655ad6176548fcf3632f3cb562af06496256236e623d59bb61c4ca0961aab76f
  | 8, 4 => 0xa3a5a005a2dc573ea2856c09a22ad984a1227608a09966279fdffdca9ec3ced29e57715f9d7dd3be9d74f3089d4e86f59c702a6a9c5450049b2729919abe4f199a1ae87b99563c299953801d9856c76d980b978697c1956c9749932f973ed5bb971d1063971b78fa948b2054943c37c093ef512a936e5d7d9292db56924c0e44913ca0a890bb5efa8ff294fe8fd5b8278fb8059a8f0d1f5a8e51afca8cf9d90f8cf5db518ca08ee28bf9ac1f8b1197d98a59084f8a31c0758a2c30a989bf663988d6de54882cc92987229b29869920c384c7ef0684554d61843c13038379858d8366f5eb8335bccb82912c5381a0fddb81825f16814eb24380761e00805cdfa1
  | 8, 5 => 0xd3c2bc15d395ba5ad2e7ae7fd1bae1c4d1866965d157a9bfd134612bcee4c0d7cdfdc547cd6a2309cd1adb1fcc498e70cb9ed109caa8a944ca6f605dca247a61c8ca003fc8056c20c749d4ecc705df31c6baaf4ac4c3a943c29e68eec25b793ec22f99e2c2054b3fc1c7c6d9c0ded9e4c0b1d38bc01f313fbdbc371ebcfa3e40bcb08eaabca76cc7b9b6b765b8a6039ab816bc4ab7f3667ab6b9fdb8b6b87180b655f301b55cf615b4e46663b4ca53c9b3a73663b38388a0b36f1e86b3294770b2aee19fb270e6dfb1e4d48fb1835a13ad512624ac857047aba72f48aaab0016aa913bfaaa8f5ebaa9fe99aea9167427a81a4110a6132c8fa5131d6fa3bc95ad
  | 8, 6 => 0xfcfd74c7fc1715cdfbd7cab9fb8c9ad2faea3f8cfab5154afa3b72c5f855826cf8213c27f7c4f1aef4e5aef1f2b86089f28e22a6f19e7e90f07ed1b1f06e3af4f00a7f76eeddb2bbee43f5cfeb96dffce6c9add1e6b6c017e5439b84e4fa4eb6e3e7eb29dffc3c88df7e4a35df632782df281c36deea97d0ded08536dd999779dd924453dd836026dd2676c2dcdb46dbdba8f6f6d980a4dad909a4cbd8bf007fd7575791d64c5e49d4f48d21d4555e61d3dcceaf
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47dec9a6b6ddcd7784cd3d5fe9c56e85b2c2f82f95b398956eaa83b7faa4f402a5904481bd7be7163e4328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a1419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfcccfcccfcccfcccf000f000f000f000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff000000000000000000000000ffff0000ffffffffffffffffffffaaaaffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccffffffffffff00000000000000000000ffcc0000ffcc0000ffcc0000ffcc0000ffffccccffffcccc0000000000000000ffccfcccffccfcccf000f000f000f000fcfcfcccfcfcfcccf0f0f000f0f0f000ffffffff00000000ffffffff00000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 2 => 0xffffffffffffffff0000000000000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 3 => 0xf0f0f000f0f0f000f000f000f000f000fafafafafafafafafafafafafafafafa00000000ffffffff00000000fffffffffafafafa00000000fafafafa00000000cccccccccccc0000cccccccccccc0000ffff0000ffff0000ffff0000ffff0000fefefefe00000000fefefefe000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 4 => 0xffccccccffccccccff000000ff000000fefeccccccccccccfefeccccccccccccfffffffff0f00000ffffffff000000000000ffff0000ffff0000ffff0000ffff0000000000000000ffffffffffffffffffeeffee00000000ffeeffee00000000fffefffefffefffe0000000000000000aaaaffffaaaaffff0000000000000000
  | 0, 5 => 0xff00ff00ff00ff00ff00ff00ff00ffffffccccffff00000000000000000000fffffffff0f0f0f00000000000000000ff00ff0000ff00ffff00ff0000ff00fffffefffe00000000fffefffe00000000ffffffff00000000f000f00000000000ffccfcccffccfcccff00f000ff00f000ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 6 => 0xeeeeeeeeeeeeeeee0000000000000000aaaaffffaaaaffffaaaaffffaaaaffffffffffff00000000f0f0f0f00000000005050505050505050505050505050505eeeeeeeeeeeeeeeeeeee0000eeee0000ccccccccccccccccc0c00000c0c00000fefefefefefefefe0000000000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 0, 7 => 0xfeeefeee00000000feeefeee00000000ff00ff00ff000000ff00ff0000000000f0f0f000f0f0f000f0f0f000f0f0f000cccccccccccccccccccc0000cccc0000ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 8 => 0xaaaaffffaaaaffffffffffffffffffff00000000ffffffffffffffff00000000cccccccccccc0000cccc0000cccc0000fffe0000fffe0000fffe0000fffe0000f000f000f000f000f000f000f000f000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafff0f0f0fff0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc00000000cccccccc
  | 0, 9 => 0xfafafafafafafafa00000000000000000000ffffffff00000000ffffffff0000ffeeffee00000000ff00ff0000000000ffaaffff00000000ffaaffff00000000f0f0f0f0f0f00000f0f0f0f0f0f00000ffaaffaa00000000ffaaffaa00000000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000
  | 0, 10 => 0xffaaffaaffaaffaaffaaffaaffaaffaafcccfcccfcccfccc0000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffffffafffafffafffa0000000000000000ccccccccccccccccfffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaccccccccccccccccc000c000c000c000
  | 0, 11 => 0x110011ffffffff00110011ffffffffffeeffeeff00ff00ffeeffeeff00ff00ff00ff0000000000ff00ff0000000000ffffff00ffffff00ff00ff00ff00ff00ff000000ff0000000000000000000000ff00ff00ff00ff0000ff00ff00ff00ffaaaaaaaaaaaaaaaaffffffffffffffffffccccccffcccccc0000000000000000
  | 0, 12 => 0xfafaaaaafafaaaaafafaaaaafafaaaaafafa0000fafa00000000000000000000ff00ff00ff00ff00f000f000f000f000aaaaaaaaffffffffaaaaaaaafffffffffcccfcccfcccfcccfcccfcccfcccfcccfffafffafffafffafffafffafffafffaffffffffffff0000ffffffff00000000ffff0000000000000000000000000000
  | 0, 13 => 0xfefefefefefefefeeeeeeeeeeeeeeeeeeeeeeeee00000000eeeeeeee00000000aaaaffff00000000aaaaffff00000000faaafaaafaaafaaafaaafaaafaaafaaa0000ffff0000ffffffff0000ffff0000ffffffff0000000000000000ffffffffcccccccccccccccccccc000000000000cccccccccccc00000000000000000000
  | 0, 14 => 0xfafafffffafafffffafafffffafaffffffff0000ffff0000ff000000ff000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefcfcccccfcfcccccfcfcccccfcfcccccfffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333ffffffffffffffffffffffff00000000ffffffff00000000fafafafa00000000
  | 0, 15 => 0xfafafafac8c8c8c8fafafafac8c8c8c800ee00ee00ee00ee00ee00ee00ee00eeaaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa0000000000000000ffffeeeeffffeeee000000000000000033333333333333330000000000000000fffffffffafafafafffffffffafafafacccccccccccccccccccccccc00000000
  | 1, 0 => 0x33333333333300003333333333330000ffeeffeeffeeffeeff00ff00ff00ff00aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffff00ff00ff00ff00ffffffffffff0000ffffffffffff0000000000000000fffffffffffffffffffffffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000
  | 1, 1 => 0xffff0000ffff0000000000000000ccccccccccccccccccccccccfffffffffcfcccccfcfccccc0000000000000000ffaaffaaffaaffaacc88cc88cc88cc88f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffff0000ffffffffffffffffccccccccccccccccffffffffccccccccaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 2 => 0xffeeff00ffeeff00ffeeff00ffeeff00ffffffffffffffff000000000000fffffefeeeeefefeeeeefefeeeeefefeeeeeffeeffeeccccccccffeeffeeccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafafafafafafafafafa00000000fafafafaaaaaaaaafafafafaaaaaaaaaffaaffaaffaaffaa0000000000000000
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafafaaaaafafaaaaa000000000000000000550055005500550055005500550055ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffff0000ffff0000ffffffffffff0000fefeccccfefeccccfefeccccfefecccc
  | 1, 4 => 0x5050505050505050000000000000000ffff0000ffff000000000000ffff000001010101010101010101010101010101ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000ffffffffffffffff0000ffff0000ffff
  | 1, 5 => 0xfffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000000000000505050505050505ffffffffffffffffffeeffeeffeeffeeffeeffeeffeeffeeccccccccccccccccc0c0c0c0c0c0c0c0fffffffffffff0f00000000000000000fefefefeeeeeeeeefefefefeeeeeeeee
  | 1, 6 => 0xf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0cccccccccccccccccc00cc00cc00cc00ffaaffaaffffffffffaaffaaffffffff0000333300003333ffffffffffffffffffffffffffffffffffff0000ffff0000ffffffff00000000ffffff000000000005050505ffffffff05050505ffffffff
  | 1, 7 => 0xffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffffff00f000ff00f000ff00f000ff00f000aaaaaaaaaaaaaaaaffffffffaaaaaaaa03330333033303330333033303330333fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000eeee0000eeee0000eeee0000eeee0000
  | 1, 8 => 0xaaaaaaaa00000000ffffffff00000000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff00000000050005000500050005000500050005ffff0000ffff0000ff00000000000000aaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 9 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030fafafafafafafafafffffffffffffffffaaafaaafaaafaaa0000000000000000ffff0000ffff0000fafa0000fafa000005050505555555550505050555555555ffffffffff00ff000000000000000000
  | 1, 10 => 0x550055005500555555555555555555ccccccccccccccccfcfcfcfcfcfcfcfc00333333003333330033333300333333ccddccddccddccddccddccddccddccddaaaaffffffffffffaaaaffffffffffffffff0000ffff0000eeee0000eeee0000feeefeeefeeefeeefeeefeeefeeefeeefafa0000fafa0000aaaa0000aaaa0000
  | 1, 11 => 0xff00ff00ff00ffffff00ff00ff00ffffeeeeeeeeeeeeeeeeffffffffffffffff0f0f0f0f0f0f00000f0f0f0f0f0f0000ffccffccffccffccffccffccffccffccfefefefefefefefefefefefefefefefe00ff00f000ff00f000ff00f000ff00f0ffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff
  | 1, 12 => 0xffff000000000000ffff00000000fefefefef0f0f0f0fefefefef0f0f0f0ffffffffff00ff00ffffffffff00ff00ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaffcccccccccccc0000cccccccc00000000fafafafafafafafafafa0000fafa0000
  | 1, 13 => 0xfcfcfcfc00000000fcfcfcfc000000000000ffff0000ffff3333ffff3333ffff00555555005555550055555500555555ffff0000ffff0000ffff0000f0f0000011111111111111111111111111111111ffff0000ffff0000fcfc0000fcfc0000ffeeffeeffeeffeeaaaaaaaaaaaaaaaaffffffff0000ffffffffffff0000ffff
  | 1, 14 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaaffff0000ffff0000ffffff00ffffff00fafafafafafafafafa00fa00fa00fa00aaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 15 => 0xffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffccccccccccccccccccffccffccffccffffff0000ffff0000cccc0000cccc0000ffffccccffffccccffffccccffffccccffffffff00000000ffccffcc00000000ffccccccffcccccccccccccccccccccc
  | 2, 0 => 0x333333333333333333330000333300000000000000000000ffffccccffffcccc05050000050500000505000005050000ffffff00ffffff00000000000000000000000f0f00000f0f00000f0f00000f0fffaaffaa0000000000000000000000000f0f0f0f0f0f0f0f0f000f000f000f0011111111111111110000000000000000
  | 2, 1 => 0xffff0000ffff0000f0000000f0000000ccccccccccccccccc8c8c8c8c8c8c8c8ccccccccfcfcfcfcccccccccfcfcfcfcfffafffa00000000fffafffa00000000ffee0000ffee0000ffee0000ffee0000ffffffffffffffffff00ff0000000000ffccccccffccccccffccccccffccccccfffafffaff00ff00fffafffaff00ff00
  | 2, 2 => 0xffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f00000f0f000000000000000000000ffffffff00000000ffff00000000000000000000ffffffff0f0f0f0fffffffffffffffccffffffcc00000000000000000000000000000000ffff0000ffff0000ff00ff00fff0fff0ff00ff00fff0fff0
  | 2, 3 => 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff0000000005050505000000000505050500000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333aaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 4 => 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffffffffff0000ffff0000ffff0000ffffffffffffffff00000000ffffffffaaaa0000ffff0000aaaa0000ffff0000fffefffefffefffefffefffefffefffeaaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff000055ffff0055ffff0055ffff0055ffff
  | 2, 5 => 0xfffffffffffffffff000f000f000f000ffffffffffffffffffaaffaaffaaffaafffcfffcfffcfffcfffcfffcfffcfffcffeeffeeffeeffeeccccccccccccccccfffaff00fffaff00fffaff00fffaff0000000000ffffffff0000000000000000eeeeffffeeeeffffeeeeffffeeeeffffaaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 2, 6 => 0xfafafafafa00fa00fafafafafa00fa00cccccccccccccccc0000cccc0000ccccffaa0000aaaa0000ffaa0000aaaa0000ffffffffcccccccc0000000000000000ffffffff00000000ffffffff00ff00ff11110000111100001111000011110000fffafffafffafffaf0f0f0f0f0f0f0f0ffffccccccccccccffffcccccccccccc
  | 2, 7 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffa0000fffa0000fffa0000fffa0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000eeeeeeeeffffffffeeeeeeeeffffffff
  | 2, 8 => 0xeeee0000eeee00000000000000000000fafac8c8fafac8c8fafac8c8fafac8c8ccccccccccccffffccccccccccccfffffafaaaaa00000000fafaaaaa00000000ff05ff05ff05ff05ff05ff05ff05ff0511111111000000001111111100000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 2, 9 => 0xfafa000000000000fafa0000000000000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffff0000ffff0000ffff00ffffff00fffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000
  | 2, 10 => 0xfaaafaaa00000000faaafaaa000000000000000000000000ffffffffffff0000ffffffffffffffff0000333300003333faaa0000faaa0000faaa0000faaa0000ffffcccc00000000ffffcccc000000000000ffff0000ffff0000cccc0000ccccffffffffffffcccc00000000000000000000ffff0000ffff0000ffff00000000
  | 2, 11 => 0xfffff0f0fffff0f0fffff0f0fffff0f000ff00ff0000000000ff00ff00000000ffffffffccccccccffffffffcccccccc00003333000033330000333300003333ccccccccffffffffccccccccffffffffffffffff00000000ffffffffffffffffaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff
  | 2, 12 => 0xffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccffaaffaaffaaffaaaaaaaaaaaaaaaaaaffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffcc
  | 2, 13 => 0xffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff000000000000000000000f0f0f0f0f0f0f0f00000000333333330000000033333333
  | 2, 14 => 0xff000000ff000000ff000000ff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc0303030303030303030303030303030300000000000000003333333333333333ffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccffff
  | 2, 15 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000ffffffaaffffffaaffffffaaffffffaaffffffff00000000cccccccc000000000f0f00000f0f00000f0f00000f0f0000ffffffffffffffffccccccccccccccccffffffffff00ff00ffffffff000000000f0f0f0f0f0f0f0f0000000000000000
  | 3, 0 => 0xffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fffffffff000f000fffffffff000f000fffff0f000000000fffff0f000000000fffffffffffffffffafafafafafafafaffffffffffffffffffffccccffffccccff00ff00ffffffffff00ff00ffffffff
  | 3, 1 => 0xffffffffffffffffffffffffccccccccffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffffffffeeeeeeeeffffffffeeeeeeeefffffff0fffffff0fffffff0fffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x90082c0c05504808140602a824100703015406020081400a040180802005
  | 6, 0, 0 => 0x2450020081400c00048084e0103015800090d0084c010bb0004a02008180a006000083201078902ec001186844020083d800090d008020f10b0000809010041e20600024041f0301400c0001078021d028018001a01070021b0bb00034020c83c301760005804150301400c000a04c020f0304980011080041e06073000120d010040c0c6
  | 6, 0, 1 => 0x2404011b01400c00010046a060280180004048083c010030001202008d00a0060002404011983c0ac000480802320301580009010041e0518b0001202008c00a006000040c2f0e81400c0004808020f030b9800020a83c0c2d02b000342c0083c0c1760006856020083c2ec0001004540f0301580009010041e05103000121a148040c176
  | 6, 0, 2 => 0x684402078602ec000490804010280180009011040c0500300006020083c2e056000101201030bc00c00010040c1d200158001a010fc020f0bb000123e008180a00600024043d0301400c0011008020f0b8158000401808020f0bb00012020f00478056000086a3b0781874c0004808020f030e580009010e00c050030001202078600a376
  | 6, 0, 3 => 0x68044d0083c2ec001f0041e06090158004704808020500300098020083c4817600024044b0301400c000d128040107839800021c03c0c1202b0009201078180a4860011c08090100400c0023068040107819800020083c3a051bb0001202009140c0560002488020083c2ec0004808380102801800090410c0c0500300012011e0185e056
  | 6, 0, 4 => 0x24040103014b0c000495c022f0280180009010040c052b3000121e008bc0a006000240455078182ec002a008020f0305d800090d0080253003000a4090d008023760002404012881400c000486810070305d8000404808020f1bb0001202009400c056000083801078480ac000480802062001580009010040a4f0030000401078189c176
  | 6, 0, 5 => 0x2404010299800c0004804ca060280180002009903a0500300034021f98c0217600024c4020081400c000100478060e81580061010040c6000300034020083cbe17600068bc5d0083c2ec000497002062d80180004010040c1d003000344c010041e17600024340107818b4c000186804010785d8005904808020500302434082183c0c0e7
  | 6, 0, 6 => 0x480802640280180009011b0020500300012060c0bc0a00600024d6020083c0cc00020240401030018000404808023c03300034020083c0c6a6000240401348180ac00048080206029a1800090119c020500300012020081c0c056
  | 7, 0, 0 => 0x243475078605e1770486810020083c0c0e8000680265078183a1770002434013c0185e1770002404770083c48177000240476009d41e177000240474008184817700024340239818e43a7001c428020083c0c12700068041e380041e1770008c121a010041e347000243402009bc1e1770002404013703c481770002404010301474007000240401079902e0570002434020083cda177
  | 7, 0, 1 => 0x6804670083c3a17700024340821818e41770002434023f8041e177000580415078182e0570008c121a010041e367000243401078bcfc1770008c121a3e808020f70002434020083c2e7c7000243402009d41e7b700024344201004e4177000243402030602e7a70014846090d008027570008c3402008d41e067000680449008182e007001e434020e0041e17700024040107818480e7
  | 7, 0, 2 => 0x83c01078742e0570014846090d0080c187000243402008190e177000243486010041e1770002434020083d0a1770002508010781848487000240275078bc481770020c34020e0041e1770008c1202009d41e0570008c121a010e01e06700024043b07818301770002434020e004e417700024047607818301770006894020083c3a17700208121a010041e067000250202400041e177
  | 7, 0, 3 => 0x240401078182e8f700024340200a380c177000080215078182405700024041f078182e05700024341c0083c5e177000243402008182e8d70002434020083d18177000243402459d41e177002284609010040c007000240406390604817700224121a010040c1770002420010781848177000240401030902e7a7000243401078bc2e37700068040107a203a17700024ae020786048177
  | 7, 0, 4 => 0x148b22304868040170002434020799030177000940401078182e057001484609010040c2470002434020f0602e0070002434024a9d002177000243494010041e1770008c121a010f41e067000241e060c0bc481770008c12020781830057000243493010042e00700024ae020085c0a007000243402490041e1770002404011b0902e007000243402488042e007000243402078602e907
  | 7, 0, 5 => 0x2404010d8182e057000243402009c93817700024340240004e417700024046c0083c4817700025369a009d41e1770008d3209010041e0670020c1202008180a0070002450020083c2e0570002434024c0041e177000243484010041e907000243497010041e177000240401078902e9070002402061785c0a0070002434020083c0c967001c434021c03c0c1270005834020a9d41e177
  | 7, 0, 6 => 0x28434020083c0c17700024340200819400070002434800083c5e1770008c121a01004f0067001c434020f0041e12700008020f1b0903a1770006804910083c3a177000243402008181c0070002404010799048177000243402078193e17700024048b078184817700024040107a78481770002434020083c2e9d70022846020083c0c1d700024041e008902e007001644609010041e057
  | 7, 0, 7 => 0x2434023983c0cad70005804150781848177002b0121a010041e1770002556020083c2e057000240401550182e0570002434020083c0ca9700068041e078603a177000243402540041e1770002434020083c2ea77000240401078194c1770002434020083d4a1770008c121a011d41e187000080206390742e0570002548020083c0c057000243402518041e1770002434a20083c0c177
  | 7, 0, 8 => 0x680474008183a177000240401078c02e0570008c121a010041e3770486804012183c0c0e800024340225818e41770006804013703c3a1770002434020f0040a0070008c1202009d41e2470008c121a21008020f70002434020083d60177000243410008182e007000243457010602e007002bce21a010041e067000041e06178742e0570006804ae1a83c0c1770002434840081890007
  | 7, 0, 9 => 0x2434020f0056a1770002434060c0bc2e0070020c22020083c0c0e70006968020083c3a177000680401078183a0e7002cc121a010041e0670008c121a01070020f7001c43402009e00c1270002564020f0041e057000240476008182e0070022812020f0041e17700024340207818300c70008c121a0410c1e067002c434020083c0c177000083c01078903a1770002434024a8041e177
  | 7, 0, 10 => 0x308121a010041e17700304121a013001e0670002434bf010041e177001c4340200818e4127002f8121a010041e17700024040107818480c70016446090d0081e1870002434020085d200070002434020d818301770002434bd00818e4177002f0121a010041e17700024340200819761770008c120207818302470002404ba5c83c0c1770002404015c03c2e0570002404b7078196c177
  | 7, 0, 11 => 0x243402458182e0070020c22100083c0c177000680406390603a1770006894020083c2e127000682001078183a1770002450020083c48177000680401030742e7a700068ae02078603a1770002434020083d88177000240206178902e007000690801078183a487000680275078bc3a177000243402360042e0070008c1202008180a0070002434020c8041e1770002404c30083c0c177
  | 7, 0, 12 => 0x24041e650041e177000681e060c0bc3a17700068045d009b81e1770002434020083d921770002434ab0103c3017700024040107819900570008c12c70d008020f700008ec01078183a1770002434025501830177000258c020083c0c177001644609010041e247000243402009c82e4f70002404010d818481770002404c50083c0c057001c43401078185e127000243402009902e007
  | 7, 0, 13 => 0x2404015501848177000243401078199c487000243457010056a177000680401078742e90700024023b3283c0c17700024041e0083c24057000243402008199a1770005834020a8182e007000240401078d02e05700025640200818e40570033046090d008020f700228120200818e4177000080206390903a17700148461a010040c1d70008c121a01200020f70002434020083c2ecb7
  | 7, 0, 14 => 0x240401078d82e0570002434020083da017700068041e008742e0070002434025c03c30177000256401078185e057002281201078185e177000041e06178903a177000080235078182e05700025369a008182e00700068046c0083c3a1770008c0401078183a0570002556020083c481770008c12cf0d00802067000243401030bc0a007000242802009d41e1770001012020f0041e177
  | 7, 0, 15 => 0x2434020083dae1770008c121a01358020670002404015c03c481770008c121a0112c1e06700148121a01078021770006908490083c0c48700024340200819aa1770008c121a0101830007000242802078183017700024340200b501e177000240438078182e0570002434020083c2e6670002434020083da61770002404013ab481e177000243402688041e177002bc12020083c0c057
  | 7, 1, 0 => 0x247c01078182e05700024340207819ba1770002434dc010040c0c70026d3401078183a1770006804011a9d41e1770008c120200818480070002434026d83c3017700024043d078182e0570008c3402009d41e1d700024340107819b41770000892760083c0c177000243428010042e0070000012020f0040a0060002434d9010041e177000243402138040c17700024340200b600c177
  | 7, 1, 1 => 0x8c340207818301d700024020f030bc240570006804490083c0c1770006804011503c0c17700024040103014c0007001c41202008180a007000240401708182e0570002434021c1d41e177000243402700041e1770002434020083c2e20700010120200818e41770002434df0083c0c1770037846090d008020f700024340200944e4177000240401031c8240570016446090d00802007
  | 7, 1, 2 => 0x2404013c0182e057000243402730041e177000680206178742e00700394344a010041e1770006804494583c0c177000240401078d04817700390040107819c6177000680415078182e2d7000243402078d830177000680401078183a0c70008c121a010041e4f7000240401078d82e8f7000101201078185e177000240401030600a0070002434020083dc41770006804350781830177
  | 7, 1, 3 => 0x2434020083dd21770008c121a010056a067003a0040107819ce17700164461a010041e1d70020c22020086c0c177000240473078180a3a70006804010d8183a1770000802350781848177002284609010041e067000240441078182e0570008c040107818481d700024341e009c85e1770006804db0c8041e1770002434021e9d41e1770006850020083c3a177000240475078602e057
  | 7, 1, 4 => 0x2434020083dda177000242802008182e007000680401550183a17700024041c0083c2e057000241043078182e0570002404010785c0a377000001201030bc0a00600025d8020083c0c1770002484020083c2e0570002434020083c2e3170002434100083c0c0e7000240438078184817700024041e0083c2e8f700024340107bac5e1770002404ea0083c0c17700148121a008185e177
  | 7, 1, 5 => 0x6804015c03c3a1770002434020083de61770002434020083de417700025e2020083c0c177000243457009c85e1770018434020083c0c1270002434020083de01770002508760083c0c4870002434b4010041e1770002434020083c0c0e7000243402399d41e3a700024340132aa80c17704869b802778040c17800024043d078184817700024040107819dc1770006956020083c3a177
  | 7, 1, 6 => 0x253628010041e177000243402008d82e0070008c121a01078027270002404013c018481770008c3402008183a007000500401078183a177000240401031c82e8f70002434027a8041e177000242202008180a0070008c121a0118c02067000243408219d41e177000104609010041e0670008c12f40d008020f7000243402008d02e0070008c121a010041e5170006804190f0041e177
  | 7, 1, 7 => 0x680401078d03a17700069f2020083c0c17700164121a01004e41770002484020083c481770008c121a0f0041e2f70002404017c0182e0570008c121a010041eeb70014846090d008020670002434021c0182e0070002434020e03c301770000034020c8041e1760002434f7010041e1770008c12f6010041e06700024020f030bc2e8f70011c0809010041e1770002404760083c0c177
  | 7, 1, 8 => 0x680438078183a17700024340200bf00c1770011c12020083c2e057000101202008180a007000680401078d83a17700378a4090d0080217700024041e0083df617700024044b078182e05700025f40d010040c17700164121a0083c5e1770002434021e8182e00700024041c0083c481770008c12020083c0c0570002434020f004781770002410430781848177000240401078902e377
  | 7, 1, 9 => 0x68043d078183a1770008c121a00818e42f70008c121a2b8041e2f70002434020781a021770002434020083c2f00700024040107819fe1770002434020083dfc177001c4040107818240570002434020083c0a377000243402078613817700068040107819fa1270002434020086c0c0e700068040103074801770002434024003c30177000250802008180a007000080275078742e057
  | 7, 1, 10 => 0x1c43402009d41e127000243408218182e0070002434011e0185e1770002434020081a0e177000260c1a010041e0670002434020083e0a1770002434020081a080070008c12020083c0c8f70002434100086c0c1770008d12090d008020670002404b90781a0617700228a409010040c1770002404010785c0a4f7000243402259d41e1770002434020083c2f0270020c22020f0041e177
  | 7, 1, 11 => 0x6a2001078183a1770002428020083c0c1270002404018783c0c1770020c220200818e41770002434020f0061c177000680401868183a1770002404ba008180a00700024350c010041e1770002404011daa80c17700024350b010041e17700068050a0083c0c1270008c121a848080206700024020f7d8185e1770006804013c0183a177000243508010041e1770002434020e0042e007
  | 7, 1, 12 => 0x6804010781a2617700024340132818e4177000680401321c83a1770020c2201078185e177001c4040107818481270002434020083c0d127000681043078183a177000243402078602e4f7000680401078742e3770006804490f0041e177002281311010041e067000256402009d41e057002281202009d41e177000680419570041e177000080275078903a17700024346201004e4177
  | 7, 1, 13 => 0x240401030900a0070000012020083c0a3760000802060e85c0a007000689201078182e48700228460901078020f70002434025a8183017700024340233804e4177000262e020083c0c1770002434020083c2e537000581202008180a00700068020f320bc3a177000240463008182e0570002434028b03c0c177000240401030162a007000240401079442e0570002628020083c0c057
  | 7, 1, 14 => 0x68ae02248041e1770002434020083e361770008c12020083df60670006804150781a341770002632020083c0c177000243c01078bc2e05700024040107bac2e057001481202008182e0570008c121a01460020f7000240401030740a00700228b209010041e1770002428020083c0c1770008d78090d008020f70008c121a0100478067000680438078182e12700024041e009c82e057
  | 7, 1, 15 => 0x148121a01004ea1770008d0611010041e0670002404011b1c848177002284609010040c727001c4340200818240070022812020083c0c0570002434020083e401770002434020f0041e0e700024040107c7c2e8f70002404010781a3c17700024340231804ea177000101202009d41e177000263a020083c0c1770002404013a83c240570002638020083c0c05700068044900818e4177
  | 7, 2, 0 => 0x256402008f00c057000240206390bc2e05700024ae01078bc2e05700024046300818481770008c121a009941e0670008c34020083cc81d700068040107c883a17700024020f1b0bc4817700024040107944481770002434020f0042e7a70006804010781a421770022846090083c0c2f700024045d008180a00700024347d010041e17700024040107c7c481770008c121a31008020f7
  | 7, 2, 1 => 0x8c12020f0041e057000264c020083c0c05700148120200818481770002434013703c5e17700024340200818e40e700008020f034943a0570008c121a0119c020f700024041e009c8481770014846090d0083c01700068040107c903a177000256402008180a007002281202008182e007000080206120742e00700024041e008ec1e177000243523010041e1770002404760f0041e177
  | 7, 2, 2 => 0x6804010781a4b2a7002c80401078183a057002280401078183a1770016412020083c2e0570002404019483c48177000261202008182e05700024040107ca048177000680401030740a0070026412020083c0c177000240401078180aad700024049a008180a007000243527010041e177000241002008180a007000243401078185e0e700148b2090d0080217700024040107bac48177
  | 7, 2, 3 => 0x8c12020083c6c247000243402988041e17700026601a01004ea1770002404019783c0c05700024352e010041e907000101202008182e00700024352d2183c0c177000243402009442e007000240401030480a007000243406390605e17700024340200cb01e1770002404013a83c2e8f7000240401079b44817700024047600818e41770020c12020083c0c0c700024352b010041e177
  | 7, 2, 4 => 0x8c121a01004dc0f7000680419009d41e1770006804011aaa80c177000240401030926c177000243535010041e1770002404010781a680570002434020f0041e0c7004cc34020083c0c17700024340200990e41770001012020083c0c8f70002434ae3283c0c1770002434020083e6417700024350901004ea17700024340236004e417700024ae01078bc481770008c120200818e4057
  | 7, 2, 5 => 0x68053b0a83c0c177001841202008180a00700024353a0083c0c17700025369a00818e4177000680401078742f3970006804019c03c3a17700024b801078182e5b70005834020a818e4177000680463008183a1770002434020f00436177000100401078183a1770002434029b8041e1770008c12020f0041e2470002404011e0182e057000680401079443a17700008020f0307424057
  | 7, 2, 6 => 0x240401218180a0070006a82020083c0c1770002434020083e801770008c121a010040c7a700068040107bac3a177001483402008183a17700068040107cfc3a1770002434020083e7c177000240401078180a8f70002434020083e7a17700024353c010041e177000258e1a010041e1770002434026898c0217700068041e009c83a1770016412020083c48177000253602008180a007
  | 7, 2, 7 => 0x2404010305c008f7000240265078182e05700008020f320742e0570016446090d008027270008c120200818e424700024c4020083c2e0570002434020083e841770008c121a07818302f7000243511010040c0070002428021c03c0c177000243402008182e567000259e1a010040c1770008c12023b0041e067000000401030740a006001840401078182e6070002404010328048007
  | 7, 2, 8 => 0x11c121a010041e17700024340200d140c1770002404011e0184817700010121a010040c0070002404670083c2e0570008c121a010041e6470002434020083e441770002422020083c0c0e7000243402a20041e1770008c121a010780200700024340239aa80c3a70002428020f0041e1774182434082183c0c1780008c121a011b0020f70002404010785c0a667000243543010041e177
  | 7, 2, 9 => 0x2434020081a90177000243402008f00c0570008c34020f0041e1d70002404010785c0b4770008c129b4d0041e067000242802009e00c17700008020f030742e8f70008c2c1a010541e0670002404010781a4a05700378121a010041e1770002434020083e4817700164121a010042e0070020c2202009d41e1770001012b2010041e067000243402a30041e17700378a4230486804017
  | 7, 2, 10 => 0x2404670083c48177000243402a78041e1770020c04010781a9c17700008020f030754c1770002404010781a9a0570008c121a010043606700008020f320903a1770001012020083c0c1270002404010781a981770016434020083c3a17700024c4020083c4817700068054b0781a941770018422020083c0c1770002434020083e9217700024280200818e417700228a4230480802067
  | 7, 2, 11 => 0x2434021c018e417700184040107818240570002404010781aa41770002434020083e3e1770008c121a55808020f70002434020083c0d517000240401078181c057000243402008181c687000243402008d8e417700025f4020083c0c0e700228460901004ea0f70002404010781aa01770002404013703c2e05700068044907818301770008c340200818e41d70002434021c1e00c177
  | 7, 2, 12 => 0x2404010305c0a7a7000243462010042e00700558121a010041e0670002434020083c0d5570020c2202008182e0070002434020083c2f39700024340200ce01e1770006804011e0183a1770002434dc5710c0c1770001012020083c0c17700025e81a010041e1770002434020f004f0177000240401078902e207000243402aa0041e177000000809010040c0060020ea6020083c0c177
  | 7, 2, 13 => 0x2434020083eb21770002434020083e501770004404010781ab0177001484609010040c057000001202008f00c0560002434020081c0c17700228b22304808020f7000241e060c0bc2e057000243402ab8041e17700148121a010040c1770008c1214010041e067000243402009d41e0e70002434020083e7e177000680401320742e00700008020f7d8183a1770008c121a01005700f7
  | 7, 2, 14 => 0x68c4020083c3a17700024040107819408f700024046c0083c2e05700024340200ca41e1770056a381a010041e067
  | 8, 0, 0 => 0x680401078185e1d0bc000121a0118c020f0305e00009011cc023b078182f0000486804010781abc178000243402008540c17004000121a01124020f0305e00000048680206390bc2ee000002434570083c5e17700574121a01078020f0bc000121a088083c010785e000e50d008020f030742f00000024345701004e41770002434020083c0d5c0bc000121a01006b60f0305e00009010041e060b814750000486804010781a4a178
  | 8, 0, 1 => 0xb2090d008020f0bb80106097d008020f0305e000090d0440401031c82f000000243509010040c17700026c01a010041e060bc000a4090d008020f0305e000090d008020f035342f0000d3700401078183a17800026be1a010040c17004000002304868041e0083dc00090d00802750785c750000486a5a020083c0c178002284609010041e060bc0000009010041e060ba3dc0009010041e061239c2f00004868040107bec0c178
  | 8, 0, 2 => 0x121a010041f620bb802be1a010041e060e85e00009012dc020f030902f000048680401078194017800574121a0083c0c2f0bc00012020083c0c240b8ea000090d008020f0305c1d000048682201078185e17800024348401078020f0bc00046090d008020f03062000090d008020f0305ec30000486804010781a341780006804010a83c0c1d0bc0010609010041e060b816000233882434020083c0d0004186822020083c0c178
  | 8, 0, 3 => 0x26ca1a010041e060bc00046098e06804010781a000090d2100401031c82f00004868ae84010041e1780020c121a0103c0c180bc000a4230486804010305e00164048680401078182f0006082434020083c0c1780000046090d0041e0617b800121a01006c60f0305e000090d0083c010785c0b00004be834020f0041e1780020c121a01004ea0f0bc0001202570041e060b816000090d210020f0305c910000008c121a010040c727
  | 8, 0, 4 => 0x2434020083c6c240bc00046090d04404010781a000090d4240401078182f0000486804010305c740080022846090d008020f034000121a010041e06b405e000090d188041e0083c2f0003082434020083c0c1780020c12020083c0c240bc20c121a04008020f0305e40009980680401078182f000048690801078185e17800024340200d9c1e060bc000121a01598020f0305e0002304808020f0305c0b00000024040107bec0c177
  | 8, 0, 5 => 0x58121a010541e060bc000001a010041e640e85dc0009012b8020f030902f000118243511010041e0680008c121a01004ea0f0bc0002c090d0083c010785e000090d0041e061785c0b000000243462010041e17700025f41a0083c0c2f0bc000008308808020f0305dc0023ae82434020083c0d00004869b8840083c0c17800024340200818e41702c000121a012b81e060c05e0015a048680401078182f00004868047300aa80c178
  | 8, 0, 6 => 0x20c121a010040c17004000000901078020f0b815c0009b50680401078182f000048680401078182e0c800000121a25008020f0bb80000090d008ce010785dc001a010041e060eb8c2f00004868041e0083c3a1780008c121a0103c0c180bc000121a010041e068185e000090d008020f035a42f0000d008020f030742e3a80006804010a83c0c1709400046090d00802c00781a000090d0083c01078902f0000002434013283c0c177
  | 8, 0, 7 => 0x2434a4010041e060bc00012020083c0c17029820007104808020f0305c0b000b702434020083c0c178000003402248041e060bb8002c090d00802063905e000090d008ec01078182f00004868040107819fa17800058121a2b808020f0bc000121a2b92804010785e0016d048680401078182f0002c88c121a010041e17800024356c010041e060bc00046090d21004010781a000090d008020f0305ed70001182404010781848178
  | 8, 0, 8 => 0x243401078185e1d0bc0000009010041e361205dc00000486804910083c2ee00418680401078183a17800001142304808020f033800121a0083c0c2f1205e00023048680401078180b000048680401031c83a1780002434020083c0d580bc00046097d06804010781a106090d0080243078182f2000d008e6011a83c0c17800058121a0083c0c2f0bc000121a014ec020f0305e000090d0080206390902f00004808020f030602e058
  | 8, 0, 9 => 0x121a010041e06073800129b0d268020f0305e00000048083c01078902ee00388243402078183017800000121a01004dc0f0bb80046090d00802060b8020000901006e00f030902f00004868050a0083c0c178000001201078185e1702b800121a01004ea0f0c05e0016f048680401078182f000388243402009d41e1780002404010781848b60bc000121a6e0095c010305e000000480802063905c0ae0004ac834020f0041e178
  | 8, 0, 10 => 0x243401078185f5e0bc00000090d040020f0305dc00000486804010305cf4e000002434570103c301770008c2c090d008020f0340001211010041e060b816000090d0083c010785c2500004808020f030604817800000121a420041e0624380000090d004ea0f1785dc0009590680401031c82f0003882404010781848178000243571010041e060bc000121a010041e060bb22000090d0098a01078182f00004868045d00818e4178
  | 8, 0, 11 => 0x8c121a010041e060ec000005211824340200819c0175048680401078182f0005782434020083c0c17800000121a07818302f0bb800121a015d0020f0305e000090d1700401078182f00004869b85d0083c0c1780000012023b0041e060bb80046090d008020f030920000959068020f030bc2f0000486804010781ae61780057412020083c0c1702c000461a010041e060e85e000090d008020f035c82f00004868040107819ce178
  | 8, 0, 12 => 0x243402078183017bc4000121a010041e06bb85e00000048680401079902ee000002434020f0042e007000680401078183a1795400013760d00802750785e000090d04404013a83c2f00000024020f030bc4817700000121a011b0020f0bb800002304808020f03015c00000486804010785d20e000486956dc010041e1780002434730083c0c2f0bc000121a0126802063905e00000048080206390902ee0004868100200818e4178
  | 8, 0, 13 => 0x2434020f006f40f0bc00046090d008ba010781a000090d00802060c05c01000bc82434020083c0c178000002c1a010541e060bb800121a0083c0c2f0b84a0000942008020f0305c0b0004182434020083c0c0e80002434020083c0ce30bc000e2090d00802060b802000094d868043d078182f00004a6c34020f0041e1780002434025b8041e060bc0000809010041e060b816000090d15c04010785d21000048680401031c82e128
  | 8, 0, 14 => 0x2434020083ef8060bc000121a010041e06a705e000090d21004013a83c2f0000002434020083c0c0c7001c434020083c0c1d0bc000121a010041e060bc12000097d008020f0305c0b0004182434100083c0c1780008c12b20d008020f034000121a0103c0c18bd85e0015d04808020f030902f00000068041e0083c3a177000243414010041e060bc0001211010041e061205e0000004a6d3401078182ee000008c121a01004ea0f7
  | 8, 0, 15 => 0x2404ba0083c0c1702c0003580010041e060e85e000090d0080243031c82f00004868057f0083c0c17800025361a0083c0c2f0bc00000591182434020083dc00090d5f80401078182f0001182434024d0041e068000004609010041e0612380046090d02004010781a00009be868ae020083c2f0002908c121a010041e06800000121a14008020f0bb800129b0d00802063905e000094d868ae020083c2f000000243401030bc2e007
  | 8, 1, 0 => 0x240401078182e058ac000121a6e004860f0305e000090d00b041e0083c2f00004e0434020083c0c178000243411010040c17004000001a0083c0c2f0e85dc00090d370041e0083c2f00004a100401078184817800000121a55808020f0bb80046090d008020f0304a000090d006f40f030bc2f0000486804013a83c2e05800024340200818e417244000121a2b8a004010785e000000d0080206390742ee0004d4c34020083c0c178
  | 8, 1, 1 => 0x270a1a010041e060bc00308090d008020f0305e00009010041e060e85c0b0000d0440401078183a1780002434020f0041e340bc000002304868040103001c0000048500401078182ee00048680401031c85e17800024040107818481702c00013830d008020f0305e000097d008020f030902f00000024340200ae01e17700394121a0083c0c2f0bc00182230486804010781a000090d2acae020083c2f0000b0240401078182e058
  | 8, 1, 2 => 0x461a010041e060eb800121a010041e060bcaa000710d008020f0305c2500011824340200de81e0680008c121a01004860f034000121a01004ea0f1205e00000048680401078d02ee00ad08c121a010041e068000243484010040c170040030e090d008020f0305e000160486804013a83c2f0004182434020086c0c1780008c129b0d008020f034000121a010070c0f0305e000090d370ae020083c2f000ae8680401078183a178
  | 8, 1, 3 => 0x25f41a6e00802060bc00013880d008020f0305e0000959008020f0305c0b0000d2100401078183a17800026be1a0083c0c2f0bc000121a010040c17028020001604808020f030902f0000002404013a83c2e05700000121a010e01e060bb80034020083c0c1da505e00071048680401078182500004808ba01078182e05800024040107818481747c00000090d008020f1b05dc002304868040107818910000486804013a83c3a178
  | 8, 1, 4 => 0x624121a01004ea0f0bc000121ac0008020f0305e00009010041e060b8480b0000486a28020083c0c17800025641a01004ea0f0bc00046090d37004010781a0001a010041e060e85c0b0007d0680401078183a17800024049a0083c0c1702c000121a010041e060b9820000904008020f0305c0b00074024040107818481780002434022e804ea0f0bc00012020083c0c240e85e0000004868043d078182ee00048680401b803c0c178
  | 8, 1, 5 => 0x243402009d41e17094000131c0d008020f0305e000090d00802060e85c0100004ac804010781848178001e4121a01078020f0bc000138b0d008020f0305e000090d00802061205c010000002434082183c0c17700000121a010041e171bb800121a0126802750785e00000048080275078902ee00048681002009d41e1780039034020083c0c1d0bc0002c090d00802060b8020000901174020f030902f00004e2834020083c0c178
  | 8, 1, 6 => 0x401078183a1702b80012020083c0c240b84a00009010041e06500902f00004808037a078182e0580002404012183c0c1702c00318090d008020f0305e000094d808020f0305c0b00004ac834020083c0c0580018412020083c0c1702c00114090d008020f0305e0001a010041e06120742f000048080367078182e05800024049a0083c0c240bc0001208010041e061205e000000480802060b81400e004182434020f0041e178
  | 8, 1, 7 => 0x243408010040c17004000001a01004ea0f0e85dc0004048680401078182f00004868040107818240580002434020090cea0f0bc00046090d0083c010785e00009930680401078182f0000d008035b078183a1780006804010781a4a1d0bc000129b0d00802750785e000090d008038e3a83c2f00004ac83402008182e0080020c121a010040c720bc000121ac6808020f0305e000095906804011e0182f0000486a22020083c0c178
  | 8, 1, 8 => 0x40107818481d0bb8003408010041e060e85e000090d2ac04013a83c2f000000243402008180a00700024340200cbc1e060bc000120200de81e061205e0000901004860f030902f0000486804010305c240080002434ae0083c0c2f0bc000121a42009160f0305e000094d808020f030902f000590680401078183a17800000e21a010041e06093800e2090a008020f0305e000090d00934010305c01000000240401030902e007
  | 8, 1, 9 => 0x25f41a010041e06064000121a0100486060b80200000048680463008182ee000001012020083c0c1770000012020083c0c1202b800121a010041e060ba3e0007104868041e0083c2f00004b9034020083c0c178000680401078183a1709400046830486804010781a00071048680438078182f000048680401078182f3480008c121a010040c720bc000000959008020f03015c001a01268020f030742f0000022812020083c0c177
  | 8, 1, 10 => 0xc782434020083c0c1780002434020083cc81d0bc000340200de81e060e85e0001a01004860f030742f0007402434020083c0c178000000009010040c05003000e2090d00802063905e0000004868040107bac2ee004182422020083c0c17800000a4090d00802060bb800e2090d00802780305e0000901006f40f7d8182f000000680401030742e007
  | 9, 0, 0 => 0x7282434020083c0c178048680401078182e488000680401078183a177048680401bd03c0c1780486804012183c0c17804a6c34020083c0c178000243402008182e007048680401078182e12804868049a0083c0c17800024040107818481770486810020083c0c1780486804730083c0c178000243402078183017704ac834020083c0c178000243402009d41e17704868045d0083c0c178
  | 9, 0, 1 => 0x240401078182e057048680401078183a1780486804010781848178048680401078182e05804be834020083c0c1780008c121a010041e067ae82434020083c0c1780486822020083c0c17800024340200818e41773882434020083c0c1780002434020f0041e1771182434020083c0c1784182434020083c0c17804869b8020083c0c178048680401078185e178
  | 10, 0, 0 => 0x2434020083c0c177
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
  | 0, 0 => 0x3ffcf3c00000001fe007871c6f1999659999972caccaaabc0007f000000000000000000001fffc07fffffffffffffffffff0fffe00000003fffffffe0000007e0001fff801fe003f00fff03c00fc00ff03f000ff007e7f879e0000007879e780000000000000
  | 0, 1 => 0x3c3cf3fc3c379e7e199e7fffffe00000000000000000000000000000000fff0c0007ffe61e0003ff879e7800000000000000000003ffcf3c00000001fe0078000001ffe79e01fe0000ff0f3fffff80000000ffffffff8000001ffe007ffff87fff8fff3fffcf
  | 0, 2 => 0xffffffffffffc00000000000007ffff01fe07e1ffffffffff0f3c00fc0000000000ff007e000001e0003f8000007ffff0000000000fc0003fff003fc007e00000007ffff0000000000000000000003c00000000000ffffe0000000001f80000000007f800fc03ffc00
  | 0, 3 => 0x3fc000000000001fe007871fef1ff97f999ff72feffafbc00007fffffff000000007ffffe1c7f80000000667fdcbf8000000000000000003c3c379e7e199878000fe000001ffffc000ffffc038ff00000000fcffff7f800001ff81ff807e07ff807fc0c03c30
  | 0, 4 => 0x3c3cf3ffc000001ffe000000001e1e79ff9fffcf3f0ccf3ffff80000000ffffffff8000001fffc07fffff80000fffc0000f0000000000003fffffffffffff87fc600000001fff9fffb0000003fff78ffffff000000000000001ffffc7fffff80000000000000
  | 0, 5 => 0xf03fffc000ffc03ff81fe001f878000fe00000000000000000003ffff80ff03f0000000000000001f803f8001ffff800fc00003f00fffc00000003fffffffe000007ffff0000000000000000000000000000fff3cfff0000007ff81e00003c0000007fe650003ffea0
  | 0, 6 => 0xe38de3f3efbc000000000000007ffff1ffffff99997fffccaabfffff8000000000ff007e000001e38043801a01998023404014100e38de3f3efbff3f38001f9dd80000001e1e79e01e00000f00c0038ff78fffbff000000000000001c71bc66659666665cb2b32aaa
  | 0, 7 => 0xe38c00000003f3f3fdf60000007e0000000001fe003f00000000000000ff000000ff00007f879e0000007879e7f87860003c3330f0001fc00000003fc0001fe1e0001f801fe07e000000000000003c0007f00000000001fff80001e007e007f81f8007f803f000000
  | 0, 8 => 0xffffe3fffffffffffffffffff80000ffffffffffffffff000000000000000000f0f0c00078666000003c0000007ffff0003ffff00000003fc000000000001fe00787fc6f1999659ff997fcaccaaa800fc00ff03f000ff007e7f879e0000007879e7800000003c333c
  | 0, 9 => 0xe3fde3ff2ff0000000000000007ffffe00000000003fffffffc03fe300000000ff001f800000001fffc00000007fe65fffc00000003f00000000003fc01f9fe1e007fc600000001ff997fca000003ffff80000000ff001f800000001f80007ffe0000000000000000
  | 0, 10 => 0xff8de3fffcb3ff32ff95fff578000001ffe79e000000000000003f038000fc0f00ff1f81ff8781e000007ffffffffff00000000f0fffde3fffff000000000000000000001e1e79ffffffffffffffc38ff78ffcbfcccccb9656655540000007879e7800000003c000c
  | 0, 11 => 0xf0073fffffffc000c0009fffff87fc601fff801fff9fffbfff03c3f0000000000ff001f80000001ff803ffffe007f800fc03ffc0f0000000000000000000000000007e0001fff80001ffc0ff000fc038e378cccb2cfffffffffffffe0000007879e780000000000000
  | 0, 12 => 0xe38de3332cb333fee595ff5f500000f0000000000000000000003f0000fffc00000000007f801e1c71bfffffffe6665cb2bfffff0000003ffcf3fc3c379e7ff99f87ffef1fffff9ffff7ffeffffbfffffff000000ffffffff800001e0000000000000000000000000
  | 0, 13 => 0xe3fde3ffeffff3f3fdf7f9ddf071c600000001f9f9fefb0000003fff80000000ccccbfff8000001c71bc7fe59666665cb2bfeaaf0fffe03ffffffffff8001ffff87ffff0000000000000000fffffc000000f0f3cff0f0c00000000000000000000000000000000000
  | 0, 14 => 0xffffe3ffffff33feffffff5f7f8000fe000001fe000000fff00038e378fcfbeffcfcff7dfe777c0000007879e7f87fef3cfff3fcffffffffffffc03fc01f9fe1e7ffffffe1e18601e1e430c0f330fffffffffffffffffffff800001ffffc0000000667fdcbf800000
  | 0, 15 => 0xe3fc03c30f3333fee5fde1196001c6f00007de01f9c0fb000ec0000078000000ffffe0007fffe01c7fbc66659600000000000000fe38dfff3efbc00000000000007fffffe1e186000000000000003fffff8ffcbfcffffffffffd7de0000007879e7f8786f3cc00000
  | 1, 0 => 0xffffffc0000003c3c86181e66007fc6f1ffffdffe003f00fff03c38e37fccff2fccccb965667d75ffffffffffffff800fc03ffc0fffffffc000003ffffffffffff80000001fffffffffffffffffffff8ff7fffcbfcfffff97f7ffffe00003c000000667fd0003febe0
  | 1, 1 => 0xfffe03fffffc00000000000000000001e1e79fe1e1bcf3fffffc000000f0f3cf000000000000001ff1bc7fff9678604f30bc322c003f003fc0fc000000001fe007f8000fe000001fffffffffffffc000000f0f3cffffffffff866781c71bc7fff9666665cb2bffeaf
  | 1, 2 => 0xfc01e3fff003fff3fe01fffdfffffffffffffe0000000000003c38e378fcfbeffcffff7dfff7fc1ff1807879e7fffe7ffefc333c0e38de3332cb3ff32e595fff55071fef1ff97f999ff72fe00000038ff78cccb2cccffb97f6655541ff1bc7fff9600000000000000
  | 1, 3 => 0xffc0ffc03f03ffc03fe060000007fc6f1fffe5999997fcaccaabc38e378cccb2c00000000000001e00e438000698019a00d400150ffc01fffff003fffffe01fffff8000000000001fe000000fff003c0007f000000ffffffffffffe000003c7879e7fe7fff3cfffbfc
  | 1, 4 => 0xf1c021c00d00c000000000000078000fe00000000000000ffffc3c7008700040003000080000801fffffffffffffffff0000000000e3fde000000333fee5fdff5f007e0701fff81ffe003f03fff03fff0000000000fffffff9800001ffffffffffff80000fffc0000f
  | 1, 5 => 0x1fffffffffffffffffffff801f801ffe7ffe1ffbcffffcffc00fc00fff3ff00000000000001e38043801a01ffffffffffffff0ff8de3ffffbffff3fff7fffdf8000001e1e79e01e000f0f00c33ffffffff03f0000000000000001c7fbc7e7df7fe7fffbfff3bbe
  | 1, 6 => 0xfffe03fffffc03fc7ffffe1e7801f801fe07e0000000fc00003c000000f0f3cff0001e007860181ff1bfffffffffe65ff2bfffff0fffe003c30c3ffffffffffffffffffffffffffffffc000ffffc3ffff80000000ffffff80000001e3807fffffff998023407fffff
  | 1, 7 => 0xe38de3332cb3fff3e595fffdd07fc6f1fffe59fffffffffffffc000000ff0000ff0000007ff81e1c71bc6665967ffffffff32aaaffffffc0030c03c3c861800660781f8fffe07e001fe00fcff0f3c00000000000000ff00007f878000003c0000007e7e70003f3bb0
  | 1, 8 => 0xe38c00000003fffffffe0000078000fe000001fffe0000ffff03ffffffffffffff0000007ff801e0004380000180002000400010f0001fc000003fc00000000000071c6fffffffffffffffffffffc00fc00ff03f0fffffffffffffe000000000000007f803f3fc3cf
  | 1, 9 => 0x3c3cf3ffffff9e7ffffe000000000000001ffc0ff000fc3ffffff0f0c30000f00060781861c7fbc7fe5fe7fffffffffffff0e38de3ff2cb0000000000000078000fe00000199ff4000ffaf83c700873334d33300468099aaabffffc07ffe0000000000000000
  | 1, 10 => 0xf00721c00034ccccd1a6a66aaa8000001e1e79fe1ffbcffffcfffffffff0f0c30000f2186000187e00e43f879eff879ef3dfc337c0ffffffffffff3332ffffffffff8000fe000001f9f9c000fceec038e378fffbeffcfcff7dfff77e00003c00000066665000332aa0
  | 1, 11 => 0xfc0003fffffffc007e01ffe07871c6f1f9f7dfffffffffffffffff03ff000000ff00ff818078601f80007fffe7fff86ffcffff3f0e3fde3ffeffff3fffdffffdfff81f8fe0007e001ffc0fc000fc03ffff8ffffffffccbffffffd5e0000007879e7f8786ffffc333f
  | 1, 12 => 0xfffe0000000000007ffe00000071fe01fe07e1f9fffeffff0f3fffff80fffc00fffffffffff81fe0003ffffffffffff0003fffff00001fc00000000000001ffff8071c6f199965999fff2ffccafe8000000000000f0f0de798000001c7fbc7fe5fe667fd0003febe0
  | 1, 13 => 0x3f000000003c3ff79fe0000007fff01fffffe1e1e7fff0f333fc71c873334d30033469a8002abe0003f8000007ffff0003fc3c0f1c721c0c10400c0c020806220f8000fe000001e1ff8000ffcfc03fe378ffffefccccb965665555ffffc07fffffffffffffc0000f
  | 1, 14 => 0xff8de3332cb3fff3fff79955578000fe000001ffffff00fffffc38ff78ffcbfccc0019007fd01e1c71bc6665967ffffcb2bffffa0ff8c000000033332e59400000071c6ff9f9e79999972cacfbbafc0007f000000ffffe0007866601ff1fc667f97e6665ff2f32aaa
  | 1, 15 => 0xfffe03fffffc00007e0000007871c6f199965999997fffccaabc000000000000000000007ffffe0000007879e7f87fff3ffc33fcf0001fc000003c3c30001e199878000ffe1e79ffffffcf3fffff3ffff80000000fff0dff98000000000007879e7f8786f3cfc333c
  | 2, 0 => 0xffffffc3c30c03c3c80001e6600000000000001fffffcf3fffff3c0000700000033004000002821ff803ffffe00000000000000000fc0e0003f03c00007e060000007fc60000000000000000000003ff03ff00fc0fff001f80007801e38e4381820800000000000000
  | 2, 1 => 0xf0001fc00000000000001fe0000000001e1e79f81e130f2f08cb0000000fff3fff0f0de79ffe7fe1fff800000007fffdfff80000000001e0000003fff38001fffd87fffffffffffffe003f00000000000000f0f3cffff0de79fffe781fff807ffe007fffdfffbffc0f
  | 2, 2 => 0xf0001fc000003ffff81ffffff8001f801fe07e001ffc0ffff0ffc00000000000000000000000001ffffc00000007ffff00000000000001fffffffffc03fe07fffffffe00ffffff9e00000000000000000000000000ffffe0007fffe01f80007ffff87f800fc03fffcf
  | 2, 3 => 0xffffe3ffffff3332e5959955507fff01fffffe00003fffffffffc0007f000000ffffe0007ffffe0000000000007fffffffc00000f1c0200000000cc011a020000000000fe01f81e0000000000f0c3c0007f000000ffffe1867fffe61c71bc666596667fdcbfbfebef
  | 2, 4 => 0x381e3fc0c83ff328191fff57ffffffe000001ffffc000ffffc3ffffffffffff000000007ffffe00003f800000666650003ffff00fffde3fffffffffffffffffff871c6ff999659999972caffffe800007fffffff000000007ff81fffffc3ffffff8019afffc0015f
  | 2, 5 => 0xffffffffffffc00000001fe007fffffffffffffff997fcafffabc3ffc00ffffffffffdffffffffe1ff1bc7ffff7f8786f3cfc333c0fc01e3fff003fffefe01ffff780000fffffffe000000000000003ffff8fffffffcfcfffffe777e1ffffc66659666665ffff32aaa
  | 2, 6 => 0xe3fc03ff200333fee5fdff4078000001e1e79e00003cf3000030000078000000ffcca000665541ffffc07879e780000000000000ffffe00000003fffffffe001f8780000e000000060600000311003fff78fffffc00ff007e7f879fe000007879e7ffffff3cfc333c
  | 2, 7 => 0xe38dffffffff3332e5959955578e390e0069a666668d3500554038e378cccb2ccfcfb9e767ddd600003c0000007fffd0003fffe0ffffe03fc0fc003fc01f9fe1e787e0001fff801fe003f00fffffc38e37fffffff000000000000001c71bffffffffe7e7fbeffffff
  | 2, 8 => 0x1e0000000000000000000000000f1e1879999ff70f2ffafb0000000fffffff0f0de79f8667e1c7180000000667fdcb2800000ffc021ffff00ffc017e03ffe0ff8e390000000006060104000003ffff80000000ffff1ffe0000001c71bc7fffffe6665cb2b32aaf
  | 2, 9 => 0x333fe80000000007ffffffffffe00003ffffffffc00000000000000001fff80001e1fffc07fffff807fffffc003ff003f1fffffffc03fc01f9fffff8000001fe07e000000000ff0f3c38e378cccb2cccccb9657fffffffffff878618078790c3000000
  | 2, 10 => 0xe38c000000033332e594000000000000000001ffffffffffffc3ffffffffffff0000018600000600003c000000666650003feaa0f000000000003fffff9e60000007fff01fffffe00003cf3000033fffffff0f3cf000000000000001fffc07fffff80000fffc00000
  | 2, 11 => 0xf03f1fffc0fc3ffff81f9ffffff81ff0000000001ffc0ff000003ffff80f0f3cffffffffff866781fffc0078618000000c300000300001ffffffffc3c379e7ffffffffff00000001fffffffffffffc3ffff8cfcf3cccccb9e76655560000007fffff8000000000000f
  | 2, 12 => 0xf0001ffc3cf3fc3c379e7e199e0000000000001e1ff8000ffcfc3c0007fff0000ffffe0007fffffffffc00000007ffffffffffc00ffffe03c3cf3fc3c379e7e199e07fc6f1fffe59999972caccaaa83f0000ffffcf00000000000001ff803fffffe7fffffffcffffff
  | 2, 13 => 0xfffffffffffffffffffffffe07fffff01ffff9ffffffffffffcffffff80fffff0ffffffffffff9fe000000000007ffff0003ffc00f03fffc000ffc00000000000007fe00fe000001ffffff00ffffc0000000000000ff00ff8180786000003f8786180000000003ccc3
  | 2, 14 => 0xf0001fc00000003ff8000001f87f1c6fff9f7dffffffefbfffffbfffffff0f3cffffffffffffff8007e007879e7f87fef3ffc333cffc0ffc0030003c0086000060000000000000001e1e430c0f330fc00000000000ffffe0007866601fffc07ffffff8786ffffc333f
  | 2, 15 => 0xfffffffffffffc3ff79ffff9ff87e0000000001ffe1bff3000003ffe37fffff2cffffffe57fffffffffc000000078786f3cc00000f0001fc000003fc03800001e187ffffffffffffe1e1bcf3f0ccf3ffff80fffc00ffffffff800001ff81ff807e0780000000000000
  | 3, 0 => 0xffffffffff003fffffffffffff87e0001ffff9fe1e1bcf3f0ccf3ff007ffffc00ffffe0007fffe1ffffc07f80007fffffffffc00ff03f000000003ffff81f8000007ffffffffffff99ff72feffafbffffffffffffffffffe79fffff81f803fffffffff800fc03fffff
  | 3, 1 => 0xfffffffffffffffffffffe199e7fffffffffffff9f9fefbfceefbffffffffffffffff1ffe7fff9ffffffffffffffffffffffffff0fffffffffffffffff81f9fffffffe0001fff801ffffff00fff03ffffff8fcfbeffffffffffe777dfffe3ffffff87fffffff3fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x26db627ffcf3fd7d77fffff99f8f1c6f1999659999972caccaaabe4927f555d75aaaae000557fe00db6c05551452aaa8fffd5400f1efbf02aa8a2b7776fffeaa007c7e9049fff801feaa3f5cfff03d12fc12ff03f055ff0bfe7f879e4492c4f879e7d0506a28e83330
  | 0, 1 => 0x2249627c3cf3fc3c379e7e199e7ffffffffffff5555e8a3aaffc2a4002d555d45fff5c0007ffe61f6dbfffaffffd5557a28eabff0afdb6b7ffff3fffd77ffffff9fb37fb37ffe7ffebffbfffffcfffffffc0aaa28affffffffaa801f9ffe1b7ffff87fff8fff3fffcf
  | 0, 2 => 0xffffffffffffeaaabd14755ff87ffffa5ff47f5ffffffffff0f3d12fc00aa028055ff0bfe2a801ff2493faaaebafffff0003ffff08fd2093fff003fd547eb9ffe07fffff815545155555e8a3000003e49240000000ffffe0002a80011fa4127ffe007faa8fd73ffc0f
  | 0, 3 => 0x44b604bfc05c157fc2eb9fe1e7af5fef5ff97f9bbff77feffafbc00003f555d7500000000557fe0bd7fa05541446effddff95400f2249627c3cf3fc3c379e7e199e7c924feaabaebffffc000ffffc1fbffc0aaa28afdffffffaa801f7681f6807e07d5007a00c03c30
  | 0, 4 => 0xab496b7d7ff3fffd75147fff983d36f93e1e79ffbfffcf3f5ccf3ffffd2ffa3faffffffffff879e0db6c055514500000fffc0000f000000000000155542eb8aa007dffdf81554515fffbffff55003fffffffffffffaaaaf451d57fe03df7fc7775d744445a28e22aa0
  | 0, 5 => 0x702df6c000ffc02ab8146001f87db6fffebffff5555e8a3aaffc3ffffd2ffa3faaaaaf451d507811fa40dd550baffaa8fd71543fffffff02aa8a2bfffffffeaa007fffff81554515ffffffff55003ebf6dadffffcffff5dffffffe7f32413e2aae927feed0003ffea0
  | 0, 6 => 0x3e79fe7f3efbea2a3d14751dd80f7dff1ddd75d99997fffccaabfffffc0aaa28affffffffaa801f428042801a01910022004014103e79fe7f3efbff3f3d147f9dd81124b13e1e79fe1e1a8a3f0ccc1fbfffbfffbffa8aaf451d577e13e71be6eef9677665cb2bbbeaa
  | 0, 7 => 0x3efbf02aa8a2bf7f7fffeaa007c7e9049fff801feaa3f5cfff03d12d812ff017055ff0bae7f879e4492c4f879e7f8786a28fc3330f9249fd5575d7ffff8001ffff8225f825fe07e0015400a0aa0f03e4927f555d75aaaaebae557ffe897e097f81f82aff85ff3fc3cf
  | 0, 8 => 0x1efbfe3bbaebb7776ffffbb557800007eaabaeaaaaa175cfffffc892589f0f3cff0f0d451f86661f2493faaaebafffff0003ffff00492003fc000155542eb9fe007cffd6f1ddd659ffbb7fdeddaabf36fc36ff5ff0ffff0bfe7fff9e4492c4f879e7d0506a28e83330
  | 0, 9 => 0x5ebfdebff2ff222aac145555f0036db7ffffffe00003fffaafffeffefc0aaa28afffdffffaa801f3ff7e05551457feedfffd5400f44bf04bfc0fc157fc2ff9fe1e7cffd681554411ffbb7fde55003fffffc0aaa28affffffffaa801f1fa4127ffe0055000a002abc00
  | 0, 10 => 0x9ffadf3fffcb3ff76ffbdfff57936db13ffe79f4141a8a3aaccc109919255a17a55ff1401ff8781f249200000007ffff000154000dfffdfbfffff2aaaad14555ff01124b13e1e79febebbffff5ccfd7aff7affcbfccceeb9757757d44492c4f879e7f8786f3cfc333c
  | 0, 11 => 0x40040fd5575d40008000155ff85ffdfc9fffd15fffbfffffff03e3f4800aaa000ff551fae2a801fffed3ffffebaffffffd73fffff8900091557002a800000155e0047e9049fff80154002800aaf00078e378cccb2cddddbbef6ed55f5692d6faffe7d5506a28eabf30
  | 0, 12 => 0x5e3cdeb772df377fee595ff5f52c124f4aa92e911554000aaaf823f4824fffc00ff551fae7ff81e3c71bfeeefbee6665cb2bbbffa26db627ffcf3fd7d77fffff99fefffefdfffff9ffff7ffeffffbffffffffffffffffffffffffffff2492000000055557000000000
  | 0, 13 => 0x7efffefffeffff3fbfdf7fddff1f3cf81514515f9f9fefb5400387befc0aaa28accccbfffa2001e3d75bc7fe5966eeeddf7bfeaaf06db602aa8a2955545146aa0007ffff815545155555e8a3000000892589f0f3cff0f0d451f866604492c4f879e7d0506a28e83330
  | 0, 14 => 0x5efffebffaffb77feffffff5f7fc924feaabaebffffc000ffffc0f9e7f9fcfbeffcfcff7dfe777cc4dacdfaf9fffaffef3cfff3fcffffffffffffffffffffffffffeedb4ec1e18601e1e430c0f330fffffffffffffffffffffffffffffffe05551457fffffffd5400f
  | 0, 15 => 0x5ebfd23eb0f3377feeffdeb1979814fb20007de0151c0a3000ec0608278444924dddda0006ed540bd7fbc7765d644555828a22aa0ff7dffff7fffeaaabd14755ff86edb4ec1e1860141440000a3303fffffaffebfeffffffffffd7de4492c4f879e7f8786f3cfc333c
  | 1, 0 => 0xddb69d83c30c03c3c86181e661dffdffbffffdffffbfffffffefc78e37dccdf2dccccb965667d75ffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000aaaa175c55003ffeff7fffdffdfffffbff7ffffeb0493d2aa4ba6effd0003febe0
  | 1, 1 => 0x6db602aa8a2800005146000001124b13e1e79fe1e1bcf3f0ccf189b59bf5f3ffa0aad451d567e13ff5be7fff967d6c5f34bebeac44bf04bfc0fc157fc2ff9fe1e7fc924feaabaebffffd75cfffffc892589f0f3cff5f5dffffae67e3c71be6eef9666665cb2bbbeaa
  | 1, 2 => 0xbff29f7fff597fff7feb9fffdffffffffffffff5555e8a3aaffc1f9f7fbfdfbfffdffff7dfff7fd7ff7e4fd79e7fffefffffd733f9f38df3777cb3ff76e595fff552f5fef5ff97f9bbff77feffafbd7aff78eecbacddffbbff6ed55f3ff5be7fff9655445a20aabea0
  | 1, 3 => 0xbb40fb403f03ea803d00601e180f7d6f1ddd65999997fdeccaabd78f37addcb7c88aab0415557c0c00a4180006980112008400150fff69fffff5d7fffffeb9fffffc480048aab801feaa0000fff003e4927f555d75ffffebae7ffffef4dbfdfafdfffeffff3cfffbfc
  | 1, 4 => 0xa14021400d00c8801100200a087c924feaabaeb5555c000aaffc204000400040002000000000801fffffffffffffffffa28fffff05ebfdebff2ff377feeffdff5f7c7e9349fff815feaa3f5ffff03fffffc0aaa28affffffffaa801fffffffffffffd5557fffeabfff
  | 1, 5 => 0xfd5575d555542eb9fffffb37fb37ffe7ffebffbfffffcffd9bfd9bfff3ffa0aad451d567e1428042801a01bbaaa7d755541fbffbff7ffffbffff7fffffffdf9124b13e1e79fe1e1bcf3f0ccf3ffffffffffffaaaaf451d57fe0fdfffcff7df7feffffffff7bbf
  | 1, 6 => 0x46ff64bfe8fe957fc7ffffe1e7824d801540500000017fc00003c892589f0f3cff0f0de79f866793ff5bfffffbeffeedff7bfffff049200028000155542eb8aa007fffffffffffffffffe8a3ffffc3ffffc0aaa28affffffffaa801f42805faabebb910022006abff0
  | 1, 7 => 0xbf38df7777db7fff7e595fffdd4ffd6f9fffe59ffbb7fdefffabe364824ff5c00ff550bae7ff81e3c71bc6665966eeeddf7b76aafd9249d80030c028288000006607edfcfffebfebffffd7fcfffffd00901255017055ff00007f878070413caa2cb2fe7e70003f3bb0
  | 1, 8 => 0x1e38d022208237776efbcaa007fc924feaabaebffffc000ffffc3fffffffffffffffff451ffffe040004080000180002000400010f9249fd5575d7ffff8001ffff80f1c6ffbbbefbbbbb77defffffd12fc12ff03f055ff0bfe7f879e0000000000002aaa85d715400f
  | 1, 9 => 0x2249627c3cf3fd7d779e7eb99e00000000000000000000000000376da760f0c300f0f2186079986bd7fbd7fe5fe6effddffbfebef1ebade3ff2cb22222c105555507c924feaabaebffffc000ffffc285008711345322004400912aa1fffff27fff4555557a28eabc00
  | 1, 10 => 0x600520c00034c44cd0a6a220aa9124b13e1e79febebbffff5ccfd52da520a0030000a2186000186c49ac5f879eff8796f3cfc337c1efbfffffffff3332ffffddffffc924feaabaebfdfdc000feffc0fbeff9fffbeffdfdfffffff77eb0493d2aa4ba667750003babe0
  | 1, 11 => 0x8fd2093fff003fd547eb9ffe079f3cff3f9f7dffbfbfffffdeefeed03ed00fc0faa00f4018078615fb6d6ffffe7fffaefffffff3f7efffefffeffff7ffffffffdffb816cb60007ea0155c0a0000fc27feffcffffaeffddbffffffd5e4492c4f879e7f8786ffffc333f
  | 1, 12 => 0x6db602aa8a2800007ffe00007bf7ffa5ff47f5fbffffffff0f3fffffe4fffe8afffffffffff81ff2493faaaebafffff0003ffff000000fd5575d40000000155ff80f1c6f1999659999972caccaaa8892589f0f3cff0f0de79f86678bd7fbd7fe5fe6effd828bfebe0
  | 1, 13 => 0x66ff602aa8a2bd7ff7ffeaa007836db015545140a0a3fff05003d831c832220d30022469a8002abf2493faaaebafffff0003ffff0c1860180c10400c0c020806220fc924feaabaebffffc000ffffc2ffeffdffffefeeecfd75f77f75ffffe05551457fffffffd5400f
  | 1, 14 => 0xbffbfe3bbaebbfff7ffffbb557fc924feaabaebffffd75cfffffd7aff7affcbfcddffbbff7fd7de3c71bc6665966eeedcb2b76aaa9ffad02aa8823bb32f594880050f1c6fd9b9e79999972cacebbabe4927f555d75ffffe0007fffe03cf1fc66759766665eb2f32aaa
  | 1, 15 => 0x6db602aa8a2800007ffe000078f1c6f1999659999977deccaabc000000000000000000000000004492c4f879e7f8786f3cfc333cf9249fd5575d7ebeb8001f5ff87db6fffebfffffffffcf3fffff3ffffc0aaa28affffffffaa801f5692d6faffe7fd786f3cfebf3c
  | 2, 0 => 0xddb69d83c30c03c3c80001e6600000000000000aaaa145055003284000500140122004000002821ffed3ffffebad5557a002abff0024060002802800005006000004ffd68155441155116882000002ed03ed00fc0faa00f401807861830c0301820801010000008440
  | 2, 1 => 0xf9249fd5575d7ffff8001ffff81124b13e1e79fe1e1bcf3f0ccf089259bf5f3fff0f0de79fd67f9bfffa05551447fffdfff95400fb9209f5557597fff78001fffd87fffffffffffffffffffffffffead25adf5ffcffff5de79fffe79bfffb27fff447fffdfffbffc0f
  | 2, 2 => 0xf9249fd5575d7ffff8001ffff8225f825fe07e0abfe17fcff0f3d00901255017000aa0000550781ffffe05551457ffffa28d5400000000fd5575d40000000155ff87ffffffffffff5555e8a3aaffc0000000000000555500002a80011fa41b7ffeb87faa8fd73fffcf
  | 2, 3 => 0x1efbfe3bbaebb3332f5d799555036db0155451400003fff00003fe4927f555d75ffffe0007fffe00000000000002aaa85d715400fa1402000080088801100200000000005a00b80a0000000000f0c3e4927f555d75ffffe1867fffe63c71bc6665966eeeddf7b76aaf
  | 2, 4 => 0x9dba9f3fd7c93ff76afb9fff57fffffffffffffffffe8a3ffffc3ffffffffffffaaaaf451d57fe030413faaaebae66650003bbff0ffffffffffffffffffffffffff8f1c6ffbbbefb999972caeeffe800003f555d7500000000557fe0cdbec1d5516d80112fffc0015f
  | 2, 5 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffbffdbfffffffffffdfffffffff7ff7fefffff7fd7c7f3cfebfbcdff69fbfff5d3fffefeb9ffff7800007eaabaea00000000aaffc0fbeff9fefbeffcfcfffffe777e3df7fc7775d766665ffff32aaf
  | 2, 6 => 0x5ebfd83ff2a2377feeffdff4079124b13e1e79f4141bcf3a0ccf2648278444924ffdda0006ed541ffffe4fd79e7d5557a28e83330fffff02aa8a2bfffffffeaa007e08200c020820060600000311037fff7efffffcffffbfff7fffdff6dbe4f879e7ffffff3cfd733c
  | 2, 7 => 0x1e38dff777df73332e595ddffd70a290e0069a64444882100554078e378cccb2ccdcdb9e766d557b2493f2aaeba7fffd0003fffe0fffff4bfe8febfffffffffe1e7c7e9049fff801feaa3f5cfff03c78e37fdddf7d8888b041557fe07cf3fffefffffe7e7fbeffbffe
  | 2, 8 => 0x38209e5516596a2a3800151dd82d16ef5eb97f9bbff74f2ffafb0892589f0f3cff0f0de79f86678bc79a04441046effdcb295400aafd2297fff00ffd557ebbffe0fe0c300004000006060104010007ffffc0aaa28affffffffaa801e3c71bc66659666665cb2b32aaa
  | 2, 9 => 0x582490000000377fe8000aa000036db7ffffffe00003fffaafffc00000000000000000bae00001e0db6c055514500000fffc0000f44bf0fffd7fd557fc2ff9fffff8000024aa02e000000000aa0f0078e378cccb2cccccb965665555bb6d3b078618078790c303ccc3
  | 2, 10 => 0x1ebad02aa08237776efbcaa0078000000000000aaaa175c55003fffffffffffffaaaaf5d7d57fe630413c2aa4926eeed0003feaa0fb6df02828a2bfffff9e6aa006036db0155451400003cf3000033ffffffffffffaaaaf451d57fe00db6c055514500000fffc0000f
  | 2, 11 => 0xfdbf9fffd7fd7ffffaff9fffffb816f800005140155c0a3000003ffffc9faf3cffffffffffae67e092400050000000000c300000322496ffd7ffffc3c379e7f5ffe7ffff81554515ffffffff55003c7aeb78cecb2cccccb9e766555600000000000000000000000000
  | 2, 12 => 0xfb6dfffd7ffffebebf9e7f5ffe3012036aaa2ebebff8000ffcfc3f6da7fff5d75ffffebae7ffffffffff27fff457ffffffffffc0ffffff27ebcf3febebf9e7e199e4ffd6f9fffe59dd997acaeefaaabf6dadffffcfaaa0d451d57e61ffffffffffffffffffffffffff
  | 2, 13 => 0xfffffffffffffffffffffffffffffffdbffff9ffffffffffffcfffffff6fffffaffffffffffff9ff249322aae007ffff0003ffc00702df6c000ffc02ab8146001f87ffb4fffffaebffffff5cfffffc0000000000000000000000000000001b02861800000000028cc0
  | 2, 14 => 0x702496c0005d402ab8000001f87fbeffffbfffffffffefbfffffbfffffffffffffffffffffffffecdfec4fd79e7faffeffffd733f9900990003000280080000060000000000000000a0a030c05000fe49249505145ffffe0007ae6604db6c4fd79e7f8786ffffc333f
  | 2, 15 => 0xffffffffffffffffffffffffffd7edb01554515ffebbfff55003ffffb7fffff7dffffffef7fffffffffe05551457d7d7f3cd4000cb9009b4017016a803800001e187fffffffffffff5f5fcf3fafff3ffffe4fffe8afffffffffff81f7681f6807e07d5007a00c03c30
  | 3, 0 => 0xffffffffffffffffffffffffffd7edb5bffff9ff5e1bcf3fafcf3ffda7ffffd75fffff4007fffe1ffffe07fd1457fffffffffc00ffdbf902a80a03ffffaff8aa007ffffffffffffffffffffffffffffffffffffffffffffe79fffff91fa41ffffebaffaa8fd73fffff
  | 3, 1 => 0xffffffffffffffffffffffffffffffffffffffffdfdfefbfefffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb4c9fff801ffffff5cfff03ffffff9fefbeffffffffffef77fffff3ffffffaffffffff3fffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 400 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 400 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 400 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 400 then wireAt i else 0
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
  | 5 => 1
  | 6 => 83
  | 7 => 750
  | 8 => 478
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3a43e7f9
  | 6, 0 => 0xa68f7abaa618fb779c7280309bb23e5c9411a7c691aa74388f29bd138e7910318e3efec68b7cb6c789ccd404862492dc80b97c6b7ab8cabf79fe80ce796f5deb76b1b24776a089837115d7c46aefc79d6a69f501677abea463ca4ca0628c54cd5fefa67b5fc575fd5e92159a5a288fa959de83935933d42057a7116c515b03544f7133104f2c09fc4d2a2da84950491947f4d5294685183745fd82b545ec94313e1fe28138c4993d360b9e8833f3285b2c03d4642b04c0c427eb8ac52435d0ba22a2cd2b225ba2a721e5d2802195356e1d7eed981a3b309219f67b8816d59ea5153271cb14ee7c78119cf56111461d000cddf47604c3552d037f187902aeafa1
  | 6, 1 => 0xfab5154af3451f34f2b5fc51f19ffd76f113fff8eac90ecfea5c762ae92a8a73e70c35d4de8ce774db122902d9eb2e74d44e2b65bfcbb69db76cdc37b5d9561aaf7d30c8ad651213ad29d428
  | 7, 0 => 0xfbd7eb90e1556d90dcbec5d0d69f8b30cd582ae0c56ccd00c51f0e90c33e2950be626c50b9cd77b0b57c2f90b5267ab0ae507220ad0f4b90ac65b250a91bd830a5779500a3ba75e0a3627780a33c4030a106d070975d7d20944c5ab08ff991c08ff05a508b5a2c8087bc6d5085d631f0854b334084304f0083d211707afb533076ca8b506b831c806931115067b72fa060dadcc05fab790059c0ea3056c0a580562d82e04f27c6e04bc783904b784ae04b67adc049c212e0488472a045ad592039fdf87039d8bc8034829b802d6b59702af43b60285c8da01c0a2e701bd7907017a50080126197400fe0bba00ddacaa00d8554d00957acb005c1ca100162e73
  | 7, 1 => 0x1cbdf5551cbc460c1caf01861cadccc41c58d3871c1edb651c1b4f211bbca6341b7925b01b4ae3291ae869901ad7126d1ac2fba41abab8251a8938d41a7d1fc81a1cd7b01a156fdb19f698881931313f190d62d619011df91874ded0181c0ca3180d0108175808f017115e6916ebb48e16db87d516658c1a166030cc165ad6cc163044fe1625dedb160187df15fa42c91557faf4152e33751525feb914260f3d13b00445137d159a13525e14134569fd130fd46b1297dbf81288ee5b127d7f6312694c9c124f981e124acf1412468c3812373fbc12344f221217d218120d0f3e119b4df51184775f110d860010e7060f10b7f35f1014415a0ffd77280fd0eae9
  | 7, 2 => 0x2e2d98992e17c79a2dc2b55f2d9ef2452d3c4e342d3b36c72d36a8552cf997152cf1b2a32c76e7bc2c46766c2c3c23272c0e6a0c2ae324b12a06d64b29ab40a12931c0292922ed2828f7221728a985ec289e16f42891e9e228727a44283e128927e6ad5c279ef905279bda7726cf67d3268b5817266796a2264359e62636069325d873bf25c134f625b09a1425952790256d331d24510b1c23f4142323daf1f323c3d3e623bd7fd623aa1506238c1e2823622185234d752522ee679722e2f89f225358f3222105b121f97daf21811b9d20e55250208cfc25201ce9d31fd811c61f4709081f0ebbb21f0d534a1e9c7e4d1e1524071db1811b1d7eed981d5ce725
  | 7, 3 => 0x425cbab841d1236f40bdba3d405a00c33fea01423fd77e7f3fd7371e3f81091f3f61959f3f4384b93e9706b43e5784fc3deb313c3d7fd1de3d53b7463c1d729a3c1464d73b8dcaae3b8824803a6dfa2b3a15bdcf39fd135939eef4e7399a680e398866643981a120393e2975393070e13927368d390a1faa3804dfb937ed4d1737e5cc9b37246ae436e9b4de36a54b3236633b5d3652973f35d2ac593582d567352a8abe34fd8f9434f5a8ff34ee810e343e2e1c3435bb9833a2557d326d855932607e9c323d584731e4767f318162f630e893b330cc821c30be63353043c9652ffdb8462fbed9f72f45eb3b2e7a9d432e51cea52e44bd4a2e30869a2e2f91cb
  | 7, 4 => 0x56b3893556675b1955d71e3d55cf124055c1e828553825295476faa35442c4755432c2115422d80d54101a5e53fe502253f4d42853ba1c8253ab03fa52f5349d52e70f8f529eb8125258715f517586c7511a28bf50c727dd50a8957350636c5f4fd0fd9e4fc893494f369fa44f3155844dd2f6ac4d5727714ce1574a4cdeec904cd089404cafc42b4b4b224f4b0b215c4b01ae4b4af7ca634ad4bf8d4a80849f492c378c48977e17487a7262480d3d3747bc7a9a47b8accd4723f69447227eea45cebaee459acc52459003fa4536b55c449cab7f446036eb4405252043dd4b3943c3903843c02be143bbe51b4345d1d14345535f4316f3cd42bf322f427d6d00
  | 7, 5 => 0x6889e0736810f87c67bbe75367ba188f679e922067886c83675cdf696706b16a66c92d04662ec6246602c52a65cee4de6570d9876501af0364cfb05663e0daa363c01e07632f3cb562ccf2c4629bae856296de486201cc4d61b8fef36105ed176101f15c60c7496560938e435fc444005f4ccf1d5ef28c9d5eeead255e2af37d5e21f32a5e0501665ddd122b5d8215b45d81b6995d448e255d378f395d2738d75c8581a55c42c0595c240b335c19f3645bfa40e15be9bf4c5bd7019d5bc1c96e5bbb63e35b5ff20c5b0e02335a3f1ea55a25d20559fde2ca595a8fb558b5ee0f585f81d55821f3d6581dde97579bba2057896fd057836091571f670657070c4f
  | 7, 6 => 0x7d4e079d7cf068a87cee6e4c7caee35a7c8e66227c4e2c1e7b4e07a07b2246947a8977857a6cb7da79a807f878af36c178975718788bfb44785591a8784cd0287825b27277e914aa77d7ebe677b1e1af7756b3d076bc47ef76b425d47610b7967609b9cf74a1b22b746f70fc746a552e74229c8073a2ad45739049497378819a731dec5972f0c8e172f059f372bce2ca729ab36a722e46e5722a8a6e71809d01717cb6c0716e49f37168e67070e818fb70abd6ca70a254b3705096566feafa706f61bd9c6ed685a06ed607c66e295eb96e0e64b46d0f56f16d069cc06cd6c8606c85ab036bc734426bbfb3af69fc764669673535691b674b68ca457668c92074
  | 7, 7 => 0x99eba47299d39a8b993fbe539907b8ee979656a296908a20962322f8956579cb95567c7d94d70d1d93d14b0e93455bfa9254013c923e8a8f920711b691c827d0919a97cf915194519117501e9113a2ba9110daea8faa386b8f7661298f0e14ce8f0d1f5a8eec82708ec5d16a8deb1aab8d391bff8d31ab898ce6217b8cb4192a8bcf54e98afb01f28a6c67b3898d9a64896d434e88d4e9c9882df26787f7e5ee878ee184875bf53f8746381b868ac88b85b558cd859142d484d1ef8584a2a97384677fe983bdb7d78366f5eb832734518293aa7e816145a28159c9f0812d36fe80699b787fa386e27f34ac6f7f0d5c5f7e36f1407dfe23147ddaa5077d58310d
  | 7, 8 => 0xb398956eb374fb76b2e488ceb252dd0fb1d6f7a8b1c24a7fb1a32fb5afc067caaf7d8e39aef18a41aedcd46bae9c7476adc0bf04ad6fa7bbac124d99abfd1f61abc2f57aaafa63baaa497874aa06d6bfa9cf8fa6a9430d46a8dd8e65a8b2df49a7d3d57ba6d67604a696b787a640357ba616e4bfa5b44f89a596f8baa51e3323a5131d6fa4f402a5a4d3afe8a4a96a1da478b6a8a46ae2b5a2d4b0bba279b444a23591f7a20e0a97a1d88848a17419bfa0fc0317a00a0aa49f473ef19ef5815a9ee8402f9e57715f9e522e459e103f359dbfc3e49d8c6c6f9d693aad9d4c36309d1992669c5450049c2439539c115c8e9bab27c59a76712c9a757b5a9a71029c
  | 7, 9 => 0xcb82671bcb503a95ca82e4d1ca76502ac952a32ec87414b8c7ffeebcc7f433a2c7c348a0c7adb006c7699c7ac6db6c58c6adc326c61e73d1c5ce7ccec5a1e9dcc57678aac49e94e4c48290e4c4484cb1c439c78cc3cfae4fc3545502c21db6f2c1ef4465c19b879fc1816788c17a63ddc1031900c041c7fec03691f8bff9f808bfcc71d9bfa77781bf0d2c90bed35d5dbe6838b1bdb64b1ebda6d551bd339cbebcdc24c8bc2fee86bb907953bb3418a8ba389469ba307dcfba2541ddb9b17a84b98de3f4b9470a4ab93a8390b8d73c9cb89c9b0fb89a4bd5b8326cf4b7abe818b7599c14b739b4d9b6fc544cb5f54fdfb5a4d64fb4f05d68b4e29900b3a760c3
  | 7, 10 => 0xe9000c28e8df9593e8cc06c2e8a753b5e87e4c4ee8439837e7c77049e716cb7ce6f9e90ee6d02b6de65905a8e603d098e5e8cc9de58d0fc5e44420c6e4428f14e3d9d697e3d1af63e3b596d1e10285b9e0cf0ae9e0860f6ce02ea024e01c9ac7dfc449d7df6a9961df281c36dd515f9add33be28dd1950dedc7605b3dbef145fdbc2816ddb8828b0db640746db0b6f7cdac952a4d80ace98d7b762f6d786c149d76134f7d74b9fccd723b091d6ecf6dfd5cb5d14d5858dc8d4f9c91cd4aa0c68d382c7acd33df032d31eb0b6d18d3e2ad0e8f49cd09f043ed06336b0ce85770ace229952cded8847cdb430fbcd679067cd3d5fe9cc493475cc3dd6abcc15e770
  | 7, 11 => 0xffdf9f6aff9076e3ff6babe3ff49b02fff002d24fde618fefc09642efbec77adfba17b77faecee6ffaa06856fa73d564f9fde3c6f906bdb1f8be94e6f8b10098f8a2bf48f84907b6f783d16bf766e720f6be1b59f6a6a6fdf494a606f3e928d1f2ee2e0bf180fe26f06e3af4effe0a6fef660c43ef505835ef411704eeaa9cb3ee7b899dee5ea42fede010e7eda1b045ed279227ecbb661ceca061deec007132ebbf6fd7eba62559eac73b67eab87239e9a35f3de96eb876
  | 8, 0 => 0x13741cbf13172ba7127e0843121250461203cd3d11f56dd811aa665d11984aaf113370611088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e1ba54d0e0815b50dc84fe20d82bce40ce9471e0c96cc030c773f860c0d30c80bfe0a830adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565089092cb084ce4640833f081082f42f207db97c8074f518406f85203069910f8068a022605dedabf053879fc04f8aa7204d9263804c06354048b09aa0449746d0437229603c5ab72030b9f2e02b2e7c002b1b26b029f3d0302364b0c02211b0c01dbcf08012c9525011ae94c00e490f200e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x2dc2dfc42d964cd22d8ab2772d85324f2d4e2c012b7606152b6edaf12adb030f2a709c152a4383fa2a2e847a2a03bd0c29c14690298a64c92946da27292cd5a028f77bf628c111d327b71d742770017727335ae826e82b012629e4ba25c7729b254a64ef24ebbc022406283b23d66c0123c8f7f123ba19b023511c7e2337f35b22e9472922e2f89f22cbe4a522a83ace2272cfa3224ab559209f67771f6c42e51f598dcd1f233dd11e1f0c7f1dedaf2f1de9b2d51d29cf891cb620801c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a3c9bce194af0fa18f69717182316f117d0b1b8165c07191526407d1424fd2713f1825713a0aeff1398ef50
  | 8, 2 => 0x465611ed462e36a1460f7327455186bb44cc331244bce07c43007ac44273a13c4223348341a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f96d4a93f6bf1183f565a033f22939f3ef803273e26646d3d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523cc3a4413c82caf53c1a0eb13bef7fd43bec44403b7a38d33b772aa23b6203c23b26574a3ac240543a9b4ae03a93fdb63a5d6d8d39b58883392c4c5d391d2efe378e462f375cae67367490733665029135a63ddb357b370535758c3a353ad8eb351f28e73517af45346eef69340a2dc333fa8a6f3338a5e132624d2e321af5983157935130290db42efb36e42ee480802e1d54c3
  | 8, 3 => 0x64fe0ced64ea79b1640b0b2163e0daa363ce40ab632cf89862e4a82462e1516561ef8f45611f4c9560e283725f0070025ec4e5225dfdfb1f5d9313835d2be6265c99a7b05c45649658d9d4175843cc14583fe4dd5709eed657071c3856821911566fec93561f193b55802c5955432b30551bf51d54acda40547a381d53f2a6e153af9a6d5398c6f2530624a65288adbf528823fa520cb6185169f3c25146eedb50d3f8894fb656414f47666b4f3dc68f4f23b3f54ee79c974ddd2f934d625a1e4d4d1ae64d1f0d0a4d0926484ceeee9e4b8bd0864b1a6c944afeb5044ad6c4c9498803884982a83a487a726248729a8747aa86504732c7a14719203d4674aa7a
  | 8, 4 => 0x80bf2f2980a4cea98059a2528033a9f37fd0a08c7fc58d287f3218677eb1fcf27e5546467d7af2fe7cd1c3137cc8d37b7c35fc257b34b1e67a7d51517a73dcc57a72d5957a32246e79eed83c79925e63789c2ad6775fe21d7703944876f5200b76ce827376104223757c98e974202eff72de8bd972ddcc4d7265fc27724be98d71d9b716709f29e06ffb47d66ff842d26fe334a96fdfd4706fc23a426efb5b9c6def1a866d9071996ce1db266c3fb0cc6c2af9786bdfc9916ad2bbe86a9e9798687be4eb686b79bd6845dcd767c383356718f764670c27f966a83bea6673a3f3661c891c65ac0cb8659bd6d4658d4dec6589e6d0657e3cb165141a55650d0185
  | 8, 5 => 0xa854886da8249728a7b45779a7325707a641cd3da381d7eaa2bcd0bba1b7ccb99f9d36f59f7083209f665d639f1e214a9e87d3649e7fde839e6b37349d5b9bb69c5f7a039c2db8489af4a6149a64342499eba47299e605dd99d191d898a02c33988a940b975a855b960e6f8095a5e4029462b9ff93ed392e93bc194992e0a5cc92b76c1d92586433922391349193bfe8916cbbed9117501e90bdf752904481bd8f532f108f07ff298d9263128d8d8c8c8d6196138d217f1f8cac0e998c564a1f8af104c38aebb8cd8a80765f887d9a7e87d44ae6878f7c00878bfb77873e4523860986fd84515c6283cb0ce182bdd06b8245fc6c8162dfe3813494a080f86743
  | 8, 6 => 0xe052c65fe00c7aa9dd4e61d9dc400327d9ce1a0cd962ace9d8a058a1d72c1efbd702bf77d6069045d5e16ecbd5785759d56e1b5dd544fd3ed4faffb6d2cc32a8d1d1994cd0a04b2ccfa4eee7cf1e1ca8cd75390ecd087d4bccf611f9cb4cccc0cb0bf4d2caada87dc887f139c7b2b977c665ab70c5abd254c57678aac4fea445c35c2706c1c961a3c1a17268c11ea7c2bf932072be46a967bda79e73bd29a123bc493651bb3c7291bb314856ba7e6cadba193071b9a9397fb917cd8fb8d96746b89cf869b873dd03b6d8d75bb68da774b5f3d32ab2716118b1209a82aec60e88ae42d19aad8f2f48ac88f15aac0707d9abd1ae2fab80dad7a9dcb0daa87d0737
  | 8, 7 => 0xffa59132ff4ee851fe02d276f83aaf27f7e6f7f4f76ac41ff7022c30f50052a3f4ea3e47f4d53b27f425906ef2d2750bf2becd6af0ca0198f0c94cbff09d6ea6f0787967f02010b5ed4cb68ced407379ed235708ec49cb77ec02065ceb2abf7be9b49d18e955a311e7b46f4be5443967e4f1973be1f7d916
  | 9, 0 => 0xf98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faaa179779a31aba40a11191f47b9511f563e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x11c204d4300
  | 6, 0 => 0x91a80a1808501a350c04006a02840200350412006a0288a180b500a050c04006a00c40105350143010000c6a10000006350803806a9a86020a350143010a0346a180818d4050c05a80902860214354d43010000048081700d5350c0400601a840000460412000002c6a10000081350800000d1a8400d425414301000146a100324d4050c04000d1a84000635014301051a80a180848d4050c040c6a02860200104d4200
  | 6, 1 => 0x2302090000000240408006a9a840000350d520000000480810001a350800006a00440000048d42006a2180a180828d4050c04000d1a84001235014301e01aa6a18080000240408006a01440000028d42000a0346a18085099350c0400051a840000068d4200000246a10000041350800286a22a60200048d4200002302090000118104804006a08240014464d43010000000000f00d5350c04006a10240000068d4200
  | 6, 2 => 0x55350800006a02440000048d4200001aa6a100700d5350c04288c9a860200048d4200001a8801000501a350c06386a0286020035014200000306a100050d4434c05a809028603c0354d4301001a820900001181048003c6a02860200434d4200
  | 7, 0 => 0x3088a9008000000000400848244020002816201000000a080000d4048804006a20240200610c9201000000000200000000004000000000200029142010000c6a1008000003840000000000000000000003003280710080000000000000702c4020000000003000148290080000000000000000000a0000041100001a80a1008000a05080400000000020000000001000048a1008000000000c00001a82000000012100
  | 7, 1 => 0x6a0800000a35080400000000080000000004003088690080000350400000301c4020002812201003108a90080000000004000502840200018142010000000000001813208040000000000004310d2010021a09100800d8154804006a004402006341620100000000018000000001000001a82000000000001001aa6a10080000350400008c102400000000000500024011008001a35080000001a82000000000002
  | 7, 2 => 0x3188a900800c935080400032024020000000003000000908000016008804008c1024020000100100000000000080115450804000002c202000000000000212841008000000001400001a82000035006201001a80a10080000000014006a9a8400000004110000000070800000000000400c418a4020003816201001b00a90080055150804000702840200314c4201000000000200000204400000002c2000000000001
  | 7, 3 => 0x6a08000000018400006a9a840200454022010031a0b1008000002840000070244020003901201000006a08000000000008000000000a000180e201001a80a1008001205480400001a82000005914201000000000080194008804000000000a00000000040002c051008000000000c008282c402000000a1010012a6a10080180454804004210a402000581420100000000020000a0488040003024402000000e100
  | 7, 4 => 0x6a08000000000008000b0284020000000000001aa6a10080000000014000000000800058d4201000000000080000000004000000000a0045514201000000000080000048400000000c2000000006101002302a90080000300400000b024402000000000100000000008000a4548040000102200003601520100000000028000000000c00000000000000000001001a80a1008000004840000001a82000000000001
  | 7, 5 => 0x12a07100801801548040000000002006048420100000000000001a350804004c0aa40200028022010030864900800c5310804006481c40200018d4201001a88a10080000000000000002c20000000000020021886900800d4048804006a028402000000e1000001c031008000a304804000312a402000000000100000000018000035040000001a8200000000000100192031008000035040000000000060061115201
  | 7, 6 => 0x1a80a1008000000000800000000020045514201000004088000016454804006a80c402006210d201000146a1008000000001400c082c402000001210100000000008000e050804000000000600650c120100000000000000000000c000002c2000000000004000000908000000000000000900440200360152010030886900800120508040000000006000181420100000000008000000001000ca21a4020000000005
  | 7, 7 => 0x1c031008009505080400c682c4020000000002001920a10080000350400006a9a840200634162010022a8a1008000e048804004210a4020030416201001a80a10080000000004000000000200351142010000003080000d503880400001a82000040412201002304a90080000420404006a02840200000000010000c0910080000350400000000000a00000000010032a071008005515080400000000020036095201
  | 7, 8 => 0x3288690080000038400000501c40200460952010001486100800c90488040000014202000000e101001a88a1008019403880400000000000000002101000146a1008000000000400829a84020043002201002302a900800d4050804000500c402000008110000000000008000a008804000000000a003500220100000000028000000000000000000020000000004000000000180000000008000b0044020000000003
  | 7, 9 => 0x1b04a900800003504000000000002006010d201000326a10080041350800000000000a000180220100000000020018843480400ca00440200000000030000000000800000000100000000006006500a201000240a10080095250804000000000a004600a201000000000000181210804006a02440200068d4201000000000100181320804006a2284020035414201003188a9008018035480400001802000025412201
  | 7, 10 => 0x18000a058804000501c40200058d420100000000020010503880400000000060000000001000aa2a1008000035040000000000020000000001000000000100000000014000000000000000161000001c0a10080119350804006a02840200354122010002c011008000e00880400c082c40200000d410000000000028000a01880400c082c40200000000050020a031008018443480400000000040031402201
  | 7, 11 => 0x8000004840400051a8400004640e20100000000020000a008804006a9a840200634162010001c09100800000000140082a084020000000001001a80a100800d4454804006c02a402000000000100000030800000025040400000000020000000005001a80a100800000000140000000008004250820100000000020010c05880400001a820000000000010001c8a1008005500880400050284020045514201
  | 7, 12 => 0x200181320804000a22840200000d41000000c0110080098154804006a00440200028142010000000000800d4008804000000000000414142010018a0b100800d4050804000000000800650c12010000000002800000384000000082200004310d20100000000008000000000400609a8402000000000100000000008000000001000ca01c4020002812201001a80a10080000018400000008220000324c8201
  | 7, 13 => 0x2c011008000000000c000000000000000161010001409100800d405080400000142000003915201000006408080012050804000000000a00048022010002c2a9008000035040000c418a4020060484201000000a0808001a350804004c9a840200000d4100000006a080000d4450804000001c2000000000003000146a10080000350400000000000a0036006201000006a0800001603880400c682c4020000000004
  | 7, 14 => 0x2c6a10080000000004000000000200000411000021201100800d4008804000000000200360152010001c01100800d4048804000b02840200631152010031a0b1008000000000c000000000600000d4100000000000280058254804000010220200038c1201001a80a1008000000001400000142000002816201000006a0800018105880400000000000046095201000000000200012450804000000000a0000000003
  | 7, 15 => 0x708080115048804000500440200650022010012a4a1008018445480400001a82000000012100001302a900800d40508040000102200006500e2010002c09100800000000040000000006006510d201000000b0808010c4348040000024202000001610000014869008000000000400861a84020002802201000000b08000000000004008a828402000000000400000000018010d008804000000000400028d4201
  | 7, 16 => 0x200000000004000b0044020035014201000006a08000000028400000501c40200058d4201002304a9008000040040000608244020002815201000000000180000000000000000000a000380220100000000008000000001000c082c40200354d4201000000000280000350400000000000200610c9201000140310080000038404006a028402000000a100001b04a9008018132080400000000040000000003
  | 7, 17 => 0x2c0110080000204400000502c4020035114200000000b0800000000000c00000000060031406201001b00a90080084214804000000000800068d42010019264100800d4450804000001c2020035002201000000000100105410804006a028402000000a10000000000028000000000000c682c40200028162010000000000000164348040000000006000480220100000000028000000000800072184020000041100
  | 7, 18 => 0xb0800000035040000000000040036095201000000a0800000000000400090044020000000003001302a9008019400880400000822000000000003000000000000000058400000000420000000000020000000000800d40508040086028402004310d20100000090808000e0588040000000008001540620100000000008001605480400001a8200003501420100000000028019443480400ca1824020000000001
  | 7, 19 => 0x3188a90080000000004000000000200000d4100000000000200000000000000000000800000d4100000006a0800000000000c00001a8200003641220100000000000000004840000001a820000058d4201000000b08080000008404008621a4020043012201000000000080000000010008c9a8402000380220100000000018000035040000000000020060416201001a8091008000a01880400000000020000000005
  | 7, 20 => 0x1c0b10080184454804000000000200000d4100000006008000194304804006a9a8402006510d2010031a0b1008001604880400070244020040416201001a80a100800d443480400000000020035014201001a80110080000000008000010220000000d410000192641008000e35080400c682c40200455142010020a821008000000000c000000000200000161000002c0110080000048404000b0284020003814201
  | 7, 21 => 0x3020b1008000035040000ca182402006048420100000000018001a350804000500c4020035114201000006a08000000000004006c12a4020000000003001a80a90080000240408000b1a84000035014201000000b0800000000000400ca004402003501220000024011008000035040000000242000000016100002306a1008000000001000c682c40200000d4100001a80a100800d500880400ca21a402000000e100
  | 7, 22 => 0x6a080000000384040000000002006341620100000000008018c454804000b1aa402000000e100000000908000084214804006a02840200000d4100000000000200181058804000b0284020035012201001a80a1008018c45480400001a82000065412201000000000100000000000000b1a840200001001000000000001801193508040000000002000390d201000240a10080000000000000700440200000d4100
  | 7, 23 => 0x2c20200650c120100000000008010d050804000001c20000000000010001c0a900800163508040000000000003501420100000090800001604880400000000020064416201
  | 8, 0 => 0x1410100000000020000000000400000aa202000000e10100000050808000000001000000000020000000000000000000000000018404000000c2020000000000000000000100000434404000019020200000d5101000006a08080000404404000000000000000000000000007080800004104040000024200000000000100000000008000001840400002182020000000003
  | 8, 1 => 0xb08000000018404000012a2020000114101000000000200000000000000001420200000000040000000000000000000080000202202000000000000000000008000003840400000000060000041100000000000200000104404000000c202000000610100000848808000005840400000000000000012100000008a8808000032040400000242020000000000000000708080000058404000001c2020000085101
  | 8, 2 => 0x508080000018404000019220200000000040000000000800000084040000014200000001210100000050808000000001400000282020000000004000000a0808000000000c00001082020000016101000006a08080000008404000000000800000c1101000000000080000050404000000000a0000015101000000b0808000002840400000000080000000000000006a0800000000840400001a82020000115101
  | 8, 3 => 0x5840400000000060000000000000000000200000324404000000000a00000d510100000090808000005440400001a820200000941010000007080800000000040000000008000001210100000090808000000000000000000000000016101000000a8808000021040400000142020000101101000000908080000000004000000c202000000000000000000028000000000000002182020000000000
  | 8, 4 => 0x200000008404000010220200000d4101000004088080000104400000000c202000000000400000000008000000000c00001a82020000000000000000000080000000004000002c200000009510100000050808000000000400000000020000016101000000908080000018404000002c20200000d5101000000000000000454404000001c2020000000005000000000200000424404000020a2020000000005
  | 8, 5 => 0x18000000000c00000aa202000000000400000648808000000000400000000080000108101000006a08000000000000000000000000000000040000007080800000000000000000008000010410100000000018000002840400001a820200000000010000060880800000000040000028202000000000400000000000000002840400000000000000041100000000000280000000014000002c2020000041100
  | 8, 6 => 0x70808000000000c000000000600000061000000000001000004144040000000008000000e1010000000000000003204040000014200000000e101000004288080000304404000000000200000000050000080880800000284000000000008000000000000000030808000020440000001a8202000010c10100000000008000001840400000000000000012101000006a88080000000000000000c2000000000000
  | 8, 7 => 0x8000005040400000000000000000001000006a08080000008404000002c20000000141010000000002800000384040000000002000001210100000868808000000001400000000020000095101000008608080000350404000000000a000000e1000000009080800004504040000004202000010c101000000000000000350404000021a202000000e101000000b0808000000001400000142020000014101
  | 8, 8 => 0x6a080800000000000000000006000001210100000000020000000000000000000080000094101000000908080000000004000000000a000000e101000000a8808000021040400001aa20200000d4101000000000080000000010000000000000000c9101000008a0808000002840400001a820200000000010000000002800003044040000210202000000210100000000018000000001400001a82000000016100
  | 8, 9 => 0x70808000000000000001022020000041100000000908080000048404000002c2020000000000000000000180000000000000002c202000000e10100000000000000003840000000000000000000004000000508080000450404000001c2020000105101000000b08000000000014000020a202000001210000000000028000000000c0000000008000010d10100000640808000000000c000001c2020000085101
  | 8, 10 => 0x508000000354404000012820200000d410000000050808000004840400000042020000016101000000a8808000021040400000282020000002101000000000080000420404000000000a00000000010000009080800003244040000000006000001610100000050800000045440400000000000000000000000000a0808000000000400001a82020000000000000000000280000000000000000000a000000e100
  | 8, 11 => 0xb08080000008404000001c2000000016101000002a08080000204404000022a20200001141010000000000000000484040000000008000000000000000000000000000000c000000000800000d4101000000000000000000000000000000600000c8101000000708080000048400000010a202000001210100000000020000035040000001a82020000000000000000a0808000000000000001a82000000000000
  | 8, 12 => 0x6088080000058404000001c202000000000000000000000000001840400002022020000000003000000000200000000010000021820200000d4101000002a88080000250404000021a2020000000000000000908080000000010000002a20200000841010000003080800003244040000000002000000000100000000000000005040400000000040000002101000000108080000350404000001c2000000016100
  | 8, 13 => 0x90808000000000c0000000000000010d101000000000080000008404000000000600000d4100000006a0808000030440400001a820200000000040000009080000000504040000000002000000000000000000000000000001000000282020000101101000000b0808000000840400000000020000002101000008a0808000005840400000000000000000000000000908000000058404000002c2020000000000
  | 8, 14 => 0x282020000000000000006a0808000000001000000242020000000001000006a08000000000000000001c2020000000001000006a080800000084040000000000000000000000000010808000005840400001a82020000012101000000708000000000000000001c2020000012101000000708080000104400000000000a0000085101000008a88080000000008000002c2020000000000
  | 9, 0 => 0x800000000040000000000000000000100000000008000000000400000000020000000000000000000080000000004000000000200000000010000000000800000000040000000002000000000000000000008000000000000000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 107 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 107 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_736 : ∀ i, 736 ≤ i → i < 741 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 736 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 741 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 429 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 429 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340277109736209993767269215758138212352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104669__k11_aux

theorem PEqualNP.Outside.V_meta_104669__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277109736209993767269215758138212352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277109736209993767269215758138212352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104669__k11_aux.upper, PEqualNP.Outside.V_meta_104669__k11_aux.lower⟩
