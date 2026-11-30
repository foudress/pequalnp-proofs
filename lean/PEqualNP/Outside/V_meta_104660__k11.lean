import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104660__k11_aux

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
def goal_94 : Nat := 0xfcf0c0c0fcf0c0c00000000000000000fcf0c0c0fcf0c0c00000000000000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffcccccccc000000ff00000000000000ffcccccccc000000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffeeeeeecc000000ff00000000000000ffeeeeeecc000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffaaaaaf0f00000ff00000000000000fffaaaaaf0f00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcccccfcf0c0c0ff00000000000000fffcccccfcf0c0c0ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffeeeeefcf0c0c0ff00000000000000fffeeeeefcf0c0c0ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (20, 84), (22, 86), (26, 90), (28, 92), (30, 94), (66, 70), (68, 70), (68, 84), (74, 78), (74, 90), (76, 78), (76, 92), (80, 84), (82, 86), (82, 90), (88, 90), (88, 92)]
def r1sG : List Nat := [6, 14, 20, 22, 26, 28, 30, 66, 68, 68, 74, 74, 76, 76, 80, 82, 82, 88, 88]
def r2sG : List Nat := [70, 78, 84, 86, 90, 92, 94, 70, 70, 84, 78, 90, 78, 92, 84, 86, 90, 90, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [83882193605702, 90487618422356]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7c07cc78e40cdbcc66dfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7ce78e53dfbdceedfffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
def pairsG : List (Nat × Nat) := [(24, 56), (26, 58), (26, 90), (34, 98), (40, 56), (42, 58), (42, 106), (48, 56), (50, 58), (50, 114), (66, 98), (74, 90), (74, 106), (82, 90), (82, 114), (88, 90), (88, 120), (96, 98), (104, 106), (104, 120), (112, 114), (112, 120)]
def r1sG : List Nat := [24, 26, 26, 34, 40, 42, 42, 48, 50, 50, 66, 74, 74, 82, 82, 88, 88, 96, 104, 104, 112, 112]
def r2sG : List Nat := [56, 58, 90, 98, 56, 58, 106, 56, 58, 114, 98, 90, 106, 90, 114, 90, 120, 98, 106, 120, 114, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [46292404953656, 55088632193592]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x28c6e62a
  | 4, 0 => 0x272b0508
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400001414000014140000141400028002800280028002800280028002804040404040404040404040404040404a0a0a0a0a0a0a0a000000000000000141414140000000014141414000000028000000280000002800000028000004040404040404040000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x4634
  | 5, 0, 0 => 0x2d635
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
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
  | 0, 0 => 0x31e3873661dc07f6efff003e03f806001c07c00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ebb7b6e7dd6ff6efff933f57fba6a6dd6fe4c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccccccccccc0000000000000000cccccccccccccccc, 62)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (34, 98), (35, 99), (40, 56), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (65, 97), (66, 98), (67, 99), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 90), (88, 120), (89, 91), (89, 121), (96, 97), (96, 98), (104, 105), (104, 106), (104, 120), (112, 113), (112, 114), (112, 120)]
def r1sG : List Nat := [24, 25, 26, 26, 27, 27, 33, 34, 35, 40, 41, 41, 42, 42, 43, 43, 48, 49, 49, 50, 50, 51, 51, 65, 66, 67, 73, 74, 74, 75, 75, 81, 82, 82, 83, 83, 88, 88, 89, 89, 96, 96, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [56, 57, 58, 90, 59, 91, 97, 98, 99, 56, 57, 105, 58, 106, 59, 107, 56, 57, 113, 58, 114, 59, 115, 97, 98, 99, 105, 90, 106, 91, 107, 113, 90, 114, 91, 115, 90, 120, 91, 121, 97, 98, 105, 106, 120, 113, 114, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [56192455565880, 98180408686682, 98041677363297, 114672830931298, 82580063991898, 46292421796152]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd47ffa25
  | 5, 0 => 0xe7ebc71db81a29bbb16fee4568678ce46159aa31586ca2c443303f352375f6f9
  | 6, 0 => 0xf224e3d8d717d1f4c71ce7d492263c09599af9dd569c0c2d41e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ce0e0e0e0e0e0e0e0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f00000000f0f0f0f000000000f0f0f0ff0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a30303030303030303030303030303030000000000000000f0f0f0f0f0f0f0f00f0f0f000f0f0f000f0f0f000f0f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x219e453d2145329c45b32195319a45329485376105325145
  | 6, 0, 0 => 0x321945b3761963769486376514637219467619e463719f463769c46
  | 7, 0, 0 => 0x3761946
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0ff807f003f1cf07c00fe3f00cffffefdfeffffff800000ff00007fffc000f00000003f000f7b78f1bc00cfff800000
  | 0, 1 => 0xe30f83ff01c000ffff80003f00fce6e6cd7ffff084870e430000007fffffff0fffffffc000cce6e6cd72000f7b000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0ffa87f563f9cf57c2bfe3f6fdffffefdfeffffffd4a9e8ffaad7ffffd790f5282b563f4a5f7b78f1bc6fdfffd4a9e8
  | 0, 1 => 0x630a83d401c0005528000028b5fdeeefdf7fb5a084870e430000002b56176f0ad7d4a9c025cce6e6cd724a5f7b50a1a8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x79682aa1
  | 5, 0 => 0xe8186fb191cfd92f7055c0c70efc94ae
  | 6, 0 => 0xdf0605d77dacd9be60d528e800801e3f
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10100002104021010200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x95
  | 6, 0 => 0xff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (24, 56), (25, 57), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (37, 101), (40, 56), (41, 57), (41, 105), (44, 60), (45, 61), (45, 109), (48, 56), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (65, 97), (68, 84), (69, 85), (69, 101), (73, 105), (76, 92), (77, 93), (77, 109), (80, 84), (81, 85), (81, 113), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (100, 101), (100, 116), (104, 105), (104, 120), (108, 109), (108, 124), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 21, 24, 25, 28, 28, 29, 29, 33, 37, 40, 41, 41, 44, 45, 45, 48, 49, 49, 52, 52, 53, 53, 65, 68, 69, 69, 73, 76, 77, 77, 80, 81, 81, 88, 88, 89, 89, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [84, 85, 56, 57, 60, 92, 61, 93, 97, 101, 56, 57, 105, 60, 61, 109, 56, 57, 113, 60, 116, 61, 117, 97, 84, 85, 101, 105, 92, 93, 109, 84, 85, 113, 92, 120, 93, 121, 97, 101, 116, 105, 120, 109, 124, 113, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [49603875525688, 84787710736468, 84856160925793]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc0007fff00e03f807f00ff1e3c7800fcfc19807778e2f300336ee6dbcaffffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffea4cffff5cf53fb37f6cff9e3c782bfcfc5995f778e2f32af36ee6dbcaffffffd493a3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (20, 84), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 98), (38, 102), (40, 56), (42, 58), (42, 106), (44, 60), (46, 62), (46, 110), (48, 56), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 70), (66, 98), (68, 70), (68, 84), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (80, 84), (82, 86), (82, 90), (82, 114), (88, 90), (88, 92), (88, 120), (96, 98), (100, 102), (100, 116), (104, 106), (104, 120), (108, 110), (108, 124), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [6, 14, 20, 22, 24, 26, 26, 28, 28, 30, 30, 34, 38, 40, 42, 42, 44, 46, 46, 48, 50, 50, 52, 52, 54, 54, 66, 66, 68, 68, 74, 74, 74, 76, 76, 80, 82, 82, 82, 88, 88, 88, 96, 100, 100, 104, 104, 108, 108, 112, 112, 112]
def r2sG : List Nat := [70, 78, 84, 86, 56, 58, 90, 60, 92, 62, 94, 98, 102, 56, 58, 106, 60, 62, 110, 56, 58, 114, 60, 116, 62, 118, 70, 98, 70, 84, 78, 90, 106, 78, 92, 84, 86, 90, 114, 90, 92, 120, 98, 102, 116, 106, 120, 110, 124, 114, 116, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [59503858573880, 81829199238214, 118876881172564, 97076667365466, 81829602415686, 81561936869474, 90289713068122, 50707632380472]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 9
  | 6 => 76
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff96aa5abf4c5133bc8c8eaab9c2b6415efb8b9840f554b63fc7508d33e2b03302bff9f7
  | 6, 0 => 0xd53f521ed37497c9d2f2f7e6d13923f7b9965a73b08fb199b07a5041affe837badb1ba19ad722658abe7c392aab263cfa91deb29a7e88b66a419e321a2731a4e9d91a31097485f95950589cf8eac80a88894dcf88870eb7686a2d2a27cb03c9e7bebb8af78a8109f74fd9582721a0e6b6be1709760b214fe5de9309559c88df759a58de3576f6dfb556cd20e5204903b4f3ab7d24c3355634b8d86624b190a204900c2cb47d0e34d392b951837c11af0365b98903391c027321fc6b12f2285752ded25b22cc3c19829f9e92f2863fb7d233de51b2208855820b6c2f51c041e2e17bcb80916aba0df149880960bd32a630794ed70065f8dad055a1b15029042ac
  | 6, 1 => 0xfdfd1678fb022fcef14685faf0da0ac0ef1d8f74eed5a2e6e6e15570e28b4b38e0379701d7e49649d6936ff5d55e1032
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26c9dcc0d1c4b9451abe7047f6a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc8ed5037677c76deb74fd9582743552236b3ea21163fab46e635d6ed160b05f564900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af232faee1db2cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aa00015554000155540001555400015556222222222222222000000000000000011111111111111115555555555555555aaaaaaaa00000000aaaaaaaa0000000155540001555400015554000155540002a802a802a802a802a802a802a802a8050505050505050500000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a15554000155540000000000000000000000000002aaaaaaa800000002aaaaaaad0505050505050504040404040404040aa000000aa000000aa000000aa00000141410101414101014141010141410102222222222222222222222222222222255555555555555550000000000000000
  | 0, 2 => 0x88888888888888888888000088880001540110015401100154011001540110028282828282828282aaaaaaaaaaaaaaad5005555550055555500555555005555aaaa0000aaaa0000aaaa000000000000000000000000000155555555555555548888888888888888888888888888888d5554444555544440000000000000000
  | 0, 3 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0154015401540154000000000000000002a2a2a2a2a2a2a2a000000000000000044444444444444445555555555555555aa00aa00aa00aa00aa00aa000000000014141414141414141414141414141416aa800002aa800002aa800002aa8000055555555555555555555000055550000
  | 0, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0154014001540140015401400154014002aaaa2222aaaa2222aaaa2222aaaa22244440000444400004444000044440000aa88aa88aa88aa88aa88aa88aa88aa8910011001100110011001100110011000282828282828282800000000000000011111111111111110000000000000000
  | 0, 5 => 0xaaaa0000aaaa0000aa000000aa00000001540000015400000154000001540002a802a802a8000002a802a802a80000044444444444444444040404040404040aa00aa0088008800aa00aa00880088011111111111111111100110011001100002aaaaa802aaaaa802aaaaa802aaaaac4444444444444444444444400000000
  | 0, 6 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444aaaaaaaaaaaaaaaaaaaaaaaa0000000155555555555555554141414141414142a802a802a802a802a8000002a80000055555555555555554444444444444444
  | 0, 7 => 0x155555555555400015555555555540002aaaaaaaaa802a802aaaaaaaaa802a8055555555505050505555555550505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x32cf25050cb3ce154204d00550c22c0154308130550cb289214308700550c118015440c20405
  | 6, 0, 0 => 0xc2247200608125a34860c22c968860d904f248648304f24660c124620060d804f24e60c204f5c860c258f24865520c204960c250f24860d304f24864830813d160c205120060813cd20560c22cf2056
  | 6, 0, 1 => 0x308100550c205a20560c28cf888604f24634860cb3c918860c204922161030813c860c204f22064830813c960c27cf25e60c204f25d67030813c860813d134860c22cf44860c26cf248648308f2476
  | 6, 0, 2 => 0xe52cf24860c204fb0860c2acf24860c204fa8860c23c720560c205168860c23c9a4860c13c6205648308124060c204fa0860c22cf24860e72cf24867120c204f60c298f248608f24734860e504f9086
  | 6, 0, 3 => 0xcf24718860c204f44860c1bcf24860c23c9b8860c23d11c860c204f38560c2b4f24860c225a1c860c13d118860cb3c920e648204f24d608124d200648308b3c960c22c920060c125a18860c204f2056
  | 6, 0, 4 => 0x48308125a60c23c91c860c2c4f24860c204f25060c13c918860d43c918860c2049005654308124860c204fc05608b3c934864830813c560c20480056
  | 7, 0, 0 => 0xd80813c921c39c204f24870c204f25121c04830813c960030812480183d8204f24870c20753c921c30813c91887d030813c921f30c204f24870c204f24815c30813c91c870c28c13c921c3081c8f24870030813c921830813c98887
  | 7, 0, 1 => 0x30813d121830813f0248700308125a21920c204f24870c204f26421c30812cf24870030813c8158309f04f24870c204f24839f90c204f2487e030813c921c394204f248700204f24d21800c22cf24860c2dc13c921c30813c921e7
  | 7, 0, 2 => 0xc23c91c8600304f24621ba0c204f2487
  | 8, 0, 0 => 0xc204f2486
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
  | 0, 0 => 0xe1c783ff8180d1fc07fc07f80300071cc000000fff8e33ffffffffc0003fff800e03f803f807fc1e387c007e7f21980630000000
  | 0, 1 => 0x1980633c7178fe03f800000000003fffc0007ff198063306160b00380000007f00000003c6178f00071cf36de6bffffffc000000
  | 0, 2 => 0x71cf30066800381c006c7f21980633ffffff1ff87fc07fff3e03f803f800000000003fffffffff8e30c92194e03f9cc000000
  | 0, 3 => 0xffffffc07e7f21e387c000000019877fc00000000071cfffffff1e387c007e000e67f9cc38e8700038003c007fcffffffff807fc
  | 0, 4 => 0xfe3ffc3ffe7fe18386000707f2e03f9cffedfff00070033006681e3f7cf37fffb00001c006c662e67f9cc000000fff8e30000000
  | 0, 5 => 0xe03f8000007f0e007803f8000c1e3800007e7f000071cf06160b1e001c007e66200071cc06c662ffc7ffffff80f00071cf36d800
  | 0, 6 => 0x1fb87f3c7f7fff9bfe33ff17ff19877fff7dfefffc71cffffe6bffffffffff800fffffffc7178f1e387c00007f0fffffff36de6b
  | 0, 7 => 0xffff803fffffcfff87c3fffff2ffc0633ffff8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x61c583ea0180d0ac035c0498032acf3de249c4bd530c21db63b4ffe410bfffab0f53fca3fb67fc9e3a7c15fe7f25991e7684150f
  | 0, 1 => 0x5991e77c7178ff53fca2a0054c001bef400054f5991e7786170f943a4815b67f05991e77c7178f2acf3df36de6bffffffea49d4f
  | 0, 2 => 0x2acf3df36de6b9e3a7c15fe7f25991e77df77bf9efa7dd5ffff3f53fca3fb67fc00000015b62b0d530c20c92194ffffffea49d4f
  | 0, 3 => 0xfffffffffffff9e3a7c00485427bdfffea49d4f2acf3df7ffefb9e3a7c15fe7f2a66e18838e870d53bca3db67fcfffffffffffff
  | 0, 4 => 0xff3ffe3ffe7fe9c3a6c15f67f2fffffffffffff200f083324668beff7df7ffffb0a0a3c116c662a66e188208840d530c20800104
  | 0, 5 => 0xf53fca3fb67fc6105822a0000c9e3a5815fe7f02acf3df269e4b9e2a3c15fe6f22acf3df36de6b6bc5b7ea4980f2acf3df36de6b
  | 0, 6 => 0xdfbbff7dff7fffdbfef7ff77ff7bdfffff7dfefffef3dffffefbffffffffffffffffffffe79fcf9e3a7c15fe7f2fffffffb6df6f
  | 0, 7 => 0xffffdabfffffcfffe7cbfffff2fff5f7fffffbf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 59 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 59 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 59 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 59 then wireAt i else 0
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
  | 5 => 6
  | 6 => 27
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd629357cc08c36b68093199f6ac47f5759a58de34e7ad32a
  | 6, 0 => 0xe399ed5fdd1fa5e3cf097fc5cbfa0de6c9dcc0d1c44f0aa1c0e5ddb8b71210b9b6213bcdae5a0ed78f6d3d2b8d5c9d228329b9df7829dace77c76deb74da41bc6fb17db66eb8eec46806fd8b58ea547c4d2160bd47cb63083238b51c24ddc6891f376cbd14e06d240114de3f
  | 7, 0 => 0xffa47019ce630649caad8994afb03a38a95904f991edaff88a8e20287d9312505f4485972ebb9d3527880699
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x84100000000000042020100100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9248
  | 6, 0 => 0xe36da4916da49b6db4da
  | 7, 0 => 0xda4936d3
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 78), (15, 79), (20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (34, 98), (35, 99), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 84), (69, 71), (69, 85), (69, 101), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (77, 79), (77, 93), (77, 109), (80, 84), (81, 85), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 97), (96, 98), (100, 101), (100, 102), (100, 116), (104, 105), (104, 106), (104, 120), (108, 109), (108, 110), (108, 124), (112, 113), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [6, 7, 14, 15, 20, 21, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 37, 38, 39, 40, 41, 41, 42, 42, 43, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 73, 74, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 82, 83, 83, 83, 88, 88, 88, 89, 89, 89, 96, 96, 100, 100, 100, 104, 104, 104, 108, 108, 108, 112, 112, 112, 112]
def r2sG : List Nat := [70, 71, 78, 79, 84, 85, 86, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 98, 99, 101, 102, 103, 56, 57, 105, 58, 106, 59, 107, 60, 61, 109, 62, 110, 63, 111, 56, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 97, 70, 98, 71, 99, 70, 84, 71, 85, 101, 105, 78, 90, 106, 79, 91, 107, 78, 92, 79, 93, 109, 84, 85, 113, 86, 90, 114, 87, 91, 115, 90, 92, 120, 91, 93, 121, 97, 98, 101, 102, 116, 105, 106, 120, 109, 110, 124, 113, 114, 116, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [84986016977990, 60607681946168, 84864784414821, 119070676567650, 98214902642778, 91591441794644, 82597310969946, 81829216081222, 51811455687224, 119071263839302, 50707681337656, 57296262160696, 76224283826758, 123468923953506, 59503875416376, 49603842562616, 84796332456021, 60607682927160, 119070877431906]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 75
  | 7 => 913
  | 8 => 600
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xcab14746c9439cb4c8b6e724c8670d51c405e489c11ed75ab96108cfb434d90fb1c02771b06961f5b0368773b027ff78ac592e61a879ff00a2c69414a0e0076797986fb5954495e394e6826a8cdb9e198a36ccc28732e83885a50b2684a25f63840ffb7c819caf0d8177b2da812efffb7f54d1e87bea158a7bbc9485789afcba71cd9e266f1c74b16b3e64766a51bf6661797dc45924739350dad7804d9787324a722e713ecc06863cc953333ca803853bf2384a38fccd1238bef1473701c37133aa2da531c392972c686675298cfacb26e2686b259fccc724d2b3921f8dc9211b2444ab181ec81c17f6bf5a11cc76e70fbbaba506ee78d0047c4d1003eb20ac
  | 6, 1 => 0xffd4b84cfc25e917f5d78a13f490ecd5f02c211feb44f827e704dad0df4548b4d5c8b044d3e8567acb78c11a
  | 7, 0 => 0x13675ed81335302c12cdc20111af082f115dfbf91100ace410ffcc9c10c2f5051092fa6510820ec2105286ac0ffd77280fa5401f0f4dab8f0e150fb00d8014360d3044cc0c965ca70b9a2d750b802fe30b4507a70b37ca880a7485a10a35e04f0a15f3e70a03363809f56c9e09ecdd2d09e8b8d709928d3a0947328e089a90f10891d3ec087b508f0877c8980858b50d0802870e07c502a807b3f6a507afb53306eb86ba06e6a5af060dadcc049cc46f049c212e045ad592044817e303f8ce1903ac647f03ab2eb5037b898702ff5ee202d6b59702c0323a024a68570209e45301d9bbc601c0a2e70151c7990104198300bd3370008284670033ea5b0026efe0
  | 7, 1 => 0x251ff9a0249ed59223daaaca23cab353236e2908234d752522ee679722bed46022b6f438227c14762277646121b89a862192358f212fed4420ae5540209f5c862086e9f0207ba2a3204a2fe51fb278471e6a2cb51e40eba91df8bd821df150721db97ebd1db1811b1cfbd5e31cbc460c1c355ec21c1edb651bd7173a1bc966091bb37d8c1b688d7e1b4ae3291ae869901a8af6b41a57d96b19f6988819a4fbc219011df918e4ea4e188ddd571885cd541815c0da1806591117f36915179f56e0176dceee16f4d72516672ff0165ad6cc163d5819163d2d1715e7beba15e1007b15c963171557faf414e9bf2214a557e0147ae8ee14260f3d13cca60e13b644a2
  | 7, 2 => 0x3621d6503535c06534b1ebf2347ab70e3441319e33a2557d33a0c5fd338ca3333315346132b82aad328181fc327dfa05325fc724323e307631e4767f318250eb312906ef30ea050630cb4cad30c187483096061d300855542fa77c282f4f3ae72f3605002ee22eff2ec3067e2ea2529b2e08965c2dfeff862dfb64412d8fa4172d7e1fcd2cd3970b2cc663a72c63ab812bb31bf82bb276332b895bc02b57f9062b41ce8e2ae907422adb17f52a5c92ff29e3487529e0b7ed296ceded29018c1128f4c9af28e7344628c747de28b48a2f28a985ec2879f2b5278056112773b8db277030e4274327e3272ca48626668a43263428a326041914259602d1254128a7
  | 7, 3 => 0x4640145346250cd245cf858c4598f8e7455f45b644f1bd3d445e0ad8443990f34417dafc43ed5e42434e2aa442a28491428bfec1426691544253aa3241e6734e4168482f412ec8844128b8584073459e406732c9405a00c340438986403d4dc33fabc81d3f66c3a93ea2494b3e7ea2cb3e43a00d3df1af803d8a41553d6d90453d45f12b3d3953f53d306db33d2edc593d0b30453cf65b663cf23fa03cabcc2d3c763adf3c2cc8ec3bc53a363bbfd1513af7f12a3ae77a163a12801f39d4aad939ab11f43960c47f395d73d2395cdeed395041b739092d62386169bc380135dd377e35a037754f5e373c43c537246ae436c2c61036b1bf2b3691729d365a7f0e
  | 7, 4 => 0x5be1c1aa5bd7019d5bc1c96e5b8b3dc95b2f385c5b1afdf35abda28259d3124059b96e77593190ac58c24435585f81d5582e95fb580195ae580087c3571f670656cf2e8f56b5173b56b3e7e0569d4a9c54ff3522549072755410e65d53fe502253e2c52953b74a9a5336fdd7519b33e65091884c507963dd5025c54b50216f3b4fce385c4f9b58fd4f475a144e6491014e4a20334e3166c64e04f6154deb8f024d745a754d00fea84cb0d6d94cafc42b4c83a5fa4c5cf5284c44d5cc4bec6c984be803844b5bdbda4a7a9e7b4a77870c49dd75b749b23141498c6bec48c35a0a4873e2ea484b38dc48471d16483e998a472b46ac471a17ac46ab16ab468e74ce
  | 7, 5 => 0x73728860736600f4715f0c547154dd3a70f9077f70b14818708f8134708c04e0706e7105703d20ac6ff9f4c36f0d31046ed078a96ec677196e93a4626e379d406d5cf94d6d4f5a716cfe579d6cf2899a6ca2f2a26b7f01cc6b34f9f16b12ba756ab70fe66a7750716a5d6d8d6a246d9a69837526697306c76929db1068c8a28a6897b12f67dfa94066fc8cd366e9484065f834e665a37ef76482279c645d12ab6444381b64010962630a18df6236c44d61b207b2612176f4607aee0f602730d05f0410315ed58aa55ec709475e7a70745e21f32a5dc8f5745dc8ebe65d557ca95d3864b65d2a089a5d095db55c6f06355bfa40e15beec3b25beaa7ec5be9bf4c
  | 7, 6 => 0x8698f62586543c5d86492d688647bd1d85d9911b85d7c707857a9b8084e4168c84d3cffb84b16c7584a63bd9848f9194847892e4841b1ca483b3d10983631c4283337b9383134f6282688dbc8266625e82649a208255a15a8215a08081c1eef5816145a28159c9f080b63f5280b062338096d1e37f4a576b7ebd748f7e15482a7e01dd267dd76e347d475ee27d2177ed7c5a822b7c4de4f57c06d0a07bb24fc07b4e07a07b30baa47b205a2c7a18cae879f31e1879ae63617923b56e7911f3f07900302378c5d11c786ac26e77be71ec77b05fd27791050e776d562d76f2570576b425d4758df98c756ed0747480cfe8747e9d50746f70fc746eb09573826e1e
  | 7, 7 => 0x98ef21e69886f9ef987ee210987a64f9981f8bc4981c1dba96ec295d96b6da38966c1a70957ed42b95738f3a956579cb9537cc9695060fa8937bc7e493456430933652cc9303171f92cbdb9a91eef7d391d10b0191945fd9913362cd912ca47d9113a2ba90eb6354907799548f4736618f0d1f5a8e8f31768e7adc4b8e51afca8e2367cb8e112fb38dc931fe8d32f1478d321c798d2a907c8d2738998ce6217b8ccaae4e8c7a60c28b7186288a9f34e18a55d2268a3a558d8a344baf89fc154189fbe1cc89d827e9898c180c895177728949df09893e265b88dc4f8288856b3a880cee8687ef607b87c5dd0987bd0df287bc1b07875bae168754db4c86c23900
  | 7, 8 => 0xab392a54ab2b35feaa5056b2aa1d5a1caa06d6bfa9f31830a9db4af4a999d69aa9713cbba95088d8a92d13a9a7501816a736751fa699e0a7a681b707a66ecf14a668c145a62644baa616e4bfa5f12649a5ed39f8a5894e32a52e01a8a4d55030a4d02f53a46ae2b5a443ff5ca3d3bf86a357bc29a32828f2a26cdf26a20e0a97a1d49452a1c4a359a180e481a17cfcbda14e09a6a0c6f477a0c698b2a0ba5741a05aed1ea03607f49fa572169f7e5b969f73db939f473ef19e88e1079e4b06549e1e2fe69e18a1319dede79d9dbfc3e49d8b78239ca0039b9c115c8e9b9549589b680f909aff38ec9a9c48d39a61f4169a5d01ff9a552cae99a96ef69964da9a
  | 7, 9 => 0xbbe35f9bbbc3745abbb2d512bba7e2a8bb3418a8bace1b3bba567d41ba307dcfba2a447dba2541ddba0ae387b9b17a84b94cd0e8b9375b9fb9113bbdb84bc6d0b84b57f0b8327a40b7e78a32b7dea3f0b7c9c2d4b7c8b347b78e6097b77caf05b7774a5cb754e947b72c1aa2b6d0dfbbb6a0808bb6476b91b5a4d64fb55bb435b5582c3eb54488cab50cda0bb4b86120b48743cdb4496802b4098ec8b3fe77f4b3370593b2f4e5c3b2115aa0b2050e1db1d6f7a8b123c7cdb09778caafddf874afa095e0af6debc9aec80526ae322b3fadf88a58adede56aadae3ad3ad49e388ac9d4b7eac5bd2c7ac2a84c5abc3169aaba17a17ab983b43ab8d39dcab443c5a
  | 7, 10 => 0xcd2dcdf1ccb0237dcc669e25cc478247cc3bc999cb214f4fcb176c72c945605bc8c84686c8ab8a9fc8670d51c825cba5c800b15fc7d6f5bac7cf4429c79e39aac7383d11c731dc37c71ad989c6a20a78c694e9fcc59b4121c56630fac5464492c537b917c53386e3c5330afec4a27a40c4427a68c42598aac4198dc8c3ede37cc3af1d8ec3aba13ac33afd29c3246cf4c31dbbbfc2f96f19c2f55353c2d18c7bc285137dc24e5a2fc1c84de9c1a7f180c17e92afc16f202fc15d3254c14a74a5c0c99b53c047c27ebfd91259bfcc71d9bfc28efcbf16cc31bf127549bf0d2c90bf0c4115be6838b1be0edd4dbdb05b7abd166e26bc53f60abc346a2ebbfa41b6
  | 7, 11 => 0xdc198727dbef145fdbbbd8b2dbb49797db57c61adb15adefdae8fa02daa84752da706628d9fe32a5d9ec8cf9d9bea2ced969bdaed8f92d75d8d973fcd8b3a6c1d803b2e6d79fc674d739dc77d721fc4ad71d3c72d6cee20ad6751751d654ba97d633f60ad6037abbd600bbaed600ba5dd5fe0f03d5882a16d545c405d5221d85d515bb5fd42dbc0fd4149cced40d082cd3cffe8dd39c51fed34b7e3fd2866056d275bea4d2218c4dd202a09cd174ff90d16d7dc2d140a754d130158dd12d17d1d0f9b3c2d066fb3cd04e8caed045cd86d02833bacf03fb04cf007eb0cefcf6b9ce860bb7ce2d735ace183ed9ce143b7dcde4a846cd846b84cd37f8cbcd314428
  | 7, 12 => 0xec1a55b1ebc656c8eb477ce2eab89a10ea4dbb54e9f35729e9d6bf0ce9d2a346e9c8c069e9b9d17ce93d17c1e8eb90d0e8b96856e8a59ddce83f33b2e696a1f6e603d098e5e99108e5d3c32de5abbc3ae59a72c4e575d4bfe4d7559fe4b3fc33e49b19a4e485ba91e44e0aebe3d9d697e3ccad07e3aa4360e358905ce31ab5a9e3006fe2e2a785dae2a5312be2a40986e29b2344e25b2778e2279065e2225662e1e899f6e182e072e13de105e108b128e0dd078ce02fe6a6e02ea024e0277a65e01c9ac7dff0c459dfc13122df358e02df305dd9debaf748de92ec96de50faa1de096a95dde744e3ddbed13bdda7b50cdd5f9754dd455094dcc2863adca5f28a
  | 7, 13 => 0xfc792c06fc702532fc5978d2fb99fcd1fb48fb2efb44f4a7fb3a3182fb1b8d44fac76612faa06856fa72eb9afa6d2ca9f9f6ba5df9dc8960f9573119f9450ecff928661ef860be5ef7f195c1f7c4f1aef7ae3510f75b0221f7481018f7470b40f6fc1b32f6be407ff6a6a6fdf5ef30d3f5a78aebf494a606f48dc47df4809262f477ac20f4216b0bf3c522d2f38b7a51f2c866d9f2467e6df234ecb7f1ee5b8bf1a46b17f1625c11f14e7f90f0eb88a8f0b3f493f0a83be5f0a4b23ff008d9a9efd50b66ef5f6388ef2bee39ee9f484bee587d50ee0f2c2aedb5ee6dedb54efbedb1d2a7edaa811fed853575ed7fca7aecbb661cecb0f16cec84cd3dec1a5c24
  | 7, 14 => 0xff9a7237ff8e5b83ff797c13ff4b0babff26c921ff002d24fee102d9fedb5971fec11671feae58c2fe73b633fda24ee0fd9c6aa0fd3cf676fd022995fcc3d6bdfcb73987
  | 8, 0 => 0x23d66c0123cab35323c8f7f122628db6211ed87820d7c66920d53b2f20d44a1520c162cc209f67772073dbac1f233dd11ebe6d631dc4a91f1d6cc1251d29cf891cf51ab41ceb37d71ac0a6871a8e34071a69146e19cec221194af0fa191da051190c087619056fde179e9253168f19c115c9f8f41526407d14e4c63814a557e013e03d4013d5d67113741cbf13525e1412afea6012034bf411a74fbc1134d98b10fb98ac10cf47f71088948f100673930ff72b020f8b0a810f5b4b4d0dadfa5a0c5d09e50c3965cf0bfe0a830b0609310a944c7d0a7c280e0a1fa6d6084ce46407a4118e072f7f9a06a7e25c04f8aa7204372296039fa6b502c61e3b011ae94c
  | 8, 1 => 0x3f3c68383ea9d6383e8e344a3e70b6583db6d5af3b6409d33ae77a163acd677c3ac0c3fa3ab90383394fb8b4392c4c5d38b59803379bce513799a41a3758d8c1366502913621d65035d682b2352c5bc134ee810e342ef2dd3415ef493380ffa7335439d7331bd8e232b0d2f1327bf053326090e2316461b03157935130f8a76830ef0df92f929ca02ecb0af82e8161812e1d54c32de250752dc2dfc42d9c2f0a2d8fa4172d8ab2772d85324f2c54b4db2c07c3d52b6edaf12b61d0852b1fd4852ae1f8ba2a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28c111d3286ba29d27b71d742603f20d25050bbd24c6e28524582c84242898c8
  | 8, 2 => 0x58d9d41758afec955843cc1457d4acff56cab36256bc14ea566fec9355b56957555817c954faa4b654e22ead544945c9536d36bc52f4ce4052d9dbb352d7e4e852c743405288adbf528823fa5287781552564fcc5214412e51e8ca4851b693ab50d3f8894fd860234fd5168d4ef8d9b44ed5f4fa4e8b04ec4d625a1e4d5b0f1f4d1f0d0a4bb054c54b7de22049f9435048c49ed048812873487a7262485d335648262bfc47b97a1f479eb2bf4747e7a84729fcca467d24f34674aa7a462e36a1454ab35b451c491b44a1f912443d19be4340ea8c431145a442b3a25d4210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b40bb7374404bf1993fb6052e
  | 8, 3 => 0x6ddf391b6d7021b16ce1db266ccba2d86c7230226c53776b6c2ba4d06c0355d96ba28d866b6945db6ab65cf36aad1ab569a020e96990f25068cac9576845dcd76810f87c67faecc966a00faf6633c4bb66337e2b661c891c65cf86ba65a9e55465a3f96a6589e6d0657e3cb165386bc562e4a8246256236e623d59bb61c4ca0961aab76f61437d3a612176f460de9ed76068b1075fe8db155f9c88fb5efb95e65ed814615e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d5a6afc5d220a4f5d17cb925cf92bd15ccd19515c09abb45be9bf4c5bd7019d5b104e755b03cc9f5ab1743c5aa50f235a659f515a5db14f5a4f1bf45a3189ca5998ce0d
  | 8, 4 => 0x85618e7784c7ef0684a4eb0984554d618379858d8335bccb82bdd06b82912c5381a0fddb81825f1680f8674380a4cea98096d1e380761e007f4caa8d7eb1fcf27e439ce07e3282a17e29b6107dbe67387caee35a7be224367b71e4607b6994847b560a617b4f81ea7b34b1e67a915ed17a7d51517a4dbe1a7a4a86af79478440789c2ad67824a817781bbe8877f911f8778082467761408c775fe21d76f5200b7665f6b47656ba3b763fb6b1763302ef75ae762f757993917546e97a748abf9d744b2fc673effae773d65445739aba4d737e3fee736600f472f0848b712eded371246430709f29e0709007b37014b70e6fed42076f08a1796e9f6f316ddf9bf8
  | 8, 5 => 0xa0cdf1f5a0996627a0580e3aa01ea3699fdffdca9f9d36f59e7fde839d99e6009d5b548d9d4346a79c702a6a9c35912b9b2729919abe4f199a6fb1559a1ae87b99f3538199e605dd99b0d3c299563c299953801d98ede3119856c76d97c1956c973ed5bb973e1753971d1063971b78fa96bfd52d9631d63d95f61702948b2054946db52f93ef512a936e5d7d92e0a5cc92b76c1d924c0e4492251e76913ca0a890f3b9b09016997d90063eec8f0d1f5a8f0439188e51afca8cf9d90f8cf5db518bf9ac1f8b313f378b240d1c8a80765f8a59084f8a31c075887fc3178836d17687d44ae6873e4523873abcfc873a781286b0ee8f869920c38679d8ee863e8dca
  | 8, 6 => 0xbcb08eaabc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584b9b6b765b91eec95b91526ddb8a6039ab7f3667ab6e81122b6b9fdb8b655f301b55cf615b4e46663b4ca53c9b38388a0b36f1e86b359fd8cb3491b5db3294770b2eae545b2aee19fb1b9b89cb1969067af29480eaec42586ae42d19aadeac070adb40031ad512624acfa78fdac88f15aac857047aba938e9aba72f48ab8d39dcab8343f3ab5143c1aaab0016aa913bfaa9950cc8a9167427a89c5e09a87d0737a81a4110a7b45779a7a34756a69ea38aa6132c8fa5979a20a54897d8a4c18116a493f4f9a3d3bf86a3bc95ada2dc573ea2b5914ca2856c09a22ad984a1f93924a1227608
  | 8, 7 => 0xdba8f6f6db9cc1d4db22e5a3db1011a3da3bba91d9997548d980a4dad92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d64c5e49d5a17579d56e1b5dd4f48d21d4e71ac7d4a1fb70d4950c5cd46d5c29d4555e61d4289873d3e96be5d3dcceafd3c2bc15d395ba5ad3770f2dd35e22d2d303e22ad2f20251d2e7ae7fd1d1994cd170931fd134612bd08ef8b3cfe6e6c3cf7e006ace21b05acd6a2309cd1adb1fcc498e70cb9ed109caa8a944ca6f605dca247a61c93813c2c887f139c8056c20c749d4ecc712a95cc4fea445c4c3a943c397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c0b1d38bc01f313fbe91cc00be9151c1bdadf2e6bceb6ddd
  | 8, 8 => 0xf5e2e823f5d284e5f5b7f4c5f5a78aebf50052a3f4e5aef1f39a63bcf2d80fa1f2becd6af28e22a6f2301733f22eb883f1551f9cf0ca0198f09436cef062e301ef463ff4eef0d408ee48f08aee43f5cfed529dd5ed4cb68cec628b55ebd29a6deb9a0147eb6e52dfea5ac554e9f35729e9b0e5b2e98d012ee7a23e5ee7919837e6666fb2e60659a2e6004226e5b3348ae548998ee5443967e5439b84e4fa4eb6e4ee52bee4c69a9de3e7eb29e3db6be9e39c45fae3006fe2e2699555e1b418c1e15a8946e11b01c6e02ff8c6e0197569dffc3c88dff6d8e6df7e4a35df632782df333469df3041e7deea97d0ded08536dd999779dd2676c2dcae7700dc730046
  | 8, 9 => 0xff8781e4ff42f187ff11ddb5fea82cddfe27bbcafe1aa226fdae81a5fd95197efcfd74c7fc566e63fbd7cab9fbb7c077faea3f8cfa551912fa3b72c5fa15893bf9305a69f891dd94f855826cf7c4f1aef7705476f6ba45b7f65a6128f617cac1
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc9544dabc56e85b2c2f82f95b777c4cfb398956eaa83b7faaa179779904481bd8cbb457b85e9baae7be7163e4d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccccccccccc00000000ffffffff000000000000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffcccccccc0000000000000000cccccccccccccccccccccccccccccccc0000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f00000000000000000eeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffeeffee00000000ffeeffee00000000ee00ee00ee00ee00ee00ee00ee00ee00ff000000ff000000ff000000ff000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033333333333333333333333333333333ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 3 => 0xff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffccccccccffffffffcccccccceeeeeeee00000000eeeeeeee0000000000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffffffffffff00000000ffff000000000000ffff0000ffff00000000000000000000
  | 0, 4 => 0xff00ff00ff00ffff00ff00ff00ff00ffffffffccccccccffffffff00000000ff00ff00cc00cc00ff00ff00cc00cc0000000000333333330000000033333333ffff0000ffff00000000ffff0000fffffff0fff0fff0fff000000000000000000000000000000000ffffffffffffffffffffffff00000000ff00ff0000000000
  | 0, 5 => 0xffff000000000000ffff000000000000ffffffffffff00000000000000000000eeeeeeee00000000aaaaaaaa000000001111111111111111ffffffffffffffffeeeeeeeecccccccceeeeeeee00000000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000
  | 0, 6 => 0xccccccccccccccccffffffffffffffffffffffffff000000ffffffffff000000fff00000fff00000ff000000ff000000cccccccccccccccccccc0000cccc0000cccccccccccccccc00000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccc3333cccc3333cccc3333cccc333300ffffff00ffffff00ffffff00ffffff
  | 0, 7 => 0xcccccccccccccccc3333333333333333eeeeeeeeee00ee00eeeeeeeeee00ee00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff00ee00ee00ff00ff00ee00ee00ffeeeeeeccccccccffeeeeeeccccccccf0f0c0c0f0f0c0c0f0f00000f0f00000ffeeeeee00000000ffeeeeee00000000ffff00000000ffffffff00000000ffff
  | 0, 8 => 0xffffffff0000000000000000fffffffff0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0f0f0f0f0f0f000f000f000f00000ffff0000ffff0000ffff0000ffff00f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0cccccccc33333333cccccccc33333333f0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 9 => 0xffffffffffffffffffffffff00000000fefefefef0f0f0f0fefefefef0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0fff00000fff00000fff00000fff000000000ffff0000ffffffff0000ffff0000eeeeeeeeccccccccffffffffcccccccc33333333333333330000000000000000ff0000ffff0000ffff0000ffff0000ff
  | 0, 10 => 0xff00ff00ff000000ff00ff00ff000000ffffcc00ffffcc00ffffcc00ffffcc00ffffffffffffffffff00ff00ff00ff00fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ff000000ff000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 0, 11 => 0xff00ffffff00ffffff00ffffff00ffffaaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffeeeeffffeeeeffffeeeeffffeeeeeeee0000eeee0000eeee0000eeee0000ffffffff00000000ffffffff0000ffffffffeeeeffffeeee0000000000000000
  | 0, 12 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ff00cc00ff00cc00ff000000ff000000ffffccccffffccccffffccccffffccccff00ff00ff000000ff000000ff00000011115555111155551111555511115555ccccccccccccccccccccccccffffffffcccccccccccccccccc00cc00cc00cc00aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 0, 13 => 0x3333333333333333ffffffffffffffffffffff00ffffff00ffffff00ffffff00f0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f0f0000000f0000000eeaaeeaaeeaaeeaa0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffccffccccccccccffccffcccccccccc
  | 0, 14 => 0xff00ff0fff00ff0fff00ff0fff00ff0fffff0000f0f00000ffff0000f0f00000ff00ffffff00ffffff00ff00ff00ff00ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccff00cc00ff00cc00ff00cc00ff00cc0000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 0, 15 => 0xffccffccffccffccffccffccffccffcceeeeeeeeeeeeeeeeee00ee00ee00ee0000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000ffffffff00000000ff000000000000000000ffff0000ffffffffffffffffffffffffffffffffffffffff000000000000ffaaaaaaffaaaaaa0000000000000000
  | 1, 0 => 0xcccccccc00000000cccccccc00000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffffffffffff0000000000000011111111111111111111111111111111ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ff00ee00ff00ee00ff00ee00ff00ee00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa
  | 1, 1 => 0xffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffffffffffff0000ffffffffffff0000030303030f0f0f0f030303030f0f0f0feeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffff0000ffff0000ff00000000000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaff00f000ff00f000ff00f000ff00f000
  | 1, 2 => 0x33333333333333333030303030303030ff00ffccff00ffccff00ffccff00ffccffffffffff00ff00ffffffffff00ff00ff00ff00ff00ff00ff000000ff00000000ff00ff00ffffff00ff00ff00fffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 3 => 0xcccccccccccccccccc000000cc000000fff0fff0fff0fff0fff0fff0fff0fff0ff00ff00f000f000ff00ff00f000f00011111111111111115555555555555555ccccccccccccccccffffccccffffccccccccccccccccccccc0c0c0c0c0c0c0c0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0000000000000000000ff00ff00ff00ff
  | 1, 4 => 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaff00ff00cc00cc00ff00ff0000000000fefeaaaafefeaaaafefeaaaafefeaaaacccc0000cccc0000cccc0000cccc0000ffffffffeeeeeeeeffffffffeeeeeeee11551155115511551155115511551155333300003333000033330000333300000000ffff0000ffff0000000000000000
  | 1, 5 => 0xffffffff00000000ffff0000eeeeeeeeeeee0000eeeeeeeeeeee0000ffffeeee00000000ffffeeee00000000ff00ff00ff00ffffff00ff00ff00ffffeeeeeeeeeeeeeeeeffffffffffffffff0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccffff
  | 1, 6 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff000000000f0f0f0f0f0f0f0f000000000000000000003333000033330000333300003333ffff0000fff00000ffff0000fff00000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0ccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 7 => 0xaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00ffff0000ffff0000cccc0000cccc000000555555005555550055555500555555ffffccccffffccccffff0000ffff0000ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 1, 8 => 0x3333333333333333aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffccffffffccffffffccffffffcceeeeeeeeeeeeeeeeeeee0000eeee0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffffffffccccccccccccccccfffc0000fffc0000fffc0000fffc0000
  | 1, 9 => 0xccccccccccccccccccffccffccffccffaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fffffffff0f0f0f0cc000000cc000000cc000000cc00000000000000cccccccc00000000ccccccccffccccccffccccccffccccccffccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 1, 10 => 0x111111111111111100000000000000000000ffff0000ffff0000ff000000ff00ffffccccffffccccccccccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000
  | 1, 11 => 0xffffccccffffcccc0000000000000000333333333333333333003300330033000000fff00000fff00000fff00000fff033333333333333333333000033330000ff00ff00cc000000ff00ff00cc00000000ff00ff00ff00ff00ff00ffffffffffccccccccccccccccffffffffcccccccc0f0f0f0f0f0f0f0f0f000f000f000f00
  | 1, 12 => 0xff00ff00ff00ff00ff00000000000000ffeeeeeeffeeeeeeffeeeeeeffeeeeeeeeeeaaaaeeeeaaaa0000000000000000ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000
  | 1, 13 => 0xeeeeeeeeeeeeeeeeeeeeeeee00000000fffaaaaafffaaaaafffaaaaafffaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000f0f00000f0f0000000ff00ff00ff00ffffffffffffffffff
  | 1, 14 => 0xff000000ff000000ff00ff00ff00ff00fffffffff0f0f0f0fffffffff0f0f0f00000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000ff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 15 => 0xff00ff33ff33ff00ff00ff33ff33fffcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff00fffffffffff0fff00000000000000000ff000000cc000000ff000000cc000000
  | 2, 0 => 0xffffffffccccccccccccccccccccccccffff000fffff000fffff000fffff000feeeeeeeee0e0e0e0eeeeeeeee0e0e0e0ff00ff00ff000000ff00ff0000000000000f000f0f0f0f0f000f000f0f0f0f0fffffff00ffffff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
  | 2, 1 => 0xff00ff00ff00ff00ff00f000ff00f000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffccccccccccccffffccccccccccccaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee000000ff000000ff000000ff000000fff0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 2, 2 => 0xfff0fff0f0f0f0f0ff00ff0000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff000000ff000000ff00000000000000ffffffffffffffffeeeeeeeeeeeeeeeeff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ff
  | 2, 3 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000cccccccccccccccc00cc00cc00cc00ccff00000000000000ff00000000000000ffffff00ffffff000000000000000000
  | 2, 4 => 0xffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0fffffffffcfcfcfcf0f0f0f0cccccccc00000000fffffffff0f0f0f00000000000000000ff00cc00cc00cc00ff00cc00cc00cc00aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33
  | 2, 5 => 0xffff00ccffff00ccffff00ccffff00cc00ff00ff00ff000000ff00ff00ff0000ffffff00ffffff00ffff0000ffff0000ffffffffffffffffff00ff0000000000f0f0f0f0f0f0f0f000f000f000f000f0ff000000ff000000000000000000000000ff00ff00ff00ff00ff000000ff0000fffffffffcfcfcfc0000000000000000
  | 2, 6 => 0xff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffffffcc00cc00ffffffffcc00cc0033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000
  | 2, 7 => 0xf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffff0000000000ff00ff0000000000ff00fffefefefefefefefe00000000000000000000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc
  | 2, 8 => 0xff00ff0000000000ff00ff0000000000ff33ff00ff33ff00ff33ff00ff33ffffccccccccccccccffccccccccccccccffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000fcfcfcfcf0f0f0f00000000000000000f0f0f0f0f0f0f0f00000f0f00000f0f0
  | 2, 9 => 0xffeeffeeffeeffeeffeeffeeffeeffeeff00cc00ff000000ff00cc00ff000000fff0fff0f0f0f0f00000000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ff33ff33ff00ff00ff33ff33ffffccccffff0000ffffccccffff0000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff
  | 2, 10 => 0xfffcfffcfffcfffcfffcfffcfffcfffcf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffaaaaaa00000000ffaaaaaa00000000ffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa
  | 2, 11 => 0xffccffccff00ff00ffccffccff00ff00f0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0ffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0fffff0f0ffffffffffffffffcccccccc00000000
  | 2, 12 => 0xfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff00000000000000ffff000000000000ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffffffffffffffff0f0f0f0f0f0f0f0000f000f000f000f000f000f000f000f
  | 2, 13 => 0x3030303030303030303030303030303ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffccffccffccffccff00ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffcc
  | 2, 14 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffcccc0000cccc000033333333000000003333333300000000fffffcfcfffffcfcfffffcfcfffffcfc00000000ffffffff0000000000000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffccccffffffffffffcccc
  | 2, 15 => 0x33003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc
  | 3, 0 => 0xfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffcc00cc00cc00cc00
  | 3, 1 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffffffffffff0000ffff0000ffff0000
  | 3, 2 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fefefefefefefefefefefefefefefefeffcc0000ffcc0000ffcc0000ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x1040030680444c00108142a14068058000410034021f05b0000a04040343c0a60007408030e06c00c00020201a1a058298001904034021805b0001208068040c0b6000102e030b03400c0002854280109801800040900c1a01003000081108034020660001408080783816c00028201a0c05829800090400c0e010330000a040180802006
  | 6, 0, 1 => 0x14280d008c000c00178201a011702d800050a8501e0d0030004c040400c5a006000b00a040403416c00028101003158018000502020540d053000082906804500b60001408270183402c001301010030e0018000408834020605b000421d02020061c6000104a030e03400c0002020061c120018001d02020380005b0000a080183402236
  | 6, 0, 2 => 0x142a3a0080066c000a8501a010d001800041c854060d00300070080183402006000142a140080066c001b81408080182986c050a8501a010038000a3501834020060007408250187000c00028102a0d058298001d0400c380c003000320801804303360006410031a00430c00048200601030cd8001d0202038320030000a08018c402006
  | 6, 0, 3 => 0x104045068043ec000280c1a0122001800050a83486010030000a150a034020060001010032100400c000c820820d00861800050200c1a012030000a1501834300a6000140808018047ec00020a4063e06801800051e854280d003000083c018701a00600014080d0d82c14c000281010130582980005020ec2a030030003a0502020160a6
  | 6, 0, 4 => 0x26080060d008018001d02054061c0030000a4b0400c1a016000241010068040cc00109280a040400d8000502020060a24b0000a480183402006000101003068048ec0002854740d00801800050a9181a010030005e08018045c336
  | 7, 0, 0 => 0x101020018040033700014ac150183402007000840a04040343c01700010060d008c03400700014085506804641f700014080f068c836007000840a042a0201a017000102a0d008c834007000140803038043600700014a60306804a40070001410510183c1a00700014100328034180070013c120801834020670001410030e034180070001408082703c1a00700014084d0403402007
  | 7, 0, 1 => 0x14aa0306804181f700014060f0686c180070001408082083c1a00700014ba150183402187001700a15018340200700054060d0083034007000840a04040401a01700014b608019681a007000141051068046400700164080801834020070001408080184c000a70001408080183c1a5870001410030784c180070001408570680464007000140808008c800497000dc420502020060f7
  | 7, 0, 2 => 0x840a5f01834020c7000147a15018340018700014ca3d0a80c1a007000140864018340200700014080801834c600700014080801988020070001408082283c1a007000141001098c81800700014ae030680418007000141003008300049700014081501984020070001408030686c000a70001010030698034007000dc4205020200232700014be0d00830000b700014080801834bc007
  | 7, 0, 3 => 0x14dc150183c1a0070001032150183402007001b44205020541a017000140815360340200700014080801834006b700014081106804000b7000840a4c0400c1a0170013c08080803402067000dcd4210281010037000140808069a4640070001408680199c02007000dc0a040400c023370001408660183402007000dc42050400c020c7000141a011906c1800700014083d0400c00337
  | 7, 0, 4 => 0x14ec15018340200700014ea030680418007000140808018045c3370001410033a004e60070001408720183c1a007000141003069a41800700014080306804e200700014080806804e00070001410450680418007001bc08080180434007000840a040880c1a0170001408250183402007001b46e0502020020070001408080187000337000141041068041800700014080803804000b7
  | 7, 0, 5 => 0x7408080183c34007000102a030086800337000140808019f81a00700014080306804fa00700014080801834027c700014100f06830000b700014dc030680460007000102a7b018340200700014dc150680464007001e80a150183402007000107a080183434007000840a040403c1a32700014f208018340218700014081501834007870001408770183402007000840a040400c0e017
  | 7, 0, 6 => 0x140883018340200700015040404034020070001410510180400337000840a040400c1a0a70001408810183c1a007000840a080183c1a0c70013c0811018340206700014083d01834600070001408570180400337000101003400680033700014083d0a8346400700014087f3380464007000140855018043e3370001408030786c00337000140872068046400700014080806800160a7
  | 7, 0, 7 => 0x1a84205020201a3270001408880180426007000840a0806804640c700014ca150183402007001b40a040403c1a0070001010030784c3400700074080843804640070001408084303464007000147a1501834180070001408154280c1a01700014fe0333804180070001408011906c0033700014e403068041800700014081501835080070013c08080181c02067000dc0a040a80c02007
  | 7, 0, 8 => 0x1408080680518007000101001098c83400700010ae03068043400700010100300868004970007410034380418007000141003430341800700014080345834360070001406010d83000337000140808208040033700010aa0306804341f700010060f0686c3400700014108a01834020070001408890400c1a0070013c08080180426067000140808208d0020070001408080a03c1a007
  | 7, 0, 9 => 0x7408080183c380070001408030680526007000101a011906c3400700014ca154900c02007000840a9102020060d700014083c0183c1a007000140808068052000700020a203068043400700074082501a1c02007000151e080183402007001a842050400c1a0c700014108e01834021870013c08030680436067000140808019a4003370001408082280400337002345e570183402007
  | 7, 0, 10 => 0x1412080183c1a0070001410034d004180070001408084c83c1a00700014080306805301f70001410140680418007001b4d405020201a007000140808018052e007000140894208340200700014ba080180426187000152c030680418007001b40a08068041800700020060109830340070025408290183c1a007000dc42040400c021a700014080807800163370001408940183402007
  | 7, 0, 11 => 0x1408030680460007000140872018040033700014080330804360070001010450680434007000142a030680400a07002540829068046400700014081501a7c0200700014089e4e8340200700014ba0306804361870001408030084ca40070000c1a010d83034007000101041068043400700014dc15018040033700014080801a7000337000840a040400c1e337000840a9b0202006017
  | 7, 0, 12 => 0x1b4420502020021370001408a60180400337002545203068041800700014080845834000b7000141001060001633700010100f06868000b700010aa2001834021f70001408085280c1a007000840a04040046433700014080806a006400700014ca7201a90020070028c0808018701a00700014120806804640070001408080183544007000142a03068054200700014083d0a80c00337
  | 7, 0, 13 => 0x840a040400d160d7000840a08018041833700014100306a0018007000140808068055400700014080801834c0007000140808078343c0070008408080183c1a1a700014080306805520070002040510183402007001a80a040a80c1a0070001408540403c1a0070013c0808068040c0b700014080801aa002007000142a030680418007000103208018042600700014081501a9c1a007
  | 7, 0, 14 => 0x107a1501834340070001408080803c1a00700010fe033380434007000740a040400d08007000101003068055e00700014080801ab81a00700010e4030680434007002b408080183c1a007000140808018b4003370001408ac0183402007002ac420502020060d7001a842050202006337000840a044400c1a0170001032030680436007001b4420502034021b7001b82a030680434007
  | 7, 0, 15 => 0x14ca080a290020070001006010d86800337000840a040a80c02137000101020228340200700014085f018042600700014ba0806804300b7000201a0106068000b70001408080a0040033700014080801ac81a0070001408b10400c020070001408080183560007000980a040400d0000700084080806804641a7001b40a04040040033700014ca150a034020070001408150084c000b7
  | 7, 1, 0 => 0x1408b80400c1a007000dc0a0401804360070001498080183c1a007000840a040400cc2017002dc1003068056c0070001408150680400b57001a842040400c1a1a7000142a03068056800700014080d00948000b700014100d0f0041800700084100306804181a70001566080183402007000101003430343400700014a808068041800700014be03078341800700014080830804000b7
  | 7, 1, 1 => 0x10320806804000b70001010034d0043400700010101406804340070001408110183c1a00700015761501804003370001410150a0340200700015740801834020070001408b90183402007001b4080806804340070025408290180400337000140815018d00200700014100352005680070001410100680418007000840a04018340252700014be0d008c81800700014080306a1036007
  | 7, 1, 2 => 0x14080801835860070001584080183402007000140808038046400700014081501b040233700014aa5101834021f70001580080183402007000840a040400d7e0d700014081106804640070001408be01834020070008408190400c1a017000151c1501834021870001408081d0040033700014ca1501a9002007000142a0306af40200700014080801835780070001412080180400337
  | 7, 1, 3 => 0x10100306a00340070001408080180400497000140808018058e337000840a040a834020b7000241003068043400700014085f06804000b70001408540400400337002345e1501834020070001422030680418007000840ac602020060d7000000a0404034160a600014dc3d0a80c1a00700014060d008c0a40070001010010d00016337000158a15018340200700014080801b101a007
  | 7, 1, 4 => 0x840a042f80c1a0170001010030786994007000140808068c8000a7000141051018340200700014085522834021f700014080806a10000b7000102a03069a43400700014100f068c818007000dc0a0404004000b70001408c90199c0200700014081564034020070001410030380418007000140808018f81a0070001408080f0040033700084080801804343370001408570183402007
  | 7, 1, 5 => 0x1408680400c1e007000859805020201a01700010100d0f00434007001a80a040183436007001743208018340218700014be03008300033700014100306830000a70001408250180426007000140808078a81a0070001408086087802337001a80a040400c260070001410512283402007000840a040400c1a847000dc420502020060170001408c901b2c020070001408080800400337
  | 7, 1, 6 => 0x14081101804003370001408080183c000e700010100306b483400700010100306805a20670001408010986c000b700015a0080183402007000101010068043400700014080801b3c02007000104015018340200700014080306b383600700014be03068059a007000113c200183402007000840a04268201a0170001498080180400337002ac6e0502020060070001408750183402007
  | 7, 1, 7 => 0x85b205020200601700014087201834020070017042050a80c1a017001bc0a040a80c02007000140808078c8003370017c060d00830340070001408080084c00b57000840a0401804261b7000140808018353800700014080806805b00070001408080183400d7700014100306805ac007000142a036a83402007000142ad4018340200700014080801835a600700014080801834300a7
  | 7, 1, 8 => 0x1408150183578007001a80a0404034000b700010220306804340070001408880183c1a007000740a040a80c1e0070001408a601834020070001408031a0043600700014080801805b80070001410030783000337000d8082901834020070001408db01834020070013010030680434007000142a030084c0018700014080306805b400700014080d0086c00b5700014ca150180426007
  | 7, 1, 9 => 0x840a041280c1a017001b46e210281010017000140894018042600700024100306804000670001408084583464007000141001190300033700010100f068c834007000140815019401a00700014ca035200436007000140815018701a007000101003038043400700014082506804000b700014080801805bc00700014081501a00003370013c08080183c1a06700014100306805ba007
  | 7, 1, 10 => 0x10100306868000a70001510030680418007000840a0404004260b70006410030680400187001700ae10400c1a01700014ba080183c1a187000141003458341800700020060f068303400700015c01501834020070001408036080436337000142a030680400df7002345e080180426007001b40a0404034020070001408150183c260070013c080806804640670001408080081816337
  | 7, 1, 11 => 0x3a00a042a80c1a017000140808068041c0b7000142a030084d42007000840a0406804360b70001408030084c6000700014080307834a40070001408e701834020070001408150084c640070001408e60400c1a00700014081501804004970001010033484c34007002345e0306804360070013c100306804180670001408080183400e5700014080372005c600700014080306805c4007
  | 7, 1, 12 => 0xdc42050205406017000840a82020201a017000140808308046400700014080876834020070001408081a004000b700014ca1506804000b700015d808018340200700010060d3486c34007000140808758340200700014ba0806804641870001408c8068043600700014080801835d4007000142a037483402007000201a01190303400700014a2150183402007000153c510183402007
  | 7, 1, 13 => 0x840a1501834021870001408f1018340200700085e00502020060d7000840a040400c680170001032080183c1a00700014ca0852004000b7000840a650a80c1a01700014080801bbc1a007001b44205020201e0d7000157615018340200700014080d008c8a4007000142a030084c180070001408ee0400c1a007000142a0d00800300b7000840a040403402b5700010400306804001f7
  | 7, 1, 14 => 0x140808608041633700014089406804000b700010320806804640070001408720a0340200700015e8080183402007000101020018042600700015e608018340200700014060d0094818007000840a650400d4801700014081501834d200700014081522834020070001410033080418007000840a040400c0233700015e403068041800700014081520834020070001412080183402007
  | 7, 1, 15 => 0x840a040a80c1e0d7000641003068041800700014085f0183c1a0070001408f80183402007001b4420504034020c70013c0808018040c337000840a044a00c1a0170001408880180400337002345e0806804000b70001408f7018340200700010400306804360070001010030786800337003d80a4c040340200700014081507834000b700014100306805ea0070001498550183402007
  | 7, 2, 0 => 0x10100306bf43400700014085f068046400700014080333805f80070001408fb0183402007000840a04043201a01700010100306805f4007001bc0a04018043600700014080d008c0000b700014083d0400c260070001010011906800337000dc0a040400c1e00700010100d34868000b70001022030680400067000851a2f0400c1a0170001408080183402f97001b4d42102810100d7
  | 7, 2, 1 => 0x140808068060200700011100306804340070001409000a8340200700014080306805fe00700014ba080180430337000101003458343400700014080806a10640070002006010606800337000142a0d00830000b7000dc0a0404004640070001408157f03402007000840a04018340230700014ba08018d00218700014083d0183436007000840a040a8340232700084080801834d21a7
  | 7, 2, 2 => 0x14ca086a00c0200700014080801c141a0070001409040183402007000dc0a0801804180070001408030e03436007001a8420502054060d70001408080680606007000160415018340200700014080300948003370001408034006c00337000840a1501834020c700014be03068041800700074081501a1c0200700014081501a181a007000740a040183c360070001408080187026007
  | 7, 2, 3 => 0x8408081000c1a0170001052030680400287000103208018d00200700014085501804261f70001408030784c3600700014110806804180070001408080183e0e007000160c080183402007001b40a040a83402007000102a030084c3400700014ba94018340218700010102006804000b7000dcd405020200600700014a20306804001f700014100306a10180070001408032803436007
  | 7, 2, 4 => 0x140801098c8360070001408030086c00497000142a0306804a400700014105101804260070001010033080434007001bc0a0404004000b70001408e60a80c1a007000840a045882006017000142a03068061200700174100306804341870001032080180400337001b442050202002337000140857018042600700014081501a680200700014081101834020070001408150a03402007
  | 7, 2, 5 => 0x1408082080426007000840a045c020060d7000840a041e820060d7000dc42050200c021b70001408080183c48007000740a040403c000b7000103294018340200700014081500800163370001616040400c1e00700014080807834160a700014a203068043600700014100306c2818007001bc4205020200601700014083d04034000b700014081501835d400700010060d0094834007
  | 7, 2, 6 => 0x14080828034000b7000843a0502020060f7000840a040a80c0233700014081501835000070001408080e034000b7000140808019a42600700014090f01834020070001408250183c1a00700014085f018040033700014080822804260070001412150183402007001b4420404034021a700014080801c38020070001408084000016337000140803068061b0c70001406010986c18007
  | 7, 2, 7 => 0x1408080784c000b7001a80a040403464007000840a040400c380d7000140803069a4360070001408450680436007004580a048a80c1a017000980a040400c1e007000840a040400d00337000140914018340200700014080801a1000337000140808068045c0b700014080801c4c1a0a70001409120183402007000140841068043600700014100300832220070044008080183402007
  | 7, 2, 8 => 0x14091c018340200700014dc150180426007000140855068043e0b7000840a040400c1e13700014080f0686c000b7000101020019840200700010100306868011b7000b00a040400c1a007000102a0d00868000b700014080801b041a0a70001408030086e34007000d8091901834020070001408250680464007000142a030680401187000840a040400ca00d70001408088b83402007
  | 7, 2, 9 => 0x1408080783400b57000840a040183c1a1b70001498290183402007000140808018363e0070001408720180426007000140815068780200700084081501834021a7000144a03068041800700010be03068043400700478082901834020070001408540a8340200700014091d0400c1a007001a80a08018341800700014be15018340200700014085706804000b70001408080080016497
  | 7, 2, 10 => 0x14100109830000b70001408150803402007000140855018340222700014ca150183c1a007000dc420502020020b70001528030680400187000840a040400426327000840a042b80c1a0170001408080183644007000840a040400c0249700010100306a1034007000dc0808018043400700014083d0a80c2600700010100306c8434007000140920018340200700014105106804000b7
  | 7, 2, 11 => 0x1408089303402007000bc100306804002e7001a8420502020061370001408081a0046400700014ca150680464007000840a0801804260c7000141a010d830000b7000840a0406804641b7000141208080340200700014080806c9402007000000a150a034020060001536040400c020070001408080180648337000840a082880c1a0170001409230183402007000142a030783400187
  | 7, 2, 12 => 0x840a04041141a0170001408940183c1a007001b40a040400426007001a842050200c1a1b700014ca08520046400700014100d0083000b57000840a0306804360c7000840a04041041a017000164e08018340200700014060d008c00018700015dc4c0400c1a00700074080343804360070001408034303436007000140808069a4000b7000142a0d008c80018700014ca030680460007
  | 7, 2, 13 => 0x14080d0086e56007001b40a04068043600700014088e01834032a70001006010986c34007002345e080183c1a007001e80a5d0400c1a017000003a040400c38006002ac6e21028101003700014080306806520070001408080a004260070001410031a004180070001408660180400337000840a040400c1a69700014080801835fa007000140808018340328700014091d3900c1a007
  | 7, 2, 14 => 0x140815078346400700014085501984021f7000165a150183402007000740a040400d000070001408150181c0200700014092c01834021f700014082501804003370001408034d00436007000140808608046433700014dc1506804000b7000140814068043600700014089406804640070001412110183402007000840a040403c1a0b7002ac0a040400c1a007001a80a040400c00337
  | 7, 2, 15 => 0x14080801806620070001410036080418337000152803068041800700014105101984020070001409300183402007000165e0306804360070025408290180426007000140803068065c00700014088e01834021f700014083d0a834000b7000840a6e0a80c1a01700014087f33804000b7002345e080680464007000140803078346000700014087206804000b70001412080181c02007
  | 7, 3, 0 => 0xdc0a040400e6c01700074080843804000b700014080843034000b7004d45e08018340200700014081501834000a70001408010d8001633700014080d008c86000700014080801836680070001412080180426007000840a041e854060d7000142a030783418007000840a043f80cce01700010100d348c8340070001408089983402007000840a043900c1a017004c808290183402007
  | 7, 3, 1 => 0x14080306804a40070001408080080066b570001410030680672007000840a04018043633700014080306a00360070001410c806804180070001408030680670007001a84205020201a0b70001412030680436007000104a03068043400700014ba0820834021871b014ca150183402008000840a0806804180b7001a80808018343400700010100343804480070001409370183402007
  | 7, 3, 2 => 0x140811080340200700010100109868000b7000141003068067c187000140808018367a00700014ca150180400337000141003068067800700014080822984020070001010200183c1a0070001413140183402007000105203068067600700014060d008c018007000843a040400d0e0170001408080183c1b3a7000840a040400d0c0d7000142a0d008c81800700020060d3483034007
  | 7, 3, 3 => 0x840a040400d34017000840a04040501a017000141003068068600700014080306806840070001010200680464007001b44205020201a0170001408080f0042600700084080801804261a7000101a010d868000b7000142a033a03402007000140808068040141700014100d00832800070001408080801c020070001408540400426007000840a04044fc1a017000142a030080030337
  | 7, 3, 4 => 0x158c040400c1a007000140894018040033700014080801834007870001409490183402007005200803068068e007000140808080042600700014080d0f0043600700010100d0086800b5700084080306804361a7000140803068068c007000140894018d0020070001409450a80c02007000740808018701a007000140808018340344700014085406804360070001032082083402007
  | 7, 3, 5 => 0x14080806a00000b700014083d040346400700014120806804000b700014be030084c18007002345e08018040033700014094b018340200700014080801834011b7000140810068043600700054060d00868001870001408150183c003370001694150183402007001bc0a0404004640070001010031a00434007001942a03068043400700254082906804000b70002040030680418007
  | 7, 3, 6 => 0x14080806804500b7000840a040400c1a807000140803008c000337000dc0a040400c02007000840a090400c1a01700014980801804260070001408080183642007000740a040403c64007000140815008c8003370001010033486800337001bc0a0801804180070001408110181c0200700014085f01834020070019410035200434007000852a041480c1a017000840a040400416337
  | 7, 3, 7 => 0x54ea4040400c1a017000102a030783434007000bc100306806a20070001409500a80c1a00700014080828034640070001408110180426007000149803068043600700014094f018581a0070001408080e03464007000101003608043433700014094e0183402007000112803068043400700014080806804014d7000147a0801834180070001408080183698007000140808400c800337
  | 7, 3, 8 => 0x84080806804340b7000140808ab034020070001409550a80c1a0070013c0815018340206700014100340030003370001408080784c64007000840a047b80c1a0170001408570183c1a0070001408080183c00497000740a040400c000a7000102e080183c1a00700014100306806a8a070001408550183c1a1f7000740a080183c1800700014081501a2c1a007000142a030083000337
  | 7, 3, 9 => 0x740a041280c1e007
  | 8, 0, 0 => 0x2812ae080183402008029740808208340200802020060d008680033802820060d008316c00802994080801a900200802810100306af40200802020060d0086c3400802aec08080180400338028102a0306804001880001408030084c36007029940815018340200802810fe080180400338028101003078581a0084a81010030680434008028101003068056800802020060d3380434008
  | 8, 0, 1 => 0x1093c0a040400c1a018468105e0801834020081081408080183548018001a80a040400c1a007028105e08018042600802b140808018340200802810115a01834020081b814080801834020084a81010290183402008028101003068067c00802810100307834000a8021fc1003068043400827814080806804000b802810100d52004000b802d640808018040033802810100306d6002008
  | 8, 0, 2 => 0x840a040400c0213700014080d0086c000b702812be0801834020087b01408150183402008ac8101003068043400802822bc03068041800802810115d018340200802810100306806a80080001408080084c000b70e8140803068043600802810100306804002e8028105e03068043600802810100306804015c80e8140808018042600802810100306806b60080001408250183402007
  | 8, 0, 3 => 0x140808018d00200700014ca150183402007028101003068061a008028102a0306a1c020081b014080801834020080001408080680400b573681408080183402008000840a0401834021b7028102a03068043400802810060d0084c36008028101003838340200802810111501834020084681408080183c1a008028102a03068041800802810aa0306804001f802810100306806c0008
  | 8, 0, 4 => 0xe814080806804000b89a81408080183402008468141003068041800802c2c080801834020080297c1003068041800802810aa0306804360080281010036a834020080281010d401834020080281010920183c1a008028105e0806804000b800014ca0801a900200710816a4040400c1a01802810aa080180426008000142a03068040018746814080806804640081b8840a040400c02008
  | 8, 0, 5 => 0x13014080801834020080001408150183c1a007108740a040400c1a0180281010030084c001880281052150183402008a98140808018340200800014080801b040233702810116101a68020080001408940183402007028113c290183402008029940808018042600810814082f0400c1a018028119208018340200802810100306804012a82e0840a040400c1a0180281010030680448008
  | 8, 0, 6 => 0x1081408080183402138000140803068046000702810116201834020080001408150680464007000101003069a434007000140808640340200702821240306804180081081408e10400c1a01802974081501834020081081408080183c1a008000840a0404034020b702810100d0084c000b802810060d0086c0018802994080306804360080281010110183402008002345e080183402007
  | 8, 0, 7 => 0x2812cc0801834020081081408550400c1a01802810100306804010c81081410030680418008468140808018040033802b8008080183402008000142a030680418007028113c15018340200802810aa0806804000b80281010030680400df802020060d0086aca00802810a8080183402008108140808068046400802810100306806c8008028102b61018340200802810100306806c6008
  | 8, 0, 8 => 0x7b0140803068043600802810116901834020080281010030084c1800802810100d00800300b802994080806804000b802810f2080183402008028102a030680400068b401408080183402008000101020018340200702810100374834020087b01408080180426008028101051018340200802810100306805a2008b3814080801834020080281010030084d42008350840a040400c1a008
  | 8, 0, 9 => 0x2810060d438043600800014083d0400c1a00702810060d0086c340081b01408150183402008468101003068043400802810060d0086c18008001bc0a040400c020078b01408080183402008108140808018340218802810109201804003380281010030084c3400802810100306806a200810814ca040400c1a01802aec0808018340200802812d608018040033802812d4080183402008
  | 8, 0, 10 => 0x20212403068043400802810100d5200464008028101003078350800802810aa080198402008000140808018701a0071081408080180400338028200674068041800802810112c018340200800014080801a0000337b6814080801834020080281052030699c02008b601408080183402008000740a040400c1e007000140815018040033702810520306804001f82781408080183c1a008
  | 8, 0, 11 => 0x281052030680436008278141003068041800802820060d5200418008028102a03608340200802812dc08018340200802810100306804002880001408080183c2600702a789808018340200802810108e018340200802810102901804260080281192150183402008028102a0306804012a8029b80815018340200827814080806804640080281006e40680436008000140808019401a007
  | 8, 0, 12 => 0x1081010030680434008028102a030699c02008028101003068058e00802810060d0086e8e0080001408080084c640070001408570183402007000140808018040049710bd80a040400c1a018028bc100306804001880281010880183402008028102a0306804001f800014085501834021f702810100d00830000b800014080307834360070297408080180426008000102a030680434007
  | 8, 0, 13 => 0x28113c08018042600810814080801834021a8000dc42050202006017b801408080183402008028102a0306b2c0200800014080d008c8360074a8140815018340200802810100d43804000b802812040801834020080001410510183402007028101161018042600810814080801834020c80297408030680436008740140808018340200802810100306806de00802810100d00868000b8
  | 8, 0, 14 => 0x14080801834d2007028102a030680400338028101003068061200802020060d00868017280296c08080183c1a008028102a030680436008028105e080183c1a00802810100306dc40200800014060d0086c18007028113c0306804360080294c080801834020080281010c10687802008108140808018350e01802812c203068043600802810101501804260080001410030084c18007
  | 8, 0, 15 => 0x8f0140808018340200802810060d0086c0006802812ba03068043600802810100306805f800802810100306806ca008278140808018040033800014080807834000b702810fe15018340200802810115e0183402008028105e08068046400802810102906804000b802dcc0808018340200802820060d008319a0080281010030084c0006802810100306804a40080e81408080183c1a008
  | 8, 1, 0 => 0x14087f0199c02007468140857018340200810814ba040400c1a0180e814100306804180087b01408084903402008000140872018340200702810100306dd4020080281012080183402008028bc100306804180080281010030084ee800800014dc150183402007000840a040400c1e0d702974080806804000b802812d41501834020081081408081480c1a0180e81408080680464008
  | 8, 1, 1 => 0x108140808018366c01802810aa080183c1a008108140808b080c1a01802810101506804000b800014100d00830000b7278101003068043400802810060d00c343600802020060d520043400802d64081501834020080281010030680401188028102b1901834020080e81408250183402008000840a04040340232702810100d0084c64008028101003068040049800014083d0a80c1a007
  | 8, 1, 2 => 0x281011770183402008028111c150183402008029b80803068043600802810aa080680464008001a8420502020060d71081408080a80c1a01802810be080183402008000840a0801834020c7028101176018340200810814089e0400c1a01802820060d0084c180081b8840a040400c1a01800074080801a1c0200700014080801a181a007029b8080801804260080001408030086c00337
  | 8, 1, 3 => 0x2810060d0086c001f8028105e08018040033802812d608018340200800010060d0086c340070295410030680418008108140808018340206800014080801a68020070281006c1068043600802810100307834001880281010030084c001f802820060d00830e60080299408080183c1a008001b40a0404034020070001010030084c3400702810100d008000c0b80281010036080426008
  | 8, 1, 4 => 0x2994100306804180080025408290183402007000140808008001633702810980801834020084a81408030680436008368840a040400c1a0181081408088a80c1a018990140808018340200802810060d33804360080e8140808018040033802810100d008c80018802812f208018340200802810be03068041800802de0080801834020084a814080801804260080299408080680464008
  | 8, 1, 5 => 0x281010c106804000b810814dc040400c1a018028101003bd0340200802810fe08018042600802810060d0086c003380e8101003068043400802810060d0086c010c802cb4080801834020082e810320801834020080281010030680676008029b8080806804000b8000840a040400c02337000140808018350000700014120801834020070281010030084c3600802820060d0083000188
  | 8, 1, 6 => 0x2812f808018340200802020060d0084c3400802810100d33804000b802810100306804017282781010030680400068000140854040340200710814080801b041a0180281010030783418008a98840a040400c1a01802810100d008003e0b802810aa080180400338bd8140808018340200802810fe03068043600800010100d00868000b7a4014080801834020087b01408080183c1a008
  | 8, 1, 7 => 0x2812fa080183402008028101003008003033802810100d008c83400810a540a040400c1a0187b014100306804180080299408080180400338028101003068040022810814080801834ce01802810100d008c81800802d640808018042600802820060d0083000a084a814080806804000b810814080801834021f80281010030783434008028101025018340200800084080801834021a7
  | 8, 1, 8 => 0x2820060d4380418008000149808018340200710814080801834021b802820060d008303400802810100306e000200802810100306806fe008468140815018340200802810100d008001633800014be0306804180070281010033a0340200802df80808018340200802810100d0086c000b80297410030680400188021541003068043400802810100d438046400802d6408030680436008
  | 8, 1, 9 => 0x297408080183c1a008368840a040403402008028101003078701a00810814087f0400c1a018028101003068053000802020060d0086800188000140811018340200702810109d018340200802d28080801834020083281010030680434008028202a03068040018802994101501834020085b8141003068041800802810fe0806804000b810814080801834023380281010290183c1a008
  | 8, 1, 10 => 0x1410030783418007028113c080183c1a0087b0140808018040033802820520306804180080281010940183402008021541020018340200802e080808018340200802974080806804640085181408080183c1a0088b0840a040400c1a0180281011610183c1a0080001408080783464007028102a9201834020080001408080181c0200702810118101834020080281010290680464008
  | 8, 1, 11 => 0x28101003078340006802810060d0086ca40080281010030680460008028101003068059a0080281010150680464008028101003c20340200800014100d008c818007028101003008680033810814081501834020080294c08030680436008029741003068041800802e0c0808018340200810816b2040400c1a018028101003008300033800014080801834000a70281010150183c1a008
  | 8, 1, 12 => 0x2820060d008300006802820060d00d501800802810102901804003380281010030084c00498c30140808018340200802020060d0086b0a008029740808018340218802810100d008c8000682e0140808018340200802020060d0083034008028202a03068041800802a781003068041800802d64088801834020087b01010030680434008029580808018340200802822c2030680418008
  | 8, 1, 13 => 0x2810100307b041a00802810ec08018340200802e2008080183402008028101161018040033802954105101834020084681408030680436008000140808008c800337029b808080183c1a0080281010038983c1a00802974080801804003384681408080180426008028130e080183402008029740808018d00200802811c208018340200802810100306804012480001408080183c00337
  | 8, 1, 14 => 0x2781412080183402008000140888018340200702810100307834001f802810100306804018980281010c801834020080281010150180400338029740894018340200800014080801a2c1a0070001410030083000337028113c080180400338000101003078343400702810115a01804003382781408150183402008029b808080680464008028102a0306a90020083d01408080183402008
  | 8, 1, 15 => 0x28101003008000c33802022c203068043400802810060d0086dc6008c58140808018340200802810100d008c8001f84a81408080183c1a008028112403068043600800010100d008c83400702810aa082283402008029b8100306804180080281010c106804640082e81010030680434008c5014080801834020080013c08080183402067028101092018042600802020060d0086994008
  | 8, 2, 0 => 0x46814080806804000b8000140808019840200702810aa0801834021f80281010030783436008108140808018042600802820060d00830001f800014ba080183402187020202a0306804340084a8140808068046400802810d008018340200800020060d00830340070227810030680434008028129e080183c1a0080282006c1068041800802810100d33804640080001408150180426007
  | 8, 2, 1 => 0x299408084900c0200802e380808018340200802810fe080183c1a00802810100d008c83600802810100306804018d8028101003079681a00810a340a040400c1a01827814080808034020084a81410030680418008028102a03068046000802810100306804000e8108140803068043600802810118c018340200800014080306804a400702820060d33804180080281010570183402008
  | 8, 2, 2 => 0x1081408084900c1a0180281011910183c1a0080e814081501834020080281010030680400a08029940872018340200802820060d0083000338029b808080180400338028105e15018340200802810fe08068046400802820060d0086c180080001032080183402007001b44205020201a0170281320080183402008a40140803068043600802810118f018340200802810100d008c800338
  | 8, 2, 3 => 0x28102a03068042600802e4c0808018340200810814080806804000b800014085f01834020070281010030084efe0082781408080181c02008028101003008003e338c90140808018340200813014080801804003380001010030086800337278140811018340200800014081506804000b7029fc100306804180080281010036080400338028101003068054200802d6408080183c1a008
  | 8, 2, 4 => 0xca014080801834020080299408080a034020080202006c1068043400802d64100306804180085b81408080183402008028107a080a80c1a008278140808018042600802810fe080199c0200802810107201834020084a814080801804003380001408080183508007000dc0a040400c020073701010030680434008028101003068070a008029b810150183402008000840a040a80c1a017
  | 8, 2, 5 => 0x7b014089e040340200802810100372034020080281010030086c0033802020060d00868001f802810aa150183402008278140803068043600802810060d5200436008028113c550183402008
  | 9, 0, 0 => 0x4a814080801834020080281010030699c0200802810100306804001f800010100306804340070281010036083402008029b8080801834020080001408080180400337028101003068040006802810101501834020080001410030680418007028113c0801834020080281011610183402008000140808068046400702974080801834020080001408080183c1a0070281010290183402008
  | 9, 0, 1 => 0x28101003068042600800014080806804000b70e81408080183402008028105e08018340200800014080306804360070001408080180426007278140808018340200802810100306a9002008108140808018340200800014081501834020070281010920183402008468140808018340200802d640808018340200802810fe08018340200802810100306804003380281010030680436008
  | 9, 0, 2 => 0x2810100306a1c02008028101003068043400802810100306804180087b014080801834020080281010030680400188029940808018340200802810aa080183402008000840a040400c1a017
  | 10, 0, 0 => 0x1408080183402007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7e01f81ef0f1e3c6c000007fff000000000000000000000003fff8000000003ffffffff800001e003fff800001fffc00003ffff00e380003e03e0ff01fc071fe07ff81f000e0fdf08787f1e09f0f0f000071c6e71e6733366cd6e66555ffffffffffffe00000000000000
  | 0, 1 => 0x1c7fb9ff9ffcfdfbf7ff9f77ffff03f00fc0f00000000000000000001f807e07bc3c78f1b78799e1ffc0007ffffe0003ffffc0000f0e380003e03e0000000000000000000e3fdcffcf800000000000003c007fff000003fff800000000001f83f007ff8000003fff03fff0c
  | 0, 2 => 0xfc0000000000fcfdffffe000000000e001cfe000000fdf80fcf8300007e00000000000000007ffe000000000000001fe03c00c3fc0fffffff81fe07e10f0e1c3921e19807e003fe001ff8000fffc00003cc3f07e00fff0000007ffe00000001c700007c07c1fe03f80e000000
  | 0, 3 => 0xfc1f803ffc0000000000000000071c0001f01f07800f0030f0033ffff81f807e07bfffffffff8799e0000000000001f9fbf7efc00000f03e07fc003fffffe0007e000798000fffffffff800000000fffffffff8000000003fff80000000001e003fff80000000000000000000
  | 0, 4 => 0xf03e07fc003ff0001fff81fff867fff03f00fc0f7ffffffff0000003f0000007e0000007ffe07878180003f03fc0fc20000000003c330f001fffc000000001ffffe0000787fcfc01ffff00000000000000000000000000003fffffffffffffffffc0000000000003fff0000000
  | 0, 5 => 0xf000000000000fffe00000000007ffffffe00000000000000000000000000000000333366cd6800001fffc7008c00c1ffffffffffffff000007e01f81efcfdfbf7e00000071c0001f01f07e00fc038fc03bc3f000000000000007ffe0000001fffff007ff80000000000000000
  | 0, 6 => 0x7e01f81efffffffffffffffffffc00000007fffffffffffc000007e00000000000000007ffe0000000fc03f03de1e000003c3cc0000007e01f81e0000000000000078e3fffe0fe0f807f01fc700fc003ff81f8f81f87c3c070e4f87981fffc0ffffffffffffffffc000ff
  | 0, 7 => 0x7e01f81e0f0e1c3921e1980000e001cfe007e7efdfbffcf8300007fc6e71e6733366cd6ffff541f8380073f8000003fff03f3e0c000007e01f81efcfdfbf7fe1e6780000000000007f8000000ff03c00000000000003f3f7efdf800001e0000007ffffffffc000000000f
  | 0, 8 => 0xfffe000000000000000001fffff87000001f00007f80fe030ff03fc38e0000f80f800007f0007f8019ff800fffff801fffffff00000fc0000000000000f001e0061e00678000fc0ff03f0f878f1e360f0cc038e0000f80f83fc0000007f81e01f83f007ff801fffc000fc000f3
  | 0, 9 => 0xfffffffffffffffffffffe00000071c0001f01f07ffefffbfff03fc38e0000f80f83fc07fffc7ffffe0003f00000001fe0000003ffff00ffe0003ffffffffe00001ffff8000003f00fc0f7fffffffff0f33fffffe07f81f8400000000000000007ff000007fe0000000fffff03
  | 0, 10 => 0xfc1f800000000001fff81fff807800fffe0fc007ffff1e00fffff3ffffffffffffc0007ffe07ffe181ff00007c07c1fe03fffe3fc0fff03ffffc003fffffe0007fffff9f80003fe000007fff000000003c3c007fff000000000000007ffe0000038e3738f33f9fbf7eff332aa
  | 0, 11 => 0xffff803fffff0001ffffffff878000ffffcffcfe666cd9adccfeabffffffffffffffff800007fffe1e003fff800001fffffffffffffff001ffff9ff9ffffffbf7ffffff8000e3fc000007e7e00000fcfb83fff8000000003ffffffff80001fe003ffff3ff3e00000000000000
  | 0, 12 => 0x1f8000001e3c01e1e060000fc000fc00000000000fffc03c007fff07e07bffff8f1b7ffffe1f83f00000000000000003fff00fffe380463866030264ca40608a800003f00fc0f7878f1e36fffffc00001f807e07800078f007878180003fe37fff33999b366b7fffae
  | 0, 13 => 0xfffff81fe07e1ffffffffffffffffe0ffffffe007ffffffc0fffff038e0000f80f83fffffffffffffe1c700007c07c0000000003fc0000001c71b9ff99000000000000000000e38dce3ccffffffffffffffc0007fffffffff33366cd6fffffe1f800fc03f03de1e3fffdbc3ccf
  | 0, 14 => 0xfc7f803ffc1f0001fff8ffff8678000000000007fff00000ff03c03fffe00fffffc0007ffe07ffe181ffc0fc7fffffe1e3fffffc3ccf000000001f81e0001e3c6c000078000fc000fc000000f1e00fffc33c0f81ff000fffffffffff8001ffe38ffff83f83e01fc07f1c00000
  | 0, 15 => 0xfc1ffe3ffc1ef0f1fffedfffe78000e3fdcffcf8000fdf80fcf833c7f81ff07fffffff80fff8001e7ffffffffc07c000000000000000fffe0000000000000000000000007ff0001ffffffffffffffffffffffffffffffffffff800000000000003fe3738f3200000000000000
  | 1, 0 => 0xf0f1e3c6c000000000e3fdce3ccfe7ecd9adfcfbabffffffffffffc00000000000001fffc7008c00c00604081000c1100fc1f803ffc000001e3c01fff86071c0001f01f07ffffe038fffffc0007e00e7f0000007efc07ffe1800038ff73ff3f999b366b7332aa
  | 1, 1 => 0xf001fffc00000ff0000001ffff87ffffffffffff800000000fffc03fffffff000003ffffffffffffe1e38ffff83f83e001c0070403f000001c71b9ff99cccdfbf5bf9f577800fffe000000000000000000000007ffee71e67f3f66cd6ffffd41c03f007c00000003f8003fff0c
  | 1, 2 => 0xfffff81fe07e10f001c0101e01807e0fc01ffe0f0000ffff6fffc3fffffe00fff003fffffffffffe181f83f007ff800000000003fff00f03e07ffffffffffe0007e0007f871c03f1ffdff7ff8ffe3efff3fc0000000000003ffffffff800001e38ffff83f83e01fc0000003f00
  | 1, 3 => 0x7e01f81e000000001e1e0007fcfc01ffff07f80ffff8fffffc3f00000f800000007ffe07f8019fffc7008c00c06664c9948ccd55000007e01f81effffe3c6dfffff800003f00fc0f7800f0030f0033c0000000e00e03fc07e01c7f81fe0000000000001fffc000fc000f3
  | 1, 4 => 0x1c71b9c799cccd9b35bf9f5507e000000fc000000fffc000000000071fee71e67fff66cd6fffdf400000fc000001e1e000003c3cc0ffffc7fb9ff9fffffffffff9f77ffff1c7230033199902052030547c007e070000003c3800000786601ffc0007ffffe00000000000000
  | 1, 5 => 0x1fffffffff000000001ffff80000e3fc000007e7efdfbffcfb83c000000000003ffffefdf8000001f83f007ffffe0003fff03fff0f0001c7fb9ff9ffffffffffffffff800fffe0fc0f007f01e0600fc03c0e01ff000f83fff8001c0001e600000fc03f03de1e3fffffc3ccf
  | 1, 6 => 0xfffe0003fffffffffffffe0000787ff0000000000000fffff000003c71ffff07f07c000000000000001ffc0007c0fc200003872400000f001f80000000fffe00001ffff80000e3fdcffcffe00fc038fc03bc00001f807e07bc3c7fffb7fff9e00038e3738f33ffff366ff332fb
  | 1, 7 => 0x1c71b9c799fcfdfbf7ff9f7787e00001ffc000000fffc0fff033c007fff000003c3c00000787981fffc01c8c70cc6664c994800055f001fffc1f81efffe00001ffff87800fffe000007fff00000ff03c03f07e00f800000007ffe07ffe1800038e3738f33999bfffb7fffae
  | 1, 8 => 0xf0e1c3921e1980000e38dce3ccffffcd9adffffebff07ffffff07bfffffffb7ffffe00038ff73ff3ff9f800003f3ee00001ff1ffc7f9cccd9b35b9f9dd7800fffe000007fff00000f0f303fffffffffffffc3c78f1b78799e0003ffc000001ffe000003ffff0
  | 1, 9 => 0x7e01f81effffe3c7fe1e7f8000e3fdce3cffe7ecd9bfcccbac3f00000fff0000007ffe00000181c700007c07c1ffffffffffc0ff0000000000000000000001e1e00000003f00fc0f000000000f0f33c0007ff807e07bc3c78f1b7fff9e1c700007c07c1ffe3ff8fbfc0ff
  | 1, 10 => 0xfffe3804600600000000000000007ff0001fffff8000fffc0000033c007fff07e07bc3c78f1b78799e00000fc000001ffe000003ffcf00001c71b9c799cccdfffff999578000e3fdcffcfe666cd9adfcfbbc0000000000000000000007fffffe003fff800001fffc00003fff00
  | 1, 11 => 0xf001fffc1f81e000000000000007ffffc0ff03f080000e1c00f0c003fe0000ffff800007fffc00001ffffff03fc0fc21e1c000003c3300fc00000000000001fff81e1e00781f03fe001ffffff0003ffffffc00001f807e07bfffffffff8799fe38ffff83f83e000007f0003f00
  | 1, 12 => 0xfc1f803ffc00000000000000000000fffdcffcffe7efdfbfffffbc00071fee71e6400000000000001e07c0ff83f7ffffffc78ffc3cff000007e00001ef0f00006c00061f81f03f00000f7fff0003f00030c0000000000003fff800007fffe1ff83fff800001fffffff03ffff0
  | 1, 13 => 0x1c7fb9ff9ffcfdfbf7e000000000ff8dce3ccffe6cd9adffffe838e0000f80f83fc3ff0fcff87ffe003fff800001fffc000ffffff30e380003e03e0fffffc07ffe07f8000ff8dce3cce666cd9adcccaabc007fff000003fc0000007f81e1e07c0ff8007ffffffffffffffff
  | 1, 14 => 0x1f800000000001fff81fff867fff0001f01f07ffffffffff03fc3ff8000fffffc0007ffffffffffe003fff800001fffc00003ffffff00007e000000fffe00001ffe7807fffc01ffe000000ffffffffc303807e00ffe0000007ff007ffe1800038e3738f33fffffffff332aa
  | 1, 15 => 0xf03fffffe07fffffe0007e1e1f9871c0001f01f07f80fe038fff3fc0007fffe71e6733366cd6fffff5e07c0038007c21e1c00024000300fc1f803ffc000001fff81e1e060000fffffffff800000000fffc33ffffe00ffff80000000000000000000000000000000000003c3c00
  | 2, 0 => 0xfffe07e01f81ef0f1e3c6de1e67f803fffe0000fffff00007ffffc00000000e00e03f3f7efdffe01de1f83f000000000003fff0000000f007fffc1fc1f00fe0000e01f807fe0ffffffe000000fffc0fffc33c71ffff07f07c03c00f030078001c700007c07c1fe03f80e3fc0ff
  | 2, 1 => 0xfc1f803ffc000001fc001fff86000003f00fc0f787ff1ff7f0ff3fffffffffffffffff8001f8001e7e07c0ff8007fe00000000000000f00007e01f81effffe3c6de1e678000e38dcffcfe666fdfbfcccabc00f8000000ffc0000001f8000061ffc0007c07c1fe03ffffffc0ff
  | 2, 2 => 0xff80003e03e00001fff800000007e0fc01ffe007fffffffffffffc00000000000000007ffe07ffe180003f0000000000000000000000ffffffffffffffcfdfbf7ff9f7787e0fc01ffe000000ffffffffc3c00001f807e07800078f1b00001ffffc000000001ffffffffc000f3
  | 2, 3 => 0x1c71b9c799cfcf9f3db9f9dd7ffffc01ffe007ffffffff0000000007fc6e7fe673337efd6ffff5c1f83f007ff8000003fff03fffff0001fffffffff00000000000000000003f00fc0f78780003600030c000000000000000000000000001ff83ffffff80000000000000000
  | 2, 4 => 0xf001fffc00000f0f000001fffe0071c0001f01f07f80fe038fffffc38e0000f80f83c3c78f1b000001fffc0007c07c000000000000000000000001f8000001e3c01e1e060000e38dfffffe666cd9adcccabc0007fffffffff33366cd6e665541ffff007fffc20003fff27fff0c
  | 2, 5 => 0xf001fffc0001efffe0006dffff9f81f03fe000007fff0003f0003c3ff07ffffff003fff800007fffe1ffffffffffffe0003fff00000000e380003e03e0ff0000070000798000fc0000000000000000000003c0f81ff000ffffff800000001e1fffc0fc7ff7fc00000000000000
  | 2, 6 => 0xfc1f8001f8000001fff81fff8600000000000007878f1e36f0f33ffffffff000003ffffffff80000000038e3738f33999b366b7fffff0e380003e03e0ff01ffffffe07fffff00000fc007fffffffff0f033ffffe07f81f843c3870e48000001f83f007ff8000003fff03fff00
  | 2, 7 => 0xe380003e03e0fff1ffc7dffe7f80000000000000000fffff00003c00071c6e71e6733fe6ff7e67f55fffc0fffffffe01ffffffc0000f000007fc003ff00000000000079871ce3fdfffff8000000000000003ff8000ffffffffffffff8001ffe0000ff80003dfffc000d8000f3
  | 2, 8 => 0xf03e000000000fffe0007e000007fff03fff03ffffff0e1ff0003cc00001f807e07bc3c78f1b78799ffffffff83f03c000000000000000ffe0003fffff0001ffffe00000781f03fe001ffffff0003f00000038e0000f80f80000000000000001c700007c07c00003f80e00000f
  | 2, 9 => 0xfc1fffbfff9ffcfdfffffffff78000fc00000000000f1e00fffc003fe0000f80f800000000000000000038fff38fff999b366b7332fb0fc1f81ffffe10001fff81fff9e7800fffe000007ffff1e36ffffc03f07e00fff0000007ffe07f8019fffc0ff8007ffffffffffc000f3
  | 2, 10 => 0xff9ffe3ffffefff1ffffdfffff87ff0001f03f0ff80fe1f9ff03fc000000000000333366cd6800001ffffffffffffe0003ffffc0000ffffe000000000ffffffffffffff80000000000007ffffffff0000000000000fffffc0000000000001e00038e3738f33999b366b7332aa
  | 2, 11 => 0xfc1f803ffc00f0f1fffedfff8607ff0001fffffff80fffffff03fff8f81fff80ffffffff01fff81fe1f83ffc7ff83c000000000000000001fffc1fc1f00000000001f80071c03f1ffdff7f80fe038ff03fff8e7ffff80f83fffff01c7ffffffffffffffffffe1e3c78d800000
  | 2, 12 => 0xfffff803fffe0fffffffffffffff800fc00000007fff00000fffc000007fff000000000000007fffe0038c00003f83e000007f1c00000000000000000000fe03f8e01f80071c03f1f01f07ff8fe038fff3ffffffffffffffffc07f01c7f81ffe00c0ff80003e01fc0001c00000
  | 2, 13 => 0xf1c7f81c00401000e0038200180780003f0000007fff00000f0f303fffffffffffffffffffffff81fffffffffffffffffffffffffff0c0fc1ffe3ffc1e0001fff81fff86071cfc01f01f07f80fe038fffffffff8000f80f83fc07f01c7f81ffffffffc7ff83dffffffffffffcf
  | 2, 14 => 0xffffffffffffffff1ffc7dffe7f871c0001ffdf07f80ffe38fff3fffffffffffffffc3c00000787981fffc0000000001e1c3872400000fe39ffffffbfeffffffc7dfffff8000fffffffff8000000000000003f07e00fff00000078f00787819fffffff83f03dffffffffffffff
  | 2, 15 => 0xfc1f803e040000001c3801e1807ffcffffffff07fffffff8fffffc3f07ff8fff003c3c7ffe07fff99fffffffffffffe1e3fffdbfffcfffffffffffc00fffffffffffffe07e0fff1ffe0f7878f1e36f0f33fffffe00fff0000007ffe07ffe19fffffffffffffffffc78dbfffff
  | 3, 0 => 0xfffffffffffffff01ffff1fffffffffffffffffffffffffffffffc00007e00fff000000000007ffe181f83f007ff8000003f8003fc00cffffffffffffffffffc071fffffffe0fc01ffe007ffffffc0fffc303fe7e00ffff83fc07f01c7f81ffffffffffffffe0003c7803c3c0c
  | 3, 1 => 0xfe39ffffe03e0ff01fc071fe07fff1c0001f01f07ffffe038ff03fff8e7ffff80f80000000000000001c000007ff0000003ff803ffc0cfffe07e000000fffffffffe1e607fff03f1ffdff7fffffffffff3fc38e01f8ffeff800000000000001fffffff800001fffc00003ffff0
  | 3, 2 => 0x1ffffffffffffffffffffffc3ccfffffffffffffffffffff81ffffe7ffffffff01f07fffffffffffffc38e71fefffffffff7ffdffffdfe0003ffc000001e1e000003fffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24944fe0bf8bef0f1e3c6de1e67ffff92490930ad554a953f000003fffc924849857ffffffffaaae01f243fffa92281fffd5ab03ffff04e38912fe4beaff01fc071fe07faa55252e5fda0ad2cf1e09f0f0f0492f1c6e71e6733366cd6e66555fffffffffffff5552a54feaa8ff
  | 0, 1 => 0x36dfcffbbffbffcfdfbf7ff9f77ffffb7f95ff5fd554a953fa0a33c92513f82fe2fbc3c78f1b78799e0dbc00056dd7e0002a54fc0000f4e38912fe4beaaa01500715407f9b6fe7fddffdfd454a953fa8a3bfe487fff524503fffab5607fffe11f83f487ff800aaaffff03fff0c
  | 0, 2 => 0xbfdf249212615fdffffffeaab800360e521dfe002a2afdf80fcf8322407e90524001555ab5607ffe009861225bc93d5fe03d80c3fc0ffdb6bb01f407410f0e1c3921e19847e09097092f52aabfffc0555fce3f07e90fff001555fffe07ffe189c71225fc97d5fe03f80e3fc0ff
  | 0, 3 => 0x8fc1fa43ffc00000152a0155406271c4897f25f57d00f8038fa03fffffdbfcaffafffffffffffaff9e6dbe092424c2bf9fbf7efd51600703e05bc003ffaaa80007e0007980006db6f6cf5000000000aaa3fffffc924849857ffffffffaaae01f243fffa92281555000002aa8f0
  | 0, 4 => 0x703e05bc003fffffead5feaabf9ffffb7f95ff5fffffffffff5ff3e3f05a90aff001555fffe07afe180001201a8028000000000028030f921fffd49140aaa8000015547867fcfdb7ffff55500a9538aaa3fc0000000000001555ab5602aae01fffe492424c2bffffffffd55700
  | 0, 5 => 0xf921249000000fffead580aab807fffffffadbaad554a953faaa3c0db7c124849857b3b76edfa224019240600880080aead5ab015d71036df4ff2bfebffcfdfbf7fe9f67a71c4897f25f57f00fc038fe03fe3f04800849001555fffe02aae01fffffda7ffc2b5552a54feaa80c
  | 0, 6 => 0x24944fe0bf8bef5f7efdedebfe7ffffff69adb0affffffffffffc032487edb524503fd5ab5607fffe049289fc17f17de1e3c78dbc3ccf24944fe0bf8bea0a14286d41467d8e3b7680da0a807f01fc700fc0089293f8825807c3c2c584f87980edfc0b7d6dfff5552a54fc000ff
  | 0, 7 => 0x24944fe0bf8bea5a74e9ed4b5e79b6fe769dff0afe7efdfbffcf8326d2ffd6f75e67777efdf6ffff551f83d4877f800aaaffff03f7f0cbfdf6ff2bfebffdfffffffebfe7a6184896f24f57f80f6030ff03feff7c924849857f7ffffffaaae01f242492149155fffd5ab015570f
  | 0, 8 => 0xffff249212615aaa952a7e0000027184897f24f57f80fe030ff03fd38e244bf92fabfc07f01c7f81feedc00b7d6da815552a5400000fc4c30912de49eafa01e0061f407f924a4a46a90aa7878f1e365a50c138e244bf92fabfc07f01c7f81ff1f83f487ff8000002a5402aa80c
  | 0, 9 => 0xfffffffffffffffffffffffffffbf7fcadffb7fffffefffbfff5bfd38e244bf92fabfd5ff57c7fafff9243f6da92281fead5ab03ffff006de0002b6ebf5557ffffeaab879b6fa7f95ff5ffeffffffff5ff3f6daec07d01d0428204084850061123ff4829257eaaad5abfffff03
  | 0, 10 => 0x8fc1fa435b4005557fff81fff807ed0fffeffca07ffff7ec0fffff3fffffffffffffffffffffffffff9ff3625fedfd5feaffffe3fd7fff93ffffd493fffffead5ffffff9b81002de000a05554000000003c3e487fff524503fffab5607fffe06dbf8f373cf3bf9fbf7eff736aa
  | 0, 11 => 0x8fdffa43ffebf5557ffffffff878925e7adcebcce666cd9adcceaabffffffffffffffffffffffffffff243fffa92281fffd5ab03ffff0fffffffffffffffffffffffffff9800e7fc848807e7e54a80fcfb83fffc924849857ffffffffaaae01fffffffffffff5552a54feaa8ff
  | 0, 12 => 0x4804a40bf8005051e3c01e1e0646c0fd20ffc002aabf7ec0fffc33f6d7fff7fe7fbffffbf7b7fffff1f83f486b6800aaaffff03fff00cdb43004628660302448a40608a924a27f05fc5f7878f1e36f0f33c92513f82fe2fbc3c78f1b78799e2497beb7fbf33999b366b7bbaae
  | 0, 13 => 0xdb6bb01f407415f5ebd792beb987ff0ffffffea07ffffffc0fffff138e244bf92fabfd5ff57c7faffe9c71225fc97d5fe03f80e3fc0ff16cbcf5bbff99888952a5b514570925e38dce3cceeefdfbeddddea8492f7dfff7fef33366cd6f775ff5faadfc57f97debeffffdbd7fcf
  | 0, 14 => 0x8fc7fa43ffc155557fff8ffff867c90dadea00a07fff56ac0ff5fc23f7fe90fffafd555ffffffffe1e4dbc9fc57fd7fe1e3e7cffc3ccf04940000b68be00014286c00007c6c0fd20ffc002aabf7ec0fffc31c0f816f000ffeaaa0001f8001e7638edda03682a01fc07f1c03f00
  | 0, 15 => 0xafd5ffe3ffcbef5f7fffedfffe79b6fe7fddffdffe7efdfbffcfbbdc3f816f049ffeaaa00a9f8001e7fffffffffffff5552a54feaa8ffffff249212615ffffffffeaab80036f00015b75faaabfffff555c3ffffffffffffffffffffffffffff3697feb7baf331112244b6aa8aa
  | 1, 0 => 0x2494048012014f0f1e3c6ca0a001925e7fdcebccfe7eddbadfcfbabfffffffffffffffffffffffffff92406008800800604081000c1108fc1fa43ffc005557fff81fff86271c4897f25f57fabfeaf8ff5ffe3f07e90fff001555fffe07ffe186dbf9ff77ff7fd9dbb76ffb3aef
  | 1, 1 => 0xf921fffd49140fffead581ffff87ffffffffffffffffffffffffffffffffffd6dd57ffffffffffffe12286d4a012802001c0070402b0016cbcf5bbff99dcddfbf5bf9f577c90fffea48a07fff56ac0ffffc2ed2fffef75e67f7fefdf6ffffd51e03f487db000aaaffab03fff0c
  | 1, 2 => 0xdb6bb01f407410f081c2121e01847eafd21ffe5f2aabffff6fffc3ffffffb4fff857fffffffffffe191f83f487ff800aaaffff03fff0c703e05bca4bffaaa80007e0007fb75e6ff7ffdff7ff8ffe3efff3fc492c104841847777efdf6aaae01638edda03682a01fc07f1c03f00
  | 1, 3 => 0x24944fe0bf8bef0f1e3c6de1e67e7fcfdb7ffff57fabffff8fffffe3f06c00fdb001555fffe07fae1992406008800802624489004c51024944fe0bf8bef5f7efdedebfe7924a27f05fc5f7850f1436f0a33d38e244bf92fabfc07f01c7f81fe000000000000000000000000000
  | 1, 4 => 0x124bcf5b9d799dcddbb75bf9f5547e0b5215fe002aabfffc0f5fc31e9af7fff75f67fff6fdd6fffdf440009fc012001e1e142803c3cc0ffffeffbbffbfffffffffffbff7f49a1852200331191020520305476486c075005003c3830600786600dbc00056dd7e0002a54fc0000f
  | 1, 5 => 0xdb6ded9ea0000000015547f9b6fe7fd8db8afe7efdfbffcfb83fffc924849857ffffffffaaae011f83f487ff954aaaffff03fff0f36dfcffbbffbffdffffffffbff7d8c2b7680d80a007f01ec600fc01c0e016f000faaaaa0001c0001e649289fc17f17de1e3c78dbc3ccf
  | 1, 6 => 0xffff2492b6ebfffffffffeaab87836f00010930a8000a953f000002c71dbb406d05402a00a838050000494000400c0200002042400000f921fffd49140fffead581ffff81b6fe7fddffdffe54fd53ffca3bc92513f82fe2fbd7dfbf7b7aff9e24978e3738f33999b366b7332aa
  | 1, 7 => 0x124bc71b9c799dcddbb75bb9b5547e0fd21ffe002aabfffc0fffc33e487fff524503ebe285007d79e0c9680148450cc44408104800055fdb5fffdff9feffffefdedffffffc90fffea48a07fff56ac0ffffc23f07e90fff001555fffe07ffe1824978e3738f33bbbf7efb7777aa
  | 1, 8 => 0x5060c1800a1800925e38dce3cceeefdfbeddddeabffd7ffffff7fbfffffffb7ffffe6dbf9ff77ff7ff9fbf7efff3eef124bd71fdc7d9cccd9b35b9d95d7c90fffea48a07fff56ac0ffffc3fffffffffffffebe7cf9ffd79ffd243ffda92281ffed5ab03ffff0
  | 1, 9 => 0x24944fe0bf8bef0f1e3c6de1e67992fe3ddce3dff676cd9bfcccbac1b00000adb00000054a800000189c71225fc97d5feaffabe3fd7ff00004a40090005050a1401e1e00000025b056c55000000000a0a33eb657ff87fe2fbd7dfbf7b7fff9edd792b5fed7fdffe3ff8fbfd4ff
  | 1, 10 => 0xc92030044004002000000004008036f00015b75f8000a953f00003ff6d7fff7fe7fbebe78f1b7d79fed041bfda92281ffe15a803ffcf0124bc71b9c799cccd9b35b999550925e7bddefdde666cd9adecebbc000000000000000000000000001f243fffa92281fffd5ab03ffff0
  | 1, 11 => 0xfdb5fffdff9feaaa94286d5547fedb5d80fa03a087870e1c90f0cc01b60000adbaa800054a9c00001fb6d7603e80e821e1c387243c3308fc16a421b4005557fff81ebf80381f02de001ffd5540003f0003cc92513f82fe2fbd7dfbf7b7aff9f638edda03682a01fc07f1c03f00
  | 1, 12 => 0x8fc1fa43ffc005557fff81fff865feffffdfffdffefffffffffffbcc92f3fee75e66a2a44896d451d4e97c9ff97f7fff5f3c78ffc3cff201405a0000bea0a00006c00061b81f02d80015fd5540003f00030c0000000000001555ab5602aae01ffc3fffeb6a81fffffff03ffff0
  | 1, 13 => 0x36dfcffbbffbffcfdfbf7ff9f77edb5ffbfeebecffefdfbedffffe938e244bf92fabfc1ff07c7f87fff243fffa92281fffd5ab03ffff04e38912fe4beaff01fc071fe07fcda5ffadeebcce666cd9adeeeaabe487fff524503fea2b0007fd1e0e07c0b78007fffffd5abfd557f3
  | 1, 14 => 0x8901fa41490005556ad581fff807fffdadffb7fffffffffffff5ffc1b78000adbafc00054a9f80001ff243fffa92281fffd5ab03ffff0f921fffd49140fffead581ffff847effd21fff0aaaabffffffffc323e07e90ffe001555fff607ffe1824978e3738f33bbbf7efb7777aa
  | 1, 15 => 0x703e95bd403ffaaa80007e14079a71c6db7f6df57fa8fea38fff3fc492f7dff75f6733366cd6f775f4a054003800682141000024000308fc1fa43ffc005557fff81fff8600006db6f6cf5000000000aaa3ffffffffffffffeaaa54a9fd551ff1202d48012000aaad5ab03d7f00
  | 2, 0 => 0xffff6ff2bfebffaf9f3e7fe1e67fc93fffea48aaffff56ac7ffffc0db7e16eedbefff3f7efdffe2ddf1f83f486b6800aaaffff03fff0030064ed00901500a80000e014007ff0ffffffea07ffffffc0fffff2c71dbb406d05403e00f838078019e73625fc97d5feaffabe3fd7ff
  | 2, 1 => 0x8fc1fa43ffc005557fff81fff86124a27f05fc5f787bf1ef6f0ff3fffffffffffffeaaa54a9fd551fee07c0b78007ff5550000fc000f3fdb56ff0bf8beffffefdedebfe78b6fe38ddf7dfe666eddbfcccabc0078000000afc0000001f8000069dfd225fedffffe03fd4fffc0ff
  | 2, 2 => 0xcff9b12ff6feaff57ffff1febffc7e0fd21ffe002aabfffc0fffc300000000000001555ab5602aae011203f48292000aaad5ab03fff00ffffffffffffffefdfbf7ffdf7fc7e0fd21ffe002aabfffc0fffc3092513f82fe2fa82850a1b50519ffffe492424c2bffffffffd55700
  | 2, 3 => 0x124bc71b9c799cdcf9f3db9b9d57fffff69fff0affffffffffffc327f2ffd6fffe67777ffff6ffff5d1f83f487ff800aaaffff03fff0c124bdf7ffdffb88891225b5547f924a27f05fc5f5050a1436a0a33e2404800000001555ab5602aae01ffc3ffffffa815552a5402aa8fc
  | 2, 4 => 0xf921fffd49140fffead581ffff8271c4897f25f57f80fe038ff03fdbaf256bfdaffbebc7cf1f7d29ffffff6b7fedfff5552a54fea80ff8d816a40bf8005557efd81ebf860925e38dde7dde666cd9adcccabc492f7dfff7fef33366cd6f775ff1f97f487ffc02aaaffff27fff0c
  | 2, 5 => 0xf935fffd491fefffead5edffff9b81f02de001aad5540003f0003c3ff87ffffff503ffffffe07ffff9fffffffffffffffffffffffffff4e38912fe4beaaa01500715407fc480fd20a4800000000000aaa001c0f816f000ffeaaa0001f8001e7fffffffffffff5552a54feaa8ff
  | 2, 6 => 0x8fc1fa43ffc005557fff81fff860000000000000282850a00505003fffffffd6dd57ffffffffffffe024978e3738f33999b366b7332aa4e38912fe4beaff01fc071fe07fffffb7695ff0affffffffff5fc336daec07d01d043c3870e48786611f83f487ff800aaaffff03fff0c
  | 2, 7 => 0x4e38912fe4beaff51fd471fea7f8000000000000000000000000000492f1c6e71e67337e6df6e66f546dbc09256dd7e0152a54fc0000f0000012c001ea00000000000079bf7feffffffffd554a953faaa3fc1b78000adbafc00054a9f80001ee0680b78003fd5550000d8000f3
  | 2, 8 => 0x703e049000215aaa80007e00000393f02df003ffd5540813f0003ceb655bf82fe2fbd7dfbf7b7aff9ffffffffffffff5552a54feaa8ff06de0002b6ebf000152a7e00007b81f02de001ffd5540003f0003cdbaf256bfdaffaaa854a1f5501fe9c71225fc97d55402a00e2a80ff
  | 2, 9 => 0xbfdffffbfffbffdfffffffffff7c6c0fd20ad8002aabf7ec0fffc033fe6c4bfdbfaaa8054a9c5501fe24978e7f38ff7999b366b7332fb8fc1fa4fffd405557fff81fff9e7edafffead8aa7ffff7ef6ffffc23f07e90fff001555fffe07ffe19fffe4b7c24fffffffffffd557f3
  | 2, 10 => 0xeffdffefffffefff7ffffdfffffa73d4897f27f5ff80fe139ff03fe6d2c904841847777efdf6aaae01fffffffffffff5552a54feaa8ffffff249212615ffffffffeaab8000000000000002aab56ac0555c0000000002922a80000000000001f3697ce3738f33bbbf7efb7777aa
  | 2, 11 => 0xafd5fec3ffc14f5f7fffedfff86277f4897fb7ffff80ff53fff03fdf8fa56ff92ffffea7f01fff81ff5fabffc7ff97d4142a54daaa8cf00004a400900000000000001400375e6ff7ffdff7fd0ff43effa3fffce7ffffb6fabfffff57c7fffffffffffffffffff5f3e7cffebcff
  | 2, 12 => 0xffffffffffffffffffffffffffffc90ff68a48007fff56ac0fffc0000036db524500000000005551e0018c00002482a00000541c00000000000000000000560158000b80371c6ff7f6df57ff8fea38fff3ffffffffffffffffea7fa9fffd1fe600c09200002a01500001c00000
  | 2, 13 => 0x9143201000401000e00382001807c90b7f8048007fff56ac0f5ff03ffffffffffffffffffffffffffffffffffffffffffffffffffffffafd5ffe3ffcbef5f7fffedfffe7e79cfdb7f6df57fabfeaf8fffffffffed6ffdbffffea7fa9fff81ffffffffe7ffd7fffffffffffffcf
  | 2, 14 => 0xffffffffffffffff9ffe7fffe7fa75c6db7ffdf57fa8ffe38fff3fffffffffffffffebe7cf9ffd79ffb6d6402400c021e1c3872414300ffbdffffffbfeffffffdfdfffff80006db6f6cf5000000000aaa3fe3f07e90fff0014147cf807d7819fffffffffffffffffffffffffff
  | 2, 15 => 0x8b41b0034040005061c3801e1807ffcffffffff57fffffff8fffffebf07ff8fff003d7dfffe07fff99ffffffffffffffffffffffffffffffffffffff55fffffffffffffe57eafff1ffe5f7878f9f36faf33ffffffb4fff857fffffffffffe19fffffffffffffffffffffffffff
  | 3, 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffc00036907b6000000000005550191f83f487ff800aa03fd403fe80cffffffffffffffffffffffffffffff0ff69ffe007ffffffc0fffc333fe7edbffffabfc07fa9c7fd1ffffffffffffffff5f3e7cffebcff
  | 3, 1 => 0xff39ffffedbeaffa9fc071ff47fff9cdadff25f57ffffeaf8ff5ffffce7ffffb6faaaaa5401c5551fe1d01b487ff000aaa3ff803ffc0cffff6ff21b615fffffffffebfe07ffffffffffffffffffffffffffdbaf37fbffeffaaa854a1f5551fffffffffeb6eabfffffffffffff0
  | 3, 2 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfbff7fffffffffff7ffdffffdff5203ffc292001ebed5ab03fffc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 405 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 405 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 405 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 405 then wireAt i else 0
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
  | 6 => 44
  | 7 => 693
  | 8 => 575
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb1309ba0
  | 6, 0 => 0xeeeb596bed0d3a74ec495d9ce9306ee1e6842c30e31fdc57d100057fccc736d2c0a02612c08d4f57b7860009b5e8363fb500b272b2194038ae830135aaf1722098fd092a9120ba9f8f5154598ed866cb8d338c9b8c401e298684ffd482e3f6ce6ed53f5a6e8238a46c0c179258c244354efd71ad47706ed443875c9637ac8ed831aad3ba28bffa3a273a3a6c259541ba1bc898e31a9203a6155cab2713ecee350ec44a6c06ee54660597c4a2050002f7
  | 7, 0 => 0x190d62d618780cfb1874ded017bf34b4175808f0172286eb16940d8a166030cc160187df152e33751524509814a7a45914a27132146ac20b13db80c4137d159a13525e1412373fbc12344f22122108601217d218120d0f3e11ed677b11dd249b11452137110d860010a1038e0facef040e9bbe830d16ba5e0cde70a10c7697f70c51f0e90be626c50b5267ab0b4deaeb0b20270b0ae507220ac65b250a91bd830a57795009c70349090035de08ff05a507fc343f076ca8b50758499e06e2624606b831c80693111506702c4b0508f76c04c274a204bc783904b784ae042cac6f039d8bc802af43b60285c8da023d17c1010c7b6f00e3454100ddacaa00d8554d
  | 7, 1 => 0x2e44bd4a2e2d98992e17c79a2d6574822d3c4e342cf997152c8fca552c680b9e2bdfc8002ba14e5f2b2ee6b12ae9ebb22a4653372931c02928727a44283e1289278b7ca527240e7a26f027f626cf67d3265d765725fbf88525c8bcd825b4919b25b09a14259527902592bbe823f4142323d66c0123a126b0238c1e28231151c2221f48e121aab8b820e5525020d7c669208cfc25203127332014f6c6200418631ff036351fb56d7a1f33d85e1e54eed61e4bb9171dd37b561d54a8761cfffb461caf01861cadccc41c9b82401c71e4881c1b4f211c0f84c21c03cc141bf5e1041bbca6341ad7126d1abab8251a7d1fc81a156fdb19a3b7971931313f1910df2a
  | 7, 2 => 0x45553f88446036eb43c02be143595ccb42bf322f41dca50e41d1236f4173eeaf411cef8640b9507d40b38b233fd7371e3fa1949d3f61959f3f4384b93ed61ff13e2400eb3d7fd1de3ccbed2f3c1d7d8b3c1464d73b8dcaae3abf5c353a6dfa2b3a5a8dcf3a15bdcf39c351b3398866643927368d38468b1c38153caa3804dfb937d726b936c87d1936b876023652973f35d2ac593582d56735541c58354007b0352a871634f5a8ff34ee810e343e2e1c3435bb98342ef2dd33488212332092d732d8423c32b0d2f13269850132607e9c321c086430e893b330cc821c30be63352fbed9f72fab20bf2f996bda2f60310a2f5f6fd42e7a9d432e5aef112e51cea5
  | 7, 3 => 0x60fb6aa45f57bf115f4ccf1d5ef28c9d5e087dba5e0501665dfd2e695ddd122b5d448e255d2738d75c19f3645b56835f5aa9b1995a3f1ea55a25d2055a1bef2859fde2ca5991b0c8598fc8a5595a8fb558e63e395821f3d6581dde9757105f8756b3893556887ab05670b7aa563cbfc7560b1906560077d455e5f96d5476faa35442c4755422d80d54101a5e5402e19b53f4d42852ffcd5b52e70f8f529eb8125287a56c52564fcc51fa356a51d60f3151d1e6ce511a28bf50d3f889508cb81250460de850145d9c4f3155844e6d26c04e062f8e4d5727714cdeec904bd2085f4b0b215c4ad8304c4acb698b4a8523904a4c4412487a7262480d3d3746c41dad
  | 7, 4 => 0x7929a61478cfeaa478af36c178975718788830f1783dceec7825b2727818316777b14e7276b79a6b768628ac7567283f754a76b374fe44c9748abf9d740f871773a2ad45739dd0d773528da17318b35072fb49e772f059f372b66a12725d131271d703ac71b9222871809d01715faa2e70e818fb6feafa706fe18a426fb99b076ed9ebf36eccc5766e295eb96de78ef06c8448876c15e9156c0ef7276b9f19b56af397156ac05b686a77f32169745b9668c9207468a5769d6889e0736810f87c67ba188f679e922067886c8366545b9665cb6ba364e7d4c564e4a61b63e67dd563e0daa363d7187c62d1bbfe62ccf2c4628ff35b61f799d6610723526105ed17
  | 7, 5 => 0x8e4095808e1bccad8deb1aab8de891008d4c72af8d31ab898ce575f98cbb457b8c5bedf68bbbbc3d8b4ec28a8b02c9b08afb01f28a6c67b389a81592896d434e88718ff188100a5d878ee1848746381b868ac88b8645f25585ab29b3851fcf6e842f58ea842ce8478423a03c841b593183f258eb83e6ada883e4a92083bdb7d78395fa12836a57f8835d25dd83420aeb82bdd06b82b9ab5581d3c32f81ab1ba081a11918817ed1338130b352812d36fe7ff077797f16c98d7f0d5c5f7e36f1407e0913087ddc08ac7d7f39fa7d58310d7d4e079d7d4424c07caee35a7c8e66227bf5e21c7b35cfc17b2246947af6e92c7a9af9cf7a36134c79f6d0847964f55f
  | 7, 6 => 0xa8dbced6a8d35f4ba84c7657a7a34756a6d67604a67bea5ba640357ba5b44f89a46037bda3c6529da3120dc9a2ed63c6a2d4b0bba28f9fb3a1bba7cca17419bf9fdc60179f28fb8b9ef5815a9ee8402f9e522e459d94ea5e9d693aad9d1992669c3bf0219c0cd8479bab27c59b4066ff9af5a81a9a757b5a9a7412fe9a3a2cdd99d39a8b993a6305991a769d9907b8ee98ede311979656a296d95f6596c9855e96a41741967ac339966adc719667385795b92b56958548aa955aa24e9487dfc69309bfda9254013c923e8a8f91f80213919a97cf9126fbd29110daea90faa9729066cae38fe4f7088fcb74758faa386b8f212ce38eef412e8ec5d16a8e6aeefe
  | 7, 7 => 0xc1ef4465c1ec61d0c18604b2c1816788c17a63ddc1609695c1275bc5c11c134cc0560409c041c7fec03e47a5c03691f8bfee87bcbed35d5dbe844f39bdc78934bda6d551bd816734bd67066dbd482c64bd0f724abc62989dbc42ac35bc2fee86bbc864ccbbacd4a2babe8c3aba28122bb9f1baf6b9a197a3b98de3f4b89c9b0fb89a4bd5b82e4e91b7ae08a2b7a1f54db777c4cfb7599c14b739b4d9b6783b91b655f301b63c00ebb5c72fceb4b13997b3dc40a1b3a760c3b398956eb350a29bb2df2d80b2b73e45b2b65ccfb2855cf6b1e2dbb3b17be717b14d27d4b0a26912b096b845aee3f1d5ae68b58cae42d19aadc0bf04ac93430fac65e7a8aa858678
  | 7, 8 => 0xd71e4fb4d7064a02d6ecf6dfd670a0d3d61e9a62d6076318d5cb5d14d53a5323d4f9c91cd4e71ac7d4ac1907d4a41cafd3f0c7d1d3bef083d3beedddd3984e2ad3628d8ed303e4a1d3014440d1d3190cd168923cd10a9143d0e8f49cd09a36e9d07db22ed008803ecfb91ec9cf1008b0ce85770acd679067cd413f46cd3d5fe9cd203388cc76e58bcc493475cc3dd6abcc15e770cb82671bca8e7499ca6dabcfca0578e5c9c41893c98542edc9544dabc887f139c86a130dc861f688c854c46dc76e04fac6adc326c65ac91bc654369ac61e73d1c5fce653c57678aac55a2346c49e94e4c454b06bc439c78cc3a503cdc3418c63c31497b5c25696b2c21db6f2
  | 7, 9 => 0xeb51c987eaf3ab7deac73b67eab87239ea67d144ea5ac554ea450fffe95de944e8d49d57e8bdf12de8314373e804970ae7e1bd1ee7627b59e6d02b6de668c321e5fdd998e5eb0704e5ba54d6e59e1bbbe574d706e4d3fea7e4ae3a4ae4687303e453c108e3ae8bf7e316bd54e293de15e22c6feae2269ec9e11b01c6e10476d7e0f8803fe0efbecce0e4ca1ce0cf0ae9df005d97debbf3e3de6f68a2de13e98eddac1979dd41dc4add1950dedc9f5b07dc1e7956dc185a64dbc2816ddba99926db3988a3db126aabda05f54ed9fb055ad9c5ebe6d9c529f5d9a07129d962ace9d9541a87d8c02ba6d7f2c462d7d96f2fd7b762f6d74b9fccd72631afd723b091
  | 7, 10 => 0xffdf9f6aff6babe3ff68985bff49b02ffed01455fdd433f4fd3b8b21fcef2995fc09642efb8547f4fa7ade33fa73d564fa0eb0fff946cffaf906bdb1f900ad81f85763bff7aedcd5f783d16bf766e720f72cb833f6be1b59f68ac326f6819ca5f64e45d9f5feb24ef5d07cd1f5aa601df4b52652f3ebb465f3077764f2d5091bf270447af264f621f1a6c6a7f0efa983f0ca90eaeffe0a6fefc8a02fef660c43ef1e6526eefdf988eeaa9cb3ee50e382ede0a3acede010e7eca7257eec48cf8febf2933deba62559eb7cfa05eb7388ebeb5b6847
  | 8, 0 => 0x1398ef5013172ba7127e08431212504611f56dd811aa665d11337061100ddd370fd78a7a0f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0c96cc030c773f860c6a0e1c0c0d30c80bb540450adca4e30abeb7b10ab35a530a7b81a90a7084620a6e173a0a4627ff0a39349c0a332f510a2c156509362f25092d7b59090539cd089092cb088e2d480833f081082f42f207db97c8074f616d06f85203069910f8068a0226068504fc06313f6305dedabf053879fc04d92638048b09aa0449746d034fb32f030b9f2e02b2e7c002aad2c5029f3d0302364b0c0207384501dbcf08017be39a01203cb500e34df100ddf2a30028e6e600274461
  | 8, 1 => 0x31a90883313616a92efb36e42ee480802e5ad0f42d964cd22d616a342c76797b2c75d4d22be60a062b7606152b6276682b44983c2adb030f2a709c152a4383fa2a03bd0c29c1469029ad3a94298a64c92946da27292cd5a028f77bf62770017727335ae82629e4ba25c7729b2592bbe8254a64ef24ebbc02248ae7172406283b23ba19b02386ef3923511c7e2337f35b22cbe4a522a83ace224ab55921bca95920e76f151f6c42e51f598dcd1f150aab1e1f0c7f1dedaf2f1de9b2d51c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1a3c9bce18f6971718d249fc18668b0217d0b1b817beeb921795e897165c071915ecdf7b143b447a13f18257
  | 8, 2 => 0x4beff0934b8bd0864b68370a4b53c2cf49e3d24e4982a83a493fdda948729a8747aa86504732c7a14719203d465f8381460f732745c4a49d455186bb4518904744bce07c43007ac44273a13c41a5e6104127055141063c8740fbaa51404f1c0b3ff68f7c3f22939f3ef803273eaffdf93e95daab3e26646d3dd234a33d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c4fa8a53bef7fd43b6203c23ac240543a5d6d8d3a4ff25939b5888338066d96378e462f37839df3375cae6737599ab236b8da2f36703f89360b263135a63ddb357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f321af598
  | 8, 3 => 0x6ad2bbe86a43e066698745fb696c7d4d687be4eb687693c6686b79bd67c38335679d2e7c6718f764670c27f966b03c99668492776673a3f365a07173659bd6d4658d4dec650d018564ea79b1640b0b2163e0daa3632cf89862e1516561ea5a3f619d587e611f4c956119ebcc60e283725ffebdc45f0070025ec4e5225d9313835cd9d4965c99a7b05b642e405abc8ed059e10fc759ae2624583fe4dd57897d1857273c375709eed657071c3856f6dacc563eb45255802c5955432b30547a381d53f2a6e153af9a6d5259d3f6520cb6185169f3c25146eedb4fb656414f67b15a4f47666b4f3dc68f4f23b3f54ddd2f934d654bd94ceeee9e4c976bcf4c197ce3
  | 8, 4 => 0x8269d1828245fc6c8162dfe38147473580bf2f29805cdfa18059a252800163fe7fe33ba27fd0a08c7f4e6f717f3218677e66cd0b7e22d36f7d7af2fe7cd1c3137c5139427bf5a68f7b4906297b0410d47a73dcc57a72d5957a32246e79eed83c79eac4a4796de2c778e8b0d578bbf1df78684b4e77666fac77039448769239d87610422375a338447583527674c2d76b74b531aa7433b9e77432ac4a74202eff73f2d57473c806ee72de8bd97265fc27724be98d723112c2716e180b703826c06ffb47d66ff842d26fe334a96fdfd4706f18262b6efb5b9c6e6019a66def1a866dc9ac696d9071996caaddd26c3fb0cc6c2af9786c21c35c6be756ea6be59fe4
  | 8, 5 => 0xa250b03a9f796eda9f7083209f665d639f1e214a9e87d3649e6b37349e57715f9d9b0b2d9d88b8ae9d7dd3be9d74f3089c5f7a039c2db8489be8037b9af4a6149a2e810c9a24df759a1f044198a02c33980b9786971b0b0c971576b395cf9faa95a5e4029575775e94964da39462b9ff93ed392e93808039926d21cf92239134916cbbed9117501e90bdf752904481bd8fd5b8278f532f108ed83cbc8dbb17a38d9263128d8d8c8c8d7050208d6196138ca08ee28c564a1f8bd5dd3d8b44b64e8af104c38aebb8cd8abc432d89aaf21e891d8b73890870db887d9a7e878f7c00878bfb77860986fd8529b7e685096e7584f45e3c847d64f584515c6283f51b85
  | 8, 6 => 0xc1c961a3c1a17268c18d666cc11ea7c2c0847af0bf932072beaa9bedbe46a967be3cff8dbde04f65bda79e73bd803bb0bd29a123bca76cc7bc493651bbe65413bb57e24fbb314856bafd5248ba6412eaba5dd02cba193071b94a71c2b917cd8fb8d96746b87c35b6b7304f88b6b87180b5f3d32ab3a73663b2fefee4b270e6dfb1c7f7b8b1835a13b12b8a76b1209a82b0ba412eafe6373aafb0dd90af18598aaec60e88ae13f666ade478c5acade3f4ac905a35ac0707d9ac03c689abd1ae2faa8f5ebaa9dcb0daa873edcca854886da8249728a787170ba7451c10a7325707a4df6420a46f7ccda445f1fca390573ea381d7eaa34e479da34944c9a2bcd0bb
  | 8, 7 => 0xe052c65fdfdc66f4dd4e61d9dcdb46dbdc400327dbcd82d2da67937eda3e4308d9ce1a0cd962ace9d8a178c2d8a058a1d85ec19bd7a55292d714b7dfd702bf77d6069045d56ac50dd544fd3ed4029aa7d3803890d3261dd9d2ef3c3dd2cc32a8d220727dd1866965d12c9509d0a58c92d0a04b2cd0198869cfa4eee7cf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcbf52518cb4cccc0cb0bf4d2cad798a1caada87dc9ebfcccc9d63b18c88e04d1c7b2b977c78ef939c74fc98cc6961c3bc665ab70c5abd254c57678aac550af1cc541960cc401c7bcc3c94e1ec35c2706c31a71ffc28895cfc23db30d
  | 8, 8 => 0xffa59132ff4ee851fe02d276fdcbb131fd7c02acfc481500fc1715cdfb8c9ad2fb7f6cb6fb6d6566fa8ae9a3f9cf5244f8213c27f7e6f7f4f6b1a46cf60d202bf5fca222f589f083f4ea3e47f4d53b27f4a87c20f49d0e79f412b20ef3481209f2d294c6f2d2750bf1c13b9ff16dda4df110d2ecf0cb414af0c94cbff09d6ea6f07ed1b1f02010b5ef56e089ee40ed3bed407379ed235708ed143264ec49cb77ec02065ceb937f53eb5d2db6ea35130de9ece1f0e955a311e90c618ae87f2d23e7b46f4be7484ecae6ede709e6c9add1e6b6c017e646e807e642a797e5b9d19ce4f1973be48b24f7e4491768e2b31bb3e1f7d916e1daa23be10884fd
  | 9, 0 => 0xfbb07c3fd292fa8ecbc2a3a1c439c78cbe137c31b2f317faac905a35a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x308080002450800008c028400c815014300002b02090086854050c0190ca18260015150143000020209100000c831080400ca0824020062101200090a80a18000100038800008000c4005c05414300070a80a1800001640080000800a840000000000020020005100000c5320804004a990402c835014300000a80a10045054050c00142a02860000404142000019080100710c1320c0000000000010115014300
  | 1 => 0x142a10000118354800008aa284000000016100000000708080188314800000702440000068c8201000042a1000000e050800000a828400006011520000000640808000604880000c422a400000181420000082641008010d430800008682440000650412000000000000800d5350800006c10a40000611152000000020880801090488000000014202000291420000132071000010502880000000000060032002200
  | 2 => 0x3002a900000c80188000001014400001650020000000a20808001615080000640a840200254062000030a0b10000188354800008c99040200048142000022a05100000d8028800000002c20200304c0200003004a900000c8350800008a80440000600d5200001826410000101038800000301c40000054122000002c8a1000019400880000ca00c400000580a2000002c8290000114150800008080c4000005802200
  | 3 => 0x80080000c8048800000002820000604c8201001aa0a10000095048800000000420000320142000012a0a1000001a0508000000202200003540e200002304a9000019503880000640aa400000080e200001906a10080016454800006a80c400006210d200001900910080181058800000002420000058c8200001900710000115150800000100c4000000012101000002a080800c8150800000d190400002540e200
  | 4 => 0x22a0710000016154800006402a4000045406200000006408000016038800008a0284000040500200000140a1000010505080000ca18240000038542000002c031000008120080000ca81440000620c12000019264100001190388000086990400001540a20000212641000010942080000072284000015402200000140710000105038800006a82440000019142000000c05100000d825480000010244000025494200
  | 5 => 0xaa0710000101008800006400c4020005815200001aa6410000015150800004a990400000590d2000002c849000010d150800000a81440000424542000002a0110000115048800008099040000058122000030a841000010d02880000c21aa4000045414200000242a10000109028800008680440000324c820100212011000001605080000c622a4000016015200003084a9000011902880000050244000041412200
  | 6 => 0x20a0110000195320800000a81c4000042414200003220b10000016354800000a80c40000454c8200001aa2a1000010d038800000b12a400004240e2000021a0310000095150800006401c4020042406200001aa05100000d5008800002a82440000321142000020a6410000016404800006a02840000464142000012a0510000101150800000b19040200154142000012a0110000118008800008c990400004040a200
  | 7 => 0x21a200000004110000000628800000042040000001022000000105100000004008000000250400000019220000000d4100000006088000000054400000012a200000011410000000848800000045440000001802000000085100000002a8800000002840000000a820000000d510000000070800000001840000002182000043414200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x1518151716101514131211100c0f0c070a0e0d0c0b020a090807060504030201
  | 6, 1 => 0x1d0c041c1b1a0a0c020a0a19
  | 7, 0 => 0x3231302f0121212e2d2c2b2a29280c2701261f2125012423212221200c1f011e
  | 7, 1 => 0x440143353421423241403f2131253e3d3c3b01013a3921383736273534331421
  | 7, 2 => 0x101012b5352510c500c0c144f01214e2a4d210c394c4b3b4a49484746202b45
  | 7, 3 => 0x2b605f5e215d0c5c27215b5a592e58013e5721015135565554212b2b21213d3b
  | 7, 4 => 0x706f336e6d6c6b3a0c6a69013621686723516621656421395401630462306101
  | 7, 5 => 0xc5d2152400c774f212b762a753d3937210120211f742b1733732b3272017101
  | 7, 6 => 0x656c4627012b5480627f2b147e217d217c337b33254c7a0c7363216157217978
  | 7, 7 => 0x4b3b8988454473878601010c2185403f7084276a21836a56828168373323640c
  | 7, 8 => 0xc1f2e93922b9190355621218f0a01698e2b5d8d0c503b21010c8c018b4e4c8a
  | 7, 9 => 0x2557819e630c7d67079d809c1f149b219a21613b6399985e4621975c96955a94
  | 7, 10 => 0x648a07a2632b6533462b45442121732b640c0c33403f3ca1a02b9f5f82212137
  | 7, 11 => 0x21352b56aaa9337e2178a82b010101a7515070a6a50c764e4c984ba421217fa3
  | 7, 12 => 0xb2656c460c80217e3361b10c215e0c5c5ab001213cafae64212b2b01ad51acab
  | 7, 13 => 0xb9762133b834810c2131b7b687210cb529b470016ab30183332382670c270c01
  | 7, 14 => 0x9abd9825a101bc977dbb21940c0181ba9349632033920133907833218f210c33
  | 7, 15 => 0x2527a1016a25c02107830c015f820c57811fbfbe01656c460c0180017e2b0169
  | 7, 16 => 0x3a6369a636a5210121210cab7d278a07212130210c873c0c79c2013351c10c70
  | 7, 17 => 0x2121ca0caf93c92101332092c83b90c7abc601c532c48f21335bc32b3d513bb0
  | 7, 18 => 0xcf57638176212b017d5dce2501cd9a0c520133cc075197794f1fcb942ab05139
  | 7, 19 => 0x21335421620c0cd52b315b01d463010c21d32b21d229a1d1219b5f3e57d02123
  | 7, 20 => 0xdaab2bd921d8210c6140d764510c010c6a63a6372ba568230c333e64d6073401
  | 7, 21 => 0x3c015de0dfde4f01dddc33b033afdb150c4901a521
  | 8, 0 => 0x630c21e5217d2b79e7e3e6e5752b0121e22b2b9be47975210ce39b0c01e2e125
  | 8, 1 => 0xeae2edec21e6212b752101e3212b0179eb3c2721e5ea9b69e3e93ce3797fe80c
  | 8, 2 => 0x21e5e121f12b792b0c69e62b7d2b7d3cf0792bef017deee3e5e63b212b516479
  | 8, 3 => 0xe9e5ebf42b3c79f37d9bf1632be469eef2e3e5012b69693ceee6752b690133e2
  | 8, 4 => 0x7d2b21e621f42b9b3cf5f52b0c01e52169017d7f6451ede601013c692b3ce4e3
  | 8, 5 => 0xe7e21f33f4e22169e4212b7de7f72b01012bf60c21012be32bf0019b2bef2b01
  | 8, 6 => 0xce1e23b7f2b69332bec792b2bf9e3e67de30cf42be39b2725e3e8010c213bf8
  | 8, 7 => 0xe4212be601332bf12bece69be2012bf679517d2b01797d210ce32b010c69f901
  | 8, 8 => 0x25ed017d21e22bf9eb2b9be3e81ff3330c692b21e7f263692b01e2e3eef6212b
  | 8, 9 => 0x2b25219be30cf5017d690c3c1ff82b3c7d0ce5e22be6ece3eb64e50c0c2bf421
  | 8, 10 => 0xe669793c0cee21217d790c010c0151f369f1f701f72b3cea217d9b2b9b010121
  | 8, 11 => 0xe97d692b21272b2be621640c2121e525632b2b6951eb1f0121e6f37d219b33f2
  | 8, 12 => 0xc0c2b0151e6e601012bf727e279e6790c3b2b3c792b0c3c2b9b2121f533e5ea
  | 8, 13 => 0x3ce3e521212101e2e6e57563250c2be221e19b2b79e71ff92b212b2be20c2b0c
  | 8, 14 => 0x750c0c0ced3c79012b9b79ec013c9b2164212b0c010c3c3c2779e32beff82b21
  | 8, 15 => 0x690c213bf99b0ce2017901252b7d21f0ef337d3c21f251210c272b3b2be57de6
  | 8, 16 => 0x3c6369643321e39b69e3212b27f4e8e621eae99b0c0ce2f8e63c2b63692179e5
  | 8, 17 => 0x7d21f01ff61f0c643c9b21210c69e6212b3be301e69b0c2179797fed012b79
  | 9, 0 => 0x2b01010101012b01010101012b010101012b012b2b0101
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 75 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 75 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_912 : ∀ i, 912 ≤ i → i < 913 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 912 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 913 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)))) (range_split (range_split (range_split z7_688 (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 z7_784))) (range_split (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)) (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912))))))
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
private theorem z8_592 : ∀ i, 592 ≤ i → i < 600 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 592 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 600 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 (range_split z8_192 z8_208))) (range_split (range_split z8_224 z8_240) (range_split z8_256 (range_split z8_272 z8_288))))) (range_split (range_split (range_split (range_split z8_304 z8_320) (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 (range_split z8_416 z8_432)))) (range_split (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 z8_544) (range_split z8_560 (range_split z8_576 z8_592))))))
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

def target (x : Fin 7 → Bool) : Bool := (340276828475291016226791521072736894976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104660__k11_aux

theorem PEqualNP.Outside.V_meta_104660__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276828475291016226791521072736894976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340276828475291016226791521072736894976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104660__k11_aux.upper, PEqualNP.Outside.V_meta_104660__k11_aux.lower⟩
