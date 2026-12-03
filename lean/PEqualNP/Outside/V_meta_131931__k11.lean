import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131931__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x5511551155115511551155115511551155115511551155115511551155115511
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xf330f330f330f330f330f330f330f330f330f330f330f330f330f330f330f33
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x511051105110511051105110511051105110511051105110511051105110511
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xd1d1d1d111111111d1d1d1d111111111d1d1d1d111111111d1d1d1d111111111
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xdd11dd1155115511dd11dd1155115511dd11dd1155115511dd11dd1155115511
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xcff3cff30f330f33cff3cff30f330f33cff3cff30f330f33cff3cff30f330f33
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xcdd1cdd105110511cdd1cdd105110511cdd1cdd105110511cdd1cdd105110511
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcdcdd1d105051111cdcdd1d105051111cdcdd1d105051111cdcdd1d105051111
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcdcdcdd105050511cdcdcdd105050511cdcdcdd105050511cdcdcdd105050511
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 10), (9, 8), (11, 10)]
def r1sG : List Nat := [1, 2, 2, 9, 11]
def r2sG : List Nat := [0, 0, 10, 8, 10]
def mpG : Nat := 0x1f
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00c0ca0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x62d9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7280
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 4 := S_11.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(2, 0), (2, 10), (6, 4), (12, 4), (12, 8), (14, 10)]
def r1sG : List Nat := [2, 2, 6, 12, 12, 14]
def r2sG : List Nat := [0, 10, 4, 4, 8, 10]
def mpG : Nat := 0x3f
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe09d930c8773d62f61f8bd765c7959051d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0004444282d544aa0141422220055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1f26d63669c68da26883
  | 4, 0, 0 => 0xd13
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe180ffe3c9c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1dcf2c8c88d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_14

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (5, 4), (6, 4), (6, 38), (7, 39), (33, 32), (34, 32), (34, 38), (35, 39), (37, 36), (37, 39)]
def r1sG : List Nat := [1, 2, 5, 6, 6, 7, 33, 34, 34, 35, 37, 37]
def r2sG : List Nat := [0, 0, 4, 4, 38, 39, 32, 32, 38, 39, 36, 39]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xdf005136
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f0f000000000cc000000ccaa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c3cc003bae65
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3cf30b30a20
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 10), (9, 8), (11, 10), (11, 43), (33, 32), (34, 32), (34, 42), (35, 43), (41, 40), (41, 43)]
def r1sG : List Nat := [1, 2, 2, 9, 11, 11, 33, 34, 34, 35, 41, 41]
def r2sG : List Nat := [0, 0, 10, 8, 10, 43, 32, 32, 42, 43, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057095168]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbda03d2a9ce4e5944d45e48736835fef
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000303c0000000c00f0000000f0050500000505f0f00000000c0c00000c0ca0a00000a0a00f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x74f46b1475446884
  | 5, 0, 0 => 0x7514
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc49030c38186fc03b6e793c7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4cbb34f3c5dffe0b34a200c3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe9397943bc0e117b8d8199873869959f1f1843b4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 0), (2, 10), (6, 4), (12, 4), (6, 38), (12, 8), (14, 10), (14, 46), (34, 32), (34, 38), (34, 42), (44, 36), (44, 40), (44, 46)]
def r1sG : List Nat := [2, 2, 6, 12, 6, 12, 14, 14, 34, 34, 34, 44, 44, 44]
def r2sG : List Nat := [0, 10, 4, 4, 38, 8, 10, 46, 32, 38, 42, 36, 40, 46]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [15453527212032]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xec9d8a3dc60f72c5b9dcabf98f6b1d3b7e12e00a7c3520e873140e856d424e9e6a68ec5b4a21cfc9393cb159371afb2f089b14a3
  | 5, 0 => 0xf007c948dd72ead4d97ab5ead9456f18d2ed3719c44c091ac28cd7a47bc1298c72c78a153ed72c813677dc1a1b93d660
  | 6, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0800000a08155400001554280000002800444400004444aaaa00000001540000015402a2a00002a2a404000004040
  | 0, 1 => 0xa0a00000a0b55100001551220000002200540000005400aaaa0000222341400001414088880000888805500000055
  | 0, 2 => 0x2aa000002aa0555500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x191e848094441c54441892f45894948088f41b94d41b14445894441a9284188e44198a44188204
  | 5, 0, 0 => 0x18945228c4a2254625110a01894941882a228dc25114625100a01888f41984a228c4a23d4035110831288d5
  | 6, 0, 0 => 0x189444
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe3f38fce3a07d7fc038e8fffc0d4
  | 0, 1 => 0x1c0ffff03038e8fca38fce0a0717
  | 0, 2 => 0xe3f3f03
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8a43efe82026d2fe434e2bb7a290
  | 0, 1 => 0x558f6f2930a4c2fef6a9c64b4b1d
  | 0, 2 => 0xdbcbff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 16
  | 5 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcfbe9d3cc6fcba7ec59b7b69c35f6814bca0c5cc9d105aad7757785a728c303a6dd16293662cfb1259654e8026c04d271a250b581507eaae0d54b17908a8b586
  | 5, 0 => 0xc59b7b69ba375f73add82a4b9b4ce1c861d03a915fba8dea5ee23c8b528307633743dafd12a8842b067b17a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1008410081100021000000006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa4d06a899408
  | 5, 0 => 0x49249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 7 := S_46.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 10), (5, 4), (6, 4), (12, 4), (6, 38), (7, 39), (9, 8), (12, 8), (11, 10), (14, 10), (11, 43), (14, 46), (15, 47), (33, 32), (34, 32), (34, 38), (34, 42), (35, 39), (35, 43), (37, 36), (44, 36), (37, 39), (41, 40), (44, 40), (41, 43), (44, 46), (45, 47)]
def r1sG : List Nat := [1, 2, 2, 5, 6, 12, 6, 7, 9, 12, 11, 14, 11, 14, 15, 33, 34, 34, 34, 35, 35, 37, 44, 37, 41, 44, 41, 44, 45]
def r2sG : List Nat := [0, 0, 10, 4, 4, 4, 38, 39, 8, 8, 10, 10, 43, 46, 47, 32, 32, 38, 42, 39, 43, 36, 36, 39, 40, 40, 43, 46, 47]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [38547434637867]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 148
  | 5 => 1149
  | 6 => 1760
  | 7 => 431
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x766295f973bd19d171e685f76edb32ae6ddde9516bb6b6da6671717266685674664e2ee0655a309262f7078b5ed2d85c5bc6340e5b9a633156e6424d54e082d25315470a525e8cf24fc1afec4b9e4d494a9fe00c483976eb41fc4e903ec272273d766fe73afbcc713af3a5213867193e3861a95f36f9698036a11d5c35a730c435936d4e339ddc1c31fefdf131c05515303c00af2fd73dc52ebcd6e42d70d4a42c9d615c29f82abc26df1e331da68ae41d7cef751c97c6191bcc4c271b1b65b019179be81713f67a1428c8f513c693a11015e7a10f3a80b30e5cab400c72b3160b817a190783a53b0607c57905b2176804eee5af0269e4b901751f5701535c1f
  | 4, 1 => 0xdc509245db94aef2d96465f8d84c437ed7fc5d7cd65cff50d2a2ade5d2a105bad1849b4cd0a5f405d0716286cfda6b47cf53aa49cb04d756c82fefd5c5abe8fbc302e0b2c232fcd8c17c21e5bc30ff08ba90bdb3b4d61475b386d830b20a03c8b0ac56dcad140566abdfb34caa5a16ada9ec9569a97a69e5a8f858e3a8e13970a6d26c3aa6a11bc5a38d49969f935e629f3e2d739cf4367e9bffe60d9a22b51c98fdfd3098c6416797752e439754a8949561eb0492b5bdfc926865c1900bec138cc465038b676bce8aae1f5589d5fc21876f9300840b96c281bc1fb98152685b81004379802f3e8b7fa1eced7e91ae537e78c3d37af237e4792657c178306a10
  | 4, 2 => 0xfd8ee7e1f77cc0b6f65d5139f4aeb42ef3d5ed35f2dcd779f2169cd6ef18b4f9eb07d3d5e9a479d7e8b10dffe84c69b6e4c2a243e3bdd939e2927f9ce203c8eee18a5b00dd28da36dcf5c03cdc7435a4
  | 5, 0 => 0xece27b70ea3781b0e67ab460e56e4e10e4a09260dab838d0da8f3270d9890980d9793b90d389cf40d23b8f40d1520d30cf157e90cd2dbea0cb7c8ca0bff0d6d0bf153960b7997030b4f64710b2810d00b255ae50ae59d170ab94ae50a893b390a65decd0a1c01eb090730eb08f52bc408c0b55108b7e33808b5cb420864cbe608273aaa07da82c60779d1eb0745975a07375b7e0708768b06bbc333065c03090631958a05d66488056c3ea4054efbff0529ddef04c679f5048481a0044f482403b91365038582d5035a0bd803127a19031219e10308aefd03023eed030008d10245afa501a9deec01a99541018e8e1c01771f9b01751f570102cd4500da7ec1
  | 5, 1 => 0x1bfadcf91bc321301aea62181a60dbef1a5cf1c31a3c7ed019fcdcbd19e71cde1989afbb195782f5193b959e1920d99218c84a1e18b6b35118b391511895ca7a189542ae188d7cfa17fea62f17db246a17922a471729cb8b170efe4d16b552f5168a66bf16403669163312ce1615e0f31603302015b29dc515a8136815961044158527511561a4d61542b009153a9398152bc126151356cd14595399141a3b7313c92d5f13b4dd5f133af5b41308cbdc12f6523812ee2e2112ebbe1c12d89c9c128e17d11265ac17121667441141449d111d274910e55ff6109b5ed4108d8efa103ab46e101a29f70fcc75ae0f8615460f66eb510f49110e0efb49170ee9d37c
  | 5, 2 => 0x2d4ce6db2cf61dc52ccfae682c7010662c38313c2c1703262bb017d32b9c47322b76f8282b18045b2b0367d12ac86c3e2a370c6a29cf4c032996c9fe295f5e472900083f28e5dd7c28ba3aa628b96ea528474faa2837be2a27fdc77c27b8a48a275259e5271d9e1426f53798264931a726380cfd25d9584c25969ba52541923d250384ac24f0f5ea24eba1db24d1914e24c9b72524356b6b23c36cf12380857f23423814230f553e22b2872f22af921b2297bf6b22933ede22903e2b227676be225cbf3c2194511321746d5f21597999214e06d020e0159c20b4e10220ac5689204a0ae41ff116471fadaefb1f6e7bf51ed90a751eb2ac3c1e8492181c50a1dd
  | 5, 3 => 0x3b67d5f63b5284303b1eb95d3aef2cef3aeb98dd3ad0338c3ab88dfa3a9f9eef3a3531343a280e683a2313c839fd68ae3922ff8538f2c97d38de0d47388f086738698e683820108037b9304f37b7d046377cf8cb377acc0e37251e9236f832f036487e31362140e235c2d002354f31a734e850c634c2cf0134bcd03634811e0e3474b97e343771013400cc08336e2a71336e0655335fce3b332651c7330df50932e5ddb632c6ee3832b092ed324bcc6b31c18aef310b11c530f3174e30de233430cfd21d30cc5e3d309934a33023fc8d2f8fc1132f6b21ec2f34e41c2f0602762ee930052edc93152eb5d9502e87ae862e27a0f02e011a052dc3cc222d620125
  | 5, 4 => 0x499cc55149636d35492d6b9548c2d1d048896f91485dff1f482b4ce747e98189476dc3854765d2034662e8e846610b274633ab3545fb6ae445a4e71b455a5c0c44c05acd44b6cc0f44b3237b44b15d904492ea2a443fd47443e13b114387380a433b1e2942e9c6f3429c036142486b9a421f48c1421d67014213ccc541ec13f7413bae624102565d40fd0bf940ea047b40df0b43408bf05e4064196a405cbf734050c54d40078fff3fde73aa3fb0a4863f60bd113ef57fdf3ee9ff313e605d893e5646be3e47d47b3e2c55fa3e260a393e0f06213dc32f903daa33703d766fe73d4a6e0e3d113fc73cb9f7d63c8564413c71a8673bd2536f3bb1a48c3b9d6466
  | 5, 5 => 0x56c765a256ba4207568f45b0566055cd564d9c055629b27455ec2414559f8dae5582605054a627c354720092546d7c65545c90b854123afc53d93568536e424f533d3b40531cbc1b5313bf9c52f8673052ecdb5052bf60b552af6b6e526e560c520f8241520ee85051f2a10c51caa89851a62919517afd6e512699d450e2929850644f7a500d447f4f3f26344efca0a34eea5e024eaa750c4e9c3e1b4e7e3d654df578684da2ae7e4d6fb37c4d4a872b4d139a3a4d072c984cb866b34c8377704c33261c4bfd55744bf578e04bac8a1e4ba1e5d04b724cf74b6529504b54d5dc4b1d9fb54b14e09f4b108b224aed0e064ad7ea0d4a92c0a94a5835714a2998bd
  | 5, 6 => 0x653f698564ce6b5063fa492c63c8a41963b8fef8638b56366321927263040bbc62c99d0d62b6a1946265b67062300c2261de8d3a618ea94e613619da6130d64761078ba460e63a7e60b67e7860689ec8604fd45a603cec1e5ff2a0055fd49c0c5fc1087d5f9fd0845f6fc6095f465b225f4218f35ecbca0c5ec6ff6a5e918ebb5e81c4ba5e48f1895e33fcc35e3183f15deb713f5c70fa045c5997745bb7b5dd5b88262d5b38121c5af93d455ae80b285a7add865a74245d5a64c40b59a8be77598af70559770a4a5954b59759415faa592f369959045b7258d37a4d58771c2f586253a3583f122e57baf84757b67e13578f98025778fbab570354ee56e716ac
  | 5, 7 => 0x774bf26977321bfa772ac20376d2ccfe767a94eb764aa12376248ccc762428d7757cc8557521af9674eee55c748dbd1874783600740f5e8f74026ad1731c3723726561db71cd066471c69fe27182d48f718155d77167d63b712ec971711a0e447115faa970f5eebb70ad210b6fad77166f74682b6e3f6b906cf795976c6afc2e6c3ac7186bc1b6e06b7dd06d6b4f9b776b39fa3a6b25f6186b058f276ac25c346a8b8d106a45bef369873778697e957d6975327c696db6ac696d0cb5696566306935906969153bb968f3745068cce6136887653c686ab7a36857e9906841e249682ea6f167f69af067ec44fd66bc2bd5664ef30a6644240665b88ba26583d370
  | 5, 8 => 0x87b095288732520a86e87c5286db470f8695146786224f248611087b85f1f5b085f0051d858f8384853e6fa085388cc984e0bbcd84b2040b848a192c83d52f2883b3164083ad2b2a8393328c8348bdb483015b8582c83b32828e177e828717f78268d01182682dc981ddd3be80fe78ee80d7f486808024b28080238a7fded6057f5772217f4188c77f0b7d317eb385337e0eec9c7de790eb7dba5a817d91472f7ca4f99c7c817beb7c5b43fd7c47690b7c277b607c1ba1ea7b5a5acb7b1b024d7af237e47ad2567e7ac275f67aaf3da17aa379527a7daae17a3f12e7795a3102795069fb7914dba7783cbce577d5ad3677a8e43b77a45cc1779fc60577806a03
  | 5, 9 => 0x94d6a8089493542093e1e22d93e0501c93cd489e939e0dbe92ea84539237607c92022ca791f0db6c911da16e90f71c1290ec25c290aaf6da90a745dc908daf1d90473e3c902db2319022b8278f8a0c578f7fb2e28f6f92df8f14e2f28f056c9e8edb4dcc8e6a55ba8e38711e8e29ddb78e2434a18dd20cbb8dcedd008dbb0c5f8d7471828d0f46328c980c968c8eefb68c7ca8198c5aec948c49f3738c1586e38bac0d838b999a798b95498e8b95354a8b93feaf8b68a0a78b572cbc8aabc59c8a8d2d978a8b0d048a281dc18a06278e89f3cdfd89ca1c0089a2a30889184f8d88c62eb488aa7b408867f6d48848fffe883928f687e1596787d76a5987b560d2
  | 5, 10 => 0xa1ac6508a17f823ea17ac769a166bda8a1479bfca115f6e9a10a4622a0f3b4eca079cf3ea055b696a04d06d0a01952369fc9482c9fb309409f5319f59f461f919f3004f49f261fb39e95b9fc9e315cb29e1c99f79e146f079dbc66ab9d24afad9d133ead9d05771f9d0560a39ceb0c1c9ce3bf1f9cb3c1399cb168129ca08df29c79c4069c147bb19bc7adf79bc65c799bb052589b0d7fb99ab1d1809aa479a89a13948d99cf0d1d99c8e3269999913b9942031b98f7700098d59dd998d578fd987f6e6a985ce4379836194697a9a5e097752e43976eff3e97577448972cf72e96fb0fd6963dc89995fc684895ac6f74952fbcff9511dbe094fa12fd94da953f
  | 5, 11 => 0xb0e693fbb083eb22b076c7b5b00b278baf9a4125af6e973aaebd6c59ad83ee7dad675019ad436079acf22b67ace42341acce3235ac9a5a6babfd871aabbb8a7eab99d79eab8c7559ab5bbfa8ab4b498bab4597c6aadf3082aaa2e4a0aa99039da9f4e5e5a9d1739fa9ca5acfa9ae8788a94f847aa91faf03a8ad2365a83d0f1ea7ef4543a77fca13a6766830a674ab1fa5e2a7d8a5ba9322a5a5fd37a596e16ea57467e3a537e952a4ed7a11a4e01856a456f3cda44fd352a4402e31a412856fa3d8f9cfa3bab473a38db6cfa34d7977a34ce060a34cbd4da33fbf13a336aa00a308c9a8a265bc73a264d804a233ed6ea226055da2258efca222caeda21492d3
  | 5, 12 => 0xbca35425bca2d123bc71a0bdbc5050d8bc4b0027bbe8324abb63f907bb23209fbb22ba34bb1a0bc8bb10f78ebac32f97baa7bad3ba9181ddba8118d0b9d54340b99f6ff8b99cb93cb9843936b910fa23b8f9fef9b8d90734b8a4108db8904d17b86c204eb84216c2b81971bfb8144f52b7f1c1fbb7e8a46fb773831cb766b95db74996f7b712413bb61a12e2b60232c7b5fc7588b5e156ffb5cc89fcb5802ac3b573651ab5393358b51efc35b50ba07db49a193ab4968dc8b47e267eb47dc647b46faa19b4404de7b42dad7db3e4abd7b3d1f0b7b3aa34cbb359c544b338e078b30cfbf9b30709eab2d41d8eb24dcf1bb23988b1b1fb7646b1ef0574b1a13d7d
  | 5, 13 => 0xcb360aeecaf267cacaeded73caa62a69caa0e197ca8d56c7ca8d2ff6ca671b9fca428647c9cfe914c9afd598c9375206c8e1517fc8d7dc07c8bfba40c8a8786fc898f477c88001b2c862e933c82fefd5c8274392c815fc34c75ec5f6c70b998ac6fbb4c1c604a657c5ea423bc5b1f52ac5080b06c4f92e59c4f85cd5c4ab0023c4533ba7c43a4579c3f005e9c3611c01c34f9b74c31546b7c312973cc2d230bdc2489683c20061f3c1bf51f0c12c12c1c0b2b30cc093c202c04eae55bf03e2b0be998d07be61973ebe4189babe108a12bdc606ffbdbcf8c1bda16bd6bd781f3cbd1dad00bd1b1417bcf9dc1ebcce9844bcc9d1a3bcbe6482bcbe0081bcb542da
  | 5, 14 => 0xda5b8212da52b142d9be8b32d933bf03d8cd4967d8b16e5fd84c437ed82c6218d81bd0ecd7e3f979d7e2e9ecd7dd629bd768c367d71d82c4d6033786d55dd741d556b795d51a8359d50d40d3d4c2b25dd4842708d43a2a8cd4027bb5d3bb38a9d384179ad34e0c04d334bfd6d31b17e2d2ff52f5d2f24b3ad2db0f41d2be8fb5d25ff33bd255f451d24a3245d2457770d2111652d1e7c8b2d1e0a6f0d196c956d107b0f2d0c71889d05e30bdcf75a2cecf3d090dcf1c17e8ceee6e48cee5eeaace8d11eace72d712ce3d01cecdec38dfcd9cbfd5cd0b77fdccca6ad8ccb692a8ccaa523dcc971423cc7299dccc667e72cc2f387ccc0552adcbeb83ddcbe254d8
  | 5, 15 => 0xe803c240e7c02071e77e5823e75751f6e6e7aa92e6706087e65f1b84e64471cfe5fa6795e5eec56ee5eddc91e576b9d3e4c9d49de4ba6304e4aa83f8e492389fe4636b81e4602908e3dd81ade381c0c9e3531b91e30b4a94e2b9b57be2a139b9e25698ece232a05ce22c94c7e1fd9b32e191755be10d21dae0d24a60e05bc14fe0138453dffee2b8dfcd4ecadf9ac6eadf7b25f5df686871df61e5a3df5fec3cdf27642bdee74cbcdee39130decfbc6adecb6636deb98f5ade5798f2de45543dddcf8b22dda30966dd8fc513dd7f5d32dd629163dcb6bbd3dc9e2203dc9b9461dc84bb15dc4f0368dc47991edbc02f03db9fc655db1dd5e2dadd6ab8daa18582
  | 5, 16 => 0xf592cfb6f55a367ef54e5a72f504f580f4e365c0f49dcdbdf4775a03f46e5faff46d5486f462fb11f3d6f90ff397d433f3639b23f343d4d0f31e5368f30a43e0f289f3c0f2876296f1733ab4f13fe43af12431cbf09f7154f0891ae7f048a2e4f029bebaef6394f4ef500e8ceec6adb9eeadb4e3eeabc1ceee1f123aed9b0715ed91394fed8fcb3fed80d547ecf56a61ecd03557eccf8d23ec9c7c70ec616119ebe18f8bebd278c4ebccc6ffebbdcfbaeb831a28eb78d79feb3d9ea9eaff1025eae4992fead859b4eacc7218eac6ef4deab8820bea9ccf3bea6f1e51ea3ead70ea13b7ebe9d6b3b3e96e513be9546ab3e908dd4ee8653708e857105be842d56e
  | 5, 17 => 0xffd56f8affc76764ffa8bdb6ff1aa997ff0670a2fef54622fed77cbffe98484ffe97b94bfe700283fe68bcf5fe4427fafe3fe84ffe0572d8fdf5192cfde521a6fdbebb54fda0a258fd9edb00fd810b57fd4593bbfd2795f5fce3cdb4fca003c5fc31d416fc30eb6bfc1cfeb0fbaa4fd8fb2efd61fb2d49d9fb084809fad35be9fac7415cfa89954cfa7023d1fa0b73acf9e1ebd9f95f75c2f959f1a7f94ff966f93008e4f925aedef91eec8ff90ef5b2f8dcd0cbf8301b0ef81b2d75f7f50da3f7e25f2ff782ad4cf745496ff743abf9f7229a7df71b0119f6f5c992f6f39cd5f6acffcdf6955b3af66559c0f630bd9af5a62b6e
  | 6, 0 => 0xb504e090b2c56a00b05fbea0b0513520b00a9aa0addfa170a95e4cb0a7363370a5b29b20a325a5e0a2640810a1749e50a129ff60a11b0e409f60a7909d1063809cc2b7309c6f7c2098b4d370927d94d0923517c0915961808d2d43708bc714b07e477a207a136580783968d071d35f8070c932406cf3b0606c8d93e069e79d905eb91c205c60ffd05c51afb05c3e2b4057b9d40056137be0550531304e60a0004a9ba690411360504048be203a7ddef03011417029534ea02941c100291f4ec024f8fcf024cf25e023a23f0022a85e801e1643001b7983601a9deec019c759f017d83020171f03a01675cc8014fc6f0011436ec0075dcc0006e62e8003172a1
  | 6, 1 => 0x15b2419a155ab9b11542b009152633ac151bda37146ea023146cc86a143e5f2514313dd814242def1411d72413e581fa134bac96133dbecb13170dc11265ac17124deffe123eef5e12391ac11187b91711149a921111d7a3110ad0fb110a812c10e55ff610b6cbb9105f43381047ecf1102112421015036d1012d8020ffa72b80ff8c0db0fb695700f9401e00f8615460f7cf9920f7c6e260f49110e0f3319780efb49170ef839870ef71fbd0edd2cae0ecf7e430eb7f6fb0e9f36a90e76891a0e4075420e3eefbb0e3951940e150ee20e10540d0df09feb0dbb5ba00dab838d0ca0a5620c6b16f20c41349c0c1b28770c1405810bde243f0bbbcef60ba35045
  | 6, 2 => 0x1ddab7b31d92e6271d7bf64c1d43eef41d3667181d2777031d27567b1cef05df1ce265bc1cb593bf1ca526cc1c7437ad1c686a4c1c42c22c1c353e581c2f5b641bdb2b091bc7cd4a1bc6627d1b19fe9f1b130ee71ad010b41aae3e671aa0064d1a97cd681a720e0c1a66ae311a4d739c19fcdcbd19e066be19d207ad19a50bc119935e63197e6ec919530258192e8de3192dee1c192a54c918f57efb18f440f118a94f3d186912ff184e56bb1801c43817fa5bd417db246a17d387d117cafa6417acad22176b1a41176629e41736ec31172f4eda16dcb76216afde9316934367166de8e6165fe7731658b702163312ce15e1e69c15def8d615c66ccc15b66477
  | 6, 3 => 0x270a711d26cd203e26cb278426b5e28d26872d54264d54b32634fc9c262cbb182619c5da2565c534256128de25315c6925157a38250da52225013f4b24c565e924bc818f2492daad2445cec323e2980523cd84072385a21d23719708234f23852339ab5d2312c33d22f5e20822d7a0e922c95e0622a96a1522a4b1e52297bf6b2278b91d226216a0223807c622334dcd221b0c0221e5d39421cebffc219451132185dc322168edd520a9a70e20976a3f205e97e62034cc341fed9efe1fb9090f1fb3fd691f9ac4421f57c60f1f35f3c21f17085a1f1140df1f01a9b31ebe96981e8492181e72f4781e3b79731e2cc11c1e2964441e1b95bf1e0a5f821e01b37b
  | 6, 4 => 0x307b57d730748fec30730705305d61bf3042cb2d303af15830378bb42fb357da2f7931982f568bfa2f4c32852eed38f22e9663b42e71a5b02e699e012e4cc1e92e4829542e23c3bb2ddc104b2d8b6c982d898fb02d631f822d532f8b2d4c41cd2d3d34852d20e6362d0e61f22d08502e2cdde00d2cced7b12ccb24ed2ca97c632c999f432c62f80d2c2ba6c32bbcac362b7c8cba2b7765592b531da62b4a3eee2a8e38012a0b91be29ce8d8629c39fc32988f4a62976bc8a297347f9295f5e4728f9de4e28e5dd7c28543e852846b1d62842b05128315f902827061b280e45182809ad9e280695ea27f6552627db42b227a68432273d0dfa272ff80427256a47
  | 6, 5 => 0x3a6f93a53a55fd3e3a3f46a13a159d6939465c20393b917b391860433877e17c387044e338496a3438355f5837ed8b3037ebb3b637e0009a37ab080337a4360f3763c881371896cc36dbc10036a852593689a14336305869362be7c535f894c035f1639735b8e4e335ad773a359cf99e353e05133536687a35218243350f8dcb350abe8f34bcd03634b0a7e534b01af6349e05c734222fa03421f46e3400e6f333ec86d533d6bde433ccde0933ada9fd32f67c0032e843e632c6f391329e4602327bce6b32731c7c325198d432320ccf320acca031a37a6a31a1cf9d3169ae3c3165f22131531556314ba96e31402d1a30cfd21d30a95f28309ce17b30806817
  | 6, 6 => 0x43b9271e43816087435de18e433491324299dca0428496d3427ef6314275cb8e41f92fb741ec443941a6c6bb419776d8417aee89410db20140ad272b40a1732b4050c54d404e3a4f402da9323fbbd1853fb0a4863f63e6a53f5f6e2a3f57a6cc3f42ac8c3f155dd73eec1bda3eeb80f53eddb7a43ed836853eb21e463e96d6093e7d55563e72efb63e4cf7f93e2e9c163e2c55fa3e098afa3df382973d38b3ed3d0ebc513ce3f1293cc4f7dc3c19cd8b3c19bdd03c0dd9ec3c08d0233bcfeef53bb1a48c3ba04c273b9e5a1c3b71d4df3b6df7fb3b6bce423b502d9f3b2eca0a3b28c1d23b26d2b43b133f053ae9ce7c3adaf9db3ad429363ab80dc43a9c9a68
  | 6, 7 => 0x4da83a984da2ae7e4cfe9fe14cf8d4194cf47dc54cb46cdf4c6a6d394c5188044c4f03154bf578e04bc78a9a4b791dd44b777b774b5d67b34b4df22b4b31bcfc4adae0e14abc2d084a9409a14a64831c4a5ba5bf4a4ec00f4a37336b4a24966349f357ec49ebb80349af0886499145c7498bc0c548efecb048dd25c2484f33654829ebc5480d2e6b4807ec6247e85348472d45c8472788b1471c0ce346ff5dd146ea479546c875484662e8e8465417d6464c7b3d4625a08e45e89c5645dc8d8145c70ab445bf42a2459c1d88458fabc2457a973c456d393945448baa451e82c2450e77d24508c8af44b15d904498653e44475a3043eb9c0043d9318343c6e068
  | 6, 8 => 0x573913f7573077e95714497756fea4e556f5181f5673e09d563970d35625c89f5601bdda55df436f5575390f556ff8b7554397535532f47f55128847550c8d3e54f3f7a3549c52a6549adc59547061935460e8b7545da6735453a178544ebf1b54070b675376b46e5329f93752f4a82852e114ba52dc314052bc4f2c52b15e9c52928e33525ddb02525d8373523f566b520a4c4051e1c3e751c8754f51b14c98518dec915134d04a5122364050fc70ea50e21701503fa742502276164ff2fe904fc735b94f9553574f9403b04ef7528f4eead1e74ee863a64ebf8eaf4eb8e0a84e94882b4e8a63554e7e3d654e5410284e32eab74e2b8f8a4e10109f4e0d0b18
  | 6, 9 => 0x604334d85ff763025fa6fdf85f7f8cde5f507eba5f4ea8085f3bcd5b5f3afbed5f32d0da5f10b2e15ec2a8ac5e81c4ba5e814a045e77b27e5e73a06b5e543fb75e4b18c85e3f7b385e39395d5e0f9ac35ddc3dc15dbd96515d83e51d5d6620b95d498c765caf80245caf4e7f5c6be1a35c625a425c5a6db85c2ffecf5bf08eea5ba9b3515b16d7eb5b1664ef5ac8c95f5ab09a955a8973355a6795f75a3c58af5a1b90895a078240598af7055966bcbc592498da59045b7258fc99d558f816ee58b946d658b3d62458818b0d58771c2f586fd6e8586253a3585ab70a5833dc5b57ed591d57e5053057b26b9057a800f8578813f15775d2af57436d6c573bf773
  | 6, 10 => 0x6b058f276af061096acb31b96a2d1a136a2187a969fab0fc69d8b9f969d62a2a699361d46975341169405ffa69359069692a549a6927584f68bd3f066886623a685ab544681479506813567f6810cf1c6793ec5b6774732d6741099567341cf767151e4966b00a0066459166663472cc65bc73b66595a3c7655b97e864b0ba19647f185d64579240643a96c4643589ab63edc54f63d65d6363d3333063c8a419638b5636637fbba3636bb277633ac85a6330994e631f03596304566562c64a3e62bc853c629aac9e62657a41625fb249624a8f4a6220e26a61f5c09961de8d3a61bb266d6190f0196110f1e560e1a5e8607463d3606c85b3606bfe98605db74a
  | 6, 11 => 0x73f1f0ea73dad68f73a548487372dd2a733eeb3b73372e6a7334067d73294659732305927312169672b93c08727e08657266b21e724cee55723fd76f721937e571c7fbcb719b33537167d63b715e2f1b71471750711a0e4471095d1870cb5ef370be075c70687bc370565af1703596b6702733176fef987c6fc353656f98faf86f5a588f6f559dba6f129f876ef0cd3a6ed6f1836ecf588d6ea190fe6e3f6b906e08a19f6dfce96c6df6530a6de79a946ddefcc36dda5ec46d95912b6d91828a6d828dc86d6ce39c6d36cfc46ce020e06c9efa7d6c6afc2e6c5313716c3c84e66c2814d66c207c266c1bc1516baceb596b9afcf26b7e1d866b5ba5a86b15673a
  | 6, 12 => 0x7c8fff5c7c8940a97c6409b27c382e607c1dd1857c1ba1ea7bde9db27bd98f817baff10b7ba6259c7b8c72607b8a7b787b6395e07b34c34d7b1f274f7aecf1c17ad601e67a7f8d157a79758e7a4229387a039e347a03640679edb54079d8852979b0646179aaad77796cdc75795fd4097943ce1e7907413278cea3c078c106e5789d5152784947937849095777e4f11577c0a9877791e3827762f0397758ce98773930c1772f819276e5e8d476e1241876dbe08576ccd83976ba91a576b18e8f767fc3f97634a67375dcd5777557fc177553144e75374a2f7513a54f75082a0e74ec35e174b2041f7490f7cb74775b077449beb87446ee6574420e79740f5e8f
  | 6, 13 => 0x85ec493485d1fcbe85ac3d0f85ab2acb85a0bd70857e06388556609f84e40c368472cb398471ff208464301083ff3c1183d75e8a83bbc06b83a19a2d83914081835da4d3833cc9ad831ba837831acfd78314006482fcd50682ed4aff82d8f287828e177e822b9ce8821bf4bb8206c01d81dcde9581cdfb6b81206ee081116684810252a180e77eb780dc2e16809d82218006dffd7feb15de7fe6bc2b7fd082587fb76d977faaf1c17f8cc0867f720ac97f62b4217f394d7f7f3658017f012ae97edfe7cc7ed5739d7e92fcda7e4e20917e46a1757e156ef57df748e37d95eb8a7d41a6ae7d31d4147d00c8167cf4cfdc7ce24c877ccd03947cb1d1a97c9cfee0
  | 6, 14 => 0x8e540a8d8e3be9d98e29ddb78e20edfc8dea7de78dce9b868dcd129f8dcbe0b08dc446368d9b51e78d8003528d7e08278d40dfab8c8eefb68c450a768c29a0438c0fe4ea8bed52b38bd521648bacf8b48bac94fe8ba6cd838b8e425e8b68dee98b5b259f8aceb8458a9f60008a877a328a72e73c8a408c358a343b478a05598489745b70896b7baa894e51158929364a8928d21789139c8c88ebe56b88d6629e889245b9883566a18815823787f038d087a33c1c87a2f95b87a29628879ddb5387848a6187390ad387308d77870573c386ff062b86dce9bb86cfcaf886ba0207868500fe86836bbf868203018676a616866493f08663bcba862489c386085943
  | 6, 15 => 0x987e18829864ec5d984f1d969845a477982a3f269812195e97ba486297b7a7229756336296f435c096dd6bf296cfbd1e96bc75a6960b4c0295f5831195dc025b95ca5a1c95c63e4495a07ec59599b78095510287954fc74a953b45e19521500294d61f9d94935420946a4f0c94645cfd942e475493a67578939d34c3937b4c7c936843f3934bd77f934b6f3192f15f3392917b79925df78b925650e191f19f9691cec51891b93f7291b5f408918396a79173a419916dcdb6909c2ce9905c4ca3904fc08c904144bb902cac2c900a2c4e900723ac8fcd28168fbdd8338fab2dd28f6ec3e68f6961878f64d83a8f400fe18f27155b8edb3f618e7b60388e63d849
  | 6, 16 => 0xa1704155a145a79aa10a4622a0f6fbb2a0977373a03f6b69a01dd215a00bc0bb9ff7813b9feb4a129fd7adf39f74bc289f48979b9f461f919f115b0f9f0ce4d39ebac1659e5c61f79e5717939dbe25049d8cbd289d69bf6e9d4d8f379d3204329d0d29209d0893a99d078c9e9cf2ee639ce595d49cb109e29c888f039c4ce1719c400e759c3b81269bc529e79bb01c539b77b64a9b65214d9b6396949b5023a29b4ff8989b1d3b2a9af175289a96a6a99a92bf879a8f0a109a682f619a5338359a1f1c549a1089eb9a0c505d9a09998799e14a2b99c2fb3c99abb96b99a54ddc999ddcd2990507cd98ac8fca98aa4ed798a4f3319882071a9880de4e987f61ab
  | 6, 17 => 0xab4c8ad7ab044efcaab66f70aaa492c5aa9fac01aa81b246aa5d5963aa444cadaa3fc014a9fc634aa9e897d6a9b2878aa94f847aa94c0af5a8e73a75a8c52d0da8b2f066a86c0463a8549e0aa81638a2a8076183a7e5cfe1a7bae2b5a7ba3eb9a7996183a76c880aa750faada74d65bfa6f3ed6fa6ded06ca6dcfaaba6bd78cfa6b40f0aa674ab1fa6670bf8a65f6e00a659f891a655afe8a63606d4a6240a6ca61dc455a5f7f6b0a5c5f359a5bf7563a589ca69a4ead9a6a4e38ca9a4d602dfa4875896a45f851aa432aba1a3a63292a3633437a348b86ca314574ea2e3e7eca2913f53a2869209a285e7f3a2328642a1da96b2a1c73958a1a9390fa171ee6f
  | 6, 18 => 0xb4faf66db4d30745b4bdf235b4a2bb0fb47c2ccdb439f1d5b40686c5b3e4f620b3dad92ab3c969a5b39136dbb390e79fb36e2cabb2fe287ab2dc6beab2daa725b2ca0451b282bf34b27df39bb21e4010b200335db1ef0574b1baf451b1717a88b15f024bb11c7d80b10dc440b100156cb07e66f1b076c7b5b05ee0eeb0515d2bafcced50af170be7af0b5832aedc65bbae93060fae8418a5ae7e83c7ae704d31ae5595faad97e301ad675019ad4ada1aad1f0b18acf9a60eacf24c17acd85a90ac7aa112ac279403ac22d016ac2116deac117387ac0f1778ac054cbfabf98d2dabf649b5abf4fa63abe0abb4abd43452abb64e6eab64cf30ab5779b2ab55f23e
  | 6, 19 => 0xbc5c9e7bbc40dfa5bc26c126bc24632fbc23a41dbbf5bbecbbd0492fbb9344f7bb5d311fbb4454a6bb23209fbb1feff9bb055927baa0503aba57b750ba56c138ba4e1ae6ba37939aba2ab198ba0c1e4aba098e7bb9f6c2c1b9f40baeb9e8d267b9b0a5a9b99cb93cb985009db96bd3bcb95db8ebb95abca0b939ba49b907033cb8fe0ec5b8e56409b88146d9b87913a6b878187eb8602b0ab847e904b84216c2b7ffbc90b7fea5c9b7f046b8b7e37ecfb7b061ddb77d7b31b7625c80b744daa7b6b996e1b6a80914b69b6b44b65ac316b625d094b6189adfb60fec11b5bc7b5ab595799bb58468efb559476bb548be64b52dd36db52675a9b51efc35b511444e
  | 6, 20 => 0xc6d76fccc6b02c45c66d1c0dc62d303cc629e5e3c5f603c6c5ea423bc5e6a6bcc5e40ca4c5c4c33dc5a10eb9c59e32cac59c802bc57a9affc56d5a1fc51f3eaec50dedc6c4eb5f49c4a4b80ec49b152fc4695477c441733ec425553bc3f3ab47c38718e3c312973cc2e41fd1c2bc275dc29dbc62c2974396c238e1ddc2218b96c216282fc1d4115dc18152fbc1557cc2c13068fdc122afb3c0f653c9c0bda2e7c085ecb8c0734fb0bfeb065ebfe19f1cbfa54e06be9c9e2ebe7e781cbe78a512be108a12bdf8ab5dbdd37653bdb7c2e4bd9dcd88bd781f3cbd4c104fbd3900e2bd0703b0bcf9dc1ebcd533e6bcd20bbfbca7e6cfbca2d123bc865b24bc60ce74
  | 6, 21 => 0xcf257b88cf220765cf028f71cef85a28cef5ca59cebc0461cea8869ace7419dece51b5a5ce46da03ce3e9c92ce240600ce180770cdfcb439cdc2875dcda75362cd6970b2cd342c67cca934a2cc822f6ecc7481eccc6a28b0cc3df58acc2dfcbccc2d8388cc0552adcbd69ce5cb8cd648cb716e96cb5f2527cb5642d0cb4a73f6cb2974decb1e6f58cb17515ecabf1ae0caafa204caac5fc0ca88d0a5ca46345cca4432e0ca36c857ca3349e0c9bf24a8c994d2b2c993385ac9901aacc97314a4c93ec537c917ea96c8bc95dac8ac770cc8897d38c885ee48c85a6889c830b3ffc826232dc7f6e972c7eccc91c7e492efc76a2f79c7689abcc756fa31c709323a
  | 6, 22 => 0xd94700ddd9119119d8faa5b2d8eb9d66d8ddc3c2d8d2e58ed8d053bcd8cbd31fd8a6bee3d8536ba0d82c6218d8064dc1d7d5fa79d7d13fa4d7a6bacdd78115e9d76c6f24d73f63d9d7326a7cd6927b3bd64335e3d61f6d68d6169a2bd55f4066d552cbaad4fdf818d4f49e87d4b0e41dd4891d3ed4496ed0d42da4b1d42978ffd42463fcd4155addd409b5aed3d29e6ad3cbb645d2ec826cd2ad1fe8d2a546b9d27a6097d25f57f1d20ac5e0d18f380bd17462e7d10f9267d0ff53e2d0fd9281d0fa2656d0cb164fd0b7e329d098c201d0754c6bd05e30bdd0515167d0504bdacff923f1cff45cc6cfd813ffcf8a4c08cf73437fcf4cbd80cf46d03bcf37c7df
  | 6, 23 => 0xe28a0557e27a0903e261e47fe232d1c0e2206845e2112a59e1f8f26de1e8a0f2e1ccd6d3e1b373f4e19e9fd0e190cff6e15947abe12349bce10d21dae0ed3e26e0e1152ce0d43971e0a36057e017668cdfe418d6dfc2dbabdf875863df6aec42df2b0703df230435df139509dee1eed3deaec489de9bd194de9ad4b5de9890adde831b08de82adfede7f7438de5a7b44de3e415fde26f9f0ddfd62dfdda2350bdd8fc2e2dd60eb97dd562b5fdd38391bdd091a9bdcd410aadca02742dc4d143edbba461edb48d195db3bf1f7dadde184daccf9bedaa64b8dda66b141da548d51da270f2ed9e34c43d9df6eb4d981b566d98186fad9777254d9530fb2d94d0915
  | 6, 24 => 0xeb28e89aeb1ffac5eb1517f9eb0a930ceb08e17feaf55d81eaa7958aea9aeb45ea95a7b2ea7406aee97dd4b4e95fb1d6e93ea286e8c86209e8bd0804e8b56b6be88e90bce8457dafe8447054e83d285be82d0c87e7edacb3e7ea8010e7cb4b19e7bdfbcbe7b08ef1e7661fcbe758181ee6bd360de6b5dec1e6995140e6676291e645f105e6136e6be610f9a2e604c61de5fbce45e5c6257ae5b05c89e5a9c9c7e574bf9ce5734da4e532ced6e4f85fede4f3e996e4de95fbe4cc6e5be456e83ce44cbb21e43e36b0e43552a9e432f9a3e42db610e41fcf89e418dcaae406db61e3f4c537e3eeff18e3dbdd98e3a302b8e32707bae2b9b57be2b06c39e2a11c56
  | 6, 25 => 0xf47d9263f43885fff433e0f7f41816d8f416d68ef4070372f39b0067f3926946f3910f38f38adcc3f379b7baf365579cf2f65ccff2ef04def2e6fb38f2baf216f2a6c913f2816709f23fc458f1eff7b3f1e63184f14d1ceff14b846ff13a5bb6f11df46ff105962af09d89fff072cfbaf06b10baf048a2e4effac9d4eff74a55efe6b45aefb05c7bef9ccd54ef92876bef4c642bef45b81cef1d5d0deef2025fee6df144ee333cbbee2687f0edd6c505edcf6ee7edb00fe3ed9c9482ed6437e8ed54e805ed4796a0ed2f832aececddaaecdc378fecc36d21ecc23657ecbd7b82ec91ac69ec6eee8cec58ab02ec259206ec1ea65aec06e3c7ebeb1a5feb8fab93
  | 6, 26 => 0xfbf50cc1fbdbf056fb929e52fb8a11d5fb87bd84fb6ea109fb69e634fb18efaafb0515b4fae6c8c2fad28cfffac8fe66fa90bdb4fa7b69b1fa6469a4fa629f43fa4df55efa483469fa3e47d5fa1b5bbefa1139a2f9d66c4ff92461a7f9087612f8dcd0cbf8c23d48f8b7e3d3f8a213edf891310af885d502f86aae08f82262e4f820df10f812dd0cf7f87894f7e613a2f7d8e8e5f7cee0c7f7cc09e0f78ba577f734eca4f71d06d6f6f995def6f39cd5f6e17f55f6ddd4a8f6dc9948f6d951c1f6891439f67e0070f61916ecf5d4d24af5b2d028f5ada4e2f5a92930f5744e06f5627a6af54eb6f4f524a83ff51a4ecaf4c6adedf4b68045f4b040a6f49a530a
  | 6, 27 => 0xffe5ed26ff8010f7ff72f83bff5de535ff4da023ff15b366ff118a0afed98dd8fed4d303feb51ee1fe92a2defe7dbbcdfe700283fe64eca1fe5027d7fe4d396bfe3ef21dfe2b26a9fe24fcc1fdbc5955fd6ebdc5fd3b7238fd31b98dfcef40aefce54d30fcdfa76dfcc33ed5fca924dafc6e2d39fc6a82bbfc285eb4fc20b60b
  | 7, 0 => 0x242e517f23f7e92421de4b0821c360112194e8c91f7033c91eb3ccb41e8492181db20a241c8c6d131bd883b61af698e819fcdcbd19e066be19898e1c187d2c3917fa5bd417e3da93176629e416b4c83a167dd83815118c4414bc681a14abc546140214ae137fdc2e12ef853512a2c9fe125502071172235911517b4b10c838450fdb77810f49110e0f37dd2f0f1082c50e7023560d066b980ca19b180bde243f0bca58cb0b101f820af1ee9b0a53b1a809c790d6097b2278097385df094cab30084d284806a6168f069e79f606779f470641460f0639a976062b20790612cec7057ad9f905616d1d053fdb7b0514ee4f049d523e0352024a02a51099008b727d
  | 7, 1 => 0x460f770545e89c5645dc8d8145812a0a44ecac6d428384d8413b5f054058deb63ff40e363fe1c5723f42ac8c3eeadb903e98d2273d1f024d3c6da0a33c62f9e53c08d0233b28c1d23adc66a73aad9414399bc383384fac783815205b37bdd50337ba676536dbc100365ed8e43654b14c3645a900362a5f5635fb084335ad773a348c7616342dd78033ec86d532dabc3132acd74432320ccf321432e131a37a6a316976a1315275c3312b9b1430d6ffe230521c542f41e4922ece6e812eaeba5f2e699e012e6961b52db83c572d532f8b2d183feb2ca0dbd52ba0e59d2b3f99ab2a8e380129ce8d8629116a5128b930c12835f8ce2823b51a26ed43f426cd203e
  | 7, 2 => 0x6c7b909a6c512b576bf371d96b6f1a7c6b6a5fa76b4aab856b0cda836b058f276a9a7a28697534116837ce9a67d2fe1a6779fa3d66e558d166c97f406631b1d6662cdfd1637a6c02624070e5603106125f8491825f507eba5ec168625dcfe85a5b7628385ac8c95f59826a4e5916ad9958a11c4f58808c99583c4bcf57fad7e157be753e578aea25573077e955ae3e4a54ce015054bf01675494817d532edde4520a4c4051eabfb3518dec9150ec74e050d3c354502e92735014fdb04f45f8dd4f36a8fa4dccdb544da2ae7e4cf6d8ee4caa10e14c7768a74b82ce114b5bf3624b0f749449ebb80349ad0c0e494c888f489a59ed47e3055c462662154617139e
  | 7, 3 => 0x9812195e97097d92958f6af29560f3aa94d83cf5946612fe935188d7934b6f3192ce85cf915af28d907824a98f6d2d8d8ebfa1028eb098a68e7b60388e29ddb78db76d598bed52b38ba6cd838a97401f8a37eba78a2872cb89bd03a787fdaa9c87659d5886e3004086b488f8855cdd6b853d32d18387b1bc8355181c832394b5828b6803826826e882168d29820356687ffebd7f7fec20777fe9b84c7df175d97cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db27b86ccb67b34c34d7b0c15be7b00d6f17ad601e67946e4da7857196b77c0b9cb7620d9db7436c2fc73b2c29c71f6c46271c84d1a7167d63b6fb56d036e3f6b906dfce96c6cee0d7a6ce020e0
  | 7, 4 => 0xbdc0bc7ebdb7c2e4bd5bebfebd52b618bcaa8a54bb9986d2b9e02942b9c6c625b9942c85b98a0a69b855a192b7e37ecfb751b9acb7009315b656a56fb6522288b587319eb49d7906b4931f91b469ededb37fd439b37837a0b3515cf1b04eb3c2af0b5832aee8949fae962dd4ac515e29aba98c89ab087c5aaa0e7879a8d480a0a8b7734da86fb020a835d8cba82e3c32a8076183a7be4e76a7a8cba9a6c6be5fa6c673b7a530e5ada50cf6aaa3ae2370a3a686d7a38c974ea37fac28a2328642a145a79a9dfb7ec59da04c4f9d85706a9d0893a99c21b0549b6bd24e9a1f1c549a099c70994ca46b9929642998fa57c198e7d3eb98cdbe3e98cbe07998c5d9dc
  | 7, 5 => 0xe8457dafe78a70b2e7827e65e69c076fe68341e4e645f105e5543860e4de95fbe3be9f8ae36264dde1e8a0f2e1ccd6d3e14790c3df3c9290df139509deaec489de7a7a7addfd62dfdd60eb97dcbcbfbbdc9e6a1edc5b3683dba82c2bda8bdfaeda270f2ed975ad84d8de0600d8bda17ad88393c4d8310eedd7662388d628af5ad4ab1eebd42c471fd3975d0cd3887c6dd2ad1fe8d134b39dd08351f3d05e30bdcfd813ffcfc0bdb8cf99e309cf73437fcf423319cf0cd2a7cef53eedcec1e1d5ce7419decc6d2730cc0856b0cb56f506cb17515ecaa52767c9c5acbcc6174aa0c5acfdc7c20ac5b3c1d923f7c13068fdc122afb3c095c867bfbf85dbbdc60a32
  | 7, 6 => 0xff34a24cfe6451bcfe51074cfd31b98dfc4d7feafbf2f866fbc9b57dfae6c8c2fa8c0fccfa629f43fa30de8bf8bf2ce7f8333900f7f0b243f7e915aaf7ce6880f7ccf55ef7c23afbf7665bf7f75d2e2ff75095aff72122fdf71d06d6f5a92930f39b0067f365579cf34f8eabf1ebed43f004eaafefb05c7befae6121edb8d4bbed387f54ed329c60ed2fdec6ed1d4acbeccb0e46ec8120f5ec4c3155ec224d2aeb9f369feaf55d81ea5d9077ea312f18e9f8bff7e9475e4de874b84b
  | 8, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84d37ae575cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e792db83c572c66de410bf0396e058fe465058847cc05616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000faaa0000faaacccc0000ccccccc00000ccc0fff000000000ffaa0000ffaafafa0000fafa333300003333
  | 0, 1 => 0x151500001515fff00000fff0cccc00000000055500000555ff000000ff00f0f00000f0f0eeee0000eeeecdcd00000505
  | 0, 2 => 0xff000000ffffee0000ffeef00f0000f00faaaa0000aaaa00000000ffffffea0000ffeafac00000fac0cccc00000404
  | 0, 3 => 0xf0000000ff0f000000f0ff0cc0000f0ccfcc00000fcc0faea0000faeaffff00003333aaee0000aaee0f0f00000f0f
  | 0, 4 => 0xff330000ff33f0c00000f0c0fff30000fff3ffcc0000ffcceaee0000eaeefc000000fc00c3c30000c3c3ffff0000000f
  | 0, 5 => 0xfffc0000fffcffff00000303ff00000000ff00000000fff0555500005555ffe00000ffe0eaea0000eaea000c0000000c
  | 0, 6 => 0xcccc0000000cfff00000ccc0f0f00000f0ffcc330000cc3333330000fffffcf00000fcf000cc000000ccfcfc00000000
  | 0, 7 => 0x333f0000333fccff00000033003f0000003feee00000eee0aaff0000aaff00ee000000eefeee0000feeeffc00000ffc0
  | 0, 8 => 0xfcf000000000551100005511fffa0000fffaeeee0000aaee00000000cccccccc00003333ffc00000000033cc000033cc
  | 0, 9 => 0xcccc00000033fa000000fa00ccc000000000f0f00000f000cccc000000ccaaaa0000aaee005500000055f0f30000f0f3
  | 0, 10 => 0xfee00000fee0030f0000030ff00c0000f00cf0c00000f000f0f000000f00ffff00000033ffcc00000000dddd00001515
  | 0, 11 => 0xdddd00001111bbbb0000bbbbffc30000ffc3faf00000faf0c8880000c888ff030000ff03fca00000fca0050500000505
  | 0, 12 => 0xeeeefecc0000feccfefe00000000fe000000fe0000000000ccffcc000000cc00f0000000f000ffff0000ffcc
  | 0, 13 => 0xffff00001515c0c00000c0c0030300000303fcf00000f0f000000000fafa00000000fffaf0f00000f0c0ffff00003300
  | 0, 14 => 0xf3f30000f3f3303000003030fff000003330ffff0000ff00ff00000033000f0c00000f0ccfcc0000cfcc0c0c00000c0c
  | 0, 15 => 0xff000000cc00333300000000ffff000000ff00ff00000000f0f00000f0a0ccc00000cc0003ff000003ffaa220000aa22
  | 1, 0 => 0xf0f00000f0f5f0f000000000000000000f0000000000fcfcfcfc0000fcfcc0cc0000c0ccfccc0000fccc004400000044
  | 1, 1 => 0xeaea0000000033000000ffff111100001111f0f00000fcfc00000000c0c0f0f00000f0300000000000cc003300000033
  | 1, 2 => 0xfefe0000fefe00330000ffff000f0000ffff0f0f00000f0000000000ccc0ffff0000ff33ffff00003030ffff00000505
  | 1, 3 => 0xc8c800000000c0ff0000c0ffcccc0000fcfceeee0000eaeaffcc00003300cfcf00000303ffff00000333ccff0000ccff
  | 1, 4 => 0xf0ff0000f0ff001100000011fafa000000000f0f00000ffffffc00000000ffff00000404330000003300e0e00000e0e0
  | 1, 5 => 0xffff0000aaaa333300000033f0e00000f0e0ffff00000003fff300003333ff00000000000000000000ff00000000fccc
  | 1, 6 => 0xfccc00000000ffff00000005ff000000fc0000000000ffcc000000000f0feeee0000aaaaf0f00000fff000000000f0f0
  | 1, 7 => 0xffff0000003ffbfb00000000faa00000faa0ff000000f00088cc000088ccf0fc0000f0fc00f0000000f0332200003322
  | 1, 8 => 0xc8c8fafa00003232c8c80000c8c8ccff0000000000000000fffc00fc000000fc00ff000000cc30300000ffff
  | 1, 9 => 0x33000000ffccff000000ff03ffcc0000ff00033300000333ffff000000cceeee00000000ffff0000111100000000ffc0
  | 1, 10 => 0xcccc0000ffccaaea0000aaeaf0a00000f0a00f0000000f00ff000000ff33f0f00000f0fcccfc00000000fcfc0000fc00
  | 1, 11 => 0xfcfc0000f0f00f3f00000f3ffffa0000000000ff000000fcffff0000030fffff0000f0f0f0f000003030ff0f0000ff00
  | 1, 12 => 0xaaa20000aaa200000000fefefbfb00003333aaaa0000aa2203030000ffffcccc0000cc00aabb0000aabbf0f00000c0c0
  | 1, 13 => 0xcc00ffff0000333fee000000ee00333300003300fff300000000f3330000f333aaee0000aaaaffff00003322
  | 1, 14 => 0xfac80000fac8ffff00000f000f0f00000000f0f00000f0f300000000cfcfffff00003737ff000000ffc0ff000000ffcc
  | 1, 15 => 0xff00ffee00000000373700003737ff010000ff0133ff000033ffeeaa0000aaaa00000000fcf000fe000000fe
  | 2, 0 => 0xaaaa0000eaeaffff00003330ffff0000cccc00000000eaea30300000fcfccccf0000000fcccc0000c8c833330000ff33
  | 2, 1 => 0x33300000fff00f0f00000f0cff0c0000ff0c333300003030fcfc00003030ffff0000faaaffff0000fff0f0f30000f0ff
  | 2, 2 => 0xccfc0000ccfcffff0000f0ff000000000033111100001515ffff00003232ffff0000f3f30f0c00000f00ffff00000101
  | 2, 3 => 0xffbb0000ffbb00000000ffeeea000000ea00000000003333ff000000fff00f0f00000f0acccc0000c0c0f0f10000f0f1
  | 2, 4 => 0xff110000ff11ccf00000ccf0aaae0000aaae323200003232ffff0000000ccccc00000044ffff000000110f0e00000f0e
  | 2, 5 => 0xffff0000bbbb115500001155fffc0000ffccfff00000f0f0ffff0000fc00ffff0000fcfcffcc0000ccccccff000000ff
  | 2, 6 => 0xf3f300003333eeaa0000eeaabbaa0000bbaafeaa0000feaaff330000ff00ffff0000c0c0ffff00000c0cffff0000cc00
  | 2, 7 => 0xcc880000cc88cccf0000cccfbaba0000baba00c0000000c0cccc0000ccc0330000000000c0f00000c0f0ffff0000fafa
  | 2, 8 => 0xaaaa0000bbbbf3000000f300ffcc0000fccc333000003330fcfc0000ccccafaa0000afaafbfb0000fbfbff3300003333
  | 2, 9 => 0xf0f00000c0cffaa0000eeaaffff0000ffaafffc0000fff0ffff0000fffc000000000303ffff0000eeeef0f00000f3f3
  | 2, 10 => 0xf3f00000f3f0ffff0000c8c800fa000000faf0ff0000f0f00e0e00000e0effff0000fa00ffaa0000faaa0c0000000c00
  | 2, 11 => 0xfca80000fca8fff00000ff0000000000000f010100000101000000000c0cffff0000f000030300003333aaaf0000aaaf
  | 2, 12 => 0x505ffc80000ffc8fffc0000fcfccdcd0000cdcdffff0000ffeeaeae0000aeaef1f10000f1f1000000000055
  | 2, 13 => 0xfffe0000fffeffff0000ffc0f0300000f030eeea0000eeeaff3300000000ffcc0000ffc0ffff0000fefeeeee0000eeaa
  | 2, 14 => 0xccff0000cccc000000001111fefa0000fefaaaaa0000aafffcf00000cc000f0a00000f0a000300000003cccc0000ccff
  | 2, 15 => 0xf0f0000000f0fafa0000c8c8ffff0000eeaa00cc00000000f0f50000f0f5ffff0000ee00ccc80000ccc8bb000000bb00
  | 3, 0 => 0xfef00000fef0fff00000fcf0003300003333ffff0000fcf0f3f30000f0f0ff300000ff300404000004040033000000ff
  | 3, 1 => 0xffff0000eaeaff050000ff05fafa0000fa00aaaa0000eeeefcfc0000fcf0b0b00000b0b0abab0000ababfcf80000fcf8
  | 3, 2 => 0x3333000033fff3f300000000cc0000000000ffff0000cc88ffaa0000cc8800ff000000f0000500000005cccc0000cc88
  | 3, 3 => 0x33ff337700003377ffff0000fccccfcf0000ccccf0ff00000000ffff000000f0ffff0000fffaffff0000ccc0
  | 3, 4 => 0xeeee0000ee00aafa0000aafaa0f00000a0f0ccdd0000ccdd000f000000ffffff00000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x100180a1f403814080c40f01428174050741a14403870360540d0380c05406864301740700c0c00407058020d40a81428134038482205405828200f4070141a0c40582812084038180a0440180802004
  | 4, 0, 1 => 0x30143e134038540a2b415004120d40582852104038180a284070181a00403890360440383836004070900c0d40182c0a0c4138981a1440385802044038940c00407090360d40508c1a1740388842144
  | 4, 0, 2 => 0x3838000c405884281340d0380c0040506466174190180a0d4038c8360540381808004038900c044038380c0041303428314058c042144038bc0c044018540a1441702c421441681428184070180a2c4
  | 4, 0, 3 => 0x18080c05405034763a407018120d4070e40c0d4038c80a0c40583432184018180a1f41c0286e144050d028134038d80c0540380822054168d40a1440a8141a144038d02818403884281740182c0c004
  | 4, 0, 4 => 0x59082818409104020540385080184030141a1f40386c0a1f403818120441c004120d4038180a3f4038e40c044138287c144050dc283d4100380c0540382c422b4050343217405828460d40381878054
  | 4, 0, 5 => 0x30281a31405834421440389868144030140813403920681441911c0c0540510828174050348c1742280c0c054038c80c004038180a1f4051101a174050508013413818140d403828682b4070180a434
  | 4, 0, 6 => 0x288286814405828a00540382856404058289e1440503468144169300a14407138120d40587828004070141813403814181f403014084d405930961440385428004058281a4a40582832334018040a494
  | 4, 0, 7 => 0x3964020540701800134038a80a584058281a19403818001f40395c0c054038180a5640389828404039540a144139501a144018180a0440594c0a1440582812104290286814403828681440393812044
  | 4, 0, 8 => 0x30141a044038e036004288282840405828be5e4100540a1440503428404039744214403848b80542a03428314168282800403838725b4120e0360d40700c0a0c4018080a584038940c0540396842144
  | 4, 0, 9 => 0x38a802004058281a464190180a13405828880d4
  | 5, 0, 0 => 0x189014040a281cd2050a05d4d00b0285030a0a028502e67505998140d0a2994c80a0285140e2a008240aa0b050142863503890360a31282c1a14000614b40a0285026a20071840a1453002c4c0d0a28000e060281100e0b2a05000a07070180a005
  | 5, 0, 1 => 0x110141a6e0a2890160d0a1c9416050a06058a26029882813503838160600281cc2090205140e0b38850e0a6f058280a145059b8286d09a81c166c0a001414050a05cd6a5402834c4145058280a1435282c90050685140a140c05c86a0730814283f5
  | 5, 0, 2 => 0x3890147a0a281c44770a00140e050a060f2a1a1c028280050382c0a780c281c1677159d940e6e0a1b42ea2205014561353a82c14050a294416140006140e0b0511800a743982828005320280a0d0a281c1c060a00140e0b0512c56a52058280a2b5
  | 5, 0, 3 => 0x38384c1400282d066e0a10d4140d410502ea07270140814503938140524a890140d0a05d40e02008143ea81110281a145058281a144029441648028514c07f0503428a1a05850fc1853e82828003e29840a0d0a07d40e7b028502ea071301428315
  | 5, 0, 4 => 0x1c1c0506201c16480285140e0a0a0007aa0e010040a135070281a144428281a140005d4480b1303456a83069b8281750382d0e050a281c482602051448470518828a050a0602e13505a180a1442a81c1614000614160a0a00086a0b0501456845
  | 5, 0, 5 => 0x3818146200282c148f0a00144e0b0503428a52059200a1450386c14050ba80c160a1580140003058180a80a028511c17505804140d46a82d18050a22d4160d2f05030a0e30814284350382d141400281ca805310514a40b0503428a0b0503428895
  | 5, 0, 6 => 0x58280a1449a81c70010a0014160a0284028a1a058280a2b5030280a0d0ba8881409068514480b1305066a0a028502e2c5491cc1414002a44160a028ad5200b0501428a070e0280a14505014287909a89c146106851416060501486a0b068511a185
  | 5, 0, 7 => 0x2280cc2050a281c64610a00140e0a4c06462a0705014f017503a5c446e0a282c1414002594160a0a00026a0305014761452902c4c050a294414140005d4160a0a0012aa0e019840a2b5038380c050fa81c160515a5140e0b0a000e4a02270280a0d5
  | 5, 0, 8 => 0x1202c149f0a286816140006140e0b130ac00a520505000175050141a9e0a282c149d0a10d40e0a068642ea3805014561350382c149c0028c88e610285141630028ac30a9b05828280050582934050a2a64160a0285140e0a0a0002ea1a05050fc175
  | 5, 0, 9 => 0x38380c0506281c0a145205d45c220501428a0a068511a1755182c1414002a88160a028514160a068ad10a07190180a145038280814442890160a2685148e0a028502ea071382856a1507090140d0a281c1601500014c2050205026a0a0697828175
  | 5, 0, 10 => 0xd02c4c050a28c0440a0285140e24310ac30a07070080c0555582c1414002aa81414002a5444050685030a0b0501428a85038e14e050a2890140d020514160a068514ca0b0513428005072949c050a2a48160a068514160a4f85000a1a05a2828005
  | 5, 0, 11 => 0x1c028120d0a281c160a0003d40e0b050515ca0a4312c281751202d5a0d0a282c0a2b0c10d416a50a00030a0b26050001350399140050a281c1669028ad5580b0501428a1a0582852055058282833442828c20d0a0c540e321301428a0b0503428315
  | 5, 0, 12 => 0xd02828000ba81c16210a1b5416480685110a0726050001751214414040a282c140d0a0e95220a0a0002ea240518828b45180280a2b0ba9840a042685150c050a05d66a2405ac81a18505ac40a145828141a2b0c05d40e5a0501456aaf038380c055
  | 5, 0, 13 => 0x285066180ba81c4e0a0a2e140e7f2601428a74551302800512028c42b09a81c4c05310ad40e0b0a81428a0b3b834287655b8280a140ba9914a0a02851416050a06168a07059b8566d505ac81a000c2ad8160a0285156a300501428a0b0512c1a145
  | 5, 0, 14 => 0x389c4c1400282d060d370ad4c00b2603428a35028502e1350396828000c281c16350a0014160a1f03428a12208280a145058280a0c09aaf10c050a05d40e831318828a220501428435058981a1444282c140d0a2ed40e240501028a075d01428b95
  | 5, 0, 15 => 0x503428b918a8280a2b0b90d4160a0a00180a070b098c41455282828000ba81c14050605d44e0a0685110abf1c0280a14505a5c606e0a29a0160a028ad416be0505000a0a068642e31505938140906a8281a3b0a0c540e0e032f40aa071c00802055
  | 5, 1, 0 => 0x50141a190ba82c1405158b14a40b0501428a0b63028280050382c12c50c289014b20685d40eb50285030a00038380c0040531028000ba81c16ad0a00140e0b0286430a0e308141a2b5058280a1461a8c014050a3094480b0505066a0a068502ec15
  | 5, 1, 1 => 0x658281a140bab280a140c05d414b2068002ea510582856005058141a144a281d4e050a0f5406050a0602ea074c05030315110280a1409a8bc16260685140e0e1c8180aac9058280a1450382d64000c282c1471068514160a0285190a0b0501428c75
  | 5, 1, 2 => 0x38280a3b1d2b344e0a068514160a068642ea0b050142884512098c41409a81c1683108514d00b0a00030a0b0505000635058281a1466281c1c0604815404a5270280aa0e120041a1450700c040102a81c1405159e54480b2403428a0a028502eb45
  | 5, 1, 3 => 0x58981a14002a04140d0a05d40e380881428a0b050258a135038142818612ad414050a04d4480b050a41aa073f9a40a145058280a1909a82d2ea0068514480b1303428a0305814285850503432140ba82c14050a33d40ece0501428a2705829640d5
  | 5, 1, 4 => 0x1209c140d0a2829a2050a05d40e0a028642ea07059e0001853002cd20d0a28e014050a10d4160a1483400a07228380c0555188814050a282c140802851414980a0c426a750582828005138281a1450aaa9a00a0285140e0e2705000a070582846055
  | 5, 1, 5 => 0x1002c0a140c285000180b84d416aa2605000a0756814c41456982c140d0a281cc205020ad40e0a590002ea0705814289450382da4050a2868160a02851448a70503428a07050258a17505828961454a81cc4140c22140e2f111b828a070581456a45
  | 5, 1, 6 => 0x501428c209a9a014140005d40e24111b828a1a059dc287650382c901400281c70010481541c24052c81aa240685030d45121fc140d0a294416260a00142c0a0698828a2418028c41451382c140d3c28b816050a0614e82d0501428a240698828185
  | 5, 1, 7 => 0x4882c142b002a40160a0a00140e64419b828a0b051e00013503888dc1400281c14056b05d4b40a0283428a0730814285652a0141a140ba828528f0285d4060a0285092a0712004081450582812c54fa81c16d50296157e0a028507aa033081408145
  | 5, 1, 8 => 0x58281a1444282c14b2068c5448513105030a0a148142e13505b5c281809a81c160a1480159a0a0685062a071382828a150d02c142b0028000e3203015014620a22026a070593056005168280a1454a8980a140b84d4160104a801aa073202828005
  | 5, 1, 9 => 0x3890c4140c282c1409069614480a3105086adb058280a145038e04c0515ab6816d90a00140e2202850e0a815b828c4145130141a620a281c1c010292540e610a0003ea07051e0001755381428b909a82c1a6e0a1b542c510518828a076c01428d45
  | 5, 1, 10 => 0x50241a3b0ba81c44e00285145c0a028502ea0e1237c1a145120281a1418a890160d0a37940e253081428a7d02850307c50382812bb0ba88014050a05d41a140c05c62add05014281750d02c98050a28881405068ad40e0a02851b8a0e3085000135
  | 5, 1, 11 => 0x110280a1419a83816060284d4a2260298828a0506850301750389c0c0a02a81cb40a0285140e54028502ea0b0538828435058281ae10a281c0c050a07d4160a1f01428a076a8140814505814281821a80c1661028ad40e0b030143ea0b0302800135
  | 5, 1, 12 => 0x12028c41409aa0c60223705140eb57001428a0713014281f5059941414002829ae140b84d40e0a220142ea0b0517c0a1450382c720a2da80c16051586140e2431050e4a070113814005070180a1409a82c14140038d40e06050002ea0e010040a0d5
  | 5, 1, 13 => 0x2881428180ba82c140d4105140e0a2212c2ea1a05828520050382c14092da81c14052305d4480b0503428a1a1382828a150182c02140028280a0d0a1e54340b1305000a0b0501456b4512028c4144b2868160a02b91460220505000a00038540a144
  | 5, 1, 14 => 0x2082c141400288814ca02851416e50501428a00058780a14405ab4120d0a281c0a140c05d406220501428a0a028502e4350382c28006f282d020a068ad40e241318856a0a028507a135038293c1400282c140d0a0014162d0501428a07110280a2b5
  | 5, 1, 15 => 0x109c140d0a280c14051585d40e0a4c0ac62a6102834081451202c4cb206a82c0a143904d470010285026a071105000185038380c052da82c14050a3994700a0283456a07258503017503ad4140515a82c14050a0b1546240518828a0605014c4135
  | 5, 2, 0 => 0x281a190ba01c0a143905d40e0b0539c00a680582856005058980a145a281c160a029294160a04b298aa3230814281350182d4e050a28e0820a028ad40e0b00b5400a07030280a31503808020502281c1605108514162b0006026a0a4781428175
  | 5, 2, 1 => 0x38280a2b61282896140b84d41626028ac26a5205828280050382c140d0ca890640a068514340b052c80aa240586c4c0d51202c980d0a281c160a62a35414050a05d2cae8058280a145038ac00180ba8280a140b84d414050a05d2aaaa0285030a95
  | 5, 2, 2 => 0xd01428180ba981540a7105140e26028ac2ea240582828cf503814c4146f281c1c060281140e380501456aeb05828280050382938050bab696a8602851416ea0503428a6028828c414511028280009a81c14057485d506223705026a0b2603428005
  | 5, 2, 3 => 0x120281a6215a880160a028ad5460a028502ea0a158002e13503a9c0a2b5ca81d5aed0285141c0b008241aa0b0523c0a0f5058298814442868160a0a3b140e15028503ea0b050500084505a0cdc1442281c02a00285d40e0e270240aa070518856885
  | 5, 2, 4 => 0x58280a0f09a82c14050683140e016a814c4a1a058280a785039900a6e0a282c1486258514160a5903510a16053b41a1457902c14050a2bc414050a10d41405268502ea2e058280a2b5780280a1477a81cb20a028515dc0b0501428a0a02a7c28175
  | 5, 2, 5 => 0x5828122906a9a04e0a0a2854440a02851c6a9105828280050382832000ba81c16011e01540e245698828a0705bd00a14505898120d0a281c165c148154160a0a001e6a0b0535c28b45038280a340a2808140d0a0c54c80a0483428a070718456005
  | 5, 2, 6 => 0x3968dc1436ab100a140c05d448510518856a0e010054a0550383804052c283806610a00140e0a0283c2ea0705850009453288814050a281c161b130014160a1f05110a1a058282800512028c41419a86816833705154a050a0602ea4c028502e135
  | 5, 2, 7 => 0xd02c0c0a02a8881405068514160a02851f2ab202834301752882c0a2b0c281c14050a3e142c0b0685030a1a071840a1451702c28000c281c160a1a05142c0b008281aa07073dc0a1454802c140902a81c90620a2215ec0b02851eaa24059a41a145
  | 5, 2, 8 => 0x38384c0515a81c44093705140e0b0082408a0705829c80050001c0c050fa01c48147d8614160a0686462a0e018180a1451c028280009a8281a2b0b8c5416300a00030a0e0182c0c0550382c14fa00282c6a050a04d40e263105110a0713828f0a15
  | 5, 2, 9 => 0x180880a6e0a2880c2050a07d40e0a028ac7aafe0582828005058280a0d0ca8001c060284d0480a6518828a0b05310280050189014620a281c160a04bf540e0227014dca071a8142817503bf014050a282c140d0a30540e270526028a2413034c4145
  | 5, 2, 10 => 0x3ab40a140ba82c142902c115960b0503428a070735428005058280a1481a82c15020285140e0b0502602a0b0505200135320c014050a2944440a028514160a048358aaaa26015c41453a2a86a050a282c98050a3fd414141985c62ab5050141a145
  | 5, 2, 11 => 0x382829000ba81d64050c05d60a0d0a0602ea07059a428005121444c620a28901a140c05d414050a0cc2ea0b050500067503894c21400281c36260298940e267681428a0717898c41450d02c9814002890160a1f051414980685062a0b0501428b45
  | 5, 2, 12 => 0x8302c14050a281cb483370514160a0686428a0b05050006b503828c414662aa86a050a2a55b4244318828a00168280a144288280a2b0ba82c28000c10d40e0b028ace4a240586c140d50b0281a140ba81c4848310514480a0a3ec26a071301428fb5
  | 5, 2, 13 => 0x71380a1409a8280a0d0a30961207070180aa0712098c414505a5c1a6e0a282e100506851414050a05cc6a0b050160e435038c8c20515a8c014140005d5020a3105026a83181b828175039380a140fa83428000c05d40e270302800a072d02828005
  | 5, 2, 14 => 0x5828520521a88814050a21140e0a258ac2ea0705818ee0550d02c0a2b0c29d00e0e030154160a069e000a07059ec280050d02c14e400282c4c050a10d40e640285030a0713188280050382c14050ca81c540a0a00144e0b0685030a071202852625
  | 5, 2, 15 => 0xd02c141486282c90050a04d4d00b0505000a0b858282800507090c20d0a2c280e0e0301554e050685172a0a148141a17505850001809a82c720a0685140e22050ac00a030102828005058280a370a281d0622370ad4140d3105110a260283428175
  | 5, 3, 0 => 0x28828c4144428000e0b108510a226028502ea22029b8281350388898050a281c1c020080140e0b8401428a0730814282850382c360a00281c48380d81541c610685000a0b72828280051202c0c0a06a82c14140023940e14000602ea0a0a0002e435
  | 5, 3, 1 => 0x388940050a28382c0a068514160a028521ea0e12034281850382c0a1487281e1a050a3514340b0685030a0b008241a6e505818140d0029d154140006140e0a0285184a0724014281750389014141fa82c1414000b14c80a0285026a1a110280a145
  | 5, 3, 2 => 0x38089c050c281c14620a2214c00b0685030a0e058180a0d5038c9aa050a2a4014050a05d41c610285058a61028503e1350382828003ca81c160a3c0014168c0285160a07419b8287950382c642902a89c140d0a05d4de0b050141ea07050d028885
  | 5, 3, 3 => 0x58141a1488a82828000b84d4a40a3105110a301101428185419b8281709a8e014050a32140e2f3081028a07050a40a1753e82c98050a2c40160a0285140e0b6b85030a0b0535c28435038280a142028380c05068514340a028ac2ea072601456175
  | 5, 3, 4 => 0x1129414050a282c1409068ed4340b052c800a2e058280a1450382c14058a2c4c160a0285157e0b0501428a2405034c4145120281a140fa81c160a04aed4400b0501428ae8058282800505834281818ac4816d9028514160a0290828a0b0517c288d5
  | 5, 3, 5 => 0x1138140509a86828000c05d41405068507aa241c0981a145030280a1709a81c700a1580140e0b0302800a070585000a45058281a148aa82c14050a41140e243081028a07058d40a2b50b02d5a0d0a282c8e0a0a00140e2431051bca240503428d45
  | 5, 3, 6 => 0x122a814e20a281c160a02919414050a38c2ea0003828681440389008140c290414050a0f540c0a02834c4a0b5282812c55053100a2b0bac58168602851448510518828a0705828880550d0281a140ba81cc2040a00140e1b05014c4a22052c80a0d5
  | 5, 3, 7 => 0x382c0c0502281c4477028514160a0a2b826a6505014281750d0e014050a2868160a3c0014160506850e4a38008141a1450382c0a1488a81c17180285140e0a8b85062a070b028081450389014340a281c160a2212d4c00a068502ea240583456185
  | 5, 3, 8 => 0x1c10402050a281c04320081540e24050adf6a5212028c4145191840a0d0a28280a9e0a04d41630050ac00a070301408145018040a140ba82d0c14002cd41683181b856a0b05034bc8d50382c22050a28281a140b8c54000e018180a80b068ac00185
  | 5, 3, 9 => 0x59c41a140c282c28330006140e22052c80ab05110281a1450503428171d281c164b0a061448220503428a52058142818503a04146215a82d6e0a0a00141405068502ea07050515c175038e09c050a289016141986140e2237050daa1a0582a32145
  | 5, 3, 10 => 0x5804120d0c2888140d0a0016360a02851fea8311034dc145208280a140ba81c70260a001416bc4305000a2202850301350512c1a140ba82c4c05068ad40e050a3782eac905814281852882c0a1439281c16050a4694480a0205026a1a0718428005
  | 5, 3, 11 => 0x3805aa050bac156a0a0685140a2b0c05c26a0b050ac004350700c9c050a281c160a000314000b05034328070581428725058142818422890140d1585d4160a2105238a0305984280050503428bb0ba80c04d502851524730501428a1a0581814005
  | 5, 3, 12 => 0x38380a1406281c481b131894540a0483428a0b050240a6b50d09014620a281c484c3105140e0b2401456a0b0512c28135038382c0102a81c1c0b028314160d0a06238a51058980a2b503848700102a8281a2b0005d42c0b1303428a0e120289a145
  | 5, 3, 13 => 0x59300a1421a81c4405370ad4160a0a00168a03058180a1451382c140d15a82c14050a47940e2413051f6a07028643017512028084d0a2a6c160a02851416ca0a00030a0b050141a0f5059dc287609a81c240a8e8154480a0a0cc2ea030585000185
  | 5, 3, 14 => 0x382868620a2c18160a0a00141683370ac26a6f0582852055039dc28760bac84160a0285140e220505000a070581429205648280a140ba868160a7105140e811318828a4c02834281750505066000ba86816050a0614a40a028502eb1f058281a145
  | 5, 3, 15 => 0x120e0140d0a2aac160a02851448a50518828a0a028502e8452388814050a2bc014050a3fd4120d0a0602ea2e2d0280a1453202994050a289c160a0a0cd578860298828a070582a44145038283a050a2868168a0285140e61028ac3ea01050241a175
  | 5, 4, 0 => 0x182c0a146a282c14092f85145c0b37050daa075a82828005038382a050a281c14053103140eb5419b828a5a180280a14505014321709a81c160a0c80140661028503ea0b1a8141a145120981a140ba81d066e1585d40e363081428a0e3081456135
  | 5, 4, 1 => 0x382cee1492289014b2069894060a0a0002ea0b068503088507090140d15a81c14230285d416050a25026b23058280a1450389c28a10c281c16063b8014340b1580030a0713024c41450503428178e281c0a6e0a1e54700a0685000afe12028c4145
  | 5, 4, 2 => 0x382828fb44282c14294780140e1c1301428a0700814283d50381428940ba81c48693105140e1b130142ea1a05014281751202ca80d0a28e0820a0a0014000e030141a80b181b8286d5488280a140ba81c160a02c95414ca0a0002ea070709036055
  | 5, 4, 3 => 0x392028000ba82c4c140004d40e833705184a1a110282800507184120d0a289014ed0685141639030281aa7455014289451c0054a050a281c70050a161416050a060cea0b0503456315059501a14002838480a0a0cd460220501456a200285030175
  | 5, 4, 4 => 0x3b540a140fa8c00a140c05d40e240505080a07138980a14505818140906a81c5e0e0301540007050508080b050a4001355b88814050a281cb4050a06140e0b1a81428ada43050001751382828a109a890140d0a3ed416050a060d6a070505000c25
  | 5, 4, 5 => 0x398478050a2868142b0005d64e0b0503428a070581456de505828120d2f2c14160a210514160a0a0cc62a07130500017501808c2050a2800160a210511544c0285152a8105034c4145038280a9e15a81d4e260285140e0a9301428a071c02828005
  | 5, 4, 6 => 0x8281c1c0602a8384826068515fc0a028502ea073f8980a14503838480602a82d8c0a028514400b0505000b1205b64280056e82c141400281d4e14002e5448620a06026a0e270141a145050342817442829640d0b8c540e0a148002ea071202964625
  | 5, 4, 7 => 0x71101456185018080a140c282a500d0a0c540e24191b828a07058282900503890140415a890a20a0a3ed4600a02850f2a2e05828280051202c1a140c281c16a0029616260b0505000a2e05a0cdc145
  | 6, 0, 0 => 0x58280a141980180eba05014281760002d06303705140f2905014281760382c14052585180e0b05010280060002c1a140006140e0b24014288860382c02770a00180e0b053800a2b603a0c0a140c05d80e0b2601428a9612144160a028ad8000a590141a1750382c14050a0e982c24058281a146
  | 6, 0, 1 => 0x382c4c050a22180e0b0501428bb603838c20502051a5607058280a1469536816860285180e0b028ac301760580414090283580e0b0501456a161780c160a0285180e0b3b814287660001c480a0a3ed4160a04bb41a1460382c9c053705180e0b05026321460582812a0068518000b1802828005
  | 6, 0, 2 => 0x3cb4160a028518480b130141a146038141a140c05d9241a058280a1460382d0605370ad8000b130141a14503cb014050a05d8c007059300a14603a0c14050a1e580e0b02850304360382c020a04b15816090283428186058280a0d1d8518000740828c41450383814050a12580e0b0a00030706
  | 6, 0, 3 => 0x9881c160a0285180e0a0a0002e7c622b74160a0285180624058280a146038280a190b8c58000b050a40a0d59801c480a3105180e300501428176058c814050685180e12058280a1460382c9c0a04815a5e1a05828280060382c14050a4b9816220501428136038280a3b0a0c580007071380a145
  | 6, 0, 4 => 0x9801c16050a0618060b0501428006058281a14001d980007052c80a17500414140d0a05d40e0a0a000fc1760382828000ba21800240503428175038280a140bb0580e0a0285172316058280a0d0a4719060a028502e1360382c14092f00180e0b41828280060389c14050a2218480b053280a146
  | 6, 0, 5 => 0x382c147102851816a5050158a146038290c140005d800050a0602e1350d038160a0a0018160a0a00026ff60001c16140006140f3305828280060002c14140010d40e2405188281369901c14050a05d8160a65014280063a01c1669028518000b551300a1450382c28005086180e0b4c01428186
  | 6, 0, 6 => 0x389c160a0a1f99960705014281761214416260285180051058980a1450700814050685180e2405024c4146038bc16260285180e160582828006000281a140005d40e0b9a0280a1468281c16140006180e0b05184560066d01c160a158018160a028ac2e136052600a0d0a05d80e240585000186
  | 6, 0, 7 => 0x3401c160a0285180e0b05014287260009c160a068514040b00a941405603808160a029618160a04814284360382c14059a85180e0b0501428cc66d0901686028518160a02834c42b6039149c0a0285180e0e059840a2b60383848010285180e0b02851a87060389016480285180007059200a145
  | 6, 0, 8 => 0x6d068160a028519b40b43014280060389016260285180e0a02864281760001c164c028ad40e0a028502e4360382c142b0006180e0b7b8280a1460382c14050a2e180007320280a145050240a0d0a05d80090058280a1450382c1409710518168105014281360001c44053705140e0b0501432176
  | 6, 0, 9 => 0x8281c160a148158fa07058280a2b60582828005084d80e2405828520561382c140d0a0018160a4c014281363a090160a06851a600b05014281360700c16610285180e0b4ba800a146038e014050a0f58e807059ec0a1460382c640a028518001a058280a2b50d02c146102851a0a07058980a146
  | 6, 0, 10 => 0x389c14050a2858480b05034dc1460d02c1405158018160a9b0141a1468282c14140004d8e80b02850301361202c14140004d80e0b1301428006058280a620a0cd8000730814281f503a0414050a05d80e0e05814561860002c14140004d40e0b05014291c60382c14050a0b18000b419b828135
  | 6, 0, 11 => 0x382828005085d80ea702850301769801c14050a05da70070582828006038904e0a0285180e4505814281860382e6e0a0a0018160a02834288860383816010a0018160a04834281763001c16690285180e5105828280060382c14290280181683180280a2b68282cfe0a068518e80b0503428006
  | 6, 0, 12 => 0x9502c140506851a0a0705050001763a01c0a140c05d80e2405050001760382c0a140c25181c030581428186058281a6e0a00180e2205014286d60001c14140005d40e24538280a1460d02c14050a06180007419b8281750d02d060a0a00180e0b050980a2b600038c2050a04d416010283428186
  | 6, 0, 13 => 0x382c1414004e98001a058281a1450389c160a0a28580e0a30814c42b60382dda050a06180e240298828186001d1540a0a0014001a0585000185038280a140bb0980e0b05014561f60002c0c0a0284d40e0a028502eb36038280b390a05d8700b050142813603b4c160a0285181697528280a146
  | 6, 0, 14 => 0x38e014050a05d90622050141a1460382c14290a00180e0b02851f61860382c14d50a00180e0e110280a146038900a140c35180e0b0501456d460380814050205180e243f8280a1460385814053105180e0b27014281860582994050a23580e27058280a786038280b190a05d8000e120281a145
  | 6, 0, 15 => 0x5781c160a0480180e27058282800630090160a0685180e0b02b88281860182c1405310518340b05034280060001c044e050154060b05014281f600180160a068516120705828280062882c14050a22180007030280a175038d8160a028518160a02834287060702c14051584d80e0b2f05000186
  | 6, 1, 0 => 0x382d06051586180030110280a1450380816ad0285194e0a028502e1360389016620a0618160152814dc1460382c0a6e0a16185e0b050141a1460382d4e0a0a00180e0b008254005603890020a3105188a0b05014281360001c160a6b85140e27051842800630414160a068518160a65014c4146
  | 6, 1, 1 => 0x120280a620a04d80e4505014281760d02c14050a47180e0a028502f3c60382cc4140006180e0b029b8286d60580414050a10d82c02058281a1460382c14050a2218e80a028502e1363a01c160a0a00180e0b05016761460383814051585d8e80705a0cdc1468481c1c61028518000b0503428315
  | 6, 1, 2 => 0x382cee61028518340b05050007663a01c1c61028518164e0501428136058141a140c05d8a40b05014288869501c160a0285180e5a058280a146008280a0d0a05d80e0b054f428006058280a0d0a28580e0b0a00030d4605014dc140b84d8160a76814281360382898050a05d80e0b3f82828006
  | 6, 1, 3 => 0x3a01c160605015814050a05c26a960381428180b8c580e050a061ea1760382940050a05d8e8070581428a460382c1414002a59b40b43014c414605828bc140004d8160152828120560382c14090296180007050153c145058280a147d84d8163005014281761202c14050685181c030501428176
  | 6, 1, 4 => 0x3c3416050a0618fa0705050001764881c160a0a00180e83110280a1460382812051d85d8160a02834280060702c1409068518160a02b88281360382c0b3f0a06180e24050142831605a0c0a0d3705180e240581428de60006814140005d40e0b054f80a14603890160a6285185e51058280a146
  | 6, 1, 5 => 0x8501c1606050158000712028081450382c14290298980e0b3b814281860382d06770a00180e0e12028280060382c6a0a0285180e0a2f050001760d01c160a0a00180e0b05314280060382c1405708518168305014561361202c14620a04d80e0b13014c41460383814140028580e0e052600a146
  | 6, 1, 6 => 0x4901c160a0a0018000b028ac3013512144160a0285180e0b0501428ec69901c160a028ad8160a31050001360382c440a028ad80e0ba08280a146038280ae20a05d80e0a6a814c4146038bc160a0285180007110142818500090160a068ad4480b051841a14603d00160a0a0019b424058281a146
  | 6, 1, 7 => 0x382a2e050a05d80e22050141a14603ad5060a028518a20b0501428006038081601050018e8aa05015c41460d09c160a0a0018000b050345600505828c20d0a0019b40b050342800603a0c14051585d80e0ba1828280060382c143c0285180e0b05016841460382c6401028518c0070582828006
  | 6, 1, 8 => 0x90160a0a0cd40007028ac301751202c140d0a0619b40702850301763a01c164c0a001814050a05c26b060382c14140051180e0b0505000b060382c0a140c05d814050a05c621360380816140006180e0b0505000316058280a140b90d80e0b0505000f5603828c4140005d85c0b05014286d6
  | 6, 1, 9 => 0x1c160a258514e80b550142818610038160a0285180e38050140814600148160a0285140ea743014281766e838160a028518fa0a43014281760d02c14050a1f980e0e0102c020560382c1405410518e81a0582828006058280b3f0a04d81c0b308141a14603890160a0285180f45058280a146
  | 6, 1, 10 => 0x8814050a04d41683050241a1460581814050685195e07058500018600324160a028514167705014281360382e8c0a0a0018000b260141a1450382c14050a00180e2705828c41460d02c146e0a0018000b050506600529090160a028518160a06850001860d02c1486028518163005014286d6
  | 6, 1, 11 => 0x2c120d0a06140e0b4ba0cdc1460702c600a028518160a02834bc1460382e900a0285180e0b568240a1460380816260285181c0b02834281860382d020a028ad8000b00828120d53e82c1405068518160a02834284960382c1405a385180e0b05014283f60001c16770a1d940e0a02cfc28176
  | 6, 1, 12 => 0x102c14140004d8000705a0cdc2b5a481c160a0a0018160a02834288d60b02c14090685180e0b050ac00a160382c1498028ad80e830501428c269801c160a028ad80e0b0501428b460002c14050a21140e0b3b8500076603808160a1481580e7705014281760382d2e0a0a00180e0b0502408146
  | 6, 1, 13 => 0x382c140515acd9ec070581428186058054a050a06180e0b05014294a68281c160a1580195e07058980a1460d02c14d90285180e0e270280a1463a01c16051586180e240582856006000901626068514000a028ac2e135051840a140b84d9b40a028502e1366d01c160a0a0018160a028502e136
  | 6, 1, 14 => 0xc160a0a00140e051d85030176a581c160a028518160a02851feb06051840a0d3105180e0205050001760382c14058c8ad80007071840a2b58282c140d0a4718160a02834c414649068160a0a0018160a02834281f6038094e0a0285195e0705828520560002c140d0a47140e02138280a146
  | 6, 1, 15 => 0x3890164c028518001a058280a145038080a620a0618340b0501428a16a681c16050a061814050a0602e13603838480a3105180e0b009b828006038e0160a028ad800070501432175a602c1405068518000b0532828005058280a0d0a3519be0a02834281760382c0a140c1b580e02008280a626
  | 6, 2, 0 => 0x702c14050a10d80e0b5e0280a2b60382c900a0285195e07050500017603890640a028518000e019840a14503d38160a02851a0a1a058280a14603890161b1301580e020285030d460001c16050a25143424058280a1460382cc2050205180e023f8280a1461702d060a02851a0a07059300a146
  | 6, 2, 1 => 0x382da00a028518a20b05014c41460382c02050a1c180e0b050142953605a0c600a02851aa407058280a1460382d620a0285181c0a02834281760d02c14050a00180f51058280a14605a0c0a0d0a06180e0b02850315060382c98050a00180e0b02850314f63a01c440a028519220b0501428006
  | 6, 2, 2 => 0x382c15350a001aac07058280a1460382c0a040a0618160a029b85613603a9c14051585d80e0b051300a2b60382c14050a55580f5405014281760036816860a00140e0b00828120060382c28000c04d8000a04834281750382dd40a028518160a0a000264360380c14050a05d8160a02850b0136
  | 6, 2, 3 => 0x38280a142c05d80e0b05014281f60383816010481580e0b05016b01460382c1414002e18003805014281353401c160a0a0018e8070501456176058280a143684d81c03058280a2b60002c60050a061414051d8502e1360382c12140006180e0b050ec280060382eae0a02851816aa05015c4146
  | 6, 2, 4 => 0x2280c160a0285180e2405014c42b60382c640a0a001800071382828a151202d4a0a028518001a05828560050d02c14610a0019b41a05828280060389016260a001814050a05d72136010280a620a04d80e0b0505000b966482c14050a235a7007058281205600a9414050a05d800070589828005
  | 6, 2, 5 => 0x5a9414050a00180e2441828c41460382d4e053705181c0b05014281360382c140515bed80e0a02850da1760382c1414004718480b05034288860385814ed0285181c0b05014289560002c140d0a22140f4c058280a1460382c14050a56580007058285200503b7c14050a05d80e0a029b856176
  | 6, 2, 6 => 0x582994ed02851ab40705014281760382930140005d80e050a0602e7c63e82c14050a2a580e2413828280060382c1405710ada5505058281a1460382c14051d92581632238280a1460382c4c090285180e0205014283160389c14140028580e64050240a146a681c14050a05d9fc24058280a146
  | 6, 2, 7 => 0x3858480a310518160a04850001360382d740a0285180e0b05014295d60383814050a05d8160a02810281360382c14050a57180e0e01028280060382c14050a56d80e2405828c42b60d02c1414000618000712188281851202c14b20283580e0b050245205605a0c14050a10d81622050141a146
  | 6, 2, 8 => 0x1001c160a028518e80e550280a1460382828000b84d816050a06026ff60382c14621580180e1605804140568281c1669028518000b02850304350582964050680180e24059a40a14605828120d3705180e0baf8280a14603bc0160a028518000b050142867503d7814050a05d9060a0283428176
  | 6, 2, 9 => 0x382812140005d8160a028345617612334160a06851816050a060e01360385816050a06180e0a02810281761701c160a028518000506850301750001cb40a0285140e0205805aa0560382c14050a03180e2405034c41460389c160a3c0018340b05014bc1466d01c1605158618000b05014286b5
  | 6, 2, 10 => 0x382c14050c8c5ac607058280a1460001c166e0a1b540e2405828287e60382c0b620a06199a0b0503428006038280a2b0b8c580e0bb08280a1460702c14052685180e0e009380a1463a01c700a0285180e0b0501429606058280a1421bbd9460e058280a14617890160a06851800300501428175
  | 6, 2, 11 => 0x90160a0685140e0b055900a146058280a141985d80e97110280a14605a0414050685180e0b0501428c16038904c05310518340b05014c4146038280a620a2e58168305014281360382c15360a0018002405188281350382c9805310518000713014c41450381428183805d80e0b05050007c6
  | 6, 2, 12 => 0x9501c1683370518160a4c0141a1469802c1405068518000b02850301359581c440a0285180007110280a2b5038081601029b99b407110280a1460382c02140006180e24058296405682890160a0685180e2428828c4146058280a042685180e0b3b8280a2b603d94160a0285180e0b0505000886
  | 6, 2, 13 => 0x382c14b202801a0a0b05034280063a02c0a0d0a0618480b050342800605a3014050a10d80e0b3b984280060b02c14050a04d8000b05034280050382c140902b1580e8305014281768282c0a140c04d8000b41834dc14505828c2051584da54070582828006058281a14002858480b0285030136
  | 6, 2, 14 => 0x38281a140b8c5814050a05c26ff60001c0a140c05d40e0b0505000ff63a2a9060a028518000a028502e43503d98160a02851816050a00030136058280a1409bbd8152802834281760382930050a0c580e2405898c41469c01c16050a06180068058280a14503858160a9f85199607058280a146
  | 6, 2, 15 => 0x5a941405310518d00b05014280060382828fb0005d80e0b050142967603990020a0285180e240586c140560382c1414001c180e1605014281760001c1c02008155200b008280a14603a0c440a0a001a0a07028503017603828c2051585d8000e308141a1456d01c14051585d80e240285030176
  | 6, 3, 0 => 0x382e820a0a00180e2f0582828006038bc16833705180e0b05364280060381428000c05d80e0b3b8500018603b34160a0a00180e0b055a00a1460002c0c0a028354007455014281850382c14050c8518700b050141a1466d01d6a0a028518160a028ac301365182d060a028518000b05014282c5
  | 6, 3, 1 => 0x1c104160a0285181697050241a1468481c16050a0618000705014287950382c14e00a00180f34110280a14612144160a0a0018160a6501428176b481c160a0285180e0b0505000ec60382d2e053705180e0b00814281f60580414140004d80e0b55050001860182c14050a05d800510582828005
  | 6, 3, 2 => 0x9801c160a028518160a308241a1460702c02050a04d80e2f071840a14603808640a028518160a590141a6265781c1609028618168c05014281360389c16050a0618001a05828287e50d008160a0285199a0a02834c41460702c1405068ad8e80712028c4146038280a2b0c05d80e02059300a146
  | 6, 3, 3 => 0x3890160a0a00194e0a02834281763a02c14050a10d80e2405a0cdc1462282c1405068518000a028502e1350001c160a0a00140e2405188dc1460382c28000c05d80e0b05014f00060382c156c0285180f6b05828280060380414140005d80e0b0505000a1603da8160a0285180e0b5381428186
  | 6, 3, 4 => 0x382c14050a30980e32110280a1460394414050a05d8e80a02834281760382c720a0285195e1a058280a146038280a143b05d8340b05050007e605828528f02851a0a0a028502e136038280a620a221a0a0705828280060382c156d0a0018480a028502e1363a01c16050a061a0a0705a0cdc146
  | 6, 3, 5 => 0x8281c1c61028518160a0483428186120280a0d3105180e0e121840a1460501428000b84d8167705050001366d02d0c050a05d8000b05034bc1450702c14050a0cdadc07058280a1460382cfe050a06180e0b419b8280069c01c14050a05d8340b0521828006058280a6e0a10d80e0e0081428176
  | 6, 3, 6 => 0x382c14620a22180e2405818140560382c4c050a05d80e0b0285030a9603808024e05015a120b050142813603dbc160a028518160a0283428fb60001c700a028ad4000b05034288d50382c1405159b580e0b050a63a0560582852050a04d8164e050141a146050141a6e0a05d8160a768141a146
  | 6, 3, 7 => 0x3829aa050a05dab407058280a2b6058280ae2068519920b050240a14605a9c14050a04d80e0b41814287063e81c0a140c05d80e0b050a40a176039dc14140005d8000730814081451382c14050a04d80e0a028ac2eb9603838c2050a0018160a06978280068281c1606050158480b050981a146
  | 6, 3, 8 => 0x8481c14050a05d8480b05034c414603848700a0285180e0e120142818603b341405310518c00712028c41460d01c16050a06180e0b02b14281860382c14050a5c580e0b008240a6e60d02c14050a10d80e0b030280a0060382852050a05d8160a0a0002e1360382c15700285180eaa0505000176
  | 6, 3, 9 => 0x383804d50285180e0bb98280a1461214414053105195e07050240a17605829ae050a04d8160531050301360389c14050a05d80e021382828006058280a1409a1180e0b0501429246038382c0a0285181683050141a2b60d02c14d90a00180e0b02850317260382c14b202989a0a0b05034c4146
  | 6, 3, 10 => 0x2d0c050a2cd4e80705014281760382c28000c1b58c00705829c41460382c14050a25181c03058280a1460382c64053705180e0b05014082b60002c0a0d1586161274550280a1460581428186a04d8c0070581428186058281a620a0018167f05014281360383816610a00181697180280a146
  | 6, 3, 11 => 0x382c0c0a0a00180e0b05016e814600068160a0a00140e2405014281f65781c160a9b0158160a0285026a960382c0a140c0c580e0b4182808146058280a145810d80e0531050301760d02c1414002858000705930280050381428180b87d8009105828280050702c14ca0285180e02058040a186
  | 6, 3, 12 => 0x382c0a2b0c1c180e0bba8280a1460182c1405020518fa0a028502e1360389014050a3518fa0705828280060382c1414001258485105828c41464802c14050a16181405068502e3160382c1409028eda0a1a05828280060381428186a05d83424058282800603890140531051816830501428336
  | 6, 3, 13 => 0x382dd40a0a00180e0b05014291560382c14057105180e0b260240a14605a0c600a0a00180e0b0501428566038280a140baa580e0e058180a1460002c0a141986141c2405014281360385816ad028518340b05014281360582812ca0a0018160a02b1428136038381614000618160a028367e146
  | 6, 3, 14 => 0x382aee050a05d8160a068502e3163a2a814050a2a580e0bab828280060382c14050a5d98000712028c42b53002c14050a04d9b40712028c41460382c14290283d80022050141a1450382c14260a00180e241c0980a1469501c440a0285181677050141a1460d02c1409028518000b5e2180a145
  | 6, 3, 15 => 0x6d02c14050a10d80e0b05014f414605014c4140b84d8000b52828280050001c160a0283140e0b05188280060382d06623705180e0b05050001f60000c16610285140e0b055e0280060102c020a0284d84802058281a1460382d2e050a061834070501428176038280ac50a05d80e02059ec0a146
  | 6, 4, 0 => 0x58280a0d0a05da0a07058145618603d0c14050a05d8040b0503428006bd01c160a028518c00705014281760389016051586180e0b05016f21460382c1414003518e80b26014281360002c14051590d4040b028503013605828c2050a10d80e0a3098828006058280a141884da92070581428186
  | 6, 4, 1 => 0x591c140531051a54075a8280a14603838c2050a07d80e2405188281860382ef60a0285180e02008280a1760382d4e860285180e0b05014283d60702c14140004d8002405829640d505a0c14ca028518000a02834561753e82c1486028518146102834281766d0280a0d0a05d8060b418280a146
  | 6, 4, 2 => 0x9881c16050a0618000b65014281850002c14b2068014000305814281853a01c98050a05d80e0b05014bc8d6038280a140bac180e020285030176301d1540a0285180e0a028502e316058280ac54f85180e0a02851ea1760382c0a2b0006180e25058280a146038bc440a028518340b398280a146
  | 6, 4, 3 => 0x5a5c14050a04d80e0b3b8280a146000280a141985d4140506850301760382efc0a0285180e0605014c41460b02c14ca0285180f2905828280061202c14050a2d1afa07058280a1460383814140005d80e0a028502f7c60382d0614000618000b0501428b4503c34160a028518160a0285030436
  | 6, 4, 4 => 0x38280a4b0a05d8480b050145613603890160d0a0618340b05178280060382ce2050a061a0a07110280a146038280a140b8e980e24110280a1462882c14050a05d80e0b05050010c60382988050a05d80007110280a1455781c0a140c05d80e38058040a146038280a620a12580e0abf81428176
  | 6, 4, 5 => 0x3cb0160a0a0018000712098c41450582812050a19d80e64418280a1460382c02090286180e0a13014c41468901c160a0285188a0b528280a1460388814050a00180e97050142817603a0c440537051816050a060264360382c1405159d980e0b26015c41463a01c1635028519b407058c80a146
  | 6, 4, 6 => 0x58280a0d370ad80e0a02851761760382c600a0a00180e0b028ec281866d01c14050a05d8040a028502e136a481c14050a05d80e2419028c4146058280a2b0004d80e0b06850001860380816833705180e0b0501429816058280a0d0a16180e0b0526028886058280a0d0a6018000b408281a145
  | 6, 4, 7 => 0x382c6a050a2a580e0b052700a146000e0140506851400070582812c550382c0c0a028318340b008280a1460d02c14620a0018160a02834286d60001d6a0a02851416830505000136058040a6e0a04d81405068ec281760001c160a0286560a0705014561760389014051585d80e0b0285030726
  | 6, 4, 8 => 0x382c440a0a00181405068502eb960382d06223705180e0a028ac001766682ca8050685180f8205828280060382cee0a1580195e0705a0cdc1460001c160a590014040a02834c414603858162602851816a5270280a1460383804610285180e0b19014281860700c160102851a0a075a8280a146
  | 6, 4, 9 => 0x3402c141400285a1207058280a2b60702c14050685180038208280a145038a814090285180e830505000176c201c160a0285180e01029b828176038081606050158000a65014281750002c28000c04d40e0b02850311c60382f060a0a0018000305014281750001c14980a0c5664070582828006
  | 6, 4, 10 => 0x58280a3b0a04d80e0b05014298560382c142b0005d80e0e01014281860002c142947815400070a000301750382d4e0a028ad816aa0501428a9603c7c160a0285180e9802850301760580414090284d8480b050241a1460389c160a028ad8006805828280055781c1c610285180e0e0100414056
  | 6, 4, 11 => 0x501428170990d8000b13014281350382c14140010d9ec07058280a1460382c14050a6018160a04834280069502c600a0285180e0b05014b61468480c160a0285180f86058280a146058280a0d020518340b3b8280a14603890140d0a05d95e0705818140560002ca80506851416090285030136
  | 6, 4, 12 => 0x382c0a2b0c35180e0a06850001760002c14290284d40e0b3f8280a2b6003690c050a05d41632050142813603838480a02051816830501428e360380414090285d8480b13014281360382f100a0285180e050a0602e1360382c0a62158618340b550280a1460001c14050a30940e0bc38280a146
  | 6, 4, 13 => 0x3cb016830285190630110280a14689068160a0285180e24054d8c4146058141a140c1c195e07058280a8d60382d020a0a0018000705828f000505995060a028518160a02850271c6058280a14098b180e0b05014286d60382c14050a03d81c51058280a146038240a140c05da5e07058280a146
  | 6, 4, 14 => 0x389014620a22180e2705850001860382c158a0a00180e2413014281760d02c14050a05d8160a0a000ec1360d008160a0a00180e0b0501456a9603b341654028518000705188288850382c1405c4851a0a071c0280a1460382c98050a05d8000713014281750380814050a07d80e241c0280a146
  | 6, 4, 15 => 0x1d4e050a2e540e380501428006038901486310518fa0705014561760382e6c050a06192007058280a146052600a140b84d80e0b05260280069801c160a0a0018160a6b85026ff60001c14290285d40e020501428d460389c160a0685180e3205014281766682c0a0d0a06180e0b0082a6c056
  | 6, 5, 0 => 0xb8160a0285140e0b028503088603838480a028ad81683050141a1460d01c160a028ad8002405034c414503890160a8c8518e807058500018684b6816860285180020058280a1450382c14050a53d81c0205014281363a02d544c028518000a0a0002e135038280a140bc7185e0b180280a146
  | 6, 5, 1 => 0x50240a140b84d8480b02834281860382d0609370518c007058280a2b60382c1405020518000b02834281850382c027702851a540705814281860382c15190a0018000707184280050382d060a628518160a02988561360580414050a1ad95e1a05828280060382828003b05d80e0b0505000b36
  | 6, 5, 2 => 0x58141a140006184e0b05050001363a01c16260285180e0b0501456316038280a621585d80e0b0285030ff605a9414050a05d8160a02851fe4360382f160a028518000705818140050b02c1405068518480b180280a146038e0160a0a00181c03120280a1468282c0a0d0a0618160a308141a2b6
  | 6, 5, 3 => 0x582a6c050a04d800070702c0c0553a01c160a1481580e0b53814281f62882d060a0285181630050142800600090a20a3105140e0e308240a1460382d780a0a0018000b0535c281350389014ed028518168318014dc14603a0c44050a06180e0b1c81814056038bc480a310518e807059300a2b6
  | 6, 5, 4 => 0x58280b8c0a10d80e2f05814281860382c1414004918160a0285110136058280a0d1586180e0b030281205603838480a0685180007070180a14505828120d0a23580ecd05814281863a02c14140004d8480b008281a14603838160a1580180e240501428fb60d01c1614000618340b0505000436
  | 6, 5, 5 => 0xa681c164c028518160105034280060001c480a310514160a370500013603a9c14140005d80e0b05130280060382ce60a0a00184851058142818603914160a0a0018160a590141a17603a041405310518160102850301360014416050a06159a0a028342817697868160a0285180e270505000176
  | 6, 5, 6 => 0x38280a143f05d80e0a028502e88605a056e0a028518160a04834c41463a01c14140005d8007d05014287c50383814051d85181c0305828280068281c480a310518000a068502e31503c9c160a0285180e0b050240a5e69502c14050a04d80e0a9b014281760b144160a0285180e0b02d0828186
  | 6, 5, 7 => 0x1202c14050a10d80e0b05034283160389014620a00180e0e120980a1460d038160a0285181c0b008141a146038c0440a028518000b0501428435039141c610285180e0102850301760382c28000c3d580e0b05280280060382c0a145086180e02110280a1460582a50050685180e0a3105000a16
  | 6, 5, 8 => 0x5a9414050a1618160a02850e013603e38160a0285180e2405829c41460382c142902b158000a02834281753a01cfe0a028519062205014281369501c14050a05d80e0b27028280068281c16050a061a0a0b05014284360389016050a06180e0bc68280a14603828dc140005d80e0b053b428006
  | 6, 5, 9 => 0xd02c14090a00180e0b330280a146301d0160a0685180e0b05388280061782c14050a04d81697053280a1460382c0a140006195e07110280a1463001c1626028518160a02850004360d02c14140004d8000705014283d5828280a0d0a05d8480a02834281760382c14147d801a0a0705829c4146
  | 6, 5, 10 => 0x1202c140d0a05da120b050141a14603b3414050a05d83407050500017603b6016050a0618160a148141a1460382d060a1580180e0b0501720146038280a143805d80007030280a625c781c160a14815816830501428846038e0140531051814050685000176059dc140d0a00180e0b05016c4146
  | 6, 5, 11 => 0x581428180b84d81c0b528280a146008280a140b84d80eaa02850301760389016050a1c98400b05014281f60014414050a05d4160a02851421361382c14050685180e2f05014281760001c16050a1c9400071c0040a1450382c14b20285da0a0b0503428176038280a140be4980e0b0501429916
  | 6, 5, 12 => 0x382d180a0285180e240582a7e1460001c64610285140e0b02851ead46ca01c160a028518160a06850001761202c14050a25980f93058280a1461202c14050a04d816a7050141a14603829c0050a05d8485105014281760001c162b0006140e01028502eb966d01c1614000618160a0a00026b06
  | 6, 5, 13 => 0x59fc14050685180e0b054fc280060733414050685180e97320280a146058c01405310518c0073f8280a1460001c14050a05d4340b418280a1460382828000b8c58160a0285000136058141a620a06180e25058282800605a0c0a6e0a04d8340b39828280060382e6e0a0285180e0b0565428006
  | 6, 5, 14 => 0x382c02050205180e0b008280a4960382cee050a1b580e5a05014286d60382c14050a65d8000705829380550382c44053705180e0a02a08281760382f2c0a0a00181c0b052c80a0d68281c14050a05d816050685030d460389014050a05d80e81110280a1460382c14050a20185ea3058280a146
  | 6, 5, 15 => 0x580414096501580e0b0501428fd60001d06223705140e0b190280a2b60383814050a2218160a0283428a963a091540a0285180e0a02850001760382cee0a0a001b3007058280a146038901626028ad80e83029b8281760382c140515ae5800070512c281750006816050a06140007058980a2b5
  | 6, 6, 0 => 0x3e8280a0d0a05d80e0b02978281860002c142b0004d40e0b30814281f605828c2140004d80e38010280a1460382c140515c719b40b0505000136cc81c160a028518a407058280a1460382c14050a22580e2405098c4146058280a1409ad18000711028280053e81c16050a06180e0b0285030496
  | 6, 6, 1 => 0x389c160a0285180e2205014281360382c142b001d98480b6f8281a146070901405068518340b050141a146058280a0d6285180e0b028503153605a0c60050a06199207058280a1463a2a814050a0018340b028500018651890160a02851a1207058280a1460382c020a02a35816096501428186
  | 6, 6, 2 => 0x6d01c14140005d80e0b0505000176a681c167b02851b340705014281760388814090285180e0b419b8281760382930051585d81c0b308142813605a0d4a0a02851800aa0501428a9503809780a0285180e1205828520568901c160a0a00180e27051840a1460382c0a144686180e0b0501602146
  | 6, 6, 3 => 0x2d4a050a0614040b008280a0d60002c98050a04d40e0b0535c0a1460d02c020a0a00180e0b0298828186058280a620a10d80e0b02850301f60582828000c04d80e0b05014288463002c1405068518160a02850868b605b7c140d0a00195e071c0280a1460001c142b0005d40e0a3085000176
  | 6, 6, 4 => 0x58280a142484d8e80b260141a1468d82c14050a04d8040b02834281860702dbe05068518160a028342831603838160a59015a0a0e058281a146050141a620a05d80007058280a0f507090160a0685180e24058981a146038399a0a02851a540705b800a1460581814050a04d8e80b5502828006
  | 6, 6, 5 => 0x5ac414050a04d80e0b0501428a960001c98050a05d41c0b05034280060382f38050a0618160a4e814281360382828000c05d8160a029782813607090a20a0285181c0b028503013603e6c14050a05da1407058280a14605a0c14b20283581c03010280a1460d02c14050a1d98fa0b0501428136
  | 6, 6, 6 => 0x58c0440a0285180e020501428fb60383814050a2858c051058280a14603c7c160a0a0018160a028511a1360382c14050a6798000b590141a185ce81c160a0285180e2705828560060380c160a0a00180e0605014281760b3f8160a028518001a050142817505a5cca0a0285180e0b0501428286
  | 6, 6, 7 => 0x391416d50285180e0b05014297260d0280a140005d8340b3b828280060382d0677028518e807058285600603838480a028518140965014281767802c14050a10d80e5a418280a146038280a5e0a05d83407058280a1460382c14050a67d80f290581428186001d1544c0285140e0e0285030176
  | 6, 6, 8 => 0x38284c050a05da1207059300a146051840a620a04d80e0a028511a17605a5c1405068518340b5502828006058280a620a04db4007058280a1460702c14050a0b18160a028503e136058054a0a0a00180e0b05050005860382c140515a2180f5e120280a146418c014050a05d80f40058280a146
  | 6, 6, 9 => 0x389014050205180e0b419b8286d60382c14050a29980e0b4b8298a1460382876140005db1e07058280a1469781c160a0a001a5407058280a2b6058280a146a04d8c007058280a146038280a140bd5580007058d40a14503890040a3105180e0b6f828280064901c160a0285180e0b051b856006
  | 6, 6, 10 => 0x382828000bae580e0b056880a1460102c14050a10d80e020518828006a681c160a0a00180e0a028502e1f60382c14050a685a241a05828280060001c700a0a00141c0b00a940a1460383816050a1618480b050141a2b60d09c160a028518160a0a000271c60382c1414001b580e2f0582808146
  | 6, 6, 11 => 0x38280ba40a05d8160a02834560063a068160a0285195e0712028c4146038280a14d185d80e0b41829640568282d060a0685180e0b030280a5b61202d060a068518e807059300a14603828c2050a0c580e0b05014294460d02c14140005d80e0e05b7c0a1460029414050a05d40e0b0501428316
  | 6, 6, 12 => 0x5a0c140d0a0018160102834dc1460d01c160a1580180ea7029b828176070280a140b84d80e2405ab40a14603838160a0a00180000038380c0540382c1405159c18168302850301360002988050a05d6dc071c0280a1463a01c16050a25180e83110280a2b6010280a0d0a05dab4070582828006
  | 6, 6, 13 => 0x38bc160a028ad80016058281a1450382c15a50285180e0b11014281860382c140d0a2218480b050142833603888020a028518000705ac80a18500414160d0a06140e0b0a000fc1867802c14050a04d80e24058280814600090160d0a0614340b05014dc146038e014090285180f5e0582828006
  | 7, 0, 0 => 0x382c1405311b828e008281c160a028ada0a0705828c2050a3b6a0a07058280a1470001c480b0501456c071202c146102851e93050382c14050a3b680e24058280a1473a01c160a0298828e006d01c160a0285180002058280a1409b0029207058280a1460382c020a028502ee000382d2e0a0285180e0e0582812050a381c1c0b0501428137
  | 7, 0, 1 => 0x382c14050a00030e000001c16140006140e0b418280a1409b81c040b053540a147002bc0e0a028502ed050382c14050a061c0e24058280a140c38000e0b41828280060001c1601029b828c0722838160a02851c00000582994050a28000003058280a1450001c040a028502ec000382c14051580180e0b051840a14003b680e0b0501428007
  | 7, 0, 2 => 0x1c16320501428c070102c140537051c00071202c4c050a30000007058980a14503858160a0481428e7403808160a02851c0007058240a140c30000e0b05014761460001c160a0685000c00003681686028514000705804140902b0000e0b02850301360002c14050a04c86c070580414050a161c0e0b4182812050a38000e24058281a146
  | 7, 0, 3 => 0x383816aa0501428e000382812050a05d8000705014281709b0000e0b05014c42b66d01c160a0298828e000582812050a04d800070700814050a3000000705050001750001c1498028502ecaf0382c140537051c00070582828003b34140e0b05014291c700000160a0a00026a000382c14050a47180e0e0580414050a380000070582852055
  | 7, 0, 4 => 0x90160a0283428d2a8281c160a02851c0000058280a0d0a28025407058280a14603890160a4301428e000382c146e0a00180007058040a140c301c480b05014288870001c160a0285110c003a01c160a0a00180e0e058280a140bb8000e0b054d80a1460382d06010501428e07058280a620a061c00cd058280a0d0a30000e270582828006
  | 7, 0, 5 => 0x1d9a0b0501428c07058c8140531051c001a0382c141400301c16aa418280a1470001c160a02850e0c0003a0c440a0285180e0b050240a6e0a3800160a028342800603838060b0501428e070102c146102851db4070102c14050a38000e0b0501428ff60382c14860285000e740382c140902851c0105058280a0d0a301c160a02850007e7
  | 7, 0, 6 => 0x1c480b0501428c000382c0a140c05d80007008280a140bb0000e0b0501428a169c01c16010501428f050382c14e002851ce8070582898050a381c1683050142817703808160a0285030e0012144160a0285180e2f1202c14050a3800160105014281360001c16aa0285030c0000144160a0285155e0705828c2050a38000e2f058280a146
  | 7, 0, 7 => 0x1c160a3085000c006d01c160a0a0018000b05014281709b0000eaa05014281760382c15360298828e070702c140502051ce807058280ae20a3c140e0b050142800703890160a0285000e07058280a0d0a05dc0007058280a140030000e0b41814dc1460382c14050a00142f0503890160a02851c01050382c14050a32bc0e0b0501428187
  | 7, 0, 8 => 0x1c160a0285092c000382c0c0a02851800000d02c14050a28000007059300a1450383816830501428e000382c14140006180e0b0518412050a3b680e0b050240a147a481c160a0481428e00058280a0d31051800070702cc2050a301c1697050240a1470382c14860298828e0705a0c14050a1b5ce8070580414050a380000070582856005
  | 7, 0, 9 => 0x16a50501428a000382c14053105180007058280a140fb1d00e0b050142817703838160a0283428e07058280a5e0a001c0e24058284c050a38000e0b05014288d60002d06300501428c070582812050a061c001a058280a14003000160a04b280a1460001c160a0297828c0705804140562851c00070702c0a140c3000fa07058280a146
  | 7, 0, 10 => 0x1e580b0501428c0705a0c140506851db4070580414050a381c1697008280a1470001e520b0501428c000383814050a05d8000705a0c0a140c3000000b052c80a0d50382c14053105000e000702c14050a04d80002058280a0d0a30000e0b0501428d468281c160a0298828e07058280a6e0a05dc0e24058280a620a38000e0a30814c4146
  | 7, 0, 11 => 0x5781c480b0501428e009901c160a02851800070588814050a300000070582964055000020a0b0503428a000382c1414001f980e02058280a140038000024058281a1453a01c1c0b0501428e0005a0c14050a04da0a070102c14050a381c4802058280a147a69d00e0b0501428e000382c0a0d0a06180e0b05014281718bc240e0e058280a147
  | 7, 0, 12 => 0x3808160a0285092e009801c160a028518e80705a0c14050a381c160a02850301770001c16810501428c00038280a0d0a05d80007058280a1421b000160a048141a1460001c160a028ac2ecda0382c14050a05dc00000381428180baabc0e0b050142800700000160a0685000a0003a0c14050a05d80007058290c14003000000b0285030135
  | 7, 0, 13 => 0xe0b030280ab050382c140902851c00071c02c14050a301c480b050240a1470001c160a02c6428c000001c1c610285140e24058280a1409b8000e0b0501428b36004140e0b0505000c003a01c16050a061800071202c1414003000000a028502e135000000e0b0505000a000001c1683370514000705828280050b0000e0b052600a146
  | 7, 0, 14 => 0x1c16050a061eac003a01c14050a05d8000e0182c14050a30001601050141a1460002c14053705026c0003a9c14050a05d800072282c14050a32bc0e0b05014c4147001d0160a0285026c0003838160a028ad9b4070702c14050a38000e0b5e0280a1460382c14090285000e07058280a140bae5c0e02058280a620a381c160a0285000137
  | 7, 0, 15 => 0x1c160a3105000d300382c140531051c000705a0c140515b3680e0b418280a1470001c480b0518828c07058280a140b9f1c0e0b4ba0c14050a38000e0b05015c4146849d00e0b0501428e000382c145e0a00180007058280a147db0000e0b270280a1460001c1405370502ec000382c14ed0285180007120280a620a3000001a0582828005
  | 7, 1, 0 => 0x1c16770501428c000382c14059f8518e807058280a1454b81c160a04814c41470001c14050a05c62c070580414050a001c0e0b05014c41409b800160a02834281763a01c160a029b828f050382c020a02851c0e0b050240a1446b800000705814561850389016010501428e07058290c050a05dc00da0382c0a140c3000160a0285026b06
  | 7, 1, 1 => 0x2dbe0a0283428c071202c14050a05dc0000038280a2b0ba8000e0a3081428176003680e0a028502ec000382c14050a05d800070102c14140034e1b407058280a1470382d540a0285000e07059dc14050a001cc0740382c14050a3800000b05014561350002c14610285026c071202d540a02851c00da058280a1409b0000007110280a145
  | 7, 1, 2 => 0x3914040b0501428e00058054a0a0285180007058280a142c301c160105014c4147001d00e0b0501456c740382c146102851ce8da0382c14050a3800000b050241a14500038160a0283428d096d01c160a02851c00070501428180bb0015e0705828280060382c14050a0002ee003a02d540a028518000b05014281809b4140e0b0501428177
  | 7, 1, 3 => 0x8281c1c0b0501428e0005a0c14050685180e0e1202c14050a3ca80e0b418280a1470001c1c0b0501428c00ad01c160a028518e807058280a140c38000e0a028502eb960001c040a0298828c00a681c160a0285180000038e014050a28000e0b05014286d60001c14051d8502ec0717838160a02851c000705b7c14050a30000e0b05014dc2b6
  | 7, 1, 4 => 0x160a0285086b050382d060a02851c0e2405a0c14050a38000e0b418280a146000000e240518828a00038280a140b9f180e02058280b3f0a38000e0b0285030706038bc16830501428e000002c600a02851400070582812140030000e0b05014081460000016050685030a070702c14050a001c000705828280009b0000f5e058280a146
  | 7, 1, 5 => 0x382c14097681428e071202c140506851c0e0b0502540050a381c040b05014281770001c16050a00030c070b090160a02851c00070b02c14050a3000000a0283428175004140e0b0285030c000382c1461028ad800da0382c140515b0000e2405814281860382d060a0285000e00038290c050a05d8000b0501428137fb00000070581428185
  | 7, 1, 6 => 0x2c1405069b828c000001c14050a05d4000b05014280009b0027007058280a14603890a20b0501428e000383816010285180074058280a0d0a30020a0b050142813600090160a0285026c000002c14050a04d40e0e058280a620a38000e0b008282800603838160a028503eeaf0382c14050a05dc0e0b050141a140038000e0b0501456186
  | 7, 1, 7 => 0x1c160a0a0002ec0705a0c140531051c000705a9c14050a301c8a0b008280a147002bc0e0b050240ac000389c160a02851a9a070102c14050a38021207058280a1460001c160a1481428c000382d540a0a001800070501428000bb0000e0b3b8282800600000e8aa0501428a07058280a14001d9c0105038280a140bb0000e240501428176
  | 7, 1, 8 => 0x382c1409028502ef050382cfe0a02851ce807058280a14003c140e0b05014dc1475781c1c0b0501428e071202c140537051c00070581428186a301c1601270280a1470001c167f0501428c07058280a140b84dc000705814c4140c31d20a07058280a1470389c160a0285000e7403890160a02851c00740382c14050a301c1c02058280a147
  | 7, 1, 9 => 0x3001c480b0501428e0705a0c600a02851c00da058280a0d0a30000e0ba18280a146953680e0b0501428e1a0382c14050a001c0e0205a0c14050a3800c007058280a1460002c14053105026c0003838480a028518001a0382c14050a30000e0b050158a146001f40e0a028502ec07058280a6e0a001c0007058280a1454b01c160a02834c4147
  | 7, 1, 10 => 0x5781c16050a06180000058280a1419a800160a02834281860001c1c0b0505000c070b008160a02851c0e0b4188814050a3abc0e0b418280a147001d00e0b2601428c000380816050a06180007058280a1418b0000e0a02988281760001c040b008280ac608281c160a02851c0000058280a0d15a800160a308141a146
  | 8, 0, 0 => 0x382c14090285180e0b05014281360001c160a0a00155e07058280a14603808160a0285180e0b05014c41460382c14050a001a0a07058280a14603890160a0285180007058280a1450002c14050685140e0b052180a1460382c14050a06180007058280a2b50382c1461028519b407058280a146
  | 8, 0, 1 => 0xe0b05014dc1463a01c160a028518000705014281750002c14050a04d40e0b050141a1460001c16050a06140e0b418280a14603838160a0285180e0b05014281760382d540a0285180e0b008280a146
  | 9, 0, 0 => 0x7058280a145
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0007fe3fea403ef9ac0007cd0ff000007fe3fea7ff1fff3fe08329
  | 0, 1 => 0x52381137f81ffe003e00000070056fa03f906b81abe2b7ffbbe01f0006
  | 0, 2 => 0x5fc06fffffffff4bfd44f5b8d5890003fffffe3ffe7e80ffe001f0006
  | 0, 3 => 0xfc003eb80541f4bed5eda407ef0ffc7ffcfffe0ca6b7fabbe51f9507
  | 0, 4 => 0xff07f94e901abc3fc1fff3f5f7ff6adffeefe901f880a01d3a3fff8007
  | 0, 5 => 0xfffbfff7ffe0407e8001be0007ff8523953b7f81ffe2b71fbb201f0006
  | 0, 6 => 0xf80037f81f3435c0d5fe0a0fc09ff07fffeb81fbe003e01adaff0000
  | 0, 7 => 0xfffc19782fe002417f001f5a07dd8adfeaef82fe037fffffffff407ff0
  | 0, 8 => 0xd7000002900a883ff1fff35bfd5df0003e6b007c0ca7e800001f5f03f6
  | 0, 9 => 0xf8004fd01fc800000001ae06a2000f806b56e3577c00e00adae0eaf9
  | 0, 10 => 0xff03ffc147e041f4bed44da406a20d700a807ffe0027ebe0000a5f0226
  | 0, 11 => 0x52f81107fe35ea7e81ffe3fe07ff800c3e407d03fc875c0fd500070006
  | 0, 12 => 0x3eeffd7dffdbfff0001f407f200003e6f8001f003480d441ffffff6
  | 0, 13 => 0xfffc1130001a340a010203ae06af80003ffc8001ffe75c0d5e1fff8320
  | 0, 14 => 0xff075fceb8008a3fc00651fffff20fa00190147c5418a3efbac01f1406
  | 0, 15 => 0xfa03e007f820003fff01be0bf8000d7035540001f000b7f03bf5a0d509
  | 1, 0 => 0xd70357f6b8000000002a000007efed7fbf7f007da35b4befdec0070056
  | 1, 1 => 0xadc40007d01fffd4800441ae07efe00034686b81a8a000001ac0a08009
  | 1, 2 => 0xfffffff8283fffc03ffffe51f95000003e687ffffca7fff0451fff8006
  | 1, 3 => 0xc000002ffa37c03efdfd5bffdd9faf8190147e0407fff02120bffcdf
  | 1, 4 => 0xd7ff57f80000003ff1000051f95dffff80007ffe001be8006410a068d8
  | 1, 5 => 0xfffeac4ff8200275c0d5f1fff8001ff04194fd00000000001be0007ef6
  | 1, 6 => 0xd2f80007ffe001be80fc400007ff60000a83d6ff56275c0fff00006af8
  | 1, 7 => 0xfffc007ffe20003fc0ff51f406a2000faa6b6bfdabf814001b1fe08329
  | 1, 8 => 0x3e687fe20ca4030f9a00bf80000003fff02fc037817f01adae07fff
  | 1, 9 => 0xfa03ffb7d01fc87ebefe405a08109fffc06b56fe0003fff04400007ff0
  | 1, 10 => 0xfbffb56e357675c0d5505001500fa03f94eb81abf817e0001aff7e20
  | 1, 11 => 0xd7fb57c16fe543fff100000bf80defffc083ffffabe35c00451f5fff20
  | 1, 12 => 0xad06ac48001ffffff106535b8d5092807fff807df002b71ab13ae068d0
  | 1, 13 => 0x3e007ffe0cbea00fa01fe08320ff040007f83aca6b7fab13fff8329
  | 1, 14 => 0xfac3ff87ffe5400a3f0001ae06af90003eebfffe0cbfe80ffe1f407ff6
  | 1, 15 => 0x3f907ffe0003fcf065ff407f20fffc1ffd6e35624000fdf00bf80df
  | 2, 0 => 0xadc7eecfffe0ca3ffff9ac0007dd9d703f7f007e001c03ef9a1fe0ff29
  | 2, 1 => 0xff03ffc147e541bebefe4dfe08228d7f81147ffffea7ffffff1ae0eaff
  | 2, 2 => 0x5fbe6f7fffabfc0000012a400226fffc194ffffafe4a3e2a01fff8000
  | 2, 3 => 0xffc7fd48001fffea00fa000000329fa03ffc147e540403ed1a1ae06af8
  | 2, 4 => 0xfa03f900281f362b7fab1ffe08329fffc003007c015bfff000051f9507
  | 2, 5 => 0xfffebd4a91c09dbffeffedfe06af8fffff107ffffbfbebef9ac0bf80df
  | 2, 6 => 0xff04194d6e3f627ff1af53ff8ffa9ff07f907fffa343fff280dffffc00
  | 2, 7 => 0xc3e40007ff35fff1af5200000d000fbe687d000000140d1b1ffffff9
  | 2, 8 => 0xadc6bd4fd01ac83ebefdedfe00328d7fbe6b56e35627ff1fff3fe08329
  | 2, 9 => 0x28fca037fe3f627fffff53fff7ff8fffffff00000407ffffbbfae06bf9
  | 2, 10 => 0xff035fc7ffff34017101b3affeaf828fca83fffffc83ff1ff520001400
  | 2, 11 => 0xd7c3f547f81fc80000000e00000000000a037fffa880a0106535bfd58f
  | 2, 12 => 0x37d61ffc3ffefdfc01f7cd6fffffffd6ff563f5c0d5f00000056
  | 2, 13 => 0xfffffffffffffc35c0d4515b8fdd9ff040007d7dffc3fffffff5bffd89
  | 2, 14 => 0x5ffe6b00000883ff1fff35b8d5dfd703e0014625404001000201f7cdf
  | 2, 15 => 0xd70006c7fe3f343ffffb1201f0000d73b57f7ffff400030f9a1f405720
  | 3, 0 => 0xff03ffc7f81fbe01410653ffffef8ff0757c7f81fca000e000c0a080df
  | 3, 1 => 0xffffeecfd1dfc9bff1fe415b8fddfd7fbf7c6b810aa2b71ab13af87ef8
  | 3, 2 => 0xff041ffff8200000000001ffffc80ffc7e4002fe036000e000c01f7c80
  | 3, 3 => 0x1ffff9e0dffffffdec51ffcd6d7fc0007ffe0363ffffff3ffffcd0
  | 3, 4 => 0x2b7ffa015b8d5d9850206c007df35803f01bffff8056
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff8607261c20393cf989c9e7cc4fff38607e71fe139f4e1f0361833b
  | 0, 1 => 0x1b2c79ffff9fff393ce1803678f7ff8a3f8263a983e393cf989f9fffc7
  | 0, 2 => 0x75c07dfe79ff13003c0074985080000079ffe79ff13934e181c9e7cc4
  | 0, 3 => 0xc001e3a9bf1f114c181c9e7cc4e4d38607fffcfee934a1807159f07
  | 0, 4 => 0xfbaff9fe2298303ffffffff9e7fc4e4d38607051f013717c787ffff0c3
  | 0, 5 => 0xfff3ffe7fffcf0fe28e0760000f3c5b3d7bffe79ff13934e1800000000
  | 0, 6 => 0xe4f38607ff9f3131d4c1f7c75fc3f1b0c79ff3f9f3f01140181cfe70c0
  | 0, 7 => 0x1b0c19df3ffc3ec0c30077c9e7cc4a7de87d8228030393cf989f9e7fc4
  | 0, 8 => 0xe7f38602d96bcffffcfff9c9e70c000006027279cfeff3ce18038a03c0
  | 0, 9 => 0xe4f387df041c00393ce1818ea60c0e4f3860526142000c700f78ebe0fb
  | 0, 10 => 0xe4f3e620c060c0f000c00188a60c0c7537e27fffc3eff3ce181fffffff
  | 0, 11 => 0xffff9fddfe74eeff3fff8fcfa70f8e4c38407c57fc1f938f9083058f07
  | 0, 12 => 0x6027279f3139fce181c147c04000061ff051f013000c001fffffc4
  | 0, 13 => 0xfffffffe22983006030607cfe70f8000001c00003cf31d4c181ffff3c0
  | 0, 14 => 0xdf5f1fd818000e3ffce7f1fffffc4f8a39801c507c13f3cff884141c04
  | 0, 15 => 0xf8a3e020d860003fffe1f60eb80c0c7530607279f3107d707f74105000
  | 1, 0 => 0xc75307de3a983000001e080000c3ce7f3e7e6229830393cf9880020040
  | 1, 1 => 0xe4d38600c003cfc6c306778ea6cfc000000063a983e00000000061803b
  | 1, 2 => 0xe7f3e7e01863cfc0031e7e7159f0400006027ffffffffffe1f1fffffc7
  | 1, 3 => 0xe4d386063af83ef93cf9f9c9e70c0fcf39e07e7fcf0ffffe7f7cfffcff
  | 1, 4 => 0xc75f07d818600ef9f4e1807159f3ffff38607ffff310600060188a60c0
  | 1, 5 => 0xffff8600d8600ef114c181ffff0c3ffff9fdfc51c00000000760000c04
  | 1, 6 => 0xe4f38607fffc30fe28f8080000f040000783f279c3031d4dff80000038
  | 1, 7 => 0xffff87dffefc303930e101f147000a4d286063a983e01d401f03000300
  | 1, 8 => 0x73e9c3e3934e181cfff0c0000079e03a803e01d701800600f3f
  | 1, 9 => 0x18007827c51fc1ff3cff88361833bffff8607279c303fffe7f60000f04
  | 1, 10 => 0xe4f3fe252694303110c1007141f04f8a3f9fe3a983e39fce181cfe7cc4
  | 1, 11 => 0xe7f387c1dd67cffffce1800eb80f8ffff9e1ffffc3e31d4c1f1f15ff04
  | 1, 12 => 0xa4c2840000030f3ff7e7f74985080180c79ff279f3129f3a1778ea60c0
  | 1, 13 => 0x6027fffcfef828f8083618300ffff8606d878cee934a181ffff3c0
  | 1, 14 => 0xe4d38607fffff10e2b20018ea60fb0000783ffffffffe28fe09f147f04
  | 1, 15 => 0x7827e79c3006cb1e7ff15ff071f5c1fdf271c20000018780ea00f8
  | 2, 0 => 0xa4c28407fffcfe3ffff9880000000030061e727fc30f93ce1803618f3f
  | 2, 1 => 0x1b0079e1c567c13e28fe083618038e7f387c7fffc303ffffff98ebe0fb
  | 2, 2 => 0xe7f3e7e7fffc3ec00000763618f3fffff87c7fffcfece283e09ffff3c3
  | 2, 3 => 0xffeffdf80003c13820e000000033bf8a3f9e1c567c1393ce1818ebe0fb
  | 2, 4 => 0xfbaff9ff3f9f3f2930a1000600038ffff8607279c303fffe1f67141f04
  | 2, 5 => 0xffff9fd8d8e0defffcff89ffe70f8ffffe627ffff3f3f3cf989cfff0fb
  | 2, 6 => 0xdf5f1fdf271f212f30a701c9c7c84fbaff827fffc303ffff989ffffcc4
  | 2, 7 => 0xe4e3e42727ff31e9f0a17008a00c0e4f3e620c0000031d4c1f1ffff0f8
  | 2, 8 => 0xa4c29ddec018c03f3cf9883600338e7f3e625e717e13ff7e7f7f75f33b
  | 2, 9 => 0x38ace027e71f213fffff89ffe7ffcffffffe00000c0fffff9898ea63fb
  | 2, 10 => 0xdf531fc7fffc3001d401f18ebe0f820a0e027fffc303f38e1004141c04
  | 2, 11 => 0xe4e3e427ff9ff100000006301830300006027fffc3006030677499d083
  | 2, 12 => 0x783fe79ff13ffcf9f9f9fffc7fffffe2527172137d7c7f6000003b
  | 2, 13 => 0xfff3ffe7fffff130c0c071c9e7cc4fbaf8007e79ff13ffff9f9c9e7cc4
  | 2, 14 => 0xe7ffe6200000cef9fcf9f949850bbe7f3e621c507c100030007c9e7cff
  | 2, 15 => 0xc75307c73e9c303ffff98808a00c0c75f07dfffff31393cf9897105300
  | 3, 0 => 0xe7f3e7e7ff9f3f00c30677ffffcfcdf5f07c7dd1fcf00081808061803b
  | 3, 1 => 0xffff8607c57fc1f9f4e1814985c84e7f3e7e43a102e2f33a707cfe7cfc
  | 3, 2 => 0x1b0c19defaf8303828e001ffffcc4fce3e4203ae03e00030007c9e7cc4
  | 3, 3 => 0x19d8d8e0defffff989f9ffcc4c75f0607fffc3e3ffffff9ffffcc4
  | 3, 4 => 0x393cf9894fa50f8875207c73fff3fc0030077ffff0fb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 422 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 422 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 422 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 422 then wireAt i else 0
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
  | 4 => 60
  | 5 => 1052
  | 6 => 2204
  | 7 => 430
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe0ac08cfcef40aef88857d6f7c2318bf743abf9f41f8f84f37b19bff197e723efc7a45fef500e8cece9a56be9ac4f4ae856ade0e7bc9648e359ead3e2ba0856cd0703bbcc89c0d0cbf2de12cbeb83ddc3926793c25b4383bffc23f1bd07b8a8bcc7b2b7b8ce4b26b6ff47ffb255a840ad28991da759d4a3a5da5a219c3a7dac9b0d7fb99a4c389a955fd5eb8ca238ca891920eb85c2db017e3838f16d6f1fec66cbe3ae63f71f8761a2b28d5b373b54583f122e5829aeb1503827224ba6f8033bbb4a7b379c79a6371712e0370cb96b36850e072d50b8522d0231dc262ab74225d67515195647731437eef70d10d9f9
  | 5, 0 => 0x1003bc311001f6ae0f9099380f6ac4bf0efc975f0e44e3c10e150ee20e10540d0e0257680df19d0a0deb329c0d74b40c0d47efd80d3b8c630d314b4c0cf7a48f0ce839d40c23a6990c19c5850bbe25b00b9ce6460b151dae0af1ee9b0addfa170aba712b0aa7ee770a7b19d20a78a5e60a53b1a80a3f251c09e91a7209d1063809901cb80923f6e10915961809096d0008eed56308ac72090875c2da0856a93d07aedd5107a7493a07a2a65c074a0ac10712c7c906cfb0b906cf3b0606c8027606baf6cd069f77b10659101305ea1a780572ae9d04fc43b904048be2038daf1d0291f4ec027d7f9d0243d8e0023a23f0019b8c05013518ba0076f32d0075dcc0
  | 5, 1 => 0x2069408f2058e84e201ab373201798ff1ff963121f5590651f4edce61ef41d831e49232f1e3f81531e2cc11c1e0a5f821d4918631d2d1e141c9159101c71cf551c0dd80e1bf65e611be9cacb1b03a2cb1afbfd401ab00c1b1a720e0c1a515f591a4b59221a07521019a50bc119893b271922bc5a18fcf02218c8976f187d2c39183b7e6017c851ae177f92f4172f4eda16f1434816b4c83a16858bcb165fe773165945ae160d36df15f88ada15f5db5f15d9ae7115d9269415c66ccc15b193c015361e7414979c6114700ca814653c83137fdc2e1377062513501d1613159bae12cc991c12c930271298599e12958ce212808540124b4ae81187b91710c8231c
  | 5, 2 => 0x2f2604472f2513772eed38f22eec7f062e91116f2e5c9fe42df0cdaf2ddacfa32db83c572d557e132d3393e42cfec02a2ca670a82c8ca88c2c7e66252c54a94b2be1a8622b94b2822b61bc4d2b5bdc002aa9ac312aa4fb9f2a56b46c2a1c96ae2a165b8a292cefad28d739ea28bc1549287b8a4d283b23ce2808652627f0917b27a68432276fcfc82760f578273a28bc26d7c72226c743f1266ccd8626631afb2634fc9c2619c5da25bcf4cd257757ed25315c692471e6292455c05b23b33f4923a0bd8d2397120e2392e1cb2316304e22f4703c22ef994e22924969226feb81226216a0220b733021ebc3e221cebffc21a61fdf2176ef00213eb13d20a9a70e
  | 5, 3 => 0x3eea7a0b3eb300e73e93aff93e7d55563e73e5a63e5cf0ab3e2800103e20e2cc3dcf75e83d63db5e3d25bc9e3d014a6b3c2e994f3c16750c3bdee7753ba8d16c3ba04c273b576e793b4355ed3b1f6be53a6b5dab3a5b7fbe3a3b46bd3a2fbc353a27ec2b3a1d98473a0bc2c339fc27c839e087ec39c7cdae392d421b38c8ea77389753143877e17c3848de533832ffec37e75f9337b8f12a371896cc36a67dc6369df55c369c8701362a5f5635b64144359cf99e3572e355353e0513352b095834e432fe34e4229133963f83333d311a331bceff330e88e731de32a231d13a5e3180c698317acda0312744ec30a93f8c308ecb702fe3915b2f97bcfa2f38649c
  | 5, 4 => 0x4c6412d44c5cf0154c28fc9e4c1ae5394c0b57554c07c07d4bc014ee4b214cd84b0d58544adae0e14aafb27a4a830fe54a4508b54a1488c04a08f8444a05dea049d158354976049c496ca2a1496709794967092f496047fd4931a43748dd25c248b6175e4891dea248901d674824910547cb44ce47c9c9cb472cd07746f7c7b246cc743d46c7b96846aa9c0c467a3a12465417d64617139e45d9766645984b46456aa6b94558234c453babc84539143f440c1f9143e3236343be0a1843b9271e42f903ba4246d91741ffe8be41ec443941eab582413f1c3f40fe226640d028d740b64eaa40ad272b4043f45f3fbc758a3f8af37f3f6bed2a3f57a6cc3eeb80f5
  | 5, 5 => 0x5c073b045bb27f4c5ba682805b1087965b041cce5ad018145a785f3c5a1d4a6f59eb338459ce447659ab469957de63b457be753e57af726357a28864573bf773572276a7570e5142567d0a985673e09d56485ad656453f30563171dd562c7b81555d39515510011754a88dc65464297c545a73e1541c947154070b675372f48853405c4d52f4a82852d7b24d5279c2a35225e82551feb25851dc7048518eded15166713d515d792f515906095119d11f510d76d35104ffc250e84762507c97bd500afb57500ada185003e3844fbc6f6a4fb75a0a4f96cc7e4f86a0994f2f04194ee863a64e8d93fb4de326814cf6d8ee4ceebcb54cad11cd4c921bc44c646229
  | 5, 6 => 0x6894d7e3688aae1f68686b7468632992685879d9682f94406813567f680352b6671b08e666eaf36d668ed60466420b5965fe872665ec530a65b6e81f653e590c6520d7b865028c0a64f9ab6764f58c5864e54ee564b0ba1964a9d79b648c20a2647307d9645f1248643ea6e364365e75642821096384b80c6373c43b634a8f5f6323dc1862c64a3e62c4aabd62c035876292445762877294627e1a6362633e12625c678a61a607966173da1f61524439613a3362612a8710611226aa60df8e6f606c85b36023c86c5f81a4985f501c835f4d962b5e91b9c55e4fa9135e079aeb5de8c1c45de4e4da5dcfe85a5dc8ae9a5dc8062f5db3c2685d93e0fd5ca5eef5
  | 5, 7 => 0x74b2041f74abcf6274728dda7429f510740587b373df976573d7911c73d0d32173cd37a773418867732d4f0772c484287285ccc0724cee5571ae2cfb7174470d70c75b1370c1395b7077ad8d7063a8ee6fef987c6fad33806f83f8526f6f52cf6f1c972f6f032cf86e9861a06e81a9396de79a946daada666d9fa10f6d58bd9d6d4ba3356d1fc2f36d13d7c56ce020e06c93ca6d6c7e17916c6537896c5dea496c1ed9c16bc9508f6b9f052d6b9d43116b6f1a7c6b6a5fa76b42bc0e6b3d2f1f6accadf96ab31bc36a6e9c2e6a59c0de6a1bb5676a11d46469955b1d695620ab6943448269318cf66927584f68c563b768c3edda68ad80c368aa9abd68987fca
  | 5, 8 => 0x828b68038271e4bb826a0361824b0184822b9ce8821ad29081de2d12819ed1158107a05580fac927805e46808037d3bf802a4eb0800c92c97fec20777fd961e87fd082587f9e6ad37f3857097e7d2cf17de11ab67d8fe0037d8cf0547d701fe87d619b767d5e58e07d14e1d67d09ca1c7cd90c527c4141777bde9db27b90c9d77b86ccb67b85379f7b6284d57b276b7a7b258ef67abf11547aa4c7807a6321907a5af3f779aaad77798843a7792c75ca78f4d1c57879dfc87852da71780dce5077e4f11577d058ed77bae78977acfb4877698e34776689c07751e723771c6f4d770affc876f3af6b76b18e8f7659bd93759589fa7508406c74ec35e174daa429
  | 5, 9 => 0x954fc74a953d166c9512b7aa94de24bb943d8d98942ad27893f06bcf93e7750293b2fb53926929eb91e376fd91cec518917d68a390fbde0990f27f9d90712822903fe9508ffd39298fd9a0018f7122d78f5abd2c8f4f16de8ecba9448e85ec308e8150868e27a1058dc8b7d18d7e08278d6613338cc8715e8cc3cc0f8c8dab7b8c8352068c4744278c29ee668bf3afb68beb1d098b5b259f8b485a258b2c22768b2196e98a9c84958a8d187d8a39bf7c8a0f25ce89a9c77d8943eb5d88df1047885d2af9882157de87fa92dd87f021b487be5cb8877ef6eb8751e4c1867291b38613c93185df52858505bbe28471ff2083b1e6948388814f833dbaf5830c542b
  | 5, 10 => 0xa835d8cba7b7800ba790cadfa73bea18a70d146ea6bd78cfa67a8be9a65eddcaa5670ea4a5210a10a4fd0ce9a4bd70cba46822baa40be745a3cd1d46a3ae2370a374c2f8a3338200a31862ada27a10a1a2699051a2649a58a23ec3ada2328642a21aaf90a1a3145ea19955e3a0d4aa979fbd3ef89ef26ec89e87f9809e5717939e486d739e105a449dff46979db229909d681f749d433bad9cf7cce39c53273c9c0327f69bd863bc9b1d3b2a9b1895589ac0b44a9aa84f999a96a6a99a67a3809a39ae6299516adc98fa57c198ef672b98c542f398ac8fca97f7b99097edd37b97a278b89711385496a33eda96a29e9c967a8d46961c5d3095c6ca88956d69c7
  | 5, 11 => 0xb625d094b61cb933b60b6c3eb5c63ca8b5615e86b54d8de5b512a958b4e58fd4b4d30745b4d27e1bb41cdbefb41c40d2b4141a6ab328926fb2b95042b29e5931b24348ebb1e904ddb1b591abb1b0d81fb1a68fc7b15deb61b145cdeeb0aa6afab09c40fdb04eb3c2b003cc7aafff11a5affa785aafe82e5bafc597e5afb1df72af9a3b7aaf5d5bcdaf424680aeff63c3ae7afdd8adfb2fb5acf9a60eacf24c17acec91ccacea080cacb72371ac7c5f43ac70ca53ac334dedabf649b5abe79f95abe51737abc6de97ab9e78b9ab7ada60aab66f70aaa492c5aa9b8780aa85cc87aa600aefaa3fc014a99d862aa934affca90e368da8ea7444a8ab3acea859e0b9
  | 5, 12 => 0xc54f354fc4c71920c4a637c1c49cdf90c49923aec46e36d5c45f5642c44dc18bc444ff07c3cc6816c329a754c2bd75bbc2bc20e2c29077a3c257ac4ec2352a2cc20ac5b3c1ee1e37c1e6711bc18ecf8ec12337d3c122afb3c0cc2ce6c0cc191ec0a7c65cc07b9e0cc07b09fbc0734fb0bff71be8bfb3eb51bf9fe1adbf87a23fbf5f5862be6d4e83be207342bd63aa25bd1f7124bd067cadbcb4dec8bca4ea84bc65f7cabc2688a5bb6aa95fbb4e8ee9ba1bfcb7b980e7dfb95abca0b92c785db9276829b9076846b8ec666eb8e1cb49b8a1a11bb89bcfc5b855a192b825f54eb80de697b7b0032db79561c3b7453f1eb73d38b1b7323898b6a5cce5b69b6b44
  | 5, 13 => 0xd46cdd83d4097c24d3274b4fd30c442bd2ccd727d26f22ffd24773ead223a989d21456d5d2113e3bd1d24ef3d1cbf8add1431f58d121f225d08ca72bd02c265ccf900f8dcf80e868cf62785ccec1e1d5cead0a7bce9cdcbece7419dece740dface46f87ecdc4cc2ecd5bf44ccc33711ecc249281cc2490b0cbcf895ecbb8280dcba8c622cba5f8aacb17515ecade7030cadae37ecaa5aecfca9e9b15ca9685e1ca4c7898ca474afaca142afdc9f50c07c9b886e3c9b8690dc994d2b2c919e95bc90d48efc9090f61c89cc7a8c86dfc8bc830b3ffc77c20afc765a71dc70c0348c6b02c45c6aae5cfc68ec7a3c64a273fc610749ac60ed086c5c4c33dc59f0ba7
  | 5, 14 => 0xe5c2026ee5b10b69e5a86e6ce5118998e50f6c6ce470f7b2e44287ece43552a9e3766257e2f417ede261e47fe215d529e17f7e38e14790c3e12349bce0ed3e26e0985d5fe06b88bae0363e89dfc2dbabdf5fe1b0df076eebdebc6972de8a2cecde7eb123ddfd62dfddddc188ddd2db93ddaf8f04dd4d27fddcd715fddb8a0f7cdb60138bdb3bf1f7db1c7a3edace1b73da504fc1da1614cbd9c429e9d9c1ab7dd9b54f97d9afce4ed99cca2bd982cc04d98186fad975ad84d9127498d8f06ce7d8d053bcd8b46665d87e5f8ed848c9f9d83bd752d8064dc1d7eb1892d77971cad6d524d2d6b7a1b9d6916c51d6903f0cd6763f39d5d3ccb7d5b10dcbd4fdf818
  | 5, 15 => 0xf7cc6e57f76da53cf75d016bf6cac981f6c5db3ff64d6be1f61f4e8df5ee552ff5b78540f58ec962f5848edcf5247a5cf47c9a06f45cf358f453e95cf4526745f3da85faf30e2c05f2ec2a8cf2e6fb38f2290767f22271b6f1defa1ef1d35688f1aa13bdf1488858f13a5bb6f124941df0523bc6ef9ccd54ef8692fcef54a4b0ef47bdf0eefb0bf2eeeade6ceed80f78eeac70a8eea9a09ceea21733ee9864acee7e32e6ed87bdcbec9a8c8cec6ececeec0735e8ec01658ceb66e86beb522acdeae5cdadea1a61d8e9de53f9e9c8c377e9133157e902b99ee8bd0804e8874ecde8801c6be86892c0e817ac5be7cc90ede7b08ef1e75cea0ee64f485ce64199ab
  | 5, 16 => 0xff8010f7ff3065b5fefdcd7afed98dd8fed4d303fec85b5afe73166afe6451bcfe1d95dafdfa847ffdc4152afdbc2385fd773b98fcef40aefcc33ed5fc8a108efc16a88efbc86c84fb527edcfb4fa341fa7c18d7fa167ebdf9ac2fb7f99be48ff974826ff943744ef86a60c5f7f0b243
  | 6, 0 => 0x73f3ae207361ec006e64d7c06e1bf7806c7cf5b06c32a4b06a6168f06922bef067a07640650d0a0064b0def0641460f05ebaddc05c2e5b805ae6512058fe465058d4978058847cc0574b3cc057104a105616d1d055f0b9805427a1e053fdb7b05361b0c0514ee4f0514dc93050397dc04559a08044b1edc04407216043f57a203de83de03b954cd03929178038afbb30352024a0301517902ec552c02e92d5f02ccca4002899bcd028140a0025a0a1d01adf38301a36c1901487c40012b00940101d65e00ee007300edfc5c00e448e400d0f134008d2738007f7864007e1eec0072984b007238fe0062d542005b38a9005880d6003f8b4f00345dfa002e38d0
  | 6, 1 => 0xf190ee30f0f9d450e99663f0e92267d0e8c6c060e88dd680e7023560e28fd9a0e1839b60dee37fb0d955a9e0d8a78630d2db78a0d15dc7d0d11beba0cf7c5c80ccaab9c0cb8ef060c678d7c0c2e373e0c1d021b0c0820c50bf0396e0bdc0e820bdbf0100bca58cb0bc014940bbfd82e0b9b29220b7550170b69e3d20b5a0ac20b52e0810b432dcd0b2b2d270b0c4c850aec0c210ade5d4d0aba589b0aa1e3370a6f6a620a53b1a809dfeacd09ca2f7909c790d609c6999509b64d6d098d5987098c9c0109819f9d097b22780975abfc0968ea90092d169308fca0ad08eed563088e27220880b36108480d060815841d08054bf807c4380207baffa207a4266d
  | 6, 2 => 0x1747ef93173d961e173a6d611727b2411720d1bf171b592b1700d79216b4c83a1673e0431603506515f5db5f15e5e4df15a524e415810085158000e8156609b41534a55a151d482814fb590614ef6d5d14de6d0414bc681a14abc54614960e58143f18e614356161140214ae13f002c213bdfd7813aa43b2137fdc2e1377275b136930db130e81c81304ecec12e1a01512a2c9fe128aee90126bcac91255020712483c3f123608d9121f9d261210df1811f929ee11e36bbf11c1fc6411958b27117b9b0a115fceec115be935115886ef1140a461112d08c51100b5f310c8384510bd2a4e0ffd50880feba7040fb99ff60fb15de10f92ec070f73c17c0f2a314a
  | 6, 3 => 0x1f7033c91f6d56951f3a673e1eeef0571ee9c97b1ee02dd91eb3ccb41e78d96c1e1cfc8a1de38f9f1db20a241da25f031d8fa3e31d6753d01d26159b1d244a2a1d21e23a1cd7ff681cd0dba81c4b59d71c31589f1c2c9dca1c139a9b1c1099501c0fb4e41bf470101bf181331bd883b61bc222bc1bb76bd81b24eacc1b1c3c631b0c39401afb959e1ae6a9b31aaedeff1a9f58811a74ad3d1a6fe39d1a6a4a2b1a6000df1a58787e1a2ad3771a0df80019fda62c197f6a84196f1ee6196b3a75195f0a50195a4f7b19592c14194269d7192499d2191e402318c750c7187d2c39186a4990184a1d881845b2d31829c0f0180f97731805514017da7452178ca3f4
  | 6, 4 => 0x26ed43f426ed09f426e19bf926c9fd0f26990491267dd77926631afb25cf3be725bcf4cd25af899925abdd0225932b76258211e3257757ed255da87e251e7d0d249a1512246a2ab124424416242889652404f16923f7e92423edfdc723e9c98723e4002023bae03a23a3c6f4237b1c762337cdc02301f35422f97e8222bc7a4a22b7863222b1fda8228bf9692264a94e22643629224a02d2222a145e2202185b2200435b21f6eb2a21f5701421ef4e9121de4b0821c873e221c3601121ba231321b8d82e2191263f21074a2320fd7d6e20ec007520b4bcad20ada2c3209b4ff62091f6302038078e200b068d1fd968bd1fcf4c921f98cae31f903c181f8c9b4b
  | 6, 5 => 0x2ca0dbd52c8ca88c2c88de272c88d5ba2c66de412c5399fb2c304d382c06f89e2bf6e8582bd5ac642bbb15d22ba742a72b85c7ea2b4deab82b1958c62b13ed9b2adf57cb2ad6e9632ad312412ac37c4c2ac1145c2ab5ffe62a7baee52a7a4e582a2e7fb32a045dd72a044a0f29f23c1429ea8bf929e43aaa29bf584329bd076e29b396e8299a482c298e8cde297804d02969449b291d929429115bab28c37e7828bd821a28bc154928b930c128a676de28a149cd28725cfc2857403328436f922802d1d12800c1ad2800360327ff330127f0917b27ee460627d9e6fe279f0646276b1910274709eb2744da21274217082739cf1e2729ad092723449527023917
  | 6, 6 => 0x3507ba4f3500c66734d0ccde34a85e03348c76163443f9a43434db8e3411ad5333b54008338ab390335055a1334da62633214405331e190f331424d132acd744329b188932510655323d745e321f1ebd321321f33205e4bd31de32a231d28e0831c77a733160a0e131568d0c3145bafd314573c93130f11e311dcebd30e710b830d6ffe230cca74930b5a7a7308ecb70306555bd3050d727301552d130147b632ffc32442fcefa352fc6f8942f64f1df2f5f66f32f52ea0f2f3058612f2604472ece6e812ecb472b2eaf2b872e9caf902e7bfdbf2e68b34f2e02abdd2db83c572db5bf032d9fe1752d995c932d55b0c42cdeb0ac2cd3ec302ca93bc32ca2685e
  | 6, 7 => 0x3b388eb53b099a9e3b034c3f3adc66a73ac6721f3aad94143a547f923a1d98473a1ad8d539e4241039b8682739a8bd6d393df59a392dbd1e390e61663904469838f6a34138d108ad38ba1f2538a8db4a389a511b37f66e1737e1f7e837b58dac37ac6f7f37929e3737916e36377e315b3752c90a3743a63f3740918037397a4e372683663710fa3336febbfb36ea1f8436dcd79e36d17dee36c63be936bc1c9236b25e0b369f5b4f366c80323654b14c3645a90036407bef362a5f56362219d2361ddf9f3602926e35f7e10935a2d593359ff3cf359b38fa3593237a3585e625358321713581cf543579192035745e4b352923003527df7d351ed3953511a857
  | 6, 8 => 0x430718c442fc5ada42fc45d242f49d6e42da53d0428fccee4277320a425cc50f424fa5db424539e5420b5468420694b941ee703441ed6f8f41b6074f41a5dcac418cae3440dfe44840cf1e2140594fc74000f4103fe1de3d3fca6ab53f84ea353f687b893f4a0a253f1d0f343eeadb903ed68a613e8750fd3e6f38e83e6bd96b3e6478e33e26948b3e084d953e0648b63deb38883de21dbd3dd50fb43d6e2c573d5b82443d3a40dc3d2120be3d18dc803d09fca93cef0daf3caf80493c971ff33c77e61a3c7474d23c6da0a33c5b1d4e3c39cde43c21e6a93c16750c3c07e5713c032a9c3bfd31913bf267513ba6b5dd3b98af8e3b76e4a33b6818073b576e79
  | 6, 9 => 0x4b38b29b4b0a01de4aeed4c64aedfda24ac88bec4a9c29114a6f9d344a448f5a49f61f1b49c118cb49bc95e449ad0c0e4995e515498a56104970cc8e491a7cca491062da48f62b1e48cde506488ffef44855281f483aae254832244b47fd92ed47e1973347c66a1b479603774793ef18475d872946ccef4046c947df46b0fd4046afff2546a41d89468e4a1446824c8346671f6b4643edb14617139e460f770545d2da7a45cfb2b645c9a95745c89cff4590cb5a45812a0a457236f4456ba73d4558234c44f15e3244c51b0f44a7baca448c8db2445ed801441f0b154419c0b143aa6ef04391b9cc438880b24380ce22437622bc4354a442434e45bc432df373
  | 6, 10 => 0x532432f8531e138c52f4c46552a406d7529ced27526bdfba524da55a5232f5255202ca4351e55f6051e29375519e13445188f9895142afcd51356abd51307d8e5113558c50ec74e050d3c35450c82f3e50ae33c75097bce75084d2bb5079188e504e37ed502781e85014fdb04ff25d8b4fe91c144fb96c5c4f7eb5964f64fde54f4f2be34f45f8dd4f03fa2e4ee53b074eb610b04e3499d14e120b6b4de326814dcf8acf4dccdb544dae70c04d96d09a4d868cf94d81105f4d7352b24d3139814cf6d8ee4cef03354cbc41564c9a35324c9566a74c8021ed4c7768a74c4079e34c067c424bfc22cd4be64e944bd2f1294bc014ee4ba6bac14b8ab2a84b80938a
  | 6, 11 => 0x59869b5559826a4e597a627359731f025916ad9958e90e9258e1c91e58d4a76858c5430658c372a458ac8a76588dadaf585f28cf582e6fb858272b3457fad7e157efe34557c2dc7b57b66df357a8c74d57a8497457a065a5578c603c578aea255784aef057733f9357708a57576e7648574ce5fd572c905a57063b515704eff756f48d2756ea267d56da3b5856d3635a569c98f0566d068756608fa0565a867056430671562f31165619e38e55bdcd8d55bb59ff55a2a0755580c95555659c3d5528f859550dcb4154fcb94b54dfc56454cfb60b54a1ebf0549f0ed95474e47a53f5799353e31fd353d1407f5383788853767504535a8c1f5355dc6e53320c15
  | 6, 12 => 0x5f9de47a5f8491825f7a2cb35f4edb585f337e2a5f32001a5f2e9af45f207ad45f0499395ee61a845ecbf8cd5ec168625eb1f9355e850c2e5e542dac5e3ea3965e1545ca5e0f66e05e09a81d5df55e6a5dee83095dcfe85a5dab79635daa2d795d854b205d763a135d73e6ea5d3756e95cee5e055cd0b5f55cae4a125c7e8a445c5e14625c54592b5c32f7ab5c2d93a65c14feef5c12668e5c105ab65c0f54615c0581cd5bf3f2be5be879b25be4493d5b9368795b88e5c65b883f5c5b78ad935b5b18b55b4355845b3f2d405b38b71b5aff5cf45ae93ae45ae23bcb5a95b0635a8c2bac5a80eebb5a57825f5a2e3caf5a1d4a6f59b7c5dd59a5a379598e4c1a
  | 6, 13 => 0x675da96767542b2d674c6b7c6732b57067243b1367219c70671e555b6718a584670f649166f6b30566e558d166c6e94c66c4266566c37efb669d1fcd669790da665eae7b664ca8b266415376662cdfd165fe5af165d819fa657ecc5b65231956651ee914650a93d9649f674464792bf76467c4b1643bcb12641f28df641b4c9463ffc1c263f7f19063ee031b638a0c1f634917dd632b3114630cc18962fe4fc862d82a1362915d786277460362630fda61ff62d061f48d4d61e393d961d226a76174691e6173da80615f549861334902611226aa60fb7dd960df8e6f60d17c1e60cfa8bd60c03ea460913a9b6070ebc7604338f96033e78f6026d5da6024ee79
  | 6, 14 => 0x6f7a4f676f577bd06f45be176f130c416eef96c16ed965846ebbc7d96e9b07516e4ce8046dfabc486db822146d676eba6d2b11b26cf46a376cee0d7a6cd9f4b06c854ca66c84a0df6c635f956c5cf4086c512b576bf371d96bf35fce6be55ec26be2e9026bca2ef06b8547cd6b7cfc346b6f1a7c6b6a5fa76b5de7fe6b4bdbc06b4aab856b4843956b2d61ab6af01f846ac63d136ac294876ab66f166a6fe8176a51b0296a37bd9e6a1d3b966a11d46469c7776269988ae4698be1a86951cd9569361a1c6917dfb568e8a24b68c36672687e913568759f9c687437c06833f4b168008c4b67d2b18067d0f26367cd6ed167cc095a67bbcfd867b0dc426768cb32
  | 6, 15 => 0x76c17a0076b337ae76b0c82a7689d4157654268e76244b0c7620d9db7617ad4975e6061675e12d5a75b07650759fbe6d75975c05758a8c76755c30017551f6767540f24675347fec752a9aed7523b3c674e6ade174e3e54574661b6e744b4ee27436c2fc7400abab73df976573b2c29c73a8733e739ad7cb7393cc027384dd6a73774c1c735d5bff733a260d732e8fd472ff181372efe93972cd03d672cb5137725f8b5d722cd1ce72055ae071f6c46271f5857771f52df671e4edd671e1419571d778d371ccea3670ee5222709a48e4705edff67056296e705243b77036fee37026a4b670233bc16ffab5876fc5d6636fc495596fc260496f93bac36f7a9f01
  | 6, 16 => 0x7e19b3317e07ade57e050aab7df55b907df175d97de5796a7ddb7ec47dd631057dce9c877dba646d7dba2d867db8a3807d6999657d62a7a17d5aa4df7d32e3687cf5af417ce858337cdbc24d7c85fe657c24e59b7c23c68c7bd4b1e57bbfbdee7bb984cd7b86ccb67b67ecf27b506fd77b0c15be7adafec67abdbfc77a9d1ebb7a8729ae7a68e2b57a58b2667a4ed0b27a4ae9927a2360f27a134c4a7a0c33987a0b477f79ae7bca79ab692179a3825f796f9388796388b2794e7baa78e5bc3778a1a6fc785ab0c47855a13877fae6e477d9f84377c0b9cb77bdab4977bae789777d5935774dd6b3773c0d5577398d44773843f97737bd06772912e6770e328a
  | 6, 17 => 0x855cdd6b852d914d852a7c4784df39cb84db3f7784c5bcaa84b477f384a180ef84319e2983cca27183c2805583b5349183a1d5e7839484ba8388a33583838a138383750b837afb38834534f082ed9a3b82d8bea982cc691e828b680382867ae5825fa036824b01848249247e823124e482168d298204658181f84dd6819f81f9819b3ded818a2f988180a3e8817b0ff2816493d98151f4be8143d521812df40481205ee98107a055810420e381003caf80fac92780ebca9680e1e2e0808f1b5b8072afbf80538a1c80183b37800c92c9800c196e8000f3647ffebd7f7ffda4a57fec20777f87283f7f3856a27ed5eef27ecb957d7e5789087e388f657e35b85d
  | 6, 18 => 0x8c9eb9a98c6645748c433b9f8c3b9f068c1f46998c16bb3f8c14c4578c11e1e18c1199e38c05080f8beb1d098bead2528be4cc038b84ab8c8b5389068b2d67068b2cae578b2b1afd8ad2158a8ad0cf538ab6b6768a97401f8a37eba78a2872cb8a2530878a0aa9428a09c7898a0875618a05310a8a01a16c89f7fbc789d5b24d89bd03a789b67c09899a1651893cd5f88934d3db892a7a668926020a8916b7d088ee6c8788e17f9c88d8057888c88be488870dd7886df93588256d5b87fe801e87f06ab187d8f18987a90de187659d58875dfccd8752edfc8728a108870a39e187095b3786e3004086b8da3f86783ba386257356861d8a128602c54d85dd8c00
  | 6, 19 => 0x93b2fb5393a9feab93451e319341f60a93412b549309631e92a390a8928514f2927d8a1892618d5292179e879209cee691f7cd3591dca01d91d58a0691cbeb6091b409b1916febaf916c85bd915af28d91356300910f4ba290eb91b890e8126590e1059890d7c11790cdf0b490b72c4d909dd7ea90798cc4907824a990409b95903fe950903fdc749001bed48f8672588f6d2d8d8f6c6a408f3f80fb8f3a700f8f2086628ed5ab748ec841908ebfa1028eb098a68ea3d6e38e97a4ff8e8afcb88e89fa008e8150868e26b2e38e25bdcb8e09bda98e083f988db76d598d9cd6c78d73380f8d43708f8d3d9cf58d2024298cf5ae908cdc54a18cca56bc8cc24d61
  | 6, 20 => 0x9b820baa9b784f9e9b5418ef9af38c139ad885129ac4db569abbc7df9aa9ae3e9a8045109a75f02f99d1f1b499d0481499c9208899b11403999343489989772399630dda99454893993dc5af992db4d99901af0398ff27d998fa57c198cbe07998c5d9dc98aced7a98a9a45698a08e68984eeb60983672419813d6c79807e4159750f7ba97348d9e9711ee6c96fd04d49687c8b89682087b966bc4d596644a7196610f809653a0bb9649238c963d6fc2962b1447960f470396093e8495f0f0f495ee77e795c6ffa7958f6af295849b0295482ab1953095cc94fd2eef94dd9d5394d83cf594d2f809949ee1f0942e04ef94246b8d94176dc593de3af993b60d1d
  | 6, 21 => 0xa4161404a3f32bbba3e855aea3ca6e9fa3ae2370a3a686d7a37fac28a37f62bba36816dea3338200a3332d5aa3156597a2f61766a2db35a4a29f797da289c070a27728a4a2209275a19aaeeda16c3686a13deaa7a139b385a11f9084a11cf321a0ebc566a0cd8fffa0ca6832a08308b6a06bd7d8a02712c29fcd9ae59faef6e69f2ed16b9f0c3b679ebee3af9eb22c079ea3d7ca9e9917779e4d304f9e3d1fe29e112c7e9e105a449e0de6089e0835379dfb7ec59dda6eeb9dc57b0a9db8fb839dae26819d86dd349d758d3e9d52e1579d3b71db9d35794b9d27d37d9ccc3c139cc5f8c49c1f9c239c1938909c06557a9be1daf39bcdf1409bc5e5059b91c43e
  | 6, 22 => 0xaa8b451baa848fd7aa2c7fceaa0e7879aa005c60a9e52f48a9d5dcb6a99f0eeea983bb5fa965115aa9495659a8f9c56ba8db2695a8cec452a8b7734da880f475a87cb2c6a871fab0a8640d78a848e060a835d8cba82e3c32a8164581a7fccd0ea7fb1869a7eccc30a7e86e84a7db9f2ca7be4e76a7b173aba7ab6a4ca7a8cba9a7402bfda7391c4fa6f535a7a6b44ec7a6b296d1a6a73267a693ac6fa66a42b7a63885dea6280709a6257e60a5e0a217a5a745dfa554816fa542ba15a5422e54a541ae18a51deef4a5010919a4fcdd8ea4e60e66a4e1025da4d65e63a4c4559aa4c2fa4ba4b97d01a49e4fe9a4977c21a4898682a4718de3a44d6ddca426fada
  | 6, 23 => 0xb2bbf311b2a397e8b26ea0dab24c36f0b248a6f9b22053b9b1e05bb8b1cfcb33b179a67bb169a0c1b164e5ecb1318e40b0f29158b0a0a335b04eb3c2b03e10b0b026d810b0165ac6af7b45eeaf7a2840af76c5faaf5002a5af42f712af268fdfaf21df34aee67750aed83f36aed0c42aae966fb7ae962dd4ae73dcb9ae6f350bae223ad8ae1b8f93ae09cb05adfa54b0adf71576adda56f9ad9adac9ad9546d3ad59f3b7ad54fc4facd8c130aca04516ac8e6261ac808994ac635487ac544190ac515e29ac2eb177ac1fbb3aac1e24faabead847abe79f95aba7d316aba76759ab8006afab786a16ab518f67ab15f22dab087c5aaaf71750aacabcc1aa9d1543
  | 6, 24 => 0xbb15efcbbb06b538bafce6b9baf63e73bace8f4ebab2167bbaaeec22ba5db8c6ba4c0f55ba05fa9ab9d5aae3b9c6c625b9a35d8fb9942c85b9902437b98a0a69b9844959b942854cb932b118b8e1de6fb8dcd071b8b5244fb859688eb855fa5fb855a192b853fe54b843a17cb7e63746b79f8e82b79df201b7965c42b792fcc1b784616ab775a8d0b751b9acb74a6235b7453f1eb6fe90b7b6d03a33b6615409b656a56fb626eda6b61dc206b5c63ca8b5b83f51b53f10cab5234b8ab5029f87b4e52d70b49d7906b47aa019b4218f70b40974d9b3fe7b55b3f313cdb3e48b38b3d2fd2bb37fd439b376f6f8b31a357bb3172bb2b2fcac0fb2f51681b2c963bb
  | 6, 25 => 0xc1c05db1c1a056b9c19ed1e3c16fcc02c16da085c160c1dec0dab955c0ceeb71c07b9e0cc066cd23c0492408c02b3da5c00b4f31c004a3c2bfeb6912bfc7d6a0bfbf85dbbfaf58febf9efc0abf8389a6bf67b4dfbf677cd8bf5b08d1bf19b31fbedeb841becbe1cebe943efcbe6e3ba0be6601eebe6381e4be5d603ebe3e5ee6be35f7eebe2defa8be2b87b8bde62241bdcaf761bdc60a32bdb0e0cfbd9acee9bd92a4d2bd91fd8ebd880497bd7dd406bd1a7810bd05f545bce2782cbcc168acbcbc36e3bcaa8a54bca066bcbc7bcf07bc5ea4d3bc556bc9bc286865bc15134cbc09ac58bbe90ea9bbb42cbebba4dbd8bba0383abb9986d2bb69a65dbb42aa06
  | 6, 26 => 0xc93f6a5cc93e3c83c8fac82cc8f05981c8e1bb57c8df5367c89cc7a8c8952b0fc86e5060c849636fc83a2353c8362231c8303d1ac824bfbec791691ac777065dc762af4ec733d069c7201a01c6d09d64c69f74bbc68b9890c66c502cc640d33dc63a11c1c61d720cc6174aa0c60d5eadc5d27ceac5626eb0c55acfaac555a841c53d8c08c53bb67fc53ba72cc514daf2c4ffdb04c4c485b8c49b647ac4856fe9c4751480c444ff07c43bfc08c4152159c3da31d1c3d08adcc3cd08a0c3b84d42c3a8371ac38d12cec336d95dc3322594c32f70f4c320f7ddc31f4212c31a444ac2ee6deac2a7d97cc252acbcc245eb66c2125477c20ac5b3c1fab0e7c1d923f7
  | 6, 27 => 0xd090269dd08351f3d01eaf31cfc706f5cfa8b546cf99e309cf8ec9accf7af00acf785167cf6574a7cf4d643bcf1d8d99cf122bf1cf0cd2a7cf0bbccecefd1cb1cef53eedcec1e1d5ceb30203ceade21ccea30211ce99db76ce4dd652ce4d370dce49f4c9ce46f87ece291258ce212a13cdc57779cdc2df21cdbdb488cdb2225bcd910a7dcd8a7836cd7ea5d3cd6708c2cd49a348cd38f147cd0c5e05cce4d2c8ccaa9423cc7dea63cc261967cc25c419cbdc6ef8cbd8d633cbb75011cba44893cb8ebe6bcb7405b3cb56f506cb4b8429cb36eb97caa5aecfcaa52767caa3edaaca61715eca23bc2dca1b0129c9d51793c9b7f5e3c987905fc96d1838c9664299
  | 6, 28 => 0xd7a900cdd7a0dbc0d75bfec9d714e24cd70ef7f1d70574bbd6c891d9d6a12717d673b3b7d63fc7d1d628af5ad6287913d6032d7cd602ceb7d5c7386bd5c332bbd5bd9ec5d5a722acd5710815d557b959d52d886ad52a6487d522c7eed5199fced4fbed3fd4da759dd4af6e71d49618efd48c2794d4848afbd463e80bd45db04cd44058ddd439ec08d40006c2d3e9b7d1d3d51b88d391f1cfd37cf448d37ae575d35c75f0d31faeb6d2f2e1a7d2e23556d2afc0fad2aab521d29fc851d2895652d24f51aad24569e3d21458ffd1fd94a8d1e35a86d1b99176d192e7add1577f64d13f8310d118c392d104c6bfd1001459d0e152ecd0d89fb3d0a9a415d0a61bdc
  | 6, 29 => 0xdef4de06dee43b32de9ee2e2de971f2bde7a7a7ade5a4849de3a8a9ade348b6fde1cd909ddde831bddccbb59ddb8521add8f6551dd76b661dd5822a9dd5423e4dd53887add083beedcf65f7bdcf4c96cdcdb3feadccb243fdcbcbfbbdc8d77f3dc5b3683dc18e1b9dbed0874dbdb78dedbb410f6dba82c2bdba12a6cdb97fcc7db8c6b62db8ab990db79ec3edb657eb1db61b97fdb51547ddb00ae31daec7c9dda8bdfaeda5ee398d9f8bd70d9f4505dd9d45671d9b54f97d980c323d979ea61d975ad84d956cdc0d9568233d91337d5d8e40fc2d8cf1f50d8cdd173d8c3a632d8bda17ad8b46665d8a89942d897a095d865d07ed8537c37d7eb5047d7cf6d80
  | 6, 30 => 0xe6135f1ee60e7a33e608eb82e5e6c969e5c2026ee57b9c4ce563fa1de51a4feae50f6c6ce4c48b40e4ae2a13e49d433de4941a3ee478ed26e46f84e7e44287ece41a4f2ae412e5d9e40ae089e3dab033e3be9f8ae39f6915e36264dde35cd0e7e34654cee326a8b6e31c97bbe30d902ee30a93e1e307b065e2cf7141e2ae058ce2872adde270c22be26fdb22e25dc2ede25ccc7ce2354b11e20c0fa5e1f189e4e1dfbda2e1744daae14790c3e1374eb0e0fd8ccde0fba812e0eb83bbe0e5a18de0dc44c2e0cc43bce0cc0659e0bec6dee0a6e0ede06e05bbe0665fc5e053340ae03dffe2e030e0aee020d30ae01420bddfc71524dfaf7715df6a6bcbdef52604
  | 6, 31 => 0xee305f10ee109c96ee075b1fee03d179edf0947dedd570abedd4f3aaedcc05f6ed805482ed7f438fed7b7ca4ed5f89aded41b6aced385e7bed08d471ed06dab9ecf9848eecc9bbcdec945826ec923ae6ec8c964dec8120f5ec530074ec224d2aec19ac9cec16c0f4ebf3463eeba23452eb9f4f6aeb878de8eb654b3deb60b339eb54a055eada8061ea6be610ea4fba2aea227cf8ea0f2f2ee9c729d5e9a8a9b5e97bd03ce9475e4de93ed79de919ed6ee915f72ee8f0168be8ec42a0e8eb3cb1e8d00f99e86a94b3e866eccae80d19f0e7f26c21e7e5fc7be7aeed57e79795afe7827e65e76fe7a2e74d932fe712abafe6ec9d79e669969de6506356e617b25c
  | 6, 32 => 0xf503d698f4fbf238f4f10f1ff4eedce1f4ab0cc4f4808b16f461457cf45f60c0f44f7aa9f3f81f52f3d4b586f3adac55f39f0860f383db48f37132a9f354282df34f8eabf32f618bf322a839f31ace6ef30eb42cf2f1a6adf2b6ecd6f29851f1f27d862af27d00e0f27c1c4ef237a8edf21f57dcf20b0134f2042ac4f2015edef1ef7f8af1ebed43f1dc9d60f1c8b647f195702af1766fedf14fb42af13bc6f2f125b9e0f0f26d41f0b9db06f09bb9d0f058d161f056f3ddf03bc6c5f02ff543f02704c5f00f0d44f00ac383eff5e833efd795b2efc76035ef6235bcef384384ef2f95a0eef24800eebd7ed6eea96a11ee9fcee0ee9be4f6ee519915ee30a70e
  | 6, 33 => 0xfc3689bbfc2a3ab4fc1e2dfffbcfd930fbbca1fffb6b3818fb632170fb37e22dfb0f75cefb0c9d10fb054e4afaa8dae4faa79ad1fa8eae6ffa8c0fccfa5035fbfa4cf9fdfa40e678fa30de8bfa1933f9f9f08f34f9c9b485f9bb2aa9f9a97421f99d597df997532df98af614f95958b3f95670f4f93e1e1ff923c680f906e46df8c3769ef8b75146f8ae2489f884ffcff87fd4adf870e739f826bdbbf80b90a3f7f0b243f7e915aaf7c23afbf7c1af1af79a094ef7995959f7974364f775bc2df76f6da3f7665bf7f72fb610f715e99bf6e88342f6b620eaf64d9423f63e28f5f61f4e8df5f77337f5d95b89f5d8007bf5bb8eaef5aa9f47f5621f57f511d420
  | 6, 34 => 0xffdff38dffbb9eb3ffaf8485ff94526bff7a83e6ff34a24cfee6da55fed83ef1fecbfa09fec4ec02fe9c51d6fe6451bcfe617804fe52269afe51074cfdcf2765fdb91711fda9f5a5fda2d08dfda1a749fd9febcffd7b0c6ffd3fc563fd02b115fcd9e891fccec7c2fc8fb34dfc8a108e
  | 7, 0 => 0x29115bab282fd15627ff330127f7ce2326e19bf92616333a241a322623941d5b22bc7a4a21bbc378212ac2e4208b2880204879841facb8561f1124c81ec7ac1f1d13697a1bb76bd819ba1ec419756bba18e4d82f18c9ab1717fdb4a7175bcd9e1720d1bf16cbddfb160fcc4615f49f2e15aafbc6158fceae14f99a1c14de6d0414b23fdf12a80b88117b9b0a115886ef1157e94c112d08c50ffda3820f4215a10dff79080d2f80320bf0396e0ba2fd1609e86dfb09bd6021075a67fa073f3ae206fa6a96069c1e6a0628cfec060909e405eddccc058fe465058847cc05427a1e04e478040447b54c03eda5ec039291780349ac300345a239030151790144182d
  | 7, 1 => 0x4e9c2b0e4e7a1c6b4d81105f4cbc41564c178a704b8ab2a84b8a6aaa4a08bc2349b9123c4970cc8e49692ff54942554648f8b06447fb747d47971c9c466b12c6456c5a9345512d7b443e8d7143aa6ef042be05b742b403ca41f1931e41596a6a40f974af40c3c81340a89afb407063f93f144ed93e8882fa3d6e2c573d3837b33cb8f94d3c4a71d63b576e793b388eb53afeaca038551ee1380f40673752c90a37397a4e36b08dcd369b90633602a4dc35d42d943587aec633e95c013321440532d8cb4c315a125c312d15c83111e8b030dc03ee3059e93d2ffa94c52f9f757d2f3d66202db05b7e2d7d106b2d2846762c66de412ac37c4c2ac1145c29af788e
  | 7, 2 => 0x7234d19e71ef27c971d89de471bd70cc71992480704f9b9e7047c66a6eef96c16e9aaffb6d6cc8776d13ab906d0c0ef76ce534486ce0611a6ccdcd166bca2ef06b2fc32c6a6fe8176917dfb568f4ceb268cf3d3667cd6ed167243b1367219c70643bcb12638da07f638866ec626ee82d62674b946199633c60e5074d60d0de43604660c6604338f95ee478fb5e850c2e5e2afcce5cee5e055cd99eb85c83587a5af420615ad8f3495a6022245929e4ca58da824558bf552d58bbd60b58310c3856115ce055d9e0475580c95555659c3d5406ddd253e95e6253e31fd3539d73c7530390905224739151d3815550cb257850ae33c74ff25d8b4fd121974f66dc0f
  | 7, 3 => 0x9587ce59953c038294891ce49480ddad93eaa56c92f78934920c23b390253ae58f977ff88f21860d8e8afcb88e26b2e38d9cd6c78d4355498bf6bb2a8bf27ac28aafbc5e8a25308789f567b68945e20989202c73870a39e186db63a785ca602584db3f7784546d54843d2398819395d9816ad54981607a198151f4be81454d018112a54380538a1c804e88cc7fa40e6c7f841ff87f3856a27ec1478a7e5789087df55b907dd631057d062af27c7d61477c62342f7c3a39737c1933297bbf2c267a58c20d7a2ae742794e7baa791c2e5678fd1a207855a1387853142b759fbe6d74b7e80b748120a374126c6673774c1c73740099735d5bff7353b39b72616486
  | 7, 4 => 0xb8b5244fb83c4765b817ab25b7f960b1b79f8e82b784616ab73e4428b64a85efb623ab40b5b0a2b8b317d927b2fcac0fb2ce1606b1c4b535b0b497b9b0165ac6afab1719aed579faae223ad8adb9fa1cad1d1118ad1c22b5ad01e400acaba055ac662464ac3f49b5abc90794ab6c1705ab05233cab028499a892be35a8640d78a848e060a79e3fb0a58c2fe5a56115f2a53a3b43a4f920a9a4ddf391a426fadaa413b06aa3f167cea3e855aea2db35a4a16a22ab9fb6d0a99fa9b1759db35b619dabbec89d84e4199c7b86cd9befbffb9bc5e5059b0231099adb565a98f2bb289836724197945ce79774e46f9727f45996c12d4b9687c8b8964cb5f7963188df
  | 7, 5 => 0xdf0398c0dee86ba8de30f886dd291c64dc8f392ddc466ec9dc175a6adbed0874dbe19e49db51547ddb303c9fda56ce15d7c2ee4fd70574bbd62112c1d5fa3812d4bc95c9d49618efd491179fd4683e24d3ae3228d37ae575d34df61bd344bad9d1e789e0d182b960d0d157b6cf924670ced404c9cea5639bcdb0a6fccd910a7dcd6708c2ccafed12cc3fac67cc33711ecae5c4f2ca851d4cca55b684c93f6a5cc8a932b8c8a5e75ac70858adc5bbd83fc5a0ab27c532dce7c48a553dc400a038c3f1ca22c3322594c2e989f0c2ce5cd8c1e0c77ec066cd23bfeb6912bfd1519dbf0eb150bdcaf761bd1a7810bcb27791bc6664cebbacd8dab9695ffbb942854c
  | 7, 6 => 0xffba396cff78601fff45136cfe68c6bdfd811e5cfcffa936fc9b85adfc1c99c2fb710033fb6b3818fb1f86a4fae0e8cefaa79ad1fa4cf9fdf763b84bf6af1dfef6a54d38f69f542df697b794f670dce5f3adac55f14d5bc6ee27fc4eed04d362ec19ac9cebfaccd8eb7fc965ea4fba2ae9fccae0e96d180ee8d5bbe9e875cbbfe772f5bbe6bc1dcde6208924e5926511e57737f9e412e5d9e35cd0e7e34b7d3be34654cee2e6acbbe2354b11df2a736fdf1b7ab2df0f4657
  | 8, 0 => 0xe2354b11db303c9fd0d157b614f99a1c14de6d04
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc2020002840c800110010440200001022080001840c0c05100000c410148804400000000000007081a14842004201c4000032040400010822140e20000000006000284100064082b108420042004400000000140003082210c0200429884008401880000000022100a2000000000200000009a042900214c0200
  | 1 => 0x480044005002880208409000180e20040980400020188008260100214062002801c4000021040180401000000a1010009a2061002880180011000080a2000019020602038801024010030006200001082020a03880000010808000e1016001440090104801a2031003440220000108208100388012220100000c5103
  | 2 => 0x1002000020440000208800004110360980400000384018a01100000c910028804400c01008012003100104c420000080200500088000042880214022000001220880300802086490000002100200144010132080d88031001000e200620044000012041188051001048120300014200850288000060080800c0100
  | 3 => 0x208144004103880000408819440a2002080c400c932080190011003040220062988400c50288018a0710004006200680824000030440d8a031000440a2004801c40000314401926010034006200408044000023040da0011000000210320804400800288010007100000c410068102400000184010003100000c1100
  | 4 => 0x190200c90288019207100144c02006480c400d102880190051003040a20068014400c10388012260100320062006080c400800088018a601002040a2004081c40012300801020310032402200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2020205020202020f0b020e0d030c0b0a080302090807060504020203020100
  | 4, 1 => 0x30302020a021407020203010502130212020f021103020305100d03
  | 5, 0 => 0x23111822030a2118201f0d1e1d020a0b1c18141b051a0a091a19191817021615
  | 5, 1 => 0x2f232902162e0e152d2c0a2b0a122a2a0f0a22291a282702152625190f1f2414
  | 5, 2 => 0x32150a2915031526110f29030f052b310f1c110903020211300e050a120a0214
  | 5, 3 => 0x21202021f2c16261e11342802272302210d0302021634181733281a0a140f03
  | 5, 4 => 0x201b0203252f010f36200f0f0a0205200e1a0f030a02262b1a351e1a0f022902
  | 5, 5 => 0xf150a1e271f030227153837020f182102290213112202030216020f0a020a03
  | 5, 6 => 0x2211110210183c1f1e020f122b231b340224343b02260f022b3a153903041b2c
  | 5, 7 => 0x905020a272c15180f3e3b112e0f120a191626070f2f163d18030f0d1a0f0220
  | 5, 8 => 0x2020a162a2e15024103161f0211032c02120f4024033f02301f020a2315021a
  | 5, 9 => 0x313b120f29030302181a0912051a3128001f2c141803211a022b020f05020205
  | 5, 10 => 0x227111a022c4305211f18422b0a09110202122902310216123403033a2b130a
  | 5, 11 => 0x9022b0a0f07050f0e033816453a2e1f16371f02092b202f44110f2d3d021f27
  | 5, 12 => 0xa0520022831472e0f342720270d4303050e0d223b341816033e0f0d31460a23
  | 5, 13 => 0x2c4a2b4905021f201530050f1a0202280a1f34342b15481a0a102b022d160a1c
  | 5, 14 => 0x34021a020a1f0234022003180f0f0e1a0203020a05030a0a1a4b2b0128160d03
  | 5, 15 => 0x1e020a0f200f0709380202020318020f0223112a0a11022f341a373118310302
  | 5, 16 => 0x302022f16021f2b2b1a03021a020a030a271602020218020a1f1a021602024c
  | 5, 17 => 0x32416033102422d03050e24020f032931081802022b09011702232f18342e11
  | 5, 18 => 0x3a1f00284e2c2409164d05120f2b162b181a030202110205021f0a2b0f2f030e
  | 5, 19 => 0x2d01022928032905031411021a1c02310f4f0a20111c2b020f03391f3d0e1e47
  | 5, 20 => 0x184c020f02021e41513d20020f02270e2b363c0f34225041031b280e2612022b
  | 5, 21 => 0x2a4d3d262802033b153b2d050a24142a340f2b2c2402210a160f30080502031a
  | 5, 22 => 0x30020324050f150a34540015021511033102021402532f3c140a25520a093b3a
  | 5, 23 => 0x34171a0f4923020a281a020328025502110e272f020d03114e27020205113d0f
  | 5, 24 => 0x2d021e0a23180202341e022f0218341c0202561e0034030e290f300f0a1f3102
  | 5, 25 => 0xf152745141f16114c342329220934020f231e1f0a02050a0203161f1e02022b
  | 5, 26 => 0x572b0a0a0c030f340a1e09033b021e020915050a14092f0f031551020228201f
  | 5, 27 => 0x214291f2b030202030f140e0215241b0a1e033c02340f09030b15162c02240a
  | 5, 28 => 0x272b3b02502316020f0316153a2a3423150f160e28031218020e14241402020a
  | 5, 29 => 0xf02331f0f160f2e282f2b051a0f0a2926251802180f1512242a034d0e1a2c02
  | 5, 30 => 0x30b020f450219030202111f11022018183c280d0f3930021802020a15110211
  | 5, 31 => 0x110f0228201a03021210462819160f3b031a2b2f290f4f0314221e151b34240a
  | 5, 32 => 0x3b2a02091e2c020f0a050a3c2b031503050234180f42340f21050a27
  | 6, 0 => 0x3310f435d1645340a36533c03180a150f5c1a5b0e5a3b09595805021f160f03
  | 6, 1 => 0x402803191e02600f0f05405e0f1f0f160f030f2903030f5a1660431e5f0f5e0e
  | 6, 2 => 0x165b031a5a3b030a020f1615431f0a0f03024c3e1a4c5d032841032d05034c03
  | 6, 3 => 0x3400a020f34435e3130621640340503513c620f0f0f030a2b53610f20030f18
  | 6, 4 => 0x262055d1e030e0f5b6205030a3b182a0f3a024c190f1c205c03030e634c431f
  | 6, 5 => 0x64622803035a03036515030f6403051403310f4c1662430f15111a053c02030a
  | 6, 6 => 0x4c662902031e16030f13290f0505431f0f0f0a5b035c02032b4c191602360a1f
  | 6, 7 => 0x5a1a03030504515302030a28034c0a0f270f430202022e03022a551f344c4051
  | 6, 8 => 0x1616091c3643340340640341150f5f03051e031536020f305f0a0302050f2b5f
  | 6, 9 => 0xf5816144d4d0f0f0f0340112c0f600367021c030f43030a1f4024020f622a4c
  | 6, 10 => 0x18020f2b3634400a680f5f1e050241020a020f0f03110f03030224050f240f02
  | 6, 11 => 0x1f0f401f0343281f031e020a0a053b15621a430f160f290305050a1e020f5305
  | 6, 12 => 0xf156003055e02033631515a0f03020f0f4c1a340f02240f5a021845030a280f
  | 6, 13 => 0x240203290f0f1f050a4c2903620a62030a6943160a050f1e0e640a0f64340916
  | 6, 14 => 0x11285f020f0303401640035a1e050f05050f0f0502025a03110a0f0f0f05400f
  | 6, 15 => 0x30f0f430f0a4303430f03036a15020a3c0a4022430a1503260e1e0a620f0f03
  | 6, 16 => 0x51051103400a3c16030f16020f02640a0a0f0f0353020f0202626b4c340a4c16
  | 6, 17 => 0x6e16050f02204c19430f262805220f0a0320430e166d0f1618051803036c050a
  | 6, 18 => 0x110a343c3c024c1f166f1a4003152611035b403b3b05091a5a4350021b292336
  | 6, 19 => 0x431919260316114c0302290362285a03260f646803562a62313114511815345a
  | 6, 20 => 0x400a0303020f340321360a0a51160f340322030203021f286462025f0362400f
  | 6, 21 => 0x3032b186e0a0f0f1a0f290516681e030f404c3403161102054003030f24700f
  | 6, 22 => 0x5b0303282c0a055a0329022a512a4c4c1c1c030f400e020f51031e0f160e710a
  | 6, 23 => 0x3400514035f030f7429030f6821022b09020a4305340f0a730a16367240030f
  | 6, 24 => 0x20f5d36203662341616150f4c0f5f1834050f280a0343020a0f0f0f0f023614
  | 6, 25 => 0x620f051a2140404d430f1603020f0f05630375154c0f1a03020a03021618160f
  | 6, 26 => 0x5032216162915057776340f020573164c035e18432c031911682d15031a0a51
  | 6, 27 => 0x280302050f160a09404c1e1e5a0f0f0f1b030a0f0527030203160f0f5d620311
  | 6, 28 => 0x1a30622d730335035a0f0f031611024c0a037315640f095f2c62400f240f2478
  | 6, 29 => 0x21020a435a4303082205050515621f0f0f0a2b05030a0f3403162a180f0f4043
  | 6, 30 => 0x430f0f0f0205182b02150243092d184c0f111816033102274c0f0f0f79031603
  | 6, 31 => 0x7a0a034c0e16150a535a166203160322050a16280503020f0f0a0f403a030372
  | 6, 32 => 0x404305050f5860050f5e3403020f5a7c0f29160a1f0302167b53275760110343
  | 6, 33 => 0xf0a514c020f1f4305161e0323160a0f534c1102050f261f260303030a050f0f
  | 6, 34 => 0x5431a2802160a167a03054305180505325a1e0f4c020202030f0f646218027d
  | 6, 35 => 0xa165305434c03052e5f58362903641711684c290f1a030303031a7e03164016
  | 6, 36 => 0x5103055b6462030303163b03160f7a05035c4c0f05290f0f05517f05510a3405
  | 6, 37 => 0x111505180a120f314c05405a0a0f1816022d0f030540280a030329050f0a1140
  | 6, 38 => 0xf0f164c361f0f050a810a345f1f0303620f0f3403800353151f160a1543160f
  | 6, 39 => 0x362032b160518030e032c0221211528030f374c1f0a090a032f15037d1f0a24
  | 6, 40 => 0x2050f1e0f0538361d34186e0a6e1c6003055d0f0a5f050e0a03165d0505824c
  | 6, 41 => 0xf1b0a40032c5e2c055f0a03163109830a0e5a05165a6203281e2f6209167703
  | 6, 42 => 0x2b1a0a110f360582844c037d5f0f43640f434c090a3f62620f0a05430f400f73
  | 6, 43 => 0x160f62055a280f03090f05404c0f16050f11164c2905101616471f18400e0158
  | 6, 44 => 0x30f6e03160551021503050542161b821f12620a1e0a0f053a2d2d1e4020050f
  | 6, 45 => 0x31601282727031f05030377620e0f0a033d6262433422022203155a0a161a4c
  | 6, 46 => 0x328160253621129054c16050e03430f4c3d5e0505034003050a0f180f1f4040
  | 6, 47 => 0x510a0a85161a024012050501510240030f0f18022e0f1f023a2002160234160f
  | 6, 48 => 0x430543020f0916240f3a050f2902090f05642f150230181a155802181e5a0f0f
  | 6, 49 => 0x1240020f7a4c057787162e341f5f03584c030f0f86030a53030a0f0a43030303
  | 6, 50 => 0x30219295a03020f3d0a530503152b0b16030f0916030f430f0302201803025c
  | 6, 51 => 0x162b050f15032e14030f034c1f1616271a035d0f021653371a0f40030a5a300f
  | 6, 52 => 0x8b031f058a6234050f4c03030a160289030f0f400a0f0a0f0e881503030f054c
  | 6, 53 => 0x3284d030f2a05020f0516054c1a1a03511603050f1602160e0f030a1e30165e
  | 6, 54 => 0x405d0a436003165e031f030f200f0e632b200318470315030f40090f038c6218
  | 6, 55 => 0xa5e4c05116e03685a0360051f3416020f03031a030f0f0a03030a400a0f5a02
  | 6, 56 => 0x50f4303200a0a0f0f030f03030f0a200f4303018d0303163c036e2b033a1216
  | 6, 57 => 0x620f023c1a033d0a391662626353191a180228027a40025e0f0f054005121e0f
  | 6, 58 => 0x2e0243680a031b120f1634285c0f0f1f0f280e0a050f16514c0f430f034c820a
  | 6, 59 => 0x62430a16181611160a34160558050f0f0a63032809036e0551400f0f680f5f16
  | 6, 60 => 0x34d900f5a16030f0a200f032b0f8f035a0f5d030f03050f3a4c0a308e34032c
  | 6, 61 => 0x2e18160a0f05432f0f031a2440401f0f0f164c0153151a03364c240a020f0203
  | 6, 62 => 0x3280f0f050a0f5a090f0a4c0303513a3a055f03340305530a0a030f020f2a03
  | 6, 63 => 0x43280f160503053b40162473406415770e282c0a40030a0a030e1f16912f2b0f
  | 6, 64 => 0x1e0a434309360f1105025f5f623d3d729216020a0505340f0f0a0e1f1a030327
  | 6, 65 => 0x30503110224020162484d032e2e7a34530a0305165f03340f0f160553165302
  | 6, 66 => 0x4c0e0a034b03303040180f055d0f64050a03580a24030f630382620a030f000a
  | 6, 67 => 0x25240270a161202055a5f18031e6251030f0a0a1f1a0f6e1602340f05160505
  | 6, 68 => 0xf0303430f62050a0305640f281a180503030f1f0a0a0502030f0303
  | 7, 0 => 0x5a160f4c030f050a1605031605164040165305646416030f050f0f0f0f031616
  | 7, 1 => 0x5160f60165a0f054c0a1603050f5a0f034c05054c4c030f031660605e5e1616
  | 7, 2 => 0x30f16030f9316030305051605050f6203165f5f0305021616160f0f030f1603
  | 7, 3 => 0x430f1603054016029305020f030243361616165a1693034c0f161605160f1643
  | 7, 4 => 0x6403030f05160f51161605165a5a030505164c4c050a03020f510f0f03030202
  | 7, 5 => 0x5d0a16160f620f5a6203050a0f0516165d030340030f0f16620f51160303165d
  | 7, 6 => 0xa5a0f16030f580f4c4303939316036440165a03161603620f035d43020f4005
  | 7, 7 => 0x30f5f030f5305581605030f0303035316036e03580f0303435102530f431643
  | 7, 8 => 0x620316366e5d5d0f020f030f62161605020f03030f366e0316161643930f5151
  | 7, 9 => 0x3160f0a43430f0303035a5a62160f0f0f0303034016400a366e62030f051662
  | 7, 10 => 0x430f6416030f0a0316160f5353050f160a405858640f16030a0f0303030a030f
  | 7, 11 => 0x6e6e16030360050f5e03160f160303034c400f160f0f0f64605e16030f050f40
  | 7, 12 => 0x5f050f05030303400f5f0303030f055a05030a0f4c6262160360035e16364c36
  | 7, 13 => 0x505055f0f03165e58161616030f
  | 8, 0 => 0x1616161616
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 4 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 148 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 144 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 148 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64))) (range_split (range_split z4_80 z4_96) (range_split z4_112 (range_split z4_128 z4_144))))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1149 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 1136 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1149 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272))))) (range_split (range_split (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336)) (range_split (range_split z5_352 z5_368) (range_split z5_384 (range_split z5_400 z5_416)))) (range_split (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480)) (range_split (range_split z5_496 z5_512) (range_split z5_528 (range_split z5_544 z5_560)))))) (range_split (range_split (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 (range_split z5_688 z5_704)))) (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))))) (range_split (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 (range_split z5_976 z5_992)))) (range_split (range_split (range_split z5_1008 z5_1024) (range_split z5_1040 z5_1056)) (range_split (range_split z5_1072 z5_1088) (range_split z5_1104 (range_split z5_1120 z5_1136)))))))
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
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1760 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 z6_528))) (range_split (range_split z6_544 (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)))) (range_split (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split (range_split z6_704 z6_720) (range_split z6_736 z6_752))) (range_split (range_split z6_768 (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)))))) (range_split (range_split (range_split (range_split (range_split z6_880 (range_split z6_896 z6_912)) (range_split z6_928 (range_split z6_944 z6_960))) (range_split (range_split z6_976 (range_split z6_992 z6_1008)) (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 z6_1072)))) (range_split (range_split (range_split z6_1088 (range_split z6_1104 z6_1120)) (range_split (range_split z6_1136 z6_1152) (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296))))) (range_split (range_split (range_split (range_split z6_1312 (range_split z6_1328 z6_1344)) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 z6_1408))) (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split (range_split z6_1472 z6_1488) (range_split z6_1504 z6_1520)))) (range_split (range_split (range_split z6_1536 (range_split z6_1552 z6_1568)) (range_split (range_split z6_1584 z6_1600) (range_split z6_1616 z6_1632))) (range_split (range_split z6_1648 (range_split z6_1664 z6_1680)) (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)))))))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 431 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 431 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

def isoMv_55 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_55 : Lower dom_55 roots_55 goal_55 10 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff00ff00ff00, 2, 10)] (by decide +kernel) (by decide +kernel) low_55

def target (x : Fin 6 → Bool) : Bool := (14829735445616985361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [12, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 13]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_131931__k11_aux

theorem PEqualNP.Outside.V_meta_131931__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829735445616985361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829735445616985361 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131931__k11_aux.upper, PEqualNP.Outside.V_meta_131931__k11_aux.lower⟩
