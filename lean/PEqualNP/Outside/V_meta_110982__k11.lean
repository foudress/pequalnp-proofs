import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110982__k11_aux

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

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffa0a0a0a000000000000000000000ffffa0a0a0a000000000000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00cc0000000000000000000000ffffff00cc0000000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xeca0c000eca0c0000000000000000000eca0c000eca0c0000000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffa0ffa0c000c0000000000000000000ffa0ffa0c000c0000000000000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0a0a000000000000000000000ffffffa0a0a000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00cc00c0000000000000000000ffffff00cc00c0000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffa0eca0c0000000000000000000ffffffa0eca0c0000000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_117
def pairsG : List (Nat × Nat) := [(21, 85), (37, 101), (48, 112), (49, 113), (52, 116), (53, 117), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116), (96, 112), (97, 101), (97, 113), (100, 101), (100, 116)]
def r1sG : List Nat := [21, 37, 48, 49, 52, 53, 69, 69, 80, 81, 81, 84, 84, 96, 97, 97, 100, 100]
def r2sG : List Nat := [85, 101, 112, 113, 116, 117, 85, 101, 112, 85, 113, 85, 116, 112, 101, 113, 101, 116]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [107001684514160]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7beb3f90
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000c220022002200220022002200220022cc00cc0000000000cc00cc000000033000000330000003300000033000080008000800080008000800080008330033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc63ccc6ebf80f81f3d0038fffc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6bcdceebfd6fabf7d52b8fffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 90), (40, 104), (42, 106), (48, 112), (50, 114), (56, 120), (58, 122), (72, 104), (74, 90), (74, 106), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114)]
def r1sG : List Nat := [26, 40, 42, 48, 50, 56, 58, 72, 74, 74, 80, 82, 82, 88, 88, 96, 96, 98, 98]
def r2sG : List Nat := [90, 104, 106, 112, 114, 120, 122, 104, 90, 106, 112, 90, 114, 90, 120, 104, 112, 106, 114]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [108071348760680, 108105574279280]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_95
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (21, 85), (23, 87), (26, 90), (27, 91), (29, 93), (30, 94), (31, 95), (69, 85), (70, 78), (71, 79), (71, 87), (74, 78), (74, 90), (75, 79), (75, 91), (76, 78), (77, 79), (77, 93), (81, 85), (82, 90), (83, 87), (83, 91), (84, 85), (86, 87), (86, 94), (88, 90), (89, 91), (89, 93), (92, 93), (92, 94)]
def r1sG : List Nat := [14, 15, 21, 23, 26, 27, 29, 30, 31, 69, 70, 71, 71, 74, 74, 75, 75, 76, 77, 77, 81, 82, 83, 83, 84, 86, 86, 88, 89, 89, 92, 92]
def r2sG : List Nat := [78, 79, 85, 87, 90, 91, 93, 94, 95, 85, 78, 79, 87, 78, 90, 79, 91, 78, 79, 93, 85, 90, 87, 91, 85, 87, 94, 90, 91, 93, 93, 94]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [82769713190222, 91582784425562, 84986016978254]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x79bdb13a
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00cccccccc00000000ccccccccffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cc00cc0000000000cc00cc00aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x267486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80fe1f306e1fdbbfff001fcc70e1fcf0001e1b330dd9b6efffffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfcafedf39ee7fdbbfff953fce75ebfcf9ca7edb373dd9b6effffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (37, 101), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (69, 101), (70, 78), (71, 79), (71, 103), (72, 104), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (76, 78), (76, 108), (77, 79), (77, 109), (96, 104), (97, 101), (97, 105), (98, 106), (99, 103), (99, 107), (100, 101), (100, 108), (102, 103), (102, 110)]
def r1sG : List Nat := [14, 15, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 96, 97, 97, 98, 99, 99, 100, 100, 102, 102]
def r2sG : List Nat := [78, 79, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 101, 78, 79, 103, 104, 105, 78, 106, 79, 107, 78, 108, 79, 109, 104, 101, 105, 106, 103, 107, 101, 108, 103, 110]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [109174971518568, 82769982351438, 109157857257573]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc000ffc003ff0ff3f03c0ff0fce03ceccb0db32daaeffffff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab9ffcab7ff6ff3f4bd4ff0fce17ceccb5db32daaefffffffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_111 == dom_111) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300330033003300330033003300, 96, 104)] (by decide +kernel) (by decide +kernel) low_117

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 74, 78)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (21, 85), (23, 87), (26, 90), (27, 91), (29, 93), (30, 94), (31, 95), (37, 101), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (56, 120), (57, 121), (58, 122), (59, 123), (60, 124), (61, 125), (62, 126), (63, 127), (69, 85), (69, 101), (70, 78), (71, 79), (71, 87), (71, 103), (72, 104), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 85), (81, 113), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 120), (89, 91), (89, 93), (89, 121), (92, 93), (92, 94), (92, 124), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [14, 15, 21, 23, 26, 27, 29, 30, 31, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 69, 69, 70, 71, 71, 71, 72, 73, 74, 74, 74, 75, 75, 75, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 83, 84, 84, 86, 86, 86, 88, 88, 89, 89, 89, 92, 92, 92, 96, 96, 97, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [78, 79, 85, 87, 90, 91, 93, 94, 95, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 85, 101, 78, 79, 87, 103, 104, 105, 78, 90, 106, 79, 91, 107, 78, 108, 79, 93, 109, 112, 85, 113, 90, 114, 87, 91, 115, 85, 116, 87, 94, 118, 90, 120, 91, 93, 121, 93, 94, 124, 104, 112, 101, 105, 113, 106, 114, 103, 107, 115, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [112456577151077, 98179954855514, 112473976170574, 109235301675112, 84986016978254, 94864660590677, 107001718200176, 108071163487592, 109235167455344, 91591441796693, 110347497721704, 112520751043952, 112546771005544, 101478691394894, 109183561453160, 82769712994894, 109175172132968, 109157857257573, 81734626137422, 81803145072488, 108105524663664, 112589336504398]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 42
  | 6 => 595
  | 7 => 2542
  | 8 => 1194
  | 9 => 66
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa6d55a2a9ad2703267f75d4f2d9815eb234e0a94
  | 5, 0 => 0xfd0abc69fc835f18f8661efeef5d3688e6948d3be662c787e4d4246bdfef4e28da54250cce5cf5b6c3942a4bbeeb11d2b7b3afc3a62386868fd062228d60bdf0866711848222dc417fd680d27bed6e947a26a9556c1831fd642b45fe551f16b053cee78253aab2dd49125bb1478e7f53437b89c7401ebdcd3d26f2a03b984f84305ffac7263512a2247d266421f5608a1babdaf41b34b30f1a047e2d0eb3144d0490b1d4046908f6
  | 6, 0 => 0x1849ce951845a475181fcd1817f6bf5a17eb674317c0eeca179e59e71755f95e16968f8d1679fb8c166ddb6a166340e61627902515cf6dc515a8819f15972d2215375ec5153423e214820ea5140378ba13f9e9c2132b21a812f7a75b12be29e412ab8fe8124467d8123f87e111cc76e7111851940fcfa9350ed517a60e67ed960dfdc9e40dfc236c0d030b8f0c4eb5bb0c4d51cc0c199c7e0b8f0c830a839d970a49c28b0a3107a60a27cf710983afc008189f2c077eb0bd07497ae707312f330692337705b274e60543afe604eff18a047c4d100453b61d040f53680239c64c01c6b55201b0a47b00ecb8e300b73fac008fe1f3008111e90066c1fe001e6fae
  | 6, 1 => 0x3639497b362ff3df35ac06bf35757cee34488119337548dc321a35d531e1b69f31c9591f31a44da0317399a1316f7ddb30d6b87e307e2b26304baa30302a7d072faa63ac2f8c369e2f0c25d02e95fc462dd375cf2d866b9d2c928ff32c6866752c14dabd2bef53712b6e1cb92b2313922afea5c32974b4cc28ecb94528ba970628a97db52887f82d280641332735ef7726c12c6926b594be25b7884125a6452a24f8bb3924d2b39224b62b732493e81a23a8f06522a94cdf21aef513217e88a6213f9ba720a83b8a205d063b204867022018b1ea1fb9c4b11f8dc9211daef9381da8d1bd1b10891b1a90d5fc1a8d48ad1a6884f91a52723219dadf931879b2c4
  | 6, 2 => 0x51c871dc505fa60b5055d7dd5040fbbf5033c1334fc31a094f78ab2e4ef850754e6628d94e572a7d4e1284f14d9787324cf0e5544cacc28d4c8e24dc4a219f0049e5503449b25924496d7196490631db48e7f2804889f75748801fd6486797c747ed94c847c96a6c466ceeea4654e7be461b675f44a580b94416949944152f3e4320af3f42b6a75141e778344149f1784109410540ff85fa40de287b40bc6e7b406b17813f7eeaf13f2e5bb03ef9baf93daf0b163d3c642d3d26a2483d1bc7993cc953333c10f3783bb223533b80e52c3b7595533b6307fc3b0d9e3e3a1ccd1139c1dd123979908f3866275437e1ea7f375f51ec3701c37136c34e4e368b52d9
  | 6, 3 => 0x6e7e61276e20b6d06dfb31fe6d5be6966ce454806cb1abca6c7c31726c5a07146ba720f36b03e47169f77bee69c6484969823cca696fbb016884aaed680da6f068079255676ad65c6755cf0b6744de6266728624666340766656fdac651d6d416518e8066491f549645e16f4644aa75963f295f8622bb4b8622460a061e2ee4b60ebfa8a60a8e30b606b9fd1601e959f5fb0b7a75f0090775ec0473e5eaa8ee85e0cd01e5dbb3d945d5efb785ccb0e0a5bbe0abb5bb41ca35b41a7b75a9e6b355a5e543c5a1d347d59258995591270ca58e1fbcc5874cf94575116b1565a35f2563ac0aa55cec6bd54ea9d725361bd6c5340e4655244e699522fbdd751d2bae4
  | 6, 4 => 0x86eea82086528ee88646a94285e503f88561a9c5855a275f8542ea4e85416e348500852684c119e5840586cc83ba11b98361ea6c82c45cdc8210d53081e2385081af5ab48147ec89814698cd812efffb80cbdb7580462da1802fb1348004e37b7f7ec21f7f54d1e87f1095c87e2e3e817d5be2df7bea158a7be14e727a6d1b7e79a1d4e2793ddecd789afcba7873202c7844f83177cbd59e77982cf976dcdd0376d2df95767cb196763f2d3075cf903175bdae3f74e4e810741a191f73dbd5257354987d732523127289d9dc721c3267721714f371c685b271623f4870bf02c6708618ce70840edb703dcc0e6fd48e2f6f757dd26f617d356f1c74b16f0df9ae
  | 6, 5 => 0xa57135a1a5222e1fa50b6850a4d2baeca3a68649a2bb5c26a1c2ac9aa19abd5f9f7c7e829f4e22709f1986db9ea90a779ea3e6e49dd99a5c9d64d74e9d4943509d254f679c3d31739c07e5039bdf9f0a9bd9d0d69b51d4829b2ed7e49ad4445c9a584fad997ad26a9832420a98316cc197b5974395ed1e2195dbedb8955958a1944bd42e93a5e634939a864b93410d0d928e005d928d291c92764e6c92493e8b91f5f3b391d1c9578fd7df638f7056bd8eef20058ec7f8698e4c46a58d366af18d2891048cf978fa8cf41ef88cdb9e198befd71f8b7a25ce8b72df238a226e028975300e8920afe0890e09fe888b1fa888443ee3881cbfe787b76a01875f14d6
  | 6, 6 => 0xc251dc57c18e893ec15ba1ffc11ed75ac0bd3067c07b3eacc04c1156c001035dbf92a7e9bf8c48fabf2e0c2ebef38e65bee92d34bce75148bc417fb4bb887a54bb803cbfbb6f236ebb646943bb48a983bb22420dbacbe6ecba8e77b9b9b7b004b96108cfb8349acfb82c5bc9b7f25161b6ecb36bb61a6335b606e7e7b5fa146eb503c4b3b47f68adb4232691b355c1a6b34de1d0b216ec21b1c02771b162964eb0e15f96b06e7776b06b4fc2afe4d58caf25cc2cae985265ae4f026eadf4fb33add62ed4ad054580aaa6f374aa85817caa150bd1a961a49ea8bb3f73a895137ea860fc6ba8529053a847f885a81b107fa7e40bb6a6f7ec4ca68f6732a5ddccec
  | 6, 7 => 0xe05d2cebdfd936dcdf475600df4548b4deb151d5de7f031edda2e536dce04bcfdcad35d3dcaaf5eddc756591dbcbd794db8544fedb78b7addb536975da9640ddd9b68bb9d9313a6ed790068ed78fa56fd69fdc9fd68a7a14d5480137d5465436d507df95d4ecb1fdd4ce861ed3821434d34e1743d341a54fd26ab654d26286f6d24490aad2251ed2d1f40169d12d4ba0d10fc393d0c77dcdd071c45ed02ca56dd00209e6cf8ef8eccefb3593cec4ab29ce28adb5cd30d2a5cc8782cbcb78c11acb2effdacab14746ca66455bca646b2aca594855ca4c3b86ca24f7a5ca056851c922c2bdc8f59998c77da277c6d9d6e0c639a8ebc53dcc31c405e489c3949039
  | 6, 8 => 0xfa1b74c4f9572a95f8b48015f89c1d7ff7de8dbff76abe24f65f82b2f636458ff62cba3bf5cf05d4f490ecd5f47bce37f4290267f41d6abcf4134082f3e97a80f36e88c4f31f5e3ff317050df31368aef305a4d5f3015c8cf2236f6af185ecf7f175f775f16d3668f1699a26f163e770f1334fccf03798e8f01dc986ef1c9297ee9df37aee9593c9ee79c25cee09ac9bed8087e8ed7c07dbeb6898c8e9f8a4cfe984dd6de966ff41e8e23968e858e685e81c9c59e7b998f5e7aaaf5ae79beeb5e74f12ace704dad0e6bb5093e69a245be6925befe6783914e531c4f3e5062fe5e3cb16e4e34db345e3157cc8e23e50e7e1bdf62ee0d73d9ae0bf7b30e05f7d59
  | 6, 9 => 0xffc3857cffb3482effa9fa39ff769591ff64cebfff20584fff1ddbb8ff0c239efef3d744fef1c3dcfed3f6a6feb0d464fe0e5116fd1239aafcf506d3fc9d9253fc3560bafacd380efa451e10
  | 7, 0 => 0x5f3e1be05dba75105d95f5205d5497305cd0c7905a109890595f2c4059368410587632c0538722e05343158052a474c04c9cdcd04c274a20464f8ec0453a716044817e3042c983f042aeb3e042626ef041da3b303d1490503ac647f039fdf87037b89870375200303652a7203037fac02f4c54a02f1115b02d6b59702bf725f02bd11b102af43b6029d95b7029be8b6024a68570232ae4b02225ac9022226370218019b020acf8001fe7fba01faaac101db182601d659c101a3c08d014b17eb010daddf010da38d010a299100f7f11000f0ae5d00e74c5700e3454100e19e0700dcd76100bd3370007fb4cb006f4674005db2ab004386010041d90000173993
  | 7, 1 => 0xe150fb00dba13390d95e8dd0d9595f80d943bdc0d46f84d0d3721ed0d22bdcc0d1898a10d1410b50cfb183d0cde70a10cb97af80c7edbca0c56ccd00c4163140bda75390bc4e2d70bbafffa0b96ab9d0b66c6c60b5dff560b5267ab0b4e86960b37ca880aef4fad0ab1d04f0ab09d130a946a560a91bd830a6e173a0a5779500a5460ed0a4627ff0a3ba75e0a3ab76a0a35e04f0a03363809e9056909e1454409acd69f09ab299e099d410009928d3a09380fd408ff05a5089a90f10898c72f0891d3ec087b95a007dbd09907b3f6a507a961d307a8ba9d0797afc70752c67506eb86ba06e6a5af06d286a306700013064eee3f06477c68062a64c905fab790
  | 7, 2 => 0x13f3707213db80c413cca60e13b644a2138e4896137d159a13525e14134d365e133bab9e131e5e41130d36ff130b2f421306919e1303ad1712c267c912a634241297737f1288ee5b124ca798124a94ac12373fbc1218da5a11b6d55d11b5285c11b08d6d11afeca8119b4df51173bdde117210dd115dfbf9115b86231153214a1145213711191dab11113fdd110d86001101aadf1100ace410e9707210e7c37110daede310c2f5051092fa651090d493107b927a1079e5790ffd77280fd4a5750fbceb690fb83edd0facef040fa78e8c0fa412380fa26a3a0f951dac0f7fbddb0f5e5ebb0f544ec70f4dab8f0f3385cf0f2ad1fc0e9ae28d0e4427690e18e35e
  | 7, 3 => 0x1a4d179d1a4b6a9c1a39ebfb1a35a33b194f1ff5194dd8bf1919e2161910df2a190d62d6190c0876190b66821901ba8619011df918c30b6f18a26eed1881bb0a1874ded0184c88ef1835b12f1834042e1813dd12180d010817fc2e0c17f731ec17c4581e17bf34b4179f56e0177f261c175808f01737ffdf1724e314170ddaac1706d02816d5794f1686e597166ec12816672ff0166030cc1641208d162b3f27161db57d15f78b8c15eb2b8c15e1007b15ce4e6915c96317158ea45c15670eae156458fb15622a0e155cd01c155b231b1557faf4152e3375152450981515822c1513d52b14e9bf2214e5f05114ba806414a2713214806237147ae8ee1462840b
  | 7, 4 => 0x205b4efb205164dc204a2fe52014f6c61ff036351fd811c61fcdfbc71fc13bd91f8b66d61f6543ba1f35f31e1f259a1e1ec642f01e89ccb61e6bce7c1e4bb9171e374ddd1e22fe391e21ba521e0eed781df8bd821de9b2d51da659f01d3e500e1d2e4f561d2196c81d1043301d09faf91cf51ab41cf31e341ceb37d71ceaccc41cd68fb91cbc460c1caf01861cadccc41c92a7e71c9097a41c8d0fad1c60ea6b1c5f6c3a1c58d3871c359b2d1c246ddb1c1b4f211c0f84c21c072f171bfc3ee21bf5e1041bf30c731be5404a1bd0ed661bc4a2331bb5f8361b4450571aefe2661ac96d751abf274a1abab8251aa75eb81a91231c1a8f761b1a8af6b41a769889
  | 7, 5 => 0x2718bc64270a080327085b0226bde4b6265d765726089d152604191425fbf88525c8bcd825c49196259806bc259602d1256d331d255ab8c6253a3e04252993fe251ff9a024dbb8c024b64aa3245e3bae2457c9732433e4f4242877e82420793a24115f1d23e44d0523daaaca23cde1d623cd57b723ad2b28237588cb233fc4e7233cdc41232faa262304fb0d2303c0fb22ee679722e70d3a22e5603922e1a72922cbbd57227764612273fc4022296db42220601b221f1fc421e5623521df9ded21c76e4921b89a8621809b142171a688214ee9ae214d3cad2119934a20daacc320d7c66920d44a1520c57e8d20b16fa020ae554020a3fdbf208cfc252084c1bd
  | 7, 6 => 0x2c51623f2c49b8e12c0bc31d2bef5f272be875e42bc090202bbf38c12b895bc02b7360192b67e2f42b6264c42b57f9062b33cd122b2f50872b2ee6b12b2a4f652ae9ebb22adb17f52a9d14172a7f57d22a79db8b2a7509e22a6cafb52a6b02b42a23f4e029ffda8d29e3487529bfd84b29a0a3a429777cd02970dfbe296f7d68296ceded2931c029291bb89a28f77bf628e7344628b48a2f28a985ec2899f5ac2892993b28897b27287a1f8428453d97283e12892839bbf928064ce92805f63027fd4f1127ecf72127db75e527b0a806279dba68279c0d672799171d2792ed33278b7ca52773b8db277030e427478c692745df68274327e3273d4b9927240e7a
  | 7, 7 => 0x327a3587325632be3245056c322aa14b3226858532226dfb3212c75c32111a5b3204fa4d31cb1f3231b8a78d31a30c97318250eb3164e7e83159cd54314ec55930f9801b30ea050630e893b330e1c60f30c187483099293630833300300855542ffe65202feb76542fce003c2fca71a22fbed9f72faa9d392fa77c282f996bda2f4f3ae72f3605002f2bfe132f1cdf502f0ad8322edfd7012ec8403a2ec3067e2ea3725f2ea2529b2e9e47712e6d20802e5e87332e3d73472e2d98992e17c79a2dfeff862df7d7e62dcef4e22d920e5c2d7ad1012d66fa502d457aa52d3b36c72d36a8552d0ebfc12cc663a72cb0f75e2cac29452caa7c442c9b14692c89e717
  | 7, 8 => 0x395cdeed395041b7391d2efe390d6cb539023eba38e8bcf238662754386169bc3852705d3829efa9382842a83823a33e381e1c9037e525f137a11a7237970a7e3783701d377e35a03754699f374a3a85371bbcba36fd22ee36ee023836c2c61036b1bf2b36ae23583675ac1536630e693652973f3605e44435e429ae35d2f73e3589b4043571436634f5a8ff34ceb49e34cc2cbc34a2f982347febe2347ab70e34646c673449c641344473dd3422af8e33fed9d133d4889233a2557d339b81943384e0b73350d63c33472065331534613304734332fd0eb532f3ea7032e4f5e432dbb00332da030232bf066232b0d2f13293c93d328181fc328060c9327dfa05
  | 7, 9 => 0x40e9057b40c821be40bdba3d40b38b23406732c94062af31404261af3ff50f153fe461e13fe06fdc3fc23a413fb0c2a33faf4df33f61959f3f0ca2f23e7ea2cb3e5329fc3e2ed59f3e0d8eb23e0109173df32c253df1af803dda1b743da714b23da1925e3d8a41553d6d90453d45f12b3d3c642d3d3953f53cc7fb223cc63f523cacf7b63ca71c6e3c763adf3c4500a13c4353a03c1464d73bce382f3bbfd1513bb55a9d3ba4722b3b8dcaae3b8a2cb03b801cbc3b41eb9b3af7f12a3aeb9bd43ab609dc3aad92d93a969e1f3a73fa9b3a6f4fa03a64419f3a5873ea3a2551873a15bdcf3a12801f3a04e49639f0b0df39e9ddb239ab11f439799c45395d73d2
  | 7, 10 => 0x48fa9a9348eba98648d1af4748a6f85548a5566748a0f85a48977e174884a17c484b38dc48471d164818844647bc7a9a472c79c24723f694471a17ac47025da046fd036046cdf85146b7f8f446b64bf3468e74ce4675e83446532d6d464e6ea446250cd245cebaee4598f8e74552fee7454df6fc453e4e04450872be44f73a9e44f1bd3d449b8f3e446036eb445e0ad8444e344d4434ab204424224d441b8145440be7e0440a3adf43e4ef9543dd4b3943a169a2439b68924398d6e6434e2aa44345535f4341293f433f7c3e432590b942e5da054299deb1428bfec1426691544257473b41d84d5a41d1236f419026f0415f7a8a415ec5b041473f4b4128b858
  | 7, 11 => 0x4ea2c82e4e944edb4e5062214e50438c4e13becf4de93e584ddd520a4ddab5754db4a5254db178524daf738d4dabed604d9065bf4d752e8a4d745a754d5727714d4a38974d3320ad4d1e74774cdeec904cd215fd4cafc42b4caa79dd4ca8ccdc4c9f72924c9e83194c83a5fa4c19d8044bf6ce9c4bf21a1e4ba9c4c84ba432784b99e4884b92e3354b5d828f4b5bdbda4b526d134b467cb24ae9bb874ad973d74ad8304c4ac391134abd17144ab6d7b14aa6c9c04aa28d594a94580e4a84d8cc4a77870c49fd1e3349b2592449a27e2f499efa2a498c6bec496aa61e496638ed4958754d493c11254937278049356774491469ce490a59da48fc479448fb6fdc
  | 7, 12 => 0x5462dc165455a115545125c3544f6d305442c475542b245f5418c5165410e65d54101a5e5409d08a53fe502253ee296a53b74a9a53b61bd0538636f9538489f8538401d152fbda2752e892b352dad34452b1bd3852ab4345529eb812528d876d528bda6c526598325263eb31522f72ed51d60f3151bcb13351b242d551b11988516161f9510ba27b510786b550f6596350dcb16350cf77df50bff38b50b30d0b5094922c502fb2d850216f3b50163bdf4ff13f174fe461ae4fe31d0b4fe2b4ad4fce385c4fc2c73f4f9b58fd4f8361d94f6ec1b74f6d14b64f56601e4f3dc68f4f3155844f2f8ef04f2364024f1a640e4ee0a3f94ec40e8a4eb8a3384ea4752f
  | 7, 13 => 0x5a25d2055a1bef285a04736659fde2ca59cf5cdb59b96e7759aaf6c45999037659918110598bd127596704bc595a8fb5593190ac58c271c258b6388d587f1ea1587d30345867eba65821f3d65810bbf35801c42a580195ae57fe302e57d5f08357b392b1579f2e0e577cac46577b60b057725e56575a4205575895045744d1d6572b1cb7571ac8f057105f8757070c4f56c64e4356b3e7e056b389355676f0ec566cf69f566cd1dc56650c9956563480563cbfc7563011c7560ede9a55e5f96d55d15a3455cc635b557df27e556ef3b355681191555b6abc55440f9954ff352254fc33d354c5c3a154afdd6d54941df65473c18d5471611c54703996546fb41b
  | 7, 14 => 0x5fc5e48b5fc39fa05fbf91bb5f9e964f5f93d1ef5f5fcfd65f57bf115f3041385f24d4995f19dd415efdb0f25ef2d4775ef28c9d5e91c3d35e21f32a5e211d315e087dba5e0501665dfd2e695ddd22a35ddd122b5dcbf7145d96b1bc5d8215b45d7a934e5d6d77b55d448e255d3864b65d378f395d342b2c5cc31b125cb9cc0e5c9fd26a5c6f06355c4483305c2afb815c1b0dd65c09abb45bff5dc45bf9ce315beec3b25beaa7ec5bd7019d5bc1c96e5bb8ca865bb510a95ba8fc525b71ce475b7021465b5bdba75b4a2c2d5b472efa5b2f385c5b2601d15b1e81915af9d14a5ae63bb05ad2b60c5aa5e8765a9e76eb5a9addfb5a3f1ea55a2c7f715a2ad270
  | 7, 15 => 0x66a7d9e9669d7bca668c1d896681a9d266504a69662d4d646609230866076d526604f7c466028f3c65f834e665a3f96a65a24d6f6566451d6548fcf36546d6d4653a98bc65296b2c6526cf0a65148ae76508fb096501af0364e7d4c564e4a61b64cfb05664ccd9fd6491f549647e3e52646f49c66401096263fa580763f6989a63224101631af7e963173901630a18df62f2ad8e62e1516562d1bbfe6289c89c6283a056625000bf6236c44d6214d49561c4ca0961ba7c1961a30234615feab5614187b86137a5486134f11b612b78a9612176f46107235260fee28360da198d60b4ef9f60ae44c560ad96c660a8e30b6067bf51602730d0601628c45fe8db15
  | 7, 16 => 0x6ce454806cba7e566caf56a56cadcb4a6ca2f2a26ca1e6526c864e986c8448876c7766d76c5355276c51a8266c4292896c1996f76c11d7556bf508ef6b9178b06b7eab7d6b34f9f16b1610486b12ba756b04d06c6b03f0276af397156ac05b686ab5e7476a91573a6a8fa54c6a6472616a60e7ed6a395ca76a3944746a37df896a31dc946a2f34806a2a681b69e78fee69840b4f698375266974e50a692016786907a0e268f7369c68f5899b68f20d4768c9207468afb552687ffb5a6821de06681828b068174c6367f50e0767dfa940676af8876763b812670e1cb86700025a66fc8cd366f141da66f00f7066e9484066e53e0866e3910766b9bbb666b227d9
  | 7, 17 => 0x72e898f472d33a1172b66a12729ec805725cb801722e46e5721c326772087b7072045d5271ee1d667199e6aa718d988e71865e3971809d01716ac3be713b16857116ec2971153f2870e818fb70da39ce70bf0e7c70abd6ca708f8134708c04e070607915705d82bc705bd5bb703f3eb4703d20ac7005c00d6fe18a426fd48e2f6fcf919b6fbe69386fbcbc376fb99b076fb1d58c6fb0790f6f669a066f34b5376f11c6f56f10b4086f0d31046ef2780a6ed12c216ec6e9996eb3f09e6eabb4126e9fc14b6e997a446e94f23d6e93a4626e7d88a06e6c0d696e57fb536e3170506e295eb96e1f126a6def1a866de90e2d6de78ef06db22c1b6db07f1a6cf2899a
  | 7, 18 => 0x796ce1dc793ddecd7938e2397929a61479269ed07918179b78ddd36878cfeaa478c5d11c78af36c178a437e7789757187887574278804a33787a04a6786ac26e77f5cd5477eb28e977d838fe77cacf2077c399c5778dfa277780c70b77808246776a2bd97756b3d077235fb076f60c5376f2570576a42ad476a07adf769aab27768856e2768628ac767c4a657678ce5c7655c9c1761e3c1675d3217675ae762f75ad674975517b827550630f754a76b375220ce474ffc07c74c34c0c746eb09574262cd6740d225973ec8ea573eb9fbf73a2ad457395e601738459b97372886073631c917321822a7318b350730c33417300c12772fb49e772f9c64672e91992
  | 7, 19 => 0x7f48c0817f29413b7f0d5c5f7ebd748f7e4275977e1cc0b37e1641fe7e15482a7e0913087e01dd267deab6337ddea6b47ddce77d7dda7ac37dd76e347dbea5f77da3ab0a7d2177ed7d1b52c67d16a8c67d0aeaf37cf299247caee35a7c98561c7c8e66227c6de0167c6316e47c5a822b7c51e9927c4de4f57c315e367bf5e21c7bd4fcb57ba719f27b9c8d817b7562417b6994847b3c80897b35e3317b2f45fd7b2d98fc7b2246947b205a2c7b1716597b1569587b0c71ee7af6e92c7ae2c92f7ad043247ace96237aa8781e7a9ebdb07a9af9cf7a94adbc7a939a467a58dc8c7a33cbf27a280e457a18cae879f3d53f79f31e1879bc33b479a5d242797f781b
  | 7, 20 => 0x86abc49f86a6bff6868e9052868ac88b865fd64586543c5d864e45d28647bd1d8639e87185b558cd85ab29b385a16367859960f18597b3f0858b455485325e8684a2a9738496e31e848f9194847892e48462995284554d61842f35f48429fe238411c8bc83e2b0338395fa128374db65836fb2f6836a57f883631c42835d25dd82f8a7a782c7909582af60f182688dbc8266625e82649a208259ad8b824d892a82483f67822b9d0b8215a08081fef433813c9f31813af23080dbab6280b0623380a4b7f08096d1e3808509f28084036480761e00806bd0108064937e8059dc058056f254804fcc118040ebe58021e16480174aec7fb69e797f87c46d7f664396
  | 7, 21 => 0x8df27ec08de760898de12f728ddf58fc8dc931fe8db185918da15e9c8d906a3a8d38fc838d32f1478d31ab898d2a907c8d2891048d2739828d126c0d8cd964bb8cb4192a8c4392808c41e57f8c3ed3a78c29ab128c0003358bee0bd78b8c1a448b67249b8b240d1c8b1f3aef8aa8e5f58a99bfb08a344baf8a2be1b889fc154189d827e989a91f8f898c180c8973e9a4895e5123895177728949df09891a45a489085e8f88f3d1a288f0527d88eecc6488dc4f8288d4e9c98896af0c885a80428858d3418850a225884e307c884a06e78822531b880d14e0880cee8687ef607b8799327c875d544f875bae16874670d28746381b872c47f88702df3686b6a260
  | 7, 22 => 0x9441725a93ff3e4593fd66db93dbdd1893da54a193d1fa3b93c3a2ab938c263b93410d0d933652cc932d561693092bba93077eb99303171f92d2610392cbdb9a92b8edad92addc809274984b9254013c91e6006d91d10b0191b43b4191a2186d91a06b6c919a97cf91945fd9918e211c9162d22f9126fbd29113a2ba9110daea910f41c690fb7e4b90faa97290f0952e90de1d3b90c20f4b90a411af90a264ae9079741d901c17b59001168c8ffa59268ff2cada8fe15a178fd08eb88f7062738f599bbe8f4c2bd98f4736618f0d1f5a8eef412e8ed7b53c8eced4328ec5d16a8ebddac68e999fa78e9183138e6aeefe8e65e8808e441ff08e0bc07a8df2c825
  | 7, 23 => 0x9aa176529a8db0ae9a71029c9a63a1d99a5d01ff9a552cae9a53094c9a3c17a69a1ae87b99f3d26399d39a8b99a96ef6999572f69979e3b99969f8b99964da9a995eda82993a63059939ddbc9907b8ee98f6b6c898e5c7fa98d5e95c9886f9ef987b95bc983c5c47981f8bc4981c1dba97fff7a597e1972497dbfc7c97c2547497be88cd97bb0c7997a1250b979656a29791c134975d36c2975b89c197558bde972a9ea59709c67596ec295d96bb734196b3bf0e96a425cb96845e39966c1a70966ae86f965daa899631d63d963086bf9614ba7095fc9fc695faf2c595d7360a95b7921b957fab219575994b95738f3a9539aad994f300b894b35c5a94520a27
  | 7, 24 => 0xa0ba5741a08d7b9ca03607f4a01da061a01590729ffb52999fe06cda9fd08e859fc1b3f69f7c7e829f73db939f5aee8e9f4f3b7b9f3b1ca49f365de99f2dd7079f0f90d99f0120089ef5815a9ef135449edd66de9ed2da6d9e9ddfd89e90a2069e85bb699e80a5b39e5c51569e5a14da9e522e459e46e2ae9e4535ad9e44d2389e3c8ef89de821ad9d94ea5e9d6308629d4cdf899d1992669d1299bd9cc20a7c9cb6e0b29ca0039b9c9763979c975c789c96a6b49c8f244e9c6edd639c6c5b109c663a479c542b6c9c1b8ba89c1267809c00885b9bd8a1b89bc877d49bab27c59b8fb2109b79574c9b0e5f319aff38ec9ae779929ad012f99ac265ae9abd2e65
  | 7, 25 => 0xa778ff00a7501816a7466edca736a0baa736751fa72c1fdaa72a5d85a728b084a7012062a6ff7361a6f71db0a6d67604a699e0a7a69833a6a67bea5ba65c7883a6478cf2a646a3d4a613cea2a5f12649a5e7331fa5df2d46a5b70c88a58839a3a544fc09a52e01a8a5112a3ca4a9a228a476667ba45d8df3a445b05fa4396397a437b696a4291be7a41cfef3a3fff08da3f671d0a3ea7307a3e7e7a7a3c6529da3a68649a39daa41a2d6218ba2d4b0bba2c6791ca2836283a279b444a2685d91a25e0fa1a24a42a3a21f608aa21406eba1d49452a1ce645fa1a8de0aa17419bfa1588327a14e09a6a147638ea1237ddaa0f7dba7a0dff563a0c97d86a0c6f477
  | 7, 26 => 0xadf88a58adf81484adede56aadc1bc9cadc0bf04adbfe1a6adbefb81adbe34a5ad78068bad686d26ad66c025ad4bf114ad49e388ad3a037dacc4bd5cacbd1471acb0f4eaac9d4b7eac8bff41ac5bd2c7ac564c50ac52b293ac2c6002ac2a84c5ac05a4c8abf7a0eaabe451f8abd1ae2fabc7603fabc3169aabbc48acab951a5aab88b128ab5dfb1eab392a54ab2b35feab15b541ab122ea8ab00c198aac9d32daac1d3c5aa5056b2aa331753a9e43a3ca9cc75e1a9be5ca7a9bb89b2a9ba76dca9979555a97f5ae8a97dade7a961a49ea94deda7a9479204a940e727a92d2baba92d13a9a881cff4a877353fa833ebf6a8069e47a7df69cca7a52599a793a2f8
  | 7, 27 => 0xb55bb435b5582c3eb54488cab530286ab500b7beb4f6d4e1b4b86120b4b13997b44640cdb4374c41b4098ec8b3d7dd0cb3881e8fb3839ff3b3121ee2b2df2d80b2de4f3db2d915e7b2b73e45b2b65ccfb2b0923cb2a1d77eb2789a5bb27856c8b25f9167b2115aa0b20e5746b1da3ee7b1d6f7a8b1b793b6b1b5e6b5b17be717b175098cb16a41a4b162a204b117a580b0fcf396b0ad722cb07e5a4db05d2e8fb0512fabb050b63ab02dfc91afbc9eafafbc9d27afbaf1aeafb0dd90afae8165afa095e0af8ac326af7c2f46af750a15af6debc9af2f93d3af2ac814af24759caf060a18aee092f6aed92be9aed77ee8aec2a81dae996afaae322b3fae25113b
  | 7, 28 => 0xbbe2090bbbc5da1cbbc3745abb887c7fbb77a7e4bb3418a8bb20315abaf2aa44baf0fd43bade83e6bace1b3bbacbf2a2ba7e2584ba50a5e2ba4e8a93ba4cdd92ba2102eeba0ae387b9cded57b9b0e6b0b951b987b94fde4eb94cd0e8b947cb6fb9375b9fb90213d8b8ec665fb8e379ffb8e36373b8e1ccfeb8dfe71fb8d0c4b4b8c3dad5b8c36772b8adcae5b89a4bd5b84bc6d0b846c6edb8328c42b82415ceb7c9759bb7ae08a2b7ad1ebbb754e947b739b4d9b72bea6ab710088cb70544a2b6ecb36bb6e659ccb6d16adfb6d0dfbbb6a0808bb6783b91b6717681b63e829db60e8ab9b60cddb8b608be74b5f54fdfb5f12616b5e91c9cb58526fbb57b861f
  | 7, 29 => 0xc1e36010c19d24fac18604b2c17e92afc1609695c15ab574c14a74a5c1498822c1417b0cc132c639c1289d7ac12883b1c1031900c0fb969ac0f35f99c0eda9cac0ec9831c0c99b53c0b3447cc07bc497c0684832c049af93bff03c62bfee87bcbfdc2143bfd91259bfd37632bfa49075bf9ff279bf9e4578bf83f7c1bf7ad17dbf6b8354bf6b63e0bf6134c6bf16cc31beb18fb5bea16afebe4a9776be3befbebe3080c9bdfa4dd2bdf972cbbdcde662bdcc3961bdc78934bdbc371ebda6d551bd9e58f2bd816734bd71a336bd67066dbd2f0dafbd166e26bcf1787dbce80808bcaeb2babc6486b8bc53f60abc405162bc3f81febc0d280cbbfa41b6bbf0f2a6
  | 7, 30 => 0xc7383d11c737093cc70369cdc694e9fcc67ed741c66a243dc66834e2c65ac91bc64ed787c637b3b9c627700cc61fa058c61f94d5c5fefeb5c5fd51b4c5ce7ccec5ce5269c5c6048cc5afa08ac5ab5ab7c59b4121c57678aac56bbaf4c56630fac537b917c53386e3c526a1a9c51195efc50cc24dc4e97dd7c4ce538dc4cca68cc4a27a40c47e3942c45af3f8c4552337c3fafc31c3ede37cc3eaac78c38904b7c38757b6c3418c63c33e8f23c3360aadc3246cf4c306bda2c2dfd697c2d18c7bc2b93408c2b11c0dc2ac96d2c295c503c292d9e1c292ce2bc28af4dcc27469e5c25ee56dc25dd3c5c2536500c2368e1ac2119773c1ef4465c1e76144c1e6d52b
  | 7, 31 => 0xccf20270ccb0237dccab148ccc9c318dcc88d239cc731093cc669e25cc620c76cc496e56cc478247cc3dd6abcc2d2ebecc15e770cbedf5bbcbc5e90bcbbda1ebcb82671bcb80df74cb761153cb582380cb56767fcb214f4fcb1b72d4cb176c72cb034330cae30c34cabc6ffbcaaacbaaca78034cca66c02bca5cb037ca4884d2ca3efc4eca18c396c9dbe0cfc997652ac994b0ecc98068b9c97cfafcc955681dc945605bc91f10f5c909674cc8f9ad78c8ca003fc8c84686c8b64216c8b49515c8958e33c8858df7c8677298c861f688c8605c18c85c2247c854c46dc84f59bdc84a9a33c83e3575c820d431c81f2730c812f895c800b15fc7d6f5bac738b63d
  | 7, 32 => 0xd2bdc401d2b03036d29bd30dd28a48fcd275bea4d260198fd24ed1dcd234f3ead22da76ad202a09cd1a91410d17678aed17590e0d17164efd168923cd14c61b5d130158dd127e10ed126340dd11d97c3d11d07a5d11341d5d11194d4d10a9143d0f9b3c2d0f8e240d0af28cfd06cba6bd05c9b48d04e8caed045cd86d02833bad01640fcd0100f4bd008803ed00209e6cfeac9e9cfc44362cfb91ec9cf6d9d2ecf4d4a37cf407144cf03fb04cf007eb0cefcf6b9ced100d5ceaf5402ce85770ace71ff8fce70cbbace4e1258ce44f224ce21b05ace16b383cdf7e459cde70b48cdb60cafcd97494dcd7581b5cd679067cd3d5fe9cd368637cd2dcdf1cd092c9e
  | 7, 33 => 0xd8b3a6c1d8ab8c6dd846ad19d8444f58d8236edfd818a4a0d8083958d800ca4ad7ff1d49d7e235f8d7c464a3d7c0e84fd7b762f6d7a57b10d76134f7d74b9fccd72c8f8dd72631afd723b091d71006a7d6cf9d79d6a942bbd6711ffdd66f72fcd66a4724d633f60ad623d629d61e9a62d606e056d6037abbd600ba5dd5fe0f03d5d00441d5c87293d5b26c0fd5858dc8d5810646d57f5945d5723b89d56132d8d52a6721d5221d85d4d97a80d4a2d1cdd4a27a0dd46da0e1d466244cd460756dd43ee6d4d43a5ca1d42dbc0fd42cda16d40d082cd409145fd3dcceafd3d7d611d3bef083d3a9dd76d3984e2ad3628d8ed35c8135d3437d4fd2f4a8c9d2f06e18
  | 7, 34 => 0xdff0c459dfe41a30df9914e2df565032df48d121df2ab0c3df281c36deea97d0deda4799ded644f6decf7adbdebaf748de8d753ade8b973fde514670de50faa1de4f996fde0c226bde096a95dddeab97dda7b50cdda07e1adda05a53dd8ea42add7acd79dd749ccbdd6ea5dadd455094dd1950dedd1270ebdd12088cdc9f5b07dc8abbcedc7f5a22dc68b887dc3e8f5edc2fbf57dc198727dc185a64dbef145fdbbbd8b2dbb49797db8b9fa6db817f50db60e298db48fb73db2d59dedb20832eda39067eda208f12da1b93c2d9ec8cf9d9e84218d9d3ab74d9c529f5d9bea2ced969bdaed9653f2fd9541a87d95125ffd92f797bd8ca2c7fd8c31f4cd8c02ba6
  | 7, 35 => 0xe73c13c8e70ad061e694b9d1e67bc189e6783914e676e192e6753491e6733c80e603d098e603a465e5e99108e5e8cc9de5dd8716e5d3c32de5adabfde5abbc3ae5a54dede54b256de4e0213ce4d7559fe4d0d922e4b6ccabe491634be485ba91e45caeaee44b8c35e3fe676ce3d9d697e3a2571ce388ab73e3784443e353efe6e329c42fe2f55891e2edd62be2dbfd61e2a785dae2a40986e29433f2e293de15e23e7474e23cc773e23a58aee238abade22c6feae2225662e200fd49e1e899f6e1db0a1ce18e4544e182e072e16d110ee13de105e13c0a65e123dac1e0f8803fe0f59938e0dd078ce0958d46e0860f6ce05786c3e02fe6a6e02ea024e01c9ac7
  | 7, 36 => 0xecda214aeccc383cecb0f16cec953893ec93cc24ec7cfe26ec7b5125ec6d1331ec5726c9ec1a5c24ec1a55b1ec007132ebf8487beba62559eba35667eb8d1f50eb7388ebeb477ce2eb31f22aead661aceac73b67eabc3fd0eab89a10ea87cdc4ea86bbddea5c4ebeea4dbb54ea2c7e8aea0dd1faea053826e9fc7404e9f35729e9e44460e9d6bf0ce9d2a346e9c8c069e99d712be99abfefe98c43d9e984dd6de96eb876e96612c8e95de944e9310227e92f5526e9061e23e8bdf12de8b96856e88de3d0e875cb50e8439837e83f33b2e83190e8e8314373e7e61875e7e545a2e7d97a98e7d186bee7bf7392e7ab016fe7962871e776ca17e7627b59e759c3af
  | 7, 37 => 0xf3f11e62f3e29ea7f3c522d2f3c0adb3f3b3e885f3aafd0ef3a3e26ef36e88c4f3643e79f35ad1cdf2c866d9f28e22a6f2713c5bf270447af264f621f25056e8f2467e6df1ee5b8bf19ff405f180fe26f16413b5f14c2303f1116d86f0f5b7c2f0eb88a8f0d78ce2f0c94cbff0befecff0b3f493f0af8180f0a4b23ff05a6807f0497d27f02e46a4f009cd38f008d9a9effe0a6fefc495ccefc2e8cbefc171bdefb97255ef8f0254ef2ead6ceec41471ee6744aaee655024ee3e41afee330f85ee1f48c2ee0f2c2aee0cd4b3ee0badebedbf1e98edb5ee6dedb54efbedb4ffc6edb1d2a7ed9e5d65ed8889f2ed784389ed755617ed6850e4ed5dcd7aecdbce4b
  | 7, 38 => 0xf9f6ba5df9deadd5f9b2cd53f9a492cff94afaa9f9494da8f93ef24ef93ddf5df92eead1f92d13fef928661ef915f022f8d54773f8cce7b9f8c94348f884a177f8720e51f8534844f8333437f7f624edf7f4781ff7e68bdcf7cea0c2f7c4f1aef7bb82e7f7aedcd5f7ae3510f77d9447f766e720f75ce064f737c9bdf7361cbcf727ae49f7168a5cf6be1b59f6a6a6fdf694b99ef61f19a7f5ff47bdf5f49226f59ee7a4f554cd1ff5353541f52def05f51b9b1bf4f61812f4e3d6c4f4df953bf4ceb81cf4c76597f4a87c20f494a606f48dc47df4809262f47c8197f47418e3f469caf3f4668ef8f4328f65f427337bf425906ef41e0e08f41548bef3ff4328
  | 7, 39 => 0xffed5e5cffe836c7ffdf9f6affd52eb8ffc39132ffa9fa39ffa8cb86ff958801ff8e5b83ff713fb6ff68985bff49b02fff3d0c90ff3a73d5ff0e5f39ff083842fed634b2fed01455fecbb93dfec60661fec558c0fe499c0dfe0a99f5fdac0e7dfd3b8b21fce4730cfcb48e90fc792c06fc5978d2fc16a82bfc09642efbde1376fbac0ab0fb9fd784fb763187fb3c0fc5fb357003fb21b90cfb10c087faff9335faf8861afaecee6ffaa06856fa9dd2c1fa6d2ca9fa368ee9
  | 8, 0 => 0xf3ad1d20f0eb80d0ebf39420dcb36fc0dadfa5a0d8df5e50d7d6c860d3268a60c773f860c5d09e50c51f0e90c3965cf0bfe0a830b8bc3500b66c6c60b179fc80b0609310abeb7b10ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609c00ece099d4100092d7b5908f35af2084ce464082f42f207c4f17b074f5184072f7f9a072b44210703f3cf06f85203069910f8068504fc0632ec6406313f6305576b5804a55b44048b09aa04782a16039fa6b5034fb32f0335e21d030b9f2e02c61e3b02b2e7c002b1b26b029f3d03024505f0019e540101556713011ae94c00dcd76100cfb35b00c2c4c70028e6e600274461
  | 8, 1 => 0x1bfa5e071b7a5e6c1b458e0c1afe2ed51acd78dd1ab26ac11ab0bdc01a8a871e1a69146e1a3c9bce19adf71319629407190c087619056fde18f6971718d249fc17beeb92179e9253177f261c16fa6d0e168f19c115ecdf7b155cd01c155b231b1526407d14e4c63814a557e01480623713f2b34813e213d413e066d313e03d4013b9b29913a0aeff1398ef5013741cbf136e7e0313525e14133beb4813172ba71306919e12afea60127e084312125046120d0f3e12034bf411f2fca411afeca811aa665d11a74fbc1173bdde117210dd1149201a1134d98b10cf47f7105fae6e100673930ff72b020fd78a7a0fc3b1df0f8b0a810f5b4b4d0f597a970f43a3cf
  | 8, 2 => 0x28e43b1e28d33cda286ba29d28501ec7283e128927b71d74279ef9052770017727335ae826e916e926e769e8263c19f42629e4ba2617efd52603f20d25ece7b725eb3ab625b09a142592bbe82591e646258b0893254a64ef25050bbd24582c842433e4f4242898c823d66c0123d4433c2386ef39237cdf75230d28dd22e70d3a22e5603922cbe4a5224ab559224067692192b39b216a7a5e213adaef211ed87820fe59dd20d7c66920d53b2f20d44a15209a6c6e207f55312073dbac20413c611f62a8161f598dcd1f3737ef1ec5cdd51e1f0c7f1df557b81de9b2d51dca0a4a1d7eda631d6cc1251d6b14241d29cf891cf51ab41ceb37d71cca14431c4f9d40
  | 8, 3 => 0x34fa3e953415ef49340a2dc333fa8a6f33ec113e33c660013380ffa7330fd5ca32f7a62632d3b47832b0d2f13281b02f327bf053326090e23242a89b321af59831f8b32431a90883316461b0313616a930f8a76830ef0df930be63352efb36e42efa42272ee480802ecb0af82e8161812e5e87332e5ad0f42e4d59812df04a142de250752dc2dfc42d9c2f0a2d8fa4172d85324f2d5eedfb2d0125432ca599e42c76797b2c75d4d22c54b4db2c11e6672c05ae5b2bef5f272b7606152b6276682b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a7f57d22a709c152a4383fa2a2e847a2a23fcd82a134ad92a03bd0c29cf964b29c14690292cd5a028f77bf6
  | 8, 4 => 0x42a96605428f55044273a13c423154884210a9cf41dca50e416b83fa4129e34b4123d2d440bb7374404f1c0b404bf199403b100f400668273fb6052e3f6bf1183f236fb03ea9d6383e8e344a3e70b6583dd5d1c13db6d5af3d79f0be3d64d1663d09ae7a3d0801793ceb48163cd658e83c5b53ff3c5a87423c5548163bef7fd43b6409d33b6203c23b20111c3ac240543ac0c3fa3ab9038339def1f939d3396239d18c613969f3d6394fb8b4392c4c5d391d2efe38b5980338066d96379bce5137839df337599ab23758d8c136c21e2336b8da2f36703f8936652eb036650291360eea82360b263135d682b2357b3705351f28e7351a71ab3517af4534fd8f94
  | 8, 5 => 0x52993f32529792315288adbf528778155214412e51b693ab4fd860234fb656414f8361d94f3dc68f4f23b3f54ef8d9b44ddd2f934d8b8bdc4c976bcf4c439c554c3413564c197ce34beff0934ba432784b7de2204b1f15314afeb5044ae9bb874982a83a4979bcf2490f85aa48c49ed04884a17c48812873487a7262485d335648262bfc47b97a1f47aa8650479eb2bf4747e7a8473ca48047311ff74729fcca4719203d467d24f3466ebc01465f8381462e36a1460f732745d30e8d45c7f05645c4a49d4553225e454ab35b451c491b451b37f944a1f912449bf73f4464ac9d443d19be4424224d440be7e0440a3adf43ef3faf43ce3f714340ea8c431145a4
  | 8, 6 => 0x5f0070025efc72495efb95e65ee1b02f5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5df356535df314645d7a22bc5d5a6afc5d2251fb5d220a4f5cf92bd15ccd19515cc31b125c99a7b05c84385a5c19f3645c09abb45bd7019d5bb510a95b94ae005b9300ff5b104e755abc8ed05aa362225a659f515a5db14f5a3189ca5a2c7f715a2ad2705a126cd75a10bfd65a07587a59ae26245975dd8458afec955886daca58627f1a582c6ced57fe302e57f54dac57273c375709eed656dea97556dcfc7456bc14ea5627727b561f193b55b0691a55802c59555817c954b439e8547a381d5471611c546fb41b53f2a6e152f4ce4052c7434052b0a2c6
  | 8, 7 => 0x6d58edfc6d097f346c6fb5386c53776b6c3fb0cc6c2af9786c21c35c6bd100ab6b6945db6ab6de616ab65cf36aad1ab56aa615616a9e97986a98c82a6a971b2969a020e9699823836990f250698745fb689a8b936820446d67c38335679d2e7c670c27f966b9bbb666a00faf668492776633c4bb65a3f96a65a071736589e6d06548fcf365386bc565141a55650d018564ea79b1648b31c7640b0b2163e0daa363ce40ab637cf86f6341849a632cf89862ece91062e4a82462e1516562df2e226256236e61f8a7b861c4ca0961aab76f61705634615feab561437d3a612176f4611f4c956119ebcc60de9ed7606bdc575fe8db155fbbd8765f42f66a5f0aed52
  | 8, 8 => 0x7947844078ddd36878dc2667789c2ad6781bbe8877f911f877a9b5ef7780824677666fac7761408c7719b25a771805597703944876f5200b76ccd5727656ba3b763302ef76104223760a403575d9148e75ae762f75a33844757993917546e97a7524f88675001a6b74b982d1749a9120744b2fc67433b9e77432ac4a74202eff73f2d57473d6544573c806ee739aba4d733d97b772f0848b72d33a1172b23c1772b08f16723112c2722f1a60716e180b70c409cc709f29e0709007b3706ee5426ff842d26fed42076fe72bac6efb5b9c6ecdba586ec6e9996e9f6f316e6463096e6019a66def1a866ddf9bf86ddf391b6dd00a476dc9ac696db13d6a6d7021b1
  | 8, 9 => 0x85a5fba6855fe17684c7ef0684554d618429fe238418d0d18379858d8338b34d8335bccb82bdd06b82af41db82912c538160916380ffc97880f8674380f2af9380bf2f298096d1e380761e008059a2528040ebe5800163fe7fe33ba27fd0a08c7fb76cb07faddb687f4caa8d7f3218677f19460a7f1449e07f07cb617ee18e567edfe1557eb1fcf27e439ce07e29b6107e29734e7e22d36f7ddf8e827dbe67387cd1c3137caee35a7cacc4a47c5b23ec7c5139427c29ac4f7be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af79eed83c79eac4a479e8677d79e4cdcf796de2c7
  | 8, 10 => 0x93ef512a93bc1949931d62d0925f47ca924c0e4492251e7691ea826391b43b419193bfe8916cbbed913ca0a890f3b9b090bff9e990bdf75290bb5efa904481bd9016997d90063eec8ff294fe8fe15a178f7e85b78f7d2c1b8f0d1f5a8e51afca8d9263128d8d8c8c8d7d2b808d6196138d3fc2168c39ef2c8bf9ac1f8bd8affb8bd5dd3d8b46ae338b44b64e8b313f378b240d1c8af104c38ad60a1f8abc432d8a59084f8a31c0758a2e6d0189bf6639897f98c8896c6154891d8b73890870db88f3d1a288d9bf08887fc317887d9a7e8836d176878f7c00873e4523873abcfc873a7812869920c38679d8ee863e8dca85f541f485f394f385e9baae85ac8cf9
  | 8, 11 => 0xa1c2e01da1798e48a1227608a11191f4a0996627a08c4c90a08a9f8fa0580e3aa01ea3699fe86e8d9fdffdca9f9d36f59f7083209ee876949e7fde839e57715f9e3da5289ddc40279d99e6009d7dd3be9d5b548d9d4e86f59d4346a79cc887c49c975c789c702a6a9c35912b9b6022589b2729919af4a6149ad012f99ace65f89ac5a49b9a74c3bf9a24df759a1f04419a1ae87b99f3538199e605dd99b0d3c299563c299953801d98ede31198e75f9c98d6290598a02c339856c76d980b9786973ed5bb973e1753971d1063971b78fa971576b39676bde99631d63d960e6f8095b644f095aafc0f95a94f0e956f33f79501a08594ba15be946db52f9462b9ff
  | 8, 12 => 0xade1302badb40031ada8e087ad3efc7bacfa78fdace34454ac857047ac0707d9ac040c56ac03c689ac004ad6abfe9dd5abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab80dad7ab623f55ab5143c1ab24231eaaf8f363aaab0016aa83b7faa9fe99aea9dcb0daa8fc6209a8b166afa8a06769a89c5e09a87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7a52599a7325707a6cad64ca69ea38aa6478cf2a6233895a6132c8fa5e1048ba5b90342a5979a20a53e5d47a4df6420a4bc5e18a493f4f9a46ebd41a46d1040a45d8df3a4396397a437b696a34944c9a2dc573ea2bcd0bba2b5914ca2856c09a2685d91a250b03aa22ad984a1f93924
  | 8, 13 => 0xbda79e73bd29a123bceb6dddbc61b383bc0d280cbbfe3380bbd8456ebb314856baf6b536ba926bc4ba7e2584ba6412eaba5dd02cba193071ba0fad65b9dbbcf5b9b6b765b94a71c2b917cd8fb8c3dad5b8a6039ab82415ceb7f3667ab777c4cfb7304f88b6e81122b6b9fdb8b6b87180b6ad522db64c94f2b6074455b5fea94eb4c678f3b4bc9425b43e4dd5b428e0a8b398956eb38e477eb38388a0b36f1e86b3491b5db3294770b2fefee4b2eae545b2d915e7b2c58594b2c3d893b288bb04b2840b19b1e4d48fb1b9b89cb1b2272ab1b07a29b1935d20b12b8a76b0ba412eafe6373aafb0dd90afb0ccd5af18598aaedf1bd4aed3962eae42d19aadeac070
  | 8, 14 => 0xcb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944ca78034cca6f605dca61dc07c9d64155c997652ac95ae30ec9544dabc93813c2c8f9ad78c8df9adec8ca003fc88e04d1c85c2247c8056c20c78ef939c705df31c6baaf4ac5c05a0ac5abd77cc5abd254c57e8c6bc57678aac56e85b2c541960cc4fea445c4c3a943c4724e40c41d1915c4068671c404d970c401c7bcc3fbbc62c3cac511c3b48228c397ce49c35c2706c33e8f23c31a71ffc29e68eec292d9e1c24a4dcbc22f99e2c2054b3fc1c961a3c1c7c6d9c1a17268c18d666cc1666d39c162c2b1c1162fb5c0ded9e4c01f313fc004294ebe9151c1be3cff8dbe33af47be137c31bdbc371ebdadf2e6
  | 8, 15 => 0xd95c10dbd92f797bd909a4cbd8bf007fd8a058a1d863f1f0d86244efd833a1aad76b586dd7575791d744e4e4d72c1efbd70629ebd702bf77d64c5e49d6069045d5e16ecbd5a17579d56e1b5dd54dbb4ed54d50f2d544fd3ed513ef94d4f48d21d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3dcceafd3c2bc15d3770f2dd3261dd9d303e22ad2ef6187d2ef3c3dd292fa8ed271b2e9d258d557d22da76ad2239776d18f0176d134612bd0c5d5bfd08ef8b3d0198869d01640fccfe6e6c3cf7e006acf2bfc21cecdbb2dce21b05ace092ae1ce077de0cd996ed9cd8669b3cd75390ecd3d5fe9ccf611f9cc9d3fa7cc498e70cc48fdc4cbc2a3a1cb9ed109
  | 8, 16 => 0xe7a23e5ee79942e3e7919837e7484ecae646e807e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59728e6e548998ee5439b84e4fa4eb6e4f1973be4ee52bee48cb912e48b24f7e4491768e3e7eb29e3db6be9e3ba066ae2b31bb3e28d7487e2699555e24d3f82e1daa23be18cd7c5e17f6a1ee15a8946e145aa89e11b01c6e0839152e052c65fdffc3c88dff6d8e6dfdf8bdfdfdbee33df995cf2df7e4a35df752a01df6958f2df632782df333469df281c36deea97d0ded08536ddcd7784dd836026dd2676c2dcdb46dbdcae7700dba8f6f6db9cc1d4db8f2f5ddb34880bdb1f1e4fdb1011a3dac79d07da4257a3da40aaa2da3bba91d980a4dad965f631
  | 8, 17 => 0xf4afca68f4ae1d67f4a87c20f45aea18f43ab31cf425906ef41e0e08f3f7ad9df2d80fa1f2d2750bf2cdd8a2f2becd6af2b86089f2a3282df2a17b2cf29d48ebf28e22a6f284aa95f2721ab8f2355aabf2301733f1c13b9ff1b3c92ff16dda4df1551f9cf0fa02bdf0ca0198f0c94cbff0787967f02010b5f00a7f76ef8f5aa1ef602a22ef56e089ef463ff4ef20aaeeeef680fbee9ef714ee5c5056ee43f5cfee42a8c8edaebc5ded4cb68ced235708ec628b55ec02065ceb9a0147eb6e52dfeb693e5beb5d2db6eb3a2a73eb387d72eabc3fd0ea804462ea5ac554e9f35729e9ece1f0e98519f3e955a311e9310227e92f5526e815afe5e7b46f4be7ab016f
  | 8, 18 => 0xffa59132ff958801ff8781e4fea82cddfe9888c1fe4a5a22fe1aa226fe02d276fdcbb131fd8f0165fd7c02acfcfd74c7fcd07d12fc959272fc481500fbec77adfbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382fb357003fb21b90cfb10db2cfa3b72c5f9499722f891dd94f886cad6f7c4f1aef7705476f6e3b16bf6b1a46cf60a30a3f5fca222f5d3bbf2f5d284e5f5b7f4c5f589f083f4e5aef1f4c26ffb
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35ac004ad6abfe9dd5aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d52b0a2c64d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 9, 1 => 0xfbec77adfbb07c3f
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f00000000000000000ffffff00ffff0000ff00ff0000000000ffffff00ffff0000ffffff00ffff0000aaaaaaaaaaaaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffcc00cc000000000000000000ffffff00ffff00000000000000000000
  | 0, 1 => 0xffffffff00000000ffffffffffffffff00000000ffffffff00000000cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00cc00cc00cc00cc00ffffffff000000000000000000000000ffff0000ffff00000000000000000000ffffffffffffffff0000000000000000ffffffffcc00cc00ffffffffcc00cc00
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffffffff0000ffffffffffff0000ffffff00cc00cc00ffffff00cc00cc00ff00ff00cc00cc00ff00ff0000000000ffaaffaaeeaaeeaa0000000000000000ffff0000ffff0000ffff0000ffff0000ff00ff00cc00cc00ff00ff00cc00cc00f0a0f0a0e0a0e0a0f0a0f0a0e0a0e0a0
  | 0, 3 => 0xf5f0f5f1f5f1f5f0f5f0f5f1f5f1f5fff00ff00cc00cc00000000000000000055555555555555555555555555555555ff00ff0000000000ff00ff00000000000000000033ff33ff0000000033ff33ffff00ff00f000f000ff00ff00f000f000ffffffffcc00c000ffffffffcc00c000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 4 => 0xf0a0f0a0e0a0e0a0f000f000c000c000f0a0f0a0e0a0e0a0e0a0e0a0e0a0e0a0000000ff0000ffff000000ff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0a0f0a0e0a0e0a000000000000000000000000000000000ffffffffffffffffffa0ffa0a0a0a0a0ffa0ffa0a0a0a0a0ff00ff00cc00c000ff00ff00cc00c000
  | 0, 5 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0aaaaaaaaaaaaaaaaaaaaaaaa88888888ffffffffcccccccc0000000000000000ccccc0c0ccccc0c0cccc0000cccc0000ffffffffff000000ffffffffff000000ffffffffccccccccffffffffccccccccffffff00ffffff00ffffff00ffffff000000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0xcccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ccccccccccccccccccccccccccccccccff00ff00ff00ff000000000000000000a0a0a0a0a0a0a0a00000000000000000
  | 0, 7 => 0xcccccccccccccccc0000000000000000ffffffff00000000ffffffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000ffffffff00000000ffff000000000000ffa0ffa0eca0eca0ffa0ffa0eca0eca0
  | 0, 8 => 0xfffff0f0f0f0f0f00000000000000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000ffffffff00000000aaaaaaaa000000003333333333333333fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0ff00ff00cc00cc00ff00ff00ff00ff0000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 9 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccc0c0c0c0c0c0c0c00f0f0f0f0f0f0f0fffffffffffffffffffffffffcccccccccccccccccccccccc00ff00ff00ff00ffffffffffffffffffcc00cc00cc00cc000000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 10 => 0x88888888888888888888888888888888eeeeeeeeeeeeeeee0000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff55ff55dd55dd55ff55ff55dd55dd5500000000ffffffffffffffffffffffffffffffff00000000cccccccc00000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffff0000ffff0000cccc0000cccc0000
  | 0, 11 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ccccccccccccc0c0ccccccccccccc0c0f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000f000f000f000f000f000f000f000f000fff0fff0fff0fff00000000000000000ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0ffffffffffffffff
  | 0, 12 => 0xffffffffaaaaaaaa0000000000000000ffff0000ffff0000ff000000cc0000005555555555555555fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f0000000ff00ff33ff33ff00ff00ff33ff33ff33333333333333333333333333333333ffff0000cccc0000ffff0000cccc0000
  | 0, 13 => 0xaa55aa55aa55aa55aa55aa55aa55aa55ffffffff00000000ff00ff0000000000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaff00ff00cc00cc00ffffffffffffffffffff0000fcfc0000ffff0000fcfc0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ff00ff00ff00f000ff00ff00ff00f000aaaaaaaa00000000aaaaaaaa00000000
  | 0, 14 => 0xeeaaeeaaeeaaeeaa0000000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffccccccccffffffff00000000aaaaaaaaaaaaaaaa8888888888888888cccccccc00000000cccccccc00000000ffff0000ffff0000f0f00000f0f00000ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 15 => 0xffff0000ffff0000ff000000ff000000fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a05f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffffff0f0ccccc0c0fffff0f0ccccc0c0fffff0f0fffff0f00000000000000000aaaaaaaaaaaaaaaaaaaaaaaa000000000000000033333333ffffffffffffffff
  | 1, 0 => 0xffffffffeeeeeeee0000000000000000ffff0000ffff0000aaaa0000aaaa0000ffaaffaaeeaaeeaaff00ff00cc00cc00ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ffffffffff00ff000000000000000000ffaaffaaeeaaeeaaeeaaeeaaeeaaeeaaf0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffff00ffffff000000000000000000
  | 1, 1 => 0xf00ff00ff00ff00ff00ff00ff00ff00fff00ff00ff00ff00aa00aa00aa00aa00a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0ffffffffccccc0c0ffffffffccccc0c0ffff000000000000ffff000000000000ffffffffffff00000000000000000000f0f0f0f0f0f0f0f0f000f000c000c000aaaaaaaa88888888aaaaaaaa88888888
  | 1, 2 => 0xaa00aa00aa00aa00aa00aa00aa00aa00ffaaffaaffaaffaa00000000000000000000ffff0000ffffffffffffffffffffffffffffccccccccaaaaaaaa88888888ff000000ff000000ff000000ff000000aaaaaaaa55555555aaaaaaaa55555555ccccc8c8ccccc8c8ccccc8c8ccccc8c8e0a0e0a0e0a0e0a00000000000000000
  | 1, 3 => 0xe0a0e0a0e0a0e0a0c000c000c000c000ffffaaaaffffaaaa000000000000000000000000ffffffff0000000000000000fffffffffcfcfcfc0000000000000000ffffff00ff00ff000000000000000000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffffff0000000000ffffff0000000000ffffffffccccccccf0f0f0f0c0c0c0c0
  | 1, 4 => 0xffffffffffffcccc000000000000000000ff00ff33ff33ff33ff33ff33ff33ffcccccccccccccccccccc0000cccc00001f5f1f5f1f5f1f5f1f5f1f5f1f5f1f5f50505050505050505050505050505050cccc3333cccc3333cccc3333cccc3333ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffff
  | 1, 5 => 0xaaaaaaaaaaaaaaaa5555555555555555f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cc00c000cc00c000cc00c000cc00c000aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0cc00ff00cc00cc00cc00ff00cc00cc00ff00ff00cc00cc00ffffffffccccccccf0f0f0f0f0f0f0f0f000f000f000f000
  | 1, 6 => 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888afafafafafafafafafafafafafafafafffffa0a0a0a0a0a0ffffa0a0a0a0a0a000ff00ff33ff33ff0000000000000000ffffffffccccccccffff0000cccc0000ffffcc00cc00cc00ffffcc00cc00cc00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 1, 7 => 0x33333f3f33333f3f33333f3f33333f3fc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a00000ffff0000ffff0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0cccccccccccccccc8888888888888888
  | 1, 8 => 0x550055115511550055005511551155ccccc0c0ccccc0c00000000000000000ff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0f0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cccccccccccccccc3333333333333333cccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000
  | 1, 9 => 0xa0a0a0a0a0a0a0a0fffffffffffffffffff0fff0f0f0f0f00000000000000000cc00cc00cc00cc00fffffffffffffffffafafafafafafafafafafafafafafafacccccccc33333333cccccccc33333333f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e09999999999999999999999999999999955555555555555550000000000000000
  | 1, 10 => 0xffffe0a0ffffe0a0ffffe0a0ffffe0a0fffffffff000f000fffffffff000f000ff0000ffff0000ffff0000ffff0000ffffffffff0000000000000000ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfc0000000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f
  | 1, 11 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffff0000eeee0000ffff0000eeee0000aaaaaaaaaaaaaaaaaa00aa0088008800aaaa5555aaaa5555aaaa5555aaaa5555fcf0fcf0cc00cc00fcf0fcf0cc00cc00aaa0aaa0a8a0a8a0aaa0aaa0a8a0a8a0fffffffffffff0f00000000000000000ffff0000ffff0000ffff0000cccc0000
  | 1, 12 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaffff0000ffff0000ffff5555ffff5555ff00ff00ff00ff00a000a000a000a00000ff00ff00ff00ff0000000000000000ffffffffffffffffffffffff0000000000000000333333330000000033333333
  | 1, 13 => 0xcccccccc00000000cccccccc0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acfcfcfcfcccccccccfcfcfcfccccccccffccffccccccccccffccffccccccccccffffffffffffffffff00ff00ff00ff0033003300330033003300330033003300ffffffffccccccccfffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 1, 14 => 0xffffccccccccccccffffccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff00000000ffffffff0000ffffccffccffccffccffccffccffccffccff33333333333333332222222222222222cccccc00cccccc00cccccc00cccccc00ffffffaaffffffaa000000000000000033333333333333330000000000000000
  | 1, 15 => 0x55505550555055505550555055505550ccccccccccccccccccccccccffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00ff00ff00ff00fffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 0 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000cccccccc000000000000000033ff33ff33ff33ff33ff33ff33ff33ff00000f0f00000f0f00000f0f00000f0fff00ff00ff00ff00ffccffccffccffccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffccffccffccffccffccffccffccffccffaaff00ffaaff00ffaaff00ffaaff00
  | 2, 1 => 0xff00ff00ff00ff00cc00cc00cc00cc000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaafafafafafafafaf000000000000000000ff00ff00ff00ff00aa00aa00aa00aaffff0000ffff0000ffffffffffff00000f000f000f000f000f000f000f000f00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 2, 2 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffff33333333ffffffff33333333eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaacc88cc88cc88cc88cc88cc88cc88cc88ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000ffffffff55555555ffffffffffffffffccccccccccccccccffffccccffffccccffffccccffffcccc
  | 2, 3 => 0xffaaffaaaaaaaaaaff00ff0000000000fff0fff0fff0fff0fff0fff0fff0fff0fff0ff00fff0ff00fff0ff00fff0ff00cc00cc00cc00cc00ccccccccccccccccffffffffaaaaaaaaffffffffaaaaaaaacccccccccccccccccc00cc00cc00cc00fcfcfcfccccccccc0000000000000000aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0
  | 2, 4 => 0xf0f0f0f0f0f0f0f0ffffff00ff00ff00ffffff00ff00ff00aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0afafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000ccccccccffffffff33333333333333333333333333ff33ff33ff33ff00000000000000000000f0f00000f0f00000f0f00000f0f0
  | 2, 5 => 0xeeeeeeeecccccccceeeeeeeecccccccceeaaeeaacc00cc00eeaaeeaacc00cc000f0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaa0000000033333333000000000000000033333030333330303333303033333030ff00ff00ff00cc00ff00ff00ff00cc00ffffff00ffffff00ff00ff00ff00ff00
  | 2, 6 => 0xccccccccccccccccffffccccffffccccff00f000ff00f000ff00f000ff00f000000000000000000000ff00ff00ff00ffaaa0aaa0a0a0a0a0aaa0aaa0a0a0a0a0cccccccccc00cc00cccccccccc00cc00333333333333333330303030303030301111111111111111111111111111111155555555505050505555555550505050
  | 2, 7 => 0x55555555555555555500550055005500ff33ff00ff33ff00ff33ff00ff33ff0000005555000055550000555500005555ffffffffccccccccffffffff88888888f0f0f0f0f0f0f0f0fafafafafafafafacccccccccccccccc8080808080808080ffffffff33003300ffffffff33003300f0f0f0f0f0f0f0f0c000c000c000c000
  | 2, 8 => 0x3030303030303030303030303030303ccccccccccccccccccccffffccccffffffff0000ffff0000ffffaaaaffffaaaaff00ff00ff33ff33ff00ff00ff33ff3300ff00ff0000000000ff00ff00000000ccccccccccccccccfcfcfcfcfcfcfcfcff00ff00ff00ff00fff0fff0fff0fff011551155115511551155115511551155
  | 2, 9 => 0xcccccfcfcccccfcfcccccfcfcccccfcfa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffccffffffccffffffccffffffcccccccccccc00cc00cc00cc00cc00cc00f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f100000000ffffffff00000000ffff0000a8a0a8a0a8a0a8a0a8a0a8a0a8a0a8a0
  | 2, 10 => 0xccffccffccffccffcccccccccccccccccccccc00cccccc00cc00cc00cc00cc00fff0fff0ccc0ccc0fff0fff0ccc0ccc0000000ff00ff00ff000000ff00ff00ffffffffffcc00cc00cc00cc00cc00cc00ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000
  | 2, 11 => 0xf5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0ffffffffff0f00000fffffffff0f00000ff00ff00ff00ff00ff55ff55ff55ff55ffffff00ffffff00ffff0000ffff0000fffffffffafafafafffffffffafafafa00003333000033330000333300003333cccccc00cc00cc00cccccc00cc00cc00
  | 2, 12 => 0xffff0000ffff0000aaaa0000aaaafffff0f0fffff0f0f0f0f0f0f0f0f0f0afafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf33333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff00aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeeca0eca0eca0eca0eca0eca0eca0eca0
  | 2, 13 => 0xfffffafafffffafafffffafafffffafaffff0000ffff0000ffffff00ffffff0000000000000000003333333333333333fffff0f0f0f0f0f0ffff00000000000000000000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffcc88cc88ffffffffcc88cc88ffffffffffffccccffffffffffffcccc
  | 2, 14 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f055555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaffffcccccccccccc00000000000000005f5f5f5f5f5f5f5f0000000000000000ffff0000ffff0000ffffccccffffccccff00ff00ff00ff00ffaaffaaffaaffaaffffffffccccccccffffffffcccc0000
  | 2, 15 => 0xccccccffccccccffccccccffccccccffffffffffcc00cc00ffffffff00000000000000000000000000000000ffffffffccccccccccccccccccffccffccffccffffffffffcccccc00ffffffffcccccc00f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffc0c0ffffc0c0ffffc0c0ffffc0c00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f000f000f000f00ffffffffccccccccffffffffc0c0c0c0fffffffff0f0f0f0ffffffff000000000000ffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000fffffffffcfcfcfcfffffffffcfcfcfcffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 1 => 0xffff0000ffff0000cc000000cc000000fffff0f0fffff0f0ffff0000ffff00000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c5555555555550000555555555555000000000000f0f0f0f000000000f0f0f0f0ccccccccccccccccffffffffccccccccccfcccfcccfcccfcccfcccfcccfcccfcffffaaaaaaaaaaaaffff000000000000
  | 3, 2 => 0xffffffff00000000ffffffffffff0000ffaaffaaaaaaaaaa0000000000000000cc00cc00cc00cc00ff00ff00ff00ff003333333333333333330033003300330000003333333333330000333333333333ffffff00ffffcc00ffffff00ffffcc00ffffffffccc0ccc0ffffffffccc0ccc033333333333333333333000033330000
  | 3, 3 => 0x3322332233223322332233223322332200ff00ff00cc00cc00ff00ff00cc00cc0000000000000000ffff0000ffff0000ffff0000ffff0000a0a00000a0a00000ffffffffccccccccffffffffcc00cc0011111111333333331111111133333333ff00ff00ff00ff00ff33ff33ff33ff33ccffccffccffccff0000000000000000
  | 3, 4 => 0xaaaaaaaaaaaaaaaaffffffffaaaaaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f0ffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffeeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 3, 5 => 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffffffffffffccccccccffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333aaaaaaaaaaaaaaaafafafafafafafafaffffffff00000000a0a0a0a000000000fcfcfcfcccccccccfcfcfcfccccccccc
  | 3, 6 => 0xff000000ff000000ff000000ff0033333333330033003333333333003300ffffffff00000000ffffffffaaaaaaaafffffffffff0fff00000000000000000cccccccccccccccceeeeeeeeeeeeeeee000000ff000000ff000000ff000000fffff0fff0fcf0fcf0fff0fff0fcf0fcf0ffaaffaacc88cc88ffaaffaacc88cc88
  | 3, 7 => 0xf000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0caeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae00000000ffffffff00000000f0f0f0f0aaaaaaaaaaaaaaaa880088008800880000000000ffffffff00000000ff00ff00ff00ff00fc00fc00ff00ff00fc00fc00f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0
  | 3, 8 => 0xafaaafaaafaaafaaafaaafaaafaaafaa0000ffff0000ffff0000f0f00000f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0ccffccffccccccccccffccffccccccccffffccccccccccccffff000000000000eeeeeeeeccccccccaaaaaaaa00000000ffffffffffffffffff00ff00cc00cc00
  | 3, 9 => 0xddddddddccccccccddddddddcccccccc00000000555555550000000055555555ccccccccccccccccddddddddddddddddaaaaaaaaaaaa0000aaaa0000aaaa0000ffffff00cccccc00ffffff00cccccc0055555555555555555050505050505050000000003333333300000000ffffffffccccccccccccccccffccffccffccffcc
  | 3, 10 => 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffffffffff00000000cc00cc0000000000ffffffff00000000ffffffffccccccccfffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 3, 11 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000f000f000f000f000f000f000f000fcc88cc88cc88cc88cc00cc00cc00cc00ffffff00ff00ff00ffff000000000000ff00ff00ff00ff00ff00ff00fffffffffff0fff0f0f0f0f0ff00ff00000000000000000000000000ff00ff00ff00ff00
  | 3, 12 => 0x550055555555550055005555555555fffffffffffff0f0fffffffffffff0f0cceecceecceecceecceecceecceecceeffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeecccccccc0000000000000000aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555
  | 3, 13 => 0xfcfcfcfcccccccccf0f0f0f000000000ff00ff00ee00ee00ff00ff00ee00ee00ffffffff00000000ffffffffff00ff00ffffffff00000000ffffffff0f0f0f0fffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000
  | 3, 14 => 0xf0f0f0f0f0f0f0fffffffffffccffccffffffffffccffcc00ff00ff00ff00ff00cc00cc00cc00cc00000000333333333333333333333333ffffa0a0ffffa0a0ffffa0a0ffffa0a0ccddccddccddccddccddccddccddccddffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000
  | 3, 15 => 0xccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffffe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a055555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffffdd55dd55dd55dd55dd55dd55dd55dd555454545454545454545454545454545433333333333333333333333300000000
  | 4, 0 => 0xff00ff00ff00ff00ff00ff00cc00cc0000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafccc0ccc0ccc0ccc0cc00cc00cc00cc00ff00ff00ff00ff00ffffffffff00ff000000000000ff00ff0000000000ff00ffabababababababababababababababab0000000000000000cccccccccccccccc
  | 4, 1 => 0x33303330333033303330333033303330ffffffff00000000ffffffff3333333300000000cc00cc0000000000cc00cc00aaaaaaaaaaaa0000aaaaaaaa000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc03030303333333330303030333333333
  | 4, 2 => 0xf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffccccccccff00ff00cc00cc00a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0cccfcccfcccfcccfcccfcccfcccfcccfffffffff33333333000000000000000000550055005500550055005500550055ccccccccc0c0c0c0ccccccccc0c0c0c00000ffff0000ffff0000cccc0000cccc
  | 4, 3 => 0xffffaa00ffffaa00ffffaa00ffffaa00ccccffffccccccccccccffffcccccccc00ff00ff00ff00ff00f000f000f000f0cc80cc80cc80cc80cc80cc80cc80cc80fffff000fffff000fffff000fffff0000000000000000000ffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000
  | 4, 4 => 0xeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcccccccccccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 4, 5 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c0ffaaffaaffaaffaaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f00000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000
  | 4, 6 => 0xffff000000000000ffff0000ececececececececececececececececfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaa
  | 4, 7 => 0xfefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaffffffffffffffffffff000000000000fffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffeeffeeffeeffeeffeeffeeffeeffee
  | 4, 8 => 0xffffffffffffaaaaffffffffffffaaaaffffffffffffffffcc00cc00cc00cc00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffffffffffffff000000ff00000000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 4, 9 => 0xffffffffffffffffcccc0000cccc000033333333000000003333333300000000ffffffffff00ff00ffffffff00000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000fffff0f0ffff0000fffff0f0ffff0000ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 4, 10 => 0xffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaaffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffaaffaaffaaffaaffffcc00ffffcc00ffffcc00ffffcc000f0f00000f0f00000f0f00000f0f0000
  | 4, 11 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffff0000ffff000022222222222222222222222222222222ffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000cccc
  | 4, 12 => 0xffffffffffffffffaa00aa00aa00aa00ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff0000ffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 4, 13 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffffffffffff0000ffff0000ffff000000ff000000ff000000ff000000ff0000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 14 => 0xffffffffcccc0000ffffffffcccc000000f000f000f000f000f000f000f000f055005500550055005500550055005500fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00
  | 4, 15 => 0xffffffffaaaa0000ffffffffaaaa0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff005555555500000000555555550000000055550000555500005555000055550000fffafffafffafffafffafffafffafffaeeeeeeeeeeeeeeeeccccccccccccccccfffffffffffffffff000f000f000f000
  | 5, 0 => 0x30303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x200200007401402004074018030080140140300404400c02004004
  | 5, 0, 0 => 0x200600c0202541207002004075014030081b0254080481a05c095048110400902d4120440302c1350641206017025416054030080950440202c0a01d41400c0202c0a5048030300b04d4120441003c0950380d0080001d408014030240450300202c0a01d40800c02024005
  | 5, 0, 1 => 0x200300825025408014020900950880e0481104140e04811024235038030281e0114080140305c09500c0202c0a0794120500302c04508808014030094080140202407507003008010294080482100c095038120801702540e0481107c0950480202c1e01d40801403074095
  | 5, 0, 2 => 0x38020281e01d40e044100a009501403008090054120500202c0750480302c1e01140e044100240a50381100c0a04d40e0481109c0950481c00c010114120980c0240b5
  | 6, 0, 0 => 0xe0481400824025800038120441000809600012044030740f025800038180082d02807600034060030dc0202d800038360d4320080a6000180c81702c0a01d8000d0030c80202c316000340cc030c80202d800038320283101c3060000e048110bc0202580003812060030b82d60000e0140303417025800038120602c05c096000080481c00c1d0258000ac2a0a403008096
  | 6, 0, 1 => 0x12118450c80201d8000481800c440fc04600022038120440209180010c1800c0202c0a60000e0500300828025800108080481805c096000220381210403009800048021000b01c3f60003e0481800c020b5800038120f4170243160000e0440305c0902980003812044030f00960000e0ec1100c3a0258000e4030c8020283160001200c0c0740902d800038120e01100c096
  | 6, 0, 2 => 0x1800c500080b0fd800038120440313c09600012060480dc0202d8001382203812044036000120604d0080b01d800130120600202c3f60000312c0202c0a0c58000880e044030082860004a038320080a01d8000480302c3112404600012120320080b0c580004833120320080b60000e04832008470c580003812044030241360000e044020a00901d8000f8220484100c026
  | 6, 0, 3 => 0xe16c320080a1698000c8020900b0283160002a0480302c310118000485900c320080960005803812044020258000481800c5702c5660000e00c020b40a07980003812044031540960000e048540440302580000008014030080950000e0481100c090c18000381800c170b40a600053048030c831011800048181480201c3f60000e0483d05c40025800038181440d0a0096
  | 6, 0, 4 => 0xe0446600c02025800194120600302c3f60000e1901118c020258000381100c170a00960000e00c0218809029800048031840b0c404600034060320080b01d800058080a4030080960000e048110082d01d80003818008280b40760000e1801817c0202580003812044170900960000e04818178170258000605d0c8021700a60002203812060510c98000381200c0c074096
  | 6, 0, 5 => 0x80481c0080901d8000386b044030080960000e048020241e01d8000481100c1d0240b6000030340202c0a0c5800060030740b0283f60000e060030080102980003834044030080960000e0483205c5c0c58000e4180c8020280760000e0481100c6a025800038121a43205c0960000e0c81d0283101d80003812060030b43060000e0c82402831011800048030c86819c316
  | 6, 0, 6 => 0x53060030080a0fd8000480c0080902c07600022038121b41100d8000a80e0080a0c4076000120601702c070fd800048110080f0240760002202012070030098000486e0c8020c40760000e0d8030c86a0298000880e048030081e600022038120603d05d800038121b41102407600012050030080f025800060350c80202c0a60006c0381200c02025800038020283101c496
  | 6, 0, 7 => 0xe00c0218828025800038021840a0c40760000e04811120020258000483202c3101c04600012060510340f0258000881200c0c0080b60000e0140d0082402580003834060030082d600012044031180202580000c0202c0a0c43f60000e048111c00202580008812044030080f60000e048030c86f02580003812008241880960001812c0202c0a01d800038030340a0c4046
  | 6, 0, 8 => 0x120cc320080b01d80003812044021d80960000e04402090090298001d4120600302c04600012060031d00b0fd800048181cc020b40760000e00c0a0c43f011800020120700305c096000120600203c2d01d8000381200c170241e60000e0481100c1d025800060461c832008076000120600202c071258000381800c320087160000e00c0d00825025816020120600305c097
  | 6, 0, 9 => 0x12060030dc7902d8001300e0c8020283160000e04818120020b58000387b060630080960000e0483205c7a0c580004803030170240b60001200c321e40b0c58000381203002024076000120cc030c87902d800048180dc0202c07600078038120600201d8000481100c1703c0960000e048181c0020b5800048320080b0c407600012060030c80b1dd80000c021000b0283f6
  | 6, 0, 10 => 0xe0480d0088001d8000481800c0b0fc0460000e1c8320083101d8000387f0c8020c407600012044031480202580003818144320240a60000e048111f80201d80006003148020283f60000e060020902d0298000381200c2d0c40460000e0481100c7d025800038120603d1f0096000030c80f028310118000880e04803030026000120605d0085c0fd8000600d0080b028076
  | 6, 0, 11 => 0x8b00c320088a0c580003812044890080960000e0481800c8821d8000381100c020b40a600065038030c80a0c5800038030c8860c404600012044020240b01d8000600202c0a01c3f60000e04885044030258000000e048110400950000e0608405c090298000481c0c80220c07600012050030080902d800048032080c0240b60001818c320080b1e98000481820432008096
  | 6, 0, 12 => 0xe0481824417025800038180f4170240a60000e04818034092418000381223c320080960000e04811024070118000483202c3101c3060000e00c322188e011800038120500302404600012060510340902d800038180c88d0a00960001200c021880f02580008812044030080b60000e048031002d0118002300e0481805c0960000e048030301702580003811008240a0096
  | 6, 0, 13 => 0x120440305c0902d80003812044020240760001800c1702c0a0fd800044030080f0240a60004203812044170258001b8030c8020283160000e24c320088001d80003818144320a009600012060030c8920258000386d044030240a60000e0c8170283101d8000880e0481100c04600012060461340201d800048180082d02c07600008070030080902980003803008090281e6
  | 6, 0, 14 => 0xe0d8320080a01d8000f8220481100c0260000e048320089b01d8000381226851034096000162640303402025800038120603d0243060000e048182600201d800038120602d01c046000180082802c070fd8000880e0481100c0260000e00c3225c0a25980003812044031e40960009500c320080b0c5800060480c80202c0a600003030020240b0298000381206003250046
  | 6, 0, 15 => 0xe00c320e89e0c5800038121b4110900960001800c730082d0298002540e00c320c40460000e048180082d01d8000481800c0b0fc306000430481800c0b011800060030080f0b40a6000080481c0082402580003812008240241e60001800c0202c0a1258000381100c02218096000120440300809275800128120c80202c0760000e0481100c0227180000c3202c0a0c4046
  | 6, 1, 0 => 0xe00c0c008090298000480312c0b0c404600012030020900902d800038120440305c0960001800c370080b0298001e00e060030080a600008070030082802580003803008280241e60000e0481800c790b5800048110082403c0960000e0603d05c2802580000c320080b0283160000e114320080a01d8000cc030c80202c0a60008b060320088a01d8000485b0c80202c5a6
  | 6, 1, 1 => 0xe0481100ca3025800038030c80a0c40460000e0600328802025800048320900b0c404600003030020a00902d8000381200c2d0780460000e00c0d0080900180004803008620240b60000e2841100c020298002800e044030080960001100c020a00f025800038120600d27c09600012060030082d275800038180c8171700a60001800c52140020fd8000386d044030a0096
  | 6, 1, 2 => 0x120e41100c02025800160220381204402600095060320080b01d8000e41800c020283f60000e00c322380a0118000381200c620240460001c00c320088302980004803008a60240b6000120080b0c4071258000e41800ca50080a60000e04818034a402580000c320a00b0c404600012060510c80f0258000d01800c0202c3f60000e04811024070c1800048320740b0c4076
  | 6, 1, 3 => 0x1200c0d02c3101180003812044ab0080960000e00caa008280258000381206003004046000180c80b028070118000a8120080b0c4076000082641200c020258002a40e0480300809600012118320083101d800038a80c8020283160000e0481100c0229d800038120300209009600053048320083101d800038350c8020283160001100c020240b0298000380500c0d024046
  | 6, 1, 4 => 0x180c80202c0a01d800038182c432008096000120086102c3101d8002c01800c3200809600012060480080b0fd8000381100c090280460000e0481800c322bd816038120440305c0970000e00c0c0082802580003812044ae05c096000390d8030c80202980003812060ad05c0960000e0481100cac025800038120602d01c30600012060700080b0fd8002540e04403008096
  | 6, 1, 5 => 0x1200c3211031011800038b3060030080a6000950381800c020b58000381100c020240a60000e048182ac020b58000486d0440303c09600012044020900902d8001b0220381200c026000180082402c0a0fd8000480302c310fc046000530481800c3f011800048030080f0241e6000120603d05c0f0258000386b060ae0080960001800c020b40b029800058b206003008096
  | 6, 1, 6 => 0xe00c321540a0c5800038030c80a0c43060004a00c320080b02980003812044240240460001200c321108e011800038120500307409600012060031a0670fd8000481800c442e00460001206003148740fd800130120c80202c3160000e0481100cb702580004403008280240b60000e060030b40a01180003812044b6090096000162d41800c320258000381200c02024b46
  | 6, 1, 7 => 0x4a038030c80a0118000481c00c020240160003e0484100c02025800038120602c0243060000e04811008240258000381100c02024bb60002203812044030758000381100c280240460000e060030082d02980004818144320240b60000e0481100cba01180003812060171703f60000e0481100cb9025800038120441d0240760000e034020283101d800048031000b0fc046
  | 6, 1, 8 => 0xe060030a02d01180000c320740b0283160004e0381204403025800038030c86a0283160000e048180742d01d8000381100c020a009600075048180080b01d8000481800c520fc046000180c80b028070c180003829048510340960000e0080a0c4070fd80003812060240b40460000e048030c8bd0c58001941200c3202c3160000e0481100cbc025800038630c8021e8316
  | 6, 1, 9 => 0xe048020b43101d8000486d044030240b6000120c81702c3101d8000c80203c0a0c40760000e0481a0341702580000c0202c0a0c44960000e0481800c02309800048030080902c1e6000120603d05c0902d80003812044030b40460001800cc10080b3018000a80e04811040096000120600b01c3f01180003812060172fc09600012044030084402580003812060be008096
  | 6, 1, 10 => 0xe00c0a0c4490118000201207003024046000080381206051025800038120445f0080960001200c3225c0b2598000381200c0907804600012060031e40b0fd8000381206017024c660000e048030c80231580003815048030080960000e04811008093118000a8030080b028316000120600202c070fd80003812044c30080960000e048182101702580014c030c802028316
  | 6, 1, 11 => 0x1200c0c0240b0118001b87f00c320083160002a03803028310118000e4180d4320080a60000e048113280202580003812008400b4076000120440303c0901180003812060033240960000e0481100c0932180000c021840b028316000121b8030c8310118000381100c500080960000e0481100cc70258001300e048110080960000e0180303402025800038640481105c096
  | 6, 1, 12 => 0xe06003140020b58000486e2a03200831600012174320085c0c58001940e0481100c096000180c81d02c0a01d80003812044cc05c096000120600302c490118000880e048110080760004c03812060020b5800038031840a0c40460002203812050030098000380500c0d07409600012114320080b01d8000381200c1d188096000120600332c020258000381205002024076
  | 6, 1, 13 => 0x12060030dc0b0118000481802c070fc3060007803812060030118000381206032008d06000cf038120603201d8000880e048181440d60000e0440307409029800038121b4110400960001200c3202c310118000483300c3202c0460000e060320080a33980003812060ae0089c600012060031cc2d0118003340e04803008316000120600303c2d01180022c1800c022283f6
  | 6, 1, 14 => 0x43048180080b01d800048111b8030080960001200c322380b01180003812044170240760006503812060030b58000481800cb802c046000320080b0283101d8000a8180080b0280760000e0481400c17025800060460c8020280760000e0481100cd10258000381200c0c02404600053060320080a01d800048030340202c8060000e1c8450c80201d8001fc030c80202c316
  | 6, 1, 15 => 0x12070030c883011800280220381100c0260000e0482100c0d0258000481800c32008d460000e0c80a0c4070118000481834c0202cd2600095060030080b0fd800060021840b0280760000e060030742d0298000381200c0d2000460000e1ec12060170258000387f00c320c4046000122a0320080b0c58000880e0481100c17600075060030080b0298002540e0c8020c4076
  | 6, 2, 0 => 0xe1fca80c8020c5800038d500c32008096000030c81702c0a0c580004818148700083f60000e0440307428025800038320080a0c40760000e0481100c74025800038120082d0780760000e0481805c2d01d8000386006003008a76000121b8030c8550c58000481100c0902c0460001800c0b0283f011800038120441d090096000320084002c0a01d8000484b0080b0c4076
  | 6, 2, 1 => 0x222a40e04803009800038120440304009600012060030b40b011800038d8044030080960000e048021880901d80003812044032d8096000320082802c3101d80e35c12060510340970001800c0202c0a0fd800130180c80202c0a60000e060320080001d8003582a0481805c0960009300c320080b201800048180c81702c7a60001800ca50080b029800038030082d028316
  | 6, 2, 2 => 0xe0481100c090118000381206002004076000420481836c0202580003803008400b40a6000220380500c0d009800048030c80b0c4306000120602402c3f0118000389300c322000460000e0481100cda02580003812060031d02d6000220381200c021898000d8030c80202c0a60000e048180c8173658000481c00c0206c096000181c8320080b01d8000380503402024076
  | 6, 2, 3 => 0xe048030c89b01180002005048030080960000e044020240a01d8000a80e048181440960001800c2802c3f01180003812044030088760000e0481100c7c0258000381100c720080960000e0500300809029800038111fc0300809600034060480c80202d80003812044030b8096000120340202c3101d800048180740b01c3f600012060030340b1dd800048030c85502c316
  | 6, 2, 4 => 0xe0605103409029800038de044030080960002a03812060100258000381204403374096000120080b0c4070fd8000381200c171880960000e048112a0020258000381800c323700960001206046008070fd8000f812044030080960005304818008070fd8000381204435008096000220381100c020298001281200c3202c0460000e0d8030c80a011800038d8060030082d6
  | 6, 2, 5 => 0x381200c1d0241e60000e1fc030c8550c580003812060030b4046
  | 7, 0, 0 => 0xe3901800c3200809700012060030080b0fc0470002a0381800c020b40a70000e014180c8020900970000e048030c81738c0970000e0481100c020240770000e048181f8021840770002a0381200c02024e270001800c32008280240b7000e10d01800c320080b70001206003008e00240b70000e048180341d09009700012060030c80202cd27000120c8020240b0c40770002a048180080902c077000df0381206003220097
  | 7, 0, 1 => 0xe903812060030080970000e048030c87d1000970000e0c802090280243170002a03818008240a009700022038123a0180c80270005308812060030c802700022038120600339c3270004e0481800c320240b7000e60481c00c3205c0970000e0481805c0901c3f70000e0481800c0219c3f70000e048e5044030080970001200c450c80203c09700012060030340902c0470000e0602f0c8020240a7000120600314802184097
  | 7, 0, 2 => 0xe0481800824024f0700022048030c80202c317000220a812060030080b70000e0a412034020900970001200c0203cef024317000220481800c460c8027000120606e00c020243f70000e060030c809010bb70002203812060321c002700012044030c8020240b70000e048180c8023b80970000e048183b4020900970001800c320080b0283f70000e048ec060030740970000e048eb0c8020903170000e0481800c173a8097
  | 7, 0, 3 => 0x22038120600305c3f70000e00c020240a0c43f70000e0481800c023cc097000420605d0c8020240a70000e1ec12060030080970000e060030c802094097000e90f812060030080970000e048183c8020900970000e0481800c32008f170000e0d01800c3205c0970002a03812044020900970001200c32148021000970000e0481800c0d1d00970000e0487e0c8021000770000e048320080b0c40770000e060030c8b60a0097
  | 7, 0, 4 => 0xe3ac030c8020a03170000e0480300861024e2700012060021840902c0770002203812060480c80270000e0481800c510340970000e0481800c1d0242d70000e3d812060020243f70000e060720c8020900970000e0607f0c802090097000f50481800c32008097000080381800c020240a70000e00c0d008400240a7000750481800c020240b70001200cf40084003c0970000e060030341d0a00970001800c320740f0240a7
  | 7, 0, 5 => 0xa00880e060030083f70000e060030c8280240470000e060031c8322f00970000e060030c83c0240a70000e06002184240a00970000e0600300828024f070000e0481800ce00240470000e0a403034020a00970000e048320243101c0470002a038120600901c0470001206003034020240b7000fa0880e0481800824700012060033e45703c0970000e2841800c321a80a70000e0481800c323e00970000e3dc1206003024047
  | 7, 0, 6 => 0xe0481800c323fc097000220481800c021840b7000120c8021000902c0770000e048180080901c4970000e060030c802024bb70000e0480d008240243170000e04818074240243f70000e060033c8020a00970000e0481800cfe0080970002a0381100c020a00970000e3f41206032024077000fc0a80e0480300809700012060fb0c8170240b70001622c1800c323440970002203812060030c81d700012060030c8d103c097
  | 7, 0, 7 => 0xe0c802090400a009700022038180c8020900a7000220381200c320c404700012060c30c8020240b7000220a80e0481800c0470003e08812060030c81d70000e060030c87c0a00970000e0481800c020b4077000120603205c0f0240770000e0481800c0d2d8097000220381240c030c80270000e0481100c3202404700012060030240b0fc0470000e048184083205c0970000e40403034020240a70000e0490000c0d008097
  | 7, 0, 8 => 0x530481800c3205c0970007503812060030240470000e0481800c740243f700012060320080902cc4700022048030c8021000b70000e060030c8860740970001200c021000f3bc09700022038120600300849700012060030c81d0249d70000e0481800c1d414097000fa0880e0600300828700012060030c8440240470003e048180c80209009700022038fd0481800c3270000e048180c817410097000220381206032008767
  | 7, 0, 9 => 0xe048181840901c0470000e00c0d0082802431700012060030c80202c7a70000e06003074280243f7000220481800c3205c0f70000e048330c802024077000030c80203c090283170002a060030080f0240a70000e0481800c0b0fc047000e104818120320080b7000fa13822038120600370000e1901818c3d00809700042038120c817024317000420a80e0481805c097000fa03812060030083f70000e048e80603205c097
  | 7, 0, 10 => 0xe04803008090b43170002a060031cc020240a70001206003420020240b7000fc0381200c021840970000e0610734c020a009700012060030080f0250670001200c3205c0902c3170002a0481800c170240b7000d60a812060030080970000e0481800c023800970000e060030c8501d00970000e04832008090c40770002a03812060020240770000e0481800c3202477700012060031183205c0970000e00c02100090283f7
  | 7, 0, 11 => 0xe0481800c320250c7000120e41800c321a80970000e060350c8020a00970000e048180dc020240770000e048030c80242c097000e10481800c320740b70004e03812060030c80970000e06032008861d80970001603812044030080970000e048180c8b6024c47000224280e060030c80270000e0a41200c024140970000e0481800c0d02404700064048180c8170240b70000e048180c8174240970001206003294020240b7
  | 7, 0, 12 => 0x4a0381200c32074097000a00881800c320080f7000220381200c32008317000220a80e0481800c027000430481800c0203c0970002203812060031840470000e048321000901c0470000e048030c8790243170002a03812060031e409700022038120cc030c80270003e060030c8020a00970004e0880e060030c80a70000e0483300c321e409700012060030080902c3f7000583e80e048180080970004c048180c8020240b7
  | 7, 0, 13 => 0x1206032148020240770000e0480d008241000970011006003304020240b70001800c32140020240b70000e0481800c022283f700012060320742403c0970000e04802090090c43f70003e13812060030c80970000e0483243c700080970000e0481800c0d1f00970000e060030c84f0240a70000e048180c8024380970000e060031c80d0080970000e060a80c8020a00970000e060030c90d0a00970000e0607f00c0d008097
  | 7, 0, 14 => 0x2203812060030c87d70000e0600d008090280770003e0881200c320083170003e0882a0481800c0270004203812060171840970000e060030c8550240a70000e04818008b80240770000e0481800cb60243f70000e0602f0c8020a00970000e0481800d111d03f70002203812060030dc0270007503812060030080970000e0481800c371e40970000803812060020900970000e060030c80902830700012060030c80902cc87
  | 7, 0, 15 => 0x1200c32008090c49d70002a0481800c020249d70000e0491306032024077001120481800c32008097000120600305c610240b70002a03812060030089c70000e0481800c320b40470000e048180c809010c47000220381200c321000470000e04818008610240770000e0601100c020240a70000e048320088e0240770000e0a4930c8020900970000e048180c80220007700058038180c8020240a70001800c021840f0240a7
  | 7, 1, 0 => 0x420605d0c8020a009700042038120c817100097000220381206003008b870001206003450020240b70000e048183ec3205c0970000e0481800d080240470000e0603205c240240a7000220481800c321480270000e06003134020240a7000fc0881200c320080b700012060030c87403c0970000e0489a00c0d0080970000e00c32008860243170002a0381800c022180970000e0481800c32008d970002a03812060d305c097
  | 7, 1, 1 => 0xe049170603205c0970000e04901034020900970000e2841800c320740a70000e0481800c7918409700012060034440202c3f70000e00c0d008400a00970000e048180d40d008097000030c8021000f0240a7000120d8030c8020240b7000a00381800c32074097000220381800c0d0080a7001160381800c020240a70001800c320742803c0970000e0481800ca50240470002a03812060034540970000e00c020a0090c43f7
  | 7, 1, 2 => 0xe048320080901ce27000220381244c1800c3270000e0481800c020251970000e04803008400242d7000e10483300c320080b70000e0481800c090fc0470003e0481800c0d0080970000e0481141c030080970001200c3205c400240b700012060030c9180240b70000e048030c90f0740970000e0481800c17024497000220381206003008617000080381800c020a00970000e0483200840024077000220381200c320088e7
  | 7, 1, 3 => 0xe060030c83c0a00970004a0a80e048030080970000e0607f00c020243f700022038124785b0c80270000e4401800cc10240470000e060030c8500240470003e08812060030086170000e0491d00c0d008097000080381204403008097000fc0880e048034700270000e2c812060030080970011b048030c8680243170000e048181440d0080970000e048182a00d008097000e1048030c80202c3170000e0481800d1a074097
  | 7, 1, 4 => 0x12060cc0c8170240b70000e04802090400243f700022048180c80202c077000120600203cef024077000120c8020900f0243170002a048180082403c0970000e06003008862e00970000e0481800c7c0243f70000e048180c802024c47000220381200c320084070000e060630c8020247a70000e060031c8020243f7000e10481800c370080b70000e0481847c030c80970000e048030c8791000970000e048180bc0d008097
  | 7, 1, 5 => 0xe6070030c8020240a70000e060020240a01c3f700012060030c8b603c0970000e0481800cf40740970002a048181cc020900970000e048030c8170243170002a038120600305c0970000e060034540d0240a70000e0481800c32024bd70000e40403034020a00970000e0483300c3205c0970000e0600300886184097000220381200c32008e270000e00c32008862380970001206003008610249d7000650481800c320240b7
  | 7, 1, 6 => 0x4e0880e048180c824700012060030341d03c09700042048181740d0080970000e048030c9250243170000e048180c9240900970000e190120603205c097000fc0880e048030c80470002a0381200c020241e700012060030c80248c0970000e06003008ea0240a700022038180c8020902870001206003009220240b70001200c450c8020240b70003e0881200c320084070000e0481800c020252170000e0603205c28480097
  | 7, 1, 7 => 0x220381800c020283f7000030c8020a00f0243170002a060030082803c0970011b0481800c681840970005803812061270c80270000e00c3200886100097000e10481800c021840b70000e0481800d110fc0470000e0483600c320240470001200c32008400249d70000e4981200c320240470000e048180d4a50080970000e060030c86a0240a7000220481800c0203cef70000e0481800d140240470000e0481800c3705c097
  | 7, 1, 8 => 0x2a0381200d0f0080970001800c320740902c0a70000e2d412060030c80970000e0ec1800c0d0e80970000e284030c8020283170002a038a1060030080a70002203812044030080970002a038123940325c097000120e41800c320740970000e00c02100280243f70000e048180d4020243f7000a0038030c802024317000a00a80e06003008097000123ac030c80203c3170002a038121b41100c097000580880e048180c81d7
  | 7, 1, 9 => 0xe048182a0020243f70001622c1800c320240470000e0481800c0d0f009700012060030c80f02404700012060021842403c09700012060030080f024f070002a060031cc020a00970000e0481800c3d07409700029048030340203c0970003e0481800c020243f700012060030c85205c0970002a038124a4030080970000e0481800c32024c870001200cf4008400240b7000fc038120c8020240770000e4a003034020240a7
  | 7, 1, 10 => 0x22038120603201c0470004e0880e060030c82870011b048030c8681000970000e0481800c171840970000e0481800c020252b70000e048030c88e05c0970000e048030c8a30243170002a038120600328c0970000e0481800c024a809700012060033c80203c097000e1048030c8021000b70000e06003034170240a70002a0481100c0203c0970000e0481100c0205c0970000e04818044020900970000e0481800c172e0097
  | 7, 1, 11 => 0xe0481800c1d3bc09700012060030c8d10240b70000e060030c84f0a0097000fc0880e048030c802700012060030c87c03c0970000e060030c80220c0a70001800c720c80203c0970000e048180c8024b40970000e04803074090c44970000e048180bc020243f70004e03812060030c92c7000181fc030c80203c0970000e048ec060020240770007503812050030080970000e048181340209009700012060033e4570240b7
  | 7, 1, 12 => 0xfa08812060030080f70000e0481800c574c40970000e0481800c324c00970001200c321490f0080970000e060034bc020240a70001800c320080b0280770000e060030c828024307000950381800c320740970000e04803114320240470000e0481800d2e008097000120c8020904003c0970000e0481800c022500970000e048320243101c3070002a038120600901c30700022038120600d008247001160381206002090097
  | 7, 1, 13 => 0xe048360d4320080970000e2841800c021840a70000e0601100c020a009700022038123b01800c027000120603205c0902c077000a00381800c021840970003e3f022048030c802700058038180c8020a0097000cf03812060030c80970001800c021842803c0970000e0481c00c0d0240470000e0600d008280240770000e048030c817100097000180c80203c090280770000e060030c8550a00970000e0481800c4d2f0097
  | 7, 1, 14 => 0xe3a0180c8020240a70000e06003134020a0097000120610734c0203c09700053060030c8020240a70000e048030c8024d43170000e00c320080a0c40470000e048e8060324d0097000581380e048180c80970000e00c72114320080970000e04818008090b40770000e0481800d330740970001200c0d0080f02431700012060030740f0243f70000e048030c817024e270000e0481800c024c80970004204818174020243f7
  | 7, 1, 15 => 0x120e4030c802024317000220381800c0d008287001160381800c020a00970000e060321c0020240a700022060030c80203c0a70000e0481803538008097000580880e04832008317000580882a038120600270000e0481800ca31840970000e0481800d080f0097000221080e048180c81770000e048033d04002404700022039370481800c0270000e0603205c240a00970000e048184d83205c0970002a0381200c1d024317
  | 7, 2, 0 => 0xe0a41200d330080970000e0481800c174e80970000e048184540d0900970000e284030c8021000a7000120600312c1d0240b7001390381206003008097000220481800c3205c0b7000120600305c0f3bc097000030c8020240b0283170002a060030080902c0a7000a0038030c8021000970002203812060320080770000e0ec1800c3a0243f7000030c8021002803c0970001800c460c8020240a700012060350c80203c097
  | 7, 2, 1 => 0x3e0881206032008077000420201206003008097000fa03812060030740970002a0381206003008a770000e0481800c0d13c0970000e0600305c090283f70000e060030c83a4f409700012060a80c80203c0970013c03812060030080970000e04818008ea0900970000e048181840901c30700022038120613b0c80270000e0481800c3c0243f70002203812060030082d7000e60481c0c8020900970004e0880e0481800c0d7
  | 7, 2, 2 => 0x58038120600d0080970002203812060020903f7000a00881800c320080b7000430481800c020240b70002a03812060ab0080970000e00c320080b0283170000e0481800c0d1540970000e0d0180c8020900970000e0481800c325000970000e0481800c324fc097000120602f0c80203c0970000e060480c8020240a70002203812060030c87970000e0481800c0d0243070000e048030c8a31000970000e0493e00c02184097
  | 7, 2, 3 => 0xe04818454320240770000e060020a00901c3f70000e060030c81d0240a70002a03812060032b00970000e060034540d0a00970000e0480307461024317000000381204403074096000123ac6e00c320083170001206032074240240b700095038030c802024317000950a80e060030080970000e048321000901c3070002203812504030c80270000e060320088602407700012060320080901c9d70000e0481800905024077
  | 7, 2, 4 => 0xe048033d002024e270001200c0203c090c43f70002203945060030c80270001800c021840902c0a70000e0481100c020e80970002a03812510030080970000e048030340250c0970000e0481803417090097000120606e00c32024047000120e41800c021840970000e06003008ea0a009700022038120614200c0270002a03812060ae05c097000580880e04818008617000fc0381200c3205c097000e6070030c8020a0097
  | 7, 2, 5 => 0x12060030c8740240b70000e048ec0600305c097000181b87f00c320080970000e00c320240a0c40470002a0381800c090280470000e0481834c0251c097000220381800c32008867000e1048180c80202c07700022038120603234c177000080481800c0203c0970000e060030c86a0a0097000220481800c320089d70002203812060030090570001200c0d0084003c0970000e0481800d460080970582a038120600305c098
  | 7, 2, 6 => 0x30c8021000902c0a70000e06003008090284970001800c32074280240b70000e3d812060320240470001200c4b0080902c317000120e4030c802100097000a03f00e00c320080970004a038120c8020240770003b060030c83a03c097000580880e048320084070002924c030c80203c09700022038120600345432700000048320080b0c4076000220381800c020a03f70000e06032008760240a70002a0381200c1d100097
  | 7, 2, 7 => 0xe0481800c090fc3070000e0481852832008097000a00880e060030c804700043038120600302404700012060030c8025240970002246c12060030c86870000e0481800c0d5200970000e1901818c0d008097000fa0381200c020243170000e06003034170a0097000950381800c021840970001800c3205c0f0240a70000e0481800c4f0243f7000e10481800c321e40b700012060030c83c03c0970004e0880e0481800c3f7
  | 7, 2, 8 => 0xe0485b0c8020245a7000120c8020900902c3170002a04818008240240b70000e5301200c0d00809700012060460c8020900970000e04803008090b41e700022048180c8020900f70005803812060020243f7000120600352c020240b7000e103812044030080970000e0481800c550243f70004a0880e048030c80270011b03812060c30c80970000e0481800c170242d700053048180c80209009700012404030340203c097
  | 7, 2, 9 => 0xe284180c802028077000a0038180c8020240770000e0480307461100097000180c8020a00f0240770000e0481800c0d1a80970000e0481800c4b0740970002203812060030c81770005803812060325380970000e00c32008090283170002a0381800c020240a70000e0481100c020900970000e060031840902804700095038030c8021000970000e060034bc020a00970000e0cc030c8020240a70000e0481800c32534097
  | 7, 2, 10 => 0x3e08812060030c817700012060030341d0240b70000e048322d8240243170002a03812060b60900970000e04818468020240770000e060030c80202400700012060030c80202c9670000e060030dc020240a70001200c021000f0243f70001206003118322f0097000120606e2a0320080970000e0483243c02024077000120605d0c8020245c70000e0d01800c0d0080970000e0481805c240243f700012060030c8b60240b7
  | 7, 2, 11 => 0x2a06003008280240b70000e0481800c325440470002203812394030c89770000e0481800c32009507000fc16022038120c80270001800c460c8020a00970000e060030c81d024bb7000a00880e060030c80270000e060321c0020a009700022060030c8020a00f7000cd03812060030080970000e00c32100090280470000e0481800d4f0080970000e060030c87d0240a70000e3a0180c8020a009700053060030c8020a0097
  | 7, 2, 12 => 0x2203812060034680270000e048030c802550097000000481800c0b0fc046000120600354c020240b70001800c32148020240a70004e08812060030c80f70001200c4b008400240b70000e0481800d520080970000e060030c88605c097000220381200c3243c0270000e0607e0c802028077000123ac030c80202c31700012060030c8170249d70000e0481800c17414097000030c8020a00902c3170002a03812060032dc097
  | 7, 2, 13 => 0xe00c320088e0240a70002a0481100c020240b70003e28022060030c8027000fa0381200c021000970000e0480355c021000970000e048183d00202407700012060030c80902c0470001206002184240240b70000e1901818c020243f70000e0600305c280243f700012060030c84f03c0970000e06003558020240a700012060030080902cf070000e04955060030080970000e06003008b80240a70002904803034020240b7
  | 7, 2, 14 => 0x181fc030c8020240b7000e10481800c3205c0b7000120600d0080f02407700012060030c85503c0970000e44c1800c320240a70000e06003304025640970000e04832090090c40470002a03812060240240470004203812060321f00970000e0480355c02024e270000e060480c8020a00970000e4981200d5800809700012060030c80f02430700012060033c8020240b70002203812060030c8a370000e06003008610240a7
  | 7, 2, 15 => 0x2a038120601d0240770000e04818008240244970000e048030c8021703170000e048182d861090097000e103812060030082d700022038120603201c307000120601100c0203c09700012060030c87c0240b70000e56c1200c020244970001800c720c8020240b70000e3f412060320900970015a038120603205c0970000e3dc12060030740970002a038120605b05c09700058048180c80203c0970000e0481800ca51a8097
  | 7, 3, 0 => 0x120e4180c802024077000530481800c0d00809700012060031340203c0970000e00c32008400240a70000e048030c8b90243170002a03812060032e40970000e0495c00c320080970000e060030c81d0a00970000e0481800c6a0243f70002203812060033d00270000e0480312c020243170004a0381200c3205c0970000e0481800c1d3800970000e4785b0c8020240a7000120c802090400240b70000e04832074090c4077
  | 7, 3, 1 => 0x12060031180d0080970000e0481803470008097000220481800c0d0080f7001160481800c0203c0970000e048180f4020240770000e00c3200809028e270000e0141800c320240470000e0481800c020240170001800c02184280240b7000180c8020240b0280770000e0d01800c020243f7000120603205c2403c097000fa08812060030080b70000e048030c8ba0c40470001206003030020240b70002a03812060032e8047
  | 7, 3, 2 => 0xe0481800d600340970000e0481857c320740970000e06032008760a0097000120610734c020240b70001200c320080b0283170000e048180c8025780970000e048eb00c320c4047000220381200c32074317000220a80e0481800c1d70000e00c320a0090c40470002a0381800c280240470000e048322d8241000970000e0481100c320740970001200c0d0080902c3175740e0481800c0d00809800012060030740902c3f7
  | 7, 3, 3 => 0xe0481800c0258c0970002203962048030c80270000e060320080b0280770000e06003008280244970000e048181842402404700012060030c84407409700022060030c80202c0a70002203812060035843270000e0481800c09010f070001800c0203cef0240a70000e048330c8020900970000e0a41200c0d0240470002204839060030c80270000e048020243101c4970000e00c32008090c4bb70002a0381800c02024bb7
  | 7, 3, 4 => 0x1800c3205c2803c09700012060030c80b0c404700095038180c8020240770000e0481800c325900970000e0481100cf90080970000e0481800cf20240470000e048181200d0080970000e3ac7f00c320083170002a03812044030240470002203812060030f40270007503812060030740970000e04818008ef024077000030c802100280240b70000e048320082402431700012060350c8020240b70002a0381206002090097
  | 7, 3, 5 => 0x12060030080b01c3f70000e060031c8320240470000e0483600c321a80970000e0481800cb91840970000e048030c90f05c0970000e048180dc020900970000e0607f00c32024047000fc3e80e0480300809700012060a80c8020240b70000e0481800cba2e00470000e2841800c3205c0a70000e061660c8170240a70000e04818074610240770000e048180c965090097000a00381800c3205c09700064060630c80203c097
  | 7, 3, 6 => 0x220381206003008ef7000120602f0c8020240b70000e04832090400240470000e048184cc020240770000e0481800d1a05c097000120600203c0901c3f70000e0481800c0d0740970001206032008441d809700012060034540d03c097000220381200c020c44970000e0481800cba1840470016803860060030080970000e048030c8ba2380470000e048030c8bc0243170002a03812060032f00970000e060030c80259c097
  | 7, 3, 7 => 0x2203812060030746170000e04832074400240770001206032148020900970000e06003184280240470000e04803008e00243170000e0cc030c8020a00970003e0481800c320080b70000e060320240a01c0470002a03812008090c407700012060030c8025ac097000950880e060030c8027000fa0880e0481800c047000220396a0481800c3270016903812060030080970001206003008ea03c0970000e3dc1200c02024317
  | 7, 3, 8 => 0x4e0a80e0481800c0970000e048030c8ba1000470000e0600d008240240a7000120604b0080902c07700034060030c80203c0970000e04803034090c40470000e0600300861024bb70000e04818008b80900970000e048030c8b91000970000e0481800d53008097000530481800c020243f7000fc038030c8020240a70000e0480312c0210009700012060030c86a03c0970000e00c32008280243170002a0381800c020a0097
  | 7, 3, 9 => 0x1200c020240b0c43f70000e060030dc020a00970001206003118020243f70000e3f412060030340970000e048030c80a0c40470000e04818008610900970000e048320088e0900970002203812060034cc0270000e048181c0020243f7000220481800c0203c3f70000e0481800c02024f070000e0481800c025b43f70000e0496c060320080970000e0a41200c0d0080970000e04818034021d80970004e0381200c32024317
  | 7, 3, 10 => 0xe048180c81d024c47000220381200c32074407000120606e00c321540970000e06032140700080970000e00c32100280240470000e3b01800c020240a7000080481800c020240b7000220381800c32028047000220a80e048030083170001206003008ef0249d70000e060030c87d0a0097000fa03812060020240770000e04913060320900970001200c0d008400240b70002a03812044030080970000e0481800cf405c097
  | 7, 3, 11 => 0xe5bc120603205c0970004203812060320f00970001800c32148020a0097000750381200c020243170003b060030c83a0240b70002924c030c8020240b70000e0607e0c8020a0077000220481800c4b0080b7000220396e060030c80270001200c32008440243170000e00c3200840024bb70003e0481800c320240470000e0481800cbc18409700012060030341703c0970000e048eb2a032008317000000381205003008096
  | 7, 3, 12 => 0x120e41800c3205c0970002a03812060030b40470000e0483200824024e270000e04802184090c4077000fa0880e0481800c0270000e0481800ca507409700012060030c83c0240b7000580880e048180c81770000e06003008b80a00970017003812060030080970000e0481800d0807409700000038120440202407600042038180c8170240a70000e04818120020243f70000e0481800c320088770000e0483200824100097
  | 7, 3, 13 => 0x12060030c80b0fc0470001240403034020240b70000e0ec12044030080970004e03812060031840970000e44c1800c320a00970000e0481800c1d0243f70000e048030c8bc1000970002203972060030c80270000e06003008090b40a70000e0481800c3d05c0970000e0607f2a03200809700022038125c4030c80270000e06003008610a00970000e00c320088e0a00970001800c3205c0902c0a70000e0603200809028077
  | 7, 3, 14 => 0xa016022038180c80270000e0480305c090c44970000e0481800c02025747000220381200c021843170002a03812008400240770000e060030c8790240a70000e4401800cc10740970000e4785b0c8020a00970000e060030c8500740970000e0481800c32025737000000880e0481100c02600022048180c8020900b700012060020900f3bc0970000e04818444700083f70003e3e8220481800c0270000e3dc1200c02100097
  | 7, 3, 15 => 0x1200c32008442380970000e04803034400240470000e04818008760243f700012060030c80202cc07000180c8020a00902c0770000e06002090090283f70000e04803024310fc0470000e0481800c173bc0970000e0481800c0d1f40970000e0481800c325d8097000a10e41800c320080a70000e00c32008400a00970001206003008442e00970000e048180c975090097000220381800c320080a70000e0480300840380097
  | 7, 4, 0 => 0xe048181f80d0080770001200c021000902c3f70002203812060322d8247000225dc0e048180c8027000000381206051034096000d6038120603205c0970000e3f412060030243f700008038120600302404700012060321c00203c097000950381800c3205c0970000e00c3200828024e270004e0381200c321000970000e048c30c8020243170002a03812060c30080970003e0481800c32008097000120600300844184097
  | 7, 4, 1 => 0xe0481800d140740970000e06003009050240a70001800c020a00f3bc0970000e0481100cba0080970000e0481800d3305c09700022038125e8180c8027000120600305c0f0243f7000fc0880e048030c81d70000e5e4120603205c0970000e04832008090c4c470002a0381206002024c47000220a80e048030084070000e0a49300c320240470000e048180c8025e009700012060031480d0080970003e0881800c320080a7
  | 7, 4, 2 => 0x4e08812060030c80b700012060480c80203c097000750381200c021000970000e0481800d7c0080970002a0381200c17024317000fc038120c8020900970000e0481800d110743f70000e0483600c320740970000e048180c965024c470001200c32008441000970000e4981200c320740970000e0603234c170240a70000e048030c8021e831700022060030c8020a00b70001800c32008090289d70017b0381206003008097
  | 7, 4, 3 => 0x3812060020b4076000120600312c170240b700012060030c84f0240b70004203812060320243070000e04802184400240770000e048eb044030080970000e0141200c0d0080970000e0490100c0d0240470000e0481812c020240770000e190120c8170243170002a038640481805c0970000e060320080a0c4077000e90880e0481800c0270002a038120605f0080970000e06003454320240a70001200c4611432008097
  | 7, 4, 4 => 0x18303812060030080970018203812044030080970002203981060030c80270000e0481800c326000970000e0481830c021840970000e0481800d7f008097000e1060030c80202c0a70000e048ec060020900970001622c1800c320740970017e038120600300809700012060030c81d03c09700012060030c80902c3070002203812060320900470004c038120c8020243170004c0a80e0481800809700012060030c8025f40b7
  | 7, 4, 5 => 0x120601100c020240b70000e00c32140020243170002a0381800c500080970000e060320a00901c0470018603812060030080970000e0480303402024e2700058048180c8020240b70018503812060320243070011b060030c8680240a7000120600d0080902c0770000e060030c802610097000e90f8220481800c02700012060030c8550240b700008038120600300809700022038120605b0c8177000fa038120600305c097
  | 7, 4, 6 => 0x1200c3203c090c40470002a0481800c0f0240470000e0481800c7d0243f70000e060320080901cbb7000fc038030c8020a00970002203812060030c8b970000e0481800861024c47000220381200c0218440700022038120600312c0270000e048030c8090c4c870002a0381206003024c870004a038030c8020240a70000e048180c80261c09700012060320080b0280770002203812060320740770000000c320080b028316
  | 7, 4, 7 => 0x1160481800c020240b70000e060030c8170240a70002a0481800c730240470000e0480305c610243170000e048c30c8021000970000e048031143207409700000038120440305c096000120603205c240240b7000fc1380e048030c80970000e04988060030c809700012060320087603c0970001206003134020240b70002a03812060ca0080970000e04803100090fc0470000e0600d008240a0097000180c8020900f0240a7
  | 7, 4, 8 => 0x120603205c0f62c097000fc0882a0381200c0270000e3b01800c020a00970000e1901206017184097000220381800c320a00470000e0481c00c0d0740970000e060030c8020285a7000226280e0481800c0270001206003148020243f70000e04803624021000970000e060630c802410097000a03e80e0600300809700012060030080f0244970000e048181f80201c3f7000220481800c0d0080b70000e04818008240242d7
  | 7, 4, 9 => 0x42038180c8170a00970000e048eb00c321543170002a0381200c171000970002a038121b41800c0970000e060030c8ba2180470000e0481100c020240a70000e3dc12060020240770002203812060320082470002a038120d8030080970001800c32148500080970000e048180c8176340970004c03812060021840970000e44012044030080970000e0481800c32630097000220381800c32008bb70000e0483200840024c47
  | 7, 4, 10 => 0xe0481800c61024c870000e00c3243c020240a700064060630c8020240b70000e190120c8171000970001800c3205c280240b70000e64812044030080970000e394030c8970240a70000e06032008280240770000e06003210020240a70000e06003140021840970000e04818008e00240770019103812060030080970000e0481800c026400970000e060030358f0080970000e63812060320243070000e048033d01d100097
  | 7, 4, 11 => 0xe048180f40205c09700000038030c80a0c40460000e04818044030240470004c038120c8021000970000e06003468020240a70001622c030c8020243170001200c320080f0243170005803812060320240470004e038120603202407700012060031840f0240470000e06003008280242d70002203812060030c8bc70003e08812060320082470000e0481800c0264c0970000e048180340901c047000120cc030c80203c097
  | 7, 4, 12 => 0x22038120c8020c4077000220a80e048180080770001206003008ea0240b70001206032008240249d70000e0607f00c321540970000e04818009050900970000e04803008090fce270000e060030c8a30240a70000e0481800c3202596700022038120619500c0270000e048110c80202407700012060020240b01c3f70000e0481800c0265009700022038f70481800c02700012060034540d0240b7000fc0381200c0d008097
  | 7, 4, 13 => 0xe048030c840024c87000fc0880e048030086170008c03812060030080970001206003444520083f7000220381800c320082870000e0481100c020242d70000e00c3214002100097000650381200c32024317000650a80e0481800c0970000e060030c8790a009700012060030dc0203c0970000e048cc0c8170243170002a03812060cc05c097000220381206003008e070000e0481800c4d0240470000e0603200886090097
  | 7, 4, 14 => 0x2265c12060030c802700034060030c8020240b70002a0381200c450080970000e4981200c021840970000e0486d044030080970007503812060020240770004e0880e0481800c3270000e060320240a01c3070001200c321000f0240470001206032008440240770002203812060030340470000e04818454320900970011603812060030240470000e06002090280243f700012060030c86a0240b700012060030c87d03c097
  | 7, 4, 15 => 0x42038120600d05c0970002b0382900c32008097000120606e00c32074097000e1048180c8020900b70003e0881800c320082870000e0499900c320080970000e0480305c611000970000e048180080b01c3f7000120607e0c80203c0770002203812044030c80270000e0481800c4b05c0970000e060033d0020240a7000220481800c0202c3f70000e0481800c02025987000583e822038120600270000e060031c84d008097
  | 7, 5, 0 => 0x4a038120c8020900970005803812060320080970000e0603234c170a00970001206003034170240b700012060030086103c0970001200c320088e03c0970000e060030c8176700970001800c32008280249d7000220481800c320084470000e06003009050a00970000e04818034020240770019b03812060030080970000e0481800c026680970001800c0d0080f0240a70003e138220481800c3270001206003008b803c097
  | 7, 5, 1 => 0xe3d812060320740970006503812060031840970000e048183301718409700022038120600218407700039060030c8020240a7000a00399d060030c80270000e0481800c020b40a70000e060030c817024bb70000e0487e114320080770000e048180683205c0970000e06003454320a0097000580880e060320080a70000e00c32074090283170002a0381800c1d0240a7000221d40e0481800c0270001622c1800c02184097
  | 7, 5, 2 => 0xe0600330402024c070000e0481800c0267c0970001622c030c802100097000e1060030c8020a00b7000fc0381200c020243f70001200c320084003c097001160481800c023800970002203812060030340270000e0481800cea0240470000e0481800c0d1e4097000124785b0c80203c0970000e060030f4020240a70003e1601206032008097000e60481c00c320240470000e048030c8026780970000e04818024070fc047
  | 7, 5, 3 => 0x1200c4b030020240b7000650381200c321000970000e048cc0c8171000970000e0d01800c320240470004a038030c8020a00970000e048180c8020b40770000e00c020240a0c449700022038120c8021000770000e0481800da0034097000a00880e060030c81d70004303812060030740970001200c320080f024e270000e048030c8d10243170002a03812060033440970001800c32008442180970011b060030c8680a0097
  | 7, 5, 4 => 0x2a03812060170240770000e0483243c020900970000e048030c80219c3170000e0481800c326880970002203812060c30c8027000000381200c021880960000e04818684320080970000e284180c8020900a7000a0038180c8020900970001200c320080b0c4047000180c8020902803c0970000e3dc120600305c0970002203812060030fc0470000e06003008ef0240a70003e08812060030340270000e00c320080a0c4077
  | 7, 5, 5 => 0x22039a6048180c8027000000380500c0d0080960000e04818468020900970000e6941800c320080970000e06003034022180970000e04818690320080970000e04818294020240770001206003034020249d70004203812044030080970000e060030c8170a00970000e048184200202407700012060321c0020240b70000e68c1800c320080970000e06003074610240a70000e0481800c173800970000e0483205c090c4077
  | 7, 5, 6 => 0xe00c32074400240a7000220381200c3205c317000220a80e0481800c1770000e0481100c020a00970002a03803008090283170000e048180c8020244770000e0481800c3220c0470000e0481100c3205c097000120600305c0902c3f70000e048180080901c3f70000e0600600c320080970000e060034cc020240a70001800c0203c090283f7000220381206032008c470004203812060170243f7000121b8030c802024317
  | 7, 5, 7 => 0xe049a800c020243170000e3d8120c80202431700012060030c84405c0970001800c4b0080902c0a70002269c0e0481800c3270000e048180c80901cc870000e394030c8970a00970002203864048180c8177000e10481800c0d0080b70002203812060032940270000e0481800cd11840970000e440183040202407700000060320080b02807600012060480c8020240b70000e0603214002024077000220381206003420027
  | 7, 5, 8 => 0xe048030c8970249670000e048180b0020240770000e06003468020a00970002203812060030083f70004c0880e048180c80270000e0481800c3d2e40970000e04818454510340970000e0481800c790243f70002203812061aa00c327000a01380e060030c809700012060030c8176a4097000120603203c0901c04700075038120600305c0970000e048183d0020900970000e00c3243c020a00970011b0481800c0d1a0097
  | 7, 5, 9 => 0x530481800c32024047000220381800c32140027000120605d0c8026b00970000e6ac1800c32008097000160382900c0d0080970002203812060030c94e7000a00880e00c32008317000a00882a0381800c0270000e060030c8a30a0097000120600d0082403c097058080481800c0d0080980000e0492800c0d0080970000e0481805c6102407700012060030c81d0240b7000fa0381800c020240a7000fc048030c80203c097
  | 7, 5, 10 => 0xe060320a00901c3070001206003118320240470000e0481845002024077000220481800c3203c0470003e08812060030083f70000e6b41800c320080970000e0481800c0d05c0970000e04832074240243170002a038120601d0900970002203812060030c8c87000120606e00c021840970000e0489a00c0d05c097000fc0880e048320080770000e048e8060320240470002203910060033040270000e048030c8d1100097
  | 7, 5, 11 => 0xe06003008860243f70000e060033d0020a00970001206003008090fc9d700022038120600305c6170000e048180f4020900970000e0483205c400240770000e00c02184090283170001206032008760240b7000000381100c020240a60000e048184440201c3f7000180c8020900902c0a70001200c320240b0c40470002a0481800c0902c0470000e048360c8020240770000e498120c802024077000120e4180c802090097
  | 7, 5, 12 => 0xe2841800c0d0080a700022038120600345002700012060320080f0240770000e049b006003008097000a00381800c0d0080970000e048030c8740243170002a03812060031d00970001800c0d0082803c0970000e0141800c320740970000e3d812060021840970001800c461c832008097000121b8030c80210009700042048180c81703c09700012060030080902c4970000e048186bc32008097001ae0381204403008097
  | 7, 5, 13 => 0xe048180c817024c47000220381200c3205c4070002a03803008400240a70000e048eb00c320743170000e04818008243bc0970000e00c32074280243170002a0381800c1d0a009700012060030080f0242d70000e048030c80b0c4047000a00381800c320080a700022038120d8030c80270002203926048030c80270000e04802090090c44970000e060322d8240240a70000e049b1044030080970001622c180c802024077
  | 7, 5, 14 => 0xe3d8120c8021000970000e04818074610900970000e0481800c0d28c0970000e0481800c1d024f0700012060031cc020242d70000e0a41200c0d0740970011b0481800c680243f700039060030c8020a009700095038180c802090097000a00880e06003008617000580880e06032008287000e10481800c0202c3f7000cf0880e0481800c3270002203812060036cc0270000e0480312c0c0080970000e04803034026c8097
  | 7, 5, 15 => 0x12060031840902c0470000e0481800c026d80970000e048450c8020240770000e0481800d0805c097000120cc030c8020240b7000220588b060030c80270000e0481800cf2074097000226d412060030c8027000220481800c320080f70002a038120440307409700012060030c87903c0970000e0481800c32009b470000e060030f4020a009700012060030c80202c5670000e049a800c02100097000581382203812060327
  | 7, 6, 0 => 0x12060030c8680246770002203812060cc0c8177000a00880e00c320084070000e060031c8320740970002a038126e4030080970000e0481c034020240770000e0481800c0206c0970000e0607f00c3207409700012060030c8521d00970000e048180340901c3070000e048184cc0209009700012060020900f0243f70000e048186e0320740970001200c320080902c3170000e00c0d008286dc0970000e0481800ca505c097
  | 7, 6, 1 => 0xe060030c8021700a700012060030c87d0240b70000e0481800c741840970000e0605b0c8170240a70000e06003008283bc0970000e048320742410009700012060030dc020240b70007803812060030080970000e048030c80222831700012060030c8026e80970000e0481800d600c80970000e0481800c170243f70000e06032090090280470002a03812008240243170000e00c020a0090c4497000650880e0481800c327
  | 7, 6, 2 => 0xe0600312c020240a700012060030090503c0970000e06003074610a00970000e0481800c0d6ec0970000e048f4008400240770002a038d8060030080970000e4401800cc105c0970000e06032074090280770000e060030c85005c0970001200c321000902c0470000e0481800c09124047000220381200c450c8027000fa0880e0481800c1d70000e048030c8b60243170002a03812060032d8097000120604b008240240b7
  | 7, 6, 3 => 0x1800c020a00f0243f7001ae03812060030082d7000fa03812060020900970000e048030341d0243170000e0494400c02380097000120607e0c80202c0770000e048180c8170245c70000e060030c8ba028047000220381207003034027000000381800c020b40a60000e2841800ca50080a70000e060030c8b90240a70001800c320088603c0970000e00c02184400240a7000120603234c1703c09700012060030c8026f0097
  | 7, 6, 4 => 0x1200c320088e0240b70002a038030082802431700012060030c80202c8070002b0a812060030080970000e048180c8026f80970000e28412044030080970001800c0d0080902c0a70000e048030c8741000970001206003008b80240b70000e2841800c020283f7000120e41800c0d0080970000e048180c9bd090097000a00381800c020243f7000580880e048180340270000e060034cc020a009700012060034543203c097
  | 7, 6, 5 => 0x2a03812060030240470000e04802184240243170000e0481800ca30243f70001800c4b008280240b70000e04803008090c4f070003e0481800c320740970000e0481800d1405c0970000e0483300c320240470000003812044020900960000e00c321410f008097000fc0880e048030c81770000e00c32074400a0097000220381200cf40084070002a038123ac03008317000220381800c320740a70001206003008610240b7
  | 7, 6, 6 => 0x1200c32008400240b70000e0481800c027040970000e048111f803008097000fa0381800c020a00970000e049c0044030080970000e0481800cb61840970002203812060033e4577000124785b0c8020240b70002a03812060030b80970000e048180c8026fc0970004a048030c80203c0970000e0481800d1105c3f70000e0483600c3205c0970000e06032008240240a70000e4981200c3205c0970000e048030c8090c4047
  | 7, 6, 7 => 0xe0480303402024807000120606e0c8020240770000e060030c8bc0240a7000a03f022038030c8027000fa1380e0481800c097000df03812044030080970000e048030c87c0243170002a03812060031f00970000e00c720c8020243170002a0381800c72008097000950381800c0d0080970002203812060030c8d170000e1fc030c8020243170002a038181fc030080970000e0481800c370240470000e04818024070fc307
  | 7, 6, 8 => 0x22038120603205c0770000e0c8020240a0c40770002a0381800809028077000000381100c020a0096000180c802090280240b70000e0491e04403008097000fa0880e048030083170000e0480370c021000970000e2843600c320080a70000e049c2060030080970000e19012060321f00970002a03812060030088770002a03812008241000970001622c1800c3205c09700012060030c81703c0970001200c320080902ce27
  | 7, 6, 9 => 0xe0481800c322000470004e0381800c320240a700022048181b8030c802700012070030c8020248370000e048187143205c0970000e06003034090280470000e04803074090c43f70000e0481100c020240470000e0481800cb8024047000120e41800ca50080970000e04832009c40243170000e00c021842802431700012060030c8520240470000e048030c8b61000970000e06003008e00240a70580e0481800c0d05c098
  | 7, 6, 10 => 0xe044030c8020240a70000e24c030c8026c80970001800c020240b0283f7000a1060030c80203c0a70000e060030c80271809700012394030c89703c0970000e0607e1c832008077000120e41800c020243f7000a0060030c80203c0970000803812060030740970000e048031143205c0970000e0481800c610240470000e048030c88e024047000580880e048180083f70000e190120603d05c0970000e048030341d100097
  | 7, 6, 11 => 0x12060034680203c097000a00880e060320080770004303812060020240770002a03803008400a00970000e0a49300c320740970000e048350c8020243170000e0481800c325940970002a0381206035008097000580880e048180c94e700022038030c802028317000220a80e060030080a70000e0481c00c0d05c09700022038127201800c0270000e048180c9c70900970000e060322d8240a00970001200c3243c0203c097
  | 7, 6, 12 => 0xe0480218424100097000750381800c020240a70000e0481800c327280970000e0481812c020900970000e0480300840024f070002203812061a800c02700012060030c8a303c09700022038f6048180c80270001800c32008440240a70000e0481800c027240970003e048030c8020243170003e0a812060030080970000e0481800c7c1840970000e060031c8021840970000e0607f00c021840970000e04821060030c8097
  | 7, 6, 13 => 0xcd0880e0481800c027000120603203c0901c307000fc048030c8020240b70000e06002184090280770000e048030c809010e270000e060030080b0283f70000003812060510c809600012060320240b01c04700012060030c9cc0240b70000e048033d0171000970002a038de060030080970000e048a80c8020243170000e72c12060030080970002a03812060a80080970000e048030c840024047000080382904803008097
  | 7, 6, 14 => 0x12060030c8687380970000e06003034020240a70000e06032090280240470000e0481834c02024d2700012060033d00203c0970000e048030c87c1000970000e00c720c8021000970000e0481100cae0080970000e0481800dcd0080970000e1fc030c802100097000120600d008240240b7000950381800c020243f7000430880e0481800c0270000e0482f0c8020243170002a038120602f0080970000e0490100c0d074097
  | 7, 6, 15 => 0xe00c02184400a00970000e048180d40218409700022038127401800c3270000e0600312c020a0097000220381800c021840a70000e0c80210009028077000fa0880e048030084070000e0603207428024077000220481800c3202c047000120600303cef024047000120e43600c320080970000e0603200824024bb70001206003008092750670000e0605b0c8170a00970000e0481800dcf074097000220381206032074247
  | 7, 7, 0 => 0x48180080b01c3f6000080381200c020243170000e060c30c8020240a70005808812060320080f70000e0481800dd10080970000e04803074400243f70003e0481800c021840970017e0381200c020243170001200c320740f0243170002a0481800c1d03c097000fc0381200d1c0080970000e060030240a0fc0470000e060030c8ba0a0047000420485d0c8020243170000e04818034b60900970000e060030c8b90a0097
  | 7, 7, 1 => 0xe048030c802024e27000120606e00c3205c0970002a0382924c03008097000220381800c32074287001d50481800c3200809700012060030f40203c0970001206003035d400809700012060320080902c0770001800c0d008280240b70002a0481800c730740970002274c12060030c80270000e048182a0021840970002203812060030c874700042048180c8170240b70000e0481800c32009d270000e0481800c020b4047
  | 7, 7, 2 => 0xe04818008243800970000e048180c8022280770000e0481100c630080970000e3d8120603275c09700012060031184d0080970000e048180bc021840970000e049d600c320080970001206003008090b40b70000e048350c8021000970000e048e50602f0c80970000e060030c8020b40a70000e0ec030c83a0243170000e0603200809028c470002a0383b060030e809700022038030c8021000a70000e3dc1206002090097
  | 7, 7, 3 => 0xe06003294020240a700012060030c8790240b70004e03812060320900970000e06003420020240a70000e04818034240240470000e048a80c8021000970001200c0203c090c44970000e00c3205c090283170002a0381800c170240a700012060030c8ba110047000fc03812760030c8027000fc0381200c320240470000e06032008240a00970003e048030c8021000970000e048030c83c0243170002a03812060030f0097
  | 7, 7, 4 => 0x4c038180c8020240a70004204818174021840970000e048180341d0240770000e060030c8bc0a00970000e0482f0c8021000970000e048110c80209009700012060020900902c3f700095060030c80203c0970000e3d8120603205c0970000e048180c8240250c70000e24c030c8020248070000e0481100c022200970000e190180c8170240a7000220481800c320080b70000e04818764320080970000e048180c8170247a7
  | 7, 7, 5 => 0x120603200844090097000a00880e060030c817700043038120600305c097000120606e00d1a0080970000e0481800c0d2e80470000e048b3060030080970000e048185983205c0970000e0481800c0d2e40970000e04818044030740970000e014180c8020240770000e048ec0600302404700022038120c802090317000220a80e048180082470005803812060320740970000e06003008090283f700012060030746103c097
  | 7, 7, 6 => 0xe049db00c320080970000e049da00c320080970002203812060034700270000e0ec1800c3a1840970000e048182d8240243f70000e060030c809028c870007503812060020900970000e0481800c4d0740970000e06003008283800970000e048eb0c8020c4077000fc3e8220381200c0270001602012060030080970000e0c8020a0090c40770002a03818008280240770002203812060030c8b6700012060034cc0203c097
  | 7, 7, 7 => 0x2203805060030c80270000e0481830cf90c80970001200c320744003c0970004e0381800c320a0097000420485d0c8021000970002203812060030341d70000e048180080901cf070011603812060030740970001800c32008860240b70000e0600303428024047000120603234c170240b70000e0a412034020240770001800c3203c090280470002a048030080f0243170001206003009050240b70000e0481800ddc024047
  | 7, 7, 8 => 0x1206003454320240b70000e0481800c090b40470001800c020a00902c3f70000e048183c802024077000fc0381200c32008097000000381200c020241e60000e0600305c610240a70000e0481100c023800970000e56c1200c0d008097000080381200c021000970000e0600303402024bb70002a038120440202407700000038120603d05c0960000e0485b0c8027740970000e0a412044030080970000e0481800c3c184097
  | 7, 7, 9 => 0xfa0481800c0203c0970000e0481800c327800970000e0ec030c83a1000970000e060720c802024077000fc0880e00c320080a70000e0607f0c8020240770000e0481800c9800809700022038030c8020a0317000220a80e060030082870005803812060320080770000e04818034020900970000002012070030080960000e0481800c3277c09700012060320080b0c40770000e048180c8027780970000e044030c8020a0097
  | 7, 7, 10 => 0xe060030c9e20240a70000e048030c83c10009700000038121b41100c096000750381800c020a00970000e0d8030c8020240a70002203812060030c80470003e3f01200c320080970002203812060021842470000e0481800c32784097000220381206003008f070001800c32008440a00970002203829048030340270000e06003450020240a70000e048030c8020249b70004e0880e048030c83170004e0882a03812060037
  | 7, 7, 11 => 0xe06002184280240770002a03812060030243070004a048030c8020240b7000fa0880e048180080770002203812060033c80270000e00c3205c400240a70000e04803794021000970000e04818090090fc0470000e0481100d11008097001e4038120603205c0970000e0481800c0d2f0097000220a80e0481100c0270000e0481800c02025e370000e048030c84f0243170002a038120600313c0970000e06003444020283f7
  | 7, 7, 12 => 0x1200c021840f0243170000e19012060320243070002203812060030c87c7000e60481c00c320740970000e0480d008090c407700042038120603205c0970000e048180740901c3f70003e08812060030c80470000e0481800c0d024777000220381800c720c80270000e048030c8550243170002a0381206003154097000000481100c0203c0960000e0481800c021703f700022038181fc030c80270000e048030c8090c4307
  | 7, 7, 13 => 0x4e03812060030340970000004803030020240b60000e048030c90f1d009700012060030c8170240b70000e0481800cba0fc047001e6038120603205c0970000e048030c8022783170000e048320080a0c407700022038120c8020904070000e0481800cb90243f70000e0481800c1d3a80970000e06003034020a00970001800c320080f0240a70000e0d0181203200809700058038120c802024317000580a80e04818008097
  | 7, 7, 14 => 0xe0d01800c320740970002a0381200c0267809700012060322d82403c0970000e0483205c240243170002a0381206017090097000220381800c02184287000650381800c320240a70000e0c802100280240770000e060cc0c8170240a700185038120603205c09700022038180c8020280770000e060030c8860240470000e0481800c020242d700012060030c8090109d70000e0481800d0502404700012060030c80202c5a7
  | 7, 7, 15 => 0xe060c30c8020a00970008b060030c8020248a70000e0481836c030080970000e049e900c320080970000e0481800c327a00970002a048030084003c0970004e0880e0481800c61700012060030080b0283f7000220381200c0d0083170000e04818294020900970002203812060030743f70003e048180c8020240770000e060030a0090fc0470000e04818420020900970000e0481800c3279c0970000e0a41200d15034097
  | 7, 8, 0 => 0x2a03812060020b40770000e07003034020240a7000a1060030c80202c0a700012394030c8970240b70000e04818008240243f7000e60381204403008097000a0060030c8020240b7000120600303402110097000227ac12060030c80270000e0481800c4f184097000fc0381200c3200831700022038120610734c0270002203812060030c80270000e06003008090fcbb70000e048187a8320080970000e00c450c8020240a7
  | 7, 8, 1 => 0x3e08812060030c80270000e06032140020900970000e048181f84d00807700000048030c80b0c40460001206003468020240b7000227b412060030c80270000e0481800c551840970000e0141800c3205c0970000e0481800c32680097001ec0481800c320080970000e0603200828024c4700022038030c8021002870002203812060350c80270000e0481800c610243070001200c3243c020240b7000e10481800c3202c047
  | 7, 8, 2 => 0xe0481800c320089c70000e190630c8020243170002a03864060630080970000e0481800def00809700012060030c8a30240b70000e00c3205c280243170002a0381800c170a00970000e0481800cbc0243f70002203812060a80c80270002a038127b8030080970000e048180c824024c870004a0381200c3202404700012060320080b01c3f70005803812060021840970004e0880e048030c84070000e4401830402090097
  | 7, 8, 3 => 0xe0481800c17024f070000e048030c8400243070000e0a41200c0d05c0970000e0481800d110082d70000e048030c8027c00970000e190180c8170a00970000e638120603205c097000120605b0c81703c09700012060030c8020249d70000e06003294020a00970000e06003420020a00970000e048030c84f1000970000e00cf4008400240a70000e048030084002598700012060320900f0240470000e048eb00c3205c317
  | 7, 8, 4 => 0xe0481800c32009f1700008038120600202407700058038120c80210009700012060030c8b903c0970001200c021844003c0970000e0481800cf205c0970000e06003008280243f70000e0480d008400240770004c038180c8020a00970002a038120440305c0970000e048030c85510009700012060320740f02407700012060320240b01c3070000e048020243101c3f700022038120602f0c80270000e0481805c61090097
  | 7, 8, 5 => 0xe498120c8020900970000e060031c83205c0970000e0481830c0d0080970000e060030c8d10240a70000e048030c86a0243170002a03812060031a80970000e04818450020900970000e0607f00c3205c0970011b03812044030080970004e03812060030243f70018203812060ae00809700012060033d0020240b700012060030c8ba03c0470000e0481800df20080970000e060033e4570240a7000fc0880e04832008247
  | 7, 8, 6 => 0x220381200c020c43f700022108120605d0c80270001800c320a00f0240470000e048030c8027d40970000e0483205c241000970001206003009f40240b70000e0d0030c8020243170002a03834060030080970000e060030c828024c870000e04818444020903f7039f30481800c0d05c0980000e048e806032074097000530481800c320740970000e0a4930c8020240770000e048360c8020900970000e0d03300c32008097
  | 7, 8, 7 => 0xe0d01800c370080970000e0600305c610a00970000e0603205c090280770001800c320080f024bb7000220200e0481800c0270000e048030c90f024047000fa0880e0481800c1770001200c320740902c3170002a0481800c1d0240b70000e04818454510c80970000e0481803402024c47000220381200c0d0084070000e2841800c32028047000120600311832074097000a00381800c32024047000220481800c320740f7
  | 7, 8, 8 => 0x12060030f4020240b7000220383b060030c83a7000fc0880e00c32008287000220382924c030c8027000181b8030c8020240a70000e04803034170243170000e048180c8027dc0770000e04901034020240770001622c180c802090097001f603812044030080970000e0481800d1a0240470002a0386b0600300809700012060320082403c0970001206003008440243f70005808812060320080b70000e1901818c02184097
  | 7, 8, 9 => 0xe00c3205c400a00970004c038120600d008097000a03e8220381800c0270000e0481800c327e4097000220381800c3205c0a70000e0481800c027e009700012060030c8bc03c0970000e06003444020a03f70000e0d8030c8020a00970000e0607f00d1a0080970002203812060030c83c70000e048180c83d05c097000fc138220381200c327000000381200c0c0080960000e06003450020a00970000e190120600d05c097
  | 7, 8, 10 => 0x2a048180080f0240770000e0481800cf40240470000e0d01800c021840970000e061a800c020240a70002203812404030340270003e0481800c3205c0970000e04818009fd0243f70000e048034bc020243170001200c320080b0c40770000e0481800c327f00970000e048450c8020900970000e048187ec320080970000e0481800c6a1840970001200c020240b0c44970000e0481800dfa0340970000e190630c802100097
  | 7, 8, 11 => 0x2a048181cc0202407700012060030340f0240470001206003074610240b70000e048037fc02100097000fc1600e048320080970000e0481800c0d024c87000a00381800c320080970001800c320082803c09700095060030c8020240b70000e0481c034020900970000803812060034540970000e048021000901c3f700012060030080f3800970000e060031400d008097000120c80203c090c40770000e0481800c327f8097
  | 7, 8, 12 => 0xe048f4008241000970000e06032074240240a700012044030c80203c09700012060034cc020240b70000e284180d4320080a7000650381800c320a00970000e060cc0c8170a00970000e048030c86a10009700053048030c80202431700022038180c8020a00770000e0481830c020243f7000430381800c020240a70000e04803114322f00970004e0481800c3203c09700012060031cc02380097000fa0381206003800027
  | 7, 8, 13 => 0xe00c450c8020a00970001800c320240b0280470002a048030080902c317000fc0880e048030340270000e04818008090fcc47000220381200c021003f70001200c460c802024317000120e41800c320240470000e048321c0020243170002a038120607000809700022048030c80203c317000220a812060030080f7000580880e048180c80470004e0880e048180c80770003e2801800c320080970000e0d0030c802100097
  | 7, 8, 14 => 0xe04818810020240770000e04803034171000970000e19012044030080970000e048182a11a0080970002280c0e048030c80270000e0480305c090c43f70000e07003034020a009700012070030c802808097000750481800c0203c0970000e4981200c0d0080970000e0481800c32804097000220a812060031cc0270000e0481800c3d0240470001200c32030020240b70001200c32074400240b70000e0481800c1d024497
  | 7, 8, 15 => 0x2203812060030c84f70000e0a41200c02024497000fa0481800c020240b70000e048030243112404700000038320080a0c40760000e048480c8020243170002a03812060480080970000e04818044020240770000e04833120320080970000e19012060170243f700012060021840f0240770000e060030c8740240a70002a0381281c030080970000e060030c8028180a700008038120600305c0970000e0481800c32814097
  | 7, 9, 0 => 0x530481800c021840970002203812060030c8307000950381800c320240470002203812062090c80270000e0481800c028200970000e04818134020240770000e0481830d140080970001622c1800c0d0080970000e0481800c027d0097000120603214870008097000120607e1183200807700012060030340203c0970000e00cf4008400a00970000e0a49300c3205c0970004c03812060020243f70000e0481800cef024047
  | 7, 9, 1 => 0xe048183300d05c0970000e048181c002184097000220481800c021840f7000120c8021000f02407700022038120600d0080770002a0381200c0218809700116038120600202407700000060030080b0283f60000e06003140020243f70000e060030c83a0249e70002203812060030c85570000e048030c81d0243170002a03812060030740970000e048034bc021000970000e0483300c320740970000e0481812037008097
  | 7, 9, 2 => 0xe0481800c370740970000e060030c80282c0970000e0490100c0d05c0970000e0481800d33024047000120600303c090fc0470001800c320080902c0a70000e048030c8028280970001200c021840902c3170000e060033e4570a009700022038120601100c027000120606e0c8020900970001206003118021840970000e0481800c090fcc87000000481100c020240b6000650381206003034097000580880e048180c8027
  | 7, 9, 3 => 0x2a03812060021d80970003e16022048180c80270000e0481800c32008a7700022038120603205c24700012060030080f8340970000e0c802090090283170002a03818008240240a700053048030c8021000970002a0381200c090c4047000120e4180d4320080970002203812060031340270000e060030ca0c0240a70000e0481800c570245670000e060030c8d10a009700012060c30c80203c0970000e048180c8176b0097
  | 7, 9, 4 => 0xe04860044030080970000e0481812002184097000120600312c0902c0470001200c460c802100097000fc0880e048030083f70000e048321c00210009700012060320080f024c470000e060030c80284009700022048030c8021000f70000e0481800c0d5000970000e0481800c0283c0970020e0481800c32008097000224580e0481800c02700012060322d8240240b70000e3f41200c320243170000e0483200876024317
  | 7, 9, 5 => 0xe048184540d0240770000e0480305c400243f70000e060030341d0240a7000181b8030c8020a0097000fa03812060030240470001200c3205c0f0243170002a0481800c1703c0970000e0481100c020740970000e0481800cb80740970000e060030c8020289670000e4981200c020243f700012060030c8520740970000e0603205c280240770002a04803008400240b70000e048180ca1105c0970000e060030c8b60240a7
  | 7, 9, 6 => 0xe0494400c320080970000e048480c8021000970000e0481800e140080970000e06003444500083f70002a0481800c7305c0970000e04818008ea02407700064048180c81703c097000a00880e060320082470004303812060020900970000e0481800c020261370000e0481800c1d1840970000e048030c88e07409700012060032940203c0970000e048030c897848097000e60481c0c80202407700012060034200203c097
  | 7, 9, 7 => 0xe04803184090c40470000e0600300809028f070000e0d0180c8020240770000e0a403034020240a70000e0481800e150243f70002a038120cc030080970000e04811330030080970000003812044030240460000e04818008762e009700012060320900902c0470001622c1800c020243f700012060030080f0243f70000e3ac030c8020283170004c048180c80203c0970002203864060630c8027000220381800c3205c287
  | 7, 9, 8 => 0x2a0381100c020240a70000e04818330170243f70000e048030c81d10009700110060033040203c0970002239812070030c802700022038120600201c3f70001800c321400203c0970000e04818008761840970000e048320088e1d80970000e0481800c0d3440970002203812060034540d7000120605b0c8170240b70000e060030c8090280470002a0381200c020243170000e06002184240240a70000e061a800c020a0097
  | 7, 9, 9 => 0xe04818034170240770000e060030c87c0240a70002203812060030c86a7000430381800c020a009700012060030c8ba02c04700012060030c8b90240b70001200c02184400240b70000e048030c81d024e270001800c320080b02831700012060320740902c077000220381206003008ea70000e060033c8020240a700012060030c80f024c870000e3f412060031840970004203812060322e40970006503812060030243f7
  | 7, 9, 10 => 0xe2641200c0d0080970000e0483200876100097001680381204403008097000a0138220381800c3270000e0c802090400240a70000e048180440305c0970002a0381200c40024047000fa03812060030080970000e0481800d570080970000e06032074240a00970002203834060030c802700058038120603205c0970000e0d01800c321e4097000120600305c6103c0970000e048030c87d0243170002a03812060031f4097
  | 7, 9, 11 => 0xe048180c802024ce700012060034500203c0970001200c32148020243170000e0481800c4d05c0970000e0487e0c8020c40770002a038120607e0080770000e0481885803008097000220481800c320740b700012060030740f3bc097000fa0880e060030080a70000e048180c80220c0770001800c320a00902c0470000e3f41200c32100097000fc0881200c320080f7000120606e00c0d0080970000e19012060321f4097
  | 7, 9, 12 => 0xe060030c8740a0097000a01600e060320080970002a0381200c022380970000e0481800c328600970000e0481885c320080970001200c3205c4003c0970000003812044030080960001206032008240240b700022038120600303417700116038120600305c0970000e00c0d008090283170000e06003074090283f700012060034440203c3f70003e3e81206003008097000120d8030c80203c0970001800c320080902cbb7
  | 7, 9, 13 => 0xe048030c8028740970000e060030c80a0c40470002a038124785b0080970000e0481800c7d1840970002203812060034bc0270000e0481800e1c05c0970003e060030c8020240a700053048180c80202407700012060030c8bc0240b70000e060350c8020240a70000e0481800d1a1540970000e86c120603205c0970000e3d8120600d0080970003e86812060030c80270008b060030c8028640970000e0610734c020240a7
  | 7, 9, 14 => 0x650481800c3203c09700012060460c8020240770004e03812060030c804700012060cc0c81703c097000fc0381200c320740970000003812060030b40460000e060a80c8020240a70002a0381200c0210009700022048180c80203c077000a00880e060030340270000e04803184400240470000e0481800cd10243f70000e0481800c4b0240470000e06003878020a0097
  | 8, 0, 0 => 0xe04818884320080901e00003812060030c8020246780000e04a20060030c80202600003812060030c8025640980000e28412060030c809012000038e5060030c8020240a80002a03812060030c81d0260000481800c320080902c0480000e060030c8020240a01e0000481824c030c8020240b800012060030c80d0080f0260000001800c32008280240b70000e87c12060030c8020260000491e060030c8020240b80000e0488b060030c81d0260000381200c3200824100098
  | 8, 0, 1 => 0xe0481800e22008090fe0000000e0481800c322e80470000003812060030c8b9025c000000e04803008611000970002203812060030c8170260000000e0481800c4b0080970000e048181f8030c8090120000381800c320081d0a00980000003812060320740901dc000381200cf90c8020243180002a03812060033e4020260000000e0481816c3205c09700012060030c80225c0902e0000000e048180c8240240470000e19012060030340202600039812060030c80203c098
  | 8, 0, 2 => 0xe060030c8020a225026000038120609300c320240480011b0481800c320080f02600003818330030c8020a00980000e28412060030c8020260000002203812060030c81d7000000381800c320a009011c0003812060030c81d1840980000e0481800e240c802026000038124781800c3202404800012060030c8021000f026000038181f8031c832008098000000481800c0d0080902dc000381206003174020243f80000e0ec12060030c81d02600003a230481800c020243f8
  | 8, 0, 3 => 0x3812060030c8bc025c000381800c32008288a40980000e048181f8030c80202600003812060033e4021840980000e0481800c328a0020260000a80e048030c8020243180000e048e5060033e432026000038120600389c320080980002203812060030c8020ea000038128981800c3200809800000038120603200824025c00038a1048180d43200809800012060030c80203c090fe000280220381800c32008098000000381800c32008092edc000381222c030c802024318
  | 8, 0, 4 => 0xe048033e43200840026000038120622a00c3200809800000038120c8020243101dc000002a0381206002024077000120600318c320080902e0003e80e0481800c320080980000e0481800c3200a060260000000e3dc1206003008097000124041800c320080f0260003840e048180c802024078000df03812060030c80202600003812060030c8ba0740980000e048180c8c10080901e000038640481800c020243f80000e0481800c0d0081d0260000481800c4b0c8020240b8
  | 8, 0, 5 => 0xe0481800c32009510260000381800c32008680240a8000e103812060030c8790260000880e0481800c323040280000e048180c8ba008760260000004e03812060030c80970000e04818330030340202600003812394180c80209009800000038120600303409011c000381222c1800c021840980000e048eb060030c81d02600003812060030c80902c048000000381800c3200828025c000394c0481800c320080980000e0491e060030c8020260000000e0481800c02380097
  | 8, 0, 6 => 0xe060030c8020a00901e00003812060030c8020248a8000001d40e0481800c02025c0000012060030c8021100970000e0488b00c32008400260000880e0481800c32008248000000880e048030c8020c5c00000220a80e0481800c0270002a03812060030086102600003812060030c8026b00980000003812044030c802025c0000012060030080902c3f7000160381800c320080902a0000383b048030c8020243180002a0383b0481800c02026000088e103812060030c8028
  | 8, 0, 7 => 0xe0481800c320740902a0000383b0481800c021840980000e048030ca2b008090c6000039100481800c3207409800000038120600303402025c000381200c322e8020243180002a03812060032e80202600003812060030c802024968000640481800c320080f02600003812060030081d0243f80000e0481800c32009ce0260000a412060030c8020240b80000003812060021840901dc000a80e048030c8021000980000e0481800d110c874026000038e5060030c8020a0098
  | 8, 0, 8 => 0x1820a80e0481800c020260000383b048030c8021000980000e7cc12060030c8170260000000e0481830c320080970000e0481833003008090fe0000381841c030c8020240a80000003812060030243f011c000481800d110c8020240b8000120600316c320080902e000038123ac030c8020243180002a038123ac1800c0202600003812060030c802774098000000880e0481800c02185c000000e04832008400240770000e0481800c32074093220000880e0481800c32008578
  | 8, 0, 9 => 0xa80e0481800c17025c00038290481800c320240480000e0481800cba008610260000381200c322e8022380980000e048e506003034020260003840e0481800c3205c0980000e0481800cba008b80260000ac0e0481800c320080980000e0481800c32304170260000000e048180c802024c470005803812060030c802026000000220381200c3200840700012060030c8020240b0c60000381206003034020240780000e0481800c4b0c802026000038124781800c320f0098
  | 8, 0, 10 => 0x2a039100481800c020260000000e0481800c020243f7000001300e048180c802025c0039812060030c8020240b80000e048e5060c30c8020260000481800c320081d03c0980000e048eb06003008610260000580e048180c8020900980000003864048180c817025c003e822038120600300809800000038120600329402025c00038290481800cf20080980000e048183e4320080901e0000000e0481800d0800809700012060030c80d0080902e0000000e048030c817024317
  | 8, 0, 11 => 0xe048eb00c320084002600003812060038b4320080980000e0488b060320080901e0000880e060030c8020240a80000003812060030c809321c000000e4401800cc1008097000000381800c3214002025c000880e0481800cf90c80280000e0481800d110c8090120000381200c32008090283180002a03812060030080902a00003a1b0481800c320080980000e048030c8ba0084002600003812060030ca2c0080980002203a1a0481800c3200a00003910048030c802024318
  | 8, 0, 12 => 0xa00880e0481800c3200a00003812060030c8023800980002a03812060320080901e00003a310481800c320080980000e0a412060030c8020260000000e0481800c1718409700012060030c80203e3002600003812060038bc320080980000e060030c80205c0902a0008b80e0481800c32008098000160381800c320082802600003812060030c8090c40480000e3dc12060030c8020260000381800c32008680a009800012060cc00c320080f02600000012060030c80f024047
  | 8, 0, 13 => 0x3e03812060030c8020260000000e0481800d110083f70000e048181f803134020260000000e0483600c320080970000e4401206003008610260000000e4981200c3200809700000038120600345002025c0046c12060030c8020240b80000e0481800c3203409012000038123941800c020243f8000220381222c1800c3200a0000481800c32008400240b80002a0381206003008090b6000000fc0880e048030c80270000e8c812060030c80202600003812060030080901c3f8
  | 8, 0, 14 => 0x124041800c320080902e00003812060038d0320080980000e4401200c32008400260000383b048180c802024078000000588b060030c802025c001d40e0481800c32008098000000481800c320080f025c003980e0481800c320240480000e0481800d110c8020260001080e0481800c32074098000220a80e0481800c3200a0000381206003008610240a8000000381200c3205c40025c0003812061070c8020900980000e0481800c32076330260000481800c320080902c3f8
  | 8, 0, 15 => 0xe0481800cf90c8170260000381841c030c8020a00980004e0880e0481800c3200a000038a10481800c321a809800012060fb00c320080902e000038123941800d1400809800022038126741800c3200a0000006503812060030c80970000003812060cc0c817025c000580e0481800c0d008098000000880e048180c80201dc000381206003034021a00980000e048180c8021840901e0000381200c32008400240a80000e048188d4030340202600003812060030c81d0a0098
  | 8, 1, 0 => 0x123941800c320080f02600003812060030c8090fc0480000e0481800c32009f70260003980e0481800c320080980000e0481800c321cc1d0260000481800c320080f02407800000038120700303402025c000880e0481800c320086180011b03812060030c8090120000880e0481800d270c80280000e04818408030c80202600003812060030c840024048000220383b0481800c3200a00003812060038d83205c0980000e0481800c320740f0260000000e0480311432008097
  | 8, 1, 1 => 0xe01412060030c802026000038124041800c320240480004203864048180c802026000038128e01800c320080980000e048eb060320080901e00003812060030c802024c080000e0488b060030c8170260001080e048030c802024318000420a80e0481800c020260000000e048033d00210009700012060030c80203e37026000038123a01800c32008098000000381800c3207409029c000880e048180c8020900980000e048180c8ba0080901e00003812060030c802410098
  | 8, 1, 2 => 0x80381206003034020260000880e048eb060030c80280000e0481800c320080938a0000880e060030c8020a00980011b03812060030c8020260000580e0481800c020243f80000003812060030c8d1025c000381206003008680243f80000e048030c8020a0090c60000a80e0481800c020a00980004203812060030c87d026000038120610700c0d008098000640481800c320080902e0000000e0481800cf915c0970002a03812060030c8170260000880e0481800c322e8028
  | 8, 1, 3 => 0xe0ec12060030c8170260003840e060030c8020240a80000e04818070030c81d02600003812060034540d008098001f603812060030c802026000000120606e00c320080970004203812060030086102600003812060030c8025f40980000e060030c8ba008860260008ec0e0481800c320080980000e060030c80205c280260000381206003008618e809800000038120603205c0901dc000381200c320080f0243180004e0880e0481800c32026000038128e41800c32008098
  | 8, 1, 4 => 0xe19012060030c809012000048181f80311832008098000420381200c320084002600003812060fb00c32008098001ae0a80e0481800c020260000381206003008610a00980000e060030c8020900902a00003812060030c8020249e80000e048180c8020240a01e0000002203812060030c817700000038030c8020240a0c5c000002a0381800c020240a70000e0481800c3205c610260000a80e0481800cd30080980000e44012060320080901e000038128f01800c32008098
  | 8, 1, 5 => 0x2203812060030c80202a000038120610700c020243f80000e28412060030c81d02600003812060030086103c0980000e0481800c3200a190260000481800c320081d0240b8000220381206003034020260000880e44012060030c80280000e048180c8020918d02600003a230481800c320080980023e03812060030c80202600003812060030ca220080980000e04917060030c802026000038120623d00c320080980000003812061a800c02025c000000e3d81206032008097
  | 8, 1, 6 => 0xe048eb060030c817026000038120623f00c320080980000e048181f8030c81d0260000000e06003008610240a70000e048030c8021000f02600004818330030c8020240b80000e060030c80215c0902a00000012060030c80902c04700000038120603207424025c0003812060030c8ba05c0980000e0481800c0d0081702600005812060030c80203c09800000280220381800c32009c000381200c32008400a00980000010c0e0481800c02025c003f00e0481800c32008098
  | 8, 1, 7 => 0xe2841200c32008090c60000a80e28412060030080980000e048180c8c100824026000038123ac1800d1a008098000220381206003008090fe000038120624200c320080980024103812060030c802026000038120609300c3207409800000038030c80210009029c000000e060030c81d0a00970000e0491e060030c81d0260009000e0481800c320080980000003812060030c874025c00038640481800c320080980000e060030c8020a12002601603812060030c80d008099
  | 8, 1, 8 => 0xe0487e00c32008090c60000a80e048181f8030080980000e0481800c320080920e0000000e0481800c322d80970000e060033e4320080902a00003812060030c8170240a80001603812060030c8d1026000038120624400c320080980000e44012060030c8170260000381200c320084090c09800000038120c802090090c5c000002a03812060020900970000e0481800c0205c090fe0003840e048180c802090098000120610700c320080f02600000012060030c8020240b7
  | 8, 1, 9 => 0xe2841206003008610260000000e00c3200828024317000000a80e0600300828025c0003812478030c8020243180002a038124781800c020260000381206003034020e80980018503812060320080901e000048e5060030c8020240b8000e10381800c32008280260000000e0141800c3200809700012060030c8020240b01e00003812060030ca4505c0980000003812060030341d025c0037c2a03812060030080980004203812060320080901e00003812060030c81d0240b8
  | 8, 1, 10 => 0xe0481800c320096d0260000381200c320084050c098000000a80e0481100c02025c00038fd0481800c320080980000e0481800e46034020260000000e0481800c3202404700000038120600218424025c000000e0481800c02024f0700000038290480303402025c000381200c32008090c40480002a0381206003008090120000884203812060030c80280000e060030c802090280260000a80e0481824c0300809800000038123ac030c8020c5c00038120603200828024078
  | 8, 1, 11 => 0x12060030c80205c0f0260009200e0481800c3205c0980000e048180c8730080901e0000000e060031c8320080970000e04928060030c80202600091c0e0481800c3200809800000038181fc030c802025c00038120607e00c021840980002203812060030c8020a2000038a1048030c8021000980002a03812060030089702600003812060030c80251c0980002a0381800c320080902a00003812060320080f0240780000003812060033c802025c0008812060030c80203c098
  | 8, 1, 12 => 0xe0487e00c32008400260000381200c320080902c318000000381800c0218428025c00038124781800c02184098000e10381206003034020260000000e06032008090280770002203812060030c80203e000000fa0880e0481800c0270000e060030c80215c280260000398e048180c8020240780016803812060030c802026000038122681800c3205c09800000038120c80209040025c000580e0a41800c320080980000e048186a0030c8020260000000e0481800c321f0097
  | 8, 1, 13 => 0x880e060030c802029c0003812061110c8700080980000e060030c8021840902a0000880e0481800c3234c0280000e0481800c020e8090fe00003a490481800c3200809800000038120610734c02025c000000e0481800c320080970000e0ec1800c320080902a0000381206003034020900980002a03812060032b802026000038120600300861024048000000381200c0d008090c5c000880e0481800c321cc028000000381206003074090fdc00038123941800c32024048
  | 8, 1, 14 => 0xe060030c8020a1b70260000000e048180bc320080970000e0481800c021840902e000038120603200824024c480004203812060030c8170260009280e0481800c320240480000e0a412060030c81d0260000000e048182a0320080970000e048030c802100090120000003e0481800c320080970000e0481800c32009b202600003812060f90c80209009800012060030c80203c092760000000e00c32008400a00970000003812060350c802025c0003812478030c802100098
  | 8, 1, 15 => 0xe3ac1800c320080902a0000a80e0481800c022200980000e04818930030c8020260003840e0481800c020243f80000e060033e432008280260000381206003444320740980000e04913060030c80202600003812060030c8170a00980000e0488b060320082402600005812060030c8020240b80000e04818070320080901e00003a4b0481800c320080980000e048e5060030c8020260000381800c322e8020240a80000e0480318c32008090c60000a80e0481800c63008098
  | 8, 2, 0 => 0x12060030c8020e80f026000038a1048180c8020240780024a03812060030c80202600003812060030c81d0243180000e0481800c3205c0f02600000008038120600300809700022038120601c00c3200a0000000e04803034021000970000e0481800c02090090fe00000012060030c81d03c0970002a0381206032008240260009340e0481800c32008098000000381200c02024310fdc000004204818174320080970000e0481800c320080915a0000381200c32008400240b8
  | 8, 2, 1 => 0xe603812060030c81d0260000880e28412060030c80280000e048180c802092500260000a80e060030c8020a00980002a0381206003008e002600003812060030ca4f008098000000381800c3205c09029c0003829048030c8020243180002a038290481800c02026000038120600318c021840980000003812060030c83c025c0003812060030c80d074098000000383b060030c83a025c00038120600300861938098000000382924c030c802025c0003812060030c87305c098
  | 8, 2, 2 => 0x2a03812044030c8020260000381200c630c8021000980001294c1800c320080902e00003910060030c8020240a8000000880e048180c802091c00038129481800c320080980000e048180c8021842402600003812060030c802024f080000e0a41200c320340202600003812060033e40d008098000120610700c320080902e00003a510481800c0d00809800000038124040303402025c000383b048180c8020900980000e048181f8320080901e0000580e0481800c32024048
  | 8, 2, 3 => 0x381200c02100090fdc000001200c320080f024317000000a812060030080f025c000880e0481800c3280002800022038120607e00c3200a00003812060930c802024078000e603829048030c8020260000000e06032008280240770000e0491e060320080901e00038412060030c80203c0980000e0480344432008090c60000a80e0481800d110080980015a03812060030c8020260000481800c323040203c0980002a038120600316c0202600003812060030c802024808
  | 8, 2, 4 => 0xe0481800c3200a12026000000220381800c320082870000e048188d4030c8020260000880e0491e060030c80280000e060030c8021842802600046c0e0481800c320740980000e048180c8ba008240260003e82203812060030c8028000000a812060031cc02025c0003812060030c81d1000980000e0a41206003008610260000383b060030c8020a00980025403812060030c8020260000a80e0481800c020243180000e0488b06003034020260000481800c320082403c098
  | 8, 2, 5 => 0xe60a80e0481800c020260000381206003444021840980000e04818958030c80202600003829048030c8021000980000e0481800e550c802026000038120610700c320240480000003812060030c84f025c00038123ac180c8020900980002203812060030c8020120000004e0880e0481800c327000120600344432148020260000a80e0481800c0d0080980000e0481800c32074090fe000038120601c00c3205c0980001603812060030c8020260000880e0481824c030c8028
  | 8, 2, 6 => 0xe060030c8ba00828026000000580381206032008097000000481800c021840f025c00038124041800c3207409800000038120600d0080901dc000000e0481800c321540970000e0481800cf9008090fe0000481800c320085703c0980004203812060320081702600003818598030c8020240a80000e048180c8020240b01e0000880e0481800c320089780000003812060030c8090c1c0008812060030c8020240b80025703812060030c8020260003980e048030c802024318
  | 8, 2, 7 => 0xe048181f8030c8170260000a80e0481800c021000980000e0488b06003008090fe0000001200c320084003c097000000880e0481800c0d009c000011603812060030080970000e3ac1800c32008280260000000e048180c8170900970002203812060030c80202e0000000e0481800c4d0080970000e0ec1206003034020260000381200d110c8021000980000e28412060030c8170260000000e04818044030080970000e060030c8020a2580260000481800c32008170240b8
  | 8, 2, 8 => 0x381800c3205c28025c00038124781800c3205c0980002203812061d800c3200a0000880e0481800c320240480000803812060030c8020260009680e0481800c320080980002a0381206003008090fe0000381206032008240240a80000e04a53060030c80202600003a590481800c32008098000e603812060030086102600003910048180c8020900980011b0381200c32008090c60000a91b03812060030080980000e0481841c030c8020260000481800c322e802110098
  | 8, 2, 9 => 0x22038120600318c3200a0000a80e04901060030080980000e0481800d150c802026000000e60481c00c32008097000000381206002024070fdc000481800cf90c80203c0980000003812060034540d025c00038640481800c32074098000e60381200c32008400260001602203812060030c8028001f60a80e0481800c020260001080e060030c8020240a80000e0481800c0d2e802026000038120609300c3205c0980000e5bc12060030c8020260000000e1901818c32008097
  | 8, 2, 10 => 0xe0481800c3200a0202600003829048180c8020240780000e060030c80203c0902a00000012060030c81d0240b70000e0481800c320093d0260000381200c5d0c802024318000000880e0481800c020fdc000000e0d01800c320080970000e0ec1206003008090fe00046c0e0481800c021840980000e96c12060030c8020260000000e0481800c321a80970011b038123941800c32026000038123ac1800c0d0080980000e4401800c32008280260000000e0481800c023a8097
  | 8, 2, 11 => 0x22038290481800c3200a0000381800c3234c020240a80003e08812060030c802026000039790481800c320080980002a0481800c320080f0260000381200c3200840024e2800012060030c8020e80902e0000000e0481800c0d05c0970000e060030c8730080902a00046c0e048030c8021000980000e56c12060030c802026000284120e41800c320080980000e0481800c3205c0902e000038120600300861970098000d603812060030c8020260000880e0481800c32008098
  | 8, 2, 12 => 0x3e0880e0481800c3200a0000381206032008090c40780000e048eb06003008090fe0009800e0481800c320080980000e0481800c5d008610260000381297c1800c3202404800000048180c80203c0901dc000381800c32978020240a80000e0481800c0d0080902a00003864048030c8020243180002a038640481800c020260000000e0481800d2f0080970000e97412060030c809012000039100481800c0d0080980000e04818444320080901e00003812060032e8020243f8
  | 8, 2, 13 => 0x15d03812060030c802026000000120600311832008097000420381206032008240260000000e048180c8700080970000008812060030c80203dc00038129841800c3200809800012060030c8021840f0260000381206032034020240780000e0481800c320080927600038412060030c8020240b800000038123a0180c802025c000481800c32304020240b80000014c12060030c802025c000ec12060030c80203c0980002203812060034443200a0000880e0481800c5b0c8028
  | 8, 2, 14 => 0xe04a5f060030c8020260000381206003884320080980002203812060030c80d00a0000481800c320080f62c0980000e048180c8020902802600003818070030c8020240a80000e19012060030086102600003a5d0481800c3200809800000038120600305c090fdc000381800c3200828024bb8000e603812060320080901e0000481800c32008240240b80002203812060030c8020c60000381200c5d0c80210009800000048030c8020240b0c5c000002a0481800c020240b7
  | 8, 2, 15 => 0x12060030c80215c0902e000038290481800c3205c0980000e1901200c32008400260000000e0481800c320740970000e0481800c020240a0fe0000381200c320081d0243180002a03812060030081d02600003812060320082403c098000223980e0481800c3200a000038120610700c3213c098000420381800c3200828026000039100481800c020243f800012060030c8ba0080f0260000a80e04860060030080980000e0481800c320080916a0000000e0481812032008097
  | 8, 3, 0 => 0x38120603200876025c0003812060320080901c3f80000e048cc00c32008090c60000a80e048183300300809800000038180c80209009029c000000e048030c8090c4047000000a80e0481800c09011c0046c0e048180c8020240780000e98812060030c8020260003840e0481800c320240480000e048180c8021000901e000038a1060030c8020240a8000000481800c021840902dc0003812060030c8c1024048000123ac1800c320080f02600003812060321cc02090098
  | 8, 3, 1 => 0xe7cc12060030c80202600003812060030081d1840980000e048e5060030c81d0260000381800c321cc020a0098000000481800c3205c0f025c000891b03812060030c80280000e0607e00c320080902a0000880e0481800c3200840800000048030c8021000902dc000000e0481800c020244970000e060030c8020a00f02600003812060034443205c0980000e0481800c3200a6302600003812060030ca4600809800000038fd0481800c32025c00038128e4180c802024078
  | 8, 3, 2 => 0x38120cc030c802025c000381800c32008090280480000e0481800c3200a6502600003a640481800c320080980000e0481800c32034170260000381200d110c90f008098001100481800c320080f0260003840e0481800c320080980000e4781800c320080902a0000381800c3234c020a0098001680a80e0481800c0202600003812060030c8170243180004203812060030340202600003812404180c8020240780002203812060030c8020fe0000880e0481800c320092c8
  | 8, 3, 3 => 0xe060030c80225c0902a000038120601c0c802090098000e603812060030c81702600003812060030c80299c098000580880e048180c8020260000481800cf90c8020240b800022038124041800c3200a00003812060cc00c021840980000e99812060030c8020260000381200c320081d100098000000381200c32008090c5c000002a03812060030080970000e0481800c0d008280260000000e0481800c610240470000e0481800c32009350260000481800c320080f0240a8
  | 8, 3, 4 => 0xe04a69060030c8020260000381800c320080902c0a8000fc0880e0481800c3200a0000381200c32008090c40780002a03812060030080901e00000012060030c85200809700000038120607e0c80201dc000880e0481800c5d0c80280000e048cc00c32008400260000000e048030c8400240470000e0481800c32009310260000000e0481800c321f40970000e0481800d2f0c80202600003812060030340203c0980000003812060030dc02025c00038120626800c32008098
  | 8, 3, 5 => 0x381244c1800c32025c0046c0e0481800c3205c0980002a0481800c320080902e00003812060030c81710009800000038120600300861025c000000e048030c802238097000420381206003008090fe00003818070030c8020a0098000123ac181b8030c802026000039260481800c320080980000e19012060320080901e000038a1048180c802090098000000381800c0d00809029c0003812394030c8020243180002a038123941800c020260000000e0481800c022e0097
  | 8, 3, 6 => 0xe0481800c0203c090fe0000381206003008610240780001603812060030c81d0260000000e048030c802024e270000e2841800c320082802600000012060320080902c0770000e9ac12060030c8020260000000e048030c8021000970000e048181f832008240260000880e19012060030c80280000e0481800c020a0090fe0000000e0491e16c320080970000e04a6a060030c80202600003812060033e4320240480000e0481800c3205c090fe0009340e048030c802024318
  | 8, 3, 7 => 0x2a03812060030c8090120000381200c32008400240780000e0607e00c32008280260000381200c32008409b40980000008812060030c80202dc0000012060030080f3bc09700012060030c8021840902e0000381222c1800c320240480000e0481824c32008240260000ec12060030c8020240b800000038180c80209028025c0003812478180c8020900980000e048e50600300861026000038120607e00c322f00980000e04901060030c8170260000481800c329b0020240b8
  | 8, 3, 8 => 0x2203812060030c8020760000481800c320082803c0980000e060030c8020a0090120000000e048180c80901c0470000e2841206003034020260000481800c322e8020240b80000e0481800c32008093120000381800e2d0c8020240a80000e4781800c32008280260009b812060030c8020240b8000420481800c320080f02600003812394030c8021000980000e0481800e360c80202600003812060033e432008098000000381800c020240a0fdc0003a510481800c32008098
  | 8, 3, 9 => 0x123ac1800c320080902e0000580e048030c802024318000160a80e0481800c020260000381800c32008970a00980000e0ec12060030c80901200003812060f90bc320080980000e048030c8021a0090c60000481800c320080f9c00980000e9bc12060030c8020260000000e04818034020900970000e0481841c030c81d02600003829060030c8020240a8000003f00e048030c802025c000381206032008240240b80022e0381800c320080902a0002800e0481800c32008098
  | 8, 3, 10 => 0x12060030c8d30080f02600000042038120603205c0970000e060030c8020a00902e0000381206032008249c80980000e06003444320080902a0000381800c5b0c8020240a800000038123b01800c02025c00038120607e00c0d0080980002203812060cc00c3200a0003980e0481800d33008098000000880e0481800c32011c000a80e0481800c320080980000e0481800c3218409012000038120600300861024f080027103812060030c802026000038640481800c3205c098
  | 8, 3, 11 => 0xe0481800c021a06102600003812060030ca6c0080980000e0481800c322e8090120001380e0481800c320080980000e04a74060030c8020260000000e0481800c020242d70000e2841206003294020260000381206003034020240480000e060030c8020240a0c600000012060030c8170240b70000e0481800e730c8020260000000e048180c8020240770000e0481800c32008091720000000e06003034020a00970000e0491e06003034020260000001800c320080f0240a7
  | 8, 3, 12 => 0x160381200c32008400260000381200c3200868100098000e60381800c320080902a0000000e04818008240243f70000e0490700c32008090c60000a80e0481841c0300809800012060030c8020240b02a000038123ac1800c320240480002203812060030c81d0260000002203812060030c80270000003812060030c879025c0044012060030c8020240b80000e2841206003008090fe0000381800c32034020240a80000e0ec12060030c8020260000580e0481800c02184098
  | 8, 3, 13 => 0xe0481800c328ac0202600003829048180c8020900980000e0481800c32076750260000880e0481800c320080780000e0481800c322e8020260000000e060030c80221809700000038120603234c17025c0000012060030c8020249d700000038120600300905025c00038124781800d080080980000e9b812060030c8020260000381206003034020240b80000e048181f803008090fe00003812394180c802024078000000f8220481800c32009c00038eb0607f00c32008098
  | 8, 3, 14 => 0x11b0381800c320080902a000038120610700c0218409800012060030c80203cef0260000381800c32008400240a80000e048eb060030c8020260000381206003008090fc0480000e19012060030f4020260003840e0d01800c320080980000e0481800c320080934a00003812061c500c320080980000e284120d8030c8020260000880e048e5060030c802800000038120600345432025c000000e06003008280243f70000e0491e06003008090fe000038120622a00c020243f8
  | 8, 3, 15 => 0xe56c1200c32008090c600000012060320082403c0970000e048eb060a80c80202600003829060030c8020a00980000e048030c802102760260000880e048030c802024318000220a80e0481800c020260000004a0381200c320080970000e04818444320082402600028412060030c80203c0980018203812060030c8020260000381800c32008090283f80000046c12060030c868025c0003812060030c8090280480000038412060030c80202dc00039100481800c32024048
  | 8, 4, 0 => 0xe0481800e780c8020260000381800d110c8020a00980000e0600316c32008280260000381206032034020900980000e0481800c020240b0fe000048181f8030c80203c0980000e19012060320081702600003901060030c8020240a80000e04900060030c8020260009dc0e0481800c320080980000003812060030c817025c000381200c32008170243180002a0381206003008170260000381206032008240243180000e0490700c3200840026000038120600318c0d008098
  | 8, 4, 1 => 0x420481800c320080902e0000481800c320080f024048000220381206003008610260000381800c3200828024318000000381200c3243c02025c00038121f803114320080980000e0481800c32008093220000000e2841800c320080a70000003812394030c897025c000381800c5d0c8020240a8000120609300c320080f0260003980e048180c802090098000002800e060030c802025c000001800c320082803c097000124781800c320080f026000039100481800c32008098
  | 8, 4, 2 => 0x381206032024070c1c000381206032008244240980000e0481800c63008090fe00003812060030c8020242d8000220381200c32008400260000481800c32008280240b800012060030c80225c0f0260000a80e04818044030080980000e060030c80d008280260000000e0481800c3228c0970000e0481800c0205c61026000038123941800c3205c0980000e0a41206003034020260000580e048180c8020240780000e0481800c3200a450260000000e0481800d1a008097
  | 8, 4, 3 => 0xe04818598030c80202600003812060039e4320240480000e048180c802090090fe00003812060030c8c10740980011b038120603200824026000038f60481800c320080980000e0481800d11034020260000000e0481800cf40080970000e048030c80205c400260000381206032008241000980000e1901800c320080902a00003812060030c8020247a8000220580e0481800c3200a0003840e04818120320080980002203812060030c8021a20003980e060030c8020a0098
  | 8, 4, 4 => 0x3812060030f402025c0003812061070c8020240780000e048030c8020e8090c60000a80e0481800c020e809800000060030c8020240b029c000481800c3234c020240b80000004839060030c802025c00000580880e048180c80270004203812060030c809012000038122681800c320080980000e04a7a060030c8020260000000e048030c81d024317000000a80e0481800c1d025c009200e0481800c32008098000e103812060030c81d02600000012060030340203c097
  | 8, 4, 5 => 0xe0481800e790c8020260000481800c630c80203c09800022038120610700c3200a0000000e0481800c023bc097000fc0880e048030c802026000038124741800c320080980011b0383b0481800c3202600003812060030c802024bb8000000381200c0202431125c003980e0481800c0d0080980000e060030c8020a0090fe00003812060030c8280240480000e0a41206003008090fe00046c0e060030c8020a00980000e0490106032008240260000381800c32008400a0098
  | 8, 4, 6 => 0x481800c0203c090fdc00038123941800c320e80980000e0481800c320767b0260000a80e0481800cc1008098000e1038120cc030c80202600003812060030c8730240480004203812060030c802026000038123ac1800c321540980000e4041800c3200828026000038640481800c322e40980000e0481800d11008090fe0000000e0481800c1d1840970000e060030c8020740902a00003812060030c80f024048000002540e060030c802025c007900e0481800c32008098
  | 8, 4, 7 => 0xe048030c802090090c60000a80e0481800c02090098000000381200c3207440025c0003818330030c8020240a80018503812060030c8020260000000e060030c809028047000000a80e04803008090c5c0003812060030c81d9f0098001e603812060030c80202600003812060030083a1840980001603812060030c8170260001d40e0481800c020243f80000e0600344432140020260003840e048030c8020243180002a3840e0481800c020260000000e0481800d33008097
  | 8, 4, 8 => 0xe103812060030086102600028412060030c8020240b8000e60381206003008090fe00003812060030c8029f8098000003e80e0481800c02025c000a412060030c80203c0980000e4a01800c320080902a0000381200c320083a1000980000e04a6800c32008090c600003864048180c802090098000000481800c4b0080902dc0003a7d0481800c320080980002203812060320080901e0000381800c5d0c8020a0098000e103812060030dc0202600046c0e0481800c0d008098
  | 8, 4, 9 => 0xe04818070030c8090120006b80e0481800c320080980000e0481841c030c8170260009fc0e0481800c320080980000e0481800c02184240260000000e060030c8020240a70001206003444320080f0260000000e04803008610243170000e1901800c32008280260000398e0481800c32008098000120600316c320080f0260000880e0481800c320081780000e0481800cf90c81d02600000000038120440300809600000048180c8020900902dc000a80e0481800c0215c098
  | 8, 4, 10 => 0x11b0381206003008090fe0000002a0381200c021000970004203812478180c8020260000481800c320080f0243180000003812060322d824025c0003812060031740d008098000e10381200c320084002600003812060030ca5e0080980000e0481800c0218680026000048181f8030c8020240b8
  | 9, 0, 0 => 0x38120600344432008098038120600316c32008098038290481800c320080980000e0481800c020243f7038120600318c320080980000e0481800c0d00809703812060030c8020240b803812060030c80225c09803812060030c802024048038120609300c320080980000e060030c8020a0097038124781800c32008098038120607e00c320080980000e048180c802090097038a10481800c32008098038120601c00c32008098
  | 9, 0, 1 => 0x3812060030c8020240780000e0481800c3200809703812060cc00c320080980000e0481800c3202404703812060030c80207409800012060030c8020240b7038640481800c32008098038120600317432008098038124041800c3200809803812060030c8020243f846c0e0481800c3200809803812060030c8021000983980e0481800c3200809803812060030c80d00809803812060030c80202431800012060030c80203c097
  | 9, 0, 2 => 0xe048030c8021000970000e0481800c0218409703812060030c80215c09803812060030c8020900980000e048030c8020243170002a03812060030080973840e0481800c3200809803812060030c8c100809803812060030c8020e80980000e0481800c3207409703812060030c80205c0980880e0481800c32008098038120610700c320080980580e0481800c3200809803812060030c8021a0098038123941800c32008098
  | 9, 0, 3 => 0x3812060030c87300809803812060030c80203c09803812060030c8020a00981080e0481800c3200809803812060030c8020240a8039100481800c320080980000e0481800c3205c097038123ac1800c3200809803812060030c8ba0080980002203812060030c802703812060030c8021840980383b0481800c320080980000e048180c8020240770a80e0481800c320080980381222c1800c3200809803812060033e432008098
  | 9, 0, 4 => 0xe060030c8020240a703812060030c8d3008098
  | 10, 0, 0 => 0xe0481800c32008097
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
  | 0, 0 => 0xfc00e0f807c03f0000000000001fffff00001fe01fe0000003ffffe00003fffffcfe01ce0e039b9c5d800000000fc00e0f807c03ff0f0f0f9e0738380e6e7177555555dbbfffc000000fc000000000000007ffffc0000000000000
  | 0, 1 => 0xffffffffff0000003fffffe0000000001ffffff8000000000000fc03300330d980000000001f806600661b3ffff00000000000000000000001fffff00000000000003fffffffffffffc000000007fff8000001f807ffffffb3
  | 0, 2 => 0x7003ba0a0a0e9dfffffffff00001ffffffff00000000000fc03fffffcd980000000001f807f807f800039c1c07373fbb0000000000001fffff00001fffe007f00000000000fc03fc03fcd98000000003801df850787cf
  | 0, 3 => 0xfffffffff8ffc40f5f0f06000000000007e00000000003f18f8fe3231d1155555448800000000000007f807f8000000ffffffc0ff0000000980001c0000f8001fe01fe70ffffc0000000003ffffffd980007f8003ffe07f807f9f3
  | 0, 4 => 0x7003bf000f0306000000000e0077c141c1f3ffffc00001ffffc0000030181ff8f83fc1fe00787878300000000007003b00000000000000000000001ffffffffc000000001c00effe83ffa7000000000000007f807f9b3
  | 0, 5 => 0xe00000e007003fe0e0e0f9e0738380e6e7177555555cabfffc039f00fcf00000000070000073e0001e6666001b8ffffff00000000fffffffe1fffe01cf807e79ffffffeec0003ffffffff03fffffcffffff800003ffff80007fe03
  | 0, 6 => 0xe3e000e7c03f3ccccccc8000001fe000fff81fe00007c3f00383e01f00ffc3c000e600007ffffc00007fff800000000ff0007ffc0ff00ff001c7c001cf807e799999996ec0003fc001fff00000000000000000003801d800000000
  | 0, 7 => 0xe3e000e7c03f3c000000001fffe0000000001fffffffff8000039f0000f3333302dd80000e00039c5dd5505576e039cffffff38bbffffaaffc0000380e6000015554005b3fffc0000000003fffc000000000000039f9dffd07ffff
  | 0, 8 => 0xfc00e0f807c03f000000001fffe0000000001e1e1e18000003fc001fff03c003c0e1ffff80000000005555556001c1fff183fc0c3fffffffffffffc1f00f807ffffffff3c0000000000fc03fc03fcf9ffff807ffc001f807f8060c
  | 0, 9 => 0x380000707383ba8a8a8edc0738380e6e7177fffffffff8f80039f00fcf3030302c581ff8f83fc1fe07ffffffffffff00e7c03f3cccccccb77fffe01fff0007fffffffffc0000000000fc00000000007e00707c03e01ff87878600
  | 0, 10 => 0x3800007003838888888a55c7f839cfee7f7e0000000000e70701cdce2eea802a8b17e31f1fc647fa27faaff9b30000ffffffffffffffffffffffe0000000001999999000000000001c00ef828383e780007ffffc00006666001b8
  | 0, 11 => 0xfc00e0f800003cf0f0f0f9fc7c001cf8000799999996eff0000000000003c3c3c3007ffff07c03e01f8000000000000e00007c000f000f0387f801fff00ffffe000000000000003ffe000fffc03fc067e00707c03e01ffffffffff
  | 0, 12 => 0xffff1c073738bb0000000000001fffff00001fe00006c3f18f8fe3231d13fffffffffe007fffffe01ffffff87ff0000e0f8000000f0f000399ffffffffff81fe01fe01930707ffc60ff030ccccccd2200000073e000007fff801b8
  | 0, 13 => 0xfc631cf8cf3884aa55aa2c5fffe0000000001fe01fe0000e70701cdcfeeffeabffff80000000001f807ffffffff0000e0ffc00000ffff003f80738380e6e71775554005b00003fc001f0003fc03fcf981ce0000000000555555600
  | 0, 14 => 0x39c1c07373fbb000000001f801c1f00f807f414141d3bfffc039f00fcf3ffffff0001ce0e039b9c5dc4444452ae3e00000000000cccccc8000001fffff00001e1e0007300003ffffe000000003ff01fe00707c03e01fe0606058b
  | 0, 15 => 0xfffff80000ff00003e1ffffffffffffffe1e1e1f3c0e7000001c00eeaaaaaba77ffffffffc7fe22fafaf8b1fc0000e7c0003cfffff0f77f801ffffff807e0000000000e70701cdce2eeaaaaab0000007f8c1fe061fffffffff
  | 1, 0 => 0xffff1ce7f73fbf0000000000001fffff000015554005b00e70701cdcfeeffc03fcd9f0000073e0001e60606058bffffff0007ffc00000000000738380e6e7f77dd55ddffff0007c1fe0ff03c3c3c31800007fffffffe0000000000
  | 1, 1 => 0x3ffe007ffc000f00ff03860001fe000fff81540154588000000001f00ee8283c3a7ffff8073e0001e7ffffffbb00000000000000ffff00001fffffffff00000000000003f00383e01f00ffc003c0c181ce0003801c1c55555572a
  | 1, 2 => 0x1c00073880aa00aa2c40739fe0e6ffff6000000003fffc00001fffffffffffffffff8073e01f9e55555572a0000ff00000000ff00003e00739c7f1918e89555555a478e00039f00e0f3333322dd8000000003801d800000000
  | 1, 3 => 0x7003bc000c03060739fffffe71760000000000003fffffffffc000000007ffff07fe3ff9f8000000000000ff0007ffc00000000000001fe000ffff7ff41ffffc00000000000003fffffc007fff8073e01f9e78787878b
  | 1, 4 => 0xfffffffff83f3c000000001ffffffffff81fe67fe679338f80039f00fcf3333000dc7ffffffffc7fe20faf8f830fc00e0f800c004505050102383e01cf8f8187999866ee3fffffffffffffffffc00fe00007ffffc00007ffffffff
  | 1, 5 => 0x39c1c073738bb555555123f80001c0000079e1e1e1e2c00000000000003300300d981ce0003839c1dd5555576efc00e0f807c03ff0f0f0f1600000000007e019801fe6cc0000000000fc03ffffffddfe00707c03e01ff800781c3
  | 1, 6 => 0x39c1c07303838aaaaaaedc07fe3e0ffe7ff75f5f5fdf8000000001c00effffe83a77fffffffffe07f800000000ffff00e7c03f3cffff0037000000000007e01ffff986cc0fff83e000ff03c3c03ce60000000003ffffffff80003
  | 1, 7 => 0x1fffff183fffc333333f489c03e3fc07001f987878762c0e70701cdce2ec0000000001ce0e039b9c5dd0505074effff000007ffff000000001ffffffffffffff555555db80000701cdc00eeaaaa83b771f00073e01f9e44444452a
  | 1, 8 => 0xfc63e3f8c8c044005500001c00001cf8000780000000000003fc001fff0003fc030601ff8f83fc1fe00000000000000e00007c03bf0a0f0f9fc7c001cf807e786666669100000039f000003333000dc71f07ffffc1f9e000000000
  | 1, 9 => 0x7003bffffffffff801c1f00f807e0000000000000000000fc03ffffffffffce7e7f9bfc5ffd7d7d7efe3e0ff183fc0c3cccccc889f80001c00e007fe1e1e1f3c7e0f8c7c23e1e2666666957e31f1fc6463a2000000000
  | 1, 10 => 0xffffff003bffffe0fffffffc0000f8001fffffff0ffffffc000000fffc0003f87fff80000000000000001ffe00000e000003cc0c0c0b17ffc1c1ff8ffe7e0000000000e70701cc00002aaaaabb67e00707c03e01f878787830
  | 1, 11 => 0xffff1ce7f73fbfffffffffe000039cfe00001fffe007f00e70701cdce2eea802a8917e318e039863a255552a96dfc000000003f00fcf0fcf66000000000e7077554155dbbffffffffff00fc0000000000007ffffc00007fff801b8
  | 1, 12 => 0x7003bf0f0f0f9ffffffe000fff81fffffffcc0e73fc1cdfffeffeabffff80007ffffc00007fffaa9fd0000ff0007ffc0a000a0285fffe01fff0007e000000003ffffffffffffffffffff0000007f8c1fe061800000044
  | 1, 13 => 0xe7c03f3c00000037607fe3e0ff07f801414140838ffc039f00fcf33f3f3eddf1f00073e01f9e7fe67fdbbffffffffffffffff00ff3e60001fe000f8180660066103fffc039f00fcf3fffffffffe00707c03e01ffff87ffcf
  | 1, 14 => 0xe3e000e7c03f3cffffccb77f801c1f00f807fffffe1f3ffffc0000000003ffffff01ffff807ffc1f9fe67fe67bf1c1fff183fc0c3222222488000001cf807e019999986ec0e73ffffffffec000000000e0fff8c1fe061800000000
  | 1, 15 => 0xfc00e3f800c744555055123c7c001cf807e799999997fc0e70701cdce2effffeabb700007f8003ffe07ffffffffffffe0f807c03ff0f0f0f9fc7c001cf807e79fffffffff8ff0739fdcfeffbbbbbbff81ce0f83ff9ffdd5555577e
  | 2, 0 => 0xffe0e0ffc7ff3ffcfcfcffe000001cf807e78000000003ffffffffff03fccffccf2601ff8000001fe00000078000000ff0007ffc0ffccffbf7f801c1ff8f807ff9f9e1fff8f83ff9f1ffff3ff33fefd80007f839bffe07fd57f9ff
  | 2, 1 => 0xff0007ffc0cc00cc36607fe3e0ff07f801e1e1e0000e70701cdfffeeaaabffb781ff8f83ff9ffd800000000ffff00fff8003f00aa00c180001fffff00001ffffffff000007c0000ff003c003c1870000070001f9e6660665bb
  | 2, 2 => 0xfc00fff807c03ffff0f0ffffffffe307f8187ffffff9100e70701cdcfeefbaabbbff81c00003801f9c6644665bb039c1c073738bbffaaffeddfffe0000000001ffffffa47ffffffffffffff333332ddf1f07ffffc1f9e7fffe65ff
  | 2, 3 => 0x39c1c073738bbff00ff001f801fff00fffffffe1ffffc0003ffe01fff03ffc3fcff80000000001f806666665bbffff1c073738bbffffffeddc7c001cf807e799801986cfff80039f00fcf00000000001ce000003801dd0505074e
  | 2, 4 => 0xf0f0f0f9e0001fe000fff81fffffe7cc000070001ce2ee828283a701ce0f83ff9c5dd7d7d577e0000ffffffffff000000377fffffe307f8186666666913ffffffffff03fc000000007e00000003e01f800078603
  | 2, 5 => 0xe3fc00e7c03f3ceeeeeef7607380000007e01dd55ddecc0ffc7c1fe0ff003c3c00180000000000000055555576e0000ff183fc0c30000000003801fe307f80066666609100003fc0000fc03fc03fcf980007fffffffe07f807f9f3
  | 2, 6 => 0xe3e000e7c03f3cffffccbfe0001fe000f8001fe01e07cc0000000000000003fc03060000000003801dd5505574ee3e00000003f00ccccccb66383ffe307f8186606060910700f8c60230100444444007e31f07c0060022aaaaa881
  | 2, 7 => 0xfc63e3f8c8c7445500551220001fe307fff81fe67fe7dff18c0000031d1000015400ffff8073e01f9e7ffffff2afc00e0f807c03ffafafafdfc7c001cf807e7901010142bfffffc001f0303ffffff207e00707c03e01fe00060183
  | 2, 8 => 0x1f1f003800c0030303001c7c001cf807e799999ffeec0003ffffe00003fffeabff00007f8c1fffe1ff807f9f7ffff000000000000ff00c01c7c001cf807e79f9f9f9ffc0003fc001fff03ffc3fffffe31f1fc64602208aa88800
  | 2, 9 => 0xe3ff00e7c03ffccccccfb76000000000e0077555555db80e70701cdce2eeabfeabb771f07ffffffffe7fffffdffe3e00000003f00cc00cc367f807c7f01f80ffe3e3e3f3c0003fffffffffc000000fe00000000039c1dd4505476e
  | 2, 10 => 0xffff00fff83f3fccccccb76000001cf807e019801986cff000038000fcf3ffc3ffddffff807ffc001f80000060cffff0000003f00cc00cc367c7c001fff07e7f9999996fc0000000000000155555448ffffff839bfffd800000000
  | 2, 11 => 0xfc63e0f807c03ff5f5f5f9e07fe3e0ff07f8000001e0c3ffff83e0000003ffffffe600007f8003ffe07faaff9f30000ffffffffc0ffff003f9fffff9fe6ff17ffffffffbc707c00001f030c0000cd0000000000001f806666661b3
  | 2, 12 => 0xffff000007ffff0000aac05f801ffffff807fe1e1e1f3c0ffc7c1ffcffeeaaaaabb701ff8e039b9ffdd55557f6e0000ff183fc0c03333330880001fe000fff81fffffe7fc0e70701cdce2efbbbbbbff80000000039f9df650767ff
  | 2, 13 => 0xff9cfffffff8bffffffaffe0001fffff00001fffffe7fc00000000000000cccccd227e00707c03e01fffff800000000ffffffffff0000002dc0738380e6e7177ffff55ffbfffc001c00fce3ffffffddfffffffffc1f9e7ffffffff
  | 2, 14 => 0xfc00e0f807c03ffffffff9ff8c7c7f1918e888888882440ffc701cdce2eebebebfb771f00073e01f9e000000000fffffffff8ffc40000000000001fffff00001ffff997fc0003fc001fff03feabffffffff8073e01f9e7ffffffb8
  | 2, 15 => 0xffff00e7c03f3fccccccf77fffe0000007e01ffffff80000000000000000000000fff1f00073e01f9e667fe67bfffff00e7c03f00fffffff77f801c1f00f807fffe1fffff8003ffffe000f3ffff02ff81ce0f83981fe0078507830
  | 3, 0 => 0x3ff1f07f83fc00f000f061fffe01cf807e79ffffffe2fffff83e01f00ffffffff007fff800003ffff80007f803ffffff183fc0c3ffffffc01ffffc1ff8ffe7fffffffffc0003ffffe00003ffffc3ff81ce0e039b9c5dd5557ff6f
  | 3, 1 => 0xfffff80000cc0000361f801ffffff807ffffe007f00f80001f00fc00303030187e31f1fc6400002aaaaa8900000e0f807c03f00000039fc7c001cf807e79ffffffeefff8003ff00fcff33f333df81ce0e039b9c5dffff80000
  | 3, 2 => 0xffff0000000000ffffffff80738380e6e71760000000000000000000fc03fc03fcf98e0fff8c1fe0619980198401c1fff183fc0c30000334880001fffff07e01fffffe7fffffc038000fcf3ffffffdd8e0fff8c1fe061999980044
  | 3, 3 => 0x1cff0037c0c3332233489fffe01cf80007801fe0182000000000000003fffc00fe00007ffffc000050500014cffff00e7c03f3cfffffff663807fe307f81862222221100003fc001fff03fccffdfbffff807ffc1f9f800000000
  | 3, 4 => 0x39c1c073738bbffffffeddf801c1f00f807fffffe1ffc0003ffffe00003fffc3cfe7e00707c03e01ff9f9f9fcf0000fffff80000ffff00ff807fe380ffe7177555f55dbbf00383e01f00ffc3ffc3e781ce0e039b9fdde600661b3
  | 3, 5 => 0xfc00e0f807c03ff5f5f5fbfffffffffffffffffffffeec0003ffffe00003fffc00ff80000f83fc1fe00000000300000fffff80000ffff337f80738380e6e7177f5f5f5fbffffc0000000002828283007ff00073e01f9e7e7e7e7bb
  | 3, 6 => 0x7ffc00000ff006383ffe000f8180666666903fffc0000000003ffffffb77ffffffc03ffff800000000e3e000e7c03f3ceeeeeeffffffe000000007e000001803f00383e01ffcffffc3ffff81ce0003801f9c7fd57ffbb
  | 3, 7 => 0x3ff1f07f83fc0000f0006007fe3e0ff07f801818180c00ff0701fdcfeeebababbbf00007fffffffff8000001cf039c1c073738bb8800882440001fffffffffe0000007cc000380001ffc03fc03fcf9fe0071fc67e01ffafaf87df
  | 3, 8 => 0x39c1f07373ffbafaaafefdfffe00000ffffe0001e180fff8383e01f00fff3f3f3e78000700003e01dd0505074effff00e7c03f3cccffccf77c7c001cf807e79fffe000038ff0039f00fcf2aaaaab007fffffffffffffff807f9b3
  | 3, 9 => 0xffe300e7c03f3cddddddb760001c7f1918e880000002478f80039f00fcf3777776dd81ce0e0398000055550016c000000e7c03f00ffffff377f8c7c7f1918e88a0a0a02040003fc60ff030c000000fff1f00073e01f9e7fe67fdfb
  | 3, 10 => 0x7003baaaaa0e9c0001fe000fff81fe01fffcffffc0000000003ffffff067fff8000000000660066000ffff0000000000fffffff77f801fffffffffe0000000038f80039f00fcf33f3f3edd81ce0e039b9c5dffd57ffff
  | 3, 11 => 0x39c1c073738bbbbbbbbedc07f8380fe07f001c1c1c0c00ffc001fe00000003c000001c00003801f9c6600661b30000ff0007ffc0ffff000000001fe000fff81fe01fe7fff00383e01f00fffc03fc00000000000000007f807f9f3
  | 3, 12 => 0xfc63e3f8c8c744005500123ffffffffff807ffffffffff8ff0039fc0fcff33bb33dfffff807000001e7ffffff8be3fc00e7c03f3c0000000000000380e6e0077414141d380e70701cdffffeaaaaabb7fe31f1fc6463a200002a891
  | 3, 13 => 0xffe000e7c03f3cf0f0f0c00000038000e7f01fe01fe7cffffc0000000003fffffff9ffff80000000007fffffe30ffff0000000000fffffff9ff801c1f00f807fe1e1e1ffc0003fc001fff03fc3ffcf9fe31f1fc6463a22aaaaa800
  | 3, 14 => 0xf0f0f061ffffffcf8ffff9fffffffeffffc03ffe000fc0330020400007f8c1fe061999999a440000ffffff003bffffa0ffdffc601ff907e7999bb996efffffffffffff00000000007fff807ffc001f807f8000c
  | 3, 15 => 0xe3e000fff83f3cccffccb7e0738380e6e7177555555fff800003801c00fe828283a77e0071fc6460022aaaa8091fc00e0f807c03ff0f0fff9ff8c7c7f191fe89baabba6cff18383e3031c11515150488e0fff8c1fe061999999a00
  | 4, 0 => 0xff0007ffc0ff00ff366000000000000000001ff80c0e70701cdce2eebebebfbf70000070001f9e6600661b30000ff0007ffc0fffffffe6000001fff0007e0000000300e7c7c1cfce3eeaeaeafb7000000000000006666665bb
  | 4, 1 => 0x1c00ff1807c0c3333033489fffe0000000001ffffff9100000000000fc00000000d981ce0e03980000555555600ffff000007ffff0000ffc01fffe01fff0007e01fe01803f00383e01f00fff3f3f3ff800fff8c1fe061818181844
  | 4, 2 => 0xfc63e0f8cfc03ff0f5f0f9ffffe01cf807e79fe01fe6cc0e00001c1ce0ee828283a771ff8073fc1f9e6667e65bbffffff183fc0c3000000001f8c601f190000800aa000038f8003800000f3333332c5ffff800003ffff800066403
  | 4, 3 => 0xffffff3880ffffaa3fdfffe01cf807e799999ffeeffffc03ffe000fc03c0030600000000001f9c6640665bb0000ffffffc000fffff03fe00000000000001ffffff800000000001ffffc00000001fe31f1fc6463a22aaa80090
  | 4, 4 => 0xe3e01ce7f03f3ceeeeccbffffc1ffff8ffffffff9ffffffffc00000000000003ff0071fe0e039b9c5df7777776ee3e0fffff83f3cffff003f9c7f839cfee7f7f555555dbbff8383ff1ffcff333332dd81ce7f839b9c5dffd5557fe
  | 4, 5 => 0xffffffffffffffeeeeeeffffffffffff00001ffffff8038f83ffffe0fcf3333332ddffffffffffffffe0606058b039cff0737fffbaaaaaaeddffc1c1ff8ffe7fe1e1e1f3c0e7000001ce2ec0002ab017fffffffffffffe66666400
  | 4, 6 => 0xfffff800000000003f9c7c001cf8e7e7fd9d9d9ffff00383e01ffcfff3c3f3ff81ce0e73fb9c5df777557fee06000e0c007044444441220739fffffffff7ffffffffffffffffffffffffffeabff00000e039b9c5d80000016e
  | 4, 7 => 0xfffcfcfff7ffbffefefeffffffe38000e7101ffffffd8bffffffffffffffebebebf7ffffffffffffffffff80000fffffff807ffffffffffffe0001fe30700000666600113f003ffe01ffffffc03fcf9f1fe7ff3fbfffffff77ffff
  | 4, 8 => 0xffffffffff38bbffffffffdffffffffffffff9801986cffffffffffffffe828283a77fffffffffffffff80001f0039c000730003b00aa00c19fffffffffffffffe01fe003ffffffffffffffffffffe7ffffffffffffffffffffff3
  | 4, 9 => 0xffffffffffffffcccc00370383e0000000000666666803fffffc001fff03ffffff0071f0707fe01f9e7e7e665ffffe0ffffffff3ffffffcffffffe380e6e7177ffffff803f003ffffe00003ffffc3fe7fff800003801dfffffff4e
  | 4, 10 => 0xffff0007003838ffffffe55fffffffffffffff9f9f9fffffffffffffffffc3c000e67fffff839bfffdfffffffffffffff0007ffc0ff00ff3e7ffffffffffffffff55ffffc0003ffffe0fc03ffff30ff80000f83fc0000078780030
  | 4, 11 => 0x39cff0737fffbff00ff3e60739fffffe7177555555db80e73fffffce2effffc00fe000e0e001b8041911111244039cfffff80000ffffaaff9ffffffffffffffffffffdbbffffffffffffffffff32fff1f00000001f9e000066403
  | 4, 12 => 0xffffffffffffffaa00aa2c40701fffff07071ffff117fbfffffffffffffe2222229571f07ffffc00007fffe65fcffffffffffffffaaaaaac01f801fffffffffffffffffffffffffffffffffff33fefdffffffffffffe07ffffffff
  | 4, 13 => 0xe3fcffffff3fbfffffeeffffffffffff00001fffe007f0000003ffe0000003fc00067fff8e039b9c5dd5555576efffffffffffffffffff0ffff801fe000fff81ffe1fffcc0e73fc001fff03feabfff9fe007ffc03fffff878787cf
  | 4, 14 => 0xffff00e7c00000fffffff71f80001f000007e01e00183000038c00031d0154015448fffffffffffffffff87fffffffffffffffffff0f0f0c0007fe00000000001e1e1e003fffffffffffffffffffffe00007f8003ffe00000001f3
  | 4, 15 => 0xffff1c07300000ffffffed9ffffffffffffff5554005b3fffffffffffffffffffcfffe3180000000002aaaaa8000000e3f8c80000555500121ff39fffe6ffffffff5fffff8ff0739fdcfeff333332ddfffffffffffffff800781c3
  | 5, 0 => 0xe00700c03e001981818244
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc84e8f917c93ff0f0f0f9fb6f7fffffd6da3fffffe7f36deffffffadb47fffffcfe13ce1e179b9c5dd5555576efc84e8f917c93ff0f0f0f9e4f38785e6e7177555555dbbffff5f5bb7ffbbffffffd9edbdffffff5b68ffffff9fc
  | 0, 1 => 0x6d6b535b1d0000003ffffff25295949c5ffffff8010481150905fc33300330d9a494eba122ffe67f807f9b3ffff9294aca4e2ffffffc0124a5fffff42423fffe007f3ffffffffffffffffffffffffffebeb76fff77ffffffb3
  | 0, 2 => 0x2484282917083ba0a0a0e9dfffffffffd6de7ffffffff36def5f5bb7ff33fffffcd9a494eba122ffe67f807f9b36fbdff6f77ffffffaafffff24a5fffff42423fffe007f124a75d0917ff33fc03fcd9b64274348be49ff850787cf
  | 0, 3 => 0x937b1796e836c00f5f0f0609253ae848bff99fe01fe6cf618f0f43231d1155555448a494c9000252607f807f800000028291200110000000989253f4800fdb99fe01fe70fffff5f5bb7ffbbffffffd9a494ffa123ffe67f807f9f3
  | 0, 4 => 0x6c84e86917c93ff0a0f0f9ed909d0d22f927fe141e1f3c921000000524b80000030181bd8b83741b600787878306c84e86917c93ff0a0f0f9e00000000000000000000001b6b6e8a45eb3effe83ffa72494eba122ffe67f807f9b3
  | 0, 5 => 0xe48468e917493fe0e0e0f9e4f38785e6e7177555555dbbffff5fdfb7fffbffffffddf16022f3e0ad9e6666605bbffffffd6eeb6e2fffffffe1ffffafefdbfffdffffffeef6defffffffff77fffffcffb6d6800002f6f700007fe03
  | 0, 6 => 0xe3e045e7c17f3cccccccb769253fe848fff99fe01fe7cff213a3e45f24ffc3c3c3e7c9297ffffd0908ffff801fc4929ff4247ffccff00ff3e7c7c08bcf82fe799999996ed24a7fd091fff33fc03fcf9924214148b841dd0505074e
  | 0, 7 => 0xe3e045e7c17f3cccccccb77ffff25295949c5ffffff8038b01179f056cf3333302dd92c61e158b9c5dd5505576eb7deffffff3abbffffaaffc0420785e6420235554005b3fffe4a52b2938bffffff0036d6ffb5abffffffd07ffff
  | 0, 8 => 0xfed6fafdbfc93ffffff0f9fffff25295949c5ffffff80124a7fd091fff33fc03fcf9ffffc94a5652717fffffe001c1fba183e80c3333333489fffff5fb7fdbfffffffff3d24a75d0917ff33fc03fcd9db6b005edc0019807f8060c
  | 0, 9 => 0x27842c2f17383ba8a8a8edc4f38785e6e7177555555dbb8f81179f05fcf3333332dd81bd8b83741b60078787830ffffd7f7edfffefffffff776dac017b70006601fe018310481150905fc33300330d9fe42747c8be49ff878787cf
  | 0, 10 => 0x23800427013838888888a55cff8fbdfeeff7fddddddffc9e70f0bcdce2eeaaaaabb76cb5ebe966ffe67faaff9b300006d6b535b1d0000003ffffff25295949c5ffffff8019211a1a45d24ff828383e7c9297ffffd0908ffff801fc
  | 0, 11 => 0xfc84e8f917c93ff0f0f0f9fc7c08bcf82fe799999996eff212024012008bc3c3c3007ffffd7edff6fffffffffcf4800e84007c90cf000f0387fb5bfff6afffffffe1ffffd24a648a4529347fc03fc067e42747c8be49ff878787cf
  | 0, 12 => 0xffffbebfbfbcfbffffffedd24a5fffff42423fffe007f3618f0f43231d1155555448ff6b7fffffed9ffffff87ff9000e8f9120011f0f0003996dac517b74006601fe01930707ee860fa030ccccccd2249296bfbf409087fff801b8
  | 0, 13 => 0x914a3c928f3888aa55aa2c5ffff25295949c5ffffff801bef7fdbddffffffeabffffa494eba122ffe67f807f9b39252fffffa1211ffff003f84f38785e6e7177555555db924a7fd091fff33fc03fcf993ce0802121051555555600
  | 0, 14 => 0x67bc7d6f777fbfeeaaeeffff909d1f22f927fe1e1e1f3fffff5fdfb7fffbffffffdd93ce1e179b9c5dd5555576ee3e00084802420cccccc80124a5fffff42423fffe007f2494bffffe84847fffc00fe7e42747c8be49ff878787cf
  | 0, 15 => 0x9252fffffa1211ffff003f9ffffffffffffffffffffffc9e70e0b4dca2eeaaaaaba76dbdebeb747be22fafaf8b1fed6d7f7eddb3efffff0f77fdadffffffb67fffffe1ffc9e70f0bcdce2eeaaaaabb700001404090000800000044
  | 1, 0 => 0xfffffffffffffffffffffff24a5fffff42423fffe007f1bef7fdbddffffffeabfffff16022f3e0ad9e6666605bbffffffd6efffeefffffffe6df7bfedeefffffff55ffffff212164912488bc3c3c3186dbdffffffffeeffffff9ff
  | 1, 1 => 0x4a52e844afc90cf00ff03869253fe848fff99fe01fe7cdb210a0a45f24fe8283c3a7ffffebfbf6ffff7ffffffbb92529294a80000ffff00001fffffffffd6de7ffffffff3f213a3e45f24ffc3c3c3e793ce0a13929c5d55555572a
  | 1, 2 => 0x1083c02073888aa00aa2c4df7bfedeefffffff55ffffdb6b4000017b7b80003ff01ffffebfbf6ffff7ffffffbb0000ff42421200ff00003e04f38a288c8c74d555555a478f01179f05ecf3333322ddb24234348ba49ff050707cf
  | 1, 3 => 0x6484686917493fe0a0e0f9f6fbdfffffe7577ffff55ff80001b5ad4d6c74000000fffffffffffffffffffffffffdb7bffd6efffccffffff3e6db5bfed6afffffff41fffff6dee4a52b29303fffffc007fffebfbf6ffff7ffffffbb
  | 1, 4 => 0xfffffffffffffffffffffff6dac517b74006601fe019338f81179f05fcf3333332ddcdbdcbcb745b600faf8f830d800c0d000c1045050501031c9a8bcf8925a5999866ee3ffffffffffffffffffffffc9297ffffd0908ffff801fc
  | 1, 5 => 0x279c3c2f3738bbaaaaaaeddf90981e20b927de1e1e1e2d00011509056c33300300d993ce1e179b9c5dd5555576efc84e8f917c93ff0f0f0f9e92528a848bff999801fe6cd24a75d0917ff33fc03fcd9fe42747c8be49ff878787cf
  | 1, 6 => 0x279c3c2f3738bbaaaaaaedc4ffe7e5ffe7df75f5f5fdfadb5aeaf6fc20effffe83a75b6b145edd0019807f8064cffffd7f7edfffefffffff77a6e5afadd2fe19ffff986ce44a7a3e4489347c3c03ce64929494a54a4867fff80003
  | 1, 7 => 0x1d3fba183ea4c333333f489c136a5c25293f987878762edf7afafefce2effffeabb713ce1e179b9c5dd5555576e6dad000005edee0000ffc07ffffffffffffffffffffffc9a50f0bcdc60eeaaaa83b771f022f3e0bf9e6666665bb
  | 1, 8 => 0x90420090880000005500001c5808bcf82b6799999816ed24a7fd091fff33fc03fcf981bd8b83741b600787878306c84e86917c93ff0a0f0f9fc7c08bcf82fe799999996ee0901179f004843333000dc79f97ffffdbf9effffe65ff
  | 1, 9 => 0x2484282917083ba0a0a0e9dfb5bf5f22fdbffffe1fff3d0481150905fc33300330d9ffce7e7f9bfcdffd7d7d7efe3e0288c922421cccccc889f909d1f22f927fe1e1e1f3cee0e18dc26e1e2666666956c31e1e86463a22aaaaa891
  | 1, 10 => 0xf6d6ffffff5b3fffffe0ffffffff5a95fdbddfffffff0c9213fd0908488bfc0003f87fffc94a5652717fffffe00e08040e101493cc0c0c0b17ffc9dbffaffe7ff9f9f9ffc9e70f0bcd8c2ceaaaaabb67e42747c8be49ff878787cf
  | 1, 11 => 0xfffffffffffffffffffffff24a5fffff42423fffe007f09e70f0bcdce2eeaaaaabb725189e17996aaad5552a96dfda4c5d245ff2efcf0fcf664b1878562e7177554155dbbffffffffffffffffffffffc9297ffffd0908ffff801fc
  | 1, 12 => 0x2484282917083ba0a0a0e9dffffffaddfffddfffffffcdbef7fdbddffffffeabffffc9297ffffd0908ffff801fc4929ff4247ffccff00ff3e76dac017b70006601fe01833ffffffffffffffffffffff80001404090000800000044
  | 1, 13 => 0x4563415b1c00000037606f62e0dd06d801e1e1e0c38fed5f9fa5fff33f3f3eddf5f4ebf3e2fffe7fe67fdbbffffffffffffffffffffffe101374000d0180660066103ffff5fdfb7fffbffffffddfed6fd7c8bf6fffff87ffcf
  | 1, 14 => 0xf3f2d7f7e97f3cffffccb77fdadf5fb7f927fffffe1f3ffffe4a52b2938bffffff007bfb22fffcbf9fe67fe67bf1c1fba183e80c333333348986c08bcf82fe399999986efffffffffffffffffffffff8e0fdd0c1f4061999999a44
  | 1, 15 => 0xd821c3d040c744555055123c7c08bcf82fe799999996eedf7afafefce2effffeabb72494ffa123ffe67f807f9f3fffffafdbfedfffffffff9fc7c08bcf82fe799999996ef9ff1f7bfddfeffbbbbbbff93ce1e97bb9d5dd5555577e
  | 2, 0 => 0xffe4edffd7ff3ffcfcfcffe00008ac682b6380000006eefb7eeaf6fa03cccffccf26009480000012600000078004929ff4247ffccff00ff3e7fd89dbffafb67ff9f9e1fffafa7ff9f1ffff3ff33fefda59cffb7bbffeeffd57f9ff
  | 2, 1 => 0x4929ff4247ffccff00ff3e606f62e0dd06d801e1e1e0c1bef4f0bcdff7feaaabffb793ff9f97ff9f7dd7d7d7f7eb6d600bdb8003300ff00c1924a5fffff42423fffe007f004a45c0900db003c003c1870d022f1a0bf9e6660665bb
  | 2, 2 => 0xfc84fffb57db3ffff0f0fffffff75397d49c7ffffff9119ef1f5bdddfeffbaabbbffb1d022b3a0bf9e6644665bb6fbdbe2f37bcfbffaaffeddffff25295949c5ffffff803fffffffffffffffffffffff9f97ffffdbf9effffe65ff
  | 2, 3 => 0x6fbdbe2f37bcfbffaaffeddfb5bfff6afffffffe1fffff64a7ffed5fff77ffc3fcffa09022a120bf866600661b3ffffbebfbfbcfbffffffeddc7c08bcf82fe799999996efff9317df17fcfbf3f3f3dd93ce1c169b945dd5555574e
  | 2, 4 => 0x1b6f7ffaddfff99fffffe7cc9630f0ac5ce2eeaa82abb713ef1f97ff9d5dd7d7d577e00006d6b535b1d0000003ffffff75397d49c7ffffff912fb7eeaf6fa03cccffccf263642000002e497000078603
  | 2, 5 => 0xe7fc55e7e57fbeeeeeeef76cf78aa8ccaff5ddd55ddecc0dec5c1ba0db003c3c3c180000000000000000000000000002808120001000000088382d74307d000666666091124a7fd091fff33fc03fcf9edbdffffffffeeffffff9ff
  | 2, 6 => 0xe3e045e7c17f3cccccccb769001fe848fb619fe01e07cc000000000000000000000012c61c148b945dd5505574ee3e045c6c17f2cccccccb66383f74307d0186666666910600e0840220100444444006c31e1684462a22aaaaa881
  | 2, 7 => 0xd863c3d0c8c744555555122b277feb4ffff9bfe67fe7dd2084000003151000015400ffffebfbf6ffff7ffffffbbfc84e8f917c93ff0f0f0f9fc7c08bcf82fe799999996effffeea52ba938bffffff207e42747c8be49ff878787cf
  | 2, 8 => 0x1b12002800c0030303001c7c08bcf82fe799999996ee494bffffe84847fffc00fe2494ffa52bffe6ff807f9f7b6d60094a8002200ff00c01c7c08bcf82fe799999996ed24a7fd091fff33fc03fcf9cc21c14844402008aa88800
  | 2, 9 => 0xe3e945e7c17ffccccccfb76490850522e1077414141d389e70f0bcdce2eeaaaaabb77dfdfffffffffeffffffdffe3e045c6c17f2cccccccb67f90fd5f23f92ffe3e3e3f3c0001b5ad4d6c74000000ff92c216158b9c1dd4505476e
  | 2, 10 => 0xf7f645fff97f3fccffccf7f86c08bcf82fe399999986eff6b75fcd17fffbffc3ffdd9242001488001980000060cffffd7d6edffeefffffff67c7c08bdfa2fe7b9999996fc00000000000000000000007ffffffffffffffffffffff
  | 2, 11 => 0xfce7eaf99fcd7ff5f5f5f9e02520a04806d8000001e0c3ffffebf6fa93cfffffffe62494ffa123ffe67f807f9f3db7bffffffffddffffff3fffffffdff7ffbfffffffffbc303400001203080000cd0061b022e360bf866666661b3
  | 2, 12 => 0x6dad000005edee0000ffc07fdadffffffb67fffffe1ffc9ffcfcbffcfbeebebebfbf13de9e179b9e7dd55557f6e181bba183e80c13333330889253fe848fff99fe01fe7cc9e70f0bcdce2eeaaaaabb732d236b5abbf9ff650767ff
  | 2, 13 => 0xffdefffffffbbffffffafff24a5fffff42423fffe007f000000000000000000000007f6b7d7edfe49ffffff87cf00006d6b535b1d0000003fe4f38785e6e7177555555dbbffff5fdfb7fffbffffffddfffffffffffffffffffffff
  | 2, 14 => 0xfc84e8f917c93ff0f0f0f9fb0c787a1918e88aaaaaa2449ffcf8befcf3eebebebfb779f96bfbf4bf9e7fffe65bbdb7bd7d6e8f7c45f5f5f16324a5fffff42423fffe007f124a7fd091fff33fc03fcf9ffffebfbf6ffff7ffffffbb
  | 2, 15 => 0xe7e445e7c17f3eccccccf77ffffafaddbffddffffffecc000000000000000000000071f022f3e0bf9e6666665bbffffd7f7edfffefffffff77f909d1f22f927fe1e1e1f3fcb4bffffed6cf7ffff02ff819c8b83301b60078507830
  | 3, 0 => 0x37b1706e836c00f0f0f061ffffafefdbfffdffffffeefffffebf6ffb7ffffffffe7b6d6800002f6f700007fe03ffffba9cbea4e3ffffffc89ffffffffffffffffffffffe494bffffe84847fffc00fe13ce1e179b9c5dd5555576e
  | 3, 1 => 0x9252fffffa1211ffff003f9fdadffffffb67fffffe1ffc0d80141b00d800303030186c31e1e86443202aaaaa8900000686913491d00000039fc7c08bcf82fe799999996efdf9117ff45fcff33f333dfdbef5f5fdf9c5dffffd576e
  | 3, 2 => 0xffff9294aca4e2ffffffc00df7b7c5e6f79f7ff55ffdb90481150905fc33300330d98e0fdd0c1f4061999999a440c0d28081680c3000033489b6f7ffffffffbbfffffe7ffffff5fdfb7fffbffffffdd8e0fdd0c1f4061999999a44
  | 3, 3 => 0xc1dba083680c33322334896dac016b50006401fe01820000000000000000000000049297ffffd0908ffff801fcffffd7f7edfffefffffff763007543035008222222211124a7fd091fff33fc03fcf9fbfb22fffcbf9fe67fe67bf
  | 3, 4 => 0x279c3c2f3738bbaaaaaaeddf909d1f22f927fe1e1e1f3e494bffffe84847fffc00fe7e42747c8be49ff878787cf9252fffffa1211ffff003f84fbc785f7e7177555f55dbbf213a3e45f24ffc3c3c3e7b3de3eb7bbbfdff755777ff
  | 3, 5 => 0xfc84e8f917c93ff0f0f0f9fffffffffffffffffffffffe494bffffe84847fffc00fe000002812009000000000309252fffffa1211ffff003f84f38785e6e7177555555dbbfffe4a52b2938bffffff007ff262fbe2ff9f7e7e7e7bb
  | 3, 6 => 0x4929000005edcc0000ff006383f74205d0184666666903fffe4a52b2938bffffff007ffffffffffffffffffffffe3e045e7c17f3cccccccb7649080000000044000001803f6b7ffed5fffffffc3ffffb7deebb3b2ffff7fd57ffbb
  | 3, 7 => 0x2520506e81200000f0006006f62e0dd06d801e1e1e0c09ff0f4bfdcfaeebababbbf000036b5a9ad8e8000001ff279c3c2f3738bbaaaaaaedc0000dad6a6b63a0000007fd24a7fd091fff33fc03fcf9fe6375fcefe59ffafaf87df
  | 3, 8 => 0x27bd3f2f773efbafaaafefcdb5a00000bdbdc0001ff80fff93a3f65fb4fff3f3f3e7b64274348be49ff850787cff7f645f7e97f3eccffccf77e7e5afefd2fe79ffff996ef9ff1579f95fefbbbbbbbddfffffffffffffffffffffff
  | 3, 9 => 0xfbe3c7f7c9ff7cddddddb76000082808086080000002478f81179f05fcf3333332dd93ce1e179b1859d5555576cdb7bd7f7edffdcffffff377b0c787a1918e88aaaaaa2440000a0204800040000002271f022f3e0bf9e6666665bb
  | 3, 10 => 0x2694382d37083baaaaa0e9c9253fe848fff99fe01fe7cffffe4a52b2938bffffff007fffc94a5652717fffffe00ffff9294aca4e2ffffffc01fffffffffffffffffffffff8f81179f05fcf3333332dd93ce1e179b9c5dd5555576e
  | 3, 11 => 0x279c3c2f3738bbaaaaaaedc06f02a0dc06d001c1c1c0c009480012a00000003c000031d022b3a0bf9e6644665bbdb7bffd6efffccffffff3e69253fe848fff99fe01fe7cff6b7ebe45fb7ffffc3ffe780000000000000000000000
  | 3, 12 => 0x904241d0c84304005500123fffffffffffffffffffffff9fd117bfc5fcff33bb33dfffffe97ad6f6ff7ffffff8be7fc55e7e57fbeeeeeeef764d28785e6e3077555541db89e70f0bcdde6feaaaaabb7a410a0a02063a200002a891
  | 3, 13 => 0xffe4c5f7c5ff3efcfcfcf769253fe848fff99fe01fe7cffffe4a52b2938bffffff007fffc94a5652717fffffe00ffff9294aca4e2ffffffc01f909d1f22f927fe1e1e1f3d24a7fd091fff33fc03fcf9ec31e1e86463a22aaaaa891
  | 3, 14 => 0x1ffffffefdffffdfffffffeedb5802f6e000cc03fc030600001404090000800000044b6d6ffffff1a3bffffa0ffde7c48bef92fe7999bb996efffffffffffffffffffffffdb6b005edc0019807f8060c
  | 3, 15 => 0xf3f245fff97f3dccffccb7e4f38785e6e7177555555dbb9211a3a45d24ff838383e7ec2161e86461822aaaa8091fc84e8f917c93ff0f0f0f9fb2c78fa593fe99baabba6cf61830743031c11515150488e0fdd0c1f4061999999a44
  | 4, 0 => 0x4929ff4247ffccff00ff3e6000000000000000000000009e70f0bcdce2eeaaaaabb770d022f1a0bf9e6660665bb4929ff4247ffccff00ff3e6000000522000220000000309e7cf8bcfce3eeaeaeafb700000000000000000000000
  | 4, 1 => 0x1c0dba181680c3333033489ffff25295949c5ffffff80000011509056c30000000d993ce1e179b1859d5555576c6dad000005edee0000ffc076dac017b70006601fe01833f213a3e45f24ffc3c3c3e7800d9d041d0060818181844
  | 4, 2 => 0xfcc6e8f99fc93ff0f5f0f9fffffafefdbfffdffffffeec9e10b0bc5ce0eea2a2a3b771f922f3f4bf9e6667e65bbffffba9cbea4e3ffffffc892084012110000000aa000038f81039605b4f3333332c5b6d6800002f6f700007fe03
  | 4, 3 => 0x935affffff3a99ffffaa3fddfda8bcf8bfffd9999ffeeedb5802f6e000cc03fc030630d022b1a0bf9e6640665bbda52ffffffdb1dfffff03fe000000000000000000000000000000005243000000001ec31e1e86463a22aaaaa891
  | 4, 4 => 0xe3f07deff37f3deeeeccbffffdbffffaffffffff9ffffdb6b400001293880003ff0073fe1e57db9e5df7777776ef3f2fffffb7f3dffffccbffcff8fbdfeeff7fddddddfffff93b7ff5ffcfff3f3f3ff93ce7fb7bb9d5dffd5557fe
  | 4, 5 => 0xffffffffffffffffffffffffffffffffd6de7ffffffff3cfcbffffedfcf7ffff32fffffffffffffffffffffffff6fbdff6f77ffffffaafffffffc9dbffaffe7ff9f9f9ffc9630000014a2a80002ab017ffffffffffffffffffffff
  | 4, 6 => 0x6d6b5212110000003f9cfc8dbdfaefe7fd9d9d9ffff693b7ed5ffcfff3c3f3ffd3ee3ef7fb9d5df777557fec06041c0c04704444444123fffffffffffffffffffffffffffffffffffffffffffff80001615898c0c80000016e
  | 4, 7 => 0xfffcfdfff7ffbffefefefffffff7d2d5f79d5ffffffd8bfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe20257430740002666600113f6b7ffed5fffffffc3fffff7fefff7fbfffffff77ffff
  | 4, 8 => 0xffffffffffbefbffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff2694002d30003300aa00c19ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 9 => 0xffffffffffffffffffffffe383f2420590184666666803ffffff5bbfffbbfffffff9f9f076ffe9bf9efe7e665fffff6ffffffff3ffffffcfffffff7d7f7f79f7ffffffdbbfb5bfffffa48cfffffc3fe7fffdd5edfd67dfffffff4e
  | 4, 10 => 0xffff96b7adbcfaffffffe55ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd6efffeefffffffe7fffffffffffffffffffffff4dcbffffedfc77ffff30ff81290b83740900078780030
  | 4, 11 => 0x6fbdff6f77ffffffaafffff6fbdfffffe7577ffff55ffadf7bfffffceaeffffeabff020e1c041b0041911111244b7defffffe32b3ffffaaff9fffffffffffffffffffffffffffffffffffffffffffffb0d0000000b696000066403
  | 4, 12 => 0xfffffffffffffffffffffff67a5fffff67473ffff117fbfffffffffffffffffffffff9f97ffffd1b18ffffe65fcfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 13 => 0xf7feffffff7fbfffffeeffffffffffffd6de7ffffffff2494802f6e0004403fc00067fffdf5fdfde7dfffffff6effffffffffffffffffffffffb5bffa48fffddffe1fffcdbef7fd199fffbbfeabfff9fed6fffdabfffffff87ffff
  | 4, 14 => 0xffffd7f7ecb6f2fffffff716908017220006601e00183120870d01031d1154015448fffffffffffffffffffffffffffffffffffffffffffffe06f624095049801e1e1e003ffffffffffffffffffffff800036a121ad860000001f3
  | 4, 15 => 0xffffbebfbeb4f3ffffffed9fffffffffffffffffffffffffffffffffffffffffffffec31c1484442202aaaaa8009042c3d0c80200555500121ff7bfffeeffffffff5fffff9ff1f7bfddfeffbbbbbbfffffffffffffffffffffffff
  | 5, 0 => 0xe02540c0b4001981818244
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 641 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 641 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 641 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 641 then wireAt i else 0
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
  | 5 => 8
  | 6 => 92
  | 7 => 1067
  | 8 => 569
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdb2ecf5a4e572a7d47d2efad378fb8b31679fb8c15b488a50fd38a570540ba43
  | 6, 0 => 0xaa3d6f73a88dd72aa8268405a6ba9429a5723521a238eb5ba232873d9fa739839dcf87b69d27b0879cac00b8964138e79493e94991351b588d82ece68d0cfeb28c7bc61989db542989a91f8f880d14e086c7d82e8669523f8302ae5a8289729c7b5d23ba7ab8b40a799ea4ed7878e7b2724e19be6e5abf4b6da0f3a96b3e014569ad6ab7697664b5676af88760e75f9b5e211d315ddcfa6a5d9fe95f5686a821528745675238cec34a99a86940ff3e283f0f0d803dd44e193ad5fa5537e19f11376da70d333e9bef302abe6528fb7df01ec117201885d83714fedf47141ba8fd117104b7103e49d507392b3106e88a2a051e41c90415447902f2c92200361518
  | 6, 1 => 0xfb357003f9b1b0d1f89dca80f843131bf2c0b83ff14ad919ea053826e6d681a3dda2904bdb48fb73ca18c396c84d3cc8c823f78ec812f895c5afa08ac3360aadc292ce2bc28e337ec2119773bee2f1f7bb01e2b3b7dc0ad4b65fc1a6b2f146d2b07e5a4daf8a68baaf41d720ad5882df
  | 7, 0 => 0x11ed677b11523d8b1105c6a510feabb910cb88ff105fae6e0fd0eae90f7379040f3ad1d20f352e630e657e930e34febe0ddfca3d0dd76e550d69f8b30ce706bd0c7697f70c55f65b0c51f0e90b4468b70b20270b0ac65b250a3b047309e69495098bc15f097dd11a0975d7d2091783d60894833f085d631f07c4f17b079798d6077c0398076ca8b5074f5184072f7f9a0703f3cf068504fc06702c4b061fa530060a6a3f05adbcb60575471605576b58053151330508f76c04bc7839048b09aa047e33be04597f0c039d8bc8034602490342b74202df34f902cd2a110285c8da023627df01d9bbc601c0a2e701520e14014f16710145ee0800ddacaa002bd691
  | 7, 1 => 0x1f23ed1d1ec5cdd51e7de7211e6a217b1dd37b561dcbd4a91c9b82401c71e4881c70dd7c1c355ec21c2eb61e1c08dc181bf9dfd31bd09ae21ba3207c1acd78dd1ac18bc01aa030a61a78458a1a75ff9c1a569a3b1a4307a919f6988819edad7f19a8d3dc19a37236195f3bea195e111b19574436193520121931313f188fd68d1815c0da17c643f817aac0af16fee69616fa6d0e16d9da4616a045db1677a176165ad6cc162bc9d715e7beba153e33c31538356614ea121414cb53df14a557e0148bcc92146ac20b144fa40b1403919013f7d32513a9910b133bc21e130cb9c812e9a75512dfbd1b12d65d8612b0971f12a578e812344f2212244500120d0f3e
  | 7, 2 => 0x2dc2b55f2db8c1c32d9f33e42d8fa4172d5eedfb2d3c4e342d0125432c76e7bc2bb7946e2ba14e5f2b46e2812b41ce8e2b0b2ed72aff62512aeab0122ae907422aafe87f2a5c92ff29d8b8d129689b07293a71f928d59e3128ab0abf28727a4428124cda27eb5c7527b71d74279ef905278a8ea8278a5c5027805611277ca5ed27658a0526cf67d326668a432650a4c826256a5225efbf8325ba81a225b09a142592bbe82564635c254d36b02534f6d324e08d7224d2d63e2465667b244f057323f4142323d66c0123a126b023981680237cdf75231f235d231151c2228d49a222109022217042062095c482208cecac2086e9f0200418631fb643921f88a60e
  | 7, 3 => 0x3e06d4c33de04a3d3d79f0be3d49fa513d459d153c7aba583c799cf33c5a87423bf942313b7ba0d23b30234f3ac8ab9f3abcb91e3a13611739c351b33976f41c3976a0a93969f3d63960c47f39170b0e37ffac033757743e37401b2137235dc336e9b4de36652eb0361da6be35d32f5835d2ac593550415f352a871634fe19b334fd8f9434b1ebf234a2d6b03497b879346259883429b5c1341521d833e5cd29338ca3333388ae8e335a973e330fd5ca327e91ab327888863269850132607e9c325fc72432574ada321b92e731e4291430f8a76830cc821c30be63353065364c30166e862f9746aa2f3b37e52f2ce4cc2e51cea52e44bd4a2df279dd2dc2dfc4
  | 7, 4 => 0x4fbbe0534f794c924f29e0d14e04f6154deb8f024ddd2f934dadc6ff4d76db8b4d51dbb64d3e1ed84d00fea84cc975b84c30b8a94c24f2014bd606374b79f9ff4a47ad5a49dd75b74982a83a49632c644900642248a074f0487a7262485d27a0485aadf0483e998a47f5327947f4ffc147c0b28a4756a2ed46ec3db9466e5e98466923934634331745d30e8d45d1dfad45c7f05645553f88453b51c844e89d0943c3903843c02be1438a343e42b7951a422c28b8421dfd19421ddd714211d02241dca50e41c9edef41ba6c90416c2cd940cb274f40b9507d406ff8b6403b100f3fbe81843fa462ac3f22e9563f0028873ea6761b3e87bd2c3e76e4f93e0c274e
  | 7, 5 => 0x61d13c4461c8440f611354e860fd27c85fe2f2035fd6473d5fc444005f1830405f0aed525ee1b02f5ec6fa7f5e7a70745e542e935e43904c5dd98a345d81b6995d2738d75d2251fb5ca815a85c8581a55c4423e25c19f3645bf685265abda2825a9e3d925a659f515a4cc4f559b50b9859a76ea159775ad45973576b58ee558458abd5f65886daca57896fd0575a5a2e5756bf3656b5173b569c25a25627727b5574ae3e550f262354f0ea9854b6764c5476faa353f4d42853e2c52953da855c53877f18536a91e25358c3b6532dee8452d17e2152b0a2c652b0354c529265b75282debb51b27c0b51a7b9e051231ff250bcc399508cb8124fdc9dd44fda814b
  | 7, 6 => 0x70d6da2470c409cc709007b3705096566fd68da76ed9ebf36e6463096ddd217a6dd00a476dc9ac696da735336da50fba6d5cf94d6d3864836cf2dada6cd6c8606cc2c48c6c15e9156bf5dc346bdbbe3f6bc734426bb3172d6b9c4fa86b7f01cc6b72371e6b181bb96afe209f6a7ae5b86a7398016a5d6d8d69d17f0b6998238368cf74db6889e0736810395f67d9a4b6679e9220679d2e7c6770f19467019dd06602c52a65cb6ba365cabc4065a0717364b2fce3647e4f74645d12ab643c4cfc640b0b2163e67dd563e0daa363d7187c63d02d07638280e96351347a62ece91062ccf2c462c37339629bae856287fa8d6279d816624cbc896248593a6213a720
  | 7, 7 => 0x80980f6f8031dae5800163fe7fefb15a7fd73f5e7f7740317f19460a7f16c98d7e36f1407e09bf007ddf8e827d7f39fa7d6d98b07d475ee27cee6e4c7bfd909a7b87862a7b694c667b4e07a07b35cfc17b2df68d7aaba86e7a7d51517a38b05679f6d08479a807f8796f77757947844079166a9a78dc266778c7fc7178c4a3f8788830f1787d4dbb78273e6277fcaf747791050e776d562d7713c9a176d780d676aa7e5a769638647684d74776547652760eb67b75e24ff775b65fd3758fe13d757cb12d7570c6d27567283f755e06ef752095767513904c74c31e3374ae44da746f70fc740f871772bce2ca72ba791d72562a0c722f1a60721be5d971b92228
  | 7, 8 => 0x8de5b3888dc0fb368da84cb88d6196138d48914e8d44168d8c5bedf68befe1b18bd8affb8bc33f108b4205528b313f378ad60a1f8abe55c88aa6c8a88a6c67b38a5e9f6c8a09ebf989fa684089a81592899abba38985c13e897943b489602e078955c37589457391890870db88db1f0e882df267882dd42c87e6404787df43fd87bdab34876543ae874acd0086a72d5f8698f6258645f25585c8c0fd857a9b808534539584b54a5f8479f775846045eb84518e92843efc1a841b59318418d0d183bdb7d783b5fb2483b1fbbd837e504a8338b34d8303c5de82bdd06b829bc4ac81f1649781a401858159c9f08146080f8141899c8114bdd581123de180ffc978
  | 7, 9 => 0x9ca7fd439c977f4b9c8b4a339c797e4c9c54ffba9c546b719c4501d19c115c8e9b704e7b9b69b2ca9b65e7b79ace65f89a9a9c9d9a80d1d29a74c3bf9a5a1d339a1f04419a03611b98ede31198d6290598c5d583988348d297acbdb197457b0a973c9ebe973c8cc796d95f6596cc2a1996a2bc8f96a0817696908a20966738579661c83b95c5ea9c95b92b5695ac9039956f33f7950e478c94c45f1a942894c8940e256a939290c4937bc7e49334d6a19305119f929de29c928f374992581d02913362cd90dcb83e9099e295907c97d39066cae38ff1716e8f9cdb348f81c05e8f3b8d548f212ce38f203fe48eac1c1c8e51afca8e4a8ecf8e2cdb3d8df3f588
  | 7, 10 => 0xac004ad6abfe9dd5ab8d39dcab468195aafa63baaa2adcf2aa1d5a1ca9da3450a9c19100a9a9145ba964a337a89574a1a890d603a86b4b78a84c7657a83e9595a7d3d57ba7a2f1cea7776998a748a444a6c8dad4a6a46309a66dbff2a6292400a6233895a59dc4d5a541c22ea53e5d47a4e9eed6a4d55030a4cde5cda4bc5e18a46037bda454e127a3964116a319076ca30438a1a2ed63c6a2d128c4a20951b7a1cdfa4aa1bba7cca1af4b50a17cfcbda144e972a13bc272a11191f4a0d8e4b1a0b572eaa0a64afda0a49dfc9f9ed0dc9f5f43ea9ee8402f9e57715f9e2165459dede79d9dbfc3e49d693aad9d46d0fb9d09b6859cf576d99ce7d7389cbee8b1
  | 7, 11 => 0xbe8be309be31eb63bdfa7cdfbdbe8c31bd3559e1bcb9d0f1bc6a13d8bc440992bbfe3380bbc864ccbb9ae583bb8b5491baa2c51eba28122bb948e646b9012b50b7abe818b7a1f54db78e6097b777c4cfb76678ceb7599c14b73af671b6b87180b6ae4e94b69bac16b678c9cab643162fb5e76f9bb5c738d6b5a4d64fb59953ceb4c678f3b490222db398956eb38e477eb350a29bb30c7f63b2ab3aa7b288bb04b2754e97b1e2c690b1bad7c1b1935d20b12dcce5b12b8a76b0b93c27b070b436b044a1abb03607c1b01f7f16afeeef04afc067caaf18598aaf071ab3aef18a41ae532b4aae42d19aad2a2881ad17eb54ac65e7a8ac2a7b54ac20b071ac1dc4f6
  | 7, 12 => 0xcd8b460ccd88a925cd333cd1ccf611f9cc76e58bcc63f5ddcc384104cc3033d8cb91f61acb09da04cae57657cadd409eca10d4cac9f06b21c9c41893c9544dabc952a32ec91f39abc8b49109c8894cafc8844109c7f433a2c7272ac9c6ccbd27c639282cc62dc337c61e73d1c603a7a0c5c05a0ac56a8b05c55a2346c537b708c5321e52c51ee278c506b13dc4a68e92c47e605ac47709d4c46b04dbc412c2bac3ecfce1c3a682a9c3569fdbc3487105c313fc70c29cc184c2931cfdc24e5a2fc1baee68c18d666cc1816788c16ce0f6c1322c55c11c134cc047c27ec03e47a5c03691f8bfc3e58abfc0ef26bfb78c9abf9f4a40bf96f89dbf602095be9beb92
  | 7, 13 => 0xdb8b2296db89aee9db8828b0db80ec10db640746db57c61adb38df51db2c0f0edb234179db126aabdaf1cd85daeafa2fdae8fa02dac79d07da7d8061da706628d9baf25ad9b7986dd94f303dd8c49050d833a1aad7eff94dd7c9d0fdd7bc4b67d7afbafdd7a28d68d79fc674d74fbb92d7494f29d739dc77d70629ebd6cee20ad6751751d654ba97d64c5e49d6377cd4d582a74bd53a5323d4f9c91cd496b3a4d46a395dd3f8202ed3e96be5d3e17c61d39c51fed39c40ead34f0269d2f57a52d29feb48d271b2e9d258d557d24a3b68d2239776d181a991d1817556d04d445fd0123b11cfd87c68cf766348cf1008b0ce860bb7ce428ef9ce143b7dcdc71827
  | 7, 14 => 0xe5fdd998e5eb0704e5d309aae5ba54d6e59e1bbbe574d706e53c10bfe53031e4e4cb9d88e4b06ecde48cb912e47c4251e453c108e43165f4e42b15fce3eb76a6e3932ba4e353018ae30f56ece2b526d2e2a5312be2989782e29286f1e270f368e24d3f82e1ed1569e19c86b9e11b01c6e10d5344e10ba643e0f3ec37e0b62dfee0943642e07ee5e7e0277a65dfdf8bdfdfc005fcdf7e4a35df752a01df708d55df6f9a27df5e8ecfdf5a293cdf358e02df1f8867dedfcd84debad3e1deb25148de83f0e0de6f68a2de6cf44bddf07311ddd38d60dd777b33dd3d3700dca5f28adca588b8dc8733d7dc48edbadc3ecb7bdc2f9540dc16dd87dc02b608dba99926
  | 7, 15 => 0xf66241cdf64e45d9f5fe56ccf5ef30d3f5d3bbf2f5aa601df55246cef523895df4b8e350f4b52652f494334ef477ebd1f3f755c9f3f424f1f3e928d1f323f456f306711df2d5091bf29d48ebf1cc1a80f1710cb0f0efa983f0ca90eaf0231878f00a7f76eff34a12efd9d97defc8a02fef5f6388ef20aaeeeefdf988ee9f484bee5c41c7ee587d50ee4424d3ee42a8c8ee232b98edbb4d49ed853575ed5c2079ed10be9eec963113ec95637bec84cd3dec3446d8ebea2dceebcdba36ebc13645eb693e5beb5b6847eb135492eab87239eaa7c69dea5ac554ea43a18ae8d49d57e8a59ddce83a225fe804970ae772088ce6d02b6de6750898e668c321e619fd63
  | 7, 16 => 0xffef333fffce73dcffaaea1cffa51c9effa0ef7eff2f7691ff1faa50ff17005dfeff169ffe9888c1fdb3b671fd9c6aa0fd0dbf9cfcef2995fcead502fce5e926fce43c25fcd4e632fbec77adfbb805a1fbb3eaeffb7b65c8fb762a92fb48ea22fb44f4a7fae2a6fffaa82b37fa98be21fa76bac0fa3c768df9ba22c1f9b23920f9b12052f95093e6f921a4ddf905cab7f882ce78f85763bff72cb833f6cd4f05f6b5523af6819ca5f674c7e6
  | 8, 0 => 0x194af0fa191da05118668b021795e897166637bb165c071915d5932115c9f8f41527ed7e143b447a13d5d671137f559c13753dcd12859ef01203cd3d11f56dd81133706110fb98ac0fccaf800f3fa5900ebc67fb0e0eabe20e0815b50dd52f760d82bce40c0d30c80bb540450b15f2c70a944c7d0a7c280e09de22d109d68ccf09cffd8209b19a3509362f25090539cd089092cb088e2d480833f08107db97c807b290a5078c2302074f616d068a0226060e483705dedabf0542e9eb053879fc04f8aa7204d9263804c063540455b2390449746d03b7b6530373a72902aad2c502364b0c0207384501dbcf08012c952501203cb500e490f200e34df100ddf2a3
  | 8, 1 => 0x3cecc7523c82caf53c1a0eb13b7a38d33b26574a3a93fdb63a5d6d8d3a4ff2593958a0f338e13390378e462f375cae6736749073362d840b35758c3a353ad8eb34f24128343d60ba31e4c1ee31cd2cc231caa44b315793512eaf12402eada9342dbc729b2c07c3d52b6edaf12b44983c29d9da5e29bd37e2299e18fb298a64c9294fefd22946da2728c93b4a28775138281f543527fbd72726e82b0124ebbc022406283b23c8f7f123ba19b023771c992337f35b22a83ace227957f721bca95920e76f15209f67771f6c42e51f233dd11f1de2f31dedaf2f1cb620801c429a3b1b5837d81b23c1681aea0a4d1ac0a6871ab270b81a017ca419d9378519cec221
  | 8, 2 => 0x56cab362563eb4525628883b55eec6f455ca6f1f54faa4b6548865cf53af9a6d53a138d5536d36bc53064a7252d9dbb35259d3f651e8ca485169f3c25146eedb50a5f51e4fd5168d4f47666b4ece85e74ea4dd984d654bd94d625a1e4d60ad1d4d1f0d0a4b8bd0864b68370a4a3e12424999d4f8493fdda948729a87475dbbe84732c7a14674aa7a46710d20455186bb4518904744fac76444bce07c43cfec724328eb0143007ac4429afbc4426ce2424223348341bedf3841a7931141a5e61041579f7d4127055141063c8740fbaa5140c7e7074004bb263ff68f7c3f96d4a93f3c68383f2081f13ef803273e95daab3dd234a33d5b38783d4653de3d421e44
  | 8, 3 => 0x712eded3712464306ffb47d66ffad12e6fe334a96fdeeb236fc605806f7703606ecbe70b6dbc6b376ce1db266ccba2d86c7230226be756ea6be59fe46bdfc9916ba28d866af34b896a64da1869dfb6346992b6f7696c7d4d6905f1de68cac957687be4eb686b79bd67fd978d672269526673a3f3661c891c65a9e554658d4dec657e3cb1653f837664fe0ced63edca6b62c0d36d623d59bb61f6fab761ea5a3f61cbcfb8619d587e615fcb716123ef47610435b360e2837260b4fdac5ffebdc45faa0f485dfdfb1f5df503545d9313835cd9d4965c4f4d0e5b642e405b03cc9f5ab1743c5aa50f2358d9d417586cdc5d5843cc14574bad0e57071c3856f6dacc
  | 8, 4 => 0x8cbc55858ca08ee28c7642ed8c564a1f8bfe1f158b485b348b1feaf78a80765f8a5c003189b41fc088d6de5487eccaff87d44ae6878bfb77873ff22486ca8c4985618e778552cf1785096e7584cb225e84a4eb09848e733984833e2e847d64f584515c6283f51b858326c83f8245fc6c81c436db81a96b4a81825f168162dfe3805cdfa17f4e6f717e66cd0b7df89e587d7af2fe7c5cd0ed7bf5a68f7ba151157b9511f57b71e4607b4906297a73dcc578e8b0d578bbf1df78684b4e77cb5356775fe21d76ce8273769239d8767fbeac75835276757c98e97506df3b74c2d76b74b531aa748f851c740d023d73f5bfea73ce2ab6738e4b2472973ea371d9b716
  | 8, 5 => 0xaa8f5ebaaa179779a9167427a873edcca787170ba7451c10a6c36e48a641cd3da61d6b52a595d4a4a54897d8a4df4548a4c972f6a445f1fca4219285a3bc95ada390573ea31aba40a2801d8da0cdf1f5a02f27be9f665d639f1e214a9ed6f20d9ea809f79e6b37349e2ebeaa9d88b8ae9d74f3089c2db8489be8037b9b53d3019a6fb1559a2e810c99a889eb9980045f99601a5b995f26dd988a940b975a855b96d0746a96bfd52d95f6170295cf9faa95beaa3695a5e4029575775e9422854893ed392e936e5d7d92e93b1e92e0a5cc92b76c1d92271bc39222e7708fd5b8278f7b7f1a8ed83cbc8e6174548dbb17a38d7050208d4cfa1f8cf9d90f8cf5db51
  | 8, 6 => 0xc3c94e1ec3b2d527c37a77fbc2f82f95c28895cfc2838668c25b793ec23db30dc1c2c016c11ea7c2c0b1d38bc05ae385bffa6377bf932072bf344d4bbf203be4bf043721beaa9bedbe46a967be447e4cbde04f65bda2c2a9bd803bb0bcfc50b1bcb2b5c1bca76cc7bc493651bc2f8825bbec2fc5bbe65413bb73ec4ebb57e24fbac7e909ba84f501b91526ddb8d96746b8c5c946b893fc46b87c35b6b873dd03b6c6f64cb5f3d32ab54ee1f2b5416367b3a73663b359fd8cb2f317fab29d1a79b270e6dfb1c7f7b8b1c03c6db1835a13b074c118aec60e88ae13f666ad5b52d7ad2b887fad236b49acd12ef0ac905a35ab8343f3ab2c30bbab18fe74aa913bfa
  | 8, 7 => 0xe6b6c017e682d354e59bb07ae39c45fae2a438f4e1b418c1e10884fde079795be04b7191e02ff8c6dfdc66f4df3041e7def13f23dec9a6b6de2301cddd4e61d9dbe4cf51db8dcdb0db22e5a3da67937eda3e4308d9ce1a0cd8a178c2d85ec19bd7a55292d7202886d6d9413cd5785759d4555e61d3803890d3360f72d2e7ae7fd2cc32a8d220727dd20732cdd170931fd12c9509d0cad57cd0a58c92d0a04b2ccfa4eee7cf539ec1cee4c0d7ceac2f17ce88a557cdfdc547cd087d4bccc2315bccaea0ebcc1e29fccbf8a2e1cb56f0a8caea6e3dcad798a1ca247a61c9723d2ac8200e9bc7b2b977c74fc98cc749d4ecc712a95cc6961c3bc665ab70c5d12534
  | 8, 8 => 0xff4ee851ff42f187ff1600c5ff11ddb5fdae81a5fbb07c3ffb12882dfaea3f8cfad91c3efa8ae9a3fa15893bf9e8ea12f9cf5244f98822def9305a69f8213c27f7e6f7f4f7965a78f6ba45b7f65a6128f60d202bf50052a3f4ea3e47f4d53b27f42ebc7ef412b20ef4062968f3e99500f3b5d1abf39a63bcf3481209f27bd459f23707acf1585dc2f11ca230f110d2ecf0fd7c3cf0cb414af09436cef08bbb4af07ed1b1f023cf4befced22eee7ae469ed407379ec49cb77eb937f53ea6b2033ea52f08fe9c11186e9b0e5b2e98d012ee90c618ae8b74285e857eb01e6c9add1e6c5ad87
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4000010000300005c4103000024c10340101000000410040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x11002100
  | 6, 0 => 0x2322226222222232246322606524023
  | 6, 1 => 0x22602522220222226622050203363442
  | 6, 2 => 0x4206326262645624223506535062
  | 7, 0 => 0x55728522795559752592679922283877
  | 7, 1 => 0x92522a727786225a975879aa9a577279
  | 7, 2 => 0xa9858997a9255972522599574a28875a
  | 7, 3 => 0x8598759872825559950222a25555255a
  | 7, 4 => 0x77a570295856992259979aa739552899
  | 7, 5 => 0x7752a9957952625a2a952255529a7522
  | 7, 6 => 0x22882297225778592257a98292927529
  | 7, 7 => 0x957a9757878927578225a72576825889
  | 7, 8 => 0xa288a89529029725878259a529722955
  | 7, 9 => 0x899a2750782885a22a572592aa2a5823
  | 7, 10 => 0x585a9a55509887229a5a882a89585922
  | 7, 11 => 0x502755787a9a795579255752a247a9a0
  | 7, 12 => 0x57a55592588575289978555275282855
  | 7, 13 => 0x37a52828287225275525522a65229a25
  | 7, 14 => 0x279a2225522252878352252529a7a789
  | 7, 15 => 0x29758579557872952925759392828822
  | 7, 16 => 0x826228827227285959555599982757a2
  | 7, 17 => 0x89772a9922789587628759a573a27959
  | 7, 18 => 0x2795792382aa2855a42292934527a575
  | 7, 19 => 0x26255252859882855288557579925258
  | 7, 20 => 0x9582a55a5822257972892757227a9525
  | 7, 21 => 0x2825592225527a9292755522982a9a55
  | 7, 22 => 0x88925899897845262599573579228252
  | 7, 23 => 0xa75a9590885597855222a77525a88922
  | 7, 24 => 0x88595857725a828225758928785a88a2
  | 7, 25 => 0xa58795222552239552975a0a57828a85
  | 7, 26 => 0x22858972a298a2827a3598522925a928
  | 7, 27 => 0xa7557295275727228a22297225257272
  | 7, 28 => 0x75228a78292a28745528aa8225979828
  | 7, 29 => 0x95259552555295526598a78755292889
  | 7, 30 => 0x52529228829272a797295875287973aa
  | 7, 31 => 0x2572892828779a592595a782a0292952
  | 7, 32 => 0xa778287a255772525a82585255892859
  | 7, 33 => 0x56679839259
  | 8, 0 => 0x7888959522927587295a557998a58775
  | 8, 1 => 0x2a597a7228a57a59929997575958aa25
  | 8, 2 => 0x85a97257529595a5828285555572578a
  | 8, 3 => 0x922aa5582597787789a7225772a575a7
  | 8, 4 => 0x9295757225aaaa28a9757885a9755592
  | 8, 5 => 0xa587925aaa728a5a72285a2825927988
  | 8, 6 => 0x22727289582597785227855a2227a895
  | 8, 7 => 0xaa87579a8722a9a5aa89528a75587222
  | 8, 8 => 0x8827928a7a5a58a7229975299729725a
  | 8, 9 => 0x78a7a22a75a529272755255779829229
  | 8, 10 => 0x2955585a72272925927225788979872a
  | 8, 11 => 0xa9a55855252a595a9792559595898957
  | 8, 12 => 0x2a29759885aa8279887897577755278a
  | 8, 13 => 0x58aa97a959a55927575552985882a529
  | 8, 14 => 0x987a95a597888892589a57a2998a2785
  | 8, 15 => 0x8922725572827a89722857792555295a
  | 8, 16 => 0x875729728975aa72759989775a222887
  | 8, 17 => 0x9252292a99289928852292a72
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 5 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 42 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 42 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_592 : ∀ i, 592 ≤ i → i < 595 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 595 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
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
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2542 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 2528 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2542 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 (range_split z7_1312 z7_1328))) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 (range_split z7_1392 z7_1408)))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 (range_split z7_1472 z7_1488))) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 (range_split z7_1552 z7_1568))))) (range_split (range_split (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648))) (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 (range_split z7_1712 z7_1728)))) (range_split (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 (range_split z7_1792 z7_1808))) (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 (range_split z7_1872 z7_1888)))))) (range_split (range_split (range_split (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 (range_split z7_1952 z7_1968))) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 (range_split z7_2032 z7_2048)))) (range_split (range_split (range_split z7_2064 z7_2080) (range_split z7_2096 (range_split z7_2112 z7_2128))) (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))))) (range_split (range_split (range_split (range_split z7_2224 z7_2240) (range_split z7_2256 (range_split z7_2272 z7_2288))) (range_split (range_split z7_2304 z7_2320) (range_split z7_2336 (range_split z7_2352 z7_2368)))) (range_split (range_split (range_split z7_2384 z7_2400) (range_split z7_2416 (range_split z7_2432 z7_2448))) (range_split (range_split z7_2464 z7_2480) (range_split z7_2496 (range_split z7_2512 z7_2528))))))))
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
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1194 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 1184 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1194 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272))))) (range_split (range_split (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 (range_split z8_400 z8_416)))) (range_split (range_split (range_split z8_432 z8_448) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576)))))) (range_split (range_split (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720)))) (range_split (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800))) (range_split (range_split z8_816 z8_832) (range_split z8_848 (range_split z8_864 z8_880))))) (range_split (range_split (range_split (range_split z8_896 z8_912) (range_split z8_928 z8_944)) (range_split (range_split z8_960 z8_976) (range_split z8_992 (range_split z8_1008 z8_1024)))) (range_split (range_split (range_split z8_1040 z8_1056) (range_split z8_1072 (range_split z8_1088 z8_1104))) (range_split (range_split z8_1120 z8_1136) (range_split z8_1152 (range_split z8_1168 z8_1184)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 66 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 64 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 66 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 (range_split z9_48 z9_64)))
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

def target (x : Fin 7 → Bool) : Bool := (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110982__k11_aux

theorem PEqualNP.Outside.V_meta_110982__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359388267659237338686310431326208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110982__k11_aux.upper, PEqualNP.Outside.V_meta_110982__k11_aux.lower⟩
