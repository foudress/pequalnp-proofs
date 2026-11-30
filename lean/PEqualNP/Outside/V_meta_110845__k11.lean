import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110845__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffff0000cc000000cc00000000000000ffff0000cc000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0f00000000000000000000000fffff0f0f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffff0f0f0000000a000000000000000fffff0f0f0000000a000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0fc000000cc00000000000000fffff0f0fc000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0fc000000ec00000000000000fffff0f0fc000000ec00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (42, 58), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (74, 90), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120), (96, 112), (98, 114), (104, 120), (106, 122)]
def r1sG : List Nat := [26, 26, 42, 48, 50, 50, 56, 56, 74, 80, 82, 82, 88, 88, 96, 98, 104, 106]
def r2sG : List Nat := [58, 90, 58, 112, 58, 114, 58, 120, 90, 112, 90, 114, 90, 120, 112, 114, 120, 122]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [90375143963248]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28002800280028002800280028002804040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400020002000200020002000200020002005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 92), (36, 100), (44, 108), (48, 112), (52, 116), (56, 120), (60, 124), (68, 100), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 100), (96, 112), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 36, 44, 48, 52, 56, 60, 68, 76, 76, 80, 84, 84, 88, 88, 96, 96, 104, 104]
def r2sG : List Nat := [92, 100, 108, 112, 116, 120, 124, 100, 92, 108, 112, 92, 116, 92, 120, 100, 112, 108, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [114677109256292, 114711267665008]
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
  | 0, 0 => 0x7807e0f8f398d940debfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf39ad955debfffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 92), (29, 61), (29, 93), (36, 100), (37, 101), (44, 108), (45, 61), (45, 109), (48, 112), (49, 113), (52, 116), (53, 61), (53, 117), (56, 120), (57, 61), (57, 121), (60, 61), (60, 124), (68, 100), (69, 101), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 100), (96, 112), (97, 101), (97, 113), (104, 108), (104, 120), (105, 109), (105, 121)]
def r1sG : List Nat := [28, 29, 29, 36, 37, 44, 45, 45, 48, 49, 52, 53, 53, 56, 57, 57, 60, 60, 68, 69, 76, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 97, 97, 104, 104, 105, 105]
def r2sG : List Nat := [92, 61, 93, 100, 101, 108, 61, 109, 112, 113, 116, 61, 117, 120, 61, 121, 61, 124, 100, 101, 92, 108, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 100, 112, 101, 113, 108, 120, 109, 121]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [115780932628580, 93583935628380, 115677113181296, 83821074398564, 58400102442045, 98189016327260, 115815091037296, 106881221490788, 93686612188272, 49604346274877, 114677126099300, 84788718363740, 114607867654500, 92582805593188, 97982857897052]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 7
  | 5 => 57
  | 6 => 114
  | 7 => 33
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd8766ac3b255776ab0367f659f26980141bc0d8a4012a83834b1d04f
  | 5, 0 => 0xfb635765f4084e15e7f3a51fe2059deedbd66668ce67e8e1c024fd49b8b28cd1ae38b18aa984f5bda1f53875a1d809699ea0b27c9aeb99fc94684d0c94631b2a81e3472a7c72d0077c1a8f636b62e8a36b3cfc886814c4d5616731265b0f12d9588cc0e25851d2e657394eda54199e145011922b465ad9754655a79344476b0a42bd9aa931adb34530531a6f2f40b7cb2e0d1bcc25701c9b242ef4fc21f7b43b21f2825921cfb03e21aca3051f265bb119b3210817974ace1789b94a15a53c7914692dbd11d3023e0f7abb980f7589b60ddde4750bc63bec0ab5ced5036e2b2e02374650
  | 6, 0 => 0x6fd08d8f6e145a0b6b6a8dd469a64ff86478d98762fb93fc618300215eb15bd05bef35945b719aa559add75b59897e24520262f64fd0b9984f5118b449bfaa2448ea5924481fe8d6473f0402465ad975456ebd2244bcb20b43459c033fe498da3e8d54623cc3300e3beb15943b42634e3a431c363a2ccf1539234fcf37f8dfdc37035b0b34ca3c1f345f24ad34311f753178ef1d2efe4ddc2d94235c2c07dfb32bfbe48729605de0280abaea2516073024a8426a23803b5922abcf352253daa81e7856001b4021d01a3d0cf51818d50e101876130f7abb98092aff3906a8ad42062260c705e6eda104b6b3e704958a0f03ba8b1f03616de701c3460100cc62f9
  | 6, 1 => 0xfbe9fb57fa0dd59ef373f9dbeac65b21e9a5ec47d5d00a41ce189fc0c3db086ec1d176b1bd54db6eb90aa342b5cae217b4cbf2f7b3e63dffb1f1b266b1657212ae2f43c7ac5baa68ab927ca7ab643628a455e3d3a22344f8a21e1316a0e1cb029b8a75cc9aceb855990b7f3d96b75dab96848029959baac09573760194684d0c9245cfde8dcf15678b63455089d5874f85f13fbb81c111387fe7a4397df7bdbe7d8027ff7d33b5df7a9f80fe79928129765548d273bf584e731587a772169887718daef07151dd38
  | 7, 0 => 0xfe062aa8f36265a2ce189fc0cccb0285c3e03a50bcf88b7eb31c75feaed23dd2ab927ca7aa938d87a916c3b2a3933c6aa22344f88b6345508b1f34327f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495588ceb150560ced4f5118b44962669d459f7b62328aca9e3012a4f72b929a811a9e14f319fc30e913fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc0000000000000000000000030303030303030303030303030303030cccccccc0000000088880000000000033330000333300000000000000000000cccccccc00000000cccccccc000000033003300330033003300330033003300cccc0000cccc000080800000808000030303030303030300000000000000000
  | 0, 1 => 0xcc00cc00cc00cc0088008800000000033333030333330300000000000000000ccccc0c000000000ccccc0c00000000300000003000000030000000300000008888888888888888888888888888888b3333333333333330000000000000000cccc0000cccc0000cccc0000cccc00030303030303030302020202000000000
  | 0, 2 => 0xcc00cc00cc00cc00cc00cc00cc00cf3330000000000003333000000000000cccccccccccc000000000000000000000000000333333331111111133333333cc00cc00cc00cc0088000000880000030003030300030303000303030003030cccccccc0000000088008800000000033003300330033000000000000000000
  | 0, 3 => 0x88008800cc00cc0088008800cc00cc0333300003333000030300000303000000000cccc0000cccc4444cccc4444cccc0003333000033330000333300003333cc008800cc00880088008800880088033330000333300002222000022220000c0c0c0c0c0c0c0c080808080808080833333333000000002222222200000000
  | 0, 4 => 0xcccccccc0000000080808080000000000000000000000003333333333333333cccc0000cc000000cc000000cc0000030003000300030003000300030003000cc000000cc00000088000000880000033330000330000003333000033000000880088008800880088008800880088000000000333333330000000033333333
  | 0, 5 => 0xcccccccc00000000cc00cc00000000033333333000000003333000000000000c0c0c0c0c0c0c0c0c0c0c0c0000000033333333333333332222222200000000cc00cc00cc00cc0088008800880088003030303030303030303030303030303c0c00000c0c00000c0c00000c0c000033333333333333332222000022220000
  | 0, 6 => 0xc0c0c0c0c0c00000c0c0c0c0c0c000033003300000000003300330000000000cccccccccc00cc0000000000000000033333030333330303333303033333030cc000000cc000000cc000000cc0000033003300330033003300330000000000cccccccccccccccc88008800880088030303030303030302000200020002000
  | 0, 7 => 0x88888888cccccccc88888888ccccccce2223333222233332222333322223333ccccccccc0c0c0c0ccccccccc0c0c0c30303030000000003030303000000000444444440000000044444444000000033333333333333332222222222222222cccc0000cccc0000cccc0000000000000330033003300331133113311331133
  | 0, 8 => 0x44444444444444473003300300030003300330030003000cccccccccccccccccc00cc00cc00cc022000000220000002200000022000000ccccccccc0c0c0c000000000000000011111111111111111111111111111111c8c8c8c8c8c8c8c8888888888888888a2220000222200002222000022220000
  | 0, 9 => 0x888888880000000088888888000000033033303330333033303330333033303808080808080808080808080808080833003300330033003300000033000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc3333333333333333333333330000000088cc88cc88cc88cc88cc88cc88cc88cf3333333333333333030303030303030
  | 0, 10 => 0xcccccccccc00cc00cccccccccc00cc030303030303030303000300030003000cc00c000cc00c000cc00c000cc00c000333033303330333033303330333033300c000c000c000c000c000c000c000c11001100110011001100110011001100cc008800cc008800cc008800cc0088033333333222222222222222222222222
  | 0, 11 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3333333222222223333333322222222c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb3223322332233222222222222222222cccccccccc00cc00cc00cc00cc00cc010101010101010101010101010101010cc00cccccc00cccccc00cccccc00cccc0000000000000002222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1218890412187874063058e41a3058a4120840740418284406080804
  | 5, 0, 0 => 0x2431f402940030464e0a5000d10642294009046500a5000c4863e29400304785805000c1063a294003242ce0a5000c486362940031208c8a5000c11a322940090c60b8a50058106165540090418a0a5000c48626294003124858a5
  | 5, 0, 1 => 0x257861641402e04185845002412d161d4009041960750024106302940020c60d0a5000c4ab5429400304a458e50034129162940030419404500241064e29402612083185000d286162940031290c8a5000c486462940030c6918a5
  | 5, 0, 2 => 0x24106222940096c185b55000da0c162940090cad00a5000c4b332294003121958a5000c31a5629400964185875000c4a416394026062432b500344a416294003120840a5000c48662414003120980a50024324302940020c60e0a5
  | 5, 0, 3 => 0x31219c0a500243185629401604dc58a5000c48642d54003121878a500981820c694b020c2c3846000c106022940030c68b8a5
  | 6, 0, 0 => 0xc4b30d1053000624106170d8026062410684c001820cf8e0a6000c4820d045300000c48232294003121924014c001820d00e0a600241067e80530006241067c2980031209b8b14c01e8904f058a6000c4820cec53000624106302980090419d1814c001b9041858a6
  | 6, 0, 1 => 0x9818966185b00062660616298003680948b14c0018904185b56000c4cb482c5303120830b0e01c00312cc33a14c0250904185876000c486925c530012097861629800312f120b14c0018905205806000c4820d1c5300120830b30298003131830b14c001898a185906
  | 6, 0, 2 => 0xc4820ca0530006cc30b14118003121924214c000090418c0a5120833c16283b80060834238298003120835214c00189a21858a6000c4b30c845300120834240298003120835014c0018916a8b8a6000c4b30d3c5300062670616298003120833114c0018905345006
  | 6, 0, 3 => 0x257020c2c530006d04a416298003135430b14c001890ce8b8a6000c4820d245300062412154298003661859c14c00189053d50a6000c486175053004c0c48216a98003120831914c004b30c2d00a6000c48274a85300062433a5629800312cc30b14c001890c2e98a6
  | 6, 0, 4 => 0xc486165c53004c0c4820ce98003042d51c14c02b896c1858a6000c4b30d00530012085aa402981890c9058a0ee00189055858a6000c486425c5300062410658298003121a79714c00189042d50a600981890c2cbb00062434d2e29800312185ab14c001a2041858a6
  | 6, 0, 5 => 0x9818904185b00062590616298003120a02a14c001890419d0a6000c106746853001a24106162980030418f0b14c0130312083216000c486182c5300120834f141d802606241069ec00486165d00a6000ec8616705300000c4865629402606241069ac0130312083586
  | 6, 0, 6 => 0xc48642288300061920b38298196041858a08e00189041958a6002410616805300060830b34298057062432114c004820c8500a600241069e8053004c2410616818009041a6a014c00189041ae0a6000c4820c2c73000626d8616298003120835a14c004820ce900a6
  | 6, 0, 7 => 0x3120833f14c001890d08b8a6
  | 7, 0, 0 => 0x7a0c4820c2c5383120830b141dc189960830b14e0c4820c2ce0a70624106782c53ca06241061629ef03120830b14e00189661858a6062410616282383120830b1441c003120834214c0c4826c1858a70624106522c5383120ae861629c189041920b14f5c189041858a7
  | 7, 0, 1 => 0x6262820c2c5380120830b40298189041859714e00189041858a64c0c4820c2c5380062410642298003120834f14c01303120830b6000c4820d345303120a4061629c1b4120830b14e001890419d0a6000c486165c5303120830b4029c1890419d0b14e00189042d50a6
  | 7, 0, 2 => 0xc4df041858a7
  | 8, 0, 0 => 0x189041858a6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff000000000003cff1cffff00003680003ff000000ff0000fffe3c3c0f3e0e700ffc006018003cfc0000
  | 0, 1 => 0xf0f03c3030003fffc0000000000fffe00000030007ccccb236b5bfffffc000000ffc0ffc1c003cfc18d0
  | 0, 2 => 0xf0fc307c60000003ff00ffffc00000003ffff252ff0f03c300180000ff00ffff000030303c3c0f00000
  | 0, 3 => 0xc0f03c3031c03ff031c07ff003fc97e7fc00fc00f8c0f0303031803ff00da06000f3f0635bfc0000dad0
  | 0, 4 => 0xff000006340000003ffff00f000f801c0000f300e700f0003001803c003ff07c0c0303031803fffc0007
  | 0, 5 => 0xff0000f8383fc0003ff00000f3fc73e3fffffcdad0f0f03c3031bffc300e300000f00c701ffffffcda06
  | 0, 6 => 0xf00c73ffc00003e0e0fff03c0000003ffffffff00f000f801fc3c0f3e0e0ffffff30318003cfc00c6
  | 0, 7 => 0xccffff36b5fff32fcdafeff0f3fffffc0000031cf8330000c94a3fffffcdad600ffc0ffc003c3f0f3f39
  | 0, 8 => 0xc94a7c000f3e0e7fffffff839c030000c006ff0f3f00000cccd372529cccfbf36b58033200da06
  | 0, 9 => 0xcc000036b43ffc3f3e3e7000c320635bc3c0f3e007f0ff3fff3fffffffffff8cfcff337f7bffffff1cff
  | 0, 10 => 0xfff03cffffc003cff00e700f03cf839fffff0cff18000f0307060c0c0332021c0f030f831fff32c8dad6
  | 0, 11 => 0xfcfcbefebdfff32cbfffecccfbff7bfff3f2f8dad6fff03cf839c000c370429fff03ff83fc000000dad6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaaebadee1557cff5cffffaaebfffeaabff52b705ffaaebfffebc3d4f3e8e7aaffd4ffd1d557cfe14bd
  | 0, 1 => 0xf0f53cfa39ffffffeb7bdffaaebfffe80154534847ccccb276b5bfffffeb7bdaaffd4ffd1d557cff5cff
  | 0, 2 => 0xf0ac305c62aaab03ff42ffffffadef40154500005f0f53cfa39d5554ff48ffffaaebfffebc3d4f2a0a5
  | 0, 3 => 0xc0d5347231eabff53ff4755002b002e15400ac00b8e0f534fa31eabff53ff47555f3fd73fffeabaffffa
  | 0, 4 => 0xffaaebfffe80000014842aaffd4ffd1d4154f348e7a0f514fa11eabff53ff47c0c430723180154500005
  | 0, 5 => 0xffaaebfffebfeabaffffa555f3fd73fffffffffffff0f53cfa39eaa8300a300005f14d711fffffffffff
  | 0, 6 => 0x555f3fd73ffc280a3e8e2ffffffadef7ffffffffffa0f514fa11fc3d4f3e8e7ffffffffffd557cff5cff
  | 0, 7 => 0xccddb676b5f7732eddafeffffffffffd5428af5cfa332249894a3ffffffffffaaffd4ffd1c3c2b0c1718
  | 0, 8 => 0x3c3d4f3e8e7ffffffffffe031041c846ffffffadef4cccd362529dddfbff7bfe233241da46
  | 0, 9 => 0xcc88a276b4bebd7f3ebe7444c325635bc3d4f3e8e7f5ff3fff3ffffffffffffcfcef377f7bffffffffff
  | 0, 10 => 0xffffffffffd557cff5cfff0f53cfa39ebeab0cb718050a0305060c0c4322021e0f534fa31fffbbeffffe
  | 0, 11 => 0xfcfdbefebdfffbbeffffedddfbff7bfff3f6fbfaf7ffffffffffc444c360429f5f53ffa3fc0000014842
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 96 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 96 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 96 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 96 then wireAt i else 0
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
  | 6 => 25
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe01e9b1bc3e03a50c31272d4bff9652cb31c75feaed23dd2abdaa921aa938d87a61cd31096a7afdc954d41449307779c7e417bfd7831bc0d746d3b226643892346e10234328aca9e2034d4b71c61309212a98a231282103b111bbd090b3484ef0656eec8
  | 7, 0 => 0x9041d7e28bf79fb687b8ef6b3979f2f70fb02c82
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 114 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 114 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 102), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [26, 26, 28, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 74, 76, 76, 78, 78, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [58, 90, 92, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 102, 90, 92, 108, 94, 110, 112, 90, 114, 92, 116, 94, 118, 90, 92, 120, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [116884722446436, 94790437452400, 96886884940378, 97093815002204, 116918914278512, 116919082184804, 50707698443322, 114677109256292]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 16
  | 6 => 93
  | 7 => 36
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4e1dcf7
  | 5, 0 => 0xfe50f5cde32e32d6e199d510d804597fc2579abaabd6bdaf69adc0c364a499ed59587bb94825ce7037dafdd6280c2912221e26b920db84d41c97668e0a5cef3c
  | 6, 0 => 0xaffe837bae5a0ed7adb1ba19ad722658abe7c392aab263cfa91deb29a8715d44a7e88b66a5fb77a3a419e321a0aa4f929d1a1e15990ca5d2941b81309151a8c790e8d0e18870eb7686a2d2a28091dd527bebb8af77c76deb74fd9582721a0e6b6a12ba9469a9113f6554d610641f764d60b214fe5e2e1a3a5de9309555e7fa53548c194f5204903b4f3ab7d24c3355634900c2cb47d0e34d447971ea38ed4b97365b98903391c027321fc6b12f2285752ded25b22cc3c19829f9e92f24ddc689233de51b2208855820b6c2f51fd30ae51e7f40b4194f897817bcb8091756431316aba0df149880961361871f0bd32a630b71a2b90794ed70065f8dad0114de3f
  | 6, 1 => 0xfdfd1678fb022fcefaa842a3f8bc6304f77c9c79f1baf8f2f14685faef1d8f74eed5a2e6eb478e99e6d7f8b1e630d416e42f692ee40e2048e28b4b38de441b76dbd81d71d7e49649d7dcbb9cd53f521ed2f2f7e6d13923f7d0d2d7bac0e5ddb8b9965a73b8114d91b6dbedceb6213bcdb07a5041
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff88ed5037683f0f7ea77c76deb74fd9582743552236b3ea21163fab46e635d6ed14900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa0000000000aa00aa000000000141414141414141414141414141414142222222222222222222222222222222255555555550055000000000000000000aaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402a2a28282a2a2828222200002222000055550000555500000000000000000000
  | 0, 1 => 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a154000001540000015400000154000002222000022220000222200002222000050505050505050500000000000000000a0a0a0a0a000a000a0a0a0a0a000a00110011001100110011001100110011002aaaaaaaaaaaaaaa800000000000000055550000555500005555000055550000
  | 0, 2 => 0xaaaaaaaa00000000000000000000000155540001540000015400000154000002aaaa8282aaaa828000000000000000055555555000000005500550000000000aa00aa00aa00aa00000000000000000155540000000000015554000000000002aaaaaaaaaaa8000000000000000000055555050000000005555505000000000
  | 0, 3 => 0xaaaa0000aaaa0000aaaa0000aaaa000000000000000155555555555555548888888888888888888888888888888d5555555555555555555555500000000aa00aa00aa00aa00aa00aa000000000155540001540000015554000154000002aaaaaaa800000002aaa80000000000055550000555500005555000000000000
  | 0, 4 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55555555555555555554000155540002a802a802a802a80220022002200220044445555444455554444555544445555aa008800aa008800aa008800aa008800015401540154015401540154015401568282828282828282aaaaaaaaaaaaaaad5005555550055555500555555005555
  | 0, 5 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaab55555401555554015555540155555402a8028002a8028002a8028002a802800555550505555505055555050555550500a0a0a0a0a0a0a0a000000000000000155555555555555555401540154015402aaa80002aaa8000222200002222000000000000555555550000000055555555
  | 0, 6 => 0xaaaa0000aaaa0000aa000000aa00000001540000015400000154000001540002200000022000000220000002200000055555555555500005555555555550000aa00aa00aa000000aa00aa00aa00000155555555540154015555555554015402aaaaaaa80000000222222220000000011110000111100001111000011110000
  | 0, 7 => 0xaa88aa88aa88aa88aa88aa88aa88aa8955555555555555554141414141414142aaaaaaaa2222222222222222222222255005500550055005500000055000000aaaaaaaaaa00aa00aa00aa00aa00aa0044004400440044004400440044004402a002a002a002a002a002a002a002a0044554455445544554455445544554455
  | 0, 8 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555505050505555555550505050aaaa8888aaaa8888aaaa8888aaaa888955415541554155415541554155415542a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555444444445555555544444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x106c3052ea0cd0614254c820c14029804182975065830512a0c7060a5544140c149a831c1400c5240830522a0c402022541880c2822901c182895063c70512a0c10d0031418816284a880e182845
  | 6, 0, 0 => 0x3c0c1060a7d81820a7c48c606981060a0181880c1528960620106482588080418289606211860a2581880c35109642781880415818840182896063c4020a25819804182896060830d3e258f03100831d6062011d12318e0804182976
  | 6, 0, 1 => 0x6b07060a2581060a7d409606383053e25818804144ab63c0c4020c1581885418293606083055225818804293896100831d502581881c18e8960620d860a258f0310182a2606202a2123184020a9d409606207054e25841904182896
  | 6, 0, 2 => 0x620106602581880475389606203055e258188041829163c0c4020a3184020c15409606207060a2581ae1c182896062030a442581820c3448063c0c4020c358188043448c606216860a2581820c28f89610182a250258188041400c6
  | 6, 0, 3 => 0x6202a7442599080e182896060831d3e25818e0c1448063c201060aa184020aa048c63c0c40e0c1581880c28493606207051231819a0418289606082a73e2581921c18289606201060a5584020c158896100830d502581881c186896
  | 6, 0, 4 => 0x62070614259083100828960621c860a259903101850961038305502581880ce1109606182a23e2581826e18289606203056c2581881c19a8961008a060a2581880c7510963c0c4020c298188042848c668481060a25818866182896
  | 6, 0, 5 => 0xf0310082a760620305442581880418284606083243e2581880419e8960620106702581887818289606083053e2581a00c14f8960621d860a2584020c294096062010d4e2581880419d096
  | 7, 0, 0 => 0x6221020c144b831008305124dc1a6100830512e0d70804182897007818804182b000620105123181ac100830512e0c4028218289706201060a7c4bc006201060a25ce03100830512e001880418689606201060a884b8310fc1060a25c18804f830512e0018804182896
  | 7, 0, 1 => 0x6201068a144b8310083055025c00310082a712c781880418289706201060a24bb8310083860a25c188043830512e0c42a0418289706201060a2403b206201060a25e203100830512e0c41204182897070c4020c144b8006201061425800804182a812c001881c182896
  | 7, 0, 2 => 0xc4060a884b0006083053e259a03100830512e001880418e896
  | 8, 0, 0 => 0x18804182896
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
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
  | 0, 0 => 0xf00000781e000078f79c77ccc19b306db6fff80f800000ff00007fff83c380f9e079f001fbd86c06c03ff0000000
  | 0, 1 => 0x1e3dfffdf0038001e001f00198006c06c0078f60000000003c671df30000c80069bffffff80000003ff01ff81f
  | 0, 2 => 0xff0000000000038001e001f00fffd800003fc0001e0780f0e03e000000000001ff800ffffc0000000000001fff60
  | 0, 3 => 0xff003f801f80000001fffff33e64cf92493fffffffffe0f0e03e781e00038001ff81fff00007fe00003ff01ff800
  | 0, 4 => 0xffe1c218e20fffffffff81ff0e03e001a6ffc66fe1b7fbc0e032781a7c3c7f061f860001e3dffffffff80ffe07ff
  | 0, 5 => 0xff1fff87ff83c3fff9fff9f00e03c781c7c03fff7fff7fffe1c2000003ffffffe079f00ffc006c06c03fffe0001f
  | 0, 6 => 0xffc078007c007f001f80000000000006fffff01ffffff0e000781e7fff80f9fffffff000006db00039901e4804
  | 0, 7 => 0xfcf9bf7edf7fffffff9c77cff19b306db6fc380f9e001fffe03e781e7cc38031e0104c0003e601e7f3c7fce1fefb
  | 0, 8 => 0xffffff86db6ffc78f7ffffcccfff37ffb7fc3f8fffc7ffcc1fbfe7dffffc66cdffffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf080287a5e255578f79c77ccc39b32edb6fffffff56d76ff9569ffffa7c3aaf9e979fdd7fbfefdffeabff5956816
  | 0, 1 => 0xffdf7dfffff683aa59e929f8839922eca6d5578f714574555e3de71df300a2c8a969bffffffd5b5daabff59ffa9f
  | 0, 2 => 0xff9569d5b582abff59ffa9fffffffd5b5dbfe55a7fffe9f0eabe50145aaa5501ffa89ffffffd5b5dbfe55a7fffe9
  | 0, 3 => 0x550029801580000000a928933c64cd12493ffffffffffff0eabe7a5e7eabff59ffa9fff9569ffffa6abff59ffa9f
  | 0, 4 => 0xaaa1c218e20fffffffffffff0eabe7a5e7f74e6eebb7fbe0eab67a5a7c3c550616860555e3def5ff7d7aaffe97ff
  | 0, 5 => 0x5f156985b583ebfff9fff9ff0eabe7a5e7ffffffffffffaaa1c210a00bfffffffffffaaffd67fea7c01aa5800016
  | 0, 6 => 0xaaffd67fea7c285500168008028922a4a6fffffffffffff0eabe7a5e7ffffffffffffff9569ffffa48b191144804
  | 0, 7 => 0xfcfbbf7edf7fffffffdef7effbdfbffffefc3aaf9e979ffffffffffffcc3083140104d06abe6a5e7f3cf7cebfefb
  | 0, 8 => 0xffffffffffffff7df7ffffdeefff77ffb7fd7fafffd7ffdd7fbfefdffffef7efffffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 70 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 70 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 70 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 70 then wireAt i else 0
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
  | 6 => 36
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6641d04e399ed5fe0379701df64ab5bd3864eabd37497c9cf097fc5cbfa0de6c9dcc0d1c44f0aa18eac80a88d5c9d228d33426f83f0f7ea8329b9df7bdbd96d78a8109f7829dace74da41bc70b5af5c6806fd8b672c3e1666e4770a64bac1cc59c88df7556cd20e4d2160bd47cb6308427ffe9d313480692c0bc92f28dd5a3c1f376cbd1c041e2e14e06d2411d0d488
  | 7, 0 => 0xffa47019ce630649be7047f68a8e20287d93125060b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2000040000000010000000000000080000000000000400000000100002000000000800010000000004000040100000020000400000000000002000040000800010000000004000080001
  | 6, 1 => 0x200000000080000
  | 7, 0 => 0x100000000000000800010000200004000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 93 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 93 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 36 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 36 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 61), (57, 121), (60, 61), (60, 62), (60, 124), (68, 100), (69, 101), (70, 102), (71, 103), (74, 90), (75, 91), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [26, 26, 27, 27, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 57, 60, 60, 60, 68, 69, 70, 71, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [58, 90, 59, 91, 92, 61, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 108, 61, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 61, 117, 62, 118, 63, 119, 58, 120, 59, 61, 121, 61, 62, 124, 100, 101, 102, 103, 90, 91, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 90, 92, 120, 91, 93, 121, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [62806805868602, 109088834680932, 96886884940378, 118022737650800, 95791582176346, 62875825235005, 87063806172260, 109226814364772, 98197638374492, 66310792438876, 60607749055546, 116746761367908, 95791582179418, 115780932628580, 98197639816284, 98231996015708, 34219017133156, 91720358061168, 56535447069808, 94790454295408, 116884739289444, 95894258932836, 66431221526628]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 3
  | 4 => 11
  | 5 => 35
  | 6 => 277
  | 7 => 905
  | 8 => 472
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcf922a4eb3e7bd14571e3f7d
  | 4, 0 => 0xfd8855c0e74c18abdf31d136d5ce64d4d5bc02f9ba1195bf8a829b1475fc40915d4818285a51d35702f685e5
  | 5, 0 => 0xfa81474cf630a380f1beec95e55ba9e1dbf83d7fd6e2f0e7bffdc537b97e3bc7b8319cf0ab8e029096076d72952896bb94f56efe93293ab58fbec72a859be7797f2241c27c387b177b4fd15278a2b8527756197b741459f07361ed9b71a44d3660d6193750752c7948df7996439a8f25370c26f532866a2625807b9c174adc5912962ccd0d6959cf0932c06b
  | 6, 0 => 0x3b7c762237dc04cb3701c37136050443351c3c1b350d72e8339447c232836c81313631522d53f8922cebedb02a286c3b29dd6a2a29cf49fa26e0b03e259638ff242868b7239b218722cfaeb71f95890b1f2a9ac91f0cce951d7b666a1d352c221d0900b71ae4934d19dbbd3517f6bf5a17d1e8d61758094f16c44f9914d380b114b178431478d0e613cce6dc13a5945512f62ab611cc76e711a5445e117d7ccd10ce5bea10afc9cf1063bff30f8c32a00f78576d0dd5866d0db140450bea83070ba85daf0b7535f20a2f024c0a05685509e340ef09a901a908842f7204e9cd9004b3b3660453b61d041e5ac001e58f5c01c6b55201b1e652003fdc58002a2ee0
  | 6, 1 => 0x7fc6f6717f9803cd7f27c3f77edeec3a7ecc90fd7e4bc8ef7e13e1557cbf41307a78f95779cd74b178b7884076b6160c75e2df4975d89f7b756cf263752128087504e2f574d1bb3873dafe6073856b2671fb1f4671712b9b7009635a6f8715ef6f6609b36f5342b66c80a8ee6a22ec2769ea25df68fe8341686ad0dc683eb38967d056d063ab322c637f5781628b6c5f6244c95c5fe8520a5fcc97555e6753d35d3febd55d3d6f455cce0be8594311d4593e53a9591270ca57e91b0f57a99a1355bf56a153ff83f9522f309251291b5e4ef8332f4ef43e554e5d17a64cc6067c4c1573b74a722e714a219f004971b62b491731a944f9de354418f5f23df2c24f
  | 6, 2 => 0xb70fdd23b65ab9e9b4dbc6c7b490aa25b484353cb41973f5b3e64c38b3d1b148b37d4853b21a17efb169cf96b14341cfaeff87bcaecb76dbae471b91ad90c75fad4d589eabc1b0c6aa548321a9891051a81978aba74b81dea62c569aa4416bbaa225edf4a1905331a116a4eaa1009fe5a0951ecfa038174b9f7ae9ac9f5e6e129e3d1d5a9da98f5d967f7994965048c595fb01b093e8a6679383b228933d80e292ce81da9275a470922df47890952a7090842cdb8fcfc1ca8eacb5ad8cf978fa8ce709b18cdb9e198c0662a88af057a98a0ff7cc890e09fe8725aff18723d8b78698c791866c5eaa858214c684cc56cd836b2d9e81c9cec880e95cc480711806
  | 6, 3 => 0xe824142ae7faa980e7ac0757e750de15e74f12ace704dad0e6b38365e5f2eacce5df723be569f858e4c531f4e44672fae3e5d85de38078dce3190719e2f4c0f1e0a272b6df4548b4de934c5fde17a98bda2ec780d885e641d7d9f294d755e02bd482d852d1df8b0ed1dae6fcd12d4ba0d00bcb61cec49cddcea03bfdcce1e61dcc33db69cb5cde1acab14746ca1eda51c9d5d309c9439cb4c929e4e0c76c1e00c6f4f36dc5cf0c20c467b322c3744c4fc2ff3331c2ea2ce2c2cc0b74c1f91b77c18e893ec11ed75ac0ffd72bbfa81472bfa20f5cbf5f408abf557c39bf4eab6bbf446e33bf191d62bee8734abbdce0babb782d75ba78e074ba1a5619b96108cf
  | 6, 4 => 0xff3698dffd0d445bfb2a693efa1040bff7b01415f6cc92e6f67c7166f67313e6f5d78a13f490ecd5f3284a41ef243276eea976f8ed57642dec61e99eebe6640cea6493c6e9a4281ae97bcfe3e846efdee839ab62
  | 7, 0 => 0x10efa38f10c2f50510820ec210048b0e0fc21ad20ead74820e150fb00df55ab60d4d055b0d3044cc0cd2b54b0c52c6710bee46010ba85daf0b802fe30b7535f20b37ca880aef37990adefb450a8a9ccb0a3f68350a3338700a15f3e709e8b8d709dd608109a901a90929abb7089a90f10891d3ec0858b50d0802870e07dca6b807c502a807b3f6a5078d8fef06f497cd06eb86ba06e6a5af06cb4f9006477c6805b0d54a05856809057fc98505674f4a05566afd0549c27204d04f7504cf7e7604c8ed3704c274a2045ad5920453a71603747a5c034133c10313303702ff5ee202d6b59702c3a51a0209e45301c0a2e701701e9d010131ed00bd337000086ca6
  | 7, 1 => 0x233f98fe233bb589231151c22304fb0d22c8616a224177ba221de1df21af3d442174f911211b53ae2014f6c6200418631ef403fe1ec9a6f71df8bd821d821bb21cfaceec1cf746f51c8e841f1c71e4881c135e181bf5e1041baa94c31b7e49071ae869901a8af6b419f6988819c4bac919a4fbc2199cc2f119796659190ee44f19011df918e4ea4e1815c0da17f3691517c0edac17b81d93176dceee175e0d31173fb09716f4d725163d2d17163b7e8715e7beba15e1007b15d145f615c96317158ea45c14e9bf22146ac20b13cca60e13b60eb11385109f134c178f134094ce1335302c124f981e12456c1d11bc74d311af082f11542c771129b4bb110fb50c
  | 7, 2 => 0x36b87602367e3a47365c1b033621d65036156009352a8716347ab70e3441319e3403f10633a2557d337549813352c3963315346132c06a0632bdc41632988ce5328181fc327dfa053144371030c1874830298b252fde5ea72f4f3ae72f01fb1e2efc0c8a2ed47f692e2bc1752e1b004c2d9f7a2d2d8fa4172d0d35552d054bb12cd3970b2cc6e9a02cc663a72c0395712b895bc02b57f9062b45d55d2ae907422a6e6cd02a5c92ff29e34875293cc1c1293bf0c229018c1128f0bc2c28e4215a28c747de28025eef27e6dd352772f3992757fe68274327e326ce0261267858ab26668a43265d765725fa37ad2549b7ea252081eb2457c9732449b05c23daaaca
  | 7, 3 => 0x4b526d134b4d97c54b1be2924b0bc8984afd6da54adf9d2d4a1e2fb049dd75b7496638ed48471d16483e998a480156094776b23b47690df2472c79c245a8854c4598f8e745553f8844c5664a44a53e48449aec0f43f0fb0443f0d3584397d9dd434e2aa4428bfec1428814b9427d6d00427afdc5421a610e41e127b141dca50e41a3b49341a3835240f7fddb409b8bc2406732c9405f465d3f66c3a93ecf1afe3e80882b3e43a00d3df1af803dbcd7213d6d90453d0b30453cef58803cabcc2d3c8b15413c766e513c763adf3c26095c3bf9ddf13bcbb1963bc32dcc3bac22e33af7f12a3ae77a163a73dc373a676995395d73d2390150a3386169bc36c2c610
  | 7, 4 => 0x5dca229c5dc8ebe65d39c2345d2039a05c5f392f5be9bf4c5b2f385c5b2a95085b0364165a9addfb5a7d058d5a7aa17659d3124059b96e7759b0721d5843081a582e95fb57e3f66c572a366256bd98f556a325ad56522feb563011c755f2262555eca32755e5f96d55ae46e15596417f556ef3b354ff35225497707f5476faa353fe502253b93c0053b74a9a5336fdd752bede43522f72ed51e964c2518a81b55171bdfd5149e0dc510e3f3a4fd24aa64fa2223c4f2f8ef04edadf1c4e53b6504e04f6154deb8f024d974eeb4d8676594d4045134cfe34a34cd1460b4cbf4ce24ca055284c83a5fa4c7868a14c5cf5284c44d5cc4c37c6724c30b8a94c0a31dc
  | 7, 5 => 0x7251f0aa71d4fb06715f0c54713c407e70ec57cc70b1481870607915703d20ac6f81f2e56f61bd9c6f0d31046ed9ebf36e93a4626e6c0d696e0f47026dee6d9f6de910696dd475796d9f73646cf2899a6cc13a4b6c3955c36b7f01cc6b34f9f16b12ba756acca3e36ab70fe66a5d6d8d6a19099f6931d89668c8a28a6884795d68825ff86849dfc2683eb38967f50e0767a33ad967938b9067719d0567626fc1675af30367501ccf67479495668ccc7565f834e66566451d64f29ee964e4a61b6403b65762e40f5e6236c44d62270064621c3cdc61534d43611354e860927ba86066503d600c5bfc5feaad155f57bf115f0410315ecd89fe5e7a70745e21f32a
  | 7, 6 => 0x861c2e0f857a9b808539a4078538d308852758b684ed9e72848f9194847892e484219e8283de377783d8973a83af9dc383af0ef98395fa12834dc40283134f6283089a658266625e82649a2081673100816145a28142ead8809a22397f7d90857f570ff07f01dd537ebd748f7eb5b3787e6a77537e0913087dd0fff87d990a207d7f39fa7d71db577d58310d7d2177ed7d0d2faf7ccecfa57c93a6d87c24a0287be6b32d7bc7bc8f7bbd82d77b34023b7a5ea1907a2dbd7279945916796f7775792b006d786ac26e77f6ef027791900276edce1f75e5f45875d861e6758df98c753cd87c746f70fc73dba24373a42ebe735aef777321822a7318b35072cc7d5d
  | 7, 7 => 0x96c5f82596a4174196416d52957ed42b957ad50395738f3a94bff63093ff3e4593fa080b93d7ceca93b4f3169388c7ab937bc7e49347b7de92cbdb9a9248a43491d10b019172b724913f8f67912ca47d90faa97290eb635490864efd9077995490243caa901b65d28fd751e68ef38f198ec322f78e8f31768e7adc4b8e51afca8e441ff08e2367cb8e1d882c8da333cb8d30e9e78d1a424e8c4661908c3df0498c3351a28c0fcc978bbf66068b7186288a0e8f9289fc154189f3052f88dc4f8288bb8eed88856b3a884a06e7880cee8687ef607b87bd0df287bc1b07875bae168754db4c86fba0df86e9adc286cc72ee8698f625868b433b8687d5498645f255
  | 7, 8 => 0xa9be5ca7a92d2baba92d13a9a82e5aaba699e0a7a664adcfa641fffca638dc61a616e4bfa4d55030a497090fa49337c9a443ff5ca3f43a8ba37e9414a3597091a2d71065a2c6791ca23c6f93a209c314a1d567b1a1c4a359a1bba7cca1b19ad6a010f3e09fe3b1b99f8d96e79f7e5b969e88e1079e7e74ea9e4b06549e1e2fe69e18a1319e176ecb9e0b91d79d950c5d9d833d0d9d39eba59d29df2c9d12b76f9cf785229cbc98229ca0039b9c8253ef9c05d7fc9b8d484a9b7673659b7335b09b6496b69b0d9c679a5d01ff9a5745649a552cae9a3e723999f4be9d99a96ef699a7df6a98dce2479886f9ef983f724e9787e53096ec295d96d51fb796cda99a
  | 7, 9 => 0xb94cd0e8b9375b9fb8c6f41fb86097dab84bc6d0b78e6097b72c1aa2b710088cb6d3c395b67ec999b679e7d3b5a4d64fb530286ab45b3c1bb41304f0b4098ec8b3ebf46bb3dd09e5b3a34628b32718a8b30ac071b2d23b4ab2b0923cb2a2f343b27258d5b25bfc39b2115aa0b1e2dbb3b1b2d846b19fc955b16681aab13fee63b09778cab0040d53aff6235baff5525cafddf874afaa1dc6af9c5338af750a15af4ca8e9aec80526aeb1f0d4ae34a141adbefb81ad6ea043ad5428b2ad46c322ad3a037dacfe606dacc4bd5cac9d4b7eac65e7a8ac5bd2c7ac1fcc24ab915a7fab8d39dcab392a54ab2b35feaaf7b587aad7c162aa9420a4aa886d96a9e134e3
  | 7, 10 => 0xc8c84686c8c49cb4c813aa97c7e75edbc7d6f5bac7adb006c7a59af4c731dc37c6f4f36dc6c25750c5bbbe75c59b4121c577fa23c56fb8e0c55a2346c5464492c537b917c53154c8c52ebadcc4a44610c43be9b6c42598aac3e60520c2f55353c2d8d9ffc2c02331c285137dc24e5a2fc244f79fc1ef4465c1dcdf04c1af5cdcc1a0ba91c16f202fc1609695c0c99b53c0979772c05b6139c04c40e6c042572fbf83f7c1bf5f408abeb67797be65871dbe5ac951be1895fcbdb05b7abcf52ed7bc8f5deebc53f60abc21c0afbbe8538dbbc40b66bbb0548ebba7e2a8bb4add57bb3418a8bb0557aabace1b3bbabbfff4ba3e9c41ba2a447dba1a5619b9c542bd
  | 7, 11 => 0xd9ec8cf9d9c529f5d9984d3cd969bdaed82b1f97d823e535d8034276d7b888aed755e02bd739dc77d72631afd70bc4e8d6cee20ad69cd7bbd63069a2d600ba5dd5fe0f03d5d2f3f6d59440b6d52c3a82d4f3ebffd4e71ac7d4c61c2dd43ee6d4d4149cced3e17c61d39c51fed34c6c91d29dcab1d275bea4d240b5b8d16d7dc2d16bcd99d15acd80d140a754d0f9b3c2d0d19668d0aaf3fad06dac55cf8fac33cf47edd7cf38cdaacf007eb0cefcf6b9ced644e2ce4da72fce2d735acda85886cd37f8cbcd2dcdf1ccfe52ceccb0237dcc6544b9cc057ca9cbd7cb9acb8040fecb761153cad1201bcab28e00ca3f92b3c9f7080bc9bb2ccdc97b1a82c945605b
  | 7, 12 => 0xec1a5c24eb59dbd0eb50b2f4eb477ce2eaf3ab7deab89a10ea9f905bea5ac554ea4dbb54e8f75c4ae8d9930de8a85c02e84f7ceae824142ae7d97a98e7962871e74ea068e74bdd42e693c195e668c321e603d098e5d3c32de5abbc3ae4fa7372e4e67999e49b19a4e485ba91e44e0aebe42b306ce3e02e5be3d20e2be358905ce31ab5a9e3006fe2e2a5312be21090ece1e899f6e1db0a1ce13de105e1366727e0e9f8b1e08e32fbe062fcdbdfdd4bbcdfc005fcdf6be908df565032df358e02de92ec96de50faa1dde397fcdd5f9754dd455094dc9f5b07dc4734e7dc1db807dbbbd8b2dba99926db57c61adb2135bedaa84752da706628da222d67da05f54e
  | 7, 13 => 0xfce54cf1fc792c06fc67ec09fc5978d2fa6d2ca9fa6b5027fa0eb0fffa0a77dff9edf692f9a47232f992519bf9573119f9337a90f926833ff87f3635f85763bff7c53387f7bb82e7f7ae3510f7a652a3f771dbe4f7481018f6fc0241f51fe72bf4d3bca8f4b52652f48dc47df3ba0ee0f3b2c976f3a93316f3a53ff6f3667e36f2f19ae5f2d47587f264f621f2536c16f23e4f98f2366f09f1ee5b8bf1a46b17f19ff405f11a2739f0ca90eaf0c0c958f08c9a89f008d9a9f007c874efeb3a30efcfb7edef1f004cef189e53ee9f484bee858cb8ee587d50ee5264fbee42a838ee090cfeedc8dd90edb1d2a7ed970bf3ed78abd2ed4a3ecaec8630b2ec833143
  | 7, 14 => 0xffb18372ff3a73d5ff26c921ff237150ff0ad47afedb5971fe8e9fb3fd9c6aa0fd0886c5
  | 8, 0 => 0x2d8fa4172d5db3a82cfa0dc62c54b4db2b6edaf12b61d0852a23fcd82a134ad9299e18fb28e43b1e26c7b764263c19f42603f20d24c6e28524bbdf5924582c8423c8f7f122643afd224177ba21746136211ed87820e98c7920d53b2f20d44a1520c162cc1f8b13d91f233dd11f1de2f31dc4a91f1d6cc1251d29cf891bcad3701b5611741a8e34071a69146e19cec22119532120194af0fa191da05117beeb92179e9253168f19c115ecdf7b14e4c638143b447a13e03d4013d5d67113b0aa6910fb98ac10cf47f70c3965cf0bec28f30b0609310a1fa6d609362f25090539cd08f56b6407a4118e0703f3cf04e2615e039fa6b501701e9d01203cb500274461
  | 8, 1 => 0x51b693ab4fd860234ef8d9b44d654bd94d625a1e4c976bcf4b7de2204b53c2cf4a80849f49f9435048c49ed048812873485d335648262bfc479b573f4747e7a846a7880d462e36a1454ab35b451c491b44121afd431145a442b3a25d41dca50e41bedf3841579f7d4129e34b40bb73743f6bf1183f3c68383ee651823ea9d6383e8e344a3e70b6583de0fba83c82caf53c1a0eb13b6409d33ae77a163acd677c3969f3d6394fb8b4392c4c5d38b598033878e26b379bce513799a41a3758d8c136703f893621d650360b2631352c5bc134f2412834ee810e3380ffa7335439d7333debc0326090e231b117213157935130f8a7682f407caf2e1d54c32de25075
  | 8, 2 => 0x6ece9a516e9f6f316ddf391b6dc9ac696d7021b16ce1db266ca5b7746c9dac1a6c7230226be59fe46ba28d866b6945db69a020e9698745fb68cac9576810f87c679d2e7c66a00faf669636966633c4bb661c891c65a3f96a65a071736589e6d0657e3cb1648b31c763e72fb76256236e61da8d7c619d587e61437d3a5ffebdc45fe8db155f9c88fb5ed814615e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5cd9d4965ccd19515c5f392f5c5e68305c13339a5be9bf4c5b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f515998ce0d58d9d41758afec9557897d1856bc14ea5627727b555817c95497707f544945c9536d36bc52f4ce405259d3f6
  | 8, 3 => 0x9388c7ab926d21cf92251e76913ca0a890f3b9b090bb5efa9016997d8fd5b8278ebfc4d98e51afca8d9f7cfb8cf5db518ca426748ca08ee28bd5dd3d8b313f378a80765f8a59084f8a4cadd08a31c075890870db887fc317873abcfc873a781286b0ee8f85618e778494356b846c584a84554d618379858d8335bccb8245fc6c81fd568a7f4e6f717e3282a17e29b6107e29734e7dbe67387be224367b71e4607b6994847b4f81ea7a4f0517796de2c778684b4e781bbe88781b5a2d7761408c775fe21d7665f6b47656ba3b763fb6b17610422375ae762f7432ac4a73effae773d6544573c806ee712eded371246430709007b3703826c06ffb47d66f08a179
  | 8, 4 => 0xb7304f88b6e81122b6b87180b6ad522db3a73663b36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eaf3dcd76af22ab5cadeac070adb40031ac4113c9aba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaa9167427a90a9eb1a7451c10a69ea38aa6132c8fa4c18116a3d3bf86a34e479da2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9e7fde839e57715f9d7dd3be9d74f3089d5b548d9c702a6a9c5450049b2729919af4a6149ac5a49b9a24df759a1ae87b99563c299953801d980b9786973ed5bb971b78fa96207c3895f617029579d74f93ef512a93b4f316
  | 8, 5 => 0xd303e22ad2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4d170931fd134612bd1300d07d0a58c92cfe6e6c3cfa4cb5dcf7e006ace88a557cdfdc547cb56f0a8cb10881bcaa8a944ca247a61c9dc7472c9a9074bc963e4c0c95ae30ec949d226c93813c2c8056c20c78ef939c74fc98cc749d4ecc6160ec4c577fa23c4c3a943c3a8c66bc397ce49c25b793ec24a4dcbc2054b3fc1d0a481c1c7c6d9c1905420c1162fb5c0b1d38bc01f313fbf344d4bbe91cc00be9151c1bd29a123bcfc50b1bceb6dddbca76cc7bc99bf6dbc61b383bbec2fc5bb73ec4ebaf6b536bac7e909ba7e2584ba6412eab91eec95b91526ddb8a6039ab7f3667ab77b7096b7687b7f
  | 8, 6 => 0xf43ab31cf412b20ef2d80fa1f2301733f0af7675ef56e089eee682d4ee9ef714ee43f5cfee18f3a5ed6113afebd29a6deb6e52dfea5ac554e9b49d18e98d012ee92179cde81538b7e7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e605e7c2e5d309aae5b3348ae548998ee5439b84e4fa4eb6e4ee52bee4c69a9de48b24f7e3db6be9e3006fe2e231d891e1e9a166e1b418c1e02ff8c6dff6d8e6dfdc66f4df7e4a35df632782df4c7c1bdf333469deea97d0ded08536de1a2cf5dd836026dcdb46dbdb9cc1d4da67937eda3bba91d9d02d79d92f797bd909a4cbd8bf007fd8a058a1d7575791d64c5e49d56ac50dd4f48d21d4e71ac7d4289873d35e22d2
  | 8, 7 => 0xff27f417feb4916afea82cddfe9888c1fe27bbcafe1aa226fdf39789fd6648a9fc519ce6fc1715cdfbb7c077fba678c4fb8c9ad2faea3f8cf8213c27f7705476f6ba45b7f65a6128f617cac1f5fca222f5d284e5f5a78aebf589f083f498f3c6
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35aa83b7fa904481bd8cbb457b7be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000fc00fc00fc00fc00ec00ec00ec00ec00fffff0f000000000ffffa0a000000000ffffffff00000000ffffffff00000000fffff0f0fffff0f00000000000000000fffff0f000000000fffff0f000000000fc000000fc000000ec000000ec000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0ffffa0a0ffffa0a0ff000000ff000000ff000000ff000000fcfcfcfcfcfcfcfcececececececececff00ff00ff00ff00ff00ff00ff00ff00fcfc0000fcfc0000ecec0000ecec0000
  | 0, 2 => 0xffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000ffffffff00000000000000000000000003ff03ff03ff03ff13ff13ff13ff13ff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ec00ec00fc00fc00ec00ec00fc00fc0000000000ffffffff00000000ffffffff
  | 0, 3 => 0xf0f0f0f0f0a0f0a0a0a0a0a0a0a0a0a00000ffff0000ffff0000ffff0000ffffff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000ffffffff00000000ffff000000000000
  | 0, 4 => 0xff00ff00ff000000ff00ff00ff00000000000000ffffffffffffffffffffffffffff0000ff000000ff00000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0ffff0000ff000000ff000000ff000000ffff000000000000ffff000000000000ffffffffffff00000000000000000000
  | 0, 5 => 0xff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff0000fffffffffffffffffafafffffafaaaaaaaaaaaaaaaaaffff0000ffff0000ff000000ff000000ffffffff00000000aaaaaaaa00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f0000000000f0fffffffff00000f0fffffffff
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000000ffffff00ffffff00ffffff00ffffff00000f0f00000f0fffffffffffffffffffff0000ffff0000aaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff000000ff000000ff00000000000000ffffffffffff0000aaaaaaaaaaaa0000fffff0f000000000ffff000000000000
  | 0, 7 => 0xf0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fff00ff0000ff00ffff00ff0000ff00fffffff0f0ffff00000000000000000000ffff0000ffff0000ffaa0000ffaa0000ffffff00ffffff00aaaaaa00aaaaaa00ffffffffff00ff00ffffffffff00ff00ececfcfcececfcfcececfcfcececfcfcccccffffccccffffccccffffccccffff
  | 0, 8 => 0xf0f0f0f0f0f0f0f00000000000000000fffff0f0fffff0f0aaaaa0a0aaaaa0a0f0f00000f0f00000f0f00000f0f00000ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00ffffffffffffffffaaaaaaaaaaaaaaaaf0f0f0f0f0000000f0f0f0f0f0000000f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0
  | 0, 9 => 0xf0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0ffff0000ffff00000000ffff0000fffff000f000f000f000f000f000f000f000ffff000000000000aaaa000000000000ffffffffff000000ff000000ff000000ff00ffffff00ffffff00ffffff00ffffffffffff00000000ffffaaaa00000000ffff0000ffff0000f0f00000f0f00000
  | 0, 10 => 0xffffffffff0000000000000000000000ffff0000ff000000ffff0000ff000000f0f0f0f0f000f000f0f0f0f0f000f00000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fafaf0000afaf0000afaf0000afaf0000ffffffff00000000ffaaffaa00000000ffff0000ffff0000ffff0000aaaa0000
  | 0, 11 => 0x303030303030303131313131313131300000000ffffffffffffffff00000000ececececfcfcfcfcececececfcfcfcfcf00ff00ff00ff00ff00ff00ff00ff00fffffffffff00ff00ff00ff00ff00ff00ffff0000cccc0000cccc0000cccc00000000ffff00ffffff00ffffff00ffffffffff0000ffff0000ff00000000000000
  | 0, 12 => 0xff000000ff000000ff000000ff0000f0f0f0f0f000f000f000f000f000f000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ff00ff00ff00ff00ff00ff00aa00aa00ffffffffffffffffffffffff00000000ff00f000ff00f000ff00f000ff00f000ffffffffcccccccccccccccccccccccc
  | 0, 13 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa00000000ffffffff00ff00fffffffffff0f0f0f0f0f00000f0f0f0f0f0f00000f0fff0f0f0fff0f0f0fff0f0f0fff0f00000ffffffff00000000ffffffff0000ffffffff00000000ff00000000000000ff000000ff0000000000000000000000ccffccffccffccffccffccffccffccff
  | 0, 14 => 0xffff0000aaaa0000aaaa0000aaaa0000fffffff000000000fffffff000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0faaff0000aaff0000aaff0000aaff0000ffff00000000ffffffff00000000ffffecfcecfcecfcecfcecfcecfcecfcecfcf0000000f0000000f0000000f0000000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 0, 15 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaccff0000ccff0000ccff0000ccff000000ff00ff00ff00ff00ff00ffffffffffffffffff00000000eeeeeeee00000000ff00000000000000ff00000000000000ff00f000ff00f000ff00a000ff00a000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000
  | 1, 0 => 0xffff0000ff000000ffff000000000000fffff0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffff0000ffffffffffffffffffff00ff00ffffffffff00ff00ffffffffffff00ff00ff00ff00ff00000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f0ee00ee00ee00ee00ee00ee00ee00ee000000000000ff00ffffffffffffffffff
  | 1, 1 => 0xf0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f00000ffff0000ffff0000ffffffffffff0000ffffffffffff0000fffffffffffffe00fe00fe00fe00ee00ee00ee00ee00fcfcfcfcfcfcfcfccccccccccccccccc000000000000ffffffffffffffffffffffffffffffff0000ffffffffffff0000ff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 2 => 0xffffffffffffffffff00ff00ff00ff00ffffffff0000000000000000ffffffffff00ff00ff000000ff00ff0000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffffff0f0fffff0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000f0f0f0f0f0f0f0f0f000f000f000f00000ffff0000ffff0000ffff0000ffff00
  | 1, 3 => 0xff00ff00ff00ffffffffffffffffff0000ffff0000ffff5555ffff5555ffffffffffffffaaffaaaaaaaaaaaaaaaaaa00ff00ffff00ff0000ff00ffff00ff00ffffffffff00ff00ff00ff0000000000ff0000ffff0000ffff0000ffff0000fff0f0f0f0f0f0f0f0f0000000f0000000ffffffffff00ff00aaaaaaaaaa00aa00
  | 1, 4 => 0xfffffffffffffffff0f0f0f0f0f0f0f0afafafafafafafafafafafafafafafafff00ff00aa00aa00aa00aa00aa00aa00ffff00ffffff00ffffff00ffffff00ffaaaaffff00000000aaaaffff00000000fffffff0fffffff00000000000000000ffffff00ffffff00ffffff00ffffff000000ffff0000ffffffff0000ffff0000
  | 1, 5 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffff0000ffff0000ffffffffffffffffccccffccccccffccccccffccccccffccaaffaaffaaffaaffaaffaaffaaffaaffffffffff00000000ffffffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffff00000000000000005555555555555555afaaafaaafaaafaaafaaafaaafaaafaa
  | 1, 6 => 0xff00ff0000000000aa00aa0000000000ff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ccffccccccffccccccffccccccffccccaaffaaff00000000aaffaaff00000000aaaaaaaaffaaffaaaaaaaaaaffaaffaafffafffafffafffaaaaaaaaaaaaaaaaa
  | 1, 7 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f00f0f00000f0f00000f0f00000f0f0000ffffffffffffffff000000000000ffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaaffffff0000000000ffffff0000000000
  | 1, 8 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaff00ffffff00ffffff00ff00ff00ff0000ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fff0fff0fff0fff0aaa0aaa0aaa0aaa0
  | 1, 9 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaaeeffeeffeeffeeffeeffeeffeeffeeff00ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000fffff0f0ffff0000fffff0f0ffff0000aa00ff00aa00ff00aa00ff00aa00ff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f
  | 1, 10 => 0xf0f00000f0f00000f0f00000f0f003030303030303033333333333333333fefefefefefefefeeeeeeeeeeeeeeeeefff0fff0fff0fff0fff0fff0fff0fff0ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffffff0000ffff00ffffff0000ffff00fffffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 11 => 0xccffffffccffffffccffffffccffffff0000ffff0000ff000000ffff0000ff00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaffffffaaffffffaaffffffaaffffffafafaaaaafafaaaaafafaaaaafafaaaaeeeeffffeeeeffffeeeeffffeeeefffff0f0fffff0f0fffff0f0fffff0f0ffff
  | 1, 12 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaa000000000000000000ff00ff00ff00ffaf00af00af00af00af00af00af00af0000ff00ff00ffffff00ff00ff00ffffffffff0000ffffffffffff0000ffffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000
  | 1, 13 => 0x5555000055555555555555555555ccccccccccccccccccccffffccccffff00550055005500555555555555555555fff0f0f0fff0f0f0fff0f0f0fff0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaaaaaffffffffffffaaaaffffffffffff0000ffff0000ffff0000000000000000fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 14 => 0xffccffccccccccccccccccccccccccccff000000ff00ff00ff000000ff00ff00fffff0f0fffff0f0ffff0000ffff000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffff000000ff000000aa000000aa0000000f0f0f0f0f0f00000f0f0f0f0f0f000000ff00f000ff00f000ff00f000ff00f0
  | 1, 15 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcf00000000ffff000000000000ffff0000ffffffffffffffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 0 => 0xff00ff00ff00f000ff00ff00ff00f0000000000000ff00ff00ff00ff00ff00ffccccffffccccffffccccccccccccccccf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ccffccffccffccffcccccccccccccccc0000000055555555555555555555555500000000ffffffff55555555ffffffff00000000ff00ff00ff00ff00ff00ff00
  | 2, 1 => 0xccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafccccffffccccccccccccffffccccccccfcfc0000fcfc0000cccc0000cccc0000ffff0000ffff0000ffff0000f0f00000
  | 2, 2 => 0xffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00f000f0f0f000f0f0f000f0f0f000f0f0afafafafaaaaaaaaafafafafaaaaaaaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaff00ff00cc00cc00cc00cc00cc00cc00ffaaffaa00000000aaaaaaaa00000000
  | 2, 3 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffffffffffffffffffaaaaaaaafffffffffffff000fffff000fffff000fffff000
  | 2, 4 => 0xafafafaf00000000afafafaf00000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffffffffffffff0000000000ff00ffffff00f0ffff00f0ffff00f0ffff00f0ffffffffff000000ffffffffff000000ccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0
  | 2, 5 => 0xffaa0000ffaa0000aaaa0000aaaa0000aaffaaffffffffffaaffaaffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffffffff00ff00ff00ff00ff00ff00ffccccccccfcfcfcfcccccccccfcfcfcfcffffffffffffffffff00ff0000000000ff00f000ff00f000ff000000ff000000
  | 2, 6 => 0xf0f0f0f000000000f0f0f0fff00ffffff00ff00ff00ffffff00ff000f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000
  | 2, 7 => 0xffffffffff00ff00ffffffff0000000000000000000000005555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0ff000000ff000000ff00ff00ff00ff00ffffffffffffffffaaaaffffaaaaffffcc00ff00cc00ff00cc00ff00cc00ff00f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff
  | 2, 8 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0fffffffff0f0f0f0ffffffffa0a0a0a0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaaa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fff0fff0fff0fff0ffa0ffa0ffa0ffa0fffffffffff0fff00000000000000000
  | 2, 9 => 0xffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffffff00ffffff00ff00ff00ff00ff00ffffffffeeeeeeeeeeeeeeeeeeeeeeeeaaaafafaaaaafafaaaaafafaaaaafafaaaaa0000ffff0000aaaa0000ffff0000ffffffff00000000fffff0f000000000
  | 2, 10 => 0xff00ff00ff00ff00ff00f000ff00f000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ff
  | 2, 11 => 0xff00ff00ff00ff00ff00ff00ffffffffaa00aa00ff00ff00aa00aa00ff00ff00ffffff00ffffff000000000000000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0aff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff
  | 2, 12 => 0xffffffffffffffff00000f0f00000f0ff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaa000f000f000f000f000f000f000f000f
  | 2, 13 => 0xffffff00ffffff00ffff0000ffff0000ffffffffffffff00000000000000000000ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccfffffffffffffffffffffafafafafafafafafc00fc00fc00fc00cc00cc00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f
  | 2, 14 => 0xffff0000ffff00ffffff00fffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffffff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0f
  | 2, 15 => 0xff00ff00ff00ff00ff00ff00000000fffffffffcfcfcfcccccccccccccccccfffffff0fffffff0fffffff0fffffff00000000033333333333333333333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00aa00ff00aa00aa00aa00aa00aa000000000000ff00ff0000000000ff00ff
  | 3, 0 => 0xcccfcccfcccfcccfcccfcccfcccfcccfffff0000000000000000000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ff00f000ff000000ff00f000ff0000000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000
  | 3, 1 => 0xff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff000000000000000000fffff0f0fffff0f0000000000000000055005500550055000000000000000000ffffffffffff000000ff00ff00ff00ff55ff55ff55ff55ffffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00
  | 3, 2 => 0xffffffffffffffff0000ffff0000ffffffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff00000000fffff0f000000000fffff0f0aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00
  | 3, 3 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00fff0fff0f0f0f0f0fff0fff0f0f0f0f00f0f0f0f000000000f0f0f0f00000000
  | 3, 4 => 0xfffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000fff00000fff00000fff00000fff00000fffffffffffffffff0f00000f0f00000fff0fff000000000fff0fff0000000000f0f0f0f0f0f0f0f0000000000000000ffffffff00000000f0f0f0f000000000
  | 3, 5 => 0xfffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000fff0fff0fff0fff00000000000000000
  | 3, 6 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ff00ff00000000000000000000000000fffffffffffffffff000f000f000f000fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x500800c080101980802003
  | 4, 0, 0 => 0x1024100040201c0c034020340200402030020040282c140040202c140340101c0c00402824100040102c1400402024100340281c0c004
  | 5, 0, 0 => 0x100e120080140004090183c005000100e090500d400130201c0c0e50001c3a0f07071400070d83c1c1550001c340f07065400180483c1c17500058120f070554000403838280050004c080709019400070904420005000080e0905001400040681c0c00500014160f07001400040601c0c005
  | 5, 0, 1 => 0x101a0b05001400040602c140050001c0c0e08001408070303800156000100e010700140004030383c00500084120f1188140007090182000500010440f07001400020583c1c00500084120f07081400050382414005000101a090400140807090180015600010180904001400070e83c3e1c5
  | 5, 0, 2 => 0x250903c48155000100e120a001400040583c1c035
  | 6, 0, 0 => 0x1044120789000c000102c240f12001800090903c482e0bb0000004038181c005000101612078b406c0010824240f1208180004160481e240e300026040483c1c1e6000841612078ac00c00020a8520f1205d8000404848141e00300016120789050006000583612078902ac001089c240f12081800260b024240f123000260403824140e6
  | 6, 0, 1 => 0xe80e1d0783800c000202424390f0018000403824700e003000080c0583c1c00600060240f120bc2ec000386c6e0f12055800040903c483601b0006a04058481e2460002c240f1a04000c000202c1e241980d80016190481e240ab00042090903c62006000c01212078902ec000383c1c2f08001800160903c482f0ab0100e090902800157
  | 6, 0, 2 => 0x108612078d000c000981c120f0704180007048481410003000080b0903c840360008416410789000c000201c121204001800260386c240f12300008070483c1c1c6000101a0b0783800c000201c1e4017801800070483c7e100030000e3e0903c48006000102c090783800c000202c240f120f5800041e0241e0e003000080b0903c76006
  | 6, 0, 3 => 0x1044120789038c000201c24062100180004048481e24273000040b2683c480060002c240f1204006c000201c360f0700180004058481e4c003000420b0903c482060008496120789000c00021281e0e0f00180049048481e34003000080b2403c484760001016120791800c000102c8a0f1200180004038241e1f0e3000083c0903c88006
  | 6, 0, 4 => 0x1016122d09000c00020481e242c801800092c0481e240ab000084b0903c48176000080e090783800c000201c121203001800070e8481e242bb0100e090503800157001583a550789000c000201ca81207891800070494c1e24003000080b07948660060001ca2090783800c0002024140e0f00180050048481e2b0030000e090793c20006
  | 6, 0, 5 => 0x60120f120cc2ec0003824140e0800180004058a41e240bb0002c090789066156000100e630783800c000201c12080700180062038241e0e0ab00008073083c1c00600084240f120bc40c000b0242460120558000403824245f003000bc07048481e2460001c12122e84000c000201cb80f1200180007288481e440030002c5b0903c48156
  | 6, 0, 6 => 0x4c08220903c48c0009808161207891800070c0241e0e003000086c078906c00600008c2450789000c000b024240f21055800090903c486b0030000e6a0903c486960001c340f120cc32c000201c126807001800040383c1c6700300008223303c48006000581212079942ac0002190120f0705d80009078383c10003000080b0903c48036
  | 6, 0, 7 => 0x1c360f120cc2ac00098100e0b0783980004039281e0e0030000e1a0903cde196000100e0b0902800c0003868240f2106580062110481e240ab00042273683c480060001c3612300902ac00038481e24370658000403818840e00300030090903c841760001cd4120789032c000201c160f1f80180021049b41e241030003412078903c196
  | 6, 0, 8 => 0x10240f3a0d800c0039824240f120018000403848140600300008072d83c1c006000581212078ac00c000c0a8240f1205d800070d8481e650ab0000807091c85e0060001016450789006c0010824240f120f58001b0903c481e0ab000080b078d01c0060001c3a550789038c000102ce20f1200180021048481e70103000600b0903c48006
  | 6, 0, 9 => 0x1c12123e18000c000201c120e2f801800073d8481e242bb0003a12078903c1c60001018070482800c000201cf40f0700180079059e01e24003000080b0903cee00600010164d0789006c0002084160f0700180076058481e240030000e1d07890661c6000100e093003800c000201c120607001800070d8481e420ab00008093a83c48006
  | 6, 0, 10 => 0x4c080b0903c68c000201c120f0700d800130201c1e0e17b0000807090285e0060020816780789000c000386c240f158018000403849026800300100070e8481e246000601212079fc2ec000c024240f1a00180004091f84836003000080b0903ca4006000100e0f1f8bc00c00038481e243e855800070e8481e420e3000080d0382414006
  | 6, 0, 11 => 0x100e2a0783800c00098100e09078fd800020903c4836003000ac1a0903c480060021c1212078902ac00020881e2419801800020583c4833003000080b4303c480060021430090903c48c00108241e2419881800070903c48840e30000e830903c4815600084121207890aec0002088246012001800040583c1c000bb000420b3683c48006
  | 6, 0, 12 => 0x6858120789032c000c024520f1205d80021048481e421030000807058281c006000100e0f070d800c000c024240f1205d80002049141e2401b000260403824240a600024240f122382ac00048481e24468818000403849188b0030011421048481e2460001044120799400c0044884120f0700180016048481e240ab00008070903c48886
  | 6, 0, 13 => 0x201c160f070002ae0003824340f07001800070d2441e240cb000080b3603c480060000816120789006c00020481e2448001800000201c24060028000a070483c1c0060001c34120789032c00049a8240f1205d800040583c1c1e003000080907a3c3c0060001044120790800c000201cd00e1780180002058481e4200300008091c0383c006
  | 6, 0, 14 => 0x1583a120789038c0003824240f1225980004059c41e2401b00008070483c1c2060001c34120791000c00110481e240800180021058481e242bb0000e1b0903c481560001cc612078ac00c0003a54240f1205580004280241e0e00300008070483c48946000101693078908ec00021848a0f1200d800040484924380030000807050181c006
  | 6, 0, 15 => 0x1c3a120789038c0002024580f07001800070903c489c0030000e9b0903c481560001058910789032c0002268240f120018000405a641e240bb0000e320903c4815600010ac090783800c000201c4e0f0700180004150481e340030000e1d0903d30006000100e970783832c000202c240f3a001800070583c1c100030002c0b0903c48156
  | 6, 1, 0 => 0x1058120791000c000201c120f11881800040390c1e0e00300008a0048481e246000581237078902ac004f81c34120789180004078385e1e003000166a0903c4817600010240f1a0d800c000202c1e3419801800070d0481e240e30000807050385e0060006844120789000c000202c240f4f001800070e8481e9d0e3000300b0903c48176
  | 6, 1, 1 => 0x92070483c1c0060001016120789144c00020241e3f0f001800045082c1e0e003000080b091f848006
  | 7, 0, 0 => 0x100e090903d50007000100ea7078905e477000100e27078906600700010121207a983c007000100e090794866007000100e6c07890ce007000100e090903d4a0070001c240f120d820007000100e970789066197000101212078903c2070001c160f120cc2000700011481207890ce007000100e5b0903c480070001c121d0903c56007001882c090903c48157000100e090903d46007
  | 7, 0, 1 => 0x2c240f12078200070004c0807048dc1e247000101612079fc00177000100e0b0903d5800700010122c0789066007002ac0e090903c48007002280807048481e2470001c2468120bc200070004c0807048481eaa7000100e090903c5a007000100e09051081c0070022408070483c1c0070002424381207820007000100e123f0905e00700010ac090789066007000100e0907aa466007
  | 7, 0, 2 => 0x100e09092d448007000100e090903d68007000100e1259890ce00700010121207aa43c00700010120f210383c007000100e090903d64007000104e12078903c0070001c121207ac420007000101a0b3883c480070000042090903c48206000100e090903d60007000100e090903d5e007000112e12078903c19700010c80b0903c48177002b8080b0903c48007000101212568903c007
  | 7, 0, 3 => 0x1c16120790820007001880e091b83c48157000100e0907aec66007000100e090903d74007000100e090916848007000100e0b091a048007000101e24198bc3c007000100eb90903c8800700011700b0903c480070004c084a0903c481e7000100e090903d6e007000100e5b0903c48197000100e090903c842070000008220903c48006000100eb60903c4800700000040b0903c48006
  | 7, 0, 4 => 0x10121207b0c3c0070004c08070d8481e247000100ec20789182007000101229078903c00700010ac090903c840070001c1212079fc20007000100e090903d80007000100e270903c840070001c300b0903c48007000100e970903cde1970001c121207afc20007000100e970903c84197000100e0b4c83c48007000101612078917c007000100e090903c48bd7002f008070483c1c007
  | 7, 0, 5 => 0x11420b078906600700214080b0903c480070001192090903c48177000100ec80903c48007000100e0b0903d8e007000101612078902a17700010f20b0903c4800700024240f5507820007000100e0f210cc5e007000118c12078903c00700010121207aec3c0070000008070583c1c006000100e12078918a007000100e09078918800700010122c0903c84007000101291078903c007
  | 7, 0, 6 => 0x10240f210bc3c007000100e091483c8400700011a2090903c4800700098c407048481e247000100e4a090e048007003401278078903c007000100e1207b3c5e007000100e12671a05e007000100e12078919a007000100e090903c48cc7000114212078906c0070004c08070483c1c0070001c166a0903c480070032c42090903c48007000100e090903d94007000080e12078905e007
  | 7, 0, 7 => 0x100e090936470007000100e6d078905e0070001012d807891ae0070001c121207a9820007000100e0b0903c48577000100e090903c48037000100e0909091ac0070022442090903c482070001c12120789020207000100e0909355160070004c08076a1341e2470034c0e090903c48007000100e094883c8400700010121207891a4007001880e1b0903c48157000100e091483c48177
  | 7, 0, 8 => 0x1c4e120789020007000100e0b2a83c4800700011420b0903c84007000100e0b07a986600700010121207891bc0070001d2e120789020197000100e0b0903c68007000e80e1d2a83c480070001012580903c4800700374080704b701e247000100e1207b6c6c0070008416123c03c48007003400e093c03c84007000100e0907b6866007000100e430903c840070004c080907890661e7
  | 7, 0, 9 => 0x100e1207891c800700011c60b0903c480070001c1e24198bc2000700011040b0903c48007000100e0907891c40070002458120789020007000101612078900003700011c2090903c48007000100e0907910660070001012e00903c48177001880e12078905e15700158121207890200070001c121207aa4200070022442270903c480070001c120f2103820007000100e126f8906c007
  | 7, 0, 10 => 0x481e2417878200070001c12290789020007000100e5b0903c481c7000100e1207891cc197000101212079103c007000100e0b0918048007000100e2a1483c4800700010b6220903c48007000100e092a83c481c70004c0407048481e247000100e090903dca007000100e4a0903d540070001016930903c48007000100e2a0903c48007001240e090903c840070004c08070483c84337
  | 7, 0, 11 => 0x100eec3883c48007000080e610903c48007000100e090903dd6007000100e12078906c007000100e090903dd40070001c1212078905c0070001c129107890200070001016120789000e970018808070483c1c007000e80e1d0789066007000100e090903dd0007000100e090903dce00700010c812078905e1770004c08090903c841e7000100e091c09066007000101212458903c007
  | 7, 0, 12 => 0x100e0b0903cca007000100e090903dde00700024342c0903c48007000100e0907890661c7000101a0b0789066007000101212078383c007000100e090922c840070001c240f210bc20007000100e09093b848007000101612078903c0070001c60090903c48007000100e090903dda007000e83a12078903c0070004c0807049b41e2470001d2e1a0903c48197000102c090789066007
  | 7, 0, 13 => 0x11ea0b0903c48007000100e09090e084007000000807078385e006000100e092283c480370001c121207891e8007000101a092283c84007000100ef30903c48007000100e09078d01c007000100e090903de40070004c0807308481e2470001c3012078905e007000100e0907891e20070028416120789020007000100e090903d62007000101a12078906c007000100e1207891e0007
  | 7, 0, 14 => 0x1c121a4883c480070038c121207891f4007000100e0907aa866007000100e0b0903cde0070001078090903c84007000100e090903df200700000080b0903c680060201c12120783800158000100e090903df00070004c0e090789066107000e80e1d0903c84007000100e1207b1c5e007000100e09093dc480070001dec120789020007000101212078903c1c70001c121a0903c48007
  | 7, 0, 15 => 0x100e12818905e007000100e090903e04007000100e0b0903c48037000100e090903c841c7000100e090903e02007000101a0b0903c84007000100f000903c48007003fc121207891fc007000100e09093f4480070004c1212078903c10700011f8090903c4800700010ac970903c480070004c0807048481eac7000101a092283c48037000100e09093ec48007000102c090903c84007
  | 7, 1, 0 => 0x1210090903c48007000100f070903c48007000100e12078920c0070001cf2093c03c48007000100e090903cee0070000008070483c7e006000100e092683c480370001c121a0903c48197000100e270903c48207000101237078903c007000100e210483c1c0070004c08070903c4867700010940f120cc3c007000101212828903c007001d80e090903c48007000100e098203c84007
  | 7, 1, 1 => 0x100e1b0789066007000100e090903db60070004c0e18048481e24700011c00b0903c48177000100e55078905e007000100e0f530cc5e007000101a0b0903c48037000100e12078d05e0070004c0e090903c841070001c12124589020007000100e090942848007002000807048481e247000100e0b0903c560070004c080704848d02470001c12120791020007000100e090942448007
  | 7, 1, 2 => 0x10240f120d8ce007000100e090903e200070001c12121c09020007000002604038241e0e6000100e090937c48007000101212878903c007000100e0907c38660070000008070484814006004340e090903c481570003412450789020007000100e091b83c84007000100e090943048007000100e090903e16007000112e2c0903c48197000100e090903c48207000e80e120789108007
  | 7, 1, 3 => 0x100e1207ac85e0070001c161207aec20007000100e1207ab0ce0070001c121b0903c4815700010ac090903c48007000100e270903c480070005812120789020007000109412079083c007000100e090903ca4007000100e12300905e0070001c12120783820007000100e090903c6200700224420b0903c48007000103612078903c007000100e09092b4480070004c0807048481ec77
  | 7, 1, 4 => 0x100e090903d3a007000100e1b0903c8400700010122c4883c48007000100e090903e24007002080e093c03c480070001016121c0903c007000100e0909444480070001c121207890201c70003416120789020007000100e09091a158007000100e5b3303c480070001012a7078903c4770004c0807250481e247000100e970483c1c00700010122c0903c48007000100e974883c48197
  | 7, 1, 5 => 0x100e095383c84477000100e09078380017700000080b0903c480360004c08070483d4c337000100e09078ac1c0070001c42093683c48007000101612078902e477000100e090903d86007000100e0b0903de40070004c0807048481e347000100e12079945e007000109514078903c0070019030090903c48177000100e0907c4c66007000100e1234090ce00700011a84d078903c007
  | 7, 1, 6 => 0x80e090789066007000100e094303c48007000100e970903c880070001c121207892341570001c121207c642000700012300b0903c48007000122e090903c480070001c12370789020007000100e0909458480070004c08072d8481e2470001c340b0903c48007000109412078922a007000100e0b2083c480070001c121207aa820007000100ec60903c480070004c0807049541e247
  | 7, 1, 7 => 0x4c0821058481e24700010120f210cc3c007002b82604058481e247000100e090903e3e0070001012121c2a83c00700128240f12078200070004c080704848c0247000100e09078923c007000100e0b0903cfe007000100e12079bc5e007000101212078923a0070001d92090903c48157000100e090903e38007000100e090946c48007000100ed42683c840070001c121d0903c481c7
  | 7, 1, 8 => 0x1c3a12078902a1970001c3612078902000700010ac1d0903c48007000100e090903c492570001ca2090903c84007000124812078905e007000100e12078905e0370048c0e1d0903c48007000100ef60903c48007000100e1207890fa007001880e5b0903c48157000081212078903c00700010161207aa83c007000100e12910905e0070001012450789242007000124012078903c007
  | 7, 1, 9 => 0x1c13290903c48157000100e0b0903c48207000100e61078906600700058121207890001570004c0807048481e657000080e090903c84007000100e0b0903db6007000100e4b0903c48007000100e090903db4007000100f280903c48007000100e0907c9c660070034008070483c1c007000100e12078ac5e0070001042090903c68007000100e099303c48007001880e090918048157
  | 7, 1, 10 => 0x100e090903e5c0070006012120789000177002b8092d048481e247000100e09078382000700012580b0903c48007000102c090903c48157000100e120789256007000100e0b0937c48007000100e970903c481c7000100e0b0903d4c007001880e0907890661570001c12129509020007000100e09078383c0070001c12a7078902047700010126d078903c0070001016120789242007
  | 7, 1, 11 => 0x1880e090903cca157000100e830903c4800700010ac0b0903c48007000100e0b0903d520070004c0807048481e6f7000100e0b079081c007002244212078905e007001881212078903c157000100e093603c480070208416120789000178000080e090903c48037000e8ac1d0903c48007000100e090903e5e0070001da84d0789020007002f00e090903c5600700010c212078903c007
  | 7, 1, 12 => 0x110e090903c480070001c240f5d8bc20007000100e090903e66007000100e099903c4800700010c8090789066177000100e090903e620070001016122403c48007000241e24198782000700010580b0903c48007000100e093683c84007000100e1207b9c5e007000841212078902a1770027c08074b8481e247000100e0907ab0660070001030090903c48177004c042090903c48007
  | 7, 1, 13 => 0x100e0934090660070004c080b0903c48177000100e1a0903c48197001880e090903c84157000100e098203d52007000100e09078926a00700010121207ab03c007000100e610903c8400700010ac090903c481c7000102438120bc3c007000100e09092cc48007000100e0f120ccce007000100e094983c484770001c34120789000197000100e1207bac5e0070001268090903c48007
  | 7, 1, 14 => 0x1270090903c480070001012220903c4800700008120b0903c4800700010240f1219c3c0070001c1278078926e007000100e0b0903d760070001c120f210cc20007000100e0b4883c480070004c0807048481e2b7000100e630903c84007000100e090903d30007000e80e1a0903c48007000100e090e83c1c007000126c12078903c007000100e0b1483c48007000102c090903c48007
  | 7, 1, 15 => 0x100e090903e7a007003400e0b3c03c4800700024240f2107820007000100f3c0903c4800700010121207cec3c0070001c3412078905e0070001012129d0903c007000101212340903c00700010c8070483c1c007000100e090903d3a1c7000100e090903c481c7000101a0b0903c48007000101212078911c007000100e610903c480370001c30090789066007000100e099c83c48007
  | 7, 2, 0 => 0x100e1207d085e0070004c08070903d582f70001c36120789000157000100e1207908ce0070004d1221048481e247000100e12079fc5e007000100f410483c1c007000100e090903c49407004fc0e090903c48157000100e090903e7c007000601212078903c007000100e095383c1c007000100e1207be45e0070004c0807150481e24700010c8090903c84177000000807048281c006
  | 7, 2, 1 => 0x100e4a078906600700010240f550bc3c007000100e090941448007000100e1d0903c88007000100e090903ce8007000100e090783952007000100e09091a08400700010121207b1c3c0070001c2c090903c481570022442093683c480070001c121207892880070001c126d0789020007000100e090583c1c007000000809078383c00600010121207d0c3c007000100ed40483c1c007
  | 7, 2, 2 => 0x10161207891fc0070004c0807091a0482f70001c30090903c481770001c121207d24200070004c0809090e0481e70001cc2120789020007005200e090903c480070001c30090903c8400700010121207d1c3c007000100e090903e320070051808070483c1c0070004c08070903c483670004c08070583c48337000100e1b0903c481570004c0e090903d761070001c121207d1420007
  | 7, 2, 3 => 0x100e1207a985e007000100e12860905e00700010c82a0903c48177000100e12078905e2070001058120789000197000100e09078d066007001880e090903c560070001260090903c48177000100e950903c4800700012980b0903c48007000100e090952cc0007000100e5b09180480070004c080b0903c481e700010121207d283c007000100e090903d3c007000100e090783800157
  | 7, 2, 4 => 0x100e0907aa066007000100e4a0903c8400700010120f530cc3c00700010161207892a00070001c1212078929f4e70019012120789020177000101212078d03c007000e8082c0903c48007000100e1b0903c480070004c0e090d0481e2470001c3a1207890001c70001c121207ab020007000100e0b0903c8800700010121207d343c00700011960b0903c48007000100e5b0789066007
  | 7, 2, 5 => 0x100e0b0903e620070004c0807048481e7f700010ac12078905e007000100e1207aa45e0070001c240f1219c20007000100e0f210385e00700010b612078903c007000100e093009066007000100e1d0903c481c700010161207890ce0070001c121207d442000700010121207a8c3c007000100e090903e1c0070004c0807058481e427000101255078903c007000100e0b0922c48007
  | 7, 2, 6 => 0x201c1212078d0001580004c08090903d541e7000100e12342b05e007000100e0b090e048007000100e09a983c84007000100e09a903c840070001c121234090200070001016120790868007000100e1207b9cce007000104212078906c007000105812078905e007000101a0b2283c48007000100e09091f8480070001016d80903c4800700010420b0789066007000100e5b0903cca007
  | 7, 2, 7 => 0x100f590903c48007000100e29078905e007000100e5b0903c84007000100e4a8a03c48007005600e090903c48007000100f570903c48007000102c0b0903c48007000100e090903c48a27000100e0909180ca007000100e092a83c84007000100e0b0903c1c007000100e1207892ad557000101212300903c00700012a8070483c1c0070001142070483c1c0070001c302a0903c48007
  | 7, 2, 8 => 0x100e0b0903c481c700010161207890015d7000100e0907994660070001c121207890500070001c121207b1c20007000100e09079087e007000100e1207aec5e007000100e090783800197000100e91078905e007000e80e1d0903c481c7005700807ad8481e247000100e090790ab4007000000e090783820006000100e320903c48007000002c090903c4815600010160f120cd7c007
  | 7, 2, 9 => 0x104412078900015700010940b0903c48007003400e78078905e007000100f5f0903c480070001c121207d7820007000100e093683c4820700010420b0903c84007000e808070483c1c0070004c0807048481ea670000030090903c481760001c42090903c56007000101612078911a007000100e090918084007000101a0b2683c480070048c0e7b0903c48007000100e090903e26007
  | 7, 2, 10 => 0x100e090903ec6007000100e090903ec4007000100e0b0903d54007000100e090902884007000100e09079bc660070001c121207d8420007000100e090903c5a0370004c0e0b0903c48107000100e09079101c007000100e09090e1540070001c94120789020007004fc0e1d0903c4800700010c8090903cfe177000100e4d07892c0007000101212079943c00700010c8090903c68007
  | 7, 2, 11 => 0x102c091b83c48007000100e090903eca007000100e090903d9e007000100e0909338d00070004c0809160481e247000100e273683c4800700010121207b283c007000100e0b1b83c48007000000e1a0903c48196000100e09078385e0070004c0856048481e2470001054120789000177000080e090903c480070004c08070483c840e70001ec8090903c480070004c0807138481e247
  | 7, 2, 12 => 0x10160f120cc00177000100e09b483c48007005a00e090903c480070008412120789000207000100e090903c496770001c12550789020007000100e090903ce0207000d40807048481e2470001c120f530cc200070001c1212078d020007000100e0907890660370001094121c0903c007000101212079bc3c00700010120b0903c68007000100e09b303c840070004c080707890662f7
  | 7, 2, 13 => 0x1012126c8e03c007000100e090903c483d7000100e090903e8a0070004c080704a441e2470001042090903c4820700011ea090903c48177000101212078903c037000100e09b583c1c007000100e09095a848007000100e09078ac660070004c0812078905e1e70004c0807048a41e247000100e090903c760070001cb612078902000700010240f120d8001770001018070483c1c007
  | 7, 2, 14 => 0x102c1b0903c480070008416120789020007000100e12079105e007000100e090903e92007000101212078ac3c007000100e610903c48007000101314078903c007000100e090903c496e7000100ee00903c486970001c12123009020007002140864048481e247000100e090903e4e00700010040b0903c48007000100e1207892da007000100e09095b0480070004c0807048481ebb7
  | 7, 2, 15 => 0x4c08a1058481e247000100e0907892e0477000100e090903c8403700224420907890660070004c08070903c842f70001042270903c48007000100e12458905e007000100e6c078905e007000000e1b0903c4815600012de0b0903c480070004da007049e01e247000101a070483c1c007000100f290903c48197000100e0907b94660070048c42090903c48007000100e2a0789066007
  | 7, 3, 0 => 0x100e0f120cc6c007000100e090903ee8007000100e121c0905e0070001c120f5d8cc20007000100e09b983c48007000101a45078905e00700010941207aa83c0070001016120790800177000105412078903c0070001cb61d0903c48007000100f720903c48007000100e090903ce0007000100e1207892e2007000100ee00903c48197000100e0f560cc5e007000100e0b5383c48477
  | 7, 3, 1 => 0x24240f5d87820007000100e1207890ce00700010121207892ee00700012a8090903c68007000102c12078905e007000100e68120cc5e00700010c8091483c48177000100e12078385e007000101238120cc3c0070001c12120799420007000100f360903c4800700010240f560bc3c0070001c137607892ea0070001cb61a0903c48007000100e12598905e0070043442090903c48007
  | 7, 3, 2 => 0x100e090903e76007000100e12078905e1c7000100e09094e848007002241212078911a007000100e1b1b83c4800700010121207892f6177000100e090903ef4007000100e090903ef2007000100e2a0903c84007000102c320903c480070001c3a1207892f000700010240f120d83c007000100e092403c48477000100e090903c8c007000080e092283c4800700010160f120cc3c007
  | 7, 3, 3 => 0x1c30091483c480070004c0807048481e447006040807048481e2470001012120789300007000100eec2683c48007000100e1207892fe0070003404092283c480070001c30090903c480070001c121a0789066007000100e09095f84800700012fa0b0903c480070001c1212079bc200070022442090903c84007000000e1d0903c481c6000100e0909092f8007000102468120bc3c007
  | 7, 3, 4 => 0x1012121c1083c0070001c12120789020037000100e09079fc66007000100f850903c48007000100e220903c48007006100e120789306007000080e0b0903c48007000100f820903c4800700010120b0903c480370004c080704849162470004c0e12078905e107000100e090903c98007000100e12079086c007000100e090903e860070001c42090903c48207000100e0b0790866007
  | 7, 3, 5 => 0x10120f550cc3c007000100e090903f140070004c080d049141e247000100e090962448007000101612079083c007000100f880903c48007000100e37078905e0070002c240f1204000177000100e090961c48007000100e12079d05e0070001c126a0903c48007000100e12341085e0070001016120789001867000243412078903c007000080e092683c48007000100e1207aa85e007
  | 7, 3, 6 => 0x8416120789000157000100e090940c480070004c0816048481e24700010ac092a83c48007000131a07048481e247000100e090903ec20070004c0807048481e0e700034040b0903c48007000101212079fc3c0070001c121207890dc0070004c74070e8481e247000100e090903ebc007000100e090903f180070004c080704848702470001c1212078ac200070062c0807048481e247
  | 7, 3, 7 => 0x4c080d058481e2470065b2a07048481e247000100e090903e9a00700084121207893280070001c541207890200070001c12120789326007000101a612283c480070201c16120790800158000100e090903c485770038c16120789020007000100e1207e485e007000100e090903f220070001c121a0903c8400700013200b0903c48007000100e0b3683c480070001f1e12078931c007
  | 7, 3, 8 => 0x10a0090903c84007000101212850903c007001880e0b0903c48157000100eb90483c1c0070048c420b0903c480070004c08079e0481e2470001c240f560bc20007000101212078932ee97000100e090789066207
  | 8, 0, 0 => 0xe80e090e8481e240040000807048481e24bd802000043201c12290789001000020340e090903c48038000101212078903cfe0040000e090903c482f080020000403824240f1260c010000201c121a0903c48008000000821058481e240038000807058481e240005e000000201c12123009000e00020340e090903c84008000e80e090903c481000400000040396c240f12001c000403824240f1253c010000201c240f120cc5e008
  | 8, 0, 1 => 0x100e09090e0481e004001a0040382c240f120020000d03824240f120400100002025b012078903c008000101a09058481e24004000080704b08240f120020000403824240f1265c0100002024240f1207800478000100e090903c48001040000807108481e2417802000130201c121207890670000201c1212078926e0080001c12123c03c481000400026620201c121207892000890388412120789001000000100e090903cca007
  | 8, 0, 2 => 0x100e090903c4956004000740403a5c240f12002000000201c12120789006e000201c1212078902e4780048c0807048481e240040000807048481e420011e000dd0201c121207890010000004c08070903c482f7000100e0b0903c48100040100e090903c48000a91e4000403826b61207890010000201c12120789330008000100e0b0903c481e00400008074b8481e24000660000403824240f1258001000000100e090903cde007
  | 8, 0, 3 => 0x807150481e240038000807048481eaa0f0020000403ae412120790801000098100e21048481e248000100e090903c480034c0015c130201c1212078920010d0201c12120789001000448101212078903c0080001094090903c481e00400008074b8481e2417802000000201c1212078ac00e00024600e090903c480080004c099503824240f1240000004058481e240005dc000403824240f1205433000448100e090789066008
  | 8, 0, 4 => 0x1c121207890200023c0000004038481e241b001c00130201c12126e03c49000000100e0b0789066007003400807049e01e240040000007048481ebb08001c00130201e5a090903c49000021900e0b0903c48008002240807048481e4200400008070903c482f0005e000000201c240f560bc00e000201c121b0903c48008000011221048481e2400380074042b024240f12002000040387416120789001000cb0100e090903c48008
  | 8, 0, 5 => 0x100e090903c4800aac0002604048481e240f0020080710824240f120002f2000201da8092683c48008000100e090903c499a004000092c03824240f12002000000202c240f1207800e000201da80b0903c48008000000807091a0482f0038000e090903c48107d0020000403e6412120789001000098100e090789066008000000809090e0481e0038000807048481e2490802000040382d4e1207890010000201c121207892e0008
  | 8, 0, 6 => 0x807048481e7f003800080776024240f12002000d00201c240f120bc010000201c139d0903c48008000000807058481e42003800080764824240f12002000040382c240f120002b0000001c121a0903c48007000100e09091201e240040000807048b0240f120020000403824240f1246801000ce0100e090903c48008000100f9b048481e2400400008072b024240f12002000bc0201c12120790801000098100e97048481e248
  | 8, 0, 7 => 0x100e09948481e240040033e0403824240f120020019e0201c121207890010000201c127b0903c48008000100e1d0903c48000cc00008090903c481e6b80200004038481e2417840010000201c16122283c480080000008090903d541e00380246040382c240f120020008903824240f12040010000201c240f120bc3c008005700807048481e24004000260403824240f1205e000130201c121207908010000201c12120789328008
  | 8, 0, 8 => 0x10121207890661e004000080704984240f12002000040382c240f1200033000000100e970903c48197000000e0b0903c481000380008070e8481e24178020006202024240f12078010000201c16122683c48008000100e090903c48000e4000000403824240f53001c000403825c0120789001000000100e090903c48207000100e0b0903c480034c00008a10382c240f12002000620201c120f120cc010001d0100e1d0903c48008
  | 8, 0, 9 => 0x80707890662f00380074040382c240f120020000403d301212078900100000010122c0903c480070004c0807048481e240f40000864038481e24178020009f0201c121207890010000981c12120789020008000100e090903c48fe00400008070903c482fc1802000000215812120789000e00000100e090903d520070000008070483c840e00380000040389c240f12001c0013680100e090903c490000208412120789000178
  | 8, 0, 10 => 0x80704a441e240038000807048481e24a80020003a0201c1212078903900003824240f12040014e8000100e0b0903c482f00400000040903c482f0f001c00000201c12290789000e000201da812078905e008000114807048481e2400400008cb03824240f120020000403824240f210cc010000201d4e12078905e008001880807048481e4200400008070484b400f12002000130201c12120789021000130100e090903c48008
  | 8, 0, 11 => 0x8070903c842f0038002604038243a12078920013f0201c12120789001000003400e093c03c48007000100e12078905e000ac0000807610481e24178020000403824240f210d001000448100e090903c48208000100e090903c48fa004000080d038248a0f120020000403825b01207890010000201c42090789066008000101212078903d1500400008070483c4833006860000403824240f1219c01000000100e090903d76007
  | 8, 0, 12 => 0x100e1207892ac2f004000080d0382c240f120020000403824240f12002bb0000201c167b0903c48008000100e122283c482f00400000130201c120f120cdc0004038254e0f120008f000448100e270903c480080004c086403824240f12400008070483c48335f002000040385812120789001000020841212078903c0080000008a1058481e24003800080705848f00f120020000403e88121207890010000201dd80b0903c48008
  | 8, 0, 13 => 0x807048481e440038000f8f048481e24080020000403b8016120789001000022840e12078905e008000100e090968c1e2400400008074b8241e2419802000130201c120b0903c490000201c94090903c48008000002604048481e240f3800260403b5012120789200004038841212079080100003824240f120cc20008000100e090903c488d0040002604038254e1207892000040681c124d07890010003101c12120789020008
  | 8, 0, 14 => 0x100fa4048481e240040007404038481e2417802000000201c12121c09000e006e84c0807048481e24800000080d049141e24003800260403826b6120789200004038241e24198002f0000201cb6090903c48008000100e4a0903c481e00400008070903c482f0006600000098100e090903c84e00000100e090922c48007000000e12078905e100038000897048481e240f002000130201c1212078902b0000201c244d078905e008
  | 8, 0, 15 => 0x80d058481e240038000807058481e240011e00004038481e2417802ab000025bc0e090903c48008001900e18048481e240040034a0403824240f120020000403824240f125e0010000388412120789020008000104209058481e2400400000040b024240f12001c00000201c12120783800e0002024240f1207800178000100e97048481e42004000080203824240f12002000130201c12122283c49000000e80e1d0903c48007
  | 8, 1, 0 => 0x807048481eaa003800260403824240f120660000403848f00f120bc01000d38100e090903c480080034008070483c4833004000001303824240f12041c000403824240f120029d0003101c121207890001580004c0807048489a0f1240032c130201c121207892001a60201c121207890010000201c12120790800178006100807048481e240040000807048481e421580200013022840e090903c49000000100e090903c481c7
  | 8, 1, 1 => 0x2240807058481e240040000004250481e240f001c00040382c24710789001000025f40e090903c4800800010c8090903c48000bc0000e97048481e2408002000040681c240f120bc010000201c120f120cc200080004c740403824240f124001a004048481e240f0020000403824240f1200351000000100e091b83c480070001c1212078902175004000c40403824240f1205600004038241e24198780100002024240f1207800e98
  | 8, 1, 2 => 0x100e090903c84100040001a0203824240f120020000403827541207890010000201c121d0789066008000100e090903c841e0040000807048481e247300200007048481e24080002f000000100e1b0903c48007000100e09d48481e240040000809058481e240005e0000403824240f120030d0007f8101212078903c008003400807048481e420040000e09bb0481e2408002000130201c1212078905f00002024240f1207820008
  | 8, 1, 3 => 0x100e095383c483300400026040681c121207892000000201da84d0789000e000201f56090903c480080038c0e090903c481000400008090e8481e240f00200004038245412078900100003a5c121a0903c48008000132007048481e240040000864038241e24198020000403e3c12120789001000038841212078900015800570260403824240f12400008070c024240f12002000000201c12a7078908ee00098100e09091e01e248
  | 8, 1, 4 => 0x1012a70903c481e004000099503824240f1200200004038243a1207908010000201c240f120bcce008000100e090903c48360040000807048481e248a8020000403824160f120cc010000201c1212d683c4800800000080907890661e00380008076a0241e2419802000130201c16120789001000022900e12078905e00800010c8090903c481e00400009ac03824240f120020000403824240f560bc010000201cb6120789000158
  | 8, 1, 5 => 0x8070483c84330038000e090903c4810c7002000043201c1212078902f0000201c120f120cc00158002b80807048481e24004000086403824240f2100200007048481e240f040010000201c1212079fc00178000100e090903c4800d0c0000809058481e240f002000046a024240f12078010000201c1212340905e008000101a07308481e24004001a007048481e240800200004038481e24178008f0000201c12123009000158
  | 8, 1, 6 => 0x100e090903c84a90040000807d8824240f120020000403cb4121207890010000201c120b0903c84008000100e090903cca000ac0000004048481e420f001c00040382425b007890010000201da8090903c84008000100e090903c4800d7c00008090903c481e0005600004038241e2419e6001000022e00e090903c48008000101212078932e1e004000080704a9c240f21002000000101c12120789000e00d70100e090903c48008
  | 8, 1, 7 => 0x1142070483c4833004000260403824240f1211e000850201c12120789001000038243a120789020008000e80807049541e240040000807048481e240a85e00004039e412120789001000024c00e090903c48008000100e090903c84000ac0000809091141e240f002000044b82458120789001000000100e093683c480070022408070903c482f0040000807048481e244200200007048481e24a7840010000201c1212078917c008
  | 8, 1, 8 => 0x1012122683c481e0040000e09538481e24080020000403826ec1207890010000201c120f120cc00198000100e09091141e4200400000070483c483308001c000403a5c12910789001000022841212078903c008000100e12078905ec1004000c807048481e2408002000003101c1212078902ae000201c16120789066008001880816048481e24004000000403984240f12001c00043201c54120789001000310100e0b0903c48008
  | 8, 1, 9 => 0x4c08070903c482f0040000004038481e2433801c0004aa01c12120790801000022840e090903c84008000100e09138481e2400400008074b824240f1206600004048481e240f000330000201c12120789001b38000000864048481e240bb8000e09058481e24080020000710824247807890010001d0100e090789066008000001212078903c100038000ed4048481e2408002000000201c121207ab000e000201c1212d903c48008
  | 8, 1, 10 => 0x100e090903c84000cc0000007048481e4208001c00890201c126d07890010000201c12930903c4800800011c607048481e240040000e090903c481000056000044101c121207890010000201c12122683c8400800000080704848d02400380008070483c4833178020000403824240f120000700009a240807048481e248001880807048dc1e240040007404048481e240f002000040382c240f120d8010000201c120f120cf34008
  | 8, 1, 11 => 0x6d80807048481e240040000e090e8481e2400056001b50201c12120789001000310100e1b0903c48008000100e090903c84440040000e09091141e2408002000000201c121207b1c00e000201f68090903c48008000100e090903c480074c000740403824240f2100200000000100e090783800c000201c420b0903c48008000101212078905e1e00400000070c024240f12001c000403824240f3780033000c20100e12078905e008
  | 8, 1, 12 => 0x100e090903c840e0040000807048481ebb080020000406824240f1207801000023d40e090903c480080001c12122683c4810004001fe0403824240f120020008902084121207890010005081c12120789020008000100e090903c498e00400008a10482c240f1200200000098100e0b0903c48e00020340e090789066008000136e07048481e24004000000403928240f12001c000404848f00f12078010000201c1212079085e008
  | 8, 1, 13 => 0x807049541e24003800080704848f00f2100200007048481e240800033000000100e0907a9866007000100e97058481e24004000c404038481e2417802000000201c1212078d000e000201c136b0903c84008
  | 9, 0, 0 => 0x201c1212078905e0081d0100e090903c480080201c121207890001980001c121207890200070201c12122683c48008022840e090903c480080201c12122283c48008000100e090903c840070201c121207890001580201c120b0903c48008000101212078903c0070201da8090903c480080201c12a70903c48008000100e090789066007021900e090903c480080201c121d0903c48008
  | 9, 0, 1 => 0x201c121207890200080201c1212078903c008680100e090903c480080201c121207890001780201d2e090903c480080004c0807048481e2470201c42090903c48008000100e12078905e0070201c12120789066008310100e090903c48008098100e090903c48008000100e0b0903c48007448100e090903c480080201c12120789000478020340e090903c480080201c12123c03c48008
  | 10, 0, 0 => 0x100e090903c48007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 58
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
  | 0, 0 => 0xfffff0003ffffe000fffe00000001ff8000003f61fbc000000000000fffffe628007fff800000001ffffffff8000000fffffff3c000000000000000000000007ffffff9e000000000000000000000003f7ffffffffffffe00000000000
  | 0, 1 => 0xf0f003c3cf0f003c79e3cf1e000007f81fe78066033159800003ffffffcffffffff3fff80007ffffff9ffffffcc57ff0000fc0000003fc000000fffe1e007ff9fff807ef3f7dfbffc03f0003ff0ff0007fc3ff800001ffe000001fbc0007ef
  | 0, 2 => 0xfffff0000000000000000001ffffe0007ffffc000003fffc000000000000000000007fffffff801ffffff0278100000000000003ffffffffffe000007f81fe7f07f03f9ffc3c00000003ff0000007ec3ff80007fffffffe000000007ff
  | 0, 3 => 0x3300ff280330198acc1fffe00001fff800003ffe003fc0000000000ff0007fc0007ffffe0007fe000000000000ff00fc000ffc3fc001ff0001fffe000000007f8003fe0003fc03f0003ff0000000000007fff800000001fffff000000
  | 0, 4 => 0xff00fc0000003fc001ff0ffe0001fffffffffffffffffffc0003f0000000ff0000000006666719996654399b2cd566c000003fc0cc280330198acc00001f80000007f8000001ffc000000000000fffff8000007ffffffff800000000000000
  | 0, 5 => 0xff03fff003c03ffe00f0000001ffffffff800003ffffff3333ffffffef1ccd966ab3600007ffff8001fe0000007ffffff000000000733659aa001fe01f8001ff87f8000001ffc00000ff03fcfe0fe00003f87fffffffffffe000000187ff
  | 0, 6 => 0x3fc0ff3f83f81fcf001fffe07ffffff807fffffe003fffc00000030fffffffffff80007ffff8000399b200066cfffffc03f00c07c07e03001e0001f80000007f8000000003ffffffffc0001ccd966ab360000000000001fffff000000
  | 0, 7 => 0xfffffc03f00c3fccfe67533ffe0007ffe007ff8003fe00000003ffffc0000000000000000007ffff8001ff9b20007ffff00fffffffc0733659a0cd9fffff8001ff87fffffffffffc3c00fcf3fff00fde7ffff7ffff81e1e7ffe01e3cffff8f
  | 0, 8 => 0x3fc0ff3c000000000000001ffffffe78e66cb3159b000000ff00000e0fe00003f87f807e0007fe038000cd066cff00fc000ffc3fc0019a0fffffffffffffff8e66cb3559b0000000000000e0fe07f3ff8000001fe07f9e01fc0cc7e60
  | 0, 9 => 0x3fc0ff3c0330198afe00001ffffe000000003ffe000000000003fc0e00007f03f80000000000000399b2000000fffffc0000003fc000000ffffffff8001fffff8003fffffffffc00000000fffffe6a80000007ffff8001c1fc00007f0
  | 0, 10 => 0xfffffc0000000000000000000001f80000007ffffc001ffc000000003fc0e0fe07f3ff8007f81fff801ffe000ff87ff0000fc03f00c383f81fcf01e0001fe67e0000fe6fc0019bffffc00000000ffcd97fe80000007ffff8001fffff00066c
  | 0, 11 => 0xf0ffc0030003fc0860410200001ffffffffffffffffe003c3c00fff3fff00fde7efbff807f8001fff81c003ffe07f0fffffc000ffc3fc001ff0ffe0000078780000078f0001e3ffffc0fffffff00ffffffc0000007ffff8001fe000000000
  | 0, 12 => 0x3fff000003ffe000000000000001fe0700003f81fc3ffff8cccb32a1ccd966ab367fffffffffffffffff0007ffff00fc000ffc3fc001ff0cd9ffffffffffffffffffffe0000003f0003fc0ff0007f03ffffff81e1e787801e3cf1e78f
  | 0, 13 => 0xffccff332ffe8733659aacd80001ffffffff807ffc01fffc00000ff00000e0fe07f3ff8000001fffff9fc1ffffe7ff0fffffffff000000001fffffffffe000000007f80000000000003f000000000000000000787f81ffff87e01ffff1ff8f
  | 0, 14 => 0xe3332000073364000cd9fe00000000007fffffffe003fffc0ff00030e0fe000c3f8000071fff800039fff00066c000000000ffffffffe000001e1e007ff9f9f807ff3f7ffbc000000000000e00000003f87ffffffffe654399b2cd566c
  | 0, 15 => 0xccccfffffcca8733659aacd8000007ffe000007ffc001e3c03fc0fffc00f00fff803fffffff80000000039fbefdf0000000000000003fc0000000000001f8001fe07f8003301ffc00000ff00000fffff8003f80000000000001c1fc0fe7800
  | 1, 0 => 0xfc0000003ffffe000000000007f81fe7f07f03f9ffc3fffc00003ffffffffffffff807fffffffffe01fff007fffff00fc000ffc3fc000000000000007f81fe7fffffff9ffc3f00380003f301c0007ec3f7800001fff801ffffffffffff
  | 1, 1 => 0x3fc0ff3c03301fcfcc1fffe00001fff800003ffffffffffffffffff000007ffffffe00700007fe038000fd87eff0f003ffcfffc03c79e3cf1e000000001fffffffffffffffffffffffc000fffffffffffff807e0007fe001fff007800
  | 1, 2 => 0xffffffffffffffc001ff0ffffffe00000000000000001ffffc03f0000000ff0007fc000000001fe07f9e3e03f01800f0000fffffff3f83f81fcffe00001c7e7c0000e7ef8001fbc00000ff03fcfe00007f03f87f8001fffffe001fffff8000
  | 1, 3 => 0xff03fff003fffffffffffffffe00001ffff19937ffe64ffffffcccbffa1ccd966ab36007ffe0007fe001fff007ffffffffc000ffc3fc001ff000001fff8000007ff800001fffc00000ff03fcfe00000003f87ffffe0007fe0399b2cd566c
  | 1, 4 => 0xfffffffffffff83f81fcffe1fffffe67f99d0fe6ff3759bffc03800033201c000668336007ffffff801ffffff007fffffff00000000073365fff001fe01ffffffff800000000003fc03fffffff0fffffffc3ffffff800007ffffffff0007ff
  | 1, 5 => 0xccccff33fcce8733659aacde0001ffffe0007fffffffffffffc00f0f3ffc00f1e7ff3c7e67ff1fffe65e39fffcd7e6cffff000000003ffffffff001ffffc6665fff8e66cbfff9b0000000000000e33269954c9ffe67f99966743f9b2cdd66f
  | 1, 6 => 0xff00000000000700019a0001fe01f80000007f8000001fffc3c00f0f3c3c00f1e78f3ffe666000000000399b2cd5000f0f003ffff0f003fffe3cf1f99fe000000000e7fff35e0033333fcccbffa1ccd966abffffe67fff97ffe399b2cd566c
  | 1, 7 => 0x3fc0ff3c0330198afe00001f807e0000f80fc00003fffffffffffff000000000007ffffffffffffffffffffe6cccccffffffffc733659aafffff99fffffffd0e66cb3559b3ffffffffffffffcd97febffff80000000001fffffff8000
  | 1, 8 => 0xcccce3ff2ffbc733659aacd9fffff8001fffff8003fe1ffc03fc0fffc00f00ffffffc007ffffe01f80603e03f018000ffcce3332ffe873365ffacd801fe07ffffe7f07ffff9ffc000000ff0000f00fe0003c007f807ffe07ffe39980cd566c
  | 1, 9 => 0xccffe3fffccbc733659aacd9f9ffc7ffff9f8e7ffff7ffbffffc0fffc03f00fff80fc007ffffffffff9e000000000000000fffff0003ffffffcfffffe01c0001ff80e0003fe19b3fffffffffffffffff8000007ffffe0007fe1fe000ff87ff
  | 1, 10 => 0xff3c00001fcf0001e1ff80060007f870c3861c3f3f38fffbfff1cfdf7efbf7ff807ffe07ffffffc0ffffffffff000000003fffffff0001fffe07ffffff800003ffe0000003ffffc00ffffff8003ffffff81fe07f9fffffffffff0
  | 1, 11 => 0xffff03ffffffc03fffffff1ffffe00001ff8000003ffe00000000ff03fcffffffffffff8000000000001c1fc0fe7ff0ffffe3ffffffc73ffffffcd99999fe67f9950fe6ff3559bfffff8fcfbfff1cfdf7ffff7ffff81fe07fffc1fc0fffff0
  | 1, 12 => 0xcccce3fffcca873fff9aacd8000000000000007ffc01e003fc03f00033301f00066c337807f81ffffffe01fff0078000000fffffffffffffe000ffffffff807e0180f80fc00003c0003ffffc000fffe00003ffffffffffffffffe0000007ff
  | 1, 13 => 0x33330000033578cc9a655327e1e007879e1e0078f3fffe3c00cc03334005e33269954c980007ffe07f9ffffc0fe7fffccffe3332cca873fff9afcd9ffffffffffff8e66cbfffffffffc00003fff000000000007ffff1ff97fde399b2cd566c
  | 1, 14 => 0xfff003c3cf0f003c79e3cf1e0001f8001ff87f8000001ffc0003ffffffcffffff8003ff80007fffffffe000000007ffff00fc000fffffc001ff0ffe0001f80000000e00000019b3fffff00fc0001f01f80c007800001fff801e01fff007800
  | 1, 15 => 0xffff00000ffffffffffff001fffe00000000000003ffe003c3c00ffffc3f00f1e78f3c780007ffe00001fffff0007ffffff03c3cf0f003c79e3cf1e0001ffffe000000000001fffffffffffffff1cfffe6bf36666671999665439fffcd7e6c
  | 2, 0 => 0xff00fc000ff03fc001ff0ffe000007ffe007807ffc01e003fffc0f0f3fff00f1e78f3c7800001fe07f9fc7fcdfefff3f0ff03ffff0fc03c79e3cf1e00003999a66af19934caa64c0003ffffffffe33269957ff80007e0007fe1fe000ff87ff
  | 2, 1 => 0xf0f003c3cfffc03c79ffff1ffffffe67f99d0e66cb3559b3ffffffffc000ffffffffc00787f81e1e787801ffff1ff8fffffe3332cce8733659bacd9fffe07879e1e0078f3fffe3c00000fff000000f1e0003c780007ffff8001fffff0007f0
  | 2, 2 => 0xfffff0003ffffe000fffe1e007879e1e007fffc7fe3ffc0000003ff0000007fc0000000000007f9fc0000fe7ff0ffffe3332cca87f37f9bacd9ff99c66659950e66cb3559b3fc0000003c300000078c3c7ffe6000000000399b2cd5000
  | 2, 3 => 0xccffe3332ccbc733659afcd9fffff807e0180f800006003ffffc00003fff000007fc0006666719996654399b2fffe6cf0ff03c3cf0fc03c79e3ff1e000000000000000000001fffffffffffffff1ccd966abff80007ffffff81ffffffe07ff
  | 2, 4 => 0xffff0000000007f37f9ba000000007ffffe7f07f03f9ffc3ffffffffffff0000000000000007ffff801ffffff007ffffffffc0000003fffffffffffe1e007ff9e1f807ff3c7fe3ffffc000000300000000c0007f807e0007ffffe000ffffff
  | 2, 5 => 0xff332000073364000cd999ffffffffff8e7fff35fffc000000000000fffff8003ffff807ffff8001fffffff87ffffff03fff003c03ffe00f001e1e007ff9fff8078f3c79fffffffffffffffff0007fc00000007e0007f81fe0000007ff
  | 2, 6 => 0xfc03f00c00000000001ffffff8001ff87f8003fffffffffff00000301f01f80c00780007ffff8001fffff007fffccffe333fcca87337f9aacd8000007f81fe7f07ffff9ffc33333fcccb32a1ccd966ab367ffffffff8001fffff0007ff
  | 2, 7 => 0xfffffc000ffc3ffffffff000000000000000719934caa003fffc0ff03fcf1ccd966ab3000007e0000001fe000ff87ffffffffffffffc73365fffcd9fe0000001ff8000003fe1e3c00000ff03fffe0fe07f3ff800007ffff8001fffff0007ff
  | 2, 8 => 0x3300ff3c03301fcfcc1fffe07f81fe7fffffffff9833333fffff32a1ccd966abff80007fffffffe000000007ffffffe3332fffc733659aacd8000007f81987807f0331f983fc03fff03fffffcc07febfffffffffe07ffe00000000000
  | 2, 9 => 0xffffffffffffc00000000ffe0001ffffffff800000000003ffff8cccb32a1ccd97fff367f807ffffffe1fe000ff87ffffffe3f3efcf873f7dfbefdf9999c6665ff78e66cbfdf9b00003ffffc0001ccd90003ffffff800000001ffffffe7800
  | 2, 10 => 0xff00fc000ffc3fc001fc0fffffffffffffff807ffc01e00003fc0fffc00f000000000007fffffffffffffffffcd57ff000003fc0ff3f83301fcafe0000007f81fe7f07f03f9f98333338ffcbfef1ccd966abfe007f80000001e00000007800
  | 2, 11 => 0xff00fc000ffc3fc001ff0fff9801f8001ff80e0003341ffffc03fffffff0000000000007f807e0007fe1fffffffffff0000000000003fc001ff0ffffffff807e0180e00c8040033fc03f0003ff0ff0007fffffffff800000001ffffffff800
  | 2, 12 => 0xffffffffffffc00000030000000007f81fe7f07f03315fc0000000000000e33268000c9ffff800000001fffc0fff800cccce3332fffc733659aacd99999c66659950e66cb3559b33333ffffffff1ccd966ab36007f8001f80000003f000000
  | 2, 13 => 0xff00fffffffc3ffffe000ffffffffffffff800000000000003fc0fffc00f00fff800000787801e1e7ffe01e3cf1e78fffffffffffffff3fe5fefff9e00000001ff8000003c61e3c00000ff03fcfe0fe07f3fffffff800000061ffffffff800
  | 2, 14 => 0xffff00000fffc03ffffff0000001fffffffff07f03f9fffc00000ff03fcf000000003f86666719996654399b2cd57ff000003fc0ff3f83f81ffffe1fe01f8001ff87f8003fe1ffc03fc0fffc00000fff803c0000000000000003e03f01800f
  | 2, 15 => 0xff03fff003c03ffe00f001fffe07ff9fff8078f3c79e3ffc03fffffffffffffffffff80007e1e18787fe1c30e1870000000000000000001fff0019999c66659950fe6ff3759bf3003f00033201c000668336000001fff801e00000000000
  | 3, 0 => 0xf0ff03c3ff0f003c7fe3cf1e000000000000000000000003fc03f0003ff0ff0007fc3f87fff81fff801fffffffff80000ff00000000003ffe00f0000001f80000007f8003f81ffc000000000000fffffffffffffff800007ffe00000fff800
  | 3, 1 => 0xff00ffffffffffc001ff0ffe0001f8001ff8000000001ffc000000000000fffffff3fff8000000000001c60003281930000000000003ffffffffffe01fe07ffe007f1fffccbe64fc3c00f0f3c3c00f1e78f3c7ff807e0007fe1fe000ff87ff
  | 3, 2 => 0xffffffffffffc00001fff001fffe000000007ffffffffffc000000000000ffffffffc000000000007ffe000000000000000fffffff3c00000000fff9999c7fe59978e7fcb35f9b333338ffff32f1ccd966ab367f807e0007fe1fffffff87ff
  | 3, 3 => 0xffffffffffffffffffffffe1fffffffffffffffffffffffffffc0ff03fcfe0fe07f3ff87ffffffe07ffffffffffffffff00fffc0fffffc001ff0ffffe01f80000180f800006003ffc000ff03fcffffe07ffff87fff8000000003e03f018000
  | 3, 4 => 0xffff03fc00003fffffffffe1fffffffffff87ffffffffffffffc00003fc0ffffffffff800007ffe00001fffc00007fffffffffffffff83f80000fe1fe00000000007fff03ffe003fffff00fc030000000000007fff800000001c1fc0fe7800
  | 3, 5 => 0xffff03fc0ff3c00000000001fffffffffffffffffffffffffc03f0003ff0e00007f03f87ffffffffffffffffffe7fffff00fc000ffc3fff81fffffffe01fff81ffff07f03f9ffc3fc0000003fc0ff0007fc3f87f807ffe07ffe00000000000
  | 3, 6 => 0xffffffffffffffffffff0ffffffe07f81fe7ffffffffe003ffffffffffcffffffffffffff807ffe07fe1fffc0ff87ffff0000000000000000000001fffffffffffff00003f81fc3fffffffffffffffe07ffffffffffffffffffc1fc0fe7800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaaafffff55c3ffffeab0fffea00daaa9ff876aa53fe1ffffffe4aaaea8fffffffffd52ffffc9555d51fffffffffaa5ffffffffffffe4aad754fab5ffff25557547ffffffffea968001b5551570ed54a2ac3fffffffffffffff2556baa7d5a
  | 0, 1 => 0xf0f027c3cf0f117c79e3cf1eaaaa97f81fe7d47703b9fdc3fffffffffffffffffffffffffffffffffffffffffffffffaa00fd55455c3fd528ab0fffebeadfff9ffff6fff3fffffffc03f5553ff0ff54a7fc3ffd05037ffe2ae1dbffc5587ff
  | 0, 2 => 0xaaaafffff55c24aad6000ab55555ffffeab87ffffd561ffffffe4aaaea8f92ab5d53c00057fc9555801e2556b0078000000000000001b5528ab054aaaaa97f81fe7f47f03f9ffc3d001b5553f706d54a7ec3ff800036aaa2ae00000000055a
  | 0, 3 => 0x55554bfc0ff3ea3b81dcfee0aaaa00001547800002a9e003fc0240002a80ff54a7fc152fffffffffffff2556baa7d5aff00fd554ffc3fd529ff0fffffff25557547ffffffffea97fc03f5553ff0920005502ad7fffc9555d51fffffffffaa5
  | 0, 4 => 0xff00fd554ffc3fd529ff0ffe0000daaa8ab836aa51561ffeaaabffffd570fffffaac3ffe666719996654799b2cd566c55554bfc0ff3ea3b81dcfee15555ffffeab87ffffd561ffeaaaa4aaac000fffffaac152fffffffffffff2556baa7d5a
  | 0, 5 => 0xff02aab003c02ad600f0000000daaa8ab800000000156bffffffffffffbeefdf7bfbf55557ffffaae1fffff5587ffffff92aabaa3efbbf7def449fe01faaa9ff87faa53fe1ffd55552ff03fcfe8fe07f3ff8000036aaa2ae00000000055a
  | 0, 6 => 0x55554bfc0ff3fa3f81fcffe0abfe055575478055aea9e0000000000000006d54a2ac152d5557ffffaae17ddfb45077eaaaab403f00c05c07e03001f5401faaa8ab87faa51561fffffffffffffffbeefdf7bfbf7fffc9555d51fffffffffaa5
  | 0, 7 => 0xaaaab403f00c15c47e23011ffe01200015407faa53fe0a97ffffffffffff92ab5d53ead55557ffffaae1fffff5587ffffaafffffffc2fbbf7de0efdffffffffffffffffffffffffd7d59fcf3fbf6dfde7ffff7fafa93e1e7d7e8be3cfbff8f
  | 0, 8 => 0x55554bfc0ff3e02a8154faa1ffffffffffffdf77efbdfdf800012ff01540e8fe02a03f87f807eaaa7fe17c890ef077eff00fd554ffc3fd529ff0fffffffffffffffdf77efbdfdf955552ff03fcfe8fe07f3ff82aaaa5fe07f9f51dc0ee7f70
  | 0, 9 => 0x55554bfc0ff3ea3b81dcfee15555ffffeab84955ac001569540125503fc0e85407f03f855554955580017ddfb450224fffffffffffffffffffffffffeabfaaa9fffffaa53fffffffffe4aaaea8fffffffffd52d5557ffffaae1f5feb5407fa
  | 0, 10 => 0xffffffffffffe4aad754fab55555ffffeab87ffffd561ffd55552ff03fcfe8fe07f3ff8007f81555801edbfff55faa5555526a94aaffa3f81fcf5555555ee67e8981fe6fd1619bffffe4aaaea8fffffffffd52d5557ffffaae1fffff5587ff
  | 0, 11 => 0xa0a900030000480060000000000daaa8ab836aa51561fffd3d1bfdf3f7e6dfde7efbffaad524ab5ff81d0aabfe07f0ffffffffffffffffffffffff55556fd7ea186bfdfd461e3d555400002a8f00000553c0055557ffffaae1fffff5587ff
  | 0, 12 => 0xaa02aab000002ad6000000aaaa97f81fe7f47f03f9ffc3ffffceeefbafbeefdf7bf367fffffffffffffffffffffffff00fd554ffc3fd529ff0ffffffffffffffffffffffffffffc03f5553ff0ff54a7fc3ffffffdbf5ffd7faff7ffbff8f
  | 0, 13 => 0xffccff776ffeafb365deaefc0000daaa8ab800000000156955552ff03fcfe8fe07f3ff82affa5ff5ff9fd1febfe7ff055556d554fffc0000154fab5ffff25557547ffffffffea96a803f5551570920000002ad787f93f5ff87e8bf7ff1ff8f
  | 0, 14 => 0xaaaaf3bbb4482fbbf68a0cd9ffff25557547ffffffffea9400012ff01540e8fe02a03f8445571ddda24079dfb45066caaaa92aab0003ffffeab054be9eacff79f9fb6fff3f7ffbc000125501540e85402a03f87ffffffffffff7ddfbef7f7e
  | 0, 15 => 0xeeeefffffddeafbbf79aaefd41544fd7ea1822fdfd461e3c03fc0aaac00f00ab5803c007fffc9555d51fffffffffaa5aa00900000003fd528ab054bfe01faaa9ff87faa53fe1ffeaaab6ffad540fffffaac3faaaaa81540551fd1fc0fe7aa0
  | 1, 0 => 0xaaaafffff55c3ffffeab0fffffffb7fd7fe7fd7faff9ffc1555400002a8f6d54a7ffd52807fb7fffaafe0156b007d5aff00fd554ffc3fd529ff0fffffffb7fd7fe7ffffffffffd7f00395453f307d54a7ec3f78000000000000daa945582a5
  | 1, 1 => 0x55554bfc0ff3ea3b81dcfee0aaaa00001547800002a9e0015555b5553fff00000553ead7e8076aaa7fe1faa94ff87fff5f56fffcffff17ef9f7ffbe00000000000036aa51560a97fffffffffffffffffffffffff807eaaa7fe124000aa055a
  | 1, 2 => 0xffffffffffffffffffffffffffff25557547c955aea9e003fc03f5553ff0ff54a7fc3ffaaaaa5fe07f9f0b554abfd55fffffffffffffebfd7fcfff55151cfe7ca983efef9561fbd55552ff03fcfe8fe07f3ff82ad501555d5000156baa0000
  | 1, 3 => 0xff02aab003db7ffeabf54aaaaa00001547a08812ebe207ffffffffffffbeefdf7bfbf007fb7fffaafe0156b007d5affffffffffffffffffffffff54abfaaa8abfffaa5157fffd55552ff03fcfe8fe07f3ff87ffffffffffff7ddfbef7f7e
  | 1, 4 => 0xfffffffffffffebfd7fcfff5ddddee67f99d1fe6ff3759bffc03c4443ba0be448778336557ffffffaafffffff55ffffdddd82222aa3cf3365def449ffffffffffffc955aea9f56bfeabfffffff0fffffffc3ffaaaa80000551edaa94fffaa5
  | 1, 5 => 0xcccce7336cce8f33659aacdd5555ffffeab87ffffd561fffd7c09f0f3ebc45f1e7df3c7e67ff1ddde65e79dfbcd7e6cffff92aabaa3fffffffff54bbbbbc6665dd79e66cbbdf9b000000000000041102084040f7667b99b66747f9b6cdd66f
  | 1, 6 => 0xff0090000aa02f9121de0449fe01faaa9ff87faa53fe1fffc3c09f0f3c3c45f1e78f3c7f77749555c4157ddfbcd5224f0fa27ebff0f117effe3cf1f99ff055571079e77ef35e8933333bdddb77a3ccd966abbf7feeffffb7fff7ddf2ef7f7e
  | 1, 7 => 0x44444b740dd28a330198aee155556807e0180b80fc06003fffffffffffff92ab5d53ead7fffffffffffffffffffffffccccef776dde8f33659aaefdffddfffffffd5f77efbd5dfbfffffffffffffffffffffffffd549555d501fffffff82a5
  | 1, 8 => 0xddddebff2ffbef3be5defef9feabfaaa9fffffaa53fffffc03fc0aaac00f00ab5803c0055555a01f80602e03f01800fddcce3332eea8f3365deacd8abfe97fd7fe7f47faff9ffc001540aa0000f00aa0003c007faafffea7fff7ddd0ef7f7e
  | 1, 9 => 0xccffe3bbbccbcf3bf79afcd9f9ffcff7ff9fbefffff7ffbc03fc0aaac00f00ab5803c007ffffffffffff2556baa7d5affffffffffffffffffffffffba01c2221dd01e2243bc19b3fffffffffffffffffffffffff807eaaa7fe1fea94ff87ff
  | 1, 10 => 0x555500000aa3c0000154f0001415200060001d020c100083f7f7bfffbffffdfff7fffffffaafffea7ffffffd4ffffffffff92aabaa3fffffffff54aaaaa00001547800002a9e002aaabffffd570fffffaac3ffffffedff5ff9fffffffffff5
  | 1, 11 => 0xf5ff27ebffafd17efff7ff1eaaaa00001547800002a9e00155552ff03fcfedfea7ffffa8000000000000d0a805402a0ddffe3bbbeebcf3bf7defcd9ddddee67f99d1fe6ff3759bff7f79fcfbfbf7dfdf7ffff7aaaaa5fe07f9fd1fc0fe7ff0
  | 1, 12 => 0xcceee3bbbcca8f3bf79aacd8000000000000000000000003b803d44533303f44a66c337807f81555801e0156b007800aaaafffff55c3ffffeab0fff55556807e0180b80fc06003eaaabffffd570fffffaac3ffffffffffffffffffffffffff
  | 1, 13 => 0x111100000221504408655103e1e04f879e1e22f8f3c79e3c00cc0222400541326885440ffaafffea7ffffffd4ffffffccffe3bbbccbcf3bf79afcd9bbbbdeeedfff9e66cbbdfdf9555400002a8f00000553c007ffffdffdffdf7ddfbef7f7c
  | 1, 14 => 0xfff0b7c3cfaf35fc79f7cf1f5401faaa8ab87faa51561ffffffffffffffffffffffffff800036aaa2ae00000000055aff00fd554ffc3fd529ff0fff5401faaa8ab85f2241141dfaaaaad00fc0301701f80c007807f81555801e0156b007800
  | 1, 15 => 0xffff92aabaa3fffffffff54aaaaa00001547800002a9e003c3c09f0f3c3c45f1e78f3c7d5557ffffaae1fffff5587fff0f027c3cf0f117c79e3cf1e0000daaa8ab800000000156bffffffffffffbeefdf7bfbf6666719996654799b2cd566c
  | 2, 0 => 0xff00fd554ffc3fd529ff0ffe000000000000000000000003d7d49f0f3ebf45f1e7dffc7aaaaa5fe07f9fd3fc4fefff1f0ff27ebff0fd17effe3ff1e00001888822820881042064c0001b5551570411020842ed800036aaa2ae0daa945587ff
  | 2, 1 => 0xf5f527c3cfafd17c79f7ff1fddddee67f99d1f66ef3559bbffffffffffffffffffffffff87f93f5ff87e8bf7ff1ff8fcccce3332cca8f33659aacd9ebea4f879f5fa2f8f3effe3e8281bfff1570c5fbe28c3efd5557ffffaae1fffff5587ff
  | 2, 2 => 0xaaaafffff55c3ffffeab0fffe1e04f879e1e22f8f3c79e3d540000002a80000005500002aaaa4aa07f9fd0a80fe7ff0eeeef333bcca8ff37f9bacdbff99e6665dd55f66cbbd59b3fc02d5053eb0d750a7dc3c7ffe64911155157d9b2ef5224
  | 2, 3 => 0xccdde3332ccbcf33659afcd955556807e0180b80fc06003d555400002a8f00000553c006666719996654799b2cd566cf0f527c3cf0fd17c79e3ff1e000000000000000000000003ffffffffffffbeefdf7bfbf7fd57ffffffe1fffffff87ff
  | 2, 4 => 0xeeee9222b8828ff37f9ba44aaaaa97f81fe7f47f03f9ffc3ffffffffffff92ab5d53ead557ffffffaafffffff55ffffffffffffffffffffffffffffe1ea4fd79e1fa2fdf3c7fe3c000000000000000000000007faafeaaa7ffffea94ffffff
  | 2, 5 => 0xaa88ff77655c2fb3648a0efd99ffdffffbbf9e77ef35fdf80000000000006d54a2ac152ffd57ffffffe1fffffff87ffffff92aabaa3e4aad754f001e1e0dfaf9ebe22f8f3c79f7ffffffffffffffffffffffffff807eaaa7fe1fea94ff87ff
  | 2, 6 => 0x2401400c000000000015feabfaaa9fffffaa53fffffeaaaad00fc0301701f80c007d5557ffffaae1fffff5587ffcceee333bcca8f33779aacd8aaaa97f81fe7f47f03f9ffc3bb33fdddb77abecd966abbf7fffffffffffffffffffffff
  | 2, 7 => 0xfffffffffffffffffffffffe000000000000208810420207ffff6ffaffcfbeefdf7bfba55007eaaa2ae1fea945587ffffffffffffffefbbf7defefdea004a829f5822a853ee1e3d55552ff03fcfe8fe07f3ff855557ffffaae1fffff5587ff
  | 2, 8 => 0x555543300ee3ca3301dcfcc1ffffb7fd7fe7ffffffffffd73333bdddb77a3ccd966abbf000036aaa2ae00000000055adddde3332eebcf3365defcd888aa8770198794770331f983fd57fff53ffffffea7ffffffffffffffffff2556baa7d5a
  | 2, 9 => 0xffffffffffffe4aad754fab40000daaa8ab800000000156b77778cccbbaf3ccd977bf367fd57ffffffe1fffffff87fffffff7fbffefffffffffffdfbbbbc6665dd79e66cbbdf9b22223bddd95703ccd92283bf7fffc9555d51fffffffffaa5
  | 2, 10 => 0xff00fd554ffc3fd529ff0fffffffffffffffc955aea9f56803fc0aaac00f00ab5803c007fffffffffffffffffffffff55554bfc0ff3fa3f81fcffe0aaaa97f81fe7f47f03f9ffc33333addcb76a3ccd966abbe002a80000001e00000007800
  | 2, 11 => 0xff00fd554ffc3fd529ff0fff9801daaa9bb81e2243341dfbfeabfffffff092ab5d502ad7f807eaaa7fe1fea94ff87ff0000000000001b5528ab054b55556807e0180b00ec04003bfc03f5553ff0ff54a7fc3ffffffc9555d51fffffffffaa5
  | 2, 12 => 0xffffffffffffe4aad754fab4aaaa97f81fe7f47f03f9ffc000000000000041102084040ffffc9555d51fffffffffaa5cccce3332cca8f33659aacd9dddde77779955f77ef3559b33333bdddb77a3ccd966abbf00550001580000002b000000
  | 2, 13 => 0xffaafffffffc3fffffff0fffffffffffffffc955aea9f56803fc0aaac00f00ab5803c00787813e1e78788be3cf1e78fffffffffffffffbff7fefffdea00daaa9ff862a853ee1f7d55552ff03fcfe8fe07f3ff87fffc9555d51fffffffffaa5
  | 2, 14 => 0x555500000aa3c0000154f000aaaadffa9ffff47f03f9ffe8000125501540000000002a86666719996654799b2cd566c55554bfc0ff3fa3f81fcffe1fe01faaa9ff87faa53fe1ffc03fc0aaac00f00ab5803c0000000000000000a014018005
  | 2, 15 => 0xff02aab003c02ad600f001ffffffffffffebfdffefff7ffffffffffffffffffffffff8000240a00280500800400700000000000000000000000019999c66659951ee6db3759b7b803f5553770be4486683bf000000000000000000000000
  | 3, 0 => 0xf0fa27c3ff0f117c7fe3cf1f5555255560004955ac000003fc03f5553ff0ff54a7fc3ffffffc9555d51fffffffffaa500ff02aab003c02ad600f001fe01faaa9ff87faa53fe1ffc0000000000006d54a2ac152aaaa80000551e00000aa7800
  | 3, 1 => 0xff00fd554ffc3fd529ff0ffe0000daaa8ab80000000015680000000000006d54a2ac1528000000000000822041080810000000000001b5528ab054a01fe05556007a0ddbc43e207ebeadfaffc3cd7fbff8f3c7ffd57ffffffe1fffffff87ff
  | 3, 2 => 0xffffffffffffe4aad754fab5ffff25557547ffffffffea940000000000006d54a2ac15280000000000000000000000000006d55455c000000000ab599bbc77659979e77cb35f9b333338cccb32a3ccd966ab367fd57ffffffe1fffffff87ff
  | 3, 3 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffff6ffaffcffaff5ff3ff87fffffffffffffffffffffffff55fffd4fffffffa9ffffff5401680280180b805006003ffd576ff03fcffffea7ffffad5554801580002e03f018005
  | 3, 4 => 0xffffdbfebff3ffffffffffebffffffffffffffffffffffffffff6ffaffcfffffffffffad5007ffea2ae1fffd45587fffffffffffffffebfd7fcfff5feab25501547ffff53ffea96aaaad00fc030120158000057fffc9555d51ff5febfe7aa0
  | 3, 5 => 0xffffdbfebff3e4aad754faa1fffffffffffffffffffffffffc03f5553ff0fa5407f03fd7fffffffffffffffffffffffff55fffd4fffffffa9fffffffeabfffa9ffffd7f03f9ffebfc0365503fc0ff54a7fc3faffaafffea7fff25540aa7d5a
  | 3, 6 => 0xffffffffffffffffffffffffffffb7fd7fe7ffffffffffd7fffffffffffffffffffffffff807ffea7fe1fffd4ff87ffff0090000aa0248001540001fffffffffffffd7faff9ffebfffffffffffffffffffffffffffffffffffff5febfe7ffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 440 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 440 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 440 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 440 then wireAt i else 0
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
  | 5 => 11
  | 6 => 232
  | 7 => 1190
  | 8 => 677
  | 9 => 34
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf5d98690ea2c0bc1a59e3d988d628e2a719afb2669a289492e9d57e8273e18c726b5eb330c685cd90a056855
  | 6, 0 => 0x4302538041f8eb4d40f7fddb406b17813e19f61d3ddbb5d139450f71386f32a8383c0aeb37dbcef537c30aa637aecd14366fd6a2364602ee3101187d2e14d65c2dbbb41b2c37b41b2a9d1434274de056270d9af625a4073f2554cb7b24dc53a523f6ba4c23d0c4a5232f8d6f227c373821fe232b21b7d722212a0d391fb82d731f2b51c31c7c20951a73430216acae38163b7e87161cb83715761fe3154817b414eae92314bac60b1486977c14820ea50f16fb550dec91560daa372f0c7beff90bfb55720bad2a6a0b160aae09f6570c09d210e40641cbc4060ea40705e860f205c5db8a05b63531047c4d1004426fbe0425aabe041cb52403ead2dd02abee89
  | 6, 1 => 0x8afb6b4f8a8531b288c41c4b88b8c0ee887d42da83846dee82a1c7d5828f2013825bf856808fc40d7ffd23e17f54d1e87df38ad07de191a77c1d81f77a2d375079c5099c799b9cfb796d243876e08272764bdec474e9776772f3b265712b3a7b711539bd7106f45370b7a8517002a95e6fa2ccf06dbed2d46c014a986bce22db6a9b3ad26a01ee9269cc4a926931a243676bc1a265f3395264d6f55662d8219e623697af614bcfea5f34755f5f0ad68e5cf1ad3e5b90b1955b60187a5b2cf0bd5960bc7456bd98f55279e6844ed388a14e3ca28f4d70c40d4cfe34a3495494fa48d9150048a5ed43487d0113473dd5be46d9b8fa442f1a904417027743f0d358
  | 6, 2 => 0xd1ef4e40d0790236d0236fbbce0f6823cd281cc1cc56b154c8da89a8c897a072c8541d43c74da921c5b2b9a1c4392063c294fbe9c261d42cc18e6182c14d4ac5c0959fe3bdf8c20abc69401ebb65992dbb445f94ba3e9c41b9f8ae9fb7f66e54b67080c4b5b81f20b4b3c42eb37e2c78b17d3180b139c2bfaee3acd3ae7fb4d4ae4c8d17ad56a50dacfd1881ac8058ceabd13238aa01199ca79e975ea67553c0a56f6adaa05a13529f10b2649efbaefc9d588c439d32eb259d0b7e099cb5ef6e9bac10fa9b8d484a9b7427a599309e1e97701c4996cda99a9505888293a88e239386f2e39353cb269320615692fd99aa918796dd90afb8a68e427e658d3facb1
  | 6, 3 => 0xff64e739fe633c6bfe2e5707fc8ff7dbfc5e6085fb4f0224fadd7192fa9a7e07f7e49c15f74b0d6af70c97cbf66aca8ef59d915ff3fb1ec4f3bbc866f1b9dc37f0cf7a61f04e53bff01d48bdefc71741ed683a04ed6113afec261583eb450315ea092a48e8dffbfae7d1f96be7cb6f04e705713ae6e12b12e6a28b07e546c071e34217c4e3157cc8e2bd823fdf2575eddb32b517db0bf9ded8f9859ed553ec2f
  | 7, 0 => 0xcd142340c51f0e90c4aed7e0c451f2e0c33e2950c1a8ae60bffd62a0be626c50bb16cc90b840eb90b4e86960ae101ee0ac65b250a9bb57a0a91bd830a7485a10a6f8a0f0a5779500a448bfe0a35e04f0a27a3d709f56c9e0975d7d20915a7cb0909518d08ff05a5087b508f0877c8980853a23f076ca8b5073101d6072b8fbc06d022140693111506702c4b05f64e74059368410562d82e0538722e04f27c6e0469870f042cac6f039d8bc8038ed979034829b80313334202c0323a02af43b602a8b1740285c8da023088800218019b01d9bbc601cc892a01adefc0019d61e40173efe3016d22d90151c7990139acb00133703400fe0bba00e34541008fd607
  | 7, 1 => 0x1aba81ea1aa030a61a82b8fc1a565cc81a27e8a819edad7f19d3a8dc1931313f191b9f8b1885cd541874ded017c643f8179f56e017282c8717219a4d17115e6916ff47ca16fe21c316db87d516d5794f1666cf1b166030cc163044fe15670eae15533e6a152fb4ee14dc0db014a271321479277d14742edb1443a93313db80c413d651bc13b00445137d159a13675ed813608136134bd769134b066a130fd46b12ffd1d412f79db512d65d861268610c12344f22122b43041217d218120d0f3e11baf47f1184775f11523d8b1101aadf10e7060f10a1038e1090d49310856c470fd0eae90fc744db0f69f3ba0dfd8ba00d69f8b30d1898a10d1410b50cd582ae
  | 7, 2 => 0x29a144a828fb3b4428e7344628727a4428370b722829122c278b7ca5277ca5ed27658a05272ca48626cf67d326c7b7642699e792268b5817263606932604191425d0e70c25bb388b259602d124b64aa324a7126b249ed592236221852303c0fb22e906b422de9fba2273fc402271615e226e5fe421f97daf21e0260021d7fe3c21d1bb3a2170eb1d21146e2c20ae55402095c482208cfc25205b4efb20452ef720312733202c095d1f60509a1f5c86281efd96b61e89ccb61e42d59d1e40eba91cdae5cf1caf01861c9097a41c8d0fad1c1b4f211bad57cd1b93884a1b77b3c31b6db82a1b675cdf1b5a390f1b594fd71b37b0251b112b631ad7126d1acd78dd
  | 7, 3 => 0x34b1ebf2340361eb33f4f10c33a0c5fd3397d085338cd1a7336bcf10334882123347b6d53312508032d8423c32b82aad32607e9c325632be3233e70f31fa49f931b117213164e7e8312906ef30cc821c30be633530bb4465306c48763065364c3029bc5c30166e86300dcf042ffdb8462fc5c9d62fc206492fab20bf2f547a8d2f3605002eecde952ea2529b2e51cea52e44bd4a2e36f3962e30869a2e2d98992e1821642e08965c2df55b692dd1e7c02dc2b55f2d3c4e342cdd6e902caedf972c9b14692c76e7bc2c46766c2beec9102bdfc8002bb254ba2b986fc92b92157d2b5f5dba2b46e2812acd8b622aba6c822a6230c029ffda8d29ea602029d8b8d1
  | 7, 4 => 0x44902830448c1b354434ab2043c02be143595ccb425cbab8421ddd71413e9ec7412ec884412b806d4088dc5340777f623ff50f153fd7371e3fc5c2233f61959f3f4384b93f341a963f0ca2f23f0028873ed3e4373ea0d5ee3e9e3d9f3e9706b43d53b7463d18ce7a3cf23fa03c7613233c5ebc873c58ab683c3132a73b8dcaae3b80d3a53b41eb9b3ac8ab9f3a1361173a12801f398866643969f3d63926d0fb39170b0e390a1faa38e9f4c43878e26b38153caa37ed4d1737ccf38237235dc3370c12e636f73e8c36e9b4de36a54b32368c4a3b36601ed03652973f3610934135d2ac5935c8ed5935bc405d3582d5673580e82b354007b035179ab534ee810e
  | 7, 5 => 0x54c5c3a1547a415054323c225402e19b53f4d428538e8c5d53877f185340ee3e518db77e512a4ed85127d968510786b550ffbcde50ee1b6150163bdf4f30de944f084cb34eeebebe4edfaee24e6491014e50438c4dd2f6ac4dc64b5a4dab52544d9b1f0e4d568f574d3320ad4d11f1314d005ddb4cdeec904cb0d6d94c574a4d4c350c634bcddd2b4b0b215c4b01ae4b4af7ca634af6c6034ab3b23d4aa191504a80849f4a77870c4a7565e54a4bfc7e4a4b55f54a1cc89e494dc8ea491384b74891a86947dd3d7947cdac8a474270e2471f10cd46ab16ab46343317462bf693462622b545f52fd445cf858c45a7772f4567e38b455f45b6453e4e04452fd3f8
  | 7, 6 => 0x620cfb8261f799d661f330ba61c90b8661b55607614d2556614187b8610e0eaf6105ed1760da198d60c7496560a49185603d677f6039df885fc444005f80e1005f722f0b5e7a48b85e77ec1a5e2af37d5e0501665dfd2e695dbf7c615d81b6995d557ca95d448e255cc5affb5cbea7345cb9cc0e5c8581a55c6f7e7f5c6f06355bf9ce315bcef71f5b72c7095ae670115ae63bb05ac05dc05a9eb6445a82492a5a5679105a3f1ea559e73246598fc8a55913de895902bad758ff5b2158ad262f57896fd0578360915756bf3657105f8756f8a74456b3e7e05688b65756832d615670b7aa56650c995627727b560077d455d15a345578dbed55440f9954ff0d66
  | 7, 7 => 0x705096567047e4446fe36aab6f620e026edfc3786ea37a076e6463096e295eb96db19ede6da50fba6d25bd346d0f56f16cfe8d256cec92016cd6c8606c8e4d4f6c73f33e6bfb4b7e6bc734426b828e3b6b72a6146b2975c86adf05166ac5e3956ac05b686a09992e69fb154c69d17f0b69944ca76989a0f6694e584d69157ae768e671046889e07368631a7e684f5148681828b06810f87c67bc2ba967ba188f67ae4f0f679e9220679d2e7c6770f194675ce0b8675cdf69674db09066c92d0466afd55566545b9665cee4de65a071736599a71c63e0daa3637b8abd6368653463223c7a62edcbef62e8ab4962d1bbfe62ccf2c4628ff35b6279d81662369c91
  | 7, 8 => 0x8031dae57fefb15a7fdc2dc87f34ac6f7f16c98d7f0d5c5f7f05c65f7eeebb767e36f1407df65ff57deab6337d86201f7d475ee27c64985d7c6267847c06d0a07bf5e21c7b3c6fc47b2246947b205a2c7a9af9cf7a9564a57a804b1679739b367923b56e789757187856e101785591a87818316777be71ec776d562d774759987713c9a1769aab27768628ac767f722f76547652763e52c07603029975d3785875a999bc7567283f754723c574dd188574ae44da747e9d50743ee0ce7415c864736e5d0673528da1727c22827263b161725d131272395a8871f9328571b5487e719afeef718fe5f4717cb6c0716ac3be70d8eff670abd6ca708d871c708c04e0
  | 7, 9 => 0x8d38fc838d32f1478d321c798cd964bb8cbb457b8cafb00e8c692abc8befe1b18bd8affb8bd3b9018ba885288b41456d8adf24788ac96ee18abe55c88aa2b39f8a9f34e18a6c67b38a4cadd089a81592898c180c896c9c9e894eb3d189260e2889253d2988eb1ddf88da089388b09445882df26787caa198879cb8be877ae398872c744a8706894b86916997865fa30685fcbcd385d9911b85d7c70785caad4c8561294c8550838c8530b54b851fcf6e84e61be584e4168c84a63bd984518e928422344c83bdb7d783a1def083420aeb83085bea82ee4774829bc4ac829a64a38255a15a81fd568a81c1eef58168d1ec815e4578812d36fe80b06233805082fa
  | 7, 10 => 0x9b0985389a9081629a3a2cdd9a383f6a99ed0e1c99eba47299d39a8b99c2e0bf999572f6998ff080998c1a00996a544a99283a1e991a769d98f0df7498ef21e698d1cf54987ee2109871d74897be88cd97bb0c79979656a29757991a97457b0a96c9855e967ac339966ae86f965f42d895d7360a958548aa9506cb2f94d7cd7594b456909464037593da54a193d1fa3b93c9d5c8928f3749926ace639267466c91c827d091bbdcff91945fd9915194519126458f9117501e9110daea90d4009890c20f4b90a7af9c9085ce4d901c17b58faa386b8f9cdb348f4736618f212ce38eec82708ee289038e4e612b8e2235c08de891008de4625f8d9f7cfb8d4c72af
  | 7, 11 => 0xa9979555a95088d8a9430d46a93de178a93d9ef2a8dbced6a8b2df49a84c7657a830697da7df69cca7c9973aa70ff54ba6f4aca9a6d67604a626a7f1a5df2d46a5d3210ea596f8baa56db6dba51066fda4cde5cda476667ba454e127a44f2b4aa44db1e9a44775c2a40bee79a3d3bf86a3120dc9a2d4b0bba2d128c4a2c013dda2754b28a23591f7a20951b7a1ff4b3ca147638ea0c97d86a00816c69fdbda659fa9bde39f73db939f25729f9f01d6f19ee8402f9e6d2d9b9e57715f9db3b2ca9d693aad9d56dcac9d2c109c9d2030b59d1992669cb6c4159c7f54e09c60dd669c5450049bc2a4699bada4e99bab27c59b956f4a9b69b2ca9b4066ff9b0e5f31
  | 7, 12 => 0xb68f5d64b63c00ebb6223002b6149251b5cf45d4b58526fbb57b861fb56e394bb55bb435b5582c3eb5179399b4f05d68b4e035c3b3e0c6e7b3c3bd06b37d1e77b31f9b4fb2e5cbcfb2df2d80b2ab3aa7b21132e4b1e2c690b1ce3c7ab15b0a64b151df95b11c225ab0b93c27b0772396b0554e70b050b63ab03d9177b01f7f16afc067caafa095e0af5fa4cfaee706ffaec42b83ae322b3fadf88a58adc0bf04ada54cd5ad3c9579ad0898b4ad0468fbaca577b9ac942925ac16f3faac1622fbac131e25ac124d99abf99103abccc289abcaee65abc4f88baba17a17aafffa6caafa63baaa7b3ef3aa66fef0aa5056b2aa200ceeaa1d5a1ca9f41e6da9c9db72
  | 7, 13 => 0xc332ef13c31497b5c2c60f4ac26c7280c25b691bc19d0f9bc18604b2c1816788c148890ac11c134cc0b38eddc0b3447cc07bc80fc057779fc04f9ca4c047c27ec041c7fec03691f8c0116838bfe2099ebf9eb5febf7ad17dbf16cc31bed35d5dbebb03bdbe86551cbe844f39be006b84bdd6c696bdbd99c6bd816734bd67066dbd5007a4bd0f724abd0af0f5bcb82618bcaeb2babc42ac35bb8b5491bb1884c3babe8c3abaa2c51eba6651f4ba4f1eabb9f1baf6b99d2edcb98de3f4b9012b50b8d73c9cb8c36772b89c9b0fb89a4bd5b87a7b33b85cbcd7b846c6edb82f4b4cb7f81430b7c8b347b7abe818b777c4cfb754e947b725aa10b6aefbcdb690892e
  | 7, 14 => 0xd0e5cc5ed0e5aa67d0ddf4f4d0b97efcd09a947fd07f9071d066fb3ccfcce651cfa4cb5dcf8088dccf7262f4ce30afc8ce229952cdd59e19cd88a925cd3d5fe9ccf54431cceb452acca9240dcc8f832ccc4a92edcc493475cc478247cbedf5bbcbc0b069cb82671bcb7e32e3cb214f4fcb1e4658ca9d48a3ca3e3972c9bb3a42c9b7449fc952a32ec92ddc4bc91b24fdc8a0bafdc86f33eac861f688c7f61b65c7aad043c79e39aac77d6521c6ebced0c6e1bd74c6db6c58c68f7498c67f23bdc67ed741c65abf1ac639282cc5fce653c5f95e5cc5f7f547c5c6048cc5baed76c5afee9bc56630fac518cedfc506b13dc48290e4c4484cb1c439c78cc3aba13a
  | 7, 15 => 0xdd191330dca588b8dc8abbcedc7605b3dc44bed7dc3ecb7bdc2f9540dc1e7956dc185a64dbc2816ddbb49797dbb380bfdb8b9fa6db8828b0db640746db33a2eadb2d4183db126aabdae8fa02dad3b4f7dac79d07da17b84ad98405e5d92e15f4d8f9e9eed8f92d75d8c02ba6d8b3a6c1d8540ed5d803b2e6d7f2c462d7c9d0fdd7c0e84fd79fc674d74b9fccd7244ef1d71d3c72d6cf9d79d682427ad67fb7add67d2d5cd6076318d57533d4d56132d8d4fca1f7d4f9c91cd44bf036d42cda16d40d082cd3cffe8dd3c8e790d39c40ead3984e2ad345fb93d2d081b0d2ca58bcd2b771aad202a09cd1b7081dd1b51155d1b12bfdd1a91410d14c61b5d0e8f49c
  | 7, 16 => 0xeb8a2c20eb5b6847eb1ba777eafbe6e4eab87239eaa59ab9e9d2a346e9615dc4e95de944e8d49d57e8bdf12de8b96856e89db55be835be74e7f9ecdfe7e545a2e7e1bd1ee7c77049e776ca17e776c717e744fa7de65905a8e5eb0704e5d309aae592816be58af982e4f43369e4d7559fe4c54533e4b3fc33e4ae3a4ae47c4251e43dce63e43165f4e42b15fce3d1af63e3c85480e37f4679e36cade1e3408276e2e37376e24d3f82e2443485e22c363be2269ec9e1776341e15e0b92e10476d7e102f5a9e0f8803fe06c77bfdfcc4edcdf6f9a27df046634dedfcd84de6f68a2de635fcdde1a2cf5de096a95ddf25f6fddbed13bddb4559edd99ddf7dd5737c6
  | 7, 17 => 0xf84907b6f81cba4ef7b57b24f7aedcd5f77d9447f76ec7a4f766e720f6be1b59f62ab9b9f5ef30d3f5e3b212f5d07cd1f5a8419df5a78aebf5466ae0f524fdc5f473714bf40ddffff3e928d1f3e1b494f3d3abcaf38b7a51f3872a06f312f003f291af77f25056e8f23ecf1cf1e4bf45f1d41850f1a6c6a7f116c312f0f93e04f0b3f493f0b138d6f0806e1df06f9b64f05f59fff05a6807f040f900ef7bc3b0ef69df70eeaa9cb3ee6744aaee5db8d9ee5c41c7ee23b6ebee0f2c2aeda63b9ded853575ed828e9eed7f06a7ed6113afed3c9defed0e748aed0991efec953893ec48cf8fec3446d8ec18f9fbec0c0acfebea2dceebdb1f48ebbf6fd7eba62559
  | 7, 18 => 0xffa51c9eff6babe3ff369054ff27f417fec11671feb05e48fe9edf05fe9888c1fe4f9eacfdf39789fde618fefdd433f4fdb3b671fd942647fd9364acfd8d0b63fd3cf676fcd3c5d1fc702532fc6ba056fc098cb2fb762a92fb531aaefb48ea22fb44f4a7fb3c0fc5fb3647f0fafeb937fa82cad5fa73d564f9fde3c6f9c1622cf906bdb1f905cab7f8c94348f8b10098f86e9ce7f84ccdcc
  | 8, 0 => 0x1472a59a14577e261398ef5013741cbf13172ba712afea60127e08431203cd3d12034bf411aa665d1134d98b11337061100673930f3fa5900f3ad1d20f0eb80d0e0815b50d82bce40d1f0d050ce9471e0ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b907baf0adca4e30ab35a530a7b81a90a6e173a09de22d10958a757089092cb07db97c8074f5184072f7f9a072b442106eb5efe06a7e25c069910f8068a022605dedabf05133d1404f0cf2c04d9263804c0635404782a1603c5ab7203a207df030b9f2e02364b0c021425eb0207384501dbcf08017be39a012c9525011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x316461b0315b8c382f929ca02ee480802ecb0af82e8161812e5e87332e5ad0f42d964cd22c6412602c07c3d52be60a062b7606152b57d14a2adb030f2a709c1529cf964b29c14690298a64c9294880552946da27292cd5a028d33cda277001772629e4ba254a64ef252c39f925050bbd24adcced248ae7172406283b23d66c0123d4433c237cdf7523771c9923511c7e22628db621b11340216a7a5e21462e59209f6777207f55312073dbac20413c611f6c42e51f598dcd1ebe6d631e7a9e281e1e5e521dedaf2f1d12c60c1cf51ab41cb620801c4f9d401bfa5e071b5837d81aea0a4d19056fde18d249fc182316f117d0b1b81795e897165c07191499daaf
  | 8, 2 => 0x4729fcca4719203d46f8c92a46a00c7e460f7327455186bb44cc331244bce07c44a1f9124424224d43a7e3b543007ac44273a13c4210a9cf41f729fd416b83fa40fbaa51404f1c0b403b100f3ff68f7c3f565a033f4c73e93f22939f3ef803273ed3e4373eb9d19d3eaffdf93e95daab3d79f0be3d4653de3d421e443d4090303cecc7523ceb48163c4fa8a53bef7fd43be217903b860e3b3b7a38d33a93fdb639def1f939b588833918c5e237db8c59378e462f37839df3375cae673740a3f8367490733665029135a63ddb35758c3a351f28e73517af45346eef693415ef49340a2dc333fa8a6f331bd8e232d3b47832624d2e321af5983209bee431cd2cc2
  | 8, 3 => 0x60de9ed76068b1075fd157055faa0f485f42f66a5f0070025ec4e5225e9179445e76f40d5d9313835d85382e5d2be6265d2251fb5d17cb925c99a7b05c09abb45b75e7395b642e405a4f1bf45a3189ca5843cc14583fe4dd57d4acff5759a0dd5709eed656f6dacc5682191155b0691a55802c5955432b30551bf51d54faa4b654e22ead547a381d53af9a6d52d9dbb352c743405288adbf52877815520cb61851e8ca485169f3c25146eedb4fb656414f67b15a4f47666b4f402cf04f3dc68f4f23b3f54d5b0f1f4d1f0d0a4c3413564beff0934b8bd0864ad6c4c94a209931498946894982a83a48729a874824f9f147fe851e47aa8650479eb2bf47311ff7
  | 8, 4 => 0x757993917433b9e7742490e173f2d574739aba4d72e8399172de8bd97265fc27724be98d723112c2722f1a6071ed8a397014b70e6ff842d26fe334a96fdeeb236f18262b6efb5b9c6ecdba586e6463096def1a866ddf9bf86caaddd26c6fb5386c3fb0cc6c3b3fd86c21c35c6c0355d96bdfc9916bd100ab6aef6af06ad2bbe86aad1ab56a08f33d6990f250696c7d4d689a8b93687be4eb686b79bd67faecc967c38335670c27f966b03c9966a83bea668492776673a3f365cf86ba65b7cff0659bd6d4650d018564fe0ced642c250c63e0daa3638ebfe46388f31c637cf86f62e4a824623d59bb61c4ca0961aab76f61705634616e6cfb611f4c9560e28372
  | 8, 5 => 0x891d8b7388f3d1a288d9bf0887eccaff87d44ae6879cb8be878f7c00878bfb778754b390869920c38679d8ee863e8dca85a5fba68529b7e685096e75848e7339845f52cd84515c628429fe23834f78638338b34d82d244e082912c5381a0fddb81825f16816091638147473580f8674380bf2f2980761e00800163fe7fd0a08c7fc58d287f3218677e66cd0b7e439ce07e1a41d17cd1c3137cc8d37b7cc55b347c35fc257c29ac4f7b34b1e67b0410d47a915ed17a73dcc57a72d5957a5260d57a4a86af7a32246e79eed83c79eac4a479e4cdcf79925e6379413ee2789c2ad67824a8177703944876f5200b769239d87680845375a3384475835276757c98e9
  | 8, 6 => 0xa51d260fa46f7ccda4219285a3bc95ada1f93924a1b7ccb9a1798e489f7083209f665d639ed6f20d9ea809f79e6b37349ddc40279d9b0b2d9d99e6009d4346a79c2db8489c0081ff9abe4f199a64342499f3538199eba47299e605dd99d191d899601a5b98a02c33988a940b9856c76d97c1956c971b0b0c971576b396bfd52d969dce7696598bf095b644f095a5e4029575775e95244d06948b2054943c37c09430861d9422854893808039936e5d7d92b76c1d92586433924c0e4492239134916cbbed9117501e90bff9e9904481bd8f07ff298d6196138d217f1f8cf9d90f8c39ef2c8bf9ac1f8af104c38aebb8cd8addefd28abc432d8a1e349e896c6154
  | 8, 7 => 0xbe447e4cbe3cff8dbd919daabd0b56b6bcb08eaabc493651bc2f8825bbe65413bafd5248ba193071b9a9397fb9821a74b94a71c2b917cd8fb8d96746b89cf869b883a0bab873dd03b68da774b5f3d32ab55cf615b4e46663b4ca53c9b428e0a8b4005fd8b30751c1b2716118b21132e4b1969067b0def860afe6373aaf29480eaf18598aaed3962eaec60e88aec42586ae42d19aade478c5ada8e087ada2c284ad512624acd12ef0ac905a35ac857047ac03c689abd6dc81aaab0016aa57ed2ba9dcb0daa8b166afa8adeb37a8a06769a87d0737a854886da81a4110a7b6a8d1a7b45779a7a52599a787170ba7325707a729c84aa6c36e48a641cd3da595d4a4
  | 8, 8 => 0xd7202886d5785759d56e1b5dd56a2110d513ef94d4a1fb70d4029aa7d395ba5ad3261dd9d2f20251d2cc32a8d2244e5fd18f0176d1866965d12c9509d0c5d5bfd0a04b2ccfeaf2a6cfe6bf07cf56029bcf3c511ccf2bfc21cee4c0d7cd75390ecd6a2309ccf611f9ccc3229fccaea0ebcbf52518cb9ed109cb0bf4d2caea6e3dcaada87dca6f605dc9ebfcccc9eba3e0c9723d2ac92832a7c8f9ad78c8df9adec88e04d1c7d6cdfec7b2b977c6961c3bc665ab70c5d12534c5abd77cc5abd254c57e8c6bc550af1cc520b378c4724e40c401c7bcc3c94e1ec33e8f23c28895cfc1c961a3c1a17268c1666d39bffa6377bf932072beaa9bedbea0b357be46a967
  | 8, 9 => 0xf0fa02bdf0f93e04f0cb414af09d6ea6f062e301efced22eefbf048eef83ac5cef463ff4ee48f08aedaebc5ded4cb68ced143264ec4d3744ec49cb77ec02065ceb9a0147eb94363ceb693e5beb5d2db6ea35130de9c11186e955a311e90c618ae8b74285e7b46f4be7ab016fe7919837e6ede709e65117a9e646e807e5b9d19ce59bb07ae4f1973be43e99c8e2b31bb3e2699555e19a597ce17f6a1ee11b01c6e079795be052c65fe0197569dffc3c88df3041e7dd4e61d9dd2676c2dcae7700dc730046dc400327dbcd82d2db22e5a3da3e4308d9ce1a0cd9997548d980a4dad965f631d96314cbd9572f2ed8a178c2d85ec19bd76b586dd74a8cf3d744e4e4
  | 8, 10 => 0xffdc5800ff4ee851ff42f187ff1600c5fe4a5a22fe02d276fdae81a5fcfd74c7fc481500fbd7cab9fb7f6cb6fb6d6566fa8ae9a3fa7fc083fa3b72c5fa0434e2f7e6f7f4f7965a78f76ac41ff6b1a46cf6775773f5e2e823f4ea3e47f4e5aef1f4d53b27f4a87c20f49d0e79f4985f28f42ebc7ef2cdd8a2f29d48ebf2806609f1714c2bf16dda4df1551f9cf110d2ecf0fd7c3c
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c439c78cbe137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa42271acd78dd15d5932113753dcd06b831c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10040388ca19062a00800dc16015301e22306418a80200000001004000000000200800009c06454302000b06282a6020027058054c040000000200800009c06454302
  | 6, 0 => 0x3286418a6020005898054c0400c62288a981000944609530100000640a84040027019350c040062b0864180800000000000000210ca21260200048d8054c0400c42288a9810018445115301002306a1aa6020000019150808000b0b00a9808001e16015301000000000000000650c8314c0800ca190629808001216015301003188a22a6020037099450c08008c19062981001c42640e3010000000000000001610d054c04008a3188a980801d44350c302001288c12a6040062114454c04000f0b00a980800c86150c302
  | 6, 1 => 0x1902c02a6020063114454c0800000a8051010018845115302001906a0a86040025118254c08000000000000000dc26514301002306418a6020042194424c04002c22a0a9808018845115302003a886a1860200460d4354c0800c62288a9810005436055301002306218a6020071099450c040000000000000011c25494302003108a22a60200650c8314c080084328849810009c064123010003c4c02a6020000000000000008a3188a98100194320c530100218ca21a6020062114454c04008c1086298080118350d5302
  | 6, 2 => 0xb04a82a6020043194434c08004a2304a9808000015095202003086a1aa6020032058054c04006e1328a18100194320c5302002306a1aa602002600e054c0400c42288a9810010865109302003188a22a6020027015018c04006e1328a18080118320c5301003a886a186020000016150808002c01c0a9808009446095302003108a22a6040046518054c040000000000000000000000000001b84ca2860400460c8314c0800ea2128418100118350d5302003a886a186040047095250c04004e0322a18100000350c8202
  | 6, 3 => 0x210ca21260200650c4314c04000000000000000d816015301002306218a6020005858054c04000000000000000dc26514302002306418a604007510d430c0800091300a98080118350d5301003284218a6020025118254c04002c2120a98080188451153010003c2c02a6020063114454c08004c12a0a9808010865109301002306a1aa60200160c5054c0400ec1900a980800121601530100000000000000063114454c0400641b00a9808010865109302001386c02a6020017015028c04006e1328a181000c8460c5302
  | 6, 4 => 0x2306418a60200160d5054c04002c10a0a980801d44350c301001ba2c02a6020046115054c04002c1900a9808001616015301003286418a6040036458054c0400ea21284180801c42640e301003188a22a602007510d430c0800e221a861808001e16015301003108a22a604000000e15080800051b00a980800000000000000208c620a602000001915080800ca19062980800c836015301001b84ca2860400460c8314c08006e1328a180800c8460c5301003a886a186040017015028c0400c42288a98080118320c5301
  | 6, 5 => 0x3108a22a6040032058054c04004a2304a981000d836415301000b06402a6020000055150808008c1906298100194320c53020001c2c02a6020000000000000008c190629808000000000000001b84ca2860200460c8314c04004a2304a98100118350d5302003a886a186020042194424c080000000000000000006454202002306418a6040000054048808008c1a86a98100194320c5301001306402a6020037099450c0800c62288a98100000160152010038886a1860200058d8054c04006423062981000dc26514301
  | 6, 6 => 0x142c02a6020063114454c0800000000000000000000000000013a2c02a6020026058054c04004a2304a9808009c06412301003884c81c60200018d8054c0400ca1906298100194320c53010003c6c02a6020000000000000008c1a86a9808005803815301003286418a60200460d4354c080084328849810009926015301000242c02a6020063114454c0400648b00a98080194310c530100218ca21a6040047095250c0800ea2128418100194320c5302002322c02a60200354d8054c04004c8b00a980800c836015301
  | 6, 7 => 0x3108a22a602000000000000000641b00a98080118350d530200000000000000037099450c0400641b00a980800d4610d5301
  | 7, 0 => 0x4c82a40200001090488080000108429008000004806201000006480c402000000000000000003188a901000000000000200000000000040000099038808000000000000800003210c202000000702c4040000114454804000000c05100800004140a202000008c18a40400000000000040000310869010000042508202000008a81440200001180548040000310629008000006514202000000ca28402000001903880400001b04a900800003100a202000000c81c404000000000000800000a82a9008000006454201
  | 7, 1 => 0xe01880800000322a10100000350d520100000090144040000104028808000021003101000006211520200000070244020000194434804000019207100800000640a20100000000000020000194424808000021a861010000061095201000006418a404000010d0488080000000050810000003806201000000000000400000953208040000000000000000006406201000008c82a40200000d4354808000001c0510080000610d5201000000c9a84020000184454808000000000001000001640e202
  | 7, 2 => 0x64024402000000000000800002288a90100000324c8201000000a80c402000018c42480400000340a9008000042508202000002c02a4020000000000008000031086900800000000000200000000000040000019038808000031062901000000380620200000072104040000054154808000012a4a1008000005812202000006218a40400001054108040000188629008000032012201000000000000400000d802880400000b00a900800002100e20100000000000000000054048808000003203100800006110d202
  | 7, 3 => 0x4c81c404000008501880800001b2051008000063109201000002c02a402000010942080400001900b1010000000000000000000702a4020000016018804000020a0b1010000000000001000000b22a402000008405480400002306a9008000021085202000006202c40400000c8048808000000000000000000180a2010000042024404000001201880800003188a9010000036095201000006418a402000011831480400000240a9008000062115202000006482a402000001a05480400001906290080000460d5202
  | 7, 4 => 0x4c02a4020000000000008000001c0a900800004511520100000000000000000115028808000010a07101000003210c202000006c014404000000000000800001906a101000006110d201000000c8244020000184254804000031062901000000381620100000ca18a40400000d4354808000001c0510080000610d52010000007024404000001915080400003288490100000424c8201000000b01440400000c83148080000318829008000005406201000000000000400000c8314804000001c031010000000000001
  | 7, 5 => 0x4000018905880800000240310080000254062020000000000004000018835480800002306a90100000324c8201000000000000400000120288040000000000010000000114102000000000000000000c901880800003088a9010000045115201000008c18a404000001502880400003086a9008000041504201000008680c4020000188314804000000000001000000640a20200000c418a40200000c805880400003108a9010000065109201000004c81c402000001604880800002080b1010000000000001
  | 7, 6 => 0x6a1aa4020000000000008000001c09100800000000000200000000000000000099450804000032886901000002540e20200000000000000000109420804000019264101000000640a201000000000000400000000000040000000000000000021012201000000b00c40200000c43148080000192071010000061109201000006218a4020000099038808000000000000000004350c202000000c80c40200001842548080000192641008000036015201000000721a40200000c90488040000000000010000000000001
  | 7, 7 => 0x4a814402000001902880800000000000000000654c8201000002c02a402000010d05480400003108a901000003201620200000000000040000019038808000013207101000003600a2010000000000002000000e058804000031884901000000000a1020000000014204000000e01880800003188a9008000000000001000000b024404000001a320808000002484101000000000a101000006418a4040000000000004000002c03101000006110d202000006400c40400000001504080000000000010000062016202
  | 7, 8 => 0xb02a40200000120288040000000000008000000000002000008c1aa4020000012018808000003205101000000000000200000c21aa404000005415480800001300a900800000640e20200000640aa40400000d825480800000240a9008000000000000000000000000000000c8314808000000000001000004511520200000ca21240200000c8314804000002c8a9010000000000000000006a80c4040000016038808000019086100800006210d202000006401c40400001883148080000000000010000000012102
  | 7, 9 => 0xb014404000005805480400000328a1010000000000001000006c014404000000e018808000021284100800000000000000000c222a402000000000000800003080b1010000006514201000006218a40200000d435480800000240a900800004511520200000070244040000000000008000010a09101000003140a201000000001c202000009945080800000322a100800002108520200000000000040000058054804000002c091008000046095202000008c18a404000018442480800000000000000000038d5202
  | 7, 10 => 0x18831480800002304a901000004300a2020000064824404000000000000000002306a9010000065109201000000001c204000001625480400001906290080000610c8202000008c1904040000000000008000021a861008000043412201000000c92840200000d805480400000000000000000460c520100000000000020000099038804000021205100800000640a2020000064218404000001902880400001900b100800002640e2010000000000000000009903880400003188a9008000000000000
  | 7, 11 => 0xb18a4020000016048808000019009101000001505520100000000000040000118054804000000000000800000640e201000006a19040200000d902880800001328a1008000005812201000002c82440400000c8314808000000c09101000006510d20200000ca18a40200000580548040000308849008000062115201000000c80c402000018c4548080000190629008000036015201000000b014402000011831480800002288a9010000006494201000008c18a402000009504880800001906a90080000214c8201
  | 7, 12 => 0x8482c40200000c403880800000000000000000611092020000062814404000009903880400001328a101000000180a20200000c41aa40200000d504880800001b0051010000021085201000006c12a4040000098054804000000000001000003210c201000008280c404000018443480800000000000080000620d520200000c6212404000011501880400000b00a900800006210d202000006402c40400000d4354808000000003081000002640e2020000007024404000005805480400003088a9008000025494202
  | 7, 13 => 0x4c81c40200000d43208080000190031008000026514202000000c82440200000d805480400002306a90100000048062020000084a104040000185058808000002c86101000000640620100000070144040000184354808000000000001000006110920200000ca18a40400000000000080000032051008000045115202000000b0144040000118254808000021a861008000000000000000000700c402000000e4148080000310629010000000000000000000c81440400000541548080000310629008000003915201
  | 7, 14 => 0x8c18a4040000000000008000020a8210100000460c5201000002a0aa4020000000048408000000000001000004640e202000006401c40200000000000000000000000000000000000001000000ca2840400000d435480800000b00a9008000003812202000000720840400000c84348080000000000010000000000000000008a82a4020000000000008000031086900800000651420100000421904020000185320808000003464100800001540a2020000000000004000010932080800003108a9008000061095202
  | 7, 15 => 0x1601880800003108a9010000016015201000004c81c4040000118254804000000005080800004350c202000000c81440400000842148040000000000008000000000002000006402c4040000194434804000000000001000002640e202000000000000000000000000040000000000000000006494201000000000000200000c932080800001b005101000000005410200000c41aa404000009904880400003188490100000324c8201000006c82440200001944248080000190861010000032054202
  | 7, 16 => 0x428144020000019028808000012a4a1010000046015201000004210a4020000000058408000001c0b1010000000000000000000c81c4040000115018808000023062901000003200a202000002a0aa40400000d432080400003108690080000620d5202000000c9a8402000001a32080800003088690080000210c8202000006400c4040000118354808000032862900800003200a2010000000000000000018c4548040000000000010000003806201000006402a402000001631480800003180b101000000580a201
  | 7, 17 => 0x2000000000000000001908610100000000000010000000000002000011825480800000322a101000000480a202000000000000000000c805880800000328a101000002640e20200000c41aa402000011831480400001b00a900800000480620100000828244040000000000008000001c8a9010000004915201000006c12a40400000150188040000188091010000000000000000008a22a402000001615480800001328a10100000620c5202000006401c404000018831480400001aa05100800000640e201
  | 7, 18 => 0x4a928402000018442480800003088690080000320122010000064990402000001a32080400001b00510080000425082020000082024404000000003840400000b00a90080000350c8202000000c81c40400000c801880400000320910080000620d520100000000000040000184254808000018862901000004640a202000002c02a402000001901880400000000000080000650c5202000006a1aa4020000000250408000001c09100800000640a20100000ca21a4020000016028808000021a861008000003815201
  | 7, 19 => 0x8a22a402000001635480400002306a9008000021416201000006400c404000000602880400001908410100000000000010000000000002000018831480400001b02a90080000360952010000084a1040400000c93208080000000030810000032016202000006401c40200000000000080000032071010000000000002000004a80c402000000000000800001328a1010000063109201000000d02a402000018c45480800000b00a900800006210d201000000000000400000d44308040000000000010000032016201
  | 7, 20 => 0xb0244040000184254804000018a03100800001500a202000006402a4020000000000000000001c0510080000610d520100000ca21a404000000000000000002304a900800004350c20200000000000040000000048408000021a05101000003210c20200000c282c4040000000000004000000000001000000480620100000000000040000000000004000012a0710080000610d52020000000000004000001945080800003288490100000320c520200000c41aa404000018442480400000002a081000004240a202
  | 7, 21 => 0x429904040000105410804000000000001000000640e201000006c014402000000003840800000248a901000000640a202000000718a402000018c424808000003205100800000580620200000ca18a404000018843480800003088a9010000032016201000000c81c4040000099038804000012a0a9008000065006202000000b014404000009525080800000000000000000000000000000064024404000001a32080800001a86a90080000064d4201000000702440200000c80188080000032051008000006412201
  | 7, 22 => 0xb00c40200001182548080000000000000000061109201000008c1aa4020000109038804000000000000000000190c20200000c221a40400000d4354804000001c0b101000000481520100000000000040000099038808000000000000000001640a202000000000000400000c9320804000000000000800002100a202000000301440400000000000040000190861010000021085202000000001c20400000c805480400001a8641010000036095202000000a81440200000000000000000190071010000042406201
  | 7, 23 => 0xb0a840400000c8048804000000000000800006110d202000004218a4020000095320808000002c051010000000000001000000702c402000010d43080800000000000000000000000000000064990404000010d05880800003108a9010000006406201000000c8a8402000000e430808000000000001000003210d20100000c212a4040000188354808000000000000000006510d201000002c02a4020000099450804000032862900800002640e202000008482c404000000e02880800003086a9010000031415201
  | 7, 24 => 0x6280c404000000602880400000320710100000610c8201000004c02a40200000d8254804000012a0910080000324c8202000000000000200000000000080000034641010000032016201000006a19040400000990388040000318849008000006815201000006400c4040000000038408000000000000000003210c201000002c02a4020000054154808000031086900800000640e2010000082a08404000000000000400000000000100000460d520100000ca18a404000009525080400002120a90080000650c5201
  | 7, 25 => 0x6c02a40200000c83548080000000000008000061109201000006218a4020000019018804000001c6290100000620d520200000070144020000184354804000001c03101000006510d202000006c02a402000000000000400000b00a9008000032016202000004c02a4020000084058808000002c031010000000000001000000001420400000000000040000190071010000005815201000004210a404000001202880400001920510080000058c8202000006402c402000001902880800000b00a9008000000000001
  | 7, 26 => 0x8000019003101000006310920200000c2a18404000018843480800003088a9010000063115201000004a928404000000000000400000b00a90080000000000000000064024404000000000000800000000000100000415042020000086a1840400001182548080000000090810000003816202000002c02a4020000099450804000018a0910080000000000000000084a104020000019048804000000c2a901000000180a20200000c212a40200001080288080000000000000000000000000
  | 7, 27 => 0x6421840200001193208080000190071010000041504202000000000000000000191508080000024051010000000000002000000c8144040000000000004000013207101000006241620100000ca212402000001903880800001906290080000324c820100000030144040000000000008000023062901000003210c2010000000000004000010904880400002304a90080000360952020000000000000000001502880400000320910080000068c8202000000b0244040000058054804000020a821008000003855202
  | 7, 28 => 0x6400c404000000000000000001080b100800000640e201000002c02a40200000d82548040000212841010000061095202000000000000000000d43208040000032071010000000000001000000b02440200000d9048808000019003100800000540a201000006482c40200000c8430808000018862901000000380a20200000c21aa4040000000000008000010a05101000000001610200000ca18a404000001601880400003286290080000210852020000086a184040000012430808000000000001000000580a201
  | 7, 29 => 0x8a22a404000019442480800000000000000000320c5202000004c81c40200000c804880800003106a900800004340a2010000000000000000018831480800001900710100000364152010000082a0840400000000000040000000000000000003816202000002c02a402000001642080800000b00a9008000026015201000006401c402000000004840800001aa0310080000214062010000000000004000018c454808000032886901000000381620100000c222a40200000194508040000308869010000046095202
  | 7, 30 => 0xb0144020000095250804000002c091010000000000001000006422a4020000006028808000031a0b10080000464c82010000062190404000001601880800001900a900800003609520200000c22124040000000000008000002c0a90080000314122020000009014402000010d4308040000024031010000062115201000004a814404000018c42480800003108690100000310c5202000000c928402000000e354804000000000000000002601520100000648144040000085038804000012a4a10100000324c8202
  | 7, 31 => 0x4c81c4040000188414804000001c05101000006510d202000000b02a4020000000000008000000000000800000000000200000090aa404000000e05880800001b04a90080000320d4201000004282c4040000184454808000000000001000000580a202000006a82a40200000000000080000212841008000021415201000000000000400000d4354808000001c0910100000650c520100000c2990402000001a320804000018862900800006311520100000c422a40200000c80188040000190829010000000000002
  | 7, 32 => 0xc62124040000000000000000000003081000000000000200000c421a404000008421480400003288490080000320c520100000000000000000000000008000012a4a10100000350c8202000008480c40400000c8048808000019082101000002640e202000000000000000000d50288080000032051010000000000002000000001420200000d432080400000000000000000000000000000000000004000000002840800003188a9008000015055201000006401c402000011805480400001b0051010000016015201
  | 7, 33 => 0x84a104040000000000008000031884900800003201220100000000000020000019038808000002c0910080000310c5202000000b12a404000000000000000003108a9010000061115201000000c8144020000000000008000030886900800004350c201000008481c40400000060288080000192641010000032416202000000700c40200000d8254808000021a03101000000640a202000008682c40200000c845080400002306a9010000061095201000000c8a8404000011825480400000240510100000620d5201
  | 7, 34 => 0x6a82440200000c80588080000000000008000005406201000000d19040200000850488040000132071010000061095202000006400c402000018c454808000001c2a1010000000000002000002a0aa40400000c804880800003088a900800000000e10100000c41aa402000000e02880800003086a90100000000541020000000000000000001a3208040000132091010000005806202000008c1aa4040000000000008000019003100800000640e201000004c0aa4020000019048804000000000001000000390d202
  | 7, 35 => 0xc682c40400000d4150808000010807101000000380620200000c282c404000019443480400003188a90100000058d5202000000702a402000018845480400000000000100000321152020000082a08404000009903880800002300a900800003200e2010000000000004000019442480800001084290100000320c5202000004c81c40200000990388040000034641010000000054102000006400c404000000e0588080000230629008000000000000000006401c402000001904880400001328a1008000000016102
  | 7, 36 => 0x1840800001900a90080000000d41020000000000004000019532080800000000000080000064d420100000000000040000016018808000012a4a100800000640e2010000064024402000018443480400001328a1010000000000002000000c8a8404000000000000800003108a900800000480a202000000000000400000c805480400003200b10100000058122020000000000004000018442480800003220b1010000000000000000008c12a4020000000038408000019264101000003200e202
  | 7, 37 => 0x1000000000000200000c621240200000000000000000310869008000061115202
  | 8, 0 => 0x2c204000000021040400000002a8810000000000001000000000000000000000000080000000050808000000016102000000000c2040000000320404000000007081000000000a102000000000000000000003544080000000840810000000000001000000000c204000000031440400000008688100000000c81020000000190204000000000000400000004a8808000000012101000000001c2040000000320408000000082081000000001210100000000000040000000000008000000003081000000010c102
  | 8, 1 => 0x228204000000021040800000008a8810000000016101000000000c204000000043040400000004a88100000000000000000000192202000000002840800000000b080800000000000100000000242020000000000004000000000001000000000e102000000000000000000000184080000000640810000000006102000000001c2040000000424408000000042881000000001610200000000a82020000000214404000000000000800000001210100000001a82020000000454408000000009081000000000e102
  | 8, 2 => 0x1922020000000000004000000003081000000010c1020000000190202000000003840400000008a88100000000000020000000014202000000015040400000008a08080000000851020000000024204000000002840800000008688080000001051010000000000002000000000000000000006208100000000161010000000108204000000005840800000006a08100000000000000000000000004000000002840400000000708100000000161020000000014204000000000000400000000000000000000c8102
  | 8, 3 => 0x1420200000004244080000000640808000000105102000000002c20200000003504040000000050810000000006101000000002c204000000025040800000006408080000000c81020000000192204000000004840800000006a88100000000121020000000218202000000003840800000000000100000000841020000000000000000000004840800000006a0808000000016102000000001420400000000484080000000648810000000095101000000002420200000003204040000000030810000000000001
  | 8, 4 => 0x20000000414408000000064081000000001610200000002282020000000154404000000000000000000000610200000002182040000000000008000000003080800000000a1020000000000002000000004840800000000000100000000d51010000000000004000000005840400000004a8810000000000002000000002c2040000000048408000000003081000000000e101000000002c204000000035440800000000b080800000010d101000000022a20400000000384080000000840808000000000002
  | 8, 5 => 0x2c2020000000018404000000064080800000011410100000000aa20400000000000000000000648810000000000002000000001c20200000000584080000000640808000000000000000000021020400000004244040000000820810000000105101000000000c202000000003840800000002a08100000000000000000000014204000000032040400000006a0810000000000002000000001c20200000002144040000000640810000000000000000000000000400000000000040000000050810000000015101
  | 8, 6 => 0x1902020000000028408000000007081000000000a1010000000024202000000001840400000004a8808000000105102000000001c202000000000000000000000708100000000c8102000000000c2020000000028404000000062080800000000e102000000010a2040000000454404000000005080800000009510200000000aa204000000001840800000008608100000000c81020000000000004000000001840800000000908100000000c5102000000002a20200000003544080000000090808000000016101
  | 8, 7 => 0x21a202000000032040400000004208080000000c410200000002082020000000048408000000086881000000009410100000000aa202000000000000800000000908080000000951020000000000002000000032040400000008608100000000061010000000108202000000001840800000000508080000000d5101000000001c202000000004840800000006408080000000c91010000000228204000000000000000000008608100000000d4102000000021a204000000003840800000000b0810000000108101
  | 8, 8 => 0x18a202000000002840400000008a080800000000a102000000020a204000000000000800000000000000000000c81010000000192204000000002840800000006408100000000d4102000000000c20400000000000080000000860808000000000000000000021020400000000584040000000000010000000054102000000000000400000000000080000000848808000000006101000000002c20200000003204040000000070808000000085101000000022a20200000000544040000000070810000000000002
  | 8, 9 => 0xc20200000000184080000000820808000000109102000000001c2020000000054404000000064081000000000e102000000010a20400000003104040000000000010000000000000000000002c2020000000048408000000000000000000000000200000000aa2040000000250408000000009081000000000a1010000000024204000000001840400000000308100000000c4101000000001c204000000031040800000008408100000000c81010000000108204000000003840800000000a88080000000d5102
  | 8, 10 => 0x2420400000000584080000000420808000000055101000000000000400000000584080000000070810000000015101000000000000200000004204080000000070808000000006102000000002c202000000000000000000000508100000000c5101000000019220200000004504080000000070810000000109102000000021820200000004144080000000420808000000016101000000012a20200000004144080000000090808000000000001000000021a20400000002544080000000000010000000000000
  | 8, 11 => 0x18a204000000003840800000004288100000000000000000000014202000000000000800000008a881000000000000100000001902040000000354404000000084880800000000610100000000aa20400000003204080000000000000000000104102000000002a202000000000000800000000b0808000000015101000000000c204000000031040800000000508080000000d410100000001282020000000354408000000064081000000000e101000000001c20400000000484040000000000010000000012102
  | 8, 12 => 0xaa204000000015040400000006a080800000000000100000000142040000000054404000000082880800000010d101000000000c204000000000000000000006408100000000941010000000014202000000035440800000000908080000000941020000000014204000000004840800000008a081000000001610200000001082040000000000008000000084081000000000a101000000012a202000000003840400000000908100000000c9102000000002c204000000031440800000000000000000000c8102
  | 8, 13 => 0x22a2040000000320408000000003080800000000e101000000000c2020000000450408000000064881000000001210200000000000000000000000000000000000000800000000000000000000a8202000000002840800000000b08080000000c51010000000000002000000041040800000000908080000000c8102000000012a20200000000384080000000090808000000085102000000018820400000000484080000000030808000000016101000000001c2020000000424408000000082080800000000a101
  | 8, 14 => 0x4000000004840400000000000100000000c810100000000000020000000314408000000084881000000000000200000001aa202000000000000000000000308100000000161010000000014204000000003840400000000908080000000c4102000000001c20200000002504080000000868808000000105101000000002c20200000000584080000000840808000000104102000000001c20200000000484080000000000000000000016102000000000c204000000015040800000002a0810000000084102
  | 8, 15 => 0x208204000000002840800000008608100000000161010000000228202000000000000000000008408080000000061020000000190204000000015440800000004a08100000000c810100000000a82020000000434408000000000000800000001210200000000000040000000000000000000042081000000000610200000001902020000000038404000000042880800000000a102000000002c2040000000054404000000064881000000000a10200000000aa20200000000544040000000050810000000006101
  | 8, 16 => 0x2c204000000035440400000006408100000000541020000000190202000000041040400000000708080000000851010000000024202000000005840800000000000080000000000020000000024202000000000000000000002a88080000000161020000000212202000000031040400000000508100000000c5102000000001c20400000000000000000000030808000000000001000000002c204000000003840800000006a8808000000000000000000000000200000000000080000000848810000000006102
  | 8, 17 => 0x908080000000c5102000000018a202000000025040400000000b0810000000012101000000012820400000003204040000000000008000000015101000000010a202000000021040400000000000080000001141010000000000000000000032040800000004a88100000000c51010000000208204000000002840800000000908080000000161020000000192202000000000000800000006408080000000000000000000190204000000043440400000008a0810000000000000
  | 8, 18 => 0x10820200000000584080000000050808000000012102000000001c2020000000054404000000064880800000000000100000000a82040000000048408000000005080800000001610100000002102020000000000004000000007080800000000610100000001902020000000434408000000064081000000000a101000000000c2040000000000008000000084880800000000a1010000000188202000000035040800000000308080000000000020000000000002000000001840400000008a8808000000105101
  | 8, 19 => 0x18a20400000000584080000000000000000000016102000000018a2020000000000000000000086080800000000e102000000002c2020000000320404000000084880800000000e10100000001902040000000414408000000009081000000000e102000000000c2020000000054404000000000000800000005410100000002082020000000018408000000042881000000000a10200000001282020000000454408000000009080800000000610100000001902040000000054404000000003081000000000a102
  | 8, 20 => 0x1a8204000000002840400000008a8808000000006101000000002420200000000584080000000640810000000000001000000002a202000000045440400000000b080800000001210200000000a8204000000000000800000000508100000000151010000000190202000000003840800000008a880800000000000200000000142040000000320408000000000000000000000a101000000021a20400000000000040000000090810000000054102000000012a204000000003840400000000000100000000c4102
  | 8, 21 => 0x108102000000000000200000000284040000000000000000000104101
  | 9, 0 => 0x400000000000040000000000010000000000002000000000000200000000000080000000000008000000000002000000000000400000000000040000000000010000000000001000000000000400000000000080000000000010000000000001000000000000200000000000080000000000010000000000002000000000000400000000000080000000000010000000000001000000000000200000000000080000000000008000000000001000000000000200000000000080000000000010000000000001
  | 9, 1 => 0x8000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 11 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 11 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 35 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 35 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 277 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 277 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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
private theorem z7_896 : ∀ i, 896 ≤ i → i < 905 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 896 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 905 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832)) (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896))))))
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
private theorem z8_464 : ∀ i, 464 ≤ i → i < 472 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 464 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 472 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 32 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282061495134030952073396237891534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [6, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110845__k11_aux

theorem PEqualNP.Outside.V_meta_110845__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061495134030952073396237891534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061495134030952073396237891534848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110845__k11_aux.upper, PEqualNP.Outside.V_meta_110845__k11_aux.lower⟩
