import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101104__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0fff000000000f000000000000000fff0fff000000000f000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfff0fff0aa000000f000000000000000fff0fff0aa000000f000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfff0cccc0000f000000000000000fffcfff0cccc0000f000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffcfff0eecc0000f000000000000000fffcfff0eecc0000f000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 60), (36, 100), (40, 104), (44, 60), (44, 108), (52, 60), (52, 116), (56, 60), (56, 120), (68, 100), (72, 104), (76, 108), (84, 116), (88, 120), (92, 124), (96, 100), (96, 104), (112, 116), (112, 120)]
def r1sG : List Nat := [28, 36, 40, 44, 44, 52, 52, 56, 56, 68, 72, 76, 84, 88, 92, 96, 96, 112, 112]
def r2sG : List Nat := [60, 100, 104, 60, 108, 60, 116, 60, 120, 100, 104, 108, 116, 120, 124, 100, 104, 116, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [123369584093284, 123335157245032]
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
  | 0, 0 => 0x781fece3c21b6742d3dffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffce3d35b6f56d7dfff56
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

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(25, 89), (28, 60), (29, 61), (29, 93), (36, 100), (37, 101), (40, 104), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (68, 100), (69, 101), (72, 104), (73, 89), (73, 105), (76, 108), (77, 93), (77, 109), (81, 89), (84, 116), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124), (96, 100), (96, 104), (97, 101), (97, 105), (112, 116), (112, 120), (113, 117), (113, 121)]
def r1sG : List Nat := [25, 28, 29, 29, 36, 37, 40, 41, 44, 44, 45, 45, 52, 52, 53, 53, 56, 56, 57, 57, 68, 69, 72, 73, 73, 76, 77, 77, 81, 84, 85, 85, 88, 88, 92, 92, 96, 96, 97, 97, 112, 112, 113, 113]
def r2sG : List Nat := [89, 60, 61, 93, 100, 101, 104, 105, 60, 108, 61, 109, 60, 116, 61, 117, 60, 120, 61, 121, 100, 101, 104, 89, 105, 108, 93, 109, 89, 116, 93, 117, 89, 120, 93, 124, 100, 104, 101, 105, 116, 120, 117, 121]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [124439047727204, 93686612187492, 49603875005500, 62901698716732, 84787708323929, 124438980617320, 101400375278696, 123335241193828, 124439634929764, 83752354659428, 62798619501628, 62901094736956, 101349640987708, 123339536099428]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfeb3262beff2c369d54bc68fade5e7b7aa069971926dcb3843ec683e
  | 5, 0 => 0xd7e2a30fd74b73fbd387886fd2d03a97c897d527c13fd9f4bf085873bdebc677bc1c950eb58f5e0cb17cb57ab1246916b04a177eafb750abac252ae5a7ab6eafa708b5eba1f53875a1d3614e9d15e39e93d344d193b048ff901ae0278249e94b822eaa6981e3472a81c3f8aa7de0cb4c79ca76ad7876f32574f3892073e0094d7056d6346f92113d6e757f416be687506ae53fd8699628f662ebd71461ae21e059c610fe5851d2e65744539457394eda516f0df846e939d646059e2243d8d4f2438b1e9b4003b0223b60e0cd29312ce02589ac661f712f3b1b7634f3180e1c5d13b3bce913843ae7118d3fde0e9521f60bc63bec06b8041d0660f2be02b733ec
  | 5, 1 => 0xfeccb58dfe345c7cef1cdb1cede32212ea855ab1ea697643e74a61b6d8ad6b79
  | 6, 0 => 0x663b838f65b553b56478d98762fb93fc61ae21e05b719aa55b088ec55ae2ed60554b3152550da7c4537bc0f44cb77321456ebd2244bcb20b445cfd9b4406d36a43ed0d0b43459c033ed383c43cc3300e3c5dacc63c4285ed3beb15943b42634e3ab3b609397ce6d239449ceb34ca3c1f349c0543345f24ad34311f753178ef1d2ed027302c07dfb32bfbe48729605de028894ab4258868f3251607302501f3f023d79c13230fc9072253daa81d8ee6f61a3d0cf51835ab3a1818d50e17f7c4d0176dbcaf135681860e3ddf2e0c33af110aa630da0a89ffb009dd871f06f0b1cb06a8ad4205e6eda104b6b3e704958a0f040579be03c590ed0292bd3400cc62f9
  | 6, 1 => 0xcf57856ece189fc0cc8fa5d9cb8884bec897d527c600064cc54e5d6bc2a6f23fc28257bbbe4f127fbdc46414bd54db6ebbf9d0d5b92df7d8b5cae217b3e497bcb355ea77b0f9ce72abcad849ab927ca7ab643628aa2f3cf5a8f12e09a5bd370ba455e3d3a418ba4da38004c09ff5a5989d952cbd9cc79a979c79d0819b8a75cc9aceb855959baac09515c29894ba4b7f9444cde98c700fe18be36ea68b63455085f13fbb85629276820111d481c1113881ab09367df7bdbe7d9a8d127d6910797d33b5df7a9f80fe763606e7742122b773bf584e7330ab09731587a7731430b772b00a0c7151dd38706a28d46fd08d8f6f92113d6f868d206e867880668cf683
  | 6, 2 => 0xff52d293feaf2b45fc07e3dafb3ba15ffb08c3ddfa0dd59ef67356c6f341b56cf2f64bf6f23c4207f05f58e3efff03b6efda3687ee23f47debb7bc15e88cdf7de6ec9396e269e89ce04a872ddde72370dc29082cdad98c86d92520d6d7ca5fdad61221bdd3aa1b22d32cb70ad11059c6cf75c9db
  | 7, 0 => 0xfe062aa8f476c5d5f36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eb31c75feab927ca7a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7330ab097225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb150560ced4962669d459f7b62328aca9e3012a4f72b929a811a9e14f319fc30e913fcf83813568186040579be
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc0000000000000000000000033000000330000003300000033000000ccc0ccc000000000c0c0c0c0000000022222222222222222222222222222222cccc0000cccc0000cccc0000cccc00033003300220000003300330022000000c0c0c0c000000000c0c0c0c0000000033333333333333330000000000000000
  | 0, 1 => 0xcccc000000000000cccc0000000000033003300000000003300330000000000cccccccc8800880000000000000000033003300220022003300330000000000cccccccc8888000000000000000000033330000222200003333000000000000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030
  | 0, 2 => 0xcccc000088880000cccc0000888800030303030202020203030303020202020cccccccccccc000000000000000000033003300220022003300330022002200cc00000088000000cc000000880000000330033113311330033003311331133cccccccc00000000cccccccc000000022220000222200003333000033330000
  | 0, 3 => 0xc000c000c000c000c000c000c000c0033303330333033300000000000000000cccccccc00000000cccc00000000000222200002222000022220000222200008800000088000000880000008800000330033003300330000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333222222220000000000000000
  | 0, 4 => 0xc0c0c0c0c0c0c0c0000000000000000333333330000000033003300000000000000000000000000cccccccccccccccf3330000333300000000000000000000cccccccc88888888cccccccc000000030303030303030303030000030300000cccc000088000000cccc0000880000000330033003300330033003300330033
  | 0, 5 => 0xcc00cc00cc00cc00cc00cc0000000000000333300003333000033330000333388008800880088008800880088008803232000022220000323200002222000000000000cccccccc00000000cccccccf32200002222000033220000222200000000cccc4444cccc0000cccc4444cccf3003300330033003000300030003000
  | 0, 6 => 0xcc00cc00cc00cc00cc000000cc00000333300003333000033330000000000000000000044444444cccccccccccccccf0303030303030303000300030003000cccccccc88008800cccccccc880088033333333330033000000000000000000cccccccc88880000cccccccc888800022222222222222220000000000000000
  | 0, 7 => 0xc8c80000c8c80000c8c80000c8c800022223333222233332222333322223333c0c0c0c0c0c00000c0c0c0c0c0c000033333333303030303333333330303030cccc00cccccc00cccccc00cccccc00cf3003300330000003300000033000000ccc0ccc000000000ccc0ccc0000000033303330333033303030303030303030
  | 0, 8 => 0xccccccccccccccccc0c0c0c0c0c0c0c00333333003333330033333300333333cccccccc88888888cccccccc8888888b33333333333333333003300330033004444444444444444444444444444444733333333333000033330000333300000c0c0c0ccccccccc0c0c0c0cccccccce2222222222222223333333333333333
  | 0, 9 => 0x88888888000000008888888b3333333222222222222222222222222cc00cc00cc000000cc00cc00cc0000033333030333330303333303033333030c0c00000c0c00000c0c00000c0c000033303330333033303330333033303330cccccccccccccccccccccccc000000022332233223322332233223322332233
  | 0, 10 => 0x4444444400000000444444473333333330033003333333333003300c0c0c0c0ccccccccc0c0c0c0cccccccf0303030303030303030303000000000cccccccc00000000c0c0c0c0000000033330000330000003333000033000000cccccccccccc0000cccccccccccc00011001100110011001100110011001100
  | 0, 11 => 0xcccc0000cccc0000cc000000cc0000003030303000000000303030300000000444444444444444400000000000000033300000333000003330000033300000c8c8c8c888888888c8c8c8c88888888b0303030300030003030303030003000cccc0000cccc0000c0c00000c0c000033333333333333333333000033330000
  | 0, 12 => 0xcccccccccccccccc888888888888888b23232323232323232323232323232320000cc000000cc000000cc000000cc033223322222222223322332222222222444400004444000044440000444400033220000332200003322000033220000cccc888888888888cccc88888888888b3333300333333003333330033333300
  | 0, 13 => 0xcc88cc88cc88cc88cc88cc88cc88cc8b3332222333322223333222233332222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1e2440b4063840d406304074062408b4142440740c14200406080804
  | 5, 0, 0 => 0x44b8910614011422440051218084001d801106210185004419f087940110650c8050044189102d40112e240805007448838014886106c01a60044189326140112e24b005003c48808554011284c400500441882401401120244005
  | 5, 0, 1 => 0xc7015a0140110650400500444ac10014003122159850045509100140111221480500441a8089d4011062441850044308087940034c2021a500948832821401d122022450044b941001418e101039a6008c189101d40111288e005
  | 5, 0, 2 => 0xcc18e100140031c20232500444861061403106240805221808400698003121420050044b884001400312043b050044189103540035e2020750044a085c014011124c4005000ca08560140112e24c805221841c0069801112217185
  | 5, 0, 3 => 0x22184040e69803612202075004450910014017122158050044b891001400e0c04200500441940201401112b0080500d4883122140110650b005004418210014011062409850094897122140112818400500441b4086940110624b185
  | 5, 0, 4 => 0x4418c100140117420200500e4308080140311e244005004419410614025224048850044338080140116e20e005
  | 6, 0, 0 => 0x4418909040300220c481080180090c2022b00c008831264030600c4883122003008044189100180110624b0400c008897e202006004448838b80300220c4887c0180110625e8400c01e031204200600444861010030022ec4044001801106240ad00c008b612202006
  | 6, 0, 1 => 0x4470610100300920c488081d8011062242000c001894c20200600441891010ab0022240845c01801106263844ec00889101230060044188400183008a4418932018011071040434c0018902115806009488312221b002308488080180111221f2e00c0c48e10100077
  | 6, 0, 2 => 0x4418902700300220c488a0018011062440430c00189110d5806000c488573c030022ec48808018011062444e00c0088308650006011488310800300220e68808018033220c48800c008836e20200600444861070030023304cb08018011062440464c00883947c2006
  | 6, 0, 3 => 0x14478910100300232830808018011062444800c0088312b4c80600008831220c2804a441890865801106244043cc012c5220c48860044197122003008a44b8910018011121808400c0088328202006062440108003b8022244435c0180110c2020034c0129106244306
  | 6, 0, 4 => 0x4418968100300220c42d400188831220e0034e00189114c20060044189086403008a4418910018025220c40440c00883122001860044486110c03002348488080188831c2020034e0019d12202006000088328200280464418910018011122170060c0018910ac0306
  | 6, 0, 5 => 0x9488312216b00062022056018883120420034e0088f1220e0060046c0910700300220c488ae018003135422b00c0088310110006004448432b803008a444885c01801106240c300c02b031c2020060044189aa1003000624219560180110626a0400c0228312215806
  | 6, 0, 6 => 0x1148890c200300220c49410018011062408060c012910624404600441af10100300220c488017588890c202000ee00897122020060044189386403002370488080180110626d8800c0088312882006004440440b80300220c4da08018011121840060c0088911642006
  | 6, 0, 7 => 0x4708312200300062440456018011c01840400c00886101100060000897122002802226f880801801112216ae00c0229106240806000c48e02100300220c484bc01802522244045cc0018910b558060044188388003008a441892c018025062440456c008890c10c806
  | 6, 0, 8 => 0x1148831220c3004a44486101180110625c0400c0088310a02006004418986640300122022e56018011063842d00c01291062441c600441810880031106244040e69c011b02440448c00889101170060047109101003002224308360188830c2020034e00889112ce006
  | 6, 0, 9 => 0x88910132806000c48838ac03008a441941001800312042000ec0129106240846004418886800300220f20910018011121842d00c00883136c080601012910624430006e448808018011062446300c0088312203b06
  | 7, 0, 0 => 0x220e5091010039106244045c01c883122008400e00883122003069244189101003c5220c4880801c883122020048e44189101001a70044189110c031106247080801c883122258400e44189cc202007220c4883e1003d6220c4880801c011062408400c008890c202006
  | 7, 0, 1 => 0x220c488086403a5220c4880801c011062442d00c0129106244046220c4c710100391980c4880801c88312202004ee441890c20200700441880880031106244045601e891062440400e44189119c20070044189086403008a4418910019e11062440400e4418910100077
  | 7, 0, 2 => 0x1107a44880801c011062441c00c441c41220200723a018910100391063c4880801c8d8062440400e0088910117006000c48808ac0311c00c4880801c883122022000e0088312202006
  | 8, 0, 0 => 0x88312202006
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
  | 0, 0 => 0xff00000000000f000f000f0000000ff30cc0ddacccadf0ff00ff00f000000f0fcd0000000ff30ffffff00000
  | 0, 1 => 0xf00000ff000000000f0fc0ff00d8000000000d8f0fc0ff0d0000000f00d00ff00000f0fcf0fcf00cee30ff3e
  | 0, 2 => 0xf00d00ff00d000cc20ff3cffff00000000000d8f0fcd000000f000dffff270f032ff0000ffff0c00d00ff00f
  | 0, 3 => 0xc0e000f0e00feff00000ff0000ff000c00d00cc00d000000c000d00f0fc00000ff311cf00c1ff0dda00000
  | 0, 4 => 0xcee300000ff0000f0fc0000000ffffff0ff0000000ff0ddaffff000cee30f00ef00000ff00dff0f030f030
  | 0, 5 => 0xf0fcf0fc00f00ff00ff00000d8c0c8dc00d00cf00d00ffff0000fc00d00fc00d0ff2ff00ff200f0fc00f0e
  | 0, 6 => 0xf0fcf000ff0ff00ff00000f225fffff00cee300f0eff00d8ffffdfff0fc00000ff0d00ffffdcc0dda00000
  | 0, 7 => 0xc0cf00cf00fcf0dffccffd00ce000ff3effcee3ffffeffff03ff03f00f000f000f000000ffff000feff0ff3e
  | 0, 8 => 0xffffff0ff3eff0fff0fff0ff0ddaffffdfffffff0fcf33f22533352ffff00ff00ffffffff00cfcc0ddafffff
  | 0, 9 => 0xdda0000dff0ddacccad00f000f0fcff0ffe3fff3f00ce000f00e00fefffffffffffffffff0ff0fdbcfcbd
  | 0, 10 => 0xf22500002fff0fcfffff00ffff0ff3f00cee30ff30ff00000ff30f0f000ff00fffff00fffff00f02430342
  | 0, 11 => 0xf0ff00f000fff0000f00c033f2250000000fe00ff00fcc0ddacffbd00c0e00ff3ef0ff000f00effffffff00f
  | 0, 12 => 0xffffffcccadcccffbcffbf0000fc00fc0cc0ddafcfed30f20033002c0fd00fc00ffc0ddaffcadf0fffcfffcf
  | 0, 13 => 0xccfdfefcfeffcffdaffcaf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaab7aaaf0a0f548f550fffaab7ffff6cc5ddacccadf0ff48ff50faaf5fcf5fcf558aa35ff36ffffffaaaf9
  | 0, 1 => 0xf0aa00ff506aaa0b4f5fc6ffffffaaaf9aaf5fcf5fcfffffffaaaf9f0ff48ff50faaf5fcf5fcf55cee35ff3e
  | 0, 2 => 0xf0ff48ff50f55cee35ff3effffffaaaf9aaf5fcf5fcfa0f548f550f550a030a030ffaab7ffff6c05d48dd50f
  | 0, 3 => 0xc4e055f0effffffaaaf9ffaab7ffff6c05d48cc40d805548c440daaf5fca0ac9aa311ca00c1ffffffaaaf9
  | 0, 4 => 0x55cee30aa38ffaab7ffff600000055506f0ff48aa009fffffffffff55cee35ff3ef0ff48ff50f550a030a030
  | 0, 5 => 0xaaf5fcf5fcf0f00b700af08855d8c4c8dd0df48df50f00554800009e0fd48fd50f0f00b700af0aaf5fcf5fcf
  | 0, 6 => 0xaaf5fcf5fcff0ff48ff50f0000005550655cee35ff3efffffffffffffffffaaaf9fffffffffffcc5dda888a9
  | 0, 7 => 0xd0df48df50fcf5dffccefd55cee35ff3effeef7ffffef5ff4bff53faaf5fcf5fcfffaab7ffff6fffffffffff
  | 0, 8 => 0xfffffffffff5f0ab70aaf0ffffffffffffffffffffff33a22533352fffffffffffaa755ca00c9cc5ddadddaf
  | 0, 9 => 0x554800009ffffffeeefdaaf5fcf5fcff5ffebfff3f50ce405f50effffffffffffffffffffffdd5fdbcecbd
  | 0, 10 => 0xfffffffffff55dfeb5ff3f55cee35ff3effaab7ffff6f0ff48ff50ffffffffffff22a02431342
  | 0, 11 => 0xf0ff48ff50faa2014a00c033a22522250f0ff48ff50fdddffbdffbf55cee35ff3ef0ff48ff50ffffffffffff
  | 0, 12 => 0xffffffeeefddddffbdffbf0a00b400ac0eefdfefdfef30a20033102e0fd48fd50ffcffdaffdaffafffcfffcf
  | 0, 13 => 0xeefdfefdfeffcffdaffdaf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 27
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5f21c4119dbd7da04d5ff1043c3e03a50c3c59946bff9652cb71e4c67b598b56bb31c75feabdaa92196a7afdc954d41449307779c7e417bfd7831bc0d746d3b225c54911353a46f214feaa6fa328aca9e322547562034d4b712a98a23111bbd090b3484ef0656eec8
  | 7, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 72 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 72 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 43 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 43 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
def pairsG : List (Nat × Nat) := [(18, 82), (22, 86), (26, 90), (28, 60), (30, 62), (30, 94), (36, 100), (38, 102), (40, 104), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (68, 100), (70, 86), (70, 102), (72, 104), (74, 90), (74, 106), (76, 108), (78, 94), (78, 110), (80, 82), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124), (96, 100), (96, 104), (98, 102), (98, 106), (98, 114), (112, 114), (112, 116), (112, 120)]
def r1sG : List Nat := [18, 22, 26, 28, 30, 30, 36, 38, 40, 42, 44, 44, 46, 46, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 68, 70, 70, 72, 74, 74, 76, 78, 78, 80, 84, 84, 88, 88, 92, 92, 96, 96, 98, 98, 98, 112, 112, 112]
def r2sG : List Nat := [82, 86, 90, 60, 62, 94, 100, 102, 104, 106, 60, 108, 62, 110, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 100, 86, 102, 104, 90, 106, 108, 94, 110, 82, 86, 116, 90, 120, 94, 124, 100, 104, 102, 106, 114, 114, 116, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [64005253653564, 85891531826770, 85959982731880, 123343847843940, 107950617945192, 50707699094076, 85959982862948, 59572847399484, 86011522339432, 63970893648444]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 74
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x30b8e7a1
  | 5, 0 => 0xf20dcaa3efd1510ae199d510d804597fae8a4d26989b7320989420c0965b9d0080cf30be7c3e75437b502c396ea7da9d647b1d795edc3e9e59587bb9585027a33eb83fc9319e726f2abbe8f7230f481e21043b08
  | 6, 0 => 0xaffe837badb1ba19ac59e2bfabe7c392a95bb4eda419e3219fe2d8ea9cb0224b9658ed0c941b813090e8d0e18d5c9d228bcd310f88e6c6878870eb768329b9df8091dd527cb03c9e77c76deb721a0e6b71ceef96718be26f711a84256be1709766e4770a6554d610647b1d795ce13a79576f6dfb575783cb54c670e05204903b4b190a204900c2cb47d0e34d46c0ecab449e8a5c3bcdf8e037c11af0365b9890321fc6b12f2285752f0393302eee3eef2cc3c1982c8154962c77891324ddc689233de51b20b6c2f51f376cbd1e7f40b41756431315f839c6135a9b8510878fbf0bd32a630b71a2b90882b9170794ed70055a1b15050de2900242f6620114de3f
  | 6, 1 => 0xf8bc6304ef1d8f74ed920626d6936ff5c9dcc0d1c3a3c821c18a6513b7ad71a7b7613922b6213bcd
  | 7, 0 => 0xef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a6db6515a2731a4e9eb586be9629d1cc91edaff88ed503768a8e202877c76deb743552236b3ea21163fab46e54c670e04900c2cb45cf79b5407e18383b20f4e134e3af23313480692cdfff6127880699183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa000044444444444444444444444444444446aaaaaaa800000002aaaaaaa8000000055005500550055005500550055005500aa00aa0000000000aa00aa000000000151500001111000015150000111100002828282800000000282828280000000055555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaaaaaa0000000000000000000141414141414141414140000141400002222000022220000222200002222000000005555000055550000555500005555aa00aa00a000a000aa00aa00a000a001111111111111111111111111111111122220000222200002aaa80002aaa800050505050505050505050505050505050
  | 0, 2 => 0xaaa0aaa000000000aaa0aaa00000000140014001400140014001400140014002aa22aa2222222222aa22aa22222222255440000444400005544000044440000aaa0aaa000000000aa00aa0000000000141414155555555414141415555555540000000000000002aaaaaaaaaaaaaaad5550000000000005555000000000000
  | 0, 3 => 0xaaaaaaaa00000000aaaaaaaa01540155555555540154015555555556aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000005555000000000000aaaa0000aaaa0000000000000000000155540001555400015554000000000002aaaaaaa80000000000000000000000044444444444444440000000000000000
  | 0, 4 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55555555555555555554000155540002aa82aa82aa82aa82aa82aa82aa82aa84444555544445555444455554444555500aa00aa00aa00aa00aa00aa00aa00ab55555555111111100000000000000002aaa80002aaa8000282800002828000050505050555555555050505055555555
  | 0, 5 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaa44444444444444440000000000000002aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000aaa0aaa0aaa0aaa0aa00aa00aa00aa0111111111111111115555555555555556a802a802a802a802a802a800000000055440000554400005544000055440000
  | 0, 6 => 0xaaaaaaaa00000000a0a0a0a00000000044440000444400004444000044440002828282820202020282828282020202055555555505050505555555550505050aaaaaa00aaaaaa00aaaaaa00aaaaaa0154000001540000015400000154000002aaa8000222200002aaa80002222000050505050505000005050505050500000
  | 0, 7 => 0xaaaa8888aaaa8888aaaa8888aaaa888955554141555541415555414155554142aaaaaaaa22222222aaaaaaaa222222255445544554455445544554455445544aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a014141414000000001414141400000002aaaaaaaaaaa80002aaaaaaaaaaa800055005500550055005000500050005000
  | 0, 8 => 0x55555555555555554444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x221c18114a1cb961401439506040287060468050a5020800a1c988140143831448028706045005221448410a40208143d42841c340283022860050e2c08a00a14484100143830218028508080805
  | 5, 0, 1 => 0x706040185381040d00a70208146d4d041028ca870804c985
  | 6, 0, 0 => 0x2214208143182a6082051b60a1d29614018287082120060a1c40d46018287082052260a1c2010c018284108450060a6820814018284103460060a1c220140188850e1040660e1041f00618287062001860a1c40a3c018e8708205196
  | 6, 0, 1 => 0xa1c20800b988850e1040a60a1d68814b182872a1040060a1c58814018287562050065414384100183841018f8060a1d488140188850e2052360a1008a180182a6082068060e105273e0182a8082050060a1c18a4e01839c08205006
  | 6, 0, 2 => 0xa1c208143d8284103001860e1040a3e0182b3642050060a119081a0182b1082050060a1c2011a0195110a1c20860a1c230140188850e1040d6001c18114014290082068060a1c227006183af1028f8060a1c201140182081430f806
  | 6, 0, 3 => 0xa1c52746018284101860060a1c43814018887082051f60a1ca8310018284149c60060e1043714018384022801960e10181140183841034f8060a1c2086c018287083850060a1c235140188850e1008a60a1c2064e019a0708045006
  | 6, 0, 4 => 0xa1042418018284102860060e5c208140188850e1041860a1c20a4e0182870829d0060a1c208326183840228f8060a1c18114019c9008205006
  | 7, 0, 0 => 0x1c208147c03050e942081401c287082050058e15307082050070014384022803002214384102982be0e1040a00e14384102860077a143841028039d0a1c2081401c0050e1040d00c14384102918070a1c2082c2803850ef02081401c28708ec40a00e0028708205006
  | 7, 0, 1 => 0xa1040a18019c850e1040a00e00287082030060a1c208802803850e1040a3e01c0050e1052700c44287082050070a1c2081400cb850e119081401c0050e1040030c14384102801b76814384102803850e402081401c2bf0e1040a00e1438410045007
  | 8, 0, 0 => 0x28708205006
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
  | 0, 0 => 0xe0fe007fc03fe3fe49198d48ff00007fffc000f1f8783f3c000000783f0000000067c03700000007bcc0ffffff800000
  | 0, 1 => 0xfffe0000000000cdc707803a0000006640371f01ff803fc000c1c0783f381c01b6e672b70000007fc03f00cdc707bcfa
  | 0, 2 => 0x7fbfc000c1c0003c381c01b6fe7fb70000007e4037000000783f00fffffff8433f0000007fffffe000007fc000
  | 0, 3 => 0xffff80003fffffff87c0ffffffffffffc0ff00007fc000e0fe00000000e0fe007fc000ff00000000001c01b6800000
  | 0, 4 => 0xff3238f84305ffffffffc03f00fdff7fbffe1f01ffe67ff7ff0e0787c0c3ff01b6800000e0fe0007803a00ffff87bcff
  | 0, 5 => 0xfffff83f3fe3fe49000000fffffff83f3c00f1f800000000fdff783f3c1c01b6ffffff00f1f8783f0000f0007e403f
  | 0, 6 => 0xff000007bcc0e0fe0019800800018607bcf2ffcdc77ffffae0fff87fff3f00f00078003ce000007fc03700cc0007bcfa
  | 0, 7 => 0xfcffb6fff2bfe0ffc77ffcffff01b6fffff71cf1fefe7fbfffffff87bcfaff0000784300fffe007fffff00f1f8003c38
  | 0, 8 => 0xffffffe672b7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fe92ffd43fc3a849198d48ffa96d7fffd88af1f87abf3c8aa1687abf1870de92efd43f4589452fbcd8ffffffd56be7
  | 0, 1 => 0xffffffd56be745cdc72fbcfa305692e650370f016d002bc08ae1e87abf383c57b6e672b7305692eed43f45cdc72fbcfa
  | 0, 2 => 0xcfa96d7fbfd800c1c02abc38bef7fefeffbfb0f692fed43fcfa96d7fbfd8ba76bad043270000002a9418f0a8007fd418
  | 0, 3 => 0x5692800027755e978540e7ffffffffffffffa96d7fffd8f0fe92d54027f0fe92ffd43fffa96d556bc03c57b6c462a7
  | 0, 4 => 0xba3238d04305ffffffffffffcffdff7fbffe3f57ffe67bf7750e078540c3ffffffd56be7f0fe92ffd43f45dfd7afbcff
  | 0, 5 => 0x8af7fafabf3fc3a849110940ffffffffffff8af1f8502b24cffdff7fbffe3c57b6eef6bf8af1f87abf3cb0f692fed43f
  | 0, 6 => 0xffa96d7fffd8c0a80019840845cdc72fbcfaffedef7ffffafafffaffff3f80f0907a943cf0fe92ffd43f45cdc72fbcfa
  | 0, 7 => 0xfcffb6fff6bff5ffd7fffcffffffffffffffbef7fefeffbfffffffffffffba2028504300ffffffffffff8af1f87abf3c
  | 0, 8 => 0xfffffff77bf7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 65 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 65 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 65 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 65 then wireAt i else 0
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
  | 6 => 16
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe6641d04e0379701d37497c9a2731a4e8eac80a87cc3d59978a8109f74da41bc59c88df7556cd20e4b8d8662427ffe9d3134806928dd5a3c1c041e2e14e06d24
  | 7, 0 => 0xbe7047f660b05f562faee1db2ebb9d35112cbf77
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (22, 86), (23, 87), (25, 89), (26, 90), (27, 91), (28, 60), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (66, 82), (67, 83), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (81, 83), (81, 89), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (112, 114), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121)]
def r1sG : List Nat := [18, 19, 22, 23, 25, 26, 27, 28, 29, 29, 30, 30, 31, 31, 36, 37, 38, 39, 40, 41, 42, 43, 44, 44, 45, 45, 46, 46, 47, 47, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 66, 67, 68, 69, 70, 70, 71, 71, 72, 73, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 84, 84, 85, 85, 85, 88, 88, 88, 92, 92, 92, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 112, 112, 112, 113, 113, 113]
def r2sG : List Nat := [82, 83, 86, 87, 89, 90, 91, 60, 61, 93, 62, 94, 63, 95, 100, 101, 102, 103, 104, 105, 106, 107, 60, 108, 61, 109, 62, 110, 63, 111, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 82, 83, 100, 101, 86, 102, 87, 103, 104, 89, 105, 90, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 82, 83, 89, 86, 116, 87, 93, 117, 89, 90, 120, 93, 94, 124, 100, 104, 101, 105, 102, 106, 114, 103, 107, 115, 114, 116, 120, 115, 117, 121]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [65109077025852, 86995355199058, 93592559047257, 107950701898084, 93799458558553, 51811521751100, 84890552783460, 62867103961660, 77198534732114, 60607715435580, 124439081407076, 109175205880936, 86995355067481, 101408996872808, 109054441317482, 109071490104402, 109088868160100, 65109311906876, 87063807999080, 85994359313252, 63970910491452, 65005997810748, 87202052990034, 109192385487976, 124439081413220, 65074381476412, 78302341392978, 87063807802468, 60676670771772]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 29
  | 6 => 216
  | 7 => 933
  | 8 => 513
  | 9 => 32
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x318d9ba0
  | 5, 0 => 0xf37fe743e25c95b2ddba4c29dda96263dd1e7a8cdc82d8d5cd61d9f6bdf02366a4adb47399e00293995d80b6935fa1448e1ab6d38a2361fd89bbd4617edb926677e91bfc7326538f6233e6095e921eb958bd85195700ea8f46f0b86a329478432734fee024b92bd915177f841512f64c11de8b05
  | 6, 0 => 0x4b06844d4ab3ced64a722e714a219f0049b962d449aed6e948db3ab047fd3be842e11abd41ca0d233fdc1ef93b9d8f3639a0d22d386e5ce637e1ea7f37e13b5d3701c371363b28ef3521d7ae34ded4b23463519b335f540c32e210e932c248e1327ad12e30d403562f1d73d62ed93d622d072a8c2c42ae5e2c027adf294be7f12897d13926475c8a260a1105245153171c5b0eaa19d36f4717f6bf5a15dd05c8157f0d201392437d133958aa12f62ab60e298aec0db140450c7943250b8049920a2f024c09ec2e1109a901a908ca63cb0788f4fd0528fa0b04f90822045736530453b61d03951f57029db88301c6b55201b1e6520160d2c1003fdc58003fab07
  | 6, 1 => 0x92e4a0208e7e863e8cf978fa8cdb9e198c4f117e8a2361fd890e09fe88b44727889558798732e8388666e3e185e1c47885944112852beb3084961446842e86aa82b76b787f7f2b077d6eb8a87d655d3f7cd313d17c0f08fe7a3588427a15d545785958f575ce4adb756cf26374e3ffe4728e76ad7257d21971ec3d3471c25d927009635a6f37efc86e7524796e1b49356da81e3a6d4d492d6d0091066cf8b1a26b18e16969ef7b7969ea25df67d056d06418591b628b6c5f625210845ed28d295e4d0e8a5d3febd55d11e7405d08d19559add937594311d4591270ca55e6ca5053349e2652dfda61522f309251739cd84f69f53e4ce779a24c7c47d04c706960
  | 6, 2 => 0xe1f8ed3fe1acb7dedf4548b4dcb402cedb07137ed9b0febcd60f79f9d4388bead32854d1d26ab654d16d3070d12d4ba0cf7bc682cea03bfdce3e4236cdff7a90cbfd5a32cbc55268c9a55bdac9439cb4c8f613f3c841d199c7d48c3fc652b468c5cf0c20c19b1eb9c18e893ec11ed75ac114be3dc0a3d538bf7be99fbf5f408abf446e33bf294195bf191d62be5b260ebd7f8f8dbc91236cbc259524bbdce0baba1a5619b96108cfb75e2602b37eaaefb37d4853b36cc8c7b3444b07b2eaf88ab21a17efb1a307adaebf6d90ad2fda35ac3da003aa4cbf03a6cb8852a5478497a3fa3cb3a3a52c17a0d63307a08fa8cba03c5d079e5013359b49669595d39c85
  | 6, 3 => 0xfd58ce12fad51a1afa994f3bf85c3c29f6748c8cf5d78a13f490ecd5f4237fe4f347006ef210cc6df05f9828ef74043eedf2998cec35d471eb725283e7ac0757e74f12ace732cb8ae704dad0e5a5e25ce50a2edfe508611de47c389ce27c3b7f
  | 7, 0 => 0xf00e9b30e9ae28d0e977a600e262e370e150fb00dac57240d69f8b30cf472090cd142340c49e7480b802fe30b37ca880b1c73410ac3c2f00ac27edd0abee11f0a606dbb0a16031a0a15f3e709cbe13e09a901a909928d3a0975d7d20935c21c0931f16708fed2030891d3ec085d631f07f0224907dca6b807b3f6a50752c67507053bda06eb86ba06e6a5af06cb4f9005eac9b805cb050505b5f86d05b0d54a0562d82e05566afd05356f3f052e909a04c274a204bec3ef045ad592044f8bc204311bd203d1490503bc41f30313303702d6b59702c3a51a02af72fa027d3c050217f6ea020f2afd01db182601c0a2e70184448500ea0ccb00bd33700078e0bf
  | 7, 1 => 0x21c1a0cc21af3d44218bec962174f9112158a4ee211e67ce20c57e8d2095c4822014f6c6200418631fd9acda1e22fe391e21ba521e15127d1e01f7391df8bd821d4fe97d1c98c68b1c71e4881bf5e1041baa94c31b5e1ca21a96a62d1a8af6b41a5e9e631a5d32e51a3cd7d119f69888198ad64219796659195744361931313f19011df918b82046183573b71815c0da17e14ca5175e0d3116db87d516aed34e16a5f85a162398e115e7beba15e1007b15c96317158ea45c156c1f6314ec006314e9bf22146ac20b13cca60e1354b8f512b0971f129659da122f385d120bfa3c116ea4df11427efe1139a35a1129b4bb10c2f5051092fa65107ee1450f4dab8f
  | 7, 2 => 0x352a871634fd8f94347ab70e343f2e5733d3f99b33a2557d3352c396331584973315346132c545dc32bdc416328181fc327dfa0531db9e16318250eb30c18748304603d92ffe65202f8501c02f4f3ae72f1cdf502efe3e0c2e44bd4a2dfeff862d993d4d2d8fa4172d0bae422cd3970b2cc663a72c6000622bc37ea62bbf38c12b895bc02b7008e12b57f9062ae907422adb17f52a71b0ff2a5c92ff29e3487529a05f7929018c1128c747de2839bed827e363292799272d274327e327081a18267858ab26668a43265d765725615580251ff9a0246cacb823daaaca233f98fe233bb58923283cb8231f235d231151c222cbbd5722c634fe22bcc22e22290fc9
  | 7, 3 => 0x4a9e88914a71a14949dd75b7498c6bec4948298548a0f85a486d0893485b9b8f48471d16478b049c4776b23b472c79c246eb99b445beea854598f8e745553f88454df6fc452fd3f844c5664a4493df0c441b4f5a43ed5e4243c3903843b758b8436df6ca4365acc6434e2aa44345535f42e5da0542d14849428bfec1427afdc541dca50e41ba6c90413e9ec740d2088b406732c93ff14a793f66c3a93ef3e13a3ec585cf3dff59f23df1af803dbcd7213d9317b13d6d90453d53f6a53c763adf3b3bf7503b1979d33b0369a73af7f12a3acf206c39f0b0df395d73d2390150a338620156386169bc3779adc1373dbb2137235dc336c2c6103686c1fc365c1b03
  | 7, 4 => 0x59b96e7759b0721d594ce299593f69f9593190ac588f44ed57cb3d6257973c49572a366256fee7b256ef226256b52cfd5690d60d567d76b856522feb55ef0f1855eca32755e5f96d556ef3b35514aa7454ff35225497707f5476faa353fe502253d021ab53ba1c8253b93c0053b74a9a5392541d536a91e253349e26532dee8452f0824e52bede4352b0354c5143c95d510e3f3a510595cf50d86383502950cc4fe776f84fdc9dd44fbbe0534e5aeb3a4e04f6154deb8f024deb255e4dd0c4fe4daf738d4d7ce0cc4d6c88044d5c95d24d4045134ca055284c83a5fa4c37c6724c30b8a94be803844bd466e34bbd02394b730a184b5bdbda4b4d97c54b03f502
  | 7, 5 => 0x6cb568e46cae71b66c8a5b1b6bd7c96d6bcc5de36bc734426b9178b06b7f01cc6b34f9f16b12ba756af45aa56a5d6d8d6931d8966929db106884795d686cbb42679e9220679d2e7c67626fc167493d3e6747949566e94840661cab1865f834e665a2e46865a071736566451d64e4a61b647651c36444e2776412c20e634b010f62f2ad8e629bae856236c44d6227006461eb1f0e6160324b6143415060d4b518606b45c560171ebd5ffe7fcf5fd8ab745f57bf115ee1b02f5e8b0b645e7a70745e21f32a5d81b6995d378f395cc2d6e75cbea7345bf24a2e5be9bf4c5b8fdcba5b72c7095b2f385c5b128f205a9e3d925a9d9cf05a5319465a18f8a059ed4b47
  | 7, 6 => 0x7f6653577edf79a77ebd748f7e8418b47e836c017e36f1407e0913087dd646447dd0fff87d7f39fa7d2177ed7d13eaf27d0d2faf7cff4c067cb06cc97c09507f7bf2df207bdf8ad87bb75a647b87862a7b32b7c17b1fb3567a33cbf27994591678c7fc7178b9629278756459786ac26e783c078d77e533ec77e14ea977311d347708dc6a758df98c74ef8f1a746f70fc74371f617431651f73fcdb2e73ec8ea573803e2a737288607318b35072d028f172cc7d5d72562a0c721be5d9713c407e70ec57cc70ce1c107063380a70509656703d20ac6f9e785b6f0d31046f01f69f6ed9ebf36e93a4626e6c0d696e3170506e026f156da1d0876cf2899a6cba4445
  | 7, 7 => 0x9110fd6590faa972909ecb79909b0dcb9063591e8f190fad8efc4adc8ebddac68e756af48e51afca8dc931fe8dc0145e8dbefc988d2739828d1a424e8c4661908c1c911a8c0fcc978ab5742a8a891d648a36db3189fc154189f3052f8973e9a488dc4f82889e29b8884a06e7883da61f883a1e28880cee8687ef607b875bae1686e9adc286cc72ee8698f625868b433b8687d5498645f255861c2e0f85c8c0fd857a9b80851b1d0784961446848f9194847892e48400712083bb23a98395fa1283779b3f82cf0947828287ca8266625e82649a2082483f6781a401858191f8fd817b5ce4816145a28142ead881141d2981123de180e6c3608090baef7fefb15a
  | 7, 8 => 0xa3f43a8ba3f279daa3a292e9a385af78a23c6f93a2202828a20951b7a1d567b1a1bba7cca1b8e86da1805d3ea179265ca13dc0a3a03607f4a00816c69f7181e09f2dd7079f2837459e5a14da9e57715f9e176ecb9e0b91d79e0341399ddcb58b9da4174a9d833d0d9d6834e89d3e83f39cf785229cbc98229ca0039b9c8b4a339c8253ef9bd8e9f99b7673659b69b2ca9b33c62d9b0d9c679a74c3bf9a71029c9a5d01ff9a552cae9969f8b99886f9ef984822e497d5e87897457b0a96f8904f96ec295d969687e395bc18de9596f3559575994b95738f3a94b5fc8c93eac5e8937bc7e49329b468931b15cd92cbdb9a929de29c928f37499248a43491d10b01
  | 7, 9 => 0xb5371cfab532e75fb4b86120b4098ec8b3dd09e5b3ce7facb372a86ab32dd002b2ca0770b2789a5bb2115aa0b140e70eb0eb5c7fb05ddf64afbc9eafaf2f93d3aecd5a69ae41a896adcaebecad6f768bad5428b2ad49e388ace65a85ac9d4b7eac82173dac65e7a8ac5bd2c7ac564c50ac2c6002ac262f19abab333baba21d90ab8d39dcab392a54ab2b35feaaf7b587aa9420a4aa3337fda9f833afa9f54c86a94db1aca92d13a9a8e27163a8d2b317a8487c74a8472532a82e5aaba825fb50a79f75eda736751fa71f529ca6eefa16a6a2b598a699e0a7a638dc61a616e4bfa5fb676fa5f12649a59124a3a586cc79a56f79faa4d55030a45feeeda454e127
  | 7, 10 => 0xc793c55ac72cc71fc6f2a4f0c661a852c5b429e9c59b4121c55a2346c5464492c537b917c53154c8c4a55fa2c4a27a40c4a048c2c47e3942c4552337c2c02331c2ac51bfc25b691bc24e5a2fc1ef4465c1dcdf04c17e92afc1609695c1322c55c0f11e14c0c99b53c05b6139c0026716bfeee4c2bfed5b53bf5f408abf40bc43bf3f0888bebb03bdbea80c7dbe7db39cbd673ccdbd440736bd0e7074bcf52ed7bcb49530bc53f60abc21c0afbbd88bbfbbc3745abb3418a8bace1b3bba4748c1ba1a5619ba0d184db94cd0e8b9375b9fb908a40ab8a17599b888c774b859b78db84bc6d0b78e6097b710088cb6a0808bb5e996d6b5a4d64fb54488cab5422f97
  | 7, 11 => 0xd7f3cddbd7b8170dd739dc77d73642d7d72631afd6dac6d3d6cee20ad600ba5dd5fe0f03d4efb751d43ee6d4d43b4710d3c5372bd39f0defd39c51fed3628168d2bf91f9d2ba8ec5d2866056d27663d3d275bea4d2514c02d240b5b8d23e6b75d1ad1defd19027c3d16bcd99d0f9b3c2d0d19668d0942b99d045cd86d02cc86acfa4cb5dcf765337cf407144cf007eb0cefcf6b9ce6fb730ce26e691cd8b25c9cd88a925cd2dcdf1ccb0237dcc9c318dcc057ca9cbe758aecbdca1b1cbc5e90bcbaf31f0cb6c5fcccb37e1d1ca8bab1ec9783d58c952a32ec945605bc8ea9f01c8ea1557c8c84686c83e3575c825cba5c813aa97c7d6f5bac7adb006c7a59af4
  | 7, 12 => 0xe618b202e60d6ff8e603d098e5f35d5ee5d3c32de5abbc3ae512fc49e4a4eb30e485ba91e43165f4e4205b86e3384c8ce329c42fe326e885e2e37376e2bf99fce2a5312be1e899f6e1be567ce13de105e0e9f8b1e0a6ace1e08e32fbe05251a3e02fe6a6dfdd4bbcdfc005fcdf92c7fddf358e02df12aa53dedfcd84dec90c15deb3bb0dde7a2fb9de6f68a2de50faa1dde397fcddb33bb8dd8dea65dd6ea5dadd596074dd455094dd17d239dca870b2dc9f5b07dc9b34e1dc16dd87dc14a0fedbbbd8b2dba99926db57c61adaa84752da89dfb6da706628da222d67d9ec8cf9d9c529f5d9baf25ad9a9e3e8d969bdaed9616ea0d9521e35d8d56b4ed8a943e7
  | 7, 13 => 0xf6ba9977f679b8b1f66c47fbf5c805f0f523895df4c4b163f4b52652f48dc47df44badfaf3ff4328f3a93316f3730772f3667e36f2f19ae5f2b0ac2df287106df26eee40f26e0bccf264f621f2426102f23e7812f1ee5b8bf11a2739f0ca90eaf0c425b5f06eead0f008d9a9efeb3a30efd50b66ef6f7f02eefe3d26eecbb1d5ee9f484bee587d50ee4424d3ee0badebedd9983fedb1d2a7edae57cded4a3ecaed10be9eeca9b022ec8630b2ec44e646ec1a5c24ec112b10eb477ce2eb345697eab89a10eab5526bea5ac554ea4dbb54e98604ebe8d49d57e8bb9249e87cd540e85a06bfe8555ecde83bfeede83190e8e7bf7392e685ffaae668c321e619fd63
  | 7, 14 => 0xffe836c7ff4ba005ff3a73d5ff27f417ff0e5f39fe932c9efe8e9fb3fe25e3d0fdac0e7dfd9c6aa0fd934e0dfd0886c5fc792c06fc699d43fc67ec09fc5978d2fbc92630fbb56941fbaa49f4fb5e3d05fa7f5c01fa6d2ca9fa27a7a1fa157eacfa06cc4ffa009b7ef992519bf9573119f905cab7f8e60afef8d54773f85763bff838a23cf804f0ecf7fd7f57f7db01daf7ae3510
  | 8, 0 => 0x27dc96a026516308263c19f42603f20d25cf8ed224582c84242898c823c8f7f122081eaf21973671211ed87820d53b2f20d44a151f233dd11f1de2f31dedaf2f1d6cc1251d29cf891c92f1f71b5837d81b5611741a80a4a91a69146e19cec221194af0fa191da051188bc8eb183573b717beeb92179e92531783eafc168f19c1165c071915ecdf7b14e4c638144d75e4143b447a13e03d4013d5d67113b0aa6913525e141203cd3d11d6327b10fb98ac10cf47f7107bd7e20e0815b50dac57240c995b070c3965cf0b0609310a1fa6d609c00ece09362f25090539cd07db97c80706b2c40636a78e05dedabf0455b239039fa6b50163536b01203cb500274461
  | 8, 1 => 0x451304ac431145a443007ac441dca50e41bedf3841579f7d4129e34b40bb73743ff68f7c3fb6052e3f6bf1183f3c68383ea9d6383e95daab3e8e344a3e70b6583c82caf53c72e43a3c47a3c83c1a0eb13b7a38d33b6409d33b256fed3acd677c3a292a32394fb8b4392c4c5d38b598033878e26b3828b64037e13b5d379bce513758d8c136703f89362d840b360b2631351f4ba534fd8f9434f2412834a6bbf3348ca9593380ffa7326090e231b117213158e5f73157935130f8a768304d10ac2eeb9d9e2e1d54c32de250752d8fa4172d5db3a82d4e2c012d137bb42c54b4db2b6edaf12b61d0852a23fcd82a134ad9299e18fb294fefd22946da2728e43b1e
  | 8, 2 => 0x5fe8db155fdbcaf95ee1b02f5ed814615e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5d17af7e5cd9d4965ccd19515be9bf4c5b104e755b03cc9f5abc8ed05ab1743c5aa50f235a659f51599a7f12595bcad858d9d41758afec9556f6dacc56e4d51856bc14ea5628883b55c416e9555817c9554b87375531749d5497707f54645100536d36bc53580fea52f4ce405259d3f651fdb13b51b693ab5169f3c25148bef54fd860234ef8d9b44db846f84d654bd94d625a1e4d2c78994c976bcf4bda97b44b7de2204a80849f49d14abc48c49ed0488161e448812873485d335648262bfc4747e7a8462e36a145d30e8d4553225e455186bb454ab35b451c491b
  | 8, 3 => 0x7dbe67387caee35a7be224367b71e4607b6994847b4f81ea7a73dcc57a00961c796de2c778684b4e781bbe887761408c775fe21d76ce82737656ba3b7610422375ae762f757c98e975091c447432ac4a73fcdb2e73effae773d6544573c806ee71ed8a39712eded371246430709007b3702538916ffb47d66fe334a96e9f6f316ddf391b6dd143dd6dc9ac696d7021b16ce1db266c9dac1a6c7230226be59fe46ba28d866b6945db69f7689d69a020e9698745fb68cac957686b79bd679d2e7c6722695266a00faf6633c4bb661c891c65b7cff065a3f96a65a071736589e6d0657e3cb1648b31c76256236e6252acaa619d587e61437d3a612176f45ffebdc4
  | 8, 4 => 0x9e6b37349e57715f9d7dd3be9d74f3089d5b548d9c8471599c702a6a9c5450049b2729919af4a6149ac5a49b9a74c3bf9a24df759a1ae87b999d40fd99563c299953801d980b978697a08bf0973ed5bb971b78fa95f6170295ef1abf9422854893ef512a92251e76913ca0a890f3b9b090ca03d590bb5efa9016997d8fd5b8278e51afca8d0fc2b58cf5db518ca08ee28c2c63ac8bd5dd3d8b313f378a80765f8a59084f8a4cadd08a31c07589118686890870db887fc31787eccaff873abcfc873a78128612f9bc85618e7785096e7584554d618379858d8335bccb833507758245fc6c815e91d78158cd258080963d7f4e6f717edf79a77e29b6107e29734e
  | 8, 5 => 0xbceb6dddbca76cc7bc61b383bc493651bbec2fc5bb73ec4ebaf6b536bac7e909ba84f501ba7e2584ba6412eab91526ddb8a6039ab873dd03b7f3667ab77b7096b7304f88b6e81122b6b87180b6ad522db4c678f3b3a73663b36f1e86b359fd8cb3491b5db3294770b2eae545b2de2e72b270e6dfb1c7f7b8b1b9b89cb1835a13b12b8a76b0ba412eae97cbcaadeac070adb40031acd12ef0acb3705eaba938e9aba72f48ab8d39dcab8343f3aa913bfaaa8f5ebaaa2928b5a9167427a8d2b317a7c9a9c0a787170ba7451c10a69ea38aa6132c8fa53e5d47a2dc573ea2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f665d639e80c2f39e7fde83
  | 8, 6 => 0xda3bba91da117184d92f797bd909a4cbd8bf007fd8a058a1d7575791d7202886d64c5e49d5785759d4f48d21d4a2d4acd4289873d382f9b6d303e22ad2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4d170931fd134612bd0a58c92d0a04b2ccfe6e6c3cfa4cb5dcf7e006acf2a06eace88a557ce2f4783cdfdc547cd1d64afccaea0ebcb56f0a8caea6e3dcaa8a944ca247a61c9b8ff51c9a9074bc95ae30ec93813c2c87dfbd2c8056c20c78ef939c74fc98cc749d4ecc5d12534c5c05a0ac4c3a943c3db673fc3c94e1ec397ce49c25b793ec24a4dcbc2054b3fc1c7c6d9c1162fb5c0b1d38bc01f313fbffa6377bf258e37be9151c1bdab94d2bd29a123
  | 8, 7 => 0xff27f417ff1600c5fea82cddfe1aa226fbb7c077fbb254fcfba678c4fb8c9ad2faea3f8cfab63cc8f9ebca26f8213c27f7e6fda7f7c4f1aef7705476f6ba45b7f65a6128f6028035f5fca222f5d284e5f589f083f43ab31cf412b20ef2d80fa1f2301733f0cb414aefd70c9eefced22eef56e089ee9ef714ee43f5cfedc22ff3eb6e52dfea5ac554e98d012ee7ab06f8e7a23e5ee6c9add1e6b6c017e60659a2e5b3348ae591dc4ae548998ee5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e1b418c1e02ff8c6dff6d8e6dfdc66f4dfdbee33df7e4a35df632782df333469deea97d0ded08536de1a2cf5dd836026dcdb46dbdb9cc1d4db9620ccda67937e
  | 8, 8 => 0xff87ae4a
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35aa83b7faa71f529c904481bd867a87587be7163e6992b6f74d8b8bdc475dbbe83d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfeccfecceecceeccfeccfecceecceeccffff0000ffff0000ffff0000ffff0000ff00ff00aa000000ff00ff00aa000000ccccccccccccccccccccccccccccccccff00ff0000000000ff00ff0000000000fecc0000eecc0000fecc0000eecc0000f0f0f0f000000000f0f0f0f000000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0fff000000000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00033ffff1133ffff0033ffff1133ffffffffffff00000000ffffffff00000000ffcc0000eecc0000ffcc0000eecc0000ff00ff00aa00aa00ff00ff00aa00aa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 0, 2 => 0xff00ff55ff55ff00ff00ff55ff55ffffff0000aaaa0000ffff0000aaaa0000ffffffffffff0000000000000000000000000000ffffffff00000000ffffffffffffffff00000000ffff000000000000ff00ff00aa00aa00ff00aa00aa00aa00ffff0000ffff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xffccffcceecceeccffccffcceecceecc00ff00ff00ff00ff00ff00ff00ff00ffffff000000000000ffff000000000000ffff0000ffff0000ffff000000000000ffffffff0000000000000000000000000000000000000000ffffffffffffffffff00ff00aa00aa00fa00fa00aa00aa00eecc0000eecc0000ffcc0000ffcc0000
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000fff0fff000000000fff0fff000000000ffff0000ffff0000f0f00000f0f00000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff0000000000ffff0000ffff0000ffff0000ffff00000000ffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 5 => 0xfcfcfcfcccccccccfcfcfcfccccccccc00000000ffffffff0000ffffffffffffeecceecceecceeccffccffccffccffccffccffcceecceecc0000000000000000ffffff00ffffaa00ffffff00ffffaa00ff000000aa000000ff000000aa000000ffffffffffff0000ffffffffffff0000ff00ff00ff00ff00ff000000ff000000
  | 0, 6 => 0xffff0000ffff0000ffff0000aaaa0000ff00ff0000ff00ffff00ff0000ff00ffffffffff00000000ff00ff0000000000ffffffffffffaaaa00000000000000000ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0fffffffff0f0f0f0ffffffffccccffffccccffffccccffffccccfffffefe0000eeee0000fefe0000eeee0000
  | 0, 7 => 0xff00ff00ee00ee00ff00ff00ee00ee00ffff0000ffff0000ff000000ff000000fff0fff0faf0faf0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaffffaaaaaaaaaaaaff00ff00fa00fa00ff00ff00fa00fa00ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f000000000f0f0000000000000ff00ff00ff00ff00f000f000f000f000
  | 0, 8 => 0xffffffff00000000f0f0f0f000000000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000fffffff0fff0fff0fff00000000000000000ccccccccccccccccffffffffffffffffffff0000ffff0000ff000000aa000000ffcceecceecceeccffcceecceecceeccffccffccccccccccffccffcccccccccc
  | 0, 9 => 0xffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffcccccceeccccccffcccccceecccccceeee0000eeee0000ffff0000ffff0000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0f0f0f0f0f000f000f000f0000f0f0f0ff0f0f0f00f0f0f0ff0f0f0f0
  | 0, 10 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f000000000f0f0f0f00000000ffff0000ffff0000ff00000000000000ff00ff00aa00ff00ff00ff00aa00ff00ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 11 => 0xffffffffaaaaaaaa0000000000000000fffafffaaaaaaaaafafafafaaaaaaaaaffccffcceecceeccccccccccccccccccffffffffaaaaaaaaaaaaaaaaaaaaaaaafff0fff0aaa0aaa0fff0fff0aaa0aaa0f000f000f000f000f000f000f000f000fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000
  | 0, 12 => 0xffee0000eeee0000ffee0000eeee00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f000000000fcccfcccecccecccfcccfccceccceccc0000ffffffff00000000ffffffff00000f0f0f0faaaaaaaa0f0f0f0faaaaaaaaeeccffcceeccffcceeccffcceeccffcc
  | 0, 13 => 0xeeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000f0f0000000000000f0f0f0f055555555f0f0f0f055555555fffffffffffffffff0f0f0f0f0f0f0f0ffccffcceecceecceecceecceecceecc00330033113311330033003311331133ff000000ff000000ff000000ff000000ff00ff00aa00aa00f000f000a000a000
  | 0, 14 => 0xfff0fff0ff00ff00f0f0f0f000000000fffcfffcccccccccfcfcfcfcccccccccffffffffaaaaaaaaffff0000aaaa0000f0f0f0f0aaaaaaaaf0f0f0f0aaaaaaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000fffff0f0f0f0f0f0f0f0f000f000a000a000ff00ff00aa00aa00ff00ff00ff00ff00
  | 0, 15 => 0xf0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffff0000ffff00000000ffff0000ffffffffffffffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0ffffffff00000000f0f0000000000000ffffffffffffffffffffffff00000000
  | 1, 0 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000ffff0000ffff0000ffff0000ffff00f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffffff00000000ff00000000000000fff0fff0faf0faf0fff0fff0faf0faf0f000f000a000a000f000f000a000a0000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff
  | 1, 1 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffff00ff00aa00aa00ff000000aa000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0eeee0000eeee0000eeee0000eeee0000fff0fff0aaa0aaa0f0f0f0f0a0a0a0a0
  | 1, 2 => 0xffff0000ffffffff0000ffff0000ffffffffffffffffff00ff00aa00aa00ff00ff00aa00aa0000000000000000000f0f0f0fffffffff0f0f0f0fffffffff00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000fffa00fa00aa00aa00fa00fa00aa00aa000f0ff0f00f0ff0f00f0ff0f00f0ff0f0
  | 1, 3 => 0x550055000000000055005500ff00ff00aa00aa00aa00aa00aa00aa00fff0fff0fff0fff0fff0fff0fff0fff0f0000000f0000000f0000000f0000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffff0f0ffff0000ffff0000ffff0000000f000fffffffff0f0f0f0fffffffff
  | 1, 4 => 0xccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000fffffafaaaaaaaaaaaaafafaaaaaaaaaaaaaffffffffaaffaaffffffffffaaffaaffaaaaffffaaaaffffaaaaffffaaaaffff0f0f0f0f0f0fffff0f0f0f0f0f0fffffaaaa0000aaaa0000ffff0000ffff0000fafafafaaaaaaaaa0000000000000000
  | 1, 5 => 0xccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff0000000000555555550000000055555555ffffffffff00ff00ffffffffff00ff00ccccccccccccccccffffffffccccccccf0f0f0f0f0f0f000f0f0f0f0f0f0f000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffafaaaaaaaaafffffafaaaaaaaaa
  | 1, 6 => 0xffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffccccffffccccffff0000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff00000000055555555ffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffffff000f000fffffffff000f000ff00ff00ff000000ff000000ff000000
  | 1, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000ffffffff0000000000000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff00000000ffffffffffffffffcccc0000cccc0000ffff0000ffff0000ffffffff00ff00ffffffffff00ff00ff
  | 1, 8 => 0xaa00ff00aa00ff00aa00ff00aa00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f00000ffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000fffffffff0f00000fffffffff0f00000fafafafaaaaaaaaafafafafaaaaaaaaaccccffffccccffffffffffffffffffff00ff00ff00ff00ff00ffffff00ffffff
  | 1, 9 => 0xffffffff00000000ffffff0000000000fcfc0000cccc0000fcfc0000cccc0000fcfcfcfccccccccc00000000000000000000ffff5555ffff0000ffff5555ffffaaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000ffffffffaaaaaaaaffaaffaaaaaaaaaa00ffffff00ffffff00ffffff00ffffff
  | 1, 10 => 0xf000fffffffff000f000ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000aaffaaffaaffaaffaaffaaffaaffaafffffff0f0fffff0f00000000000000000fffffffffffffffff0f00000f0f00000
  | 1, 11 => 0xffffffffffffffffff000000ff000000faaafaaaaaaaaaaafaaafaaaaaaaaaaaff00ff00f000f000ff00ff00f000f000f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafafafafafafafafaaaaaaaaaaaaaaaaaffffffffaaaaaaaaeeeeffffeeeeffffeeeeffffeeeeffff
  | 1, 12 => 0xff00ff00ff00fff0f0f0f0f0f0f0f0f000f0000000000000ff00ff00ffffff00ff00ff00ffffff050505055555555505050505555555550f0f0f0f0f0f0f0f0f0f00000f0f000003030303333333330303030333333333ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0
  | 1, 13 => 0xfffffffffffffffff0f0f0f000000000fffff0f0fffff0f0ffff0000ffff0000aaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0000000000000f0f0000000000000aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffaaaaffffffffffffaaaaffffff00ffff0000ffff0000ffff0000ccccccccccccccccffffccccffffcccc
  | 1, 14 => 0xff00ff00ff00ffffff00ff00ff00fffffefefefeeeeeeeeefefefefeeeeeeeeeffffffffaaaaaaaaf0f0f0f0a0a0a0a00f0f0f0f0f0f00000f0f0f0f0f0f0000fafafafaaaaaaaaaaaaaaaaaaaaaaaaafafa0000aaaa0000fafa0000aaaa0000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfc
  | 1, 15 => 0xff00ff00ff00ff0fff0fff0fff0fffffffff0000000000ffffff0000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccffffffff00000000f000f00000000000f0f0f0f0f0000000f0f0f0f0f0000000aaaaffffaaaaffff000000000000000000000000ffffffff00000000ffff0000
  | 2, 0 => 0xaaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000fffffffff0f0f0f00000000000000000f0f0f0f0f000f000f0f0f0f000000000ccccccccccccccccffccffccffccffcc
  | 2, 1 => 0xf0f0f0f00000f0f0f0f0f0f00000f0f000000000555555555555555555555555fffffffffafafafafffffffffafafafa00ff00ffffffffff00ff00ffffffffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000fff0fff0ff00ff000000000000000000aaffaaffaaffaaff0000000000000000
  | 2, 2 => 0xff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaaffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 2, 3 => 0xccccfcfcccccfcfcccccfcfcccccfcfcffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafafffffff00aaaaaa00ffffff00aaaaaa00aaffffffaaffffffaaffffffaaffffffccccffffccccccccccccffffccccccccff00ff00ff00ff00f000f00000000000ffff0000ffff0000ffff0000f0f00000
  | 2, 4 => 0xf0f0f0f0f0f00000f0f00000f0f00000ff00ff00000000000000000000000000ffffffffffffffffffffffffaaaaaaaa000f000f000f000f0f0f0f0f0f0f0f0fffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaaf0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000000000f000f00000000000
  | 2, 5 => 0xff000000ff000000ff000000ff00eeeeeeeeeeeeeeeefffffffffffffffff0f0f0f0f0f0f0f0f0f0f000f0f0f000afafafafaaaaaaaaafafafafaaaaaaaafffffffffffffffff000f000f000f000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff00ff00ff000fff0fff0fff0fff0fff0fff0fff0fff
  | 2, 6 => 0xfcfcfcfcccccccccccccccccccccccccffff0000aaaa00000000000000000000000000000000000000000000fffffffff000f00000000000f000f0000000000000000000fff0fff000000000fff0fff0ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff
  | 2, 7 => 0xff00ff0000000000ff00ff00ff00fff0ff00fff0ff00fff0ff00fff0aaaaaaffaaaaaaffaaaaaaffaaaaaafffffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 2, 8 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0ff00330033333333330033003333333333fffafffaaaaaaaaafffafffaaaaaaaaaffffffffff000000ffffffffff00000000ff00ff00ff00ff00ff00fffffffffff0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 2, 9 => 0xffffffffaaaaffffffffffffaaaaffffff00aa00aa00aa00ff00aa00aa00aa00f0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffffffffffffff00ff0000000000fcccfcccccccccccfcccfcccccccccccffffffffaaaaaaaaff00ff00aa00aa00ff00ff00ff00ff00f0000000f0000000ffaaffaaaaaaaaaa0000000000000000
  | 2, 10 => 0xffffffffffff0000ffff0000ffff000000000000ffffffff0f0f0f0fffffffffff00ff00ff00ff00ff00000000000000ff00ff00ff55ff55ff00ff00ff55ff55ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ffff0000ffff0000f0000000f0000000
  | 2, 11 => 0xf0f0f0f0fffff0f0f0f0f0f0fffff0f0ff0fff0fff0fff0f0f0f0f0f0f0f0f0fffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fffcfcccccccccccccfcfcccccccccccccaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff00ff00ff00ff00ffffffffffffffffff
  | 2, 12 => 0xfffff0f0ffff0000fffff0f0ffff00000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000fffffffffff0fff000000000ff00ff0000000000000000000f0f0f0f000000000f0f0f0fffeeffeeeeeeeeeeffeeffeeeeeeeeee0f0f0f0f0f000f000f0f0f0f0f000f00
  | 2, 13 => 0xaaff0000aaff0000aaff0000aaff000000000000ffffffff00000000ff00ff00ffccffcccccccccc0000000000000000aaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f0f0f0f0f0f0f0f0fff0fff0fff0ffffff0fff0ff00ff00ff00ff00ff00ff00ff000f00ff000f00ff000f00ff000f00
  | 2, 14 => 0x555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa0f0fffff0f0fffff0f0fffff0f0fffffffffffff00000000fffff0f00000000000000000ffffffff00000000f0f0f0f0
  | 2, 15 => 0xffffffffffffffff00000000ffffffff0000ffff0000ffff0000f0f00000f0f0ffffffffff00ff000000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a0ff00ff00ff000000ff00ff0000000000aafaaafaaafaaafaaafaaafaaafaaafaf0f0f0f0fff0fff0f0f0f0f0fff0fff0
  | 3, 0 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f00000000055550000000000005555000000ff00ff00aa00aa00ff00ff00aa00aa00f000f000f000f0f0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ff
  | 3, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000fffcfffcccccccccfffcfffcccccccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcf
  | 3, 2 => 0xffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00fffffffff0f0f0f0f0f00000f0f0f0f000000000f0f0f0f0000000000000000000000000ffffff00ffffff000000000000000000ff00ff00ff00ff00ffffffffffffffff
  | 3, 3 => 0x550055555555550055005555555555ffffffff0f0f0f0fffffffff0f0f0f0fffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555f0f0f0f0f000f000f000f000f000f000
  | 3, 4 => 0xaaaaffffaaaaffffffffffffffffffffccccccccccccffffccccccccccccfffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f
  | 3, 5 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff0000ffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000
  | 3, 6 => 0xfff0fff0fff0fff0ff00ff00ff00ff000f0f0f0f0fff0fff0f0f0f0f0fff0fff0000ffff0000ffff00ffffff00ffffff00000000f0f0f0f000000000f0f0f0f0ffcc0000cccc0000ffcc0000cccc0000f0f0f0f0f0f0f0f0f0f0000000000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 3, 7 => 0xff00ff0000000000ff00ff000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0f0000000f00000000000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf0000000000ff00ff0000000000ff00ff
  | 3, 8 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000ff00ff00ffffffffff00ff00ffffffff00000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000ff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff00ff00ff00ff00f000f000
  | 3, 9 => 0xff000000ff0000000000000000000000fffff000fffff000fffff000fffff00000ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff00000000000000000000000000000000ffffffff00000000000000000000ffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa00
  | 3, 10 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f000f0f0f000f0f0f000f0f0f000f000f000f000f0000000000000000000fffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff000000
  | 3, 11 => 0xfffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00fffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ff00f000ff00f000ff00f000ff00f000
  | 3, 12 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0f0f00000f0f000000000000000000000fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x5828200d00282c1410040014340b050241aa060c8380800505860200d00282c140d0b80142c10008102aa0b0502402005050401a1400284c240d020454160a0803c00a060483808005058241a0c00282c14090400140c030380400a060280408005
  | 5, 0, 1 => 0x1a05828200d5050241a1400282c140d0f00143a09068102aa0b08008020050d02c301006a82c1410008014160a0483c00a06048040815505840040d00282c200d06001426090681022a1c04834081b5
  | 6, 0, 0 => 0x80340820170458340b030b4200d60e8401a0410055816060f8241000605818200d000b18162b150340800614874120d0200180c090401028006058a04e041004584c101281040006098400204100458382406810401b60e88c1a04100558200e020804400610870200d020818161f050241a006
  | 6, 0, 1 => 0x5818120d02055816060f8401e0060984072041004580c0e1c01040006058dc120d0200181606048bc1a006030d81a041000180c091a834080060002c140906801416160803408346058180820198018260d020803c116058181232020018380d020803c1b6058241a311100181610180bc02006
  | 6, 0, 2 => 0x58401a0410115816101281040446218681606048358160921034080060581882100680181606200fc1a006058241a25020018160d0205c44006058247c0d0200181606048f4080061e04c200d02045816061d8200800605818080f0b8018741d08034081560587c200d11001816090081044006
  | 6, 0, 3 => 0x29074200d0205580c1f080342800605818a20d0208180c1028010400060313c1c04101398340b03024080f6058189a090680180c0900810280062182c98100680189606048040800605818124a020018160604924080060581812270200180c1002080900060811c4a0410119816060483408006
  | 6, 0, 4 => 0x5818120d1880183a0d020803c15605818122f0080181659049600800605818120d020d18ae06080340820605818ac0410001816060f8342e006030401c04100018160604810aa006081501a041006d80c0d0205c280060d02c120d0208983a1000810401560594c1a0411001816060f82402006
  | 6, 0, 5 => 0x80340820310018160608010c2006030241a4702001834060483408146058401a60110018163708034085f60581814100680180c102f0380800605818200d2e80180c0900810001b60e0401a042e06d82610020801e1161d02c14100680183810020801e1b605870120d02001816062d96808006
  | 6, 0, 6 => 0x5818200d358018160604834d4006058183e1004001816060801c1a00603098120d0200180c690701040006058181a680200181667200401a006058181204330018740608038080060e840ca04100558161f050401a0060d02c0c1f048358160604990080060304c240d02001816060498c1a006
  | 6, 0, 7 => 0x5818120d000b1816090203c4400605840e604100018e4100681040006058181271020018000b050401a005098a01a041004581606380340800605818320d020018860b030401a6f608034dc041006d85216080040800605818206d0200181606049b008466058181a040b80181606040102e006
  | 6, 0, 8 => 0xe840082007855816060f8241e00608034f2041004580c090203c2800621868164c080358f00604834081b60303808200f00180c033b8104000603040ec0e100018160604994080060d02c0c090401181606168401a006059d4200d020458160629834080060582820090680180c103a01028006
  | 6, 0, 9 => 0x803408204086d80c190691c080060803408204005580c130483408006058189a10068018340608038082060581812043f8018fc1d08034082060e0401a041006d8160606810407d60587c120d110018167c04834081163d84c200d0208181606081e80820605870200d0217d8120d0208828006
  | 6, 0, 10 => 0x148181201020018860b030241a00608004dc041006d8160d020810c0060581820740200181610180bc1a0060581802040b8018160604a1408006082101a04100458160641a08080061a8f81a0410139826101381040116058183e1000801816060801c0200605818200d30001826100681040116
  | 6, 0, 11 => 0x1d04c200d020458160604a3c08006030401a04102398741c08034081b60302464040a00180c261c010400060307c120d0a00181606468340800605818128c02001816251c01040466058183e0d0f0018160608010408b605818128a020018161006a2462006058182088020018160604a1c08006
  | 6, 0, 12 => 0x1d0182001020558340b031c01a046058192c0d022558740b050241a0060d02c0c0d0205d81606048112800605818240d0200180c0d0208126006058f89204101398340b0307c200d605a481a04100018160904010440060300d2201020018161002081200060d02c0c0900811816160803408156
  | 6, 0, 13 => 0xe04002041006d80c1002081300061d01846010200181606050241a00605818120d2e8018169708034082060e040c8041006d8160608034d4006
  | 7, 0, 0 => 0x2c0c4f47810404e7000680c100691c082070002c0c1006810be1170002c0c10068113c0070002c0c4f020801e4e70002c200d02080441570002c0c0906968080070002c0c9d4e01040007000e8167c08034081170002c56060483408007000181a3802080280070002d360d0208134007000e8200d02088280070002c0c100480408007001e0381006810401b70002d32100681040007
  | 7, 0, 1 => 0x18200410250001b70002c203e020801e007002980c100681040007001f8160608034082070002c0c1052804080070002c0c0906810004e700290160608034080070006816060803408a370002c0c100208144007000401a311008828007000681606508401a0470002c0c100681000a070002c0c6c020803c467000000c0906810280060002c0c23020801e0070002c0c10068113e007
  | 7, 0, 2 => 0x2c0c10068102e007002ac160608034400070002c460d0208044007000a416160803408007000003a1006810401560010c340b03040400f70002c0c105501040007000e816061d834080070000016060f8241a0060002c0c4008004400070002c9e0d02080444e70002c0ca9068103c0070002d500608034080070002c200d538804400700068160608190082070002c2025020801e007
  | 7, 0, 3 => 0x2c200d1008800b57000681652030401a0470002c20b40208044007002cc160608034080070002c082007878440070002c0c104781040007002c81606081b008207000e80c130803408007002c40c10008104000700018200410250aa0070002c0cb006810400070002c0c1006abc40007000195c0306810400070002c0c100203d5a007002b016060483408007000e8160608010fe007
  | 7, 0, 4 => 0x68160612034082070002c0cbc02081760070002c20270208044007002e83406080040820700018202f06880280070002c0cb90803440007000680c260803408207002e00c100081040007000e8160604820080070002c0c09068103c0070002c0c9604834080070002c0c100681040b77001e00c1032010401b70010d6c1a05818200d70002c200d020895a0070010c340b0803440227
  | 7, 0, 5 => 0x2d8a69020801e00700018200d02050005f70002c0c1002081280070002d881006810401170002c0c160800408007000401a0451888280070030c0c1000810400070001820c206810280070002c0c40548401a00700304160608034400070002c0c0d02081800070002c0c10020817e0070002c204902080440070002c200d022f8440070001820010208000bd7000e816060821408007
  | 7, 0, 6 => 0xe81606008103c007000e816060821c0800700084f00608034082070012c200102080440070002c0c0d0232c3c0070002c0c090680408007000a4740608004080070002c0c100681040ca70010c740b030401a0070002c0c1007010400070002c0cc908034080070002d8a0d0208190007001e00c1000810401b70002c0c10068118e0070002c0c40068803c0070002c0c106301040007
  | 7, 0, 7 => 0xe816060823008007000a43a1006810401570002cb206048340800700018200d02080281570002c0c1000811a400700018200e02080004e70002c20580208000d170002c0c1068010404670006816064e968082070033c0c1006810400070002c0c106700440007000681606548401a0470002c0c100688000cd7000e8160608228080070002c0c100681198007001e00c2406810401b7
  | 7, 0, 8 => 0x2b00c0346010400070002c205406810400070037016060836c082070002c0c106d03408007002d8340b03040080f70036416060803408007000681610020801e2270002c0c1006b60620070002c0c65020803c00700018200d02081ae0070002c20d62c010400070002c20d502081a80070002c0c100681000d37058195c6900810400080002cf81000810401170004002041008828007
  | 7, 0, 9 => 0x2c0c1002081c60070002c0c1000881c4007000407c0d02080280070002dc2100681040007002d8340b08034082270002c0ce0020803c0070002c20df0681040117001e00c0d020803c1b7000e80c101901028007000a43a23068104000700018460d02080280070002c0c16068103c0070002c0c106f004080070001820dd0081040007000189e0d02080284e7000681606080241a047
  | 7, 0, 10 => 0xe816060823c080070002c1a251c0104000700040060102080440070002c0c281381040007000681606200401a2070002c0c0915034080070002c0c1073010400070010c3406080344014700018261000810400070002c0c2806810400070002c200410154440070002c0c0d02081ca00700018082007878280070002c0c1006811c80070002c0c1017b081a007000401a250208028007
  | 7, 0, 11 => 0x18200d020805c0070002c0c0d1c010400070001820490208028007000e8161004010440070304006017601040008002b00c03020801e0070002c0c1006811d600700068740b03040020470002cf80d020803c117003a8160604834080070002c0c10188801e0070003408200f0882800700018202702080280070002dd21006810400070006816e8030401a2070002c0c0d02081ce4e7
  | 7, 0, 12 => 0x2c20c200810440070002c0c1079004080070010c160608004400070002c0c1006bc440007000e816060801128007000681606083c01a207002b0060d020804400700068160608194082070001820ef00810401b7000189e3506810404e700000160604820080060002c202f00880440070002ddc102c010400070002c3810020801e0070002c0c6947810400070002c0c1006811da007
  | 7, 0, 13 => 0x182035068104000700018200d7d810400070002c0c107d010400070002c0c100681000f9700018200d02081f00070304006012c010400080002c0cf706810400070002c0c107b0bc020070002c0c1006bd4080070006816060b0401a04700018260d020803c0070002c0c1002081e80070002c0c09068100046700314d20d02080280070002c0c1000811e6007000406a3e0681040007
  | 7, 0, 14 => 0x18200102080010270002c0c1080810400070002c0c100228c1e00703040d20102080001b800040020410088001b70002c0d0008034400070002c0c0d02081fe0070002d3210008104000700068740b03034081e7003f80c1000810400070002c0c1006811fa0070002c0c5a0208000447000182047020801e0070002c0c9d1c01040007000680c10020801e1470002c0c1006bf040007
  | 7, 0, 15 => 0x18200102082180070300cd20d00810400080042c200d0208214007002d8340608034081470581820010208001098000401a4702080440070002c0c100081000a070002c0c0d020780108700068200d02080441470041c160608034080070006816060803408d270002c0c1006c18400070002e0a06080340800700018200102170001b7000182035248104000700410200d0208206007
  | 7, 1, 0 => 0x2ca406080101e00700454340b030401a0470002c0c108a034080070002c0c1048834080070002c0c1006812260070002c0c2306810401570002c206402080440070002c200d8908044007004440c1006810400070002c0d1008034080070002c0c10878104000700018200410154280070002c0c1004010005f70010c1606068803c0070002c0c10068121c0070043416060483408007
  | 7, 1, 1 => 0xe80c1004010280070002c0c8c020803c0070002c0c8f2d01040007000184c10020801e0070002c0c1006c68400070001826101c810400070002c0c103b81040007000e816061403408007000a4160604834080070002c0c0d8c810400070012c0c101780440007000195c0300810400070002e301006810400070002c0d17068104000700458160604834080070001820010208036117
  | 7, 1, 2 => 0x4780c1006810401b700164205802080280070002c0c10068123a007000e8160604804080070002c9e3e06810404e70002c0c100681040157002b00c0d02082180070002c0c24020801e0070002e380608034080070012c0c1061004080070002c0c100681236007000680c130803408207000a4741d08034080070002ca4100681044007000000c1007010400060002c200d6801040117
  | 7, 1, 3 => 0x2c480d02080440070002c0c1006a9c40007002901606068103c0070048c0c100681040007000681722030401a0470002c0c109081040007000e816060f8401a007000e81606068e00800700018200d188802800700098200d02080440070002c0c1000810b80070001820359001040007002d81606080040800700018203200810400070002c200d8f8804400700018202f0088028007
  | 7, 1, 4 => 0x2c0c4f24810404e70002c0c9d02082500070002c0ca9080101e007000e81606080c8080070002c0c10938104000700018200102080012670002c0c23068104000700494160604834080070002c0cae2d0104000700070200d0208028007000e81610068c4440070002c200d370104000700018640410078280070002c0c100208248007000f00c1308034080070001820c20081028007
  | 7, 1, 5 => 0x2d521006810440070002c0c0d95810404e70002c203e24810400070002c0c1006812540070002c0c10040115a0070002c0c100088000cd70002c0c8f020803c0070002c0c100688000b570002c0c105a01040007000681606084a41a0470002c0c1604834080070002c0c1006810009570002c206c02080444670002c200d1281040007000e81606068102e0070002c203e0681040007
  | 7, 1, 6 => 0x2c0c1096810400070002c0c1024810400070002c0c10068117c00700018200361004080070002c0c0d021703c007002d81606068103c0070002c0c10048101e007001f026100681040117002e00c01020803c0070002c0c1013810400070002c0c10024b01e0070002d3a5a0208044007000e80c101a83408007000681606048340800700068160600810401e70001820031780440007
  | 7, 1, 7 => 0x2d3a1012810400070002c2c10068100011700018200d02082660070002c200906810440070002c0c04102503c0070002c0c107781040467000181a471c010400070002e6410068104000700018206402080280070002c0c1006cc440007000e8163708034080070002e600d020825e00700018200d0228c28007004b8860b030401a0070006816060823008207000e81606080bc1a007
  | 7, 1, 8 => 0x2c200d18a8c440070002c0c280081040007000680c101901040147004f00c1000810400070002c0c1002082760070002c0c1000811c80070002c200d02082740070002c0c1017b080200700019881006810401b70002c0c1006812720070002c0c1006ce0400070002c0c40080801e0070002c0c1006cdc400070002c0c10068100136700018200d020826a1b70002c0cae9a01040007
  | 7, 1, 9 => 0x6816060823c08207005100c0306810400070002c0c01023483c0070002c0c0d0208286007000a43a1000810400070002c0c10a10104000700018200102080280070002c80100688044007000182141020802800700069560b030401a2070002c20580208280007000182001020827e0070002e7c0d0208044007000a4a41d0803408007001480c1006810280070002c0c10068127a007
  | 7, 1, 10 => 0x6816065c8401a2070001820c200810001b70002c200118880440070002c0c0da48104000700068740b030241a04700000160604804080060002c0c1006810014870002c0c10a3810400070002c0c10068828c0070002c0c1090010400070002c0d45080340800700018480d02080280070002c0c011c01040007000e81610008104400700018202f00880001b7000e816060803408157
  | 7, 1, 11 => 0x2c0c10a7034080070002c0c1002080aa007001e00c10020801e1b7001e016060483408007000e8160611834080070002c0c10a68104000700018206c02080284670000016060f8401a0060002c2065020804400700018214c06810401b700070200d02080001b70002c0c16080101e00700068160608034085c7000e8160627834084e70002c0c10a5834400070002c0c10a503408007
  | 7, 1, 12 => 0x2c0d54068115a0070002c2c100681044007000e816060203c3c0070004c200d02080001170054c175208034082070002c0c6c1c0104046700019521006810280070006816060801040947000e8161006894080070002ea26906810400070002c381006810401b7000e816101f034080070002c200da8010400070053c161006810440070002c0c09068101e0070002c0c109581040467
  | 7, 1, 13 => 0x2c0c0d023ac3c00700074200d020803611700560160627834082070002c0c10023481e0070002c261006810401170055c3a100681040007001e00c1006810b81b700018200d02082ac0070002c0d5506810400070001820350081040007000001606068102e006000a43a0d020803c007001e0200d02080441b70001821140691c080070010c343a05818200d7000193a5a0208028007
  | 7, 1, 14 => 0x18215f02080280070002c1a3110078440070002c0c1002082bc0070001820090681028007000e816060812408007000186a0d02080004e70002c0c0d023b43c0070002eba1006810400070002eb81006810400070002c0c10ad834400070002c0c1006812b4007000e8160d0207844007000e816060809c080070002c0c10ac810400070002cf810020801e1170004008200788828007
  | 7, 1, 15 => 0x182163068104000700018200102082c40070002c0d61200401a0070002c0c1048804080070012c740608004080070002c0c1000810005f70002c0c1f080241a007000681606083681a047000e8160608128080070002c3810068104000700069b20b030401a0470002c0c32020803c0070002c20010228c4400700018206402080001b70002c0c1002082c00070002c200d0234844007
  | 7, 2, 0 => 0x6816061403408207000e80c1000810280070002c0c09068102e0070002c0d690681040007000401a471281040007000186a0d020803c0070002c0d68020801e0070002ece1076010400070002c200d0208102007000e816c534834080070002c0c018c81040007000182610020801e00700018801006880280070002c0c1002082cc0070002c0c10b2810400070002ec8100681040007
  | 7, 2, 1 => 0x18206502080280070002c0ca108034080070002c200d025b0440070002c0c1002082d600700018200102080aa00700068160606811a41e700018200d23810400070002c0c38020800046700018480d02080001b700068521d08034082070002c0c2f068803c0070004c200d020804400700068740b03040080f70002c0c1000810401570002c0c1002082d40070002c0c1d0483408007
  | 7, 2, 2 => 0x18200d02082e00070002c0c230081040007000681606068e0082070002c0c1032010400070002c1a0451878440070002c0c1006c484000700068740b08034082270002c200137010400070002c0c4f00810404e70002c0c1006812de0070002c0cc2068103c00700018208f070104000700018381006810401b7000a43a10328104000700018200d02082dc0070002c0c1006880016d7
  | 7, 2, 3 => 0x2c200d025cc44007000e80c1001804080070002c0c101503408007000681606080c80820700018261006810401170002c200112810400070002cb21002082e4007000681610068c440227005c40c1006810400070002c203e0081040007000182c100681028007000e8160608010aa00700000340b030241a0460010c1606080801e0070002ece102c010400070002c0c0d02078005f7
  | 7, 2, 4 => 0xe81606aa034080070010d6c0b030401a0070002c0c100081040007000e80c0d02078280070002c0c10a0810400070002c7c0d02080004e70002eae1006810401170002c0d7a06810400070002c0c1006812f20070010c161006880440070002c0c10008115a00700018217802080280070002c0c1006810017770002eec6906810400070010c340b03040022070002eea1002082e8007
  | 7, 2, 5 => 0x2c0c240681040007000680c101a8340820700018060d02080017d700018200d02348280070002c200d025f0440070001806690081040007002e80c1000810400070002ef60608034080070002c0c4f04834080070002cf82806810401170002c02041007844007000184c100681040007000193a102381040007000e8160608034083470002c0c0d020803c1570002c0c1006c7c40007
  | 7, 2, 6 => 0x2c0c100681306007000e816060681304007002b0740601834080070002c0c10c0810400070002c208c0208044007000681606800401a207000e8160608034620070002cd20d020830000700494160608034085f700018200d02082febd7001f0200d02080281170002c200d02082fc0070002c206c12810404670002c0d21020803c007000e81606080bc02007000e816590816008007
  | 7, 2, 7 => 0x68160608034085f700040640410088280070010c340b03034401e7000182628068104000700068161006811462270002d8a690081040007000184c103601040007000681606083081a0470002c0c0906810001170002c1a25020803c0070002c7c0d020803c0070002c0c1000cdc40007000e8161c08034080070002c0c10c2010400070002c0c4902080004e7000681606080bc1a207
  | 7, 2, 8 => 0x381006810401b60002c0c5b08034080070002c0d8e06810400070002c0c27020803c0070002c0d8d08034080070002c0d8c0803440007000e80c1000810001b70002c0c8304834080070062c0c1006810400070002c0d8a06810400070002c0c1006810418970002c0c1006e20400070002c0c0d020795a0070002c0c0d020830f867000681606880401a0470001b0a100081040007
  | 7, 2, 9 => 0x2c0c10af810400070002c0c10c98104000700068161000810402270002c0c1077810419270001a8a2608034080070002c0c100482008007000e80c100691c080070002c0c10068125800700068740608034081470002cd20d02080019170002c0c10021701e0070002c208f0208044007002d81606080101e0070002c0c49020803c007006401606c783408207000e81606048101e007
  | 7, 2, 10 => 0x2c0c1052834080070002c0c10cc010400070065c0c0306810400070002c0c5a020832c0070002c200d0217044007002d8161006810440070012c0c01020803c0070001821950081040007000e8160608190080070002c0d9406810400070002c0c103281040157000e8160906810440070002c0c10a580440007002d8340b030400204700000261006810401160043416060802008007
  | 7, 2, 11 => 0x1802041007828007000184c102c01040007000e8160608010cc0070002c200410250440070012c160604834080070002c500d02080001170001b3a10068104000700068160611834082070002c0c1006813380070002c0c1006813360070002c0d9a08034400070010c0c1006880280070002c0d3e06810400070002c0c1006813320070002c202502080004670002c0c10068c546007
  | 7, 2, 12 => 0x6816060803408ad7000e80c2608034080070002c0c7508034080070002c0c101c8104000700018060102080004e7006780c1002080aa007000681606020801e1e70002c0c090681044007058195c1076010400080002c3810320104000700068161006894082070002dd00608034400070002c0c1006811960070006816101f034082070002c0c2332810400070002c200d0231c44007
  | 7, 2, 13 => 0x2c0c103281040007001e0160608034085f7006900c10068104000700068160d020803c2270006816060809c08207002b00c030081040007000e8160612034080070002c0c10008c4400070002c0da302083440070002c0c10d08104000700074200d02080001570002c0da0068104000700018208c02080280070002c0c0906810280070002c0c10ad804400070002c0c10068133e007
  | 7, 2, 14 => 0x2c0da908034080070053c16060803408007004b8861a05818200d70002c0c04101543c0070002c0c0d02083500070069c160608034080070002c0c1006e98400070001952100180408007000184c6906810400070002c381000810400070002c200d6c0c44400700068160608124082070002c3a1006810401570002c0c107803440007002d8340b03034081e70002c0c10d281040007
  | 7, 2, 15 => 0x2c0c10024b0aa0070002c0c0906820080070002f566906810400070002c0c0906810005f700068960608004082070002c0c1070010400070002c0d4c06810404e70002c0c28020801e0070002c38240681040007000180601020803c0070002c0c100681041aa70002c0c160802008007000e81606081b0084670002c78060803408007001ec167c0803408207000184c102d01040007
  | 7, 3, 0 => 0x2c500d02080440070001b5e0306810400070002c0dae06810400070002c0c0d020835a00700018208f02080280070002c0cdf06810404e70002c0c046903c3c0070006816c534834082070002c0c10020835846700018200d3c81040007000e81606040103c007000a43a10020801e0070001820034601040007000e816064e968080070002c0d6900810400070002c0c10bc01040007
  | 7, 3, 1 => 0xe80c0906810280070002cf80604834080070002c0c10d9010400070002c0c1006813620070002c0c0d188803c007000182047008104000700068160608508082070002c0c38020801e007000680c1000810401470002c0c10d801040007000e816100203c440070002c0c2f008803c0070002cb258020803c0070002c0c106703440007002b00ca90183408007000840c100081040007
  | 7, 3, 2 => 0x2c200d020836a0070002c380d020803c00705818200102080004480002cf81013810401170002c20311003c440070002c0cc2008103c00700018200d0217028007000001606048101e006002d80c1006810280070002c1a04690784400700018203202083680070002c0c100081146007004783a1006810400070002c0db308034400070012c0c1002081280070002c0c8f1c01040007
  | 7, 3, 3 => 0x2c0c10360104044700000160906810440060002c0c2432010400070002c0c9d04834080070002c200d02083741170002c0c10068137200700018200410250280070002c0c106f0340800700018060d02083700070002c0db72d01040007004541606080340800700018801001804400070002c1a380208044007000e816060f8241a0070002c0c10020836c0070002c0c093603408007
  | 7, 3, 4 => 0x2c0c0d020837a007000680c1001804082070001826100681040007000182035020801e00700018020410078001b70002c0c10de01040007032b8200102080001b80002ca4060800408007000e81606200401a0070002c2032020804400700068160608010405570002c0c1006881c400700018206c23810404670002c0c093483408007000a4200d02081000070002c200d0208376007
  | 7, 3, 5 => 0x2c0dc00681040007002e00c0d020837e0070002c0c10178801e007000181a47020803c0070002c0c0906810001b7000680c0d020803c1470002c0c09068115a0070002c0c1006812d8007002b00c400183440007003a816160803408007000183a1006810401570002c0d6806810400070001826101381040007000184c1000810400070002c200d020837c0070002c0c090681000957
  | 7, 3, 6 => 0x1820030208128007000681606080bc0220700068165908160082070002c0c10610101e007000e8160608194080070002c0c64020803c0070002c0c0d025bc3c00700018208406810400070002c0c10428115a007000e81606e083408007000406a0d02080440070002c0c0d0228c3c0070002e4406080340800700068740b03040100470002c200d0208800f970002c0c240081040007
  | 7, 3, 7 => 0x2c0c1094834080070002c0c09069600800700068160608308020470002c0c1006812e600700018200d77810401b70002c0c10068100108700018200d020838600700069580601834082070002c0c100203c005f70002c202f0688044007000681606080346220700018200d070104000700708160608034082070002c20045183c44007059a41a0410000224e80002c0c0906a0808007
  | 7, 3, 8 => 0x18500d02080280070002c0c1017881280070002c0c1006811e60070002c200d02088005f70002c210f02080440070002c0c0d025e43c0070002c0c10068138e0070002c0c10020838dc57000e8f00608034081b70002ca406068103c0070001b880d020827e0070001992101a834080070002c0ca908004080070002c20c206810440070002c0c10790340800700068161c0803408207
  | 7, 3, 9 => 0x2d8a060483408007000181a0469078280070002c0c1061011280070002c202702080001170002c200d0208399cb70001b182608034400070002c0c10020801e157002eb94060803408207000184c0d020803c0070002c0c1006812f800700074200d0208392007000e80c100203c280070002c0c107b0bc1a007000193a262d01040007000e81606e40340800705818206906810005f8
  | 7, 3, 10 => 0x1820470208000467000680c1000810401b70002c200d8d080440070002c0c1046010400070002c0c0d020839a007
  | 8, 0, 0 => 0x2c0c10778040820004000167c030404e04100020000b0803408201142801000030401a0410078280080002c206c0689408200040001606080340820df8020000b030406a0d020800100005818200d2481040008000000c1019010401400380016060e8400204100020000b030401a270208001000059480c1d0803408008002b00c10068104014004000740b030401a04000460000b030401a04105fc01000058181a041003c3c008
  | 8, 0, 1 => 0x2c0c1006bb00820004000340b030401a041003e0000b030401a041058801000258e81606080340800800018200d008104014004000347805818200d020820002903074200d02080010000002c0c1006810b8007000016c0b030401a04003800160608010400f0011a000001d02c0c090681000e0056018200306810400080002c0c100681041ba004000001a05818200102081c004b030401a0102080010000002c0c104781040007
  | 8, 0, 2 => 0x2c0c4f0681040002740001606080340820cb0020000b03274206c02080010000581b461006810400080002c0c10068c44022004000740b030401a040a00200059030401a04100500100005841aa0d02080440080002c0c105e03408200040001606080340820e60020000b0313c200102080010000002c0c1002081280070002c200d0208044002340001606080340820000560003a05818200d0208801000058183a0d020803c008
  | 8, 0, 3 => 0xe816060800c1a04004000740b030401a08020020000be7018200d02080010000d02f94060803408208000e816060803408002fc000520b03040082007802000430d02c0c10068800100005818200d020830e0080002c0c1000810400008c0000c10018340204100020014405818200d02080010006e02c0c10068104000800000340b0303408200f380016060863c1a04100020000b030401a041015401000cf02c0c10020801e008
  | 8, 0, 4 => 0x740b03040080f0038001606019a41a0410002000ba05818200d02080010000002c0c2806810400070002c0c100681146220040001606083081a01020020003a059f00c1006810010000d02c0c1d08034082080002c0c10068104000e7c002a61a05818200d020820011e05818200d02080010001482c200d02080440080002e60100681040220040001606080bc1a01100020000b2c8401a580208001000058189e0d020803c008
  | 8, 0, 5 => 0x2c0c100681041ac0040000c100681040140011a0000608034020410000370000d02c0c1006b6c08208000e81606081a41a04004000000b03034700410001c004b0581820010208001000000e816100681044007000e816064e8401a04004000340b03548200d020820000b0303408200f000230000002c0c0d023483c007000e81606081b01a040040001606080901a04100020000014874200d0208000e00058193a102c01040008
  | 8, 0, 6 => 0x2c0c9d081680820004000740b030401a040006e0003a05818200d022b40100005818200d02083440080002c0c100681041720040001751030401a04100020000b0304002041005001000058193a690681040008000001606080c808200038000c10068104014818020000b03614200d02080010000d02c0c10020801e008000001610068c44022003800160608004082011002000000002c0c090681000c0005818200d0208280008
  | 8, 0, 7 => 0xe8160608034b0040040001606620401a04100020000b030401a0410003a500000018203506810400070002c0c100689408200040001606080f81a04100020000b030401a04104d401000e882c0c1006810400080002c0c1006cd008200040016c1a05818200d020020000b036dc200d02080010000581ba0100681040008000681606278401a04104000160608034c804100020000b030401a04100030d0000d02c200d0208044008
  | 8, 0, 8 => 0x16060803408002fb800160606810401e0a00200000058401a045188800e000002c0c106103408007000a40c1006810401400400016060800c0204100020000b0303408200f08801000c802c0c10068104000800068160608034082008c0001606080340820e48020000b03750200d02080010000002c0c10178344000700018206c0691c0820004000160608037a604100020004b058181a0410078010000581821950681040008
  | 8, 0, 9 => 0xe8160608034080027400016c5031a41a0410002000001d018200d0205000e003c02c0c10020801e008002b016060183408200040001606081b00204100020000b03042980d020800100005818206c0681040468000e8160608034b404004003ae0b030401a0410002001d605818200d0208001000059f00c1000810400080002c0c10ea834082000400016060183408200013a0003a05b140c100681001000058401a0410089a8008
  | 8, 0, 10 => 0x2c0c10ec034082000400016063483408200013a00000058189e0d020809ce000581820017601040008002b0740b030401a0400400016060183408200f00200078058401a041008801000058193a0d2d01040008000193a260803408200040001606080340820005f60000b032a42003068100100005818206900810400080002c0c106f8340820004000000b08004082011001c000b03274200102080010000002c0c100681040157
  | 8, 0, 11 => 0x1606020801e1e003800740b030401a040f00200000058401a250208000e000581aec1006810400080000016101f0340820003800340b030401a041008a0000b3e0181a041007801000ac02c0c100681040008000680c1006810401400400016060800408200006e0000b030401a041042801000058181a041007b7e008000001606118340820003800344b05818200d020820000b0e8401a041000023000058401a041003c44008
  | 8, 0, 12 => 0x2c0c400800c1a200040001606080340820c0002000060803408200a0017b00005818d20d020803c0080002c0c10009600820004000000b06810401e11001c00000581820270208000e00058193a0d020803c0080002d36060803408200040001767030401a04100020000b031b01a0410078010000002c0c10068115a0070002c0c100691c0820004000340b030401a0410052000002186816060803440e001082c0c100681040008
  | 8, 0, 13 => 0x65c160608034082000400016c503040020410002000002581820010208000e00058181a0410078001b80002c0cbc06810401e004000520b030401a04100560000b030401a041040c01000059640c102c010400080002c0c106a834082000400016060e8400820078020003a05818200d0081001000058401a041008a5e0080002c0c10020801e00e2c00016060803408204d0020000bba81820041003c010000002c0c102481040007
  | 8, 0, 14 => 0x340b03040082007b8033c0b030401a04100020000b030400204100009d00005818206c0208000468000000c10008104014003800520b0308c1a04100020001a059f00c1006810410000581820041003ee80080002c0c1000968082000400016060e0401a04100020000b0e8401a0410088010000002d8a690681040007000e81659030401a040040001606130401a04100020000b030401a6502080010000d02c0c100183408208
  | 8, 0, 15 => 0x2c0c4f08010400f00400000b60d02c0c1006811c001a05818206906810410000581a6010068104000800000340b080340820113800340b03274200d020820000b030401a9c02080010005602c0c10008104000800018200d020801e140040001606080340820400020001a05818206c06810410003c018200d02080280080002c0c0d020830e1e00400016060696808200013a0000b030401a041000323000058181a58020803c008
  | 8, 1, 0 => 0x2c0daf080340820004000003a05818200802001c000b0303408200f0009d00005818200d0208176008000000c0d020803c14003800164f080340820110020001a05818200d02080370000581820019a010400080002c0c0d2d010401e004001d43a05818200d02002000000304006010208000e00058182001020803c0080001b8810068104014004000000b0304008202a801c000b628181a04100780100005818200d6801040008
  | 8, 1, 1 => 0x161c080340820003800000b03041840102001c000b080340820110002300005f680c100681040008000e81606080340800234000340b030401a58020820000056018060d0208000e000581bb2100681040008002b0160606810401e004000000b030401a3110001c00dc0d02c0c1006810410000002c0c101780440007000001659081600820003800340b030431e0d020820000b03040b004100008d0000581820041003c00118
  | 8, 1, 2 => 0x1e00c100681040000dc000340b030401a5a020820003a05818200906810010005d068160608034082080076c1606080340820004001700b030401a0410002000000304002041000036e0005818205a02080004680006816c5030401a04104000160606810401e0061a0000bd5818200d02080010003e018261006810400080002cb206080040820004001620b030401a04100020000b030401a04106e00100003074200d0208028008
  | 8, 1, 3 => 0x2c0c100681040d4004000000b03040c80410001c00060803408200a6d0010003c02c0c1006810401b80002c0c10020801e220040022c3a05818200d020020000b08034082011003970000002c0c10068114600700068160608034082027400016060680408200f002000c305818200d020800100000018200d23810400070012c160608010400f004000001a030401a0410051c010d1d02c0c10068100100005818200d0208000bd8
  | 8, 1, 4 => 0x2ece0608004082000400016060801041c60780200006080c81a0410050010000d02c0c1006810401e80002c200d020804414004000000b29018200d02001c000bee018200d0208001000059f0200d0208000118000189e1006810401400400016590303408200f0020000b03040082007850010000d2b0160608034082080012c1610068104022004000160608035180410002000291d02c0c10068100100005818200d0208000448
  | 8, 1, 5 => 0x1606081b00820233800340b030401a01020820003a058182c10068100100005818208f06810400080002c0c1001810400f00400016060800408200011a01606080340820000449d20005818200d02081ce00800018200d02080280008c000000b030901a0410001c000b03041ba0d020800100005840d20d02080001180002c0c10068104000eec0024a3a05818200d020020010b058401a041008801000000184c100681040007
  | 8, 1, 6 => 0x2c0c1036010400f004000340b2c818200d0208200000058193a5a0208000e00058195c100681040008000001606548401a0400380208060803408200a0020000b0800c1a0410088010000581820280681040008000189e101a834082000400017de030401a04100020000b3e01820041003c010000d0e8160608034080080002c0dc40803408200040000c1d0803408200006e001900d02c0c1006810410000581826100681040008
  | 8, 1, 7 => 0x2c206c06810402200400017ca030401a04100020000b0303408200f2680100005818200d02080019280002c0c100681040c80040001606080340820978020000b03040d2041003c0100005818200d1c010400080002c200d2c010400008c000000b08010400f11001c000b0327420041003c0100005a6c0c0d020803c0080002cf81006810402200400016060803408204a0020000bef818200d020800100005818200d023483c008
  | 8, 1, 8 => 0x780160608034082000402c0c1001834b004100024000b0368c20041003c01000030401a04100527e0080002cf80608034082008c000160608010400f0006e0015305818200d0208001000030401a0410088280080002c0c10068104000e2c0001610348340820110020000b4e8401a04100880100005dd40c100681040008000a4160608004082000400096060803408200a002000000581820090681000e00058181a041007800468
  | 8, 1, 9 => 0x2c0c1006b6c08200040001606080340820ba0020000b03040b0041003c010000581bc21006810400080002c0d52080340820004000003a05818200102001c000b030401a042e0003700005818200d77810400080002c0c1006810400081402c0c103483408200006e4000b08034082011000370000581820041003caa0080002dfc0608034082000400016100681041cc11002000b205818200d02080010000002c0c400803440007
  | 8, 1, 10 => 0x1ec16060803408200040000c100183408200a002000ac05818208c020800100005818200d02080361180002c0de20803408200040001757030401a04100020000b08034b004100880100005818200d02083680080002c9e101f0340820004000000b03040ca0410001c0029058181a0410078010001d02c0c10068101e0080002c0c1006810410c0040001606080c808200a00200006080340820bf850010001d1e016060803408008
  | 8, 1, 11 => 0x2c0c10020801e00274000003a058181a040f001c00000304008200785000e00058189e1024810400080002d8a10068104022004000160606810401e5d8020007c030401a04100500100005818205a020801e00800000f0060803408200db8001606080340820940020007805870200d02080010000002c0c1608034080070002cf806140340820004000340b030400204100020000b6281820041003c010000d02c0c100681040468
  | 8, 1, 12 => 0x2c0c101183408200040001606278401a041013a0000b080340820110009d00005818200d02080012680002c0c6c068e00820004000000b3e0401a0410045c0006081a41a0410050010005602c0c10020801e00800000200d0208044140038000c9d0803408200a0020000005818200d0234800e0005818200d95810400080002c200d2d01040220040000c103603408200a0020000b030411e04100009d0000581820320681040008
  | 8, 1, 13 => 0x2c200d020803c220040000006098401a0410001c00b8058181a0410078010001482c0c1032810400080002c0c106b03408200040001704030401a0410002000060803408200a0003700005f8c0c1006810400080002c0c10020801e1e004000740b03074200d020020000b030401a0410001a30000d0a416060803408208001e01606081900820004001580b080340820110020000b03040082007e88010000d02c0c0d020803c008
  | 8, 1, 14 => 0x2d8a1034834082000402c0c10348340204100024000b2c81820041003c0100005f9c0c1006810400080002c200d008104022004002780b030401a0410002000060800c1a041000037000f302c0c100681040008001e01606120340820004000160608034082000796000000d0e816060803408e00058182001020801e00800018200d2c01040140040001606f20401a04100020000b030401a0410003970003c02c0c100081040008
  | 8, 1, 15 => 0x16060823008200038001606080340820e3002000060803408200a0009d0003c02c0c0d020803c0080002cb21006810402200400016060800408204a0020000b77018200d0208001000030401a5a02080280080042c1606080340820004000000b0300408200f001c000b032b8200102080010001482c3a100681040008000e81606278401a04004000004305818200d10001c00c5030401a04100500100005818200d020827e008
  | 8, 2, 0 => 0x581820010208001928
  | 9, 0, 0 => 0x5818200d008104000805818200d020803c0085602c0c10068104000805818200d02080004e800018200d020802800705818200d2d0104000805b140c10068104000805818200d2c0104000805818200d02080001b805818206906810400080002c200d0208044007058193a10068104000805818206c06810400080002c0c10020801e007059f00c1006810400080581820030681040008
  | 9, 0, 1 => 0x5818200d020802800805818200d02080440082582c0c10068104000805818200d0208000118058189e1006810400080006816060803408207058183a1006810400080002c0c0d020803c00705818200d020801e0083c02c0c1006810400080002c0c1000810400070d02c0c100681040008000e8160608034080071482c0c10068104000805818200d0208000468059640c100681040008
  | 10, 0, 0 => 0x2c0c100681040007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0x3f00003f7ef3fcf0fffb3f7ffc00fffc00000ffffc0003fff0000000000000ff003ffc335003f00003c78f3f0f0fc333c6f0000000000000ff003ffc00000000000000000fcf0c0003f7f000000000000000ff3fc3c000fffffffffffff000000000000
  | 0, 1 => 0xffff1c1c07f03ff00c03c0073000000000000000ff3fc3c0000000e3e3f80fc00ff3fc3ff8cfffffffffffff000f3fffc080ffff000000000ffffffffc0000000000000000fff0c0003f7f0000000336600ff003ffc335000000383300c800ff3fc3f308
  | 0, 2 => 0xfffffffcc99ff00ffc003ccaffc00039800000ffffc000335afffffffc000000000000000000000fffffffff000000003fffffff000000000ffffc00000000000000336600ff0033283350fc00fffc000000000000000000000fc03fff00ff003ffc3ff0
  | 0, 3 => 0x3f00003f7ef3fff0ffff3f7fffff03fc000ff00ffc003c00ffc00000000000ffffc0000000fc00fffc00000ffffc0000000ffff0000000000000000000000000000000000ffffffffffff0000000336600cc003fe833500000000000000fff0c0003fff
  | 0, 4 => 0xe3e3f80fc00ff00003f8c0000000000000ffff3fffc000fc00fffc0000000ff00003f8c0000fc03fff00ff003ffc00000000fc0000000ff003ffc3ff003ff0003fffff00003fffc0000000fffffffffffffffffffffe38c039b366caccccb32ab35a
  | 0, 5 => 0x3f00003c78f3f0fffff3fc6f0000fffffffff00003fffffff03f00003f7ef3fff0ffff3fff03f00003f7ef3000000000000fc00ffff36600fffffffc3fff0000000000000ff0000003350fffffffc00000ffffffffffff0000fc03fff00ff0000003ff0
  | 0, 6 => 0xfc00fffc00000ffffc000335a000003fc000ffff003ffc000fffff000000000ff003ffc0000ffffffff366ca00000000000000001fe007ffcffff003fc07c0000fffffffff00ff3fc3ffff03ff0003ffffff0f0fffffc6fe000039800000fcffc0003f7f
  | 0, 7 => 0x3f7e00ff003ffc3f70fc00fffc00000ff0000003ff00000e3e3fe6fc00ff3fc3ff8cffff039b366cafffff32ab35a0000e003fe600ff003ffc3fd0ffff039b366cafffffffff35a000000000000000ff000000000000fc03fff0000003fc03f80
  | 0, 8 => 0xffff00000000000ff3fc3c0000000e3e3f80fc000000000000fc00fffc0000000003fffc0000000ffe3ffffc00000000000003f00003c78f3fffffffffffffc00fffc00000ff000000335003f00003f7ef3fff0ff3b3f7f03f00003c78f3fff0ffff3c6f
  | 0, 9 => 0xfffffffffffffff003ffc3ff00000fc03fff0000000000000003f00003c78f3fff0fc333f7fe000039800000ffffc0003fffffffe3e3f80fcffffffffff8c0000e383f80c800ff3fc3ff880000e3e3f80fc00003fc03f80ffffe3e3f80fcff00c03c3f8c
  | 0, 10 => 0xfffffffffffffffffc000ffffe01ff80030000ffc03f83ffff000000000ff00c03c0000fc00fffc00000ff000000000000000003fff00ff003ffc3350ff8c039b366cafffff32ab35affff03fc000ffff003ffc3ff000001c1c07f0300ff3fc3c073
  | 0, 11 => 0xffff039b366ca000000000000e38c039b366caccffbfebf35a03f00003f7ef3f0f0fc333c6fffff039b366caccccb32ab35a00000383366c8ffff3ffff3580000e003f800000003fc03f80fc00fffff80fcffffffc3ffff0000e3e00000000ff00003f8c
  | 0, 12 => 0xe000039800000fffcc0003f7fffff001806602ff00c03c00520000e3e00000000ff3fc3ff8c0000e3e3f80fc00ff3fc3c00003f00003f78f3f0f0fff33f6f03fffffc0000000003fffffffffff039b366caff00c03c335a03f00003ffff3fcf0ffff3f7f
  | 0, 13 => 0xe3fc039bf7efb000000000000fc00fffc0000000ff000000000000fc64c993500ff3fc3cca5fffffffffffff00ff3fc3ff8c03f00003f7ef3fcf0ff3b3f7ffc0ffffc0810c000f0000c0800000fc0000000ff0000003ff0000000033660000003fc03300
  | 0, 14 => 0xfc03fff0000ff3fc3c00003f00003c78f3f0fffff3fc6fffff039b366caffffc000335a0000039b366ca00ff3fc3f35a03ffe3e007f0300ff003c3f8cfc000003fffffffffc00000000000e3e3f80fc00003fc033000000000336600ff003ffc3ff0
  | 0, 15 => 0xfffffc7ccff37ff00c03c0cf700000003fffffffffffffffff0000fc03fff0000ffc003c00ffffffffffffffffffc0003fff03ff0003fffffffffffffffffffff1c1c07f0300ff3fc3ff8cffff00000000000ff00000000fffffffffffffffffffffc000
  | 1, 0 => 0xe3e3300c800ff3fc3ff8cfc0003fffff0000fffffc000f0000ffe7f99fd00ff3fc3ffadffff000000000ff00000000000000e3e3fe6fcffff3fffffdc000000033000000003fc0330003ff0003fffff00003fffffff03fffffffffff00003fffffff
  | 1, 1 => 0xffe3ffffc00ff3fc3ff8cffff000000000000000003fff0000000336600ff00000033500000e003f800000ff3fc3ff800000e3e3f80fcff00c03c00730000e3e3f80fc00ff3fc3f308e000039800000fcfcc0003f7f00000383366c800ff3fc3f308
  | 1, 2 => 0x3ff0003fffffffffc0003ffffffffffffffffff003ffc33500000000336600000000000000fffffffffffffff00c03c3ffffffffc03fff0000ffc003fff003fffc00000ffff000003fff00000000336600cc003fe83350fc001c1ff80fcff00ffc3c073
  | 1, 3 => 0xfc00c9900000000000ca00000000336600cc00332833500000ffe3ffffcffff3ffffffc0000e00000000000000003f80fffffffc000ffffffc003fffffc0003fc0000000ffc000000ffc00fffc00000ffffc0003ffffffffffffffffff00c03c3fff
  | 1, 4 => 0x3f00003ffff3f0f0ffff3c6fffff000000000ffffffffc000e38c039b366caccffb32ab35affff03ff366fffffffffff35fe3ff039bfffffccccbffff35affff1c1ffffffff00c03c0073e000039800000ffffc0003fffe38c039b366ca000000000000
  | 1, 5 => 0x3f00003c78f3f0f0fc333fff0000fc03fff00ffff3ffffff00000fc64c9935000000000ca5fffffc03fff00fffffffffff003f00003c78f3fffffffffc6f0000e3e3f800000ff3fc3ff8ce38c039b366caffccbffeb35aff8c039b366caffffffebf35a
  | 1, 6 => 0xfffffffffffff000000000000e38c039b366caffffffffffff03ff0003fffff0000000000000000e3e3ffffc00ff3fffff8c0000fc64c9935ffffffffffffffff1c1c07f03ffffffffffffffffe003f8000ffffffffff800000fc0000000ff0000003ff0
  | 1, 7 => 0xffff1c1c07f03ff00c03c0000e38c039bfffcaccccbffeb35a0000fffffffff000000000000ffffe3fff80ff00ffffc3ff8f000003e0000fc00ff0003c00cffff000000000ffffffffffff0000000000000ffffc0003fffffff03fc000ffffffffffc00f
  | 1, 8 => 0x3fff00cc003ffc33500000e3e3f80fc00ff3fc3ff8cfc00fffffff00fffffffc3ffffffffffffffffffffc0000000ffffe3e000000ffffffffff8ce38c039b366caccffbfebf35a03ff0003fffffffffffffffffffff03fc000ff00ffffffc00f
  | 1, 9 => 0xffff000000000fffffffc00000000000000000f0ffc0003c6f03f00003c78f300000000000003fffc67fffff00003fffcca5ffff03ff366ffccccb32ab35afffffffff80fc000000000000ffff039b366caffccbffeb35affff03fffffff00ffffffc00f
  | 1, 10 => 0xfffffffffffff0000c0003ffffc00fffff80fc00ff3fc3ff8c03ffe3e3fffff00ff3fffff8c00000003f80fc00003fc3c000ff8c039b366ca000000000000ffff03ff366ffccfff32bf35ffc00fffff80fc000000000000fffffffffffff00ff00003f8c
  | 1, 11 => 0xfffffffffffffff0000003ff0e38c039b366caccccbfeab35a0000e003f8000ff003ffc3f800000e3e3f80fcffffffffffff000000000000000ff3fc3ff8ce38c039b366caccffbfebffdee38c039b366cafffffffff35ae3ff039bffffffcfcffffff7f
  | 1, 12 => 0xffc003c00f0000e3e3f80fc00003fc00000ffff03fffffff00ffc003c00f1c73fc64c9935330040140ca5ffff1c1c07f03ff00c0000073fc0ffffc3870c0f00000c0390fc00fffc00000ffff00003ffc0000e3e0000fc00ff0003ff8c
  | 1, 13 => 0xfffffffffffff00ff3fc3c000fc00fffff80fcffffc0003fffffff039b366caccfff32bf35a000000000000000ff00000000ff8c03ff366caccfff32ab35fffffffff366cafffffffffffffc00fffc00000ffffc0003fff03f00003c78f3fffffc333fff
  | 1, 14 => 0xfc03fffffff003ffc3ff0e3fc039bf7efbfcfffffbff7fffff039b366ca00ff3fc3f308ffff1c1c00000ff00c03c0073e38c039b366caccccb32ab35ae000039800000ccff8000335a03f00003c78f3f0f0fffffc6f03f00003c78f3f0fffff3ffef
  | 1, 15 => 0xffff03fc000ffffffc03fc07ffc00000000000fffffffc0000e38c039b366caccfff32bf35f03f00003c78f3f0f0fc333c6fffff00000000000003fc000000000e0000000000ff3fc3ff80e3ff039bfffff0000000000000000fffffffff000000003fff
  | 2, 0 => 0xffff03ff366ffffffffffffff03ff0003c7ff3f0f0fc3f3c6fff8c039b366cafffffffeb35afc00fffffffffffffc0003fff0000fffc00000000000003fffffffe3e3f80fc0000000000000000e003f800000ff3fc3c00003f00003c78f3fff0ffff3fff
  | 2, 1 => 0x3f80fc00ff3fc3c0000000fc64c993533334cd54ca5ffffe3fbfe6feffffffffffdefffffffffffff00ffc003ffffffff0003fffffffffffffc00003ff00000000000003fffc0000000fc03fff00000000000000ffff03ff366ff000000000000
  | 2, 2 => 0xfc03f8000ff003ffc3ff0ffffff9bfffcafffffffffffaffff039b366caffffffffffffffff039b366caccffbfebf35afc00039800000cccc8000335a03ff0003ffffff0f0fc333c6ffc00000000000ffffffffc000e38c039b366caffccbffebffa
  | 2, 3 => 0x3f00003ff8fff0f0fff3fc6ffffffffc00000ffffffffc000e3ff039b37fcbccccb33eb35afc00039b36600fffffffc335affff03fffffffccfffffff35f03ff0003c78f3f0f0fffffc6f0000fc03fff0000003fc00000fc00fffc00000ffffc0003f8c
  | 2, 4 => 0xe3e00000000ff00003f8c0000000000000000000000000ffffffffffffffffffffff35affff001c00003ff00c03c0073ffff001c00003ffffffffc003e38c039b366cafffff32abfff000003e0000fc00ff3fc3c00c000000000000000003fc00000
  | 2, 5 => 0x3fff0000003ffc0000e3fc039bf7efbffffffffffff0000e3e3f80fc00ff3fc03f8cffff039b366caffccf33eb35afffffffffffff00003fc03f80e38c039b366caccccb32ab35a0000000336600ff003ffc3ff0ffff1ffc07fffffffc03fc07f
  | 2, 6 => 0x3f00003c78f3f0f0fc333c6ffc000398000000000000000000000000000000000000003fff000000000000000003fc000000000ffe3ffffc000000003ffcfc00fffc00000ffffc0003ff003f00003c78f3f0fffc33fc6f03fffc03fffffff003ffffff0
  | 2, 7 => 0xfc03fff00000000003ff00000fc03ffffcff003ffffff0e3ff039b366ffccccb32bf35affffe3e3f80fcffffffffc000ffff1c1c07f03ff00003c007003ff0003fffff00003ffc0000e38c039b366caccccbffff35a03ff0003c78fff0f0fc33fc6f
  | 2, 8 => 0xe3fff80ff00ff3fc3ff8ffc0ffffc3870c000f0000c390e38c039b366caffffbffff35afffffc0000000fffffffffff0ffff03fc000ff00ffc003ffff000000000000000ff3fc3ff8c0000fffffffff00ff3fc3ff8c03ff000007f030000003c0000
  | 2, 9 => 0xffff039bffffffffffffff35a0000000336600ff00332833500000e3e3f80fc00ff3fc3ff80fffffffffffffff003ffc000003f00003c78f3f0f0fff33c6fffff039b366caff003ffc33500000fc03fff00000000003f80e38c039b366ca000000000000
  | 2, 10 => 0xfffffffc00000ffffc0003fff0000fffffffffff00c03c3fff0000fc03fff00ff00000000000000fc67fff35ff003ffc3ff5fc00fffc00000ffffffffffff0000000000000ffffc0003ffffc00fffc00000fffffffc3ffffc00fffc00000000000003f80
  | 2, 11 => 0xfffff80fc00ff3fc3fffffffffc1ffff03ff00c03c0073fc00fffc00000ffffc03c3ffffc00fffc00000ffffc003ffff03f00003c78f3f0fffc333c6fffff039f366cbccccf32ab35b0000e3e3f80fc00ffffc3ff8fffff03fc000ffffffffffffff
  | 2, 12 => 0xfc00fffc00000ffffffc3ffffffff1c1c07f03ff00c03c3fff0000e3e3fffff00ff3fc3ff8cfc00fffc00000ffffc0003fff0000000000000ff003ffc000000001c1c07f03000000000073e3fc039bf7efbfffcffffbf7fffff1c0007f00ff00c03c0070
  | 2, 13 => 0xfc0003fc00000ccffc000335f0000fffffffff000000003ff003f00003c78f3000000000000e3ff039bfffffccccb32ab35affff1c1c07f03ff00ffffc073ffff1c1c07f03ffffc03fc07f0000fc03fff00ff003ffc3ff00000fc0007f00ff00003c3ff0
  | 2, 14 => 0xfc64c9935000000000000fc00fffffff00ff003ffc3ff0fffffffc07f03ffffc03c3ffffc001c1c00000ff00c0000073e38c039bfe6feccccbfebf35affff1c1ffffffff00ffffc073ffff000000000ffffffc3c0000000fffffffff000000003f8c
  | 2, 15 => 0xfffffffffffff000000003fff03ff0003fffff00003fc3c000fffffc03fff00000000000000e3ff039b366caccccbffff35afc00039b300c8ffffffc3f35a0000fc0000000ff003ffc0000e38c03fb366feccffb32bf35e0000ffe3ffffc00ff3fc3fffc
  | 3, 0 => 0xfffffffffffff00ffc003c00fffff03fc000ff0000000000000000e3e3f80fcffff3fffff8c0000ffe3f80fc00ff3fc3ff8c0000fc6400000000000000ca5ffff0398000ca00ffc003c00a000003e0000fc00ff3fc3ff8c03ff0000000ff00000003c000
  | 3, 1 => 0xff003ffc3ff00000fc03fff00ff003ffffff0e000039800000ffcc8000335a03f00003c78f3fffffffffc6fffff000000000ffffffffc00f0000fc03fff00ff003fc03ff0fc00ffffffffc00000000000003f00003c78f3fff0fc3f3c7f
  | 3, 2 => 0xfffffc03fff00ffffffffc000ffff001c000030000c0000003ffffe3e3f80fc00ff3fc3ff8c0000fc03fff00ff003ffc3fff0000e3e00000000ff3fc3c0000000000000000000000000000fc00fffffff000000000000000000fc03fff00ffffffffffff
  | 3, 3 => 0x1c73fc64c9935003340014ca5ffff1c1c07f03ffffffffc073ffff000000000ffff3fffc000e38c039bfffffccccb32ab35aff8c039b366caccccb32ab35a03f00003c78f3fff0fc333c6f0073fc64c993500000cd54ca50000e003f800000003fc03f80
  | 3, 4 => 0xe3ff039bfffffffffffffffff03f00003ffffff0f0fc333c6f0000e3e3f80fc00ff3fc3ff8cffff000000000ffffffffc073fffffc1ffff03ff00fffc3ff300001c0007f00ff00003c00700000e3e3f80fc00ff3fc3ffff0000fc03fff00ff00fffc3ff3
  | 3, 5 => 0xfffffc03fff00ff003ffc3ff00000fc03fff00ff003ffc3ff0ffff03fc0000000ffc003c00f0000000000000ff00c03c0073fc00fffffff00ffffc0003ffffffffffffff00000000000000e38c039b366caffccb32ab35affff03fc000ff00ffc000000f
  | 3, 6 => 0xffe3ffffcff003ffc3ff0ffff1ffc07fffff00c03c007f03ff0003fffff00ffffffc00f0000e3e3f80fc000000003f8c0000000000000fff0c0003c6f0000e3e3f80fc00ff00000000e38c039b366caccccb32abfff0000e3e3f80fc00ff3fffff8c
  | 3, 7 => 0xffff00000000000ffc003c00003ff0003fffff00003fffc000ffff03fc000ff00ffc003c0000000e3e3f80fc000000003f8003ff0003fffffff00ffffc073000000000000000003fffc000e38c039b366caffccf33eb37b000003fc000ff00000000000f
  | 3, 8 => 0xe38c03ff366ffccccb32ab35ffffffffffffffff00c03c0073ffff1c1c07f030000000000000000fffffffffff003ffc3fff0000fffffffff00ffc003ffff0000000000000ffffffffffff0000fc0336600ff003ffc3ff00000fc03fff00ff003ffc3f80
  | 3, 9 => 0xfc0000000000000000000fc00fffff8000ffffffc03fffffff03fc000ff00ff0003c00cfffffffffffff00003fffc00003ff0003fffff0000000000000000000000000ffffffffc00000000003fffff0000000000000000fc03fff00ff003ffc3350
  | 3, 10 => 0xfffffffffffffffffffffff8cffffffffffffffffffffffff00000000000000ff00000000000000ffe3f80fcffff3fc3fffc0000e3e3f800000ff3fc03f8c0000e003f8000000000000000ffffffe3ffffcfffffffffffcfc00fc0000000ffffc0003ff0
  | 3, 11 => 0xfffffffffffffffffffc3fffffc00fc03fff00fffffffc3ff0fc00000000000000000000000fc00ffffffffcfffffffffffffffffffffff00fffffffffffffc00000000000ffffffc3c0000000ffe000000ffff00003ffc0000fc03f8000ff003fc03ff0
  | 3, 12 => 0xffffffffffffffffffffc3ffffffffffff80fcffffffffffff0000e3e0000000000000000000000ffe3fff00ffff3ffc3ffcfc00e3e3f80fcffffffc3ff8cfc00e3e000000ffffc0003f8cfffffffffffffffff3ffffffcfffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa7f8edbfffef3fdf5fffb3ffffe40fffd52a53ffffd5403fff912ab513bf700ff553ffc37d027f048afc78f3f0f0fc333c6f912a9002ad500ff553ffc1580a640edbd52a53fdf5d5403fff48958242a80ac55ff3fc3d580fffffffffffffaaaaeabfea7f
  | 0, 1 => 0xb76a1c1c07f03aa00c03c0073d9bf9242ad5acffff3fffd5804895e3e3f80fc55ff3fc3ff8c49bf0242ad5ac000a2abfc000ffff9242ad5acffffffffd580b640fdbd52a53fff5d5403fff912ab513bf700ff553ffc37d04895a3c3b80ec55ff3fc3f788
  | 0, 2 => 0x6ed54aec408ff00aac003c82ffe40b7d912242ffffd54037dafffffffffffffaaaaeabfea7f00006dbd52a53000000002a7fffff9242ad5acffffffffd580912ab513bf700ff553ffc37d0fe40fffd52a53aaaac0002a7f912afd13fff00ff553ffc3ff0
  | 0, 3 => 0xb7fafdbfffff3fff5ffff3fff6ed502ec000ff00aac003c00ffe40924000000ffffd5401580fe40fffd52a53ffffd5403fffffff9242ad5acaaaaeabfc0000000000000000555515401580912ab513bf700ff553ffc37d0a6406dbd52a53fdf5d5403fff
  | 0, 4 => 0x4895e3e3f80fc55ff3fc3ff8cd9bf9242ad5acffff3fffd580fe40fffd52a53ffffd5403fff912afd13fff00ff553ffc3ff0912afd13fff00ff553ffc3ff001bf0002ad5ac00002abfc00000006dbd52a53555515403fffe38c279b366caccccb32ab35a
  | 0, 5 => 0x6ff5caefef8fff5fffff3fdef00006dbd52a53000000002a7fa7f86dbff7ef3fdf5ff7b3fffb7fafdbfffff3aaa0eabf2a7fff6afffffff53fffffffc3fff9000b51112200ff55154037d0fffffffffffffffffffffffff912afd13fff00ff553ffc3ff0
  | 0, 6 => 0xfe40fffd52a53ffffd5403fff912a90aead553ff553ffc158fffff9242ad5acffffffffd580fffffffffffffaaaaeabfea7fd9bf1ef007ffcaaaa003fc07c4895effffaaff55ff3fc3ffff27ff48afefdfff0f0febffc6fee40effd52a53fdffd5403fff
  | 0, 7 => 0x912afd13fff00ff553ffc3ff0fe40fffd52a53ffffd5403fffd9bff7f3ff7fcffff3fffffdcffffb7dbbf7eefffffffff7da912af513ff700ff553ffc3fd0ffffb7dbbf7eefffffffff7da48958242a80ac55ff3fc3d580912afd13fff00ff553ffc3ff0
  | 0, 8 => 0xffff9242ad5acffffffffd5804895e3e3f80fc00aa2a83ea0cfe40fffd52a53aaaac0002a7fd9bffff3ffffcaaaa2abfea7c27f048afc78f3f5f5fd733deffe40fffd52a53ffffd5403fffb7f8fdbff7ef3fff5ff7b3fffb7fad8afefdf3fff5ffff3def
  | 0, 9 => 0xfffffffffffffffffffffffff912afd13fff00aa002abc2a70b7f0fdbfd7af3fff5fd733fffe6406fbd52a53fdfdd5403ffffffff3e3fd5fcffffffffff8c4895e3c3f80ec55ff3fc3ff884895e3e3f80fc55ff3fc3ff8cb76a71a155550aa00c03c2a0c
  | 0, 10 => 0x6dbd52a53555515403fff2640e10ff80035555ffc03f83b76a100005500aa00c03c0000fe40fffd52a53ffffd5403fff912ab513bf700ff553ffc37d0ffccb7db366cafffff76ab7da6ed502ec000ff55ffd543d58f48958e5eaaaaf55ff3fc3d5f3
  | 0, 11 => 0xffffb7dbbf7eeaaaaeabfe25afbbfb7dbbf7eeffffbffff7dab7fafdbfffff3faf0febf3e7fffffb7dbbf7eeeeeefbbff35ad9bfb7d3bf7ecffff3ffff7d80000e103f800055553fc03f80fed5fffffaaffffffffc3ffff4800e3e15005055ff15403f8c
  | 0, 12 => 0xf640ffbd52a53fffdd5403fffb76a141807702aa00c03c00524895e3e3f80fc55ff3fc3ff8c4895e3e3f80fc55ff3fc3ff8c27f0e9afff8f3f5f5fff33fef01bf6dbffffff00002abfea7fb76a359917742aa00c03c225aa7fa6dbfffff3fcf4ffbf3f7f
  | 0, 13 => 0xe7fc6fbff7efba8a8ea3baa7ffe40fffd52a53ffffd5403fff4895ca66e88bd55ff3fc3dda5fffffffffffffffffffffffffb7fafdbfffff3fef4ffbf3f7f480502400000c000a0000c0009000fd1152a00ff5515403ff0912ab513bf700ff553ffc37d0
  | 0, 14 => 0xd9bfff53fffacffff3ffffff0ffffdaefefdfffffffffffdefffffb7dbbf7eefffffffff7da4895a7dbba2ee55ff3fc3f7da492ae3e15555055ff157c3f8cfe40924000000ffffd54015804895e3e3f80fc55ff3fc3ff8c912ab513bf700ff553ffc37d0
  | 0, 15 => 0xb76a5c3c47f13aa00c03c08770000000000000555515401580912afd13fff00aa002abc2a70fffffffffffffffffffffffff01bf0002ad5ac55553fffd580b76a1c1c07f03ff55d57c15f3ffff9242ad5acffffffffd580fffffffffffffffffffffffff
  | 1, 0 => 0x4895e3e3f80fc55ff3fc3ff8c6f6a02eead55300aaeabc000f4895ebe7f88fd55ff3fc3ffadffff9242ad5acffffffffd580d9bff7f3ff7fcffff3fffffdc0000a103b800055553fc0378001bf0002ad5ac00002abfc00001bf6dbffffff00002abfea7f
  | 1, 1 => 0xd9bffff3ffffcffff3ffffffcffff9242ad5acaaaaeabfc000912ab513bf700ff553ffc37d04895e343f80ac55ff3fc3ff804895e3e3f80fc00aa2a83ea0c4895e3e3f80fc55ff3fc3ff8ce6406fbd52a53fcfcd5003f7fd9bfb7d3bf7ecffff3ffff7d8
  | 1, 2 => 0x1bf0002ad5ac55553fffd580fffffffffffffffffffffffff912ab513bf700aa002abc2250b76a7dbd57f53aa00c03c2a7f6ed56f5152aac00aac003ea709095fd1152aacff551543fff08108a513be600dd553fe837d0b6d51c1eaaaafaa00ea83c073
  | 1, 3 => 0x480040800000000000820912ab513bf700ee443bbc3350d9bffff3ffffcffff3ffffffc0000e10150000555515403f80fed5fffd52affffffd543ffff6e4002ec0005300aac000000ffed5fffffaaffffffffc3ffff26406dbd52a530000c0002a7f
  | 1, 4 => 0x27fa48afefdf3f0f0febf3c6fffff9242ad5acffffffffd580eb8ca7db366caddffb76ab7daffffb7ffbf7fffffffffff7dfe3bf279bbf7eeccccbbbff35ab76a1c1c07f03aa00c03c0073e200279912242dddd954037daeb9da7dbbe6ee88aaaaabe25a
  | 1, 5 => 0x27f048afc78f3f0f0fc333c6fd9bfff53fffacffff3ffffff00000482440811000000000825ffffff53fffacfffffffffff027f048afc78f3f5f5fd733def4895e3e3f80fc55ff3fc3ff8cf3aeb79bbf7caffddbffeb7daffddb7dbbe6eeffffffebf7da
  | 1, 6 => 0xfffffffffffffaaaaeabfea7fe38c279b366caddddb76ab7da27ff48afefdffa0a0eabfe86f49bfe3e3fd5fc55ff3fffff8c0000482440811555515401da5b76a1c1c07f03ff55d57c15f3fffff343fd5acffffffffff80912afd13fff00ff553ffc3ff0
  | 1, 7 => 0xb76a1c1c07f03aa00c03c0073e3ae279bbf7caccccbbbeb35a00006dbd52a53000000002a7f6ed5e3eff80ff55ffffc3ff8f489502e0000fc00aa0003c00cffff9242ad5acffffffffd580264048ad42853f5f5d5403defffff92eead5ffffffffffd58f
  | 1, 8 => 0x812a2513bf700cc443bbc33504895e3e3f80fc55ff3fc3ff8cff6afffffff53fffffffc3fffffffffffffffffffffffffffffffff3e3fd5fcffffffffff8ceb9da7dbbe6eeddffbfebf7da27ff48afefdfff5f5fffffdef6ed502ec000ff00aac003c00f
  | 1, 9 => 0xffff9242ad5acffffffffd5806e40caed42853f5ffd5403def6ff5caefef8ffa0aaeab3e86f01bf4826eddbd00002abfc825efdd27ff366ffcceef32bf35ffffffffffffffaaaaeabfea7fffffb7dbbf7eefffffffff7da6fff02eead5ff00aaeabfc00f
  | 1, 10 => 0x26406dbd52a530000c0002a7ffed5fffffaaffffffffc3ffff49bfe3e3fd5fc55ff3fffff8c00950002a80ac00002a83c000ffccb7db366caaaaae22aa25aefdd27ff366ffcceef32bf35ffed5fffffaaffaaaaea83ea7ffffffffffffffffffffffffff
  | 1, 11 => 0xfffffffffffffffffffffffffe38ca79bbe6caddddbfeab7da912af103fd500ff553ffc3f804895e3e3f80fc55ff3fc3ff8c0000000000000555515401580e38c279b366caddddb76ab7dae38c279b366caddddb76ab7dae7ff6fbfffffffcfcffbfff7f
  | 1, 12 => 0x4895e3e3f80fc55ff3fc3ff8c6ed502ec000ff00aac003c00f1462582441911220040140825b76a1c1c07f03aa00c03c0073900a3510107000a00000c0210fe40fffd52a53ffffd5403fff4895e3e1500fc55ff1543ff8c
  | 1, 13 => 0xffffffffffffffffffffffffffed5fffffaaffffffffc3ffffefdd27db366eecceef32bf35a480082400000055ff15401580efcc27ff366dbcceef32ab35ffffffffffffffffffffffffffff6afffffff53fffffffc3fff27f048afc78f3f5f5fd733def
  | 1, 14 => 0x912afd13fff00ff553ffc3ff0effdefffffefffdfffffbffffffffb7dbbf7eefffffffff7dab76a1c1c07f03aa00c03c0073eb9da7dbbe6eecceebbabf35aea00a7d912242ddff954037da27f048afc78f3f0f0fc333c6f27f048afc78f3f5f5fd733def
  | 1, 15 => 0x6ed502ec000ff00aac003c00fff6a9242ad500fffffffc1580e38c279b366caccccb32ab35ab7fad8afefdf3faf0febf3c6fffff9242ad5acffffffffd5804895e343f80ac55ff3fc3ff80e3bf279bbf7ee8888aabfe25a00006dbd52a53000000002a7f
  | 2, 0 => 0xefdd27ff366ffddfff76bf7df27fa48afc7df3f0f0fc3f3c6fffeeb7dbbf7cafffffffeb7dafe40fffd52a53ffffd5403fff00006dbd52a53000000002a7ffffff3e3fd5fcaaaaeabfea0c4895e343f80ac55ff3fc3ff8027f048afc78f3f5f5fd733def
  | 2, 1 => 0x48958242a80ac55ff3fc3d5800000482440811111104400ca5fffff7fbff7feffffffffffde6ed56ffd52aff00aac003ea7fffff9242ad5acffffffffd58001bf0002ad5ac00002abfc000d9bfff53fffacaaaa2abfea70efdd27ff366ff88aae22be25f
  | 2, 2 => 0x912afd13fff00ff553ffc3ff0ffffffdbfffeefffffffffffaffffb7dbbf7eefffffffff7daffffb7dbbf7eefffffffff7dafe40b7d912242eeeed100335a27ff48afefdfff0f0febffc6fffff9242ad5acffffffffd580e38c279b366caddddb76ab7da
  | 2, 3 => 0x27f548afef8fff0f0feb3fc6ffffffffffffffffffffffffffe3ae279b377caccccb33eb35aff6ab7dbbf742fffffffc37daefff27ffbf7ffcceefbbff35f27ff48afefdfff0f0febffc6f912afd13fff00ff553ffc3ff0fe40fffd52a53ffffd5403fff
  | 2, 4 => 0x4895e3e3f80fc55ff3fc3ff8c912a9002ad500aa002abc0000fffffffffffffffffffffffff2640000c000030000c0000003ffff924ead5afffffffffd583e38c279b366caddddb76ab7da489582e2a80fc55ff3fc3d58c48958242a80ac55ff3fc3d580
  | 2, 5 => 0x12a0002ad50000002abc0000e7fc6fbff7efbfdfdff7bbfff4895e3e3f80fc55ff3fc3ff8cf7ee379b377caeeccf33eb35affffffffffffffffffffffffff3aeb79bbf7caeeccbbbeb35a8108251336600dd55376837d0ffff1efc07fffaaaac03fc07f
  | 2, 6 => 0x6ff5caefef8fff0fafeb3fc6ffe40b7d912242aaaac000225a000000000000000000000000000008002a800055553fc0158000006db152a50000000002a7cfe40fffd52a53ffffd5403fff27f048afc78f3f0f0fc333c6f91bffd13fffacff553ffffff0
  | 2, 7 => 0x6d1152a00000000002a7091bffd13fffacff553ffffff0e39d279b366eeccccb32bf35afffff3e3fd5fcffffffffff8cb76a1c1c07f03aa00c03c007301bf0002ad5ac00002abfc000e38c279b366caccccb32ab35a27f548afc78fff0f0fc33fc6f
  | 2, 8 => 0x4895e3eff80ff55ff3fc3ff8f480527501020c000a0000c210fbbfb7dbbf7eeffffbffff7daffffff53fffacfffffffffff06ed502ec000ff00aac003c00f48958242a80ac55ff3fc3d5804895effffaaff55ff3fc3ffff012a0000055000000003c0000
  | 2, 9 => 0xffffb7dbbf7eefffffffff7da9108b51336600ff55376837d04895e3e3f80fc55ff3fc3ff8cfffffffffffffffffffffffff27f0c8afef8f3f5f5fff33defffffb7dbbf7eefffffffff7da912afd13fff00ff553ffc3ff0f3aeb79bbf7caaa88aabea25a
  | 2, 10 => 0xfffffffffffffffffffffffff00006dbd52a53000000002a7f912afd13fff00ff553ffc3ff0912afd37fff11ff553ffc3ff5fe40fffd52a53ffffd5403fff0000000000000555515401580ff6afffffff53fffffffc3ffffe40fffd52a53ffffd5403fff
  | 2, 11 => 0x4895effffaaff55ff3fc3ffffb76afd1ffff03aa00eabc2a73fe40fffd52a53ffffd5403ffffe40fffd52a53ffffd5403fff6ff0caefc78f3f5fffd733defe7cc279f366cbccccf32ab35b4895e3e3f80fc55ff3fc3ff8c6ed502ec000ff55ffd543d58f
  | 2, 12 => 0xfed5fffffaaffffffffc3ffffb76a1c1c07f03aa00c03c00734895e3e3f80fc55ff3fc3ff8cfe40fffd52a53ffffd5403fffd9bf9242ad5acffff3fffd58000000c1c02a03000000000073f7feffbfffffbfffdffffbfffb76a1c1007f00aa00c03c0070
  | 2, 13 => 0xee4027fd12253cceed100335f00006dbd52a53000000002a7fb7fad8afefdf3aaa0eabf286fe3bf279bbf7eeccccbbbff35ab76a1c1c07f03aa00c03c0073b76a1c1c07f03aa00c03c0073d9bfff53fffacffff3ffffff0912afd1157f00ff55157c3ff0
  | 2, 14 => 0x482440811000000000825ff6afffffff53fffffffc3fffff6afffd57f53ffffd57c3fffb6401c1c02a03aa00c0000073e39d279bbe6eeccccbbabf35ab7ff1c1eaffafaa00eabfc073ffff9242ad5acffffffffd58000006dbd52a53000000002a7f
  | 2, 15 => 0xfffffffffffffaaaaeabfea7f01bf0002ad5ac00002abfc000ffffff53fffacaaaaeabfea70e3bf279bbf7eeccccbbbff35afed5b7dbba2eeffffffc3f7da912afd13fff00ff553ffc3ff0eb9d27fb366fecceeb32bf35e4895eff3faafc55ff3fc3fffc
  | 3, 0 => 0xfffffffffffffaaaaeabfea7f6ed502ec000ff00aac003c00fd9bff3e3fd5fcffff3fffff8cd895fff3faafcffff3fc3fffc00004824408110000000008256ed502c8000ee00aac003c00a489502e0000fc55ff1543d58c00950000000ac00000003c000
  | 3, 1 => 0x555515401580912afd13fff00ff553ffc3ff0f200b79912242ffdd954037daffffdaefefdfffffffffffdefffff9242ad5acffffffffd580912afd13fff00ff553ffc3ff0fffffffffffffaaaaeabfea7f27f048afc78f3f0f0fc333c6f
  | 3, 2 => 0xffffff53fffacfffffffffff02640000c000030000c0000003fffff3e3fd5fcffffffffff8c912afd13fff00ff553ffc3ff04895e3e3f80fc55ff3fc3ff8c48958242a80ac00aa2a83c000ff6afffffff53aaaaeabc2a7f912afd13fff00ff553ffc3ff0
  | 3, 3 => 0xc51486440835002240014825ffff9e5eaffafffffffffd5f3ffff9242ad5acffffffffd580e38c279b366caccccb32ab35affccb7db366caeeeef32ab35ab7f0d8afc78f3fff5fd733def00334824c99350000089548254895e343f80ac55ff3fc3ff80
  | 3, 4 => 0xe3bf279bbf7eeddddbffff7da27f048afc78f3f0f0fc333c6fd9bff3e3fd5fcffff3fffff8cffff9242ad5acffffffffd580b76afd1ffff03ff55fffc3ff3912a1c1007f00aa00003c00704895e3e3f80fc55ff3fc3ff8c912afd13fff00ff553ffc3ff0
  | 3, 5 => 0xffffff53fffacfffffffffff0912afd13fff00ff553ffc3ff06ed502ec000ff00aac003c00f0000000000000000000000000ff6afffffff53fffffffc3ffffffffffffffffaaaaeabfea7ff38cb79b366caffddb76ab7da6ed502ec000ff00aac003c00f
  | 3, 6 => 0xd9bffff3ffffcffff3ffffffcb76a1cbc07f53aa00c03c007f01bf0002ad5ac00002abfc000000061a150050000000002a0cb640d8ad42853fff5d5403def4895e3e3f80fc55ff3fc3ff8ce38c279b366caccccb32ab35a4895e3e3f80fc55ff3fc3ff8c
  | 3, 7 => 0x6ed50240000ac00aac003c00001bf0002ad5ac00002abfc0006ed502ec000ff00aac003c00f4895e3e3f80fc55ff3fc3ff8c01bf0002ad5ac00002abfc0000000000000000000000000000e38c279b366caccccb32ab35a000000ac0005300000000000f
  | 3, 8 => 0xe38c27bf366dbccccb32ab35ffffffffffffffaaaaeabfea7fb76a1c1c07f03aa00c03c0073912afdbffff53ff553ffc3fff00006dbd52a53000000002a7f0000000000000555515401580912afd13fff00ff553ffc3ff0912afd13fff00ff553ffc3ff0
  | 3, 9 => 0x9000fd1152a00aa0000002a70fe40fffffaa53ffffffc03fff6ed502ec000ff00aac003c00ffffffffffffffaaaaeabfea7f01bf0002ad5ac00002abfc00000000000000005555154015800000000000000000000000000912afd13fff00ff553ffc3ff0
  | 3, 10 => 0xffffffffffffffffffffffffffffffffffffffffffffffffff9000900000000ff5515401580d895fff3faafcffff3fc3fffc4800e3e3f805055ff3fc03f8c0000e103f800000002a802a00fffffff3ffffcfffffffffffcfe40ff5152a00ffffd5403ff0
  | 3, 11 => 0xfffffffffffffffffffffffffff6aff53fff00fffffffc3ff0fe40924000000aaaac0000000fffffffffffffffffffffffffffffffffffffffffffffffffffed59242a80acffffffc3d580d800fff152a50ffff15403ffc9000fd13faa00ff553fc03ff0
  | 3, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffff4800e3e15005000aa00002a0cd92afff3fff50ffff3ffc3ffcfed5f3e3f80fcffffffc3ff8cfe40f3e150050ffffd5403f8cffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 488 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 488 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 488 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 488 then wireAt i else 0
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
  | 4 => 1
  | 5 => 5
  | 6 => 161
  | 7 => 989
  | 8 => 587
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x21d0fb0a
  | 5, 0 => 0xc5f8aeeeaf1da668a5bb17d01583df51157f0d20
  | 6, 0 => 0x67eb9d29673e02e0644082ba630d8014623697af61caf2955f84670b5cf1ad3e5be667b05960bc745807612c56be312555d5a11a5569d5d355592ddf54767eba50365cdf4f1f152f4e3083404dce0c3b4b6db6e74a3ba7b548319608473dd5be46d9b8fa4665d3b7442f1a90420df0fc41f8eb4d41c4a7ca415d665b3cef72c7366fd6a235c52ac3318598e83122b2b5306fa59a300a0c6e296bc30b25b2dcc5232f8d6f21fe232b21b7d72220f4454b1e24ed001b96c3df1780bde315045d9712d444f10f16fb550d19269c0ceecbd40be045820ad19bb10a1ac72509d210e40931f16705e0120504bec3ef047c4d1004426fbe02f249fa01e21a6a0061137b
  | 6, 1 => 0xc6fd90e2c68e8360c4db1305c1502b43bf6d9d31bf699f15b9f8ae9fb9df612eb8f3c766b798594bb797c005b51b6280b4b3c42eb3ac3a92b2536edab15ce93fae853c4cad7bcb90ac8058cea9f3d39ba9e825bfa7e6884fa7dd2f69a4541660a2ec58f1a2d08aafa2221114a169a27da13dc0a39e3a1f7d9d588c439c683bcd9c17201c99c0bac4996dfc179939a03999259f9c95c8a7cb918796dd90c23d76906555778e7d84fc8de1ad4a8c98527388c4b2de87e8ffe28731688c85031fc38414107e82433254819c9b0c812efffb807067ec7ffb731f7f54d1e87df1358a7bea158a7b1fb356799b9cfb78e7e3fc76a5174873c3cb74722364c869efa3fe
  | 6, 2 => 0xfc8ff7dbf9496d32f8cf69ecf7d6ccbbf74b0d6af646d690f60bf54bf41cddedf3144b97f0f57b6eed8c38d9ec261583ebfa8e0ceb6a032ee8dffbfae6e12b12e60d6ff8e5c28fe9e38292ace34217c4e05251a3db13335ad81a15afd6ddd330d5fee074d44dcf11d3356cd7d1632190ce04959ccb928efecb78c11acad76e21c883443f
  | 7, 0 => 0xc5044100c451f2e0c33e2950bb16cc90ba10a2d0b4e86960b1545f70ae507220ae101ee0ac65b250a91bd830a7485a10a5779500a448bfe0a3ba75e0a35e04f0a27a3d70937625908ff05a508b4f0a3087b508f0878ad290877c8980845c539083dc17407c3f6b6076ca8b50706b2c406d8467d06be0edb06a874ac0693111506702c4b05f64e7405e56fe505d5d5b505936841055d923e04f27c6e04e05b26047e33be0469870f03b4ae7b03ac647f039d8bc8034829b80313334202fecccd02faa2e102f1115b02c0323a0285c8da0230888001dfd2d501d9bbc601b9075401a020d90173efe30169a9a5016680060151c79900fe0bba00ed565700e34541
  | 7, 1 => 0x205b4efb20525893204a2fe5202c095d1f5c86281e8c7a9c1e40eba91dcdaff31db97ebd1caf01861c9de1971c74ce941c355ec21c1b4f211b8667f21b6db82a1b1e071b1aa030a61a82b8fc1a6f1cbb19c335571970ba1c190d62d61885cd5418780cfb179f56e01779615f17294bbb17219a4d171b46a816d4325316672ff0166030cc163044fe1527cf5b14a2713213db80c4137d159a13675ed813525e141320e2ab130fd46b12f79db512cee1cc1267a1c212344f22122b4304120d0f3e11bef23910f01bba10e7060f10a1038e1090d493106e8c781050cf87103489f20ffd77280f944e600e02eb100daa57250d683f020d634f9d0cd582ae0c51f0e9
  | 7, 2 => 0x2dd1e7c02dc2b55f2d3c4e342d36a8552c76e7bc2c46766c2beec9102bdfc8002b92157d2b2ee6b12a6230c029ffda8d29d8b8d129c92c4f296ceded294ccd722931c029291d786d28fb3b4428e9e73f28e7344628727a44283e3326283e128928370b722829122c278b7ca527848d53277d11c12773b8db277030e427480c6d273ffb7f272ca48626cf67d3268b5817263606932604191425c8bcd825b09a14259602d125771f2b2559c8a324a7126b24982c6f245a8f77245979bf2430244a24226c1b241e76af23bd7fd62362218522a1d944228314d1225358f321f97daf21b89a8621b6d0cc21811b9d2141864720d9870720b16fa020ae5540208cfc25
  | 7, 3 => 0x3e0c274e3d53b7463d4c1ae43d42acdb3d3953f53cf23fa03cdde42c3c7613233c58ab683b8dcaae3ac8ab9f3a732c1d3a292a323a15bdcf3a1361173a12801f3975eaa03927368d3926d0fb390a1faa38c671e43878e26b37fc627937ed4d1737e6f41937e13b5d377e35a0377d25ba36e9b4de3652973f35d2ac5935cc9a9f3582d5673547af6834f5a8ff34c2984734b1ebf233cd87bd336bcf1033125080326242f332607e9c325fc72431fa49f931b11721312906ef30ea050630cc821c30be633530b1fb2c30b1484b30166e862f996bda2f96fda92f3605002f30353c2eecde952ebf4c122ea7b6542ea2529b2e30869a2e2d98992e08965c2df55b69
  | 7, 4 => 0x4f3b85ba4f30de944f29e0d14edfaee24edf82264ea8df604e6491014dd2f6ac4dac8f334d9eef3e4d9b1f0e4d849ff84d00fea84cdeec904cd089404bf172314bda97b44baa0a3c4af7ca634add0e754ad8304c4aa335514a8dc97d4a80849f4a77870c4a6df7934969bd20495da13b494dc8ea491384b747e2b92d47a7ff08471f10cd46ef871d467018b646250cd245f52fd445d8022045cebaee453a480944fc48b044376a1543c02be14357b9f743288c96425cbab842281bed412ec88440af391840777f62406c7ca2402224164019330d3f8ec7693f61959f3f341a963f0ca2f23f0028873ed3e4373ea2494b3e9d07743e9706b43e87621b3e7ea2cb
  | 7, 5 => 0x608f099e603d677f6039df88603392ad602730d05fd6473d5e7a48b85e77ec1a5e2af37d5e240f755e0501665dfd2e695ddd122b5dd98a345dbf7c615d6411ef5d557ca95d01ad505cd78c065c8581a55c6f06355c4483305c19f3645beaa7ec5bd7019d5bbae5095bb272975ae63bb05a82492a5a6a83db5a5679105a3f1ea559ea1b68598fc8a5597b1e44595a8fb55913de895821f3d65814b27557beda3057836091571ac8f057105f8756be6d8f56b3e7e056b3893556832d615584b28755662b08554d3e5654ff0d6654c5c3a15463fdb55422d80d5402e19b53f4d42853da855c529eb812527949cb512a4ed850ffbcde50216f3b4fe4f54c4f9b58fd
  | 7, 6 => 0x72fb49e7727c228272395a88722e46e5718fe5f4717cb6c070abd6ca708c04e07047e4446fe36aab6ea37a076e9649436e295eb96de78ef06d5cf94d6d25bd346cec92016ce793366cd6c8606c543ca86c35f3ef6c0ef7276bfb4b7e6b2975c86ac05b686aa272886a9dabb86a77f3216a73980169d17f0b69a3cd4069944ca768e1c6ae68c920746889e07368631a7e67f3848e67ed2e826770f194675cdf696714e3fa670e1cb866efff2b66c92d0466991e536602c52a65b1479c64a810566484a65264131d2e63e0daa363686534630a18df62d1bbfe62ccf2c462369c9161c4648d618ded46617c7006616d90ec612176f4610e0eaf6105ed1760a4d645
  | 7, 7 => 0x836a57f88303c5de8294d1fc8285c6918255a15a82125c3081c1eef58168d1ec815e4578814a9f478141899c80b868b780b06233801ee4e37fbbfeb07fa386e27f7b54437f34ac6f7f16c98d7f0d5c5f7f08f1957eeebb767ea358697e17f8337e0543c57dbea5f77d475ee27cf4007c7caee35a7c8e66227c8018a97c4de4f57c06d0a07bf23b3a7bad60697b3c6fc47b2246947b205a2c7a9af9cf7991e5e67978e7bc7923b56e78a16cad78975718788830f17806fab3776d562d7759e183774759987718926876981fb576963864768628ac7609b9cf7603029975fda0f175a999bc7567283f74dd1885744c28c0743ee0ce7415c86473a2ad45731551ac
  | 7, 8 => 0x927c3e88926ace639267466c9254013c91c827d0919a97cf91945fd991748ace9110daea90a7af9c908888d48f9cdb348f4736618f212ce38f1981a38f1371988f0d1f5a8eec82708ee547f88e5016ba8e2833808e1b7a948d4c72af8d32f1478d321c798d0fc2b58cd699228cafb00e8cadea3e8bcf54e98ba885288b88bec28b4205528b41456d8b05909f8afb01f28ac96ee18aa2b39f8a6c67b38a4cadd089e0e4fd89a81592898c180c89260e288911868688eb1ddf88b09445882df2678798f628872c744a8706894b868ac88b867a8758860a47fc85caad4c8550838c84e61be584b70d6c84b54a5f845e76be8422344c83bdb7d783aaf49b83a1def0
  | 7, 9 => 0xa3c6529da36c212ca3120dc9a30fcab5a2d4b0bba2d128c4a2754b28a1ff4b3ca14e09a6a10bcbd8a108de05a0c3b027a0ba5741a0b572eaa060c9f4a01408eba00a0aa49fe9ec669fd19a899fadbcd99f73db939ee8402f9ecfa8da9e522e459e103f359d8d93ed9d693aad9d66ebda9d56dcac9d487c209d1992669cb6c4159c5450049c1267809be130f59bbab80a9bab27c59b92527f9aff38ec9a9081629a3a2cdd9a383f6a99eba47299d39a8b999572f6998c1a0099890587996ee66c991a769d98f0df74985a6d16981c1dba979656a297462e2196908a209672941d96664b11958aec58950e31d494b4569094640375940b350f93da54a192addc80
  | 7, 10 => 0xb5582c3eb5179399b4acccbbb43b05b8b3a760c3b3532f07b2df2d80b2d9ceb5b2bc8906b2b73e45b2ab3aa7b21132e4b20a6775b1cdd83eb1a6cc0fb1a695b8b151df95b12d927fb11c225ab0b93c27b083ae49b0062f0cafc067caafa095e0af67e2a1aef18a41ae996afaae322b3fae1fa21eadf88a58adc0bf04adb20ffaad832c2ead3c9579ac3a708aac2a84c5ac132a3dac124d99abc4f88baba64ea0aba17a17aafffa6caafa63baaa66fef0aa5056b2aa1d5a1ca9de09e9a975b853a964a337a9430d46a93de178a920185fa8b2df49a89346d5a830697da7d3d57ba6d67604a637c91aa626a7f1a5577d20a5034202a4cde5cda48eb513a44f2b4a
  | 7, 11 => 0xc65511a7c6423dd7c639282cc5fc4864c5cbca26c5c6048cc57678aac56630fac53386e3c506b13dc3b495f9c3aba13ac33fdbf7c2b5efb8c207bf66c1d8c557c18604b2c1816788c158b9cac155e733c11c134cc0f7b388c059c81fc057779fc047c27ec03691f8bf9eb5febf74741ebf16cc31be898476be0edd4dbdf972cbbdab94d2bd816734bd67066dbd507684bd0f724abcdc24c8bc9c0c5fbc85fc39bc1030f8bb1884c3bb0ccadcba83340eb9d697aeb951b987b9113bbdb9042b79b8d73c9cb89a4bd5b88be143b846c6edb7f81430b7abe818b777c4cfb754e947b720f2d4b653c9a5b6223002b5cf45d4b57b861fb56e394bb56d9259b55bb435
  | 7, 12 => 0xd58069dad545c405d5221d85d4fca1f7d4f9c91cd4a2d4acd46a1c4fd42cda16d40fa247d40d082cd3cffe8dd3c8e790d3a5f1ecd3984e2ad31fd210d2f411f7d24b9753d2053240d202a09cd1b12bfdd168923cd11087f0d0e5cc5ed0dc7e4fd0a00e0cd09f043ed066fb3cd008803ecfcce651cfb0dcf9cf7c1695cf7262f4cebd5b67ce973472ce85770acdf784aecdd59e19cdb1a3c1cd888398cd3d5fe9cc669e25cc478247cbc0b069cb82671bcb6c6a60cb214f4fcb1e4658cae3e5e9ca3e3972c9bb3a42c9b8ff51c9b7449fc91b24fdc8d67235c86f33eac861f688c7dde41ec77d6521c73b98b8c6ebced0c6e1bd74c6db6c58c6ac3bd8c67ed741
  | 7, 13 => 0xe65905a8e6036a68e5eb0704e5a6d58ae592816be4f43369e4d7559fe4b3fc33e3d7eb34e3c85480e37f4679e36e83d1e30f56ece2a40986e293de15e2443485e2269ec9e18d4dece0f8803fe0c3e70de05786c3dfcc4edcdf5e8ecfde635fcdde1a2cf5de096a95ddf25f6fdd2a1c6bdd191330dd008157dcc77d80dc7605b3dc71d6f2dc3ecb7bdc1e7956dc185a64dbf17df2dbb49797db8b9fa6db8828b0db640746db126aabdae8fa02dad6840eda17b84ada053328d9bfbde0d98405e5d9434aa5d8c02ba6d8b3a6c1d8540ed5d7d4e6b9d7b762f6d7a57b10d79fc674d786c149d74b9fccd7244ef1d723b091d682427ad654ba97d5cab487d5998810
  | 7, 14 => 0xf76ec7a4f766e720f7610cd8f6cd4f05f6be1b59f67fd44af6767b64f6371d7cf627e1c5f5ef30d3f5a8419df54faaddf4f61812f4628877f43eadc1f41d8411f3e928d1f380d692f2ef5589f2c866d9f25e5fc3f1814993f0bb5d0ff0b3f493effe0a6fef7bc3b0ef78e883ef5f6388ef505835ee5ea42fee5c41c7ee23b6ebee0f2c2aeda63b9ded853575ed828e9eed7f06a7ed0991efec95637bec581153ec3446d8ec1a55b1ec0c0acfebbf6fd7eba62559eb5b6847eab87239ea993233ea7269cbea2c7e8ae9d2a346e9764113e95de944e9000c28e8bdf12de8b96856e835be74e7f9ecdfe7e1bd1ee7c77049e776c717e744fa7de6d02b6de6c04563
  | 7, 15 => 0xffdf9f6affa51c9eff3fcb85fec11671fde618fefd9364acfd8d0b63fd3cf676fcd3c5d1fc6ba056fbf8e9a3fbdb7062fba17b77fb48ea22fb44f4a7fb3647f0f9fde3c6f9ceb346f9c1622cf9b0facef960a7fbf8b10098f88a6de2f88171baf86e9ce7f84907b6f822de5cf7c4f1aef7aedcd5
  | 8, 0 => 0x13172ba712afea60127e08431212504612034bf411aa665d1134d98b113370611046f544100673930f5b4b4d0f3fa5900f3ad1d20f0eb80d0f011b9a0d82bce40d1f0d050ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b907baf0abeb7b10ab35a530a7b81a90a6e173a0a4627ff0a2c156509de22d10958a757092d7b59091c800908acfdab089092cb074f5184072f7f9a06f8520306eb5efe069910f8068a022605c70dc805133d1404d9263804c06354048b09aa03c5ab72030b9f2e02b2e7c002364b0c021425eb0207384501dbcf080151f42a012c9525011ae94c00e490f200e34df100ddf2a3006724390028e6e6
  | 8, 1 => 0x316d48f4316461b0315b8c382efde7d02efb36e42ee480802ecb0af82e8161812e5ad0f42d9c2f0a2c6412602c07c3d52b7606152b6276682b57d14a2adb030f2a709c152a03bd0c29cf964b29c14690298a64c929488055292cd5a028f77bf628d33cda2770017726e82b012629e4ba254a64ef252c39f925050bbd24adcced2406283b23d66c0123d4433c22cbe4a52272cfa321b1134021462e59210bef7d209f67772073dbac20413c611f6c42e51f598dcd1ebe6d631e7a9e281e4a28f41d12c60c1cf51ab41cb620801c4f9d401c21cf931bfa5e071aea0a4d1ab270b819056fde18d249fc182316f11795e89715d172871472a59a1398ef5013741cbf
  | 8, 2 => 0x4b8bd0864ad6c4c949f6a9c14982a83a48729a87484a46c94824f9f147aa8650479eb2bf4729fcca4719203d46a00c7e460f732745c4a49d44cc331244bce07c44a1f912446b0d1e4273a13c4210a9cf41f729fd416b83fa40fbaa51404f1c0b3f96d4a93f565a033f4c73e93ef803273eeef4383ed3e4373eb9d19d3db6d5af3d79f0be3d4653de3d421e443cecc7523cc69ad73bef7fd43b860e3b3a93fdb63a3de66b39b588833918c5e237db8c59378e462f37839df3375cae673740a3f83674907336650291357b370535758c3a351f28e73517af45346eef693415ef49340a2dc333fa8a6f331bd8e23271372f32624d2e321af5983209bee431cd2cc2
  | 8, 3 => 0x65cf86ba65c297b6650d018564fe0ced642c250c63e0daa36388f31c62e4a824623d59bb61cbcfb861c4ca0961ba2ea661aab76f611f4c9560e2837260de9ed760c7cc875faa0f485f42f66a5f0070025ec4e5225ec0a0d45e9179445e76f40d5d9313835d85382e5d2be6265d2251fb5c99a7b05c6f44e05c09abb45b75e7395b642e405a4f1bf45a3189ca59140b1a587c40115843cc145759a0dd5709eed656d70d6f56b3b5c655802c59551bf51d54faa4b6547a381d53af9a6d52d9dbb352c743405288adbf528778155214412e51e8ca485193eedc5146eedb4fb656414f67b15a4f47666b4f402cf04f3dc68f4f23b3f54d5b0f1f4d1f0d0a4beff093
  | 8, 4 => 0x800163fe7fd0a08c7fc58d287f3218677e66cd0b7e439ce07e1a41d17cd1c3137cc8d37b7c35fc257b34b1e67b0410d47a915ed17a72d5957a5260d57a4a86af7a11fe8b79eed83c79eac4a479925e6379478440789c2ad67824a817777bd8b37703944876f5200b769239d87680845375df2cbd75a3384475835276757993917433b9e7742490e174202eff73f2d574739aba4d731551ac7238ba20723112c2722f1a607014b70e6ff842d26fdeeb236efb5b9c6e6019a66def1a866ddf9bf86c6fb5386c53776b6c3fb0cc6c21c35c6bdfc9916aad1ab56a08f33d6990f250696c7d4d68ef120d687be4eb67c38335670c27f966a83bea668492776673a3f3
  | 8, 5 => 0x9f586b5d9ea809f79ddc40279d99e6009d5b9bb69d4346a79c2db8489bab54569abe4f199a64342499f3538199eba47299e605dd99d191d898a02c33988a940b9856c76d97c1956c971d1063971576b396bfd52d969dce7696598bf095a5e4029575775e948b2054943c37c09430861d936e5d7d92b76c1d92586433924c0e44916cbbed904481bd8f0d1f5a8d6196138d217f1f8cf9d90f8c11d1b58bf9ac1f8af104c38addefd28abc432d891d8b73887d9a7e87d44ae6878f7c00878bfb77869920c38679d8ee866762fa863e8dca84c7ef06848e733984515c6282bdd06b82912c53825ef9ea81a0fddb81825f16811449ba80f8674380bf2f2980761e00
  | 8, 6 => 0xbea0b357be46a967be3cff8dbe28080dbd919daabd0b56b6bcb08eaabbe65413bb314856ba193071b9b6b765b9a9397fb94a71c2b917cd8fb8d96746b89cf869b6b9fdb8b68da774b5f3d32ab55cf615b4e46663b4ca53c9b38388a0b3415c51b31d631cb2716118b21132e4b1969067afe6373aafb0dd90af29480eaec60e88ae42d19aade48d5aad512624ac905a35ac857047ac03c689aaab0016aa57ed2ba9dcb0daa8adeb37a8836763a87d0737a854886da81a4110a7b45779a7325707a729c84aa6c36e48a641cd3da637c91aa51d260fa4c972f6a4219285a3bc95ada2bcd0bba2816e63a1f93924a1b8c0b1a1b7ccb9a09966279f8dc5079f708320
  | 8, 7 => 0xdb22e5a3da3e4308d9ce1a0cd9997548d980a4dad96314cbd9572f2ed8a178c2d85ec19bd76b586dd74a8cf3d744e4e4d702bf77d6324223d56e1b5dd56a2110d5615f69d513ef94d4a1fb70d4555e61d4029aa7d3e62795d3dcceafd3c2bc15d395ba5ad3261dd9d2cc32a8d1866965d12c9509d08ef8b3cfeaf2a6cfe6bf07cf3c511ccf2bfc21cee4c0d7ce21b05acd8669b3cd75390ecd6a2309ccf611f9ccb1442ecc498e70cb9ed109cb0bf4d2caada87dca6f605dc92832a7c88e04d1c7d6cdfec7b2b977c712a95cc6961c3bc665ab70c5abd254c57678aac550af1cc520b378c401c7bcc28895cfc1c961a3c1a17268bf932072bed389eebeaa9bed
  | 8, 8 => 0xfa8ae9a3fa3b72c5fa0434e2f891dd94f7e6f7f4f6d70d67f6b1a46cf6318ff3f4ea3e47f4e5aef1f4d53b27f4a87c20f39a63bcf28e22a6f2806609f1714c2bf16dda4df1551f9cf110d2ecf0fd7c3cf0fa02bdf07ed1b1f062e301f02010b5efbf048eefa22a00ef83ac5cef463ff4ed560f72ed4cb68ced235708ec628b55ec4d3744ec49cb77ec02065ceb9a0147eb693e5bea35130de9ece1f0e9c11186e955a311e90c618ae8083267e7b46f4be7919837e6593239e646e807e5df0074e5b9d19ce4f1973be45009ede4491768e43e99c8e2b31bb3e2699555e11b01c6e052c65fe0197569dffc3c88df3041e7dd4e61d9dd2676c2dcae7700dba8f6f6
  | 8, 9 => 0xffdc5800ff4ee851ff42f187ff11ddb5fe02d276fdae81a5fd7c02acfcfd74c7fc481500fbd7cab9fb7f6cb6
  | 9, 0 => 0xfbb07c3ff98822deebbf6fd7ddcd7784d292fa8ecd087d4bcbc2a3a1c56e85b2be137c31b398956eb2f317faaa179779a31aba40a11191f49222e77090a7af9c85e9baae7b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4328eb013f2081f13dd5d1c1343d60ba2efa422725b09a1415d5932113753dcd06b831c8
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x410dc60508400
  | 5, 0 => 0x4805d250c8401001b8c42026020037181420c0000e0a1082180000dc62101301
  | 6, 0 => 0x218ca21a6020003988404c04000931080980801883250130100190c42026020001988404c04008430884980001886550130100228c622a6000043194434c0400e422a8a180801cc6041630000318c22026020047085320c040009328809808011c16494301003100720260200460d4354c040003310809808001e65101301001bac42026020035194404c0400c621a80980801146311530100000c0a104000047099150c00000021009100001146311530100218ca21a6000037181420c040086328869800001e62101301
  | 6, 1 => 0x3cc62026020007904420c0000c2310809808018805901301002306a1aa602004118c404c0400842080b180001146311530100238429086000043194434c040082302841800018815501301002108212860000720d9450c0400002108210000012621013010031086a026020073181058c040084308849800011c16494300002382c9286000061194404c04008e10a42180000d4460d530000218ca21a6000007988404c04008c1284a980801d42148430100228c622a6000037181410c04008c1a86a9808018841101301
  | 6, 2 => 0x2104ca086000000181420800000030284100000542605530100228c422a60200001084348000086328869800018c63501301002382c9286000032104450c040082328809808010c6510d300001288c12a602000598c404c0400c231080980800dc60504301001b8c0a106000062115404c04006e3028218000118350d5301000ba4a1906020047059250c04008c1a86a98080118350d5300003988aa286020000104420800008a3188a980000dc621013010032aca202602003518c404c040005318809808009461095301
  | 6, 3 => 0xcc62026020004988404c04006e30282180000004110c200002080d2106000031588404c04008c1a86a980000d462101301002086421060000460d4354c0000e63020b180001c84049530100228c622a6000007988404c0400e622a8a1800001e6210130100128c212a6020047059250c00008632886980801086510930100318c42026020062104404c040007310809808010403908300002382c92860200001884048040003310809808010c6510d301000008402c4000002994404c04008a3188a9808010462105300
  | 6, 4 => 0x308c42026020003994404c04006ab10809808011463115300001382a8a86020047059250c040082190841808000665101301003908082c602007218c404c04006a2306a980800004211520000024c620260200460d4354c00008a3188a980800000390820000398c082c60200001084248000086328869800000001908200002382c9286000042181410c0000c431a8098080188651013010003cc42026020065115404c04008420884980001c840416301002382c9286000043194434c0400c420880980801d562101301
  | 6, 5 => 0x118350d5300
  | 7, 0 => 0x42908402000000604880400000b24a10000000068c820100000031924020000098038804000000000000000003200620100000c0a10402000000000000000002024a90080000460952010000000000002000000e058800000022a8a100800003640a20100000c42024020000181420800000000c05100800000000000100000c421a4000000000000000000022a051008000036055201000002c82440000000194508040000318809008000041094200000006c12a4020000000000000000000c809008000015454201
  | 7, 1 => 0xc81c40200000d4354804000002405100000000480e20100000c0a0840200000c903880400002080b1000000000000001000000c8144020000000000004000021a861000000061095201000000921a400000000002840000001b02a900000000180e2010000000000000000010442080000001a86a9000000041016200000000701440200000d440480400003086a900800001649420000000c4202402000000000000000003088a900000001641220000000808144020000118018800000001c809008000042412200
  | 7, 2 => 0x3024400000018c4548000000024809008000062115200000008c1aa4000000115450800000019064900800000001610000000c42024020000109420800000000000000000000690420000000642284020000000000000000003207100000000380a200000004a01440000001814108000000188629000000041504201000006218a402000001a41080000001302a9000000041115200000000002c2020000012058800000018a80900800006510120100000c62024020000188404804000030886900000000180a200
  | 7, 3 => 0x4281c400000018841480000001b04a900800000000000000000c221a402000018c404804000001c0b100800004111420000000c421a40200000d435480000002020b10080000250c8201000004a12a402000000e048800000000c09100000000580a200000006ca28402000008501880000001b205100800000010810000000c0a084020000104404804000002c051000000001816201000000000000000001150588040000328809008000062101201000008c1aa4020000104038804000020809100800006510d201
  | 7, 4 => 0x4c824400000001202880400000000000000000018c920000000c222a400000011545080400003106a900000000000000100000c21aa402000018d404804000002480900800000190d20100000ca202402000018c40480400002084a9008000041108201000000d2024020000099018800000000000000000000000000000000c4202402000000642080000002302a9000000004816200000000301440200001180188040000000000000000003812200000008a21040200000d8154804000022a8a100800004540a200
  | 7, 5 => 0xc81440200000000000000000000000008000026055200000006218a40000000c903880000003088490080000310c52010000086a184000000006154804000021a0710080000324122010000000000002000010102880400003084a90080000320122010000086a18400000010435080400003120b10000000320c920100000030244020000006254800000001c8410000000000000000000000000000000018835480000002306a90000000250162000000082014402000000e02880400003086a9008000016412200
  | 7, 6 => 0xc421a40000000d901880400003020b1000000016412200000004a814402000005904880400003108a900000000640e200000002c8244000000000000004000019064900800000000a1000000000014200000018c45480400000aa0710080000000000010000009014400000001903880000002304290000000000000010000082a08402000009815480000001a86a900800000001210000000000000000000181420804000018a82100800000381220100000ca21a400000000e25480000002128410080000320c9200
  | 7, 7 => 0xc0a08400000000000000000002302a9008000041016201000000b01c4020000012058804000019084100000004609520000000c221240000000d50388000000000000008000016494201000002c824400000011825480000000000000000000460d5201000006a0144020000195038800000000000000000001545420000000822284020000019038800000031880900800003609520000000820144000000000420400000002c03100800000690420100000000000000000115058800000000c6a9000000041012201
  | 7, 8 => 0x2000010804880000001aa80900800000480a201000000c81440200000d901880000002302a9000000000000000000000d20840200000590488000000000000008000006908200000008221040200000060388000000000000000000061115201000008c00c4020000019450804000030282100000000010810000000c082c4020000101058804000022a8a1000000000000000000004282440000000c5028804000000007080800006041620100000c42024020000085210800000032a821000000060416201
  | 7, 9 => 0x6a02c4020000194434800000000000000800006110920100000c0a08402000000604880000003108a9008000063115200000008202c4000000181420800000002c05100800004100e2000000084a1040200000122548000000328869000000000000001000000022820000001182148040000192091000000016494200000006218a4020000194404804000018a82100000000000e100000000b12a402000010402880400000008208000000164122000000086a1840200000124348040000308809008000026504200
  | 7, 10 => 0xc4202402000008521080400001b02a9000000060416200000006c12a4000000006028800000030880900800004111420100000c221a40000000d815480000003106a9000000016412201000008a80c40200000d82548000000310869000000065109201000000d208400000010942080000001284a90000000314162010000007024400000018843480000000aa2a1008000000000000000004c0aa402000009425480000000aa82100000003640a200000002c824400000018c4548040000208071000000015412201
  | 7, 11 => 0xd208400000000e02880000003086a900000004101620100000c222a4020000184254800000000000000000000640a201000008aa284000000019038804000002c05100000004609520000000070144000000184354800000021a861008000016494201000000301c40200001814108040000000820808000015454200000008a81c4020000118154804000000000000000000581220100000000000020000181058800000000c80900800003140a2000000003014400000005904880000003106a90080000048d5200
  | 7, 12 => 0x8a21040000000c83248000000000000000000041504200000002c928400000001a41080400000000000080000350d520000000821aa402000018143080400000b209100800000480e200000004a00c400000010541080000002086a100000006210120100000821904000000194404804000000000000000000651420100000c082c40200000550288000000000000000000061095200000004c0aa402000018840480400001a86a900800000390120100000c082c40000000060488000000212841000000062101201
  | 7, 13 => 0x2a8a8402000018443480400002306a900000002605520000000c622a4020000000000000000018a0b100000000580a201000000302c400000018845480000002304a90080000410122000000086a18400000001601880000003108a900800000000000100000ca21a4020000195048804000000000000000002500e2000000082024400000019502880000000000000080000320c920000000c41aa40000001182148040000000000000000000000001000000000000200000c83248040000302861008000036412201
  | 7, 14 => 0x302440200001044208000000000000000000000000000000008a81c400000011504880400001b04a9000000041108200000008c00c40000001154508040000328809008000005855200000004290840200000c842080400001aa051008000016412200000000c81c40200001180188000000302821008000060508201000004a12a40000000d4028800000001c0b1000000026012200000000c81c4000000115018800000019005100000006550120100000c421a4020000188354800000002c071000000000012100
  | 7, 15 => 0x84a104000000181410800000020805100000000640e200000006a1aa4020000104038804000001c09100800000640a20100000ca21a4020000181410800000018862900000004110d2000000086a184020000012404804000019280900800006041620000000c42024020000000000004000000000000800004609520000000642024020000012028800000000c809008000062101201000008c01440000000d815480400003106a9008000041109200000000002c200000001202880000000b209100000000180e201
  | 7, 16 => 0xd82548040000128091000000000000000000006419240000000c8058800000000000000000000640e200000002c8244020000000000000000000c4a900800006310920100000c0a08400000018c454800000031086900800000000000000000c42024020000094254804000030884900000006311520000000000000000000059250800000021284100000000000e101000000c81c400000008532080400001302a90080000039012010000000000000000018425480000003028210000000310c5200
  | 7, 17 => 0x8201c400000000e02880400003086a900800000581220000000ca21a400000000005840000002304a900800006110d2010000086814400000000000000400002088a1000000000000001000000712a40200001843548000000034809008000000000000000000002c202000000000000000000b20910000000350062010000082228400000000000000400002120510000000058d5201000008c1aa4020000000410400000000000000800000180a201000000d20240200000d405880000001b02a9008000041101201
  | 7, 18 => 0x1c20000000d81548000000202051008000041101201000006c12a4000000194404804000000c091008000041504201000000000000000000190388040000000070800000045412200000006281c4020000019028804000030282100800006210120100000c421a400000018445480000002080b1000000045514201000004a12a400000018840480400003088a90000000631012010000082210400000005925080000002302a900000000481620000000c212a40200000d4038804000000c629008000046055200
  | 7, 19 => 0xc422a400000011821480000002120b100000000490120100000070144000000184354800000000c0b1008000061109201000006a1aa402000011821480000003108090080000410122010000007024402000000000000000002086490080000069042000000000000002000001902880400003280910000000410c8201000006a1aa4020000000000000000021a809008000060416200000006a1aa4000000104028804000000000000000000000000000000641924020000194214804000000c051000000000000001
  | 7, 20 => 0x82210400000000000000000000000000000000460d52010000080814402000000003840000000aa2a100000004600620100000c421a4020000019038804000020a821000000000000000000008c1aa402000009425480400000b2091008000060416201000002a8a840000000000000040000308869000000000000000000000b014400000001a410804000001c0b1008000000000001000008682c400000000000000000003108a9000000015501201000008201c4020000184254800000012864100800006510d201
  | 7, 21 => 0xc21aa402000000603880000001284a900000002645420000000000000000000104058804000000c0b1000000061101201000006a0244020000006038800000000000000800000000a100000000d2024020000188404804000002c8090080000350c820100000429084000000104048800000002405100800003240a201000002c92840200000c8028804000000c62900000000180a201000006c814402000008521080000001b02a9008000036095201000008221040200000122548040000190649000000065504201
  | 7, 22 => 0x210200000010541080400000aa07100000004110820000000000000000000098154800000000009080000004100a201000008c00c400000018c454804000003482100800006210120100000c0a084020000118154804000032a0710080000000000000000086a18400000000e05880000000000000000000314122010000084a104020000006154800000001c051000000061095201000008c10a400000010404880000000000000080000310c5201000006281c4000000188354800000010a82100000000380a201
  | 7, 23 => 0x200001814108000000188629000000015504201000006402c402000008502880000000000b0800000001816201000000002c2020000085210800000020809100800000580a201000008212a400000010445080400000b209100000004041620100000090144000000000000000000020864900000003605520100000000000020000184424804000030284100000000640e20000000641924020000000000000000000000000000004110d201000008c12a4020000104420800000032a051008000060508200
  | 7, 24 => 0x6c0244000000118018804000022a8a100000000000000000000000000020000181410800000031080900800000481620000000c082c40200000063548040000000000000000063115200000006ca08400000000e05880400003088a900800003500620000000c221a40000001182548000000000820800000032006200000000c81c402000005904880400001b04a900800004250820000000c221a400000001903880000002302a9008000000000001000000902c40200000d90488000000024051000000032416201
  | 7, 25 => 0xca28402000018105880400003020b10080000611092000000000000000000000043040000001b042900800003141220000000000000000000012028804000021a86100800000181220000000c4202402000009502880000002088a1000000000000000000008202c402000018143080400001aa07100800003240a20000000030244000000104420804000022a8a100000004550120100000821aa40000000d403880000003106a90080000154542010000086814402000018840480400000b24a100800003200e200
  | 7, 26 => 0x902c4000000000000000000000000000000001541220000000c0a1040000000d8254804000010a0b1000000061115200000000000000000000000000000000212841008000041108201000006a1aa400000001a4108040000128841000000003812200000000021020000000c431480400003188a9008000062115201000004c0aa40200000d435480000002302a900000002509520100000ca21a4000000012058800000000000000800000381220000000c682c40200000550288040000308809008000046085201
  | 7, 27 => 0x6c12a4000000118214800000000c869000000041114201000008682c402000011835480000003084a900800004609520100000c42024020000188434800000010a4210080000420162000000000000002000001602880400002306a9000000025095200000008480c400000018142080400001aa051000000000000000000004c0aa400000000000000000000000000080000000000000000000014200000018c45480400000aa2a100800004100e200000004c81c4000000059048804000030282100800006510d200
  | 7, 28 => 0xc222a402000000003840400003106a900800000380a20000000c21aa4000000099048800000000000000800006510d201000000000000000000161548040000032071008000000000000000008681c4000000000000000000000000000800006540620000000c4202402000011815480400000240b1008000041012200000000b12a400000018105880000003108a900000006111520100000000000000000184434804000021207100000000180a200000006482c40000000060388040000000000000000036055200
  | 7, 29 => 0xca21a402000018c4548000000308849000000026055201000000b1aa4000000104404804000001c80900800003605520000000822104000000188454804000020a82100000004100a20000000c0a184020000195018804000000000000800002641220000000429084000000019028804000020805100000004350c20100000c082c4000000104454804000000c8090080000048d520100000c082c400000018425480000000348210000000620d5201000006a024400000019504880000000aa2a1000000032012200
  | 7, 30 => 0x161000000000000000000005904880000003108690080000000000000000000000000000000605880000001284a900800000640e20100000c221a40200000590488040000208091000000000000001000000000000000001884548040000000000000000000000000000000901440000001844248000000310809008000036504201000000001c200000011821480400003188090080000320c920000000c682c400000010403880400003020b100000000180e200
  | 8, 0 => 0x1082020000000154400000000082080800000010110100000002082020000000000004000000000000000000000a10100000000aa2000000000018400000000007080000000000a100000000020820200000003544000000000000008000000006100000000000c200000000043440000000006408000000000d510000000000000020000000254404000000009080800000000e10000000002082000000000410400000000009080800000000000000000000000000000000018400000000080880800000010c100
  | 8, 1 => 0xc200000000043040400000004a88000000001141000000000192202000000002840000000000b0808000000000001000000020820200000000484040000000628808000000000001000000000000000000000384000000000820800000000006100000000019020000000000384000000000848800000000085100000000002c20000000001504040000000428808000000000001000000002420200000003504040000000640800000000012100000000001c20000000000584000000000070800000000085100
  | 8, 2 => 0xc200000000000000400000006488080000000c91000000000000000000000003840400000000000000000001041010000000014202000000045040400000004288000000000121000000000014200000000043440400000008288080000001011010000000188200000000005840400000004208000000000161000000000202202000000035040000000000000000000000c41000000000014202000000003840000000000b08000000000000010000000208200000000045040000000008a8800000000016101
  | 8, 3 => 0x210200000000002840400000008488000000001041000000000212200000000041440000000000b08080000000d4101000000000c202000000015440400000004a08000000000c81010000000192200000000015040400000000908000000000d510000000000242000000000250400000000086080800000000e10000000000000000000000210400000000009080000000001210000000001a82020000000058400000000042080000000000a1000000000024200000000032440000000004a8808000000012101
  | 8, 4 => 0x400000000508000000000000010000000208202000000005840000000002a880800000000610000000000242000000000000000000000003080800000000a1000000000000002000000004840000000000000000000000d5101000000000000000000000584040000000050800000000000000000000002c2000000000048400000000003080000000000e101000000002c200000000035440000000000b0808000000101101000000022a20000000000384000000000840808000000000000
  | 8, 5 => 0xc200000000043040000000008208080000000061000000000024200000000040440400000006288000000000d510000000000242020000000058404000000003080800000011410100000000aa20000000003144000000000648800000000000000000000001c2020000000410400000000084080000000010910100000002082000000000414404000000003080800000000e10000000002082000000000028400000000064080800000000000000000002082020000000038404000000042880800000010d101
  | 8, 6 => 0xc200000000002840400000006a880800000010410000000002022020000000038404000000064880800000011410000000002022020000000410400000000086880000000001610000000002102020000000028400000000007080000000000a1010000000024202000000001840400000004a8808000000016101000000001c202000000040440400000000708000000000c8100000000000c2020000000028404000000062080800000000e100000000010a20000000004544040000000050808000000055100
  | 8, 7 => 0x218202000000040440400000000b080800000000000000000000a820000000000000000000000848808000000016101000000019020200000001504000000000070808000000101101000000010a2020000000038400000000000000000000010d10100000001a820200000003104000000000820808000000012100000000021a200000000042040400000004a08080000000551010000000000000000000004840400000004a8800000000000001000000021820000000003204040000000030808000000084101
  | 8, 8 => 0xc20000000004104040000000868800000000109100000000001c202000000004840000000008208080000000c41010000000000000000000005840400000000908000000000000000000000128200000000001840400000000908000000000061010000000188202000000045440400000000708000000001081000000000108200000000031440400000000508080000001141010000000014200000000041040400000000000000000000c9100000000001420000000003504000000000030800000000000000
  | 8, 9 => 0x484000000000090800000000016100000000010820200000001544040000000000000000000016100000000001c20000000000000040000000070808000000006100000000002c202000000002840000000006288080000000c91010000000210200000000003840000000008488000000001051000000000014202000000005840400000004a8808000000104101000000020a2000000000048404000000000000800000010d100000000019020200000002544000000000000000000000006101
  | 8, 10 => 0x14200000000005840000000000b08080000000000000000000210200000000002840400000004a080000000000e1010000000024200000000005840000000006288000000000c5100000000002c200000000002840400000008a880000000000000100000001aa202000000042440400000008208080000000061010000000218202000000041040000000000000000000000000010000000014202000000041040400000006a0808000000094101000000020820000000000384040000000070800000000012101
  | 8, 11 => 0x208200000000000000400000002a080800000001610100000001a8200000000031440400000000000080000001041000000000024202000000032040000000004a880800000000e100000000002420200000002144000000000090800000000006101000000002c202000000003840400000004a88080000001041010000000014202000000015440000000002a08080000000000010000000014200000000041440400000008688080000000061000000000128202000000002840400000006a8800000000012101
  | 8, 12 => 0x2000000041040000000006a8808000000006100000000002c202000000002840000000000908080000000c4100000000001c20200000004344040000000808808000000016101000000002c20000000004204040000000070808000000016100000000000c200000000015040000000002a0800000000000000000000022a2000000000018400000000003080800000000e101000000022a20000000004104040000000030808000000104100000000022820000000003504040000000820800000000012100
  | 8, 13 => 0x212200000000001840000000000508000000000000000000000218200000000005840400000008a080800000000610000000002182000000000154400000000009080800000009410000000000a820200000004344000000000000008000000012100000000001c202000000021040000000000308000000000c8101000000001c20200000002144040000000828808000000101101000000020820000000003244000000000050800000000055101000000001420000000000284000000000030808000000000000
  | 8, 14 => 0x20820000000000284000000000090808000000006101000000012a20000000000584000000000648808000000000000000000020220200000003544040000000868808000000114100000000002c20000000003544040000000820808000000012101000000002c200000000000000400000008408080000000000000000000024202000000005840000000000b08000000000c4101000000001420000000000384000000000000008000000016100000000001c20000000000000040000000820800000000000000
  | 8, 15 => 0x14202000000001840000000000000000000001091010000000014202000000035040000000000308080000000000000000000000002000000001840400000008a880800000010510100000001a8200000000040440400000000908080000000c51000000000208200000000031440400000004a08080000000c8101000000002c20000000004104040000000070808000000085101000000002420200000002504000000000000008000000084101000000000000200000001544040000000640800000000095100
  | 8, 16 => 0x20a20000000000484000000000070800000000006101000000000000200000004104040000000828800000000006100000000010a20000000000284000000000808808000000115100000000000c202000000041040000000000308000000000000010000000014200000000005840000000008208000000000c41010000000014202000000004840000000000708080000000000010000000024200000000002840400000000b0808000000108101000000000000200000000384040000000030808000000114101
  | 8, 17 => 0x2000000045440400000000b0808000000109101000000002420000000004104040000000050800000000104100000000001c2000000000454404000000000000000000000a100000000012820200000000484040000000090800000000054100000000012a200000000003840400000000000000000000c4100000000018a200000000021040400000006288080000000121000000000218202000000040440400000000708000000000161010000000208202000000003840400000000708000000000c9101
  | 8, 18 => 0x420400000000000000800000000a101000000001420200000003504000000000050808000000108100000000022a20200000000184040000000090808000000016100
  | 9, 0 => 0x200000000000000000000000008000000000000000000000000200000000000000000000000008000000000000000000000000200000000000000000000000008000000000000000000000000000000000000000000000000008000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000200000000000000000000000008000000000001000000000000200000000000000000000000000000000000001
  | 9, 1 => 0x1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 9 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 29 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 29 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 216 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_928 : ∀ i, 928 ≤ i → i < 933 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 928 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 933 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 513 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 513 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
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

def target (x : Fin 7 → Bool) : Bool := (340266788836616311974234947723318001664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101104__k11_aux

theorem PEqualNP.Outside.V_meta_101104__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266788836616311974234947723318001664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266788836616311974234947723318001664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101104__k11_aux.upper, PEqualNP.Outside.V_meta_101104__k11_aux.lower⟩
