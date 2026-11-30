import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100661__k11_aux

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

def dom_116 : Nat := 0x110011001100110011001100110011
def goal_116 : Nat := 0xfffffffff0f00000f0f0000000000000fffffffff0f00000f0f0000000000000
def roots_116 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff00ff00ff00000000000000ffffffffff00ff00ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff0ff00fff0000000000000fffffffffff0ff00fff0000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfff0000080000000fff0000080000000fff0000080000000fff0000080000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff0ff00fff0ff008000000080000000fff0ff00fff0ff008000000080000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0ff00fff0000080000000fffffffffff0ff00fff0000080000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_116
def pairsG : List (Nat × Nat) := [(20, 52), (20, 84), (32, 96), (36, 52), (36, 100), (48, 52), (48, 112), (64, 96), (68, 84), (68, 100), (80, 84), (80, 112)]
def r1sG : List Nat := [20, 20, 32, 36, 36, 48, 48, 64, 68, 68, 80, 80]
def r2sG : List Nat := [52, 84, 96, 52, 100, 52, 112, 96, 84, 100, 84, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74921750574176]
def xsM : List Nat := roots_116.map (· &&& dom_116)
def goalM : Nat := goal_116 &&& dom_116
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7a7e36cf
  | 4, 0 => 0xaa8f48d2
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x110000001100000011000000110000800080008000800080008000800084400440000000000440044000000020000000200000002000000020000110011001100110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 117 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_116 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_116 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_116 == dom_116) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_116 goalM u ys) : RunD dom_116 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_116 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_116 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_116 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_116 roots_116 goal_116 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_116 goal_116 := by
    have h0 : isConstB dom_116 goal_116 = false := by decide +kernel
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

end S_116

theorem low_116 : Lower dom_116 roots_116 goal_116 5 := S_116.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(8, 72), (24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 72), (64, 96), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 24, 24, 32, 40, 40, 48, 48, 64, 64, 80, 80]
def r2sG : List Nat := [72, 56, 88, 96, 56, 104, 56, 112, 72, 96, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [88064818438216, 88133135255648]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808000000000808080800000004040000040400000404000004040002000200020002000200020002000201010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_124
def pairsG : List (Nat × Nat) := [(8, 72), (12, 76), (20, 52), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (32, 96), (36, 52), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 52), (48, 56), (48, 112), (64, 72), (64, 96), (68, 76), (68, 84), (68, 100), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [8, 12, 20, 20, 24, 24, 28, 28, 32, 36, 36, 40, 40, 44, 44, 48, 48, 48, 64, 64, 68, 68, 68, 80, 80, 80]
def r2sG : List Nat := [72, 76, 52, 84, 56, 88, 60, 92, 96, 52, 100, 56, 104, 60, 108, 52, 56, 112, 72, 96, 76, 84, 100, 84, 88, 112]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [88064818438216, 74887791396948, 74956581910600, 74956244530272]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a965ff8fb883076ed
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000008888888800044440000444400004444000044462222222222222220000000000000000000000000000000111111111111111188888888000000008888888800000004444000044440000444400004444000220022002200220022002200220022010101010101010101010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x88f5591aac6885
  | 6, 0, 0 => 0x34455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff003fc7c7f03ff0000003ffff00ffc038380fc001e3cc7066ce
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d002ac5c5503ff956ac01aa5492ffd53a3aafc455e3ccf0e6ce
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdda2075ab29681246946ba645075020d0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x19
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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

namespace S_63
def pairsG : List (Nat × Nat) := [(15, 31), (20, 52), (21, 53), (22, 54), (23, 31), (23, 55), (24, 56), (25, 57), (26, 58), (27, 31), (27, 59), (28, 60), (29, 31), (29, 61), (30, 31), (30, 62), (36, 52), (37, 53), (38, 54), (39, 55), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 52), (48, 56), (49, 53), (49, 57), (50, 54), (50, 58), (51, 55), (51, 59)]
def r1sG : List Nat := [15, 20, 21, 22, 23, 23, 24, 25, 26, 27, 27, 28, 29, 29, 30, 30, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 48, 49, 49, 50, 50, 51, 51]
def r2sG : List Nat := [31, 52, 53, 54, 31, 55, 56, 57, 58, 31, 59, 60, 31, 61, 31, 62, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 52, 56, 53, 57, 54, 58, 55, 59]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [56174332295220, 56191445054520]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbe1564d1
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f08888888888888888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x234756
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0cccc739ccaaa36b5fffff0000ff000fffe00ff0ffc100f0ff83fc08880631
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0cccd739ccaaa76b5fffffadeefffffffffaaff0ffd155f0ffa3fc08885631
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 31), (15, 79), (20, 84), (21, 85), (22, 86), (23, 31), (23, 87), (24, 88), (25, 89), (26, 90), (27, 31), (27, 91), (28, 92), (29, 31), (29, 93), (30, 31), (30, 94), (64, 72), (65, 73), (66, 74), (67, 75), (68, 76), (68, 84), (69, 77), (69, 85), (70, 78), (70, 86), (71, 79), (71, 87), (80, 84), (80, 88), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91)]
def r1sG : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 15, 20, 21, 22, 23, 23, 24, 25, 26, 27, 27, 28, 29, 29, 30, 30, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70, 71, 71, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [72, 73, 74, 75, 76, 77, 78, 31, 79, 84, 85, 86, 31, 87, 88, 89, 90, 31, 91, 92, 31, 93, 31, 94, 72, 73, 74, 75, 76, 84, 77, 85, 78, 86, 79, 87, 84, 88, 85, 89, 86, 90, 87, 91]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [78130138010696]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xddbaa8fd
  | 4, 0 => 0xd585e4cfd1edea9814cbe07c
  | 5, 0 => 0xe43647d8c9b9266a0c971c4e
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f0888888880000000088888888cc00cc0000000000cc00cc00aaaaaaaa00000000aaaaaaaaff00ff0000000000ff00ff00f0f0000000000000f0f00000880088000000000088008800ffffffff0000000000000000
  | 0, 1 => 0xcccccccc00000000ccccccccffff000000000000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x32104
  | 4, 0, 0 => 0x837105032604325405
  | 5, 0, 0 => 0x32940508376058375406
  | 6, 0, 0 => 0x8379406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 20
  | 4 => 24
  | 5 => 28
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f83ff0c0c0806318800000c701cccccca36b5aa00000ffc1ff00000f83e0000000060188fffff000000
  | 0, 1 => 0xf0f0cc739ccff000fffe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55ff0fa3ff0c0c08563188a050cd711cccccca76b5aaaa55fffd1ff55aa0fa3e8080408561188fffffadef7f
  | 0, 1 => 0xf0f0cd739ccffaa0fffe80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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

namespace S_127
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 75), (12, 76), (13, 77), (14, 78), (15, 31), (15, 79), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [8, 9, 10, 11, 12, 13, 14, 15, 15, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 48, 49, 49, 49, 50, 50, 50, 51, 51, 51, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [72, 73, 74, 75, 76, 77, 78, 31, 79, 52, 84, 53, 85, 54, 86, 31, 55, 87, 56, 88, 57, 89, 58, 90, 31, 59, 91, 60, 92, 31, 61, 93, 31, 62, 94, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 56, 112, 53, 57, 113, 54, 58, 114, 55, 59, 115, 72, 96, 73, 97, 74, 98, 75, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0x7ffffffffffffffffffffffffff
def pool6G : List Nat := [91359108423764, 78267576964168, 54001080672052, 91462187901000, 25491828659252, 77095050892618, 78267645708384, 75991646948180, 25491827607583, 56192455952440, 29786457519135, 76025607698272, 55104885438772, 56175275302964, 78164901775444, 54070540192568, 89185450937172, 78284760298592, 25491085932596, 56174667839540, 29889874124856, 56191445054520, 51879701918792, 32088897380383, 32002660392991, 55174346656056, 25491827613727, 56277344408632, 78267679000672, 78190267552840, 91384878227540]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 2
  | 5 => 151
  | 6 => 1321
  | 7 => 1880
  | 8 => 669
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe0d7bacb04d76ea8
  | 5, 0 => 0x6b96f5a56b76d18f68fad32c6760ff3a66b04c00654be5e1648f1cc363496c466267d32f5f2385445e5367fa5d8c53c55b7f97dc5ae9657f56c89e0c55ef56f050eab0e650b0196d4fd265354faf52d24f7456b14b27701946261e954622a46844ae454743ec6a163e2aba783c6891fb3bfc0c6937a813e036442db13610295d3580d34735398a9434e33a92327f94d12b5fa92e295f45a02866a595259f22c91e1a922a1dcdc4341d0532031baddac21ae34f81176561f1162ddc461617596c14b9b65b13002cfa11caf63b0d7b3aaa0d0744680b40840b0b22a92a0a4839a80a2bc2eb0755150f032feef702ac9a8f02482d7f01c9d31b00591f0e00547503
  | 5, 1 => 0xcfabaecacefe9185ce961778cc6d24deca314f4cca25d9b4c91f0b56c868aa11c749b74bc5e8d67bbf954d00bd24404bbd1f9640bc03360bb9705a3cb548ce82b4311cb9b368478eb2b8f64ab16e64ebaf7f29aea986411ca8ca69c5a7378284a5c4dd00a3ee0779a393cc86a37499a8a2e55aefa17c642f9c8ddcbf9c86df699bf7e7f39b5169529abf064599b98e94963dca6b93d5010293a720e8938c811a8e6528bf8d6891628c1e58e48a69eca88637c37685562a5f844344f48414d88882f83ebb8215c5f081ef4aa57ea26ded7ac6dfe479790c747560025a715250a7703368cb6fbf4a606f908f456ef1d7df6e5531316dcd7ed86d75422d6c942463
  | 5, 2 => 0xff3814ceff0b1eacfd53c6bafc576874f9721d1bf7b59f90f46058b7f1889216eeee7726ee55f071eade2439e96bbb03e8d72dabe79ee9d2e7539427e531c6d2e37bbdabe26ece41dfc2bb82d84e5d25d7597bdbd628ba51d0a524c5
  | 6, 0 => 0x86f851708442f11084236a307c8f032079234c5078150a5077a3c1607442033071abe330716356e07094d8306ff99a806dfc9df06b4c6d006b28a0d0684509e065054100644b5da06366b8c05e3193405e0758b05a3d0b805a2b927056c0e760550d07d0541fe9b04db56e904d9e3fc04a49706044f42d703b3b6e80390095a038c62d10377987b036ae72d032e58f8031b0e0402d69ca502d0b9e502c804d902c2dc6c02bf9df502b23aed029c5872028910bc02451883024113da022efd110229d7b001fcafe101e805fc01e771a301dd052301d3834701b316ea0185147b01612f9401142ff800f3905900ef3da800c37c0400b645b800982533007f276a
  | 6, 1 => 0x11a79bc11195203c115135031113f92e1112e6ab10fda3f110ebc88410dceecd10d11ae710cc056210ac15ce1094d98c108faf45108ea3721066f9201046c47a104162b0101fb9ab0fe432fb0fbbe48d0fa4157d0fa3583a0f8c32a00f7a6dde0f6cfaec0f5f1d460f4c184b0f41b4830f30412b0f2186510f1c07d90ef74f6d0ef0eced0ee197f20e7293bc0e3dbcc70e32f5d30e1df67c0e0cefa30d3a9a2a0d3126cc0d0e64890d02f5cb0cfb0c270cd63c870cc2b5480bda01e70bc93eb50b50e26e0b4bc0240b10e70d0afc4c440aa5bf690a86445b0a66d8bf0a3210b50a22b7f00a0a612c09936b78092c6a8f0923cfba08c13ea208a863060887f9af
  | 6, 2 => 0x18bb53b918a5ed3b18a5dd08189c37bf188d9ff31886890f18812c40187ab7781861f38c185d500c183e792818144559180ab39d17f6bf5a17f07a0717d4a93b17991e61178bc85b177abfd516ce050016c3ae9716b62c45169dc4a61688b7dd168321111681c5921659e29a16341b3015f9858f15bfe2b215b9206e1594aa8b157a3525156015d7154b856d1533346e150f537914e0377a14ae436814891132147994f01475644c14754b581455803614323ea7141d425d13ee88b313cb234913bb09c413b42e4013a863f5139aedaa137ed7a7131a1f131306ec9612ec6c5712e3c1e412bc17b312b62a7c121aecb911f201f311ecd97411dca1fb11bfa180
  | 6, 3 => 0x254cc17524fe15e924cc59b724b9d3622439b8a623e442b923e2d3f023d5eff323971807238b37f323750cb92324eae022d24b6222ae5f4421ccb6c0218ed9cf20f66c7a20ddcb4d20d60d7a20c1e75e20a6d25f209eaf142071186820646ae1202d974f2002b2dd1ff927501fc51ab61fa4e4501f9fbf791f56be551f42f7941ebb3fe91e8bb6e61e6afe2e1e5979c21e455fb01dfab0351d08ab981ce550e91c7acfb81c667cef1c3ce6711c06d8bc1bf9a5191bf8e1431bf891581bc94fdb1bae00c31ba1e3591b5836751b504a501b22acf81b03a3331af685c31ac95f001ab608bd1a90d5fc1a80d9191a3e59c21a0089d5199642801960790b1901e26c
  | 6, 4 => 0x2ef2b6a72ed923942e2df73b2e0414422de35e492dcfaf1c2d9a44552d6ea3ec2d5e20ca2d405aef2cebedb02cc0f24d2c9a35492c8123ae2c6bfcaa2c473cd32b671f402b5b05132b3556992b0421482af2cee32ae4568f2aa2ddd829da08ad29a1526f299f610e299df2452990565f29465648292dc3e62924fbd729209a8729021a7428ffd37128c2c35e28bf87e228bbb52328b30c962899eeac28491047283a234128283ff427e0e1ab27d25e5027c9ae1927a1b47c27853c9a277f9f632775cbd42774eb5327741eba277292992741844e271df39526f5830826bbec34264388bc2641d3d225ea526725d7aa5325b0ed9f2580390b257a384425667d96
  | 6, 5 => 0x39e16d2a39b7f7b93987f12a397079cd394e46d33919c5d738efadb938ef228e38ea755438c530953898ece037de9d7337cc10d93793dbf9377e66b0376ea616376ca7b0375730ff372095d73701c37136d08c1136bc0794368b8d92363663173630667d362c13cc35fd7b4f35f3326935ea11a835ccccbd35a61446357ac8dd3567803c350892ae34b683cc34898c7e3445fe82340f070c33eebe9333434275330b258032f7e86f32f7d160327c10a2325099d932132bd231dadf0e317533de316f778431677e733140cd73313457f03123806230f29b8b308a47ba3075482830467433302e86063022b469300955902ff520152fdecf212f7d59592f05f054
  | 6, 6 => 0x4622a46846016c8e45b5391645abfe8d459f9f024521091f44d52b6c4488ee6f445d1eb04444666f443d499944318d024418f5f243f6a41143af69e043a12e574357c375434b0b304343f09c42a8e32e426aa99242328ecb421a56a641e1689f4192ab2341652ac64149f17840d3a6a4408cb29b40364f764029bbd6400fb6483fcecbfb3fc359ef3fb303893fae2b403fa7a1a63fa3aee33f8f1f443eefdd4e3eea96f13ed88b2f3e7560ad3dced30e3dbb786a3db5a9773db236bf3d452f5e3d27c6053d0b26143cee25123cac042c3c8e64043c4623a73ba6b1893b850aba3b096b873aee3a683ac3b1033a5e3bc63a52a5603a1f96d03a0f6fdd39e31d5b
  | 6, 7 => 0x518d37605164a3b9512d649950bcc9b550a9b13c50a173e55080a787502091c34ff9c79b4fe5abe74f5865c34ea906c14e0be06d4d6722944d4789c14d4401ca4d11e5f84cd0924b4c989f874c9460574c880b434c7ea18f4c6604114c5cd4a44c13cf884c0f74c14c0dfd034bf1aee64b846afa4b6e4e124b329d964b2929004b0090b84ab7a9c04a65736e4a57080e4a219f0049d4a22649cea69a49ab2f4b497e4f4b4955d55f491a7f934907f96d48d0c09a4897f3894883663d487f3b48487157084850b505484f463c47f9955147f8064d47df17dd478c6b6c477417554756c7a3474967d94710c32f46f4c65446b604d346647ef2465afdc94658b133
  | 6, 8 => 0x5bde2c915b9f43665b8c5ba55b8974e45b79ffcd5ae6a4395ae666185ad62fd85a7ac1785a4e89895a17fa765a0752145a02e3c359927c18597edc38597a0dc1597504fa5938c2e5591270ca58d0eac758754dda58581c03583d7cdd5833980a5825053f580c35065808159c57f7e76b57db35ec57b0c8bf578f3c73578bc7085776848c56f2029d56adaf61569d0a795663375c563a55a355ebf40855d5516255c9452c55bb77d955a3f94155a0ca3c556d3cc0556949fd5447c6bf5447c56e542edbcd5418e3e8540a01c85400ee3e53c6fec252d58b6252a0128a529e7f4c529c5cf15285f1e5527297dc524a3bf351f681f051e8291551cf06e851cabb7c
  | 6, 9 => 0x68a1d065687162ba681c6bd267314f1e66fd63d566f8971d66f5fce366f36dfb66e4c35666aff2b666a71dc2667a9345665e892466243bda65c2172665a417a565a20c3f659196b3657c09c4654996826482b2b0645fbd136437fc4e641ace3e63fb8c3463bcdfd063b6a3d763964fd2637b09cb63735a60632b2790630861a462ccc5a262b0ba32629c8270628e3999624da65d618faff261562b86614995266133e92c6110f7c060a36acf5fdedc135fd774765fd6785e5fad4cd25f928c455f84fa9b5f84ec165ecd94875eb184df5eaa07ec5e7eb95f5e3ca9955de0ae515db6b0625d89965d5d5d4f485d5638645d31a2e15cec9bce5cb242c95c68cdb6
  | 6, 10 => 0x76107cc875fbcd0e75a9d5ed757445d47537dc5e752b470075162388746ccbd07430a833740244af73711e997341870573013c7272ed7d6272d4cf8e72d3c397727852b9720cd945720c626071b7568a7199a5447185d2af7123ebd370bae70f70ac013270a76c15707c0f7370555e736febc2136f9992346f8f7b846f81a6776f5b05336ef1d7df6eed59346ed1e5ba6d1e6ecf6d1ded9c6d19c4c46cda6f276c9e3d336c77ea016c7311396c62a5936c54ebef6c3bd6cf6bfd648f6bf8ddb86bc339ef6b49f37e6b474a236b30088d6b0e289b6ac5237f6a6167356a45cb0a6a311b716a0d61d96a0577e069de7f0269c6895869870919690c891668bc330a
  | 6, 11 => 0x81cb7e2f81c2ffa981b2c84081a75b4c81864068817311e681669948814ec4ac813e9402811dc0a880f9e4cf80aceef9809173688086510c807c7745806f421d801959b77fde4d627fb729ae7f7a4c357f11784a7ef10b317e1df6287dc087247d3aeaa57d34dc717d12215b7ce310947c1f694e7c1758707be375b17b8bb6e97b71bdaa7b6421c47ad461727ac2e1be7aae27dc7aa083e37a75e6af7a63bf967a3840997a0deea67a08619279d8420379a3762b79813c93797c3ef1796e947f7951ca7f78ec004178c1e94478b437ba78720e7e786ede6977eb628f77c780b5777a647a76f112ac76c340ed76bbd50c764e1804763f26d9763d1aff76372dc8
  | 6, 12 => 0x8f17f2528ebb99448ea4517b8e7f736a8dec88838da226578da06fef8cf978fa8ce4e72d8cde85718cdb9e198cb6adc68c5c1ac18c3dde918c2fd70c8c0e682a8c066cde8be4b7da8bd617e28ba635cb8b34832f8b063fe68af8513b8ac5cb2d8abe40b989fcdc3389b801f08955b591892ffdc6890e09fe88c341aa888bc16b8874ce66883cb75a87e5519a87a89f428791fd7386fbe46d86d8defd861af98d85dffa0e85996bb78556704d8555169e852db0c0850fdd1b84e8e3e684beefce8482bdda8442eaaa83f71e4083e86a7183ba4646835b8bcd83097fb38308235582e409e982df5fde829c6dcc829782b88283f0ce820d69f281f6f28981dad569
  | 6, 13 => 0x9a4ceeff9a3cec159a38f95299fb353999cbd1b2997435b599631a899927179298fe8b22988995fa985e42679832b741979baa559796fbc19793c140978a7c819748290a970bc94b96db6e16969a40e3968c10ab9678d4ac95d35e0f95c1aa8c95bd008195ae187895a67ac89556f1c09534e1bf952bf55694f07ad094c1d0bf94a8fbd994a0a04c947ddafd9476b799940e80e793d4c98d9366768893436ccd9319327992fa778b929a84899213b11f9185178e917646bf915510a091213bdc91204fc1911b47a1910baaba90dc198a90c15e3b90bc426390a2104090963f2590541a4f905272768ff4e38b8f8602248f46d7ad8f417b398f35d59d8f342f99
  | 6, 14 => 0xa9d066d1a9b4e1d3a95f926da9526205a9301253a85e447ea82a5386a7fed8aca7aed9d4a7992b24a7939d3ba77495a1a75de8eea71d55b2a6f1e942a6a1b4a4a63d4067a58a32f4a537dcf2a4c15dc9a44abfaea445d683a433e233a41eb564a39d43dca36d02ada2b15c73a25472eca2544c75a221b5dba1ceb9c8a1afe75da1a2ca99a182c09aa1585cd3a115f82ea0e4bf19a08c2960a06a2a81a0606995a0592439a047c34b9fca49b29fb6538e9f1b55269ee5b15d9ed866b49ebe33289e5c01d79e4b23749e44b44f9e113db69de225879dcadcf79d6e3a5c9d4219779ce243ef9ccf4a1f9cbe6cb79cac30cc9c318bbf9c1962c59be579559aa500b7
  | 6, 15 => 0xb8325489b820e00db80fcab4b7afdf19b7a47ee3b7758277b7485bb4b6ffd5cdb6f0fc9eb6ce9da1b636baf3b5ac1841b5960ed5b58cc20db56f980bb54a632db48dd6aab3719227b316d5afb307b491b2e33df4b2dabd56b2ce70f7b1e9608eb15c3f72b13254e8b1003b95b0c88d0db0c50516b02c0b5fb01ae953afffb7e2affc2febaf92ad63af8d642faf7516bdaf23a053af089259af056e46aedd112eaeae2e57ae9638adae2bf433adeed604aded8095adc93f5dadb14ea1adaee4a2ad9645f8ad8ce4a9ad55a572ac9dbbfdac6a4f39ac51c3e6ac4c645dac2254eeab8ed197ab571ed4ab0d6eb8aaf19070aab1f287aa876bd9aa49193faa44998d
  | 6, 16 => 0xc5cea9a9c5c552fcc57884b5c56122bdc53ab1d7c5391acdc4b8b65bc4b4ec78c4861735c46aee7bc469a79ec43dbf0fc3f4de2fc3f18f4dc3ec174dc3e1279fc3747fbcc31e10d9c2a7bba6c2651d54c22fea53c1e1d0b0c1441314c0de1bf5c0d309d2c0ca3b1cc0942962c07bef13c0715953c04e7130c035275fc00a34a7bff96144bed810e7beae3ddabe67a785be26094abe109299bdf6e1c7bdcf8cd5bdcf3113bdc63880bd75692ebd52a125bd3fc565bd16b657bce47cc6bce36795bcace66abc41aef5bc38ba91bc1e2dd7bc03e232bbb49b56bb3d7f28baebc62bbacb7c63baba114ab9fcec30b96108cfb91cf292b9051a83b8ff64abb8d1f404
  | 6, 17 => 0xd69f0d81d68c6891d68215f0d6752535d6747361d636f46dd5bf7620d56eaa6dd51792f6d4f239f4d42d047ed3eba464d3642f53d329e408d2e19061d2690e5cd20f088bd1fe55abd1e67cf0d1865d1bd1511f7bd13d51fcd12d4ba0d05309d1cfe3a8dfcfcd5d36cf08a7d6ceb10bd9ce987977ce5b68adce1e40d6cd99c681cd6ec5b3cd5f824ecd5b70c0cd478ca4ccc4d28fcc96ad23cc4c0126cbfc560dcbed6154cbde59fccbdd53ddcb71b35bcb628a79caeaa8e2ca933807ca30c330ca24c5f3c9ae8819c952bb39c9427fbbc8501284c82480c8c7af0f33c7ab28fdc7243320c6a1b901c692aefec68e2827c685a49bc64cee1cc64880dec60f3ce5
  | 6, 18 => 0xe5978dffe54a7e34e54a6fdce54402f5e538425ce4ce42f0e47fded5e476a6f3e45e1491e43f3ff7e3f8e77ae3eb047be32bb12ce2f50741e2d9ee04e2927b96e235e291e1bbd6f8e18f76ade1884d04e0bc0c54e0b089b6e08c6b4ae0682522e0471076e030f5c3e02e6694dff34b7adfcbe82edfb456abdf4548b4defdd892dee9b353deaad90bde2fe626dde063aeddc9fc83dd9eca22dd3e9febdd388ccbdc5a2bd6dc56a3dfdc366192dc223fb6dc0e1bf8dbd805b4dbd0a798db81c717db289472daecc379da10c9d9d9a6c2b9d99b4ed9d97cd05ad9597424d93cd15cd92b00e0d89a2457d88192fbd8570038d7cd870ad790669bd78347fbd78129fa
  | 6, 19 => 0xf3f58140f31827e4f30b4596f2c7daf9f28c830cf27c9b89f21fc6f0f1ff05cef17e8519f15fbe61f1413d75f11262d4f052c3e7f0468b41f03c7785f037b112f03271cdefebe969efeacd93efc13fc5ef8673c7ef81a1dcef6edbe7ef571b2eef1f0f3eeeb52123eea16bb3ee7a81a1ee68141bedfe8952ed47f409ed44efb7ec92d1aaec7854deec64a89bebb7a7bfeb3994abea72a3dbe9c60cdde99bfcd9e8fd5df0e8d619eae8af397be8a4789ee88e7175e82528dfe7f56022e7a825b4e79bd5d1e7754e3fe7539427e7463a1fe720a5c2e715edd3e704dad0e6f03184e6b8e1a7e69227abe6610db4e660632ae64a82fee63e5c35e618a4ebe5cc0cf3
  | 6, 20 => 0xfff226b1ffbea347ff517ad7feffe774fec3b580fe7d3c25fdce4f5cfd9e1b01fd53c6bafd047fa0fcf67c99fcd535b4fc501e19fc180b09fc03f74ffbcf8522fb8748eefb319fa2fb1b8f8dfb0b7fcdfac748b2fa03ee48f9b09f95f9840542f90b4de9f9005848f8f12117f8bb3017f85816b0f7d9831cf7d763e6f758ff01f74ef427f706be6af67b7ad7f61466cdf5c74b24f58b4754f5710f41f55268cbf4b39f30
  | 7, 0 => 0x5ec455c05d6871105cd0c7905c9580405b0d54a05a15f600581c80d05818323055959710556c1a505566afd0549c27205494b4d05018f9104e02bd404cf7e7604c274a2049e4094049854cd048598db0453a716044e7229042d1db203e62a9203d7999b0390d2f903747a5c034829b8031333420306204d03037fac02f3ef2a02d6b59702bae01d02b50720029c5872029be8b60298add0024cbe57024a68570232abbd02204c8d021f21580217f6ea01f1b2f401e7a0f201d3834701c0909e019d61e401844485016eee09016d22d90169a9a5014ad04801337034010679b400e7463600d8376400c1f6e400babb9b00b0dc93008ee9840081f9bc006a0412
  | 7, 1 => 0xbc6899d0bb16cc90b742e510b4e86960b3ce6620b2abbb60af91c830af567840af09fa90ae799f30ac3c2f00ac27edd0aa5bf690a91bd830a8a9ccb0a7035800a5779500a452a260a44ae240a40b7300a3854170a35e04f0a2dc3550a1ce84e09fcc31209cbe13e09ab03ee099de71f098f4acd09784a48094af26209451ef708ff05a508c7817008c0e62f08b4d95c08a01360089a90f10894db8b0891d3ec086cb65f085e96e208537b5207dca6b807d0f22207acd149079d593f0789692e07649684074f7bec074e8b360747347a074491e0072b8fbc06e6a5af06d8467d06c6ce2806c574c406b5a9cc0693111506477c680627399f0605157705f64e74
  | 7, 2 => 0x116246ed11474bc3112ebfc4112d10cb1101aadf10ffcc9c10d7723010abdc4c109bab8d1093195510911804107ee145106c29871066cc86101fb9ab0ff491300fdcf1730fca442a0fc21ad20fb3c6fe0fa57d720f951dac0f944e600f8792400f83abb90f6654390f53520c0f3ac4c10f026a0b0ee0f71e0ed1cef50e9ae28d0e977a600e8dba300e7231730e6fa2b50e5da48e0e56e7f80e3120a60e1546090e150fb00e0908ff0e08f9ca0e07e7d70e06ac340df55ab60dc590c80dbf61cd0d65691d0d5877940d46fbed0d1cb5990cefce3c0ced781e0ce5a85b0ccac0af0cb1462a0c7b214e0c495abd0c451f2e0c3a54940c33e2950beeb3c30bda7539
  | 7, 3 => 0x186bea8618667a631861f38c185f7620185e48ea183a5e92180bc52117c28e8f17ac0ee3179d473a17991e611775f570174d79111749f11a1737ffdf1734ee2217219a4d16e7374416d5794f169dd27e169c19ab166030cc1652a29716311527163044fe161e621915efc27f15b4f3041562840b155b231b153713f215209faf14dc0db0148ced4a143dc61a141a99be13fc2c5113db80c413cca60e13c4181f13a5ece61385109f1381e76c137d159a13608136134c178f134b066a133976fa1333ac36132087721302902812d43c9012adf9cc126108f41250a6cc123adc0e12365c3b122b43041217d09b1212a1f611afeca811925abc1181a7f2117344df
  | 7, 4 => 0x1e8a09ba1e65ae7a1e2708db1e22fe391e17f8ef1e15127d1e01f7391def9c091de0c3421db78e311d6c762b1d5f1f341cfa88f11cf31e341ceeb9061cc6e9941cc097de1cbe74471caf01861c9de1971c98c68b1c9097a41c402d061c30ef021c1b4f211c0c404f1bfface31bf891581bf5e1041bc4decf1bc4a2331baa94c31ba8ea7a1ba25f9e1b90f4d01b8667f21b6db82a1b5f839e1b5a390f1b56186d1b436b241b1e071b1ae6525d1ae3db291ae00c811ad27afd1ad056141aca92671ab7357b1a7bc0ad1a2c8aec19d173c1198784a31982da98193bb1251939f47c193264b519178609191619d0190cafac19011df918c4be3a188835571874ded0
  | 7, 5 => 0x25796218255e07d7255ab8c624fdaf6d24e5ae9b24bed153245a8f77245a37a02457c973244d86402449b05c2435b9902415a74623f9879c23daaaca23cb1bc3239e1706235a288023468ca1233bb5892334551f2324eae0231151c22304fb0d22ba3ec22279929c226f8be6226c1c44225f80022239875a222f34b62203a0be21f97daf21833ea1216945e7214d3cad214186472139ea662139c96b21355dca212f8dbd2123624f20fe124e20d44a15207819f82071e495205b4efb20225e672014f6c61ffd1ace1febec621fca32a51fa90f6a1f989a2d1f93c0b81f732c101f6981191f35f31e1f2bbca01f0aba111efb0e661edc11f81ebb6f221e9f194b
  | 7, 6 => 0x2c8965cb2c5dc26f2c31cb812c09cb8b2bfb0b422bf82b272bdafad82bc41b672bc18b0f2b92157d2b8d7b032b895bc02b87e9732b7a8e1e2b433bc42b3be98d2b39d87c2b18875c2b021c002b00915b2b001e7a2afcaf0c2ae907422acc7b582abb391d2aba6c822a994cca2a6e6cd02a6b02b42a6230c02a45bae32a23f4e02a02ed9129ffda8d29f043fa29ee3a5929e3487529c92c4f29b65cf0299df2452970dfbe2925652e28da5ab328cac30b28c82b422839bed8282aaa3b278b7ca5275d7f382757f5d627458afa274327e327081a182701cd3c26f7941526b77d20268122ff26700d75261dbf1b25ea526725d7aa5325ccb02725bb388b25b1f571
  | 7, 7 => 0x3315346132fd0eb532cd081332bdc41632988ce5328181fc327dfa0532756c16325632be3253bb3931fd01b231d1db6931b62997319fb393317052813164e7e831400f673131f056311bb3873109063e30ea050630e7574830c1874830ae718d3096061d307cf70f30672346304603d930298b25300a00b02fca65242fa77c282f81dc8a2f7295872f4f3ae72f41b4ad2f30353c2f2bfe132f014c3f2eeb9d9e2ec13e652eb9c2762e7ddc672e3cf7822e3c7fa42e36f3962e2df73b2e2d98992e2d424b2e25c9652dcef4e22dbddca92dbd69052d8598e42d23291f2d13142b2d0d35552cf7359b2ce5a0d62cc663a72cbc75032cb0f75e2ca67cb02c9b1469
  | 7, 8 => 0x3a24e7783a04e49639f0f12a39cae2fd39c9e25339c0a70439ae62013990b6dd3966426b395d73d2393dc04739170136390150a338c5309538ab1dfb3892a3183878e26b38569efa382406ff37f4cfd037f4399a37dc1a5137c176d23766c3b4371274173704460636ed0eab36bd191836ae235836806cdb364a8554363a718b3636a40f35fecd0835e429ae35d323af35c8ed5935becfe035b23fc735775a9935687935355cc05535595bd2352f1c3334ffb5ba34ff7c9134f45d3e34e232f434c0a98034b92a0c34a6bbf3349c32e33498c889348371cc3449c6413449995d34176a0e341351293411b51633e46e5233a2557d3395ed03338a7f273352c396
  | 7, 9 => 0x412ae69340af43b240a2844f409158dc409022134080d43740777f62406732c9401e8c13400ed1ea3f8ec7693f7bf80a3f5d3ac63f5a3a443f4f5bec3f48fca23f45fcbf3f2e5e1d3f0ca2f23ef8de9c3ec585cf3ea0d5ee3e8e1e313e663c503e0175443dff59f23df1af803de2234e3dd4e5803dcb3af53dbcd7213daab3b93d6d90453d5acb853d452f5e3d2edc593d06d4eb3cf674173cdabede3cd85cd23c94d2bd3c766e513c24b81e3c0f87a73bcbb1963bb5e11f3bad94c13ba5cbe53ba4722b3b8dcaae3b80d3a53b70ac343b41eb9b3b4132bd3b3278ee3b05962c3aff4f423af7f12a3aee77d83ab1f0823aa8be943a9d51493a636dbe3a53e6de
  | 7, 10 => 0x483e998a4836fc7548035e6e47bfe51347a1ee1f479ddf18477f1ed34776b23b472ea181472c79c24724d713471a17ac46dd813246dbfe3246b64bf3466de167464c77314603dc3045f6b3fe45da05c445d6044a4596d49d4590dffd44d248dc44b37bcb44a32a5d4490283044834c9844390ab24434ab204433111844201b5f44119b1b43fd673643f3925543f2dd6543929960438943f443873265437e87c5436df6ca435ae090434e2aa4432f857d431e5fe6430dda22430ab45442d04324429fb53d428bfec1427d6d004278d60d425cbab8424d1e51424ae69e4234e402422a4e42421b482841ee1c4e41ded95a41d04df241a3835241950b2a41551bd7
  | 7, 11 => 0x4f18773d4f1479844f0922304eec97a34ee0a3f94ed009f34ec45ac74e93eb564e18fd314e04f6154debd66e4deb255e4ddd520a4dc50b7b4db234114daf738d4da656434da350874d9b1f0e4d974eeb4d9065bf4d3320ad4d32f97f4cf7e9674ce54f2e4cdeec904cb89b3b4c9b77ea4c940c4e4c4c2cf64c4ac2b94c37c6724c03835e4bfae40b4be9b81f4bc468224ba9c4c84b9524194b915ac24b846afa4b83b91b4b4d97c54b0bb0284afb74aa4adf2e924aa28d594a9762b84a77870c49dd75b749d98b4e49ab2f4b499dfbb9497a9c3e49680422496638ed4952ffe349492cfa49485ef248efb45548b5d9e748a52b6f486b8572485aadf048471d16
  | 7, 12 => 0x56522feb5640fbc6563011c75624262955e5f96d55d15a3455b2637e559e62a2558beff5554ac3b754fb070454e2d8f754d58d7754c5c3a154c44085549a85505493695a54907275547a41505463fdb55462dc165418e3e853d021ab53b74a9a53945c03536a91e25342b96e5340ee3e533f520a53276c7c531d9966530a146a53028e6b5300cffb52f646eb52f40680526fa3845237471152351872522f72ed52132faf520bfec051f7db02514aed3b5149e0dc510786b550e5c09e50bd12d3502950cc50163bdf50145d9c500b2b294ff0f7644fe0e3de4fd735c54fb79e304f9e9e3c4f9b58fd4f88f45d4f7b6c3c4f69438b4f52bb704f475a144f27baa2
  | 7, 13 => 0x5d378f395d31a2e15d2df83f5d1790475ce15d685c6a0cde5c68cdb65c5a7e655c4ebb1c5c03a08b5bf9ce315bde2c915bca7e095bca6b375bc1399a5bb4df8d5bb272975b6d81d35b3c467f5b2251ec5b128f205b0364165a9eb6445a9addfb5a950a075a7d058d5a7aa1765a68c5775a5319465a44c58d5a3f1ea55a17fa765a0ff52759e3cce559b7fcc059a76ea1598ee9f9594ea540594cc6fd5923bb4d591af7ba59053ad558d3650d58b923b758b6388d5882c5a258712b4357efe95c57df5c55577b60b05776848c572a366257258dd657060b9056e7dcee56e763b256d2f67356d087e556bc9d1656adaf6156ab2ee3567e1b0756769f8f56650c99
  | 7, 14 => 0x657a267a6565cb9d6546d6d4653df48664e4a61b648df3186489f5e1647c285b644d64b3640ea77363fa3f9b63f6989a63e896a263da696663945c11638fa49f638aa6956379f60a6368eba163355dcf62fa3f2962f2ad8e62d23008629fd0c7627e365562750143622ef63a622276fa62152e15620fa4cb620cfb826204a61d61e357fc61d7e5846181971b616d90ec614187b86128cf7760f9d6d760eb095160badcd660b18af360a496ef603ef2245fe8db155fc647715f994eae5f8594755f57bf115f4037585ef794da5ecfe00a5e8fe5905e3de3f75e1f4b115e0501665df80f3a5dc555465dbf7c615daa32935d92546e5d7a3f7a5d637a325d448e25
  | 7, 15 => 0x6c9e3d336c99e6ea6c959c486c8b00e06c87f84c6c27a52b6ba070b36b8d1dea6b7f01cc6b78dcaa6b6c221e6b105ed16b0aceaf6af45aa56aa551a26a94117f6a8f1f1e6a79a86d6a5d6d8d6a49116d6a11400c69e10c5869de7f0269ddd47969b666e969b55df069591b7d694e8b3a6938c57869214476690c891668e3348068d99ab168cee2c268b6fd3468a9267368a1d065689060b36869fb9b6863c2ba6861f127684b1c9a68493ead68195819680c233e67f50e0767f3029567d199da67cebcbc679cae2267672dde673f4c28670364cb66ab5bb8669e58b3669afce2666ff89a665899266622f0a9660978c065f834e665f2120965e9496f65a3f96a
  | 7, 16 => 0x763b0d3e76048d3e75fda0f175b75f8775ae762f75a999bc755bd6f87552461274f5326e74ee8a5c74846fdc7481c6037480cfe87443ad3374198ff673d0fb9473a1a68873728860736e5d06733aa885733149587321822a7318b35072f150dd72bd88f772b196b27281be2d71f0a60171ee700b71b223f2716ac3be711f1ab2711525a371147d8270ec57cc70e4d452709c30a4705a60a2704a3d7370302ad96ffad4406fe18ae36fcc5e616f9c2aad6f8d9ef26f4ed3d16f3419a76efde4a66ed3aa2c6e9d2a606e6c0d696e36c65d6e3149cd6e295eb96e2526056d9deb9a6d97da976d46661a6cfc67776cf2899a6ce602256cda6f276cd5166f6cae71b6
  | 7, 17 => 0x7e4ba06e7e44617c7e0913087deab6337de201937dd0fff87dce8cf57da656337d4034927d13eaf27d0da3e17cff4c067cef37ee7cd4847c7cc47f257cbc1fa57c61ad377c49dd877c2662c37c1a49637c09507f7bf91c577bf5e21c7be6b32d7bdf4c367b9909787b71bdaa7b6ac5cf7b6994847b3cfa317b1a21ad7b0d64677b0c71ee7b018f4b7ab94d377a9d79747a9ac9937a9564a57a804b167a290b2779fecb8879ed83d579decae479d3a5e3799058d579314a9d7911f3f0790ad0b87907e91678f6ff4878d828ae78bfb35978b02f9c78a547dd7897571878804a337856e101781665ba77f6f1ec7754047077475998770960d076f2570576d1e14e
  | 7, 18 => 0x883a1e28881334fb87ef607b87df54e787c77d85879ddcbc877d3a36877b587e877ae398875cc5a7875bae16874c44de8724175d8720cfd186e9adc2868b433b864c5453864a176185ddf83785c289f885756bae8550838c854557c084e74de784baccb7848f919484890f1c847892e4845e76be84554d61844ba75f83fe0d7283f1f78c83e80cb58395fa1283276b4f8308235582f8317e82cf0947828bbd5d828287ca82524c148250c27481e6b1c681ddb13e81ab1ba0814e4b048130016b811ddc9b80e6c36080b9fb4580b98857805082fa8022da197fb729ae7f9565377f1426547ebd748f7eaf71887ea358697e90890a7e8e2aa37e6e4f727e606632
  | 7, 19 => 0x90610a1790541a4f904a5705903a07b5901c17b58fc3ac9c8fb89bdf8f338dec8f1981a38f1653088efb916a8eea1bbb8e8f31768e7b24738e54e8488e4d7ea48e1283ac8d84a9798d7648468d580b3b8d38fc838d33527f8d32f1478d20fda18d0644538cd964bb8cbe77118cafb00e8c977c688c53999c8c492e8e8c4661908c36d43f8c0fcc978bf362358bbaf12b8b40162d8b15c9ff8ad8f9228aa5ebc28a98fbfa8a915bbd8a8070e08a666e7d8a5a2e518a4cadd08a4a0af689f3052f894d1442893bd15c8933310589253d298924d3c689005f2788cffa1988c341aa88c28cba88c0da1088a92f1088a4184d8896af0c8866b1e7884a06e7883da61f
  | 7, 20 => 0x9969f8b9992f8a6398da5f1e98b01f7f9886f9ef9856b995984822e49841accc983e43a2982275a99815cd3297f5022497e74a5497bb0c7997b27a7e9764ab6297202e2097047a5c96ec295d96c8486896c78a57966ae86f962e593b9605f6a395e59d6495d7360a958b308f957ad5039537cc9694ff4c5894d624d294c42b2494c26a9994bff63094a76d7194a561469488170d94750ca29433ea8c93a79cad936090b0932bd1499329b4689305cfac92f8cca792dcdace92cbdb9a92a77209927af52e926ace639248a4349247986192274851921ce1829200bdaa918b5d60916f65b49160964e90fe0fbe90faa97290e9361a90d4fcc890a06d2190941777
  | 7, 21 => 0xa27d7ca1a2754b28a222097ea1ff49c0a1f45d28a1e40904a1d567b1a1c664f7a1995f28a1808c45a16e3d08a153eff1a148fe50a147638ea0c97d86a0b1051ba0ab460ea0a7792fa0a55ab7a08d7b9ca054c9bfa03ce3bd9ffe549f9ffc2c029f65e3899f59dd809f3874cc9f1b55269f01d6f19ee5b15d9e4535ad9e23c3359e0341399de79aed9da5cd679da098de9d833d0d9d64ee049d40f3989d1992669d11ba299cbc98229c8253ef9c2a058a9c0444fb9bc877d49b956f4a9b70da9a9b6496b69b464ee49b196dfa9b11dea19b0d9c679ad9fd089a552cae9a44d5639a3f7dfe9a37395a9a1ae87b99c3a88c99beb85e999572f6998d9e2a997d5677
  | 7, 22 => 0xaaf7b587aacb30b6aa9bbfecaa9420a4aa8805b3aa6c2ca1aa32c403a9f31830a9e134e3a9be5ca7a999d69aa98b533fa95f926da959a536a93f929ca92d13a9a92a37cda8d9d6f5a8a6c1d8a86b07e9a86315b3a85a55eaa8389af6a81e885ca816a15ca7e5240ca7df69cca7a34756a78f433ea77495a1a773e0b1a74de5aaa73ea894a72b462fa71f7285a71aee18a6eefa16a6d67604a6c104b2a6ab0b86a651fbc7a60bcf3aa5bfecb8a59aca27a5800250a56544aca543d05ca52e01a8a5079c5ca4eac4faa4d49b60a4ca2b77a4832505a44afd1ea401d783a39e86e1a38a8f9aa30fcab5a2fcfb56a2d4b0bba2ccd645a2af6169a29f3795a284122b
  | 7, 23 => 0xb67a569eb5e2d962b59fe3d2b59682bdb578de4eb561b2ceb530286ab5191e3eb50ca888b5092934b4e035c3b4c80584b4b74a9ab4ae04e4b4523142b4445ac6b4098ec8b3f850b0b3ee756fb36633f8b3383c24b30675b2b2df2d80b2abb0f5b2ab907ab25f9167b2433ca9b1c80ab8b1c24a7fb10de5aeb0a79bf3b0420868b01e943bb004c33dafe00e26af9c5338af750a15af5fa4cfaf5c0aa0af533944af3fb279af2f93d3af2a03c9af26be09af125e0eaf056e46aeae2e57ae941bbdae532a38ae4988e3ae3c991bad78508fad4b575dace65a85ace5c93aacc4bd5cacabc3d2ac9d4b7eac5bd2c7abd6af28abc8ba11aba21d90ab7b0b0dab60585b
  | 7, 24 => 0xc1609695c15850b5c0ff2c16c0be579cc095ffadc057b4e0c005ea49bf9eaa8ebf83f7c1bf70ee5cbf6b2baebf40bc43bf332672bf027e85bea16afebe4758f3be28b754be13ee54be05d2ffbdfb7090bde9e6a2bde9c8c3bdd57c3cbdb2fc29bd8f8998bd837349bcf0e149bcdd7662bcd53f5bbcb7c169bcb49530bc50956abc1796e1bc1730b5bbd88bbfbb70eca8baf03b58bad43c93baa00935ba7e2584ba700658ba0ca21bb9df1d6db9ab14e4b95c7f5eb94cd0e8b9375b9fb9279b05b90aaf0db9000e94b89a4bd5b874fc83b85cbcd7b846c6edb8325489b7d46b43b796c3c5b773576eb7656218b75f0935b7411473b6fca314b6c11026b6a0808b
  | 7, 25 => 0xcff1c18dcf007eb0cefcf6b9ce6bc364ce1f6b34ce1955c1cd5f824ecd3fe4c5cd274301ccf1fc32cceda9dbccb985a7cc96ad23cc709eafcc4a92edcc498f00cbd296edcbac0d68cb761153cb64243acade76e0ca8794b4ca83fb01ca3cf40bca2c5f04c9d3eb7ec9c4ed31c99b4c1ac9505111c945605bc81d73e1c7e4482dc7acca24c77d6521c733eafdc70ba9e1c6e9eeedc6c83384c67ed741c642d4b6c616139fc5ff39a1c5fd5b5ec5f63e88c58ef2b9c56d8e55c547502cc537b917c510b864c4a78efcc47541b2c4567e38c441be48c43dbf0fc3fedd7ac3b68ee5c391be6cc363542cc2e848e7c2c02331c25dd3c5c1ef4465c1df61dcc18604b2
  | 7, 26 => 0xdc57c43cdbbbd8b2db691560db20dfa7db142462dab492efdaa3fcd7daa04035da970d0fda89dfb6da655b93da244473da222d67da117184d9ec8cf9d9e33d5dd9c529f5d985908ad969bdaed9575986d9521e35d94f15a6d944bbf7d9335404d92f797bd90399e1d8f3d34cd8acaa62d8774c02d8236edfd7d57f01d7a4e8f7d76f8758d76d371cd74b9fccd72631afd6f6f7a6d6cf9d79d69cd7bbd60d5617d600ba5dd5d1d8d7d5031ffbd3fc7468d3c5372bd39f22dad387fbd7d364b2f3d3633d3cd3594547d3208cfbd3057f7ad2bc2dadd27dc9bcd275bea4d21a60acd1b7c9a9d1b441cdd1672bbdd14d1923d13bd951d0f91e54d0343197cffd9ebc
  | 7, 27 => 0xead25687eab93b33ea2caaf5ea2a57a9ea0c19c1e9ece863e9e99897e9b050ece8af397be7e72bfae7ce510ce74ea068e74cfcefe734feb3e711d468e667160fe64a82fee5dd8716e5d3c32de5b9d450e5888eb4e575d4bfe4e71ac0e4d3fea7e485ba91e47acfcce3eb047be3e77c84e3d0f1e1e3b71794e35a96c8e2ecde1be2d23cd8e2a2270fe28c785fe267e2dce210a2ede20e9720e13de105e0e9f8b1e0dfee4be09d2e7fe0781ce0e00806dadfe4638fdfdd4bbcdf8a884bdf743b54df3923bedf0f2d53deea97d0de2fe626dde397fcdde3940cdda9e347dd7e9b76dd50f1c0dd455094dd1f1f72dd0bf033dcc20703dc9f5b07dc8dce9edc8abbce
  | 7, 28 => 0xf87c35dcf874c9fbf81300cbf7f60feef7d763e6f7b4edd8f7a033a5f7289ff9f6f0d14df6ec18adf686d2f8f662c999f65fcacef6417bb9f61c3aa2f5bdfdcdf5a84b9df5710f41f4df7672f4ba3161f4a67251f49dc54cf48dc47df4574d34f3ff4328f3f58140f3d228a1f3704b79f29d48aaf264f621f25056e8f21d5f56f20f11fff18a1ef3f1769a1ff10c4031f0aacccef0771b39f0187fb4efcfb7edef75e9e4ef6b6f41ef362a14eed712c4eed6e28beed2b9b3ee936416ee81aff2ee4252e7ee208f78edf7eeb4edb1d2a7ed003f12ecf25e92ece67a42ec953893ec78cc1cec26442cec1a5c24ec10b77aec0cc4b7ebb72cc2eb9773f1eb3b43d4
  | 7, 29 => 0xffa3d970fdd85e3dfd9c6aa0fd44abd8fc70c121fc707e5ffc671ccbfc5978d2fc057249fbac068bfb7aca63fb3a3182faad5db3fa7ade33fa6d2ca9fa2e214ffa292f47f9b8ef71f9b09f95f9968cfbf9335969f931b453f8f12117f8aa079b
  | 8, 0 => 0x13d5d67113b9b29913a62290139e092c1344524f13172ba7127e0843120d0f3e12034bf411f2fca411afeca810cf47f7105fae6e1023c85f100ddd37100673930f6354fd0ebf39420ea2ab780e8b8cce0df8ccb50dac57240cf90b1c0ca807f80ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c3965cf0b907baf0b0609310aefa66c0ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d60a1983df0958a757072f7f9a072b44210703f3cf06eb5efe05133d1404e2615e04da411704782a160430c5bf03c5ab72039fa6b502dfb56302c61e3b021425eb01dbcf0801b3d98b01701e9d0163536b009aa86a0081f9bc006724390028e6e600274461
  | 8, 1 => 0x292cd5a028e43b1e28d3e30728d33cda28cac30b27fb74ab278bc27427561ea926516308263c19f42629e4ba2603f20d25eb3ab625cf8ed2252c39f924adcced24582c8423d4433c239cfdf3233af72222643afd21fceae321b11340216a7a5e211ed87820ed85b020d44a152073dbac20413c611f62a8161f598dcd1e7a9e281d6b14241d29cf891c92f1f71c4f95081bfa5e071bf02e491bcad3701b5611741ab0bdc01a69146e19f1e19919cec22119adf713191da05119056fde18d249fc182316f117beeb921783eafc175364fb16d70eee168f19c116410bfc15ecdf7b15b7a10e158a5a4a155b231b14e4c6381472a59a146bfc30144d75e413e03d40
  | 8, 2 => 0x3878e26b3842a06a38334b8d382406ff379bce513758d8c13740a3f836c21e2336703f89360b263135becfe0351f4ba5351f28e73517af4534a6bbf3348ca959346d47b63464a5e433fa8a6f33e46e5233dd33093380ffa732d3b4783271372f32624d2e326090e2321af59831b11721315b8c383158e5f730f8a76830e2f8b830dfb2f830be633530ba657c30672346304d10ac2fed1c872fa0f73f2eeb9d9e2ee480802ecb0af82e5e87332d9c2f0a2d9095e52d8fa4172d894d6e2d194d4a2d137bb42cfa0dc62c54b4db2b57d14a2b18875c2adb030f2ad765462a92cbe42a8c93c12a6571862a4b17672a23fcd82a134ad929cf964b29a94a66299e18fb
  | 8, 3 => 0x4c39fd774c3413564beff0934b846afa4b7de2204ad6c4c94a09aeb24982a83a48ecdfec48c49ed04881287347fe851e47af64b847aa86504795521e4747e7a847311ff746a00c7e462e36a1460f732745f6b3fe45d30e8d454ab35b453a4809451c491b451b37f9451304ac44618ebc4424224d43b590c3438943f4431145a4423aaae84210a9cf41f4466341bedf3841579f7d413f3aa6412b806d4129e34b40bb7374401c24793fa2db913f6bf1183f565a033f3c68383ee651823ed3e4373eb9d19d3ea9d6383e70b6583d6725923d5acb853ceb48163c47a3c83bef7fd43b860e3b3b6409d339def1f9394fb8b4392c4c5d39278ce53918c5e238b59803
  | 8, 4 => 0x6256236e6182ff096170563461437d3a6035215e5fe8db155fdbcaf95f9c88fb5f2c42f95f09e6af5ed814615ec4e5225e46c38d5e39d9dc5e10b92b5d85382e5d220a4f5d10b1c75ccd19515c6d87de5c2fe5c95c2d37a15b9c324c5b104e755abc8ed05aaf22835a659f51595bcad859287c4758afec955759a0dd5709eed656cab3625627727b55b5695755b0691a55802c59555817c9551c322b551bf51d5464510053af9a6d53945c03536d36bc53580fea52f4ce4052bb119b5287781551b693ab5148bef550da059f5024b8534fd860234f7b8cff4f3dc68f4f2eb7bd4f23b3f54f18773d4ef8d9b44e0283ef4d8b8bdc4d54562f4d2c78994c976bcf
  | 8, 5 => 0x7b0410d47a5260d579eed83c79e4cdcf799058d5796de2c7781bbe8877fa70a87761408c7718055977039448762e03057610422375ae762f75a3384474a1af3c744d5e017433b9e773f2d57473d6544573c806ee739aba4d73314958731551ac712eded371246430709007b3702538916ffad4406ecdba586ec6e9996e9f6f316e6463096def1a866ddf9bf86ddf391b6dc9ac696d7021b16ca5b7746c7230226c64739d6be59fe46bd100ab6bc50eb06ba28d866b6945db6aad1ab569df908669a020e9698745fb6921447668cac957689a8b9367c3833566a00faf6660b8af6633c4bb65c297b665a3f96a65a071736597e3846589e6d0648b31c76388f31c
  | 8, 6 => 0x90f3b9b090ccaa0190bff9e990bb5efa90541a4f903a07b59016997d8d0644538cf5db518c711cae8c39ef2c8c2c63ac8c27b2438bd8affb8bd5dd3d8b46ae338b313f378abc432d8a98fbfa8a80765f8a59084f8a4cadd08a2e6d01890870db88f3d1a288d9bf0888c0da10887fc317878f7c00873abcfc873a781286f6d099867a875885f394f385a5fba6846c584a84554d61843c7a358429fe238389f4fc8379858d8338b34d832de156831979238269d182823aeeab81609163815e91d780ffc97880bf2f297ee8f9c37ee6df907e29b6107e29734e7dbe67387d6c23487d64fb7a7cc55b347c6652a27be7163e7be224367b71e4607b6994847b4f81ea
  | 8, 7 => 0xaf056e46aed3962eae9e95c5ae5f719fae3c991badeac070adb40031ada8e087acf61d51ac857047abd6dc81aba938e9aba72f48aa83b7faa990779ba9167427a8d9d6f5a8a06769a7a52599a7a34756a6b6a45ca69ea38aa693bdeea6132c8fa5131d6fa4dddfcfa4d49b60a46d1040a35d48d6a2dc573ea22ad984a1798e48a1227608a0c06308a0580e3aa01ea3699fdffdca9f7083209ee876949eb37de09e80c2f39d7dd3be9d5b548d9c8387569c702a6a9b3bcf879af4a6149ac5a49b9a89a54c9a412a469a24df759a1ae87b98ede31198a02c3398204296980b978697a08bf0971b78fa95b644f094a40e8993ef512a92251e7691f25778913ca0a8
  | 8, 8 => 0xcd75390ecd3d5fe9cd1d64afcce12fcccbfcd68ccbd296edcb64243acb56f0a8caa8a944ca247a61c95ae30ec8ddcc02c8056c20c78ef939c749d4ecc5abd254c5a4c6f9c4c3a943c4724e40c42f1e97c3b68ee5c39c7c4bc397ce49c25b793ec24a4dcbc21e08d8c1c7c6d9c16ff612c0b1d38bc068b8e9c01f313fbf6ba5fcbe9151c1bdfb7090bd29a123bceb6dddbc61b383bc234ea6bb892955baf6b536ba7e2584ba6412eab91fb8a3b917cd8fb8a6039ab7f3667ab777c4cfb7304f88b6ec6992b6e81122b6b87180b6ad522db63c66bbb5ae34cbb5092934b4c678f3b36f1e86b3294770b2eae545b2de2e72b12b8a76b0ba412eb011af5cafe6373a
  | 8, 9 => 0xee936416ee573222ee4e9137ee40ed3bec06ed34eb9773f1eb6e52dfea5ac554ea1cb7a9e89b55bce86b9dcae7d9c208e7b46f4be7ab06f8e7a23e5ee6351d4ae60659a2e5b3348ae5439b84e4ee52bee48b24f7e3db6be9e267e2dce234d57ce227e5b4e152439de05891e7dff6d8e6df7e4a35df632782df333469deea97d0ded08536de1a2cf5dd836026dcdb46dbdc3c4b8bdbed03a1db9cc1d4da970d0fda3bba91da117184d92f797bd8bf007fd8a058a1d7575791d7244ef1d64c5e49d6324223d5d1d8d7d54d50f2d513ef94d4289873d422d79ed303e22ad170931fd134612bd0a58c92d0343197cfa4cb5dcf7e006acf2a06eaceb0de56ce984a8a
  | 8, 10 => 0xff8781e4fea82cddfe751494fe1aa226fd4ed672fd23babefc53be82fbb7c077fba678c4fb8c9ad2faea3f8cfa2e214ffa0c665bf9073b8ff7705476f5fca222f5d284e5f589f083f55a9b77f4ea3e47f43ab31cf3a764faf2d80fa1f2cdd8a2f1b3c92ff10c4031ef56e089eeeb9debee9ef714
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe227e5b4dec9a6b6dac79d07d54d50f2cd3d5fe9cbc2a3a1c2f82f95b777c4cfac905a35aa83b7faa11191f49983301d90a7af9c904481bd867a8758823aeeab7be7163e6992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d93785158a5a4a12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0fffff0f0fffff0f0fffff0f0fffffffffffffff00ff00ffffffffff00ff00ffffffff80808080ffffffff80808080fff00000fff00000fff00000fff00000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00000088000000f0f00000f0f00000f0f00000f0f00000ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffff0000ffff0000ffff000080800000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff000088880000ff00ff00ff00ff00ff00ff00ff00ff00cccccccccccccccc8888888888888888ff00ff00ff00ff00ff000000ff00000088888888888888888888888888888888
  | 0, 2 => 0xffff000088880000ffff000088880000f0f08080f0f08080f0f08080f0f08080f0f0f000f0f0f000f0f0f000f0f0f000ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffff0000f0f00000ffff0000f0f00000ffffffff00000000f0f0f0f000000000ffff0000ffff0000ffff0000aaaa0000
  | 0, 3 => 0x888888888888888888880000888800000000000000000000ffffffffffffffffffff0000ffff0000ffff0000ffff000080f080f080f080f080f080f080f080f000ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000fffffffff0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 0, 4 => 0xffff808080808080ffff808080808080ffff0000ffff0000ffff000088880000cccccccc88888888cccccccc88888888ff00ff00ff00ff00ff00ff0088008800c0c0c0c0c0c0c0c08080808080808080aaaaaaaa88888888aaaaaaaa88888888ffffffffffffffffffff00000000000088008800880088008800880088008800
  | 0, 5 => 0x80808080808080808080808080808080ffffffffffff0000ffffffff888800008080000080800000808000008080000077777777777777777777777777777777ffffffff88008800ffffffff88008800a0a0a0a080808080a0a0a0a080808080ffffffff80800000ffffffff80800000ffff000000000000ffff000000000000
  | 0, 6 => 0xffff0000f8f80000ffff00008888000088888888808080808888888880808080ffff0000aaaa0000ffff000088880000ff00ff00ff00ff0000ff00ff00ff00ff88880000888800008888000088880000aaaaaaaa88888888aaaa888888888888ffffffffffffffff8080000080800000ffffffff000000008888888800000000
  | 0, 7 => 0xffff000080800000ffff000080800000ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ffff0fff0fff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ff000000cc000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80f0000080f0000080f0000080f000000000ffff7777ffff0000ffff7777ffff
  | 0, 8 => 0xffffffffffffffff8888888888888888ff0000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff00ff00cc00cc00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a07f0f7f0f7f0f7f0f7f0f7f0f7f0f7f0fffffffff0000000000000000ffffffffffffffff00000000fffff0f000000000ff00ff00ff00ff00f000f000f000f000
  | 0, 9 => 0xff00ff00ff00ff00ff00f000ff00f000ffffffff88888888ffffffff88888888f0f0f0f0f0f0f0f0f0f0f0f080808080ffffffff00000000ffff888800000000ffff0000ffff0000888800008888000088888888888888888080808080808080ffffffff000000000000000000000000fff00000f0f00000fff00000f0f00000
  | 0, 10 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffffffffffffffff8800880088008800ffff0000f0f00000ffff0000808000000000ffff0000ffff0000ffff7777ffffffffffffffffffff8080808080808080f0f0f0f0f0f00000f0f00000f0f00000ffffffffff00ff00ffffffff88008800ffffffff88880000ffffffff88880000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff00008888888888880000fffffffff000f000fffffffff000f0000000ffff0000ffff0000ffff0000ffffff00ff0000ff00ffff00ff0000ff00ff8080ffff8080ffff8080ffff8080ffff000fffff0f0fffff000fffff0f0ffffff0f0f0f0f0f00000f0f0f0f0f0f00000
  | 0, 12 => 0xfffff0f088888080fffff0f088888080f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000ffff00000000ffff0000ffffff00ff00ff00ff008800880088008800f0f0f0f080808080f0f0f0f080808080fffffffff0f00000f0f00000f0f00000000fffff000fffff000fffff000fffffff00000088000000ff00000088000000
  | 0, 13 => 0xf0f00000f0f00000f0f0000080800000ffff000088000000ffff000088000000ffffffff88888888ffff000088880000f00ff00ff00ff00ff00ff00ff00ff00fffff0000f8f80000ffff0000f8f80000ffff0000f0f00000fff00000f0f0000000ff00ff00ff00ff00ffffff00ffffffffff0000ffff0000ffff000088000000
  | 0, 14 => 0xffff0000cccc0000ffff0000cccc0000aaaa0000aaaa0000aaaa0000aaaa000088008800880088008800000088000000f0f0f0f0f0f0f0f0808080808080808080f0808080f0808080f0808080f08080f0f0f0f0f0f08080f0f0f0f0f0f0808000000000ffffffff0000ffffffffffffffffffff88888888ffff888888888888
  | 0, 15 => 0x88880000808000008888000080800000ff00ff0000000000ff00ff000000000088888888888800008888888888880000ffffffffffff0000ffffffffffff0000ffffffff8888ffffffffffff8888fffff000f000f000f000f000f000f000f000aaaaaaaaaaaaaaaa8888888888888888cccccccccccccccccccccccccccccccc
  | 1, 0 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaffffaaaaffff8888cccc8888cccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cffff0000aa000000ffff0000aa000000ffffffffffffffff70707070707070700000000000000000777777777777777788f888f888f888f888f888f888f888f800000000555555553333333377777777
  | 1, 1 => 0xffffffffffffffffffffffff88888888ffffffff888888888888888888888888ffffffffaaaaaaaacccccccc88888888cccccccccccccccccccccccc88888888ffffcccc00000000ffffcccc00000000ffffffff00000000ffffffff77777777fffffffff0f00000fffffffff0f00000ff000000ff000000ff000000ff000000
  | 1, 2 => 0x8f8f8f8f8f8f8f8f8888888888888888fffffffff0f0f0f0fffffffff0f0f0f0ffffffffff88ff88ffffffff88888888ff00ff00ff00ff00ff00ff00aa00aa00f0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff88888888888888888888ffffffffffffffffffff0000ffff00008888888888888888ffffffff88888888
  | 1, 3 => 0x7777ffff7777ffffffffffffffffffff888800008888000000000000000000007777000077770000ffffffffaaaaaaaa8888888888888888ffff8888ffff88888888888888888888c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaaffff0000aaaa0000
  | 1, 4 => 0xff00ff00ff00ff00cc00cc00cc00cc00ffff0000ffff0000ffff0000cccc0000ffffff00ffffff0088888800888888008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8fa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffff88888888f8f8f8f8888888888a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ac8c8c8c8c8c8c8c88888888888888888
  | 1, 5 => 0xffffff00ffffff00ffffff00ffffff0000007777777777770000777777777777ffffffff00000000ffffaaaa00000000ff00ffffff00ff00ff00ffffff00ff0000000000777777770000000077777777fff8fff8fff8fff88888888888888888ffffffffffffffffaaaaaaaa8888888800000000888888880000000088888888
  | 1, 6 => 0xf0f0f0f000000000f0f0f0f000000000000000000f0f0f0f000000000f0f0f0fffffffffffffffffff000000ff00000088ff88ff88ff88ff88ff88ff88ff88ff888880808888808088888080888880808888dddd8888dddd8888dddd8888ddddffffffffaaaa0000cccccccc88880000ffffffff00000000ff00ff0000000000
  | 1, 7 => 0xf0f00000f0f00000f0f00000f0f0000ffff0000aaaa0000ffff0000aaaa0000f0f0fffff0f0fffff0f0fffff0f0fffffff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffffff0000aaaaaaaaaaaa0000ffff0000fcfc0000ffff0000fcfc0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c08888aaaa8888aaaa8888aaaa8888aaaa
  | 1, 8 => 0xfffff8f888888888fffff8f888888888ffffffffff00ff00ff00ff00ff00ff00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0ffffffffffffffffffffffffccccccccaaaaaaaaaaaaaaaaaaaaaaaa88888888f0f0f0f0f0f0fffff0f0f0f0f0f0ffff8f888f888f888f888f888f888f888f888c8c88888c8c88888c8c88888c8c8888
  | 1, 9 => 0xff00f000ff00f000ff00f000ff00f000aaffaaff88cc88ccaaffaaff88cc88ccffff0000fcfc0000ffff0000cccc0000ffff888888888888ffff8888888888888888888888ff88ff8888888888ff88ffffff0000f0f00000ffff0000c0c00000ffffffffcccccccca0a0a0a080808080f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 1, 10 => 0x8888aaaa8888aaaa8888888888888888ff00ffffff00ffff0000ffff0000ffffffff0000cccc0000aaaa000088880000fffa0000fffa0000fffa0000fffa0000ffffffffffff0000ffff0000ffff0000ffffffff8888ccccffffffff8888ccccfff0fff000000000fff0fff000000000ffffccccffffcccc8888888888888888
  | 1, 11 => 0xfff0fff0ff00ff00fff0fff0ff00ff00ffffff8888888888ffffff8888888888ccccffffccccffff8888ffff8888ffffffff880088008800ffff880088008800fffffffffff0fff00000000000000000888088808880888088808880888088800000ffff000000000000ffff000000008888ffff888888888888ffff88888888
  | 1, 12 => 0xffffffffaaaaaaaaffffffff88888888ffffffffffffffffccccccccccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c088888888888888888800880088008800ffffffff00000000ffffffff88888888ffffffffffffffffffff0000aaaa0000ffffffffaaaa0000ffffffffaaaa0000f8f8f8f8f8f8f8f88888888888888888
  | 1, 13 => 0x77ff77ff77ff77ffa0f00000a0f00000a0f00000a0f000000000000000000000888888888888888800000000555555550000000077777777888888ff888888ff888888ff888888ffffffffffffff8888ffffffffffff8888ffffffff88aa88aaffffffff88aa88aa77770000777700007777000077770000
  | 1, 14 => 0xff00ff0088008800ff00ff0088008800ffffffffcccccccc0000000000000000ffffffff88008800880088008800880000000000000000000000000077777777ffffffffaaaaaaaaffffffffaaaaaaaaa8a8a8a888888888a8a8a8a888888888000f000f00ff00ff000f000f00ff00ff88888800888888008888880088888800
  | 1, 15 => 0x88aa88aa88aa88aa88aa88aa88aa88aa8888ffff8888ffff8888ffff8888ffffffff0000ffff0000cccc000088880000000f000f0f0f0f0f000f000f0f0f0f0f77777777777777777700770077007700888f888f888f888f888f888f888f888faa00aa00aa00aa00aa00aa00aa00aa00cc00cc00cc00cc00cc00cc00cc00cc00
  | 2, 0 => 0x88888f8f88888f8f88888f8f88888f8fffffffff77007700ffffffff770077008888aa888888aa888888aa888888aa88ffffffffffffffffcc00cc00cc00cc00ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffccccccccffffffff88888888ffffccccccccccccffff88888888888800000000808080800000000080808080
  | 2, 1 => 0xffffffffffffffff8888ffff8888ffff70707070707070707070707070707070cccccccccccccccccccc0000cccc0000ffffffff88888888f0f0f0f080808080ffffffffffffffffff88ff8888888888f0f0fffff0f0f0f0f0f0fffff0f0f0f0ffff000fffff000fffff000fffff000faaaaaaaa8888aaaaaaaaaaaa8888aaaa
  | 2, 2 => 0xffff0000ffff0000aaaa0000aaaa0000fff0ff00fff0ff00f0f00000f0f00000ffff0f0fffff0f0fffff0000ffff0000f0f0f0f0f0f0f0f0f0f08080f0f08080fff8fff888888888fff8fff888888888ffffffffff00ff008888888888008800ffff0000ffff0000ffff000000000000000000ff000000ff000000ff000000ff
  | 2, 3 => 0xfffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000aaaaaaaa00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a088888888cccccccc8888888888888888ff88ff8888888888ff88ff8888888888aaaaffff8888ffffaaaaffff8888ffff88ff88ff8888888888ff88ff8888888888888888880088008888888888008800
  | 2, 4 => 0xffffffffffff8888ffffffff88888888ccffccffccffccff88aa88aa88aa88aa000000000000000055555555777777777700770077007700770077007700770088888888888888888f8f8f8f8f8f8f8fccccffff8888aaaaccccffff8888aaaaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00000000000ff00ff00000000ffffffff
  | 2, 5 => 0x8888aaaa888888888888aaaa88888888ffff0000ffff0000ffff0000c0c0000088ff000088ff000088ff000088ff0000ccffccff88aa88aaccffccff88aa88aaff00ff00ff00ff00ff00ffffff00fffff0f0f0f0f0f0f0f0f0f00000f0f00000000000ff000000ff0000ffff0000fffff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
  | 2, 6 => 0xf0f0fffff0f0fffff0f0f0f0f0f0f0f088cc88cc88cc88cc88cc88cc88cc88ccffffffffffffffff88aa88aa88aa88aaffff0000f0f00000f0f00000f0f00000ffffff00ffffff00ffff0000ffff0000f0f0f000f0f0f000f0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff00000000ffffcccc00000000
  | 2, 7 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa8800ffff8800ffff8800ffff8800fffffffff0f0ccccc0c0fffff0f0ccccc0c0000f000f000f000f000f000f000f000ff8f8f8f888888888f8f8f8f8888888880000ffff0000ffff0000ffff3333ffffffffffffc0c00000ffffffffc0c00000
  | 2, 8 => 0xfffff0f000000000fffff0f000000000ffffffff88888888000000000000000088888888880088008800880088008800ffffffff00000000fff0fff000000000ffffffffff00ff00ffffffff000000008888ff888888ff888888ff888888ff88ffffffffccccccccffffffffcccccccc77777777770077007777777777007700
  | 2, 9 => 0xaa88aa88aa88aa888888888888888888ffffc0c0c0c0c0c0ffffc0c0c0c0c0c0a0f0a0a0a0f0a0a0a0f0a0a0a0f0a0a088888888888800008888000088880000ffffffffa0a0a0a0cccccccc808080808f8f88888f8f88888f8f88888f8f8888aaaaaaaaaaaaaaaa8888aaaa8888aaaa88ff888888ff888888ff888888ff8888
  | 2, 10 => 0xffffffffffffff00ffff0000ffff000000ff00ff00ff00ff00ff000000ff000080808888808088888080888880808888ff88ff88ff88ff888888888888888888aaaaaaaaaaaaaaaaaaaa0000aaaa000088888888ffffffff8888888888888888cc00cc00cc00cc008800880088008800ffffffffffffffff0000000077777777
  | 2, 11 => 0xffffffffffffffffffffffff8800880000000000777700000000000077770000cccc0000cccc0000cccc0000cccc0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffff000000000000000000aaaa8888aaaa88888888888888888888fffffffff8f8f8f8ffffffff88888888cccccccc888888888888888888888888
  | 2, 12 => 0xf0f0f0f0f0f0f0f0000000000000000088ff88ff88ff88ff8888888888888888ffffffffffff0000ffffffffaaaa0000ffffffffaa00aa00cccccccc88008800777777777070707077777777707070708f8f00008f8f00008f8f00008f8f0000ffffffffffffffffff00ff0000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 2, 13 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffaaaa888888888888aaaa888888888888fffff0f0fffff0f0fffff0f0fffff0f000000000888800000000000088880000ffffffff808080808080808080808080ffffffffffffffff8a8a8a8a8a8a8a8a0000ffff5555ffff0000ffff5555ffff00000000000000000f0f0f0f0f0f0f0f
  | 2, 14 => 0x555555555555555555555555555555550000000000ff00ff0000000000ff00ff33333333333333333333333333333333f0f00000f0f00000f0f00000c0c0000088888888808080808080808080808080cfcfcfcfcfcfcfcf8a8a8a8a8a8a8a8a77707770777077707770777077707770aaaaffff8888ccccaaaaffff8888cccc
  | 2, 15 => 0x88000000880000008800000088000000ffffffffffffffff8888cccc8888cccc8f008f008f008f008f008f008f008f00fff0fff0fff0fff0000000000000000000000000000000000000ffff0000ffffc0c00000c0c00000c0c00000c0c000005f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0fafafafaf8c8c8c8cafafafaf8c8c8c8c
  | 3, 0 => 0xff00ff00ff00ff00ff008800ff008800cc00cc0088008800cc00cc00880088000000ffff0f0fffff0000ffff0f0fffff8888ffff8888ffff8888888888888888ffff0000fafa0000ffff0000fafa0000888888888f8f8f8f888888888f8f8f8f77777777777700007777777777770000000000007777ffff000000007777ffff
  | 3, 1 => 0xffff0000ffff0000ffff0000aa0000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0afffffffff0f0f0f0fff0fff0f0f0f0f0ffff8888ffff8888ffff8888ffff8888a0a00000a0a00000a0a00000a0a00000777777007777770077777700777777008888a8a88888a8a88888a8a88888a8a8ffffff0088888800ffffff0088888800
  | 3, 2 => 0xffff000000000000ffffffffffffffffffff7700770077007700ffffffffc0c0c0c0ffffffffc0c0c0c0ffffccccaaaa8888cccccccc88888888ffffffffaaaaaaaacccc0000888800000000ff000000ff000000ff000000ff00ccccffffccccffff8888aaaa8888aaaafffffffffffffffffffff0f0fffff0f0
  | 3, 3 => 0x7f7f7f7f7f7f7f7fffff0000ffff0000cccc0000cccc0000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3cc88cc8888888888cc88cc8888888888ffff888800000000ffff88880000000077777777777777777070707070707070ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 3, 4 => 0x8800880088008800ffffffffffffffffff88ff88ff88ff88ff00ff00ffffffff00000000ffffffffffffffffccccccccaa00aa0088008800ffffffffccccccccffffccccccccccccffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffff88888888ff88ff8888888888
  | 3, 5 => 0xffffffff8888000088880000888800000000000000000000ffffffff88888888ffff0000c0c00000ffff0000c0c00000ffffffff00000000ffffffff0000ffff8888f8f88888f8f88888f8f88888f8f80000000000000000ffff0000ffff0000000000007f7f7f7f000000007f7f7f7fffffffffff88ff88ffffffffff88ff88
  | 3, 6 => 0xffffffffff00ff0000000000000000008f8f8f8f888888888f8f8f8f888888880000000000000000cccccccc88888888ffffccccffff8888cccccccc88888888fffffffff0f0f0f00000000000000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0fffff8f8fffff8f88888888888888888ffffffff0000ff00ffffffff0000ff00
  | 3, 7 => 0xffffffff8a8a8a8affffffff8a8a8a8a888888888888ffff888888888888fffffffffffff8f8f8f888888888888888888080f0f08080f0f08080f0f08080f0f0ffffffffffff0000000000000000000000000000ffffffff0000000088888888fffff0f0fffff0f08888808088888080fff80000fff80000fff80000fff80000
  | 3, 8 => 0xcccc0000cccc0000cccc000088880000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffffffff0fff0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0888888888888888888ff88ff88ff88ff88008888880088888800888888008888fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff00000000ffffff0000000000
  | 3, 9 => 0xffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffffffffff88880000aa00aa00aa00aa00aa000000aa000000000000000000000000ff00ff00ff00ff0000000077ff77ff0000000077ff77fffff0fff088808880fff0fff0888088800f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 3, 10 => 0xffffffff70707070ffffffff707070700f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffff88888888ff00ff0088008800fff0fff0fff0fff088808880888088800f0f08080f0f08080f0f08080f0f0808ffffff88ffffff8888888888888888888888888888888888cccccccc88888888ffffffff88888888aaaaaaaa88888888
  | 3, 11 => 0xffff0000fff00000ffff0000fff00000ffff0000ffff00008800000088000000fffffffff0f0f0f08888888880808080ffff0000ffff0f0fffff0000ffff0f0f000000000f0f0f0f0f0f0f0f0f0f0f0fffff8888ffff8888000000000000000000000000ffffffff00000000ffff000077777070777770707777707077777070
  | 3, 12 => 0xffff0000ffff0000ffff0000f0f00000fff00000fff00000f0f00000f0f000000000000000ff00ff00ff00ff00ff00ffffffccccccccccccaaaa888888888888fff0ff00f0f00000fff0ff00f0f00000000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffffffffffffff888888888888
  | 3, 13 => 0xffff0000ffff7777ffff7777ffffffff8080ffff80808080808080808080ffff8800ffff88008800880088008800000f000f000f000f0f0f0f0f0f0f0f0f77777777777777777777000077770000fffffffffffffffff0f0f0f080808080fffffffff0f0f0f0ffffffff80808080f0f0f7f7f0f0f7f7f0f0f7f7f0f0f7f7
  | 3, 14 => 0x88888888888888888888ffff8888ffffaaaa000088880000aaaa000088880000ffffffffff88ff888888888888888888ffff0000888800008888000088880000ffffffffffffffff7777000077770000ffffffffffffffffff00ff0088008800fffffffff8f8f8f8fffffffff8f8f8f888800000888000008880000088800000
  | 3, 15 => 0xfffffffffffffffff8f8f8f8f8f8f8f8fffffffffffffffff0f00000f0f00000ffffffffffffffff00000000888888880000777700007777777777777777777700000000777777777777777777777777ffffaaaa88888888ffffaaaa88888888ffffffff77770000ffffffff77770000ffffffff0000ffff0000ffff0000ffff
  | 4, 0 => 0xffffffffffffffffffffffff80808080ffffffffff00ff00fff0fff0ff00ff000f0f0f000f0f0f000f0f0f000f0f0f00ffffccccffffcccc0000000000000000ffffffffffffffffffff8888ffff8888000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffff
  | 4, 1 => 0xffff0000ff000000ffff0000ff000000000000008800880000000000880088000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0ffffff00ffffff0000000000000000008800ff008800ff008800ff008800ff0000000f0f00000f0f00000f0f00000f0ffffffffffffffffff8f8f8f888888888
  | 4, 2 => 0xffffffffccccccccccccccccccccccccaaaaffffaaaaffffaaaaffffaaaaffffccccffffccccffffccccffffccccffffff88ff88ff88ff88ff88ff88ff88ff88fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0000ffff00008080000080800000ffff8888ffff8888ffff888888888888ffff0000ffff0000ff000000ff000000
  | 4, 3 => 0xafafafafafafafafafafafafafafafafff00ff00aa00aa00ff00ff00aa00aa00ccffccffccffccffccffccffccffccfff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8afaf0000afaf0000afaf0000afaf0000cfcfcfcfcccccccccfcfcfcfcccccccc00000000000000003333ffff3333ffffffffffffffffffffcccc0000cccc0000
  | 4, 4 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00ccff0000ccff0000ccff0000ccff00008888cccc8888cccc8888cccc8888ccccffffffffffffffffffffccccffffcccc00000000000000005555555555555555aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb00000000333333330000000033333333ffffccccffffccccffffccccffffcccc
  | 4, 5 => 0x33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffcc0000000000000000ccccccccccccccccfffffafafffffafafffffafafffffafaffaaffaaffaaffaaffaaffaaffaaffaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000000000000000ff00ff00ff00ff00
  | 4, 6 => 0xffffccccccccccccffffccccccccccccffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffc0c0ffffc0c0c0c0c0c0c0c0c0c000000000555555550000000055555555ffffffffffffffffffccffccccccccccaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffccccffffcccccccccccccccccccccccccccccccc0000cccc0000cccc0000
  | 4, 7 => 0x5555000055550000555500005555ffffffffffff0000ffffffffcccc0000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffffffffffaaffaaffaaffaaffffffffaa00aa00aa00aa00aa00aa0055505550555055505550555055505550cccccc00cccccc00cccccc00cccccc0000000000000000005f5f5f5f5f5f5f5f
  | 4, 8 => 0xaaaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaa00aa00ffffffffaa00aa00ffffaa00ffffaa00aa00aa00aa00aa0000000000cccc000000000000cccc0000fffffffffffffffff0f0f0f0c0c0c0c0ffffffffffffffffaaaa0000aaaa0000ff00ff00ff00ff00aa00aa00aa00aa00
  | 4, 9 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaafff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffffffaaaaffffffffffffaaaa00ff00ff00ff00ff000000000000000000000000000000003333333333333333ffff0000cccc0000cccc0000cccc000000000000cccccccc00000000cccccccc00000000aaaaaaaa00000000aaaaaaaa
  | 4, 10 => 0x5555555555555555444444444444444400000000ffffffff0000000000000000ffffffffccccffffffffffffccccffffffffaaaaffffaaaaffffaaaaffffaaaaaa00ffffaa00ffffaa00ffffaa00ffffffffffffffffff00ffffffffffffff00ffffffffcccc0000ffffffffcccc0000ffffffffffffffffaa00aa00aa00aa00
  | 4, 11 => 0xffff0000ffff3333ffff3333ffff00000000f0f0f0f000000000f0f0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaa55555555444444445555555544444444cccc888888888888cccc888888888888cccc0000c0c00000cccc0000c0c00000ffffccccffffccccffffccccccccccccffffffffffffffffffccffccffccffcc
  | 4, 12 => 0xff00ff00ff00ff00ff00aa00ff00aa00ffccffccffccffccccccccccccccccccfffffff0fffffff0fffffff0fffffff0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffcc00cc00cc00ffffcc00cc00cc00ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a055550000555500005555000055550000
  | 4, 13 => 0x50505050505050505050505050505050cccccccccccc0000cccccccccccc000033333030333330303333303033333030ffffffff00000000ffffffff55555555ff00ff00cc00cc00ff00ff00cc00cc00fffffffffafafafafffffffffafafafa55005500550055005500550055005500afafaaaaafafaaaaafafaaaaafafaaaa
  | 4, 14 => 0xfffffffff0f0f0f0ccccccccc0c0c0c0aaa00000aaa00000aaa00000aaa00000ffffffffffaaffaaffffffffffaaffaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0fffffffff0f0f0f0ffffffffc0c0c0c0ffccffccffccffccffccffccffccffcc33330000333300003333000033330000ccccccccddddddddccccccccdddddddd
  | 4, 15 => 0x33333333333333333030303030303030ffffffff33330000ffffffff33330000aaaaaaaaaaaaaaaaaa00aa00aa00aa00fafafafafafafafafafafafafafafafaddddccccddddccccddddccccddddcccc55555555505050505555555550505050ffffffffffffccccffffffffccccccccffffffffccccccccaaaaaaaa88888888
  | 5, 0 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c033003300330033003300330033003300aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffff33003300ffffffff33003300fcfcfcfcfcfcfcfcccccccccccccccccffffff00ff00ff00ffffff00ff00ff00ffffffff00000000cccccccc00000000ffffffffffccffccffffffffcccccccc
  | 5, 1 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa000000005f5f5f5f000000005f5f5f5fc0c0ccccc0c0ccccc0c0ccccc0c0ccccfafafafafafafafaaaaaaaaaaaaaaaaa555555555555555555005500550055005555555555005500555555555500550000000000ffffffff00000000aaaaaaaaffff0000ffff0000a0a00000a0a00000
  | 5, 2 => 0xffffffffcccccccc0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00005555000055555555555555555555ffffffffffffffff000000003333333300000000000000003333000033330000ccccccccccccccccccccffffccccffff0000000000000000ffffffff0000000000ff000000ff000000ff000000ff0000
  | 5, 3 => 0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffffffffffffffff00003030303030303030303030303030303000000000ff00ff0000000000ff00ff000f0f0f0f0f0f0f0f0000000000000000ffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffa0a0a0a0ffffffffa0a0a0a0
  | 5, 4 => 0xf0f0f0f000000000f0f0f0f00000000ffffff0000000000ffffff000000000000000000000000000000000055555555ffffffffc0c0c0c0c0c0c0c0c0c0c0c0ffffffff50505050ffffffff5050505000000000333300000000000033330000fffffffffcfcfcfcffffffffccccccccffffffffaaaaaaaaeeeeeeeeaaaaaaaa
  | 5, 5 => 0xffffffffffffffffffffffffaa00aa00fff0fff0ccc0ccc0fff0fff0ccc0ccc0cccccccccccccccccc00cc00cc00cc00ccccccccccffccffccccccccccffccfffffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000aaffaaffaaffaaffaaffaaffaaffaaffcccccfcfcccccfcfcccccfcfcccccfcf
  | 5, 6 => 0xfffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffffff00aaaaaa00ffffff00aaaaaa00ffffffffff00ff00cccccccccc00cc00fffffffffffffffffcfcfcfcfcfcfcfcccccffffccccffffccccccccccccccccffffffffffffffffffffffffc0c0c0c000000000555555555555555555555555
  | 5, 7 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa00ffffffffffffffff00000000aaaaaaaaffffffffffffccccffffffffffffcccc00f000f000f000f000f000f000f000f0ccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaafffffffffcfcfcfcfffffffffcfcfcfcccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 5, 8 => 0xcc00ffffcc00ffffcc00ffffcc00ffffffffffffff00ff00ffffffffaa00aa00fffffffffffffffffcfcfcfcccccccccffffffffffffffffc0c00000c0c00000ffffff88ffffff88ffffff88ffffff88cccccccccc00cc00cccccccccc00cc00fffffffffffffffff000f000f000f000ffffffffffffffffcccccccc88888888
  | 5, 9 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffffccccccccfffff0f0fffff0f000000000000000000f000f000f000f000f000f000f000f00cc00cccccc00cccccc00cccccc00ccccffffff00ffffff00cccccc00cccccc00ffffaaaaffffaaaacccc8888cccc8888
  | 5, 10 => 0xc0c0ffffc0c0ffffc0c0ffffc0c0ffffffffffffffffffff3300330033003300aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0ccccccffccccccffccccccffccccccffffff0000cc000000ffff0000cc000000ffffffffffffffffffffffffcccc0000ccccccccccccccccddddddddddddddddfffafffafffafffafffafffafffafffa
  | 5, 11 => 0x33333333333333333333000033330000ffffffffffffffff303030303030303000000000aa00aa0000000000aa00aa00ffffffffffffffffffffff00ffffff00ccccccccccccccccffffffffccccccccccfcccfcccfcccfcccfcccfcccfcccfcfffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0
  | 5, 12 => 0xffffffffaaaaffffffffffffaaaafffff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffaaaaaaaaff00ff00aa00aa00fffff0f0fffff0f0ffff0000ffff0000ffffffffffaaffaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a000003333333333330000333333333333
  | 5, 13 => 0xffff0000ffff0000cc000000cc000000aaafaaafaaafaaafaaafaaafaaafaaaf00007777000077770000777700007777cfcccfcccfcccfcccfcccfcccfcccfcc00ff00ff0000000000ff00ff00000000cc000000cc000000cc000000cc000000ffffffffffffffffff00ff00aa00aa00fff8fff8fff8fff8fff8fff8fff8fff8
  | 5, 14 => 0xffffffffff000000ffffffffff000000aaff0000aaff0000aaff0000aaff00000000000033ff33ff0000000033ff33fffcfcfcfcccccccccfcfcfcfcccccccccffffffffffffffffaaaaffffaaaaffffcc00ff00cc00ff00cc00ff00cc00ff00ffffffccffffffccffffffccffffffccaaffaaffaaaaaaaaaaffaaffaaaaaaaa
  | 5, 15 => 0xccccddddccccddddccccddddccccddddaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffffff0000ffffffff00000000000000000000000055ff55ff55ff55fffffff000fffff000fffff000fffff000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffffffff3333000033330000ffffaaaacccc8888ffffaaaacccc8888
  | 6, 0 => 0xfff0fff0fff0fff0ff00ff00ff00ff00ccccccccffffffffccccccccccccccccffffff00ffff0000ffffff00ffff0000fffff8f8fffff8f8fffff8f8fffff8f800000000ffff000000000000ffff0000cccccccccccccccccfcfcfcfcfcfcfcfffffffffaaaaaaaa00000000000000000000000000000000f0f0f0f0f0f0f0f0
  | 6, 1 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaafffffffffffffffffffffafafafafafafafaffffffffffffffffffffccccccccccccffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000cccc0000cccc00008888000088880000fffffffffff0fff0fffffffffff0fff0ffffffffccccccccffff0000cccc0000
  | 6, 2 => 0xffffaaaa00000000ffffaaaa00000000fffff0f0ffff0000fffff0f0ffff0000ffffff00ffffff00ff00ff00ff00ff00af00af00af00af00af00af00af00af00fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffaaaa0000aaaa0000aaaa0000000000005555ffff000000005555ffff
  | 6, 3 => 0xffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffffffaaaaffffaaaacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffcfffcfffcfffcfffcfffcfffcfffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00003333000033330000333300003333fafafafaaaaaaaaafafafafaaaaaaaaaff00ff00ff00ff00ff00ff0000000000
  | 6, 4 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffcfcfffffcfcfffffcfcfffffcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180501000400c02004004
  | 5, 0, 0 => 0xc2102c010800060001702c01068005000030240107c0050001e0500b0040850001d0701b0680050000302c190200050001802c0d0200050000305c0b0580050000302415020005000140240d0201350001202c11020005000030400b03c005000030380b034005000030300b0040050000302401028005000030240801c005
  | 5, 0, 1 => 0x2b0a00b00400500c2802c010c40060002602c0d0c00050000402c2f0680050002e0a00b0340050001402c010b400500003024010b00050002b0480b034005000030100b0a8005000290a00b0040050000309c0b004005000030980b00400500003024010940050000307424004005000030100b08c0050001402c01088005
  | 5, 0, 2 => 0x30980d06c0050001e00c09004085000030fc0b0040050183e0980b034006000030740b0203d5000060141d0f0005000030ec010e80050000305c0b004005000030743906c0050000302c010e0005000030dc0b034005000030100b0d8005000030d40b004005000030740d0203450001402c010cc0050001402c010c8005
  | 5, 0, 3 => 0x30100b1280050003e074240344950000305c0b054005000031200b11c0050001e00c2602c0d5000031180d020005000030744511000500003098240340050001e00c1d0900d50000305c0b01c005000030744306c0050001d02c0d0204250004102c010200050000500c0402c00500003010400200050001e00c1d02c1c5
  | 5, 0, 4 => 0x30100b14c00500c2102c010b400600003074241340050001402c520200051443e0742403400600003024010cc005000500a00b0040050000313c010200050004e0500b0040050003e0980b034495000030744d06c005000031200b0200050183e0740b13400600014024010200050004c02c0d12c00500003024010b4005
  | 5, 0, 5 => 0x5d1381d0f0005000030300b0341350000302c1c1700050000305c0106c0050001d16c0d0200050000302c011680050000302c081640050000305c0b1600050003e0740b1344950182815c0102000600c2802c01158006000031540b034005000030980b1340050001e00c1d02c4d50000302c0d1500050001402c010bc005
  | 5, 0, 6 => 0x9004080680050004e00c090040050000600c040bc00500003040450340050001e00c1702c0150001e00c1d0701b5000030100d190005000030900d170005000030980b17c005000030100b18c0050003e0740b1880850000302c2f1840050000302c60004005000030742417c0050001402c0111c0050002802c0d178005
  | 5, 0, 7 => 0x3004081a40050001e00c0402c2f50001402c0107c005000031a00b0340050002602c0d0680050000302c4d1700050000319c0b0040050001d02c6602000500003024010bc0050001d0900d0680050001402c0d12c0050001402c010280050001402c0801c0050001402c010800050001d02c1c0680050000302c0d020655
  | 5, 0, 8 => 0x1402c580200050000b004081c4005000030701b170005000030480b18c005000700500b0040050001d02c4d068005000030980b1bc00500003024010200050001402c010b0005000031b80b004005000031b40b004005000030240111c0050001e00c4802c085000030746c020005000031ac0b18c005000031a80b020005
  | 5, 0, 9 => 0x30240108000500003024011d4005000030980b034005000030100b1d0005000030747306c005000140040806c0050000305c0b1c8005
  | 6, 0, 0 => 0x30740b0348000180000c2802c010b4006000030480b0347f0018000181d1f80d11c0060001d0f07a0201a001800138030740d06c0060000302c0d1f45c0018001f02802c0d1e40060007b00c1d02c0d001800138030743c1e80060000302c011e45c0018000740b0042506800600003024011e00800180000c7702c011d80060184e0f81d02c0d001c0000c1d0d40b034006
  | 6, 0, 1 => 0x224030745702c08001c00228030740b0340060003e0400b0347812588900c0b22001020007000030740b21c2f0018001f0280340806c006000030740b0348600180000c1d2145f06c006000032100b004780018000f80b03408170496000030740b034830018000740d0201b068006000030740b2085f00180000c010201b1700060001e00c1d02c0d0d980000c1d0348106c006
  | 6, 0, 2 => 0x960740b04408001800254030740b034006000032440b0205f04d80000c102500d1e0006000030100b0342f00180000c1d02c930200060000b0205f1701a00180000c1d02c0d248006000032440b0042c0018000789000c1d02c0d60008f00c1d0900d0018001380302c5f170006000030740b0048e00180000c1d02c8d17c0060001e00c1d02c0d2318001388b0740b034006
  | 6, 0, 3 => 0x30740b0343800180000c0b034821700060001e23c030740b035800078030740b034a160000302c0d2805c00180000c1d02c0d27c00600c2815c0b00408001c00078030740b0349e6000030740b0349d00180000c1d02c0d270006000030740b0049b00180000c0b03474170006000030749a2641b00180000c9802c011e0006000030740b0349700180000c0b0345a170006
  | 6, 0, 4 => 0x1e140030740b03580000c1d02c0d2a8006000030740b2a45f001800014030740d06c006000030741702c0d0018000ac030740b17c0060001d02c01068a800180000c04034a70e8006000a602c0d0e81a00180000c0b0348d170006000030740b034a500180000c1d02c011900060008f00c2602c0d00180000c0b034a41700060000302c011e0a300180000c1d02ca2034006
  | 6, 0, 5 => 0x4c0740b0344700180000c2802c010cc0060001d02c010b01a00180000c1d0f00b18c0060001d02c0d2cc1a00180000c1d02c0d2c8006000030740b034b10018000181d2c00d020006000032bc880040800180000c1d02c0d2b8006000ad0740b0340a001800078030740b0285f6000032b00d0205c0018000f81d02c0d2304960001e00c1d02c2017d80000c1d0341b2ac006
  | 6, 0, 6 => 0x2b00c0b0345c00180000cbe02c011e0006000030740b0045600180000c0b2f42017000600003074bc02c470018000740b034b80680060002802c0d1e0bb00180000cba02c0d020006000030744503c3a00180000c1002c0d2e40060000302c012e05c0018000740b2dc082d8006000031200b034080018060a057004780e80070000302cb500408001800078030740b034b46
  | 6, 0, 7 => 0x32440b160080018000780302c0d0805c60008f0f81d02c0d125800078030740d0881b60001d0500b0205f0018000740b110780680060001e00c1d02c7831580000c0b2f40a1700060001e0740b0344706980000c0b034a9170006000c400c1002c0d0018000740b034c3068006000030740b3080800180000c7702c01020006000030740b3045f00180000c1d02cc02fc006
  | 6, 0, 8 => 0x1d02ca117c1a00180000c3c0100b0bc006000030740b034cb00180000cca02c0d0e80060009600c0402c0800180000c1d0f00d190006000030740b034c900183e00c0b220010200070001d02cc80201a001800078030740b020bf60001e00c0b0340a171800138030740b320006000030740b11c0700180000cc70740b03400600003074c60343300180000c1d0945f06c006
  | 6, 0, 9 => 0x33500b0340800180000c0b1e03a164006000030480b0205f00180007803074090340860000334c0b0205f0018003480302c0d17000600096074d102c0800180000c1d02c0d3400060183e0740b0342f001c0000c0b33c01020006000030740b034ce00180000c1d0fc0b0340060004e00c1d0900d00180000ccd02c0d0e80060005d1381d02c0d00180000ccc0740b004006
  | 6, 0, 10 => 0x1e138030740b03580000c1d004b406c006000030342506c5c0018000500b03408170006000030980b0347800180000c0b034da1700060000302c01020d90018000740b2f408068006000032440b004790018001301d02c0d020006000030740b034d800180000c0b034d71700060000302c0d020d6001800138030740b2f4006000030740b034d500180000c0b0342d170006
  | 6, 0, 11 => 0x302c2f17c5c0018003842802c011e00060000302c0d3805c0018000787c0a00b0340860001e00c1d02c8517d80007803074df034086000033781d02c0d001800138030980b0340060001e0740b0340806980000c0b034dd17000600003074160201b00180000cdc0740b0340060001e00c0b004081718000745b034780e8006000030740b0340836d80000c910040806c006
  | 6, 0, 12 => 0xea00c1702c0d0018000740d0281b068006000030740b088bf0018003a4030740d06c006000030740b3a05f0018001f02802c58020006000e70740b0341a0018000740b1600806800600003024013983a00180000c7702ce50e80060001d0342006c1a00180000c0b034e41700060004e00c1d02c58001800078e300c1d02c0d60000600c880040800180000ce202c0d1e0136
  | 6, 0, 13 => 0x30740b034f40018003cc030740b2680060000302c0d3c85c00180000c0402c0d11c006000030740d020f100180000c0b034f01700060000600c1d0f02f00180000c1d02c0d3bc00600003074783b81b0018000749a0e81b0680060000302c0d3b45c00180000c1d02c0d3b00060000000c1d02c4d00140000c1d02c0d3ac006000030740b0344b00180000c1d02c1511c006
  | 6, 0, 14 => 0x1d0040806c1a00180000c0b034e81700060000302c0d08c5c0018000780500c1d02c0d60000302c010885c0018001f02802c0d1f40060001402c011e0f90018000740b0347d0680060004e00c1d0041b0018001041d02c0d02000600003024013e03a00180000c1d02cf717c0060001d02c011e41a00180000c1d02c0d2a4f66000030740b034f500180000c1d0b05f06c006
  | 6, 0, 15 => 0x3e0740b188780e980000c0d0b01b170006000034041d02c0d0018000740b0341a4000060004e00c6b02c0d00180000c1d3fc5f06c006000030740b3f85f00180000c1d02c0d3f4006000030480b034360018001381d02c5f068006000030740b020fc00180000c1d02c87020006000030740b034fb00180000c1d02c0d3e8006000030740b290bf001800078030740b034ab6
  | 6, 1, 0 => 0x10600c1d02c0d00180000c700740b03400600003244090340804d8000740b034a4068006000032980b0347900180000c0b035051700060001d02c0d2081a0018030a00b005040e80070001d02c0d2801a00180000c0402d030e8006000030100b034080018000500b004780e80060001d02c0d1d01a00180000c0b3dc0d1700060010200c1d02c5f00180000c0b2f401020006
  | 6, 1, 1 => 0x3024014343a00180000c1d05c0b0040060000302c0d0a85c0018002582b0740b0340060001d02c0d2341a00180000c1d02c0d430006000030400b1107800180000c1d42c0b0340060000302d0a0205c00180000c1d3180817c006000034240b034080018000181d1f8010200060008f00c1d02c4d00180000c0b035081700060001e00c1d02c2517d80000c1d02c0d41c006
  | 6, 1, 2 => 0x302cbd0945c00180000c1d02c0d4480060010200c0b0345c001800078030740d3b41b6000034440b0040800180000c88034084400060009102c0d0201a04d800138032440b034136000030740b2f42f00180000c0d3fc1b1700060000302c0d3f85c00180000c0b0350f1700060004e02c0d1701a00180000c0b0350e170006000030740f0e81b00180000cbe02c7801c006
  | 6, 1, 3 => 0x2b0740b0341a00180000c0b0351a170006000030740d11c1b001800078030740b058086000033180d0205c00180000c1d02c0d4640060001e00c9102c0102180000c1d0f07a11c0060000302c0d4605c0018000780302c0d0945c6000ad02c0d1e11700180000c1d1143a17c006000030740b4580800180000d1502c0d020006000030740b4504700180000c1d44c0b034006
  | 6, 1, 4 => 0x1e00c1d02c0d1298000781d02c0d0281a60001e00c1d0343306d80000c0b11c5f170006000030100b1e1210018000740b03408480006000030100b47c0800180000c1d1e45f06c0060001e0740b0342006980000c7702c01264006001020740b0351e00180000caf22015020006000030100b3991d0018000740b0351c0680060001d02c0d2a41a00180000c1d46c0b004006
  | 6, 1, 5 => 0x1d02c0d3681a001800078030740b0b05f60004e0741402c0d0018000f81d02c0d0bc4960001d02c0d0b41a00180000c1d0042f06c0060000302c010b45c00180000c1d02c0d494006000030740d14c1b00180000cbe02c151e00060001e00c1d02c0d49180000c450343a1700060001d050090340800180000c1d02c0d48c006000030740b0352200183e00c1d02c0d190007
  | 6, 1, 6 => 0x1d02c2f17c1a0018000740b034e00680060004e00c1d02c4d00180000c0b034780e8656000030480b4a0780018000781d02c010201a6000032980b034c300180000c9102c01088006000030347906c5c0018000740d0941b0680060012700c1d02c0d0018000784e00c1d02c01600009004780e81a00180000c1d0352606c0060001e00c0b220010218030840b004f80e8007
  | 6, 1, 7 => 0x30740d2381b0018000480b034080680060000302c0d4bc5c00180000c1002c7817c0060001e00c1d0f00b0bd80000d2e02c0d0e80060001d02c0d3901a001800138030480b0340060000302cbd0b05c00180000c0b0205f170006000030740b0352d00180000ca602c0d3e4006000030740d4b01b00180000c1d4ac0d020006000030752a0201b00180000c0b034084a4006
  | 6, 1, 8 => 0xb0342f1701a001800078030740b035366000030740d4d41b0018000740b034f0068006000030740b4d00800180000c1d0349b06c00600003074450349900180000c1d02c332fc006000030740b21c200018000740b034ed0680060001e00c0b0342c17180000d3302d32020006000030740b0044b00180000c0b4c408170006001300740b034080018001401d0a00b034006
  | 6, 1, 9 => 0x7c00c1702c0d00180000c1d250011e00060000302c0d0e9390018000f8030742403400600096074b70201b0018000740d06c1a2a00060001d02c0d3a01a00180000c0402c0d0280060001e00c1d02c0f0e98000500b1e03a01c006000030740b3204700180000c0402c0d080006000032440b0342f04d8004e02802c010e80060000302d370205c00180000ca602c0d0e8006
  | 6, 1, 10 => 0x1430740b0040800180000c0b035421700060014100c1d3141b00180000c1002c0d398006000030740b035400018004fc2802c010e8006000030740b2f4470018004f8030740b03c0060000302c0d4f45c0018001f02802c0d0cc006000034f00b0043a00180000c0b0043317000600003074240344700180000c1d1e8084ec0060000000c1d0701b00140000c1d4e80d06c006
  | 6, 1, 11 => 0xc1702c0100140023c030740b0354660007702c010e81a00180000c1d3180d51400600003074014d81b00180000c1d0345606c006000030980b0344700180000c0d2e01b1700060001402c0d0040800180000c0402c01020006000032f04802c080018000740b3dc0d0680060001002c0d1e11e0018000f8030980b0340060001d0342c06c1a0018000754402c0d020006
  | 6, 1, 12 => 0xf30500b004780018000740d3fc1b0680060001d02c0d3f81a0018000f81d02c0f0e84960000302c013f85c0018000740b0350e0680060001e00c1d0205f06d8000740b0342a0680060008f00c1d02c5f00180000c0b035491700060000302c0d0d85c00180000ca602c0d088006000030740b0354800180000d4702c01020006000030740b1604700180000c1d02c9e17c006
  | 6, 1, 13 => 0x34cc0b004080018002441402c010200060005000c1d02c5f00180000cd302c0d5300060001d02c661e03a001800078030740b0042f6000030740b0354b00180000c1d02cbd020006000032440b0042d00180000c1d02d4a17c0060009550c1d02c0d00180000ccc0740d06c0060001e00c1d02c0d14d8000741402c0d0bc0060000302c0d2305c00180000c1d0100b0bc006
  | 6, 1, 14 => 0x8f00c0b0345c00180000c1202c0d0bc0060000302c0d2845c00180000cd302c0d0bc006000030740111c1b00180000c1d02c0d540006000030980b0340800180000c0b0354f1700060000302c0d2785c0018000740b03518068006000035380b0043a0018000781d02c0d0941a60001e00c1d02c0d02180000cbd0201b17000600003074785341b0018000100b1e11d068006
  | 6, 1, 15 => 0x355c0b0340800180000c011e03a1a40060001d1140d0e81a00180000c1d034085580060000302c2017c5c0018030742802c0d1580070000302cbd5545c0018001400302c0d170006000030740b005540018000740b11c5f0680060001402c011e1530018000740b03552068006000030740b2d05f001800078030740b0355160001e00c0d0201b171800078030740b4a8086
  | 6, 2, 0 => 0x1e00c1d02c0d19180000c1d0040806c0060015f00c1d02c0d00180000c1d0346306c0060000302c0d2d05c00180000c1d02c0d5780060001d02c010b41a0018000500b0055d0e8006000030100b1e15c00180000c1d02c0d0215b60000302c0d5685c001800564030740b0340060000302c0d5605c00180000c1d15c0b0b4006000030744802c0800180000c0b0285f170006
  | 6, 2, 1 => 0x1d02c0817c1a00180000c1d02c0d58c0060004e00c1d02c5f00180000c1d2905f06c006000032440b0043300180000c1d02d6217c006000060756103408001800078030740b4e80d6000030740b0349e04d80000c0b1e0c5170006000032f80b3207800180002c0d11c5c0680060001e2581d02cb70218000781d02c0d068a8600003075600201b00180000c1d0240817c006
  | 6, 2, 2 => 0x1e0740b0342c06980000c1d02ce6314006000030746c1e03a0018000740b4c4080680060000302cbd2e05c00180000c1d02c0d1680060014100cbe02c01001800078032bc88034086000031ac0b0340800180000c1d02c085a16760004e00c1d02d3100180000c1d02c0d598006001650a00b034780018001f02802c0817c006000030740b0356400180000c0b020bf170006
  | 6, 2, 3 => 0x30740b0348d00180000ca602c010e8006000030740b5bc08001800078030740b0356e60001402c010e808001800078030740b034566000035b4010201b0018000740b0341a5b0006000030740b0356b0018000780302c0d2e05c6000030740b03482001800078031200b1e03a6000030240d0205c00180000c1d02d6a17c0060000302c011e16900180000c0402c0d094006
  | 6, 2, 4 => 0x1d02c010cc1a00180000c9102d2a0201360001e00ccc0740b03580000ca602d740e800600003074ac0340800180000c1d02c875cc00600003074170341b00180000c1d02d7217c006000030740b0357100180000cbe02c581e00060000302c8517c5c00180000cdf034081700060000b034081701a00180000c0b03570170006000030a00b0042f0018001380302c0d170006
  | 6, 2, 5 => 0x1d1f80d0217600180000c1d02cbd0280060003e00c1d02c4d001800078030740d2d01b60001e00c1d02c0111d80000c1d02cbd0800060004e0740b0351e0018001380305c0b0040060001e00c0b2f4081718000741402c0d11c006000030740b17cab0018003cc032980b034006000032f80b00575001800014030740b17c00600003074c60342f00180000c1702c011e0006
  | 6, 2, 6 => 0xc0402c2f0014000140302c0d1700060000334c0b1480800180000c1202c0d11c0060001e00c1d1e0c506d80000c1d02d1f0217c6000030740b21c2c00180000c0b034085ec136000032f80b0057a00180000c0b03408184006000032f8011e01b00180000c1d1e17906c006000030740b1344700180000c1d02d1f1d0006000030740b5e05f0018000500b004785dc006
  | 6, 2, 7 => 0x1d0500b0340800180000c0b03408614006000030740b528bf00180000c0b03584170006000030100b0342c00180000d8302d281e0006000030740b0358200180000c1d02c0d604006000030740b035800018000740b0357f068006000030743c02c7400180000c0b0357e1700060000302c0d170ab00180000c1d02d7d17c0060001d02c0d0d81a00180000c1d02ca12fc006
  | 6, 2, 8 => 0x8f0740b0341a0018000740b034a1068006000030500b004080018000784e00c1d0341b60001d02c0d53c1a0018000740b0349e0680060001d0500b4a80800180000c1d61c0d11c006000030740b034dd001800078030740b5800860000302c0d6185c001800078030740b0040860001e00c1d02c0d18d800504030749403400600003024011e03a0018000a4030740b004006
  | 6, 2, 9 => 0x1d02c2017c1a001800000031200b0200050000302c0d6245c0018001401d02c0d06800600003074010281b00180000c0b02401020006000030740801c1b00180000c1202c0d0200060000334c0b034080018000f81d02c0d080496000e700c1d02c01001800078030740b2905f60000302c2517c5c00180000d880740b03400600003074010801b0018000781d0340806c1a6
  | 6, 2, 10 => 0x1d02c0d2d01a00180000c0b03591170006000030740b4905f00180000d9002c010200060000363c0b0347800180000c1d02c086380060001d02c0d5681a00180000c1d6340b0200060001e00d6d02c0102180002c011e03a1c40060001d02c0a17c1a00180000c1d0cc5f06c006000036301702c0d0018000500b0047862c006000030740d12c1b00180000c1d02c0d628006
  | 6, 2, 11 => 0x30343306c5c001800078030740b0341f6000032440b0342004d800138030740b2fc0060000302c010219200180000c2802c0111c0060000b034201701a0018000740b1e0c506800600006074d103408001800078030741702c0d6000031dc0b004f90018000500b160780e80060000600c04034080018000f81d02c010204960001e0181d1f80d02180000c0b05808170006
  | 6, 2, 12 => 0x32f80b0042500180000c1d02c0d650006000030f0041e8080018000740903408068006000030740b0048200180000c1d02c0d64c0060004e00c1d0240d00180000c0b03524170006000030480b47c0800180000c1d0540806c006000960480b2dc0800180000c1d21c0806c0060002e00c1d02c0d00180000c0b0344a1700060001d02c082fc1a00180002c0d0285c068006
  | 6, 2, 13 => 0x30740b034fe00180000c1d02c0d43c0060004e00c1d02c720018001380302c01170006000030483c02c080018000a00b0340865c006000032980b0357700180000c1d02c0d658006000030740b0048d00180000c1d02d0a0200060001e00c1d46c0b03580000c0b0b05f1700060019500c0402c3a00180000c040340806c0060001e00cbe02c011e1800050011e03a06c006
  | 6, 2, 14 => 0x30740b0359f001800078030740b3b45f600003074c60340800180000ce202c011e00060001e00c1d0342f06d80000cbe02c0d678006000030f00b0bc5c00180000c1d02d9d020006000030740b2f42500180000c0d3f81b1700060001e00c1d02c0d6718001399b0740b034006000032440b0040804d80000c1d02c0d6680060000302c0d0219966180002c010205c068006
  | 6, 2, 15 => 0x30740b03552001800078030740b004206000030740b034475198000741402c0d028006000030740b035a400180000cba02c0d088006000030740d4641b00180068c1402c010e8006000036300b0344b00180000c1d6880817da16000030740b004a900180000c1d02c0d4680060001e00c1d2f00b0218000741402c0d08000600003075a002c0d0018000ac030740b004006
  | 6, 3, 0 => 0x334c0b034200018000141d02c0d0680060000302c0d6ac5c00180000daa02c010200060000302c0f0e85c00180000c1d02c0d6a4006000030751f0201b59d80000c1d02c4717c0060001e00c1d02c01029800078030740b020076001a800c1d3dc0d001800078030740b035a7600003075a60346400180000c091e03a01c0060001d02c0d021a500180000c0b03536170006
  | 6, 3, 1 => 0x60a00b0040800180000c9102c0d07c136000030740b14c5f00180000c1d0042506c006000030240d004080018000741402c01020006000036880d0205c685800078030740b0cc5f6000030480b0340a0018000780302c0d3b45c6000036b40b0043a001800078030740b0344b6001ac0740b034080018000740b0341a2ac0060001202c111e03a00180000c1202c0d080006
  | 6, 3, 2 => 0x1b002c0d0205c00180000c09054780e80060001e00c0b034331718003cc03024011e0006000030480b004080018000740b0945f0680060000334c0b004080018000780307494034786000030740b2f42c00180000c0b2f433170006000030740b035af00180000c1d02c2f2fc006001ae00c1d02c0d00180005009034780e81360000302c0d11c5c001800078030740b034a86
  | 6, 3, 3 => 0x30740b47c086cd80000c1d02c8e17c0060000302c010bc5c00180000cbe02c012e400600003244090040800180000c670740b0340060000302c0d14c5c00180000c0b064780e8006000030740b03c9900180000c0b6c8081700060001802c0d1e03a001800078030740b054086000030205f06c5c001800504030740b110006000030740d4b41b00180000c1d02c0d6c4006
  | 6, 3, 4 => 0x30740b26c5f0018002440b00408068006000030740b004e800180000ca60343a06c0060000b034251701a001800138030740b0580060001e00c1d0353606d80000c1d02db617c0060000302c0d0205c001800138032440b0040060001e00c1d02c0d6d580000c1d02d370200060001e00c0402c0d02180000c1d02c0d6d00060007c0a00b0342f0018000781402c011e03a6
  | 6, 3, 5 => 0x1402c0d6783a00180000c2802c010800060001d02c5f068a800180000c0b0348e170006000030740b035b90018000f81d2500d1e0496000030740b0353d00180000c1d02c6417c0060001d0500b0341f0018000780302c0d3f85c6000036e00b0340800180000c0b4a8081700060001d02c160201a0018000f81d02c0d021b76000032440b0342504d80000c0b2f4fe170006
  | 6, 3, 6 => 0x32bc880205f001800174030743c0200060000302c0d26c5c00180000c9102c0d021bb60001d02c0d069ba0018000740b0352406800600003024015743a00180000c2802c01028006000030a00b0200700180000c1d02cf70040060003e0740b0342c125800144030740b0340060000305c0b0040800180000c1d0042c06c0060001d02c0d1281a0018000740d0cc1b068006
  | 6, 3, 7 => 0x30740d5201b0018002580b2dc081700060000b0345c068a800180000c1d02c5617c006000030740b004fe0018001381d02c010680060000302cb817c5c00180002c88004080680060000302c0d1905c0018000740b0b05f0680060004e00c0b2200100180000c2802c0d12c00600003074c60342000180000c1d02c0d11cf660000302c0d6f05c001800078030740d11c1b6
  | 6, 3, 8 => 0x1e00c1d0f07a0218007001d02c0d0200060000b0342c1701a00180000c1d31801020006000033301d02c5f0018001f01402c0d0200060001e00c1d02c0109580000c1d2f40806c006001bf00c1d02c5f0018000743c02c2f0680060001402c011e11d00180000c1d02c0d6f80060001d0500b0342500180000c1d02c0d6f40060009000c1d02c0d00180000c0b4e80d170006
  | 6, 3, 9 => 0x3074b417c1b00180000c1d1600806c0060000302cbd021c40018003100307494034006000030740b0354a0018000740b03536068006000030480b0342500180000c1d02c0d70c0060000302c0d5b85c00180000c0b035c2170006000037040b0040800180000c0b034561700060001e00c1d0340806d80023c030740b034006000032440b0342c04d80000d1102c0d0cc006
  | 6, 3, 10 => 0x3024011e177001800075a203408069a16000030100b7183a00180013803075a2035a160001e0740b034ed06980000c1d0240d11c006000032440b0042f0018000001402c01020005000033300b0345c00180000c1d02dc50200060000305c0b0340004d80000c1d02cbd554006000031200b3983a0018000780302c0817c5c6000030740b11cbf00180039c030740d06c006
  | 6, 3, 11 => 0x30740b021c90018000741402c0d0b0006000030740b020bf00180000c783141b170006000037200b034080018003cc030100b2e40060003e0740d0201b12580000c1d1b80b0340060007c0a00b0344700180000c1d37c0d11c006000030400b035c70018000740b0344706800600003034b406c5c00180000c0b00447170006000030746d02c0d001800078032980b0343a6
  | 6, 3, 12 => 0x3074094a80800180000c1d02c0d72c0060001d02c010bc1a00180000c1d15c0b0bc006000030740d1d01b0018000740b03453068006000030100b034da001800078030740b034b86000030740d5981b00180000c1d7280b0340060001d0205f06c1a001800078030740b0042c60001e00c1d02c0d2cd8000781d02c0d0cc1a6000030740b2f4b8001800138030745f06c006
  | 6, 3, 13 => 0x4e00c1d02d2a00180000c09004787340060007b00c0b0345c00180000c1d0348d06c006000030740b25c5f00180000c1d03408731a160001d02c0d0201a00180000c0b580081700060000302c010205c00180000c0b03463170006000030740d2901b0018001c01d0500b034006000030480b0342c00180000c1d02c0d5880060000334c0b0342c00180000c1d0348206c006
  | 6, 3, 14 => 0x30740b035d20018000740b034081c4006000030741702c5f001800078030740b2f40860000315c8803408001800078030740b035d1600003024011e18b0018000181d1f80817c006000032440d0201b04d80000c0b2905f170006000030740b035d00018000340806c5c0680060001d02d2a0201a00180000c0402dcf0e8006001ce00c1d02c0d001800138030341b170006
  | 6, 3, 15 => 0x30740b034ab001800078030740d0281b6000030100b034330018000740b03464068006000061f80d0205c001800078e700c1d02c0d60001e00c1d02c58021800078030740d0801b6000030740b7540d00180000c1d02c0d750006000030740d2a41b0018000ac030740d06c006000030740b021d30018000740b0349b068006000030740b0357200180000c1d02c870cc006
  | 6, 4, 0 => 0x32440b0044700180000c1d02c012780060001d0500d0201b00180000c0b1e11d184006000030740b021d60018002bc880340806800600d1102c8803408001c00138032bc880340060000302c0d07c5c00180000c1d02c0d5e0006018030745703408001c0000c1d034780e8346000030751b02c5f00180000c1d02c0d610006000030740b0043100180000c1702c0d170006
  | 6, 4, 1 => 0x30740b0344776980000d1b02c0d1700060001d02c0d021d90018000740b03456068006000030742f17c1b00180000c1d034e006c0060f8030740b3dc0d001c0002c0d2e05c068006000030a00b0042c00180000c1002c0d5740060001e00c1d0040806d80000c1d02c0d7600060008f00c1d02c0100180000c1d02c1611c006001d700c1d02c0d001800078030740b0347d6
  | 6, 4, 2 => 0x1e00c1d02c0d209800018050740b034006000030740b035de00180000c1d02c0a2fc0060001e00c1d02c0d1d180000c0b0359c170006000030740b080bf00180000c1d02c0d7740060001e0740b0205f06980000c1d3180d0b0006000037700b0340800180000c1d02c0876c006000030480d0201b001800140030740b0040060000334c0d0201b0018000784e00c1d02c5f6
  | 6, 4, 3 => 0x1d02c0111c1a0018000784e00c0b0345c60f8030740b0900d001c0000cbc02c081700060001e00c1d02c0d235800014030743c02c0060000302c880044700180002cbd0205c0680060000302c0d3605c00180001803074f7034006000030740b12c5f00180000c9102c01020006000030740b004b4001800078030740b034a460004e00c0b2f45c00180000c0d0bc1b170006
  | 6, 4, 4 => 0x302c0d12c5c00180000c1d02c0d6e800600003075e302c0800180000c0b0340878800600c2102c011e18b001c007840b034083640060000302c0801c5c00180000de00740b0340060007c0a00b0342000180000c1002c0d0200060000302c010805c0018000780b034081701a60000377c0b0340800180000c1d0300b034006000030740d3a01b0018000740d2d01b068006
  | 6, 4, 5 => 0x1430740b0205f0018000740b004080680060000302c0d170a80018000740b03463068006000030740b7a008001800138030740b0040060000379c0b03408001800078030740b034a96000030740b7980800180000c1d03408794006000030740b035e40018000782b00c1d02c0d60000600c041e11d00180000c0b0cc5f1700060000302c010217b00180000c1d02401020006
  | 6, 4, 6 => 0x302cfe17c5c0018000781d0500b0340860001e00c1d02c0d36980000c0b054081700060000302c870205c00180000c5722001020006000030740b1e03a0f580000c280040806c0060001d02ca417c1a0018007a4030740b034006000030740d3f81b0018001381d0341b068006000030740d4381b00180000c0402c0817c006000890a00b034080018001f02802c01020006
  | 6, 4, 7 => 0x30744717c1b00180000c1d02c012ac006000030740b035ea00180023c1d02c0d0c000600003075a203464001800078030480b0340860000500c1d02c01001800078030740b034e46000034cc0b0205f00180000d1502c0817c0060016d02c010201a001800078030740b0bc5f60004e00d6d02c0100180050c0b034081700060000302c010219900180007803024011e03a6
  | 6, 4, 8 => 0x30740b0bd3b00180000c1d02c0d7b4006000030740b5505f0018000780302c0d0bc5c60001e00c1d02c0d3c98000740b0341f06800600003074010b41b0018030742102c0d0800070001e00c1d02c0d3c180000c1d02c087b000600003010401e03a00180600c1d15c010200070000302cbd0bc5c00180000c1d02c0d7ac0060001d05c0b0341a0018000500b004e60e8006
  | 6, 4, 9 => 0x30740b035f400180000c1d02c0d7cc006000030740817c1b00180000c1d02df2034006001f100c1d02c6300180000c0b47c08171676000032440b020070018001040b004780e8006000030344706c5c00180000c1d02d2a11c006000030100b035f000180000c9102c010800060001e00c1d02c0d3a180000c1d02c0d7bc006000030740b2f43300180000c1d02c0d7b8006
  | 6, 4, 10 => 0x30740b035260018007e4030740b0340060002b0f81d02c0d00180000c270740b0340060000302c0d021f8001800078030740b3dc0d6000030740b035f700180000c1d0341c06c006000031dc0b005f600180000c1d0980b0340060001e00c1d0342c06d80000c09004784740060000302c0d5505c00180000c9102c0d12c0060001d02c0d1e03a10980000c1d02c0d7d4006
  | 6, 4, 11 => 0x4e00c1d02c070018000740b0341a7f40060000302c88020070018000740b00420068006000030740b035fc001800078030740b034fe6000960740b2dc470018000784e0740b0341a60001e00c1d02c0d4398002441402c0d020136000030740b035fb00180000c0d0201b170006000030f07a0205c00180000c1d02cbd3f8006000037e81d02c0d0018000740d0bc1b068006
  | 6, 4, 12 => 0x30740b7fc7400180000c1d02c0d1780060000000c090040800140000caf2200d11c006000030740b1880800180000c9102c15020006000031180d1e03a0018030745702dfe0200070003e0740b0343312580302c887f8010200070000305c0b034010018000740b02007068006000030740b0348e00180000c1d0043306c0060001e00c2802c010218001381d02c0d0c0006
  | 6, 4, 13 => 0xc1d02c1c0014002242802c010200060001e00c1d02c4717d80000e0302c0d12c0060001d02c0d0220212580000c1d02c2c2fc006000038040b034080018000740b0cc5f0680060000302c0d5545c0018000740b0344b068006000030740b0349b00180000e00034086480060001e00c1d02c0d46180000c1d02c0d6d8006000030740b00524001800078030100b1e11d6
  | 6, 4, 14 => 0x20700c1d02c0d00180000c1d8180d020006000032440b0343304d80000c0b0042c17000600014024011e03a00180000c0b034b31700060004e00c1d02c1500180002c0d0cc5c0680060001e00c1d02c010b580000c9102c0107c006000030740b0220500180000caf05c0b034006000030740b03447811800258030740b18c006000030743c02c53001800078036a80b004086
  | 6, 4, 15 => 0x1e00c1d02c0817d80034c1402c0d0200060000313c011e03a0018000100b034080680060001e6b8030740b03580023c030740d06c0060001e00c0b03447171800138030100b034006000030740d2781b00180000c0b004088240060188f0f81d02c0d001c00139430740b0340060007c0a00b0342c00180000c0b2f447170006000030740b8200d0018000740b05408068006
  | 6, 5, 0 => 0x383c0b0040800180000c1d02c0111c0060004e00d3302c0d0018000781d02c0d0bc1a60001d02c0d06a0e00180000c0b2f4081700060000302c0d0220d00180000c0b0340883000600003075a20040868580002c0d3f85c068006000030742017c1b001800078030740b004ed60005000c1d0341b00180000ccc0740b034006000032440b0340882d80000c0b0360a170006
  | 6, 5, 1 => 0x3e0740b0205f12580000c1d020bf06c006000030840b004080018000740b47c080696760000302c580205c001800078030740b004336000030342006c5c001800138030740b47d676000038441d02c0d00180000c0b840010200060001d0344706c1a0018000741402c0d0cc0060002b0742802c0d0018000780302c0d0205c60013302c0d0201a0018000000307424034005
  | 6, 5, 2 => 0xe1302c01020006000035b40b0044700180000c1d02c0d848006000030480b0343300180000cd302c0d0cc0060001d02c0d5501a00180000c1d02c0114c00600003075a2034086dd800000030980b034005
  | 7, 0, 0 => 0x30740b036173e4007000f302c0d1e05c0680070000302cbd1e0761700070000302c0d3e21617000700003074be02c0d574007000000740b03479068006000030740b03615474007000030740b2f43a0200070000302c0d39977170007000030740d3980806c0070001d02c013983a068007001410740b034760680070000000c1d02d60020006000030761402c010200070000000c1d02c010200060000000c1d02c0d18c006
  | 7, 0, 1 => 0x3075a21e03a17da17000030740b0343a8640070001d034b90e81b068007000000740d0201b0680060014100c0b0e85f17000700003074015743a06c0070000000c0b034221700060001e00c1d2f00b1e03a7000030743c02c0d0880070009600c1d02c0d0cc007000030740b0347826c007000f300c9102c0d1e0137000030740b8603a17c007000c400c1d02c010e800700000138030740d06c006000036880b03408170007
  | 7, 0, 2 => 0x30751f1e03a06d677000030740b036228840070001e00c1d02c780e8077000038801d02c0817c0070000302c0d1e21f1700070f8030740b8780d1e0008000030740b0061d0e80070001e00c1d02e1c034087000030740b2f478858007000030740b034a7264007000030740b1e21b17c0070001e00c0b034781d85c70003e0740b0355d0e84970000000c1d02ca417c006000030740b8683a17c0070001e00c1d02c0d2e4997
  | 7, 0, 3 => 0x32440b0050d0e80070013e00c1d02c0d020007000034f01d02c0d0e80070014100c1d02e1e0340070001e00c1d02c0d1e2167000036a80b004780e8007000030740b0205f00013700003074c602c0d0200070000302c8800478264007000030740b034331700070000b036150e85c068007000030740d8983a06c007000030740b03625170007000f30740b034e6068007000038901d02c0d020007000030740b1e22317c007
  | 7, 0, 4 => 0x38ac1d02c0d0200070000000d6d02c010200060000600c1d02c0d1e4007000030762a02c01020007000030740b034082ac0070000302c0d1e229170007001ac0740b034780e8007000f300c1d0355d06c0070001e00c1d02e280340870001e00c1d02c0d3987670013f0742802c0d0e80070001d02c0d1e2270680070001d0361d0e81b068007000c43cc030740b0340070001d02c013e03a0680070001d02d5d0e85f068007
  | 7, 0, 5 => 0x32440b0347854c137000030740402c0d0200070003e00c1d02c0d0bc0070001d0500b004780e80070000600c1d0340806c007000030740b034788b8007000030740b2f4785dc007000036880d1e03a171a17000f300c1d02c0d874007000032980b034e60e8007000030740b034330680070000302c0d8b43a170007000030740b034e687c0070000302c0d8603a1700070001e00c1d02e2c0e85f70014100c1d02c015dc007
  | 7, 0, 6 => 0x1d02c0d1e23206800700003074be02c0d020007000f30740b034f8068007000038800b034081700070001d1dc0b0343a0680070000302c3a5d45f170007000060a00b004780e80070001e00c1d02c0d004087000030740b036313e40070007c00cbe02c0d1e00070000334c0b036300e8007000030740b7fc0d11c007000030740b0343a8bc007000000181d1f80d020006000030240d004780e80070014100c1d0342206c007
  | 7, 0, 7 => 0x14100c1d02c9917c0070000b0355d0e85c06800700003074010e80806c0070000302c0d8e43a1700070000302c0d0205c000137000030740b034788e0007000038dc1d02c0d3e4007000030740b03636560007000030740b036350e80070000351c1d02c0d020007000030740b1e05f8d00070000600c1d8780d1e00070000000c1d05c0b0340060007c0a00b034788c80070000302c0d1e223170007000030763302c0d0e8007
  | 7, 0, 8 => 0x1e00c1d02c780205f70001e00c0b0362c0e85c70023e00c1d02c0d0e8007000030740b8f4780e8007000030763c02c0d028007000030480b004780e8007000035b41d02c0d0b0007000036301d02c160200070000334c0b004780e8007000030740b034fe170007000030740b034f9884007000032440b0355d0e8137000030740b034788ec0070001d034781d81b0680070003e0740b0343a020497000030740b034788e8007
  | 7, 0, 9 => 0x302db21e03a170007002450f81d02c0d1e0007000030740b034789100070001e00c1d02c151e03a7000030740b034085d80070001d02c0d0e81a90c0070001e3cc030740b004787000030740b036420e8007000031e03a17c1b1700070001d02c0d1e2410680070004e00c1d02c3a17c007000030740b034e688c007000f300c1d02c01094007000030763c03478900007000030740b034088fc007001b002c0d1e03a170007
  | 7, 0, 10 => 0x14100c1d02cc80e800700141138030740b034007000030740b0364a0e8007000f300c1d0340806c0070000324409004780e80070001d0343a06c1a9240070001e00c1d02c0d1e2487000030743c02dc60e8007000034cc1d02c0d020007000030740b0059e0e80070001e00c1d02c011e2477000910741402c0d0200070005d00c1d02c0d020007000033301d02c0d1e00070001d02c3a0205f0680070001e00e460740b034787
  | 7, 0, 11 => 0x30740b036180e81370000302cbd1e008170007000030740b7fc0d020007000f300c1202c0d1e00070001e0740b034784741a70001e00c0402c0d1e03a7000030740b036182640070000000c1d46c0b0340060024d00c1d02c0d094007001410740b03408068007000035381d02c0d0e80070000302c0d1e05c8d0007000030740d0201b0024c70001d02c0d0ea4b0680070000000cbe02c011e00060001e504030740b034f97
  | 7, 0, 12 => 0x7c00c1d02c0d0280070001e00c0b034780205c700003074011e17706c0070009102c011e03a068007000f300c1d0f00b2e4007000030740b0047811c007000030740b2640a17c0070000302c0d85a251700070001e00caf0740b034087000030740b036151d8007000e10740b034780680070007c00c1d02c0d080007000030740b0343a88400700003074e60e85f06c0070014100c0b03499170007000030740b0343a208007
  | 7, 0, 13 => 0x1d02c0d574990680070000b0343a0205c068007000030740b004789400070014100c1d02c0162c007000030740b034e68d00070001d0500b0347854c0070000302d2a1e03a1700070004e00c0b0343a170007000f300c1d02c0d6780070001d02c0d1e24f0680070014100c1d02cbd0e80070003e0740b034785dc497000030740b2657517c007000030740b03478938007000030740b034f888c007000030740b0348d0e8007
  | 7, 0, 14 => 0x1d0500b0355d0e8007002540740b0340806800700003074f80e85f06c0070001e00c1d02c0d398087000030743c02c0d3680070001d02c785dc5f0680070001e00c1d02c0d1e80870025500c1d02c0d0e8007000034440b034781d80070004e00e540740b034007000030740b0347894c0070000000c1d0342f06c0060025200c1d02c0d0200070001e504030740b0343a70025100c1d0343a06c007000032440b0343a020137
  | 7, 0, 15 => 0x9600c1d02c0817c0070000000c1d02c01080006000000781d02c0d0201a60004e00c1d02c0d0014670001e00c1d02c015743a7000030765802c0d0200070000302c0d2640a1700070014100c1d02c580e8007000030740b034e695c007000030740b03408002567000000784e00c1d02c0d6000030a00b1e03a01c00700003034e60e81b170007000030740b4a8e60e80070013f00c1d02c3a17c0070000000c1d2f00b020006
  | 7, 1, 0 => 0x302c0d0205c001987000030743c02dcf0e8007000030480b0365a0e8007000039641d02c0d0e80070000000c1d02c010280060000000c1d02c0801c006000030740d2dc0806c0070001d02c0d4a078068007000e700c1d02c0d3980070001d02c0d29c3a068007000031dc0b034010e80070008900c1d02c0d020007000032bc881e03a17c0070005d00c1d0f0780e80070007c00c1d02c010200070001e00c1d02c0d1e15c7
  | 7, 1, 1 => 0x4e00c1d02c01020007000030740b0205f1700070004e00c1d02c0d18c0070001d02c7817c1a9200070001e00c1d034783e41b7000030740b03422884007000030480b0355d0e800700003074c81e03a06c0070004e00c1d0347806c0070000334c0b0355d0e8007000032441d02c0d0cc0070014100c1d02c0d9700070000b220011e03a068007000032bc1d02c0d088007000039181d02c0d96c007000030740b7f801020007
  | 7, 1, 2 => 0x14100c1d2f80b0340070000000c1d02c3317c006000032440b034785dc1370001e3cc030740b0355d7000f300c1d02e611e000700003034f80e81b170007000030740b004789800070003e00c1d02c0f0e80070000b034785dc5c0680070001d034780201b068007000030740b0343a97c0070000000c1d02c0d12c0060009602cb71e03a1700070001d02c0d0201a978007000030740b21c78474007000030740d1e25d06c007
  | 7, 1, 3 => 0x30100b034784740070001e018030740b0340870009600c0b034081700070001e00c1d9880b034787000035b41d02c0d1e4007000f300c1d02c441e0007000030740b034785a40070014100c1d0043a06c007000030740b004e61e40070001d02c0d26408068007000c400c1d1140d0e8007000030740b1e21f2fc007000030a00b034010200070013f00c0b0343a1700070004e00c1d02c0d264007000030740b034080017c7
  | 7, 1, 4 => 0x1e00c1d0f07a1e03a70001d0500b0343a0200070013e00c1d02c0d5d400700003074c6004780e80070004e00c1d6880b0340070001d02c0d3997706800700003074011e18b06c007000960740b2dce60e8007000035b41d0340806c0070000398c1d02c0d0e8007000030740b47c0d0cc0070001e504030740b03422700003074bd1e03a06c0070013e00c1d02c0d0280070000360c0b034780e8007000030740b0205f068007
  | 7, 1, 5 => 0x1e0740b034781d81a7000037040b004780e80070000000c1d2500d1e0006001410740b0e85f0680070000b034781701a9200070003e00c1d02c0d11c0070001e00c1d02c010e8087000030742802c0d0bc007000032bc7702c0d0e8007000039941d02c0d020007000000740b034220680060001e00c1d034780e81b7000030740d3989906c0070001d6880b034080680070000302c0d1e26417000700003074a602c0d0e8007
  | 7, 1, 6 => 0x39181d02c0d2e40070000000c1d02c15020006000030740b0344717c00700003074581e03a06c007000f300c1d02c012e40070000000c1d02c870200060000302cbd1e03a7100070001d02c0d1e21f068007000036301d02c0d11c0070000000c0b03433170006000030740b9983a17c0070000000c0b03625170006000030743c02c0d0cc007000032bc88034e60e8007001413cc030740d06c007000030740b03615020007
  | 7, 1, 7 => 0x1e3cc030740b034087000030740b006170e80070001e0740b0343a06a4970000050c1d02c0d0200060001e00c1d02c0d0201b70001d02c0d3981a92000700003074be02c0d5d40070000302c0d0205c068007000030740b1e26817c007000f300c1d02c0d718007000030766703478264007000030480b0343a020007000030741702c0d1e00070000334c0b0343a0200070001e00c0b1e03a17c5c70013e00c1d0347806c007
  | 7, 1, 8 => 0x1e100c0b034081700070001e00c1d02ce60e85f70000000c1d0353606c0060001d6880d1e03a069a170001e00c1d02e1e0347870000600c1d02c0d088007000030740b034e62340070009600c1d02c0d0d80070014100c1d02c0d9a40070001e00c1d02c0d0800070013f00c1d02c0d2640070000000c0402c0d020006000000500b004780e80060004e00c1d05c0b034007000030740d3e09906c007000030740b1e0f92fc007
  | 7, 1, 9 => 0x26c00c1d02c0d1e00070001d02c0d8e43a068007000030740b034087300070001d02c0d0201a0001370003e0740d1e03a06c497000f300c1d0357506c0070019500c1d0343a06c0070000000c0b034fe170006000030740b9ac3a17c0070004e00c1d02c0d0001370026a00c1d02c0d0940070003e00c1d02c0d0200070001e00c1d02c011e177700003074be0347806c0070000302c0d9983a1700070001d0500b034785dc007
  | 7, 1, 10 => 0x302cbd3983a170007000030740b1e03a2fc007000030740b005cf0e80070000302c011e0f9170007000035b41d02c0d2cc0070001e944030740b0343a7000037200b034780e80070001e00c1d9c80b034087000030740d0ea7106c007000030740b0355d45c007000030740b036700e8007000030740b1e24017c0070014100c1d02c0d9bc0070000302c0d9b83a170007000030740b03433000497000030740b0343a9b4007
  | 7, 1, 11 => 0x30740b036770e8007000030f00402c78474007000030740b4c40d0200070001e0740b0362c0e81a7000030740b1f80817c007000030100b034789d8007001f1138030740b034007000030480b034785dc0070027500c1d02c0d0940070007c0a00b034783e4007000030740b47e740e8007000030740b1e03a7240070000334c0b034785dc00700000078030740b0342f60027300c1d02c0d0e8007000030a00b0055d0e8007
  | 7, 1, 12 => 0x30767c0340806c007000030740b0367b980007000030740b034789e80070007c00c1d02c0d094007000030740b006310e8007000030740b0347992c0070183e0740b034784740080001e00c0b034e60e85c7000ad0740b034782640070027900c1d02c0d0e80070001e00c1d02c010200070001d1e03a17c1b068007000030740b21c781d8007000030740b0343a9e00070000000d3302c0d0200060001e00c1d02cf80e85f7
  | 7, 1, 13 => 0x30100b034781d80070000000c1d02d1f02167600003074094a8780e8007000f300c1d02c0d73c0070001d02c0d1e01a8d00070000302e6b0343a1700070001e00c1d02c0d2dc087000f300c1d02c7817c007000030743c02e740e8007000038dc1d02c010e8007000030740b004e63e4007000030740b0359e5dc0070027e00c1d02c0d0e800700003074c60355d0e80070000000c1d0344706c0060000302c0d1e27d170007
  | 7, 1, 14 => 0xc40740b036810e8007000032441d02c0817c0070001e00c1d02cc81e03a70001e138030740b0347870000302c0d40c3a170007000038900b0359e0e8007000030740d1e03a731a170028050c1d02c0d0e80070000302d601e03a1700070000302cbd3e03a1700070000302c011e03a170007000f300c1d02d311e00070000302c0d1e240170007000030740b0043a884007000030741402c0d020007000030740b0343a9fc007
  | 7, 1, 15 => 0x32440d1e03a06c1370028400c1d02c0d0e8007000030740b0343a3f8007000030740b8543a17c0070000302c0da0c3a1700070000d1e03a06c5c0680070001d02d2a1e03a0680070004e0740b0343a0680070001e00c0b034f80e85c7000030740b03447190007000f300c1d02c0d8c40070001e0740b034780201a70000302c7e034081700070000000c1d02c0d55000600003a081d02c0d0200070000302c784745f170007
  | 7, 2, 0 => 0x1e00c1d02cbd1e03a7000030740b036870e8007000f300c0b034781700070000315c88034780e8007000030740b4103a17c007000060f81d02c0d020007000030740b0ea8617c007000f300c1d02c0d884007000030a00b0043a020007000030740b580e60e80070000000c1d02c01094006000030740b004e60e8007000060747e1e03a17c007000030740b0351702000700003075a202c0d0bc007000030740b03478a14007
  | 7, 2, 1 => 0x1d02c0d1e01aa240070001d034e60e81b068007000030740d1e26f06c007000f300c1d02c0d2340070000302c0d1e2471700070000000c1d0340806c0060000600c1d0f078474007000030740b47c0817c007000030740b0347812c007000030740b0348e0200070001e00c1d02c011e18b70001e00d6d0740b034087000030740b03478a200070000000c1d0f07a02000600003074df02c0d020007000030740b3991d17c007
  | 7, 2, 2 => 0x302c0d8543a170007000030740b9ac0d264007000f300c1d02c0d3980070001e504f300c1d02c0d7000030747702c0d3e400700003075a2034a70e8007000030740b0349b0200070008900c1d02c0102000700003074c60343a0200070014100c1d02c0da30007000032440b034081700070001d02c0d2640a068007000030740b03478a2c007000032bc1d02c0d3c0007000030740b03478a28007000036401d02c0d020007
  | 7, 2, 3 => 0x30740b00478a3c0070000302c0d0ea861700070009600c1d02d281e0007000030480b03478570007000030740b03478a38007000030740b58078264007000030742802c0d11c0070001e4f8030740b0347870013e00c1d02c0d094007000061f80d1e03a170007000030740b2200817c0070001e504030740b0364770001e00c1d02c581e03a70000000c0b0205f170006000030743c02c0817c0070000302cbda343a170007
  | 7, 2, 4 => 0x13f0740b0343a0680070000302c0d1e1531700070001e00c1d02c0d3e0997000030740d0201b0016770001d034f80e81b0680070007c00c1d02c0d0b00070000302d1f03408170007000030740b0343aa4c007000032bc1d02c0d0cc007000030740b036920e800700003a441d02c0d020007000035b40b004e60e8007000030740d0201ba400070000302c0d3991d170007000030740b0e84717c0070000302c0d4103a170007
  | 7, 2, 5 => 0xaf2200d1e03a068007000030747702c0d0e80070000000ca602c0d0e8006000030740b1e03aa58007000030740b0342f00013700d1102c88034780e8008000060747e034e60e8007000960740b03408068007000030740b21c78020007000030740b03478a540070014100c1d02c0d11c00700096138030740b0340070000302c0d1e1211700070180307457034780e8008000030740b0343aa50007000030a00b004785dc007
  | 7, 2, 6 => 0x4e00c1d02c0d1700070001e00c1d004780e81b70001d02c0d1e2640680070000302c8803408170007000030740b036991e000700003074c6034785dc0070029800c1d0f00b1e0007000030f00b034081700070014100c1d02c0d9400070001e00c1d2f80b0347870001d0500d1e03a06c0070029700c1d02c0d0e800700003074be02c0d094007000035b41d02c0d088007000030740b1e03a75800700c1d0840b034783e4008
  | 7, 2, 7 => 0x740b034330680060003e00c1d02c0d080007000032441d02c0d020137000030740b0205f000497000032440b004783e40070001e00c1d02c0d0ea717000030740b0355d8d80070001d02c0d1e03a7640070000302c0d0e8471700070001d02c0d0205c0680070001e3cc030740b0357570001e654030740b0343a7000030740b034080029a7000030100b03478020007001a8138030740b034007000030740b034e6484007
  | 7, 2, 8 => 0x13e0f81d02c0d1e04970001e0740b1e03a17c1a7000030740d1e28c06c007000039501d02c0d11c0070000302c781d85f170007000037700b034780e8007000030740b2f478474007000030740b1e03a76c007000030480d1e03a06c0070001e00c1d02c0d0940070000334c0d1e03a06c0070001d02c0d0201aa6c0070003e00c1d02c0d028007000030740b036152640070000000c1d02c010b0006000f300d8302c0d1e0007
  | 7, 2, 9 => 0x2a100c1d02c0d0e800700003074e202c0d1e000700000078030740b0344760001e00c1d02e7c034087000030740b036a0398007000030740b0343a92c007000f300c1d02c0d9d0007000030740b035042640070001e3cc030740d1e01b70000302c0da7c3a170007000030740b03478a78007000030740b03499a18007000030740b1e2682fc0070000302c0d1e0fe1700070029d00c1d02c0d0200070000302c0d0ea9c170007
  | 7, 2, 10 => 0x302c0d0205c0004970014100c1d02c0d980007000032440b004780e8007000030740b3987617c007000030740b0205fa9c00700003a981d02c0d0200070000302c0d02199170007000030740b03478a94007000030740b036a40e8007000030740d6783a06c0070001e00c1d0347891c1b7000033301d02c0d020007002a300c1d02c0d1e0007000030740b036175dc007000030740b0343aa880070000000c1d02c441e0006
  | 7, 2, 11 => 0x377c0b034780e8007000030a00b0047862c007000030740b004470200070001e00c1d02c0d1e2697000030740b036aa020007000030740d1e04706c007000030740b03408001b370001e00c1d02c0d1e2a970000600c1d02c0d0cc007000030740b036a80e80070003e00c1d02c01020007000032f00b1e03a1700070000000c1d02ca117c0060001d02c0d9983a0680070014100c1d02e1f17c0070000b2f4780e85c068007
  | 7, 2, 12 => 0x1e102c0d1e03a36400700003075ad02c0d0e80070000000c1d02cbd020006000030740b034082fc007000030740d1e25006c0070000302c780e807170007000030740b036ac0e8007000030740b03636020007000030740b0349911c007000030740b036811e400700003076ab02c0d0200070000302e1c03408170007000036301d02c0102000700003075aa02c0d020007000030400b034780e80070001e02c0d1e03a1701a7
  | 7, 2, 13 => 0x3075a202c0d11c007000030740b03499a700070000307409004780e80070001e0740b034e60e81a70001e00c1d02c0d1e26f70000302c0d398761700070001e00c1d8500b03408700000078030740b034086002b100c1d02c0d0e8007000030740b03478ac000700003075e302c780e80070000302c0d1e03a788007002af00c1d02c0d1e000700003076ae02c0d0e800700003074bc02ce60e80070001e00c1d02c0dab43a7
  | 7, 2, 14 => 0x30740b798780e80070000000c1d0342006c0060001e00c1d0355d0e81b7000030740d1e03a794007000038dc1d02c0d5dc0070003e0740b03478474497000f300c1d02c0d9c0007000060742802c0d020007000030740b3983a01c0070001d02c0d1e27d06800700003074011e11d06c007000030740b03517028007000030740b036315dc0070000302c011e03a5ec007000030740b034080014670000302c0dac83a170007
  | 7, 2, 15 => 0x1d02c011e03a0680070029800c1d02c011e00070014100c1d02cf917c0070000302c0d00408170007000030740b03577884007000030740bacc0d1e40070000000c1d0340a06c0060013e00c1d02c0d2e40070000039c030740b0340060000379c0b034780e80070000000c1d02c580200060027500c1d8780d1e00070001d02e6b0343a0680070007c00c1d0340806c007000f300c1d02c782fc007000039181d02c7817c007
  | 7, 3, 0 => 0xf300c1d0240d1e00070001d02c784745f068007000030100b1e03a17c00700003074011e2a906c0070009600c1d02c0d0bc007000c44f8030740b034007000890a00b034780e8007000030741202c0d0200070001e00c1d02c0d0b00070001d02c0d40c3a0680070000000c1d2683a06c0060000334c1d02c0d0200070000307445034e60e80070007c0a00b004780e80070001d02d601e03a068007001430740b1e03a17c007
  | 7, 3, 1 => 0x3074be02c0d2e4007000f300c0b004781700070000315c88004780e8007000030740b036b40e8007000032441d0240d0200070014100c1d02c011d80070000302c780205f170007000030747887c5f06c0070000600c1d02c0d460007000030a0011e03a06c0070001e00c1d0f00b1e11d7000032bc1d02c0817c0070001d02c0da0c3a0680070001e0740b034f80e81a70004e00c1d0340806c0070f8030740b1140d0e8008
  | 7, 3, 2 => 0xf81d02c0d02049600003adc0b034780e80070001d02c0d1e2470680070000302c0d1e05c920007000030740b0343aad80070000000c1d0040806c00600003ad41d02c0d1e00070001e0741402c0d1e03a700003075a202c0d020007000039180b03478170007000030740b2f4781d8007000030740b034f88580070000302c151e03a170007000030740b0342f170007000030740d3987906c0070000302c871e03a170007
  | 7, 3, 3 => 0x302c0daec3a1700070008f00c1d02c0d0e8007000030740b1e2ba17c007000030740b0342f0680070016d02c011e03a0680070000b034784745c068007000030740b3980817c007000910740b03408068007002b900c1d02c0d020007000030740d7183a06c00700c1d0a00b034789400080014302c0d1e03a1700070004e00c910740b0340070001e00c1d02c0dae03a70014100c0b034f91700070000302c011e03a664007
  | 7, 3, 4 => 0x30740b5743a2fc007002bd00c7702c0d0e8007000000740b0205f0680060001d02c0d8543a068007000038901d02c0d1e4007000032bc0b03408170007000039181d02c0d398007000030740d0201baf00070000302c018543a170007000034cc0b1e03a17c007000030740b054e60e800700000138030740b17c006000034540b1e03a17c007000f300c1d02c013980070001e00c1d0343a0201b7000032440b03478474137
  | 7, 3, 5 => 0x180307457004780e80080001d02d1f03408068007000030741702c0d02000700003950be02c0d1e0007002510742802c0d0e80070001d02c0d3991d068007000030100b034e60e8007000030742802c0d0800070004e00c1d02d1f0340070001d02c0d4103a0680070000000c1d02c0d1d00060001d02c0d1e01aaf80070001d02c0d0ea86068007000030740b0205f001a17000f300c1d034b906c0070001e00c1202c0d1e03a7
  | 7, 3, 6 => 0xf300c1d02d5d17c0070000302c0d39808170007000f300c1d02c0db000070000302c0d1e808170007000f300c0b03615170007000030740b0347886c00700003074c603478afc007000030740d85c3a06c0070000000c1d02c0d2900060001d02c0d1e121068007000030740b034782ec0070001e00c1d02c0d6783a7000030740b1e03a7b0007000030742802c0d0280070001d02c0d1e1530680070000000c1d02c0d208006
  | 7, 3, 7 => 0x30766202c7817c0070000002c0d0205c0680060000302c015743a1700070001d0f00b034080680070004e00c1d02c88034007000030740b0351e020007000001380302c0d1700060003e00c1d02c0d0940070004e00c1d0f00b034007000f300c1d0361d06c0070001e00c1d02c0db083a70000000c1d02c0d234006000030740b21cf80e8007000030740b036c1020007000f300c1d02c013e0007000030747702c010e8007
  | 7, 3, 8 => 0x302d1f1e03a1716770001e00c1d02c0d1e2507000032440b1e03a01c0070001d02c0d0e847068007000030100b034f80e80070000302c0d0205c001a170014100c1d02c2217c0070001e00c1d034785dc1b7000035b41d02c0d0cc0070000000c9102c0d0201360007c0a00b0355d0e80070001d02c880340806800700003b0c1d02c0d0200070000600c1d02c0817c0070001e00c1d02c0d1e04770000302c0d1e15c170007
  | 7, 3, 9 => 0x30740b0043a92c007000030740b036c80e80070001d02c0d0ea9c068007000f300c0b0355d1700070001d0500b03478474007000030740402c784740070000302c0db1c3a170007002c600c1d02c0d1e0007000030740b0e8082fc007000030740bb140d0e8007000030740b006c40e8007000030740d73c3a06c00700003074780e85f06c007001f100c1d02c0d020007000030742802c01020007000030740b00478904007
  | 7, 3, 10 => 0x1e1f0030740b034087000030740b0344712c00700000078030740b0342060000600c0b03408170007000030740d8c43a06c007000039880b03478170007000030740b0205fb2c0070000000c1d02c0d2a40060001e00c1d02c011e11d70000302c0d1e03a7e0007000030740b03408000f670001e00c1d0340806c007000000ac030740b0340060014100c1d02c010200070000302c0db283a170007000030740b036c90e8007
  | 7, 3, 11 => 0x30480b034784740070001eb34030740b0343a7000030740d0e81b8840070000334c0b03478474007000030f07a1e03a170007000f300c1d02c0817c00700000078030740b0340a6000032440b03401020007000037041d02c0d020007000030740b03616894007000030740b0205f06c007000038dc1d0343a06c0070014100c1d02c0da3c0070014100c0b03422170007000e100c1d02c011e0007000030740b03408002cc7
  | 7, 3, 12 => 0x13e00c1d02c441e000700003076d002c0d0200070001d02e1c03408068007000030100b036cf0e80070000302c881e03a01c0070001e138030740b0340870004e00c1d02e1c0340070007c0a00b0343a020007000030766202c0d398007000030740b0055d264007000f300c1d02c0d92c0070000302c010e808170007000910500b034780e81370007c00c1d02c58020007000030740bb380d02000700003034780e81b170007
  | 7, 3, 13 => 0x30740b188780e8007000032440b054780e8007000032441d02c0d0bc00700c1d15c0b7f8780e8008000000741402c0d020006000f300c9102c011e00070009600c1d02c0d11c007000039501d02c01020007000030743c1e8e60e800700c0b221fe004780e8008000030740b1e1772fc0070001d02c780e8070680070003e00c1d2500d1e00070001e00c1d02c7887c5f7000030740b0359e4740070001e00c2802c011e03a7
  | 7, 3, 14 => 0xc1d02c2f17c0060000000c1d02c0d380006000038000d1e03a648007000f300c0b034081700070025100c1d02c3a17c007000030767202c0817c00700000078030740b0040860003e00c1d02c0d0b0007000030740b036d12640070000302c0d0201b170007000030740b03478a240070000000c1d0342506c006000030740b03631568007000030740d3983a06c0070000000c09004780e80060001e00c1d02c0d398797
  | 7, 3, 15 => 0xcd302c0d02000600003075a202c0d028007000032bc9102c0d020007000030740b034080019870000302c88034010200070000302ce60e85f170007000030740b034471700070007c00c1d02c0d1f4007000038040b034780e800700003075a202c0d080007000c400c1d02c0d1d80070001e00c1d02c0d7183a7000030740b0340812c007000f300c1002c0d1e0007002d200c1d02c0d0e8007000030740b004a70e8007
  | 7, 4, 0 => 0xf300c1d02c0d29c007000030740b03447068007000030740b036d40e80070001e3cc030740b034b97000890a00b004780e80070007c0a00b034785dc00700003076d302c0d0e80070001d02c0d004080680070000302c011e177170007000030a00b0359e0e8007000030740b47c0d0bc0070001d02c0d1e03a808497000030745702c0d0200070000000c1202c0d0200060004e00c1d02c0d004007000032f80b03478000137
  | 7, 4, 1 => 0x30740b004e65dc0070000302c0db5c3a1700070000302c0d85616170007000030740b0343ab58007000f300c0b220011e0007000030740b1e03a8140070000000c0b0342f170006000030743c02c0d0bc0070009600c1d02c0d02000700c286880b004780e80080025100c0b0343a170007000039c80b03408170007000030740b0343a2ac007000030740b21c78b54007000030740b004990200070001e00daa02c011e03a7
  | 7, 4, 2 => 0x18030740b034010200080001eb6c030740b0343a7000030740b0355d93c007001a800c1d02c0d020007000030740b03408170007000030740db683a06c0070000302c011e03a824007000030740b47c0d128007000032440b0055d0e80070000000c1d02c0d3a0006002d900c1d02c0d0200070001d02c151e03a06800700003075a202c01020007000f30740b004780680070000302cf80e85f170007002d800c1d02c0d020007
  | 7, 4, 3 => 0x30740b0343ab780070001e00c1d02c0d73c3a70001d02c0d1e01ab74007000af0740b034080680070001e00c1d02c780e85f70000302c0d85577170007000030a00b00478474007000030740b3989917c007000030740b034200001370004e00caf0740b034007000030740d9d03a06c007000030743c034a70e80070000402c0d1e03a068007000035b41d02c0817c00700003b701d02c0d0200070000302c0d2dc08170007
  | 7, 4, 4 => 0x302c0d1e03a8300070025100c1d02c0d26400700141a60030740b03400700003075a2004780e9a170000302c0d3f8081700070013e00c1d02c7817c0070001e00c1d02c0d1e2e17000030740b0343ab8000700003074c603478474007000030740b0342f0004970000366c1d02c0d0200070000000c1d02cf70340060000302c0d57616170007001413cc030740b17c007000030740b0343ab7c0070000000c1d0342c06c006
  | 7, 4, 5 => 0x1e00c1d02c0d0ea2170000000c1d02c0d4380060000383c0b004780e8007000038801d02d600200070009600c1d02d1f020007000030740b3e09917c0070001d02c0d1e18b0680070000302c011e18b170007000035b40b0340817000700003b8c1d02c0d020007002e200c1d02c0d1e00070001d02c0d1e8080680070000302cbd1e03a170007001e100c1d02c0d0200070000302c0d1e03a8340070004e00c1d02c0d1e8007
  | 7, 4, 6 => 0x3e00c1d0340806c007000030740b0364f0200070004e00c1d02c0d001a17000f300c1d02c0d860007000030740bb900d1e0007000030740b1f80d11c0070001d02c0d1e15c068007000030740b034789a00070001d02c015743a068007000032440b0043a0200070000000c1d02c0d3f8006000030740b004080001370001e00c0b034780e85c70013302c0d1e03a068007000001381d02c0d0680060000302c0d39899170007
  | 7, 4, 7 => 0xc0402c784740060014100c1d02c0db940070001d02d1f1e03a069677000030740b03617474007000036301d0340806c0070000302c581e03a1700070009600c1d0f00b020007000030740b004e662c007000030740d11c0806c00700003074be02c7817c007000030740b2f4e60e8007000f300c1d6880d1e1a170001d02c0d0201a001a170000302e10004780e8007001413cc0302c0d1700070000000c2802c01020006
  | 7, 4, 8 => 0x6138030740b034007002e700c0b03478170007000030740b0357792c007000030740bb98e60e80070000302c0d3e0991700070000302c0d858081700070000000c1d3180d020006000030740b0ea7117c00700000078030740b0342560003e0740b1e03a17c49700003074780e8bf06c007000f300c1d02d7517c0070019500c1d02c3a17c007000030840b004780e8007000030740d0205f06c0070013e00c0b03478170007
  | 7, 4, 9 => 0x4e00c1d02c010e80070003e00ca602c0d0e80070001d0f07a1e03a068007000032440b004785dc0070000000c1d02c4717c006000039500b0347845c007000032f80b03478170007001410740b03422068007000f300c1d1e05f06c007000030742802c0d0b0007000030740b2f4f80e8007000060740b034080680070013e00c1d02c0d3980070000384c0b004780e8007000030740b160e60e8007000032441d02c0d11c007
  | 7, 4, 10 => 0x3074be02c0d398007000030740b03631474007000030740bba40d1e00070000000c1d02c010b4006000030740b47c0d11c0070000302c0d0ea71170007224030745702c780e80082240302c88004780e80080001d02c010e8080680070007c0a00d1e03a06c00700003076e802c0d0200070003e02c0d1e03a170497000f300c0b035751700070001d034780e81b0680070019500c0b0343a17000700003004780e81b170007
  | 7, 4, 11 => 0xf300c1d02d2a1e0007000030740b03408bb4007000032440b1e03a17c1370009600c1d02c0d080007000030740bbb03a17c0070004e00c1d02c0d06c007000030740b03408bac00700003074013983a06c0070001e00c1d02c0dba83a7000030740b24c780e80070000b1e03a17c5c068007000030740b2c00d02000700003075a202c0d0940070013e00c1d02c0d3e0007000030740d1e28506c007000030740b1e2a917c007
  | 7, 4, 12 => 0x302c0d0205c364007000030740b2200d11c00700c2815c0b004780e8008000030740b0355d88c007000030740b036ef0e80070009600c1d02c0d028007000032bc1d02c0d0bc0070000000c0b034471700060000302e7c03408170007000032441d02c0d020007000030743c02c0d11c0070013800c1d02c010e8007000030740b0351d8840070001d02c0d0201b068007000030740b03478bb8007000f300c0d1e01b170007
  | 7, 4, 13 => 0x30740b0340a17000700003036150e81b1700070000000c1d02d31020006000f300c1d034e606c007000030745702c01020007000030740b034201700070001d02ce60e85f068007000030761402c0817c0070000000c1d02c0817c006000030740b03408001da7000032441d02d2a020007000030740b2f68d0e80070003e00c1d02c0d30c007000030740b036150e80070001e00c1d02c0d9d03a7000030740d1e2f006c007
  | 7, 4, 14 => 0x30740b034200680070004e00c1d9c80b0340070019500c1d02c0d26400700141384030740b0340070003e0740b034f80e84970000380c1d02c0d11c0070001e00c1d02c0d4343a70013f00c1d02c010e8007000030740b47c0d0200070001e00c1d02c0db3c3a700003074013e03a06c007000030755d0e85f06c00700000078030740b0342c60007c00c1d02c0d0cc0070001d02c011e1770680070000302c0d1e2a9170007
  | 7, 4, 15 => 0x38500b034081700070000000c0b0340817000600003bc41d02c0d020007000030743c02c0d0200070001d02cf80e85f068007000030740b034e6aa4007000032440b0047862c007000030740b0340a068007000030740b0355d8d0007000030740b034085ec007000000740b0342f068006000032bc88004780e8007000032b00d1e03a170007000030740b034999c40070009600c1d02c010200070001d9c80b03408068007
  | 7, 5, 0 => 0x4e00c1d02cf7034007000030355d0e81b170007000030740b308780e8007000031dc0b004780e80070001e0f8030740b0340870007c0742802c0d020007000030740b0340888c007000030740b004081700070001d02c011e01a9200070013f3cc030740b034007000f300c1d034f806c0070001d02cb71e03a2d8007000031200b034780e80070000302cb5004780e8007000030740b034250001370000b034e60e85c068007
  | 7, 5, 1 => 0x30740d1e24106c0070000302c0dbc83a17000700003075a202c0d0b00070f80302c88004780e8008000030740b004080680070001e00c1d02c780e8bf70001e00c1d02c0d0205f70001e00d8c0740b034087000032440b160780e8007000030740b034082d8007000f300caf2200d1e00070001e00c1d02c0d11c087000030740b8700d11c0070f8030740b034a70e80080001d0500b1e03a17c0070000000c1d02c010cc006
  | 7, 5, 2 => 0x30740d0ea4b06c007000030480b1e03a17c0070001e00c1d0240d1e03a70000334c0b1e03a17c007000030f00b1e11d170007000032440b034f80e81370000302ccf004780e80070000302c0d0205c001677000030740b03408001bb70000b034f80e85c068007000030743a0205f06c0070000302c0d1e2f31700070009600c0402c780e80070000600c1d02c0d0bc00700003074280340806c0070000380c1d02c0d020007
  | 7, 5, 3 => 0x3076f40343a06c007000030740b0340111c0070001d02c011e18b0680070016d0740b034080680070001402c0d1e03a1700070000302c011e03a3640070001e3cc030740b1e05f70001d02cbd1e03a068007000038dc1d02c0d1d8007000030745702c7862c0070000302cbd03408170007000030740b034088d00070004e00d6d0740b0340070001e00c1d034784741b70000302c0d1e03a358007000030740b03408664007
  | 7, 5, 4 => 0x30740d1e0c506c007000030343a0201b1700070000600c88004780e8007000030740bace740e80070001e00c1d03478aa41b7000030743c02d1f0200070001e1f02802c0d1e03a7000030743c02ce64740070001e00c1d37c0d1e03a70f803075a202c0d0200080001e0740b034780e81a70001e00c0b004780e85c70001d02c0d398990680070000302c0dae03a17000700003244011e03a06c007000030740b6783a17c007
  | 7, 5, 5 => 0x1e3cc0302c0d1e05c70000000c1d02c0d278006000030740b0343a238007000039501d0340806c007000030740b03478bd8007000030740b03408a9c0070001e00c1d02c013983a700003074785dc5f06c0070013e0740b034780680070007c0a00b160780e80070001d02c581e03a068007000f300c0b2f4781700070001d0500b034e60e8007000030740b0343abd4007000030740d5749906c007000030740b034084ec007
  | 7, 5, 6 => 0x600c1d6880d020007000030740b03ce60e8007000032441d02c0d080007000c400c1d02c0d0e8f67000030740b034471d0007000030480b034e60e8007000030740d1e03a3c40070000302cbd8543a170007002f700c1d02c0d020007000030740b9ac010e80070000302c0d6783a17000700000078030740d0201b60001d02c0d3e0990680070000023c030740b0340060014100c1d02c0d87c007000030740b0342c000137
  | 7, 5, 7 => 0xc1d02c2017c0060001e00c1d02d5d0e85f7000ea138030740b034007000030740b1e11d2fc00700000140030740b034006000030740b1f8010200070001e00c0b036150e85c7000032441d02c0d028007000030740b034472080070001e3cc030740b034e67000030740b0343abe400700003be01d02c0d0e8007000032bc1d02c0d11c0070001d0500b034f80e80070000302c0db083a1700070001e00c1d02c0d0cc007
  | 7, 5, 8 => 0x30740b03478bf0007000030740b47c0d080007000f300c1d02c011e0007000030747702c0d7d800700003bec1d02c0d0200070001e00e910740b0340870001d02c0d0ea710680070000000c1d02c0a17c0060009600c1d02c0d094007000f30740b03575068007001950740b0343a06800700003034785dc1b170007000030740b036fa92c0070001d004780e81b0680070007c00c1d02c0817c0070001e00c1d02c013e03a7
  | 7, 5, 9 => 0x1ea5c030740b0343a700003075a20340806c0070000302cbd004780e8007000032441d02c01020007000f30740d1e01b0680070001e00c1d02c0d1e2327000030740b034251700070004e00c1d02e7c034007000030740d3997706c007000030740b47c0d0280070004e00c1d02c0817c0070000000c1d02c0d2d0006000030480b034f80e8007000030740b0347a11c0070000334c0b034f80e8007000030740b1e03a3f0007
  | 7, 5, 10 => 0x30740b03408208007000032bc1d02c0d020007000030740b006150e8007002fd00c1d02c0d020007000030740b0359e2640070007c00c0b034081700070000000c0b03420170006000030743c02c0d080007000038dc1d02c0d020007000038000b034081700070007c0a00b03478474007000030100b034780e80070000000c1d02c78314006000000740b034470680060001d02e7c034080680070000302c011e11d170007
  | 7, 5, 11 => 0x1d02c0d1e2a9068007000030740b004e64740070001e00c1d0a00b0340870000302c0d1e2fe1700070001e00c1d02c0d1e24170182802c0d004780e8008000030740b0043aa180070000302d0a1e03a17000700003074c61e03a17c007000030740d1e21f06c007000034240b034780e8007000060747e004780e80070000000c1d02c082fc0060000000c0b0340a170006000030743c02c0d0280070000324409034780e8137
  | 7, 5, 12 => 0x30740b458780e80070004e00c1d8500b03400700000138030740b0340060000600c1d02c0d11c007000f300c1d02cb917c007000f300c1d02c0d8540070001e00c1d02c0d0ea4b70000302c7887c5f170007000034440b004780e8007000032200d1e03a4400070009102c0d1e03a0681370000000c1d0240d020006000035b41d02c0d0bc007000f300d6d02c011e00070004e00c0b03408170007000030740b47c01020007
  | 7, 5, 13 => 0x30a00b004e60e8007000030740b034200004970000302c0d7183a170007000033180d1e03a170007000030740b85c3a17c0070000302c0d8551d170007000030740b036ff0e80070001e00c9102c011e03a7000001f02802c0d0200060001e00c1d02ef40343a70000000c1d37c0d020006000030740b220010200070001d8500b03408068007000000740b034080680060000000c0b00408170006000030743c02c01020007
  | 7, 5, 14 => 0x1d05009034780e8007000030740b0344706c0070004e00c1d02c0d0016770001e00e540740b034087000032441d02c0d07c007000f300c0b034b91700070001e00c1d02c785dc5f700c1d0a1a202c0d0200080001d02c0d1e03a480007000030740b036d10e8007000030100b47c780e80070001e00c1d6a80b034087000032bc88054780e80070009600c1d02c0d0b0007000030740d0201b000137000030740b39a1f17c007
  | 7, 5, 15 => 0x30740b00408000497000030740b03408824007000030740b034085a00070001e00c1d02c0d29c3a70001d0f00b1e11d068007000030a00b004f80e80070000302c0d85c3a170007000030740b73c3a17c007000030740b034250030170000600c1d02c0d020007000030740b034f845c007000032440b0359e0e80070001d02c0d0201a0016770013e00c1002c0d1e00070001e00c1d02c0dc00087000030740b0342c170007
  | 7, 6, 0 => 0x30740b035c6264007000030740b034080020470001e00c0b034785dc5c70001e0740b004780e81a700003074c6034f80e80070001d02c0dae03a0680070000000c1d02c0d2ac006000030740b8c43a17c0070001d02c0d0201ac0c00700003074bc02c0d02000700000014030740b0340060001e00c0b220011e03a7000030740b0342c0680070001e00c1d02c0817c0070000302cbd1e177170007000030740b037020e8007
  | 7, 6, 1 => 0x1e00c1d02c0d399777000034cc0b4c8780e80070000302d311e03a1700070001202c0d1e03a0680070003e00c1d02c0d0cc0070000302c0d73c3a1700070001d02c0dc183a0680070000302c780e85f170007000030740b0351d92c0070008f138030740b034007000030767202c0d11c00700003c141d02c0d02000700003c101d02c0d020007000030752b034780e8007000030752a1e03a06c0070000302c0d1e03a4a4007
  | 7, 6, 2 => 0xc1d02c2517c006000030740b034b711c0070013e00c1d02c0d230007000030740b3983a17c0070007c00c9102c0d0200070001d02c0d6783a068007000f300c1d02c7801c007000030770702c0d0200070000302c0d8c43a170007000030760f02c0d0200070001e00c1d6880b034087000032440b00478474007000030740b034080024c70001e00c0b034081700070001e3cc1d02c0d1e01a7000032441d02c0d094007
  | 7, 6, 3 => 0x96074b71e03a06c007000030742102c0d02000700003c341d02c0d0e8007000032bc1d02c0d080007000030740b47c0d0940070030c00c1d02c0d020007000030740b0370b020007000030740b8400d0200070001e00c1d02c0d1e21f7000030740b034088080070000302d371e03a1700070026a00c1d02d281e0007000030740b03517c280070030900c1d02c0d020007000030770802c0d0e8007000030740b4d0780e8007
  | 7, 6, 4 => 0x1430740b004780e80070000000c1d02c16020006000030761302c0d020007000030740bc380d020007000035b41d02c0d11c0070000000c9102c01020006000030740b035cf2640070000302c0d3983a1700070009600c1d0340806c007000030740b21c0d020007000030740b036d70e8007000030740b036158580070013f00c1d0343a06c007000030747a1e03a4ec007000032bc1d02c0d0280070001d034785dc1b068007
  | 7, 6, 5 => 0xf300c1d02c151e0007000030740b036155dc007000032bc1d02c010200070007c0740b03408068007000000740b03420068006000030740d0201b1700070001e00c1d02c0d8e43a70007c138030740b0340070001402c0d004780e80070001d02c011e11d068007000030100b004780e8007000032f04802c780e8007000030740b0340865c007000030740b03478c40007000030745702c78474007000030740b03478c3c007
  | 7, 6, 6 => 0x35b41d02c0d0200070000000c1d02c2c17c0060001d02c7887c5f068007000030740b2f4780e80070000302c0d0205c7100070014100c1d02d600e8007000030740b034fe020007000f300c0402c0d1e00070004e0740b03408068007000032441d02c0d0b0007000030740d0201b0680070000000c1d02c0d490006000f350c1d02c0d1e00070001e00c1d1e03a17c1b70000351c0b004780e80070000000c1d0343306c006
  | 7, 6, 7 => 0xc1d0f00b0bc0060001e00c0d1e03a06c5c70001e00c1d02d2a1e03a7000030740b00408001a170031300c1d02c0d020007000030740b47c0d0b0007000000740b004080680060031200c1d02c0d020007000032f4780e81b170007000030740b03478c440070000600c1d02c0d080007000034cc0b004780e800700000138030740b004006000910500b004780e80070000302c0dba83a1700070000000c0b22001020006
  | 7, 6, 8 => 0x600c1d02c010200070004e00c1d02c0d2ac007000030766202c011e0007000030740b9f00d11c007000036301d02c0817c0070001e00c1d034e60e81b7000030740d1e03a558007000030740b11c0817c007000f30740b034b9068007000032bc1d2200d0200070000000c0b0342c170006000030743c02c0d0b00070003e00c1d02c0817c007000f300d3302c0d1e00070013e00c1d02c0d1e0007000030740b5840d020007
  | 7, 6, 9 => 0xf8030740b2200d02000800000078030740b034ed60001e0740b034785dc1a70001e2581d02cb71e03a70003e00c0b0340817000700003074784745f06c007000030740b1e31417c007000ea00c1d02c0d02000700003074091e03a17c00700003074011e03a06c007000030740b03408001b77000030f00402c0d020007000f300c1d02d1f1e1677000030740b2d40d020007000030744802c780e8007000030742802c0d0cc007
  | 7, 6, 10 => 0x30740b1e03a5a16770001d02c0d73c3a0680070007c0a00b1e03a17c0070001e258030740b034087000f300c1d0f07a1e0007000030740b034470c00070000302c780e8bf170007000030740b0342c0004970001d02c780e85f0680070000302c0d0205f1700070f8030740b2d40d1e03a80000000c1d6880d021a16000036300b034081700070001e4fc030740b0343a70000302c0d11c081700070000607561034780e8007
  | 7, 6, 11 => 0x32441d0340806c007000030240d1e03a1700070001e0740b03408068007000030740b03408364007000030740d0201bbac007000030740b2f408170007000030761402c0d11c0070001e138030740b0340070000000c1d02c0d11c0060001d02d311e03a0680070014100c7702c010e80070007c00c1d02c0d0bc0070000307478aa45f06c007000f300c1d0347806c0070001e00caf2200d1e03a7000030740b0040806c007
  | 7, 6, 12 => 0x307409034e60e80070000337c0d1e03a1700070000b034780e85c0680070000000c1d0205f06c006000030740d8543a06c0070000600c1d2200d02000700000078030740b03433600003075a202c0d3900070000600c1d0f00d020007000030740b5bc780e8007000030771502c0d0200070024d00c1d02c0d020007000030740b3983a2fc007000035b4011e03a06c0070001e00c1d02c0d0205c700003034784741b170007
  | 7, 6, 13 => 0x3c581d02c0d0200070007c0a00b034e60e800700003074df034e60e80070001d02c0d3983a0680070000302c013983a170007000030740b21c785dc007000032440b4a8780e81370000302e150e85f170007000030740b034080c0007000030751f0340806c0070000000c1d02c010bc006000030740d3991d06c007000030740b034110200070000303478aa41b1700070001e00c1d02c0d0201a70000000c1d02c0d14c006
  | 7, 6, 14 => 0xc1d02c0d2380060014100c1d1140d0e80070000302c0d1e03a5ec13700003075a202c0d0cc0070008f0f8030740b0340070000302c0d1e03a184007000030740b03408440007000030100b034785dc0070001d1f80d1e03a5d80070001d02c0d0201a0025670000000c0d0201b1700060000000c1d02d2a020006000030743c0340806c007000035b41d02c0d080007000030740d39aa906c0070001e00c0b2f4780e85c7
  | 7, 6, 15 => 0xc1d02c0d190006000030740b03408c0c007000035b41d02c010200070000302c0d1e03a614007000032bc1d02c15020007000032bc1d02c0d0b0007000030740b2f40d020007000030742802c0817c0070000000c1d02c0d26c0060000302c0d0205c648007000030740b0205f0029a7000030740b03478bcc00700003c5c1d02c0d0200070000334c0b148780e8007000030740b03408a400070008f00c1d02c0d11c007
  | 7, 7, 0 => 0x3074d102c0d020007000030761c0340806c0070008f00c1d02c0d0200070001e0740d1e03a06c1a7000030500b004780e8007001413cc030740b0040070001e00c1d02c7e0340870001e00c1d02c784745f70000000c1d02d3a0340060014300c1d02c0d0200070001d0500b4a8780e8007000002581d02cb7020006000000740b0341a2a0006000030740d0201b0004970001e00c1d02c011e03a7000030740b004e6264007
  | 7, 7, 1 => 0x30740b0205f2fc0070000000c1d02c0d15800600c1d085a202c0d1e03a8000030740b0359e0e80070000000c4802c780e80060000302cbd1e11d170007000000740b0342c0680060000302c0d85499170007000030751102c0d020007000030a00b03408170007000030740b034330001370000000caf2200d0200060000302c09004780e800700003074780e80706c007000030480b034780e80070001e00c1d02c0d0bc007
  | 7, 7, 2 => 0x3e0740b034080680070000000ccc0740b0340060004e0f8030740b0340070000600c04034780e80070003e0740b004780e8497000030740b034080020b70001e0181d1f80d1e03a7000030740d0040806c0070000302ef40343a17000700000078030740b0205f6000030740b1e11d4ec007000036400b004780e80070007c00c1d02c0d11c0070001e00d6d02c011e03a70001e00c0b034784745c70001e00c910740b034087
  | 7, 7, 3 => 0x960480b2dc780e800700003074871e03a06c00700003075a602c0d11c0070001d02c780e8bf0680070000000c0b2f4081700060001d02c0d0205f068007000032440b004e60e80070018c0740b034080680070000302c011e03a6480070004e00c1d02c0d17c0070001d02c0d11c080680070001e00c1d02d1f0340870004e00d8c0740b0340070f8030740bc600d0200080000600c1d02c0d0b00070004e00c1d02c0d11c007
  | 7, 7, 4 => 0x3075a202c0817c0070183e00c1d02c0d020008000030740bc640d398007000030100d1e03a06c0070009600c1202c0d020007000030f0041e8780e80070001d0240d1e03a0680070007c00c1d02c0d0200070001e00c1d02c88034087000030760002c0d020007000000780302c0d0205c60001e00c1d0f00b034087000030480b47c780e80070000000c1d034b406c0060000000c1d02c0111c00600003074151e03a06c007
  | 7, 7, 5 => 0x3075a602c0d020007000032440b004780e81370000302c0d1e03a6659870000b004780e85c068007000032bc1d0340806c007000030740b035fe020007000030483c02c780e80070002802c0d1e03a65c007
  | 8, 0, 0 => 0x35b41d02c0d3e03a002000000030740bc6c0d0200070007c00c1d02c0d1e0760020000181d02c0d1e03a06800800000078030740b0343a021c0000c1d02c0d1e03ac6800800003075a202c0d5743a00200000c0b034788583a1700080000000c1d02c0d7183a001c0000003074c6034780e8007000f300c1d02c0d1e00004e000000030740b004b90e800700000000030740b004080018003cc038801d02c0d1e0008000030742802c0d1e17700200000c1d034780e85f06c008
  | 8, 0, 1 => 0x3075a202c0d0e8080020003cc1d02c0d1e03a068008000030740b034786783a00200000c0b9f00d1e03a170008000032441d02c0d1e03a0020000001e00c1d02c0d1e17770001d02c0d1e03a06c1a002000000030740b004781d8007000030740b47c0d1e0f9002000000030740d0e97506c0070001e00c1d02c0d1e11d002000000030740b036170e80070000000c1d02c783e45f001c0000c910740b034783e4008000035b41d02c0d1e099002000000f300c1d02c0d2e4007
  | 8, 0, 2 => 0xc1d02c0d8c43a001c0000c1d02d1f034780e8008000030740b034e60ea4b0020000001e00c1d02c0d020007000030740b9f00d3983a002000000030740b4c4780e8007000030745702c011e03a002000000030740b035cf0e80070000000c0b034783e45c001c00018030740b0347889c008000030743c02c0d1e0f900200000c1dc700b034780e80080000000c1d02c780e85f001c0000c910740b4a8780e8008000030740b0355d0e80004e00000c0b034780e85c364008
  | 8, 0, 3 => 0x7c0742802c0d1e03a00200000c1d02c0d1e03a88c008000030740b9f00d1e0990020001f0030740b03478020008000030740b004780e85c00200000c1d8a80b1e03a17c00800003075a202c0d1e1770020000000302c0d1e03a17000700003bc41d02c0d1e03a00200000c1d0f00b034780e80080000000c1d02c0d0ea21001c0000c1d02c0d1e03a5ec0080000000e370740b0343a001c00000030740b034e63e40070009600c1d02c011e03a0020000767202c0d1e03a068008
  | 8, 0, 4 => 0x1e00c1d02c0d1e07600200000c0b034780e85c001678000f300c1d02c0d1e05c00200000c1d02c0d398a70e80080013e0f8030740b0347800200000c1d0a00d1e03a06c008000030740b004780e81a002000078030740b034780e85f800000000030740b03425001800000030740b034e60e8007000000794100c1d02c0d0e9c0000c1d02c0d1e03a2d8008000030740b034783e40012600000c1d02c0d0e808000138000963cc030740b034780020000783e00c1d02c0d1e03a8
  | 8, 0, 5 => 0x14100c1d6880b0343a00200000c1d02c0d1e03a4ec008000030743c02d1f1e03a00200000c1d8a80b034e60e8008000030740b034785dc0004e03e00c1d6880b034780e80090000000c1d02c0d1e28f001c0000c1d02c0d8543a1700080014100c1d02c0d2643a0020005b41d02c0d1e03a0680080000000c1d02c011e008001c0000c0b2f40d1e03a170008000030740b034780ea3400200000c1d02c0d1e03a6640080014100c1d034780e81b00200000e2a02c0d1e03a170008
  | 8, 0, 6 => 0x7c00c1d02c780e85f00200000caf0740b036390e8008000030740b1f8011e03a0020000000000c1d02c0d0b00060000600c1d6880d1e03a00200000c1d8a80b03478264008000030740b0355d0e85c0020000f8030740b03478474008002f700c1d02c0d1e03a002000000030740b036740e800700000078030740d1e03a06dc0000c1d02c0d85c780e8008000030743c02c0d1e264002000ae54100c1d02c0d0e8008000039501d034780e81b002000258030740b0355d0e8008
  | 8, 0, 7 => 0x1d02e7c034780e81a00200000c1d6880d1e03a06c008000032441d02c011e03a00200000c1d02c0d8c4780e8008000000f8030740b03408001c00078030740b034780200080000000c1d02f1d0e85f001c00258030740b0343a020008000f300c1d02c0d4a07800200000efb0740b034780e8008000030740d1e0990e81b00200007803a441d02c0d1e03a80014100e200740b0343a0020003cc030740b03478003018000032bc1d02c0d1e0f900200000c1d02c0d5743a068008
  | 8, 0, 8 => 0xf300c910740b0347800200000c1d8f00b034782640080001e00c1d0a00b034780ea0000001d02c0d1e0f90680070000000c1d02c780e8bf001c0000f1e0740b034780e80080000000c1d02c0d0205f001c0000caf0740b034780e8008000030740b0343a0205c00200000c1d02c0d39a810e80080000000d8c0740b03408001c00bf4030740b034780e80080007c00c0b034780e85c00200000e370740b034780e80080000000c1d02c0d11c08001c0000e0002c0d1e03a170008
  | 8, 0, 9 => 0x30740b220011e03a0020000001d02c0d1e03a06800700000a60030740b03478001c000000302c011e03a170007000030743c02c011e03a00200000c1d02eb3034e60e8008000039501d02cc81e03a002000000f300c1d02c7817c0070009600c1d02c0d1e1770020000794100c1d02c0d1e03a80000000c1d034784741b001c0000c1d02d1f035030e80080007c00c1d02c0d3983a0020000000307409034780e8007000030740b0343a0201a00200000c1d02d1f004780e8008
  | 8, 0, 10 => 0x30740b03479001803074286880b034780e8009000032441d02c0d1e153002000000030740b004e60e800700000504030740b03476001c0007803075aa02c0d1e03a80007c00c1d02c0d3e03a002000c7cf300c1d02c0d1e00080003e00c1d02c0d1e07600200000c1d034780e81b000138000030740b034785dc5c002000000030740d1e2a906c0070000600c1d02c0d1e0f90020003cc030740b47c0d1e0008000001f02802c0d1e03a001c0000003074df034780e8007
  | 8, 0, 11 => 0xc0b036150e85c001c0000e240740b034e60e8008000030740b004780e800126000000f300c1d02c0d398007000030740b034780ea0900200000c1d02c0d1e03a5a0008000032441d02c0d5743a002000018030740b034780e80080001d02c0d1e03a0680059e000078030740b037001e03a800000000030740d0201b0018003cc030740b2200d1e00080001e00e540740b034780ea00000c1d02c0d1e177068008000003cc0302c0d1e05c001c003cc030743c02c0d1e0008
  | 8, 0, 12 => 0x30743c02c0d5743a00200007803075a202c0d1e03a80001e00c0b034780e85c002000000f300c1d02c0d3e00070000000c1d1dc0b0343a001c00258030740b03478570008000f300c1d02c0d1e234002000078030740b034782643a8000030740b47c0d5743a00200000f050740b034780e8008000030742802c0d1e11d0020000740b034780e81ac0c00800003074bc02c0d1e03a002000000030740b004f80e80070000000c1d02d5d0e85f001c00078030740b1e03a17c008
  | 8, 0, 13 => 0x3e00c1d02c0d1e008002000c30030740b034780e80080000000c1d02c3a0205f001c0000c1d02c0dc2c780e8008000030740b8400d1e03a002000000030742802c0d0200070000000c1d02c0d1e241001c0000c1d02c0d1e03a8080080030900c1d02c0d1e03a00200000c910740b0343a0200080007c00c9102c0d1e03a00200000c1dc1c0b034780e80080000000c1d034781d81b001c0000c1d83c0b034780e80080013e00c1d02c0d1e0990020000000302c0d5743a170007
  | 8, 0, 14 => 0x1e00c1d02c0d3e03a00200000c1d02c0d5743a000498000030761302c0d1e03a00200000c1d02f0e034780e80080000000c9102c011e03a001c00000030740bbd00d0e80070009600c1d034780e81b002000000e100c1d02c0d1e0007000030740b21c0d1e03a0020003114100c1d02c0d0e8008000f300c1d02c0d0047800200000c1d02d1f0343a02000800000078030740b03478475c000014100c1d02c0d0200070000000c1d02c0d0ea4b001c0000c1d0840b034780e8008
  | 8, 0, 15 => 0xc1d02c0d29c3a001c0000c1d6880b03478474008000030740b47c0d1e17700200000000078030740b034086000030740d1e03a06c1a00200000c1d0a00b034781d80080000000e540740b03408001c00000030740b1e17717c007000032bc1d02c011e03a0020001f01d02c0d1e03a068008000030740d1e03a06c5c002000000030740b0355d2640070000000c0b0343a0205c001c0000c910740b034785dc008000030743c02c0d0e80800200000c1d02c0d1e03a65c008
  | 8, 1, 0 => 0x30740b5840d1e03a0020003cc030740b0347a1e00080000000c1d02c0d26408001c0000c1d02c011e03a001a180031300c1d02c0d1e03a00200000c1d02c0d0e8080004980000000c0b034785dc5c001c00000030740d1e00806c007000030743c02c0d1e1770020000001d02c011e03a0680070031200c1d02c0d1e03a0020000000302c88004780e8007000035b41d02c0d1e03a00200000c1d02c01398780e8008000f300caf0740b0347800200000c0b034780e85c710008
  | 8, 1, 1 => 0x30747702c0d1e03a002000000030740b0347887c007000030f00402c0d1e03a00200000c1d02c0d1e11d0001380007c00c1d02c0d1e23200200000c1d02cb5034780e80080000600c1d02c011e03a0020000001e00c1d02c0d1e0767000f300c1d02c0d1e00068600000c1d02c0d1e2160e80080000000c1d6880b03408001c0000caf07488034780e8008000003cc1d02c0d1e01a001c000f8030740b1e03a17c0080000000c1d02c0d39977001c0000c1d6880b036ad0e8008
  | 8, 1, 2 => 0x1e0740b034780e81a002000000030740b03408000137000030740d1e03a06eeb00200000c1d02cbd1e03a170008000f300c1d02c011e03a0020000f8030740b034e60e8008000030740b004780e81b0020000789600c1d02c0d1e03a80000302c0d1e03a17c5c00200000c1d0a00b034780200080000000c1d6880d1e03a685c00018f300c1d02c0d1e00080f8030740b2200d1e03a0024000f80302c0d1e03a170008000032bc1d02c0d5743a00200000c1d02c0d1e177000498
  | 8, 1, 3 => 0x30751f034780e81b00200000c1d9c80b004780e80080003e00c1d02c0d3e03a002000078030740b034780e81a8000032bc1d02c0d0e80800200000003074780e85f06c007000f300c1d02c0d1e01b0020000180307488034780e800800000078030740b0362c0e9c00018030743c034780e8008000030771502c0d1e03a002000934030740b034780e80080001e00c1d02c0d1e03a17200000c1d02c0d3983a17c008000032441d034780e81b0020000001d02c0d5743a068007
  | 8, 1, 4 => 0x302c0d1e03a1719200200000c1d02c780e85f0029a80000000c1d034e60e81b001c0000c1d02c0d1e03aa400080009600c1d02c0d1e11d00200000caf0740b034785dc008000030740b034780e9100020000001d02c0d0e8080680070001d02c0d1e03a0680095a0003cc030767202c0d1e00080000000c0d1e03a06c5c001c00000030740b4a8780e800700000138030740b0343a001c0000c1d0f00d1e03a06c00800003c581d02c0d1e03a002000018030740b0355d0e8008
  | 8, 1, 5 => 0xc1d034f80e81b001c000001d02c0d1e1770680070014100c1d02c780e85f00200050c030740b034780e8008000002581d02cb71e03a001c0000c1d034780e81b000498000030740b034782651700200000c1d02c0d1e03ac0c0080000600c1d02c0d0e80800200000d6d0740b004780e8008000030740b034784745c00200000caf0740b054780e8008000030740b2f40d1e03a00200000c1d0a00b1e03a17c00800003c801d02c0d1e03a002000000030740b03499028007
  | 8, 1, 6 => 0x30740b0343300180000e540740b1e03a17c0080000600c1d02c0d1e177002000078032441d02c0d1e03a8000030740b1e03a17cbf0020005040302c0d1e03a1700080000000c1d02c0d0205c001c000001d02c0d1e01a920007000030751102c0d1e03a00200000c2802c0d1e03a1700080000000caf2200d1e03a001c003cc035b41d02c0d1e000800000258030740b03408001c0000c1d02c0d1e11d068008000004fc030740b0343a001c00078030740b1f80d1e03a8
  | 8, 1, 7 => 0x30740b1e0990e85f00200000d6d0740b0355d0e8008000039500b034780e85c00200000c1d0a00b034f80e80080000000c0b2f4780e85c001c000740b034780e85f0680080001e00c1d02d1f034780ea03e00c1d02f18034780e80090003e0740b034780e81a002000504030740b034e60e80080026a00c1d02c0d1e03a002000000030740b03408068007000030740d004780e81b0020000001e00c1d02c780e85f7000030763c02c0d1e03a00200000c1d0a00b034e60e8008
  | 8, 1, 8 => 0xc1d02e6b0343a001c0000c0b034782643a170008000f300c1d02e7c034780020000001e00c1d02c0d3983a7000032bc1d034780e81b00200000c1d02c0d7f8780e800800003075a202c780e85f00200000e540740b034e60e80080183e00c1d02c0d1e03a002400504030740b034782640080009600c1202c0d1e03a0020001f0030740b034780e80080001e00c1d02c88034780ea00000c1d8000b034780e8008000000780302c0d1e03a171c00078030743c02c0d1e03a8
  | 8, 1, 9 => 0x3cc030740b03478001c00504f300c1d02c0d0e8008000030740b47c0d1e11d002000000030740b036830e8007000000740d1e03a06c1a001c0000c1d02c0d398990e800800000078030740b034f80e9c00000030740b1f80d020007000036880b034780e85c002000000030740b1e11d17c007000035b41d02c0d0e80800200000e540740b034782640080000000c1d02d601e03a001c00000030740b004780e8007000032441d02c0d1e11d002000934f300c1d02c0d1e0008
  | 8, 1, 10 => 0x181d1f80d1e03a001c0000d6d0740b034785dc00800000000030740b0205f00180000c1d0100b034780e80080000600c1d034780e81b002000000030740b036150e80070030c504030740b0343a002000000035b40b004780e80070000000c0b034784745c001c0000c1d0f00b034784740080000000c910740b03408001c00078030740b8a00d1e03a80013e00c1d02c0d1e03a00200000c1d02c780e85f00013800003074c602c0d1e03a00200000c1d6880b034e60e8008
  | 8, 1, 11 => 0x910741402c0d1e03a002000000030740b2200d020007000030740b0347847400126000174030740b034780e8008000000000302c0d0205c001800000030743c02c0d020007000030740b034780e976002000000030740b47c0d0200070000302c0d1e03a1700004e000000030740b034e647400700003075a202c0d3e03a0020003cc030740b034780016780000000c1d02c0d4103a001c00000030740b0343aa180070001e00c1d02c0d004780ea000504030767202c0d0e8008
  | 8, 1, 12 => 0xc1d02e1c03408001c001f0030740b004780e80080009600c1d02c780e85f0020000001e0740b034780e81a70000000c1d2f00b1e03a001c009501d02c0d1e03a0680080000000c1d02c0d02000125c00078030740b0347a1e03a8000f300c1d02e1e03478002000948030740b034780e8008000030740b034f80e80004e000000030740b0343aa700070001e00caf0740b034780ea00000c1d034780e81b0024c80000000c1d02c0d0e847001c0000d330740b034780e8008
  | 8, 1, 13 => 0x35b41d034780e81b002000000030740b03401020007000030740b1e03a17c1a0020000780600c1d02c0d1e03a80009600c0b034780e85c0020000740b034782643a0680080014100c1d1dc0b0343a00200000c2802c0d004780e80080007c3cc030740b034780020000740b034780e81a978008000030740b1e03a17c5c00200000c1d02dfe004780e80080000302c0d1e03a17000662000000030740b1e03a01c007000030740d2dc780e81b002000224030740b034780e8008
  | 8, 1, 14 => 0xcaf0740b03408001c00258030740b034f80e8008000000740b034784741a001c00000030100b034780e80070000050c1d02c0d1e03a001c00078030740b034780e81b8000030740b034e60e85c00200000c0b034780e85c0680080000000c1d02c151e03a001c00000030740b21c780e8007000003cc030740b00478001c00504030740b9f00d0e80080009600c1d02c0d3983a00200000e650740b034780e80080001d6880b034780e81a00200000caf0740b03478474008
  | 8, 1, 15 => 0x1d02c0d0201a00180000c1d02c0d3e03a0680080001e00c1d02c011e03a002000000034cc0b034780e8007000000004e00c1d02c0d00180000c1d02d31034780e8008000030740b1f8780e85f002000018030740b034784740080000000c1d02c0d1e808001c00078030767202c0d1e03a8000030740b034f80e85c00200000c1d02c0d1e03a7300080001d02c0d1e03a0680004e0000f8030740b034780e8008000030740b034e60e81a0020007840302c0d1e03a170008
  | 8, 2, 0 => 0x30740b1f80d3983a002000078035b41d02c0d1e03a80000000c1d0f07a1e03a001c0000c1d37c0b034780e8008000060f81d02c0d1e03a0020000014100c1d02c0d08800700000018030740b03408001c00000030766202c0d1e00070000302c7e034780e85c00200000e820740b034780e8008000032441d02c780e85f002000078f300c1d02c0d1e00080000000c1d02d1f1e03a59dc00078030740b034b71e03a80000000c1d02c0d02000685c0000c1d9f00d1e03a06c008
  | 8, 2, 1 => 0x960740b034780e81a002000000030740b3983a17c007000030740d1e03a06c0059e00000c0b47c0d1e03a170008000030740d1e03a06e9000200000c910740b034e60e80080000000c1d02c0d0201b001c0000c1d02c881e03a17c0080000000c0b1e03a17c5c001c0000c1d0f00b1e03a17c0080008900c1d02c011e03a0020001f0030740b034785dc008000032440b034780e85c00200000d900740b034780e80080000000c1d034780e81b001c0000c1d02d1f1e03a17c008
  | 8, 2, 2 => 0xc1d02c0d2dc08001c00a74030740b034780e8008000035b41d02c0d1e11d00200000c1d02c88034e60e80080000000c0b034e60e85c001c0000c1d0f00b034e60e80080001d02c0d1e03a06a9b00200000c910740b034780e8138000030740b1e03a17c001260000000000c1d02c0d0bc0060001d02c0d1e03a1701a002000000030767202c0d0200070000302c88034780e85c00200000c1d02d1f034e60e8008000030f00b034780e85c002000000030740b004785dc007
  | 8, 2, 3 => 0x1e00c1d02c0d1e1770020000001e00c1d02c0d1e03a7000f30f8030740b03478002000000030740b034e62640070000000c1d02c011e18b001c00000035b41d02c0d0200070000000c1d02cbd1e03a001c0000c1d02c0d1e03a2fc00800003076ab02c0d1e03a00200000c1d6a80b034780e8008000030740b036aa1e03a0020000f8030740b004780e80080000302c0d1e03a1700012600000c1d02c780e85fa9c0080000302c0d1e03a6645c002000078030740b9f00d1e03a8
  | 8, 2, 4 => 0x3cc030740b03575001c0000003074011e03a06c00700003075a202c0d1e03a00200000d6d0740b036b80e8008000032441d0240d1e03a00200000c1d02c0d004e60e8008000032bc1d02c780e85f00200000c1d0480b034780e80080000334c1d02c0d1e03a00200000c0b034011e03a170008000004f8030740b03478001c00000030740b160780e80070007c00c1d034780e81b0020003cc030740b0347817c008000060742802c0d1e03a002000001413cc030740b034007
  | 8, 2, 5 => 0x1d0f00b034780e81a002000000030740b03478aa4007000030740b036c11e03a00200000c0b0347a1e03a170008000032bc1d02c0d3983a00200000c1d02c0dc84e60e80080001d02d1f034780e81a0020000000000c1d02c0d11c006000030740b1e03a17c00686000000f300c1d0347806c007000000740b1e03a17c1a001c0000caf02c0d1e03a170008000030740d1e03a06ebc0020002441d02c0d1e03a0680080000000c1d02c0d0ea71001c000003e0740b034780e8497
  | 8, 2, 6 => 0x37041d02c0d1e03a00200000c1d02c780e85f06c0080001e1f0030740b034780ea0000180302c0d1e03a170008000030740b1e03a17ecb002000078030740d1e03a06c008000000740b034e60e81a001c00000030761402c0d02000700000000030740b0340800180000c1d0a00b004780e8008000030740b0347a3983a00200000c0b034780e85c001a180000000c9102c0d1e03a04dc000740b2200d1e03a0680080000600c1d02c780e85f0020000000b034780e85c068007
  | 8, 2, 7 => 0xc1202c0d1e03a001c000000334c0b034780e8007000032bc9102c0d1e03a00200000c0b2200d004780e8008000030740b034e69d03a0020000001e00c1d02c011e03a70000302c0d1e03a06c5c0020000001d0500b034780e8007000039501d02c011e03a002000000030743c02c784740070000600c1d02c0d3983a002000000030740b034080016770003e00c1d02c0d1e1770020001f0030740b160780e8008000030740bb380d1e03a00200000c9102c0d004780e8008
  | 8, 2, 8 => 0x30740b034b73983a0020002bc1d02c0d1e03a068008000035b41d02c780e85f00200000edc0740b034780e80080000302c0d2dc780e85c00200600c1d02c0d004780e8009000030740b034780e85c002000b64030740b034780e800800003075a202c011e03a002000b60030740b034780e80080007c00c1d02c0d1e11d002000258030740b034780e80080000000c1d02c0d6783a001c000740b034011e03a068008000030740b034e60e81b00200000c1d15c0b034780e8008
  | 8, 2, 9 => 0x258030743c02c780e80080001d02c0d1e03a06800686000000030a00b004780e80070003e00c1d034780e81b0020000004e00c1d02c0d020007000030740b004780e80004e000258030740b47c780e8008000035b40b034780e85c00200000ee30740b034780e80080001d02c0d1e8780e81a002000784030740b034780e8008000001f0030740b03408001c000000000c1d02c0d080006
  | 9, 0, 0 => 0xc1d02c0d1e03a001a180001d02c0d1e03a06800700c1d02c0d398780e800800c1d02c0d1e8780e800800caf0740b034780e800800c1d02c0d004780e8008000030740b034f80e800700c1d02c0d1e03a000498000030740b034e60e800700c1d02c88034780e80080000302c0d1e03a17000700c1d0f00b034780e800800c1d02d1f034780e8008000030740b1e03a17c00700c910740b034780e800800c1d02c7e034780e8008
  | 9, 0, 1 => 0x30740b034785dc007000030740b0343a020007000030740b0355d0e8007078030740b034780e8008000f300c1d02c0d1e0007000030740b004780e80071f0030740b034780e800800c1d02c0d1e03a001678000030740b034780e800700c1d02e7c034780e800800d6d0740b034780e800800c1d02c0d2dc780e800800c1d9c80b034780e80083cc030740b034780e800800c1d02c0d1e03a06c008018030740b034780e8008
  | 9, 0, 2 => 0xc1d02c0d1e03a06800800c1d02c0d1e03a170008258030740b034780e80080000000c1d02c0d02000600c1d02c0d1e03a000138000030740b0347847400700c1d6880b034780e80080001e00c1d02c0d1e03a700e540740b034780e800800c1d0a00b034780e8008000030740d1e03a06c00700c1d02c0d1e03a17c0080f8030740b034780e8008
  | 10, 0, 0 => 0x30740b034780e8007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 64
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
  | 0, 0 => 0xffffffffffffffffff00ff803fe00000001ffffffffffffff007fc00380003fffffffffc0001c0c00000000000000000007fffffe0000000000ffffffffff00000000000000000000000000001c000000000000000000000003fc01ff007fffffff8000000000000000000
  | 0, 1 => 0xfff00000ff00ff0e0007c381ffe00001ffe00000000000e0000003ffc00003fc03fc3fc01fff87ffffffffff800000000703800000000000000ffff000ffff803fff81f81e1c01818181001c0e0620000000000000000003fffe0000700700607006060604007038188
  | 0, 2 => 0xe0000000fff000000000e070000001c00000018001801fe00ffe0000000000003fc00003fc01fff8000000007ff8000000000000000fff00000000000000000000000000000001ffe0000001fe00ff80000000000003fc03fc0000000007ff800007ff80000000e7339800
  | 0, 3 => 0xe00e00c0e00000000000e07000000000001fffffffffffffffffffffc00003ffc0000003ffffff000007ff8000060007f800003ff80fffffffffff0000fff00007fc01fffffffe0000000001ffffffffc000003fc00003fc03ffc01ff078007fffffff80000000000001ff
  | 0, 4 => 0xe0000fffc000c00000070301ffe00001ffe000000001c0e000380380303f03c3c3c300381c0c4000000000007fff800007000188000fc000000c000c00000070301c01c0181c71999999401c0e0623ffffffffffc000000000000000000000000006060000007000188
  | 0, 5 => 0xe0000000c000c00000070301ffe00001fffffffffe01c0e00000000000000000000000001c0000ff8ff9f8ff9f9f9fbff8fc7e7700000000ffffffffff00e000310001c000000198019800000e060000000003fffffffffc0001c000000000007ff8000000000000000
  | 0, 6 => 0xe0000000fff000000000e070000001c0001c0181818100000e06038e000003ffc00000000381c000000000007ff80007ff80003fe00e0000000e00000000000e070001c01c0181c71818181001c0e0623fffffffc00000000000001c000000000007006060604000000000
  | 0, 7 => 0xfff0000000000070001fffffffffffffffffe000000000003ffc03ffc03fc03c03fe00078007ff800007fffff87ffffffff000000000000000000e0f800001c71c7199c71999999439cce66a80000000000000000000001ff000fffffff8007ffffffff8fc7fff
  | 0, 8 => 0xffffffffe00c0c0c0800e070310001ffffe0000001fffffff0000000000000003fffc00383e000e60007ff800007f807f80e00399a0fff000fffff3fff00fffff800fe000000000000000001ffffffffc00000003ffffc03fc000000000000000000007f800007f80001f0
  | 0, 9 => 0xff00000ffff803e1c01c0181fffffffffe01c0e0620003ffc00003fc03fc00001c0c0000000007ffe060604000000000fff00000e00000000000e070001c01c018000180018000000e0600000000000000000000000000000000000000000000007f803fe00
  | 0, 10 => 0xffff000ffffffffffffffffe001818000001c00062000000003ffc00000000001c0000007ffff8007ffffffff8fc7fffffffffff000c000c00000070300000000000000000001fe00ff80000000003fffffffffc038000c4700000007fffffffff807038000
  | 0, 11 => 0xfff000fffff00ff00f00ff8001fffe00001c01818181001c0e000000000003fffffffffffc0000f80007ffff8007ffffff8000001ffffffffff000ffff00000007fc00001ffffe001ffffffe0000e07fffffffffffffffffffc03fe00ff800000000007f807f87f803fe00
  | 0, 12 => 0xe00e0000fffff00ff000e070301ffe001fe001fe01fe001ff0003fffc00000003ffffffc000000ff800000000006060000007000188000e0000000ff00ff0000070300000000000000000001fe00ff803fffffffffffffffffc000000ff800000000000000000007000000
  | 0, 13 => 0x7000000000001ffe000000001c00000380380303ffc00000000381c0007ff8007ffffff80007ff80001f0e0000000fff0000000ffe07fc00000000000000000001fe00ff803fffffffffffffffffc0001fffffff800007ff8000000007000000
  | 0, 14 => 0xfc000000fff0000000e0f87c001c7000001c70000000039cce6000000000000000000000038000000007ff800006000600000038180000e0000000c000c0000007ff00001c0000001fe01fe1fe00ffe03fffffffc003ffffffffffffffff00700607ffe060604007038188
  | 0, 15 => 0xe00000000000007000000000000001fffe0000000000038000000380303030200381c0007ff800007fffffffffffffffe00e00fffffffffffffff00e0703fe00000000001fe00001fe00007c38e38e33380303030200381c0c47e07e0787e07878786707c3e1cc
  | 1, 0 => 0xfff00000ff00ff0ff007ffe1c71fffffc01e1e1e1801c0e0733f03803c3f0303c303003e1c0c6000000007ff80000000e7300000ffffffff0003f003f0ff000fce0000000003fe7e7e7effe3f1f9df803fff038030303fe00381ffc40e38e39981f8787879ff8fc7e77
  | 1, 1 => 0xffffffffffffffffff00e070311c01c0181c01818181001c0e06238e38e333f03c3c3c300381c0c47e07e0787e0787878600703818800000000ffff0f0f0c00000000000000001fffffffffffe3f1f9dc00000003fffffffffffc01ff000000000000000000007fffc0000
  | 1, 2 => 0xfffe00ffe00c0c0c0800e070310001ffe01fffffffffffe00fffc380380303fffffffffc0381c0c4000000000007fff8000e73001aa000fffff000ff00fffff007ffe1fffc0181c01818181001c0e0623ffffffffffc0000003ffffff00700700607fffffffff807038188
  | 1, 3 => 0x1fffffffffff1f8ffffffffffffc00000000001c0e0000000000007fc0000003fc7e3f0071c71c667006060604007038188fffe00c0e00c0c0c0800e070310001ffe00001e001fe1c000fff03ffffffff8e333333287399ccd571c71c667ff80000000e7339800
  | 1, 4 => 0xf0f0000e0f800399ffe00001ffe0000001c1f0f8003ffc0000380303000000381c0c47fff007ffffe07fe07807ff818f000fffff000fffffff1c00733ffc01c0181c01ff81ff001c0e06238e3803338e303330280399c0c57007e0607006060604007038188
  | 1, 5 => 0xfff00000fffffff000ffffffffe3fe3fe7e0007e7e7effe3f1f9dc00000003fff333332800000000000000000007ffffffffffc01ff1ff1ff3f0000000000ff1f8fcefc01fff81c01818181001c0e0623ffffffff8e333333280381c0c4700700600000000000007038188
  | 1, 6 => 0xff00ff0000000001ffe001fe000000000001ff0003ffffffffc0000000003fffe00007ffffffffffe0607ff80703ff88e00e0000e00c000c0000e070301c01f8fe7c01e7e7e7a01c0e07778e000003f03c3c3c300381c000000000000007fff800000000000
  | 1, 7 => 0xfff00000fff000000000ff80001c7000001ffe000000039cce6000003ffffc003ffffffffc01ffff8007ff800007fffff87f803fff0fff00000e38cccccca1ce673001f8000001ffe0000001fff0ff800003f0000003c003c038001f0e070071c6670066666650070381aa
  | 1, 8 => 0xe00e00c0fffffc0ff800e07031000000000001fffe001ffff007fc003ffc000033003fc07001ffd07ffffffffffffffffff07c3e1cce38e38cce38cccccca00e070310001ffffe001fe01fe1fe00fffff8038030380303ff02003ffc0c7fe0700607e06060604007c38188
  | 1, 9 => 0xff00000ffff803e1f81f81e1fff9999ffe01c0f8623f0000003ffc000000383e1f000700700607ffe060604007038188ffffffffe00c0c0c0800e07ff1000000001ffe0000001c000f8003f03f03c000330033000001c0c000071c0000066006607f803ffa0
  | 1, 10 => 0xe00e38cce00c0c0c0800e070310001ffffe001ffffffe0000007fff00000038e000000000381c00071c0000071c00000007fffffe00fff00000fff0000000ffffffc01c01f81e1fffffffffe01c0e073000000000003fffffc0000000007fffe0787006060604007038188
  | 1, 11 => 0xffffff0ffff803ffc01c0181fffffff81001c0e0623f03fffff803ffffffc0381c0ff800000007ffe060000007000188000fff000000000000000000000001c0000001818180001c0e062000000000003ffffffc00000000700700607007ffffff807038188
  | 1, 12 => 0xe38e38ccffffffffff00e070311fffffffff81e1e1e19c1f0f8730003f0000003fc03fc3fc01ffe070070060000606000000700018800000000ffffffffff00e070311ffffffffffe000000039cce60038e000003fffffffffc7399cc007007ffe07006060604007038188
  | 1, 13 => 0xfff3f3ffffff1fffcee0000000000000000003800ff8000000000380303030200381c0c40e38e39980000000007f8fc7e77e00fffffe00c0c0fff00e070311fffc0181ffffffffffffffffe238e38e333fffffffffc0381ccc40ff800000ff80000007f8fc7e00
  | 1, 14 => 0xffff00000e000311f81f81e00000000000000000000000000000030300000038000c40000000000000000007f8fc7e77e38e38ccffffffffff1ce673355c01c0181c01998199001c0e0623ffffffffffc000003c0001ff00700000007006060000007038188
  | 1, 15 => 0xe38e38cce38c0c0cca00e073311c01fffffc01ffffffe01c0e07ffffc00003f0000000000381c0007ff8007ffff8000007807fc000f1ff1ff3f0003f3f000ff1f800effffc01fffff818181e01c0e0620000000000033330000739800d5000000000007878000707c001cc
  | 2, 0 => 0xe00e00ffe00c0ffc0f00e07031e00000001fffffffffffe3f001df8038030380333330200381c0d57fffffff8007878000707c001ccfc0fc0f0000f000f00e0007c381f81f81e1fffffffffe01c0e0623f03f03c3fff03030200381c0c4000700000000000000000038180
  | 2, 1 => 0xffffffffe00fffffff00e0703fe0003fe000007e007e1fe001f9c3f03f03c3f00000000383e1f000700700600007f807f8000038180ffffffffe00ffffc0800e070310001ffe00001ffffffffe00fffc3ffc003ffffc000003fffffff0070071c6671c66666650070381aa
  | 2, 2 => 0xfff00000e3800000001ce673000000000000000000001fe00ff803ffc003ffffc0000003ffffff000007ff8000060006007f803ff80e00e00c0e00ffffff800e07031000000001c01818181001c000623ffc00003ffc0000000000000000007ffff80000007ff800000000
  | 2, 3 => 0xffffffff000ff00ff0ff007ffe000000001c7199999940000000000038e00000330033007001ccd07e07e0787006060604007038188e00e00c0e00ffffc0800e070311c01fffffc71ffffffe01c0e07ff80380303fff0303ffc0381c0c4000000007006060604007000188
  | 2, 4 => 0xfffe00c0ffffffffff00e070311ffffffffc71818199401c0e66200000000071ccccccd7fc7e3f3b800000000001f9f8007f8fc0077e00e00c0fffc0ffc0f00fff031fc01c7199f81ffffffe01c0e06a8003ffc0000330033007001ccd07fffffff80000000007ffffffff
  | 2, 5 => 0xe00e00c0e00cccccca00e070311ffe00001ffe0000001c000f8003ffc00003ffc00000000381ff0071c71c667fff8787ff80703998800000000000fffffffffff803fe001ffe000000000001fe00ff800003ffffc003ffffffc000000ff80071c000007f807f80e00399a0
  | 2, 6 => 0xfffff000ff00ff0ff007ffe1f81f81e1f818181e1801c0f8623ffffffff8e303033280381ccc40000000000000000007f803fe00fff00000fff0000000ffffffc00000000000000000001fe00ff800003ffc00003fc03fc3fc01fff8000000007fff878786000000000
  | 2, 7 => 0xffffffffffe0f800399fffffffffffffffffe39cce66a8003ffffc003ffffffc038000fffe07e0007ffff807f8707c3e1c0fff000fffff000000f000000001c01c0181c01ff81ff001c0e0620003ffffc003ffffffc7c1e0fff800000007ffffffffff0003e000
  | 2, 8 => 0xfffff00ff0000000001c01c01800000000000000000000000000000030300000038000c4000000000007fffff800000000000000000ffffffffff000000001c01c0181c01ffff81001c0e07fff03f03c3ffffffffff83e1f0e6000000000ff9f9f9fbff8fc0077
  | 2, 9 => 0xe00e00c0e00c0c0c0800e070310001f8001fffe001e01c000f87000038e00000330033007001ffd0700000007000000000007038000000e3800fc0f0f0f0c000070301fffc0181fff818181001ffe06238e38e33380333333280381c0d57fff00607ffe06060400703ff88
  | 2, 10 => 0xfff00000fff0000000ffffffc01ffffffffffe00000000000ff8000038030000303030200001c0c4700700607006060604007038188e38e38cce3800000001ce673001ffffffffc01818181001c0e0620000000000030300000038000c47fffffff80000000007f8fc7e77
  | 2, 11 => 0xffffffffffffffffff00e0003103fe000000000000001fe3f1f803f0000003f00000000383e1f00000071c0071c66666650e00399a0fff000000000000000000000001c71c0181c01818181001c0e0623803fff03fffffffffc0381c0c4700700607006060604007038188
  | 2, 12 => 0xfff000000000000000000001ffffffffc01818181001c0e0623ffc00003fffffffffc7399cc00000000007e078787860070001880001ff001ff3f3f3f7ff000fce1ffe00001ffe000000001ffe0003fffffffc003fffc000000000000007e00000078007807f803ffc0
  | 2, 13 => 0xfff00000fffffffff007ffffc01c0181c71818181001c0e0623fffffc03ffffc03fc3fffffff8700000000000000000007038000000e0000000c000c00000070301ffffffffc71819981401cce062871fffffc003fffffff8c6633ff800000007ff807f807807fc000f
  | 2, 14 => 0x1c71c7331c73333335e3198ccabfffffffe00000000000000ff8000fc0fc3c0fc3c3c3cc7c1e0f1980000000000000000070003e000000e0000000c000c00000070301ffff81ffc71819981401cce06280007fc00000fcfcfc3fc7e3f3bf007e07871c7ffffff8070381cc
  | 2, 15 => 0xe000001ffffffffc01e1e1e1801c0e07300000000000303fc00003fe00c78007ff80000000000000000000000000000000fffffff0000003fe000000000000000001c000f8003ffc003ffffccffc03f8ffe002ffe0700787ffe67fe67807c3818c
  | 3, 0 => 0xc0c0000ffff8031000000000001e1e000001c000623fffffffc003ffffffc03fe00fff007fffff006060604007038188e3800000fff0000000ffe67fc01fffc01ffc01818181001ffe063c7fc000007fcfcfcfdffc7e3f000fffffff80000000007f8fc7fff
  | 3, 1 => 0xfff00000fff00000001ce600001ffe00199ffe019801401ff00028003ffc00003fffffc3fc01fff87fff00607ffe0606047ffffff880000000000000000001c00730003fe000003fe7e7e001fe3f1f9df8038e30380333033200381c0d4700000007ffffff800007038188
  | 3, 2 => 0xfffff00000000000000003fffffffffe0007e7e001fe3f001dc003f0003ffffffffff8001f0e071c700607e07878786007038188e38e38ccfc0000000000e07000000000000001fffe0000000007fff03fffff80333333280381c0d57ffffffffffff807f87fffffff0
  | 3, 3 => 0xfff3fff3ffffff8fcffffe00001f800000001c1f0f8000003ffc3c003fc3ffcffc01fff9f0070060700787860400703818800000000fffc0c0c080000000003fe3fe7e0007e007e1fe001f9c3fffffffc003ffffffc000000ff8007ffff8000000000000000000
  | 3, 4 => 0xc0c000000e000311ffffffffc01ffff811ffffe07fffffffffc0000000003fffffffffe07e0780006666000007000188fc0fc0f0ffff0f0f0ce0f87c399fffffffe001fffe001ffff007fc00000000000000000000000000700700607007fffe04007038188
  | 3, 5 => 0xe0000000e00000000000e07000000000001fffffffffe01c0e062000000003ffc00000038001f000000000007fffffffff8000001ffe00fffc0e00ffc0ff800e0703f000000001ffe0000001ffffff803ffc7fffc0000000003fffe3f3ff00700607ffffffffffffff81ff
  | 3, 6 => 0x1c01c0181fff81ff81e01c0e062000000003f03c3c3c300381c0c47fff00607e07878786007038188000fff000000000000000000000001ffe00001fffffe1fe00fffffffffff0380303030200381c0c4000000007fffffffff8000001ff
  | 3, 7 => 0xe38e00ccffffffffff00e670315c01fffffc01818181001c0e07ff803fff0380303030200381c0c40007ff800007f807f80000381f0fff000000000000000000000001fffffffe000000000001c0e0623fffffc0380300030000381c0c07000000070000000007fffffe00
  | 3, 8 => 0xfc000000fc0000000000e070000001f8000001fe01fe1c000f8700003ffc00003fc03fc3fc01fff80007ff800007f807f80000001f0e00e00c0fffc0c0fff00e07ff10001c0180001818181001c000620003ffc03ffffc03fc3fc01fff8000000007ffffff800000000000
  | 3, 9 => 0xffffffff000f000f00e0007c381fffffffffffffffffe01c0e000000000000000000000073980000000000007ff80007ff80003fe00ffffffff0000000000ff1fffcee001c0000001fffffe001c0e0623ffc003ffffc000000003fe00007ff8000000000000007fffffe00
  | 3, 10 => 0x1ff00ffffffffffff000fce1ffe00001ffe01fe01e01ff0000380380300003fffc000038000c40007ff800006060600007038188fff000c0fff00c000800ff80011fffc0181c01818181001c0e062380380303f03c3c3c300381c0c47007006071c6666665007038188
  | 3, 11 => 0xfff0000000ffffffc01ffe00000000000000001c000000003ffc0380303030200001c0c07ff8007ffff80000007fffffe0ffff000fffff00ff00f00ff8001ffffc01800000000000000000003fffffffc0000000003ffffff000ff8ff800ff9f801f87f8fc7e70
  | 3, 12 => 0xfff00000fff0000000ff007fc00000000000000000001fe00ff803ffffffffffc0003ffc0001ff007e07e07871c606060400703818800000000000ffff000ff007fc00001ffffe001ffffffe0000007fc003ffffffffffffffc000000fffffffffffffe060604007038188
  | 3, 13 => 0xfffff1fffffffffff1f8fffffffc000000180018000000e0603ffc000000030300000038000c47ff8007ffff807f807807fc000f1ff1ff3f1ff0000000ff1f8fc01fffffffe001fe01fe00000e0600003ffc03fffffffffc0001c0c00007ff9f8007f9fffbff803fff7
  | 3, 14 => 0xe00e00c0e00fffffff00e0703ffc0000001c70000000001c0e00038038030380303030200381c0c4700000007000000000007038000ffffffff1ff0000000ff1f8fc01fffffffe001fffe00001c000623803fff03ffffffffffff81fffc000000000000000000007038000
  | 3, 15 => 0xffffffffe00ffc0ff8ffe07fff1fffffffe0000000001fe00ff803fffffffc00000000000381c0c40000ff9f8ff9f9f9fbff8fc7e771ff1ff3f1ff3f3f3f7ff1f8fcefc01c0181fff999999401c0e06207fc00003fffffffffffc7e3f000007ffff8007ffffff8000001ff
  | 4, 0 => 0xffffffffffffffffff00007030000000000001fffffe1ffff007ffffc00003ffc03fc00003fe0007ffffe0780000000000000000000fffffffffffc0c0c08fffffff10000000000000000001fffffffffffc00003ffc0000003fffe00000007ffff8007ffffffffffc01ff
  | 4, 1 => 0xfff0000000ffff8000000000000000000000001c000620003ffc00003fffffc0000000ff8007ff800007ffffff8000001f0fff00000000000000000000000000000000001fffe00001c0007fc000003fc00003fc03c00000007fffffffff007fe07fc007038188
  | 4, 2 => 0xfc0fc0f0fc0f0f0f0ce0f87c399c71fffffc71ffffffe39cce67fff03ffffff03fffffff83e1f0fff00700607007fffe047ffff81ff000fff00000ff00ff0fffffffe1ffe0000000000000000000e0003fff80303fff03030200381c0c47ff8000000000000007fffc0000
  | 4, 3 => 0xfffe38fffffccffccf1cfff335e00000000001fffe00039cc006abfffffffffffc3c3fff83e1ffe67007ffe07007fe07fc7ff03fff8fff00000fff00000001cfff3001f81f81e1fffe1ffe1fc1f0f8730000000000ffffffffc7c1e0ffffffffffffe00000000707c3e000
  | 4, 4 => 0xe38cccccca1ce600355ffe00001ffe0000001c1f0ff803803f03c3803c3c3c300381c0e67fffffffffff8787867ffffffcc000000001c73333335e3198ccabc7fc7f9fc7199999943fcfe7eec0fc0fc3c00000000007c1e0f19ffffe0787fff8787867ffffffcc
  | 4, 5 => 0x3f0000003f0f0f0f31f0783c01fffc71ffc71999999439ffe66bff03f03c3f03ffffc3383e1f0ff800000007e07878786707c3e1ccffffffccfffffccffaffffffff5c71c7199c71ffff995ffffe67fc0038e33000333333287001ccd5000000000007fff8007fffc01ff
  | 4, 6 => 0xfc0fc0f0ffff0f0f0ce0f87c399c71c7199c71999999439cce66abffff0000003c003c038001f0e00e38e3998000000000718cc6655fffffffffc0fffff0ce0f87c399c7000001c71999999439cce6003ffff03c3f03c3c3c3383e1f0e67e0000007e00000000707c3e000
  | 4, 7 => 0x1c73300033333350000000abffe00001ffffffffffc1f0f8000003ffccc003fccffd7fc01fffafffffffff1c7fffe657ffff99ff00000000000cccc0001ce60035400038e000006666661c63319957f0000003f03c3c000383e1f0e6000000007ff99ff99ff1ffc665f
  | 4, 8 => 0xe38cccccca1ce673355c71c7199fff999999439cce66a800000003fffffffffc739800d57ff8000000066660000e73001aafc0000000000000000e0f87c001fffffffe001fe01fe1c000f8703ffffffff8e000000007399cc000000000000066660000e73001aa
  | 4, 9 => 0xfffe38cce38cccccca1ce673354001ffe00001999998039cce66abfff8e333ffffffffffffffffd57fffffff80000000000000000000000000003f0f0f0f31f0783c67f8000001f800000001c1f0f8003f03f03c0000000000383e1f0e671c71c6600000000000e73399aa
  | 4, 10 => 0x1c71c7331c03030304e0180c089fffffffe0000000000000000003f03fffffffffffffff83e1f0ffffff1c667ffe6666657ffffffaa000fffff000fffffff1ce6003ffffe00001ffffffffffffffffffff0000003ffffffffff83e1f0007fffffff80066660000e73001aa
  | 4, 11 => 0xfffff03ffffffff1f0783ffe001ffe000000000001fe00fffc3ffffffff8e333333287399ccd50e00e0180e3999999af00c06044e00e00c0fc0c0c0c0800e07031000000001f800000001c000f8003ffff03c3fffc3c3c3383e1f0e67ffffffffe07ffff867ffffe1ff
  | 4, 12 => 0xcccc000ffff80355f81f81e1f81e1e1e19c1f0f8733fffffc03ffffffffc3ffffffff80071c0000066666600e73399aa00000000ffff0f0000e0f800399c71c7199c71ffff99439cce66a80038e000003fc03fc3fc01ffd00e3800000e38000000718cc6600
  | 4, 13 => 0x1c7000003300330e3000cca1f8000001f81e1e1e19c1f0f80000fc0fc000fc3c003c07c1e0f18000000007ffffffffff18cc665500000000000ffff000e0f800399c71fff99ffffffffffffccfffe800000000000cccc0038c66002affff1c667ffe6666650e7ff99aa
  | 4, 14 => 0xfff00fc0f0f0f0ce0007c38000000000000000000039cce60038e38e333ffffffffffffffccff8007ff80000780078070003e1c0000fff00ffffffffffe0007c381f81f81e1f81ffffe19fffff87fc0fc000000fc00000007c1e0f007e3fe3f9fe0787878671fcfe7dd
  | 4, 15 => 0x3f03f0f0000f000f01f0003c6007e00001fffffffffe3e0f078038e38e3300033330000739800d571c7ffe671c7fe67fd7ff33fffafc7fc0f0fc7f0f0f0ce3f9fcf9800038e0038e666666bc60019943ffff03c3ffffffffff83e1f0e67e07e07871c6666665007038188
  | 5, 0 => 0xffffff00fc0f000f00e0f87c380000000000001e1e0003e0f000cffff8e333fff33333287399ffd5000000007fffffffff8f83c0033fc0ffff0fc0f0f0f0ce0f87c39800000001ffffffe001ffff007fc00000003f03c3c3c30000000007e07e0787ffffffffff07c3e1cc
  | 5, 1 => 0xe38e38cce38cccccca1ce673355ffe38ffe0000000001c7ff1997c003f03c0003c3c3c338001f0e671c7ffe671c66666650e73399aa1c71c7330003333000e319800aa0000000038e666666bc63300157fffffffc00000000007399ccd57ff8000000000000000e0039800
  | 5, 2 => 0xffffffffffe0f87c399ffe001e1ffe01e001801ff0003000071ccc71ccccccd78c66332affffffff80000000000f83c1e330000000003f00000001f0783c01f81f81e1f81fffffffc1f0f87fc00000003fffffffffc000000007ff800007ff800000000003fe00
  | 5, 3 => 0xfff00000ff00ff0e0007c3e1c71c7199fff9999ffe39ccffeabffffffffffffffffffffffff0000001f8000007800780f8001e30000000000000000000ffff803ffffe001fe00000000000000000038e38e330003fc03fc07001ccd000071c007fffffffff8e00399a0
  | 5, 4 => 0xfff00ff00f00000000000000001ffffffe0000000000000000000000000000038c66332a8007e000000780078070003e1c00001c700ffffffffffe3000cca007e0000000000000003e0f07803f03fffc3ffffffffff83e1f0e671c71c667fc7e7e7e70e73399aa
  | 5, 5 => 0xffffffffffffffffff1ce600354001f8000001fffffe1c1f0f8733f03f03c0003c3c000383e000e67ffffffffe07878786707c3ffccffffffff000ffffff0ffffffffffffffffe001fe01fe0000000003fffffffffff3333ffc7399ffd57e07e07ffe0787ff87f07c3e1cf
  | 5, 6 => 0xfc000000fc00000000ffffffc0007e0000007e1e1e0003e0f078cf8e000003ffffffc0007399ccd5000000007e07878786707c001ccfffffffffc0fff0ffcfff87fff9f81ffffff81e1e1e19c1f0f8733ffffffffffffffffff8001f0e00e38e3998e3999999af18cc6655
  | 5, 7 => 0xcccc0001ce600355fffffffe000000000039cce66abffff03c3ffffffffffffffffe60007ff8000000007f800003fe00fc0ffff0fc0fff0ffce0f87c3f9fffc71ffc71999999439cce66abf03fffc3ffffffffffffe1fffe7e07e0007e07800780707c3e1c0
  | 5, 8 => 0xfffff000fffffffe0f8003fe00000001fffffffffe39cc006abfffffffff03ffc3ff383e1f0e67fffffff800000000070003e000fffe00c0fffffffc08ffffffffe00000001f81e1e1e19c1f000733fffffffc003fc00003fc0000f87ffffffffe07878786007038188
  | 5, 9 => 0xfc000000f0f0f00e0f87c399fffffe00001fe01fe1fe00fffc000000003ffffffffff83e1f0e67fffff8000000000000000000000000000000000ff00000ff8001e001f81e0001e1e1e19c1f000733ffc00003f03c3c000383e1f0e67fff1c667e06060604707c3e188
  | 5, 10 => 0xfffff000fffffffe0007c3fffffffffe0001e1e0003e0f000cc0038e00000330033007001ccd07e07fffffe078787fff07c3e1cc00000000fff0000000e0f800001ffffffffffffffffffc1f0f8003f03f03c3f1fcfcfcf78fe7f3eef1c7ffe671c7fffffd7ffffffff
  | 5, 11 => 0x3f03f0f03f00000001f0783c01fffffffe0001e001e03e00078c0000000000000000000739800d57ffffffffffffff8007fffffffffc0fc0f0ffffffffffe0f87c399f81fffe1f81e1e1ff9c1f0fff30003ffc03fffffffffc000000007fffff807fffffffffffffffff0
  | 5, 12 => 0xe38fffffffffffffff1ce6733fe001ffe00001e001e01fe00fff03fe3fe3f38e333333287399ccd571c71c660007fff8000e73001aaffffff00fff0000000ffffffc01c71c7199fffffffffe39cce66ab8e38e33000330033007001ccd001f81f8780007878798f83c1e33
  | 5, 13 => 0xfff000000000000000e0f800001fffc71fffff999999e39cce66a80007fcfc000fcfcfdc0000003bfe07e0787e0787ff86707ffe1cf00000000fff0000fff000000000000000000000000001c1f000003fffffffc003fffc000739800d57007ffe07007fffffc7ffffffff
  | 5, 14 => 0xffffffffffffff80001ffe00001ffe000000039ccff803fffffffc00000000007c1fff19fe07e0787e07ff87fe707c3e1ccffffffffe38fffffff1ce6733fe00000000001fffe001c1f0007ffffff03c3fffffffc33fffffffff1c71c667ffe6667ff8e73399aa
  | 5, 15 => 0xfc0fc7f3fc0f3f3f3de0f87c3bbc71c7199c71ffffffe39cce66abffc00003fffffffffc00000000000000007ff9999ffff18cffe55fff00000fffff00000fffffffe1c71c7199c7f9f9f9f63fcfe7eeffffffffc0fc00000007c1e0f007e0700607ffe666665707c3e188
  | 6, 0 => 0xfff00000ffff000ffff803fffffffffff81e1e1e19c1f0f8733ffc00003ffffffc003ffffff007fffffe07ffffe07fc7fffffff8fff000000000000000ffffffc01f81f81e1fffe1ffe1fc1fff873f8e38e330000000000000000000000000000007f807f87f803fff0
  | 6, 1 => 0xe38fffffe38cccccca1ce6733ffffffffffc71ff99ff5ffccfffebfffffffffffc3c3c3383e1f0e67e07e0787ffffffffffffffe1fffff000000000000000ff007fc01f8000001c00000000001c0e0000003ffc03fffffffffffffffffffe07e0787ff8000000707c3e000
  | 6, 2 => 0xfffcccccca000000001ffe00001ffffe01fe1ffffff803ffc00000003fffc003fffe00ff80000000000667f8000e7fc01afffffffffffffffffffff007ffe1ffffffffffffffffffffff007ff8e0000038e000000007399cc000e3fffff8000000000718cc67ff
  | 6, 3 => 0xff8ff8fcfffffffffffcfe7f3ddfffffffffff9999995ffffffeabffff03fffffc3ffc3f83fff0e7fe07fff87e07fffffe7fffffffffc0ffff0fc0fff0ffcfff87fff800007e1e0001e1e1e60000000cf8e38e3338e3ff33fe87399ccd5000000000007fff800000000000
  | 6, 4 => 0x3fffffffffe3f3f3f3bf3f9fcf77ffffff87fffff87fe7fffffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xdb6b6dffdb6aaffaaf00df802ffb6d6dbffffffffffffffff6affec93c92abfffffffffdb5abd5c036da490036daaaaaa87fffffe80924924aaffffffffff494aa5400924492aa925fffe001ffff207fc925248009255401543fc81ff407fffffffc925555557c94aa557f
  | 0, 1 => 0x249fff00249ff00ff0ff207ffe1ffe92401ffeaaaaaa1ffffffa00927ffc00927fc03fc3fc81fff87ffffffffffffffffffffffffff49224955492ffff000ffff903fff81f81e1e01c1c1c1949e0f07312489255524bfffc003fffe40fff00700607006060604127038188
  | 0, 2 => 0xf2440000fff55555506deaf5500493d2400493aa01aa1fe40ffe00925b6c00927fc01543fc81fff8492492557fffffffffa4a552a00fff49200924000000092954a8016da92401ffeaaaaaa1fed5ffa02492492aadb7feabffd240095007ffa49007ffaaaaaa87fffffe80
  | 0, 3 => 0xe00e00c0e00c0c0c0824e07031000000000db6aaaaaa0dad56aa03ffd24803ffd5555543ffffff40124fdb00124e0007f812103ff80b6ddb6aab6d0000fff00006fc00db6db6aa00000000016d6ab57fc92524bfc92556a957ffc81ff47c92124aafffaaaaaa824a552b7f
  | 0, 4 => 0xb24e0000fffd555d506d6af5701ffe92401ffeaaaaaa1ffffffa03c03c0383f03c3c3c3193a1d0c4249124aaa497fff8007fffc81ff240fc000200e000e00a42078381c41c4191c71999999459c4e2623ffffffffffffffffff6f7fbfbfa00100202006060000127008188
  | 0, 5 => 0x200e0000200c000c00242070301fffb6d55ffffffffffffffffa008010000080100010009081c0400ff8ff9f8ff9f9f9fbed8fc7e77d24b24eaffffffffff6deab5710401c400041198019805840e2602c93492abfffffffffdb5abd540492000007ffaaaaaa824a552a00
  | 0, 6 => 0xf6d49200fff5555550ffeaffd01401c0101c01818181048c0e0603cf104003ffd5555541f7bbdd40249124aa924d5552a8494a92b7fe0040000e00404040024e070101c41c4191c71999999459c4e2623fffffffec93aaababedad5eaffc92492557927575757802010000
  | 0, 7 => 0xb2440000fff55555506d6af5501ffffffffffffffffffb7bfdfdfc927ffc0124aa956a82492b2ab836dfffaab6dffffff87ffffffff49224955492ffff000ffff903ffc71c7199c71999999479cce66a89252480092500015409081ff4006ddffff8005555557c90a8557f
  | 0, 8 => 0xfffffffff24eaeaeafb6f57abfe92524954924aaab55fffff202012489255524bfffc003fffe40ff924fff80124ff807f87f903fff0db6049ffdb63fff00fdbdf800ff24924955249555555e484020202492492abfffffffffd252a9500249124aa8007fd50007fda881ff
  | 0, 9 => 0x49224955492ffff000ffff903ffe49e49d5fffffffffedbd5eae20927ffc00927fc03fc3fc81fff8492492557fffffffffa4a552a00fff49200f244040400b6f57a901c01c018140181018104940e0622492492aa492aaaaabc00000000124a490036daaaaaa87fb57fe80
  | 0, 10 => 0x6db6db556dbffff550fffffffffffffffffa49d5d555f6deab57fedb524803ffd5555543fdabff400005b6ff800555555780000017fffffffffb24eaaaeafb6b57abfe493b6c00493fe01fe1fe40ffa036dadb7fffffffffffffffed5fff92692557fffffffffb6f57aa80
  | 0, 11 => 0xdb6000ffdb600ff00f00df8001ffffb6d55e49d5d5d5f6deaf5202492db6abfffffffffffdaad5f80005b6ff800555555780000017f24949200492ffff000494aca800401edbfe401d555d5e4840e07ff6dadb7fe492aaaaabc025400bf924edb00124ff807f87f903fe80
  | 0, 12 => 0xf24f2400fffff55ff06deaf5700925248aa493fe01fe0932a4a83fffd2480249000000024a552a00249124aaa0075750005b7a881ff200f2400249ff00ff06d20757016dbb6d556dbff55ffffe40ffa02492db7fe492aaaaabc000000bfa00000002492aaa80036f548080
  | 0, 13 => 0x249492002495500550ff207fd01a4800001ffeaaaaaa0dbd56aa03c93c93abfffffffffdb7abd5c4492124d54927f80007ff90081f0f6d49200fff5555550ffeaffd016da92401ffeaaaaaa1fed5ffa02db76daaadb40003ffc0001bf007ffa49007ffaaaaaa87fffffe80
  | 0, 14 => 0xfe448000fff5555550edfafd501c7082001c70888888079cce6201000801010030300000938040c4124fff8010075007505b103d5f0249e9200249c000d5024207ff00493f6c00493fe01fe1fe40ffe01b6db6d540000000002dad56afff92792757fffffffffb6f57ab88
  | 0, 15 => 0xa0040000e00404040024607010000000000925fffe0009295000038030020380303030209381c0407ffedb557fffffffffffffffe80f24f6dffffffffffff6deaf57fe00049200001fe00001fe40207c38e38e3338832323228d391c8d57e07e0787e07878786727c3e1cc
  | 1, 0 => 0xb6dfffaab6dffaafffff207ffe1c71efbffc41d5d5d5e69c8e47ffe03803c3e0303c303093e1c0c669a000007ffaaaaaa83ef75aa80ffffffff96dbfaabffdb954fefe000000001b62a2a2a092150a803927edb039270303fe09381ffc40618618880d82828284589c4e55
  | 1, 1 => 0xfffffffffffffffffffffffffffe49e49d5e49d5d5d5e49c0e0623cf3cf3bbf93ebebebdd3b1d8d57e07e0787e07878786727c3e1cc924900a0ffff5f5f5c494aa540124924955fffffffffe92954a802db76daabfffffffffffdabff40249000002492aaa8007fffc8080
  | 1, 2 => 0xfb6e00fff24c0eac0f24f57031f6dbfff55fffffffffffed5fffc3edbdb7ffffffffffffffffd5ffa49124aaa497fff8007fffc81ff249fffaa249ff00fffff207ffe1ffff6dd5e49d5d5d5f6deaf5623fffffffffffffffffffffffffff007006076deaeaeac36f57ab88
  | 1, 3 => 0xdb1515150490a85401ffffffffe49d5d5d5f6deaf57fc0000000036c5454541242a150079e79e7779275757579a72391aafffe92c0f24c0c0c08b6f57ab10493fec00493e001fe1c840fff03ffffffffcf3bbbbbbefbddeefff9e79e777fffffffffbef77bbaa
  | 1, 4 => 0x49224955480fafa000f6fd103ffffe92401ffeaaaaaa1ffffffa03ffdb6d57c93aba9002dbd5eafffdb7007ffdb607fe07927ff818f208f7dff208eeaaeef3c20733ffe49e49d5edbffd5ffedbc0eae238c3803338c303330289399c0c57207e060700706070452703c1c8
  | 1, 5 => 0xfff6db55fffffff550ffffffffe1b63fe7e000545454f242a151de492492abfffffffffd252a95002495b6ffa497fffd57ffffc81ff0db0db15000000000092150a8efdb7fffabc01d5d5d516deaf57ffffffffffcf3bbbbbbefbddeeffb00300200000000000125028188
  | 1, 6 => 0x92400249ff00ff0490025400924000aa0000000000012a0003fffffffff6dbfffeabfffff6afffb6fdb757b6e0607ff92703ff88e00e0000e00c040c0024e070301c01e8be7c01c5c5c5a49c0e0777cf34d2abf93ebebebdd3b1d840492492556db7fffd57a4a540000
  | 1, 7 => 0xdb600000db6005500000df80001e7882001ffeaaaaaa0fbddeea00927ffffc927feabffffc81ffff924fff8036dffffff87fb57fff0fffdb6aaf3ceeeeeefbef77b901fda92401ffeaaaaaa1fff5ffa00903f0000903c003c039081f0e07007146670064646451270381aa
  | 1, 8 => 0xf24f24c0fffffd5ff86deaf5711b6d6dbffb6dffff55fffff207fc927ef8009273003fc0f081ffd07ffffffffffffffffffffffffffe38e38cce38cccccca3ce673354493ffeaa493fe01fe1fe40fffffa4b80357a4b03ff02093ffc0c7fc0700607c06068604127c38188
  | 1, 9 => 0x49224900492ff55000ffff903e1ec9f49d5efb9999ffe59c4fae23fb524803ffd5555543ffebff40792700607ffeaeaeac36f57ab88e49e92c0e00c0c0c0824e07ab116da92401ffeaaaaaa1fed5ffa03f93f93eacb3baabbbeb2c1e4e6124f5d00124ee806e87f903ffa0
  | 1, 10 => 0xe00e28cce00c8c8c8a24e0703549256dbfe001555555f252a005fff9120003cf11111102b3c9e44077da490077daaaaaa87fffffe80fffdb6aaffffffffffffffffd01e49ec9f5fffffffffedbd5eaf3000249001b6ffffffc1252a95007fffe97879270707065b7abd5cc
  | 1, 11 => 0x492b6d556dbffffff0ffffb57ffe49c0181fffffffab0dbd5eae23f03fb7ffc03abababe93c1e0ffe92100207ffeaeaaa836f55ab88ffffffff924aaaaaaf92954aafec01c0080c01818180049c0e0620002492a8002aaaaabc00000000700792757007575757927038188
  | 1, 12 => 0xf3cf3ceeffffffffff7deef7755fffffffffc9f5f5f5fedfafd7fc927fd800927fc03fc3fc81ffe0700700606006060404127028188924924aaffffffffff6d6ab5501fffffffffffffffffffffffffffcf34d2abfffffffffdf7bbdd40724fffe070075607545b703d5f8
  | 1, 13 => 0x2db1515550490aa5400492924004928800aa07840ffa000000000180101010009180c040061861888000000000410884455e00f24eae00c0c0eaf24e070311ffff6dd5ffffffffffffffffe23cb3cd3abfffffffffdb7abddc40ff849000ff8a8a8a86d8fc7e00
  | 1, 14 => 0x40020040492ffff0006dea90311fc9fc9f5249555555f012090533492c93ab493abaaabc938040c4000000000000000000000000000f3cf3ceeffffffffff7deef7755c01c4181c11998199059c0e2622db524aaa490000003c00012a00700300207006060200127038188
  | 1, 15 => 0xe28e30c8e28c0c0cca24e073311c01edbffc01d5d5d5e49c0e07ffffd24803f914141403dbf5fa406db0007fc920000007804a8000f1ff1ff3f1b63f3f2a7db1f8a8efe49c01d5e49818181e49c0e0621040821110433330000f39840d5240120282407878000727c081cc
  | 2, 0 => 0xe00e00ffe00c0eac0f24e07031f36d2db7fffffffffffb6bf4a9df8038231380323230209381c0d57fffffffed27d7d557fb7ead5fffc0fc0f0b40f0a0f0ce4b07c399fc9fc9f5ffffffffffdbf5faf33f93f03c3fffd7d7d73b7ebf5e6100300000000000000121028180
  | 2, 1 => 0xfffffffff24eaeaeafb6f57abfe0923fe000927e007e1b6001f9c3f03f03c3f03c3c3c3393e1f0e6792792755b6ffd57ffb6d03ab88fffffffffb6ffffeaffffffabfe493fff54493ff55ffffe40fffc3ffd24aabffd555557fffffff407107146671c66666651671389aa
  | 2, 2 => 0xfff49200f3c4444440bef77b900db6db6aa493ff54aa1ff6afffffffd24bffffd57fd57fffffff47924fff80124ff807f87f903fff0e00f24c0edbffffff86deaf5711b6d6dbffe49d5d5d5f6dea607ffffd24803ffd55555436f7fbf00000492550000000557800000000
  | 2, 3 => 0xffffffffb6dffaafffffb57ffff24924955e79dddddde1084420008238e0008233003300f081ccd076076068700606060452783c1cce00e00c0e92ffffc086deaf0311c41edbffc71dddddde59c4e27ffc93c93abdb70303ffc9381d5c4600500607006060604127018188
  | 2, 4 => 0xffffb6eafffffffffffffffff11fdbfedf5e59c1c1ddf49e0f77300000000030c4444441042211000490248a8491f9f8006d8fc0077e00e00c0e92c0d5c0824eaf0311e01e59ddf81f5f5f5ec9d0e86a8927ffc00823b803b82f881eef8124a4900000000000012102d480
  | 2, 5 => 0xe00e20c8e00c8c8c8a24e070311ffe92401ffeaaaaaa1ffffffa03db524803db501015409381ff4079679a757f6f8787ffb2743bb8849224955492ffff000ffff903fe493ffe00493fe01fe1fe40fffc0002492a80000002abc0000000010479e00124ff807f83e903bba0
  | 2, 6 => 0x249fffff249ffaafffff207ffffe81f01c1e818181e1849c0f8623ffffffffcb3ababbbedbd5eeffdb6a49005b6aa802a87f903fe80fff6db55fffffff550ffffffffe492db600493fe00aa1fe40fffc1b6fffd54927feabfc3fed5ffffc92492557fffffffffa4a552a00
  | 2, 7 => 0xda4b64faffffffffffedfab5799ffffffffffffffffffffffffffd002db7fd003abaaabc938040ffff27f2007ffffaaff876fd7ebc0924000aa924000000f000000001c01e4981c93ff81ff0dbc0eae20002db7fc002aaaaabc000000bfdb26d2557ffffffffff6b57ea80
  | 2, 8 => 0x92492400fffff55ff0494aa5401e49e49d5249555555e010080423002803030030302020938040c4492492557fffffffffa4a552a00db6b6dffffffffffffdbdfa56ffc01c93abc01d5d581049c0e07fff93f93ebffffffffffb7ebf5e60db0b69f8ff9f9f9fbed8fc2a77
  | 2, 9 => 0xe10e08c4e00c8c8c0834e4703556c9f8001fffeaabea1dad5faf00927ae8009273003740f081ffd0700600407006060604127038080b2cf3caafe4fafafaf746876341f6dc0181f6d81ab81049ffe06238e38e3338832323228d391c8d57b6f49607b6e0606ac12703ff88
  | 2, 10 => 0xfffffffffffffffffffffffffff6dbb6d556da0001ffe0000df8008038030080302030209081c0c4749724eaf0075756045b7ab81ffe38e38cce38cccccca3ce673355db7db7abc0181818116deaf57fd20090141003838000293c040e67fffffffc925555557c94aa557f
  | 2, 11 => 0xffffffffffffffffffffffffffe1b6124000000000001242a15003f0120003f01414140393e1f04051471c4471c66666651e31399a0ffffffff924aaaaaaf92954aaffc71c2181c41818181069c8e4623db7fffabffffffffffffabfffc780780707807070706127038188
  | 2, 12 => 0x249fff00000aa00aa092004aae1edbf6dd5e498181d5e49c0f5623fff6daabffffffffffffffff4069a596777f27d7d7d7ba761a1aa16d1ff2a1ff3f3f3f7db0a8fce1f6c80001f6c80aa80049ffe0203ffffffff6dbfffeabf6f7f2abf924fe900124fa807a87f903ffc0
  | 2, 13 => 0x249fff00249ff00ff0ff207ffe1c41c0181c71898989059c4e2623fffffc03ffffd57fc3fffffff8300200000000000000125028080b24f24aab24eaaaeaf242070301ffffffffe69d5ddd5f6deef57fc30efbffc002aaaaabe084422bf80000000249002a800002540000
  | 2, 14 => 0x1c71c7331c73333335c3198ccaa4929240000000000000000950000fc0fc3c0fc3c3c3cc6c1e0f19924a4900124aa802a87f903fe80a00e0080a00c080c08242070301fedf81ffe69c1ddc1f49eef073c36c7fc5436cfcfcfc36c7e3f3bf107b27d71c77777779671389cc
  | 2, 15 => 0x40000000400404000024e010101ffffffffe49d5d5d5f6deaf57fd2488015524b03fc00093fe40c7b6dfffaa8005555550494aa557f00000000000000000000000000048090000480a000a01c840f82036d8107ff6d8cffc03f0f7e002ffd27107d7df667fe67967d7898c
  | 3, 0 => 0x49224955492ffff000ffff903fe80040080901e1e0000c9d02062124adb7fc002aaaaabc025400bff007b6fff0075757579270381fff7d49200fff5555550ffeeffd01d25c01abc01818181049eae063c7fc6d8a87fcfcfcfdf6c7e3f0006d96daa8000000000490a8557f
  | 3, 1 => 0xfff49200fff5555550ffffffd01b6c00199b6c01ba01401bf0002adb7ffeabfffffffffffdabfff87fff49607ffeaeaeac7ffffff882084100020844004403c20731003fe1b62a3fe7e7e2a1b63f1f9df8038a30380323032209381c0d4792300207ffffffaa836f57ab88
  | 3, 2 => 0x2495500000000000000002ffffffffff36d7f7f55fb73f955fed93f92abffffffffffb5abf5e079e788707f278787863a763b188f3cf3ceefe4fafafaf74ec76354000492aa00155540000000005fff03fb7ffc03abababe93c1e0fffffffffffffffffffffffffffff
  | 3, 3 => 0x4db1555150494a85401ffe92401fc8a0a0a01edfafd200927ffc3c927fc2bfcffc81fff9f0070060740787860432743818892480080fffd5d5d58494aa54003fe3fe7e2da7e547efb62a1f9dffffffffe492aaaaabe4a552abf8005b6ff800555555780000017f
  | 3, 4 => 0x4004040000246010101fffffffff6dffffd5ffffff57fdb6db6d54002aaa8002dad56affff27f27d69a7777557d6792c1ccfe4fe4faffffffffffedfafd799ffffffffb6dffff55fffffb57fd24892554002aaa80024a5400bff92792757db7ffff57b6f578188
  | 3, 5 => 0xf24d24aaf24eaeaeaf24e07010000000000db6aaaaaa0dad56aa02d9120003ffd5555543b5abf540492492557fffffffffa4a552a00e00f6dc0e00eac0ea824e0703f000000000db6aaaaaa0dad56aa0136c36d5400000000024a542a3ffdb7b6fffffffffffffffffabff
  | 3, 6 => 0xdb6b6dff924aaaaaaf9295002ffe49c01d5f6d81ff81e49d5e062000000001b01414140191a0d0407fffc9707f278787867b7ebf588b6dfffaa924aaaaaaf92004aae0493ffeaa493ff55fe1fe40fffffffffff03c93ab03aa2dbd5eafc4925b6ffffffffffffa4a552b7f
  | 3, 7 => 0xf34f24eeffffffffff6deef5715c01c93abc01818181049c0e07ffdb7fffabc93abababedb81eafc1007b68010075007501210381f0fffdb6aa924aaaaaaf92954a800db6db6aa00000000016d6ab57fffffffc03c93a903a82dbd5eaf876da490076daaaaaa87fffffe80
  | 3, 8 => 0xfc048000fc05050500e4f87c100481fc800493fe01fe1da40faf03fffffffedb7feabffffed5ffff8005b6800005500550000000170e00e00c0e49c0c0d5824e07571080140180801818101049c020622db7ffc03ffffd57fc3fdabfff8492492557fffffffffa4a552a00
  | 3, 9 => 0xffffffffb64faaafaff6b57ebffffffffffffffffffffffffffffd040821110433330000f39840d50000000012480002a8000012a002db4db15000000000092154a8eec01e4880db7fffffe0dbd5eae236d8003ff6d803fc03c037e0007fffa49007ffaaaaaa87fffffe80
  | 3, 10 => 0x96d9ffaaffffffffffdb4aafce1b6c00155b6c01fe01e01bf00003c93c93ab6dbfffeabdb7ab40c436dfffaab0075757505b7abd5ffdb6000c0db600d500800df80011fffdb7abe49d5d58116deaf57ff80380303b03434342193a1d0c47927927579e7777777967138988
  | 3, 11 => 0xfff49200fff5555550ffffffd01ffe92401a4880800016deab5202db7ffeabc93abababed981eaf87ffa492afffaaaaaa87fffffe8f49200055492005500000df8001ffffd25812490101011252a95421b6db6d540000000002dad56aff8ff8ff800ff9f8a9f86d8fc7e70
  | 3, 12 => 0xfff49200fff5555550ffffffd00db692400492aa00aa1ff6affa009252480092400015400001bf007f27e07879e727272656793c9cc249492006dbffff550ff6affd00000492aa00000000000000005fe492db7fffffffffffd252a95bffffffffffffffffffffffffffff
  | 3, 13 => 0xb6dff0dbbfbfbff490a856fffffd240164980018016d6af5603ffda49034930300002dbd56ac4492000556db002a8078025400001ff1ff3f1ff3f3f3f7db1f8fcefffffffff6dbff55fffff6affffedb7ffeabfffffffffffdabfff8124fff9f924ff957fbff903fff7
  | 3, 14 => 0xe00e00c0e00c0c0c0824e070311c4080001c70888888059c4e2203edbdb7ffc93abababedbd5c0fff92200007922020200127038080ffffffff9ffbfbfbffdb9fcfeffffffffffb6dffff55fffffb57ffdb7fffabffffffffffffabfffc300200003002020200127038080
  | 3, 15 => 0xfffffffff6dffeaffffff57ffffffffffff6dbff55fffff6affffffffffffe492aaaaabedad56aff8000b69f86d9f9f9fba48542a770db0db150db1515150db1f8fcefe49c4191fffbbbbbb4dbd5eae227fe6daabffffffffff6d7ebf004925b6ffc92555555780000017f
  | 4, 0 => 0xfffffffffffffffffffffffffffb6d6dbffffffffffffffff6afff6d8001576d803fc000037e0007ffffe9784925050506494aa554cffffffffffffffffffffffffffe000000000000000000484020203ffd24803ffd5555543ffffff402495b6ffa497fffd57ffffc81ff
  | 4, 1 => 0xdb600000fff5555550ffffb5500800400800000000000494020620002db554002aaaaa80000000bf8005b6d50005555557800000170fff6db55924aaaa00092954aafe800492aa801d5d400049c0207fc000003fc00002a803c00000007fffffffffb6fff57fffffabffff
  | 4, 2 => 0xfe4fe4fafe4fafafafe4f87c399c71efbffc71dddddde79cce67fff03fb7fff03ebebebf93e1f0fff49724eaf497fffe047ffff81ff6dbfff006dbff55ff0fffffffe1ffe9240164880008016d6af5203fffa4b03fff5757563ffffffc47ffa49006db2aaa8007fffed480
  | 4, 3 => 0xfbee38fffbeccffccf3cfff335e82041088925fffe000fbdd206abfb7fdbebfb7c3c3fff93e1ffe6724fffe0724ffe07fc7ff03fff8fbe41000fbe44554403cfff3101fc9f81f5fede1ffe1fc9f5f87300000000006c1414140240a05007fffffffff27d7d7d7fb7ebf5ff
  | 4, 4 => 0xc30a28cce38cccccca3ce631355fda92401fdaa0a0aa1c9f0ffa03803d03c380383838309381c0e67ffffffffffffffffffffffffff000000000c31111110410884401c77c779bc7199999947dcee76ec06c06c14000000000048140a19ffffe9787fffafafae7ffffffcc
  | 4, 5 => 0x3f0360a03f0f0f0f31b0783c01d75c71bbc71999999479eee66bff03f27d7f03ebebc3393e1f0ff80000000360282828032341a080ffffffccfffffddffaffffffff5d75cf3bbd75ffff995ffffe67fc8238e3308233223328f081ccd5000000002492aaa80036b548080
  | 4, 6 => 0xfe4fc0f0ffff5f5f5cedfafd799e79e79dde79dddddde79cce66abffff4802d93c003c03dad5fae0061861888000000000410884455ffffffffff6fffffaffffffebffc7186111c71999999479cce6203ffff4bc3f93c3c3c33dbf5fae67e06c0507e07878786727c3e080
  | 4, 7 => 0x1453300022222250000000abfffb6d55ffffffffffffffffa00927ffccc927fc8bfd7fc81fffafffffffffdf7ffff77fffffddffd34b2ceed34eeeeaaf3ce61035418638e221866666661863319957f01b0143f03c3c140393e1f0e60000000026988aa88820a542200
  | 4, 8 => 0x61844444402c6231101e79c7199fffbbbbbb4fbddeeeab4d2cb3bbfffffffffdf7bad5d57ffb4d2269a66660005f7bad5aa6c0480000000000000a4b058101ffffffff6dbff55fffff6afffffffffffffcf3bbbbbbefbddeeffa49124aaa0877770005f7b881ff
  | 4, 9 => 0xfffebaccf3cccccccabef77bb54db7ffeaac31dddddc17deef77fffffefbbbffffffffffffffffd55b6edb5549200005578000254000000000001b0505050090281401fc890001fc8a0a0a01c9f0f8201b01b0140000000000292c160e630c30c2200000000001a52291aa
  | 4, 10 => 0x1c71c7331c43232325c2190c8aadb6db6aa0000000001252a955fff93fb7ffffffffffffb7ebf5ffffff5d667ffeeeeeed7ffffffaa410b6dff410eeeeaaf3ce6103ffffffffffffffffffffffffffffff93692abffffffffffb7ebf5407fffffffe9a7777557df7bad5ff
  | 4, 11 => 0xb6dff01bafafaff0902816fe492db60000000000016c40b57c3df7efbbbcf33333bbcf399eed50e20e2190e3999999ae08c46244f00e00c0fc0d0d0d0864e87431168090001f80a0a0a01c8d0f8203ffff4bc3fffd7d7d73ffffffe67fffffffffb7ffffd7ffffff5ff
  | 4, 12 => 0x49224955492ffff000ffff903fffa5f93ebf81f5f5e19edfaf87fffffffd57ffffffffc3ffffffffb0c71c2230c66666601e73399aada424050ffff5f5550edfab5799c71c7199d75ffff994fbdde66a8927ef800927fc03fc3fc81ffd00e3841000e38888888618cc6600
  | 4, 13 => 0x411c7000413300330c3000cca1f81b0141f81e1e1e19c9f0f82000fc0fc000fc3c143c06c1e0f18492492557fffffffffa4a552a0048024050492ffff000edfa90399efbfffddffffffffffffddfffe820810444208cccc0030c66002afdf71c667df666ee651e7ff99aa
  | 4, 14 => 0xb6dfffaafe4fafafaff6687ebe0c3082000c30888888079cce6203efbdf7ffffffffffffffffddff924fff801207d007d07b103f5f0b6dfffaaffffffffffff6afffe1fa5f93ebfa5ffffe19fffff87fc0fc048000fc14141406c1e0f007e1fe1f8fe07878786737cbe5dd
  | 4, 15 => 0x3f03f0f02d0f0a0f31b0503c6727f26d55fffffffffeb69f4f8038e38e3330c33332228f39948d573cfffe673cffe67fd7ff33fffafc7fc2f0fc7f1f1f1ce7f9fcf9828a38e4438e666666b861119943ffffdbebffffffffffffffffe67f27f27d79e7777777d6793c9cc
  | 5, 0 => 0xffffff00fe4fa50fa0f6fd7ebe00240120a0241e1e000360f000cfdf7aeb33df73333768f399ffd549b496d7ffffffffffada7d2a33fc9ffff0fc0faf0facf6f87ebf9b6c492abffffffeaa1ffff6affe492492abf93ebebebd012090007fb7f6fffffffffffffffffebff
  | 5, 1 => 0xebae79dde38eeeeccabef7733fe9a6186aa0000000001052a1117c903f03c0903c283c339081f0e673cfffe671c77667755f733ddfa1c71c7331863333225c319888aa30c28a6638e666666b863308955b6db6d540000000002dad56afffffa490059622002205f5abdc80
  | 5, 2 => 0x6db55555506d6ab5501b6c001e1b6c01ea01801bf00030000514cc30ccccccd50422112affffffffc925555557c94aa557f0000000001b0505050090281401f81f81e1f81e1e1e19c9f0f873000000001b6d5555541252a95005b6a49005b680002a8000037e00
  | 5, 3 => 0x240fed00240fa00fa0e4207c3e1c71c7199cf39999bb479cceeeabffffffffffffffffffffffffff80481f8000487800780d8001e30492249550000000000b6b5103ffb6c001ff248015401e012a0003fcf3cf3badb7feabffdf691ddd559679e557fffffffffbeb57bba0
  | 5, 4 => 0x924000aadb600ff00f004a8000124800001ffffffeaa092954a800000000000000000000000000005b27f2555b27d557d7f2103e1c09659e7aaffffffffffcb4aadca0036024000000000000240a05003fb7fffebffffffffffffebfffe79e79e777fe7f7f7f7be773b9aa
  | 5, 5 => 0xffffffffffffffffffffffffffed81fc8a0db7fffffe1dbf5faf33f03f03c3603c3c283393e160e67e4fe9787e07878786727c3f5ccfffffffffffffffffffffffffffffffffff6dbff55fffb72adfdffdf7efbbbdf73333ffcf399ffd57e07e07ffe0787d787f27c3e1cf
  | 5, 6 => 0xfdb49200fdb5555550ffffffd0007e0360a07e1e1e0a0360f078cfcf186113ffffffd541f7bbddd56db5b6ffff27d7d7d7fb7e9a1fffffffffffedfffaffffffd7fffff81fdbfff81f5f5f5fc9f0f87ffffffffffffffffffffffffffff861861888618888888618cc6655
  | 5, 7 => 0xc30a28ccc30cccc88a3ce610355ffffffff249555555f6d6ab57ffffffdbebffffffffffffffffe6124edb0012480007f8000037e00fc0fedf0fc0faf0face4f87c3f9f7dc71ffe7999dd99e79eee66bffb7fffebffffffffffffebfffe7e07e0007e07828780727c3e1c0
  | 5, 8 => 0x480b6dff480fafaaafe4f8103ffb6d6dbffffffffffffffff6affffffffffffb7ffebffffff5ffffffffffffdb27d557d7fb5abf5fffffedbd5fffffffd58fffffffffb01681e1f81e1e1e19c9f068733fffffffe493feaaabffed56affffffffffff27d7d7d7fb7ebf5ff
  | 5, 9 => 0x6c0fc0506c0f0f0f00e4f87c399fffffe016dbfe01fe1ff6afffc2492492abfffffffffdb5aad5407fffff804925500550494aa55704920005549200ff00000df8001e901681e0901e1e1419c9f020733ffdb6d57f93ebe9403dbf5faffffff5d667f26c6c6c57b7ebf5aa
  | 5, 10 => 0x240fedff240faaafafe4207c3ffffffffff26d5f5f55f372f955fe8a38e2228a33223328f081ccd07e07f27d7e078787d7f27c3e1ccda400000fff5555550edfab5501ffffffffffffffffffffffffffff03f03c3f0fc7c7c7397e3f1e677dfffeef7dffffffd7ffffffff
  | 5, 11 => 0x3f03f0f03f0f0f0f31b0783c67ffffffff25b5f555ff372a97dfd040821100000000000d29040d57fffffffffffffffffffffffffffc0fc0f0fdbf5f5f5cedfafd799f93fede1f93e1e1ff9c9f0fff32db7ffeabffffffffff6d2bbfb87fffffd57fffffffffffffffff0
  | 5, 12 => 0xf3cf7dffffffffffff7deef77fe493ffe00493fe01fe1fe40fffc3ff3ff3fbcf3bbbbbbef3d9ecf779e79e776db7fffd57bef7691aaffffff00fffff55ff0fffffffe1f7defbffffffffffffffffeefff8e38e3328a33223328f291ccd500d81f878000505051890281433
  | 5, 13 => 0xfff49200da45050000f6fd5a901e79c71dde79999999e79cce66a80005b4fc000a8a8a9c0000003bfe97e07afe9787ff86727ffe1cf924924aab6d0000fff00002540090000000900a0a0001c9f020203ffffffff6dbfffeabfffff6afff6dfffeaf6dffffffc7ffffffff
  | 5, 14 => 0xdb6924aaffffffffffffffb5501efa92401efa8888aa079ccffa0096d26c14000000000048152a19fe07f2787e4fff87fe76fc3ebccfffffffff3ceeeeeefbef77bbfe900492aa901f5f4001c9f0207ffffff6fd7fffffffd73fffffffff9e79e777bee6667ff9e733bbaa
  | 5, 15 => 0xfc0fc5f3fc0f2f2f2de4f87c3bbc71e79ddc71dddddde79cce66abfff6daabffffffffff6f7fbf00000000001658888aa8208452a00fff6db00fffff55550fffffffe1c71c7199c779b9b9b47bcde6eabfffffffe4febebebfe6e5f2fbfff2750647ffeeeeeed76fd7eb88
  | 6, 0 => 0x6dbfff55492ffffaa0ffffdabfffb7fb7ebf81e1e1e19edfafd7ffffd24803ffffffd543ffffff407fffffe07ffffeaffc7fffffff86db492000000000000b6b55a901f81f81e1fa5e1ebe19c9f5f8733cf3cf3ba492aaaaabc4211089500000000124aa802a836901aa80
  | 6, 1 => 0xe38e79dde38cccccca3ce6733ffffffffffefbffddfffffeefffffffffffffffffffffffffffffffffb7f6fffffffffffffffffebfffff49200b6d5500550ffb57fd01f8090001e00808080149e0f0203ffffffffffffffffffffffffffff27f27d7ffffffffff6fd7ebcc
  | 6, 2 => 0x92482088fffdddddda494aa5401fffb6c01ffffeabfe1ffffffa03ffdb6d576dbfffc003ffff6affa491042aa49667f8001e7fc81afffffffffffffffffffffffffffffffffffffffffffffffffffffffcf34d2abcf3bbbbbbcf399cc40061965aa800000000041088457f
  | 6, 3 => 0xffcffcfefffffffffffdfeff7ddffffffffffffffffffffffffffffdbf03fffdbc3ffc3f93fff0e7fedffffafedffffffe7fffffffffc9ffff0fc9fff0ffcfff87fff800005a1e00014141460000000cf8e3cf3339e7ff33fe9f799ddd5249124aaa497fff8006defc017f
  | 6, 4 => 0x3ffffffffff3fbfbfbffbfdfefffffffff87fffffaffe7fffffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 107 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 107 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 802 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 802 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 802 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 802 then wireAt i else 0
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
  | 4 => 2
  | 5 => 73
  | 6 => 1096
  | 7 => 1852
  | 8 => 600
  | 9 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf1d1ef3d11464ce0
  | 5, 0 => 0xe2263d48de97efbcdd104eb2d6b13f35d2523e61cfc10d19c9ae779ac95a89a9c670757bc288c20bbc08c1eab938f66bb257bd9fb0df91abb004e94da5db32efa41eb564a112dec49f4a746d9c3236ec9a15058097e564e4943456388d1791358954ff4487f762c686d658868662b3c0859719d67d60cb757b96022e78ee6724729771186b07e8b165a20c3f659dca7365375d0362f8b20d5e18e92c5339962d5322cee04f29a65e4ee7fb034be340704029bbd63be117a23bcf60713b068b463a88fb2334f9c585345f74b42e5e99c02c393efa2bb63b942ab5fce4289ddc03258143561e16ba3b1bf9a5190fea404c0aec79570adbef090abc7dce0117502c
  | 5, 1 => 0xf90b4de9f7cb020df29af7ccf1d3c864f1175b1bec92d1aae9c612d4e946245ce298f88f
  | 6, 0 => 0xc2e713b0bfb76b10be71a1e0bcb73f00b99720b0b448bfb0b0df4330af646960ad2e0240aa939960a9a3fbb0a197b9a09784a480956926e0930152208fc7f3b08bdf71c08af8a3708a0476908953e2807dc9dab077fe6a6076fa7b5074f7bec07293be90725d15206c0046706bb936b066a0c5a05e716a605baa06a05773ce405164261050ec96f04f3d29104e00136048cfd66043f70d2042cfb8a041ed919041daba603f53821037bafe003504ba4032eef6a0306204d028ef0b90264b156024cbe5702330f99022b65bd0182dbd6016f65cb014ad04801447b530141f7c10139c53d01233404011bc3fa00ff965300aba5310081f9bc006a0412005b62dc
  | 6, 1 => 0x17b71bdf17a5e9e117a4ec29177737de1734ee22170b74f11690eae91681c81c1636356915ed4b2715ddfa6f15cd774415b7a10e15b4f30415b0b138155da211151b2a3a14f59fb514993e8614833b6d1468ff331433c33c141d0aa21410899b13acc15f1344798312eabeb312e2822412bec8fc12bcd700127b35c611ab7701116b3293113491f91129a69110fb0df010abdc4c10a379d9109fcc47108703a6100a53360fff65a60ff59d770fd98c360fba41610f973c120f702d710f68b8ab0f4518d00f3ae74f0ed086240ea0cd500e5ede980e0dbc420dfd72760da32cfd0d5ca06e0d0dac290c9f47c80c9c9fd40c435d250c3c65bc0c3549fc0c3225bc
  | 6, 2 => 0x1fa072d41f422cc11f33fc931f2f3c251ec4181a1eae43741e8ef1021e77d5e41e5b5e511e4f21d71e18da821e0a538b1e02d54b1deb2bdb1de6f7f81dd34bca1dcf53301d81b4331d7b8ab71d71a1c71d6cd6c81d5a3d5f1d3236461d224fb61cfd56a81cc012f41cbe74471cb0fdef1c76351e1c2153151c06cef51bc8ecdf1ba9dc6a1b94123b1b82741b1b6c0f801b3cd7fe1b1aef251b1acf761abb38911a8f8f521a5b7c271a36b2a719bfbbd019b6677a19b0bddb198784a31982da981965ab4f195c1f211951ebea194df205194161a4193afd7218955d3a188d5a5e188ace1f187f2f2e187a414e18667a63183f91e018248a4d18121ba217c7785a
  | 6, 3 => 0x2b764c522b67c0312b0e5f692b0c039e2afbfa8a2af95bd02af20c642ae781322aacf2b92a2319462889e56d2824784127ed026327e1bce227dc424727a3027526d9c47126985e45264d2248263e21bf262a7433261559e625fc5c7625b0080b257fe55a2535c88b252c62dd2515a40b24fdaf6d24fa8df224af761924a07677240fea01240251f52388abb92372a591236a83372368dd77235a2880233af722232b415e2307a50922f884d1229bec38227dd52f227b31492279929c226c1c442266ce1e222b9959221ef5d42217890721e534c7216945e7215ccaef215caceb2138568120fe124e20a81cc1205506d320505cc81ff34bb81fe0792c1fc9ea5b
  | 6, 4 => 0x38b2f09a38967e5137fc40e037f1347337a1877a379f0409378bffc2375cdd6b375b7e3f3732440f36fbe881363db55d362cde8635d56ba835ce7b7e35becfe0358cf3ae35698cf6355e2e18354e2073354ddd2b35383ea834ff7c9134796be9346d47b6345dc2ec344097ed3411b516340dfc6033fe2ce833fcd54f33ebe16033d8dfd6338d46a232b1c2e83288657f324a02a8322c3b5e320fb01d31f1bcc7319fb39331675b3f31400583313245563125f652310d9c6130e06a90305b3876303a79092fea24322fa30fc32f7295872f196ec92f13f1272e5be8ce2e43f5972de1f9922ddb841f2dd849502d6a87432d2a4ad72d23c8e82ca67cb02b7a8e1e
  | 6, 5 => 0x4263e65e42638f3a4243806a41f62bc941c3ee0141b8c59441950b2a418f5c274161d8f44155a4da41556d41414f7c16412c8540412ae69341052d754051bb90404e563d400936af3f8761713f1dee1f3f1023023e9368923e8552b63e69ed703e6940b33e4233083e2d860f3e0b39bc3dfc27753de7a5403de02cf23dc1b6d93d89502d3d27991c3d0a24ad3d0805a23ce316213ce230143cb6b70b3c5fb3673c528c903c4ea89e3c03bcd93bca9f273bc32f4c3b8999d33b596e5d3b43422e3b3ea9273adf37463ad129553ab10e5a3a8acdfc3a15200e39e9775539a68350397bc5c5395504ad3922c1823915264c38fd1d5238ee789738d9880138b4a696
  | 6, 6 => 0x4db13a794d5713c14d1295f24d0290b54ce3fd384cb779874cb5fcd64c94b2404c74d40f4c3b639b4bcfb4364bcbdd154bc5ad214bb93fa24b2a1f1b4adde8354a8b5bb649e3eaf249ba0d864999a837490f17c148d0d30c48b0f74948878b324878206e48628d5a481d8b4047fe9ebf47d4b0a747bbb5f44799ae3f4757162e4712dba546af353e46a53bcc46a1b64f468fa78346876a954636564f4609749245d62c5b45c3d9ca45aab30a454e2c0b4547295a448f0380448afd574484883b4479b7cb4441b6fa44201b5f43f3925543e8a46443b750fa439de46a439b4b4743823e2d435a0ff7431dae1a42efe5f142ed82d042c847e842c5cfa84269fe09
  | 6, 7 => 0x5aaca0985a95ec065a950a075a84da6e5a56ee935a4c32f75a3aedca599ed12b5966b4a258d3650d58b7713958b606a4588d6ac7586a34245847ff905823800c57dc4ad0579b1a0f571d5d4c56e9e3da56cd0749563ef60256347ca155d3b33555d101285580e788549480e45493695a5460422d545903ac540f820f53a9f6f353a7f1335386e24f5351cbda5315c32652f63e9552aedda0525f25da52435bb1520bbec151e35d0f519cbf93519aac36518cf9da518a1f3c518788005184cd155126c5eb507a20b85020dd244fcc9a964fa708444f88f45d4f0f77ea4eeb644d4ec45ac74eb54c7e4e843e944e18fd314e096e7c4e0507784debd66e4dd81a45
  | 6, 8 => 0x6a79a86d69f55654694e8b3a692aadab68d3ea26688f37eb6889f7aa683dfefa6824c0f467918f32676875f06709ee9166f1615566c28e33667d03796610c0db65dd771a65d05715652b01026514ecda650d648e64bdb8e064bac88964afce3264ad9d11649ce4a76489f5e1646d39ee644ca90d644bd82d644a598b6442c678643f0fa06420de176414ad6063b385e66389f1306368eba1630250e162be3d8562aa29d7629fd0c76299f85b6296e9d562942c0b624c9f3e62152e1562116502611fe3b060bf940f6036380a603631f45faf81495f8409ae5e7be1785e6f074d5e07110d5dc555465dc176f95d7041865d6ca6df5d26d8955b0cc4745aec65bd
  | 6, 9 => 0x77540470774cd5c8773f666e77357c89772d7915770d892e7705c57376d1e14e76cae02d769e6ed076128dff760cf4d175b01fd575b019e575508300753c2ea5748b877b744d5e01732d982472d916ed72c6265172b196b272a9809b723a3698722a19e772246f1471e0f65771d6a3af716fd72e712100b270f6bb5970892f187085a6f570840884704a3d737045fba76ff4fb906fce7b9a6fb074a96f9564ab6f39b8c66eb38bbe6e4c30f76e10b1d66db98e1e6d98f4416d6b26736d4504996d1e15306ce89af66ce6535c6c9f88616c99b38f6c7f18436c16195a6c1225276be985596b947efb6b8be7c86b0be2706ad222af6acbd84e6a9dc5756a8add52
  | 6, 10 => 0x88d3bc75886d93bf886a4778883d6c62882324b487bce2e386ea711386e40bb286c72eb08626eb5685c289f885bc7349857dd85b85369dbf851ae0b88462899083f4137083d09f6583a9e33f83555c0e82d28fc9827826e3825f4ea9820476f1817b91c88176ef8d814fadbb80fc8b1180a021098089ff28807d9194803d66dc8007adf87fcf571f7f3a7fb57f31ec2f7f1426547ee94a1c7ed5a75e7e4ba06e7e362fc77d185c717d0baad57cc0e3c87cbc1fa57c7da8aa7c5621717c26b2227c1fb7147c078c5b7b5465e07b3eb7307b1a21ad7b018f4b7ac0371779cc444579c15e5f7985e72978ef1e0f7894999978635a26784624e77826510977a6d42d
  | 6, 11 => 0x95fff1e195dc061b95bc6fc995906e86956f16ac952292e69505b23294ec576d94e9e26294616ddc942f2fa6942ec9cb9401d6f793e4190c93c5a5ea936d94ac934891a4933c837a92d654e092c7fbc092b1cd1c92a910b692a772099236d1e99103ece790eb8a8f907a004d9050e88f900549328fe976bc8fab71608f86f9798f2026ed8efee7dc8efb916a8ef74f9e8ecd39f78e61c8a08e5a34b38e288fa28df96add8df8a7468da68c9a8d5d65388d1f94948cd13af68c977c688c900c288c8170268c7bb3948c6ac5de8bff713e8bf362358bccd24c8bc3bc848bb103c48a9b56bb8a98fbfa8a6c392f89ebde8d89ae7b0489654763895fcb2788e4c757
  | 6, 12 => 0xa5b6c7b4a5af11d6a59aca27a58c0d85a4a48168a49db220a4466341a4315785a3d7e2dca39e86e1a374d5c2a347753ea2cd605aa27d7ca1a1f45d28a0bc88afa08d9de19fdd39e19fdc73c99fc8ffa69f9c75c39f639a619edccf939ecdf5019ec36ad49eaa62719e1bc1949de79aed9d8c00379d8aacac9cbe89099c11dd069b9dc2959b7237bf9b1f59e59b19d9bd9afc38d99ab8ef999aae3b4a9a9e05e49a7350e69a46a3fd9a21557499b7a00e9974f439995ba3539928b301991d333e98f0a2cb98e48e949873f4df983da399983b066f9825edac97dd3ff79792f99e97783c5097776fdd974e3b2697419e7a969f1d8a96804915965cb9d4960301f6
  | 6, 13 => 0xb8cd64eeb8a2cd86b82c7e2cb8256ae1b80a5cc4b7c45840b7656218b73ea29cb72327bab63753ffb58f98e8b57fa0cdb56a68d4b55a2a65b5105e0eb4b44996b44d8bf4b41683d1b3c92ab4b3280b90b1d3ae44b1b2af90b1969782b16fbc65b100be66b0e825e0b0914d4eb081973db05ec419b04bdaffb018e720af3fb279af3e026faf2a03c9aebfae0bae3c991bad522c33acfa0703ac3fb224abd6af28abb77940aba852e5ab8c60d0aa56d0f2a9f3f21ca95a666fa959a536a8db1a58a8af95d8a872a584a8389af6a81cba93a7ea94a6a7976b08a78f433ea7591efea71ee7b6a71dcc7ba6b84749a6acad52a6a85245a68250c3a6819734a670e93d
  | 6, 14 => 0xce1d3319cd8417d1cd0673a3cce8bde8cc498f00cc06da9ecbac0d68caeaee9cca25fc57c9da2643c99b4c1ac979098cc812f23ec7e4482dc7a0526bc72efdfec724f4dec70e8470c6e9eeedc640c30bc4dc3a0fc49cdd3fc440c8f4c40e01fdc3dd9fa8c3d5b3bfc3bb2fcfc39c4a99c38e39adc36565c6c319c9eec2f54f1ac2eeb628c2a07749c288dc06c24e97d3c21e08d8c1a79c02c1980dd4c173dfa9c118535ac0f2ef11c0c5ed4fbfe0b08fbfa90f53bf831d8fbf7374a3bf4ad309becbf4fdbe407d9dbe28b754bdb32594bd885560bc8ab411bc72486cbc380e65bc26b25bbc20e1d6bc1309f3bb618e87baff601cba9501efb95654aeb912d58f
  | 6, 15 => 0xe47ad893e4371925e42e0fa7e41276b4e3e77c84e37a11c6e349a189e2681605e227e5b4e0f44f64e0114ebbe0000a04dfde5416df8a4c61df743b54df5cdb1edf48fc6ddf09c0d9de1fb178dde85fceddbef371ddab81f4dda9e347dd8964dedc8c0fa3dc065e25dbc8c1aadb6c3661db69e5c3db05b245dac8e3a9da970d0fd956fcc1d8acaa62d7ce6e3ed76d371cd64e113cd5fac279d5e6aaf3d58cfdafd5579dffd537dd35d4dbc3cfd4760be0d46d5b4dd456a8ced3d62db3d3b9ae9ed3a594a0d2c8d65bd2be05b4d1e28a9ad1c9604cd1672bbdd11bd1bdd0c4fb36d0888e97d0277fc0cff1c18dcf871251cf7ce646cecd35e8ce9b8a79ce94af2d
  | 6, 16 => 0xfc7dfc51fc6cc6c7fbf7f895fbcbfd2bfab02947fa4073adfa0c665bfa01a82df9df7039f978fdbcf931b453f7ed74b3f72b1146f6e341f8f6619de2f6554624f54fe77bf4506607f38ca2eef307fcc5f28af4b4f241e0cbf222ad54f21b8eb0f1969ac3f18a1ef3f0aacccef0912b09f08e7ec3f03d1537f0187fb4f0027372efdfa4caef399e47ef21bdc4eedf373feed712c4ed695450ed20f704eceec335ece9c096ec7b78c0ec78cc1cec2b3a7eec10b77aec0cc4b7ebd3572deb190079ead25687ea7ec12bea67420fe9c68387e96e6d6ce9678ca5e95f0136e95359f5e913aef4e7da9511e7459f10e66d0646e5e84171e5e59d31e5ddf952e4c3a2d6
  | 6, 17 => 0xff317246ff18f50fff17f374ff002957fee12d4afdb6ef26fcab5a2dfc949f94
  | 7, 0 => 0x44cf92904423e6404311bd204308058041491590402e11603e9481203b4ae7b03afe77803a89988036d905c0350798603490a240320e63703133037030e74a702f837d302f6ee5302f1115b02ed087102dfb56302d80ab902d6e57702cc835602c54e0902bf725f02af43b6029867730285c8da02830780025ec0ba0257115e0218019b020c792f0204513001f65bcb01f2ab5901dfd2d501dd0ad401c8edaf01c0a2e701b3d98b019f2c06017cc7dc01701e9d01520e140139acb000fe0bba00e3454100df4cef00ddacaa00d1a11900c98b4100c9282200c659e600bfe91600bde8f600a7538a008d077d00833f6c006f4674005d10490028cf7e00173993
  | 7, 1 => 0x988679109882cc40975d7d20910d4510909518d0908571508de5eac08d919dc08c604af08b20ca80878cb86085d631f0854b3340846faa10845c5390840079e0819df0f080ed280080d9ecc07f001d107a21f26077c039807682a9a07538b61074f51840741760d073101d6072f7f9a071e27ca0703f3cf06fab42906f9416206eb5efe06d3d5a706d0221406c0046706b7d867069ee05906702c4b0633d610062a64c9061fa53005fc727d05e9d15705cb050505b5f86d05adbcb60593684105809f57057cac940562d82e054720d705433d89050ec96f04fe9af004f27c6e04efe59204ef222904da411704d4d69104bc7839046c56c70469870f044f8bc2
  | 7, 2 => 0xe7c9bcf0e657e930e623ed40e49a7e10e3a65150e2613790e1cc3380e02eb100dce8b570dc3bf030dac57240d9a56f70d7abef60d732b570d69f8b30d634f9d0d53ee0d0d4096dc0d3721ed0d1410b50cf472090cd582ae0ca807f80ca67d530c9f47c80c85d2160c51f0e90c4aed7e0c3f7a660c0f1ef80c0893570bff36ba0bf9b96f0bc14fd20bb75b310b9cd77b0b8ad0ed0b7bd4250b6370810b2a34c60b26de100ae9daa00ae66ab50ae22cb80ae101ee0acd886a0ac65b250a9c659f0a797a7b0a710d8f0a6e173a0a61ec200a606dbb0a4866b60a448bfe0a413a8b0a27a3d70a22a6270a1a357c0a1983df0a18e69e09d2ed6a09c35263099f6d8a
  | 7, 3 => 0x15323cde1506e03e14b6dbab149d58781479277d146ac20b14550642143d22131429d1bb1416aabb1406477713ecef1313b59c1513a69426136dfdc713502a1513477885132f3bae130fd46b12b9071012b0971f12a19c3012903fdc124f981e12373fbc12344f22122a507612244500122291eb120d0f3e11f60a9d11dcad8f1164664f11523d8b11427efe1130462f10fe772e10f75cf310f0ded710e7060f10d0e74110b46cf910967d651090d493108fc7f2106e26d4105fae6e104b6eaa102eaf761023c85f101329a20fe8f2f00fd4a5750fd0eae90fc1bf1f0f99684d0f6354fd0f3ad1d20f2360c70f2023d90f14147b0f0c76f70eba29ad0e8b8cce
  | 7, 4 => 0x1a74c3591a5bc94b1a20c47019f6988819f1e19919edad7f19d9ebef19d25a4c19d0ecac19796659196ff48c196e34a2193520121931313f1902c96318fa936918f6745818b6bc661892be9a18696a68185335d2184b5e311836310e182d10ee18110f5d17ea28fb17e62cd317c643f817bbf6e517a8afc0179a8b2e178e88c91776e90c17643bc317498e5f1749637517252f951714fbde16ff47ca16f6858416db87d516d5435716d29058169622a1168592cf1683187b1666cf1b165ad6cc161547e0161492b9160187df15fc2c4415e7beba15cbbab215b7a10e15af6d49158a5a4a1585e0cc15622ab5155da41f153fddbe153e33c31536f5a015335719
  | 7, 5 => 0x1fe542131fd8a9151fd4b6831fc13bd91fb643921f83d1e61f4dbdd41f39f1401f2f3c251f23ed1d1f03fee41eeec1591e9b53ed1e7eb14c1e7de7211e777df81e7632cf1e6fda161e6a217b1e4bb9171e3dab361e2f2aaa1e164d8a1dffd69e1dff30a61dc68fde1dc012fd1dad68741d9d66c01d74b63d1d6063d91d3f06c81d3650a61d18c2e81d0e8a871ce3c2e41cd68fb91cbc460c1cb242451c9f13431c8d0fad1c8014c21c7cdbcc1c76082a1c71e4881c1546661bf9dfd31bf684ce1be5404a1be0f1111bcad3701bbca6341bbbfe191ba9698d1b9301401b86f3c51b86d9071b697d621b61e0a31acd78dd1ac4360a1abe4abf1abab8251aa030a6
  | 7, 6 => 0x2600f34425fb628a25e8860825e1be8e25d052f325ce221c25ba81a2259602d1258c272125771f2b256bfc3f25463403252dcab12520698c24dbb8c024b64aa324a7126b249782d9240fea012409cb5223f4142323d89a0723d66c0123abb3e7237cdf75236d6f902347e6ea233af722231a64bb2303c0fb22f2224e22ee679722e8322522e324e622969a15228ad9c722776461226d8973224692d022253089221de1df22178907220a536421ea698721d7fe3c218e6eda216f51192126975e210ec14920ed85b020e5525020cdd00120cc784520cc771a20bfad6f20bf63c920a9d5a32095c4822086e9f02079691420404435202fec44200ded9320041863
  | 7, 7 => 0x2cbaca252caf1d992c89e7172c6000622c51623f2c25ca3b2c183dc92c0bc31d2be875e42ba205482b9b32122b7c66cd2b5f5dba2b57d14a2b2ee6b12ad765462acd8b622aacedf72a9d14172a80bb2d2a4b17672a4ad19a2a01efe629ffd1d629ecfe6d29d8b8d129d5e82d29ca4f0429a94a6629a144a8299da084295b615629539c7b28ecd37628d669cb28a985ec28a59e022899f5ac2891e9e228727a442829122c2823bbeb28124cda27dc424727a587dc279a13fc2792ed33279117b5278bc274277ca5ed276fbca32763609f2729c60326dda5a626cb330626c41248269b937e267f7473265d7657262a7433261f05832616ccf4260f2fa52604df58
  | 7, 8 => 0x32c021e83270bec332607e9c3245056c3204fa4d31fa49f931f1d92c31ee417431ddb2e431d9758831d6624031d426d331d1dc0f31cb1f3231b1172131aae3a531a1089d31554b2230f8a76830e893b330e2f8b830de91cc30d028c330be633530ba657c30b7f1f030a4d5ff308333003070eca330166e86300f02c9300dcf043000c3ad2fce003c2f8a5a372f890e292f3b37e52f24dae12eecde952eaf4ed92e9539902e7aa3482e5e87332e51cea52e2d2bb72e2bc1752e2afef12e1b1a982e17c79a2e1580da2dc2b55f2d9f33e42d94e5da2d8fa4172d81cd5d2d7813492d4504682d3c4e342d2583f22d0d19992cf1b2a32cdd6e902ccc94c92cbc209e
  | 7, 9 => 0x3886ec2a3859cdf737c08119379d6b013798d139375c31ee3757743e375409f43734ec3337235dc3371ada3436fcb22836ee023836e058d836d57e9336bae814368d3698367e9fd2366f70bd36572386363e06d3363db51236365267362e5c2436205800361093413602c3c835d2ac5935cbbfa835af869035a6ead7354ddd2b352a871635179ab53506e00b35001e8d34fe19b334ed7fbb34b1ebf2348d50cd347febe2346d47b634625988345a96e7343ade3b3429b5c13416267d340361eb33f4f10c33e5cd2933dd330933c0fafa33b233f7338cd1a7338ca333335a973e3347b6d5332632b23300750432f95b2332f2c27532e5db5532e4f5e432ce76dc
  | 7, 10 => 0x3e61e7e03e5784fc3e416e883e1b4fe13e06d4c33dcb5fbb3da1925e3d7fd1de3d79f0be3d6725923d53b7463d4b42323d1dd4613d1524cf3cf1a6fe3cca105d3c8db4783c78725a3c528c903c323fe83c3132a73c0ba7ee3c0b4e913be97a793bdc04213bc32dcc3ba170223b8b09733b8770e43b801cbc3b6fa6533b56b80b3b3282743b1f020e3b161c453acbca7e3a9041623a732c1d3a6dfa2b3a6769953a486f223a382cfe3a333ad63a2d5f243a2551873a14a5ed3a13611739e493de39db5d6439c351b339baf75f39b58883399419c3396d524c39573dc039566fbc39278ce53918c5e239170b0e390ef41a390d6cb5390a1faa38e9f4c4389f2402
  | 7, 11 => 0x43f6ffd143f2c6d143e3e15643dcf02d43dcc8b443c02be143beafb743b750fa439270b4434eac9e42fabb9242d1484942c5cfa842c2937d42bbe5ed42b7951a42aed54d4248d2cd4242b66c423727a942308009422f980e421ddd714210592f41f4466341d6f37d418dcb0d41556d41413f3aa6412b806d4128b85840b80b0740b0f8cf4088dc534062af31405830e3404c565040106cb43ff50f153fe87d793fe06fdc3fd65ae43fd297383fcba5ae3fbbd9593f9a5c103f66c5853f5f7c4b3f565a033f4799b83f341a963f2abd0b3f1dee1f3f1b959e3f0b15ba3f0028873ee490dc3ed3e4373ea6761b3e9e3d9f3e9706b43e8956f83e87bd2c3e6d974a
  | 7, 12 => 0x4c39fd774c22658c4bdef1464b5b394b4b39864a4af6c6034af5abfc4add0e754ac5b9a74abd17144a62d42b4a5c904b4a50ca294a02bc7249f3b1cf49d8bf494982a83a497ebefa4966a7df495d7fa14931794e491ea3b24900642248f4b38e48eba98648e36a4a48e27d6448d1af4748a02b9448772e714843f1aa47fe851e47da95af47cdac8a47bbb5f447af64b8477db311470492d146d50fe2468b8dc1467018b64656dbd34653db0b46401453463687bd4634331746168c2a4616648d4611317c460c3ab746000fd245f068b245f008c245d30e8d45d1dfad459b6cdd45553f88453a480944ea75fb44acb681449cab7f446036eb4424224d44183045
  | 7, 13 => 0x5476faa35472351f541a0ac353bf626a53b5266e53956e5f5392541d53877f185386e24f537ca56d53580fea5356e1505315c32652bcbd3952bb119b527c85de52286dc152185da451b27c0b513bbe675136474e512eb99051133db950f6596350677d8e503fd8fd503cfc32501cef114fe2b4ad4fda814b4fbbe0534f9ea8634f9dc3754f7c41694f794c924f55e7254f52c2784f3dc68f4f3d0cc04f388a604f2eb7bd4f29e0d14ee7563d4ea8df604e8e86ee4e6f646e4e50438c4e42551f4e0b11554e0283ef4daea1a24d9eef3e4d95b4044d7307324d5727714d2bcbe84d0eb2024d0635284ccfb0684cca61154cc975b84cbfb1264c44d0584c3be688
  | 7, 14 => 0x5bf853e45bd404c65bcef71f5bb1851f5ba1adaa5b9a116a5b956cea5b5bdba75b255c2c5b04f3075af9d14a5ae5c47a5ac5551e5a9ace705a659f515a5679105a2d53745a25d20559dd2bdd59d8c70a59d13eaa59c5b10e59c09adf59bc9aeb59b2f5d35998372e596ccb5f5969f0b45966002a594ce29958f9c31958d2fcee58ae9e8f58854e195880dcf1586024035843081a5830edee581ea6435815251d5801c42a57e148c157ca3f4657b3b76857896fd057836091575cff3e5758950457105f8756c054eb56b1351956875f76567627c1564a25305627727b56156b0c5613d8ca55cf1240558bea72557fd9225567339755251765551bf51d54886433
  | 7, 15 => 0x642bfda96400dcad63e0daa36398058e63902cd563801820637fdd1c6338a24c6331f991630f399962d50a1d62d1bbfe62ccf2c46279d816625000bf61ee2f5961c6985461b8fef361b372396147bfd961434150612b9dd1610723526101f15c60fa26c460c2b5c860c1d93160b4ef9f60ad96c6603151996008f1465ffb23d25fe2f2035fbe19a35fb94ce95f93e55f5f76212f5f4c422b5f2c42f95f12be515ef28c9d5e99d1705e91c3d35e8bbe055e77ec1a5e7703d75e6720a05e2372055e1e3d015df556685dd0fc455da9cdb15da342965d85382e5d81b6995d813a755d2467545d2251fb5d10b1c75cbea7345c8581a55c79e6b45bffbba95bf87bce
  | 7, 16 => 0x6def1a866dc9ac696da50fba6d8cb8586d463c936cbbd06c6cb4bfe26c37439b6c1d2efc6c1225276bfb4b7e6bea76b46bd4c10e6bd0b19e6bcc1d2a6bb3172d6ba88bf96b828e3b6b71051d6b5e28d56b5988376acca3e36ac05b686abc5bd46a76d92f69df908669d17f0b69a99c6469840b4f693b9d216903158268f996fa68be86466889f7aa686cbb42681828b0681506ba67f7f0c367e35a9167d40c3f67d1b34a67c1632967ad94e7679e92206778b7ba676875f067536c9b67274c9366fb0f7b66854e32667c5d7c6660b8af6608295f6604f7c465cb6ba365a071736597e384654c0fd96510b8e264fdcb2864e5f84864c7305b6434f5fd642d2295
  | 7, 17 => 0x763e52c0762e030576163cae75d3785875cc7af775b65fd3759330d2755bd4ce751a0d7c7514684f750150c874f8af7d74d8596b74d11cd374cef60074a16c397498330c7497e3b5748879d974818683745a4dc9744efcae744d5e01744c28c07415c86473fad5ba73dba24373d834ca731551ac730835df72d5e80772a9d8df72562a0c724d3479721be5d971bb686171b5487e719899b9718f5416718bcff370eaf74670dab2b370c2cd25709007b370607915703ec993703e554a702b84c16feb46966fd663b86fce7b9a6fb3b7ec6f9f68d36f61bd9c6f58f7c36f57ddfd6f124c5b6ed9ebf36ec6e9996e41797c6e15dd3f6e13b0096e10b1d66df25566
  | 7, 18 => 0x7f3f92967f34ac6f7f31ec2f7f24fdb47f1f50917f16c98d7f05c65f7f0181c57efc0dc87ee6df907ecb9a337ec36c387e4539567e36f1407dae52e77d996a0c7d7330017d5d0bd67d573e807d5410fd7d033f977cf842807cbb4c977c049b887b7c66037b4e4f277b4e07a07b3c6fc47b2d3ed67b1569587b0a1fc87ac958e87a968ec37a94adbc7a8ccb757a7fc87079ff3a5579c677c7796f7775792340e378dfec1578dea76b78d1f4b478c7fc7178bfda43789a9bef780e3b137777657a776d562d775bb9297713c9a1770b5dba7708dc6a76ff402276cf6a3a76abe47e769aab2776981fb5768628ac7668473876658cb3765844367654765276497d33
  | 7, 19 => 0x8731f97d872c744a86dfbc4286d79ddc86c120588698f62586916997868e9052867a87588676cf7186721e108645f2558622a2d9860a47fc860495ee85eff9968597b3f0852758b6851d5da084e01c0984c8a2318499408984931988848b61e2846c584a84623d67842f35f48429fe238425e5d08418d0d183b5fb2483a4d969838eca5c8389f4fc837e504a832c12cc83076e65830757d18303c5de82f6cf8d82e974c682e8211482cc02098273995582649a20823aeeab81fec16481e2ca1681a4018580ffc97880ea673580b6862c80b1f0ea809a22398064c63080637ef5804fcc11804e43568031dae5800163fe7fbbfeb07f6e3ca77f6747c67f570ff0
  | 7, 20 => 0x9110daea90f2d9f090e3ee6790e33b3890ccaa0190bc7cdf90a7af9c90a74881908f69f19067aa989063591e904ad84e903d23ea901c66159007f4cb9007d2808fa43def8f7a01798f744ebf8f42a3bd8f3d7c9e8ef38f198ed7b53c8ec881858eb62a0d8dafcf868d9a8b918d86b0a18d6c60638d5d65388d55c31e8d31ab898cec40758c9f99b78c8bc58d8c711cae8c4f20c68c27b2438c1c3a878bea85a18bd8affb8bb4b8748b333b408b313f378b1cc0208b00c48f8abe4a978ab5742a8a6c67b38a2b70398985c13e897a6cf8896c9c9e896ab4c8890870db88f3d1a288e230d888cdd0f988c27626882df267880948ff87f5ddf0879cb8be874d0bf6
  | 7, 21 => 0x9b0e5f319a9081629a89a54c9a7458f09a63a1d99a53094c9a3a2cdd9a2a8d2f99ffa31e99f4c6ba99d26a2499a96ef6999f42e99983301d995eded0993a630598ede31198e48e9498d765599820429697dd3ff797d3674997c46bd0979656a29791fc0b97542115973c843f9670d66b9667385796333b3d962b34749621f422960e62e59602715495faf2c595dcf3a895db61b095ce3a6395bc6fc99582e9cd956f16ac952eabf59506cb2f95052db094f202d494a40e8994a3122a9439a8659411040593da54a193646bf092a6e50e92a543ce92824f8b9267466c9258c13692521ce7924fa2c391f2577891ed170d91b97a6091a709bb9127c9dc9113a2ba
  | 7, 22 => 0xa59aea1da5131d6fa4e4364da4dddfcfa476667ba454e127a4466341a3448999a31f67a1a2d128c4a2c013dda2b7fc6fa2991fa6a272e4d9a2100302a20951b7a1bba7cca1996e1ba189e56fa1661936a11191f4a0fb21b0a0f22f33a0ef45dfa0c06308a0ab992ea08ce95fa02c928aa00816c6a000b1c99fd0e7a39f87f3f69f78bc5b9f1c46409f0120089ef5ef599ef5815a9ee8402f9ecb03679e937c8b9e5b78069e5494c79e30a0099dbfc3e49d6a48e29d577f529d56dcac9d3b690a9d2030b59d0d0ebd9cb58dde9c8f7fe39c60dd669c542b6c9c42dfe09c34ba409bf0e3339bb3cc369b7f4c799b75d31c9b6e75a39b69b2ca9b42c6ed9b3bcf87
  | 7, 23 => 0xb18e2078b12b8a76b125cd7db0bc721ab0b93c27b061e6a8b03607c1b0165ce6b011af5cb010d0e0b00e4f49af9e9e62af48b1b9af18598aaecf139eaec42b83ae98a93cae5f719fae08faa1adcaebecadc0bf04ad3c9579acf61d51acbe40f2ac9c2eb1ac65e7a8ac295b86ac013418abf7a0eaabb50135aafa63baaae116caaa764e8faa66fef0aa5f4975aa24efd1a9f41e6da9d234e8a9bdbe5fa9b5e602a9a8db96a9a7475ea99b31b9a93de178a8f88e46a8cc1ae4a8b12aa8a880d6b7a871e4ffa8375a8ea7e5a264a7d3d57ba7d16fdaa7ce4ed5a7c9bb1ca7c9973aa7c6b0a6a7a52599a78de538a710465ba6b6a45ca65c6c20a637c91aa5df2d46
  | 7, 24 => 0xbcb9d0f1bc87c101bc708fb4bc3997dbbbda4691bbd9aa7dbbcec2b3bb8d5eefbb892955bb878fc6bb767b39bb34bab4bb3314debb24627ebace1b3bbac9d606ba8c7b43ba6119c2b9c5edefb9c143e4b9a808c0b9a15c75b98be5c4b96e7122b908a40ab8e3b954b8a61ab1b8a4e3afb8a4789eb896fd6ab79fac04b79c3501b7913a1fb78e6097b777c4cfb745e89db719b056b6b87180b69bac16b67ab347b665f7e0b63a59f8b5f12616b5ae34cbb5a4d64fb4d2b738b4c678f3b4672365b3ecea6bb3e5304db3c7197fb3bc974bb3a34628b3394c39b3355976b3199e44b2fd2632b2de4f3db2ab3aa7b27b28f8b276b23ab26e25f3b25138d4b20deb94
  | 7, 25 => 0xc812f23ec7f63003c7e261f9c7cfe52cc783e54ac7778c84c7244e65c6e2328dc6ba2a7fc6b2796bc6a43e67c68f7498c66d370dc66641c7c65511a7c639282cc5fba838c5e41ea5c5bb06c0c5a4c6f9c55a2346c4e94653c4da9df8c49d066ac4481f77c40f2df1c40e01fdc39891ccc3931b8dc3613a05c35f9b58c2d2a9a7c2cd0c77c283dc0cc277d0b9c242df56c22af8a0c21e08d8c2033928c19019f2c184400ec14785d5c1183c8ec0f75b16c0f18e98c03e47a5c035f744bffdfc29bf8b3a2cbf6ba5fcbf5c7acabf55d6cbbee0b8f1be642babbe5ac951be3d9a8dbe3befbebdd7fd38bda6d551bd5007a4bd3a3532bd22ef2dbcfcdd93bcdce5bc
  | 7, 26 => 0xd81b57ecd7b78622d739dc77d7244ef1d720df28d66d17e9d64c5e49d6324223d61e9a62d5dce761d5c28945d53de5ddd4d4c74fd4a27a0dd4872c3ad43ee6d4d409145fd3e17c61d3b0f850d39c51fed36da9fcd353a125d3407cefd2efae00d2ca58bcd28a48fcd23315a7d1e151a6d1dfbb6fd14c61b5d0b8e0d9d0a0df07d02f862bd0076af0cff5ad61cfee0903cfb0fed3cfa4cb5dcf910f34cf8df9ecce984a8ace94af2dce4da72fce442986cd9d804ecd88a925cd3d5fe9ccebe8a9cce12fcccc77db55cc6645b8cbfcd68ccbac56eacb6777e5cb529d26cb503159cab5d486ca5b32e1c9d2db97c952a32ec90bec13c8a1028ac871f6cbc861f688
  | 7, 27 => 0xe835be74e7f6cbebe7d9c208e776ca17e6ec0f69e6b284cee66dc293e668c321e618b202e604cd1ce5d9d306e563cd62e520ea3ce4fdb768e4b06ecde463942de4431c4de3fedb01e3e75bade3c547c2e2446f84e243d4c0e234d57ce227e5b4e1d37476e1b9af60e0f4334de048e963e02b5e22e00c8ad9dfc005fcdfb324b3df7e4a35df4da885df378cb0df293675dedfcd84ded807ddde45c8d5de1a2cf5de0dcec1dd8947a0dd44f996dd0386cadc9b34e1dc8733d7dc450630dc2f26ffdc16dd87dba9b9bfdba5d382db9cb6badb57c61adac79d07da706628da5659e1da415f24d99360abd9540efed91d47c2d8f87f4dd8ec1a34d86c86d8d8595cb7
  | 7, 28 => 0xffbe42afff897d3bfe751494fe5521f7fdc0814afd957a82fd4ed672fd3b8b21fc9c3ac3fc792c06fa904658fa7a216afa4d8e88fa195623fa0c665bf905cab7f8bae7d6f85763bff7eb3a93f7daac65f76914c4f74ad84df707a615f6af565ff68c45c5f5e99d22f5a6ed2ef578bfcdf4ad077ef4920bdcf3c3a3faf2e77915f279b75bf20090f0f18fb9f8f124c0caef241b62eefdf988ee9f484bee587d50ee573222ee4424d3ee3f4de3ee2a3fbaee092ebfedc4ae98eda63b9ded7678b8ed44dcb7ed36b700ec84cd3dec4ed445eb9028f0eb28e637eb12ade9eafbe6e4ea5ac554e8e4a77be89b55bce85a06bf
  | 8, 0 => 0x1069f2810fd78a7a0fc3b1df0f597a970f5790440f3fa5900f3ad1d20f2555520f0eb80d0e0815b50dc84fe20d82bce40d1f0d050c773f860c61d3620c0d30c80bfe0a830b7bd4250b15f2c70a944c7d0a39349c0a165c0409de22d109cffd82098434f409362f25091c8009090539cd08f35af2089092cb083550080833f08107db97c807d6e69c07c4f17b078e7200074f5184069910f8068a022606313f6305dedabf0542e9eb053879fc04d9263804c063540455b2390449746d03b7b6530335e21d030b9f2e029f3d03025d084f02364b0c02259117020738450164f91b0149a9e5012c952501203cb5011ae94c00e490f200e34df100ddf2a30079ee1b
  | 8, 1 => 0x237cdf7523771c992337f35b22a83ace227957f7224ab559223364cd2192b39b2161c55120fe59dd20d53b2f209f6777207f55311f714bb31f233dd11f1de2f31e4a28f41e1e5e521dedaf2f1da0ad9c1d6cc1251d12c60c1cca14431c4f9d401c21cf931b5837d81b3c369e1afe2ed51acd78dd1a80a4a91a0a904719d93785194af0fa18f69717188644d017e236e6179e92531795e89716bebe4f165c071915d5932115c9f8f4158378621566e6f21526407d149d5878145fd9fd14577e26143b447a1416aabb137c4e3813753dcd136fccfe133beb4812859ef01203cd3d11f56dd811aa665d1134d98b113370611130462f10fb98ac10bf01891082a12f
  | 8, 2 => 0x378e462f375cae673739210536b8da2f3674907336650291360eea8235758c3a353ad8eb351a71ab34f2412834b61b21346eef69342fa729340a2dc333c6600132f7a62632ebe7773281b02f3242a89b3209bee431f62cad31e4c1ee31cf51d531cd2cc231caa44b315793512efd20052efa42272ed6cecf2eaf12402e4d59812de250752dbc729b2d8692982d3e919c2d0125432c6412602c15bd4a2ba8a86a2b6edaf12b61d0852aa02e0c2a709c152a4383fa29c1469029a87ee22993b03c298a64c9294fefd2294880552946da2728c93b4a281f543527dc96a027b71d74279654aa2795f4ba27700177254a64ef24ebbc022406283b23d66c0123c8f7f1
  | 8, 3 => 0x490f85aa48729a87485d33564827f46a48262bfc47e83f48475dbbe84732c7a14719203d46710d20455186bb44474d2343ef3faf43ce3f7143cc671743baff44437784f04328eb014319324343007ac442a96605429c681a4273a13c41f729fd41ee016441ce8a6741a5e61040fbaa5140e84f8e404f1c0b404bf199403c12c63ff68f7c3f4c73e93f236fb03e95daab3e8e344a3dd5d1c13d79f0be3d5b38783d4653de3d421e443cd658e83caadeff3c82caf53c72e43a3c5548163c1a0eb13b833cf43b7a38d33b772aa23ae53f653ac240543ab903833a93fdb63a5d6d8d3a4ff2593a3de66b39b9f00639b588833958a0f338e13390386f3fd637db8c59
  | 8, 4 => 0x5faa0f485f0aed525f0070025efc72495e9179445e6fdd7c5dfdfb1f5d2578a05d2251fb5cd9d4965c84385a5c4f4d0e5b9300ff5b75e7395b642e405ad63cb15ab1743c5aa50f235a85d80d5a718fc25a07587a59edaa7459d44cdb592756c658d9d417586cdc5d582c6ced581bad7157fe302e57071c3856f6dacc56d70d6f56be7b5a56bc14ea5628883b54e7127f54c439e7547a381d52d9dbb35259d3f651e4efb55169f3c25146eedb50f2b44d4fb656414f8c4ec84f47666b4f402cf04ee79c974ea4dd984ddd2f934d654bd94d4d1ae64d1f0d0a4d0926484c197ce34b8bd0864b77e89b4b4f885c4a225d60498946894979bcf2491ea3b249179347
  | 8, 5 => 0x757c98e97506df3b74a06e04749a9120744b2fc67432ac4a742490e173f5bfea72e473be724d347971df6540709f29e0706ee542701cc08b6ffb47d66ff842d26fefbffa6fe334a96fdeeb236fc605806fbcfbd86efb5b9c6ecbe70b6d9071996d5aa46c6ce1db266ccba2d86c6fb5386c3fb0cc6c3b3fd86c21c35c6bdfc9916a08f33d69f7689d6992b6f7696c7d4d6905f1de687be4eb686b79bd676cf9c5670c27f966849277661c891c65b7cff065ac0cb8658d4dec657e3cb1653f8376650d018564fe0ced64bf7039649c97a1645167ba63e0daa3637cf86f632cf89862fdb38362e4a824619d587e611f4c9560e2837260800df6606bdc575ffebdc4
  | 8, 6 => 0x91d4f78c91bc48de91b43b41913f15cc90a7af9c9073265d904481bd8fd5b8278e6174548dbb17a38d4cfa1f8ca08ee28c1c3a878b411db18af104c38a4c21108a31c0758a1e349e896c9c9e896c615487eccaff879cb8be85618e7785096e75848e733984515c628418d0d1838f1173835820f5834f78638335bccb82af41db8245fc6c81c436db81a96b4a8166b8128065600a8059a252800163fe7fd0a08c7f4e6f717f3218677ddf8e827d7af2fe7d0011627cd1c3137c493b477c29ac4f7bf5a68f7b9511f57abae5c17aa961167a7d51517a73dcc57a72d5957979534178bbf1df789c2ad678684b4e77cf2def775fe21d76c6f0657656ba3b75835276
  | 8, 7 => 0xb428e0a8b3a73663b3873d9eb359fd8cb2f317fab2b08fa7b270e6dfb1c7f7b8b1b9b89cb1835a13af18598aada2c284ac905a35ac0707d9ac011ed9ab8343f3aa8f5ebaa8b166afa787170ba7451c10a707e295a6c36e48a637c91aa595d4a4a44f8f04a31aba40a2856c09a2801d8da11191f4a08a9f8fa0486adba02f27be9fe86e8d9f665d639ed6f20d9e937c8b9e7fde839e6b37349ddc40279d74f3089c2db8489b27299199901fe59983301d9980045f99601a5b99563c299953801d98cdf0cd976cea5a973ed5bb96bfd52d96598bf095f6170295a5e4029575775e94ba15be94354ce0941c9e32936e5d7d93676f2d92e0a5cc92271bc39222e770
  | 8, 8 => 0xdb9620ccdac79d07daaf06cdda67937ed9ce1a0cd7202886d6d9413cd58cc4afd5785759d33ae6d7d2ef6187d2ef3c3dd2e7ae7fd220727dd14d2c02d0a04b2ccee4c0d7ce88a557cdfdc547cd2c68a3ccc3229fccb1442eccaea0ebcbc2a3a1cb82b72ccaea6e3dcacc134fc93813c2c77f12c8c74fc98cc5d12534c5b466f5c51ebd74c401c7bcc3c94e1ec35f9b58c35c2706c2f82f95c2838668c2054b3fc1a17268c188a4c0c174ce48c1162fb5c007f3c7bffa6377be46a967be447e4cbe137c31bcfc50b1bca76cc7bc493651bc2f8825bbec2fc5bbe65413bb8c1028bb73ec4ebac7e909ba0fad65b91526ddb873dd03b77b7096b7687b7fb6d8d75b
  | 8, 9 => 0xff1600c5f8213c27f7e6f7f4f6ba45b7f6b1a46cf65a6128f0cb414af0c94cbfefced22eee43f5cfecdca221e9c11186e98d012ee7484ecae6c9add1e6b6c017e548998ee37423f2e1b418c1e079795be02ff8c6dfdc66f4dec9a6b6dc6d9039
  | 9, 0 => 0xbe137c31b2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2008000040100
  | 5, 0 => 0x802009410480800200802504120200080200000000000000000000401002021040600100400002008000000001000000000000000080841019010820300000002001004000000000000000002a9004040000000128209011010820300000000001004000000000800401004a08240400000004000000080040100
  | 5, 1 => 0x2000000040000000800401004a08240400000005282090100000000000802000010040080841018004010000000002000000040020080000000012021040600000004000000010108203000000000010040000200804204020300080200001004000020080000000020000000200000004000000000000001
  | 5, 2 => 0x2a900404001004000000000800000010000000200000000000000080000000
  | 6, 0 => 0x2000000080000000000401040008020600000000000000015480202000000040000000400000008000000100024204000000052820901000000010001420400000004000708100000002000000020003840800000008000a10200024204000000080000000800000010008020800000004000000080108103
  | 6, 1 => 0x384080000000800401000002420400100400002008000000000000000020000000000000002504120200080206002004080007081000000010001c2040000000400000010000a102000000000002840800000008000000100080200000000080000001000000000000000000000008004008100006102
  | 6, 2 => 0x80040081000000010000000000000004002008200000001001002040000000400000008000210200000000000000000003081000000010000000200000000002008000000002000000020000000800000012504120200080200000000040000001000000000000000000000000000000080000001
  | 6, 3 => 0x20010040c0003081000000010000000055200808000000100000001000042040010040000000010000000100000004000184080003081000000010000c204000000040007081000000010008020000000004000000080000001000000000042040c0000000800411020000000200000004000000000000001
  | 6, 4 => 0x10041000200820000e1020002420400008408000308100006102000802000000000400000010000000000100204000000040040081000000010000000000000000000000000000000000000040000000800400810000000100000002000000040000000000801020000000200000004000000100000000
  | 6, 5 => 0x82060010040000000008000000200000002000284080020080000000000000000400000004000000000000002000000000042040c000000100000002000000000000000928209010004010000080208000000040000000000801024a08240400008408000108100000001000000000000000800000000000e102
  | 6, 6 => 0x40000000800000000000000100000002002004080000000800000020008020800008408000708100000001000000000002840800050810000a1020000000000018408000000080000002000000020000000000000000000000200080206000384080020081800000010000000200038408002008000000001
  | 6, 7 => 0x2420400000004000000080000001000000040000000400200820000a102000802060000000400000010004010400000000001004100000001000000010000000400000008002008000000000000000040000000400400810000000200100204000484080001081000401040000000000000004000000080000000
  | 6, 8 => 0x400018409282090100000001000000010810080c000000080000001000000000000000400000000000000100000004000000080009081000000010000000000000000000108100040104000000000000000800000010000000100000002001004000003081000121020000c20400000004000000000012102
  | 6, 9 => 0x80206000184080020081800121020000c20400200408000508100080102000142040000000400000000000000200000002000000000001081000061020000000000000004000508100000002000000049410480800000008000000100000004000000080040081000801020000000400104408000000080000000
  | 6, 10 => 0x2000000080000000000041030000000000000000000000080000001000000040000000000090810000000200000000000284080003081000000010000000200000004000000100000001000000000000000400000010000000200080206000084080000000800401040000000000000008000000100000002
  | 6, 11 => 0x400000004000000080000001001002040000000000400811548020200000000000000040000001000000010001c204000384080009081000401000000420400000004000708100000002000142040001840800200818008010200000000001004000001081000000000000000094104808000108100108103
  | 6, 12 => 0x400000000000908100000001000000040000000000000008000a10200000002000000000000001000000020000c204000000000000000000801020000000000100400000000080040104000142040000000800090810000a10200000004000000080000000000121024a08240400000004000000100000001
  | 6, 13 => 0x2000000040000000800401040000000200000004004008100040103000000020000000400000008004010300000004000000040000000000000000000000000000008000000142040203000000050810080c000000100000001000082080000000400000000000a1020000000200000008000000080000001
  | 6, 14 => 0x100204000000080000000800000020010020400000000000308100000001000802080010041000000010000000000100204001004000000000000000024a0824040010040000000010000000200080208000000000000001000000020000c204000000040000001000000020001420400000004000000080000000
  | 6, 15 => 0x100204000000040000000800000010000000000000004000708100000000000000000000000400000000004010300000000001004000000000000000010000000400000004000000100000001001002040000000800200820000000200000004000000000000000000401030000000200048408000708100000002
  | 6, 16 => 0x4000000100000002000000040004840800000008000000200000000000000080007081000000000000000400038408000000100000001000000020000000400000000000000000000002000000040000000800401000008020600100410000708100000001000000020010040c000908100000002
  | 6, 17 => 0x200008408000308100000001000000020000000400000010000000100024204001004000000000000000010000000200000008000000080000000000000020000000400000000000000000080208000000040007081000401030000000400000008000908100000001000802080010040c000108100000000
  | 6, 18 => 0x20000000400050810000a10200004204000000080005081000021020000420400000000000000000000002000000000001041080841018000000100000004002004080000000000000000000c2040000840800000000000000200000000000000088084101800000010000000000000000000908100002102
  | 6, 19 => 0x40000000000000020000000200000000000108100006102000082080010040c00000008000000100080200000284080005081000000000000000000000008000000100040100000000000000000800400810000a10200000002000000080000000800000000010020400000000000000080000002
  | 6, 20 => 0x1004000009081000000020002420400000000000000000040100000000020000000000000008000a1022021040600000000000000080000002000000020010040c002008180040103000802060000000800200820000a1020000c204000000000000000800000000000000000000004002008200000000
  | 6, 21 => 0x20002840800208810000000200008206000000040000000000000010000c2045520080800400810000000200024204000000000000000800401040008020000000004000000080000002000000020010041000090810000210200000002000000080000000000000000000000400000008002088100000000
  | 6, 22 => 0x20000000400070810000e1020000000400038408002008200000001000802000000000800000008000000200000000000000040009081000000010008020800008408000000080000002000000000000000000000010004010400000000000000040000000800000010000000000000008000000100006102
  | 6, 23 => 0x400000008000000100040103000000040000000400208810000000000000002000384080000001000000000001c204941048080000001000021020000000400000008004008100000001000000000020040800400810000a10200100204000384080000000000000028408040600018408000000000012102
  | 6, 24 => 0x38408000000000000002000802080010040c000000100000001000000020003840800010810001210200000002000000040005081000000020010020400000008000000100000000000000040000000000000010000000000000002000000080000000000000010000000000000004000000000040104
  | 6, 25 => 0x200048408000000000080102000802080020040800000010000a102000000000000840800200800000000200000002000084080000001000000028408040600000008000508100000000000000020000000400000008000000000000002000484080000000800000020000000200000004002008180000001
  | 6, 26 => 0x10020400000004000000080000002000000020000000800200800000000000100204000000040000000001081030000000200000000000508100000001000000040000000400050810000000200014204001004000000000800000010001c20400000000000000000006102000000040000000000000000000e102
  | 6, 27 => 0x2000000000000000800401030000000200100410000000100000001000000000020040800000010000000100000002000000000000000a5041202000000000020040800400810004010300000000000000080000000800801020000000200038408002008000000001000000050801080d202010180040103
  | 6, 28 => 0x4000000040020081800401030000000400000000000000080002102000000000000000000000010000000200000000000000000000000000000010000000000000004000108100000000002102060000000400090810000000100000002000000000040081000000010000000000000000002008180040103
  | 6, 29 => 0x1002040000000400000000000000200080200000000040001081000000008408040600000008000000100000000000000040001840800000008000a1020000000200000004000708100006102000000000000000800208810000000200000002000000000000000000401030000000000000000000000125041202
  | 6, 30 => 0x2001004100005081000121020000000000100410000000000040103000822040000000800840818000000200000000000284080020082000000010001c20400000000002008180040100000000000002840800200820001210200000004000000040020881000000000000000400000000000108100000002
  | 6, 31 => 0xc20400000004002008000040103000000020002840800200818008010200000004000184080000000800000010010020400000000000000100000002000000020010040c002008000000001000042040004840800090810004010300100204000484080000000800000010000000000000004000308100000002
  | 6, 32 => 0x20010040c0020080000000020000000000018408002008180080102000000000000000000000008000000000080206000384080000001000000010000000000028408000000080000001000000000000000400010810000610200080208000000040000000800000010000000000000004004008100002102
  | 6, 33 => 0x200000000000000080000001000000040004840800000010000000200000004000000040000000000801020000000000000008002008180000000000802080010040000000000000e102000000040000000400200818000000200000000000000080084081800000000002420400000004000708100040103
  | 6, 34 => 0x80208000484080000000000000010000000000000005282090100000001
  | 7, 0 => 0x8000000000000004000000080000000000061020000000000000004004008100040104000000060000000c0003081000000020000000200010410000000100000002001002040000000800000000000000200000002000000040000000000000020000420400000000000000100000002
  | 7, 1 => 0x4000000000000002000411020000000400000008000000100000002000000060000000000000010000000100000002000000080000000000000020000000000008408000000000000002000242040000000000000010000000100000000000000080000000000000020000000400000008000108100040104
  | 7, 2 => 0x4204000000040000001000000020000000200038408000000080000001000142040001840800000010000000200000000000000000000001000000010000000200038408000000080000001000000000000000800030810000000200100204001004000000001000000000000000400000010000000100000000
  | 7, 3 => 0x1c20400000004000000080000001000000040004840800000000000000200024204000284080020082000000000001c204000000000000000000401000001420400000004000000100012102000000000000840800000008000a10200000004000000080000001000061020000c2040000000c002008200000001
  | 7, 4 => 0x8000000080000002000000040000000800000008000000200000004000000040009081000000020000000000000004000000100000002000000040000000800090810000a102000000000020040800030810000000200000004002004080000000000801020008020600000008000000080000002
  | 7, 5 => 0x40000000c0000001000000020000000800000008002008180000002000000000000000000000020000000200000002000000080000002000000000008020600000004000508100000001000000060000000400000010000a10200000004000000080000000800000010000000400000010000908100000001
  | 7, 6 => 0x20000c20400000004000000180000001000000080000000800000010000000100000004000000040000001800000020000000200000008000000200000000000000000000000800000008000000200000008000000080040081000000020000000400000008004008100040104
  | 7, 7 => 0x4000000000040081000000020000000400000000000000100000000000000020000000800000010000000200000004002004080000001000000020010020400000010000000000000001000000060000000000010810000000400014204000000080009081000000010000000200028408000000080000002
  | 7, 8 => 0x1002040000000800000000000000300000004000000040009081000061020000000200000000000000100000002000000040000001000070810000a102000000040000000800010810000e102000000000000840800000010000000000000004001004100020881000121020000000400000004000000100000002
  | 7, 9 => 0x4000000000040081000000000010020400000000000000080000001000000040000000000000008004010400004204000000040000001000000010000000400000000000000100000002000000080002840800400810000e10200000004000000040000001000000020000000800000004002008200012102
  | 7, 10 => 0x400000008000000000012102000000000000840800000008000000000000002000000040000001000000010000000600000008000000080000000000242040004840800000020000a102000802060000000800000000000000100014204000000040000001000000020002420400008408000708100000001
  | 7, 11 => 0x400200408000000080000001000000040000000c000000080000002000000040000000800208810000000100000004000000080000001000000030000000200000008000000180000002000822040000000800000010000610200000002000000040009081000000010000000000000004000000080000001
  | 7, 12 => 0x8002008180000001000142040000000800840818000000100000002000000080000000000021020000000400018408000308100000001002102060000000400000010000000200000000001004100000001000000010000c2040000000400000000000a1020000420400000008000000080000003
  | 7, 13 => 0x2000284080040081000000020000000400000004000308100000001000802060000000800000010000000000080200000000080007081000000010000000200000008000000100000003000000020000000800000010000000200000004000000080000001000000020000000200000000000000000002102
  | 7, 14 => 0x40000000400200818000a102000000040000000800030810000000100000000000284080000000800000020001420400000008000000100004104000000020000000000000008000e10200000004000000000007081000121020002420400048408000000200000002001002040000000800000010000e102
  | 7, 15 => 0x8000108100000001000000040000000800000010000a1020001c2040000000800000010000000100000002000384080000000800000010000000000000008000308100000001000000040001840800070810000000200000000000000080040081000000000000000400000008000000180000004
  | 7, 16 => 0x8020800000008004008100000002000000040001840800000010000000000000000000000080003081000000020000c204000000000000000800000020000000400000008000000100000001000000020000000000000000000000200082204000000080000001000000020000000200000004000000100012102
  | 7, 17 => 0x40020040800000010000a102000000040000000000000010004010300004204000000040040081000000020012020600000008000000000000002000000000000001000000018000e102000000060000000800000010000e102000000040010040c0000000000000000000c20400000008002008180000001
  | 7, 18 => 0x6000000080000001000061020000000400000004000000000002102000142040000000800000008000000200000002000000000000001000000000000000200000008000000100080102000042040000000800000000000000100000004000000000000001000000030000000200000004000708100006102
  | 7, 19 => 0x4000000080000001000401030001420400000000000000100012102000242040000000400000010000e1020000000400200408000000080040103000000040004840800090810000000100000000000000100000000000021020000000200000004000000080000001000000000010040d282090100000002
  | 7, 20 => 0x4000384080000001000000030008020800000000000708100000000000142040003840800000000000210200004204000000080000001000000000000000000000004000000000000002000000060002840800000010008010200100204000084080000000800000000000000400000004000000000000002
  | 7, 21 => 0x4000484080000000800000010000000400200408000708100000002000000040000000800000010000000100100204000000040000001000000010000420400000004000000100000000000000080000000400000000000a10200014204000000100000001000000010000000400048408000000100000002
  | 7, 22 => 0x2420400048408000908100000001000802080004840800000008000a102000142040000000800840818008010200100204000000080000001000061020000c2040000000400000010000e102000000040000000400000010000000000000002000284080000000000000010000000200000008000000100000000
  | 7, 23 => 0xc204000484080000001000000010001c20400000008000000100000002000242040000000000000008000000000000004000000040000000800000000000000400028408002008180000000000000020000000800000000000000100004204000000040000001000000020008020600000008000708100000002
  | 7, 24 => 0x42040000000400000010000a1020000000000008408000708100000001000000040003840800000008008010200024204000000000000001000000000010020400000008000000100080102001002040000000c000000180000002000000060000000800090810000e1020000000400018408000908100040104
  | 7, 25 => 0x80084081800801020000000200000004000000080000000000242040003840800000008008010200000004002004080003081000000020000420400000008000000000000002000000020000000800000000004010400024204000184080000000800121020000000400000000000000000000002
  | 7, 26 => 0x1002040000000400000010000000100000002000284080000000800000020000c2040000000800000008000000100000004000000040000000800000020000000400100400000000000000000000142040001840800000010000410300000002000000080020081800000020000000600028408002008180080102
  | 7, 27 => 0x6000084080000001000000010001c20400000008000000180000002000000040000000c00000018000000000000004000000080000001000000000000000200000004000000100000002000802080010041000000010000e10200080206000000080000001000000000000000400000000000000180040103
  | 7, 28 => 0x80206000084080000001000000040000000800000008000708100000002000000040000000800000008000000400000002000000040020881000000020000000000000008000000100000004000000040003840800000008000000200004204000000080000001000401040000000200048408000908100040103
  | 7, 29 => 0x42040000000400050810000000200000004000000080000001000061020000c2040020040800010810000000200000004000384080000002000000000001420400048408002008200002102001002040004840800000010001210200000002000000080000000800061020000000400000000000708100000001
  | 7, 30 => 0x20000000000090810000a1020010020400000008000908100006102000000040003840800070810000000200000000000000000000000800401040000000200200408000000100000001000000000003840800000008000000200000004000000080020082000000010000000200000000000000080000002
  | 7, 31 => 0x200018408000000100040104000000040000000000000000001210200000000000000080000002000000000000000400000000000000100000002000000020000000400050810004010400000000000000080000001000000010001c2040000000c00000010000a1020000000400000008000000200000000
  | 7, 32 => 0x400000008000000180000001000000040000000000400810000000000000000001044080003081000000010010020400000008000000000000001000822040000000400000010000e102000000020000000800000018000000100000004000000000020081800401030000000200018408002008180000001
  | 7, 33 => 0x1c2040000000c00000008000000200000002000000080000001000801020000c2040000000800000010000000100000004000084080000000000000000001c20400000000000708100000002000000000000001000000000000000200000004000000080000000000801020000000400000008000000100000002
  | 7, 34 => 0x6000000080000001800000030000c2040000000400000000000a1020002420400100400000000000000000000000080000000800000010004010400000004000000080000001000000020000000000000000000908100000002000802080000000c0000001000000020000000200000004000000100000002
  | 7, 35 => 0x242040010040c000208200000001000000020000000c0001081000801020000000400000000000000000006102000242040000000c0002081800000000000000000000000000000100000001000000040000000800000010000000200000000000000040000001800000020001c20400018408000000100000002
  | 7, 36 => 0x4000084080009081000000020000000200048408000000180000001001002040003840800000010000000000000008000000040000000000000000000000000000008000000000000004000000080000000800000010000210200000000000000040000000000401030000000200200408000000080002102
  | 7, 37 => 0xc20400000008000000100002102000000040000000800000008000000200000000000000100000001000121020001c204000000040000001000000020002420400000004000000100000002001002040000000400000010000a10200000002000284080003081000000020000c20400000008000000100040100
  | 7, 38 => 0x40010040c00000008000000200000002000084080000000800000020010020400048408000908100000002000000080000000400000008001210200000006000000000000002000000010000000000000000000708100006102000142040001040c0000001000000020000000400000008002008180000004
  | 7, 39 => 0x400000000004008100000002000000040000001000000008000610200000004000000100000001000000030000000200000000000000100000002000000040000001000000000000a102000000040000000800000000000000200000008000000040007081000121020000000200000008000000100040100
  | 7, 40 => 0x2000000080000001000000020000000200000008000000100080102000000040020040800200800000000300000004000000100009081000000010000000400000008000000100000002000000040000000000000008000a10200080200000484080005081000000020000000600000010000000100041102
  | 7, 41 => 0x48408000000100000002000000000003840800000010008010200080208000000080000001800000010001c204000000000000000000000000000000400000008000000100000000000000040000000c00000010001210200000000000000080000001000000020000000200000008000508100000002
  | 7, 42 => 0x4000000040000001000000020000000400000008000000100000001000000040000000400000000001210200000004000000080020081800021020000000000000004000000080040103001002040010040c00000008000000400000002000000080000001000000020008020600000008000000200012102
  | 7, 43 => 0x20000000400000010004010400000004000000080000001000000000001c2040002840800000010000000400000002000000080000001800021020000000600000008004008100040103000000040020040800200800000000000000000000000000040081000000020000000600000000000000100040100
  | 7, 44 => 0x2001004100007081000000020001420400000008000000100000002000000020000000400000010000000000000000000000040000000000000040000c2040010040c000308100000000000000020004840800200818000000100014204001004100000000000000030000000000000004000000080000001
  | 7, 45 => 0x2000000040000002000000030000000000000004000000100000001000000040000000400000010000000100000004002004080000000000000010000000600100400000000100000002000000040010040000000010000000100000002000000080000000800000010000000200000010000000000041102
  | 7, 46 => 0x100204000000080000001000000010000000400000000000208180040104000802080000000400400810000000100000000000000040000000000401040000000000104408000000080000002000000040000000400000008000000100100204000384080000000800000010000000800000008000000100000001
  | 7, 47 => 0x40000001000020820000000000000000000000040001081000801020008020800000000004008100000000000000000000000800000008000000000000004000000100000001000000030000000000000008000000080006102000000040000000c0020082000000020000000400000008000000080000002
  | 7, 48 => 0x420400000000000000000000000000082060000000400000008000000200000004000000080005081000000020000000000000008000000180000002000042040042040c000000100000002000000000010040c00200818000000400000002000384080000001000121020010020400000008002008200040103
  | 7, 49 => 0x2000084080000001000000020000000400000008000000100000002000000000000000c0000000000000030000000600000008000000200000000000000040000000000000008000000100014204000084080000000800000020000000000000004000708100000001000000020010040c000000000000002
  | 7, 50 => 0x1c2040004840800000010000a102000000040000000800000010000000200000004000000040000000800021020000c2040000000c0000000000411020000000400200408000508100000004000000040020040800000020000000100000004000084080007081000000010000000400000008000000080000001
  | 7, 51 => 0x400000000000108100000001000000040000000c000000100000002000000080002840800200820000210200080208000000000000001000000010000000200018408000000000040103000000060010040000000008000000000000004000000040000001000000010001420400000008000000100000002
  | 7, 52 => 0x8020600008408002008180000002000000020000000400000000000a102000000060000000800000018000000200014204000000040000002000000010000000800000008000000100080102000802060000000800840818000000100000002002004080001081000000010000000400008408000000100000000
  | 7, 53 => 0x200000008000000000000002000000000000000800000018000000200000000000000080005081000000010010020400038408000000080000004000000040000000c000000100000004000000000000000c00000000000000200000002000000100020080000801020000000000000000000000100040103
  | 7, 54 => 0x80000000800000010000000100000006000184080020081800000000001c204000000040000001000061020000000200000004002008200000002000000060004840800000010000000200000000000000080000000000000020000000400000008000000080040103000000000000000000000008000e102
  | 7, 55 => 0x4000000080020082000000000000000400000004000000100000003000000080000000c00000008000e102000000040000000400000008000000000000004000000040000000000000000001c2040000000400000010000000200000002002004080007081000401040000000400000004000000180006102
  | 7, 56 => 0x1004000000000800401040008020800000004000108100000000002102060000000400000000000000000000006000000040007081000000010000000200000008000508100000002002102060000000800000000000e102000000000000000000000000000e1020000000600000008002088100000003
  | 7, 57 => 0x20010041000840818000e102000000060010040c00000010000000200000000000000100020082000000020000000000000008000000100000001000000020000000c0020082000000020008020000028408000000080040103000000040000000c000000000012102
  | 8, 0 => 0x2000000080000001000000020000000400028408000308100000002000000020000000c000000100000002000000020000000c00000010000000100000008000000000000001000000020000000400000008000000180000002000000020000000400000018000e1020000000400000008000108100000002
  | 8, 1 => 0x4000000080000001000000020000000200000008000000100000001000142040000000400000010000000100000000000484080000001000000020001c204000000080000001800000020000000400000008000000080000002000822040000000c0000001000000030000000400000008000000100000002
  | 8, 2 => 0x80000001000801020000000800000008000000100000003000000040000001000000010000000200000004000000080000001800000010000000600000008000000100000002000000040000000800000000000000100000004000184080000002000000020000000400000000000000100000002
  | 8, 3 => 0x400000004000000100000001000000020000000800000020000000200000004000000080000002000061020000000200000008000000000000003000000040000000800000008000000200000008000000040000001000121020000000400000004000000200000002000000040000000c004008100000003
  | 8, 4 => 0x8000000080000001000000020000000400000000000000100000002000000080000001000000010000e1020000000400028408000000100000002000000040000000c0000000800000010000000200000008000000180000002000000040000000800090810000e1020000000400008408000000100000000
  | 8, 5 => 0x4000000080000001000000020000000400048408000000100000002000000040000000800000018000000100000002002004080000002000000020000000400000008000000100000002000000000000000800000000008010200000004000000100000000000000020000000400000008000000080000002
  | 8, 6 => 0x60000000000000010000000100000008000000080000001000000010000000400000000000000100000002000000000000000c00000010000000000000004000000040000001000000000000000400000010000108100000001000000060000000c0000001000000020000000000000008000000100000000
  | 8, 7 => 0x4000384080000002000000000000000800000010000000180000002000042040000000800000008000000100000004000000080000001000000020000000400000008000000100000004000000040000000800000000000000100000008000000080000001000000010000000400028408000000100000002
  | 8, 8 => 0x4000000100000001800000020000000400018408000000000000003000000040000000400050810000000200000000000000080003081000000010000000400000004000000100000003000000040001840800000008000000200004204000000080000001000000020000000400000008000000100000002
  | 8, 9 => 0x2000000080007081000000020000000000000008000000200000002000000040000000c00000010000000200000004000000040001081000000030000000000000000000000100000002000000040000000800000008000000200000000000000080000001000000010000000400000008000000080000002
  | 8, 10 => 0xc00000020000610200000006000000080000000800000000000c20400008408000000000000001000000040000000800000000000000200024204000000080000001000000020000000200000008000000080000002000000040004840800000018000a1020000000400000008000000100000003
  | 8, 11 => 0x20000000000000020000000200000004000000100000000800000020000000000000008000000100000002000000040000000800000018000e1020000000400000004000000100000002000000040000000000000018000000200000004000000000000000000000010001420400000004000000000000001
  | 8, 12 => 0x8000000000000002000000040000000800000010000e102000000060004840800000010000000200000002000484080000002000000000000000600000008000000100000001000000040000000400000000000000200000006000484080000001800000020000000000200408000000200000002
  | 8, 13 => 0x4000000080000001000000020000000400000010000000200000003000000040000000800000010000000300000004000000080007081000000040000000800000010000000100000000000000020000000800000000000000100000002000000080000001000000020010020400000008000000200000002
  | 8, 14 => 0x4000000040000000800000020000000800000004000000080000003000000040000001000000010000000200000004000000040000002000000040000000200000008000000200000000000000020000000000000010000000000000004000000080000001000000000000000400000008000000200000002
  | 8, 15 => 0xc0000001000000000000000400000008000000180000003000000080000000c00000010000000200000002000000080000001000000000000000600000000000000080000003000000040000000400000010000000100000006000000080000002000000020000000400000008000000100000001
  | 8, 16 => 0x400028408000000080000002000000040000000c00000010000000400014204000000080040081000000040000000400000004000108100000001000000040000000c000000180000003000000000000000000010810000000200000000000000000000001000000000000000600000000000000180000002
  | 8, 17 => 0x80000000800000010000000300000004000000040000001000000020000000200000008000000100000004000000080000000c004008100000001000000060000000c00000018000000200000000000000080000000800000020000000800000004000000100000004000000040000000c000000200000002
  | 8, 18 => 0x20000000c0000001800000000000c20400000000000000200000002000000020000001000000010000000100000000000000080000001800000030000000800000010000000000000001000000000000000c000000200080102
  | 9, 0 => 0x4000000080000001000000020000000400000008000000100000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_116 roots_116 5 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_116 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 151 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 144 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 151 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144))))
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
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1321 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1321 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976))))) (range_split (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056))) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312)))))))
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
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 1872 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1880 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448))))) (range_split (range_split (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560))) (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 (range_split z7_720 z7_736)) (range_split (range_split z7_752 z7_768) (range_split z7_784 z7_800))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 z7_928)))))) (range_split (range_split (range_split (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)))) (range_split (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264))) (range_split (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))))) (range_split (range_split (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 z7_1504))) (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 z7_1632)))) (range_split (range_split (range_split z7_1648 (range_split z7_1664 z7_1680)) (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744))) (range_split (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 z7_1808)) (range_split (range_split z7_1824 z7_1840) (range_split z7_1856 z7_1872)))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 669 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 669 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 45 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 45 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920324872156145600732069888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100661__k11_aux

theorem PEqualNP.Outside.V_meta_100661__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920324872156145600732069888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920324872156145600732069888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100661__k11_aux.upper, PEqualNP.Outside.V_meta_100661__k11_aux.lower⟩
