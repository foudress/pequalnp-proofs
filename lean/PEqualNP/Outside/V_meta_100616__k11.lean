import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100616__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000ff00000000000000fffffffffff00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffff0f0c0c08888000000000000fffffffff0f0c0c08888000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffff000000ff88000000000000ffffffffff000000ff88000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff0c0c0ff00000000000000fffffffffff0c0c0ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0c0c0ff88000000000000fffffffffff0c0c0ff88000000000000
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

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [20, 24, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 76, 76, 80, 80, 80]
def r2sG : List Nat := [84, 56, 88, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 84, 100, 88, 104, 92, 108, 84, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [83752337553504, 57296211697720, 83786963902548, 88082067241048, 48500051304504, 79337109607520]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff6e461b
  | 5, 0 => 0xf6561b01966cf63a965ff8fb883076ed6946ba645075020d2dd146e5
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8880888088808880888088808880888444400004444000044440000444400022000000220000002200000022000001010101010101010101010101010101088888888000000008888888800000004440000044400000444000004440000220022002200220022002200220022011111111111111110000000000000000
  | 0, 1 => 0x1111111110101010111111111010101000000000888888880000000088888888000444400004444000044440000444400000000000000022222222222222220110011001100110011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc36105614b05314a05936145364805367105365405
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
  | 0, 0 => 0x1fb3eff01e07c00003c336659003ff0001807c780f3dff8000
  | 0, 1 => 0x337ff9ffc00f8fe1f8000ffffc3f861
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb7eff55ea7d28553c736659957ff5355aa7d785f3dffd575
  | 0, 1 => 0x17bfffb6a800a8aa158000551543d061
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
  | 5, 0 => 0xe4e4511ddda2075ab29681240db77178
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (19, 51), (20, 84), (21, 85), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (80, 84), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115)]
def r1sG : List Nat := [6, 7, 19, 20, 21, 22, 23, 23, 32, 33, 34, 35, 35, 36, 37, 38, 39, 39, 48, 49, 49, 50, 50, 52, 53, 53, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [70, 71, 51, 84, 85, 86, 55, 87, 96, 97, 98, 51, 99, 100, 101, 102, 55, 103, 112, 51, 113, 51, 114, 116, 55, 117, 55, 118, 96, 97, 70, 98, 71, 99, 70, 84, 100, 71, 85, 101, 84, 112, 85, 113, 86, 114, 87, 115]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [58374062759987, 91427358066272, 58442783147571]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff00ff000ffc00fc00fc0f83e0fbf003cc639ce7cce3231b5ad6fffff0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaa92bfffff44ff480ffd08fc55fd4f83e0fbf027cd6b9ce7cce3273b5ad6fffffad6f7bb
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 51), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (64, 96), (65, 97), (66, 98), (67, 99), (72, 88), (72, 104), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115)]
def r1sG : List Nat := [19, 24, 24, 25, 25, 26, 26, 27, 27, 32, 33, 34, 35, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 48, 49, 49, 49, 50, 50, 50, 64, 65, 66, 67, 72, 72, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [51, 56, 88, 57, 89, 58, 90, 59, 91, 96, 97, 98, 51, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 112, 51, 57, 113, 51, 58, 114, 96, 97, 98, 99, 88, 104, 89, 105, 90, 106, 91, 107, 88, 112, 89, 113, 90, 114, 91, 115]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [82648514443360, 91376255000664, 91445412782131, 53993429751864, 82580061315160, 80440901448544, 81544707912544]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x535d4855
  | 5, 0 => 0xfb5c8ea6f15ec343eeb2e12b86d829fa7ddfb68f7ae0c8df77a67ebb6629a672
  | 6, 0 => 0xd717d1f4cd1a06918519e59a599af9dd569c0c2d41e4e9c037f61ac404401c8f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf080f080f080f080f080f080f080f08f0f00000f0f00000f0f00000f0f0000808080808080808080808080808080800f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0800000f0800000f0800000f080000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000f0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0ff0f0f0f0f0f0f0f0808080808080808f0a00000f0a00000f0a00000f0a0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0000000f0000000f0000000f00000000000000f0f0f0f000000000f0f0f0f
  | 0, 2 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x70cc12a8c256814660b00a3585405199250298254014663840a3314805
  | 6, 0, 0 => 0x70cc153d86153da0600cc12814664a9e063054f40186653c80619a215018660c1e06
  | 7, 0, 0 => 0x660a9e06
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
  | 0, 0 => 0xc0ff800ffc7fffc003fc001ffc0c0800c0c607fc03ffc03e0100000fffff8030000000001ff00ff000ff07fbffffc0000000
  | 0, 1 => 0xcccca1cccd66400003fffffff00fff00fff803ffffc0303181cc0001c0007ffc3c3383c39e100000000007fbffffc00001ff
  | 0, 2 => 0xccffa1cffd7fffffff83c39e1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd5ff86dffc7fffd543fd551ffc0c0824c0c606a803ed803e01aaaaffffffaaf55541b5551ff55ff049ff07fbffffe4aaaf54
  | 0, 1 => 0xcccca3cccd66400001b5550ab00aaf00aab803ffffedbabfd5dd5507d5547ffc3c3393c39e155550495507f9555400000154
  | 0, 2 => 0xddffa7dffd7fffffffdbebff5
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
  | 4, 0 => 0xfb8327d1
  | 5, 0 => 0xd7c05a158c43e7dc78b7af8e6ec591036a336ce13a117fb7
  | 6, 0 => 0xa8c1c4c760d528e8530637b92020335500801e3f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x40100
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 68, 70)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 78), (15, 79), (19, 51), (20, 84), (21, 85), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [6, 7, 14, 15, 19, 20, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 35, 36, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 52, 52, 53, 53, 53, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [70, 71, 78, 79, 51, 84, 85, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 51, 99, 100, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 51, 57, 113, 51, 58, 114, 60, 116, 55, 61, 117, 55, 62, 118, 96, 97, 70, 98, 71, 99, 70, 84, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [91591441663572, 76094460803680, 58408656132152, 58477277103667, 74999611482438, 82597308293208, 91444672743008, 83692524626260, 91393501978712, 51811487866931, 58408556716083, 91462592651315, 59503875285304, 76224048027732, 84890753392724, 84865151361094, 81561953710946, 58408658559032, 90487635134292, 91427494705248, 91488394829875, 38839913953376]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 7
  | 6 => 326
  | 7 => 1734
  | 8 => 809
  | 9 => 46
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd1083ea5a2699c9a7528b556553fbd714e5bc9dd3f16105d160852be
  | 6, 0 => 0x298b476b297fb6502972f8c4284c12b32839668027cf36492775bfa8274facbf270daca625a086ef259e45c2259638ff24d2b39224c741592490ac8524505442242868b724156890227dd52f21728c371f8dc9211f61f9b11e4c14621d1aaaa11ba1e3591b2976511ad9c38017f6bf5a17e367db177d525a174a0c9016cbddbb16c44f9914d380b114c3a5681489113212b62a7c1273cb66119c60b311748bb910ce5bea1063c294103602e41000a1840f8c32a00ecd183e0daae2440d5d17ce0d1b8a870d02f5cb0cfb0c270bf8020d0bf2f2e40becc5ab08e7c17508e67ca2083bae3407dc9dab060697f10549c76d04ff16db047c4d10043f70d2017a876f
  | 6, 1 => 0x5f3f26a75bde2b9a5bd298605b5bddee594311d457f368ff57e91b0f56e38e9555aa1a675447c6bf53cc7caa535a31a6521e7b2152109a1b51cabb7c513a3575505ff6075016a4144fe1595f4fba91d24f06a9364b46871c4a1e7905491731a948599ce0464a36c4463f49a445d1bcad45bf009d459642d4452f6f3a4418f5f243f0d358432ec2d6432de64f42d9cfd442455655411d703b404d9a8040464e063f45516a3f0a667b3d9e10403d3c634d3c58e0073c2a75c73b5c3f2c3b20557e3a0f9a863897c6ec384c91563701c3713617f75732ceefb3319eea1e3185589831677e733116190c303a79092ff6ce3d2fdecf212d7e6c352cebedb02bfff252
  | 6, 2 => 0x8eed41c28ea2c6d78dc988528d6460b98cf420e38cdb9e198bc8a18a8b5de8778ad0b00b8a0ff7cc897b4e7b87df8f4c86c8799585ffc60a85b2876985a3c81a8533118984cc56cd81a75b4c813fed217f54d1e87f501f127e59e26a7d8a4aed7bba24e27b65b5047a4d05da78635a2676cae02d76372dc8760306707549fcfb74e070bf7261553f725ca0327198337a718d3c91707c0f73701126487009635a6f1c74b16dbbdc706daf213c6d98f4416d0915d56ce1859d6caa28ce6ca86b316c33b0bf6c1f5c146af7fc7d6a0d61d968d7193f68c94fed68536013674df7806616ce25650d161864fb8abb64e35ee86434e2a1635d993c61d46ce95fe4141f
  | 6, 3 => 0xc2acedd9c1813e13c11ed75ac0f86d01c046406ec0442bcdbdf32779bb431585ba7b1594b96108cfb8245c61b820e00db780cb3fb667e2cfb6353f5bb59f7e6db437cdcfb432cc8cb3149fb2b283523ab1ab8f04b0acc47ab08f4230aedd112eadb1f6ffad9ee7dbad4d589eac71667aabd09d18ab5caeeea9644660a74b81dea69493d4a5caf22ea5c2a19ba5af0ee7a5657956a4b3c374a2c654b6a1bbe2e3a1a827b2a1905331a03f1924a02b8d43a00ebe809fc2e4e29dbea4229d1a52819ab1c06a9a79b65f99bcf31198bcb4959796fbc196ee2a7696566d4b948c006a93b02bc193a88e239298b3b991a0aabc9108873190ccb4f090635dc98f9fde3c
  | 6, 4 => 0xfb23decaf92003eef735710df6878ed9f5d78a13f5d03374f490ecd5f3d42023f3365544f2a7d4adf1b23549f12c04e8f0e56405f0b0f64af06f66d8ef49a4d6ee68141bed57642dec61e99eebb4ec55eb48dfc8ea3528abe97bcfe3e806fee3e8002bcee7b74c12e704dad0e67f3b0fe5a5c9a8e581c84ee4c531f4e44672fae23dfd51dfa743e8df93dde8df4548b4dd9c6cefdd3f2600dd14864edc2d213ad9a51ffdd73de6a2d5e8cc24d482d852d391c1cfd234100ecd8e6525cd6e6c48ccc93298cc78f1b9cc786237cc6d90d2cbbfea9dcb95e278cadd328aca82928aca177b52c9fd68e9c9b94259c8453d60c7d6d1d5c4dc3a0fc37d5164c365176b
  | 6, 5 => 0xfec336fcfec072e2fe6ae497fcf08f62fc6c2ca7fc607739
  | 7, 0 => 0x947328e0929abb7092077a608ff05a508e5d1c108cc3565089a90f10891d3ec087567170858b50d084fcf620846faa1083bae34081f7bf407c502a807b3f6a50703f3cf06e6a5af06da9beb06931115067e8d70067b72fa0648ba3e0609641005ea760e05b0d54a058c07d805856809056536f805494b4d0536ccb8053317930502542e04cf7e76048598db047e33be045ad592042cac6f03d63cb3037b898703652a72034829b802ff5ee202f1115b02d6b59702af43b6029260bc024a6857022e5fef02287e6b021f21580209e45301d9bbc601c7c30c01701e9d016f884b01574ffd01452fa9010131ed00bd337000b0dc93002c613800296a2e00086ca6
  | 7, 1 => 0x1295148f1250a6cc123adc0e1217d2181206bda91205f30a11ded80711bc74d311af082f119cb1061198e55d116c38d1116af14111585926111c0f171100ace410efa38f10d0e74110c2f5051093195510820ec210048b0e0f6354fd0f4c529b0f3775340f00e8f20eeb83030eda3acc0e68cf550e3a65150e18e35e0e150fb00e0908ff0dffa8a60dfe314d0df55ab60daf35440d65691d0d3044cc0d0f35060cefce3c0c5d4fda0c33e2950bfaef7e0bf9b96f0be626c50b9faaee0b531f520b37ca880aef37990a91bd830a8a9ccb0a899ff40a8682730a5779500a40b7300a3f68350a3bd57e0a35e04f0a15f3e709e8b8d709e815d9098a7878095f58b0
  | 7, 2 => 0x1c0c404f1be0860e1bd7173a1baa94c31b637a221b2ad2121b2429571ad7126d1a8af6b41a3cd7d11a39ebfb19fe0bd519d3a8dc198648501960133a191b9f8b19011df9188ddd571874ded0185335d2184dc4d118233b1f181c0ca31815c0da180bc52117f36915179f56e0176dceee175e0d3117496375173fb097173823b117319cfa16f4d72516c0768316658c1a166030cc163d2d17163044fe15ef054815e1007b15c96317158ea45c14e9bf2214a271321494f0d2145c3ca41443a933143cdd4213db80c413cca60e13b0aa6913aface31385109f137d159a13608136134094ce1335302c1333ac3613208772130fd46b12dfbd1b12cdc20112a578e8
  | 7, 3 => 0x274327e327240e7a27006b9226ce026126c7b76426c083d62619d54a261946f32608a2b82604191425b64e9e249ed59224974fb82449b05c2407db7324032b8823daaaca23bb60e323b65b902378220f22fa8dcb22e8322522d2918722c9928a22b6f4382283064e226c1c4421f97daf21aef5ac2192358f211924c52109cec120d9d26220d44a1520cc784520ae5540209fd9b1208cfc25207ba2a320312733200418631ff503dc1f83d1e61ef403fe1edc11f81e8d2ca81e81f2f81e52e8751e483a121e40051e1e22fe391e106b711df8bd821dc56f2a1d2513cb1cfbd5e31cfaceec1cf746f51ce15fc41cda30641caf01861ca7503e1c71e4881c1b4f21
  | 7, 4 => 0x2f3605002f2325162f1cdf502ee83a8a2ed757c82ec3067e2ec005ad2ea2529b2e5488252e3c25af2e25c9652e1b004c2de8c92b2de1a7bd2dcef4e22dce62892d926b132d25ca112d0d35552d054bb12ceadf432cc663a72cbc75032cb0a78b2c46766c2bfd326e2bdcf09b2bb254ba2b895bc02b87e9732b33cd122b0e75fe2abcd6762a23f4e02a1bc42929f8957f29e348752992d30e296c0c4f29624d3a295b6156293bf0c22906cc1029018c1128fb3b4428f9aa7628f20b2728f0bc2c28e7344628ccdb7c28c747de28b5ac20289969d0287bff56284d8d95284d88c3284616bb27e6dd3527a4732127919899279117b5278b7ca5275bfc03274a0dc3
  | 7, 5 => 0x399419c339886664395d73d2395d477e3944da0538b4604b38460891383dbfd53826bd73381509df37ffac0337f398a537eda76537ccf382371c88c836c2c61036bd191836a54b32369d1aea3652973f364a855436269e4a3615600935d31eca35c8ed5935bce913359441ce3582d56735687935354007b0352a871634ee810e3491ffb9347ab70e343c0d4d3413512933dc524a33a2557d33754981336bcf10334882123315346132d8423c32c06a0632b82aad328181fc327dfa05326a603731d1db6931a6a03d315b24cc3154b121314a160330f8a76830c1874830a4d5ff3096061d3083e3a13029bc5c2fde5ea72f81dc8a2f5f6fd42f54374e2f4f3ae7
  | 7, 6 => 0x430dda2242eea78f42cc11f342b07a5d428bfec1428814b9426d23c9425cbab84234e402421a610e41f4a30541ee1c4e41e6734e41d04df24198a8d84183e57e4168482f406732c940438986402e194f3fd7371e3f66c3a93f61959f3f5170263f4384b93f0028873ecf1afe3ec2225c3ea0d5ee3e43a00d3e0eeced3df1af803dc122773db7b0323da6c0433d8a41553d6d90453d2edc593cd24bcf3cc33cfd3cabcc2d3c94d2bd3c8b15413c766e513c24b81e3c08f4103bc6ce883bbfd1513bac22e33b997b553b8dcaae3b8ab2743b8014423b24764f3af7f12a3ae77a163ac2303f3a7021c33a6769953a12801f39fd135939c4b5a939c0a70439ab11f4
  | 7, 7 => 0x4c9e3ebe4c9b77ea4c940c4e4c83a5fa4c5cf5284c44d5cc4c0a31dc4c04f3214bf7bf074b4d97c54b4b224f4b1f58a54b1ddb444b0f9b704afd6da54afb74aa4af7ca634ad913654ab3b23d4a80849f4a4c441249f2ed7049dd75b749c2e74149b2314149a907d5497e448c48be5a614873e2ea485aadf0484b38dc48471d164841fa03483e998a4800f8fb47fa2491479ddf184767001747554273472d534d472c79c2471a17ac46a7880d45cf858c45c7f05645b5c21a45a8854c459003fa4581bb16455f45b645553f8845117b4044f1bd3d44c5664a449aec0f44902830445e0ad84434ab20441b814544121afd43f0d35843bd80ee43595ccb43442cca
  | 7, 8 => 0x5506e3675503964854d16d1a54c5c3a154adaf95549072755483a9f0547a4150541c01f053fe502253d12be153caa52a53b74a9a53387eaa530a146a5302960f52e892b352ab43455288d8175287a56c5235187251faa84251ea0e2251d4154e51bceae651a1b0b4518a81b5517d032a5175d9c35171bdfd5127f86d5127d968510e3f3a50da0ef250d6549e508fed59507963dd5044b8935025c54b4fdfb32d4fce385c4fc893494fa2223c4f594f494f475a144f0b84d34ec45ac74ebfaadc4eb01f0b4e3532564e04f6154dd37e114dd2f6ac4dab52544d9eef3e4d974eeb4d88abbf4d745a754d4ed7674d4045134cf7253d4cc975b84cb0d6d94ca95ac7
  | 7, 9 => 0x6090e5c3606f4e125ffa81675f8fe6f15f4173ee5f0410315ecd45525e5e39bd5e2af37d5e248cf35e21f32a5e087dba5e0501665dc8ebe65d98575b5d774cf85d637a325d46a2d75d448e255d378f395d04cb7e5cc5affb5c6f7e7f5c6f06355c631f915c5e68305c34b5515bb8ca865b8b3dc95b839fc65b2f385c5b2a95085b1afdf35ae63bb05abeb49d5a9addfb5a7aa1765a44c58d5a3f1ea55a1bef2859d3124059b96e775998ce0d597a67f4593c4cb85883f03057e3f66c57ba3e1f57b3b768577415c657105f8756cf2e8f56b5173b56a8cd6156996fef5670b7aa566de424566cb10c561afe27560077d455ae46e155a57dbc556ef3b355170b40
  | 7, 10 => 0x6931d89668fe19c468c8a28a68c831296875f8cb681dfcc56810f87c67f8662167dfa94067ba188f67a33ad967828600676ab943675ce0b8675cdf6967506bad67501ccf6747949567429e4466fc8cd366e391a566c92d0466b90421669befb866812b1b66545b96662a61c765f834e665cb6ba365a3f96a653b971b6539aec464df1eeb6489f5e1648545f6640ea7736403b65763d7187c637cb3906368653463670a9163598c066348162062fa3f2962f2ad8e62e40f5e62d77e31628ff35b6275014362551a03622ef63a621f44dd61c90b866176ff93615284dd6148733a61207369610e0eaf6105ed1760fa863460c2b5c860b4e28160a0e3a3609c33b8
  | 7, 11 => 0x725d131272395a887228baab71e9d2a171d4fb0671d1ec5d71bb68617199e6aa713c407e70e66c6970b1481870abd6ca708f8134708d871c708c04e0706079157041b6be703e3a6a703d20ac6fe18a426fc74e8e6fbc41e66f81f2e56f41c2ea6ed9ebf36ece9a516ea25b2e6e93a4626e3170506e295eb96e0aa3406e0351376dd475796dbcd8ca6cf638bd6cf2899a6cc13a4b6ca2f2a26c9e0db56c99e6ea6c97ebc66c8ffb9b6c7766d76c7422766c5f0b096c55282c6baec7116b99a8e66b828e3b6b7f01cc6b47c2456b34f9f16adf05166acca3e36ac05b686ab5e7476a5d6d8d6a05eb4569fc764669b666e969944ca7698a675c698375266938c578
  | 7, 12 => 0x7bf5e21c7bf4613e7be6350a7bb9b36b7b6994847b2246947b205a2c7b1a1ca07af61b537ab762d07a9d79747a8977857a68497c7a5ea1907a4fcabb7a2dbd727a0d4db779a82483798b3f5379700894796f777579241d717900302378e1780b78c7fc7178c5c47778c3b67878bfda4378b1654178a2fe21786ac26e78639acb785591a878183167780b4f00776d562d775abe1277353d2376f2570576edce1f76a18abe767f722f7635c75676163cae75b65fd3756f97c575313dfe74ffc07c74e94e5574d6c80574d11cd374a65cec74871450746eb0957431295d73ec8ea573dba2437387e253735aef7773528da172f0c8e172dac8d272cd55e772b15712
  | 7, 13 => 0x875bae16873df4368647bd1d8645f25586210daf861c2e0f860e2510860575f985d9911b8538d308852758b6851dffa684eeed6d84ed9e7284e4168c84b0128484a63bd984964c168494356b848f9194847892e4845a7d6584554d6183f8cc0c83af0ef9834dc40283134f6282f8a7a782f8317e82688dbc8266625e82649a20821ac3468211b84281aa4a1781a40185813e46788130b352812d36fe810d294c80b062338096d1e3806297bd8028538a7fcbd2357f708b5d7f570ff07ebd748f7eabd55e7e9994d17df65ff57dadb6747d86201f7d475ee27d4424c07d2177ed7d172f8c7d0d2faf7cf66cc87cea88a37cd6b4a87c9094a27c24a0287c096043
  | 7, 14 => 0x912ca47d9110daea90eb635490c20f4b90864efd9077995490243caa901b65d28ff34ee78fd751e68fd2c0078f978ba18f976fe08f7be49c8f338dec8ef38f198ee289038ec594d28e8f31768e7adc4b8e51afca8de891008dcebdaf8da333cb8d93fd858d5e7dd98d4c72af8d44168d8d32f1478d30e9e78d20592c8c7cc56f8c3df0498c3b2a6c8c36d43f8c0003358be6761c8b7186288b25766d8b00c48f8ac96ee18ab372f48a9f34e18a516a6b8a3541e58a344baf89e8d54489e5ab7189d827e989b4ce248972a0688952975f89517772894eb3d1893746ee89005f2788de689b88856b3a881bae09880cee86880948ff87ef607b87af6dbb878029b2
  | 7, 15 => 0x99e6ba9599d39a8b99be672699a96ef6999572f6996a544a995eda829927118b9921bf1c991a769d98dce2479886f9ef981f8bc4979656a2976f57a39758876c97537459974c7aef9741ea31973910e497332a1496ffd3bf96ec295d96d51fb796cecf1f96c9855e96c8486896c5f825967ac339966c1a7096673857965f42d896416d5295f6876295e0fb97958548aa957fab21957ad5039531e0ab94f65d6094e1a58794c26a9994b35c5a93cbe0d293c9d5c8938157f1937bc7e49309bfda9303171f92cbdb9a92c9a7e992b9fb5e929de29c926503fb92562fbc91eef7d391d10b019191ea2f9181ae30917a4b4e916844c69162ab0991519451912d0121
  | 7, 16 => 0xa443ff5ca3d3bf86a3b4049ba39e86e1a399d6f6a37e9414a3663a25a363e25da359989fa3120dc9a3115b7ca2d4b0bba25afe33a23591f7a2332987a209c314a1d49452a1c664f7a1c4a359a1bba7cca1b19ad6a14a2caba0e5b9d8a0df5038a05aed1e9fe3b1b99f7e5b969f73db939f7086619f25729f9ebae6bd9ea443139e88e1079e4b06549e2701e89e1e2fe69e18a1319e176ecb9dc3b92d9d80c7c49d39eba59d1992669c8f7fe39c89ed749c780b329c5450049bd756da9bcb33b99ba7c0bf9b9549589b7673659b680f909b4066ff9abc16a09a8d30b19a76712c9a61f4169a5745649a552cae9a3e72399a383f6a9a2705429a1ae87b9a06c139
  | 7, 17 => 0xac523555ac1fcc24ac1afb15ac1622fbac124d99abdc731babcaee65aba17a17ab739c09ab6b9f0dab443c5aab3d98d1ab064891aadd1ef4aabb13fbaa9420a4aa8805b3aa5056b2aa4ecee6aa1d5a1caa0b4670a9f31830a9e134e3a9e05fcaa9d234e8a9858e05a9713cbba966df96a959a536a954f54ba95088d8a93f929ca92d13a9a92903cba902be62a8c8c70fa8b65b9da8b2df49a816a15ca7dcc229a79333fca71a47eba6f4aca9a6d67604a69ef375a664adcfa6572f44a641fffca6317da9a620dd3fa60bcf3aa5ecd2b1a5bae45ca5ae07a4a54b9c4ea52e01a8a50c4a0fa4dddfcfa4d9f0aca4cecc16a4c9cd0ba49337c9a452affea450281b
  | 7, 18 => 0xb57b861fb56e394bb55bb435b54488cab530286ab50de9bfb50cda0bb50a61c8b4ccb289b4b13997b4a22ac5b4963ff4b45536b9b4098ec8b3dd09e5b354df4ab335e757b30c7f63b30ac071b2e488ceb2df2d80b2d23b4ab2a2f343b25f9167b219a7b7b1ea7882b1d7143db155f416b13fee63b12eba5eb125cd7db123c7cdb0d83faab0772396b061f5bdb0040d53aff5525caff3f7a7afddf874afb28417afab6cc1afaa1dc6afa095e0af9c5338af750a15af52cb6aaf24759cae34a141ade2d942adcb1738adc0bf04ad97e07ead8ac0eaad78068bad6ea043ad49e388ad121609acfe606dacadb6c1aca577b9ac9d4b7eac9565f9ac65e7a8ac5bd2c7
  | 7, 19 => 0xbedce13abeb67797be86551cbe5ac951be47eddbbe3316a8be006b84bdf32779bdd6c696bdc78934bd8f8998bd767ab2bd58cf16bd3034d4bd0af0f5bc42ac35bc21c0afbbfa41b6bbc864ccbba7e2a8bb3b416bbb34bab4bb3418a8bb08f23ebae4bf4cbad1e529bace1b3bbac6341ebabe8c3ababbfff4ba8f6825ba8a9739ba0ae387b9f1baf6b9b68751b9b0e6b0b99e9bd5b94cd0e8b9375b9fb908a40ab9000e94b8d73c9cb8cdb9bfb8c6f41fb8c5fb2db89a4bd5b8980e8cb88eb957b88b3d03b876b4d8b86da8c8b846c6edb7e080c4b7d46b43b7c8b347b780820cb72c1aa2b7071ed1b6f86a00b6d3c395b6d0dfbbb6b254fab63c00ebb609db63
  | 7, 20 => 0xc7383d11c731dc37c71ad989c6ea729bc6db6c58c6ba2a7fc66150c4c63c9663c5fce653c5baed76c58749a2c57107dbc56fb8e0c56630fac5469705c5464492c537b917c53154c8c52ebadcc5186684c4852277c48290e4c465a25dc45e17b7c4484cb1c4427a68c43be9b6c42598aac4198dc8c4104d41c3e0e389c350dc04c33ed08dc3246cf4c31497b5c2f96f19c2f55353c2db7a5ac2c60f4ac285137dc27ba007c244f79fc2279907c20441b4c1df61dcc1dcdf04c1daefc6c1d1db38c1af5cdcc187f59dc18604b2c16f202fc15d3254c1384c06c0e47d7ec0c99b53c0c41093c0b09d64c047c27ec041c7febfdddbd3bfd91259bf96f89dbf0c4115
  | 7, 21 => 0xd04e8caed000c238cfe00e55cf6442f3cf53038ecf38cdaacf03fb04cf007eb0cefcf6b9ced644e2ce860bb7ce80a2d6ce6cd0a9ce4da72fce2061b1ce0eb41bcdd8c93ecdb84aa7cda6858acd96c8f0cd8d7ed0cd846b84cd2dcdf1cd12cf75ccf1fc32cce34eafccb0237dcc88d239cc7f1d10cc493475cc34ea2ccbc5e90bcb82671bcb774feacb735301cb4a570dcb214f4fcb176c72cb03894ccad384d9cad1201bcac3a190ca67c5dfca413250ca078586ca0183f6c9f7080bc9eeb17ac9bb2ccdc9b9bb10c97b1a82c963e4c0c945605bc9173a43c8c84686c8c49cb4c8bc9a67c8af9a56c8a798c7c861f688c83d4718c813aa97c80af92dc8064942
  | 7, 22 => 0xdaa84752d9fe32a5d9ec8cf9d969bdaed951d9d2d8fdc39bd8efed87d8d973fcd8b3a6c1d82e9bebd82b1f97d7f2c462d7ef4a94d7d96f2fd74b9fccd725df11d71d3c72d6d19409d670a0d3d65b3f0fd64c5e49d61e9a62d6076318d6037abbd600bbaed600ba5dd5fe0f03d5e8cc24d5a9bdf7d56ceadad52c3a82d4ff49d5d4f3ebffd4da488ed48eb43cd44bf036d4420d59d42dbc0fd42cda16d40d082cd3e17c61d3dcf19fd3bf3db6d39c51fed3628d8ed33c15ccd32939bed29e6d04d28a48fcd275bea4d25b286bd202a09cd1f00881d1d3c1d7d1b12bfdd16d7dc2d144a0a0d140a754d0f9b3c2d0e8f49cd0a536ebd094f522d062ddf8d0563805
  | 7, 23 => 0xe36fac04e358905ce33c102be32084a6e31ab5a9e3006fe2e26e299fe2443485e23d0160e2279065e21090ece20e9720e1fd57a2e1e899f6e19b7a2ce17adff9e1776341e14ef3e7e13de105e10476d7e0f8803fe0efbecce0dd078ce0db54b5e0a2eb0ae08e32fbe062fcdbe0507ff8dffcea8ddf7e4a35df75648adf358e02df25a9e8deea97d0de92ec96de8e167bde8dc344de50faa1de096a95de02e232dde744e3ddbba01fdd7ee344dd749ccbdd5f9754dd5c091fdd4c2fc8dd455094dd008727dcc2863adcae06e2dc4734e7dc40dd8fdc33cd8bdc198727dbf23e19dbebb762dbdadf04dbc2816ddbbbd8b2db33a2eadb2135bedae8fa02daa8b7a4
  | 7, 24 => 0xec1a5c24ec0c0acfebc656c8ebb33cbeeba62559eb8a2c20eb881cc9eb7a9e3eeb477ce2eab89a10ea5ac554ea07a873e9f35729e9f30323e9d2a346e9c8c069e99e7b6be99c96b3e988f496e984d8d0e9739715e8eb90d0e8c1f5dbe8bdf12de8bd45f0e8a85c02e8a59ddce84f7ceae82947f4e81538b7e7f61a17e7e1bd1ee7d97a98e7c77049e7b8b762e7ab29c5e7911db5e776c717e74ea068e72258b3e6cadd8ae69d1a69e668c321e65905a8e64b1501e6422b07e603d098e5e99108e5d3c32de59bc692e528c86ce523c675e4e67999e4d821d4e4ae3a4ae49d734ee49b19a4e485ba91e44e0aebe3e5fccbe3e35d16e3e02e5be3c85480e3ac5001
  | 7, 25 => 0xf5a78820f4e3d6c4f4d3bca8f4c404daf4b1f035f4b04334f498790ff4959a9af48dc47df4763a64f44aa8f3f447d024f43bbc7df4264e6df4216b0bf3f424f1f3e65ab9f3c522d2f3a53ff6f3a0b23af38b7a51f33dafdbf3061b36f2f19ae5f2c91c52f273dbfef2536c16f23e4f98f2366f09f22a0267f21c923ff1ee5b8bf1e1c55ef14fc0fbf10f8f43f0b3f493f0a4b23ff0a15c78f0970b03f043c8f6efeb3a30ef57b508ef189e53ef04a3ddeeaa9cb3ee858cb8ee616020ee573222edc161b4edb5ee6dedb54efbedb1d2a7ed970bf3ed853575ed828e9eed78abd2ed5f8d4fed4a3ecaed003123ecb0f16cec833143ec48cf8fec26a709ec25c5f2
  | 7, 26 => 0xff5f177aff4b0babff3a73d5ff26c921ff237150fedb5971fe8323fafdf39789fd9c6aa0fd8d0b63fd5aec58fd1ec5d8fcf7da3dfcead502fcd36892fc84f220fc792c06fc6db308fc67ec09fc5978d2fbc6e395fb9fd784fb4c1dc1fb44f4a7fb0291e7fa73d564fa6d2ca9f9f6ba5df9dc8960f9b12052f9a96a0df9573119f946cffaf93cf710f928661ef90d2aacf906bdb1f8d869e2f8b68fc1f89ec72ff88e1954f874c9fbf86e9ce7f85763bff8534844f84907b6f8452433f8029c7af7b43823f7aedcd5f7ae3510f79fce03f78595cbf766e720f7481018f6be1b59f68ac326f6878ed9f62f1631f617cac1f5ef30d3f5d73308f5d07cd1f5a78aeb
  | 7, 27 => 0xffba6adbffb18372ffa1947eff8e5b83ff8e117aff797c13
  | 8, 0 => 0x18275124182316f117d0b1b8179e9253168f19c115c9f8f414e4c63814d876071499daaf13e03d4013d5d67113b9b29913b0aa6913a62290139e092c1398ef50136e7e0313172ba712afea601297dbf8127e084312621fea120d0f3e12034bf41134d98b10cf47f7100673930ff72b020f6354fd0c96cc030c5d09e50c3965cf0b0609310adca4e30ab35a530a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609362f25090539cd08cc356507a4118e076dbcc5072f7f9a0703f3cf06e1b52406a7e25c068504fc04e2615e03c5ab72039fa6b50335e21d030b9f2e030285c302c61e3b02794b780207384501dbcf0801701e9d01203cb50028e6e6001a2430
  | 8, 1 => 0x2be60a062b7606152b6a57012b61d0852b1fd4852ae1f8ba2adb030f2ad6a3842a92cbe42a23fcd82a134ad929cf964b29ad3a94299e18fb292cd5a028f9aa7628e43b1e28d33cda286ba29d27fb74ab26c7b7642629e4ba2603f20d25050bbd24b741472472386924582c842456a36323c3d3e623511c7e22643afd21fceae3211ed87820d7c66920d53b2f20d44a1520c162cc2073dbac1f6c42e51f5f298b1f598dcd1e52e8751dc4a91f1d6cc1251d29cf891cf51ab41ceb37d71ca7503e1c8ec7671bfa5e071bcad3701b37b0251b2c93f61a8e34071a8a871e1a69146e19d9378519cec22119adf713191da051190c087619056fde18d249fc18be3e00
  | 8, 2 => 0x3f22939f3ee651823ea9d6383e8e344a3e70b6583d6ce5633d4090303ceb48163bef7fd43b7246d03b6409d33b20111c3ae77a163acd677c3ac0c3fa3ab9038339fd1359394fb8b4392c4c5d38bf936638b5980338066d96379bce513799a41a37839df33758d8c136c21e233621d65035a63ddb352c5bc1351f28e73517af4534ee810e3415ef49340a2dc333fa8a6f3380ffa7335439d7333debc032b0d2f132624d2e326090e2321af59831e4c1ee316461b0313616a930f8a76830be633530bd70412fb4642a2ee480802ecb0af82e8161812e4ff8b42e33970b2de250752d964cd22d8fa4172d8ab2772d5db3a82d3767d92cfa0dc62c54b4db2c07c3d5
  | 8, 3 => 0x53af9a6d536d36bc52f4ce4052c743405259d3f6520cb61851e8ca4851b693ab51755fe35132e2df4fd860234fb656414f3dc68f4f2eb7bd4f23b3f54ef8d9b44beff0934bb054c54b7de2204ad6c4c94a80849f49f9435049e3d24e4982a83a48c49ed048812873485d335648262bfc47aa8650479eb2bf479b573f4750e8494747e7a84729fcca46a7880d462e36a1460f732745c7f056454ab35b451c491b44cc331244a1f9124464ac9d44542e9c443d19be44121afd43b590c34340ea8c431145a442b3a25d4273a13c423aaae84210a9cf41bedf38416b83fa41579f7d412b806d4129e34b411db98440c24e1740bb73743fa2db913f565a033f3c6838
  | 8, 4 => 0x659bd6d46589e6d065386bc564f452d76498198863c0dad36256236e623d59bb61da8d7c61c4ca0961aab76f619d587e6176ff93615cecf961437d3a610b409960de9ed75ffebdc45fe8db155f9c88fb5ed814615ec4e5225e76f40d5e46c38d5e2929975e10b92b5d5a6afc5d2be6265d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5e68305c1482955c13339a5c09abb45be9bf4c5bbbe13e5b5f44915b104e755b03cc9f5ad63cb15aaf22835a659f515a5db14f5a3189ca59e3bf545998ce0d58afec95583fe4dd583a9aa157d4acff5709eed656cab36256bc14ea5682191155802c59555817c955432b30551bf51d54faa4b654e22ead53fc49d0
  | 8, 5 => 0x77f911f8778082467761408c7718055977039448768099a47665f6b47656ba3b75ae762f75a3384474a65cec748abf9d7433b9e773f2d57473effae773d65445739aba4d737e3fee736600f472de8bd97265fc27724be98d712eded371246430709007b36ffb47d66fed42076f18262b6f08a1796efb5b9c6ece9a516e9f6f316def1a866ddf9bf86ddf391b6d7021b16d0443e06ccba2d86caaddd26ca5b7746c7230226c21c35c6c0355d96ba28d866b6945db6aef6af06ad2bbe86ab65cf36aad1ab569f4777369df908669a020e96990f250697b9b7e694327da6905f1de68cac9576810f87c67c3833566b03c9966a83bea66a00faf6633c4bb65a3f96a
  | 8, 6 => 0x8a59084f8a4c21108a31c0758a2c30a9896abc1d891d8b73887fc317878f7c00873abcfc873a781286b0ee8f869920c38679d8ee863e8dca862c0e788529b7e68494356b84554d618379858d8335bccb8319792382912c5381825f16814eb24380bf2f2980ab232d8096d1e380761e00805cdfa18028538a7fc58d287f4e6f717f4caa8d7e64327c7e439ce07e3282a17e29b6107dd906fd7dbe67387cc8d37b7cc55b347bf5a68f7be7163e7be224367be06ce07b71e4607b6994847b4f81ea7b0410d47adff66a7a915ed17a8977857a72d5957a4fcabb7a4f05177a4a86af7a32246e79fcbc3979eed83c79eac4a479925e6378bbf1df78684b4e781bbe88
  | 8, 7 => 0x9c5450049c35912b9b2729919a6434249a1ae87b99f3538199eba47299d191d899563c299953801d9917c93398ede31198a02c339856c76d98183d3a973ed5bb973e1753971b78fa971b0b0c96bfd52d969dce769631d63d96207c389579d74f95244d06946db52f9430861d93ef512a93808039936e5d7d9292db5692586433924c0e4492251e7692239134916cbbed913ca0a89117501e90f3b9b0904481bd9016997d90063eec8fd5b8278f9deae28f7e85b78f76f72b8ea617348e51afca8d3fc2168d217f1f8cf9d90f8cf5db518cbb457b8ca426748ca131358ca08ee28bfe1f158bf9ac1f8bf8ef468b46ae338b313f378aebb8cd8abc432d8a80765f
  | 8, 8 => 0xb1835a13b08cb4d5afe6373aaf3dcd76aec42586adeac070ade478c5adb40031acfa78fdac928002ac857047ac4113c9abb93d63aba938e9aba72f48ab8d39dcaaab0016aa8f5ebaaa83b7faaa3c91dea9c4022ca9a9ef92a9167427a90a9eb1a89c5e09a7451c10a7325707a69ea38aa6762c30a6132c8fa5efcd55a50c4a0fa4df4548a4dddfcfa4c18116a44f8f04a408e3d7a3d3bf86a3bc95ada3a5a005a34944c9a2dc573ea2b5914ca2856c09a230c1eda22ad984a1b7ccb9a12d1aaea1227608a0df5038a0580e3aa01ea3699fdffdca9f7083209e7fde839d9b0b2d9d74f3089d5b548d9d4346a79d1eedb49cf9dcd99cf57c319cacdeca9c702a6a
  | 8, 9 => 0xc749d4ecc6160ec4c5c05a0ac5abd254c520b378c50d2899c4d96a24c4c3a943c4852277c467ff31c3a8c66bc397ce49c2f82f95c2e1d632c25b793ec24a4dcbc249bed2c2054b3fc1d0a481c1c7c6d9c1905420c0b1d38bc0277fcec01f313fbf05185fbea0b357be91cc00be9151c1be47eddbbe3cff8dbcfc50b1bceb6dddbca76cc7bc99bf6dbc61b383baf6b536bad1e529ba7e2584b9a9397fb95728e1b91eec95b917cd8fb8a6039ab89cf869b7f3667ab777c4cfb7687b7fb6e81122b6cc9902b54ee1f2b4c678f3b4005fd8b3a73663b36f1e86b34acaf8b3294770b3030af2b2eae545b2716118b270e6dfb1ce4cccb1c7f7b8b1b9b89cb1902a73
  | 8, 10 => 0xde2301cddd2676c2dc730046dc400327dc2535d0db9cc1d4da67937eda3bba91d980a4dad953f517d92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d64c5e49d56a2110d553ab03d54d50f2d513ef94d4f91132d4f48d21d4e71ac7d4289873d4029aa7d35e22d2d3261dd9d303e22ad2e7ae7fd220727dd170931fd134612bd1300d07d0198869cf7e006acee4c0d7ceca382dce791111cdfdc547cd75390ecd3d5fe9cc5e2bf6cb9ed109cb61fcc4cb510693cb4a5d35cb10881bcb0bf4d2caada87dcaa8a944ca6f605dca247a61c9ebfcccc9dc7472c9a9074bc9819739c963e4c0c954b4f9c949d226c93813c2c8755623c8056c20c74fc98c
  | 8, 11 => 0xf2d80fa1f2d76f2bf2301733f22eb883f1585dc2f1551f9cf0fa02bdf0f93e04f0af7675f09d6ea6ef463ff4ee5db8d9ee573222ee48f08aee43f5cfee18f3a5ed529dd5ed143264ec49cb77ec02065cebd29a6debba85faeb9a0147eb6e52dfea5ac554e9f35729e9b0e5b2e955a311e92c52d1e92179cde81538b7e7b46f4be7a23e5ee6c9add1e6b6c017e65117a9e646e807e60659a2e5b3348ae57b7d34e548998ee5439b84e5427ecae4fa4eb6e4ee52bee3e7eb29e3db6be9e3006fe2e27ec387e231d891e1e9a166e19a597ce15a8946e06c94e1dffc3c88dff6d8e6dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536dec9a6b6
  | 8, 12 => 0xffa1947eff8781e4ff6babe3fea82cddfe27bbcafe1aa226fe02d276fdf39789fde618fefd95197efd6648a9fd3f6a72fcfd74c7fc566e63fc53be82fc1715cdfbdf11d5fbd7cab9fbb7c077fb6d6566fb2d709bfb28c0b0faea3f8cfa7fc083fa3b72c5f9eda84ff8213c27f80e543ff7e6f7f4f7705476f617cac1f5d284e5f5b7f4c5f5a78aebf52ca743f4ea3e47f4e5aef1f4a87c20f49d0e79f498f3c6f406f4ec
  | 9, 0 => 0xfb97cd91f7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c9544dabc56e85b2c439c78cc2f82f95b777c4cfb398956eb34acaf8aa83b7faa11191f4904481bd8cbb457b85e9baae7be7163e6aa6156163e0daa35c4f4d0e51755fe34d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272a92cbe41b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff880000ff880000ff880000ff880000ff00ff00ff00ff00ff00ff00ff00ff00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fff0f0f0fff0f0f0ff000000ff000000ccc8c8c8ccc8c8c8cc888888cc888888ffffffffffffffff0000000000000000
  | 0, 1 => 0xffccccccffccccccff888888ff888888fffff0f0f0f0f0f0ffff000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffff00000000000000000000ffff0000ffff0000aaaa0000aaaa0000cccccccccccccccc8888888888888888fffa0000fffa0000ffaa0000ffaa0000cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xffff0000ffff0000ffff000000000000cccccccccccccccccccccccc00000000ffffffff000000000000000000000000ff00ff00ff00ff00ff00aa00ff00aa000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccc88cc88cc88cc88fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 0, 3 => 0xffffffff00000000ffaaffaa00000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ff00ffffff00ffffff00ffffff00ffff8888cccc8888cccc8888cccc8888ccccffff0000ffff0000ffaa000000000000ffff0000f0f00000ffff0000f0f00000fffffffffffff0f00000000000000000
  | 0, 4 => 0xffffffff00000000ffffaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f000000000000f0f0f0f000000000f0f0f0fffcc0000ffcc0000ffcc0000ffcc0000ffff0000ffff0000ff880000ff880000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000000000ffffffff00000000ffffffff
  | 0, 5 => 0xfffffffff0f0f0f0fffffffff0f0f0f0ffff000000000000ffff000000000000ffffffffffff0000aaaaaaaaaaaa00000000ffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f0000000000000000033333333333333333333333333333333ffaaffaaffaaffaaffaaffaaffaaffaafffffffff0f0f0f0ffffffffa0a0a0a0
  | 0, 6 => 0xffffccccffffcccc888888888888888888888888cccccccc88888888cccccccc00ff00ff00ff00ff00ff00ff00ff00ffccccccccc0c0c0c0ccccccccc0c0c0c0ffaaffaa00000000ffaaffaa00000000ffffffffff00ff00ff00ff00ff00ff00ff00cc00ff00cc00ff00cc00ff00cc0088888888888888888888888888888888
  | 0, 7 => 0xfffffffff0f0f0f0ff00ff00f000f000ff00ff00ff00ff000000000000000000fffffffff0f0f0f0ffffffff00000000ffffffffffff0000ffff0000ffff0000ffaa0000ffaa0000ffaa0000ffaa000000ff000000ff000000ff000000ff0000ffff0000ffff0000ffaa0000ffaa0000ffffff00ffffff00aaaaaa00aaaaaa00
  | 0, 8 => 0xff00ff0000000000ff00ff00000000008888cccc8888cccc8888888888888888fffffffff0f0f0f0aaaaaaaaa0a0a0a0aaaaaaaa00000000aaaaaaaa00000000fffffffff0f0c0c0fffffffff0f0c0c0aaaa0000ffff0000aaaa0000ffff0000ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0ffffffffffffffff
  | 0, 9 => 0xfafafafaf0f0f0f0aaaaaaaa00000000ff00ff00ff00ff00aa00aa00aa00aa00ffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffffffff00000000ffaaff0000000000ffccccccffccccccffccccccffccccccffaaffaaff00ff00ffaaffaaff00ff00ffffffffff00ff00ffffffffff00ff00
  | 0, 10 => 0xf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaafff0fff0f0f0f0f0fff0fff0f0f0f0f0ffffffffcccccccccccccccccccccccc88888888cccccccc8888888888888888f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffff00ff00ffaaffaaff00ff00000f0f0f000f0f0f00ffffff00ffffffffffccccf0f0c0c0ccccccccc0c0c0c0
  | 0, 11 => 0xffffffffffffffffaaaa0000aaaa0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f08888888880808080ffffffffffffffffffffffff00000000ffffffffff000000ff000000ff000000ffffffffffffffffffaa0000ffaa0000ffff0000ffff00000000ffff0000fffffffffffff0f0f0f0fffafffaf0f0f0f0
  | 0, 12 => 0xffffffff00000000aaaaaaaa00000000ffffccccffffcccccccccccccccccccc0000ffff0000ffff0055ffff0055ffffff00ff00ff00ff00ff00ff0000000000ffff0000fff00000ffff0000fff00000ccccccccc8c8c8c88888888888888888fffffffff0f0f0f00000000000000000f5f5f5f5f0f0f0f05555555500000000
  | 0, 13 => 0xffaa0000ffff0000ffaa0000ffff0000ffaaaaaaff000000ffaaaaaaff000000ffffffffffffffffffaaffaa00000000ffff0000ffff0000ffff0000f0f00000ffff0000ffff0000ffaa0000ff000000fffafafafffafafaffaaaaaaffaaaaaaaaaa0000aaaa0000aaaa0000aaaa0000ffff0000ffff0000ffff0000aaaa0000
  | 0, 14 => 0xffffffffffff0000ffffffff00000000ffffffff00000000ff88ff8800000000cccccccccccccccc88888888ccccccccfff0fff0fff0f0f0ff00ff00ff000000cc88cccccc88cccccc88cccccc88cccc00000000ffffffffffffffff00000000fffffffff0f0f0f0aaaa0000a0a00000ffffffff00000000ff00ff0000000000
  | 0, 15 => 0xffffffff00000000ffffffff0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fffffffffff0fff0ff00ff00ff00ff00ffffffffccccccccffffffffccccccccff00f000ff00f000ff00f000ff00f000ffffffffffffcccc0000000000000000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffff00ff00ff88ff88ff00ff00
  | 1, 0 => 0xffff0000ffff00008888000088880000ffccffccccccccccaa88aa8888888888ffffffffffffffffffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaffccffccccccccccff88ff8888888888ffffffffcccccccc8888888888888888fff0f0f0fff0f0f0ff00f000ff00f000ff00ff00ff00ff00ff00ff00aa00aa00
  | 1, 1 => 0xffffffffffffffffff000000ff000000fff0f0f0fff0f0f00000000000000000ffff00000000ffffffff00000000ffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaa0f0f0f0faaaaaaaa0f0f0f0fcccccccccccccccccccc0000cccc0000ccccccccc0c0c0c08888888880808080ffff0000ffff0000aaaa000000000000
  | 1, 2 => 0xffffffffcccccccc0000000000000000ffff0000ffff0000ffaa0000aaaa0000fffffffffff0fff00000000000000000ffccccccffccccccaa888888aa888888fffff0f0f0f0f0f0aaaaa0a0a0a0a0a0fff00000fff00000fff00000fff00000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffffff00ff00ff00ff00
  | 1, 3 => 0xffffffff00000000ffaaaaaa00000000aaaaaaaaf0f0f0f0aaaaaaaaf0f0f0f0fffffffff0f0f0f0ffaaffaaf0a0f0a0fffafffaf0f0f0f0ffaaffaa000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffccccffffccccffffccccffffccccfffffffff0f0f0f0aaaaaaaa00000000ffffffffffffffff8888888888888888
  | 1, 4 => 0xff00aa00ff00aa00ff00aa00ff00aa00ff000000fff0f0f0ff000000fff0f0f0ff888888ff888888ff888888ff888888ffffffffffffffffaaaaaaaaa0a0a0a0cccccccccccccccc8888cccc8888ccccffffccccffffcccc0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaacc88cc88cccccccccc88cc88cccccccc
  | 1, 5 => 0xff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f05555555555555555f0f0f0f0f0f0f0f0f0f00000f0f0000000000000ffffffff00550055ffffffffff00ff00f000f000ff00ff00f000f000ff00ff00ff00ff0000ff00ff00ff00ff0f0f0f0f0f0f0f0f0000000000000000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
  | 1, 6 => 0xffffffff00000000ffaa000000000000ffccffccccccccccffccffccccccccccfffffffffff0f0f0000000000000000000ffffff00ffffff00ffffff00ffffff000000000f0f0f0f555555555f5f5f5ffffffffffff0f0f0ff000000ff000000ffffccccf0f0c0c0ffffccccf0f0c0c0ffffffffffff0000ffffffffffff0000
  | 1, 7 => 0xffff0000ffff5555ffff5555ffffafafafaf0f0f0f0faaaaaaaa00000000ff0000ffff0000ffff0000ffff0000ffff88ff8800000000ff88ff8800000000fffffffff0f0f0f0fafafafaf0f0f0f0ffffffffff00ff00aaaaaaaaaa00aa00ffffffff0000000000000000fffffffffffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 1, 8 => 0xfffffffff0f0f0f0ffff0000f0f00000555555555555555555555555555555550000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff00ff000000ff00ff00ff000000cccccccccccccccccc888888cc888888ff00ff00ff00ff00ff00ff00f000f000ffffffffffffffffaaaaaaaa00000000
  | 1, 9 => 0xaa00aa00aa00aa00aa00aa00aa00aaffff8888ffff88888888888888888888aaaaffffaaaaffffaaaaffffaaaaffffaaaaaaaaffffffffaaaaaaaaffffffff00000000000000000055005500550055ffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff00000000aaaaffff00000000ffffff00ffffff00ffaaff00ffaaff00
  | 1, 10 => 0xffffffffffffccccccccccccccccccccfffffffff0f0f0f0fffff0f0f0f0f0f0fffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555ffaaffaaaaaaaaaaffaaffaaaaaaaaaa000f0f0f000f0f0f000f0f0f000f0f0ff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 1, 11 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaafffafffafffafffaaaaaaaaaaaaaaaaafffafffaf0f0f0f0fffafffaf0f0f0f0aaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000ffffaaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 1, 12 => 0xaaaaaaaaaaaaaaaaffffffffffffffffffaaffaaffaaffaafff0fff0fff0fff0fff0fff0fff0fff0ccccccccffffccccccccccccffffccccccccccccccccccccccccccccffffffffffffaaaa00000000aaaaaaaa00000000ffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaaaaa0000aaaaaaaaaaaa0000
  | 1, 13 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0000000f0000000ddddddddccccccccddddddddcccccccc55555555000000005555555500000000ffaaff00ffaaff00ffaaff00ffaaff00fffffffffffffffff0f0f0f0f0f0f0f0ffffffaaffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffaa0000000000000000
  | 1, 14 => 0xffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000550055005500550055005500550055000000000f0f0f0fffffffffffffffff
  | 1, 15 => 0xff00ff00ff00ff00ff55ff55ff55ff5500000000fffffffffffffffffffffffffffffffffff0f0f0fffffffffff0f0f0aaffaaffaaffaaffaaaaaaaaaaaaaaaa55555555505050505555555550505050ffffffffaaaaaaaaffaaffaaaaaaaaaaf0f0f0f0f0f0f0f08080808080808080fffffafaf0f0f0f0fffffafaf0f0f0f0
  | 2, 0 => 0xfffffffffafafafaaaaaaaaaaaaaaaaa000000000f0f0f0f0000000000000000f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000ccccccccccccccccccccccccc0c0c0c0ffffffffffffffffffffffffaaaaaaaafffff0f0fff0f0f0fffff0f0fff0f0f0000000000000000055555555ffffffff
  | 2, 1 => 0xfffffffff0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffffccccccccccccccccaa00aa00aa00aa00aaaaaaaaaaaaaaaa55550000555500005555000055550000c0c0c0c0c0c0c0c0ccccccccccccccccffffaaaaffffaaaaffaaaaaaffaaaaaaffaaffaaffffffffffaaffaaffffffffccccccccc0c0c0c0cccccccc00000000
  | 2, 2 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0ddddccccddddccccddddccccddddccccaaaaaa00aaaaaa00aaaaaa00aaaaaa000f0f0f0f0f0f0f0f0f0f00000f0f000033333030333330303333303033333030ff88ff8888888888ff88ff888888888855550000000000005555000000000000
  | 2, 3 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00aa00aa00aa00aa00000000ffffffff0000ffffffffffffffffffffffaaffaaffaaffaaffaaffaaccccccccccccc0c0ccccccccccccc0c0000000000000000000ff00ff00ff00ffff00ff00ff00ff00ffaaffaaffaaffaa
  | 2, 4 => 0xfffffffffff0fff0fffffffffff0fff000550055005500555555555555555555ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaaffffaaaa000000000000000000333333003333330033333300333333fffff0f0fffff0f0fffff0f0fffff0f0fffcfffcf0f0f0f0fffcfffcf0f0f0f055555555550055005555555555005500
  | 2, 5 => 0xff00ff00ff00ffffff00ff00ff00ffffffffffff0f0f0f0fffffffff000000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555ffaaffffffaaffffffaaffffffaaffffff00ff00ff00f000ff00ff00ff00f000ccccccccccccccccccccffffccccffff
  | 2, 6 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa8888ffff8888ffff8888ffff8888ffff00550055ffffffff00550055ffffffff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff0000000000ffffffff00000000ffff0000
  | 2, 7 => 0xff88ff88ff88ff88888888888888888800000000ffffffff55555555ffffffff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffaaffaaff00ff00aaaaaaaa00000000ffccffccffccffccffccffccffccffcccccccfcfcccccfcfcccccfcfcccccfcf
  | 2, 8 => 0xf0f0f0f0f0f0f0f0a0a0a0a000000000aaaa0000aaaa0000aaaa0000000000000000000000ff00ff00ff00ff00ff00ffffff0000aaaa0000aaaa0000aaaa0000ffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa000000000000555555555555555555555555ffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 2, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000000ffff0000ffff0000ffff0000fffffffffffffffffffffffff0f0f0f0fffffcfcf0f0f0f0fffffcfcf0f0f0f0ccccffffccccccccccccffffccccccccffff0000ffff0000cccc0000cccc000000555555005555550055555500555555aaaaaaaaa0a0a0a0aaaaaaaa00000000
  | 2, 10 => 0xffffffaaffffffaaffffffaaffffffaafffffffff0f0f0f0ffffffffffffffffffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000aaaaafafaaaaafafaaaaafafaaaaafafcccccccc0000cccccccccccc0000ccccfffc0000fffc0000fffc0000fffc0000
  | 2, 11 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaa88888888ffffffff88888888ffffffffffffffffffaaffaaaaaaaaaaaaaaaaaaffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffffffff0000ffff0000ffff0000ffffffffffffffffffffffaaffaaff00ff00000000000f0f0f0f00000000ffffffff
  | 2, 12 => 0xafafafafafafafafaaaaaaaaaaaaaaaa0000ff000000ff000000ff000000ff00ccccccccccccccccddddddddddddddddcccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaa8888aaaa88888888888888888888ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 2, 13 => 0xff00aa00ff00aa00ff00aa00ff00aaffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55
  | 2, 14 => 0x3333333333333333333300003333000055555555555500005555555555550000ffffffffffffffffffaaaaaaffaaaaaaffffffffccccccccffccffcccccccccc00000000000000007777777777777777aaaaaaffaaaaaaffaaaaaaffaaaaaaff0000000000000000aaaa0000aaaa00000f0f0f0f0f0f0f0f0f000f000f000f00
  | 2, 15 => 0xffaaffaaffaaffaaf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffaaffffffaaffaaffaaffaaffaa0000333300003333333333333333333300770077007700770077007700770077aaaa0000ffffffffaaaa0000ffffffff00330033333333330033003333333333f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0
  | 3, 0 => 0xffffffff00000000f0f0f0f000000000005500ff005500ff005500ff005500ffffaa0000ffaa0000aaaa0000aaaa0000ffffaaaaffffaaaaffffaaaaffffaaaaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff000000003333000033330000333300003333ffffffffff00ff000000000000000000
  | 3, 1 => 0xff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0fffff0f0f0f0f0f00000000000000000f0f00000f0f0f0f0f0f00000f0f0f0f0ffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 3, 2 => 0xffff0000ffff0000ffffffffffffaaaaffff0000ffffaaaaffff0000ffffffff0000ffff0000ffff0000ffffffff00000000f0f0f0f00000000000000000aa888888aa888888aa888888aa888888ffaaff0000000000ffaaff0000000000ccccccccccccccccffffffffffffffffffffffffccccccccaaaaaaaa88888888
  | 3, 3 => 0xfffffff0f0f0f0f0fffffff0f0f0f0f0fffa0000fffa0000fffa0000fffa00000055ffff0055ffff0055ffff0055fffffff0fff000000000fff0fff000000000ff00ff00ff000000ff000000ff000000ccccccccccc0ccc0ccccccccccc0ccc0ffffffffffffffffaaaaffffaaaaffffcccccccccfcfcfcfcccccccccfcfcfcf
  | 3, 4 => 0xffffffff00000000fffff0f000000000ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaa005500000055000000550000005500000055005500ff00ff0055005500ff00ff00000000000000005555555500000000ffffccccffffccccffccccccffcccccc
  | 3, 5 => 0xf0f0fffff0f0f0f0f0f0fffff0f0f0f000000000333333330000000033333333ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffccccccccccccffffccccccccccccfffffffff0f0f0f0ccccccccc0c0c0c0ffffffffffffffff5555000055550000000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 3, 6 => 0xffffffffffffffffffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0ccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffff000000008888888800000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa
  | 3, 7 => 0xff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000f0f0f0f0f0f0f0f0a0a00000a0a00000ffffffffffffffff00aa00aa00aa00aaaaaaaaaaaaaaaaaaffaaffaaffaaffaafffff0f000000000fffff0f000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0
  | 3, 8 => 0xfff0fff0f0f0f0f0ff00ff0000000000ffffffff00000000ffffcccc0000000000550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ffaaff00ffaaff00aaaa0000aaaa0000aaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0
  | 3, 9 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbaaaaaaaaaa000000aaaaaaaaaa00000000aa000000aa000000aa000000aa0000ffffffffffffffffffffaaaaffffaaaaaa88aa8888888888aa88aa8888888888ff00ff00ff00ff00ff00ff00fffffffff0f0f0f0f0f0f0f000000000f0f0f0f033333333333333332222222222222222
  | 3, 10 => 0xaaaa0000aaaaaaaaaaaa0000aaaaaaaaffaaffaaffa0ffa0ffaaffaaffa0ffa0aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaa00000000aaaa000000000000aaaa000000000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaff00ff33ff00ff33ff00ff33ff00ff33
  | 3, 11 => 0x5555555555555555555555550000000000550055555555550055005555555555ffffffffffffffff0055005500550055ff55ff00ff55ff00ff55ff00ff55ff00ffffffffffffffffff88ff88ff88ff88f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a000000000000000005555000055550000fff0fff0fff0fff00000000000000000
  | 3, 12 => 0xff00ff00ff00ff00ff000000ff0000c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ffaa0000ff000000ffaa0000ff000000ff55ff55ff00ff00ff55ff55ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000aaaa0000
  | 3, 13 => 0xffffffff00000000aaaa00000000000033333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaa00ff00ff00ff000000ff00ff00ff0000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffaaaaaa00000000ffaaaaaa00000000ffccffccffccffccaa88aa88aa88aa880000ffff0000ffffffffffffffffffff
  | 3, 14 => 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0aaaaaaaa888888888888888888888888ffffffffffffccccffffffffffffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050fffffffffffffffffafafafafafafafafffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 3, 15 => 0xffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffffcfcfcfcfcfcfcfcfccccccccccccccccff000000ff000000ff000000000000000000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555ffff00ff00cc00ff00cc00ff00cc00ff00cc
  | 4, 0 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa00000000ffffffffffff0000ffffffffffffffff0000ffff0000ff000000ff00000033333333303030303333333330303030
  | 4, 1 => 0xffaaffaafaaafaaaffaaffaafaaafaaafffffffff0f0f0f0fff0fff0f0f0f0f0ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00ffff0000ff000000ff000000ff000000ffff000000000000aaaa000000000000aaaaaaaa00000000aaaa000000000000ffffffffffffffffffaaff00ffaaff00
  | 4, 2 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaaffaa000000000000ffaa000000000000ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00aaaa0000aaaa0000aaaaaaaaaaaaaaaaffaaffaacc88cc88ffaaffaacc88cc88ffffffffaaaaaaaa0000000000000000
  | 4, 3 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500fff0fff0f0f0f0f00000000000000000ffffffff00000000cccccccc00000000
  | 4, 4 => 0xccccccccffffffffccccccccffffffffffffffff888888888888888888888888f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ff000000ff000000ff00ff00ff00ff00ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffccffcc00000000ffccffcc00000000ffffeeeeffffeeeeaaaaaaaaaaaaaaaa
  | 4, 5 => 0xf000f000f000f000f000f000f000ff0f0fffff0f0fffff0f0fffff0f0ffff00000000555555550000000055555555ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafafafafafafafafafa00ff00ff0000000000ff00ff00000000
  | 4, 6 => 0xff00ff00ff00ff0000000000000000ffffff00ffff0000ffffff00ffff0000fffafffafffafffafffafffafffafffa00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaaffffffffffffffffffffffffff000000ffffffffff000000
  | 4, 7 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccffffffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000ffff0000ff000000ffff0000ff000000
  | 4, 8 => 0xffffffffff00ff00ffffffff0000000000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000fffffffffafafafafffffffffafafafaffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333
  | 4, 9 => 0x5555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000ffeeffeeffeeffeeffeeffeeffeeffeefffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000
  | 4, 10 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000
  | 4, 11 => 0xfffff0f0fffff0f00000000000000000ffffffffffffffffeeeeeeeeeeeeeeeefffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000fffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00
  | 4, 12 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c1003c005038060200d0314040080802c005010030080a00140402402020005010070180500140400c02004005
  | 6, 0, 0 => 0x28010030180a00180009c030181202800600013010030180a09980000c1f018250200060000400c0602824001800010230180503400600004088060480800180000c060840a0800060000307c06048080018000101e074120280060000400c1c0481b0018000101a0181202000600004064060200d06180005c06048160341560000400c140480a00180004c0400c06048116
  | 6, 0, 1 => 0x40e406020210018000101d048080e00060000400c0f0181200180001003018120dc00600013010060480a0b180000c120d8350800060002f010030740a00180001019074340340060001d0480802c2000180000c330c8120200060000400c31014300018000bc040181b0b00060002e018120202d001800010060282c0002b60000400c020342a001800010030a402020006
  | 6, 0, 2 => 0x4050120200b00180001003128490480060004800c470480a00180001006048460b00060001701808034150ad80001003074081140060000400c020204400180010c0400c060c0006000030480a0d4200018000101d048081080060000400c1d0483600180000c410480803400600040010030180a001800010030fc080343e60003d0f0060200d0018000103b048080e8006
  | 6, 0, 3 => 0x400c1d0143000180001039048080d4006000040ec1c0480800180000c5211c120200060001300c0604836081800010030200d1440060000400c061400d00180004c0400c020200d6000040180813c2c00180001039018120a80060000405c060480a00180001039048081380060004d018080344c0ad80000c4b01812020006000040e4060480a00180000c060d8200002b6
  | 6, 0, 4 => 0x400c060205d0018001700316c120200d60000416806048081318000100604808034596000031601f0180800180004c0400c060205760001f0e406048080018000bc040740802c0060001300c060480a08180000c1f074120200060000400c560180a0018000f4030185503400600003018121502000180000c06028200002b600027018120200b0018000100301853028006
  | 6, 0, 5 => 0x4074120200b0018000103b0181219800600004018120206500180001003190120280060000418c060d00d00180000c060481b0800060000400c061880018580001003018081800060001301039018120218000101d0480817c4c60000400c0f0741200180001003040060280060002f0100302835001800010030185e028006000040e406020000ad8000101c0480a0b0006
  | 6, 0, 6 => 0x31b406048080558000106c01808034616000041ac06048080018000f4030180819c0060000400c6a008080018000101d0481b0b00060000400c081143500180000c1f018080840060005c0f0320480803580001006048110b00060000400c061142a00180001003008081a4006000030180813c2000180001003048360d40060000400c061140a0018001a0060480819c006
  | 6, 0, 7 => 0x400c740200d0018000101c048730b00060000307c120203500180004c0400c060483660007200c060480803580000c1f018120a80060000307c120204e00180000c1f018120280060000400c020203000180001003014300d40060000400c060207100180000c491c012020006000130bc0400c060298001bc0604808080006000040180a0982c001800010031286e048006
  | 6, 0, 8 => 0x400c7b0480a001800010020200d0b00060000400c06048301e980004c0400c060143060000400c101e4080018000bc0400c061880060000400c780480800180000c060d8260800060000400c100740a0018001dc03018080346160000301812044200018000100307421028006000031d8060480800180000c06048750800060002f010030181b00180004c0400c06020456
  | 6, 0, 9 => 0x400c830181200180001003018122080060000400c810200d00180004c0307c060480860002800c060206700180000c06028260800060000400c800480a001800018120200d1fc0060002e018080340c0ad800010390187e0200060000307c06020000ad800170030181202815600006048360b020001800010031f4340340060000400c4a0080d0018001f03d00c060c0006
  | 6, 0, 10 => 0x41bc06048080018000101d0200b08400600003134060480a00180010013010030180a60004d018122280d1318000100301845224006000040e406020260018000f403018080340c60000407412020880018000101d0480821c0060000400c120283a001800010030181221800600004214060480a131800018120282c080006000040481b0d42c0018000100300808210006
  | 6, 0, 11 => 0x4248062440d00180001003240120443e60000400c8f0200d23980004c0400c1d0480a60000400c1c0480a001800234060480803400600013010060481b0b180000c060d82023000600003008080342000180005c060480819c0060000400c1d028000ad8000100606c2c0002b60000400c060208b001800010100740802c0060002f01003018110018000103c01812028006
  | 6, 0, 12 => 0x400c060289b0018000109a01c060480060000400c0602099001800010030c8120280060000400c060489825d8000bc040180a0b000600004258060480800180000c06028202300060000400c060d00d2558000101d0480b0a8006000040741202c0a00180001003018122500060000400c060209300180001003018341140060000405c060200d185800010030840a0d4006
  | 6, 0, 13 => 0xbc0400c060c000289c0000c1f0c8120200060000400ca10080800180000c06048a008000600013010030182102980001006020450b0006000390181202020001800010030740813c0060000327c0604808001800134060480802c00600003018082782000180001006048360b00060000307c061f80800180001003274060200060000400c9c01808001800010030741206c006
  | 6, 0, 14 => 0x400c0a0d4000ad8000101c0481b0b00060000429c120200b00180000ca60200d0800060000400c790180500180000c1f018080980060000400c102940800180001006014300b00060000400c1c048730018000100319008034616000130101d0480802d8000bc03018360800060000400c06020a418580001006048a30b0006000040740802c000ad80000c640480819c006
  | 6, 0, 15 => 0x400c06020ae00180001039018120440060004d018ad0200d13180001003074120440060000400c060280018580000c06048082b00060000400c020200d001800010032ac080349560000400c1d048940018000100304808034aa60000400c06028002a580004c0400c1202835600003018a80d82000180007c06048080b0006000040ec06014080018000bc030180a080006
  | 6, 1, 0 => 0x400c06020b3001800010030740a0980060000400c0813c3500180001039240120203e60000400cb20200d001800010b100c060c0006000040181b0982c00180000c9f0741202000600004018121cc2c00180004c0400c060282b6000b0038060200d0018002c02e018120280060000400c1206c35001800010032bc120280060002f010390180800180000c0602045080006
  | 6, 1, 1 => 0x13010030180813d80001068018120280060002f010030183600180000c0604808034b9600013010030181206d8000101d048661a4006000042e0030180a00180000cb701812020006000040e40609408001800010032d849048006000040e4060480800180000c800480819c0060000400c060200d2d58000101d0480a0b000600003018050c020001800010030480a2d0006
  | 6, 1, 2 => 0x400c0604898289800010120200b2d0006000040740802c2600180001003048110d40060003d010030180a001800010060840a0b00060000407412020bf00180007412020420800060000400c06020be00180000c1d04836080006000042f4120200d001800120032f0120200060000400ca60200d00180001003018bb028006000042bc120200b00180000c47048082e8006
  | 6, 1, 3 => 0x400c02020c600180001003018052600060000400c0a0983500180001003018081140060000431406048080358000bc0307c0602000600017018c40200d05580000c1f018120440060000400cc30480a0018000104a0741202c0060000400c900480a0f9800010030741230800600003074120282000180001003304080346160000400c06020c01858000181206c2c080006
  | 6, 1, 4 => 0x40e41d0480800180000c1f240120203e6000043201d0480800180001012028350b00060000400c1d0200d2d5800010c7018080344c6
  | 7, 0, 0 => 0x2f01003074081a40070003d010060200d0b00070000400c06048083380070000307408034260800070000400c120580d0d40070000400c06020cd0002b70000400c32048080340070000301808330202300070000400c060480832c0070002f010030180832800700003018470480819c0070005c05c06048080341570000001003018050c00060002f01003128060340070000400c79048080d40070000400c0604808324007
  | 7, 0, 1 => 0x2f01019074080340070000400c06020d40980070000426803018300980070000400cd3018120a80070000400cc30200d0980070000407012020440b00070000400c060200d3480070001301003018083440d70000400c060200d26c0070001301006048081a42c70000304808034b40800070000400cb6018123180070000400c900200d0983e70000400c12020d00d40070000400c080d4cf0002b70001301003158060200d7
  | 7, 0, 2 => 0x400c0604855034007000d900c0604808034007000030cc06048080800070000301812020d80800070000400c06048d70340070001301003048080d4cf70000400c1001808110007000130bc0400c06020d07000d600c4d01808034007000130100301812020cd70000400c062ec082100070000400c06048083540070002f01003020440d40070000400c060481b0b00070000400c06178081100070bc0400c060200d0000c8
  | 7, 0, 3 => 0x4070080342c0002b70000400c06048083740070000400cdc0a40602000700004214060480836c4c70100305c06048080c00080002f01003018082100070000400c060480836800700004240120200d0b03e70004001003018081a4007000042141d048080344c7000031281d0480d080007000040781d048080c00070000000c1f018120200060002f01003018080341870001d048080342c0800070001301003018c40200d7
  | 7, 0, 4 => 0x400c06048e30340070000400c0604808388007000b00b806048083800070000401812020d40b0007000130bc0400c060342a70000400c06048083840070000301812020e00800070000426806048300b00070000401808210210b0007000130bc0400c29018087000040180d0a8260b00070000430c120200d0b00070000301812020df080007000040a406020260b00070000400c90018120440070002f0100301808378007
  | 7, 0, 5 => 0x3018120205f0800070000400ce6018120a80070000400c1d0200d0008e70000400ce6048081380070004004c0400c06020e770001301003018080c0267000130101c048080342c700004268031e4060480070000400ce6018120280070000400c060203009000700003048081a4350800070000400c10074083180070000400ce5018340340070000400c640480811000700003018123900d0800070003d0100301808210007
  | 7, 0, 6 => 0x307412020840800070000400c063a8080346170005c00c06310080341570007c00c06048300800070000400c06020cc0980070000400c06048083a40070000400c06048660340070001301003040060200d700004018080c02c0002b7000030a41f018120200070000400c060d00d0900070000400c0604808210e87000130bc0400c0803435700013010030185e0200d7000130100301808034217000040200d098350b0007
  | 7, 0, 7 => 0x40ec06048080004c70000400c062100a09800700004018123341b0b00070000400c7b048083180070002f01003074080c00070000400c79018080002b70000400ce6048080d40070000400c90048082103e70000400c1d3b8080340070000400c1023c08034007000042683b018120200070000400c06048ed3b00070002f010030188a0340070002f010033ac060200070000400c062ec0819c0070000400c640200d0002b7
  | 7, 0, 8 => 0x400c060482a3c400700003134060480836c00700004018ad0200d0b00070000400c0604808328007000f001003018080340070000301812020ef0800070005c00c06048083181570000400c062102a0980070000400cc304808210007000031341d04808034007000b001003018120280070001301006048080c02c70004800c47048081a4007000b02e02e018080340070004004c0400c1d0200d7000b800c060200d080007
  | 7, 0, 9 => 0x40f01d04808034007000043d4120200d0b00070000400c4911c120200070000301812020cf0800070000301808318260800070000401812020cc0b00070000405c06048081a400700013010031e4060480870000400c060200d3d000700004018250200d0b00070000401812020f30b00070001301003190120200d70000400c64048083c80070002f01003074340340070002f010030180819c0070000400c1d04891034007
  | 7, 0, 10 => 0x40781d0200d098007000032840604808080007000130100301812020d070000421406048080340c70004001003018080c0007000043e003018080340070000400c12020353c4007000043dc06048080344c700004018122100a0b00070000400cf6048080340070001301003018120580d7000040641d0480803400700006048083342c0800070005c00c06178080341570000400c08210260d40070000400c1d04808300007
  | 7, 0, 11 => 0x3048080c035080007000fd01003074080340070000400c310200d0980070000400c12020fc0d40070002f01003018083ec007000130bc0400c060204470002f010032bc080340070000401808110260b00070000400c06048080341870000400cfa018120200070000400cd3018080002b7000033981f01812020007000130100307412020e770000400c06020983e40070000400c06020da09000700004018122102a0b0007
  | 7, 0, 12 => 0x440403018080340070000400c0604808400007000130100334c0604808700003018081a4200002b70005c00c64048080341570000400cff018120200070000400ca5074120200070000400ca1074080980070000404808210350b00070000400c062b4082100070000400c1d048082600070000400c07018120200070000421406048083184c700013010030a406048087000fe17003018120200d700006048083182c080007
  | 7, 0, 13 => 0x3d00c060200d0800070001301003048080343570000400c56018081a40070005c00c06048160341570000400c060200d0010670000400c12020f20d40070000441403018080340070000400c12020c60e80070010400c06048080340070002f0100301903034007000b013406048080340070000400c0609408210007001020100301812028007000b00bc2e018080340070000400c100740d0a80070002f00c060200d080007
  | 7, 0, 14 => 0x13010060200d0982c70000400ce6018080002b70002f010030200d2d000700013010030181242c0d70000400c3b018080980070004800c47048080c000700004018080342c0900070000400d0a01812020007000042841d048080b00070002f00c06020cc08000700000010060481b0b00060001300c06048081a4207000034240604808080007000040c4120200d0b00070003d01003019080340070002f010030180841c007
  | 7, 0, 15 => 0x3240120200d0803e70004004c0400c06020c670000400c1d048340340070000400c1d0480802c0070000400c060480819c0070000400c1d048084300070000307408034202300070000400cb6018121100070000405c06048080c00070005c00c060480d0a81570005c00c29018120201570000400c7b0480d0a80070000400c6d018120200070000400c14048082100070000001003074120280060000400c4907412020007
  | 7, 1, 0 => 0x30180d0a826080007000030cc06048080001570000330c120200d080007000040ec06048080b0007000030a406020260800070002f0101d0200d0b00070000400c6e018120200070bc0400c060200d000a280000400c1d048083b0007000040781d048082100070001301003398060480870002f010030cc060200070001301003018120280070000313406048083180070000400cc7018080340070002f0100301808360007
  | 7, 1, 1 => 0x400c31048082100070000400c060480d4480070000400d11018120200070000400c06020f10002b70005c00c120200d0d41570000400c06048084400070000400c0643c080340070000301808034a80800070000400c060490e034a270000301812020d40800070002f010031281d034007000b00b8c3048080340070001301003018120210d70000400c060200d0006170009a00c0604830080007000030180821021080007
  | 7, 1, 2 => 0x301808330a80800070002801003018082100070002700c06048082100070001301003018082102670002f01003020690d4007000030200d098350800070000400c06178081a40070000400c1d0200d3480070000401812021140b00070000400c06020840900070000400c29074120a80070000407012020690b00070000400c060200d44c007000040f006048083180070000400cb60180d0002b70002f0100301808380007
  | 7, 1, 3 => 0x4214060480d0a84c70000400c100740811000700013010032d8060480d70000421429018120204c700004018082102c0002b700040010060200d0b00070002f010030180817c007000060480d0a82c08000700029018120202c0800070000400c06199160340070000400c06049154300070000400c1c0480833400700003018080c0200002b7000130100301812020f170000400c06048083ec0070000400c10018081a4007
  | 7, 1, 4 => 0x1300c06048080c02070002f01003074082100070000400d1b0c8120200070002f010030191a0340070002f1f00400c060c0007000b00b806048080340070000400c120200d4643e70000400c56018080c000700004018050200d0b00070001301003460060480870000400c1d0480845c0070000400c1d048550340070000424806048081a40070000400c1d020c60002b7000040f006178080340070000400caf2b408034007
  | 7, 1, 5 => 0x400c06020cc23000700003018250200d0800070002f01003018083bc0070000400c060150e0340070000400c060200d1843e70004800c470200d0980070000400c060480841c0070000400c64048081a4007000130100307412020c6700004214120200d0d44c70000400c1c048083180070001301006048082102c70000400c120342a0e8007000120200d0d42c08000700003018ad0200d0800070000400c29048080e8007
  | 7, 1, 6 => 0x3018122100a0800070005c00c06048081101570000400d2101808034007000130100301812020f270000400c06048084800070000400c060480847c0070000400c06048084780070002f01063018080340070000401812020e70b00070000400c06048082200070000400c12020354740070000400cc3048083800070000400c060480821c0070000400c7b0480811000700003018120200d4700070000301812020cc080007
  | 7, 1, 7 => 0x12500c060480819c0070000301808110260800070004811c120200d0b00070004004c0400c290180870002f01003284060200070000400c06048082112470000400c060480d48c0070000400c1d0486603400700013010030401d0200d70002f01006020cd0b00070000448819018080340070000400c7d0200d00061700040010030180821000700003018122102a0800070002f010030180833c0070000405c060200d098007
  | 7, 1, 8 => 0x304808210350800070002f0106c018080340070000401812020db0b00070000407012020300b00070002f010034a4080340070002f010030a4060d00070000400c060492803400700004074120200d0b00070012701003018340340070000301808318202300070000400c060480849800700003134060480d0a80070000400c33018120200070000313429018120200070000400c06014082100070004004c0400c060342a7
  | 7, 1, 9 => 0x40f029018120200070012e01003018080340070000400c10018080c00070004004c0400c080343570001e074120200d0800070000400c060200d4b40070002f01006020c60b00070002f01003020300d40070000400c120200d4b00070000400c06178080c00070000400c1d048083280070000400c06048084ac0070007c01003018122600070000001003018210280060000400d2a018120200070005c00c060200d0542b7
  | 7, 1, 10 => 0x32841d0480808000700003018120200d4c0007000030c4120200d0800070004004c0400c0642c0d70000421406048081104c70000400d2f048080340070005c00c06048083c81570002f010030d00d0d400700006048081102c0800070000400c122440d0d40070000400c060200b0840070000400c06048e40340070000400c320480831800700013010031ec120200d7000040f0060480d0a800700003134120200d0d4007
  | 7, 1, 11 => 0x401812021340b00070000400c06048084cc0070003d00c060200d000157000130bc0400c060206970001300c060200d0982070004800c47048082100070000400c321780803400700004018081a4260b00070000400c060200d4c8007000034c4120200d0800070000400c12020c00d4007000040f0120200d0d40070000400c1d0342a0002b70005c01003018120280070000400c29074080002b7000030180803420090007
  | 7, 1, 12 => 0x13010030a41d0480870000400c1c0480d0a800700137018120200d4d80070000400c290701202000700004214060200d1302b70000400c06020cd098007000040e4060480821000700013010030480839c357000060200d0b0200002b70000400c06048553180070004001003018084d40070000400c1d04808210007000000101d0480802c0060000400c06008080340070000400c12020440e80070000400c64048080c0007
  | 7, 1, 13 => 0x400d39018050340070000418c06048080340070000400c06178550340070002f01003240080343e70000400c12020980d4007000030ec0604808080007000040e490018120200070002f00c1d0200d0800070000400c060493803400700004158060200d0b00070000400c06048083bc0070001301003074120342a7000042e003018080340070004800c33018120200070000405c06048082100070000400c080983533c007
  | 7, 1, 14 => 0x301812021140800070002f01006020d00b00070000313406048081100070000401812020cd0b00070004004c0400c060204470002f01003018083500070013c018120200d4ec007000b00101d048081a40070000400c1d0200d000a970002f0109a00c060c00070002f0100330c080340070000400c06048084e80070000400c080343a0002b7000041a0060480803400700004018083440d0b000700013018120200d0b0207
  | 7, 1, 15 => 0x400ceb074120200070000400c060480b0280070000400c060486631800700004018c40200d0b00070001301003048080343a70000407008034260b00070000400c0614c082100070000400d4301812020007000040f006048085080070000400c060480850400700004048080d4cf0b00070000400c06048085000070000400c290187e0200070000400c06048084fc0070000400c06048084f800700004018120200d4f4007
  | 7, 2, 0 => 0x40f006048081100070000400c062ec08034007000041b006048080340070000400c06020c051c0070000405c06048085180070000400c060480b0a80070000400cb6018121a40070000400c120200d5140070000301808210200002b70004000c060200d080007000042c403018080340070000400c0604808510007000030180d0a8202300070012500c33018120200070000400c1d0488a034007000030a40602020230007
  | 7, 2, 1 => 0x400c060494b0340070000400c290c812020007000030200d0d4202300070002f1dc030180803400700004074120214a0340070000400c56018082100070000400c06048085240070003d010030180852000700003134060200d0002b70000400c4a018123180070000400c1d0480819c0070002f010060342a0b000700003018050200d0800070002f01029018080b000700000010030480a0d40060000400c49048080d4007
  | 7, 2, 2 => 0x401808034210b00070000400c060200d53c007000130bc0400c060203070000400c1d020440002b700004018080c0260b00070000453806048080340070014d01003018080346170000400c1d0200d0006170000400c120d00d0d40070000453003018080340070000400c120200b0d40070000400c120210c0d40070000400c06020d12100070001300c06048082102070000400c6e074120200070000400c320480d0a8007
  | 7, 2, 3 => 0x4018125440d0b00070000400c79018080980070000400d09018120200070001301003018122440d70000400c06178083280070000454006048080340070000426803018122600070000301812020e708000700004040060200d0b00070000400c640200d0980070000400c06020c00002b7000040f0060200d0002b70001300c4d018120200d70002f01008034350b0007000040185e0200d0b00070000400c12020ec0d4007
  | 7, 2, 4 => 0x130103c018120200d70002f01003018840280070000400caf0480836c0070000400c06048085500070000454c06048080340070000400c10074081a40070000400c290482a0d40070001301003074120204470000400c290181215400700013010030180839c2b70000400ce60187e0200070000400c1c048081100070000400c06310082100070002f01003018083300070000400c0604808548007000130bc0400c060d00d7
  | 7, 2, 5 => 0x400c1c0200d0002b70000400c12021170d4007000041e406048080b00070000400c121540d0d40070000400c06048080b40070000400c2e018120280070000301812020db0800070000400c08318350002b7000b00b81d0480803400700004190120200d0b000700003074120200d0800070000400c06020980002b70000400c1d0200d2300070002f01003018840a80070000400c0604808554007000130100301812020c07
  | 7, 2, 6 => 0x1301003018120209870000400c10018082100070000401812020d00b00070000400cd3018080980070015601003018080340070000400c7b048081a40070000400c7b0489103400700004018120580d0b00070002f01003020840d40070000400c06048083500070000400c06178082100070000400c0e018080340070001301003074080342b70002f00c06020c608000700017018120200d0800070000407012020840b0007
  | 7, 2, 7 => 0x400cbc018120200070002f010031f4080340070002f01006020440b00070000400c060200d5600070000455c3b018120200070001301003070120200d70000400c2901812198007000040783b018120200070005c00c06048081a41570002f0101e074080340070000400c90094080343e70000400c06020c6000a970001301003048083183570000307412020cc0800070000301808110202300070000400cb6018120c0007
  | 7, 2, 8 => 0x4018120200d56800700127010032ac080340070000400c06048300009770002f010032841d0200070000400c3204808110007000040a406048080b00070000400ca70200d0002b70000400d59018120200070000400c1d0480d48c00700003018081a4260800070004800c47048083600070002f010030c4080340070005c0f006048080341570000400c06020cc2a000700000010030180a0002b60000400c49018080002b7
  | 7, 2, 9 => 0x400c06020ec0002b70000004c0400c060480a60001301003124060480870000400c06048cd06c0070000400c0604808574007000035700604808034007000030195b0200d0800070000400c06048ca0a80070000400c060200b0002b70000400c060210c0002b70000400c5a018120200070000400c121980d0d40070000434c06048080b00070000400c64048082100070000400c33074120200070000400c1d04808360007
  | 7, 2, 10 => 0x1301003018120200b70000400c12020ca0d40070001301003018120210c700003018083440d0800070000400c320200d0002b700006048081a42c0800070000400ce6018080980070001300c060200d0808c70000400c10074080c00070000400c1d048083800070000400c06020c60006170008513406048080344c700003158060200d0800070000404808034350b0007000130100329c120200d70000400c0602084114007
  | 7, 2, 11 => 0x301812020cd080007000130bc04018080342c70000400cf504808034007000130100301812020ec70000400c290182a0002b70002f010030ec060200070000400c06048083300070000400d6101812020007000135800400c060200d700004018120215f0b00070000400c06020670840070001301003018120d00d700003018120215e0800070000400c06048551100070000421406048081a44c7000042682301812034007
  | 7, 2, 12 => 0x400c06048de0a8007000045a406048080340070000400d680480803400700003018c40200d0800070000400c12020690e800700013010030c8120200d70000400caf048083180070000400c0602167000a9700004070120200d5980070000400c1d0480817c00700003048080d4cf0800070000400c060496521000700003018125900d0800070002f00c06020d0080007000130100358c060200d70000400c0604866588007
  | 7, 2, 13 => 0x400c065b0080340070002f00c29018080800070000400c06020263c400700003018120200d5ac15700003018120216a0800070000400c0d0a8350002b70000400c7b048080c00070000400c90018120280070000400c02074080340070007c01003074120c00070000400c061540d0002b70000439806048080b000700013010030a4060482a70000400c29020350002b70002f010030180845000700004268030c4120c0007
  | 7, 2, 14 => 0x400c2901808000a9700013010030a4120203570000400c060200d5c00070001301003018083182b70000400c120200d5bc0070000400c06048661100070000400c1d048083bc0070000400c06048085b8007000033dc06048080341570000400c12020840d4007000042e003074080340070000400c06048085b40070000400cb60180d098007000b00b806048083180070002f00c060342a0800070005c00c06048080c0157
  | 7, 2, 15 => 0x400c1d020c60980070000313406048081a4007000130bc0400c060208470002f00c08034350800070000401808210260b00070004004c0400c06020697000030185e0200d0800070000301808034210800070000400c06048085c800700003018080c0260800070001c048080342c0800070001301003018120211770000400c060342a000a9700013010030181202171700013010030480d0a83570001301003018121540d7
  | 7, 3, 0 => 0x400d75018120200070000400c061980d0002b70003c13406048080340070000400c060200d0900070000400d74018120340070000400c0803435000a970000400c06020d0000617000042d8060480d0b00070005c00c32048080341570000400c06048085cc0070000407412020cd0b00070000400c12020c62d00070000400c4a018121100070000400c7d0480803400700003040060200d0800070000401812020f10b0007
  | 7, 3, 1 => 0x400c7b0480845c0070000407412020c60b00070000400c4a0180d0002b70000400c122280d0d40070000400ceb048080d40070000421406048080c04c70000400c060480d5dc0070000307c060480821000700006048080c02c0800070000400c06048670a8007000040f006048081a40070000400c060480a0004c70002700c06048080340070000400c06048670280070002f010030180839c0070000400c06048085d8007
  | 7, 3, 2 => 0x400c1d020690002b70000307c900181202000700003018120217a080007000031e406048080800070005c00c06048550341570000400c06020ca0002b70000400c1d0480852400700000010030180813c0060000400c060480d5e4007000480bc0311c080340070000400c065e0082100070001301003018121980d70000400c060342a0006170000400c4a0741231800700003190120200d0800070000400c2901808000617
  | 7, 3, 3 => 0x301812020d00800070001301003128060480d70002f0101701808034007000044a81c048080b00070001301006048080342c70000401812020f20b000700003018120580d0800070000400c06048085ec0070002f010030180836c0070000400c12020300e80070000426803018050c00070000400c3b018120200070000301812330360800070000400c12020670d40070002f0100307408034007000040b8060480802c007
  | 7, 3, 4 => 0x2f00c06020440800070000400d7f018120200070001301003074120206970000400c065f8080340070000400c1c048081a40070000400caf0480d0a80070000400c08110350002b700017018120200d0001570000400cb601812210007000130100301812020ca7000040401d0200d0b00070000400d7d018120200070003d01003074080340070000400c08034350006170000400c5b048080340070000400c060480d5f0007
  | 7, 3, 5 => 0x13010030a4060202b70000313406048080c00070004004c0400c060203070000334c06048080800070000400c06020de0002b70000400c0602044000a970001301003048081103570000400c0604830604007000b00b8060480d0a8007000400100301808034007000b00b82901812020007000030a406048080800070000400c29018082300070000435803018080340070000400c90048080358070005c00c060200d098157
  | 7, 3, 6 => 0x3018123302a0800070000400c2907408098007000130100301812020847000b00b8120200d0d40070005c018120200d0b01570002f01003018081140070000304808034350800070000400c08034352300070000400c06048086140070010200c060480819c007000041ec120200d0b0007000042e0030180831800700004610060480802c00700013010030180d0a82b70004d018120200d0004c70018301182018120200d7
  | 7, 3, 7 => 0x60200d0982c0800070002f010030180803495700013010030200d0d42b70003c0b806048080340070000400c10074082100070005c00c0604808328157000040f006048080c00070000400c06048360800070000400c120342a2d00070000400c1d04808350007000130100301812020de700003018081a4202300070000426803074120c00070000400c1d020840840070000400c1d0342a0980070000400c0604808618007
  | 7, 3, 8 => 0x130110500c060200d70000400c33018120a80070000400c060480862c0070000400c06020440006170000400c06628080340070000400c32048081a40070000400ceb018080002b70002f01003018120280070018900c330181202000700003048083303508000700004268060494a0340070000400c06620080340070002f00c0661c0803400700004214060200d0984c7000130bc03018080342070002f01006020690b0007
  | 7, 3, 9 => 0x400c7b048082100070000400c06020670002b70000400c060480a0b00070000400c060200d0018d7000040f032048080340070000400c08034260e80070000339806048080800070000421406048660344c7000040781d048084500070002f010030203533c00700004074120342a0b0007000040a41d048080b0007000030198c0200d080007000130100301808034a970002f01003018083340070000400c1d020300002b7
  | 7, 3, 10 => 0x400c06048551a40070000400c06048086400070000463c120200d0b00070000400c1d2b4080340070000405c06048080340070000400caf048081100070001301003074120203070005c00c06048082101570000400c33048080d40070000400c1c048080c00070000400c12020d80d4007000040e406048080340070001301003018122280d70000400c0614c0835000700013010033ac060480870002f0100301808638007
  | 7, 3, 11 => 0x4048080343a0b00070000400c12020e00d40070000400c1d048083300070001301003018120213570000301808210260800070000400c1d094080340070001301003018120206770000400c80048082100070000400c4a0181264c0070000400c06048082e80070000400cdc0cc060200070000400d92018120200071dc0400c060200d0002b80019101003018120c00070000400c060480a0800070004800c7004808034007
  | 7, 3, 12 => 0x400caf0200d0002b700003134060200d0980070000401812021960b00070000400c1d04884028007000032d8060480d0800070000400c060fc080340070001301003018080346170000400c31014080340070000465406048080340070000400c1024008034007000030180803420001947000040f006048550340070002f0101c0200d0b00070000301812020f1080007000b00b806048081100070003d0100301808318007
  | 7, 3, 13 => 0x6048082102c080007000040f19b048080340070002f010030199a0340070000400c1d02044098007000042e0030180d0a80070000401812021990b0007000042e0030a40602000700003018080c0202300070000400c06048084d00070000400c120205f0d40070000400c0614c080340070000400d1b018120200070000400c1d048840a80070002f010030199803400700004018120200d65c0070001301003018081102b7
  | 7, 3, 14 => 0x2f01003018082900070007c01003048300d40070000400c06048661a40070000467c03018080340070000467806048080340070000400c060480867400700013010032bc120200d70000421406048082104c70000400c06020c00980070000307412020c6080007000040f0060200d0980070000400c06048081140070000400c12020442d0007000b00b8060200d0002b70002f00d9c018080340070000400c06048ef0a8007
  | 7, 3, 15 => 0x2f010060d00d0b00070000301812020f20800070001301003018080348c70000400c060480803495700004018122440d0b000700013010030180839c267000042e0030200d0d40070000400c32048080c00070002f01003190080340070000400cc3048083180070000400c06048086840070004d018120200d0b00070004004c04018080342c70000400c90048083183e70000400da0018120340070002f01006020300b0007
  | 7, 4, 0 => 0x30401d0200d0800070000400c08034b40002b70000401812021a40b00070000400ca1018120a80070000407412020440b00070000400c060480868c0070000400c06048085780070000400c4a018121a40070000301808330200002b70000400c12020840e8007000132c02e018120200d70000400c12020ef0d400700004018123342a0b00070002f010031e4060200070001300c06048080342070000400c0604808688007
  | 7, 4, 1 => 0x1301003074080342670001300c0604808330207000040f006048083280070000301812021a50800070000400c1c0200d0980070000404808334350b00070000400d75074120200070000400c1d0200d0900070000400c06020213500070000400c08318260d40070000400c0611c120280070000401812020c00b00070000400c06020980980070000400c06048083340070002f01003018160340070000400c4a07412110007
  | 7, 4, 2 => 0x400c060200d6a0007000042140301812028007000031ec120200d080007001a700c06048080340070000313406048082100070004004c0400c060208470000400c4a0740d0002b70002f010030a40602000700004074080342c0002b70000400c06048085a8007000130100304808034b4700004214060488a0344c70000400c33018080002b700013010060480839c2c70000400c06048550c00070000400c0604808698007
  | 7, 4, 3 => 0x130101d048080342c700004070120200d0b00070003d010030180d0a800700000010030180a0980060000400c49018080980070000400c06048082fc0070003d010030a4060200070000400c3b0741202000700013010030cc06048087000130100301812020d870002f01003018342100070000404808318350b00070002f0100334c060200070000301870048081100070000401812020980b0007000030181202042080007
  | 7, 4, 4 => 0x2f00c0602069080007000042e003018081100070000400c063a8120280070000400c06049980340070000400c06021ab034007000040f006048082100070000400c06048086a80070000400c060200d6a40070002f010030200d0d40070000400c0617808034007000b00f4030180803400700013010031281d0480d70000400c081a4350002b70000400c320485503400700040010030180839c0070000400ca70200d098007
  | 7, 4, 5 => 0x4214af048080344c70007c01003018300002b7000030a41d048080800070000400dad018120200070000400c0602069000a970001301003048081a4357000046b003018120c00070000400c06020ec0980070003d010030200d0d40070000400c06048660c00070000400c1d04808450007000130100301812020e070000400c060205f0002b70000400c060200b0980070000400c060210c0980070005c00c060480819c007
  | 7, 4, 6 => 0x1301003018120205f700003134060488a0340070000400c4a018120c00070000400c900480d0a83e70000429c120200d0b000700004019af0200d0b00070000400c320200d0980070000400ce6018120440070000400c06074120280070000400c1d020840002b70004001003074080340070000400c06048306b800700000010060480a0b00060000412406048080b000700003074120342a0800070000400ce501812028007
  | 7, 4, 7 => 0x4018120d00d0b000700004018120200b0b00070000400c06020ef0002b70000400c06048d40a800700004018120210c0b00070002f01003398060200070000400c06210210a80070000400cc30480d0a80070000400c290182a098007000060200d0b0202300070000400c1d014080340070000400c06048086c40070000400c060480a3500070000400c06049653500070000400c06210210280070000401812021b00b0007
  | 7, 4, 8 => 0x400c060200d1140070002f01003018086d8007000040781d048083180070000401812020ec0b00070000400c06048cc0d80070004004c0400c0602135700013010030741202084700013010036d4060480d7000131f00400c060483070000400c1c048082100070000400c06048085e80070000407412020690004c700004074120200d6d00070005c010030180803461700003018120200d6cdb2700085018120200d0804c7
  | 7, 4, 9 => 0x400c06020690006170000400c1d0480839c0070000400db701812020007000130100301812020ef70000400c12020d40d400700004018083342c0002b700003048080343a080007000b00103b018120200070000426803048300d40070000400c08210210d40070000400c0d0a8260d4007000040c8120200d0b00070000400c061540d0980070000400c29020260d400700013010b800c060200d70000401812020c90b0007
  | 7, 4, 10 => 0x400ca7048082100070002f6e803018080340070000400c061f808210007000130100301812020cf70001301003018083182670000400c066e40821000700004074120208402c0070000400c06049650340070002f01003018083c40070000400ce601812020e870000400c06020c60900070000400c066e0083b00070000400c3204808328007000040a4060482a0b00070000400c060480a0001570000400ca1018080002b7
  | 7, 4, 11 => 0x401812021170b00070000400caf048081a4007000040480d0a8350b000700013010036ec0604808700004018121540d0b0007000040a412020350b00070001301003284060480870000400c29018ad0200070000400ce6240120203e700004018083182c0002b70000400c080c0350002b70000301808210202300070003d010030180811000700003134af048080340070001301006048083342c70002f010032d806034007
  | 7, 4, 12 => 0x1301003048080c03570000400c060205f6f40070000400cc80181202000700003018122440d0800070000400c12020356f00070000400c061980d0980070000400c06048cc0a80070002f01003074083180070000405c1d048080340070000400c29018250200070002f01006020840b00070000400c06048553280070004004c03018080342070000400c066600d0900070000400c1d0480836c0070002f00c0602030080007
  | 7, 4, 13 => 0x400c060200d0302b70000307412020440800070000400cdc01808034007000042e00301808704007000042e003019c00340070000400dbf048080340070000400cad0200d0d40070000400dbe018120200070000400c0604830000a27000b00b806048081a40070000400c4a0741264c0070000400c32048082100070000400c39018120200070001301006048083182c70002f00c060d00d0800070000400c0602030000a97
  | 7, 4, 14 => 0x400c06020ca0980070000400c0671c08034007001c600c06048080340070000400c12020cc0d40070000301812020c00800070003c018120200d0800070000400c250200d0d40070000400c4a0180d0980070000400c0604808714007000130bc0400c060200d7001c40100370c120200d70000400c06048087080070000400c90048081103e70000400c060208426c0070001301003018081a42b70002f01003018083c8007
  | 7, 4, 15 => 0xc0604836080006000030b8060480819c0070000400c122102a0d40070000400c06048552100070000400ce6018120200070000301808034207240070000400c12020692d00070000001003008080340060001300c060480839c20700040010030180831800700004018121980d0b00070000400c122100a0d4007000130f40400c060200d70000400c06048847200070000400c1d020690980070000400cc304808110007
  | 7, 5, 0 => 0x4214060480802c0070000426803018300002b7000030480831835080007000040701d048080340070000400cc30200d0002b70000400cb60181272c0070000301812020980800070000400dca0480803400700004128060480d0b00070000400c0602030000617000040781d0480d0a80070000400c08110260d40070000400c06020d00900070000400c900200d0f82b70000307c06048080340070000307408034200002b7
  | 7, 5, 1 => 0x400c060d00d0006170000400c060480873c0070000400c1d048087380070000400c1d020d10340070001300c1d048080342070000400c120203a7340070000407412020690b000700003070120200d0800070002f010031ec080340070000421406048083bc4c70000473003018120280070000400ce6018250200070000407803018120280070000401812020ca0b00071dc0400c06048080c00080000400c06020d40002b7
  | 7, 5, 2 => 0x400c06048087540070000400c06048087500070000400c1d0480833400700013010030a4060202670000400c06048083c4007000b00b806048087480070000400dd3018120200070000400c060342a0900070000301812021d20800070000400ca1074120a80070000400c06020de0980070000301812021d10800070000400dd0048080340070000400c29018080900070002f17003018080341570000400c4a074121a4007
  | 7, 5, 3 => 0x40180d0a82c0002b70000400c1d310080340070000400c9004808035d87000040a4060202c0002b70000301812021d70800070000400c06048662100070015604c0400c060200d70002f01003758060200070000404808110350b0007000130100301812020d470002f0100307408340007000130109a00c0604830700013010030180821021700013010030180d0a82670000400caf048080c0007000130100330c120200d7
  | 7, 5, 4 => 0x40181d0480802c0070002f010030a41d0200070000400c06768082100070000401812020840b000700013010030200d0983570000400c060480a0003e70000405c06310080340070000400c06048087640070000329c120200d080007000b00b806048080c00070000400c120203a33c0070004800c47048083180070000400c08034350900070000400c06048083f00070000000c060480a080006000031240604808080007
  | 7, 5, 5 => 0x405c06048083180070000400c19018340340070000400c06048087740070000400ddc0181202000700013010060480d0a82c7000040200d0d42c0002b700003018120d00d0800070001301029018120202c700003018120200b08000700003018120210c0800070001301003018080c02b70000400c3b018120a80070002f010030740d0a80070000400ddb018120200070000401812020de0b00070000400c4a01812210007
  | 7, 5, 6 => 0x400c12020302d00070000400c1d17808034007000042e003018081a40070000400c1d0200d0840070000400d2a070120200070000400c06020cc0002b70000400c06784080340070002f01085018080344c70000400c06048087800070000400c1d020300980070002e018120200d0000c70000400c060480877c0070002f018080342c0800070000301812020ec0800070000400ceb018080980070000400c0604808778007
  | 7, 5, 7 => 0x40010030180d0a800700040010030a406020007000030a4060482a0800070000400c1f018120200070000400c062100a0002b70000400c060206709800700004018080342c000a9700013010120200d0d42c70001301003018ad0200d70000400c06048080e00070000479006048080340070000400de3018120200070000400de201812020007000030c8120200d0800070000400c3b048080d4007000480100301812028007
  | 7, 5, 8 => 0x400c060490e0349770000400c120200d79c00700003018087980d08000700004018122280d0b0007000043ac06048080b00070000400c29018050200070000400c12021140d4007000130100301812020cc70000400d7e0200d0d40070000400c06048086940070001301003018250200d7000040781d048081100070000400c060484e0280070002f010030200d0e80070000400c062102a0002b70000400c0604808794007
  | 7, 5, 9 => 0x401812020670b00070000400ce51e4120200070000400c060480a0d40070001301003018122102a70000400c08210350002b700040010030200d0d4007000030181202117080007000030480d0a83508000700003018121540d0800070000400c5201812020007000030a41202035080007001e801085018120200d70000301808318200002b70001301003018122100a70000400c4a074120c00070000407412020300b0007
  | 7, 5, 10 => 0x400c1d0481603400700040010030190b0340070000400dea018120200070000400c06048087a40070005c00c06048080341570000400c5601808318007000130100301808110267000040781d0200d0002b70000400c050200d0d40070000400caf0200d0980070000405c64048080340070000001039018120200060002f00c06020840800070000400c79074120200070000400c06048081080070000400c0602044090007
  | 7, 5, 11 => 0x400c120200d7b00070000400ca1074080002b7000130101e074120200d7000b00b8060200d098007000042e003018087480070002f01003018910340070002f01003018087ac0070000400c310200d0002b70000405c06048160340070000400c0602084000a970001301003048082103570000400c1d048083400070002f00c4d0180803400700004018081102c0002b70001300c060480831820700004018080342c000617
  | 7, 5, 12 => 0x400c06048087bc00700013010030c4120200d7000040a439018120200070000407012020cd0b000700003018121980d0800070002f01003304080340070000400c060480d7b80070002f01003018083000070002f0103c018080340070003d01003018081a40070001301006048081102c7000042bc120200d0b00070000400c12020e70d40070000400c06048087b40070004800c470480d0a80070002f0100307408110007
  | 7, 5, 13 => 0x1f501003018120c000700006048080342c0800070000400c08034262d000700004018080342c230007000130bc0400c06020e770000400c06048087d00070000405c060480d0a800700013010030180803424700013010032841d0480870000405c2901812020007000042e003018080c00070000400c06048087cc0070000301808330260800070000400c067c812028007001f101019018080340070000400c067c008034007
  | 7, 5, 14 => 0x307412020690800070000400c060480830015700004214062b4080344c70000407012020c60b00070000400c12020db0d400700040010030180811000700013010060200d0b02b70000400c060200d1844c70000400c06048557d80070000301812020ca0800070000400d8f048080340070000400c06020840006170000400c3b018080002b70000421406048080344c700003128060480d080007000770b80604808034007
  | 7, 5, 15 => 0x400c06048087e40070000407408034260b00070002f01003070080340070000400c100180831800700006048083302c0800070000400c120200d0e80070000400c33018080980070000400c90048081a43e70002f01003020c60d40070000400c120200d7e000700004730060480802c0070000400c06178083180070000400c06048084740070000405c120200d0d40070002f01003018082600070002f010037dc06020007
  | 7, 6, 0 => 0x4018120200d7f84c7000030a406020200002b70000400c067f40d000a970000400c060200d0008e70000400caf048082100070000448803018120280070000304808110350800070000400c06048086580070000405dfc048080340070000311c120200d7ec0070000404808034b40b000700013010030ec060480870000400c4a0740d0980070000400c06048087e80070000400cc3048081a4007000130bc0400c1d0200d7
  | 7, 6, 1 => 0x400c060480d8100070000400c081a4260d40070000400c06020842300070000439839018120200070000400e03018120200070001301003018120211470000400c06048086640070000400ce6074120200070000400c4924012020007000046782901812020007000b0018120200d8080070000401a01048081a40070002f010030180d8000070000400dff018120200070000400c6431008034007000030180d0a8200002b7
  | 7, 6, 2 => 0x41281d0480d0b00070000400c060205f0980070000400c29018083440070001300c29018120202070002f0100329c0803400700004018080342c814007000000bc0400c060280060000400c64048083180070002f01003124060200070000301812020de0800070000400c560180d0a8007000b00b80604808210007000040cc06048080b000700003018120208408000700013010035fc060480870000401812020d80b0007
  | 7, 6, 3 => 0x3134062b4080340070000400c06048cd0a80070001301003018050200d70003d01003018080c00070000401812020e00b00070004800c47048081100070002f010030180802c0070002f010030180843000700004018120200d81c0070000400c120200d8180070000313406048080340070001301003018082102b70004004c0400c060200d7000044a806048080b00070001300c060480d0a8207000030200d0d4200002b7
  | 7, 6, 4 => 0x400c29018c40200070000400c083440d0d4007000030180803420000a970001300c120200d0d42070000400c06048088280070000400caf0488a03400700004048081a4350b00070000400c12020842d00070000400c1d048083c40070000400c06048086900070002f01003018083b00070000400c06048080347a70000400c1d020840980070000313406048088240070007c01003018300980070000400e0801812020007
  | 7, 6, 5 => 0x7c01006048300b000700003074120203008000700004488920180803400700003018122280d0800070004800c470200d0002b7000033ac06048080800070002f010030a4060a80070002f01003020d00d40070000400c12020cd0d400700004018120205f0b00070000400c06020ef0980070002f010030c8080340070000405c06048081100070000400e0b048080340070007c0f40301808034007000040f00604808034007
  | 7, 6, 6 => 0x400df7018120200070000405c060200d0002b70000301812020670800070000400cc3048080c000700004070120342a0b0007000040a41c048080b0007000fd01003018080340070000401808334260b00070000400c4a074122100070000400e0e018080340070000400c0604a0d0340070000407412020840b00070000400e0c048080340070000400c06048663bc0070000400c90048080c03e70000400cc40200d0d4007
  | 7, 6, 7 => 0x400c100180d0a80070002f010030180845c0070000401812020ef0b00070002f010030342a0d40070000400c79048080003e70007c010031e4060480070002f01003018550340070000400c061780d0a8007000131200311c120200d70002f010030a4080d40070000400ca5018120200070000400c290185e0200070002f0100383c060200070000400c29018080840070000400ca101808098007000042e0060200d0b0007
  | 7, 6, 8 => 0x401812020cf0b00070000401808318260b00070001301017018120200d70000400c080c0260d40070000400c06048082121070000405c06048083c80070000400c0604808744007000130100301812020db70000301808110200002b70000001003018081140060002f01003018083680070001301003074120200d70000400c64048160340070000301808034200006170000400c1d048083c80070000400c1c04808034007
  | 7, 6, 9 => 0x400c56018081100070000400ce5018910340070000400c060200d6002b70000400c060480817c4c70001301003018120221670019104c0400c060483070000400c060480d8000070000400e15018120200070000400c06021070006170000400c5e0200d0d4007000040781d048081a400700003850120200d84c0070000400c08034210d40070001301003018120221270000400e1101812020007000130bc0400c06020c67
  | 7, 6, 10 => 0x21f87803018120200d70000400c06048088740070000400c06048086c00070002e018120200d8700070000400c066bc080340070000400c060480886c00700004074120200d02c0070000400c640480d0a80070000400c06048088680070001300c0604808110207000032bc120200d0800070000400c060200d0021970000428406048080b00070007c00c0604a1803400700048010031e4120200070000400c060480885c007
  | 7, 6, 11 => 0x4018081a42c0002b70000400dea07412020007000040181252c0d0b00070005c00c1d048080341570000400ce6018080840070001301003890120200d70016001003018080340070000400c060480802c00700004018120200d88e2270001301003018081a426700004048080c0350b0007000042e003018082100070002f01003018660340070007c00e21018120340070000400c06048088800070000400c0602069090007
  | 7, 6, 12 => 0x400c0604808898007000041a006048082100070002f010060200d0b00070001300c060200d0802b7000046103b018120200070000400c0689408034007
  | 8, 0, 0 => 0x109a00c1d048080340080000400c06020c60002b70112200c06048082100082c00400c06048081a400812003018120200d08000801003018120200d0021080100328406048080340080000400c29018120a800701003018120200d6040080bc0400c060200d090008010030181289c0803400801006048083340d0b00080000400c320480803400701003018120200d6cc008010030b806048083180080bc0400c0607408034008
  | 8, 0, 1 => 0x1006048080342c4ec0081700400c060480811000849403018120200d08000801003018120214a034008010068a4120200d0b00080108500c0604808034008000130100301812020c6700c06048080343508000801003018120200d8a00080100301870048080340080002f010030180821000701003074120200d0004c80bc0400c060200d0001580000400c120342a0d40070000400c06048550340070000400c29048080d4007
  | 8, 0, 2 => 0x1003018082100d084008010030a4060200d098008010030b8060480d0a80080000400c4a01812034007010032400604808318008010030b8290181202000800004018120200d0b00070122b00c06048080340086440400c060480803400801003018120200d7f800800d39018120200d0800081700400c060200d0002b80000400c06048660340071200400c0604808360008010038a806048080340080108500c062b408034008
  | 8, 0, 3 => 0xbc04078030180803400804c0400c06048081a40080000400c12020440d400701003018120200d0000c8010030b8120200d0d400801003018120200d0022c801003018120200d0900081f00400c29018120200080000400c1d048081a400704c5c01003018120200d82c0030b8060480803400801003018120200d3500080000400c06048083280070100301a29048082100082c00400c06048080c00081700400c06048083c8008
  | 8, 0, 4 => 0xbc0400c06438080340080100301812020c60004c80000400c06048083780070000400c06048082100070118400c29018120200080bc0400c1d0480803400801003018120200d000e8848803018120200d08000801003018120200d000158010068b8120200d0b000801003018120200d8b400801003018120200d88c0080000400c060342a0002b71f00400c120200d0d400801029018120200d0b00080000400c29018080002b7
  | 8, 0, 5 => 0x8c00400c06048080340080000400c060200d000a971000400c060480803400800013010030480803435701003074120200d0800080100301812154080340080100301812020cc0340080bc0400c060200d0003e80118400c120200d0d40080002f00c060200d08000701003074120200d0b000801003240120200d0003e801003018120200d8bc0080001301003018120342a70000400c08034350002b700013010030a406048087
  | 8, 0, 6 => 0x1003240120200d0d4008010030181219808034008010030b8060200d0002b804c0400c06048080c00080000400c060480819c00701003048082100d0d400804c0487803018120200d801003240060480d0a8008010030a490018120200080000400c1d048080c00072c00400c060200d0980081202f01003018080340080000400ceb01812020007010030b806048081100081200400c9004808034008010030a40604808210008
  | 8, 0, 7 => 0x10032841d048080340080115700c06048080340080bd25010030180803400860c1301003018120200d801003018120200d6b80081f00400c060200d0002b8011cc00c06048080340080bc0400c060200d0d40080101e00c06048080340081dc0400c06048080340082c004018120200d0b0008011ac00c06048080340080000400c06020440002b70101c018120200d0b000800c068a4120200d0800080000400c060200d000617
  | 8, 0, 8 => 0xbc0400d39018080340080100339890018120200080bc0400c060480831800804c7c01003018120200d801003018120342a0004c849c2f0100301808034008010030a406048080004c887c0400c06048080340080001301003018120204470000400caf048080340070100339447048080340080100301812020cd0b00080109a00c290181202000801003398060480821000804c0400c2e018120200d8010031280604808034008
  | 8, 0, 9 => 0x301812020cc080007010068c8120200d0b00088c41301003018120200d80108500c060480836c00804c0400d82018120200d80108500c1d048080340082c00400c06048082100080001301003018080342b71700400c06048081a40080100304808034350004c80100301812020c60b0008010030ec06048080340080109a00c120200d0d40080118400c060200d0002b8000b00b8060480803400700003018120200d080007
  | 8, 0, 10 => 0x400c330181202000700c0604808034204d8008010031580604808034008010038d4290181202000804c0400c060200d09800801003018082100d0002b801003018120200d8d000801003074ea0480803400800c29018120200d08000801003018120200d8cc0081200400c06048080340080000400c120200d2d00070100324006048081100080000400c1d0200d09800704c0461003018120200d80100301812020c6080008
  | 8, 0, 11 => 0x100301812020440004c84080400c060480821000804c0400c90018120200d801003018120200d00237804c04018120200d0b00085342f01003018080340080100301a32048082100080bc0400c060480834000804c0400c06048082100d80000400c4a074120340070123600c06048080340080bc04488030180803400800004074120200d0b0007010033941d0480803400801003240060200d0002b801003018120200d000a28
  | 8, 0, 12 => 0x10033dc060480803400801003074120200d0001580100301847048083180081700400c06048080c00088e80400c060480803400801003018128e4080340080bc0400c060480d0a80080100301a01048080340080000400c060480817c00701003018120200d5ac0080bc0400c2901812020008010030a4330181202000849c0400c06048080340082c00421406048080340080000400c12020690d4007010038e00604808034008
  | 8, 0, 13 => 0x1003018120200d87000804c0426803018120200d80000400c06048083bc00701003040060480803400801003019f204808034008000042e003018080340070bc0400c120200d0d4008010030185e048080340080101e00c060480845000801003018120342a0b000801003018120200d001248010030a406048080b00080100301808034001302b80000400c1d048082100070007c01003018120c00070109a00c060200d0002b8
  | 8, 0, 14 => 0x1003018ea048083180080000400ca101812020007010030480803435080008010030b806048081a40080000401812020cd0b00078c00400c1d048080340080bc0400c068a4080340080000400c06020c60980072c003018120200d0800080100304808034350b00087100400c060480803400804c0400c06048080344c80108500c060480831800801003018120342a08000804c0400c0604808210008010030a40604808080008
  | 8, 0, 15 => 0x100301812020cd0340080101e00c1d048080340081700400c060200d09800800c068c8120200d0800081200400c47048080340080bc0400c06048081100080100604a3d0200d0b00080100301a3c048080340080002f01003018080340070000400c06020690002b75340400c0604808034008010030181d048083180080000401812020c60b00070000400c12020300d40070100339406048083180088ec0400c0604808034008
  | 8, 1, 0 => 0x3074120200d08000717004018120200d0b00080100301812020440800080bc0400c29018080340080100307412438080340080100301812020c6000158010038f8060480803400801003018120200d001808010030b806048087480082c00400c0604808380008010030188f048080340080100301812020440b000800013010030181202069701003018470480d0a8008010031281d048080340080003d0100301808034007
  | 8, 1, 1 => 0x123f00c06048080340080000400c06048083500070000426803018120c00070000400c06020840840070000400c060342a0980070000400cc3048080340070000400c29018080980070112200ce50180803400804c2f01003018120200d80102e018120200d0004c8010030185e0200d000158010030b806048080c00080000400c90048080343e701003018080342c0002b80108500c060480d0a80080108500c2901812020008
  | 8, 1, 2 => 0x7d40400c06048080340083f80400c06048080340080000400c08034260d40071200400c1d048080340080100390806048080340089040400c060480803400801003018ea0480d0a800804c0400c06048080342c8010030a4063a8120200080108500c120200d0d40080100301808034200002b80100324006048081a400804c03018120200d08000801003018120200d90000801003018120200d4ec0080100304808034358a0008
  | 8, 1, 3 => 0x1003018470480811000801003394120200d0d4008010030190e020d103400800013010030181202030790c2f01003018080340080118400ca704808034008010033a8120200d0d4008010030181d0480d0a80081700400c060480821000800004018120342a0b000701003394060480d0a8008010030181261c08034008000040a406048080b000701003394290181202000804c0400c06048080342080000400c06020300002b7
  | 8, 1, 4 => 0x124500c0604808034008010030a40604808000e880000400c060488402800701006048080342c59800801003018120342a0001582c02f0100301808034008010030a406048080001580124400c060480803400801003018120200d0e80080000400c06048083300070101e00c06048083180084940400c1d048080340080100301812020690004c801003018120200d6d000800c060480803420001b280000404808034350b0007
  | 8, 1, 5 => 0x301812020c60800071f00400c060200d09800891c0400c06048080340080100304808034350001580100324006048080c000801003018120200d9180080000400c060204409800701003018120208402c00801003018120200d4d80080100334c0604808034008010034e41d048080340080100301a2e04808034008010030b8060200d0980080000400c06048840a80070108500c060480811000801003018470200d0002b8
  | 8, 1, 6 => 0x1f004018120200d0b00080bc0400c068c8080340080000400c3104808034007010030181d048081100080000401812020440b00070100339406048081100080100305c06048080340080102e018120200d0b0008000040781d048080340070100367006048080340080108500c060200d0002b801003018ea04808110008010030401d048080340080100301812020c60003e80000400c12020840d400704c0400c0611c120200d8
  | 8, 1, 7 => 0x10030181d0200d0002b800004018080342c0002b717003018120200d0800081f00400c060490e03400890c0400c06048080340080100301812020300004c80112200c1d0480803400801003018120200d0024880001301003018080342670100339806048080340080000400c060200d0900070000400ca1074120200070118400c060200d0980081200400c06048083180082c00400cc30480803400804c0421403018120200d8
  | 8, 1, 8 => 0x1003018082100d0980080115700c29018120200086441301003018120200d80000400c3b018120200070100301812020c60d40080002f0100307408034007010030b806048082100080101e00c060480d0a80080100301812020440001580101e00c290181202000801184018120200d0b00086240400c06048080340080bc0400c06048081a400801003018120221803400801003018120200d80800804c0400c063a8120200d8
  | 8, 1, 9 => 0x100301808034000542b8010030a4060490e0200080100301a49048080340080100323c1d048080340080101e00c120200d0d400804c2f010030180803400801003240060200d0980080100301812020690b00081f00400c06048082100080100388406048080340082c00400c060480803400804c0400c06074120200d801003018120200d3c40080100307006048080340080001301006048080342c704c0400ce5018120200d8
  | 8, 1, 10 => 0x13010030181202084700003048080343508000701090018120200d0b000804c0400c06048080341580118400c0604808210008010030490e0200d0d400801003018120342a0003e8010030a43b0181202000801006048082100d0b00080000400c06020840002b700040010030180803400700003018120342a0800070124a00c0604808034008000030a4060480808000701003018120206908000800e14018120200d080008
  | 8, 1, 11 => 0x1200400c120200d0d400801003018121980d0004c81001301003018120200d80100393429018120200080bc0400c06048080c00080124c00c060480803400804c0400c0670c120200d84080400c06048080340080100301808034260004c8010030c8060480803400801003070120200d0b00080124b00c06048080340081200400c060480d0a80080109a00c060200d0980081200400c2901812020008010030762904808034008
  | 8, 1, 12 => 0x4940400c29018120200080100301847048081a400801003018120342a0d400801006048080342c0004c80000400c1d048080340070100324006048082100080100301812020300b0008011ba00c06048080340080100393806048080340080109a018120200d0b00080bc0400c06048340340081f00400d39018120340080004800c47048080340070101e00c06048081100080112200c0604808318008010032480604808034008
  | 8, 1, 13 => 0x1f003018120200d0800080100304808034350023780100301812020440003e84940400c120200d0d40080125000c060480803400800003018120204408000721403134060480803400804c0400c060480803400801003018120200d7ec0080101e00c060200d0002b800c2e018120200d08000801003018120203008000801003018120200d93c0080109a00c060490e0340080002f01003018083180070000405c0604808034007
  | 8, 1, 14 => 0x100301808034000f82b89480400c06048080340081200400c0604808110008010034e4120200d0d400801003018ea048081a40080000301808034200002b70100301812020840004c801003018120208419c0080109a00c0604808210008010030190e0200d0002b80000400c060206909800704c0407803018120200d8010030a41d04808034008010030181294408034008010034e429018120200080108500c06048081a4008
  | 8, 1, 15 => 0x400c06048083340071200400c060200d0002b804c0400c06048080343e8010030181d048081a40080001300c06048080342070100394c06048080340080000401812020690b00070100339406048081a400801003018120200d001b2817003018120200d0001580bc0400c062ac080340080000400c560180803400761003018120200d08000804c0400c060490e0200d80bc5c010030180803400887c1301003018120200d8
  | 8, 2, 0 => 0x112200c120200d0d40080002f010030a40602000701003018080342608000804c4801003018120200d80bc04018120200d0b000800c06048082100d08000801003018120200d001d880100301812020440d40081700400c06048080341580100301808034260b00080112200c060480d0a80080000400c120203533c0070100301847048080c00080112200c29018120200080002f010030180834000701006048080342c002228
  | 8, 2, 1 => 0x10b800c2e018080340080000400c06178080340072c00400c1d048080340080103c018120200d0001580000400c060203009800700004070120200d0b000701003018128f4080340080109a00d39018120340084940400c060200d0002b80125400c06048080340080100301808034350002b801085018120200d0004c80108500c06048080c000800c90018120200d0800080100301812020690001580002f010030180d0a8007
  | 8, 2, 2 => 0x26803018120200d08000801003018120200d0025681700400c0604808034008010030181d048080c00080000401812020300b00070100339406048080c00084f004018120200d0b00080bc0400c0604808210008010034e4060200d0002b800c06954120200d08000804d2501003018120200d804c0400c060480803435801003018ea048080c000801006048080342c0800080000400c10018080340070002f010030200d0d4007
  | 8, 2, 3 => 0x100313406048080340080bc0400c2e01808034008010038a4120200d0d40080100301812020840800080100307632048080340080100301a57048080340080112200c060480811000801003018470200d0980081001301003018080340080000400c790181202000704c0400d39018120200d80100301812020840b0008010030a4068a41202000801003018120200d46400800c0604808034200004c80000400c6404808034007
  | 8, 2, 4 => 0xbc0400c060200d00061801003018120200d02c0080000400cd30181202000704c0400c060480839c0084dc03018120200d0800080100611c120200d0b00080000400c29018120200070125800c06048080340080bc7c01003018080340080108500c060200d0980080101e00c06048081a40080100385006048080340080002f010030180811000700c2e018120200d0001587101301003018120200d8010030181202030000158
  | 8, 2, 5 => 0x121e00c06048080340080100301847048082100080100304808034350e8008010030181d0200d098008000130bc0400c060200d70000401808034260b00070100301812020690003e80bc04610030180803400804c0400c1d048080340082c00400c060480831800801085018120200d0b00080000301812020690800070125900c06048080340080000400c120200d0d4007010030c8120200d00015804c0448803018120200d8
  | 8, 2, 6 => 0x101e00c06048080c000860c0400c06048080340080108500c060480821000800c06048080342c0800080100301812020ef0004c801006074120200d0b00080bc0400c0602084034008010e5018120200d0b00080bc0400c19018080340081200400c06048081a40080112200c7b048080340080bc03018120200d0800080000400ce601812020007010030a4120200d0d400801003018121540d000158010063a8120200d0b0008
  | 8, 2, 7 => 0x100604808036230b000801003018ea048082100080000400cb60181203400704c0400c068a4120200d80100301812020690d400801003398290181202000896c2f01003018080340089680400c06048080340080000400c06048083c40070100301808034202300080000400c060208409800700c06048080342084c008010030b806048080340080bc0400c90018080340080108500c06048080344c8010030180803426000158
  | 8, 2, 8 => 0x100301812020ca0340088c40400c06048080340080100397406048080340080108500c060488a0340080100360806048080340080000400c1d04808318007010030181d048082100080100301812020ca0001580100301812020300003e80000401812020840b00076240400c290181202000801003394060480821000801003018120200d00061800003018120203008000701006048080342c0001580125c00c0604808034008
  | 8, 2, 9 => 0x103c00c0604808034008010030181202084000158010030a4060200d0002b82c00400c120200d0d400800c0604a270200d0800080000400c10074080340071200400c06048080c000800c0604808035b308000804c0400c06048083180080001301003018120200d70bc0400c060200d0004c82c00400c060480d0a80080bc0426803018080340082c00400c2901812020008010030a406048083c4008010030181202084350008
  | 8, 2, 10 => 0x5c00c06048080341570112200c06048081a4008010030a4068c8120200080100324006048080340080112200c06048910340080100301812020300d40081700405c06048080340080000400c7b048080340070108500caf0480803400804c0400c29018120200d81700400c1d048080340080100301812020de0340080101e00c060200d0980087a00400c060480803400800c0611c120200d080008010030640604808034008
  | 8, 2, 11 => 0x1003018120200d19c008010060490e0200d0b00080000400c1d0480d0a80072c00400c06048081100080000400c290741202000700c063a8120200d0800080100301a55048080340080100301808034260003e8010038c8120200d0d40080002f01003018081a40070000301808034260800070100324006094080340080101e018120200d0b0008010030190e0200d09800821403018120200d08000896c0400c0604808034008
  | 8, 2, 12 => 0xbc0400c060200d0b0008011cc00c06048082100080101e00c06048082100080100301812978082100082c00400c060200d0002b87c42f010030180803400804c0400c060480d0a800801006048080342c0003e804c0400c29018120200080000421406048080344c700c06074120200d0800081200400c060200d098008010032d8060480803400800006048080342c08000700ce5018120200d08000801003018120200d0004c8
  | 8, 2, 13 => 0x100301a60048080340080113700c060480803400800c0604808034200001580100301812438082100084940400c060200d098008010b800c06048080340080100301808034260d40080bc0400c060200d08000801003018120200d0025f804cb001003018120200d80112200c06048080c00081700400c063100803400812004018120200d0b000801003018120200d00097804c0400c120200d0d40080000400c120200d0e8007
  | 8, 2, 14 => 0x109a00c31048080340080000400c1d0480811000700c06048083300d08000849404018120200d0b0008010030b81d048080340080002f0100301834034007010034e4060200d0980080100604808034350b00080000313406048080340070004004c0400c060200d70100308c0604808034008010038d406048080340080002f01003018080c00070100301812020840003e80000301812020840800071700400c0604808318008
  | 8, 2, 15 => 0x7c40400c06048080340080bc0400c0611c080340081700400c64048080340080000400c1d0200d0002b7010030cc060480803400801139018120200d0b00080112200c060480845c008000130100301812020e7701003018120208413800804c0400c060480811000804c0400c068c8120200d80000400c0604808300007000040f006048080340071f00400c1d0480803400801003018120200d0022281200400c0604808210008
  | 8, 3, 0 => 0x1700400c29018120200082c0040b806048080340080bc04214030180803400801003018120200d08000807803018120200d0800080001301003074120200d70126100c060480803400804c0400c060200d0002b80000400c1c048080340074940400c060480821000801003018120200d0b00081700400c06048160340080000400c12020c60d40070118400c1d048080340080100301812020840d40080000400c0604808260007
  | 8, 3, 1 => 0x1003394900480803400801003019f2048082100080000301808034202300079880400c06048080340080109a00c06014080340080bc0400c063a8080340080100301812020cc0800080000400ca70480803400700c060490e0200d08000801122018120200d0b00080100307412020840340080000001003018120280060000400c49018120200074f00400c0604808034008010034e406048082100081700400c060480d0a8008
  | 8, 3, 2 => 0x2f010060200d0b00070bc0400ce5018080340080000400c06048083b000700c0604808034200003e8010032401d048080340081700400c120200d0d40080100301812020ef0340080000400c060480802c0070000400c0604808430007
  | 9, 0, 0 => 0x4940400c060480803400801003018120200d0d40081200400c060480803400801003018120200d0003e800003018120200d0800070100301812438080340080101e00c06048080340080000400c060480821000701003018120200d000158010030181d0480803400800004018120200d0b000701003394060480803400801003018ea048080340080000400c060200d0980070108500c0604808034008010030184704808034008
  | 9, 0, 1 => 0x10030b806048080340080000400c120200d0d40070000400c060480d0a80070000400c29018120200071700400c06048080340080000400c060480831800704c0400c06048080340080000400c1d048080340070100301a32048080340082c00400c0604808034008010030a406048080340080000400c06048080340070100301a29048080340080002f01003018080340070112200c0604808034008010034e40604808034008
  | 9, 0, 2 => 0x400c06048080c000701003018120200d08000801003018120200d0b00080bc0400c06048080340080000400c06048081a400701003018120200d0004c80109a00c06048080340080100324006048080340080100301812020840340080001301003018120200d70118400c06048080340080000400c060200d0002b71f00400c06048080340080000400c0604808110007
  | 10, 0, 0 => 0x400c0604808034007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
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
  | 0, 0 => 0xe00000000000000000003ffff10000ffff0000000ffff003fffc0c0000000000ff00f000e03fc03ef0000000000ffffffffffc000000fff0000000ffff0000003fffff0000fc00fc000000000003fffc00e0003800300000c0c0c63c3c31affffffffff00000000000000000
  | 0, 1 => 0xfc003f003c0000c0c0c63ffff1a000fc00fc0ffff0000000000000e38e38ce321c1cccccd6b33335afff000000000000000000000000fff00000001c1c0000003333350fc003f003c0000c0c0c6303031ae3800000001c1c0000003ffff50fc003f003ce0e0f0f0e73c3c39f
  | 0, 2 => 0xfff0000000ffff0000000000000fc003f003ce0e0f0f0e70000000000000000000000000000000000000ffff0000000cccc003fffc080000000000fffffffffffffffff000fc00fc0ff00ff00f83fc03effc003f003c0000f0f0c63c3c31e000fc00fc0ff00ff00f83ffffef
  | 0, 3 => 0x1c1cffffd68000000fffffff000ffffffff003fffffc000000000000000000003fffc00000fffffff0000ffffffffffc0fe0003f003c0000f0f0e7303031ffff00000001c1c00000000000000000000000ffff0000003fc03e0ffffc00fc000000000000000000
  | 0, 4 => 0xffffccccd68000000fff03ff03f00ff00ff07c03fc10000fc00fc00000ff00003fc000cfff03ff03f0000000000003fc10fc00000000e0e00000003ffff90fff000000000000000003ffff10000fc00fc01c00cc00d0330034affffffffff00000000003ffffff
  | 0, 5 => 0xfc00fc0ffffffffffffc03ef0000000000ffff0000000000000fff00000001c1cccccd6b333350000fffffff0000ffffffc00000f000fc00fc00000000000000000003ffc0ffc31f1f0f0f18c3c3c60e38ffffe321c1cffffd6bffff5e000fc00fc0fffffffffff30034a
  | 0, 6 => 0xfff03f003c0000c0c0c6303031afc003f003c0000c0c0c63c3c39ffff0000fffffff0000ffc0003f30000000000e0e0f0f0e73c0038f00000000001c1cffffd68000000000ffff0000000ffff003fffc0c00003f00000000f0f0003fffc0ce0003800300000c0c0c6303031a
  | 0, 7 => 0xfc00fc00000ffff003fc000c000ffff00000000000000000000000fc00fc0ffffffffffc000000fff0000000ffff0000003fffff0e3800000001c1c0000003ffff50fff0000000ffff00000000003f0fff00000001c1c0000003ffff50fffffff0001c1ccccc003333358
  | 0, 8 => 0xffff000000000e0003f003c0000c0c0c6303031a000fc00fc01c1cccccd6b30034a00000000001c1cccccd680000000000000000ffffffffffffc03effff00000001c1c0000003fffff0fff0000fff0000ffff0000003f3000fc00fc0fffffffffffffffff
  | 0, 9 => 0xfc00fc01c1cccccd68000000000ffff0000000cccc0033330080000000000ffff0000000000000fff00000000000000000000000000000000001c1cffff000000000fc003f003ce0e0f0f0e73ffff9f000ffff0001c1cffffd6bfffc0c000ffff000ffffffffffffffc0c
  | 0, 10 => 0xfc00fc01c1cccccd6b33335a000fc00fc0ff00fffff83fc03effc003f003ce0e0f0f0e73c3c39ffc003f003c0000c0c0c6303031a000fc00fc0ffe3ff33f97fccfef000ffff0001c1cffffd6bfffc0cfff03ff03fffffffffffc0003ff0000000000e0e0f0f0e73c0038f
  | 0, 11 => 0xffffffffff1c1c0000003333350000fc00fc0ff00ff00f83fc03ef000fc00fc00000c0c0c6300030affffffffffffffffffffc000000000000000000000000003fffc00ffffffffff1c1c0000003ffff50fff00000000000ffffffc00000f000fc00fc0ff1cfffffebfc03ef
  | 0, 12 => 0x1c1cccccd68000000fff03f003ce0e0f0f0e73c3c39f000fffffffe3e3ffffffc0000af000ffff0000000ffff0000000000000000000ffff0000003ffffe0e0003800300000c0c0c6303031a000fc00fc000000000000000000000fc00fc0e3e33333294000000
  | 0, 13 => 0xfff00000001c1c0000003fffff000000000001c1cccccd6bfffc00ffffffffff1c1cffffd68000000fff0000000ffff0000003fc03e0fff00000001c1c0000003fffc00e38ff8cff21c1cccccd6bffff5ae3800000001c1c0000003333350fff0000000ffff0000003333350
  | 0, 14 => 0xfff0000000ffffffffffc00000000000000000000ffffc60000000fc003f003c0000c0c0c63c3c39f000fc00fc00000ffff003fffc00e0003f003c0000f0f0e73c3c31fffffffffffffffffffffc000000000fc00fc01c1c000000330034000000000000000ffff000000000
  | 0, 15 => 0xfff00000000000ffffffffffff0000fc00fc01c00ff00d03fc034e000fffffc00000ffff003fffc0cfc003f003cfffffffffffc3c39f000fc000000000ff00003fffc0cfff03f003c00000000000000000e00ffff0300000ffffc63ffff1e000ffff0000000ffffc63fffc0c
  | 1, 0 => 0xfff000000000000000003030310fc003f003c0000ccccc6303031affffffffffffff0000003fffff0ffffffffff1c1cccccd6b33335afc003f003c0000ffffc6303031afc003f003c0000c0c0c6303031a000fc00fc00000ff00003fffc0c000ffff0000000ffff003333008
  | 1, 1 => 0xffffffffff00000000003fffc00000fc00fc000000000000000000000fffffffffff000000000000f000fc00fc000000000003fc03effff03ff03f1c1cccccd6803fc10fc003f003ce0e00000003c3c39000000000000000c0c0c6300030afff00000001c1c0000000000000
  | 1, 2 => 0xfc003f003c00000000000000000fff00000001c1c0000003333350000fffffc000000000000000000fc003f003c0000c0c0c6333331a000fc00fc01c1ccc00d0330034a0000000000ff000000003ffffe0fc00000000e0e0f000e03c3c39fffffffffff0000ffff003fffc0c
  | 1, 3 => 0x1c1cccccd68000000000fc00fc01c1cccccd6bfc03ef000fc00fc01c1cffffd6bfc034e000fc00fc01c1cffffd68000000fff03ff03f001c00cc068033010fff03f003cfffff0f0e73ffffff000fc00fc01c1cccccd68000000ffffffffff0000c0c0c6303031a
  | 1, 4 => 0xe38c0000000cccc003fffc08000fc00fc000000000003ffffefe0003800300000c0c0c63ffff1affffffffff1c1cccccd6b30034afc003f003c0000f0f0e7303031ffff03f003c00000000000000000e38e38ce321c1cccccd6bffff5afc003f003c0000f0f0c63c3c39f
  | 1, 5 => 0xffff00000000000003fffc00000fc00fc0e3e33333294cccca5000fc00fc0ff000000003fc03e0ffffffffffe3e30000297ffffff000fc000000000ffff003fc000c000ffff000ffff0000ffc0003f3fff03ff03f00000000000000000000fc00fc01c00cc00d03fc03ef
  | 1, 6 => 0x1c1c0000000000000fc003f003ce0e0ffffe73c3c39f000fc00fc000000000000000000ffffffffffffffffffffc0003fffff03ff03fe3e33333294cffcb5000fc00fc000000000003fffc000000000000fffff0f0e73fc03effff0000000ffffffffffffffff0
  | 1, 7 => 0xfffffffe3e3ffffffcccccaffff03ff03f1c1cccccd680000000000000fff00000000ffffffc0300000000000000ffffc60000000000fc00fc0ff1cffccfebfc03ef000ffff0001c1cccccd6b333008000000000000000000003ffffff000fc00fc0ffffff00f83fc03ef
  | 1, 8 => 0xfc00fc0ffff0000003fc03e01c71c731cde3e33333294cccca5000fffffffffff0000003fffff0000fc00fc0ff00ff00f8000000000000000000000ffff003fffc00fc003f003c0000c0c0c63c3c31a000ffff0000000ffff003fc000cffffffffff1c1cccccd68000000
  | 1, 9 => 0xe380000e321c1c0000d68000352fff03800300000c0c0c6303031ae38fffffff1c1cfffffff33335fffffffffff1c1cccccd6bffffff0000000000e3e300002940000a1e38e38ce321c1cccccd6b33335a00000000001c1cffffffc000000fffffff0001c1cffff003ffff5c
  | 1, 10 => 0xfff03f003ce0e0f0f0e73c3c39f000fc00fc0ffffff00f83fc03effffff8cff21c1cccccd6b33335a0000000000e3e33333294cccca5e38e38ce321c1cffffd6b33335afff03ff03f00ff00ff07c000010000fc00fc0e000f000e03c0038f000e000e001c1cccccd6b30034a
  | 1, 11 => 0xe38ffffe321c1cccccd6bffff5ee38ffffe321c1cccccd6b33335ae38ffffff21c1cccccd6b33335a000fc00fc0ff1cfffffebfc03efe38e38ce321c1c0000003333350fffe3ffe3f1c1cccccd6b33ff5a0000000000ffffffffffc00000f000e38c0001c1cccccd6b333008
  | 1, 12 => 0x1c1cccccd6b33335affffffffff1c1cffffd6bffff5e000fffffc0ff00fffff83ffffeffff03f003ce0e0f0f0e73fffffffc003f003ce0e0f0f0e73ffffff00000000001c1cccccd68000000e38ffffe320000f0f0c63c3c31ee3800000001c1cccccd6b333350
  | 1, 13 => 0xfffe38ce321c1cccccd6b33335a000fc00fc000000000003fc0000fc003f003ce3e3f3f3ef7c3c39f0000000000e3e33333294000000e38ffff0001c1cffff003ffff5cffffffffffff00ff00f83fc03effffffffe321c1cccccd6b33335ae38ffffe3200000000000000000
  | 1, 14 => 0xffffffffffffff0000000000000000ffff03f0000ffff07ffffc0c000fffffff0000ffff003fffc0cfff03ff03f00ff00ff07c000000e38ffffe321c1cffffd6b33335ee38e38ce321c1cccccd680000001c700001cde3e300002940000a1fff03ff03ffffffffffffffffff
  | 1, 15 => 0xffff000e3e3ffff297fffcadfffffffffffffffffffffffffff000fc00fc0fffffffffffffffeffffe38cfff1c1cccccd6b33335a0001c001c0e3e33333294cc00a5e38e38ce321c1cffffd6b33335a000fc00fc00000c000c0300030a000fc00fc0ffffffccfebfc03ef
  | 2, 0 => 0xe38ff8cff21c1cccccd6b33335afff03ff03f00000000000000000000fc00fc0ffffff00f83ffffff0000000000ffffffff000000000fc003f003ce0e0f0f0e73c0038ffffffffffffffffffffff33335a000fc00fc0ffffff00f83ffffef0000000000e3e33333297ffffff
  | 2, 1 => 0xfc00fc0ffe0fff0ff3fc03efffffffffffe0e0f0f0e73c3c39f000e38c0001c1cccccd6b33335a1c70000000e3e30000000cccca00000000000e0e0f0f0e73c3c39ffffe38ce321c1cccccd6bffff5affffffffff1c1cffffd6bffffff0000000000e0e0f0f0e70000000
  | 2, 2 => 0xe38e000e001c1ccc00d0333335a0000000000e000f000e03c0038ffc703f003ce3e3f0f0e73cfcfbfe38e38c0001c1ccccc003333358fff03ff03f00ff000000003fc1003ffc00fc01f1f0f001803c3c60e0003800300000ffffc6303031a0000000000e3e30000000000000
  | 2, 3 => 0xff8e3fce3e1c1cccccd6b33335affffffffff1c1cffffffffffffffff0000fff1c1c0000d68000352ffffffffff0000fffffffffffffe38ffffe321c1cffffd6bffff5efc00000000e0e0f0f0e73c3c39f0000000000ffff0000ffc0003f3000ffff0001c1cffffd6bffff5e
  | 2, 4 => 0xfffffc0fffffffffffffffef1c700001cde3e33333294cccca5e38e38ce32fffffffffff33335afffe38ce320000000000000000003ffc0ffc31f1f0f0f18c000060ffffc00fc0ffffff00f83ffffff000fc00fc0ffe0ffffff3fc03ef0001c73000e3e33333294cccc04
  | 2, 5 => 0xfffffff0000ffff003fffc0ffff03ff03fffffffffffc000000fff03f003c00ff00f007003fc10fff0000fc0ffff0000f800003f30001c731cde3e33333294cccca5e38fffffff1c1cfffffffffff5f000fc000000000ffff003fffc0cfc003f003ce0e0fffffffc3c39f
  | 2, 6 => 0xffffffffffffff0000003fffffffff000000000000000003fffff0000e000e001c1cccccd6b33335ae00fffffff0000fffffff03031fffffffffffe3e30000297fffffffff03ff03f00ff00ff07c03fc10000ffff00000000000003fffc0cffffffffff00000000003fffff0
  | 2, 7 => 0xe00ffff0300000c0c0c6303031affffffffffe3e33333297ffffff000fffffff0000ffffffc00000f000fffffffffffffffffc00000f00000000000000ffffffc000000000ffff0001c1cccccd68000000fc0ffff03ce0e0ffffe73ffff9ffc003ff03fe0e0f0ffe7fc3c39f
  | 2, 8 => 0xfc00fc01c00cc00d00000000e3800000001c1c0000000000000fff0000fffffff0000ffc0003f3e3800000001c1c0000003333350e3800000001c1cffff003333350e3800000001c1c00000033333501c71c731cde3e33333294cccca5ff8ffffe3e1c1cccccd6b33335a
  | 2, 9 => 0xfff03ff03f000000ff07c03fc10fff0000000ffff0000003fffff0ffffffffffffffffffffffc03ef000fc00fc0fffffff0ff3fc03effc003f003ce0e0fffffffc3c39ffff0000000e0e00000003c3c3901c71c731cde3e333332940000a5000e000e001c1cccccd68000000
  | 2, 10 => 0xfffffffe32ffffffffd6bfffffe000fc00fc0fffffffffffffffff00000000001c1cccccd68000000e3fff8fff31c1cccccd6b3f3f7afff0000000ffff0000003c3c390e38e3ffe3f1c1cccffd7f33335a00003f003ce0e0f0f0e7000000ffc00000000ffe00000003fffff0
  | 2, 11 => 0xe38ce321c1cccccd6800000affffffffff0000c0c0c63ffffffe38ffffe321c1cccccd6b33335a0000000000e0e0ffffe70000000000fc00fc00000ff00003fc03ef000fffffff0000ffffffc00000fffffffffff1c1cffffd6bfffc0cfff03ff03f00000000003ffffff
  | 2, 12 => 0xfffe3ffe3f1c1cccccd6b33335a000ffff0000000ffff00000000cfc003f003ce3e3f3f3ef7cfcfbffc003f003ce0e00000003c3c39f000fc00fc0ff00fffff83ffffefe3803800300000c0c0c6303031ae3800000001c1cffffd6bffff50000fc00fc0ffffffffffffc03ef
  | 2, 13 => 0xfff0000e32ffff0000d680003f2ffffffffffe3e33333294000000e38e38ce321c1cfffffff33335f000fc00fc0ff00ff00f83fc03ef000000000000000000003ffffffffffffffff1c1cccccd6bfffffffff0000000ffff0000003fffc00000ffff1cd0000ffff297fffc0d
  | 2, 14 => 0x3ffc0ffc31f1f00000003c3c601c70000000e3e33333294cccca0ffffffffff1c1cccccd6bffff5afc003f003ce0e0ffffe73c3c39f0000000000ffff3f3f39cfcfce5e38e38cfff1c1cccccfff33335b00000000001c1c0000003333350fff03ff03f000000ff00003fc00
  | 2, 15 => 0x1c1cffffd6bffff5e000fc00fc0ffffff00ffffc03effffffffe321c1cffffd6bffff5e000fc0ffc31f1f0f0f18c3c3c601ff0000fcfffff000039c0000e1ffffffffff1c1c0000003ffffff03ffc0ffc31f1f000018c3c3c60000fc00fc0fc00fc00f03f003cf
  | 3, 0 => 0xff00ff00f800000001c70000fffe3e30000ffc0000a3e3800000001c1c0000003333350fffe38ce32ffffccccd6bfffffafff0000000fffffffffffffffff0000000000ffff0000003fffff0000fc0ffc300000f0f18c000000000ffff00000000000000000000
  | 3, 1 => 0xffff0000000ffffffffffc0c000e38ce001c1cccccd6b33334a000fc00fc000000000000000000000fc00fc0ff000000003fc03effff03f003c1c1cc0c0c6333335a000fc00fc0ff1fff0ff8ffc3fefe38ffffe32fffffffffffffff5e000fc00fc0ffffff00ffffc03ff
  | 3, 2 => 0xfffffff0000fffffffffffff000fffffff1c1cffffffc00000ffff0000000ffff0000003ffffff000fc00fc000000000000000000e0003800300000c0c0c6333331a00000000001c1cffff000000000fc003f003cffffffffffffffffffc003f003c1c1cccccd6b03031a
  | 3, 3 => 0xfc00fc0fffffffff83fc03efe380000000ff1c0000003fffff01c7fffffffe3e3ffffffc0000af0000000000ff00fffff80000000000000000000000000003fffc0000003f0000e0e0f0f0e73c3c38fffffffffff1c1cfffffff33335ffff03ff03fe0e0f0f0e73c3ff9f
  | 3, 4 => 0xffffff00f80000000fff00000001c1cccccd68000000fffe38ce321c1cccccd6bfffffae38fffffff1c1cccccd6b33335a1c70000000e3e300000000000a0fff0000fffe3e300002940003f30000000000e3e33333294000000fff03f003ce0e0f0f0e73ffff9f
  | 3, 5 => 0xfc00fc0ff00ffffffffc03ef03ffc0ffc3000000000003c3c60e38fc00e001c1cff00d03ffff5efc003f003cfffff0f0e73c3c39f000fc00fc0e0e0f0f0e73c0038fffffffffffe3e30000000cccca0fff03ff03f00ff000007c03fc10fff03ff03f00e000f007003c010
  | 3, 6 => 0xffffffffff1c1cffffd6b33335ae38e38ce321c1cccccd6b30034afc003f003ce0e0ffffe73ffff9f0000000fff00000000ffc000003ffffffffff00000000003ffffffffffffffff0000000000000000000000000000000c0c0c60000000e38e38ce321c1cfffffff33335a
  | 3, 7 => 0xffff0000000ffffffffffc0fe3800000001c1c0000003333350000fc00fc01c000000003300340ffffffffff1c1c0000d68000352e38e38ce321c1cffffd6bffff5e0000000000ffffff00f80000000000fc00fc0ff00ff00f8330034a000fc00fc0ffe3ff33f97fc03ef
  | 3, 8 => 0xfc00fc00000ffff0000000000000000000fffff0f0e700000000000000000e3e30000294000000000ffff000fffffffffffffffff00000000000000ffff003fffc0ce38ffff0001c1c0000003333350000e000e001c1ccc00d0330034a0000000000e0e0f000e03c0038f
  | 3, 9 => 0xe38e38ce321f1fcfcfdef3f3f7a00000000001c1cccccd6b333000e3800000001c1c0000000000350ffffffffffffffccccd6bfffffae0003800300000ccccc6303031a000ffff0000000ffff003ffffff000fc00fc000000000003fc03ef03ffc0ffc31c1c0c0c108303040
  | 3, 10 => 0xe38e38ce321c1c000000333335a000ffffe001c1cffffd6bffff4ee38fffffff1c1cccccd6b33335fe38e38ce321c1cccccd6b33335ae38ffffe321c1cffffd6800000000000000001c1c0000000000000ffffffffff1c1cccccd6b33335a000fffffc30000ffff18ffffc0c
  | 3, 11 => 0x1c71c731cde3e333332940000001c71c731cde3e30000294cccca5ffffffffffe3e300002940000a11c7ffff000e3e3ffff003fffcacffffffffff0000ffffc63ffff1e000fc00fc0ff00cc00d03fc03ea0000000000e3e30000000cccca0000fffffc000000000000000000
  | 3, 12 => 0xfff0000fffffff00000000003f0000fc00fc0e000f000e03fc03efe3fe38cff31f1fccccdef33337afff0000000e0e00000003ffff9000000000001c1c0000003fffc00000ffff000e3e3ffff297fffc0c000fc00fc0ff00ff00f83ffffffe3800000001c1c0000003333350
  | 3, 13 => 0x1c1c000000000000003ffc0ffc31f1f0f0f18c000000fffe38ce321c1cccccd6b33335afff0000000ffff0000ffc0003f0e38e000e001c1cccccd6b33335a00000000001c1cccccd68000000fc0ffff03c0000ccccc6333331a000ffffffffffffffffffffffff
  | 3, 14 => 0xfc00e001c1cffffd6bfc034ee0003800300000c0c0c6303031afff03f003cfffffffffffffffffe38e38ce321c1cccccd6bffffff1c71c001c0e3e33300280cccca5ffffffffffff1cffccfebff33ffffffc00fc0fffffffffffffffff000fc00fc0ff00ffffffffc03ef
  | 3, 15 => 0xe3803f00301c1cf0f0c63ffff5e00000000000000ffffffc00000ffff03ff03fe0e0f0f0e73c3c39f000000000000000000000000000fff0000fff000000000000003f3ffffc00fc01c1ccc00d0333335a0000000000e3e3ffffffcccccaffff000003cffff0000e700003f3
  | 4, 0 => 0xfffffff0000ffffffc000000fff0000fffffff0000ffc000000000fc00fc00000ff00f8000000f03ffc0ffc31f1f0f0f18c3c3c60e38ffffe321c1c0000003ffff50ffffffffff0000ffffffffffffffff000000000000000003fffc00000fc00fc01f1f0f0f18c3c0060
  | 4, 1 => 0xe38ff8ce321c1cffffd6bff335e000fc00fc0ff00fffff83fc03effc003f003ce0e0f0f0e73c3c39f000ffff0000000ffff003fffc0c000000000000000000003fffc0000000000001c1c000000000000000000000001c1c0000000000000ffffffffff1c1cffff003ffff5c
  | 4, 2 => 0xfffe38cfff1c1cccccd6b3333fb00000000001c1cccccd6b33335a00000000001c1c0000000000000ffffffffff0000ffff003ffffff000ffff00000000000003fffc0ce3800000001c1cccccd6b33335ae0003f00301c1cffffd6bc3c31ee38e38ce3200000000000000000
  | 4, 3 => 0xfffffffffffffffff0000000000ffffffffffc000000e38ff8fff31c1ccfcfdef33335a000fffffff0000000000000000f1c71c731cde3e30000000cccca01c71c73000e3e33333000cccca4000fc00fc0000000000000000000000000000e0e0f0f0e70000000
  | 4, 4 => 0xffffffffffe0e0f0f0e73ffffffe0003800300000c0c0c6303031a000fc0ffc3ff00ff0ff8ffc03ef00000000000000ffff003fffc0cffffffffff0000ffffffc00000f000fffffff000000000000000000000000000e0e0ffffe70000000fffe3fce3e1c1cccccd6b33335a
  | 4, 5 => 0xfff000003f00ff000007c000010000fffffffff00ffffffffc03ef1c71c731cd00000000000cccca5fc0ffff03c00000000000000000fffffff03cffffffffe73fffffffc0ffffffcffe0ffffff3ffffffe38ff8cff2ff1cffccfebff33ff0000000000ffff0000ffc000000
  | 4, 6 => 0xfff0000fff00000000000000000fff0000000ffffffff003fffff0e38ffffff2ff1cfffffebffffff00003ff03f000000ff07c000000000000000000ff00ff07c03fc10fc0fff0ffcffe0fff0ff3ffc3ffe38e38ce32fffffffffffffffff0000000000ffffffffffffffc00
  | 4, 7 => 0xe38e38ce32ffffccccd6b33335afc00000000ffff0000003c3c390fc0fffffffe0e0fffffffc3c39fffffffffff0000ffff000000000ffffffffffffffffffffffffc0cfc0ffff03cfffffffffffffff9ffff0000000ff000000003fc03e00000000000ffff0000003fffc00
  | 4, 8 => 0xffff000ffffffffffc00000003f0000fc31f1f000018c000060ffffff0ffcfffffff0ff3ffffff0000000000ffffccccd68000000e38ff8cff2fffffffffffff33fffffffff0000000ffff003fffc0cfffe38ce32ffffffffffffffffa00000000001f1f0f0f18c3c3c60
  | 4, 9 => 0x1c731cd00003333294000005e380000000ffff0000003333350ff8ffffe3efcfcfffff7bffffdffffff8cff2ffffffccfebfffffffffffffffffffff0f0e73ffffff0000000000fffff0f0e70000000ffffffffffffe0fff0ff3ffc3fffffffff00000000000000000000
  | 4, 10 => 0xfffffc0ff00ff00f83fc03ef000000000000000000000000000ffffffffffff00ff00f83ffffffffffffffc0fffffffff83ffffffffffffffffe0e0ffffe73ffff9ffffffff000ffffffffffffffffcfc0ffff03ce0e0f0f0e73c3c39ffffffff000ffff0000003fffff0
  | 4, 11 => 0xffffc00fc000000000000000000fffffffffffcfcfcfcf7bf3f3dfffffffffffff00fffff83ffffef0000000000ffffffff000000000fc0fff0ffcfffffffffffffc3ffffffffffffffffffffffffffff0ffffffffffffffff00f83ffffff000ffff000ffffffff003fffc0c
  | 4, 12 => 0xfffffffffffffffffffffc3c39fffffffffffffffffff003fffffcffffc00fc0ff00ff00f83fc03ef
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe9249250006d6d5555423ffff10492ffff0004949ffff003fffc0c2496c906d4ff00f500e03fc03ef924924a92bffffffffffd555510fff4925480ffff5555423fffff06dbfdb5fd4db49ff55b83fffeefec027b0274e464f0d0e63c3c39fffffffffff9292aaaabdeaaaaef
  | 0, 1 => 0xfd26ff527cededf5f5e73ffff9fb6dfc90fd4ffffff55fa3fd57ffe38e38ce323c3cccccd6b33335afffdb6fdab9292aaaabdeaaaae0fff4925480bebe4444423bbbbf0fc027f027ca4a4e0e0e7383839fefb4925480ff7d5555423fffff0fc027f027ce4e4f0f0e73c3c39f
  | 0, 2 => 0xfff4925480ffff5555423fffff0fc027f027ce4e4f0f0e73c3c39f924924a92b9292aaaabdc000000492ffff0004949ffff003fffc0c00000000006d6d5555421555510249fc90fd4ff00ff00f83fc03effc027f027ce4e4f0f0e73c3c39f6dbfdb5fd4ff49ff55f83ffffef
  | 0, 3 => 0x924924a92bffffffffffd555510fffffff480ffffffff423fffffc492492500049495555003fffc00492ffffb7f4949ffffbdffffc0fe0027d027c2424e0e0e7303031ffff4925480ffff5555423fffff0b6d4800480ffff5555423fd57f0ffffffffff9292aaaabdeaaaaef
  | 0, 4 => 0x924924a92bffffffffffd555510db6036f02b00ff00ff07c03fc10249fc90fd4db00ff00b83fc02ef49201250000000000000002a800fd24925000eded5555423ffff90fff4925480ffff5555423fffff0249fc90fd4be00ee00f83b803ef6db6db56d400000000002aaaaef
  | 0, 5 => 0xb6dfedafffffffffffffffd57ff9240000000ffff5555421555510fffdb6fdabbebeeeeefffbbbbf0000b6dab7f0000aaaabdc00000f249fc90fd49200aa00b82a802ef03fd80fd831b1b0f0f18c3c3c60ebaffffe327d7dffffd6bffff5eb6dfedafffffffffffffffd57ff
  | 0, 6 => 0xfff6ff56fcb6b6e0e0e73ababffec027b02742424c0c0c6383839fb6d0000fffb6b60000ffc0003f3b4026d027ce4e4f0f0e73c1439f820924a8227d7dffffd69555510db6ffff92bdbdbffffbdffffc0c4926ff50004949f5f5003fffc0ce0023802302424c0c0c6303031a
  | 0, 7 => 0xb6dfedafffdbdbffffbdffd56ef492ffff0000000aaaa002aaa80cb6dfedafffffffffffffffd57fffffdb6fdabffffffffffffffff0eba49254007d7d5555423ffff50b6d0000480b6b600004200003f0fff4925480ffff5555423fffff0fffffff480bebeeeee423bbbbfc
  | 0, 8 => 0x924a0004949ffff001555400e0027d027c2424e0e0e7303031fb6dfedafffbebeeeeefffb913ff82082088223c3cccccd69111110b6dfedafffffffffffffffd57ffefb49254803c3c4444423bbbbf0249924a6d44949ffff0015556e3249fc90fd4ff6dff55fa3fd57ff
  | 0, 9 => 0xa69fe98ff6be3ceeccfebb913ff492ffff0000808eeee003bbb80c924924a92bffffffffffd555510fff492548092920000002aaaae0924924a92bffffffffffd555510fd26ff527cededf5f5e73ffff9fcb2ffff8227d7dffffd6bfffd1cdb6ffff92bffffffffffffffd1c
  | 0, 10 => 0x249fc90fd4be2cee44fa3b913ff249fedafd4ff49fffff83fd57effe4b7fab7ff6f6fafafffc3c39fec027b02742424c0c0c6383839f249fc90fd4ff41ff11f83fc47efdb6ffff92bffffffffffffffd1c924024a02b24b600aa47c000110b6d6ed06fcf6f6f0f0e73e943ff
  | 0, 11 => 0xffffffffffbebeeeeefffbbbbffb6dfedafffff92ffaafdffc03efb6dfedafffb6b6eaeafffa903fffffffffffffffffffffffffffffdb6db6f92bdbdbffffbdffffc00ffffffffffffffffffffffffffffff492548092920000002aaaae0b6dfedafffffffffffffffd57ff
  | 0, 12 => 0x924924a92bbebeeeeeffd111110fff6ff56fcf6f6f0f0e73ebebff000b6dab7f0000aaaabdc00000f492ffff0004949ffff003fffc0cfff4925480ffff5555423fffff0f4027d027ca4a4e0e0e7383039fb6dfedafff9292aaaabdea802ef34dfcd2fddd3c3bb33b96ec46ef
  | 0, 13 => 0xefb49254807d7d5555423fffff0cb2cb2d8227d7dddddd6bfffd10ffffffffffffffffffffffffffffff4925480ffff5555423fffff0fff4925480ffff5555423fffff0efbffbdff6ff7dffddfebffffffe3841044003c3c4444423333350fff4925480ffff5555423fffff0
  | 0, 14 => 0xfffdb6fdabffffffffffffffff0924924a92bffffffffffd555510fc027f027ca4a4e0e0e7383839f6dbfffffd4db49ffffb83fffeefe8027f027c6464f0f0e73c3c31f6db6db56d46d6d5555423ffffffb6dfedafffbebeeeeefffb913ff924924a92bdbdbffffbdd555400
  | 0, 15 => 0x6dbdb6fdab0000aaaabdeaaaae0249fc90fd4ff00ff00f83fc03efffffffffffdbdbffffbdffffeeffe4b7fab7ffffffffffffd7d79f492fdb50004949ff55003fffc0cffffffffff9292aaaabdeaaaaefe92ffff2306d6dffffc63ffff1edb6ffff92bffffffffffffffd1c
  | 1, 0 => 0xfff4925480b6b64040423ababf0fc0b7fa27cacaceeeee7393939ffffffffffffffffffffffffffffffffffffffbebeeeeefffbbbbfffc0b7fa27cededffffe73d7d79ffe4b7fab7fb6b6eaeafff83839f6dbfdb5fd4db49ff55b83fffeef492ffff0004949ffff003fffc0c
  | 1, 1 => 0xffffffffffdbdbffffbdffffeef6dbfdb5fd49200aa00b82aaaaef9242490254ffff555542155551f2496c906d400000000002a802efcb2832d8223c3cccccd6913b910fc027f027ce4e4f0f0e73c3c39fb4026d027ca4a4e0e0e7381039ffff4925480bebe4444423bbbbf0
  | 1, 2 => 0xfe4b7fab7f9292aaaabde82828ffff4925480ffff5555423fffff0ffffffffff9292aaaabdeaaaaeffd26ff527cacace4e4e73bbbb9fb6dfc90fd4bebeee44fa3b913ff6db4925480ff495555403ffffe0fc025b0254e4e4f050e23c3c39fffffffffffdbdbffffbdffffeef
  | 1, 3 => 0x924924a92bffffffffffd555510a69ee98ef63c3cccccd6bb913ffb6dfedafffffffffffffffd57ffa69fedaff6ff7dfffffebfd57ffdb6036f02b00be00ee07c03b810fff6ff56fcfffff5f5e73ffffffb6dfedafffbebeeeeefffb913ffffffffffffb6b6eaeafffababff
  | 1, 4 => 0x492ebad0004949dddd003fffc086db6db56d449495555003fffeefe926ba52306d6dd5d5c63ffff1affffffffffbebeeeeefffbbbbfffc027f027ca4a4e0e0e7383839ffff6ff56fc9292a0a0a52aaaaefebaebade327d7dddddd6bffff5aec027f02746464f0f0c63c3c39f
  | 1, 5 => 0x492ffff0004949ffff003fffc0c249fc90fd4d341bb11b82ec46ef249fc90fd4ff00ff00f83fc03ef6db6db56d400000000002aaaaef000feda0004949ffff003fd540c492ffff0002424aaaa422aaa91cdb6036f02b009200aa05c02a800249ec90ed43c00cc00d03b803ef
  | 1, 6 => 0x924924a92bffffffffffd555510fc0b7fa27cededffffe73d7d79fffffffffff9292aaaabdeaaaaefb6db6dafffb6b6aaaaffc0003ff49201250004141111100046ec00ffffffffffdbdbffffbdffffeefb6d6ed06fcfffff5f5e73fd57fffffdb6fdabffffffffffffffff0
  | 1, 7 => 0xb6dab7f4141bbbbbdc44440fdb6836f82b3cbecceed7d13b9104924925b7f49495555bdffffc03800924a0206d6dffffc61555510b6dfedafffffbeffeeffffd13ffdb6ffff92bbebeeeeefffbbb91c924924a92b9292aaaabdc000000b6dfc90fd4ffffff55fa3fd57ff
  | 1, 8 => 0xb6dfedafffffffffffffffd57ff1c71c731cdc3c33333294cccca5000b6dab7f6d6dffffffd55551f249fc90fd4ff00ff00f83fc03ef492db6f0004949ffff003fffc00fc027f027ce4e4f0f0e73c3c39f492ffff0004949ffff003fffc0cffffffffffbebeeeeefffbbbbff
  | 1, 9 => 0xa280000e3234340000d68000352fff6ba56b0b6b6c0c0c63ababfae38f7def7f3c3ceeeefff33335fefbefbdef63c3cccccd6bbbbbff000000000000000000000000000f3cf3cef3bbebeeeeefff33335a820924a92b3c3ceeeeffd111110fffffff480ffffffff423fffffc
  | 1, 10 => 0xfffffffffff6f6fafafffebebffb6dfedafffffffffffffffd57fffffffbdff6bebeeeccfebbbbbff000000000041411111000444400e38f3cee327d7dffffd6b77775a924024a02b00b600aa07c000010249fc90fd4f600fa00f83e803efa28e288e323c3cccccd6b31135a
  | 1, 11 => 0xebaefbde323c3cccccd6bbbbb5eebaffffe323c3ceeeed6bbbbb5eefbffffff6be3ceeeefebbbbbffa69fedaff6ff7dfffffebfd57ffe38e38ce323c3cccccd6b33335aebae3ade323c3cccccd6b33bb5a924924a92bffffffffffd555510c30e38c8223c3cccccd6b333118
  | 1, 12 => 0x2c2c4444421111110fffffffffffffffffffffffffff6dbfffffd4ff49fffff83ffffeffdb6ff56fce4e4f0f0e73ebebfffc027f027ce4e4f0f0e73c3c39f9248208822bebeccccd69111110ebaffffe327474fafad6bebeb5ee38c30cc223c3cccccd6b333350
  | 1, 13 => 0xfffebadeb2bebeccccd6bbbbbfa249fc90fd4db00ff00b83fc02effc437f237de7e7f3f3ef7c7c79f1041042109c3c33333294444400ebaffff4007d7dffff423ffff5cffffffffffff92ffaafdffeabeffffffffeb2bebeeeeed6bbbbbfeebaffffe321010aaaa94aaaaa4e
  | 1, 14 => 0xfffffffffffffffffffffffffff492ffff02b4949ffff05ffffc0c492ffffb7f4949ffffbdffffc0fdb6036f02b00ff00ff07c03fc10e38f7dee323c3ceeeed6b33335ee38e38ce323c3cccccd6b33335a14500001cd828200002940000a149201250006d6d555542157fd10
  | 1, 15 => 0x492ffff0004949ffff003fffc0c6db6db56d46d6d5555423ffffffffffffffffffffffffffffffffff7de38cfffbebeccccfff3333fb1451c521cdc3c33333294cc44a5f3cf3cef3bfffffffffff77775a249fc90fd4b600ea00f83a803efb6dfe98ff6ffffffddfebfd57ff
  | 2, 0 => 0xf7dffdefffbebeeeeefffbb33ff49201250000000000000002a800249fc90fd4ff6dff55fa3fd57ff924924a92bffffffffffd555510fc027f027ce4e4f0f0e73c3c39ffffffffffffffffffffffffffffffffdb5fd4ffffff55fa3ffffff000000000041411111000444400
  | 2, 1 => 0xb6dfedaffffff6fffaffffd43fffffffffffff6f6fafafffebebff410e38c0002c2ccccc4233331181c70821080c3c31111000cccca02402490254e464f050e23c1439ffffebadeb2ffffddddd6bfffffaefbffffef67d7dffffd6bffffffb4026d027ce4e4f0f0e73c1439f
  | 2, 2 => 0xe38e184e103c3ccc44d2333335a2496c906d4f600f000e03e803effc72ff12fce7e7f1f1e73cfcfbfe38e38c4003c3ccccc423333358db6036f02b00ff00ff07c03fc1003fd805d801b1b0f051803c3c60e00b3ca2306d6dffffc6357571a1040000000c3c31111000444400
  | 2, 3 => 0xffcf7fef7fbebeeeeefffb3b3dfefbfffffff3c3ceeeefffbbbbffb6d0000fffb6b60000ffc0003f36db6db56d400000000002aaaaeffbefffff3bfffffffffffffff5efc027f027ce4e4f0f0e73c3c39f000000000024240000420000110492ffff0006d6dffff423fffd1c
  | 2, 4 => 0xfffffffffffffffffffffffffff14500001cdc3c311112944444a1f3cf3cef3bfffffffffff77775afffebadeb29292888894aaaaaea02d900ad8312120a0a18c000060ffffdb5fd4ffffff55fa3ffffffb49fedaffcffedffffff3fd57ff1861c73109c3c33333294cccc04
  | 2, 5 => 0x492ffff2544949ffff003fffc0fdb6936f92bffffffffffd57fd10db6036502800ff00f507003fc10b6d0000fd4b6b60000fa00003f3000145214d41413333294444405ebafffff7f7d7dfffffffffff5f492ffff0004949ffff003fffc0cfc027f027ce4e4f0f0e73c3c39f
  | 2, 6 => 0xfff6db56d4ffff5555423ffffff6db492548000000000002aaaae0208e080e103c2ccc44d2331135ae00b7dab7f2424eaeafff03031f7df6db57dd82820000296aaaaef4920125000006d005502003fc104926db500049495555003fffc0c6db6db56d400000000002aaaaef
  | 2, 7 => 0xe92ffff2302424eaeac63abab1e6db6db56d441411111002eeeeef00024902540000000000000000f924b6dab7fffffffffffd55551f000924a92b0000aaaabdc000000cb2ffff8223c3ceeeed6bbbb91cfd2ffff27cededffffe73ffff9ffc027fa27fe4e4f0fae7fc3c39f
  | 2, 8 => 0x249fc90fd4be00ee00f83b803efe3841044003c3c444442333335024900006d4242400004200003f3f3c4104400bebe4444423333350e38d34e4007d7dffff423777750e38c30cc223c3cccccd6b3333500c30c310c441411111000cccca5ffaffffe7ebcbceeeef7bbbbbdf
  | 2, 9 => 0x492036f02b000000aa05c02a8006db49254806d6d5555423fffff0fffffffffffffffffffffffffffb6dfed0ffcfffffff5ff3fd57fffc0b7fab7fe4e4fafafffc3c39ffff4925480f6f65050423ebebf014514521cd828222222940000a5a28e288e323c3cccccd6b31135a
  | 2, 10 => 0xfffffffeb2ffffffffd6bfffffeb6dfedafffffffffffffffd57ff820924a8223c3ceeeed69111110e3beb8deb23c3cccccd6b3b3b7afff4925480ffff5555423fffff0e38e3cee3b3c3ccceed7f33335a90026d027ce4e4f0f0e7141411ffdb4925480ffed5555423fffff0
  | 2, 11 => 0x820a288a323c3cccccd6911111aedb6fb56f42424c0c0c63ababfffbefffff3bbebeeeeefffbbbb5e924924a92bffffffffffd555510249fc906d44900ff00003fc02ef924b6dab7f9292aaaabdc00000ffffffffffffffffffffffffffff49201250000000000000002a800
  | 2, 12 => 0xfbee3efe3b3cbecceed7f33bb5a000b6da0000000aaaa00000000cfc027f027ce5e5f1f1e73c7c79ffc025b0254e4e45050423c3c39f249fc90fd4ff49ff55f83fd57efe3863846303434c0c0c6323235aebadb6fc227d7dffffd6bffff50249fc90fd4ff6dff55fa3fd57ff
  | 2, 13 => 0xb6d0000eb2b6b60000d680003f2ffffffffffd3d3bbbbbdeeeeeefe38e38ce323c3cccccd6b33335ab6dfc90fd4ff92ff00f83fc03ef000000000000000000000000000ffffffffffbebeeeeefffbbbbfffff4925480ffff5555423fffff0492ffff14d4949ffff297fffc0d
  | 2, 14 => 0x3fd80fd831b1b0f0f18c3c3c601c71863189c3c33333294cccca0ffffffffffffffffffffffffffffe4b7fab7ffffffffffffd7d79f000000000049491515000545400e38e38cf7f3c3cccccfff33335b00000000002c2c4444421111110db6036f02b00db00ff05c03fc00
  | 2, 15 => 0x6d6d5555421555510b6dfc90fffffb6ff00ffffc03fffffffffeb2ffffffffd6bfffffe000900a90309090f0f18c14140016d0000dcf9292000039c0000e1efb6db56d43c3c4444423bbbbff03f4805d831212000018c282860249fc90fd4fe00fe00f83f803ef
  | 3, 0 => 0x924924a92bff92ffaafdd5401001450000bff82820000bdc0000a3eba49254003c3c4444423bbbb50fffebadeb2ffffddddd6bfffffafff4925480ffff5555423fffff000000000006d6d5555421555510000900a90300000a0a18c000000db6ffff92b9292aaaabdeaaa80c
  | 3, 1 => 0x492ffff92b4949ffffbdffffc0ce38e38ce323c3cccccd6b33335ab6dfc90fd49292aa00b82a802ef2496c906d4ff005500403fc03effff6ff56fcbebee4e4e73bbbbff249fc90fd4ff09ff05f83fc17effbefffff3bfffffffffffffff5e249fc90fd4ff24ff00fa3fc03ff
  | 3, 2 => 0xb6dab7f0000aaaabdc00000f820b6dab7f3c3ceeeeffd11111ffff4925480ffff5555423fffff02496c906d400000000002a802efe1063842302c2cc4c4c6333331a820924a0007d7dffff421555510fc027f027cededf5f5e73d7d79ffe4b7fab7fbebeeeeefff93939f
  | 3, 3 => 0xb6dfedafd4fffffffffa3fd57ffefb4925480ff7d5555423fffff0145b6dabff8282aaaabdc0000af000924a900ff49fffff81555500492db6f0004949ffff003fffc00fc027f027ce4e4f0f0e73c3c39fffffffffffbebeeeeefffbbbbfffd227f527ce4e4f0f0e73c3eb9f
  | 3, 4 => 0x924924a92bffffffffffd555510fffcb2dca2bebeccccd6bbbbbf0efbebadeb23c3cccccd6bbbbbfae38f7def7f3c3ceeeefff33335f1450000080828200000000000a034d00007dd828200002940002e3000000000041411111000444400fff6ff56fcfffff5f5e73ffffff
  | 3, 5 => 0x249fedafffff00ffaafdffc03ef01b480548000000000000282860ebafdb5e107d7dff55d23ffff5efe427f027cfffff5f5e73d7d79fb6dfedaffff6f6fafafffe943ffffffffffffd3d3bbbbbdeeeeeefdb6012502b00b6000007c02a810db6036f02b00f600fa07c03e810
  | 3, 6 => 0xfffffffffffffffffffffffffffe38e38ce323c3cccccd6b33335afc027f027cededf5f5e73d7d79f0000000b7f00000000bdc000003ffffffffff9292aaaabdeaaaaef6db6db56d400000000002aaaaef924924a92bb6b6eaeaffd010110e38f3cef3b3c3ceeeefff33335a
  | 3, 7 => 0x492ffff0004949ffff003fffc0ce3841044007d7d5555423777750249fc90fd4be00ee00f83b803efffffffffffb6b6aaaaffeaaabffe38e38ce327d7dddddd6b77775a9249000900ffffff55fa1555510249fc90fd4ff00ff00f83fc03ef34dfcd2fddffc3ff33f97fc47ef
  | 3, 8 => 0x249fedafd4db49ffffb83fd56ef924924a92bffffffffffd555510104000010982820000294000000492ffff0006d6dffff423fffd1c000000000049495555001555400ebaffff4003c3ceeee423bbbb5ca28e080e103c3ccc44d2331135ab402490254e4e4f050e23c1439f
  | 3, 9 => 0xe38e38ce323d3dcdcdd6b37375ac30c30c8223c3cccccd6b333110a28000040034340000420000350fffffffffffffffffffffffffffe00a3882302c2cccccc6313131a492ffff0004949ffff003fffc0c249fc90fd49200aa00b82a802ef03fd80fd831a1a0e0e18c383860
  | 3, 10 => 0xe3861846103c3c444442333335aebaffffe327d7dffffd6bffff5ee38e79ce763c3cccccd6b33335ff3ce38ce32bebeccccd6b33335aebaffffe327d7dffffd6bffff5e82000000003c3c4444421111110efbefbdef63c3cccccd6bbbbbff492ffff9034949ffff18ffffc0c
  | 3, 11 => 0x1c71c731cdc3c33333294cccca51c70c311cd828200002948888a5ffffffffff9292aaaabdeaaaaef5d7ffff080cbcbffff003fffcacfffffffffffffffffffffffffff249fc90fd4ff00ff00f83fc03ef0000000000414111110004444006dbfffffd49200aaaab82aaaaef
  | 3, 12 => 0xb6d0000fffb6b60000ffc0003f32496c906d4e400f000e03e803efe3de38cfb33e3eccccdef33337afff4925480ffff5555423fffff0cb249250007d7d5555423fffd10596ffff109cbcbffff297fffc0c249fc90fd4ff00ff00f83fc03eff3cd34ed2bbebeeeeefff333350
  | 3, 13 => 0x924924a92bbebeeeeeffd11111003fd80fd831b1b0f0f18c3c3c60ffffbeffbbbebeeeeefffbbbbfab6d0000dabb6b60000ffc0003f0e38e38ce323c3cccccd6b33335a82082088227d7dddddd69555510fd2ffff27cacaceeeee73bbbb9f000b6dab7f6d6dffffffd55551f
  | 3, 14 => 0xa28fedae327d7dffffd6bfd575ee20a388a323434c8c8d6b03031afffffffffffffffffffffffffffe38e38ce323c3cccccd6b33335a1c71c311c4c3c33311280cccca5ffffffffffffbeffeefffffbbfffffffffffffffffffffffffffff249fc90fd4ff00ff00f83fc03ef
  | 3, 15 => 0xeba6ff56307d7df5f5c63ffff5e000000000000000000000000000ff627ff27fe4f6f0fae7fc3eb9f492492500049495555003fffc0024900006d4000000000000002e3ffffdb5fd4bebeee44fa3bbbbff000000000041411111000444400b6d00006fcb6b60000e700003f3
  | 4, 0 => 0xb6dab7f0000aaaabdc00000fb6d0000fffb6b60000ffc0003f3249fc90fd49200aa00b82a802ef01b4805480090905050003c3c60ebaffffe327d7dffffd6bffff5e6dbfffffff0000aaaabdeaaaaeffff4925480dbdb5555003fffee002dd80ad831b1b0f0f18c3c1460
  | 4, 1 => 0xe38ffdee327d7dffffd6bff775eb6dfedafffffdbfffffdffd57effe427f027cf6f6f0f0e73c3c39fdb6ffff000dbdbffff003fffc0cdb64925000dbdb5555003fffc009240000000bebe444442111111082082088223c3cccccd69111110fffffffffffffffffffffffffff
  | 4, 2 => 0xe79e38cef63c3cccccd6b3333fb82082088223c3cccccd6911111082000000007d7d55554215555106dbffff6d44949ffff003fffeef4926db500000000000002aaa80ce3841044003c3c4444423333350ea0b7faa327d7dffffd6bd7d71ef3cf3cef3b9292aaaabde22224a
  | 4, 3 => 0x924924a92bffffffffffd55551000000000006d6d5555421555510e38f38ef333c3ccecedef33335a00024902540000000000000000f1c71c731cdc3c33333294cccca51c71c73080c3c33333000cccca4249fedafd49200aaaab82a802ef924924a92bf6f6fafaffd414110
  | 4, 4 => 0xfdb6ff56fce4e4f0f0e73ebebfff24b3cab3bb6b6eaeafff03031a249fc9afd7ff00ff0af8ffc03ef492492500049495555003fffc00ffffffffff9292aaaabdeaaaaef000b6dab7f0000aaaabdc00000f900924a028ededffffe71555510fffeffdefebebeececf7bbbbbff
  | 4, 5 => 0x924000002b00b6000007c000010249fedafffff00ffaafdffc03ef0c30c310c4000000000008888a5fd2ffff27c8080aaaaa52aaaa8ffffffff6fcffffffffe73fffffffdbffffffcffedffffff3ffffffe79ff9cff6ff3cffccfebff33ff924000092bb6b60000ffc000110
  | 4, 6 => 0xb6d0000fff92920000bdc0002e3fffdb6f480ffffffff423fffff0efbffffff6ff7dfffffebffffff000024a02b000000aa05c0000000000000000006d0055020015410fc9fff0ffcffe4fff0ff3ffc3ffe38e38ce327d7dddddd6b77775adb6db6f92bffffffffffffffd10
  | 4, 7 => 0xf3ce38ce32ffffddddd6b77775afe40120000ffff5555423d7d790fc0b7fab7fe4e4fafafffc3c39fffffffffffdbdbffffbdffffeeffffffffffffffffffffffffffffff6ffffb7ffffffffffffffff9ffff4925480ff925500403feabe0db64925000ffff5555423fffd10
  | 4, 8 => 0xdb6ffff92bffffffffffffffd1c02d0000d831212000018c000060ffffff5ffcfffffff5ff3ffffff9248208822ffffddddd69555510f7dffdeffffffffffffffff77fffffffff480dbdbffff003fffeecffffbeffbbffffffffffffffffa000000000009090505000141400
  | 4, 9 => 0x145214d00002222294000005f3c4104400ffff5555423777750ffaffffe7efdfdfffff7bffffdffffffbdff6ffffffddfebfffffffffffffffffffffffffffffffff9240240028fffff5f5e71555510fffffffffffff6fffafffffebfffffffff4809292aaaa002aaaaec
  | 4, 10 => 0x6dbfffffd4ff00ffaaf83feabef9240000000929200000000000006dbfdb5fd4ff00ff00f83feabefffffffffd4fffffffffa3ffffffffffffffffffffffffffffffffffffffffdabffffffffffffffffcfd2ffff27ce4e4fafae73ebeb9ffffffff480ffffffff423fffffc
  | 4, 11 => 0xffffdb5fd49292aa00b82aaaaeffffffffffffefefefeffffbfbffffffffffffffdbfffffdfffffef924924a000ffffffff421555510fedfffaffffffffffffffffd7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb6ffff000ffffffff423fffd1c
  | 4, 12 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdb5fd4ff92ff00f83feabef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 611 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 611 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 611 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 611 then wireAt i else 0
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
  | 5 => 1
  | 6 => 142
  | 7 => 1044
  | 8 => 676
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd8d390af
  | 6, 0 => 0x709620cc6f3694be6c8ac5956c7f18436b4d8280654fd4b06489f5e16301468f60a0e3a35f8409ae5ea46c3d5970f9a458b976ee584305915772cbb052f63e955045a2854fc08e324ec45ac74e0507784db4dc5e4878206e47bbb5f446667cb54599817a41c3ee01408f186f3fc1c4743bca9f2735a4075735503b34354e207334e98e9f34b7c600343736b132fbce5e32b1c2e8316b9a392ff112752eb47a502d6a8743298175052407db7323fac34c22e2a5b3226c1c4420acc3ff205506d31dffcd751cb0fdef1beb46b71ba9fd6119b6677a184ee5ed17a4ec2914993e861454941c0ab296ec077fe6a605da0f780516426104e9857201954e920100b666
  | 6, 1 => 0xeaa342ade8c1f5dbe6642b5fe38d6443e06417c9dbd89dc3d9b35ab1d9b18e65d8f9859ed8d18655d3619092d2b7980ad23b298ed1c74e34cff15572c9726a6dc89932d6c8519a10c80af92dc7ae77d8c6f9422dc40e01fdc31f33f3bfad1b1bbf06ea5fbedce13abe805fe5bd52def2bcdf51e0b661a0a3b4064413b2fb9901b1a2873db1183b3aae4b25bead2f28fca970daf8a959a536a7529c7da39e86e1a23b1f34a0fbc7249bda56029ba615049b52a0209b40a8cf9a706eee981e022997ec637e968010aa942ed1b9932ba7cd930080e792d654e092c7fbc090eb8a8f8fc7b5f7874740ef7ff382cf7b34caad743fe7a97346579c72507ff0723a3698
  | 6, 2 => 0xfee9c474fd917531fd307a53fced076bfb2d709bf6a89aa5f6a40b10f5e7ea8ff52de24af36e94b8f1ff58a8f02ccc3aefd3bf56ece86cd5
  | 7, 0 => 0x12244500120d0f3e1184775f10fe772e10e7060f10d8fc0c1090d4930e9bbe830cbe7aec0c51f0e90c3f7a660c3670f10b9cd77b0b802fe30b6f40850b1cf3e20a6e173a0a61ec200a439f390a16b86a09a9e516098867910909518d09085715090035de08c240fe085d631f0854b334080ed28007f001d1076ca8b5074ec019074862a9073101d6072f7f9a06e1b52406d02214069ee05906702c4b062261d5061fa53005da0f7805adbcb605809f57057d9fd9051f44d704f27c6e04c274a204bc78390406ef93039d8bc8036d905c030285c302f837d302862a770285c8da0231ddb801f2ab5901c0a2e70186079700e3454100df4cef00ddacaa00957acb
  | 7, 1 => 0x2165feb721377e6e20e5525020d7c66920cdd00120bf63c920b904b82086e9f020452ef72014f6c61f49f7551f4709081f3d62c71e3428821e12f9cd1df150721d5ce7251d3650a61cf51ab41ceb37d71cbc460c1cadccc41bf5e1041be5404a1bcad3701bbca6341b61e0a31b5765041b37b0251ae869901abab8251a74c35919f6988819a3b79719574436193520121931313f18fa936918be3e00182d10ee17fc2e0c17d0b1b8175808f017115e6916f60d7916d9da46165ad6cc160187df15e7beba154ba2b4153fddbe152a4a5f14e84c7414c20e4a149d58781499daaf13b644a213b0044512f79db51297dbf8126ee6ee124f981e12373fbc12344f22
  | 7, 2 => 0x32607e9c320b3f6d31ddb2e431d426d330e893b330d324b630be6335309f5c533061e1e030166e86300dcf042f97392e2e44bd4a2d9ecf902d964cd22d8fa4172d2583f22cd3970b2c76e7bc2c25ca3b2c0bc31d2ba205482b9b32122b6264c42af239c12a9d14172a3f643f29acf089290bafe228eb3d4b28d519c928a985ec2899f5ac2891e9e22823bbeb27658a052755dd072730c36526c4124826921873268b5817265d765726360693260f2fa5259602d12592bbe8252081eb24f5ea6824a81ff22472386924510b1c23f4142323d66c0123c3d3e6236221852341c0f2231151c222ee679722db000a22776461221d0249220049b521fca9e321fc0c0b
  | 7, 3 => 0x3f565a033ef10a453ea6761b3e9ab4e33e9706b43e5784fc3e1573a43e06d4c33da1925e3d7fd1de3d79f0be3d77c3503d41f7523cf65e7f3ccbed2f3c799cf33be97a793bdd40a63bdc04213b7246d03b71b4d33b56b80b3ad32eb03abf5c353aa6996f3a6e72be3a6dfa2b3a5a8dcf3a2e21c83a0ea20039c351b339b58883399a680e393e2975390fc926390a1faa38e40d9c3798d1393786d8fd373c43c536f204e136e9b4de36b87602367e9fd2362e5c243621d650362166ce360e644d35d2ac5935971c86352c5bc135179ab535001e8d34fe19b3347febe2342ef2dd33ac98ca338ca3333386d2de3347b6d532c021e832b0d2f132958d9432698501
  | 7, 4 => 0x5091884c4f794c924f3dc68f4f2eb7bd4f2366ae4ebd87044e6f646e4e6d26c04e2918924e062f8e4deb8f024dd8066a4d9dd3c94d8ff10f4d5727714cbfb1264cafc42b4c87408b4c22658c4c1372e34bc22b444bb054c54b96cca04b49022a4b01ae4b4ae07b7b4adab48d4ad4bf8d4ac5b9a74ac1297b4abd17144a1e2fb049880388495d7fa148eba98648e27d6448d1af4748a074f0481ce8154817cd9f47d0da8747bbb5f447b2381747227eea470492d146d50fe24640145345f9c48844e89d0944a53e48449cab7f446036eb43e7c84943dcf02d43c02be143beafb743bbe51b42aed54d420439e5412b806d4128b85840b0f8cf4062af31405f465d
  | 7, 5 => 0x61109d0b6107235260c7496560b4ef9f607aee0f5fe8db155fd8f5d75f58cc9f5f57bf115e7eeda35e5e75555e588f0c5ded0e415d2a089a5d2738d75d1cc4d15cde37275cbb1baa5c84c4a85c45c1fc5c37febe5c35b7855c13339a5bf34b495be9bf4c5bd210fe5bc1c96e5bbbe13e5b5bdba75b24f6d95af9d14a5ac5551e5a9ace705a659f515a25d2055991bd9f58909817585f81d5582e95fb57de8da957070c4f56b3e7e0569d4a9c564a25305644c5d0563cbfc7562a450e56156b0c55e5f96d55919f6c5578dbed551bf51d5517ad0b54edeb3854a677995476faa353fc49d053f4d42853d69f4a53b5266e51b27c0b517586c751755fe351133db9
  | 7, 6 => 0x737b8eb1736600f47347d38f7340ec5073405c567318b3507266aeab7265fc27717cb6c0709007b36f61bd9c6f14064c6eccc5766ec677196e7efb006e623f736e0f47026df22b9e6def1a866d9299316d3864836cf6ca2c6cf5228b6cf2dada6c895a616c85ab036b93c19d6b7413c26b71051d6aef6af069df908669cebe9e68c27bcd6889e07368825ff8683442a46811d691679e9220679d2e7c678c0c9067886c8366cbbb60662ec62465d8a34865cee4de65a071736599a71c658549d7655ad61764f452d764e4a61b64e1c7856451957a6401096263e0daa363902cd5630f399962ccf2c462c37339629bc29f6201cc4d61dfb50661c4ca09612b9dd1
  | 7, 7 => 0x832734518320314982b9ab55820e257e81c60dd4816145a28159c9f080ab232d809a223980761e0080199cab7ff077797f7740317f6df7947f6643967f16c98d7ed72b9e7e93545f7e36f1407e1a41d17e0913087df9ddbe7d8139827d6c15fc7d58310d7d4e079d7d3460b47d2cd0197cf9946c7caa47f77b51cb1e7b4e4f277b4e07a07b3c6fc47b32f8117a10cb80796ca7a07964f55f7929a61478d1f4b4784311967830c90277dab3ce7780824677210dc9770121de76b79a6b763e52c076382ba3761b003275ae762f759330d2758df98c7567283f754a76b3753cd87c751a0d7c74fcac3d748abf9d746f70fc743fe7a97429f33473d834ca73991b2e
  | 7, 8 => 0x9041c92b8fe4f7088faa386b8f9568fc8f212ce38f15c2b78f0e14ce8eef412e8eec82708ed7b53c8ea617348e5935b78e112fb38deb1aab8dafcf868da15e9c8d6196138d5841f38d40570f8d31ab898d2a907c8ce575f98cd57b3f8cbb457b8ca089dc8c95051f8c2801cb8bc23f968b313f378adc37258a6c67b38a45159489a81592896d434e896c9c9e8949df09893e637788718ff187e6404787cb4005879cb8be878099b38735070086e56b8786d79ddc86c4cffe8698f625868e90528676cf71860495ee85eba8d1858bc6a5857d0f57857a9b8085325e8684c8a231846045eb842f58ea841b593183bda70983b5fb248395fa12837178e8836a6438
  | 7, 9 => 0xa21e5207a21bb82fa1d88848a17419bfa12d1aaea11191f4a0ef45dfa0ea9daaa07761cba01d40449fe8fbb19fdbda659f473ef19f34cacf9f28fb8b9ef5815a9ee8402f9ee672889ee33ce79e937c8b9e57715f9dede79d9dbfc3e49d2794039d1eedb49cb6c4159cacdeca9c542b6c9be8896a9a9a9c9d9a3a2cdd99ffa31e99eba472999e74a49995b958996acc79993fbe53993a630598fa0e4498ede31198c009e398a1d40c981e022997ee712497acbdb19752cf4796a41741969f2afe966adc719631d63d95faf2c595dcf3a8957ed42b9537d78c939604c3933652cc93023c1b9126458f9117501e9113a2ba90faa97290e33b3890bacec99095af5d
  | 7, 10 => 0xb4c678f3b4ac0da2b3dc40a1b398956eb374fb76b350a29bb34acaf8b2de4f3db29efa65b2547671b2470776b1e2dbb3b1ce4cccb18dea06b0f9b8a0b0c2fb64b096b845b03607c1aefb7690aec80526ae59e497ae46bcf3ae42d19aad71511cac928002ac52b293ac013418abb50135aba94887ab8d39dcab658904ab53afa1ab51ddd3aafc1242aafa63baaad8b033aa7b3ef3aa5ff9dca9cf8fa6a9c4022ca9b9bcbfa95aa311a84c7657a7f0e008a6f39fdfa6daaecca6b9f95aa6b3d68ea6340c05a616e4bfa6076445a5efcd55a596f8baa56db6dba4d3afe8a4cde5cda411b0a7a357bc29a31ddd0da2ed63c6a2d1f228a2d128c4a2c013dda2410fa2
  | 7, 11 => 0xc1c84de9c19e8ce4c19019f2c1878328c1816788c1609695c1275bc5c11c134cc0db97f3c0ad224fc03e47a5c03691f8bff9f808bf9eb5febf42b562bf198673bdb67b22bdb64b1ebdb05b7abda6d551bd816734bd57b953bd49aed6bd3a3532bd339cbebd0e6ebebc62989dbc193fb4bbb0548ebb8d5eefbb4a70cabb33d263bab69fccba7e2584ba2a447dba1b9cc9b9c5edefb9a197a3b99d2edcb98de3f4b9012b50b89f86c5b89cf869b89c9b0fb8407714b7f02d8fb7a1f54db7a087e6b78e6097b777c4cfb7599c14b754e947b739b4d9b6cbfd99b699b24fb697b0b6b678c9cab5f12616b5d6b45db5a4d64fb5a40fa5b57cd63cb55c4863b5582c3e
  | 7, 12 => 0xd4149cced3bef083d3beedddd3885ee8d303e4a1d17678aed14ba1afd12d17d1d02833bacf8fac33cf1008b0cefdb9a1ceca382dce30afc8ce229952ce143b7dcdd53e1bcdd1fc9ccdb430fbcd8e717ccd679067cd413f46cd3d5fe9cd09af41ccf611f9cc478247cc08da81cbc0b069cb503a95ca82e4d1c9ebfcccc9e741a6c9544dabc8a1fef6c8863ca7c8755623c818d4cec7f61b65c76de763c660c04bc646d81fc639282cc61e73d1c5fba838c5f95e5cc5c05a0ac4d7cbf0c4a4259ec49aaf2bc45af3f8c439c78cc40e01fdc3b5201bc3a8c66bc3a503cdc3418c63c31dbbbfc2cff149c2c98d13c28f84f6c24e5a2fc21db6f2c219e298c1ef4465
  | 7, 13 => 0xe02ea024e0277a65e01c9ac7dff0c459dfc005fcdf4da885df0df2f6deaa51e0de842ec3de6f68a2de5dd1ffdda7b50cdda0e3cbdd1950dedd0386cadce9916adc9f5b07dc730046dc61a627dc475d5cdc2535d0dc1e7956dc16dd87dbef145fdb8828b0db6325dcdb57c61adb2d4183db126aabdac1a11dda9b2f8cda7d8061da7580f9da706628da208f12da05f54ed9c766add9c529f5d9bea2ced953f517d92f797bd8c49050d8c02ba6d8726130d84cc917d7c9d0fdd7b78622d7547389d739dc77d73385e9d72631afd6ecf6dfd6cee20ad66d17e9d66be02dd6377cd4d633f60ad5dce761d5db0910d53e2f9dd52267b9d4e71ac7d4a27a0dd43ff3dc
  | 7, 14 => 0xeefdf988eee682d4eee00fa6ee9f484bee9ac4e2ee5db8d9ee5c41c7ee587d50ee39fae2ee0f2c2aedaa811fed7f06a7ed143264ed10be9eed102bc6ecdf4bdaecd6a87fec84cd3dec649995ebf2933debbf6fd7ebba85faeb7388ebeb5b6847eaf3ab7dead7139aeab87239ea7e5a58e9a35f3de9615dc4e95d0352e92c52d1e8d49d57e8b96856e888e5d8e857d366e7ed8c62e73c13c8e641f7dae5eb0704e5cf861ae55f3bdfe520ea3ce51bf545e519b546e4ff495fe4d8d7a5e4802607e406020be3e840e8e3d9d697e3ae8bf7e38db4d9e3540c96e2bad37ce2acace3e2326e0de2269ec9e17ae10ae179f19de154300ae13c4d92e123dac1e0cf0ae9
  | 7, 15 => 0xfbdf11d5fbc7885bfbb3eaeffb97cd91fb7b65c8fb449628fb2d709bfb28c0b0faf72a31faa06856fa82cad5fa0eb0fff9fde3c6f9b23920f986b781f97bbcf7f8b10098f88b93dff87247fdf8230059f76ac41ff72a3f4ff724aca4f719cb24f70c3badf6819ca5f64e45d9f5fc8564f5a8419df55daa45f559bdaaf55976bbf4a87c20f494a606f48935bff473714bf406f4ecf3ebb465f3e928d1f3cf99bdf3c09ea2f39be306f383f695f3643e79f342bbfbf330b8e6f2d5091bf2cf9289f2c921e4f270447af264f621f22eb883f22a66b7f1ff58a8f1f919cef1558e16f0f93e04f0efa983f0dd1ef9f0af8180f0980234f05528faef9277bbef7bc3b0
  | 7, 16 => 0xffe094c3ffd52eb8ff6babe3ff54216aff3f7254fefc7330fed01455feb05e48fe189a75fde618fefdde9c9bfdd56a8efdacc1effd576461fd3f6a72fd0dbf9cfcef2995fc744411fc4a3acdfc09642e
  | 8, 0 => 0x13741cbf136fccfe12dcf80212859ef011f56dd811f2fca411aa665d1133706110fb98ac100ddd370fd78a7a0fc3b1df0f8b0a810f3fa5900f3808bd0f1efb710f0eb80d0ebf39420e6e27760e0815b50dc84fe20d7d6c860ce9471e0c773f860c61d3620c51f0e90c0d30c80bfe0a830bb540450a944c7d0a7084620a39349c098434f408f35af2089092cb088e2d480833f08107db97c807c4f17b074f5184069910f8068a02260611f02b05dedabf0542e9eb053879fc052a6dd704f8aa7204d9263804c063540449746d03b7b653036a1861034fb32f029f3d03025d084f02364b0c017be39a0149a9e5011ae94c0109c30d00e34df100ddf2a300274461
  | 8, 1 => 0x2dbc729b2d8692982d85324f2d616a342cb507312c1b908a2b6edaf12b44983c2aa02e0c2a709c152a4383fa29c14690298a64c92946da2728c93b4a281f543527b71d742770017725c7729b2592bbe8254a64ef24ebbc02248ae7172406283b23d66c0123c8f7f12386ef392337f35b22e9472922a83ace227957f722628db6224ab55921d1e5fa21bca959213adaef20e98c79209f67771f233dd11f150aab1dedaf2f1da0ad9c1cca14431c726da01c4f9d401c4397801b7a5e6c1b23c1681afe2ed51aea0a4d194af0fa18f6971718668b0217beeb921795e89716bebe4f165c071915ecdf7b15d593211526407d149d5878143b447a13f1825713753dcd
  | 8, 2 => 0x4601619d455186bb44fac76444bce07c44474d2343baff444328eb014319324343007ac441ce8a6741a5e6104127055140fbaa51404f1c0b404bf1993ff68f7c3f2081f13ef803273eaffdf93e95daab3e26646d3dd5d1c13dd234a33d79f0be3d5b38783d4653de3d421e443cecc7523caadeff3c82caf53c4fa8a53b772aa23ac240543a5d6d8d3a4ff25939c157c739b588833958a0f338e13390378e462f375cae6736b8da2f36a4a3bc36703f8936650291360b263135758c3a353ad8eb34f24128346eef69343d60ba32f7a62632ebe777327bf05331f62cad31caa44b315793513061e1e02efa42272eaf12402e5ad0f42e4d59812e1d54c32dc2dfc4
  | 8, 3 => 0x60800df66068b1075faa0f485f0070025efb95e65dfdfb1f5df314645d9313835d2578a05d17cb925c4f4d0e5c0969285b642e405abc8ed05ab1743c5aa50f235a718fc25a04d7e259e10fc759ae262458d9d417586cdc5d5843cc1457897d1857273c3757071c3856f6dacc563eb4525628883b54e7127f54acda40549491a2547a381d5459f5dc544945c95408293353a138d552d9dbb35288adbf5169f3c25146eedb4f47666b4ee79c974ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d4d1ae64d1f0d0a4c976bcf4c197ce34b8bd0864b53c2cf4b4f885c4b1a6c94498803884979bcf248f2133348729a87475dbbe84732c7a14719203d46710d20
  | 8, 4 => 0x7583527675799391756a51b37506df3b744b2fc67432ac4a73f5bfea73d8428573c806ee723112c271e3484c716e180b70c409cc709f29e0703826c06ff842d26fe334a96ecbe70b6dc9ac696d9071996ce1db266c3fb0cc6c2af9786be59fe46bdfc9916aa615616a49ed7c6992b6f7698745fb696c7d4d69299735687be4eb686b79bd67fd978d67faecc9679d2e7c67226952670c27f9668492776673a3f3661c891c65ac0cb865a9e55465a07173658d4dec657e3cb1653f8376650d018564bf7039640b0b2163e72fb763e0daa36379968f632cf89862fdb38362e4a82462df2e22628e8b8f61ef8f4561acaf40616e6cfb611f4c956119ebcc60e28372
  | 8, 5 => 0x8d6196138cac0e998c564a1f8bd5dd3d8bbd1c568af104c3896c9c9e890870db87d44ae6879cb8be878bfb7786ca8c4985e9baae85618e7785096e75848e7339847d64f5847427a6845f52cd84515c6283a7510f838f1173834f786382d244e08269d1828245fc6c81a96b4a8166b81281474735813494a080f867438065600a8059a2527fd0a08c7fb76cb07f3218677eb1fcf27e66cd0b7e1a41d17e1902957df89e587ddf8e827d7af2fe7cd1c3137c5139427ba151157b9511f57b4906297b42f7367b34b1e67b0689127a7d51517a73dcc579f78750796de2c778e8b0d5789c2ad677666fac775fe21d76f5200b769239d8763fb6b17610422375846a72
  | 8, 6 => 0xa7b45779a787170ba6c36e48a58c2264a4df6420a4bc5e18a493f4f9a46f7ccda381d7eaa34e479da31aba40a1f93924a11191f4a0879d3aa02f27be9fe86e8d9fabd1cf9f796eda9f665d639e937c8b9e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9c2db8489be8037b9af4a6149a6fb1559a24df759a1f044199e605dd99b0d3c29980045f980b978697ac1cb9971576b396d0746a96c7ac3d95f6170295dafd7595a5e4029575775e9510fdda94964da393ed392e93676f2d92e0a5cc92b76c1d926d21cf92271bc39222e770913f15cc90bdf75290af3f808f532f108f15c2b78f07ff298e8a72468e6174548dbd45de8dbb17a38d8d8c8c8d705020
  | 8, 7 => 0xc188a4c0c13ca045bf932072bf203be4bf043721beaa9bedbe46a967be137c31bde04f65bd678d02bd29a123bca839f7bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebafd5248bac7e909ba9d028bba6412eaba5dd02cba304ae5b94a71c2b91526ddb8fca74cb89f86c5b7304f88b6d8d75bb6b87180b68da774b5f3d32ab3f98d29b398956eb359fd8cb30751c1b2fefee4b2f317fab288bb04b1c03c6db12b8a76b0def860b0ba412eaf18598aaec60e88ae42d19aad59fbe6ad2b887fac905a35ac6a2aeaac0707d9ac03c689aba80171ab8343f3ab658904aa57ed2baa179779a9dcb0daa87d0737a873edcca854886da8249728a7d6ccb2a7b6a8d1
  | 8, 8 => 0xd8a178c2d8a058a1d70629ebd6d9413cd6d774dfd5a17579d58cc4afd56e1b5dd56ac50dd53e2f9dd4faffb6d4950c5cd399d939d3360f72d2f20251d2ef6187d2ef3c3dd2cc32a8d292fa8ed0a58c92d0a04b2cd037d80ccf3c511ccf2bfc21cf1e1ca8ce88a557cd2c68a3cd221a8ccd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbf52518cbf453a8cbc2a3a1cb4cccc0cb078035caff024acacc134fc9eba3e0c9544dabc8d4d1d4c88e04d1c7b2b977c78ef939c6ff1725c6b13515c6961c3bc666052ec665ab70c5b466f5c56e85b2c4fea445c439c78cc401c7bcc3c94e1ec35c2706c31a71ffc319c056c2838668c1c961a3c1c2c016c1a17268
  | 8, 9 => 0xf2d2750bf284aa95f2721ab8f2355aabf1b3c92ff1714c2bf110d2ecf0cb414af0ca0198f0c94cbfef56e089edd61869ed4cb68ced407379ecdca221ebbf6fd7eb94363ceb693e5beb5d2db6ea52f08fe9c11186e9b49d18e98d012ee945017fe90c618ae7919837e7484ecae71ca81ee6ede709e682d354e642a797e605e7c2e5b9d19ce4f1973be4c69a9de48b24f7e42de242e39c45fae2b31bb3e2699555e1daa23be1b418c1e18cd7c5e1693461e10884fde052c65fe02ff8c6dfdc66f4df752a01df14aed6de745541ddcd7784ddcd5c28dd4e61d9dcdb46dbdccf8335dcae7700dbcd82d2db22e5a3dadfddefda3e4308d9d7a6ccd9d02d79d9ce1a0c
  | 8, 10 => 0xff4ee851ff42f187feb4916afe2600bafdcbb131fdae81a5fc519ce6fc481500fbfa4a8afbb07c3ffba4bd59fb97cd91fb8c9ad2fb7f6cb6fb10db2cfad91c3efa8ae9a3fa551912fa15893bf98822def98187cef9305a69f76ac41ff6ba45b7f6b1a46cf6775773f65a6128f6288c93f5fca222f5e2e823f589f083f50052a3f4d53b27f4063ffcf3f7ad9df3481209
  | 9, 0 => 0xfbb07c3ff98822decd087d4bbe137c31b2f317faac905a35aa179779a31aba409222e7707b9511f56992b6f7586cdc5d475dbbe83f2081f1343d60ba2eaf1240227957f715d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1c4304c8300
  | 6, 0 => 0x8000000000400609904000000000001001b0429018000004040400000000040000084101000000908080000040404000010820200000000010000060880800000284040000020202001601520300000000008000000000800000000020000084101000004008080000040404000000c202000000e10100000030808000021040400000142020000000001000b00a90180000040404000001c2020000000002
  | 6, 1 => 0x4208080000048404002c02a40600000021010000008080800000404040000024202000000000100000080808004031480c000001c2020000006101000000808080000040404000000000400000801010010042100800c432080c000000c202001601520300000000008005805480c00000000020000006101000000000100184304800000000000400000c110100000000008000000000800001822020000000001
  | 6, 2 => 0x608808000004840400000042020000010101000000000100000028404000000000200000021010000000001000000284040000000004001601520300000030808000000840400000000040000000001001906210180000000004000010020200000841010000000001001843048000000000004000000e10100000000008004031480c000001420200000000010000000000800000000040000024202000000a101
  | 6, 3 => 0x100000304404000000000200610c1200000006088080084200804000000000400000000000000000001000000000040000000004000000e10100000400808000000000400000000020000000002000000808080000000004000001c20200000000020000007080800000000040000000004000000e1010000008080800000384040000000004000000a101000b00a9018005805480c00000142020026440203
  | 6, 4 => 0x4000000000200000000008000000000800000000020000000001000000808080000028404004010840200000c110100000000008000000840400000000020000084101
  | 7, 0 => 0xc2020000000004000000000080000038404000000c2060000081103000000308080000000004000000000200000401030000000001800000404040000000000000000a10300000000000000015040000000000020000000001000000000080000000010000001c2060000000001000006088080000000004000000000800000c110100000030818005805480c00000000000000081103
  | 7, 1 => 0x18000002840400002002060000006101000006008180000150400000018820600000000010000000000000000184000000000002000000a10000000000000000000001000000000020000084101000000b0800000002840400001082020000084101000000000200000048400000000000200000121010000000001800003204000000000008000000e101000008208180000058400000000000400000c8100
  | 7, 2 => 0x2000002104040000000008000000610000000000018000000000c0000102206000000e101000000808080000028400000000000200001001030000000002000000000040000014202000000210100000000020000030440400000000020000000004000000000080000058400000000000200000c810000000000010000000000000000000000000000004000000108180000000010000001c2060000000000
  | 7, 3 => 0x420808000004840c0000000000000000000300000000000000010040c000000c202000000000400000640800000005840c0000000002000000000400000000018000000001000000a820000000000040000000000000000000040000024202000000a103000000108080000000004000001c2060000012101000000000200000028404000002a20600000c1101000000000000000000010000001c2020000000001
  | 7, 4 => 0x80000018404002001c40600000000000000060880800000284000000024202000010110000000000010000005840c0000000004000000000000000000010000000000c000002a206000000610300000408818000032040000000000080000000003000000000080000000000000000000000000000040000007081800000084040000020202000000a101000000000200000000000000020a2000000016100
  | 7, 5 => 0x80000028400000000c2000000000001000000908180000000004000002420600000c810000000000018000000000400000000040000000001000000000180000000004000002c20000000000040000000000800000000100000180206000000000100000050808000000000400000000020000016100001322010180000028400000020a20000000000040000060880800003044040000014206000000a101
  | 7, 6 => 0x10000019020000000c010300000608808000003840000000042020000084101000006088080000000000000019020600000121010000003080000000000100000000002000000000200000000010000040040c00001902060000000000000000308080000000004000001c20000000000010000003080000000000100000102206000000000000000000008000005840c00000202020000000002
  | 7, 7 => 0x508000000304400000000000800000161030000060081800000484040000000002000000000100000090800000000000000000000000000084101000000508080000058400000010820200000541000000007080000000000100000014202000000000400000608808000000000400000000020000000003000006408000000040404000001c20200000c810300000608808000000000800000000060000000000
  | 7, 8 => 0x4000002c2000000040103000000b08000000150400000000420200000c8103000000b080000000000040000000002000000000100000030800001210080c00001002020000000001000002a0800000000001000000000000000006101000002a0800005805480c0000000002000000000100000000000000000000400000000060000000000000000708080000048404000002c2000000015103
  | 7, 9 => 0x4208080000000004000001c200000000a100000000000080000000010000008020600000c810300000090818000002840c0000000008000000a1010000000000800000000040000000002000000e100000000508080000000004000000000200000c1101000000000080000000010000010820200000000040000005080000000000040000190200000000a100000000908080000028400000001c2020000000004
  | 7, 10 => 0x9080000000000100000024202000000e1000000000000800000000100000000008000001610000000000008000000000800001082020000012100001b04090180000040404000000000000000000010000009081800001504000000020202000001610000000000008000000000400000000020000000004000000000180000000000000000c200000000e101000000000080000028400000020a2000000000001
  | 7, 11 => 0x308000000000004000002c200000000a10100000420808000002840c0000000006000000000000000070818000000000400000000000000105100000000000100000210404000000000000000c010300000000010000000000400000000060000002103000006408000000000000000002a206000000e1010000000002000003204000000024202000008110300000050800000030440400000042020000000000
  | 7, 12 => 0x8288000000000000000002a206000000610100000608808000000000c000000000600000401030000003080800000384000000000008000000210100000000000000000000c000000000200000c8100000000000180000058400000001c2060000000001000004208080000040404000000000000000000010000000000800000000000000004206000008410100000000020000030440400000142020000000001
  | 7, 13 => 0x800002104040000000002000000000000000000008000003840c00ca880406000000e1000000000000000000000100000000008000000000100000030818000010040800001022060000000001000000a8818000000000c00000242000000000002000002a0800000000000000000802060000000004000000708080000000000000001420200000c110100000090800000000000400000000020000000004
  | 7, 14 => 0x30808000000000000000242060000010101000000000200000040404000001420600000000010000009080000000000100000190200000000e10300000000008000041440000001082020000016100000000708080000048404000002c2060000002101000000000200000000008000000c206000000000400000000008000020440c00000000080000000004000000000080000210404000000000200000c1101
  | 7, 15 => 0x50808000000000400000000060000000004000000708000000000010000000c20200000151030000000002000000384040000000004000000000100000030800000040040c000001c202000000000100000000000000040040c000000000600000000000000009081800000484040000000008000000210100000640818000004840400001902060000000001000000000200000304404000020a200000000a101
  | 7, 16 => 0x40000000000000000000200000000000000005840c000000c2000000040103000000000000000000000000000000200000061000000000000800000000100000000008000000a10000000000010000000000400002002060000000004000000908000000000010000001c2000000101100000000000000000000004000002020200000c810000000000008000004840c0000182202000000e103
  | 7, 17 => 0x50800000000000c0000000000000000a101000000000100000000004000000c2020000016103000000000000000000004000020a200000000000400000000020000000000c0000000002000000e1000000000000000000184040000182202000000000100000080808000032040c0000000000000008410100000070800000005440c000020a20000000000010000000002000000000100000000000000000e101
  | 7, 18 => 0x70800000032040000001822020010105203000000000080000008404000020a2000000000004000000000080000000000000000000200000841010000000000000000284000000190206000000000300000420808000004840c00000000020000000001000000000200000000008000019020000000101010000082880000000000000000024200000001210100000090818000000000400000000040000054100
  | 7, 19 => 0x2a0800000004840c000001c2020000006101000006088080000000000002018a4060000010101000000908000000304404000020a20000000061000000000002000000404040000000004000000a10100000000000000001840400000000020000000000000000000180000018404000000000800000c1100000000508000000000004000020a20000000161000000000001800000484000000000000000000e101
  | 7, 20 => 0x908000000304404000000420600000000000000000000800000000000000000008000000e1000000000002000000000040000000002000000a103000006008180000000004000010820200000c8100000008288000000000010000002c2000000000004000000708000000000000000002420200000000020000003081800002104040000024202000000000200080641018000000000800000000020000000000
  | 7, 21 => 0x2000000484040000000004000000000100000408818000004040400000000000000012100000000000200000000000000019020000000c81030000082880000000000040000180206000001010100000420808000001840000000000040000000004000000000080000038404000000000200000c01030000000000000000484000000000002000000000100000420808000000001000000000000000000004
  | 7, 22 => 0x608808000003840c00000000080000000001000b00a9018000000000c00000000000000000000000008008180000000000000002420000000121000000000001000002104040000014206000000000000000000020000002840c0000000000000000000200000090808000010040c000000000800000c81000000007080000000384000000000002000000000400000000008000000000400000000020000000002
  | 7, 23 => 0x2000001004080000000002000000000400000000000000002840c000000c20200000000010000000000800000384040000000008000000000000000000020000000000000000802060000012103000000b081800000000000000000008000000e10100000030818000000000c0000080206000000000100000408818000000840400000042020000040103000000a8818000000000400001822020000000001
  | 7, 24 => 0x180000000004000010820200000121000000000001000000000080000190200000000000100000000008000000840c000001c2020016015203000000000100000000010000000000000000000030000082880000000284000000000000000000000100000000008000005440c00001902060000016103000004208080000000010000001420200000c11010000000002000000284040000000002000000a103
  | 7, 25 => 0x20000003840c000010820200000000010000008080800000184040000182202000000000400000010808000005440c000000000600000c1101000000000200000000004000020020600000061010000000002000000000040000000000001000a203000000b0818000003840c000002c2000000105100000000000000000000008000020a200000000000000000000000000000000000001902000000000001
  | 7, 26 => 0x80000000010000002c20000000c810300000050808000005840c00000202020000105100000000908180000000010000000c206000008110300000070808000000000000000000020000000001000000000200000000004000002c2060000012101000000000200000000004000002a20600000541000000001080800000000040000202200000000000300000000008000032040c000002420000000c8100
  | 7, 27 => 0x708080000000010000002420200000101010000009081800000000040000000002001601520300000608808000000000c0000182202000001210100000000020000000000400000142000000015103000000508180000210404000000000200160152030000000002000000000000000000008000000a1010000000001000002104040000000008000000000100000000000005805480c00000000080000000004
  | 7, 28 => 0x180000000008000000000000000000040000005080800000484040000108202000000000200000000018000000001000000000020000006100000000000080000414400000000000800000841010000000000800000084040000024202000000000400000000010001610080c00000000080000006101000000108080000000008000001c20200000c8100000000508000000000000000001c200000000e101
  | 7, 29 => 0x18000000000c00000a8200000000000400000000020000000000000000042060000000004000006088000000000008000000000800000000020000064080000000000100000000004000008110300000030808000000001000001822020000012103000000000000000304404000000000200000000000000064081800000384000000000002000008510300000050808000040040c00000802060000105100
  | 7, 30 => 0x50800000003840400000202020000000000000000000000000000010000000420600000000000000001080800000000040000100202000001010100000030808000015040000000000040000000001000000b0800000004840c000002c20600000c810300000050800000000000400000000040000000003000000b08000000000000000002c200000000a1000000000002000c032080c00000000020000000002
  | 7, 31 => 0x64080000000000040000000006000000000000000000018000021040400000000020000000000000000000200000038404000002c20000000c810300000000000000000000c0000000008000000a101000000708000000000004000002420200000000010000000000000000000000000000002000001610000000000018000000000c0000004202000008410100000600818000000000400000000080000105100
  | 7, 32 => 0x6408000000048400000000000000000000020000005080800000284000000000002000000000200000640818000000000000000000000000084101000000000080000000008000002420600000000000000000000000003204000000000002000000a101
  | 8, 0 => 0x1800000000000000000002000005410000000000008000000000c00000000000000000000000000708000000028400000000000000000000030000000002000000000000000182202000000000100000000008000000000c0000000006000000000300000828800000000000c000000000200000000000000000000800003204000000080206000000e101000008288000000000000000000c200000000a103
  | 8, 1 => 0x9080800003044000000000000000000000400000000008000000000c000000c202000000000100000000020000000000c000000000200000000000000008080800000000040000000000000000000000000070800000000000c000010220600000000030000000000800000000040000200206000001610000000000000000000000c0000000002000000e10100000000018000000000400000000020000000001
  | 8, 2 => 0x8000030440400000000060000000001000000a881800000184040000000008000000000300000000018000000000400000000000000000001000000b0800000000000c0000000002000000000300000000008000000000000000000080000000001000002a0800000003840c0000000002000000000000000000018000005840c0000000000000000000100000000008000004840c00000000020000000000
  | 8, 3 => 0x20000000001000006088080000000000000000000800000000030000000000000000484000000000002000000e10000000000000000000000c0000000004000000000000000000008000004840400000000020000000003000000908000000000000000019020600000061000000000000800000000100000020202000000000100000000020000000000c00000000060000084101
  | 8, 4 => 0x8000000000c00000000080000000001000000000000000000010000000420600000000010000000000000000000040000000000000001210300000090808000005840c0000000000000000000000000000018000030040c000000000200000000000000000000000000404040000000002000000000400000000020000000000c0000000002000000000300000000018000000000000000000080000000001
  | 8, 5 => 0x828800000000000c0000000006000000000000000200818000000000000000000020000000000000000000180000000004000000000200000000010000000001800000384000000000002000000000300000000008000000000000001902000000000003000000000080000000000000000000600000000000000000001800000000040000000008000000000100000000000000000000c00001902000000000001
  | 8, 6 => 0x50800000000000c000000000800001051000000000000000000000100000004202000000000300000070800000002840c0000000002000000000200000000000000000000c00000000080000000004000000000080000018404000001c206000000000100000030800000032040c000000000200000811030000000000000000000000000000002000001210000000000018000000000400000000060000000001
  | 8, 7 => 0x21040400000042060000012100000000808080000000010000000000400000000000000000000800002104040000000000000010010300000030800000003840c0000000008000000000400000000000000000000400000000020000000003000000000200000000000000001420200000c81030000000001800000000040000000006000000000300000000020000000000400000000080000000004
  | 8, 8 => 0x18000000000c0000108202000000000300000000020000002840000000042020000000000000000000200000000004000000000800000000030000001080000000000100000000000000001610300000000008000000000c000002a2060000000000000000000000000008400000000000000000121010000000000000000000000000000008000000000000000000008000003840000000000060000000000
  | 8, 9 => 0x84040000000002000000000400000000008000000000c0000000002000000000000000000018000001840c0000102206000000000100000000000000000000400001902060000012100000000000180000000008000000000600000000000000000002000000284040000000002000000000300000010818000000000000000000000000000003000000000180000028400000020a2000000000000
  | 8, 10 => 0x80000048400000020a200000001610000000000008000001840c0000000000000008110300000000000000000000000000000060000016100000000000080000000008000000000000000541000000000000000000284040000000000000000000100000000018000010040c0000024206000005410000000090808000000000c0000000008000000e10100000000008000000001000000142060000000001
  | 8, 11 => 0x10000000000000000161030000000000000000384040000000000000000000300000030808000000000000000000020000000000000000000180000000010000000000600000021030000000000000000000000000000002000000000000000000008000030040c0000000002000010010300000000018000002840c0000000008000000000100000640800000000001000000142020000000000
  | 8, 12 => 0x808080000000000000002c20600000c110100000030818000000000000001022060000000004000000000080000000004000000000800000000000000000000800000000040000080206000000000100000030808000032040c00000000040000000000000000000080000008400000020a200000000000100000000008000040040c0000000002000000000000000000000000000000400000000020000000002
  | 8, 13 => 0x50808000000000c0000004206000000000000000000018000000000c000002020200000c810000000000008000032040c00000000000000002101000000000000000414400000000000800000000010000000000800000000040000000006000000000000000000018000000000c0000000000000001210100000090818000000000400000a8200000000a10300000000020000000000c0000000006000000e101
  | 8, 14 => 0x40000000008000001510300000000018000000000000000000020000000000000000000180000000004000002c206000000000000000000000000000000400000aa20600000000000000000001800000000040000000002000000a100000006088080000000010000000000000000c010300000000008000003840c00000242020000000003000000b0800000000840000000000000000100103
  | 8, 15 => 0x428818000000001000000000020000000000000000000180000000000000000c2000000000000000002a080000000000040000014206000000000000000000018000000000400000000080000006100000000000200000320400000000000800000c11010000000001800000000040000080206000000610300000000020000020440c0000000000000000000300000000008000000000c00001802060000000003
  | 8, 16 => 0x80000320400000000000200000000000000001080000000000040000000000000000000000000800818000000000c0000000000000001210300000000008000000000c0000000002000000000100000000000000010040c000001c20200000000000000000000800000000040000000000000000e100000000000180000000004000000000200000000000000000000000000584000000000006000000e100
  | 8, 17 => 0x2840c000000000000000000000000000000800000000040000000000000000e10100000640818000000000c0000000000000000000200000000000000000000000001082020000000000000000b081800000000040000000000000000e1030000000001800000000000000180206000000a1000000000000800000000100000000000000000000000000000008000000000000000000000000000003
  | 8, 18 => 0x508000000058400000000000800000000030000000000000000000100000024200000000a10100000010800000000001000000000000000000001000002a080000000484000000000008000000000400000000000000010040c00000000000000000001000000000000000000004000001c2060000000000000000108080000320400000000c2020000000001000000308000000000004000002a2060000000000
  | 8, 19 => 0x1080000000000000000000000000000000100000000018000030040c0000000000000000000300000000008000000000400000242060000000000000000508080000000004000000000000000000000000000000800000000040000000006000000000000000010818000000001000000000080000000003000000000200000008404000000000200000c110100000420808000000000400000000020000015103
  | 8, 20 => 0x308180000018404000002a206000000610300000408818000000000c0000000000000000000000000090818000005840000002022000000000001000000000080000000010000000000200000000010000000000800000000100000000000000000000400000050800000000000400000000080000000000000000000180000210404000001c206000000000100000000000000000000000000000000000000001
  | 8, 21 => 0x80000000010000002a2060000000001
  | 9, 0 => 0xc00000000020000000001000000000080000000000000000000600000000010000000000000000000000000000000000000000300000000000000000000c0000000002000000000100000000018000000000c00000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 326 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 326 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1734 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 1728 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1734 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848)))))) (range_split (range_split (range_split (range_split (range_split z7_864 (range_split z7_880 z7_896)) (range_split z7_912 (range_split z7_928 z7_944))) (range_split (range_split z7_960 (range_split z7_976 z7_992)) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split (range_split z7_1120 z7_1136) (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280))))) (range_split (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))) (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 z7_1504)))) (range_split (range_split (range_split z7_1520 (range_split z7_1536 z7_1552)) (range_split (range_split z7_1568 z7_1584) (range_split z7_1600 z7_1616))) (range_split (range_split z7_1632 (range_split z7_1648 z7_1664)) (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)))))))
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
private theorem z8_800 : ∀ i, 800 ≤ i → i < 809 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 800 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 809 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))))) (range_split (range_split (range_split (range_split z8_400 (range_split z8_416 z8_432)) (range_split z8_448 (range_split z8_464 z8_480))) (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592)))) (range_split (range_split (range_split z8_608 (range_split z8_624 z8_640)) (range_split z8_656 (range_split z8_672 z8_688))) (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 46 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 46 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920920030904813313565592125440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100616__k11_aux

theorem PEqualNP.Outside.V_meta_100616__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920030904813313565592125440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920920030904813313565592125440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100616__k11_aux.upper, PEqualNP.Outside.V_meta_100616__k11_aux.lower⟩
