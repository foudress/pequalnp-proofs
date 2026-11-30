import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_112819__k11_aux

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
def goal_94 : Nat := 0xfcc00000fcc000000000000000000000fcc00000fcc000000000000000000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffff00cc0000000000000000000000ffffff00cc0000000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00f00000000000000000000000ffffff00f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffa0a0c0c000000000000000000000ffffa0a0c0c000000000000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffa0f00000000000000000000000ffffffa0f00000000000000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffff00fcc000000000000000000000ffffff00fcc000000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffa0fcc000000000000000000000ffffffa0fcc000000000000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(22, 86), (26, 90), (28, 92), (30, 94), (70, 86), (74, 90), (76, 92), (78, 94), (82, 86), (82, 90), (84, 86), (84, 92), (88, 90), (88, 92)]
def r1sG : List Nat := [22, 26, 28, 30, 70, 74, 76, 78, 82, 82, 84, 84, 88, 88]
def r2sG : List Nat := [86, 90, 92, 94, 86, 90, 92, 94, 86, 90, 86, 92, 90, 92]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [92712646498902]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x43afdd08
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa8000000000002aaa8000555555550000000000000000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555500000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x568c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0xfc3fff0c3b8cdd0eeff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffebbaddd5eeffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

namespace S_119
def pairsG : List (Nat × Nat) := [(22, 86), (23, 87), (37, 101), (39, 103), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (69, 101), (70, 86), (71, 87), (71, 103), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117), (96, 112), (97, 101), (97, 113), (98, 114), (99, 103), (99, 115), (100, 101), (100, 116), (102, 103), (102, 118)]
def r1sG : List Nat := [22, 23, 37, 39, 48, 49, 50, 51, 52, 53, 54, 55, 69, 70, 71, 71, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 96, 97, 97, 98, 99, 99, 100, 100, 102, 102]
def r2sG : List Nat := [86, 87, 101, 103, 112, 113, 114, 115, 116, 117, 118, 119, 101, 86, 87, 103, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117, 112, 101, 113, 114, 103, 115, 101, 116, 103, 118]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [109209331258992, 91566075375702, 109157992001637]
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(28, 92), (29, 93), (37, 101), (40, 104), (41, 105), (44, 108), (45, 109), (48, 112), (49, 113), (52, 116), (53, 117), (56, 120), (57, 121), (60, 124), (61, 125), (69, 101), (72, 104), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (100, 101), (100, 108), (100, 116)]
def r1sG : List Nat := [28, 29, 37, 40, 41, 44, 45, 48, 49, 52, 53, 56, 57, 60, 61, 69, 72, 73, 76, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 97, 97, 97, 100, 100, 100]
def r2sG : List Nat := [92, 93, 101, 104, 105, 108, 109, 112, 113, 116, 117, 120, 121, 124, 125, 101, 104, 105, 92, 108, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 104, 112, 101, 105, 113, 101, 108, 116]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [93790835599452, 106984839604325, 110279012476264, 107018998602864, 107036312689768]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x932e1b746b67b74727c49da7
  | 6, 0 => 0xce189fc0abc55a29ab927ca78b63455073bf584e51458ca5159f1e9e0437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000030203020302030203020302030203020cccccccccccccccc00000000000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc022222222222222222222222222222222cccccccc0000000000000000000000030303030303030300000000000000000
  | 0, 1 => 0xcccccccc00000000cccccccc000000000000000333333333333333300cc00cc00cc00cc00cc00cc00cc00cc3030303030303030303030303030303cccc8888cccc8888cccc8888cccc888b3003300330033000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33330000333300000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x392185743655432105
  | 6, 0, 0 => 0x4392f564392516e7439267492d567432c5674325067b4395674925a6
  | 7, 0, 0 => 0x7439256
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
  | 0, 0 => 0xff00007ffc000c3ce467ffffff800000ffc07f8300f03f787b1cccb2d556ff00000000e00f3c8000
  | 0, 1 => 0xffff80030000007fffff0fc087841ff0c319981cfff2ffd700f03f0000e00f3ce66700ffc00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffaaebfffc645d3ce467ffffffffff92ffd47f8349f53f787b3cccb2d556ffaaebfffce45f3ce667
  | 0, 1 => 0x551400030000000000b60ac087841ba0c31998befff6ffd749f53f787be45f3ce66792ffd47f83
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50aed23dd2aa938d875c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
def pairsG : List (Nat × Nat) := [(22, 86), (26, 90), (28, 92), (30, 94), (40, 104), (42, 106), (44, 108), (46, 110), (48, 112), (50, 114), (52, 116), (54, 118), (56, 120), (58, 122), (60, 124), (62, 126), (70, 86), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (96, 104), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118)]
def r1sG : List Nat := [22, 26, 28, 30, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 82, 84, 84, 84, 88, 88, 88, 96, 96, 98, 98, 100, 100, 102, 102]
def r2sG : List Nat := [86, 90, 92, 94, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 86, 104, 90, 106, 92, 108, 94, 110, 112, 86, 90, 114, 86, 92, 116, 90, 92, 120, 104, 112, 106, 114, 108, 116, 110, 118]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [92712646498902, 90599354820720, 90496679569498, 112486608826472, 112486575140968, 92798377683056, 92695702825052]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 27
  | 6 => 98
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x24c0d875
  | 5, 0 => 0xffa7efc0fc38a582f61ce105e199d510ce8280c3bb6c588dae029481ab1934b2a18f3f4e7bbadaf1770f016b664e3c395c5009af5903e1cc53a5b55a525a10bd4c7122fa4527048f419e96653e069270387cf77e35da405b2da085732907d6e91fa1f1931311f5511270f44a
  | 6, 0 => 0x814a83e98091dd52803ff3de7bebb8af7bbf91bd791e31d4721a0e6b71d5635470e476ec6d8128256c4bc8626ae6b5da69a9113f6554d6105de930955a0c8e93572f81a655b4e5c35370c2775204903b4d54fdfa4b190a204900c2cb47d0e34d477d69c94683e52e437cc8c942ebe1393a9f44d43960d27e37c11af0370740df35b0a3a63376c0a4321fc6b131a0173130d29d682f2285752ded25b22cc3c19827fab098262e042b233de51b2208855820b6c2f51fd30ae51ef64d291e7f40b419862d161756431316aba0df139df4ce11c6723c10878fbf0bd32a630b71c0cb0b71a2b90794ed70065f8dad055a1b15052925b20474f488045555b7025151a7
  | 6, 1 => 0xfb022fcef61ce105f14685faef1d8f74ee5d262be0d02338d776293dd55e1032d53f521ed2f2f7e6cfcc128cbae43b3bb4ef6a46b07a5041b03bfec1affe837bafdfe764abe7c392aaddd24fa83a19d8a419e321a355d3969c47d34598d6b35a953eaf659482782b941b813090ea743690e8d0e18fb514738e2ce43a8870eb7684e287de817553a1
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66c9dcc0d1c4b9451aa6db65159f0900429eb586be9ea5623e77c76deb6b3ea21163fab46e635d6ed1606222845cca1e8f4d54fdfa4900c2cb47cb630845cf79b544996c48407e18383b20f4e13960d27e34e3af23313480692cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111100001111000011110000111100002aaa80002aaa8000000000000000000055005500550055000000000000000000aaaaaaaa88880000aaaaaaaa8888000155540001414000015554000141400002a802a802a802a802a802a802a802a8055555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aaaaaaaaaaaaaaaaab414141414141414000000000000000000002aaa80002aaaaaaaaaaaaaaaaaaad5555555000000000000000000000000aa000000aa000000aa000000aa00000111111111111111111111111111111112aaaaa802aaaaa80000000000000000055555555000000005555555500000000
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b11111111111111100000000000000002aaa80002aaa80002a8000002a80000000000000555555550000000055555555a0a00000a0a00000000000000000000155555555414141400000000000000002aaaaaaaa82828282aaaaaaaa828282855550000555500005555000055550000
  | 0, 3 => 0xaaaa0000aaaa0000aaaa0000aaaa00000000000000015555555555555554888888888888888888888888888888880000000050505050000000005050505aaaaaaaa88888888000000000000000001540154015401540154015401540156aaaaaaa800000002aaa80000000000055005500550055005500000055000000
  | 0, 4 => 0xa0a00000a0a00000a0a00000a0a0000155555555555555555554000155540002a802a802a802a80220022002200220044445555444455554444555544445555a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaab55540001555400014140000141400002aaa80002aaa80002aaa80000000000050505555505055555050555550505555
  | 0, 5 => 0x2222222222222222000000000000000155555555555555555401540154015402aaaaaaaa82800002aaaaaaaa828000044444444444444445555555555555555aaaa000088880000aaaa00008888000154015401540154015401540000000002aaaaaaaa22222222aaaaaaaa222222255555555444444445555555500000000
  | 0, 6 => 0xaa00aa00aa000000aa00aa00aa00000000015554000155540000000000000002aaaaaaa800000002aaaaaaaaaaaaaaa91110000111100001111000011110000aaaaaaaaaaaa0000000000000000000155540001555400015555555555555556aaaaa802aaaaa802aaaaa802aaaaa8055005500550055005555555555555555
  | 0, 7 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa0155554141555541415555414155554142a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a55555555555555555555555500000000aa88aa88aa88aa88aa88aa88aa88aa895555555555555555414141414141414002a802a802a802a800000000000000000000000555555550000000000000000
  | 0, 8 => 0x55555555555500005555555555550000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x10045120aa441900201438a2814228814142135104051208a0450c0a39440202180291102828450e2860508a4050c083940870c302a8f101c505510282841ca340871431440b0e284a880e182845
  | 5, 0, 1 => 0x1c51a181546880e2822880e282845320438a0aa04517181544100248b288301c50551028b8508a4008c1c5944150e28228114302935
  | 6, 0, 0 => 0x438a181544100e18d006467841002298407147c00462004517003184010e8850061084087140184014028f80610043863e018f08200439d6104009d003988010e500166104008a38018410021c01b6104008714258401145c0056
  | 6, 0, 1 => 0x10415810e018407146800561041507140194882005380650208010e018f08201c51a6104051a00398801145ca006100438a0a118410029c01663c20087147d8401147c00e61098087141584100e29280622208013a018410021d2006
  | 6, 0, 2 => 0x10400a73a0184100e1800461a2008714018087147ca006100438a00158410021c02f63c208010e2984105c1c5046104038a0a1188882028d0065a2080114018807146800c6222008a3e0184100e28004658208010e018087147c00c6
  | 6, 0, 3 => 0x201c50018118410021c533610045000a398f08200450e66420087140188010e1800c610c458714018407140028461e2080714018f08201c50461040500083988010e286056100438600158f0820043866201c51a28019808201c5006
  | 6, 0, 4 => 0x10045000a4d84010e28036610045173e019a90021c5006201c5140011888802280056021c50018158f11104008a6200438628018f10021c50c6104008768018801140060e660784100e2984100274b806222080a00118f08021c5056
  | 6, 0, 5 => 0x1040c07140184010e28f806104051700119488200400e66a788010e29841002007166101c51a3e0184012a1c5006104038a00e588010e28038610400a70c0184106e1c5006021c51400158410145cd00664784010e298f10021c5146
  | 6, 0, 6 => 0x104038a340180080e282845
  | 7, 0, 0 => 0x4441002280300200438a00318008021c5000ac00f08200438a60020801140073087c400871401c41002f438a00e208010e28f80752208010e280380104038a00119e08200438a00e00410021c300610400871468038820ec0871401c41002e838a00e00410021c5006
  | 7, 0, 1 => 0x4100e28d0060020087147c034010400871401c008200451700c78410021c5007104008b0e28038820b80871401c410021c5000aefc410021c5007004008714500308200438a0011c426200438a00e21890021c5007
  | 8, 0, 0 => 0x410021c5006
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
  | 0, 0 => 0xf01c3c73334000e00aa0b00ffc0000000380fe0000ff03803ffec007000ff0d00e03fbc3fbffffff0000
  | 0, 1 => 0xff1fc07ffffc070f10000ff003fffffffc0000000000e0003c03b300ecdaaab00ffff80003fc0000fff0
  | 0, 2 => 0xfe3c38cccb300ecd000000ffc03c03803ffff000f001c0000003fc70f10000ff1c3c7fff403ff00ff0f
  | 0, 3 => 0xff003fc03c0000000ffff33fc4c95550038f0e0002ff03b340003fc7f010f01ff00003fc000380fef00e
  | 0, 4 => 0x1c0033037ffffffff0f00e03fa82abfc0effaafbf01c3c7fffc03ff00cc0d00ffc03fc03fc70ffccfd
  | 0, 5 => 0x33fc4c80003fffffff0feff1c003fff7300ecdffff0003803fc2c0380fef0f0ff03b37ffeffc0ecdfff0
  | 0, 6 => 0xe0003c3fbfc00ff0000ff00003fffc03f1005504ffffc00000003ff00ffff00ffffbfffc0380feffff
  | 0, 7 => 0xffe03fbfffbc3fff1ffcffc1fbf7bbbffffffffff0cce3bffebffffffffcccdff1fc04000003ffff0000
  | 0, 8 => 0x3ffff00ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf05cbc73336209e45aa0baaffd57fc3d57a4fef0feffb7fbfffeeab7b51ff0d55e93fbc3fbffffffffff
  | 0, 1 => 0xaa16c043c07c172f1cccd55002a803c3fe49aafff000e9153c03b309ecdaaabffffffffffffe49aafff0
  | 0, 2 => 0xfa3438cccb309ecdaaabaaffd57fc3c01b655000fa05c9473037ff7bfbfffdffdefeffff6abff55ff0f
  | 0, 3 => 0x55002a803c0000000000033d84c955500084040002ffb7fbfffeea85b010f01ff926abffc157a4fef0fe
  | 0, 4 => 0xa05c9473037ffffffffff55e93fbc3fb749eefaafbf05cbc73336abff55ff0faaffd57fc3fd572fbccfd
  | 0, 5 => 0x33d84c95553ffffffffffffdefeffff7309ecdaaabaab7d17fc2d57a4fef0feffb7fbfffeffedfeffffb
  | 0, 6 => 0x55e93fbc3f95400aa00f0ff926abffc08b61105504ffffffffffeabff55ff0fffffffffffd57a4fef0fe
  | 0, 7 => 0xfffb7fbfffbebfff5ffcffc7fbf7bbbfffffffffffddefbffebffffffffffffaa16c043c0401b655000f
  | 0, 8 => 0x3ffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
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
  | 5 => 6
  | 6 => 38
  | 7 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd804597f95670df96507e27659587bb91d7e678d19862d16
  | 6, 0 => 0xf966e2b4e6641d04cf097fc5cbfa0de6c9dcc0d1c0e5ddb8b6213bcdae5a0ed7a84bd3efa44baa91990ca5d28eac80a877c76deb74da41bc726941796c6c48bf6806fd8b60c25906606222845cca1e8f59c88df74d2160bd4b8d866247cb63084541cdfd3f664de43238b51c313480692c0bc92f28dd5a3c24ddc6891f376cbd1c041e2e154a00fa14e06d2410cc2e1b017a20cc0114de3f
  | 7, 0 => 0xcaad8994be7047f6afb03a38a95904f991edaff860b05f565f4485972faee1db2ebb9d35112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x218200d010068080340401a0200d0100
  | 6, 0 => 0x100000000008000000000200000b404000000200000000000000000000400001000010000040000400000000008000080000400002000000000040000400000000010000000000000000
  | 6, 1 => 0x2000008000080000200000
  | 7, 0 => 0x2000000000000000000002000010000080000400002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 27 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 27 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 29 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 29 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(22, 86), (23, 87), (26, 90), (27, 91), (28, 92), (29, 93), (30, 94), (31, 95), (37, 101), (39, 103), (40, 104), (41, 105), (42, 106), (43, 107), (44, 108), (45, 109), (46, 110), (47, 111), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 118), (55, 119), (56, 120), (57, 121), (58, 122), (59, 123), (60, 124), (61, 125), (62, 126), (63, 127), (69, 101), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118)]
def r1sG : List Nat := [22, 23, 26, 27, 28, 29, 30, 31, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 96, 96, 97, 97, 97, 98, 98, 99, 99, 99, 100, 100, 100, 102, 102, 102]
def r2sG : List Nat := [86, 87, 90, 91, 92, 93, 94, 95, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 101, 86, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121, 104, 112, 101, 105, 113, 106, 114, 103, 107, 115, 101, 108, 116, 103, 110, 118]
def mpG : Nat := 0xffffffffffffffffffffff
def pool6G : List Nat := [98214449272410, 109209465478256, 92712663341910, 109175172132968, 112486625666408, 112508335910998, 93799509420124, 97196441036144, 109192452794469, 107019032483440, 98223274682460, 93816469871190, 109192351740005, 109209464760432, 91600484460634, 109235234564208, 91600435245654, 112533870243944, 93799507716188, 90599371269488]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 49
  | 6 => 786
  | 7 => 2267
  | 8 => 827
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc135ae0f84e1f28f1c90c41ee739231e79246f6cadd249bc8562efac5457d5cc361d09cbf82a13bbee80c88b7f50176b7ea56a3b7e8a9a2b62c0adeb5f06cafadcce8e1a1f86eb29c91bb69968771cd9607e6a29523ea2190f70ba87d9ec2cb775b405d74dfad9d6be249bf669d5f4e662beec363e8ee3956364d024bff87b74644ef07461bb9cb4537bd4a3fd3902e3d2a7dbf319aa5e127cf115d23efe1fc1c5797641c55ea631b66e8f11a5dad7012edff9c0af7da510798a602077508fe00fefc2a
  | 6, 0 => 0xf16fb550ecc7aac0ec930df0e85ff850e47d33e0e009ba00dfdc9e40dc952420db140450da480290d5782a40c68f2af0c4eb0900bb430b00b99b5e90b64b9640afd79a90a839d970a49c28b0a2f024c0a129fdb0a08416309ecde4309d210e409a55b300984466e0937657f08c6adfd0889c34e086cc881085a0ad2084cc215077eb0bd077d03bc077a4a7806e8a88606bf438a06af88a606addba50656a3c005d1ff92059d3dee056fc1130511407d0509e3ff0502718a04eff18a047c4d10047949ec0453b61d03a7b3c70239c64c01dccffe01c6b55201b1e652012f0ede011a79b40113618a00f178b600efcbb500bf39b2004ab1aa001e6fae0016d040
  | 6, 1 => 0x20f695542092ea8d205b0cc420595fc32033376c1fddef0d1fbe02a51fab44f61f9024971f8dc9211e6f21541e6122d01e457b8b1da5d55e1d6ad3151d39b2ff1d1310e81cb05c211c6dda3d1bd325c51b10891b1b09a1551ad65ae31a90d5fc1a7c48b81a53137c1a5272321a42277d19fbb5d41975e40f196f16fb196d69fa18fe1a4818c8a44c1849ce951845a4751843f77417f6bf5a17e6ffa4164bba811553285d14820ea5140ae9df13f9e9c213764706133f0e0d133cc4eb1338bb24132b21a812f8242c12f7a75b12f62ab612ab8fe8123f87e11227029f11cc76e711cc0628111851941103f12510dfc8b310094fbc0ffbd8340f84981e0f26b6d5
  | 6, 2 => 0x37b4486c3742a05f3701c37136f37b2f36ebc72136cfb705366fd6a2362ff3df35e2296935d9304e33d6c24233ab8b8c32d20844323081b2321815bb31e1b69f31a44da030d8569630996909304baa30303904592faa63ac2f513c8e2f40d9a02eded25f2e95fc462df4c8e82cf927352c6866752c51bfb42bfa80f42bd286bd2b7171d52a6da6b32a52dc6f2a2b817029f738172974b4cc292f197028b9055a27f3575c27ec9db927be86fc279412a9273825c02706883e2703800e2669ca6d25d8422d25ca8d752560dc9d255f2f9c24e690f424d2b39223bd1e6e227b53af22396908222ae81c21fe232b21da58db21b7d7222185799e2165b4d421076193
  | 6, 3 => 0x4b91514b4b3432584a219f004a1f2f2b496d7196490631db48dcd5674899fabe4877aa46484161d9482fdca247ed94c847c4e53147a794ce476d901b47531c2e47516f2d471f00f946f7ccf4469df1b0469213c44559323a454981f344d1162d446b153c442f1a90441694994308efc842b6a7514209c6dc41e77834415d665b414fcab94149f17840becbfc402d2efd400a3f7e3f7eeaf13f2e5bb03ee8858c3e6019ce3e5507673dcf0c463daf0f993daf0b163d8f8fb43d3517493d1bc7993cfbe0e63cc953333ca953a83c19f02f3b90288f3ad4b8ff3aac2c0e3a63487439c1dd123952d10538eecdc2382047ea37fea78d37fcf2a737eeff0537e1ea7f
  | 6, 4 => 0x6273d2f8622bb4b861f8ac0461d96b5e61431ec95f0090775ecebcc05ec0473e5e1666555e12b5925df3479a5d3febd55bf521af5bdf13d55bbe0abb5bb41ca35aef8d5f5adb45d35ac5dacf5a9fcb6e5a3f73c55a39c2625a3386315a22d7b25960bc745912f1fe591270ca58104311580faa33550318485476762e53d25379535742c75355aeda53552ace52ca962752a81579529b3b9952998e985286812552245a1351d61c7c51c871dc5182a96351775ac550c7a27550a151a5509305925083e005507c2b115002fd174ff625354f9051ab4f6c18904f2851754f1d40b14ef850754eeb66c64e2c18c34e20f1294dd6f9264d9787324d5bede64c8e24dc
  | 6, 5 => 0x754d09747540c42d749457da7476907d73494d6e72a44a3f7243633f721714f371c685b271882c8370c9151a70ab459c706566886fef3e6e6fe5bf1f6fd2e12e6fcae6706f757dd26f6a0ff16f617d356f3533fc6f1c74b16f1626326f15e3166f0df9ae6e2332fb6ddaa43b6dc662886d8965f06d17509f6ce454806c5a07146beb75f36b8ae0906b3d161a6acf14f86aa0d4ae6a3f40536a03392669f583c269eb2818696fbb01695b43d2692db5af68e03a3d6890314168813cb568765ee5684834b86807925567d056d0677332006755cf0b66fe3d1e66f939b06656fdac6546e40a6518e80664fa8ce464dd002d64276adb63f295f863f0e8f7628b6c5f
  | 6, 6 => 0x8b6da1058b673c9e8b2422d1890e09fe88c4b2de88ae79e5885965d087eb72b686f1a3e486671d3a85746d1f855a275f854a2904852a1e7a8500852684c119e584b6aadf83b9503483a75826836f92b48361ea6c834b9a9a82cf677e82c45cdc828f471682432bec82044292814698cd812efffb80acb2d7805fd7e4805a862380517b1d802fb1347ff3c7527f7bdb637f54d1e87eb0b09f7e5740ad7cc355a37cbf41307c994a317c981e2e7bea158a7bc3a87f7b7200e87b5eb5bd7af2edbc7ab78b507aa1c7f47a9fdb987a8cb4d97a5847507a36e58878d42ba9785f505b7795239b76fb0c817687823f767f7e00762fc8637600043175bdae3f756cf263
  | 6, 7 => 0x9f7c7e829f147e4c9f112bdb9efa42009ecdd7ca9e66a2769e6231e19e2d2f5a9de3d38e9dd14b969da72af39d588c439c9b63289c8d88ab9c07e5039bf77ea79ba3b4239b60bbf09af8924a9ac66b3a9ac1b0b29aa179349a0b5c02997ad26a99259f9c98fca8d498abf7eb9824da2397ec479097992a4d973f490596feb7a996ddce89964b88f69649dbf593c7626c93b9faec93b109d493a5e634939a864b93790eb6931f6639928e005d9269bbce926209a991f5f3b391de839f9127738d90c1a2fd8ec7f8698e4c46a58d9e0afb8cf978fa8cf41ef88cdb9e198ca654828c79f1378c6295148c21b0548c2003538c01536a8befd71f8bcaa2178bab256b
  | 6, 8 => 0xbc4e44d5bc3774c2bbf29072bbdce0babb993507ba92c6d9ba31ddbcba2f803eba267304b9ef65fdb9ca7f72b964072fb96108cfb8f756e3b7f25161b7e9cffbb715563ab6d62e1ab5fa146eb53515ddb503c4b3b4427e4db407da94b3b288cfb3a8e8dab39f8bcbb386fd04b37d4853b355c1a6b2ece1acb21a17efb20a6c61af7705edaf607babaf3d81b4aebf6d90ad9ee492ad5fe096ad5ec567acde5b1dac189136abadbdf1aa580bb7a9f3d39ba8c621cea8bb3f73a847f885a83b0ed6a812dd21a6873e17a5ddcceca56ff566a4ef451fa447fae3a3e5e34aa3b3cf38a3436f9ea33609c6a332d228a256c527a225edf4a1c302efa169a27da0a1173d
  | 6, 9 => 0xcee099fbcec4ab29ce15e403cd67ac9fcd57534acd22c84fcd079205cc8578d9cc59a45acc4b8ad7cbba54adcbb707a0cbafb8a8cb7d3011cb78c11acb2effdacb03c2f3cab5f87dcab14746ca66455bca39d1b5c98b56cbc97823e9c93ee67ec922c2bdc8aa49f2c7f4a432c6d8f083c6d6c91cc6418d36c639a8ebc60065f2c5cf0c20c5cc076ac59decfdc4443c0bc41ebd08c41d1007c4022f51c3f5a85fc369cb5ac35ce37bc26ccc1ac1dfd951c1de2c50c1bebd9cc18e893ec1718e67c11ed75ac1036b6cc07b3eacc04de52ec01f6eebbf8c48fabf75bed0bf446e33bf3e7e84bf3cd183bef63ef1be32f5ddbd925f06bd449490bce2b7a3bc9598eb
  | 6, 10 => 0xe28af75fe18098c9e12d79b7e0bf7b30e0a4ce31e05f7d59e0530d16e000dcf2dfbe36d5df9f16c9df4548b4deff3925de242b59dda2e536dd9c1f11dd7bb09ddce04bcfdc928159dc5eaabadbd7c590dbcfffb3db8544fedb638817db536975db38a892dab18f2fda9640ddda12ad4cd9f7dc3ad9e1f730d990f3ebd8c86dabd8bd7810d891757ad872685cd799e7a4d726a16dd6c43c3ed5843001d5480137d547fb39d5465436d53655dbd4ecb1fdd4382731d422023ad3f17004d3e669d4d3965e2bd34e1743d3361101d3144097d26ab654d26286f6d1f04f38d1aea253d15ef913d12d4ba0d0597536cfffe8aacf963701cf54733ccf1e8063cefb3593
  | 6, 11 => 0xfa451e10fa350473fa03775cf91d3422f8d1d2edf8c0646bf8273badf80167f1f69d2f09f5ee9596f5d8a965f5d78a13f5b9d8f6f5265cfaf50b1b13f507aab1f4e1350af490ecd5f46b560cf42c7986f416134af4146649f31368aef2f5f393f20f6635f1d2b400f163e770f08ef115f08d4414f01dc986efd8ca0cef9e42a2ef680235eee66ed7ee5fae43edc2e2c2ed48ea72ec261583eb6898c8eb56ed6cea771b9dea756e9ce9f8a588e9ddd4bae9873280e966ff41e902a0ebe8e23968e81c9c59e7aaaf5ae79beeb5e75122cee74f12ace704dad0e6e12b12e637b5cde62a4ff5e598dd7ce55bd21be4fbeba0e4ac09c2e3f83333e3bf5eb5e34db345
  | 6, 12 => 0xff8d8d43ff0c239efef78ec2feda1a1ffeb0d464fe99d32ffe167bc1fdbc8646fd76752cfd4a2df9fd1239aafced093bfc584d5efc1338f3fc066b0efbae5de2fb3b08e5fb046958
  | 7, 0 => 0x5f64e7405e0128305dba75105d5497305cd0c7905a109890595f2c40593684105566afd054191a1052a474c051def1404fa76a304f7dfb104f632b004ea104704c274a2049e4094047e33be0464f8ec045ad5920453a716044817e304393750042c983f042aeb3e041da3b303d1490503ac647f03a9be5b037b898703688d650313334203037fac02d6b59702c3a51a02bd11b1029d95b7029be8b602884e51024a68570232ae4b02225ac90222263701db182601d9bbc6016262400116619d010a299100fd4d7500f7f11000e3454100e19e0700bd337000957acb007fb4cb005db2ab005a07ef004386010041d900003959e7001c95860016ae530009e06e
  | 7, 1 => 0xca2e5a90c902a490c703de10c5d80320c5b59e90c451f2e0c2658b60c18f2de0c0c0fe80beef12f0bc4e2d70bbafffa0bb16cc90ba052fb0b79fa100b7718610b6823d50b66c6c60b4e86960b47ee570b37d2940b37ca880aec1de60ab2fe060ab1d04f0ab151050ab09d130a9a9b930a8682730a7bcb660a5460ed0a3974680a3854170a35e04f0a15f3e70a03363809e8b8d709e815d909bf99f909a901a909928d3a098f4acd092260c9090d595f08f08c74089a90f10891d3ec087b95a00877477e082dcb2a07dca6b807dbd09907b3f6a50797afc7078e06230752c6750708e14206fd2e5a06eb86ba06e6a5af06cb4f90067fba6506702c4b064eee3f
  | 7, 2 => 0x13f3707213cca60e13b644a213870ab21385109f131e5e41130d36ff1300b68012a634241297737f129659da124ca798124b489e124a94ac12456c1d1221b0931216783e11fd0d5211fcca3611e6694a11afeca811a7f58911949130115fcf35115b71501153214a11333a971129b4bb11113fdd110a1a1b1100ace410e9707210e7c37110e0ad5910c2f5051092fa651090d49310820ec2106f59aa105149e010048b0e0fc21ad20fa78e8c0fa412380f9d2b490f951dac0f682ec40f4dab8f0f2ad1fc0f03be340f00ef090f00e9b30f00e8f20ef3b7fd0e9ae28d0e977a600e150fb00e0bb6c30dba13390da8d0900d8014360d2627730d22bdcc0ca492aa
  | 7, 3 => 0x1ac96d751abf274a1a8af6b41a569a3b1a4d179d1a4b6a9c1a39ebfb19fed26a19f6e38119e1f3a1194dd8bf191619d019011df918c30b6f18a26eed188ddd571881bb0a1835b12f1834042e1833f0941823ad111815c0da17f731ec17c43b9017c28e8f179f56e0178314c917403a4b17219a4d171e1a7d1706d02816ba2c22166ec12816672ff01650fd781641208d163d2d1716311527162b3f27162a77ff1626f008162398e1161db57d15e1007b15cf7b8815c9631715c1443515a62dff158ea45c1588fb13157ca56d15622a0e155cd01c153713f214f625ad14e9bf2214e5f05114de0a0414ba8064147ae8ee1462840b144725c41441992f143cdd42
  | 7, 4 => 0x22c9928a22ac57ba22584ada2246f0472220601b21e5623521b89a8621af3d44219797bf21809b142174f9112171a688214ee9ae214d3cad2116864820d7c66920cf6a4720c57e8d20b3d18120b3af6f20b16fa020ae5540207ba2a3205164dc204a2fe52042ab812040fe80202710942014f6c61fcdfbc71fc8aafc1f8031511f630a0b1f5c86281f43bf241f0ebbb21e6bce7c1e5688dc1e502afe1e374ddd1e22fe391e21ba521e0eed781df8bd821db97ebd1d8ba0af1d79596f1d63285b1d524b421cd1546f1c8bd1f21c60ea6b1c5f6c3a1c355ec21bfc3ee21bf5e1041bd325c51bd03fd31bbad30e1ba487b41b5a390f1b10e6f41b072cbb1aefe266
  | 7, 5 => 0x28e7344628c747de28b48a2f289969d028897b272871f9f6286a1f7328453d9728311024280700db28064ce927fd4f1127eb5c7527e88e0527daf619279dba68279c0d672773b8db277030e42748aa8e27478c692745df68274327e3272a95882718bc6427139cce270a080327085b0226df6f2a26d2954a26d0e849268e3f462671e17126668a432665a623265d7657265bb3c4263cde682634f4c4263428a32604191425fe02b425c4919625ba031425b64e9e259602d1255ab8c6251ff9a024fefc2624a7126b2457c97324115f1d23e7ab3f23daaaca23cd57b723ad2b28239e6b4b2346bf04233cdc41233bb589232faa26231f235d231151c22304fb0d
  | 7, 6 => 0x30c187483084f21b300cc547300855542ffe65202ffdf6542feb76542fa77c282f996bda2f4f3ae72f3605002f1cdf502ee83a8a2edfd7012edc79862ec8403a2ec3067e2ea2529b2e920c8b2e711c132e6adfe22e5488252e3d73472e3c7fa42e2c747f2dfeff862de1a7bd2da3ac5a2d920e5c2d66fa502cc663a72cbc7aba2c2a93a82bf013192bef5f272bc090202bbf38c12bba257a2bb31bf82b895bc02b5f5dba2b57f9062b33cd122b2ee6b12b00135a2afcaf0c2ae907422adb17f52abb391d2a79db8b2a6230c02a5c92ff2a23f4e029ffda8d29f8957f29e3487529e0b7ed29dbb78d29ce02d5296ceded296451fd2962a4fc293a71f929018c11
  | 7, 7 => 0x386169bc3833b7eb382d9bbf3829efa9382842a8381e1c90380135dd37ffac0337b0ce0737a11a72377e35a0375921fe3754699f37401b21371bbcba36fd22ee36c2c61036630e693660c11a3633f71235ea7b1d35a094a83589b404357a787a3577503034dbcbf634ceb49e34b1ebf2347ab70e346fc1b1343c79b933d4889233a88a1d33a2557d3388ae8e3352c39633444f003315346132dbb00332da030232bf066232bdc41632b0d2f1328181fc328060c9327dfa05327a3587326cc3e3325fc724324a0f4332385ea932348153322aa14b322685853212c75c32111a5b31d299f3318250eb311d507830fc9c9530f9801b30ea050630e1c60f30c7cc35
  | 7, 8 => 0x3f746fcb3f66c3a93f0028873ef8f2a93ed82e5f3e956d863e8a9b433e7ea2cb3e7a741d3e5329fc3e47a3103e3a92d73e365d9a3e2281c93df32c253df1af803dda1b743dbcd7213da714b23d96ae563d8a41553d6d90453d6696e63d5acb853d49fa513d3c642d3d3953f53d2ab8d13cd70c963cc78af23c97c1f93c766e513c763adf3c018eec3bbfd1513bb7bdcc3baa8bb13b8a2cb03b3596cf3af7f12a3ad32eb03ad32c653aad92d93a801ce83a73fa9b3a6cd1d93a6769953a2630253a156c473a12801f3a0ea20039f0b0df39c4b5a939b6d15139ab11f4398eef703975eaa0395d73d2395d477e395041b739316fc6390150a33878e26b386c32b7
  | 7, 9 => 0x472ee203472c79c24729ca9d471a17ac47025da046b854d246b7f8f446b64bf3468e74ce4675e83446692393464e6ea446250cd246189aea45b5c21a4598f8e745917dfa458512f94552fee7454df6fc453dac474523356844f73a9e44f1bd3d44e646a0449b8f3e445e0ad8443311184426981f4410d9a14402402143b0f56d43a169a24398d6e6439478474387fe5d436738a2434e2aa44345535f4341293f433f7c3e42e5da0542b7951a42b13e16428bfec142749ce7426691544223a51541f812fb41c1df4a41929f43419026f0417fc094414eaa5041473f4b40f8443e4080d437406732c94062e7654019330d3fe461e13fc23a413fbb59973f939def
  | 7, 10 => 0x4e04f6154db178524daf738d4d9e9b624d9b1f0e4d745a754d4a38974d00fea84cd215fd4ca055284c83a5fa4c37c6724bf21a1e4bd606374b8e6f574b8650974b5d828f4b5bdbda4b56918e4b54e48d4b21f5f64b1ddb444b0ebb6b4afb42544ad973d74ad8304c4ac826104ab9876f4ab6d7b14aa6c9c04aa582d64aa28d594aa167104a8ba9614a77870c4a0ef67449fd1e3349dd75b749bdfe0749b6447f49b20cd0499efa2a498c6bec497461a6496e2537496aa61e495ca79a494dc8ea493c11254937278049356774491384b748fc479448fa9a9348adea2e48a5566748a0f85a4891a869488fdcb74884a17c484b38dc48471d16483e998a480faa5d
  | 7, 11 => 0x557df27e556ef3b35517ad0b54ff352254f1538154e40c8854c5c3a15497707f54941df6548765b6547bf2f55473c18d547039965462dc165455a115545125c3542a9e3a5418c5165409d08a53fe502253da855c53b74a9a538636f9538489f8536a91e2532dee84532bc6d552eedc2652ba0bc652b1bd3852b0103752ab4345529265b7525990e1522f72ed51ff04d851da6e8651c9840d515f634650dcb16350cf77df50b7d3445094922c5046c7b6502fb2d85025c54b50216f3b4ff13f174fce385c4fc85ceb4fc6afea4f9b58fd4f9051ab4f3b85ba4f2364024eff78564eddeff44ed921a54ec40e8a4eb8a3384e5062214e50438c4e2c18c34e13becf
  | 7, 12 => 0x5d3864b65d378f395cf5910d5c9fd26a5c90bf815c6f06355c4483305c13b8715beaa7ec5bb8ca865b71ce475b7021465b472efa5b3fd6e45b2f385c5b1e81915ad0b71b5abda2825aa5e8765a9e76eb5a9e3d925a9addfb5a5679105a4cc1585a4a07d05a25c2f45a1bbdbb5a04736659fc3d5a59e6eac659cf5cdb59cac03a59b96e7759abc6d059aaf6c459918110598ee9f9596704bc593190ac58b634205883540b5881a70a587f1ea1587d3034580195ae577b60b05760a783572b1cb7572a36625706c12f56cf2e8f56ce0b8756c6a0c756b5173b56b3e7e056996fef5676f0ec566de424566cf69f56522feb563011c755eca32755e5f96d5584b287
  | 7, 13 => 0x6546d6d4653a98bc6526cf0a65148ae76508fb0964e4a61b64d481e564c6c07164c51370647e3e52646f49c663face0463fa580763f6989a63ea528c63e896a2630a18df62f2ad8e62ea83cf6283a0566236c44d6219dbb561c4648d61b5560761b2090b617c70066134f11b612b78a96119dcfd60ddae3360dc013260d4b51860c1455560b14ae860a14ba5602730d0601b9ea35fe289355fd6dc105fc99ec35fbf91bb5f9e964f5f77a7ea5f5fcfd65f57bf115f4173ee5f3041385f24d4995efdb0f25ee1b02f5ece81bf5ec9502f5ea710565ea340ce5e84028c5e7a70745e2937315e21f32a5ddd22a35dcbf7145dbf7c615d7a934e5d6d77b55d3cf1d2
  | 7, 14 => 0x6ce454806cba65a16ca2f2a26c93a6a16c84b2156c7766d76c5f0b096c55282c6c4292896c1996f76c11d7556bf5dc346b9c4fa86b9178b06b828e3b6b7f01cc6b7eab7d6b34f9f16b1610486b12ba756b05c4486b04a4196b03f0276abfb9166ab5e7476a60e7ed6a5d6d8d6a395ca76a3944746a2a681b6a11400c69d17f0b69837526694a596a6900398868f7369c68f5899b68f20d4768aa94636875f8cb6821de0668174c6367febc1d67f8662167f50e0767dfa94067b06867673ef015671574f9670e1cb866fc8cd366f00f7066e9484066e9167166c3e85266b9bbb66681a9d2666906cc66504a69662d4d6465f834e66594dcdf6566451d6548fcf3
  | 7, 15 => 0x7318b350730c334172fb49e772e9199272e6cfca72b15712728ec54f7283d81772720c957226a85b7208a547720702d172045d5271f18ee7718fe5f4718d988e718cdb50713b1685710571fe70dbd88c70da39ce70d2bcd970bf0e7c709b34bc708f8134708c04e0707fc9aa70649d8e706079157041b6be703f3eb4703e3a6a703d20ac702ed8587005c00d6fdf303b6fd48e2f6fd2e12e6fcc5e616fbe69386fbcbc376f7b38ca6f669a066f2febfb6f0d31046ef2780a6eeaaa406ea37a076e9fc14b6e94f23d6e93a4626e6c0d696e57fb536e42b5b36e3170506e0474926ddaa43b6db22c1b6db07f1a6d5cf94d6d5c33046cf638bd6cf2899a6cec9201
  | 7, 16 => 0x7b594f7c7b4c08287b35e3317b205a2c7b0c71ee7afe81e17ad043247ace96237a9ebdb07a939a467a03799179f3d53f79f31e1879c0691e79bc33b479507ed47929a61479269ed0791c75f37918179b78d5104f78c7fc7178c5d11c78a437e7788830f17887574278804a33787729be786ac26e781d3cfb77eb28e977d838fe776d562d776cd8c7776a2bd977235fb0771f0e517713c9a17708e95a76f25705769638647678ce5c765476527646d89f75d3217675be4e0675ad674975517b82754b7675754a76b374fcac3d74c34c0c746eb0957468dbe8743ee0ce740d225973ec8ea5738459b9737a66e673728860736e5d0673405c5673199b9273195876
  | 7, 17 => 0x82688dbc8266625e82649a208259ad8b82483f67821c838c821ac3468218446381fef43381d05a2781c1a20681bff505815f1644815e4578813e46788138361581123de180dbab6280c9e8bc80b0623380a4b7f0809cbf918098529e809451948090e31c806297bd8059dc05804ce90d802b49f27ffa9d427f9565377f87c46d7f29413b7ebd748f7ea82eef7e8f65687e5bbcb07e4275977e1cc0b37e15482a7e0913087ddce77d7dd76e347dd0fff87dbea5f77da3ab0a7d7fd5b67d475ee27d2177ed7d1b52c67d16a8c67d0df1417cfc958b7cf299247cea88a37cc8de507c4de4f57c4a36d27bff4cd57bf2df207be6b32d7bd92a577bbd82d77ba719f2
  | 7, 18 => 0x89b4ce24898c180c8973e9a48959ec9e89517772894d9e648949df098942c90b89260e2888f0527d88eecc6488de689b88dc4f8288ba203f88b0944588856b3a8882b6378879d7fe8850a225884a8393884a06e7883f3445880cee8687ef607b87e2d2c087aacd868799327c8775b44a875bae16872c744a872c47f887243b5d86f3546a86e9adc286d2dcde86b6a26086a72d5f8687d549865fd6458654e1e886543c5d8647bd1d85a16367857a3bb88550838c854dafc3852758b684f4cfc884b54a5f84b001f284a63bd9848f9194847892e484634d448462995283ae5f9e8395fa128374db65836fb2f6833473b682ee477482c4879382b425ff8286d9c8
  | 7, 19 => 0x913fc5b2913362cd90fc68cc90fb7e4b90faa97290f1b5b190f0952e90b1189c90a411af90a264ae90660a74901e67d39004c8ca8ff611ae8fd08eb88fae9acb8f7116658f7062738f5a87fa8f4c2bd98f4736618eef412e8ec6f8408ec54b3f8ebddac68e999fa78e7db2588e51afca8e5016ba8e3dd48c8e26bfae8e24fbd48e0bc07a8df27ec08de760898ddf58fc8dc931fe8d93fd858d391bff8d32f1478d2891048d2739828d126c0d8cd964bb8cc4bbda8cafb00e8c9072d68c3049d48c29ab128c0fcc978c0003358ba885288b4cafeb8b41456d8b1f3aef8a99bfb08a5f09208a55d2268a5080b98a420c138a344baf89fc154189d827e989b5f810
  | 7, 20 => 0x999572f69969f8b99964da9a995eda82994f05359921944b9886f9ef987b95bc983c5c47981f8bc4981c1dba97ee91d197ec0a0897a1250b9791c13497558bde974ec9019709c67596ec295d96bbf1d896bb734196a425cb966c1a7096657f09965f42d8957fab219575994b95738f3a953cfee29531e0ab9508a48494d7cd7594c5185d94640375940b350f93fd66db93e5cbe993da54a193ce17f793c3a2ab938090af937bc7e49375d83593742b34932d5616931636369303171f92d2610392cbdb9a926ace639267466c9248a4349221ab10920fd1ec91e6006d91d10b0191cd47c691abe7fd91a1805b91945fd991748ace9162d22f9162ab0991469563
  | 7, 21 => 0xa090fe0ba08d7b9ca082e488a03607f4a003669f9ffb52999fb489c29fa729839f7c7e829f73db939f7215479f7086619f6431509f3b1ca49f2dd7079f0f90d99eed522e9eecf1c19ee33ce79ed2da6d9e9a6f8f9e5a14da9e4b06549e46e2ae9e4535ad9e44d2389e3c8ef89e36d2649e1e2fe69e0b91d79dec55739d56dcac9d4cdf899d46d0fb9d1299bd9cf785229ce1a3a39cc20a7c9cbc98229cb6e0b29cb533b19ca0039b9c8f244e9c8b4a339c8253ef9c1b8ba89c00885b9befbcf09b680f909b42be659b0e22cd9aff38ec9ae143e99a9081629a79d5be9a71029c9a61f4169a5d01ff9a552cae9a3e72399a03611b99f2fabf99a96ef69998b096
  | 7, 22 => 0xa7474a8ea736a0baa736751fa70f22bfa7012062a6ff7361a6b750cba6b712faa6a1a139a699e0a7a69833a6a65a3a87a638dc61a5fdff43a5f12649a5df2d46a5a4a861a59c86faa58839a3a57dbc0da541c22ea52e01a8a5297a3fa5112a3ca50c81cfa500c3e0a4d55030a4a48c9da46a0129a44f2b4aa447573fa4291be7a407827ea401d783a40160d4a3fff08da3f671d0a3db5171a3d9a470a3c54633a39daa41a359989fa317f3aca314a13ba2feb719a2fad4a3a2ce3e8da2836283a2754b28a257ab6aa24d3db4a24a42a3a23c6f93a21f608aa21406eba1d567b1a1d49452a1a1badda16d477ca14e09a6a0f7dba7a0f4b989a0e190a5a0ba5741
  | 7, 23 => 0xad49e388ad3a037dacef2883acc4bd5cacbd1471ac9d4b7eac8c4250ac8bff41ac5bd2c7ac564c50ac3e8436ac2d1129ac2c6002ac2a84c5ac1afb15ac0806d5ac05a4c8abf6a317abc3169aaba837a1aba17a17ab90ada9ab7681b7ab739c09ab5dfb1eab4cffe7ab42b1d2ab40f1f2ab392a54ab2b35feab1e6490aa8ab377aa85986baa5056b2aa1d5a1ca9e43a3ca9be5ca7a9bb89b2a9b343cda9966fc6a994c2c5a97f5ae8a97dade7a975b853a94deda7a940e727a92d2baba92d13a9a8c8c70fa8995d50a881cff4a86f80e2a86b4b78a84fa4dfa84b7043a83e9595a830697da82e5aaba82dbc4aa8069e47a7beda6da793a2f8a76d6ab2a7501816
  | 7, 24 => 0xb4098ec8b3e83fc9b3d7dd0cb3d6707ab3a1fe6eb3881e8fb37d6ce8b363f10bb354ea9ab303634bb2e6f780b2789a5bb2115aa0b1ea7882b1da3ee7b1d378c2b1c5f320b16355f6b162a204b12eba5eb123c7cdb11dfcbab11c225ab117a580b112c5bab0c9db0ab0b93c27b0ad722cb08b6749b06ff1e9b03068afb01c0696b0040d53afbc9eafafbc9d27afbaf1aeafa095e0af8ac326af750a15af6debc9af52cb6aaf2f93d3af24759caee092f6aed92be9aed77ee8aeb1f0d4ae996afaae4ba084ae322b3fae2f35ebadf88a58adf81484ade460c9adc84d9cadc1bc9cadbfe1a6adbefb81adbe34a5adb56631ad789949ad686d26ad66c025ad5da6dc
  | 7, 25 => 0xbbe2090bbbc3745abba7e2a8bb887c7fbb424277bb3418a8bb18cb9abb1884c3bace1b3bba50a5e2ba2102eeba1a5619ba0ae387b9d0372db951b987b94cd0e8b947cb6fb9388b3db9375b9fb9113bbdb8ec665fb8e36373b8dfe71fb8d20883b8d0c4b4b8c3dad5b8be81a0b8adcae5b84bc6d0b846c6edb7f81430b7c8b347b7b5fe2fb78a7264b76678ceb754e947b710088cb7071ed1b6fcd834b6ecb36bb6d0dfbbb6c626e1b6a0808bb6717681b623ac0bb60de1c1b5e91c9cb5d52153b5cf45d4b5880c88b55bb435b5582c3eb54488cab530286ab51290e2b50de9bfb50cda0bb50a61c8b500b7beb4f6d4e1b4b86120b4b2ed48b49f84a3b48a66c7
  | 7, 26 => 0xc306bda2c2f8ab36c2ac96d2c2aac395c295c503c292d9e1c244f79fc2366b3dc1fa3c73c1f88f72c1ef4465c1e36010c17e92afc1609695c15d3254c155e733c14a74a5c0fb969ac0ec9831c0e62d03c0c99b53c0684832c0651d09c0637008c05b6139c047c27ebff03c62bfdc2143bfd91259bfd37632bf9ff279bf9e4578bf83f7c1bf5f408abf16cc31bf127549bf08a825bea16afebe901873be8be309be7605d9be749380bdfa4dd2bdcde662bdcc3961bdbe8c31bda3342ebd9e58f2bd8233f3bd816734bd4bc386bd39fa9cbd339cbebd0920ddbcf1787dbce80808bcb499b3bc6486b8bc53f60abc3a2bdfbc387edebc0d280cbbfa41b6bbed455b
  | 7, 27 => 0xc8a2afbdc8958e33c86f33eac863d337c847c3bdc84616bcc83e3575c825cba5c805a4b1c800b15fc7fd67a1c7d6f5bac7b1a5d8c7adb006c796e7f2c76058dbc73b98b8c7383d11c70369cdc6f30371c6ea729bc6e1bd74c6ccbd27c694e9fcc67ed741c65c40bac60a0db1c5f41714c5e34eb1c5e1a1b0c5b4b80ac5ab5ab7c59cfdfec59b4121c58e4a6ec56bbaf4c56a8b05c56630fac5464492c537b917c53386e3c5186684c506e0ccc4e97dd7c4ce538dc4cca68cc4a27a40c465a25dc45d49c2c4556c58c4552337c43be9b6c42598aac3fafc31c3ede37cc3ec82f8c3eaac78c3d27677c3a9469ec38904b7c38757b6c3487105c3418c63c3246cf4
  | 7, 28 => 0xcfc44362cf407144cf03fb04cf007eb0cefcf6b9cee16814cec838b8ceb75b5dceaf5402ce860bb7ce71ff8fce6c5e24ce4e1258cdf7e459cdb60cafcd886acdcd846b84cd82ed3acd7b9949cd7581b5cd71b66ccd58d887cd548dd3cd46c8e9cd368637cd2dcdf1cd092c9eccfa1e18ccb0237dcc9c318dcc8bc1fbcc731093cc669e25cc620c76cc478247cc2d2ebecbedf5bbcbdc9702cb9fec7acb761153cb48f4f9cb214f4fcb1e4658cb176c72caf15b03cadd409ecadb7e9fcad83728cad384d9cabc6ffbca78034cca4884d2c9f7080bc992870bc978ac29c95db6abc955681dc945605bc8dcdd4bc8c84686c8b64216c8b49515c8b17495c8a5adde
  | 7, 29 => 0xd5c73ffdd566688fd55aab20d528d267d5272566d5221d85d4d97a80d486754ad4820b5bd46a395dd460756dd45cea96d43ee6d4d42dbc0fd40d082cd4035e0ad3bf3db6d3bef083d39c51fed3437d4fd30e61ebd2d12ce0d2ccfe06d29b90dad2937c9bd28a48fcd275bea4d26c1e03d240b5b8d233a349d22da76ad229cd8fd227c0c0d208b063d2053240d202a09cd1e9c3d5d1d9204fd1adceddd1a91410d1a46025d18187aad16d7dc2d15e44fed15ac8aad14fa6c8d140a754d130158dd127e10ed126340dd12462ecd11d97c3d0f9b3c2d04e8caed045cd86d0263442d01640fcd0100f4bd008803ed000c238cff31f13cfeac9e9cfe00e55cfcce651
  | 7, 30 => 0xdd9a92e1dd7acd79dd7740f2dd6ea5dadd69221ddd5f9754dd455094dd416c6adcc11cffdcae06e2dc9f5b07dc9b34e1dc75ddbcdc68b887dc198727dbbbd8b2dbb49797db8b2296db7d4b5cdb72d5acdb60e298dae8fa02daa84752da8dfd71da39067eda1b93c2d9ec8cf9d9e84218d9c529f5d9b69e25d98e2eb4d969bdaed9653f2fd95125ffd939cb3bd8c31f4cd8c02ba6d8b3a6c1d8726130d8540ed5d8444f58d83b9c91d825779ad7f90f4ad7e9df34d7bc4b67d79fc674d75e0c44d72c8f8dd72631afd715d519d71006a7d6a942bbd682427ad6711ffdd66f72fcd65dc543d659e249d654ba97d6193a7dd6037abbd600ba5dd5fe0f03d5d00441
  | 7, 31 => 0xe5661d35e4eaeac7e4d7559fe4d0d922e485ba91e45caeaee4481f05e440a96de3fe676ce3e115d3e3bbf1cfe37f4679e35e1086e3452758e3375186e329c42fe31ab5a9e2fbba84e2edd62be2a785dae2a5312be2a40986e29433f2e26e299fe23e7474e23cc773e23a58aee238abade2225662e200fd49e1e899f6e1a96f2de1a2321ce18d4dece17f25fde13de105e0f59938e0e9f8b1e0dd078ce0a04c60e02fe6a6df48d121df3e0317df358e02df281c36df12aa53deda4799debaf748de8d753ade770fafde717c6ede514670de50faa1de4f996fde4dad80de2437f4de1622acde096a95ddf25f6fdde56c90dde397fcdddeab97ddd38d60ddbba01f
  | 7, 32 => 0xec7b5125ec6d1331ec581153ec1a5c24ec1a55b1eb870020eb477ce2eaf91bcfeab89a10ea87cdc4ea4dbb54ea3a034eea38564dea2c7e8ae9f8a588e9f35729e9deb414e9d2a346e9c8c069e9c52779e99f4477e988f496e984dd6de984d8d0e8ff6100e8eb90d0e8d3fd05e8b96856e8a85c02e8a59ddce88de3d0e86cfec7e840195ae83190e8e8314373e82947f4e80f355ae7f9ecdfe7d97a98e7d186bee7ce666ee7bf7392e7911db5e7627b59e74722c4e744fa7de732f98ce694b9d1e6783914e676e192e6753491e64d9b50e619fd63e603d098e5e99108e5dd8716e5d3c32de5cbe1cbe5abbc3ae5a54dede59bc692e592816be58aafcee5840e29
  | 7, 33 => 0xf3c522d2f3aafd0ef3a93316f3667e36f3127b3bf2ce8580f2c866d9f2835599f27cd53cf2713c5bf270447af264f621f26323a3f234ecb7f1ee5b8bf1d24de6f19ff405f1710cb0f14bf770f0f5b7c2f0e7b5d2f0b3f493f0a4b23ff05a6807f042d506f00a7f76f008d9a9efd50b66efc020d8efabf436ef5f6388ef5a62ccef59aedaef431e4aef2ead6cef2bee39ef189e53ee670f3dee655024ee330f85ee0f2c2aee0c8738ee0badebedf84031ede14a1aedc161b4edbf1e98edb5ee6dedb54efbedb4ffc6edb1d2a7ed8889f2ed853575ed784389ed6850e4ed5dcd7aed58fa6fecdf4bdaeccc383cecb0f16ceca78033eca30d89ec8630b2ec7cfe26
  | 7, 34 => 0xfb44f4a7fb3ad9bffa9dd2c1fa96617cfa6d2ca9fa4ff806fa368ee9fa0e9511f9f6ba5df9dc8960f9dc1ec5f9ca17a8f9b2cd53f9573119f94afaa9f9494da8f93ef24ef92d13fef928661ef90b2011f8d54773f8cce7b9f8c1bd57f8c01056f880d5c3f8633169f8452433f7f624edf7f4781ff7ae3510f7481018f71e18f8f6cd4f05f6be407ff6bc1152f678b4dbf665e77af66241cdf6598d22f64e6eebf5ff47bdf5ef30d3f5ed20b0f5b17d47f59ee7a4f590d538f53d71f8f52def05f4f61812f4d3bca8f4c93604f4926675f490b974f48dc47df4809262f47c8197f4216b0bf41548bef3ff4328f3f55c56f3f424f1f3e65ab9f3e29ea7f3c77e48
  | 7, 35 => 0xffe836c7ffa8cb86ff8e5b83ff3a73d5ff33abfbff0e5f39fef47c63fed634b2fec558c0feb054cefe91e2f5fe499c0dfdacc1effdac0e7dfd9c6aa0fd667321fd0886c5fcdd15f5fc792c06fc6ba056fc5978d2fc2ab10dfbf5e0adfbf145f8fbde1376fbccd2cafb71f144
  | 8, 0 => 0x18be3e001884162217beeb92179e9253177f261c168f19c115ecdf7b15c9f8f4155cd01c155b231b14e4c63814d876071480623713f2b34813e03d4013d5d67113525e1412afea6012621fea12034bf411afeca81173bdde117210dd1149201a1134d98b10cf47f71063e3d8105fae6e100673930ff72b020f5b4b4d0f4b63b70f43a3cf0e6e27760d8df5e50c5d09e50c3965cf0b907baf0b8bc3500b66c6c60b179fc80b0c56a20b0609310a924d050a7c280e0a1fa6d609de22d109c00ece092d7b5907a8ecb8072f7f9a0703f3cf06e1b524039fa6b5034fb32f0337215b030285c302c61e3b021425eb019e54010155671300dcd76100c2c4c700274461
  | 8, 1 => 0x2c6d94d32c54b4db2c11e6672c07c3d52c05ae5b2bef5f272b6276682b61d0852b1fd4852ae1f8ba2a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28b34ca6286ba29d28501ec727b51dfc279ef90526e916e926e769e8263c19f42603f20d25ece7b725eb3ab62592bbe82591e64625050bbd24b7414724adcced24582c84242898c823d4433c21b11340211ed87820d7c66920d53b2f20d44a15209a6c6e2073dbac1f62a8161e7a9e281df557b81dca0a4a1d7eda631d6cc1251d6b14241d29cf891cf51ab41ceb37d71ca7503e1bcad3701b5611741a69146e1a19358c19cec221198c707319629407191da051190c087619056fde
  | 8, 2 => 0x40cb005240c24e1740bb7374400668274005044c3fb6052e3f6bf1183f4c73e93f3c68383ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583db6d5af3d5acb853d09ae7a3d0801793c5b53ff3b860e3b3b6409d33b20111c3accaced3ac0c3fa3ab9038339fd135939d3396239d18c6139a40a0839a231d3394fb8b4392c4c5d3918c5e238bf936638b598033878e26b379bce513758d8c13740a3f836703f8936703943360b263134fd8f9434ee810e3415ef4933ec113e3380ffa732b0d2f1326090e2322fe9df3209bee431f8b324316461b030f8a768304d10ac2ecb0af82e8161812e5ad0f42e33970b2de250752d9c2f0a2d8fa4172d5eedfb2d3767d9
  | 8, 3 => 0x56dcfc7456cab36256bc14ea5627727b555817c954faa4b65497707f5471611c546fb41b536d36bc52f4ce4052c7434052993f3252979231528778155214412e51e8ca4851b693ab4fd860234f8361d94f402cf04ef8d9b44c976bcf4bc1e32f4bb054c54ba432784b7de2204b56680248c49ed04884a17c48812873485d335648262bfc479eb2bf4750e8494747e7a84729fcca46a7880d46a00c7e462e36a145d30e8d45c7f0564553225e454ab35b451c491b451b37f944a1f912449bf73f44542e9c443d19be440be7e0440a3adf4340ea8c431145a4429afbc4428f55044210a9cf41dca50e41bedf38416b83fa41579f7d412e2e314129e34b411db984
  | 8, 4 => 0x641f140363ea43a36388f31c6341849a632f3cb56256236e623d59bb61f8a7b861c4ca0961aab76f6176ff93615feab5615cecf961437d3a612176f46119ebcc60de9ed760c7cc875fe8db155fbbd8765f42f66a5ee1b02f5ed814615e9179445e7a70745e76f40d5e46c38d5e2929975e10b92b5df314645d85382e5d7a22bc5d5a6afc5d220a4f5d16d8ca5cf92bd15ccd19515c86c96b5c851c6a5c09abb45be9bf4c5bd7019d5bbbe13e5b75e7395b104e755b0a368f5b03cc9f5abc8ed05aa362225a659f515a5db14f5a3189ca5a2c7f715a2ad2705a126cd75a10bfd659e3bf5459ae262458afec955886daca58627f1a5759a0dd57273c3756dea975
  | 8, 5 => 0x75d9148e75ae762f751a8a6974b982d17432ac4a742490e1741abbac73effae773e2a59b73d6544573c806ee739aba4d737eae2a733d97b772b23c1772b08f16723112c271e3484c712eded371246430709007b36fed42076e9f6f316e6019a66ddf9bf86ddf391b6dd00a476dc9ac696d7021b16d58edfc6ccba2d86c9dac1a6c7230226c6fb5386c53776b6be59fe46ba28d866b6945db6af34b896ab6de616ab65cf36aad1ab56a98c82a6a971b296a08f33d69f4777369a020e96990f250698745fb694327da68cac9576810f87c67fe4364679d2e7c66b9bbb666a00faf6633c4bb65a3f96a65a071736589e6d0655ad6176548fcf365386bc5648b31c7
  | 8, 6 => 0x887fc317873abcfc873a7812869920c38679d8ee863e8dca862c0e7885d3cf87855fe17684c7ef0684554d618379858d8335bccb82912c5381825f16814eb2438096d1e380761e008028538a7faddb687f7777bf7f4caa8d7f1449e07ee18e567edfe1557e66cd0b7e64327c7e439ce07e29b6107e29734e7dea9d7e7dc3de7e7dbe67387caee35a7cacc4a47be224367b71e4607b6994847b4f81ea7adff66a7a915ed17a5260d57a4a86af79fcbc3979e8677d79dacc40796de2c77947844078ddd36878dc26677845acd6781bbe8877f911f877a9b5ef7780824677666fac7761408c7719b25a7718055976ccd5727656ba3b76104223760a403575f50447
  | 8, 7 => 0x9af4a6149ad012f99ace65f89ac5a49b9a74c3bf9a24df759a1f04419a1ae87b99f3538199563c299953801d98ede31198d629059856c76d980b9786973ed5bb973e1753971d1063971b78fa971576b396c7ac3d96bfd52d96598bf09631d63d95aafc0f95a94f0e946db52f943c37c093ef512a93bd7363936e5d7d931d62d09292db56924c0e4492251e76913ca0a890f3b9b090bb5efa9016997d90063eec8ff294fe8f7d2c1b8f50254b8f0d1f5a8e53f6198e51afca8d0962348cf9d90f8cf5db518bf9ac1f8bd5dd3d8b485b348b46ae338b313f378b240d1c8a80765f8a59084f8a4cadd08a31c0758a2e6d018a2c30a989bf6639890870db88d6de54
  | 8, 8 => 0xb3491b5db3294770b2fefee4b2eae545b1e4d48fb1b9b89cb1b2272ab1b07a29b1aaa775b1935d20b12b8a76b0ba412eb0a24d24adeac070adb40031acfa78fdac857047ac72f642aba938e9aba72f48ab8d39dcaaf8f363aaab0016aa913bfaa9fe99aea9167427a8fc6209a8adeb37a89c5e09a86d7689a6cad64ca69ea38aa6478cf2a6132c8fa570bcdca53e5d47a4df6420a45d8df3a3bc95ada2dc573ea2b5914ca2856c09a2685d91a23a47c4a22ad984a21a931ba1227608a0996627a0580e3aa01ea3699fdffdca9ee876949e7fde839e57715f9ddc40279d7dd3be9d5b548d9d4e86f59d4346a79cf57c319c702a6a9c35912b9b6022589b272991
  | 8, 9 => 0xc749d4ecc712a95cc705df31c6baaf4ac5c05a0ac50d2899c4c3a943c4950cafc4852277c41d1915c4068671c404d970c397ce49c37a77fbc30c1d85c29e68eec2938dd3c292d9e1c2797b39c25b793ec24a4dcbc22f99e2c2054b3fc1c7c6d9c1a029c6c1905420c1162fb5c0ded9e4c0b1d38bc01f313fc004294ebf45b7d7be9151c1bdbc371ebd29a123bd0b56b6bceb6dddbcd86f7ebc61b383bc0d280cbbfe3380bb004d94baf6b536ba84f501ba7e2584ba6412eab9b6b765b94a71c2b8fca74cb8c3dad5b8a6039ab82415ceb7f3667ab7304f88b6e81122b6b9fdb8b6b87180b6ad522db5fea94eb5c96880b4c678f3b43e4dd5b38388a0b36f1e86
  | 8, 10 => 0xd909a4cbd8c71fcfd8bf007fd8a4ede5d8a058a1d863f1f0d86244efd833a1aad8233b4ed76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d63718a9d553ab03d54dbb4ed513ef94d4f48d21d4950c5cd4555e61d4289873d3dcceafd3c2bc15d303e22ad2ffd68cd2ef3c3dd2e7ae7fd22da76ad1bae1c4d18f0176d170931fd134612bd11e1c44d0a58c92d08ef8b3d01640fccfe6e6c3cfa4cb5dcf7e006acecdbb2dce21b05ace092ae1ce077de0cd996ed9cc9d3fa7cc498e70cb9ed109cb56f0a8cb510693cb4a5d35caa8a944ca78034cca6f605dca5fb61aca247a61c9d64155c95ae30ec954b4f9c93813c2c8ca003fc8056c20c78ef939
  | 8, 11 => 0xee9ef714ee43f5cfedc89cd9ec628b55eb9a0147eb6e52dfeb5d2db6eabc3fd0ea5ac554e9f35729e9b0e5b2e7ab06f8e7a23e5ee7489cb8e60659a2e5b3348ae59728e6e548998ee5439b84e4fa4eb6e4ee52bee48b24f7e4491768e43e99c8e3e7eb29e3db6be9e3ba066ae28d7487e25122e0e15a8946e144e1cae0839152e0119ff1dffc3c88dff6d8e6dfdf8bdfdfdbee33dfae7212df80c0bcdf7e4a35df6958f2df632782df3590d5df333469df3041e7df281c36deea97d0ded08536deb32517dd836026dd2676c2dcdb46dbdbfc84aadba8f6f6db9cc1d4db8dcdb0db6181a4db34880bdb194a79da3bba91d980a4dad95c10dbd9572f2ed92f797b
  | 8, 12 => 0xff958801ff8781e4ff11ddb5fea82cddfe9888c1fe1aa226fe120a71fd8f0165fcfd74c7fc481500fbfa4a8afbd7cab9fbb805a1fbb7c077fba678c4fb8c9ad2fb6a3b2bfb688e2afb21b90cfaea3f8cfa3b72c5fa0434e2f9eda84ff9499722f891dd94f7e43a7df7c4f1aef7705476f6e3b16bf61b22a4f60a30a3f5fca222f5d3bbf2f5d284e5f5b7f4c5f589f083f4eb2b32f4e5aef1f4afca68f4ae1d67f43ab31cf41e0e08f3af6996f39a63bcf2d80fa1f2b86089f2a3282df2a17b2cf28e22a6f2301733f1551f9cf07ed1b1f06e3af4f00a7f76efbf048eef56e089ef463ff4eef680fbeeddb2bb
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c9544dabc56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35ac004ad6abfe9dd5aa83b7fa90a7af9c904481bd85e9baae7be7163e6992b6f752b0a2c64d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff000000000000ccccccccccccccccccccccccccccccccf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff00ff00ff00ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0cccc0000cccc0000cccc0000cccc0000ffffffff000000000000000000000000ffff0000ffff00000000000000000000
  | 0, 1 => 0xff00ff00ff00ff000000000000000000ffffffffccccccccffffffffccccccccf0f0f0a0f0f0f0a0f0a0f0a0f0a0f0a000000000ffffffffffffffffffffffffffffffffccccccccccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffaa0000000000000000000000000f0f5f5f0f0f5f5f5f5f5f5f5f5f5f5f
  | 0, 2 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffff000000ffffffffff000000ffffff00cccccc00ffffff00cccccc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000cccccccccccccccc000000000000000000ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333
  | 0, 3 => 0xffff0000ffffffffffffffffffffcccc0000cccc00000000000000000000ffffffff00000000ffffffff00000000ffffffffcccccccc0000000000000000ffff0000ffff0000ffff000000000000f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0ffff0000ffff0000ffff0000ffff0000f0f0a0a0f0f0a0a00000000000000000
  | 0, 4 => 0xffff000000000000ffff000000000000ffffffffffff00000000000000000000ffffaaaacccc8888ffffaaaacccc8888cccc8888cccc88888888888888888888ffffaaaacccc88888888888888888888ffffaaaacccc8888cccc8888cccc8888ffffaaaacccc8888aaaaaaaa888888880f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f
  | 0, 5 => 0xffffffaacccccc88ffffffaacccccc8800005555000055555555555555555555ffffff00ffffff00ffffff00ffffff00ffffaaaaffffaaaaffffaaaaffffaaaacccc8888cccc88880000000000000000cccc8888cccc8888cccc8888cccc8888ffffaaaacccc88880000000000000000ffffffaa00000000ffff000000000000
  | 0, 6 => 0x555500005555ffffffffffffffffffffffaa00000000ffffffaa00000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffff0000cccc0000ffff0000cccc0000ffffffffcccc00000000000000000000f0f0f0f0f0f0f0f00000000000000000ffffaaaaffffaaaa0000000000000000
  | 0, 7 => 0xffff0000fccc0000ffff0000fccc000000000000ffffffff00000000ffffffffffaaffaaffaaffaa0000000000000000ffffff00ffff0000ffffff00ffff0000cccccccccccccccccccccccc00000000cccccc00cccccc00cccccc00cccccc00ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 8 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc833333333333333330000000000000000ffffffaaffffffaaff00ff00ff00ff00ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffffffaaffaaffaaffaaffaaffaaffaaffaaa0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a0
  | 0, 9 => 0xffffffffffffffffffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000ffffffff00000000ffffffffffffffff00000000ffffffff0000ffffffffffffa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 10 => 0xf0f0a0a0f0f0a0a0ffffffffffffffffffffff0000000000ffffff0000000000ffffffff00000000f0f0f0f000000000ff00ff00ff00ff00f000f000f000f000ff00ff00ff00ff00f000a000f000a000ccccccccccccccccffffffffffffffffffffaaaa00000000ffffaaaa00000000ffffffffffffaaaa0000000000000000
  | 0, 11 => 0xf0f0f0f0f0f0f0ffffffffffffffffffcfca8a8cccc8888fcfca8a8cccc888800ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000fffff0f0f0f0f0f000000000000000000000005500000055ffffffffffffffffffffffaaffffffaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 0, 12 => 0xf000f000f000f000f000f000f000f000fff0fff0fff0fff00000000000000000ff00ff0000ff00ffff00ff0000ff00ffff000000ff000000ff000000ff0000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fccccccccccccccccc0c0c0c0c0c0c0c000000000ffffffff0000000000000000cccccc88cccccc880000000000000000
  | 0, 13 => 0xffffffffccccccccffffccccccccccccf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000afafafafafafafafafafafafafafafafff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaff00aa00ff00aa00ffeeffaacccc0000ffeeffaacccc0000
  | 0, 14 => 0xffffffff00000000ffffaaaa00000000cccccccccccc0000cccccccccccc00000000000033333333fffffffffffffffffff0aaa0f0f0a0a0fff0aaa0f0f0a0a0f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0f0f0f0f0f0f00000f0f00000f0f00000fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f000000000000000000000
  | 0, 15 => 0xffffffaa00000000ffffaaaa00000000ccccffffccccffff0000000000000000faaafaaafaaafaaafaaafaaafaaafaaaffffffffffffffffffff0000ffff0000fff0ffa0f0f0a0a0fff0ffa0f0f0a0a0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffaaaacccc8888ffffaaaa0000000033332222333322223333222233332222
  | 1, 0 => 0xff00ff0000000000ff00ff0000000000ffff0000ffff00000000ffff0000ffffccccffffccccffffccccffffccccffffccccc8c8ccccc8c8ccccc8c8ccccc8c8cccc0000cccc0000fffffffffffffffffffffffffcccfccc0000000000000000ffffffff00000000ff00ff0000000000f0f0f0f0f0f0f0f0f000f000f000f000
  | 1, 1 => 0xfffff0f0ccccc0c0fffff0f0ccccc0c0f0f00000f0f00000f0f00000f0f00000ffffffaaffffffaaffaaffaaffaaffaaf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffaa0000ffaa0000ffaa0000ffaa0000ffffffff00000000f0f0a0a000000000ffffffaaffffffaaffffffaaffffffaaffffffffff00ff00ffffffffff00ff00
  | 1, 2 => 0xcccccc88cccccc88cccccc88cccccc88ffffffffcccc8888ffffffffcccc8888ffaaffaa000000000000000000000000ffff0000ffff0000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffcccccccccccccccccc00cc00cc00cc00cccccccccccc0000cccc0000cccc0000ff00ff00ff00ff00ff00ff00cc00cc00
  | 1, 3 => 0xf0f0a0a0f0f0a0a0e0e0a0a0e0e0a0a0ffff0000ffff0000cccc0000cccc0000ffffffffff00ff000000000000000000fffff0f0fffff0f00000000000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0a0f0f0a0a0f0f0f0a0f0f0a0a0ffffffffcccc0000ffffffffcccc0000
  | 1, 4 => 0xffffffff00000000cccccccc00000000ccccddddccccddddccccddddccccddddf00ff00ff00ff00ff00ff00ff00ff00ff0f0f0a0f0f0f0a00000000000000000ff00ff00ff00aa00ff00ff00ff00aa000f0f5f5f0f0f5f5f0000000000000000ff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 1, 5 => 0xa0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0ffffff00ff00ff000000000000000000ffffffffccccccccf0f0f0f0c0c0c0c000ff00ff00ff00ff0000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffccffcc0000000000000000ccc0cc80ccc0cc80ccc0cc80ccc0cc80ffffff00ffffff000000000000000000
  | 1, 6 => 0xff00ff00ff00ff00ffffffffffffffffcccccccccccc0000cccccccc00000000f0f0a0a0f0f0a0a0ffffaaaaffffaaaaffffffaa00000000ffaaffaa00000000ff00ff00ff000000ff00ff0000000000ffff0000ffcc0000ffff0000ffcc0000ccccaaaaccccaaaaccccaaaaccccaaaa00000000cccccccc00000000cccccccc
  | 1, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffaaffffaaaa0000000000000000ffffffaaffff00000000000000000000cccccc00cccccc00cc00cc00cc00cc00f0f0f0f0f0f00000f0f0f0f0f0f00000ffccffccccccccccffccffcccccccccc0000ffff0000ffff0000000000000000
  | 1, 8 => 0xf0f0f0f0f0f000000000000000000000f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0cccccccccccccccccccc0000cccc0000ffffffffccccccccff00ff00cc00cc000055005500550055ffffffffffffffff00005555333377770000555533337777ffccff00cccc0000ffccff00cccc0000ff00ff00ff0000000000000000000000
  | 1, 9 => 0x550055005500550055005500550055ffffa0a0f0f0a0a0ffffa0a0f0f0a0a0ffff0000f0f00000ffff0000f0f0000033330000333300003333000033330000ff00ff00ff00ff00cc00cc00cc00cc00ffffaaaaff00aa00ffffaaaaff00aa00ffffffffffffffffffffffff00000000f0f0f0f0f0f00000f0f0f0f000000000
  | 1, 10 => 0xccccc0c0ccccc0c0ccccc0c0ccccc0c033330000333300000000000000000000ffffffffccccccccffff0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffff0000fcfc0000ffff0000fcfc0000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffccccccccffffffff00000000
  | 1, 11 => 0xcccccccccccc8888cccccccccccc8888ffffffff00000000f0f000000000000000000000333333333333333333333333ff00aa00ff00aa00ff00aa00ff00aa00ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0cccccccccccc00000000000000000000cccc0000cccc0000cccc00000000000000005555000055550000555500005555
  | 1, 12 => 0xffff0000ffff0000ffffffffffff00000000333333330000000033333333ffffccccccccccccffffccccccccccccffaaffaaffaaffaaffaa0000ffaa0000ffffffffcccc0000cccc0000cccc0000000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fffcccfcccfcccfcccfcccfcccfcccfccc
  | 1, 13 => 0xfcccf000fcccf000fcccf000fcccf000a0a0a0a0f0f0f0f00000000000000000fffffffff0f00000fffffffff0f00000ffff0000ffff0000ffaa0000ffaa0000ffffffffcccc0000ffffffff00000000ffffffff00000000ff00000000000000ffffff00ff00ff00ffffff00ff00ff00cccccccccccccccccccc8888cccc8888
  | 1, 14 => 0xfffffffff0f0f0f0fffffffff0f0f0f0fcfcf0f0cccc0000fcfcf0f0cccc0000f0f0f0a0f0f0f0a0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff00ff000000ff000000ff000000fff0fff0f0f0f0f00000000000000000fffffffffcfcfcfc0000000000000000ccccffffccccffffffffffffffffffff
  | 1, 15 => 0xffffffffffff0000ffffffffffff0000fffff0f0f0f0f0f0fffff0f0f0f0f0f0fafaaaaafafaaaaaaaaaaaaaaaaaaaaaffffaaaacccc0000ffffaaaacccc0000aaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00cc00ff00ff00ff00cc00ffff0000cccc0000cccc0000cccc0000ffffaaaaffffaaaaffffaaaaaaaaaaaa
  | 2, 0 => 0xff0000ffff0000ffff0000ffff0000ff0f0f0f0f0f0f0f0f0000000000000000ffffffaaffffffaaffff0000ffff0000ffffffffffffcccc0000000000000000ccccccccccccccccc0c08080c0c08080ffffaaaaffffaaaaffffaaaa00000000cccc5555cccc5555cccc5555cccc5555ffffffff0000000000000000ffffffff
  | 2, 1 => 0xffff0000cccc000000000000000000000000ffff0000ffffffff0000ffff0000fcccfcccfcccfccc0000000000000000ffff0000ff000000ffff0000ff000000fff0fff0ccc0ccc0fff0fff0ccc0ccc0ffffff00ffffff00ff00ff00ff00ff00ff000000ff0000000000000000000000ffffff00ffff00000000000000000000
  | 2, 2 => 0xfffffffffffffffff0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc000000000000000000000055000000550000005500000055aaaaaaaaffffffffaaaaaaaafffffffffafaaaaafafaaaaafafaaaaafafaaaaaffffeeeeccccccccffffeeeecccccccc5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0fffff0000ffff0000ffff0000cccc0000
  | 2, 3 => 0xff0000ffff000000ff0000ffffaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffaaffffaaaaffffffaaffffaaaacfcfcfcfcccccccccfcfcfcfccccccccffffffffccccccccfffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 2, 4 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffffffff0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffccffccffccffccffccffccffccffccffccffffffff00000000ffffffff0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 2, 5 => 0xffffffaaffffffaaaaaaaaaaaaaaaaaaffffffff00000000ffaaffaa00000000f0f0fff0f0f0fff0f0f0fff0f0f0fff0fff0ffa0fff0ffa0fff0ffa0fff0ffa0ffffffffffffaaaaffffffffffffaaaaccccccccccccccccccccccccffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaffaaffaaffaacc88cc88cc88cc88
  | 2, 6 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffff00000000ffffffffffff0000afafafafafafafaf0000000000000000ffff0000ffff0000ffffffffffff00000000ffaa0000ffaa0000ffaa0000ffaacccc0000cccc0000ffff0000ffff0000ffffffffffffffff000000000000fffffffff0f0fffff0f0fffff0f0fffff0f0
  | 2, 7 => 0xffffaaaaffffaaaaffaaaaaaffaaaaaaff00ff00ff00ff000000ff000000ff00ffffaaaaffffaaaafafaaaaafafaaaaafffffffffffff0f00000000000000000ffffffffffffffffffff000000000000ffffaaaaeeeeaaaaffffaaaaeeeeaaaaffffffffccccffffffffffffccccffff0f0f0f0f0f0f0f0f0f0f0f0f00000000
  | 2, 8 => 0xffffffff00000000cccccccc03330333033303330333033303330333f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaffffaaaaeeeeaaaaeeeeaaaaf0f0f0f0f0f0f0f0fffff0f0fffff0f0fffffffffcccfcccfffffffffcccfcccfcfcfcfccccccccc0000000000000000
  | 2, 9 => 0xffffffffffffffffff000000ff00000033333030333330303333303033333030ffff0000ffff0000ff00000000000000ffffaaaaffffaaaaffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffffafafaaaaafafaaaaafafaaaaafafaaaa
  | 2, 10 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffffffff33330000ffffffff33330000aaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff0000000000000333333330000000000000000
  | 2, 11 => 0xff00ff55ff00ff55ff00ff55ff00ff55ff00ff00ff00ff00fff0fff0fff0fff0fefeaaaafefeaaaafefeaaaafefeaaaaffffffaaffff0000ffffffaaffff0000fffffafafffffafafffffafafffffafaaaffaaaaaaffaaaaaaffaaaaaaffaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffff0f0ffff0000fffff0f0ffff0000
  | 2, 12 => 0xff00aa00ff00aa00ff00aa00ff00aa0f0f0f0f0f0f00000f0f0f0f0f0f0000fccc0000fccc0000fccc0000fccc0000ccccccccccccccccccccffffccccffff0000ffff3333ffff0000ffff3333ffff00550055005500555555555555555555fca8fca8fca8fca8fca8fca8fca8fca8ccccccccccccccccfcfcfcfcfcfcfcfc
  | 2, 13 => 0x333300000000000033330000ffffffaaffffffaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccffccffcc000000000000000000000000ffffffff00000000ffff0000ffaaffaacc88cc88ffaaffaacc88cc88ff00ff00ff00ffffff00ff00ff00fffff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 2, 14 => 0xccccffffccccffff0000ffff0000ffffffff0000fff00000ffff0000fff00000cccccfcfcccccfcfcccccfcfcccccfcfffffffaaff00ff00ffffffaaff00ff00ff00ffff0000ffffff00ffff0000ffffffaaffaa00000000ffaaffaa00000000ccccffffccccffffccccccccccccccccffffffffffffffff0000ffff0000ffff
  | 2, 15 => 0xffff0000ffff0000ffff0000f0f00000ffff0000ffff0000fcfc0000fcfc0000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffff00ff00ff00ff00ff00ff00ffffffaaffaaffaaffffffaaffaaffaa000000ff00ff00ff000000ff00ff00ffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 3, 0 => 0xfcfca8a8fcfca8a8fcfca8a8fcfca8a833333300333333003333330033333300ff00ff00ff00ff00ffffff00ffffff00fffffffffffffffff0f00000f0f0000000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffff0000ffff3333ffff3333ffffcccc0000cccc0000cccccccccccccccc00555555005555550055555500555555
  | 3, 1 => 0xfffff0f0f0f0f0f0ffff000000000000ffff0000ffff0000f0f0000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffccccccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000aaaaafafaaaaafafaaaaafafaaaaafaf
  | 3, 2 => 0xffffccccffffcccc0000000000000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaffffcccccccccccc0000000000000000cccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffffff00ffffff00ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 3, 3 => 0xffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 3, 4 => 0xf0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f000f000f000f00ffffeeeeffffeeeeffffeeeeffffeeee0000ffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000ffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 3, 5 => 0xafafafaf00000000afafafaf0000000033333333333333333300330033003300003300333333333300330033333333330000333333333333000033333333333333333333333333333333000033330000ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffccffccccccccccff00ff0000000000ccccccccccccccccffffffffcccccccc
  | 3, 6 => 0xffff0055ffff0055ffff0055ffff0055ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c00000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffff0000ffff0000f0000000f0000000fff0fff0ff00ff00fff0fff0ff00ff00ff00ff00ff00ff00ff33ff33ff33ff33
  | 3, 7 => 0xffffccccffffccccffffccccffffccccffffff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 3, 8 => 0xccccc0c0ccccc0c0cccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafabbbbaaaabbbbaaaabbbbaaaabbbbaaaafcfcfcfcccccccccfcfcfcfcccccccccaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffff00ffff0000ff00ff0000000000ffffccccccccccccccccccccccccccccfffaaaaafffaaaaafffaaaaafffaaaaa
  | 3, 9 => 0xf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff0000000000005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333fff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 3, 10 => 0xcccccccccccccccccc88cc88cc88cc88aaaaaaaaffffaaaaaaaaaaaaffffaaaa00000000ffffffff00000000ff00ff00ffccffcccccccccc0000000000000000fffffffffff0fff0000000000000000000550055005500550000000000000000ffffffffffff0000ffff0000ffff0000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0a0
  | 3, 11 => 0xfffff0a0fffff0a0fffff0a0fffff0a0000f000f0f0f0f0f000f000f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0affffaaaa00000000aaaaaaaa000000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffffffffffffffffffffccccccccffaaffaa00000000aaaaaaaa0000000000000000ffffffff00000000f0f0f0f0
  | 3, 12 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ccffccffccccccccccffccffccccccccffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffccccccccccccffff000000000000fff0fff0fcf0fcf0fff0fff0fcf0fcf0ffffaaaaffaaaaaaffffaaaaffaaaaaafffffffff0f0a0a0fffffffff0f0a0a0fffaffaafffaffaafffaffaafffaffaa
  | 3, 13 => 0xffffffffffffffffffaaffaaffaaffaa000000003333333300000000ffffffffaaaaaaaafafafafaaaaaaaaafafafafaccccccccccccccccffccffccffccffccafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 3, 14 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00fffffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e000000000cccccccc0000000000000000
  | 3, 15 => 0xcccc0000cccc0000c0c00000c0c00000ffffff00ff00ff00ffff000000000000ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000fffffffff000f000fffffffff000f000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0fff0fff0f0f0f0f0ff00ff00000000000000000000000000ff00ff00ff00ff00
  | 4, 0 => 0xcccc0000cccc0000cc000000cc000000ffff0000000000000000000000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0000f000f000f000f000f000f000f000f
  | 4, 1 => 0xffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000ffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0ffffffffffffffffff0f0a0a0f0f0a0a0ffff0000cccc0000ffff000000000000000000003333ffff000000003333ffff
  | 4, 2 => 0xffffffffffffff000000000000000000fcfcececfcfcececfcfcececfcfcececffffffffffffffffcccccccccccccccc00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffffffff000000000000ffff00000000fcfcfcfcccccccccf0f0f0f000000000ffffffff00000000ffffffffff00ff00
  | 4, 3 => 0xfcfc0000cccc0000fcfc0000cccc00003333333333333333333333330000000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffffffffccffccffffffffffccffcccccccc00cccccc00cccc0000cccc000000ff00ff00ff00ff00cc00cc00cc00ccfffffffffcfcfcfcfffffffffcfcfcfc
  | 4, 4 => 0xccc0ccc0ccc0ccc0cc00cc00cc00cc00ff00ff00ff00ff00ffffffffff00ff000000000000ff00ff0000000000ff00ffabababababababababababababababab0000ffff0000ffff00ffffff00ffffffffcc0000cccc0000ffcc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 4, 5 => 0xffffccccffffcccccccccccccccccccc0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f00000f0f00000f0f0030303033333333303030303333333330000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 4, 6 => 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a00000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccfffaaaaaaffaaaaaa00000000000000000000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333fffafffafffafffafffafffafffafffa
  | 4, 7 => 0x3333000033330000333300003333ccccffffccccccccccccffffcccccccc00ff00ff00ff00ff00f000f000f000f0000000000000ffff000000000000ffffffeeffeeccccccccffeeffeeccccccccaaaaaaaaaaffaaffaaaaaaaaaaffaafffcccfcccfcccfcccf000f000f000f000fffffaaafffffaaafffffaaafffffaaa
  | 4, 8 => 0xfff0fff0fff0fff0ff00ff00ff00ff0000000000ffff000000000000ffff0000ffccccccffccccccffccccccffccccccfcfc0000fcfc0000fcfc0000fcfc0000fffff000fffff000fffff000fffff000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffcfcfcfcfcfcfcfcfccccccccccccccccc
  | 4, 9 => 0x333333333333333300ff00ff0000000000ff00ff00000000fffffffff0f0f0f0ffffffff00000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffff0fff0fffffffffff0fff0
  | 4, 10 => 0xf0f00000f0f00000f0f00000f0f0000ffffffffff00ff00ffffffff0000000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc00ff000000ff000000ff000000ff0000fffff0f0fffff0f0ffff0000ffff000003030303030303030303030303030303
  | 4, 11 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000fff00000fff00000fff00000fff00000ffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc
  | 4, 12 => 0xfffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0
  | 4, 13 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc00000f000f000f000f000f000f000f000f00fffffffffffffffff000f000f000f00000f000f000f000f000f000f000f000f0fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x64030040f0494190180103c18501017018010014160540a0501350100500400049403018110040050100304001001403018010000f50380400c01001404034060040050300400c0600140402c050040050100a018090014040180800400501c040180500140400c02004005
  | 5, 0, 1 => 0x100509001001404008050040050100a08c0100140400c010001250100600400061404028220040050100a0840100140400c0b004005074190101c0614070100301800506c0400c060054040182000400507c040180500540400c010001e50740400c1c00141b0101a018015
  | 5, 0, 2 => 0x6404004180ad404014010001e5074060000f06141d01005070005010030a80100141f01003018015074190282903d406014110040050100504001001419010010601250a00402806001406014010000f503804014010014270100301826503004018050014250100a004005
  | 5, 0, 3 => 0x1d064030700f5
  | 6, 0, 0 => 0xd8190100a0e8136074390e0060500060dc1d0640a0180f606c0a018140040f60d8190100a0a813606c350280605001609c34028060502660cc0402814004006074190100301826607419010140c83160640a018010c00f6038190100a0043060742f064040281360100a0182e0040060580e0b40a0501360742c0640a0700f6
  | 6, 0, 1 => 0x1c0a018140000f6038070100a05000607419028440700f60741910c030180f6074190100a0703d6074030184204c0f60381d0100310813606441010010c4126074040141300012606404018400f81360743f0100a0501360100a0183e0003d60743c010030181360b00402802004006074040501c00031606c040283b050016
  | 6, 0, 2 => 0x74041340301813606414044010c4126130190100a0501c60100a0181412c006010061283e04c0060640400c020f8136010061240500400606c040281404001607419010030e813606c410100a018016074190104811c136074190282a0c00f60640402810004306074190d003018136074190100304c466074191140a0180f6
  | 6, 0, 3 => 0x1c040281404000615c4f0741901006601c410100a01800613c1d064040184a60740400c10108136158040280605026606455150060503160741900c5301813606c0a018140440161484f07419010036074190283003c2b60640a01811004306144190100a01850613c1d06404018206074190100304c2b60740400c4e018136
  | 6, 0, 4 => 0x17c1901014004126074190105e0281360280b050010000f601c0a018140440061741d018140003160645c018140040f60740301811108136064351700605001613c1d01003018006074190181416c0f61681d06404028066010060143e04c0060100a01805004006074190100a164126160040280600400601014004000c41e6
  | 6, 0, 5 => 0x74191a40a0180f6074191a00402813607467018140006660181418c010000f6038040506300400606465028060501360d82d1900a018136030040181418c00613c1d06404018056064041703b0500160740405c0604c0060640418814004316064040184a04c616074020500003c3161301901003018136074190100a164606
  | 6, 0, 6 => 0x742d190030181360640400c060043060640a0503e0700f607c0402806050016074040504207031606404028060f85961bc070100a050006074330106e0501360741b0101a0181360741900c1303c1260106d018141b0006104040280b0040060100a0186b004006074191a803018136074190181303c1860381d0640404c186
  | 6, 0, 7 => 0x100a0e81400400601072018140040060b00a018010000f60382c0100a00400601006128420f813601014040630040060d00a018140040060100a05001000466104040186300400606c04018140043160280b050110040060302c0100a01800606404018010c031607419010170185960742c064040703160107101814004706
  | 6, 0, 8 => 0x7419010031e01360741900c1104c126064030183e04c0f603819010030f8136074190181104c18601c04018140003160181418c110040060100a050320040061dc19010030181360640a0ec140040f609c04028760502661d41d0640a0500f6064350283b050016074191d0040181360740413473018136074190101004c186
  | 6, 0, 9 => 0x1080018140040060740400c130001e61fc190280604c0f60740405c0610813607c1d0100a0507e601038018140040060107d0280600400607419010031d81360b0040281000400613c1d0100301842602806110010000f60747c01006014006074191ec0401813607419010481e81360100a018010003d60747906404028136
  | 6, 0, 10 => 0x28140040003c12606403018110f8136074190100a0703060100b050010003160741901003210136030040281400012620c1d0100a0500060741901003188136074190100a0508260381d0500003c316074190100504c1e60640400c100f8136064810181403c31607c1d0100a0183d60640400c0204c0160b00a01811004006
  | 6, 0, 11 => 0x2201921c030181360100a0084900400607404028060508660740401805004006074190183003c186074190100321413609c0402802050266074140400003c316074410180003c31607404028140007e6064041283e04c12607404028140c800601006014130040060741901003018506074250640a04c0f60741b0100a0501c6
  | 6, 0, 12 => 0x64040280600459606435018140043160100a124240040060b00400c0600400613c1d0640400c1260741b0100301813613c1d06404018186074040182004c006064040503e0703160748b0100a018596104040280100012607c1d010060141360d8190100a0081360640400c8a01813622404028060040060105513806050316
  | 6, 0, 13 => 0x74192400a0501c60748f0108e0501362340402806004006074190100a04c2960100a1d814004006064040ec140043161d41d0640405031607419028020c00f60640a0501c0040f61741d0640a018306074190101704c1260b00401801000316074190108c0501c6074250640a044136074040184a04c0060281404401000126
  | 6, 0, 14 => 0x38190100304c0160740402806000956064041540301813613c19010030183e60100a1881400400603019010030181362501d0100a018306074190100a0a859624c040181400400606481028920500f6064041b4141b01260100a2441400400617c1d018140000f60641418c0103c126074190105c0501c601c04028140001e6
  | 6, 0, 15 => 0x100a0189b004006074330100a05026606404268060501360b0190280103c1260744e0181403c3160744d0181403c3160640405c060f813607c04028020500160743c0109901813626051064040281360d8190100a25c1360740405063070006028141080103c1262585106404028136074190100a0e859606403018130040f6
  | 6, 1, 0 => 0x740401820108136064070100a0183060742c0100a0700060740427c0627813607419028140700f6074250640404c3160741900c2a04c0f6074190d40a0501c601014004000c41260640400c1004c016074190100a0185960100a21414004006074250640400c1360648701814274316074190100325c1360108e018140049c6
  | 6, 1, 1 => 0xd8190280604c0f6074040184a10813613c1d094190100a6064030181104c016064040180500400602806124010000f60380402849004006074330d00a0501360101418c010001e6074040282104c00609c0a018140980f60640a1100103c12607419284a005013606404028010f41260300402806124006058330100a050136
  | 6, 1, 2 => 0xd8190100a0401360742d1900a01859607419010030ec1360741900c2a0441360381d0640a0c00f60b004028010001e60100a12410004006074040180510813609c040281404026609c410100a0182660741929406050136074190d4030181360741901006164a460640a248140040f61441928c0a018136074190100604ca26
  | 6, 1, 3 => 0x7419010032a41360105c0181400400607c0c0100a01814607419028100c00f606404018630043062040a018140000f60d8190280604413607464018142a03160640400c0629c1360280612411004006010062301400400609c0a01814044266064040280b00430607419010032981360640415462050316064040501c004316
  | 6, 1, 4 => 0x6404018af04c616074390181400031601c040181418c0060b019010010c412607419018142b83160100a01842004306074190104a04c12607419010ad0503160741900c0604cac601014108010c412607404028020003d6074192ac0a050aa6074190102004c12607c0a018140040f607c0e0100a05001606c040181418c016
  | 6, 1, 5 => 0x74b50640401813607c040281404001607c410100a0180160640405c0604c0160b01b0100a0180160740400c13000126064020500103c3162d0040280604c0062cc0a0181400400617419018140043160740401813000186074b22ac0a05013607404028b110813613c19010030180160640400c3e2c0136074140000f0c41e6
  | 6, 1, 6 => 0x401805004005074540181400031607c0a018140440160d40a0181400400606404018200f813609c04018140983160d819010030181362dc1d0640301813606467018140046662601d0640400c1360300402806050006074190100504c1262581d0640400c1360100a2d81400400607419010140703160100a0503e070006
  | 6, 1, 7 => 0x10030183e04c00607419010170e813613c36064040280660100a00c060040060100b0506300400607419010170a8136074192e40400c1360100a0ec140040061d41d0100a05000607404028060c0b86074040080504c0060d8190100604c31613c1d0640400c2a601006124010003160b0070100a0180060380402814004006
  | 6, 1, 8 => 0x220193040a05013606404028010c012609c0a01814098c062fc67018140040060741928c03018136074192acbe05013606404018050f81360743c0100a018bd6074190183003c316074190100304c1c6074190100a018bc60100a2ec14004006074040142404c0060741900c060c00f6064040281407061609c042e806050266
  | 6, 1, 9 => 0x381d0100a0003d621c0a0181427400613c1d06404318066074040184204c18601c04028c50500060640400c0604c616074193100a0500f630c1d0100a01800609c342e8060501361304f0640400c0660280605001000ac606c04028140041261741d0640a0501c6074190100a3081360b0040280b004006074190100a008596
  | 6, 1, 10 => 0x1741d06403018136074190100a018bd6074190100333013607419028cb0501c6030190181403c3163281921c0a018136324190100301801607438018140000f6010c8018140040060740402849070006074250100a04c00607c040181400431601c04028140001260b004018630040060740400c4204c12609c0401814098c76
  | 6, 1, 11 => 0x1003018420f813634019028140040f6074190100a25c59601c3902806050006064810281403c1260742d190170181360100a018cf00400607404028100003d6074ce064040181362dc0a018140040062600402814004006038190500103c3160741900c0204c0f6260cd0100a050136064550181403c31607480018140000f6
  | 6, 1, 12 => 0x741900c02044136074d3010a00501360100a0501c00400607419010032481360740434806050136064140400103c3163440402806050136064410180103c3160100a124010001e60741900c0632c13607406014130000f60381d0100504c0060747c0100301800606404170140041260740a018110003d62501d01003018136
  | 6, 1, 13 => 0x64070100301813607419028061640f60381d064040285960100a05001000d66074040141004c006074190e40a018306074d50100a05000607c1d0100a0501c6010ba01814004006074190101306012607419010d40501c6074250640418c136074190100304c1e60101418c010001262501d010c6018136064040182004c016
  | 6, 1, 14 => 0x7419010032c01360740400c060040060100a050cc004006064040180504c016074041340a0183d603004028020500060b0040280100012617c19018140040f60643502814004126074190102a0801360280605001000c06074250100a108136074190100335c136074060141104c00601003018130040060742c0180003c316
  | 6, 1, 15 => 0x7404028140700060740400c2a04c0060640400c3e04c126074191040a0700f6064040084a0f81360100605001000c76074061100003c316064040183e04c186074190100a04059607c04028140041e607404018000f431606c04028d905001602802050010000f607c1d010030181361740a018140040060100a018d8004006
  | 6, 2, 0 => 0x28020501100400613c1d0640400c0260748e018142700f615c1d064040181360100a248140040061481d0640400c13610404028020040060280632c140040060d8040280604c0060d8193700a0181360100a36c140040060640400c0b04c01601c0402806124006074190280604459609c0402814098da60381d0640304c0f6
  | 6, 2, 1 => 0x64040282a004306074190100337c1360100a35c140040060100a378060500060100a02c49004006010030184204c01613c1d010060140060d8190100a0185960381d064030441360100a050dd0040060dc190100a018016064870281427412607419010170081363401901014004316074140000f0c41260741900c1004c0f6
  | 6, 2, 2 => 0x640400c06004006094190100a0f81360300a018140000f60740400c2a108136074190501c03c316010e00281400400606404028010c02b60741900c100441360d8190100618c1360741901006164316074190100302c13607c070100a018146018140f80003c316010061246300400609c040181418c2660741901003018596
  | 6, 2, 3 => 0x7419104040703160100a38c14004006064040282204c016388270100a018146148040281400400607419018630c00f607404028000f41e60b0270100a018266064061283e04c0f60100205001000316074190100a0841360d804028061081360741902806050e16074190101725c1360380a050010000f60740400c0604cb86
  | 6, 2, 4 => 0x1c040e0060500060640400c1300412607419050110703160740a018420c00f6064040181300418602814040010000f60100a05001000da60100a0181439c0161040a018010000f6038410100a00400607c040280b05001607419010033981360300402814040006030410100a018006074e50640400c136074e40100a018006
  | 6, 2, 5 => 0x10ea02806050006174190281400412606406128110f813607c040181418c0160741905c0604c0f60381d0640405c1363401d0640400c136260e90640a0501360380a0501100400607419010033a0136010061ac6300400613c1d064030180f613c0e0741901003606404128100f81362044d028060500f60300a01814044006
  | 6, 2, 6 => 0x2814040110040061040a0181100400606481200060500f60646d018141b00f63b4330100a050136074ec0100a0183d613c1d0640400c106074061240003c31617c1d064040501c63ac0402814004006074190102a04c18606404018af0f8136104040281000400607433010ba050136064540181400431607404014130001e6
  | 6, 2, 7 => 0xb0040282a00400607419010a0050f163c01f0100a05001607404028e305000613c1d06403018116074190100a0881360d8190100a04c12607419010130602b607c2c0100a0180160100a12401000126074192fcef0501360741901017040136064040183e04cee60100a1200600400609c0402814098126074040289e0501c6
  | 6, 2, 8 => 0x100a3e41400400603004018140003163e01b0100a018016074191a80a0183060744e150060503161340a018140040f607419010021281363dc19010f6050136074193d40604c0f60741901006050f46074190100331413607419010031e81360741905c060441363cc0a0181400400607419010020801360740401814000f26
  | 6, 2, 9 => 0x741901002014136074fc064040281362dc4f0741900c06606404028061640963ec0402806004006074333e80a0501360100a050e6004006018140040003c31613c1d2d41901006603804050010003160740400c0204c00601055018140003160000400c060040050740400c06278136074190283003c1260640400c2a0f8136
  | 6, 2, 10 => 0x1014040010003161040401801000316260fe064040501361dc190100a018306074040180804c00606480018140040f613c19010061283e63400402814004006144190100a0182660d8190101701813607c1d0181403c316074190e4030181363c00402814004006074e9064030181360100a018fd004006094190100a04c016
  | 6, 2, 11 => 0x144190d00a0181360741900c54018136074190100340c136018140440100031607404018630003d60640b0500103c316408190100a018016074190100a404136030190281403c1260100a0184400400606404028060510060640a0183e0c00f6074190100509013607c040281400412606404018010c01863fc2701003018136
  | 6, 2, 12 => 0x1900a01814004a860100a314140040060740a0501c0000f60100a1e8140040060744d200060500f6075070280605013606c04028020500160740402806164006074193700a018596064040280200430613c1d0640405c0660740400c851081360100605001001066075050100a01800607419028140c80f6074330100a051046
  | 6, 2, 13 => 0x741942c67050136074410100a07000606404204030181360b0190180103c316074190184a04c0f601c0402802050006018141080103c3160740400c02108136074190182004c0f60381d064040801360742506404028136074190cc0400c1364280a0181400509617c0401814004006064410280103c1260740401814420316
  | 6, 2, 14 => 0x74190104a04013606c041700605001606404018010f431606404028140050d6074190180504c0f60381d064040141360740a050110700062610c0100a0501360741901010080136028140040003c1e60e40a0181400400607403018130000f60381d0100304c0060104e0181400431603004028140001e6074040340604c006
  | 6, 2, 15 => 0x75100100a0501c60100a050010010f607404028000f412610404028010001e60285401814004006074190184a0441360740400c1004c00607419050630700f6074190100618c59607419018200441360640400c2a04c0160750e0100a018146074151900a050136064061100103c31607419028060f4ac62504f0740400c066
  | 6, 3, 0 => 0x30190100a0183062dc1d0640a0183d606404154140c412607c0402806124016074190100204c1860740a050420700f6011130280600400602814044010001e603019010140c412601002050630040060740402806108596075120640400c136074030181104c00607419010050401362504f0740431806606404019110f8136
  | 6, 3, 1 => 0x741901805044136064140040f0c4126
  | 7, 0, 0 => 0xe074040281407000700019104040280629c1370001d0f0040181418c1370001d0640445c140403170000e074190281404cac7000c906c04028060500170001d0644101117018317000190100a050e604c017000190100a018140051670001d0640402803040137000190181404c0103c3170000e06404050130043170001d06404028064541370001d0100a0191404c0070001d4482c064040281370001d0b00a0181104c007
  | 7, 0, 1 => 0xc906404028020500170001d0640446c1418c1370001d064430181418c0f70001d0100a018141082670011a074190100a0501370001d0181418c4204c0f70000e0740405063108137000ff144190100a0181370004f07419464040181470000c13c190100a0181470004f074190100a460067000fb064040280604c0170001902854018140f81370001d0640a0ec140441370001d144190100a040137000040280605011004007
  | 7, 0, 2 => 0x1d06517018140443170001d064040291e3981370001d0651d0100a0401370001d064060500103c3170001d064340181418c1370001d0100a0186b1081370001d064040506304c4670001d0640a00c060441370004f0640a018140040f70004f038190100a05001700019028140f8b004c0f70004f064040285501814700019010810281404c1270001d4703c0100a0181370004f07419010062301470001d094190100a018137
  | 7, 0, 3 => 0x1901002050630f81370001d011200181404c0070001d0281404c0003c127000f70106d0181404c0070001d23c190100a0501370001d0100a0181447c1370011a130190100a0501370001d064040e81418c1370000402885050420f81370001d1441902806044137000190280629c140441370001d0b0190100a0182670005d07419028020501370001d0b0190186304c0f70000e0742c0640418c1370001d0640402802360137
  | 7, 0, 4 => 0x1d064040284904c1270001d064410280604cac70001d0100a48c141081370001901014040130043170004f074190105c0181470001d3f8190101404c1270001910404018130043170001d0104e0181418c1370000007419010030a8136001220100a018140040070001d0104d0181418c137001210640402806050137000e2074190100a0181470001901113028060f81370001d064bf19c14040137000d0064040281404c017
  | 7, 0, 5 => 0x190cc04028140f81370001d01014040631081370001d0d00a018141081370001d0100a0504204c467000190100a019270f81370001d104040186310813700098074190281404c0f70000009c04028060502660005213c1d064040506370001d06404028144981370001d0cc041900a0501370001d0f02c0100a018137000044940a018140040070001d06404028064901370001d10c0a018141080f70001d0640a0501004cac7
  | 7, 0, 6 => 0x19104040283e2c01370001d0100a0181404cb870001d0100a0e8141081370012b0741901003018137000000d8190100a0181360001d064040292a0501370001d0b01910c0a0180f70001d0b00a0184204c0f70001d4a4190100604c3170000e0742c0100a108137000b70381d0640a050137000190100a0184404c0170001d06404028064a0137000000100a018490040060009413c1d0100a0501270001d0b01901006080137
  | 7, 0, 7 => 0xe074190100a33c1370001d0b0190101018c1370001d0b0190d00a0181370001d0b0190100a04c4670001d064061106304c0f70001d1f004028020500070001d224040280604c0070001d224193700a0181370001d0652c010030181370009407404028020501370004f06404028140400170001901814044130043170000402802050420f81370001d064040186304c3d70001d0100a0084904c0070004f064410100a018017
  | 7, 0, 8 => 0x4c064040181418c1370001d470190100a0181370001d0b0041340a0181370001d0100a0504204c7e7000191052e0100a0181370001d414190100a0181370004f07529064040280670001d0112d018141081370001d0181418c111081370002c06404028020f81370004f074040181418c0070001d0b0190100a0e81370001d064580100a04c1270001d10404028130001270001d06404028140703170001d0640a018cf04c0f7
  | 7, 0, 9 => 0xe0100a0503e04c0070001d0100a1242404c007000c90640417006050017000523ec4f074190100a70001d4c004238d70501370001d064040191418c1370001d0b019018630441370001d0b00400c0604c0070001d06404028064bc1370001d06404028f90501370001901006050130050670004f0640a018140440170001d0b0190100a04c2b700019028140443e2c01370001d0b0040284e0181370005213c1d0100a050427
  | 7, 0, 10 => 0x1d028061104204c0f700036064410100a018137000b7074191040a0181370001d0b004018130003170001d06404028143981370005213c1d0b0190100a70001d064430100a0183d7001300100a018140040070001d0100a0184204c3d70001d02814044130001270001d064040280604c5970001d0640402806051317000190100a018140049c70009807419104040281370001d064350181404c3170000a018140f8130000f7
  | 7, 0, 11 => 0x1d064040280604d3570001d01038018141081370001d064040ec1404c3170001d0107d02806108137000190100a018490f81370001d064040186b04d0670004f4d01d0100a0181470001d0100a018424cc137000190100a3141404c0170001d0640a050130700f70001d065320100a050137000190100a1e81404c0170001d0b00402810108137000b70741902814040137000190100a0184a0f81370000007419028060c00f6
  | 7, 0, 12 => 0x1d0100a019371081370001d14419010030181370001d064bf010480181370009413c04028060503e70004f07419028060500f70009807419028140441370001d234040280604c0070004f074190d40a0181470004c0100a018141081370001d0b4190100a018597000fb13c1d0100a018007000931481d064040501370005f064040181404c0170013606404028060501370001d0100a1d81404c0070001d064040281033c137
  | 7, 0, 13 => 0x4028062781404c0170001d06404028140981270001d4e8190cc040281370001d0641418c1303c1270001d0100a0191410813700139074190100a0501370004c3ec190100a0181370001d0b00a018111081370001d0b01901038018137000f0074190100a0501370001d0640632c8c0501370001d06404018144e01370004f0742c0100a0180070001d01080018141081370001d224190100a0185970000e074190100a050aa7
  | 7, 0, 14 => 0x4028140403e04c0070004c13c19028060500f70004c13c0e06404028147000410100a0183e04c0070001d0b019010800181370001d4ec04028060500070001d064040286b04c1270001d064ba0181404c0f70000e07419010ba0501370004f074190100a0ec1470000402802050130040070004c0b0190100a0181370001901c04028020501370001d144190100604c317000190100629c1404c3170009313c1d06404008147
  | 7, 0, 15 => 0x1d0100a1881404c007000b713c19028060500170001d06404028060513c70001d0f0040281404c12700019028060501303c6170000e064040281404c6170001d0651d0100604c3170004f074190100a00c0670000e074b20100a0501370001d064410100a04c1c70000e074190100a050f170001d0cc040288e0501370001d0b4640181418c1370001d06404018142a031700093074040181404c0070001916004028060f8137
  | 7, 1, 0 => 0x1d02806050424f81370001f07404028020501370001d224190100618c1370000a018140443e04c007000190e40a0181404c0170001d064430281403c1270001d028141081303c127000f70106d018141081370000007c04028060500160001d0113d0284e018137000ed038190100a0501370001d0100a008140040070001d33404028020501370001d06404028060003d70004f07451064040280670004f064040280629c147
  | 7, 1, 1 => 0x190100a0500103c1270001d064042e8140401370001d0640a050cc04c0f70001d06441010ba018137000c90640a018140040f70001d0b0190281303c127000f70b0190106d0181370001d06406050130c4ac70004f07419474040280670001d064040281404d4070001d0640a0501104c1c7000c906435028060500170001d064340281404c1270001d064410106304c1270001d0b0191a80a0181370001d4fc041340a018137
  | 7, 1, 2 => 0x1d064044f40a0181370001d0108e0181404c9c70002c06404028060043070001d0100a50c062781370001d0100a1381404c127000c9064040283b0500170001d50819010060501370005d0381d0640a0501370001d0104d0281404c1270001d0640a018d804c0f70000e074190100a36013700141074190100a0501370004f074192fc670181470004c13c190100a0501070001d0100a0189b04c0070004c13c1910404028067
  | 7, 1, 3 => 0x1d0653f0100a0181370010a0100a018140040070001d0100a2141404c0070001d22404028061081370004f0741902806050ac7000190100a0501004c6170001d0641418c1104c127000ff09c040280605026700019104040280604c6170004f0640401814004317000190100a018140f826700019010140f8b004c317000190181418c3e04c0f70000e06404050630f81370001d0b42c1900a0181370001d064040181404d067
  | 7, 1, 4 => 0x1d06404028130f41270001d064041d81418c1370001d064040194818c137000190100a0181451c1370001d06404028145181370004f074040181418c42700019028540181404c0170004c13c19028060501170001d06404028a63601370001d104040284204c1270008821c0a0181404c0070001d064ba018140441370001d0101404c000c41270001d01071238060501370001d0114501814510137000190100a0186b0f8137
  | 7, 1, 5 => 0x1d0b00400c061081370001d0114d028060501370014c2504f0740402806700093074190114b0181470001d0101418c130001e70002c1dc190100a0181370004f0742c064040186370001d0654a0100a018137000c9064040281404001700149074190100a01813700019028060501104c6170001d0640a1101303c127000c9064410100a0180170001d064040e0c50501370004f06404028140f8b07000fb13c1d06404018637
  | 7, 1, 6 => 0xe0747c0100a0500070001d028140444204c1270001d064040e01404c12700004028850504204c017000940740a0181404c0f7000940381d0100a0501370001910c0a018140f80f70001d064041f40a04c1270004f074040281400012700098074190101404c3170000a018141083e04c0f70000e0100a050420f81370001d064040180504c0070001d02806124130000f70000e074040284904c0070001d064410100a330137
  | 7, 1, 7 => 0x1901014040630f8137000190d00a018140f8137000190100a0503e04c4670001910404018630f81370004c064040281404c12700019011130280604c017000ff07419010030181370000e074193e80a0501370001d064410280204c0f70001d0b0040184204c317000b7074190181404c3170000e07419028cb0501370005d074190281404013700019010020506304c0170001d06404028103601370001d1f00a018140000f7
  | 7, 1, 8 => 0x1d0640a050cc0441370001d064040281404d5070001d0100a1d8141081370001d0114f028060500070001d0640402814538137000190100a0e8140f81370001d06404018cf04c317000c90640a018140440170001d064040291404c1270001d0b0190100a1e01370001d0b0190281104c1270001d064042001404c1270002c0640a0183e04c0f70000e0b0190100a0f81370001d0640a2481404c0f7000ff09c3402806050137
  | 7, 1, 9 => 0x190cc040281404c0170004f0742c0100a018427000b713c1d0640a0181470001d0100a01814274007000040284e018140f81370001d0640a018113601370004f07553064040280670001d06404018145481370001d064040086b18c137000041340a018140f81370001d064b90101404c3170001d064041881418c1370000e07419010be0501370004f2601d064040281470001d5440402806050137000fb13c1d0100a018427
  | 7, 1, 10 => 0x9307404018141081370000402814040420f813700094074410100a0181370001d0b004028130001e70001d0100a1241004c007000410100a018420f813700004018140f81300031700154074190100a0501370001d06404370030181370005213c190100a0503e70004f074190100a018cf700004028020504204c017000190280629ccb050137000040280605001000317000190181418c110f81370001d0b0190100a1d8137
  | 7, 1, 11 => 0x1d0640a018145580f70001d064410100a248137000190100a0183e04c3d7000933ec1d064040181370001d0284e150060501370002c064040280204c0170001d06404050130703170001d0640402814554137000f7064041b41404c1270001d064390e0060501370001d1f004028140400070004f074192e4040281470001d1f0410100a0180070009407404028140401370001d328190100a0181370004c2dc4f0640a018147
  | 7, 1, 12 => 0x1d0b4640281404c1270001d028061241104c007000190107d028060f81370001d5602c0100a0181370001d010062301404c0070004f0100a018140f80070009313c1d064060500f70009313c0e074190101470001d0100a2141404cb870004f0755706404028147000930742c064040181370002c06404028100f81370001d464040181404c0070001d0100a188141081370000c0100a0181404c00700019028061103e04c0f7
  | 7, 1, 13 => 0x1d064410280204413700088064870181418c1370001d0640a35c1404c0f70001d06404028065681370001d0b0190100a1881370001d1f00a018140440070000a0181404c010000f70000e0100a05013004007000940740a018140441370001d064042141418c1370004f07419010060503170000a01814044420f813700004028550181404c0070001901038018140f81370001901c0a0181404c0f70001d0640456403018137
  | 7, 1, 14 => 0x1d06c040181418c1370001d0105c0181404c0070001d064040281404d0f70001d0b0190100a0185070001d224190100a04c1270001d56c19010030181370004c13c19010060503170001d064040186304c307000190100a0184904c0170002c0640a018110f81370000e074190100a0510470001d0640a248140441370001901080018140f81370001d06404028480081370001d0b0190100a2101370004f074190100a0501c7
  | 7, 1, 15 => 0x1910c81028060500f70000007404028060003d60001d0100a0081404cb870001f0740a0181404c0f70001f0381d0100a0501370004f074195780a0181470001d064045740a0181370001d4c0cd010060501370001d570190100a0181370001901006050130c46170004f074190101418c127000190100a008140040070009413c04028060500170001d0640a050b004c0f70000e07419010d40501370001d02806050010000f7
  | 7, 2, 0 => 0x1d0b0190100304c1270001901c04028140401370001d064045840a0181370004f07419011600281470001901c410100a0181370001d0655f0100a0181370009313c1d064040501070001d4c02c0108e0181370001d0640a0501104c1e70008821c0a018141081370009313c1d064410100670001d01014108130c41270001d0b0190100604c1870004f07419010ba0181470001d0100a214141081370001d0b40402806050267
  | 7, 2, 1 => 0x42044d028060501370001d0640400c06360137000c90640401814004317000880b01921c0a0181370001d0b019010130c41270004f06404028060506170001d0100a0184204c3070001d06404029640501370001d064410100a35c1370001d0b0190100a21413700019028140f81303c12700019160040280604c0170000402814040130040070001d064040281458c1370001d0640402806588137000410100a01813004007
  | 7, 2, 2 => 0x942dc1d028060501370001d06404018145981370005d074190181404c3170001d06404018d804c3170009313c1d064060501170002d1900a018140f81370001d064045940a0501370001d064330100a0501370001d4a4040280604c00700000064060500103c3160004f07404028141081270000007419010030081360001d4e8190100a0181370004f07419010030181370001d06404050cc04c3170001d06404028060b8137
  | 7, 2, 3 => 0x1f074410100a0181370001d06569028060501370001d0640a35c140441370001d10404028060003d70001d0b01b0100a0181370001d0100a050100040070001d064410100a2c0137000fb13c1d064040281270001d0b019011680181370000a01814044130040070001d10404028060040070001d064020501303c3170001d064040280659c1370001d2cc0a0181404c007000190280b050130040f70001901c0a01814044137
  | 7, 2, 4 => 0x19104040283e04c1270014c074190100a018137000190100a018140056c70005d13c1d0640a0181470004f074190100a018d870001d0100a2d81404c0070000c064040181418c1370008906404028060f81370004f074190100a050cc7000190100a018145ac1370000e074195a804028137000fb074190100a00813700052074190281404c0f70001f0740402814040137000ff0100a018140040070004f0742c06404028127
  | 7, 2, 5 => 0x1f0740a018140441370001d0d40a0181404c0070001d22419010170181370000e074191040a04c0f7000190100a018140980170001d06404028065b41370001d064670181404c667000190181418c130040f70000e064040506304c01700019010550181418c1370001d0640a050112c01370001d0b419010170181370004f064040181418c3e70001d028060501100400700093074190101404c1270004f07419028020500f7
  | 7, 2, 6 => 0x1d0100a5c41404cb870001d064410100204c3170001d0640632c1404c317000190106d0181404c6c700019104040280b04c0170002c0640400c060f8137000190100a0186b04c0170001d1f00401814000317000190100a018145c001700094074040181404c31700004018141083e04c3170001d06404028145bc1370001d01006124130003170001d5b8190100a01813700000074040180504c0060001d064043bc0a050137
  | 7, 2, 7 => 0x5207419104040281370001d06404029750501370001d5d0190100a0181370001d46404018141081370000c0100a018141081370002c064040183e04c3170001d064061ac6304c0f70000e074190106b18c1370001d064042481404c3170001d0100a0181404d0870001d5cc04028060501370001d0100a0ec1404c00700019028140443e04c1270001d064040184901413700088065720100a018137000190108120006050137
  | 7, 2, 8 => 0x4f074190280632c1470001d01117018140003170001910c0a018140040f7000190100a1d8140f81370000a01814108130040f70000e0100a0504204c0170001d0100a00c0604c007000b724c4f074190181470000402855018141081370001d06404028021101370001d06404028145dc1370009413c1d0100a0181470001d01006230141081370004f0100a018141083e70001d5d804028060501370004f0740402806124007
  | 7, 2, 9 => 0x4f0b0190100a0183e700019104040186304c0170004f074190100a2481470001d5ece90640a0181370001d0640a018145e8137001790100a018145e0137000045640a018140040070001d144040280604c0070001d064020501104c317000040280629c1404c007000fb13c190100a0183e70001d0b019464040181370004f0741910404028027000190280b0501104c0170000c0b0190100a018137000ff09c0402876050137
  | 7, 2, 10 => 0x4c2504f0100a0181470005207419028140441370002c0640a018130040f70000e0b0190100a04c0170001d064410281004c0f70001d064410117d0181370017c0100a018140040070002c064040285501813700019010140406304c0170001d4c0042381404c12700004028140f8130001e7000190d00a0181404c0170001d0100a2ec1404c007000190100a050130044670001d0b019010062301370001d0650b0100a050137
  | 7, 2, 11 => 0x1d5fc0402806050137000040284e0181404c0170001d4a4190100618c1370001d064040081404d0670004f07419028020501170009306404018140f8137000041340a0181404c01700088064870281404c1270001d474040280604c0070001d06434028060502670001d0105c018141081370001d0100a5c414108137000190100a0e81404c0170001d0117e0280605013700019010720181404c0170000e0742506404028137
  | 7, 2, 12 => 0x1901c040181404c3170001d0640a1200604c0f70000e074190100a120137000190100a188140f81370000007419028140700f60004f074190100a0501e70001d0640a02c1404c0f70000e074191040a0441370001d0b0190105c0181370001d06404028130c01270001d2fc670181404c007000190181418c1104c0170001d0640a018141b00f70001d064041ac1018c13700000074190100a018596000c9074190100a0501c7
  | 7, 2, 13 => 0x1d0100a018146081370005f07419010020501370001d064061ac63044137000190100a018130043d70001d0b025064040281370009413c1d0100a6041470001d0b0190100a25c1370001d0640435c1404c3170001d0280605013000ac70000c064040280605000700004028140404204c017000410100a0184204c017000040181404c010003170001d06404028066001370001d06c040281404c1270005213c190100a050017
  | 7, 2, 14 => 0x190107d0280604c0170004f0100a0181400400700004028140f8b004c0070001d064350181418c1370001d0640a150620501370004f064070100a0181470001d028060501303cb870000e074040281404cb870001d4a404028061081370001d0100a610060500070001d0b0190282a04c0f70002c064040281004c0170001902806110130040f70001902806050010000f70000e06404028140040070001d064040181460c137
  | 7, 2, 15 => 0x1f074040181404c3170001d06404028066201370001d064410100a11c1370001d10c4d028060500f70001d064410100a0185970001d0b0040186304c0070004f074190100a35c1470001d06404028060502670001d06404050b004c3170001d0640461c0a018137000000100a008140040060000a018140444204c01700019010380181404c0170001d06404028146181370004f075850640a0181470001d0100605001000317
  | 7, 3, 0 => 0x190100a214140f8137000c907419010030181370001d06404028064781370002c0640a0181104c0170001d010c80181404c0070001d44004028060501370001d064040ec1418c1370001d0644102810044137000b71481d0640a0501370001d064410100a02c13700019010800181404c0170001d0100a62c141081370001d064040198a18c137001890640402806050017001300108e018140f81370001d0640402814274127
  | 7, 3, 1 => 0x1d0d40a0181410813700098074040281404c0070004c06404028060500170000e074190501303c31700098064270100a0501370001f13c1d0100a0181470004f0758d06404028067000b713c1d0640a008147000000741900c0604c0f6000000381d0640400c1360001d394190281404c0f70004f074190100a050b0700019010140f8130c41270018c074330100a0501370001d0640402848040137000190100a050010c4127
  | 7, 3, 2 => 0x1d104040280604cb870001d065190101404c1270000c064040281404c127000b70740a0181404c0070001d0100a638060501370001d0640a02c140441370001d064390280205013700083074190100a050137000190100a050100040070001d3a419028020501370001d144190100618c137000190100629c1418c137000191040402806004007000190100a0183e04c3070001d0640a050e604c0f70004f07419010e0028147
  | 7, 3, 3 => 0x52074190101404c3170001d0651d0100618c1370001d0640402943018137000190281404c0103c1270001d0100a018cf04c0070001d0100a0ec14108137000190100a1541404c1270001d0b0190d40a0181370004f06404028140f81270001d0658f01006050137000fb074190280604c0f7000fb0381d06404028137000190100b050130043170001d0640a120060441370001b0100a018140f81370001d0100a0501004cb87
  | 7, 3, 4 => 0x1d028060501104cb870001d0100a138060501370001d0100a00c061081370001d0b0190100a0ec1370001d064040281404c3270001d0b0190282a0441370001d644190100a0181370001d0104d028060501370001902806050110040070001d06443200060500f70001d010062788c0501370001d2e4040281404c007000ff09c04028020501370004f0381d0640a0500f7000190100a050b004c6170001d0100a0199004c007
  | 7, 3, 5 => 0x1d0640a0500103c1270001d0100a124130001e70001d0f004029930501370001d064041701404c1270000007419010030401360001d0b0190100a2981370001d14404028061081370001d3941910404028137000040280629c14108137000d0074190281404c0f70004f07419010020503170002d1900a0181404c0170001d01117018141083170001d2248b0100a0181370004f064040280b0500170004f075920100a018147
  | 7, 3, 6 => 0xfb074190100a0401370001d474040280610813700089064040280604c0170001d0100a050130700070001d0104d200060501370002c064040280629c1370001d0640a15002050137000190100a009140f81370001d0b019011170183170001d1f004028140001e70001d064060506304cac70001d064140401303c3170001d064410100a3981370001d064410181303c3170000e074191040404c3170001d064040281404c7e7
  | 7, 3, 7 => 0x1d0640a050113981370009424c4f074040181470001d064040281404d9470004f07419028140400f70000e074190501104c3170001d2fc67018141081370001d06404028064cc1370004f074191040a0180f70004f0381d064410100a70004f064040181418c017000190101418c3e2c0137000000741900c060441360004c1484f064040281470001d39419028140441370001910404028130041270000e074190100a110137
  | 7, 3, 8 => 0x2c0640400c0604c0170001d4a4190100a04c1270001901006230140f81370001d028060504204cac7000fb0741902806044137000d007419104040281370001d065720100a0081370004c0640402806050137000190100a018140059770001d0640444c0a0081370000401814108130043170001d0101418c130001270007c01c0402806050007000190100a0199604c6170001d064040199518c1370004f0740402806050007
  | 7, 3, 9 => 0x4f07419668040181470001d0b0190280604cac70001d0640a018140700f70001d064060501303d0670000e074190101404d0670004f0381d0640a0501170002c06404018130043170001d064410101004c3170004c13c04028060500070001902814044130041270001d0100a05013000d670001d065990100a0181370004f07419010061ac6370004f6601d064040181470001d010ba0181404c0070001d0b0192fc67018137
  | 7, 3, 10 => 0xfb13c190100a018017000190105c018140f8137000d007419028140441370001d064040299d050137000190100a1d81404c0170001d0b00401863108137000b7074190181418c1370001d224190100a0a81370001d064040198a04d0670001d0640a018142700f70001d6700a0181466c1370004f0100a0181410801700004028060501300061700004028141083e2c013700098074190101418c1370001d0b4640283a050137
  | 7, 3, 11 => 0x741901014070316000040281404c010001e70001d064140401104c3170004f0b0190100a0180170002c064040283e2c01370001d0640402c1404c3170004f07419104040281070001d064410181104c3170001d010060500003c3170011a13c1d064040281470000e074190106e0501370001d0640a3141404c0f70001d0640a1e81404c0f70001902855150060501370001d06404028440401370001d6780402806050137
  | 7, 3, 12 => 0x1a3074190100a0501370004f075a20100a0181470001d06404028066841370001d06404029a0050137000c90100a018140040070001d0b004028130001270001d064b90101418c137000190100a2441404c0170000003004028060500060005f074190181404c0f70005f0381d064040501370001d064350281404c1270001d224190100a0e81370001d064040186333c137000190100a0181467c0170001d0640402876050267
  | 7, 3, 13 => 0x1d06404018146981370001d0100a018d804c0070001901006050010003170001d69419010030181370000002806050010000f60000003804028140040060009807404028141081370001d028062781404c0f70000e074040289e0501370001d064270100301813700093064040181404c0170001d0100a050cc04c0070001d0100a018146901370011a1304f064040281470001d0b019010030a8137000190108102802050137
  | 7, 3, 14 => 0x960742c06404028137000040181418c3e04c0070004f074190100a1200670001d0100a050010001e70001d01006050130c4b870001d02802050130000f7000b70740a018141081370001d1f0190100a0183070001d064040501004d0670004f07419028140401170001d0b0190102a04c3170000402806050630040070004f074190100a02c1470001d064410100604d0670005d0740a0181404c0070004f074191040a018117
  | 7, 3, 15 => 0x1d0108e0181469c137000941481d0100a0501370001d0640445c140c41270001d064040506304c1c70001d064410100a1e81370001d0100a018cf1081370001d3f81901002050137000ff074330100a0501370001d064040280304c127000980742c064040281370001f074040281404c1e700000064040184a0f8136000b73ec1d0640a0181370000e07419010030181370001d06c04028d9050137000190100a1881404c017
  | 7, 4, 0 => 0x9413c1d0100a0081470005f07419010140401370005f07419104040181370004f0740402806050b870001d064060501104d0670004f0742c064040282a70001d0643402876050137000b713c0e074190281470001d2e404028141081370001d0100a018140006670001d144190100a04c1270004f6a01d064040281470001d06404028021241370001d064410100a314137000360b0190100a018137000b70742c0640a018137
  | 7, 4, 1 => 0x1d0640a31414044137000000100a050100040060001d0100a36c1404c0070001d06404050e604c3170000010404028060040060001d0640a1e8140441370001d10404028062781370001d06404028146ac1370001d0651d0100a04c1270000e074196a8040281370001d064bf19c7a0501370001d0b0192e4040281370001d394190101404c3170001d064046a40a0501370000e074190e40a050137000040280629c9e050137
  | 7, 4, 2 => 0x5f07419018140441370001d0100a2481404c007000190100a2141404c017000ff09c0a0181404c0f70001d06404028490901370001d06404028146b4137000fb074190100604c3170001d0100a0504204c1c70001d064bf19c1404c1270004c13c19010060506370001d06404028146b01370001d064580100a008137000190d40a018140f81370001d104040280204c0070001d0280632c1404c007001300108e0181404c017
  | 7, 4, 3 => 0xb713c1d064410280670000002806050110040060001d0280627814044137000190100a0ec140f81370004f074190100a050e670001d0b0190100a04c1c70004f074190181403c3170004f0381d0640405031700019010060506304c6170001d0640a05013048ac70001d0b019028060c00f7000190101404c010c41270001d06404028146b81370000013c1d0640400c0660004f074e5064040281470002c0100a0183e04c007
  | 7, 4, 4 => 0x1b0100a0181404c0170000e07419028540501370001d3a4190281404013700019028064503e04c0f70001d3e0190100a018137000d0074190101404c3170001d0648d0100a0181370001d3a4191040a0181370001d0101418c4204c1270001d028020501104c0070000007419010170181360004f074194c8040281470001d0640402806520137000190100a018130043070001d06404019af18c137000b713c1d0640a050107
  | 7, 4, 5 => 0x160742d02806050137000c9064040181418c0170001d0b0190106304c12700037074190100a0181370001d0b01928c0a0181370004c13c04028060504270001d065b0028060501370001d06404050010c41270001901117018140f83170004f0640402814004127000931484f074190101470001d010ba018141081370001d0100a138620501370004f4d8190100a018147000190100a00c060f81370001d0643902814040137
  | 7, 4, 6 => 0x1d0100a6c8060501370004f3401d064040281470001d2242d1900a018137000ff09c04028140401370005d074190181418c1370004c13c2c064040280670001d028850504204c0f70001d06404018633601370001d5ec190100a018137000ff09c410100a01813700004028060504204c6170001d065b11040a0181370001d0b019010ba0181370001d06404028060043070001d06404050cc18c1370004c3ec4f06404028067
  | 7, 4, 7 => 0x4f0741901014040317000070100a0181404c00700094075b50100a0181470001d06404028140700070001d06517150060503170001d065720280604c0f70004f07419104040183170001d6d0190100a0181370009313c1d010060500070001d06443010030181370001d065130280604c0f70000e07419011130281370001d064046cc063601370001d06404028020502670001d064040184404c3170001d064020506304c0f7
  | 7, 4, 8 => 0x1d0640a15014040137001492dc1d0640a018137000190100a450100f8137000ff09c0a01814044137000c90100a018141080170001d0b0040284204c127000b7074190281404c1270001d064040282a04c307000192fc67018140f81370001d0100a35c1404c0070004c24c19010060501370001d064450100a0181370001d06404028021ac1370001d06441010170181370002c064040280604c6170001d0640a0196204c0f7
  | 7, 4, 9 => 0x1d028020504204c0f70001d0640a0195a044137000c90b0190100a0180170001d028060500003c3170001d0640a6d81404c0f70001d01c04028060500070005d0740a018141081370001d06404028cf04c1270001d06404018140703170004f074190181404431700019028060503e04cac70001d064330281404c0f70001d0100a050cc1081370001d0f004028020501370004f074190100a0184470000e0753a06404028137
  | 7, 4, 10 => 0x1d064410100218c1370001d010e00281404c0070001d0640632c1418c137000f7260190100a0501370001d06404028066e41370001d06404028130c02b70001d064046e0060501370001d1f0040181418c0070001d10404028851081370001d0b0190100a33013700094074040181418c1370001d6dc190100a018137000040181418c420f81370001d06443028020500f70001d0100a050b004c0070001d010061246304c007
  | 7, 4, 11 => 0x1d065720100a0401370001d064042481418c1370001d6f404028060501370001d0640444c0a0401370001d064046f0060501370001d0b0190280204c0f70001d064043141404c3170000e0100a018140040070001d43004028020501370001d064041e81404c31700019010062301404c017001bb065720100a0181370001d6e804028060501370005d0742c0640a0181370001d06434028020501370001902806450110f8137
  | 7, 4, 12 => 0xe0740a050130000f70001d02885050111081370001d064040181404c5b70001d0100a138020501370001d0640400c0604c0070001d0104d028020501370001d011c20280605013700004028140f8130001270001d0100a7041404c0070001d065c00100a0181370001d6fc19010030181370001d6f80a0181404c0070004f0741901006051067000192040a0181404c0f70004f07542064040181470002c06404018630f8137
  | 7, 4, 13 => 0x1d0280632c141081370001d065c40281404c0f70001d3f8190181404c0f7000040280b050130040070004f70c1d064040280670001d06572028060441370001d06513028060441370004f074190100a314147000000100605001000316000190105c0181404c0170001d010062781404c3170004f074190100a1e81470001d06433104040281370001d0640205063044137000190100a050010001e70001d5b8190280604c0f7
  | 7, 4, 14 => 0x2c0100a018420f8137000b70640a018140f81370014913c1d064040280670001d0640471c1404c3170001d0100a248141081370005f13c1d064040181470001d0640a0184904c0f70000e074190100a1241370004f07419011c6028067000943ec1d0100a0181370009806404028140f81370001d06c04028060501370001d064040506304c1e70001d10404028021081370001d01002050130003170001d06404029c5330137
  | 7, 4, 15 => 0x1d064040280604dcc70001d34c04028060501370001d72c190100a0183070004f0740402806278147000190106d018147281370001d06433028140441370001d72404028060501370001d0640a0084404c0f70009413c1d028060500f70009413c0e074040281470001d0b0190280632c1370001d065c80100a0181370001d0b07c0100a0180070001d064040280204c3d700052074040281404c007000940742c0100a018137
  | 7, 5, 0 => 0x1901c040181418c1370001d02802050111081370001d064040e0020501370001d0640473c060501370001d064041f40a0081370004f07404028020500070004c13c190100a0501270001d73804028060501370001d0640a0181159c1370001d73404028060500070001d0b0190100a2481370001901081028140401370001d064042e81404c127000b713c1d06406050317000190100a018cf0f813700019104042040a018137
  | 7, 5, 1 => 0x1d0b019028020441370001d06404200020501370001d0100a0504204c1e7000190100a050130486170001d064041a40a0181370001d0640435c1418c1370000e07419160040281370001d02814040130000f70004c06404028020501370001d0100a0181439c1370001d1040a018130000f70000e074410100a04c007000040181418c130040070001d0640a019d004c0f70001d064390181404c3170001d3a4190181404c317
  | 7, 5, 2 => 0x1d01006050630040070009407404028060500070004f074190e40a0181470001f0100a018140040070004f074e90640a0181470001d010061ac6304c007000ff09c040181404c3170001d0b0190100a04c1e70001d06404028490401370001d3f81901014040137000040285513806050137000192040a018140441370001d06441011c40281370001d3f81910404018137001d10100a018140040070001d0640402802450137
  | 7, 5, 3 => 0x1d0100a35c141081370001d065c402814044137000933ec4f074190100670001d3f819018140441370001d064040280604dd27000430100a01814004007000070100a018141081370001f074040181418c1370009413c1d0100a0501070009313c1d01006050427000c906404028140041270009413c1d104040280670001d06404028060c00f70000e0740a0501104c0070001d06404050632c0137000190100a0503e04c1c7
  | 7, 5, 4 => 0x1d064580100a0401370002c0100a018130040070001d104040281004c007000190101418c3e04c1270002c064070100a018137000f7064041b4020501370009313c1d0b0190100670001d064540181404c31700019010064503e04c317000190d40a0181404c0170004f3fc270100a0181470001d0640a018490441370005d074190281404c1270001d06404028d804c1270001d0640402806051d37000000640a0500103c126
  | 7, 5, 5 => 0x1d0100a050422c01370001d0b50c02806050137000190100a0ec1404c0170001906c0402806050017000eb074040281404c00700075074190100a050137000ff09c042e8060501370001d0640a018140980f70000e074190100a050267000190100a018147541370000e074190506304c0f70001d064040281404dd4700019010ba018140f81370009413c1d028060501170000e074192840a0501370001d0b0190100a35c137
  | 7, 5, 6 => 0x1d1040a0181104c0070000e074190100a4781370001d064410100a75c1370000e075100100a0501370001d010e0028141081370004f07419028540181470004f06404028064503e70001d0640a0186b04c0f70000e074190100a1ac137000190100b0506304c0170001d0100a018141b0007000f70741901003018137000190100a019d60f81370001d06404029710501370001d010850504204c3170001d0b46402802050137
  | 7, 5, 7 => 0x1f0742c0100a018137001da074190100a0501c70001d0100a1241300012700052074190101418c1370001d0640a019d904c0f70001901117018140043170001d0100a1200604c0070001d0b0190100a2c01370000007404028140700060001d1f004028c5050007000190100a00c0604c0170001d065720100604c3170001d0b004028060040070001d028140401104c007000190100a018147601370001d0100a02c1404c007
  | 7, 5, 8 => 0x4f0741901002050637000000741901006080136000f007c1d0100a0501370000e0740a0504204c0f70001901c0402806050007000190100a01814004a8700016038190100a0501370004f07404028850504270001d064040181476c137001bf0100a018140040070001d0640400c061081370001d1f0040281400012700094074040281404c1270001d0b019010e00281370001d224190100a00813700004028141083e04c127
  | 7, 5, 9 => 0xe074190d00a050137000190100a050cc0f81370001d064410100a018267000040280b0504204c0170001d0640a0501303c4670001d064410186304c0f70000e074191040418c1370001d0b019010067741370001d02806278cb0501370004f074195c8040280670001d0b0040282a04c0070002c064040283e04c1270004f07419011130280670001d0100a019dc04c0070001d064330101404c3170000e0741910c0a0500f7
  | 7, 5, 10 => 0x19028020503e04c0f70001d065e00100a018137000192fc670181404c0170001d77c190100a0181370001d0640a0e81404c0f70001d06404018147781370000007419010061281360005d0640a018140f81370001d0b01901003008137000190100a018d80f81370001d42864028060501370000e0742c0640a04c0f70001d0640400c060f81370001d06404028140402670001d010020504204c3170001d064140406304c0f7
  | 7, 5, 11 => 0x1d06404028030a8137000942dc4f0740a018147000523ec1d064040281370000e0741978c040501370001d0284e0181404c0f70000e074040284e0501370004f074190cc040281470001d788190100a0181370001d0b0190100204c3170001d1340a0181404c0f70000e074041340a0501370002c064040280b04c0170001d7440402806050007001e107419010030181370005207404028141081370001d064040286b040137
  | 7, 5, 12 => 0x1d065e50100a0181373b41d064bf010060501380001d065e40100a050137000000740400c0604c0060001d394040281404c0070001d144190100a0a8137000520742c064040281370001d0f004028140401370004f07404028020504270001d0640a018140442670001d0652c0100a0181370000e0741905063044137000c3074190100a018137000190280605013004ac70001d3e01b0100a01813700019010810181404c317
  | 7, 5, 13 => 0x1d0b019011e70181370001901c04028c50501370001d06443028140400f70001d028140404204c0f70001d0640a0186b0441370001d0100a050e604c007000000100a050010001e60001d1040a0184204c0f70000e074410100a1081370001d0181404c0003c3170000e0740405013000317000fb13c1d06404028027000040181418c4204c0170005213c1d0640a0500f70001d0640a798140441370001d1f03902806050007
  | 7, 5, 14 => 0x940100a018140f81370000007419010060141360009313c1d064040501270002c064040186304c0170001d064340281404013700004028061243e04c007000041c40a018140040070001d064410101018c137000fb074040280604c0070000e074190100a04c3d70001d064043d80a0501370001d064410100a04c4670004f064042040a0181470001921c0a0181404c9d70014c13c1d064040280670004f0742c06404028027
  | 7, 5, 15 => 0x4f074197b0040281470001d06404019eb18c1370001910404028020f81370001d010061ac63108137000190280632c140f81370001d1900a018147a81370001d064410100a0e8137000040281404c010001270007c0100a018140f80070001d0100a018147a41370001d0b0190281004c0f70001d06404029e80181370001d01117138060503170001901c040281404c1270001d064040184904c3170000e074190284404c0f7
  | 7, 6, 0 => 0x1d104040284e0181370001d0104d02814040137000f0074040281404c007000190100a248140f81370009413c1d010060503170001d104041340a0181370001d0100a018fd04c0070000e0740a050111081370001d064380181404c0f70001d06404028066281370000e0741901038050137000190100a02c140040070000e074190107d0281370004f0740a018140000f70004f0381d0100a050007000930741901002050137
  | 7, 6, 1 => 0x4f074190100a0184970001d064800181404c0f70001d054190100a0501370000e07419010800501370001d0641404063044137000d0074040281404c0070001d0640402c1418c1370001d0640a0501104c4670001d06441018630441370004f07419011c40281470004f074fe064040181470001d06404028147b81370004c0640a0181404c0f70004c038190100a050137000190100a019ed0f81370001d0100a13814040137
  | 7, 6, 2 => 0x1d0640421c030181370002c0100a0184204c017000b70640a0181404c0170001d10404028101081370001d064580100604c3170000e07419028140700f70001902802050110f81370001d01014040130003170001d224190100a25c1370001d10404018130003170001d0640a0e8140441370001d0100a050010001270005213c1d064410100a700098064040281404c0170001d0640a0191404c0f70000e0742c0640a044137
  | 7, 6, 3 => 0x1901c39028060501370001d06441011f10181370001d010060506304cb870001d0100a0184404c0070001d0640a1101004c0f7000190100a05013185f070001d0b0190102a18c1370001d0b0190100a37c137000190100a018cf04c0170001901006050630040070001d064040281004c3d70001d0284e018140441370001d1340a018140441370001d065ef0100a0183d70001f074040281404c1270001d06404018130c0187
  | 7, 6, 4 => 0x1d4c00423802050137000f70100a018140040070001d02814040111081370001d064040e0140401370004f074197c8040280670001d0100a02c141081370001d064041f40a0401370001d1040a018111081370004f07419160040280670001d06441010380181370004f07404028140400070001d01814044130003170005213c1d0640a0501170004f074410100a0180070000402806050010007070001d408190100a018137
  | 7, 6, 5 => 0x1d0b019028100441370001d0b0190100a02c1370001f0740402806050b870001d06404200140401370001d0640402806051f470001d06441010800181370001d1f019010030181370000006404050010c41260009313c19010060503e70001d0640a0181104c3d70001d06404029f30501370004c06404028140401370004c064410100a0181370001d0b0190100a018597000f70646d0181404c0f70001d0100a12006108137
  | 7, 6, 6 => 0x190100a050130700170001d0b0040282a1081370001d06438018140441370001d0100a050427d81370001d0100a018140700070001d01006050130010670004f0740a018140440070000006404028060043060001d394190101418c1370001d0640a0181404cac70000402806050420040070000e0742d1900a050137001f50640402806050137000190100a35c140f81370008806487028020501370001d0640402914040137
  | 7, 6, 7 => 0x1d0100a3141404c007000fb074190100618c1370001d0640a019140441370001d0100a1e81404c0070001d0640445c030181370001d06480018140441370002c06404028060040070001d06c0402802050137000b7074197e00a0181470004c0640a018140441370001d06404050633981370000006c04028060500160001d06404018140983170001d064040280204c307000190100a154620501370001d065f702806050137
  | 7, 6, 8 => 0x7ec1d0640402802050138000f7064041b41404013700019010e0028140f81370001d064410281303c127000f7064410106d0181370014c2501d0100a018137000190101418c130041270001f0100a018140f81370001d06404029fa0181370001d064040186304d3570001d1900a0181404ca870001d224190280604c0f70000e07489064040281370004f06404028060500170001d064047e4060501370001d0b0040280604cb87
  | 7, 6, 9 => 0x4f074190100a0186b70000001c0402806050006000190108102892050137000190100a0183e04dfc70001d06404190030181370001d064d50100a050137000000740400c061081360001d39404028141081370001d064bf0100301813700019010ba0181404c0170001d0f0040181404c3170004f074190181418c0f70004f0381d064040506370001d4280a0181404d0970001d0b019011b30181370005f074040181404c007
  | 7, 6, 10 => 0x1d06404050130c44670000e0640a0503e04c0f70001d065fe028060501370001d3942c064040281370001d065fd028060501370001d064041ac6304c1270001d0b01900c0604c0f70000e0742c0640400c1370001d064042e8060502670001d0b46402814040137000d0074190101418c1370001d0100a050423981370001d064430181403c317000b71484f074190281470001d018141081303c3170000e074040504204c317
  | 7, 6, 11 => 0x19010060500103c31700019010020503e04c3170000402814108130041270001d0b019012010181370001d064040e81404c317000b707419028060501370001d1f004028061240070001d0b0190100a3981370001d0b0190181303c3170000e0742c0640404c3170001d06467018148001370004f0743c0100a018147000fb0740402806108137000f70646d018140441370001d064340181404c3170001d0100a139ff050137
  | 7, 6, 12 => 0x13907404028141081370001d0640a1d81404c0f70001d0104e0181404c3170001d064040184418c137000190100a019960f8137000b713c1d028060500070001d0104d0181404c3170001d064040280680c1370001d06404028ad0501370001d224190100a0401370008313c1d064040281470004f0740a018141080f70004f0381d0100a0504270001d0100a01814000b870009307419010060503170001d0640402806808137
  | 7, 6, 13 => 0xc06404028020501370001d0e40a0181404c0070001d0640a01814098c070004c2dc19028060501370001d3a40a0181404c0070004f07419010140406370004f074190d00a0181470001d06404028068141370004f074190100a0504670004f07419104040186370002c06404028130041270001d0640a0181404cae7000fb13c1d0640a0180f7000fb13c0e074190100a70005206404028140f81370001d066040100a018137
  | 7, 6, 14 => 0x190100a154020501370001d010140404204c3170005d0640a0181404c017000190100a018d804c0170001d104040184204c3170004f06404028020503e7001890100a0181404e0670005213c1d064040503170004f074190100a0e81470001d0640400c0604c0170001d0281404c0003c1e7000190100a050cc04c0170004f0742c0640a0180f70004f0381d0b0190100a70001d0651901002050137000d00740402814108137
  | 7, 6, 15 => 0x1d06404018130f431700019028140403e04c0f70001d0104d02a070501370001d064040281404d0d7000191040a0183e04c0f70000e064410100a0f81370004f074040284e0181470001d55c190100a050137000d00742c064040281370001d06404028141b01270001d0b019010030401370004f074041340a0181470001d22419028060441370001d064342e8060501370001902802050130040f70001d0b0190100a3a0137
  | 7, 7, 0 => 0x4f074410100a0184270004f07404018140003170001d064040281404c1c7000190100a018140046670001d0100a018441081370001d0b0190101004c3170001d064040284804c1270001d064061101303c3170001d064060500003c3170004f074190181418c1170001d06404028148201370001d06c041700605013700093074190181404c0f7000930381d064040501370001d064410281104c1270001d064040284904c1e7
  | 7, 7, 1 => 0xfb13c1d06404028107000190100a050010001270001d064043141418c1370004c064040181404c3170001d064041e81418c1370001d0b01900c060441370001d064410100a1d813700019010061ac630f81370001d0640401814098c770004f07404028140404270001d06404170020501370001d018140444204c3170001d06404828030181370001d0640a1881404c0f70001d066090100a050137000000100a02c14004006
  | 7, 7, 2 => 0x1d064040191404c3170000402806124130040070004f0742c06404028107000b707419028060500f70001d0b0190181104c31700088260190100a0501370001d10404028130001e70004f07419028061100f70001d0100a05013048b870001d06404830060501370001d028540181404c00700004028064503e04c007000270100a0181404c2670001d0660b028060501370004f074190100a0183d70000e0640a050110f8137
  | 7, 7, 3 => 0x4f840190100a0181470020f06404028060501370001d010060504204d0670004f0740a018140444270004f074190103801814700019104040280204c0170001d064040282a3601370004f074190107d028067000190280632c1404c0170001d83804028060501370000e07419010140703170001d0100a050130010f70007c0100a01814004007000940100a0181404c0170004f834190100a0181470001d0640402806050aa7
  | 7, 7, 4 => 0x1d4c08e0181404c0f70000e075300108e0501370001d010020506304c0070001d0640402a110501370004f0741901080018147000930741901014040137000fb13c1d0640a0181170000001006050630040060004c13c190100a0181470001d010062781418c1370001d0640445c620503170009307419104040181370001d064040281404cd67000190100a2481404c0170001910404028100f81370001d0640a1d814044137
  | 7, 7, 5 => 0x1d064410100a1881370001d5c8040280604c0070001d4a4190100a0081370001d0100a31414108137000360b4190100a0181370001d2c804028060501370001d011130280604c0070001d0100a1e8141081370001d0100a018490040070001d02814044130001e70004f074190100a0191470001d0b0190100604d0670004f0742c0640a01811700000074190100604c1860001d06404028067581370001d0640402806050f17
  | 7, 7, 6 => 0x191040a018110f81370005f07404018141081370001f0747c0100a0181470001d0641404c0f0c412700019028020501104c0170001f0740402806124137000890d8190100a0181370001d06404858030181370000445c0a018140040070001d0640402a150501c70001d0640a018148501370001d0640a2141404c0f70001d0640402a1305013700000074190100304c126000190100a0181404c617000040280605042848137
  | 7, 7, 7 => 0xbf0100a018140040070001d0cc040281404c0070001d06404028140700f70001d0640a018130c00f70000e074190100a04c307000fb074190100a04c1270021807419010a0050137000190100a120060f81370001d0100a0182e04c0070001d6fc330100a050137000b713c1d064060506370001d0b0190100a3141370001d06404028060521770009307419018140441370001902814040110f81370001d0b0190100a1e8137
  | 7, 7, 8 => 0x4f074190281403c1270004f3dc190106d0181470001d0b419010030181370001d0640a01814864137000190100a050dd04c0170004f074190100a6041470001d06c0a0181404c0f70000e0741b0100a050137000190100a0191404c617000041900a018140040070001d0640a188140441370005f0742c064040181370001d0b4640181404c3170001d064390181418c1370001d06c35028060501370001d3a4190181418c137
  | 7, 7, 9 => 0x21b074192ac0a0501370000e074d30100a0501370001d0b0040280204c0070009313c19010060500170001d4c004238140401370001d06c040283b0501370001d4c0410108e0181370001d064350280205013700004028060503e04cb87000000b004028060040060001d0b004028062781370001d22419010030181370002c064040282a0f81370001d0640a8681404c0f70001d06443028920500f70001d72c1901003018137
  | 7, 7, 10 => 0x1d0104d028920501370001d3a40a018141081370001d0640400e15018137000040280605026004007000b73ec4f074190280670008806487028140401370001d0640a018148741370001d06441010130c4127000190100a35c1404c017000b713c1d028060504270004f0742d1900a018147000042040a0181404c0070001d06404018148703170001d064410100a2141370001d224190100604c317000ff09c040181418c137
  | 7, 7, 11 => 0x1d064040284404c12700019028060500103c3170004f07489064040280670001d064540181418c1370001d06404028030081370001901006450630f81370001d0640488006050137000000640400c060f81360001d064040281004c3070001d104ec0100a0181370001d4c08e018140441370001d0640487c0a050137000b713c1d0b019028067000941484f074040281470001d06404028148781370001d0e40a01814108137
  | 7, 7, 12 => 0x190100a0503e3981370004f07419104040281270001d144190100a00813700019018140f81303c3170001d06404028068841370000e064040503e04c3170001d0640400c0604c0f70001d010061240504c0070001d0b0190e40a0181370001d06c04028140401370001d0640445c020503170001d3a42c0640a0181370001d0640a214140441370001d011c40281404c0070001d3f8040181404c0070001d06c410100a018137
  | 7, 7, 13 => 0x4f0742c0640400c0670001d0651d0100a008137000ff0b0270100a0181370001d1f0040e0060500070000c0640a0181404c0f70001d01085050631081370004f07404018141083170001d0640a0181104c307000fb06404028060f8137000b724c1d0640605013700019010e00281404c0170018909c04028060501370009407404028060501370001d066220100a0501370001f0100a0181404c0170001d06414044130c4127
  | 7, 7, 14 => 0x402806450420f81370001f07404028060500170000e0640a050130040f70001d06404050130490670001d0100a0181488c1370004f074190281404412700019028550181404c0f70001d065720100618c1370001d064062301404c0f70000e074190108c0501370004f0640a018140f80f70004f038190100a0503e7000fb13c1d064040183170004c25004028060501370001d06c0a018140441370001d064041d81404c317
  | 7, 7, 15 => 0x12b144190100a0181370001901002050130043170001d06404200920501370004f8981d0640a0181470001921c0a01814894137000d006404028140f8137000040280b018140040070001d0100a0180504c0070001d06404028068901370001d0b019010170181370001d160040280604c0070001d064bf19c020501370001d0101404c000c41e70008807419010030181370004f0742c064040183170001d0285401814108137
  | 7, 8, 0 => 0x74060500003c3160001d0645c0181404c0f70000e074190105c050137000040288e018140040070001d0100a018148a81370001d064351700605013700019010140403e04c3170000e074192400a0501370001d0100a018148a40070001d064330101418c1370001d06404028068a01370001d0640489c1404c31700019104040183e04c3170004f074190100a1d81470001d0640a0081404cac70001d0b01902854018137
  | 7, 8, 1 => 0xc064410100a0181370001d06404028148ac1370001d064041881404c3170001d5c80402806108137074192fd720100a0181380001d064042e8760501370001d0640402814374137000190100629c8c0501370001d01113028061081370001901117154060503170001d064e40100a0181370005f074190101404c1270004f07404028140001e70001d0100205063108137000190100a38c1404c01700052064040281404c017
  | 7, 8, 2 => 0x1910404028550181370004f06404028140403e700019018140443e04c3170001d0640400c060441370001d0b0190100218c1370001d0644101006230137000000100a050010001260004f064410100a0183e70001d0b004028851081370001d01006050428b01370004f06404028020500170001d064041703b050137000190100a018440f81370001d06519010140401370000c0640402814040137000940740402981050137
  | 7, 8, 3 => 0xe074040506304c0070000c0640a018140441370001d0640402814098da70001901c040e0060501370004f074190100a1881470001d0cc04028141081370001d0100a018148b81370001d61419028060501370001d0640a018148b41370001902814040130040f700019010810181418c137000191040a018130040f70000e064410100a04c017000190100a154140401370000007425064040281360009313c1d06404018147
  | 7, 8, 4 => 0x19010060503e04d0670001d0100a018148cc1370004f0640a018140443e70001d06404028148c81370001d06439028c505013700231064040280605013700019010061ac6304c0170001d4a4190280604c0f7000190100a018490040070001d06630010480181370004c24c4f064040181470001d06404028060510470000402a2f018140040070001d0100a018140980070001909c04028060502670001d0181418c130000f7
  | 7, 8, 5 => 0xb707419028020501370000402806050010010970001d3a4190281404c1270001d064040280604e3470001d064040184918c1370002d0100a018140040070000e0640a0501104c0170001d0100a0186b04c0070001d0640417014040137001492dc4f07419028067000190285501814044137001890100a018140040070001d0b0190cc040281370001d064410105c018137000b713c1d0640a0501270001d0640623014044137
  | 7, 8, 6 => 0x1d0640402a350501370001d010710181404c7070001d064040280233c1370009413c1d010060506370001d0640400c0604c307000190100a314140f813700088064870181404c317000190100a1e8140f81370001d064410100a25c1370001f0740402806050137000042040a018141081370001d634190100a0181370001d064042141404c3170001d06522010030181370001d064390281404c1270001d0b00402802108137
  | 7, 8, 7 => 0x1d06c040181404c3170000e074190d40a0501370004f074190100a21414700236074190100a0181470000402806051701080170000402a1501814004007000ff09c040281404c1270000402867018140040070001d06404018130c03170001d10c0a018140000f70005f06404018140f81370004f075300108e0181470002c064042040a0181370001d064040280604dfc70001d0645c0181404413700019104040281004c017
  | 7, 8, 8 => 0x1d4a4190100a0401370001d0100a018491081370001d064c10100a0501370001d0b00a018130000f70000e0742c0100a04c0070004f2201921c0a0181470004f07419010140c41270000402806278140f81370001d064580100618c1370001d010140406304c0070001d011c4028141081370001d0d00a0181404c0070001d3f804018141081370001d066370100a0181370001d0100a050130004670001d104040186304c007
  | 7, 8, 9 => 0x1d0640a1501404c127000190100a4503e04c1270001d0100a05177108137000190100a1200604c0170004f074190100a0183070001d0640a0ec1404c0f70001d0b019011c40281370001d3f82c0640401813700019028140401104c0170001d064350283b050137000196d40402806050017000191040a0181104c0170000402806050010000f700004028020503e04c007000f707419010480181370001d0100a0e81404c007
  | 7, 8, 10 => 0x1d064043100a0501370005213c1d0100a0500070001d06404018142743170009413c1d0b0040280670001d4a41902806044137000b713c19028060503e70001d0640a00c0604c0f70000e074190100a00c1370001d0640402a390501370001d06404028e30501370001d0656a0100a018137000943ec4f074040280670001d0181418c1104c0070004f0741b0100a0181470001d06404028066581370001d8e0190100a018137
  | 7, 8, 11 => 0x1d06435028140401370001d0100a018130003d70004c148190100a050137000880100a01814004007000190e40a018140f8137000193cc0a0181404c017000040280605013004b870001d4c019010030181370001d064040181404cf270001d16004028061081370002c064040282a04c0170001d144190280604c0f7000190280629c1404c0f70001d06404028068e81370001d065170181403c3170000e0741901117050317
  | 7, 8, 12 => 0xc064040181404c3170001d064410100a0ec1370001d010380181404c0070001d0100a018145c0b870001d0107d0280604c0070001d064040181418c2670004c13c190100a0081470004c734190100a0181470001d064042e802050137000270100a018148f01370001d0b0040281004c0070001d02806110130000f70001d0663b104040281370009424c1d010060501370001d065720100a04c1270001d0640444c0a04c127
  | 7, 8, 13 => 0x19010550181404c3170001d010800181404c0070004f06404018140f83170001d0100a8f814108137000000640400c0604c0160001d0640a018148f4137000190100a0081404c6170000e074192fc670501370004c0100a0181404c0070001f0640402806050017000190100a3e41404c017
  | 8, 0, 0 => 0x1d064040286d0501304a0000001d06404028480181370000007419028140401104dc000001d064040280b05013700000074191040a0181104dc00220190100a018140f81380001d0640490006050130c60000002c064040280604c0170000007419104040281004dc00074190100a018148fc1380001d064430100a0081404e0000740402806050130003180001901064028060501300600000004028060504204c017000192fc040280605013006000074190280605063044138
  | 8, 0, 1 => 0x190100a02c06050130060000741910404028480181380000e07419028060501303e0000741990404028060501380001d1f019010380181404e000074190100a0081404c0080009413c1d0100a0181404e0000001d0100a0181404cb870001d06427028060501303e0000001d0b0190100a0a81370001d0100a018141097804e000000190100a018140040070001d06404028062781404e0000640402806050110f81380001d064043800a0181404e0000740445c0a13806050138
  | 8, 0, 2 => 0x3ec1d064040280604dc000741909c04028140401380001d06427104040280604e00007642064040280605013800000074190100a050e604dc000001d064060501303c317000000381d06404050130c5c00064040288e0181404c01800052074190100a0181404e000074190100a018148a4138000000001d0640400c0604d8000001d394190100a0501370001948804028060503e04e0003241d064040181404c3180001d4c0190100a0501304a0004ac1d0b0190100a018138
  | 8, 0, 3 => 0x741910404018130c5c000742c06404028030181380001d0100a01814108130c6000074190100a0181404c268000003401d064040281404dc000741909c0a018140441380004f074190100a0181418e000074190100a0181404d6c80000013c1d0640a0181403dc000004f0381d064040281470001d0640402806051ca04e0000381d064410100a01813800000064040281404c01049c003fc1d0100a0181404c0080004f3241d06404028060520003fc1909c0402806050138
  | 8, 0, 4 => 0x1d06443028060501303e0000381d064430100a0501380001d06404028060520004e0000004f074190100a050107000000741901814044130c5c000004f074191040402806700000074190100a0184404dc00074190100a214141081380013006404028060503e04e0000742c064040280604c3180001d01145028060504204e0000742c144190100a0181380002d064040280605013006000074190100a018145c0138000000741901014040130c5c000381d0640a01814044138
  | 8, 0, 5 => 0x1d06404028020503e04e0003fc1d064040181418c1380005213c1d064040281404e0000742d064040283a0501380001d06404028020504204e0000581d064040280605013800000074190100605013419c0024c1d06404028060501380000013c1d0640a01814045c000640402806050130040f80001d064040280b0181404e0008600e074190100a050138000f7074190100a0081404e000074045640a0181404c008000190100a854060501300600006404028670181404c018
  | 8, 0, 6 => 0x1d064049100a0181404e0000001d0100a0081404c0070001d0642701006050130c600013c1d0100a0181404c008000000000402806050010018000001d0100a0189e0501370001d0640a0181404c0003e0000381d064040281404c0080001d90c190100a0181404e00013c1d734190100a0181480001d6fc19028060501303e0000381d6fc190100a0501380000017c1d064040181404dc00220190100a0181404c0180001d064430100a0501004e00007419104430100a018138
  | 8, 0, 7 => 0xff0742c064040280604e00013c1d064270100a018148000190100a01814044130060000741991404028060501380000e074190100a05013072000000b713c1d0640a0181470001d064040281404c3104a0002504f074190100a0181480001d0640402806050e604e0000381d064040181404c31800189074190100a0181404e0003fc1d0100a018141081380001d394190100a0181404e0000759c0100a018141081380001d06443028060501104e000074190100a8bc06050138
  | 8, 0, 8 => 0x1d0640a01814044130020000742c064043700a0181380001d0640421c0a0081404e000065220100a0181404c0180001d6fc19028060501104e000000ff09c04028060501370001d064bf0108e0181404e00013c0e074190100a0181480001d06404028140401300200007419011590181418c1380001d064410100a018130020001301d06404028060501380001d0640445c0a1881404e0000001d064390280605013700000074e90640a0181404dc00075bf064410100a018138
  | 8, 0, 9 => 0x7419010020506304dc00074198c0410100a0181380004f07419010060506304e0000001d0100a214141081370001d0640402806051a704e000074190100a018148701380001d1f0190100a0081404e00006404028060503e04c3180001d0b019011590280604e00013c1d064040294b0181480000007419028540181404dc00000190100a019140f81370001d01159028060504204e000064044940a0181404c0180004f074196d404028060520000004f0741901006050317
  | 8, 0, 10 => 0x1d0640a018141081303e0000381d0640402814108138001300640402806050130060000741901117028020501380001d0f0190100a0181404e0003dc1d4c019010060501380001d2242d064040280604e0000741910c040181404c3180001d06404028060501365e0000001d065720100a018137000f707419028060501303e0003dc0e074190100a0501380001d56c2c064040280604e0000001d0640444c0a018137000190100a018140fa4604e000074194640402806050138
  | 8, 0, 11 => 0x4f0742c064040280604e00007419105720100a01813800248074190100a0181404e00007419028060503e04c0f80001d0b0190100a018d804e0003ec4f074190100a0181380001d066470100a0181404e0000741901064028020501380001d0650c0100a0181404e0000001d0100a008141081370001d064bf0100a0081404e00013c1d064430100a0181480001d0640402806050132b200013c1d0100a01814108138000ff074190100a0501304a0000001d064330100a050137
  | 8, 0, 12 => 0x1d064410100a0184204e000074190100605013000318000000740a0181404c0003dc000000e074040281404c0070001d6fc1901006050130c6000074194ec04028060501380001d0100a0181404c0081a0003241d0100a0181404c0080021b074190100a0181404e0000001901081028060501370001d064040284e0181404e0003dc1d06404028140401380001d064041340a0181404e0000001d0b0190100a0081370001d06404028060519f04e0003dc1d064410100a018138
  | 8, 0, 13 => 0x4f074190100a01814002000074190100a050100f81380001d064410100a0183e04e000074190100a018148f01380004f075bf06404028060520000001d06404028061241370001d0640402802050130060000741992404028060501380000007419011c40281404dc000001d3f819010060501370001901117028550181404e0003dc1d0640a018140441380001d064044940a0181404e0007680e074190100a0501380001d06404028140404204e00007404028060506304c008
  | 8, 0, 14 => 0x1d0100a214060504204e000074190124c028060501380024b074190100a0181404e0000001d028060501104c0070001d064040288e0081404e0009281d06404028060501380001d0100a018141094404e00007419488045640a0501380000007419160040280604dc000001d0100a0501004c0070001d0640a018140443e04e0000001d104040280604c007000ff06404028060503e04e0000009413c1d0100a0181470001d0640a018140444204e0002dc1d0640402806050138
  | 8, 0, 15 => 0xe07419011170281404e000074190cc04028060501380001d0640402806050132760000001d06404028061ac1370001d0640453c0a0181404e00007419010870281404013800000074190100a01814099c000001d064060506304c0f7000000381d064040506304dc000742d0646402806050138000c907419010060506304e000064045640a018140f81380001d1f019028060501303e0000381d1f0190100a0501380001d064430100a2481404e00013c1d064040281404c128
  | 8, 1, 0 => 0xe07419010640281404e0000001d06443028060500f70001d0640401814108130c60000747c0640402814040138000000740a018141081303dc000000e07404028141081370001d064bf028060501303e0000381d064bf0100a0501380001d1f019104040280604e0009341d064040181404c318000c907404028060504204e0000001d0f00402806050137000190100a0181404c010c60000742d0640402802050138000f70741901006050130c60000741945c0a0181404c0f8
  | 8, 1, 1 => 0x1d06404018140f8130c600013c190100a018140f81380001d0b0190100a0186304e000074190100a0181493c1380001d0640a018140464e04e0000001d0b0190280604c0f7000000381d0b0190100a04dc000001d064040501018c13700000074190d00a0181404dc000001d064040281404c4670000007419104040186304dc00074190100a19c020501380004f3dc1d06404028060520003241d0b0190100a0181380001d09c040280605013002000074040280605063108138
  | 8, 1, 2 => 0x18c074190100a0181404e000074190100a050130001e800000074190181418c1104dc003fc1d0b404028060501380001d064047100a0181404e0000001d0100a138060501370001d0650a0100a0181404e000074190100a0081404c0f800000074041340a0181404dc000741901117028140401380004f074190100a0181410a000074191040445c0a0181380001d1f019028060501104e000074190100a018149401380000006404028020503e04dc000381d0100a0181404c008
  | 8, 1, 3 => 0x742c064040281004dc000001d0640a0184404c0f700088074190100a0081404e0000381d06404028a005013800000074190100a018130f5c000741945c0a018140441380001d064041900a0501004e0000741902806050130040f80000007404028140404204dc00074192fc040281404013800000074410100a0184204dc000001d01006050130003170001d064bf104040280604e00013c1d06404028060503e8000001484f074190100a051c0007651064040181404c318
  | 8, 1, 4 => 0x1d064040181418c1341a00007419104040280604c0180001d06404028060525204e0000001d0640402806450137000000742c0640a0181104dc000001d064042000605013700000130190100a0181404dc00074190100a018147a8138000190100a018140f8131860000001d02806050111081370000007419010380181404dc00074192fc0a0181404413800000074190107d0280604dc000004f07404028060500070001d06404854062301404e000075580640402806050138
  | 8, 1, 5 => 0x1d06404028060524604e000074190125402806050138000c9074190100a0501304a0000753006404238060501380001d064045140a0181404e0000741909c040181418c1380001f0740402806050130020003fc190100a0181404c0180001d0640421c06050130c60000765306404028060501380001d0640a238060501303e0000381d064040288e0501380001d06404028020501104e00007419104040280604c3d80001d0100a018141099b04e000074190100a0501004c018
  | 8, 1, 6 => 0x1d064040288e0501004e00007419104040288e0181380001d0641b0100a0181404e000074270100a01814108138000000742d1900a0181404dc000747c064040181404c3180004f074190108702806052000074190100a0506304c1280000e07419010060506304e0009581d064040280605013800000074190281404c0f049c00000f7064041b4060501370001d0640a0181404413006000074430100a0181404c0080001d06404028060525504e0003fc1d0640402806050268
  | 8, 1, 7 => 0x1d6fc0402806050130020000004f074190100605063700000074191040402813049c00064045640a0181404c0180001d0640445c06050130c6000074190100a1b4020501380000007489064040280604dc003fc1d06434028060501380001d6942c064040280604e00013c1d1f0190100a0181480001d064040181418e5704e0000381d0100a018141081380001d0b01909c040280604e0000381d06404028143981380001d0b419028060501303e0000381d0b4190100a050138
  | 8, 1, 8 => 0x640a018140f81303dc000000e06404028140f8137000000742c0640400c0604dc0013c1d0640445c0a0181480001d0640419006050130c60002201d0b41902806050138000000740401814108130c5c00074192fc040181404c318000c906404028060503e04e0000741902a150181404c0f80000e074190100a8541404e0000381d06404028670501380001d0640402806050132a2000074190288e01814044138000195f00402806050130060000381d0b0190100a018138
  | 8, 1, 9 => 0x1d06443010060506304e000000fb13c1d06404028067000190100a8540629c1404e00013c1d064041900a0181480001d0659c0100a0181404e0000004f07404028060504270004f074192fc040280605200007489064410100a0181380005213c1d06404028060520000753006404028020501380001d0b4190100a0501004e0000742d064410100a0181380000e074190100a0501303e0000001d0b0190100604c317000190100a0181418c3e04e0000001d0640a0501104c127
  | 8, 1, 10 => 0x24c1d064040181404dc00000190100a050100f813700000064410100a0183e04dc00074041c40a0181404c00800000064040280205013005c000741901006050130043180004f0640402806050130060002201d0640a0181404c0f8000880381d064040281404e000074190100a19c140401380001d064410100a8540604e0000741901258028060501380001d0b419028060501104e000074190100a6100605013800000074040281404c00079c000004f0742c06404028067
  | 8, 1, 11 => 0x4f07419011f80280605200007419010060506304c0080001d0657c0100a0181404e00007659064040280605013800088074190100a0501004e000075bf064040181418c1380008807419104040280604e0000742c064430100a0181380000e074190100a0501104e0000741909c040281404c128000000640a018140443e04dc00074430100a018141081380004f074190100a018140060000741902a15018140441380001d06404028140401303e000074191048b0100a018138
  | 8, 1, 12 => 0x1d0100a0181410813002000075bf0100a018141081380004f074190100a23806052000074194880a0181404c0f80000e07419488040281404e00000088064870280605013700000074190101404c31049c000741996c04028060501380008807419028060501104e0000001d06404028850501370009313c1d064040280605200086c0e074190100a0501380001d0665a104040280604e0003dc1d0100a0181404c00800000075300108e0181404dc00074040280605013000708
  | 8, 1, 13 => 0x1d06522104040280604e000038190100a018140f81380001d0640a01814044132b20000765c06404028060501380007c064070100a0181404e0007ec1d06404028060501380001d06404028060522504e0000742d064040181404c3180001d0100a018140f813002000074190286d0181404c0f80001d0b0190100a018130020000004f074190100a0501270001d6fc2c064040280604e0000001d06c040280605013700000074190100a018130c1c00074190100a05010044138
  | 8, 1, 14 => 0x1d064040181404c0f0c60000741910c040281404c1280025e074190100a0181404e000074190100a1b4140401380001d064410100a1b40604e000074194880a018140441380001d0640402802050130c600000019010060503e04c3170001d4c019028060501303e0000381d4c0190100a0501380001d0640485406050130c60003fc1d06404028760501380004f0742d0640402806052000074192fc04564060501380001d0640402a5d0181404e0001304f0640402806050138
  | 8, 1, 15 => 0x1d0640a1b4060501104e0000001902806050130040f700000038190100a05013005c003b41d06404028060501380000006404028550181404dc003dc1d064040181418c1380000007419010062301404dc000004f06404028060503e70001d0665f0100a0181404e000074190100a0181404c618000c90640402806050130060000001d065190100605013700000030190100a0181404dc0013c1d0640402a150181480004f074190100a19c060520001304f074190100a018148
  | 8, 2, 0 => 0x1d064040181418c3e04e00013c88074190100a018148000f707404028060504204e0000381d064330100a0501380001d06404028060501319a0000001d06404170060501370001d0640402a400181404e00006404028060503e9801380001d064040181418c4204e0000740421c0a0181404c0080001d4c0190100a0501004e00007530064410100a0181380001d0100a01814108132e20002201d064040181404c318000190100a0181418c1300600013c1d06404028060500f8
  | 8, 2, 1 => 0x640a0181404413005c000740402806050420f81380001d0b0190100a0184204e0000001d4a4190100a0181370001d0664701006050130c60000001d010060506304c0070001d06404028850181404e0000766106404028060501380001d0640401814044130c60000747c0100a0181404c00800000064040281404013005c003dc1d0b0190100a0181380001910c04028060503e04e00000019104040280604c0170001d4c019028060501104e000074190100a05013000128
  | 8, 2, 2 => 0x4f0741948804028060520000001d0b0040280604c0070001d06404028060515604e00006404028060503e04c00800000074190d40a0181404dc000741902a15018cb050138001bf06404028060503e04e000074041900a0181404c0080001d2fc0402806050130020005e41d0100a018141081380018c0381d064040281404e0003fc1d06404028020501380001d0652201006050130c60000742c06404028060f81380001d01117028060501300200013c1d0640402806050118
  | 8, 2, 3 => 0x1910c042040a0181404e000074e906404028060501380001d4c01901006050130c60000747c064040181418c1380001d0100a0181404c010020002dc4f074190100a0181480001d0640a0181404c0f0c60000381d064040281404c3180000007451064040280604dc00000190100a018a7050137000000741901117018140c5c0013c1d064040286d01814800000074190100a00c0604dc000741901262028060501380001d0640421c060506304e00024c4f0741901006050138
  | 8, 2, 4 => 0x1d064410100a018130c60000001d0640a0181404cac70001d1f004028060504204e0000001901006050130043170001d98c190100a0181404e00007419011170181418c1380004f075300640402806052000074190100a0504204c12800000074192fc670181404dc00074196c404028060501380025607419028060501303e0000742c0640421c0a0181380000007419474040280604dc00038190100a0181404c018000f7074190100a0501304a0000740421c0a01814108138
  | 8, 2, 5 => 0xf706404028060503e04e0000001d0100a050130001270001d0640a01814044130c600013c1d06404028020501380001d01117028060504204e0000001d0b0190100618c1370001d0640a018140465204e0000004f06404028060500170000006404028140f8b004dc000742c1f0190100a0181380001d06404190060506304e000074040288e0181404c00800000074040181418c4204dc00074192fc040181418c1380001d06404028140f81304a000074190100a0501004c318
  | 8, 2, 6 => 0x742c0100a0184204dc00000b707419028060501370001d0b0192fc040280604e0000747c06404028060500080001d064040181418c130060006241d0100a0181404c00800094074190100a0181404e0000640402806050420f8138000002601d064040281404dc00074190100a0184904c0080001d06404028060501341a0000740402a2f0181404c0080001d01064028060504204e000074bf0100a01814108138001d10640402806050130060000742c0640445c0a018138
  | 8, 2, 7 => 0x1d0100a018145c04204e00007419010870281404c1280001d0100a854060501300200007404028670181404c00800000074192e4040281404dc00074197bc410100a01813800265074190100a0181404e0883dc1d064040280605013900000074190100a018cf04dc00064430100a0181404c018000ff07419028060501303e0003fc0e074190100a050138000190100a018140fa6404e0000740402806050130010980001d0b019010640280604e0000742d0100a0181404c008
  | 8, 2, 8 => 0xff074190100a0501004e000074190100a0181495c138000ff07419104040280604e00007419104040280633c1380001d066680100a0181404e0000001d064040281404c1c70001d1f0190100a3141404e0000742c064040280604c0180001d065b50100a0181404e0000740402806050130000f80001d0640402a670181404e0006ec1d064410100a0181380001d0640402806050131b200000004028060503e04c0070001d0100a0181410813006000074190100605063998138
  | 8, 2, 9 => 0x1d064cd0100a0181404e000075d1064040280605013807419010640288e0181404e400074040288e018141081380001d0640445c0a0501304a0000004c13c190100a0181470001d10c041340a0181404e0000001d064042e806050137000ff07419028060501104e0002201d0100a0181404c00800000074190101418c13049c00074195640a0181404c0f80000e07419011590281404e000064040280605013004008001bf0640402806050130060000747c064040281404c128
  | 8, 2, 10 => 0x1d06441011590280604e00007404028060501104c0080001d4c0190100a35c1404e0003241d06c04028060501380001d06404028060501345a00007419010640281404c1280001d1f0190e40a0181404e0000001d0100a0504204c1270001d064bf0100a0501304a0000742d064040181418c1380001d0b0190100a2380604e00013c1d06404028060503180001f074190100a0181404e000000190100a0181404c6170001d064040280605001002000074192fc040287a050138
  | 8, 2, 11 => 0x1d06443010800181404e0000001d0640a0081404c0f70001d0b404028060504204e01d0b4192fc04028060501390001d0640a018140466904e00013c1d0640a0181404c0f80004f0381d064040281404e0000005d074190280605013700000074190100a018d804dc0007419012150181418c1380007c06404028060503e04e0003241d064040280205013800218074190100a0181404e0000001d064040281433013700000324190100a01814005c000001d0b0190100a04c127
  | 8, 2, 12 => 0x74040280612413001c00074190100a9a8060501380001d0100a854060504204e0000740402867018141081380001d2242c064040280604e000074190100a050130041280001901117028060503e04e0000741902a5d0181404c0f80001d72c2c064040280604e000075220100a0181404c0080001d0b42c064040280604e00007419010060506304c0f80001d06559028060501104e0000765c0640a0181404c0f80001d06404028020506304e0000001901006050630f8137
  | 8, 2, 13 => 0x7419104040280204dc0013c1d06404028140401380001d0100a018141081303e0000001d0640a018cb0501370001d06517028540181404e00013c1d064410100a0181380001d0b0190100a8540604e0000001d1f004028060500070001d0100a1b40605013002000064041900a018140f81380001d0b0190100a19c0604e0002201d064040181418c1380001d064b90100a0181404e000000940740402806050137000000100a018141083e04dc00064bf0100a018140f8138
  | 8, 2, 14 => 0x1d4c0040280605013002000074190100a0181404c9c80004f3fc1d06404028060520003241d06404170060501380008807404028060504204e0000741901006050639ac1380001d064040288e0501304a0000001d0640a008140441370001d06404028060501307200013c1d0640a01814044138000190100a01814108130060000381d064042ac0a0501380001d0b0190100a0181303e0003fc1d064040181404c318000000b0190100a0183e04dc003dc190100a0181404c018
  | 8, 2, 15 => 0x1d0666d0100a0181404e000074190100a0181404cb880001d0b0190100a0181104e0000742d064040281404c1280001d06522010060506304e0000740402806050111081380001d0640456406050130c600000004028060501300400700000064070100a0181404dc000009313c1d064040181470001d0666c0100a0181404e0003fc1d064042e8060501380001d064041c40a0181404e0002201d0b0190100a0181380001d3f8190100a0181404e000074190100605063044138
  | 8, 3, 0 => 0x1d064040281404c0f04a0009b81d06404028060501380001d0100a854062781404e0003241d0640a0181404c0f80000e3241d064040281404e000000190100a0503e04c127000c9074190d40a0181404e000075220100a018141081380001d06404028670501304a0000001d064043800a0501370000007c1d0100a0181404dc000741909c0402802050138000190100a238060503e04e00013c1d064045640a018148000b713c1d0640a0181404e0000001d0100a01814004007
  | 8, 3, 1 => 0x2d06404028060503e04e0000750a0100a0181404c008000000741901002050130c5c00074199880a0181404c0f80001d4c019010060506304e000000190100a02c1404c0170001d9bc190100a0181404e00013c1d064040181404c3180001d0100a1b4060504204e0000742c064040280604c308000c9074190100a0ec1404e00007419028060506304c0f80000e074190100a0506304e0009341d0640402806050138000000381d0640a0501303dc000742c065220100a018138
  | 8, 3, 2 => 0x190100a854060503e04e0000001d0640a0501004c0f70001d4c004028060504204e000076510640402806050138000190100a19c060503e04e0000001d064410280604c0f7000000381d064410100a04dc0000019010060506304c01700179074190100a0181404e0003241d06404028140401380000013c1d0640402802051c003241d064410100a0181380007c0640402806050130060002201d064040281404c1280001d0b0190100a1b40604e00000052074190100a050137
  | 8, 3, 3 => 0xe0741902814044137000f7074192fc040181404e000074190100a0501104c128000190100a018140f81303e0000001d064040186b18c137000c907419028060501104e000075300b0190100a018138000190111702806050130060007681d06404028060501380001d06404028140406304e00007419104040280618c138
  | 9, 0, 0 => 0x74190100a0181404c0f8000190100a018140f8137074190100a85406050138074190100a19c060501380742d06404028060501380001d064040281404c127074190100a23806050138074190100a0181404c0180001d0b0190100a0181370741901064028060501380001d0100a01814108137074192fc04028060501380741901117028060501380001d064040181418c1370747c0640402806050138074190108702806050138
  | 9, 0, 1 => 0x1d064410100a018137074190100a0181418c1380001d0640a0181404c0f70000e074190100a0501373241d06404028060501380001d064040280205013713c1d06404028060501380741901159028060501383fc1d0640402806050138074190100a0181404c318000190100a0181404c017075300640402806050138074190100a1b406050138074194880402806050138074190100a018140441382201d0640402806050138
  | 9, 0, 2 => 0x1d0100a0181404c007074190100a018140f8138074190100a018141081383dc1d0640402806050138074190100a0181404c008075bf06404028060501380741910c04028060501380004f074190100a0181470001d064040181404c3170381d06404028060501380741909c04028060501380001d0640a018140441370001d0640402814040137
  | 10, 0, 0 => 0x1d0640402806050137
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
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
  | 0, 0 => 0xffff0000000003fffc0000e3e0000fcf0f3b333332cf000003f00cc036828283a20000fc000fffc3fc03fcfc000003f00cc037c3c283f30000000fc00003333000cfffff0000000000000000000000fffff0000000000000
  | 0, 1 => 0xfc000fffc000000000ffff000fcf0f3bffffffcf000003f00ff037c283c3f20000ffffffffffffffffffffff000fcf0f3b333332cffc0003f00ff03fc3c3c3f3039c000000000000000000fffffc0ff33fc97d7d7c5d
  | 0, 2 => 0x3f00ff037c3c3c3f3fffffc00000003fffffffc0000000fcf0f03fffffccf039ce38e2cccb6aaaaabaafffffffffffffc00000000e3e0000fcf0f3800000000ffff03fff0003c03fc03031c1ffff030f0c4cccccd30
  | 0, 3 => 0xffff00000fffffffffffff0000000fc0000000000000ffff0000000003ffffff00ffff000fcf0f38000000000000fffff00003fffc0000000003f00cc037c3c283a20000fffff00003fffc00ff000003f00cc03400000000
  | 0, 4 => 0x3fffc0000fffffffff0000000000000039c000fcc0c33fffeabcf0380000fcc0c322222228a039c000fcc0c322222228a039c000fcc0c33333222cf039c000fcc0c32aaaaab8afffffc0ff33fc83c3d7c0c
  | 0, 5 => 0x39c000fcf0f33ffffffcffc630000033349555554550000ffffffffc3fffffcff039cfffffcccb7fffeabff0380000fcc0c30000000000380000fcc0c33333222cf039c000fcc0c3000000000039c0000000003fffc0000
  | 0, 6 => 0xfc63000003334bffffffff039c0000000003ffffff000000fc000fffc3fc03fc000000fc00000003fc03fcfc0000000fc00003fffc00cfffff000fc0000000000000fc0003f00ff03c00000000039cfffffcccb400000000
  | 0, 7 => 0xfc00003fffc00ff0000fffffffffc000000ff039cff8e2ffff4000000000000fffff00003fffffcffe3e0000fcf0f3b333332000000000fcf0f03333330cf0000fc000fffc3fc0000fcfc0003f00ff03fc3c000f3
  | 0, 8 => 0xe380000e0f0f3b332332cf1c1ffff030f0c400000000039cfffffffff7fc03fcfc039cff8e2ffff6aaaaabaafffffffffffffffc03fcfcffff00000ffffc0003ff00039cff8e2ffff7feabfffe000003f00cc036828283f3
  | 0, 9 => 0x3ffffffff0000fffff00003c3c000f30000fffff00003fc0000fcffff0000000003ffffffff0000fffffffffc0003ffff000003f00ff03e828283f3039cfffffcccb6aaaaabaa000003800ff037c283c3f2
  | 0, 10 => 0x3f00cc037ffffffff00000000000003fffffc00ffff0000000003c3c3c3000000fc000fffc3c003c0f00000fc000fffc3c00280f0e3e0000fcf0f3bffffffff039c0000000003fffeab00fffffffffcccb400000000
  | 0, 11 => 0x3fffc0ff00fc3ffffffff0380000fcc0c33f3f2a3cfffff03fff0003ffffffffffc0003f00ff03fc3c3c300fc0003f00ff03c00000000fc63000000000bffffffff039cfffffffff400000000039cff8e2cccb7feaaabfe
  | 0, 12 => 0xff003c003c0f0fc00fff00ffffc00000000000003fff0003ffc03fc030000fc00000003fc0000fc03fffc0ff00fc03c3c3c0ce3e0000fcf0f3b030302c30000fffffffffc000000000380000fcf0f3000000000
  | 0, 13 => 0xffff000fcf0f3bffff32cffc0003f00f003bc3c3c3f3fc000000000003c3c3c300ffff03f00ff03c0000000003ffff8ffccff6bebebfae0000fc000fffc3fc02a8fc039cfffffcccb7fc02a8fc039c000fc00003ffbbffcf
  | 0, 14 => 0xffff0000000003fffeab00e3e0000fc00003333332cf0000fff030f0c7ffffffff000003f00cc037ffc2abf3000003f00cc037c28283f2fc0003f0000003c3c000f3fc00fffffff03fc3c3c3f3000003f000000000000000
  | 0, 15 => 0x39c0000000003fffeab00ffff000fcffffc00000000039ce38e2ffcb7eaabebfafffffffffffffffffc00ff000003f00cc037ffc3fff3e00000000f0f3b330332cf039c000fcc0c33fffeab00001cfff030c084cccc8930
  | 1, 0 => 0x3fc03fc000000fffff000000003ff00ffff000fcfffff3333ffcfe380000fcf0c3b333322cf0000000fc00003ffffffffffff000fcfff3800000000ffff0000000003fc03fc00fc0003f00ff03fc003c0f0
  | 1, 1 => 0xfc00000fcf003bffffc3cf000003f0000003c3c000f3039cfffffffff7feabfffefc0003f00ff03f030302c30000ff8e200003fea800feffff0000000003c3c28300039cfffffffff7fffffffffffffc000fffc3fffffffc
  | 1, 2 => 0x380000fcf0f33333332cfffff000fcc0c33ffffffcf039c0000000000000000000000fffff00003fffffffffc0003f00ff03fffffffffe3e0000fcf0f3b300330cce3e0000fc00003333000cf0000fc000fffc3fc03fccc
  | 1, 3 => 0x3f00cc037838283e30000fffff00003333000cffffffc000fffc000000000fc00fffffff03c00000000039cff8e2cccb6aaaaabaafc00fc0ff00fc3c3c3c30c000003f00cc037c3c3c3f3ffff000fc00003ffffffcf
  | 1, 4 => 0xffff000000000333333200ffe3000fcf3f7b333376cf03ff000ffff003c03fc0f0000003f00ff034000000000000fc000ccc83fc03fcfcfffffc0ff33fc800000000000000000fff03fc03fcfcfc0000000f003bc3c3c3c3
  | 1, 5 => 0x3f00ff03e828283a20000fc000fffc000000000ffff000fcf0f3bc3c3c3c3ffff03fff0003c00000000000000000f0f03fc03fcccfffffc0fcffff800000000000000000f0f33330332cf0000ffffffffc000000000
  | 1, 6 => 0xfc000fffc3ffffffffe3e0000fc0000333333200000003f00cc037fffeabff039c0000000003feabff000000fc00000003fc03fc000000fc0fc00003fffc00ff039c000fccccb73332abcf0000000fcf0f38000000cf
  | 1, 7 => 0xfc00fff00fffffffc3fffffc0000000ff03bc3c3c3f3039cfffffcccb400000000039cfffff00000000000000000000fcf0f03300330ccfc0003f0000003c3c3c3f3e3e0000fcf0f3bff33fecfffff00000ffffc00000000
  | 1, 8 => 0xfc0003f000000000000000000003f00cc037c3c3c3f3e3e0000fcf0f3b333000cfffff000fcf0f3bfc03fcccfc630071d0000bfffffffffc63fff033f3cc000154300000000fc00003ff33fccf0000fc0000000000000000
  | 1, 9 => 0xfc630071d0000801540001000003f00cc037fffe83f3000003f0000003fffc00f30000fff0300000cccc00300000fc000fffc3300330cc039cfc000ccc83fffeabfcffffffffffffffffffff00fc0003f0000003c3c3c300
  | 1, 10 => 0xe000000fcf003b333302cf0000fff030000000000000ffff000fcf0f3bfffc00cffc0003f00ff03fc3c3c3c3000003ffc00003fffc00ff03ff03f0000fc3c3c03cf3000000000ffffffffc0000ffff000fcf0f3bffffff00
  | 1, 11 => 0xe3e0000fcc0c33333332cfffff0000000003c3c000000000fff030f0c4cccccd300000fc000ccc83fc02a8fce000000fcf003b030302c3e3e0000fc00000000000000000000fc0000333300000fc63000003334800015400
  | 1, 12 => 0xffff00000ffffc0003ffff0000fff030f0c400000030e3e0000fcf0f3bffff32cf039cff8e2ffff7fea800feffff000fc00003333000cf000000000fffffffffffff0000fc000fffc003fc0303e3e0000fcfff3bf333f2ff
  | 1, 13 => 0xfcff003f333c0ff000003f00ff03c00000000ffff03f0000003fffffff30000fffff00003fea800feffff000fc00003ffffff00ffff0000000003fc0000000000fc000fffc3fffffcfce3e0000fcf0f3b333222cf
  | 1, 14 => 0xffff03f00ff03ffffffff3fc00000fc00003f3f3c3cf000003f00ff037c3c283f3fc0003f00ff03c3c3c3c0c0000fc00000003fc0000fcfc0003f00ff03c00000000ffff03ffcfff3c00000000ffff000fcfffffffffffff
  | 1, 15 => 0xfffffffff00003fffffffffc0003f00ff03fffffc3f3039ce3fe2cccb6aaaaabaa039c000fc00003fffeabcf039ce38e2cccb7ffffffff0000fc000f0f03fc03fcfc0000000fc00003333000cf039cfffffcccb7fffeabaa
  | 2, 0 => 0xfffffc0000003ffc0003fc03fffc0ff00fc000000000039cfffffffff7fffc00ffffffffffff0f3800000000e3e0000fcf0f3b030202c3039cfffffcccb7fffeab00fc63000fc3334b333154cfffff0000000000000000ff
  | 2, 1 => 0xfc0000000000000ffff00000ffffffffc00ffe3e0000fcfff38000000000000fc00000003fffc00fcfc0000000f0f3bffc3ffcf0000ffffffffc3fc03fcfc0000fc00000000000000000000fffff0000000000000
  | 2, 2 => 0xffffffffffffffc3c3c3f3ffe003ffcfff3c00000000fc63000000000800000000039cfffffffffeaaaaabff039ce3fe2cccb7ebeaabfbe3fc000fcf0f3bffffbbcffffffc0ff00fc17d7d7c0c0000fffff00003fffc00cf
  | 2, 3 => 0xffff00000ffffc00000300039cfffe3cfcf6aaaaabba039ce38e2cccb7feabffaa039cfffffcccb7ffffffffe3ff000fcf0f3b3f3f3ecfffff000fcf0f3bfffffffffc0003f00ff03fffc3fff3000003800cc037c3c3c3f3
  | 2, 4 => 0x39cff8e2ffff6aaaaabfe1c1ffff0300000cccccd30ffff03f00ff03fc3c3c3f3039cff8ffccff6aaaaabaee3e0000fcffffb3333fecfe3e0fc0fcffffbff33feffffff0000000003ffffff00fc0003f00ff03fc3c3c3f3
  | 2, 5 => 0x39cfffffffff6aaaaabaaffff0000000003feabff00fc0003f00fffffc3c3fff30000fff00ffff7ffc3fffffffffffffcccb7ffffffffe3e0000fcf0f3b333332ff039ce38e2cccb7fffeabaa039cff8e2ffff7322332ce
  | 2, 6 => 0x39ce38e2ffff6aaabffaaffff0000000003ffffffff03ffff8ffccff4000000000000fffff00003ffffffff039c00000ffff40003ff000000000fc00003fffc00fffffffffffffffc00000000fc00fffffff03fffffc3ff
  | 2, 7 => 0x39cfffffcccb7feaaabfe0000fc000fffc00003fc00039cfffffcccb7ebeaabfbfffffffffff03c00000000fffffffffffffffffc0000039ce38fecccb7fffeabefffff000fcfffffffffffcf03fffc0ff00fc03c3c3c00
  | 2, 8 => 0xfffffffffc000000cf1c1ffff03000c40ccc0d00ffff03f00fffffc3c3fff3fc0000000ff03c0003c300039cfffffcccb7bbbaabeffc0003f00ff03fffffc3ffffff000fcfff3bffffffffffe0000fcf0f3800000000
  | 2, 9 => 0xfffffffffffffffc0000fc1c00fff030f004ccccc1300000fffff00003fc000000039cfffffcccb7ffffffff00000000000003c3c3c3f3039cff8fecccb7ffbaabff039cff8e2ffff7ffffffff039cff8ffcccb6bebeabae
  | 2, 10 => 0xe3e0000fcf0f3bffff32ff0000000000000003fc03031c1ffff030f0c4c0c0c130fffffff0300003ffffff30039c0000000003ffffff0003fffc0ff00fc03c3c000c0000fffff00003ffc000ff0000fff030f0c400000000
  | 2, 11 => 0xfc63fc000fffcbfc03fcfc0000fc000fffc3ffc3ffff039ce3ffecccb7fbfaabff039cfffff00003ffffffffff9cfffffffcbfffffebff039ce3fffcccb6abfeababffe003ffcfff3ff3f3f3fffc00fffff00003ffffc3ff
  | 2, 12 => 0x39c03fff0003403fc030303fffc0ff000003c3c3c0c0000000fc00003f33000ffe3e0000fcf0f3b3333ffcffffffff03ffffc0003ff30fc630071d00009555554550380038e0fff37f2a3f3fee3e0000fcf0f3bf3f3f3ff
  | 2, 13 => 0xfff030000000000030039cfffffffff7fffeabff039ce38e2cccb6abfeababe3e0fc0fcffff8000000000000fffffffffc000000ff039c000e0f0f33feabffce0000fc000ffffffc03fcfce00003f00fc03fc3c383f3
  | 2, 14 => 0xffff000fcffffc0003ff000000fff0000003fffc00ffe3ff000fcf0ffb33333ecf039cfc000fffc3fffffffcffff00000ffffffc03ff00039c0000000003feabff00ffff000fcfffff333332cffffffffffffffc0003ff00
  | 2, 15 => 0xfffff00003fffc00f30000fffff00003f3f000fffc0003f00ff03fc283c3f2fffffc000fffc3fc03fcfc039cff8e2ffff7fffffffeffff03fff0003c00000303ffff00000fffffffffff00ffff00000000000003ff00
  | 3, 0 => 0x38003ffcccc37f3f2a3ff0000fff030f0c0cccccc300000fc000fffc3fffffcffffffffffffffffc3c000f303fffc0ff00fc000003c0cffff00000ffffccccfff300000000fc00003333332cffc630071d3334801555401
  | 3, 1 => 0xfc0003f00ff03ffffc00000000fffff00003c3c00000039ce38e2cccb7fffeabffffffffffff0f3bffffffffffe0000fcfff3f3333f3cf03ffff8ffccff6aaaaabaafffffffff00003ffffff0003ffe38e2ccff6aaaabfaa
  | 3, 2 => 0xe3e0ffffff0f3800000000039cfffffffffeaaaaabaa03ffe38e2cccb6bebebfaae3e0000fcf0f38000000000000000fc00003333330cf0000fffff00003fffffcff039c03f00cc037fffeabf3039ce38e2cccb6aaaaabaa
  | 3, 3 => 0xff0000fffff00003fffc00fce3e0000fcf0f3b33ff33cffffffc000ffffffc03fffc000000000fffc00003fc00fc0003f00ff03fffc3ffff039cff8e200003feabfffefc0003f00ff03ffffffff3
  | 3, 4 => 0x3ff0000000fc000003c0003fffc0ff00fc03c003c0ce3fcffffffcfbfffffbbffffff00000ffffc0003fc00fffffff030f0c7ffffff000000fffff00003ffffc3ff039ce38e2cccb6aaabffaaffff000fcf0f3f333333cf
  | 3, 5 => 0x3ff0000000002bebebf001c1ffff030f0c4cc00cc301c1ffff030f0c400cc01301c1ffff030f0c40000cd301c1ffff030f0c4cccc0030039ce38e2fcfb7feabffeee3e0000fcf0f3bfc03fc00e3e0000fcf0f3bffffffcf
  | 3, 6 => 0xfc63fffff0000bfffc00ffe00000000f0f3b030302c300000000000003fffc00ff039ce3fe2cccb7fffeabfbfc6303f00ff37fc3c3d7f30000fffff00003c00000f0fc00fc000fffc3ffc3fffc0000fc000fffc3fccffdfc
  | 3, 7 => 0xe3e0ffffff0f3bffff32ff0000fc000fffc3fc03fcfc0000fffff00003fffc3cfffc0003f00ff03fcfcfcff3ffffff8e2ffff7fffffffe0000fffff00003fffc03ff03ffe38ffcccb6aabeabaafc0003f00ff03fc3ffc3f3
  | 3, 8 => 0xe000000fcf003b333000cf039ce38e2cccb7ebebebfb039cfffe3cccb6eeeeabbaffe0000fcf0f3bf3f3f3cf039ce38e2cccb7ffffffaa0000fffff00003fc03fc00e3e0000fcf0f3b333332cf039cfffe2cccb7ffeaabff
  | 3, 9 => 0xfc0003f00fffffc3c3c3f30000fffff00003fffc00ff00000000000003ffffff00fc63000003334800000000fffffffffffffffffeabff0000fc0ff00fc00000000c0000fffff00003fffccdff0000fff00cccb7ffc2abff
  | 3, 10 => 0xe3e0000fcf0f3b322332ce039cfffffcccb6aaaaabff0000fffffffffc000000fce3e0000fcf0f3800000000fffffff00ffffc00000000fc630071d0000800000000fffffffff00003fffc00ff000003800ff036828283a2
  | 3, 11 => 0xfffffff037ffffc3ff03fffc0ff00fc0003c000c039cfc0ff00c803c3c280c039c0000000002aaaaab0003fffc0ff00fc03030300cffffffffffffffffffffcf039c0000000002aaaaab000000fffffffffc000000f3
  | 3, 12 => 0xfc0003f00cc037c3c3c3f3ffff000fcf0f3b33ff33cf0000ff8e2ff037feabc3fee3e0000fcf0f3bfffc0000fc0003f00fff3fffc3ffff039cff8e2cccb7fffeabfeffff03f00cc037fffffff3039cfffe2ffff7ffebffff
  | 3, 13 => 0xfffffffffffffffeabfffe0000fff030f0c4000000ff039ce3fe2ffcbeaaaaabfbe3e0000fcf0f3bff33feff039cff8e2ccff6beaabfaeffff000000003c00000300ffff00000ffffc0003c300039cff8e2ffff7c283c3f2
  | 3, 14 => 0xfc000fffc3fc03fffce3e0000fcf0f3800033200ffff0000000003ffffff03fc00fffffffffc00000000e3e0000fcf0f3b3f3f3ecf039ce38e2cccb7feabfffee00003800ff03fc383c3f30000000fcf0f3800000000
  | 3, 15 => 0xfc00003030000c30000fc000fffc3fffc00000000fc000fffc3fc03fcff039cfffffffffc00000000ffff00000ff003fffffff0039cfffffcccb7c3c283f3fc0003f00ff03ffc03fc0000000000000003fc03fcfc
  | 4, 0 => 0xfc00003300000cc0000000000000000000000039ce38e2ffffeaaaaabaa039cff8e2ffff7feabff00039cfffffcccb7333222cf039ce38e2cccb6eeeeefbafc0003f00ff03fc3c283f303ff000ff00000003c0000
  | 4, 1 => 0xffff0000000003ffffff0c0000fffff00003ff3000ffffff0000000003fffffff3fc0003f00ff03fc3c3c3ff0000fc000fffc3fc3ffcfcffffffffffffffc3c283f30000000fc00003fffc00000000fff03ffffc00000030
  | 4, 2 => 0xffffffffffffc000000000e3e003ffcfcf3ff3f3b3ffffffffffffffff333332cfffff03fff0003c03fc0003e3e0000fcfffff333332cfffff00000000000003ff00ffe0000fcf0f3bc3c3c300ffff0000000003fffffffc
  | 4, 3 => 0xfc00003f3f000cf1c1ffff030f0c4cccccd00ffff03fff0000003fc0303000000000000003c3c3c0cfffffc0fcffffbffffffff0000000fcf0f03333000cfffff03fff0003c03300203ffff03ffcfff3fffffffff
  | 4, 4 => 0xe00000000f0f3b300330cc0000fc000fffc3fffffffc000003fff0003c00000003039fff8e3cccf6aeaeafaaffff00000ffffc03ffff030000000fc00003ff3000cf039ce38e2cccb6aaaaabfffc0003f00ff03fc3c3fff3
  | 4, 5 => 0xe3e0ffffff0f3b333332cfffff00000ffffc0003ff00ffff03fff0003c03fc0300fc0003f00ff03c0003c300001ffff030f0c40c0c0c30ffff00000ffffc3c3fff0c000000000000000003ff00039ce38e2cccb6bebebfae
  | 4, 6 => 0x39c03800ff037feabfff200000000000003ffffffffe3ff000fff0f3b333f32cf039cff8e2cccb400000000ffff00000ffffc000332001c00fff000f0c4ccc0cd30ffff0000000003ffffff30ff9cfffe2fffffffebffff
  | 4, 7 => 0x1c1f000000f0c40000cd00ffff000fcf0f3b3333ffcfffff03fff0003c03c00303000000000ffffc00000000e3fc000fcf0f3bffbbffcf039ce3fffcccbeaaaaababe3e0000fcfff3bc003c0f0039cfffffffcb7ffffebff
  | 4, 8 => 0xfc00fff00ffffffc03fcfc0000fffff00000000000ffe3e0fc0fcf0f3bff3332ff000003ffc00003f3f000ff0000fffffff003ffffc0ffe3e0fffffffffbfffffeffffe0ffffcffffffff3ffffffe003ffcfff3f333332cf
  | 4, 9 => 0xcccccd30ffff000000000003fc0300ffff03f00ff03fffffff00fffffffffffffffc03fc00fffffffffffffffffffff3fffffffffffffffffffffcfc00fff00ff03fffc3c3fffffffff00fffffffffffff
  | 4, 10 => 0xfc0ff000003c3c000cfffffc000fffc3ffffff001c1f03f030000400cc0100e3e003ffcf0f3bf3f332ffffe0ffffffff3ffffff3ff000003fff0000003fc0003fc00fffffff03ffffc00ff001ffc003000c00c0c0c00
  | 4, 11 => 0xffffffffffffffff33feffffffffffffffc3ffffffffe3e0fc0fcffffb333332cf0000ffffffffc3fffc00ff0000fff0000003ffc000ffe3fcff8fefffffffbbffffffffffffffffffffff32fffffffffffffffff3f3f3ff
  | 4, 12 => 0xffffffffffffffc3c3c30003ff00000000003c3c3c00ffffffffffffffffffffff0000fc000fffc0000000fcffffffffffffffffffc3fffc00fff00fffffc3c3c3f3fc00ffffffffffffffffff000003f00ff03c000000f3
  | 4, 13 => 0xfffffffffffffffffffcfffffffffffff03fffffffff0000fff00fffc3ffc3fcff0000fc0fc00003ff3000ff0000fc00000fc03c003c0cffffffffffffffc003c0f0fc0003f000003c03c00303ffffffffffffffffc3ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff92493aaae7ffffff00e3e0249fcf0f3b333332cfb4844bf24dd03fc3c283f34929fd248fffc3fc03fcfcb4844bf24dd03fc3c283f38240249fc5051b333000cfffff92493aaae7ffffff009252fffff5551bfffc00ff
  | 0, 1 => 0x4929fd248fffc3fc03fcfcffffb6dfffafffffffffcffc844bf24ff03fc3c3c3f300006db6c55518000000ffffffb6dfffafffffffffcffc844bf24ff03fc3c3c3f3ffff92493aaae7ffffff004b7bb40db22fc03c3d7c0c
  | 0, 2 => 0xfc844bf24ff03fc3c3c3f3ffffff6dbfffe7fffffffcdb7bb6dfffafdbfffffccf279ce38e2cccb6aaaaabaaffffffffffffffffffffffe3e0249fcf0f3b333332cfb6d602db70003c03fc03031c1fdb6030f0c4cccccd30
  | 0, 3 => 0x6dad00000aaae40003ff008240249fc5051b333000cfffff92493aaae7ffffff00ffffb6dfffafffffffffcf9252fffff5551bfffc00ffb4844bf24dd03fc3c283f39252fffff5551bfffc00ffb4844bf24dd03fc3c283f3
  | 0, 4 => 0x92529249300003fffc0000ffffffffffffffffffffffb7deb6dffd8dbffffeabcfa3c0249fcd0d3b333222cfb7deb6dffd8dbffffeabcfb7deb6dffd8dbffffeabcfb7deb6dffd8dbffffeabcf4b7bb40db22fc03c3d7c0c
  | 0, 5 => 0xffffb6dfffafffffffffcf4821000002224000015400db7bffffffffdbfffffcffb7defffffdddbffffeabffa3c0249fcd0d3b333222cfa3c0249fcd0d3b333222cfb7deb6dffd8dbffffeabcfffff92493aaae7ffffff00
  | 0, 6 => 0x4821000002224000015400ffff92493aaae7ffffff004929fd248fffc3fc03fcfc4929fd248fffc3fc03fcfc9252b6dff5051bfffc00cfffffb6dfffafffffffffcffc844bf24ff03fc3c3c3f3b7defffffdddbffffeabff
  | 0, 7 => 0x9252fffff5551bfffc00ff00006db6c55518000000ff6fbdffaeaffff7feabfffedb7bffffffffdbfffffcffe3e0249fcf0f3b333332cfc360249fcf0f1b333330cf4929fd248fffc3fc03fcfcfc844bf24ff03fc3c3c3f3
  | 0, 8 => 0xe3a0249ecf0f3b332332cf1c1fdb6030f0c4cccccd30ffffffffffffffffffffff6fbdffaeaffff7feabfffeffffffffffffffffffffff6dad00000aaae40003ff006fbdffaeaffff7feabfffe24844bb24dd03e828283f3
  | 0, 9 => 0x9252fffff5551bfffc00ff9252fffff5551bfffc00ffffff92493aaae7ffffff0000006db6c55518000000ff24844bb24dd03e828283f3b7defffffdddbffffeabff6c844ba20ff037c283c3f2
  | 0, 10 => 0xb4844bf24dd03fc3c283f3db7b92493aaac3fffffc00ffff92493aaae7ffffff004929fd248fffc3fc03fcfc4929fd248fffc3fc03fcfce3e0249fcf0f3b333332cfb7de92493888a7fffeab00ffffffffffffffffffffff
  | 0, 11 => 0x37bb40db00fc03c3c3c0cb7c426dfcd8d3ff3f2a3cfb6d602db70003c03fc0303fc844bf24ff03fc3c3c3f3fed6dbfb7ff03fffffc3f30000000000000000000000ffffffffffffffffffffff279cffaeadddb7feaaabfe
  | 0, 12 => 0x480049200ff003c003c0f0fdadfff6cfffffffc3ffff492990924aaadbfc03fc030000fd24855503fc0000fc037bb40db00fc03c3c3c0ce3e0249fcf0f3b333332cf00006db6c55518000000ffe3e0249fcf0f3b333332cf
  | 0, 13 => 0xffffb6dfffafffffffffcffc844bf24ff03fc3c3c3f3fc8402400aa027c3c3c300ffffdbfb7ffafffffffff327fff78fbccff6bebebfae4929fd248fffc3fc03fcfcb7defffffdddbffffeabffeffdb69fefafffffbbffcf
  | 0, 14 => 0xffff92493aaae7ffffff00e3e0249fcf0f3b333332cf0000492000500000000030b58cdbf24dd8bfffc2abf3b4844bf24dd03fc3c283f3fc844bf24ff03fc3c3c3f3fed6fffffff53fffffc3ff90004bf245501bc3c000f3
  | 0, 15 => 0xffff92493aaae7ffffff00efed249fcfafff3333ffcf6f9cebae2ffcb7eaabebfafffffffffffffffffffffffdaddbf24ffaffffc3fff3e1a02496cf0f3b330332cfb7deb6dffd8dbffffeabcf141edb6030d084cccc8930
  | 1, 0 => 0x492990000aaac3fc03fc009252fffff5551bfffc00ffefed249fcfafff3333ffcfe3c0249fcf0d3b333322cf8240249fc5051b333000cfffffffffffffffffffffffffff92493aaae7ffffff00fc844bf24ff03fc3c3c3f3
  | 1, 1 => 0xfed6b6dfffa53fffffc3cf90004bf245501bc3c000f3fffffffffffffffffffffffc844bf24ff03fc3c3c3f30210ffaea55513fea800feffff92493aaae7ffffff00ffffffffffffffffffffffffffff6dbfffe7fffffffc
  | 1, 2 => 0xe3e0249fcf0f3b333332cfffffb6dfffafffffffffcf6fbd92082aaae7feabff009252fffff5551bfffc00fffc844bf24ff03fc3c3c3f3e3e0249fcf0f3b333332cfe3e0249fcf0f3b333332cf4929fd248fffc3fc03fcfc
  | 1, 3 => 0xb4844bf24dd03fc3c283f39252fffff5551bfffc00ffffffff6dbfffe7fffffffcfed6fffffff53fffffc3ff279cffaeadddb7feaaabfefc8426448aa527c3c3c30cfc844bf24ff03fc3c3c3f3ffffb6dfffafffffffffcf
  | 1, 4 => 0xffff92493aaae7ffffff00ebe1249fcf2f7b333376cf4a5249293ff003c03fc0f0fc844bf24ff03fc3c3c3f34929fd248fffc3fc03fcfc4b7bb40db22fc03c3d7c0c4929fd248fffc3fc03fcfcfc8402d24fa03fc3c3c3c3
  | 1, 5 => 0x24844bb24dd03e828283f3db7bff6dbfffc3fffffcfcffffb6dfffafffffffffcfb6d602db70003c03fc03034929b4048fafc3fc03fcccffffffffffffffffffffffe1a02496cf0f3b330332cfdb7bffffffffdbfffffcff
  | 1, 6 => 0x4929fd248fffc3fc03fcfce3e0249fcf0f3b333332cfb4844bf24dd03fc3c283f3ffff92493aaae7ffffff004929fd248fffc3fc03fcfc9252fffff5551bfffc00ffa7cc249fcd8dbf3332abcf00002496c50518000000cf
  | 1, 7 => 0xfdadfff6cfffffffc3fffffc844bf24ff03fc3c3c3f3ffffffffffffffffffffffffffffffffffffffffffffc360249fcf0f1b333330cffc844bf24ff03fc3c3c3f3ebe9b49fcfaffbff33fecf6dad00000aaae40003ff00
  | 1, 8 => 0xfc844bf24ff03fc3c3c3f3b4844bf24dd03fc3c283f3e3e0249fcf0f3b333332cfffffb6dfffafffffffffcf90420051500008015400014821492002724000015430cb69b49fcfafdbff33fccf4929fd248fffc3fc03fcfc
  | 1, 9 => 0x9042005150000801540001b6d6dbfb7dd03ffffe83f39252dbfb75501bfffc00f31012db60305000cccc00304929fd248fffc3fc03fcfcb7deff6dbddda7fffeabfcfffffffffffffffffffffffc844bf24ff03fc3c3c3f3
  | 1, 10 => 0xe2c0249fcf053b333302cf1012db60305000cccc0030ffffb6dfffafffffffffcffc844bf24ff03fc3c3c3f39252fffff5551bfffc00ff91294bf2455adbc3c03cf392529249300003fffc0000ffffb6dfffafffffffffcf
  | 1, 11 => 0xe3e0249fcf0f3b333332cfffff92493aaae7ffffff0000004920005000000000300108fd248ddd83fc02a8fce2c0249fcf053b333302cfe3e0249fcf0f3b333332cf8240249fc5051b333000cf4821000002224000015400
  | 1, 12 => 0x6dad00000aaae40003ff000000492000500000000030f3f2b6dfff0f3bffff32cf6fbdffaeaffff7feabfffeffffb6dfffafffffffffcf00000000000000000000004929fd248fffc3fc03fcfcebe06dbfcfff3bf333f2ff
  | 1, 13 => 0xca406dbfcff51bf333c0ff24844bb24dd03e828283f3ffffdbfb7ffafffffffff39252fffff5551bfffc00ffffffb6dfffafffffffffcfffff92493aaae7ffffff00db7bff6dbfffc3fffffcfce3e0249fcf0f3b333332cf
  | 1, 14 => 0xffffdbfb7ffafffffffff3fec426dfcfa53ff3f3c3cffc844bf24ff03fc3c3c3f3fc844bf24ff03fc3c3c3f34929fd248fffc3fc03fcfcfdaddbf24ffaffffc3fff3ffffffffffffffffffffffefed249fcfafff3333ffcf
  | 1, 15 => 0xfffffffffffffffffffffffed6dbfb7ff03fffffc3f3b79cebfe6ddcbfebeaabfbb7deb6dffd8dbffffeabcf279ce38e2cccb6aaaaabaa4929fd248fffc3fc03fcfc9252b6dff5051bfffc00cfb7defffffdddbffffeabff
  | 2, 0 => 0x2484fd24855527fc0003fc037bb40db00fc03c3c3c0cffffffffffffffffffffffffffffffffffffffffffffe3e0249fcf0f3b333332cfb7defffffdddbffffeabffca61249fc7275b333154cfffff92493aaae7ffffff00
  | 2, 1 => 0x9252b6dff5051bfffc00cf6dad00000aaae40003ff00ebe06dbfcfff3bf333f2ff9252ff6db55503fffc00fcfdadb6d6cfafffffc3ffcfdb7bffffffffdbfffffcff0000fd24855503fc0000fcdb7bffffffffdbfffffcff
  | 2, 2 => 0xffffffffffffffffffffffffe46fffcfff3ff3f3f3ff0000000000000000000000279cefbeedddbeaaaaabffb79cebfe6ddcbfebeaabfbf7feb6dfff8fbfffffbbcfdb7bb44db22fc17d7d7c0c9252fffff5551bfffc00ff
  | 2, 3 => 0x2484000000002400000300279cebae2cdcb6aaaaabba6fbdf38e2eeef7feabffaaffffffffffffffffffffffe3fbb49fff0ffb3f3f3ecfffffb6dfffafffffffffcffdaddbf24ffaffffc3fff3248443820cc036828283a2
  | 2, 4 => 0x279cefaeadddb6aaaaabfe1c1fdb6030f0c4cccccd30ffffdbfb7ffafffffffff3279ce78eaccdb6aaaaabaeebe9249fcfaffb3333fecfebe9fdbfcffffbff33feffffff92493aaae7ffffff00fed6dbfb7ff03fffffc3f3
  | 2, 5 => 0xffffffffffffffffffffffffff92493aaae7ffffff00fdad4bf24ffaffc3c3fff3fdadfff6cfffffffc3ffffffffffffffffffffffffffe3e0249fcf0f3b333332cfb7def3cf3cccb7fffeabaa6fbdffaeaffff7feabfffe
  | 2, 6 => 0x6fbde38e2eeef6aaabffaaffff92493aaae7ffffff0027fff78fbccff6bebebfae9252fffff5551bfffc00ff6dad00000aaae40003ff008240249fc5051b333000cffffffffffffffffffffffffed6fffffff53fffffc3ff
  | 2, 7 => 0xb7defffffdddbffffeabff4929fd248fffc3fc03fcfcb7defffffdddbffffeabffffffffffffffffffffffffffffffffffffffffffffffb7def7dffdcdbffffeabefffffb6dfffafffffffffcf037bb40db00fc03c3c3c0c
  | 2, 8 => 0x6db6c55518000000ff141f92403000c40ccc0d00fdad4bf24ffaffc3c3fff36c8400000aa0240003c300b7defffffdddbffffeabfffc844bf24ff03fc3c3c3f3ffffffffffffffffffffffffe426dfcfaf3ff3f3f3cf
  | 2, 9 => 0xffffffffffffffffffffff1c16db6030f004ccccc1309252fffff5551bfffc00ffb7defffffdddbffffeabff0000000000000000000000a7dcffbfedddbfffbaabff6fbdffaeaffff7feabfffe27def78fbccdb6bebeabae
  | 2, 10 => 0xe3e0249fcf0f3b333332cf00000000000000000000001c1fdb6030f0c4cccccd30ffffdb693afae7ffffff30279c82082888a6aaaaab00037bb40db00fc03c3c3c0c9252fffff5551bfffc00ff0000492000500000000030
  | 2, 11 => 0x4929fd248fffc3fc03fcfc4929fd248fffc3fc03fcfcb7dcefffedddbffbfaabffffffffffffffffffffffffffdefffffffdbfffffebffb7dee3df7cccbeabfeababffe46fffcfff3ff3f3f3fffed6fffffff53fffffc3ff
  | 2, 12 => 0xb6d602db70003c03fc0303037bb40db00fc03c3c3c0c82406dbfc5551bf33000ffe3e0249fcf0f3b333332cf6dad49200afae40003ff3090420051500008015400016fa46fae8fff37f2a3f3fee3e0249fcf0f3b333332cf
  | 2, 13 => 0x492000500000000030ffffffffffffffffffffff279ce38e2cccb6aaaaabaaebe9fdbfcffffbff33feff00006db6c55518000000ff6fbdb68eafaff7feabffce4929fd248fffc3fc03fcfcf4844bf24fd03fc3c383f3
  | 2, 14 => 0xefed249fcfafff3333ffcf9252fffff5551bfffc00ffe3e9249fcf0ffb33333ecfffffff6dbfffe7fffffffc6dad90000aaae7fc03ff006fbd92082aaae7feabff00efed249fcfafff3333ffcfffffffffffffffffffffff
  | 2, 15 => 0x9252fffff5551bfffc00ff9252fffff5551bfffc00fffc844bf24ff03fc3c3c3f3ffffff6dbfffe7fffffffcffffffefbffff7fffffffe2484009240003c00000303ffff92493aaae7ffffff006dad00000aaae40003ff00
  | 3, 0 => 0xb7c46fffcddd3ff3f2a3ff181bdb6030f0c0cccccc304929fd248fffc3fc03fcfcffffffffffffffffffffff01292404800fc000003c0c6dad00000aaae40003ff008240249fc5051b333000cfd863005152224801555401
  | 3, 1 => 0xfed6dbfb7ff03fffffc3f39252fffff5551bfffc00ff279ce38e2cccb6aaaaabaaffffffffffffffffffffffefe4249fcfaf3f3333f3cf27fff78fbccff6bebebfaeffffffffffffffffffffff27bde38e2ccef6aaaabfaa
  | 3, 2 => 0xf3f2ffffff5f3bffff32ff279cefbeedddbeaaaaabff27fff38f3ccef6bebebfaaf3f2b6dfff0f3bffff32cfc360249fcf0f1b333330cf9252fffff5551bfffc00ffb7dedbfb7dd8bffffeabf3b7def3cf3cccb7fffeabaa
  | 3, 3 => 0x9252fffff5551bfffc00ffe3e0249fcf0f3b333332cf6dadfd248fffe7fc03fffc492900000aaac00003fc00fc844bf24ff03fc3c3c3f36fbdffaeaffff7feabfffefc844bf24ff03fc3c3c3f3
  | 3, 4 => 0x1290000000ac000003c00037bb40db00fc03c3c3c0cf7feffffffdfbfffffbbff6dad00000aaae40003ff00ffffdb693afae7ffffff309252fffff5551bfffc00ff279ce38e2cccb6aaaaabaae7e4249fcf0f3f333333cf
  | 3, 5 => 0x27ff9209388ae6bebebf001c1fdb6030f0c4cccccd3014164b6030500400cc01300c0d492000f0c40000cd301c1fdb6030f0c4cccccd306fbdf78eafeff7feabffeeebe9b49fcfaffbff33fecfe3e0249fcf0f3b333332cf
  | 3, 6 => 0x9252fffff5551bfffc00ffe1a02496cf0f3b330332cf0000000000000000000000b7defbff7ddcbffffeabfbfca54bf24ff27fc3c3d7f39252fffff5551bfffc00fffdadff648fffe7ffc3fffc4929fd248fffc3fc03fcfc
  | 3, 7 => 0xf3f2ffffff5f3bffff32ffdb7bff6dbfffc3fffffcfc9252fffff5551bfffc00fffc844bf24ff03fc3c3c3f3ffffffefbffff7fffffffe9252fffff5551bfffc00ff27dee38f3cccb6aabeabaafc844bf24ff03fc3c3c3f3
  | 3, 8 => 0xe2c0249fcf053b333302cf279ce38e2cccb6aaaaabaa379efbee3cdcb6eeeeabbaffe426dfcfaf3ff3f3f3cf279ce38e2cccb6aaaaabaadb7bffffffffdbfffffcfff3f2b6dfff0f3bffff32cfb79cfffeedddbfffeaabff
  | 3, 9 => 0xfc844bf24ff03fc3c3c3f39252fffff5551bfffc00ff00000000000000000000004821000002224000015400ffffffffffffffffffffff000024048005000000000c9252fffff5551bfffc00ffb58cfff6cdddbfffc2abff
  | 3, 10 => 0xe3e0249fcf0f3b333332cf279cefbeedddbeaaaaabff00006db6c55518000000ffebe9b49fcfaffbff33fecfffffffffffffffffffffff9042005150000801540001ffffffffffffffffffffff6c844ba20ff037c283c3f2
  | 3, 11 => 0xfed6fffffff53fffffc3ff0252240db00500003c000c035ab40db00d803c3c280cb7de92493888a7fffeab00037bb40db00fc03c3c3c0cffffffffffffffffffffff6fbd92082aaae7feabff0000006db6c55518000000ff
  | 3, 12 => 0xfc844bf24ff03fc3c3c3f3f7f626dfff0f3f33ff33cf6e94ffaeaff537feabc3fef3f2b6dfff0f3bffff32cffdadfff6cfffffffc3ffffb7deffefbdddb7fffeabfeffffdbfb7ffafffffffff3ffbdfffeefffffffebffff
  | 3, 13 => 0xffffffffffffffffffffff0000492000500000000030279cebbe6ddcbeaaaaabfbe3e0249fcf0f3b333332cf27bdf78eaccff6beaabfae24840000000024000003006dad00000aaae40003ff006fbdffaeaffff7feabfffe
  | 3, 14 => 0x4929fd248fffc3fc03fcfce3e0249fcf0f3b333332cfffff92493aaae7ffffff00ffffffffffffffffffffffe3e0249fcf0f3b333332cf279ce38e2cccb6aaaaabaaec844bb24ff03fc383c3f300002496c50518000000cf
  | 3, 15 => 0x8240249fc5051b333000cfdb7bff6dbfffc3fffffcfc4929fd248fffc3fc03fcfc279cefbeedddbeaaaaabffffffdb693ffae7fffffff0b7defffffdddbffffeabfffdaddbf24ffaffffc3fff30000000000000000000000
  | 4, 0 => 0x8240249fc5051b333000cf92529249300003fffc0000279ce38e2cccb6aaaaabaa6fbdffaeaffff7feabfffeb7defffffdddbffffeabff279ce38e2cccb6aaaaabaafc844bf24ff03fc3c3c3f302520009300000003c0000
  | 4, 1 => 0xffff92493aaae7ffffff009252fffff5551bfffc00ffffff92493aaae7ffffff00fc844bf24ff03fc3c3c3f34929fd248fffc3fc03fcfcffffffffffffffffffffff9252b6dff5051bfffc00cf0000492000500000000030
  | 4, 2 => 0xfffffffffffffffffffffff7e46fffcfdf3ff3f3b3ffffffffffffffffffffffffb6d602db70003c03fc0303e3e0249fcf0f3b333332cfffff92493aaae7ffffff00ffe426dfcfaf3ff3f3f3cfffff92493aaae7ffffff00
  | 4, 3 => 0x924026dfc5051bf3f000cf1c1fdb6030f0c4cccccd30b6d602db70003c03fc03030000000000000000000000ffffffffffffffffffffffc360249fcf0f1b333330cfb6d602db70003c03fc0303ffffffffffffffffffffff
  | 4, 4 => 0xe1a02496cf0f3b330332cf4929fd248fffc3fc03fcfc0000009240001800000003279ff38e3cccf6aeaeafaa6dad00000aaae40003ff008240b49fc5051bff3000cf279ce38e2cccb6aaaaabaafc844bf24ff03fc3c3c3f3
  | 4, 5 => 0xf3f2ffffff5f3bffff32ff6dad00000aaae40003ff00b6d602db70003c03fc0303fc844bf24ff03fc3c3c3f3001bd9203050c00c0c0c306dad00000aaae40003ff000000000000000000000000279ce38e2cccb6aaaaabaa
  | 4, 6 => 0x6fbddbaa2ffaf7feabfff20000000000000000000000e3f2249fff0f3b333f32cf279cffaeadddb7feaaabfe6dad00000aaae40003ff001c0ddb6000f0c4ccc0cd30ffff92493aaae7ffffff00ffbdfffeefffffffebffff
  | 4, 7 => 0xc0d000000a0c40000cd00efed249fcfafff3333ffcfb6d602db70003c03fc03030000000000000000000000effdb69fefafffffbbffcf279ce39e6cccbeaaaaababebe06dbfcfff3bf333f2ffffdefffffffdbfffffebff
  | 4, 8 => 0xfdadfff6cfffffffc3ffff00006db6c55518000000ffe3e0fdbfcf5f3bff3332ff92406fffc5551bf3f000ffda52fffffff51bffffc0fffbfbfffffffffbfffffeffffedffffcffffffff3ffffffe46fffcfff3ff3f3f3ff
  | 4, 9 => 0xb6d6024930002403fc0300ffffdbfb7ffafffffffff3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc84fff6cff53fffc3c3ffffffffffffffffffffffff
  | 4, 10 => 0x252b40db005003c3c000cffffff6dbfffe7fffffffc1416024030000400cc0100f3e06fffcf5f3bf3f332fffff6ffffffff3ffffff3ff925202db70001803fc0003fed6fffffff53fffffc3ff001b90003000c00c0c0c00
  | 4, 11 => 0xffffffffffffffffffffffffffffffffffffffffffffebe9fdbfcffffbff33feffdb7bffffffffdbfffffcff9000fff6c5551bffc000ffeffdffbfefffffffbbffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 12 => 0xffffffffffffffffffffff037b9009300ac03c3c3c00ffffffffffffffffffffff00006d24855500000000fcfffffffffffffffffffffffdadfff6cfffffffc3ffffffffffffffffffffffffff000049b2455018000000f3
  | 4, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffd929fff6cfffdbffc3fcff8240fdbfc5551bff3000ff0129b404800fc03c003c0cffffffffffffffffffffffb48402d240003c03c00303ffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 88 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 88 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 624 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 624 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 624 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 624 then wireAt i else 0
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
  | 5 => 6
  | 6 => 345
  | 7 => 1691
  | 8 => 811
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd4382731a0e22acd6fcae67068fdbd985bd277922b991369
  | 6, 0 => 0x2e7e1a3b2e310bf32e26e0c62dd375cf2c7210212c5aabf92c14dabd2be53bd529d717d227df4e7a27b51dfc27005a8626cc1f0326b594be24f8bb3923a8f065232f8d6f21aef51320ce38fb209a06311feda5241fb82d731e0f05271dfd93061d65f4211a877b5d19ce11a5182ff2731817f70717c917811745a0541697420c166340e615cf6dc515375ec5140c3e8613075f691221b09311b172ec10fdbd67107f72fa1063e3d80d5c46e10d56eb930c4eb5bb0b37d2940b2221f40a7bcb660a0c30b60a025bc109a901a909a751e6099c33af09009fb80808ee79075a15f8042c734a040f53680238194b01e21a6a01b0a47b01541537014e3417003fdc58
  | 6, 1 => 0x60373c28601b9ea35f48f3fc5ef2dcab5d5efb785d3d6f455cc2266a59c716f6593fe8a15903dd165883540b5881a70a5874cf945792a598540ba33f53d1aa1f535595c6522f309251c6c4db5135d96c50dda58d4f3847284e386a314d04f6b64cf331264cb50bb64b06844d49ddca56486797c747ed142a47c96a6c470cf6a646d9b8fa46d125fd461b675f453a3b244402402143d5a75743c462a942ed896341bef98c41b3d1db3d41a7f93d2ab8d13c5291f23b6307fc3b0d9e3e38bfb55c3833b7eb381f731f36c49d4c364602ee36035db935f35f1b35eec91c35757cee32a8b62931a8b8d23164b4f23101187d309bda06307f212b305f07162fdc1ef7
  | 6, 2 => 0x9c3d31739b98ebb197b5974393f9426292b9e82991d1c95791acaa4690ca55528e4d617c8cc108fc8c9852738c3806d38c3065a08b47ddbb8b4791658a7c240c89949d63893f88e089059821881cbfe787b76a018666e3e18561a9c58555aae181998be980e3b5a3808fc40d8053281e7fab7d917c2c12ae7bff4cd57ba7df217a6d1b7e79c0691e79827824789abc4c771b19cb7693eb7676434fab757eeace74e4e810741a191f738520e972ec9ce372b4e408723e8e83720702d16fd9d1fb6fa5f1886e0285ca6dfb31fe6d5be6966d5b7c626ae8d66c6912e5a46912a0a0680da6f0680bf9ef6613bcfc651d6d41644d78e763face0460f3310d606b9fd1
  | 6, 3 => 0xc677140fc60e03a9c4ac98a6c3114fe9c248bde9c15ba1ffc14d4ac5bf5f408abf191d62be901873bd144e0ebd12a10dbcf5f468bc6288e4bab405a2ba1a5619b920c377b8d20883b87cbf79b847b4a4b798594bb6e7e13eb66921aab65fc1a6b627d574b627af6fb60ab262b5f8676db4d4dfdeb49d9018b475088bb4232691b40e5d84b2f4ee47b2536edab06b4fc2afe93e94af25cc2cad054580ad03987fac713025ac65bc6dab0b5b8caaa46ec6aa85817caa2d4d9daa150bd1a9b343cda92c1578a86f80e2a860fc6ba604b3c6a57135a1a5297a3fa4772e63a257ab6aa1ec5c8ea1cf8953a1bbb2d4a1ad76c49ea90a779d9551169d254f679cf14429
  | 6, 4 => 0xf22611fef2029227f196f8b8f185ecf7f14030cef1333154f00b7391efbe72e8ee539b2bed817deded473d71ecc25f31eb90175ce9c3a3c5e8dffbfae6e3fb1ee6d87075e6bb5093e6b9a392e69a245be4c1669fe3cb16e4e34217c4e2f08640e2336c3ce1bdf62ee0faa10cdf98e58cdf2812dddeb151d5de7f031edd416c6adcad35d3dbcbd794dba4f511da6850e3da45e8f9d9b68bb9d83b9c91d7c5c5b0d6c967e7d4b5e5ecd43a26a9d433f1c7d3271501d30f152bd233a349d2251ed2d1e9e6b8d14fa6c8d02d7b18cec37af2ce4485ebcd77f19fcd3da889cd3d4169cb62b559cb2394ddcad83728ca594855c8f59998c8d5fc1fc88bc807c85f4d03
  | 6, 5 => 0xffddd2bbffd56b6bffb3482eff33abfbfed23016fdd156b2fd89cbdcfd46d31cfc8ff7dbfb3c049efacd380ef9fb67f1f9f19d7ff8d25d0cf87b6af0f74b0d6af6f303acf55ba343f4fd7b97f41d6abcf3bcd9f1f26e8c91f2632c26f25617c2f232ca8c
  | 7, 0 => 0xb31ff410aef37990ae507220ac65b250a946a560a91bd830a61ec200a5779500a3ba75e0a3ab76a09e9056909acd69f09ab299e0975d7d2094ce7eb09451ef708ff05a50898c72f085d631f083b5b8507a8ecb807a8ba9d076ca8b5072b8fbc0703f3cf06da9beb06a079db06931115067b72fa062261d505fab79005f4b6be05f3e1be059c0ea3057547160563d5ad0562d82e0538722e04bc783904b784ae04b67adc0469870f039fdf87039d8bc802f4c54a02f1115b02df34f902cb65c602c14a7a02af43b602a5da07029260bc0285c8da0218019b020acf8001c0a2e701aa151a01520e14014b17eb0133703400ddacaa00d8554d00a310ed002483ea
  | 7, 1 => 0x146ac20b146759381455064213db80c413cdcef5137d159a13525e1412e3be4f12dfbd1b12b0971f12a578e81288ee5b124f981e12373fbc12344f221218da5a120d0f3e11b6d55d11b5285c119b4df5118e29a21184775f115b862311538e0b11452137110d86001101aadf107b927a1079e579107118591063e3d8105fae6e0ffd77280fd4a5750fd0eae90fbceb690fb83edd0f9bb3750f5e5ebb0f0c76f70efaac110ef32bf10e657e930e56e7f80ddfca3d0dcbec5d0d95e8dd0d943bdc0d69f8b30d46f84d0d1898a10cd582ae0cb97af80ca660d80ca0f5270c88061b0c56ccd00c51f0e90c1a8ae60be626c50b802fe30b57c2f90b5267ab0b4468b7
  | 7, 2 => 0x1cbc460c1caf01861cadccc41c92a7e71c71e4881c6614f51c58d3871c411fb61c3db6211c2eb61e1c246ddb1c1b4f211bf30c731bc4a2331bbca6341b5f839e1b4450571b21a7d31ad7126d1abab8251aa030a61a7d1fc819f6988819832d15195e111b19574436194f1ff51931313f191cc7be1910df2a190d62d6188fd68d187d02b71874ded0181c0ca31813dd12180d010817c643f8177f261c175808f01724e31417115e6916db87d516940d8a1686e59716658c1a166030cc165ad6cc1615c02c160187df15f7d72015eb2b8c15e7beba157da31b156458fb1557faf4152e3375152a4a5f152450981515822c1513d52b14a27132149189b6148bcc92
  | 7, 3 => 0x288550a6287a1f8428727a442842fcf0283e128927ecf721279ef905279d91ff278b7ca527658a0527240e7a26cf67d32650a4c8261946f3260300c025e8860825c8bcd825b09a1425a9658c259806bc2592bbe8256d331d2564635c2514ff3e24d1ae5b2490f636245e3bae243de989242877e823fd98f423f4142323d3011d23cde1d623aa1506238c1e2822ee679722ebc6ca22cbbd57227764612273fc4021f916af21e0260021aef5ac216f511920ec656720e552502095c482208cfc252086e9f02078c91f205b4efb20239067200418631fee36bd1fd811c61f0aba111e7de7211e6a217b1e1524071dcbd4a91d9db5ae1d2e4f561d2196c81d104330
  | 7, 4 => 0x3245056c3229cf8a32041ec831cb1f3231b8a78d3164e7e83151dea3314ec55930e893b330cdbf4d30cc821c30be633530b1fb2c3099293630833300306f2de530166e862ffdb8462fbed9f72faa9d392f9746aa2f497c342f3b37e52f0ad8322eecde952e8bd2fe2e7a9d432e7a58ba2e51cea52e44bd4a2e30869a2e2d98992e17c79a2e0e63d32dfe70a72dc2b55f2d9ef2452d926b132d8fa4172d5eedfb2d457aa52d4018832d3c4e342d3b36c72d36a8552cd3970b2cac29452caa7c442c89e7172c76e7bc2c5028442c4f9a012c49b8e12c0e6a0c2c0bc31d2b46e2812b03cfe62ae9ebb22ad0f03529d8b8d12931c0292922ed2828ccdb7c28a985ec
  | 7, 5 => 0x3bf942313b8dcaae3ac8ab9f3abf5c353a6dfa2b3a15bdcf3a13611739fd135939c351b3399a680e3988666439799c453927368d39200cb839170b0e390d6cb538e8bcf2388dab27388c8e933886ec2a3857cbab3852705d3823a33e37fbffaf377d3bda374a3a853734ec3337235dc3370cfcf836fb75ed36e9b4de3652973f361da6be35d2ac593593e4463582d5673550415f3548f0c9352a8abe352a8716350338fa34fe19b334fd8f9434f5a8ff34ee810e34a2f98234a2d6b0349f4f663497b879344473dd343e2e1c3435bb983416267d33fed9d1338ca333334bd9f53304734332f3ea7032e4f5e4328d461d32869453327888863269850132607e9c
  | 7, 6 => 0x45d30e8d45d1dfad45cebaee45c7f056459003fa4567e38b45553f88453b51c8450872be44b67073449786b1446036eb4434ab20441b81454405252043dd4b3943c3903843c02be14345d1d143137bd142eea78f429614b6424ae69e4238d4a841dca50e41d1236f41ba6c904192d61341795f66415ec5b041412142413f7441412e2e314128b85840e9057b40bdba3d40b9507d403878c83fd82b493fd7371e3fbe81843fb0c2a33f81091f3f69554e3f61959f3f4384b93f20301d3f0ca2f23ed3e4373e87bd2c3e76e4f93e0d8eb23e0c274e3e0109173d7fd1de3d6bf0513cc63f523cacf7b63ca71c6e3c4500a13c4353a03c1d729a3c1464d73c01a6cb
  | 7, 7 => 0x508fbf73508f3dc450636c5f50163bdf4fe661fa4fdc9dd44fbbe0534fade2334f85a9594f6ec1b74f6d14b64f369fa44f3155844f29e0d14f1a640e4ee0a3f94ea4752f4ea2c82e4e1c97404e0b11554deb8f024de93e584db9d1d54d9065bf4d5727714d3e1ed84d3320ad4cdeec904cd089404cb89b3b4cafc42b4caa79dd4ca8ccdc4c87408b4c350c634c30b8a94bf6ce9c4b52737c4b4b224f4b152cb94b0b215c4af6c6034ad4bf8d4ac391134abd17144a4c4412493db084492c378c491469ce48fb6fdc48e36a4a48d96bda48977e17487a7262486178eb47c3045647bc7a9a4756a2ed4723f694471f10cd470a627b46fd036046ec3db9468335c7
  | 7, 8 => 0x58abd5f65886daca585f81d55821f3d6581dde9757e3f66c57d20ce457b36da457896fd0575a5a2e575a420557589504571ac8f057105f8757070c4f56e0c09f56c64e4356b38935569aa0ae56740f8d56650c99563cbfc75627727b560ede9a55f72ac955e1adfc55d15a3455cf124055be50ef5540c7ae54d37ec054d29c9c54d16d1a54b6764c54afdd6d5476faf15476faa35465cdfe5442c47554414aa35422d80d54101a5e53f4d42853e2c52952f5349d52e70f8f52dad34452b0a2c652b0354c529eb812528d876d528bda6c5282debb526598325263eb315258715f51f84f4f51b1198851a7b9e0517586c7510d252c50f6596350c727dd50bff38b
  | 7, 9 => 0x629bae856287fa8d627e36556248593a61c0221661a30234614187b86135c44a612176f46105ed1760fee28360ea4de660da198d60b4e2816067bf515fee74ea5fe2f2035fd6473d5fc444005fc39fa05f7f376c5f4ccf1d5ef2d4775ef28c9d5eeead255ec9c80b5ea905645e43904c5e1f4b115e087dba5e0501665dfd2e695ddd122b5dd98a345d8215b45d81b6995d448e255d2738d75cbea7345c8581a55c6039bc5c35b7855c1b0dd65c19f3645c10f28a5beec3b25be9bf4c5bd7019d5bc1c96e5b7aa5f55b5a8be05b255c2c5ae63bb05abff3265a5d21cb5a3f1ea55a25d2055a1bef2859fde2ca599903765991b0c8595a8fb55913636a58ff5b21
  | 7, 10 => 0x6d01e5086cd6c8606cc2c48c6cba7e566caf56a56cadcb4a6bfb4b7e6bc734426bbfb3af6ba5a53a6ba0e55a6b7c236d6b78404b6b56f87a6b0f69a26b04d06c6afe209f6aeb39ee6ac05b686a8fa54c6a7398016a40c5b769fc76466974e50a692016786903158268c920746889e0736810f87c67ba188f679e9220679d2e7c67886c836770f194675ce0b86754fd58672a9d2f67019dd066f141da66eefd9966afd555667c5d7c660923086602d4796602c52a65e403f765cb6ba365cabc4065c4751f65a071736501af0364e5d54d64cfb0566401096263ea43a363e0daa363da696663d7187c638280e9632f3cb5631af7e962d1bbfe62ccf2c462c37339
  | 7, 11 => 0x7664c19b764ed88176497d33762e75cc7623b63f75e24ff775b5bd0575b4100475a999bc758df98c757cb12d7567283f74f4dddb74d94f2074bbd4ba74ae44da746f70fc74262cd6741e3007741abbac73f21ba573a2ad4573631c9172f059f372e898f472bce2ca729ec80572562a0c722e46e572226be5721be5d9721a85c37208d99172087b7071ccaac771cafdc6718e101471809d01716dfdb371258e107116ec2971153f2870eaf74670e818fb70b89b5770abd6ca705096566fe18a426fd68da76fb99b076f61bd9c6f34b5376f2616a76ed9ebf36ed12c216eabb4126e63a2136e295eb96debdad26de90e2d6de78ef06ddd217a6d25bd346d1c5fc0
  | 7, 12 => 0x813c9f31813af2308130b352812d36fe809d161e8096d1e38031dae5801d79aa7fefb15a7fd73f5e7f34ac6f7f16c98d7f0d5c5f7e8830077e36f1407e1f40d17e1641fe7deab6337dea9d7e7d7f39fa7d4e079d7d4424c07d2cd0197d0c44407cf9946c7cee6e4c7cd451587caee35a7c98561c7c8e66227c5bf14e7c315e367c049b887bfd909a7bf5e21c7b87862a7b7562417b4e07a07b2246947a9af9cf7a8b82d67a68497c7a53602b7a33cbf279a807f8798b8680796f7775796ca7a07964f55f794141fd793ddecd79166a9a78cfeaa478af36c17897571877d8130577c399c577b090807756b3d077210dc976c75b53768856e2768628ac767c4a65
  | 7, 13 => 0x8b67249b8b4205528afb01f28abe55c88a6c67b38a4cadd08a2be1b889fa684089aeb17089a815928985c13e897943b4896d434e890c398f88d4e9c98896af0c885a80428858d341882df267880e0ae587f7e5ee87bdab34874670d28746381b86cc72ee86c4cffe8698f625868ac88b864f6fe98645f25585eba8d185c8c0fd85b558cd859960f18597b3f0857a9b8084a2a973847a429d84677fe9846045eb842f35f4841b59318418d0d183bdb7d7837e504a836a57f8835d25dd8303c5de82f8a7a782a38e5982a18ab2828bbd5d8285c691824d892a821ad68b81e7bf8a81d4f8b681d34bb581a4018581790f69816145a28159c9f08142ead88141899c
  | 7, 14 => 0x95faf2c595e45b3695e2726695b7921b95567c7d9539aad9940e256a93dbdd1893d1fa3b93cfc4f8933652cc9309bfda93092bba93077eb992b8edad92addc80929de29c928f37499283197e92581d029254013c9200cbe791c827d091a5c6ba91a2186d91a06b6c919a97cf912d4e199126fbd29113a2ba9110daea910f41c690dcc0a490c20f4b90a7af9c9099e29590892e68901d9a778ff2cada8faa386b8f9cdb348f96e6fa8f212ce38f0d1f5a8ee0382b8ed7b53c8ec5d16a8e6aeefe8e65e8808de891008de5b3888db7dae48d581d288d4c72af8d31ab898d2a907c8d0962348cb4192a8c7f0e558c484c108c4392808c41e57f8beeb5d78be421fe
  | 7, 15 => 0x9f28fb8b9f15a4db9ef5ef599ef5815a9ee8402f9e9be0609e90a2069e85bb699e80a5b39e6b03ba9e57715f9e522e459dede79d9de821ad9dbfc3e49dbd96649db3b86e9da25d659d8085719d693aad9d59fc909d1eedb49d1992669ce7d7389c96a6b49c1267809c115c8e9bab27c59b8fb2109b6fb6219b69b2ca9ad556c59ace65f89ab5ef7f9aa176529a74c3bf9a3a2cdd9a1f044199d39a8b998be1649971b2cb993fbe53993a6305991a769d9907b8ee98f6b6c898ede31198df513a98d6290598d1cf5498c5d5839857012c97e462b797be88cd97bb0c7997acbdb1979656a2975d36c2975b89c197457b0a96908a2096673de79667385795fc9fc6
  | 7, 16 => 0xa964a337a9430d46a93de178a8dd8e65a84c7657a8338574a818ec37a7f0cb1fa7df69cca7d3d57ba76b286fa74de5aaa7466edca6d67604a6746854a65c7883a62bfb76a620dd3fa616e4bfa60b2c13a5d2feb3a5b5c75aa59dc4d5a5475634a544fc09a4e9eed6a4cde5cda47dfceea476667ba464d4c9a46327c8a454e127a445b05fa3ea7307a3c6529da3b0aa4da3964116a378b4b9a3120dc9a302407da2ed63c6a2d6218ba2d4b0bba2d128c4a279b444a20951b7a1ff49c0a1bba7cca1af4b50a17419bfa122a532a0b572eaa0a64afda0a49dfca07a6f98a00816c69fe06cda9fd2ddd79fd130d69fa9bde39f9a0f0a9f5aee8e9f473ef19f2cd120
  | 7, 17 => 0xb490222db44640cdb4418de9b4374c41b3a760c3b398956eb374fb76b350a29bb34acaf8b30c7f63b3089873b2e488ceb2df2d80b2bc8906b2b73e45b2b65ccfb2ab3aa7b1d6f7a8b1aaa775b1935d20b16a41a4b0fcf396b0a24d24b05d2e8fb0512fabb032b5edb02ebbaeb01f7f16b01a02feafff8846afdc4ec2afc067caaf5fa4cfaefb7690aef18a41adede56aadc0bf04ad8ac0eaad7a464aad78068bacc838f7ac72f642ac65e7a8ac2a7b54ac1dc4f6ac004ad6abfe9dd5abfd1f61abe451f8abe01b03abdf3a6dab8d39dcab88b128ab53afa1ab4eace8ab4a57d0ab468195ab00c198aafa63baa9cf8fa6a9cc75e1a9c19100a9979555a9873909
  | 7, 18 => 0xbd0f724abcb9d0f1bcaeb2babca82f10bc62989dbc42ac35bc2fee86bbfe3380bbc864ccbbc5da1cbbbb3b4dbb9ae583bb8b5491bb1b54cfbaf2aa44baf17080baf0fd43bae4bf4cbacbf2a2babe8c3aba856c5aba83bf59ba4e8a93ba4cdd92ba389469ba286b0cba28122bb9d94287b9b0e6b0b98de3f4b948e646b9012b50b8f1c043b8dfc7b3b8c36772b89f86c5b89c9b0fb89a4bd5b8326cf4b7abe818b7a1f54db78e6097b777c4cfb7599c14b739b4d9b72bea6ab69bac16b6783b91b643162fb6223002b60e8ab9b60cddb8b5f54fdfb5e76f9bb5baa69bb5afe1ccb5a4d64fb5a40fa5b57b861fb5386053b4f05d68b4ca4e05b4c8a104b4b13997
  | 7, 19 => 0xc5fce653c5f95e5cc5ce7ccec5ce5269c5c6048cc5c05a0ac5bf53d9c5a1e9dcc57678aac55a2346c537b708c5321e52c51ee278c506b13dc490a242c47e3942c46b04dbc439c78cc403ad38c3f6374ac3b5201bc3a682a9c3232baac313fc70c2b11c0dc29cc184c28af4dcc26c7280c25696b2c24e5a2fc22a08b0c21db6f2c1e6d52bc1d715cfc1b8d79ec1a029c6c18604b2c1816788c17a63ddc1322c55c1275bc5c11c134cc10ff2eac1031900c041c7fec03e47a5c03691f8c02e5159bff9f808bfc3e58abfc0ef26bf84bf98bf6b63e0bf3a9d18bed35d5dbebb03bdbdf972cbbdde2517bdc78934bda6d551bd67066dbd5c6637bd343ab3bd26e0ac
  | 7, 20 => 0xd06cba6bd05c9b48d02833bacff30c36cfb91ec9cfa4cb5dcf72b32dcf6d9d2ecf5d67b2cf1008b0cefc612cced100d5ce85770ace28f730ce143b7dcdd59e19cd88a925cd679067cd3d5fe9ccb7379ecc63f5ddcc493475cc3dd6abcc384104cc15e770cbc5e90bcb82671bcb7e32e3cb582380cb56767fcb09da04cae30c34cace491fca82e4d1ca66c02bc9e741a6c9e5c2adc9dbe0cfc9544dabc952a32ec91f10f5c9172d44c90df1b9c861f688c854c46dc84f59bdc820d431c81f2730c7f61b65c7f433a2c7dde41ec77d6521c738b63dc737093cc719b769c712a89fc6e5d93ac66a243dc65ac91bc65511a7c639282cc5ff39a1c5fefeb5c5fd51b4
  | 7, 21 => 0xd7c9d0fdd7b762f6d7afbafdd7a57b10d7a28d68d786c149d76134f7d74fbb92d74b9fccd7498126d739dc77d7244ef1d723b091d701831cd6ecf6dfd6cf9d79d6cee20ad670a0d3d64e0e02d633f60ad624b7ebd621e117d61e9a62d6076318d606e056d5c87293d5858dc8d582a74bd5810646d57f5945d56c63b2d56132d8d4f9c91cd4d7b492d4aec897d46bfa92d42cda16d4279a42d3e17c61d3984e2ad382c126d3628d8ed35c8135d34f0269d34c6c91d303e4a1d2f06e18d2d081b0d2bdc401d2b03036d2606753d24a3b68d1ebd38cd1c1258dd17678aed168923cd14c61b5d11341d5d11194d4d10a9143d1003890d0e8f49cd0d19668d0aad1dc
  | 7, 22 => 0xe01c9ac7dff0c459dfdf8bdfdfd064a8dfc005fcdf9914e2df708d55df5e8ecfdedfcd84deb32517de6f68a2de5a3219de495e59de438a67dde76f7bdda7b50cdda07e1add777b33dd3d3700dd37f969dd1950dedd191330dc8abbcedc77b289dc3ecb7bdc2fbf57dc2439d2dc1e7956dc185a64dc16dd87dc0ef2b0dbef145fdbdf2e83dbc2816ddba99926db8b9fa6db8828b0db640746db57c61adb43e105db38df51db321b75db17a115db126aabdafe5c63dac79d07da9b2f8cda925f1dda7d8061da706628d9bea2ced9baf25ad9a9d67ad9a07129d936c051d8ab8c6dd846ad19d83d9c09d833a1aad818a4a0d8083958d800ca4ad7ff1d49d7d96f2f
  | 7, 23 => 0xe9d6bf0ce98c43d9e96eb876e9615dc4e95de944e8d49d57e8bdf12de8a753b5e875cb50e857d366e8439837e80fd2d8e80e25d7e7f17932e7e1bd1ee776ca17e73c13c8e716cb7ce6e25abfe6d02b6de668c321e5eb0704e5e8cc9de5df0074e574d706e56d3d5be55f3bdfe54a75b3e53cb0e6e53c10bfe4b6ccabe4ae3a4ae43165f4e42b15fce41c4841e3d9d697e3d1af63e3784443e353018ae30f56ece2f55891e2e25028e2d72b5fe2b526d2e293de15e29286f1e24d3f82e22c6feae2269ec9e2134819e193a092e18e4544e10d5344e10ba643e0f8803fe0f3ec37e0efbecce0cf0ae9e0c069efe0a2eb0ae0860f6ce05786c3e02ea024e0277a65
  | 7, 24 => 0xf4b52652f494a606f473714bf3f11e62f3e928d1f3e0c51df3c3f0e4f3874cd1f35ad1cdf2d5091bf25056e8f23d4da3f1f919cef1a6a93cf1a4fc3bf180fe26f0f52b22f0efa983f0eb88a8f0ca90eaf0806e1df0771b39f06e3af4f02e46a4f0231878effe0a6fefd9d97defc495ccefc2e8cbefa81d70ef660c43ef340346ef20aaeeeefdf988eec41471eeaa9cb3ee9f484bee6744aaee5c41c7ee587d50ee543b65ee4424d3ee0cd4b3eda63b9ded755617ed5c2079ed10be9eecd6a87fec95637bec953893ec84cd3dec5726c9ec48cf8fec3446d8ec007132eba62559eba38b26eb8d1f50eb7cfa05eb5b6847eac73b67eab87239eaa59ab9ea5ac554
  | 7, 25 => 0xfc16a82bfc09642efbec77adfbdf9ec4fba17b77fb8547f4fb762a92fb6a3b2bfb48ea22fb3c0fc5fb3400ebfb28ffe2fb28c0b0faf72a31faecee6ffaebec65faab7d3ffaa06856fa77f12afa76bac0fa73d564fa3c768df9c86aa7f9bce6f2f9b23920f9b12052f946cffaf9400ab5f93ef3d4f93ddf5df92eead1f915f022f906bdb1f905cab7f900f0f7f882ce78f85763bff83e27e8f811a413f7cea0c2f7c7322ff7c4f1aef7b43823f7aedcd5f77d9447f766e720f75ce064f737c9bdf7361cbcf6be1b59f6a6a6fdf68ac326f6819ca5f65e3a23f64e45d9f61f19a7f5f49226f5d3bbf2f554cd1ff54c801ef523895df522f740f4e3d6c4f4d15fe2
  | 7, 26 => 0xffdf9f6affc39132ffa51c9effa0ef7eff6babe3ff68985bff5e4a71ff49b02fff3d0c90ff3a2508ff2f7691ff083842feff169ffed0e117fed01455feb05e48fe9888c1fe41f3a9fe0a99f5fdcda4fefd3b8b21fd1e2335fcef2995fcead502fce5e926fce43c25fcd4e632
  | 8, 0 => 0xf3ad1d20f0eb80d0e0815b50d82bce40ce9471e0c96cc030c773f860c5937bf0c578abe0c0d30c80bfe0a830bb540450b15f2c70adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c156509362f25090539cd089092cb088e2d48084ce4640833f081082f42f207db97c807d6e69c07b290a5078e7200074f5184072b442106f85203069910f8068a0226068504fc0632ec6406313f6305dedabf053879fc04f8aa7204d9263804c0635404a55b44048b09aa0455b2390449746d030b9f2e02b2e7c002b1b26b029f3d03024505f002364b0c0207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x2386ef39237cdf7523771c9923511c7e2337f35b230d28dd22e9472922e70d3a22e5603922cbe4a522a83ace224ab55921bca959216a7a5e209f677720413c611f6c42e51f598dcd1f233dd11f1de2f31e1f0c7f1dedaf2f1de9b2d51cb620801c726da01c4f9d401bfa5e071b7a5e6c1b5837d81b458e0c1b23c1681afe2ed51aea0a4d1ab270b81ab26ac11ab0bdc01a3c9bce194af0fa18f6971718d249fc18668b0217d0b1b81795e897165c07191527ed7e1526407d143b447a13f1825713e213d413e066d313a0aeff1398ef5013741cbf13172ba7127e0843121250461203cd3d11f56dd811aa665d1133706110fb98ac0fd78a7a0f8b0a810f3fa590
  | 8, 2 => 0x38066d96378e462f37839df3375cae673674907336650291362d840b35a63ddb357b370535758c3a353ad8eb351f28e73517af4534f24128340a2dc333fa8a6f327bf053321af59831cd2cc231579351313616a930290db42efd20052efb36e42ee480802e5e87332e1d54c32df04a142dc2dfc42d964cd22d85324f2ca599e42c75d4d22c15bd4a2b7606152b6edaf12b44983c2adb030f2a7f57d22a709c152a4383fa2a2e847a2a03bd0c29c1469029ad3a94298a64c9294fefd22946da27292cd5a028f77bf627fbd72727b71d742770017727335ae826e82b012629e4ba25c7729b254a64ef24ebbc02247c3e7f2406283b23d66c0123c8f7f123ba19b0
  | 8, 3 => 0x4b1a6c944afeb5044ae9bb87498803884982a83a48f21333487a726248729a8747b97a1f47aa8650473ca4804732c7a14719203d4674aa7a460f732745c4a49d455186bb44bce07c4424224d43cfec7243ce3f7143007ac4429c681a4273a13c4223348341a7931141a5e6104127055140fbaa51404f1c0b404bf199403c12c6403b100f4004bb263ff68f7c3f96d4a93f22939f3ef803273e95daab3e26646d3dd234a33d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c5548163c1a0eb13bef7fd43b833cf43b7a38d33b6203c23b26574a3ac240543a93fdb63a909cad3a5d6d8d3a4ff25939def1f939b58883391d2efe
  | 8, 4 => 0x60e283725ffebdc45faa0f485f0070025efb95e65ec4e5225e6fdd7c5dfdfb1f5df503545df356535d9313835d2251fb5cd9d4965c99a7b05c4564965bc117205b94ae005b9300ff5b642e405ab1743c5aa50f235a9e160e5975dd8458d9d4175843cc14583fe4dd57f54dac57b36da4574bad0e5709eed657071c3856f6dacc563eb4525628883b561f193b55b0691a55802c5955432b3054b439e854acda40547a381d53f2a6e153af9a6d52d9dbb35288adbf5259d3f6520cb6185169f3c25146eedb4fb656414f47666b4f3dc68f4f23b3f54ece85e74ddd2f934d654bd94d625a1e4d60ad1d4d1f0d0a4c3413564c197ce34beff0934b8bd0864b1f1531
  | 8, 5 => 0x72d33a117265fc27724be98d722f1a6071df654071d9b716709f29e06ffb47d66ff842d26fefbffa6fe334a96fdeeb236f7703606f18262b6efb5b9c6ecdba586def1a866d9071996d097f346ce1db266caaddd26c3fb0cc6c2af9786c21c35c6bdfc9916bd100ab6ad2bbe86a9e97986a9ca6ba6a64da18696c7d4d689a8b93687be4eb686b79bd67c38335672269526718f764670c27f9668492776673a3f3661c891c65b7cff065a9e554659bd6d4658d4dec657e3cb165141a55650d018564fe0ced64ea79b164551b28640b0b2163e0daa363ce40ab632cf89862e4a82462e15165629d57ab61f6fab761ef8f4561cbcfb8619d587e6123ef47611f4c95
  | 8, 6 => 0x848e7339847d64f584515c628418d0d183a7510f8338b34d8326c83f82d244e082bdd06b8245fc6c8162dfe381609163813494a080f8674380f2af9380bf2f29805cdfa18059a252800163fe7fd0a08c7fb76cb07f4e6f717f3218677f19460a7eb1fcf27e22d36f7e1902957ddf8e827d8efbe07d7af2fe7cd1c3137c5cd0ed7c5b23ec7c35fc257c29ac4f7bf5a68f7b4906297b34b1e67b0410d47a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a478e8b0d578bbf1df789c2ad678684b4e775fe21d7703944876f5200b76ce8273769239d875a3384475835276757c98e975799391744b2fc67433b9e774202eff73f2d574738e4b2472de8bd9
  | 8, 7 => 0x98a02c33988a940b976cea5a975a855b971b0b0c960e6f8095f6170295dafd7595a5e4029575775e9462b9ff9422854893ed392e93bc194992e0a5cc92b76c1d9223913491ea82639193bfe8916cbbed9117501e90bff9e990bdf752904481bd8fe15a178fd5b8278f7b7f1a8f532f108f07ff298e8a72468dbb17a38d9263128d8d8c8c8d7050208d6196138cac0e998ca08ee28c7642ed8c564a1f8b1feaf78af104c38aebb8cd8abc432d896c6154891d8b738916220788f3d1a288e0c85d88d9bf08887d9a7e87eccaff87d44ae6878f7c00878bfb77873ff224873e4523860986fd85f541f485f394f385a5fba685618e778533b15685096e7584cb225e
  | 8, 8 => 0xab18fe74aa8f5ebaaa0ea173a9dcb0daa9873909a8b166afa87d0737a873edcca85be6eea854886da8249728a7b6a8d1a7b45779a7a52599a787170ba7451c10a7325707a7149313a6c36e48a641cd3da61d6b52a5e1048ba595d4a4a4df4548a4c972f6a493f4f9a46ebd41a46d1040a4396397a437b696a4219285a381d7eaa34944c9a2bcd0bba1f93924a1c2e01da1798e48a08c4c90a08a9f8f9ff062a59fe86e8d9fb759849f9d36f59f7083209f665d639f1e214a9ed6f20d9ea809f79e6b37349d9b0b2d9d99e6009d74f3089d1eedb49c975c789c2db8489c0081ff9be8037b9a6fb1559a2e810c99e605dd99b0d3c299601a5b995f26dd98e75f9c
  | 8, 9 => 0xc18d666cc162c2b1c11ea7c2bffa6377bf932072bee9bc69beaa9bedbe46a967be447e4cbe3cff8dbde04f65bda79e73bda2c2a9bcfc50b1bca76cc7bc493651bbec2fc5bbe65413bbd8456ebb73ec4ebb3c7291bb314856bac7e909ba926bc4ba5dd02cba193071ba0fad65b9dbbcf5b917cd8fb91526ddb8d96746b883a0bab873dd03b5f3d32ab5ae34cbb428e0a8b3a73663b359fd8cb3098fafb2c58594b2c3d893b2b08fa7b270e6dfb1c7f7b8b1835a13b1209a82b07cfb78afe6373aafb0dd90af18598aaec60e88ae42d19aade478c5ade1302bada8e087ace34454acd12ef0ac905a35ac36fad4ac0707d9ac03c689abd1ae2fab8343f3ab80dad7
  | 8, 10 => 0xd8a178c2d85ec19bd7a55292d72c1efbd7202886d702bf77d6069045d5e16ecbd5a17579d5785759d56e1b5dd544fd3ed4029aa7d3770f2dd3261dd9d2cc32a8d220727dd12c9509d0a04b2cd0198869cfe18f39cfa4eee7cf2bfc21cf1e1ca8cee4c0d7ceac2f17ce88a557cdfdc547cdd866edcd94c6eecd8669b3cd75390ecd087d4bccf611f9ccaea0ebcc48fdc4cc1e29fccb4cccc0cb0bf4d2caea6e3dcaada87dc9eba3e0c997652ac88e04d1c85c2247c7b2b977c74fc98cc6961c3bc665ab70c5d12534c5abd254c57678aac4fea445c4724e40c401c7bcc3c94e1ec3b48228c3b2d527c35c2706c31a71ffc28895cfc1c961a3c1c2c016c1a17268
  | 8, 11 => 0xf2355aabf16dda4df110d2ecf1009c85f0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff09d6ea6f0787967f02010b5efced22eefa70086ef20aaeeed4cb68ced407379ed235708ec49cb77ec02065ceb693e5beb3a2a73eb387d72ea804462e9ece1f0e9c11186e9b49d18e98d012ee955a311e9310227e92f5526e90c618ae857eb01e7b46f4be7919837e6c9add1e6b6c017e646e807e642a797e5df0074e5b9d19ce4f1973be4c3df4fe48cb912e39c45fae2b31bb3e2699555e1daa23be1b418c1e11b01c6e10884fde079795be052c65fe02ff8c6dfdc66f4dd4e61d9dcae7700dc400327db22e5a3da67937eda4257a3da40aaa2da3e4308d9ce1a0c
  | 8, 12 => 0xffa59132ff59cf87ff4ee851ff42f187ff1600c5fe02d276fdf36a02fdcbb131fdae81a5fd7c02acfcd07d12fc1715cdfb7f6cb6fb12882dfb10db2cfa8ae9a3fa551912fa15893bf9e8ea12f98187cef9305a69f921b10ff889789af83aaf27f8213c27f7e6f7f4f7965a78f6ba45b7f6b1a46cf65a6128f54c801ef50052a3f4ea3e47f4d53b27f4a87c20f45aea18f425906ef412b20ef3481209f2d2750bf2cdd8a2f2becd6af23707ac
  | 9, 0 => 0xfbb07c3ff98822dedac79d07d292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x8a1a862180c65cc404c4401000b08a1a86020000000340403188e98082a0080000000d0100
  | 6, 0 => 0x3a8809a8602000005445080c00002286a10180114068d4301000000000000400000d4250804008a1a80a98080000000d0100001280a228602000000a310804006a0148a180800d401914301000006a228406000000000000000000006808000000450d4201002280c1a8602000000000000800000006808000000000d010000000001a0200000011435080c006a0328a1808011463115301000a80a2286020035114150c04000000086080001d44350c301001a82a1286020035019450c040086a286a180800000010c100
  | 6, 1 => 0x200000000000080000000000010001445054301000006218a402000011425080c006a3106a98080000000d010000000001a0200000011435080c006a0148a18080000610c120300000000000040035014450c0400ca12882980800d41509430100228c622a60200018d4250c0400003086090180114060d4301003a88092860200470d5350c0400002284a1018000000000000001a80322860200000583508040000000000010000061081203001a80ca2860200474d4450c04002a2280a1808000000000002
  | 6, 2 => 0x218ca21a6020035054250c04006a0244a18080000610c1203000002c1a84020035095450c04000000000001000d445054301001a80ca2860200450d4104c0400ea2022a18080000300c42010000000000000000005445080c004a1a80a1808000000000002000006a128402000011435080c006a0288a180800d4460d5301001a842a286020000000000000000000068080001141509430100000c21824060000000340400008a2026a180801146311530100000c21824060035006450c040000000680800000000000000
  | 6, 3 => 0x400000023108040000000000010011d30105301001a82a12860200000004304000000000680800000025114203003a880928602004501a350c0400001286210080000404c4201002282a128602000000000000800002286a101800000000000200000000000000000000340400000000068080000d5450d4301000008a1a840200000003404000000000000010000000000002000000000000400350c0450c04000000068080000d445014301000008a1a840600000d445080c00ea2024a18080114018d4301
  | 6, 4 => 0x2282a1286020000016310804006a2028a18080000000d0100000002a2284060015194404c0400003084090180000000d0100003286a20a602000011435080c006a0148a180800d445105301000008a128406000000034040000000b009100801d4404d4301002286a004602000000000000000002286a10180094068d430100228071a860200000d445080c008a0346a18080000000d0100001a88a12860200404d4450c04006a0348a180801d4404543010000086988402000000a310804006a0148a180800d405114301
  | 6, 5 => 0x1a82a128602000000000000000ea2026a1808000000000000002280d1a86020025014450c04006a1808a180800d445115301000006a2284060075101250c040086328869808000000000002001a88a20a6020045058350c04000000068080001141509430100000001a02000000000000008000000068080001d440454301000002a2284060000000340400006a0a88a180800dd450d4301000000000000400264d4450c0400863288698080000350942010000000000004004501a350c04000000000001001d436508301
  | 6, 6 => 0x4000000034040000c62288a9808000035114203003a8809286020015014450c04006a2284a180800d4405143010000000000004004501a350c04006a0348a1808019d35114301001aa6a128602000009435080400ea2022a1808000035114203003a8809a860200000c4350804006a0a88a180800d430094301000346a1286020000058048804006a0328a1808000000000002002280c1a8602000018430480c006a1808a18080000310d520100028ca20a6020045054250c04006a12a4a1808000000000002
  | 6, 7 => 0x3a8809286020000000000004008a1a801180800d40651430100000c21824060035101250c04006a2306a98080000000d010000000001a0200000000e310804006a2284a180800d44051430100228621a8602000009445080c00000000000200000000d0100000006a2284060000114350804006a0148a18080114068d4301001a88c1aa6020000000340400000000000001000000000000200000001a0200000000034040000000006808000000000d0100001a88a18060200450d4008c040000000680800009445054301
  | 6, 8 => 0x3a8809a860200250d8254c04006a22805180800d41511430100000c2182406000005445080c00002286a100800d445002301001280a228602000000000000000003086090180000000d010000000001a020000450d4154c04000002862100800540511430100000000000000000000000008006a2284a18080000000d0100001a88a128602000009445080c000030860901801d440454301001a8602286020031514350c04000c9a88a180800d415114301001a8011286020000000000008006a0148a180800d401914301
  | 6, 9 => 0x1a82ca2860200630c0414c04008a0b26a180800c8650c930100000001a02000000000340400000000000001001cc404c4301002286a00460200150d4450c04000000000000000000000000000000001a02000000000000000008e1aa6a18080114060d4301001280a2286020035114250c04006a2028a1808000045054203001a80d2286020075101150c04008632886980800000000000000000000000000035014450c04000000000001000d41651430100000000000000035054250c0400000a88a10180000048c4201
  | 6, 10 => 0x3a8809a86020037095250c04000022862100800000000000200000001a020000450d4424c04000000000000000d4460d5301001280c1a860200720d5350c040000000000010001445094301000008a1a8406000011425080c008a3188a98080114060d43010000000000000000018430480c002a0288a18080000450d420300000000000040040519310c04000000000001000d402914301
  | 7, 0 => 0xa02c402000010135080400000000000100000151142010000000000004000018c454804000000000000800004500a20100000031a840200000000000040000328071008000000000003000006a228406000018142080400000000000080000450d4201000008a004402000000a414804000000060881800001500a2010000000000006000010942080400000282a1008000000000005000006a228402000000000000000000008a081800000640e2010000000000002000011400880400002084a1008000003806201
  | 7, 1 => 0x1a020000000000000000000000000018000000000003000002ca28402000010d4308040000032071008000043412201000006c0aa40200000d4214804000003480900800001509420100000808a84020000000000008000002c8a100800004040a201000006a9a8402000018143080400000000000280000410022010000000108202000019440480400003088a900800001640e201000000000000000000000000000000228051008000042412201000000b014402000000000001400000246a100800000000e101
  | 7, 2 => 0x2c20600001854208040000000000008000006914201000008c828402000000000000800003280910080000464c0201000002a01c40200000000000140000000000000000000012103000000000000a0000000000008000002c4a10080000404162010000000000004000019105880400000242a100800006110d201000000a228402000000025040c000000000001000000005410300000001a820600000060288040000208051008000062115201000000000000a0000014028804000000c0a1008000000000000
  | 7, 3 => 0xa000000000000400001b00110080000460d52010000000000004000011445480400000000b080800000580e2010000000000000000000000000000000000000000000000d4103000000000000a000000003840c0000000000008000000012103000000702c402000011425080400002028a10080000360152010000000000004000005415480400002302a90080000150c0201000002a004402000000e05080400000240b10080000251052010000080a0a402000000005840c0000000620808000000000000
  | 7, 4 => 0x2a22840200000164148040000000050808000000905201000004a9a8402000000000000c0000000000018000060115201000006a0a84020000085210804000000000001000001511420100000002282060000012028804000002403100800000000e1030000000000004000000640480400001804a1008000035041201000000000000a000000000000800000344a1008000000012103000000b004402000000000001400000a80510080000454942010000080a2a40200001884548040000000608818000015105201
  | 7, 5 => 0xc20600000d5350804000022a01100800000011410300000000000000000114058804000031a0b10080000351142010000000000004000000000000000000006a0818000003812201000000520a4020000059450804000001c80900800000690120100000031a84020000101150804000001c031008000004815201000000310a402000011405880400000000000280000038142010000000000004000000000001400000048a100800000000000200000ca0144020000194018804000002c051008000000000000
  | 7, 6 => 0x228206000000000001400002288a900800000000610300000c482c40200000000000000000000070818000062115201000008c9804020000104058804000000000000000003000a20100000601a84020000000000004000000000001000004540a201000000000000a000018430480c000001c429008000035114201000000000000000000d445080400001b00a90080000404162010000000000006000000000000000001a80a100800000685420100000c2182406000000a45080400000b28a1008000026015201
  | 7, 7 => 0x8a2124020000118054804000012a0310080000000d4103000000000000200000d445080400000006a0818000000000005000008c1aa4020000000000004000030a0b10080000000000010000003082402000018142080400000000000100000300c420100000c41aa402000000e050804000018a62100800006250c201000000000000400000d535080400000000000000000000d41010000000182206000000e04880400000b24a100800004649420100000c482c402000000000000000000000000100000000d0100
  | 7, 8 => 0xc00aa402000000000000000000004a081800000000000100000c09084020000000000000000000000002800000000000000000070a8402000000000000800000000000180000068d4201000004c0aa402000000000001400000a84a1008000040454201000000000c20600000c531080400001a88a1008000006514201000008a21a40200000d4450804000001c2090080000610952010000000182206000005405880400003288090080000000000030000086a1840200000d4048804000000000000000000000e103
  | 7, 9 => 0x1c20600000000000040000000000010000060085201000000b20a402000000e018804000000c60100800004049420100000000242060000019038804000000000001800000480a201000000c81c40200000d4250804000030a8410080000644162010000000000006000018443480400000240a100800006500a20100000001282060000000000014000000000001800004505420100000000000020000000000004000000c0a100800003511420100000000000020000000000008000032886900800002540e201
  | 7, 10 => 0x6354804000031880900800006210d2010000000000000000000020440c00001a805100800000000000000000001a0200000000000000c0000000000028000060416201000000002420200000d405080400000000000000000000c11030000000000000000005400880400000000000080000038142010000062980402000001421480400000000000280000150c0201000000ca284020000016450804000003009100800000000000200000ca024402000000000000000000a88a9008000000000003
  | 7, 11 => 0xd5038804000000000001800000000000200000808244020000118254804000000000000800000010810100000000000040000000000004000000c09100800006241620100000ca81c40200000c025080400003086a90080000615012010000001128402000000000001400000344a10080000464c02010000005228402000000645080400000a8051008000035114201000006c004402000000045040c00001800b1008000000000002000006001c40200000003404000000000000008000005915201
  | 7, 12 => 0x180202000000004840c00000282a10080000634162010000000000006000009805480400000000000280000354d4201000000000000a0000012350804000031a0b1008000035114201000008a22a402000000e04880400000006a0818000004885201000000001c206000000000000c000000000001000000391420100000c0a084020000185430804000000000000800000009410300000808144020000015450804000030284100800003509420100000809a840200000d44508040000000030818000030055201
  | 7, 13 => 0x4000000000000000002302a90080000000000000000003014402000000000000800000000000000000000000030000003028402000000020440c0000180051008000002802201000000ca2840200001850588040000000000028000035002201000000000000a000000000000c00000000000280000065142010000000000000000000000000800000b20710080000000000010000000000000000009505080400000000000000000038d42010000000000006000019440480400001884a10080000404c4201
  | 7, 14 => 0x8080c402000000020440c000000000001000000000000000000090a8402000000015040c000001c051008000035114201000008c12a4020000000000008000000005080800000381420100000090824020000185058804000000060881800003511420100000ca024402000018d404804000000005081800003100220100000ca01c402000000000000c000000c8a10080000450d4201000006a014402000000000000000001a882900800000000000300000c6202402000019105880400000004a0818000003914201
  | 7, 15 => 0xa00000d441080400000346a1008000001812201000000012820600000000000140000000000010000030094201000000000c20600000c52508040000202629008000035114201000000a1aa402000000000000c00000344a1008000006901201000002a1284020000101150804000001c8a1008000036002201000000000000a000005405880400002026a100800006050c20100000c01aa402000000000000000002288a900800002541220100000ca21a40200000c40288040000000070818000001894201
  | 7, 16 => 0x2320a1008000040494201000000000000a000000035040c000000c01100800006500a20100000c421a4020000194008804000000000000800000000000500000ca014402000001404880400000008a0818000000000000000000000000a0000095250804000002c4a10080000404162010000000000000000000e2508040000202071008000000000005000000301c402000001445080400001322a100800004600a20100000ca01c402000000004840c0000302421008000036508201
  | 7, 17 => 0xa82060000000000014000000000002800000180a20100000c082c402000000000000000002286a100800000000e101000000320a402000000000000800001282a9008000040455201000006c0aa4020000188354804000018a011008000000000000000004c02a40200000d825480400003086090180000150c0201000006a9a840200000540088040000000030808000063416201000006a2284020000000000008000001c09100800006010d2010000009180402000000003840c0000000620808000000000000
  | 7, 18 => 0x7014402000018435480400001a80b1008000000000005000000720a402000000000000400000000000100000150552010000080a28402000000000000400001a84a10080000000000010000001128402000000015040c0000000000028000000000003000000002c2060000006450804000000000000000003000a2010000062814402000000015040c00001800b10080000048d5201000000b0044020000054028804000001c0110080000150d4201000000322840200001810588040000000000010000000000001
  | 7, 19 => 0xa0000000000000000002c621008000006454201000000a22840200000d445080400002306a900800000391420100000c082c4020000109420804000010a8a100800000000000000000c282c402000000000000000001a882900800004040a201000000000000400001842548040000000000008000021505201000002c1a8402000000e45080400003220b1008000000855201000000a014402000000000000800000000b0818000000000003000008080c4020000194018804000002c051008000046095201
  | 7, 20 => 0x5004402000000000000c00000328a10080000604842010000000000004000000000001400000346a10080000450d4201000000720840200000c042480400000284a1008000000000000000008220a40200000c03508040000000000000000000000005000006a228402000000000000800001a88a9008000035114201000006c02a402000000015040c00000004a0808000000000001000008081c402000000000000000000000000100000000941010000000228206000000a1548040000000000008000006854201
  | 7, 21 => 0x600a84020000000000004000018a2a10080000065142010000020a284020000054414804000000000001800000000000200000ca01c4020000000000014000030282100800006500e2010000000128202000001403880400002300a9008000040494201000000000000a000011435080400003106a900800006250c201000000000000600000c0434804000002405100800000481420100000c482c40200001894048040000192641008000000000001000000002420200001190388040000000000010000000000002
  | 7, 22 => 0xd202402000000645080400000a84a10080000404542010000000000004000001402880400002326210080000000000010000009128402000010104880400001800b100800000510520100000c0a1840200000c505880400000000000100000150162010000000128206000000e1508040000000000028000046454201000000000000a0000000000000000012a8a100800006041620100000001a0200000010d43080400002286a1018000045054201000000302c40200000000000000000000000018000000000002
  | 7, 23 => 0x901c40200000c0028804000000c60100800004600e201000000c1a8402000000025040c000002c4a1008000040416201000000c81c40200000000000140000000000000000001915201000006a228402000011405080400000006a0818000015055201000000000000a000005804880400000004088180000000c91010000000024206000000e05880400000008a08180000450142010000000228206000000035040c00000044a1008000000000000000004c0aa40200001940388040000000000000000000000000
  | 7, 24 => 0x6001c402000000015040c00000248290080000000000050000000228206000000002840c000001c8a900800003609520100000c620240200000000000000000028821008000000000000000000000000a000018430480c0000000000000000000000005000002a004402000000000000800001a84a100800000000000000000c282c4020000012008804000002c2a9008000046414201000000722840200000c045080400000006a0818000000081103000006a228402000000e414804000012a4a100800004040a201
  | 7, 25 => 0x6a1284020000101350804000032803100800000580a201000000d1a8402000018505880400000000000180000000d0100000000000000400000000000140000000000018000000000003000008c12a4020000000000000000000000001000000640e2010000005004402000001945080400000006a0818000000000000000000b00440200000540288040000000408818000000000000000000000000a000000000000c00000b0051008000000016101000002a1a840200000120288040000328809008000035514201
  | 7, 26 => 0xc682c402000010d250804000020286900800000000000500000001a820600000c003880400000000000280000000000010000000024206000005805480400000000000180000610952010000000000004000010942080400000a80a100800006050420100000c2a1840200000000000000000032071008000040412201000000c81c402000019403880400000000000000000351142010000084928402000010142480400000000000000000450d4201000000000000a000000002840c00000008608000000314c4201
  | 7, 27 => 0xa22840200000000000040000000000008000000006101000000000000200000190388040000028829008000000000000000000000000200000000000040000000000018000000000005000008480440200000c035080400001a8011008000006901201000002a12840200001011508040000000000008000035114201000006c02a4020000000000000000030286100800000501620100000001a020000000000000140000000000028000063115201000000001c202000000000000000000342a1008000000000000
  | 7, 28 => 0x6a228406000018505880400001800b1008000000094103000006210a402000000000001400000042a10080000000000010000000000006000011435080400003086a9008000000016103000006a228402000018031480400000288a9008000015012201000008c8284020000188354804000000000000000006250c20100000001a8206000000a424804000021a01100800000005410300000001a820200000d402880400000346a1008000062416201000000b128402000010105880400000148a1008000000000000
  | 7, 29 => 0x8082a402000000045040c0000000000010000036508201000004c0aa4020000012414804000000000000000000580220100000050a8402000000000001400000002a0818000015016201000008a1284020000101450804000001c2a10080000460552010000000000000000000000000800003220b1008000016015201000000902c4020000000340400000032886900800004040a2010000003128402000010101880400000000b08080000310d420100000c2a10402000000005840c0000014869008000006914201
  | 7, 30 => 0x1230080400000048a10080000000000000000000000002000000015040c000022a0910080000000000020000003180402000000a008804000000c01100800006210d20100000ca004402000000045040c000000000002800000000000200000000000000000019038804000000000001000000391420100000001022060000194018804000002c051008000000000001000004a928402000000e250804000020207100800000000000200000c222a40200000d44508040000000000000000005494201
  | 7, 31 => 0x2a21240200000000000080000180429008000003802201000000000000200000d445080400000a86a100800003601520100000052284020000194028804000000000001000006041620100000000142060000114414804000000000002800000000610300000c620240200000d4450804000000062080800000000000100000000000000000000028404000000c05100800000000000500000031a840200000d81548040000000050818000036095201000008c02a40200000580388040000000000010000065101201
  | 7, 32 => 0xc4a18402000019105880400003108a90080000000d01000000000000000000000003840c000002c8490080000000d0100000002a21a4020000189058804000001c0510080000610d5201000006a02c402000000000000800001b00310080000000000000000000128206000001502880400001a88a1018000000000001000000000000a0000000000000000000000000000000000000200000ca20a402000000e250804000020207100800006110d20100000601a840200000c5350804000000000002800003000e201
  | 7, 33 => 0x2a0aa402000000000000c00003088690080000634162010000000000006000018430480c00003188290080000000000050000086a18402000000000000c000001c0110080000038c4201000006a0aa4020000016434804000000000001000001501420100000c0a08402000018543080400000000000280000610c120300000001822060000000000008000000000000000000000000300000caa02402000000000000c00003084a900800004051420100000c41aa40200000d425080400002026a1008000000000002
  | 7, 34 => 0xc81c4020000054028804000010a421008000000054103000006499040200000000000000000000000028000061416201000004a98040200000003504040000000000000000000094103000000000000a00000000000140000202071008000035002201000004c0aa40200000c015080400001328a100800000000000500000ca192402000000000001400000004a080800000380a201000000000000400000142508040000208829008000000000005000008c02a402000000025040c000002c2a1008000000000001
  | 7, 35 => 0x1645080400003188090080000060122010000000000002000000e00880400000004088180000150152010000000000002000000000000000002284a1018000002816201000000302c402000000004840c000001c0310080000000541030000000000006000000005840c0000000860808000000114103000002a02440200001940288040000000620808000015114201000006ca28402000000000000800000000000000000000000030000000000004000000630080400001a80510080000018c5201
  | 7, 36 => 0xa00000d942080400002304a90080000000000010000000024202000000e058804000000000002800000185520100000000142060000000000014000000c051008000000000001000000a82c4020000114414804000000000001000000500a2010000000000000000000000000c00000244a1008000040412201000006a02840200000000000000000180071008000040494201000000000000a000000000000c000018a0710080000000d410100000ca21a40200000062508040000202031008000003854201
  | 7, 37 => 0x20000181410804000030a86100800003011420100000030044020000188434804000032801100800000001210300000000000000000114454804000000068080000000000000200000c222a402000001835080400001a84a10080000050c420100000809a8402000000000000000003120b100800002549420100000071284020000101038804000010a4a1008000040485201000000000000600000c035480400000000000080000464c020100000c2a18402000000000000400000008a0818000041105201
  | 7, 38 => 0x4280440200000d445080400000a86a10080000000000030000009014402000000000000400003020b10080000000000000000080814402000000000000c000001c0b10080000048d4201000000301440200000000000140000000000008000000000000000000000000a0000000000000000000000001000003511420300000c682c40200000d815480400001b04a900800000000000200000c0a1040200000c0048804000030a0b100800000480220100000070aa40200000d445080c0000000000008000003854201
  | 7, 39 => 0x7014402000018435480400000006a08180000164d4201000000510a402000000000001400002320a1008000035016201000000002c202000000000000000002322a10080000000000000000000000000000008521080400000004a0818000000000000000002c02a402000000000000400000000000100000000000010000000102206000000000001400001a88a101800000000000000000ca202402000000025040c00001a8011008000041105201000000000000000000000000140000000090818000003802201
  | 7, 40 => 0x400000000000040000328091008000000081103000006001440200000980548040000000000010000000000002000006282840200000003404000000000000010000042508201000002a0284020000191058804000012a4a100800004049520100000c212a402000000035040c000030886900800000640e201000002a128402000010115080400002302a900800006441620100000000a820600000d4028804000000c0a10080000000000030000062988402000001231080400000824a1008000040441201
  | 7, 41 => 0xd128402000005445080c000000003081800000640e201000004a804402000000000000800000328a1008000036508201000006c00440200000000000080000000620808000000854201000008a22a402000001425080400000000508180000000000030000000000004000000005840c000001c0b1008000030114201000002a0aa402000000004840400000280b10080000000941030000007028402000000000000000003188a900800006510d201000000312840200001010188040000000000028000046454201
  | 7, 42 => 0x2000000000001400000008a08180000048c0201000000918a4020000194404804000000000000000002540a2010000000102206000005404880400000a88a100800000000000000000000000000000054404804000000c01100800006210d20100000ca004402000000a1508040000000000000000036454201000000000000000000d44248040000014209008000004806201000004a928402000000e2508040000202071008000005055201000006012840200000c93208040000000680800000000000002
  | 7, 43 => 0x200000d5350804000000005081800004605520100000428a84020000194434804000031a0b1008000016015201000000902c40200000d445080400000000000280000000000030000007024402000000000000800002020b100800000180a201000000000000a0000000000000000018007100800000000610300000001a02000000000000004000030a841008000001816201000000d22840200000d8154804000021a6a1008000000114103000006a92840200001013548040000000000010000036095201
  | 7, 44 => 0x6020a402000000e058804000000000000000000588520100000c222a40200000000000040000000000028000000000002000000000000600000000000080000000000018000000000001000000000000400000000000040000000000028000000000002000000000000a000000000001400000002a0818000000000000000006a228402000001402880400000244a1008000003802201000006a0a8402000000030440c000000000002800002601520100000c082c402000011425080400002028a1008000003854201
  | 7, 45 => 0x2c206000000015040c00000004a08180000450c020100000000000000000002450804000000000000000000000000300000000000040000000350404000000000001000000011410300000001822060000018350804000022860100800000001610300000c882c402000000000000000000000000000000000d4103000006a8044020000099038804000001c05100800003000a201000000000000200000d4058804000030880900800000000000100000090aa402000000000001400000344a100800000000e103
  | 7, 46 => 0x4000000001840400000008a08180000000161030000000000002000000a45080400000822a1008000000000003000006a22840200000000000080000000000010000000000002000008c1aa402000000000000000000000000080000614162010000003212402000000000000800001a80510080000018d4201000000000000a000000000000000001aa05100800000000000000000c282c4020000002048804000030860901800000651420100000001a820600000981548040000000090818000000000005
  | 7, 47 => 0xa8206000000015040c00000006a08180000314c4201000004a82c402000000000000800003108a9008000060484201000000b0a8402000000000001400000346a10080000450942010000080a2840200000c4450804000001c8490080000324c8201000000b08240200000d445080400000000000080000000000010000000000000000000643480400001a80a9008000000000003000004a8a8402000000000000400000000000280000301042010000080814402000000000000800000284a1008000002812201
  | 7, 48 => 0xc024402000000000000800002300a9008000063115201000000000000a000000e15080400000a82a9008000000000005000002a180402000000000000800000328a100800000000e103000000002c20600000000000000000000000028000002802201000000000000600000060588040000000000028000040494201000008c1aa402000000000000400002326a100800000390d20100000c2182406000001a41480400000a80a10080000000000010000009028402000000000000c0000032071008000000000000
  | 7, 49 => 0x4840c000000000000800000089420100000429084020000000000008000000000000000000291420100000032284020000054354804000001c0b10080000300162010000003014402000000e25080400002020710080000000d410300000000000020000000000004000000003081800000000000000000000000060000059038804000000000002800000500a201000000000000a000018105880400000000000280000048942010000080824402000000245080400000280b1008000000094103
  | 7, 50 => 0xc882c402000000000000800000006088180000000000020000000000000000000004840c00001a88a101800004040a20100000000000040000181058804000001c05100800000380620100000c282c402000018c45480400000240110080000251052010000080a0a40200000d50588040000000070818000015012201000000000000400000c0450804000000c0a900800003151420100000ca014402000001945080400000a88a1008000000000003000000000000000000c0414804000018a8290080000060d4201
  | 7, 51 => 0x1a8206000000e05480400000346a10080000644162010000000000006000001442480400000000000080000000941010000000000002000001202880400000000000000000450942010000000000002000000000001400001a80a10080000000000000000000014206000000004840c00000b00a9008000000000000000000b0244020000000000000000000000000000003011520100000000000040000000000000000030a841008000045094201000000700440200000164508040000030091008000003914201
  | 7, 52 => 0x5840400003120b1008000000000001000000000000600000000000040000014011008000000000001000000a21a40200000194508040000308409018000000000000000006a1284020000000000014000023260100800000090520100000c222a4020000000018404000000000002800004505520100000809284020000180254804000001c051008000000000001000000000000000000000000140000000000000000000000001
  | 8, 0 => 0x2000000005840400000002a880800000000e1010000000014202000000015040400000004a0808000000101101000000000000400000000000040000000000018000000000003000000000c202000000045040400000000308080000000000000000000000006000000032040400000006a88080000000d4101000000020220200000004504040000000000018000000000000000000001c2020000000410404000000000000000000001210300000000000020000000000004000000003080800000010c101
  | 8, 1 => 0x200000000384040000000000010000000006101000000000c202000000042440400000000b08080000000941010000000202202000000000000c00000000908180000000541010000000000000000000045440400000006408080000000121010000000000006000000003840400000000b080800000000e101000000010a2020000000000000000000000000000000000000300000000a8202000000000000c00000000000180000000141010000000000004000000000000c00000004a08180000000c0101
  | 8, 2 => 0x2000000031040400000004a08080000001011010000000028202000000000001400000000a880800000000e10100000000a8202000000002840400000000000180000000000020000000128206000000000000c00000000000000000000021010000000128202000000040440400000006a0808000000115101000000002c206000000001840400000004a88080000001141010000000000004000000000000c0000000050808000000000003000000000000a000000040440400000002a0818000000000003
  | 8, 3 => 0xa8202000000000000c000000003080800000010c1010000000000006000000045040c00000000508080000000941010000000202202000000032440400000000000100000000021010000000000004000000045440400000000508180000000851010000000024202000000002840400000000000280000000000000000000028202000000000000800000000a08080000000841010000000102206000000005840400000006a08080000000021010000000000004000000025040400000000000100000000c1101
  | 8, 4 => 0x28202000000000000c0000000648808000000000005000000000000400000003544040000000010808000000012101000000002a202000000035040400000004a080800000000e10100000000a820200000000000040000000000010000000000002000000002420200000000484040000000000028000000000003000000002c2020000000054404000000042080800000000a1010000000202202000000004840400000000000080000000c1103000000000c202000000000000c0000000000028000000000003
  | 8, 5 => 0xa8202000000000000c00000000908080000000000010000000000002000000005840c00000000000000000000951010000000014202000000000000400000000000080000000161010000000024202000000000000000000000b08080000000d510100000000a82060000000038404000000000000800000000000500000000a820200000000000140000000000018000000109101000000020a20200000000284040000000000028000000114103000000000000600000000584040000000000018000000114101
  | 8, 6 => 0xa82020000000000000000000000002800000010410100000001a8202000000000000400000000000100000000c110100000000a8206000000000000400000000a0808000000000002000000000000600000000284040000000000018000000105101000000000000a000000040440400000000000280000000161010000000000006000000000000800000004088080000000d4101000000010220200000000184040000000070808000000000002000000000000a000000043040400000000000080000000d4101
  | 8, 7 => 0x102206000000035040400000008a0808000000000001000000000c202000000020440c00000000000180000000121010000000000006000000035440400000008a0808000000000003000000000c206000000000000c00000002a88080000000c51010000000000004000000000000400000000b080800000009410300000000000060000000000014000000060080800000010810100000001a8206000000025040c00000000000180000000000030000000000004000000003840400000000000180000000c0101
  | 8, 8 => 0x4000000000001400000006a08080000000d4101000000021a20200000000384040000000608808000000000005000000001420200000000504040000000070808000000000005000000000c20600000000000000000000828808000000000002000000001c2020000000320404000000005081800000000e101000000010a20200000000000000000000000008000000000005000000000000a00000000000000000000050818000000095101000000008220200000001544040000000030808000000114101
  | 8, 9 => 0x20000000000000000000062080800000001210100000000a8206000000043440400000006008080000000000050000000128202000000040440400000000000080000000000030000000000000000000043040400000006a0808000000000003000000012820200000004044040000000030808000000000005000000000000a000000030440c00000008a0808000000000005000000001c2060000000048404000000080880800000000e101000000022820200000004504040000000010808000000000002
  | 8, 10 => 0x200000000000080000000648808000000000005000000022820200000000284040000000030808000000000001000000000000a000000000000800000000000280000001081010000000004202000000000001400000006a08180000000161030000000000002000000005040400000000000180000000000030000000000002000000035040400000000108080000000161030000000028202000000000000c000000000000000000000000500000000a8202000000000000000000002a081800000000e101
  | 8, 11 => 0x1a8202000000003840400000004288080000000000010000000180202000000035040400000000000180000000000000000000024202000000000000c00000000000100000000000010000000000000000000015440400000004a0808000000012101000000002420200000000000040000000808808000000000005000000000c202000000003840400000000a88080000001081010000000108202000000003840400000006a88080000000d4101000000018020200000004504040000000050808000000105101
  | 8, 12 => 0x6000000000000c000000084080800000000000000000000a8202000000003840c0000000030808000000000003000000000000a000000002840400000008a080800000000e101000000021220200000001504040000000000000000000016103000000000000000000000000140000000828808000000012103000000000000a000000000000c00000004a88080000000000010000000000004000000001840c0000000000018000000006101000000021a202000000042440400000000000280000000c8101
  | 8, 13 => 0x208202000000000000400000000000080000000000030000000102206000000001840400000000000000000000c41010000000000006000000000001400000000000180000000d5101000000000000a000000003840c00000008a080800000000e101000000000000000000002044040000000000008000000012101000000020a202000000000000000000000b08080000000000010000000000006000000010440400000000000280000000000010000000182206000000000000c00000000b0808000000094103
  | 8, 14 => 0x4202000000000000000000000000080000000000050000000000000000000000000000000000000080000000000050000000024202000000032440400000006288080000000c8101000000018a202000000030040400000000708080000000c0101000000010a2020000000058404000000000001000000000a103000000022a202000000000000c00000004a0818000000000003000000002820200000002504040000000808808000000055101000000000000a00000003004040000000000010000000054101
  | 8, 15 => 0x24202000000000000800000006008080000000d41030000000212202000000035040400000000000280000000811030000000000006000000002840400000000a08080000000000020000000000006000000035040c000000000001800000000a1030000000128202000000045040400000006a081800000000a1010000000024202000000045040400000000108080000000161010000000228202000000000000000000000000000000000151010000000108202000000020440c0000000000018000000014101
  | 8, 16 => 0xa8202000000045440400000000308180000001141010000000192202000000025040400000008088080000001141010000000082202000000000000c00000000000180000000121010000000000004000000000000c00000000000100000000000030000000000004000000002840400000000b081800000000000000000000142020000000050404000000000001800000010410100000000a82020000000000014000000000001800000001210300000000a820600000003104040000000000000000000114103
  | 8, 17 => 0x60881800000000e1030000000000002000000025040400000000b0818000000000002000000018020200000000584040000000010808000000104101000000001c20600000000484040000000000010000000000000000000002c202000000000000c00000002a0808000000054101000000000000a00000000544040000000420808000000000000000000000c202000000015040c00000004a0808000000101101000000012820200000004044040000000030818000000081101
  | 8, 18 => 0x40000000018404000000080880800000000a1010000000000000000000000001400000008a08080000000941010000000202202000000000000c000000000000000000000000000000000000000000000000004000000062080800000000a101000000001420200000000000040000000000008000000000003000000018a202000000035040400000008488080000001141010000000000004000000001840400000006088180000000021010000000014202000000000840400000000000280000000d4101
  | 8, 19 => 0xa8202000000045040400000000000180000000000020000000000006000000030040400000000000080000000061010000000208202000000002840400000002a0808000000101101000000012820200000000000000000000000000000000000002000000000000a000000001840400000008a0818000000000005000000000000a00000004304040000000000028000000114101000000000420200000001544040000000408808000000114101000000021a20200000000000140000000000018000000000001
  | 8, 20 => 0x4202000000000000400000000000100000000d41030000000228206000000000840400000008a0808000000000002000000002c202000000015040400000008a0808000000012103000000020a202000000000000c00000000000000000000000010000000024206000000000000800000000b08080000000161010000000000006000000031440400000000708080000000000020000000128202000000040440400000006088080000000411010000000000006000000005840400000002a080800000000e101
  | 8, 21 => 0x2000000000000c00000000a08080000000d41030000000000004000000035040400000006088080000000d4101000000000000600000000000140000000090818000000014101000000002c202000000000000c00000004a08080000000000030000000000000000000000000c00000000000100000000541010000000180202000000005040400000000508080000001011010000000000000000000000000000000000000280000000000000000000180202000000000000c00000004a8808000000016101
  | 8, 22 => 0x22820600000004544040000000030818000000000000000000000000000000000184040000000208808000000000003000000001420200000000584040000000608818000000054101000000000000a00000000484040000000070818000000002101000000000000a000000000000c00000002a0808000000054101000000002420200000000000140000000000028000000000003000000000c20600000004344040000000050818000000000000000000012820200000004044040000000030808000000000001
  | 8, 23 => 0x6000000025440400000000000080000000c01010000000188202000000031440400000000000100000000000030000000004202000000005840400000006a08080000000121010000000000004000000030440c000000000001800000000e10300000000000060000000038404000000009080800000000e101000000000000600000002504040000000808808000000114103000000020a20200000000184040000000000028000000000005000000010a2020000000250404000000080880800000000a101
  | 8, 24 => 0x5840400000004a08080000001011010000000000006000000000001400000000000180000000000050000000102206000000000001400000006208080000000c0101000000000000400000000000000000000090808000000054101000000000000a0000000028404000000000002800000000000300000000000060000000038404000000000000800000000a10100000001a820200000003504040000000000000000000000003000000000420200000004344040000000000018000000094103
  | 8, 25 => 0x504040000000600808000000000003000000000000a000000000000800000006a08080000000000030000000000006000000002840c0000000840808000000041101
  | 9, 0 => 0x6000000000000c00000000000080000000000010000000000006000000000000400000000000080000000000010000000000002000000000000c00000000000080000000000010000000000002000000000000400000000000080000000000010000000000002000000000000400000000000080000000000030000000000002000000000000c0000000000008000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 5 => checkCutEntry dom_119 roots_119 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 49 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 49 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_784 : ∀ i, 784 ≤ i → i < 786 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 784 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 786 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384))))) (range_split (range_split (range_split (range_split z6_400 (range_split z6_416 z6_432)) (range_split z6_448 (range_split z6_464 z6_480))) (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split z6_544 (range_split z6_560 z6_576)))) (range_split (range_split (range_split z6_592 (range_split z6_608 z6_624)) (range_split z6_640 (range_split z6_656 z6_672))) (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))))))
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
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2267 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 2256 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2267 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544)))))) (range_split (range_split (range_split (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)) (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688)))) (range_split (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))))) (range_split (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 z7_896)) (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976)))) (range_split (range_split (range_split z7_992 z7_1008) (range_split z7_1024 z7_1040)) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 z7_1184)) (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 z7_1248))) (range_split (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312)) (range_split (range_split z7_1328 z7_1344) (range_split z7_1360 (range_split z7_1376 z7_1392))))) (range_split (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 (range_split z7_1520 z7_1536)))) (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 (range_split z7_1664 z7_1680)))))) (range_split (range_split (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 z7_1744)) (range_split (range_split z7_1760 z7_1776) (range_split z7_1792 (range_split z7_1808 z7_1824)))) (range_split (range_split (range_split z7_1840 z7_1856) (range_split z7_1872 z7_1888)) (range_split (range_split z7_1904 z7_1920) (range_split z7_1936 (range_split z7_1952 z7_1968))))) (range_split (range_split (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032)) (range_split (range_split z7_2048 z7_2064) (range_split z7_2080 (range_split z7_2096 z7_2112)))) (range_split (range_split (range_split z7_2128 z7_2144) (range_split z7_2160 z7_2176)) (range_split (range_split z7_2192 z7_2208) (range_split z7_2224 (range_split z7_2240 z7_2256))))))))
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
private theorem z8_816 : ∀ i, 816 ≤ i → i < 827 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 816 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 827 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))))))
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

def target (x : Fin 7 → Bool) : Bool := (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_112819__k11_aux

theorem PEqualNP.Outside.V_meta_112819__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282359393257198326343164571737391104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112819__k11_aux.upper, PEqualNP.Outside.V_meta_112819__k11_aux.lower⟩
