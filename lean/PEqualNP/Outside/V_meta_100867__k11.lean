import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100867__k11_aux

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

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xf8f80000f8f80000c0c0000000000000f8f80000f8f80000c0c0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xff88ff00888800008800880000000000ff88ff00888800008800880000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0ff00f0f00000c0c0000000000000fff0ff00f0f00000c0c0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8ff00f8f80000c8c0880000000000fff8ff00f8f80000c8c0880000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_119
def pairsG : List (Nat × Nat) := [(19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (38, 54), (39, 55), (50, 54), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (67, 83), (68, 84), (69, 85), (70, 86), (71, 87), (80, 84), (81, 83), (81, 85), (82, 83), (82, 86), (99, 115), (100, 116), (101, 117), (102, 118), (103, 119), (112, 116), (113, 115), (113, 117), (114, 115), (114, 118)]
def r1sG : List Nat := [19, 20, 21, 22, 22, 23, 23, 38, 39, 50, 51, 51, 52, 52, 53, 53, 67, 68, 69, 70, 71, 80, 81, 81, 82, 82, 99, 100, 101, 102, 103, 112, 113, 113, 114, 114]
def r2sG : List Nat := [83, 84, 85, 54, 86, 55, 87, 54, 55, 54, 55, 115, 54, 116, 55, 117, 83, 84, 85, 86, 87, 84, 83, 85, 83, 86, 115, 116, 117, 118, 119, 116, 115, 117, 115, 118]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [124344459277908, 58495060890678, 124344490939475]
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
  | 0, 0 => 0xffc00ff80f83e0fe7f0781ef1fec67190ff9354d5cd65fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffa8fffffffffafabef7fed67595ff9755d5cd65fffffa857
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

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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
def pairsG : List (Nat × Nat) := [(11, 43), (19, 83), (27, 59), (27, 91), (35, 43), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (51, 59), (51, 115), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (67, 83), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (81, 83), (82, 83), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 104), (97, 105), (98, 106), (99, 107), (99, 115), (112, 120), (113, 115), (113, 121), (114, 115), (114, 122)]
def r1sG : List Nat := [11, 19, 27, 27, 35, 40, 41, 41, 42, 42, 51, 51, 56, 57, 57, 58, 58, 67, 72, 73, 74, 75, 75, 81, 82, 88, 89, 89, 90, 90, 96, 97, 98, 99, 99, 112, 113, 113, 114, 114]
def r2sG : List Nat := [43, 83, 59, 91, 43, 104, 43, 105, 43, 106, 59, 115, 120, 59, 121, 59, 122, 83, 104, 105, 106, 91, 107, 83, 83, 120, 91, 121, 91, 122, 104, 105, 106, 107, 115, 120, 115, 121, 115, 122]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [82708643654504, 62789625538603, 109097325374312]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdf6b5558
  | 5, 0 => 0xbb2698a68519e59a
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000f0f0f0f00000000f000f000f000f000f000f000f000f00f0f00000f0f00000f0f00000f0f0000f000f00000000000f000f00000000008080808080808080808080808080808f0f0f0f0f0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x1af82d7085
  | 6, 0, 0 => 0x2b9f06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc731738f1f368cea6cdfffc001fff0003e7df3edf83f81fc0e000001f3e00600620c1ffffffe0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd735f3af5f769deaeddfffea5dfff5abfe7df7fdfc3fa3fc0eabea5df7f55615e2ad5fffffff5aaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 7 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 54), (22, 86), (28, 92), (30, 62), (30, 94), (38, 54), (40, 104), (42, 106), (44, 108), (46, 62), (46, 110), (50, 54), (52, 54), (52, 116), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (68, 84), (70, 86), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (98, 106), (100, 108), (100, 116), (102, 110), (102, 118), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 22, 22, 28, 30, 30, 38, 40, 42, 44, 46, 46, 50, 52, 52, 56, 58, 58, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 82, 88, 88, 90, 90, 96, 98, 100, 100, 102, 102, 112, 112, 114, 114]
def r2sG : List Nat := [84, 54, 86, 92, 62, 94, 54, 104, 106, 108, 62, 110, 54, 54, 116, 120, 62, 122, 62, 124, 84, 86, 104, 106, 92, 108, 94, 110, 84, 86, 92, 120, 94, 122, 104, 106, 108, 116, 110, 118, 116, 120, 118, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [85891531302996, 85959982339176, 50707699356726]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x473ace3d
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155540001555400015554000155540002828282828282828282828282828282855555555000000005555555500000000aa00aa00aa00aa00aa00aa00aa00aa0141400001414000014140000141400002222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x267486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03f00ff03f0f00f3c6e7fffc000fffc0003cfcf8fb8000000c603fccb2ca31d76ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3f53ff47f5f17f3d7e7fffe8acfffd2a5fcfcf8fb85a1753d747fccb2ca73d76ffffffacbad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 43), (15, 47), (19, 83), (20, 84), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 43), (38, 54), (39, 47), (39, 55), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (44, 108), (45, 47), (45, 109), (46, 47), (46, 62), (46, 110), (50, 54), (51, 55), (51, 59), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (56, 120), (57, 59), (57, 121), (58, 59), (58, 62), (58, 122), (60, 62), (60, 124), (61, 63), (61, 125), (67, 83), (68, 84), (69, 85), (70, 86), (71, 87), (72, 104), (73, 105), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 83), (81, 85), (82, 83), (82, 86), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 104), (97, 105), (98, 106), (99, 107), (99, 115), (100, 108), (100, 116), (101, 109), (101, 117), (102, 110), (102, 118), (103, 111), (103, 119), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [11, 15, 19, 20, 21, 22, 22, 23, 23, 27, 27, 28, 29, 30, 30, 31, 31, 35, 38, 39, 39, 40, 41, 41, 42, 42, 44, 45, 45, 46, 46, 46, 50, 51, 51, 51, 52, 52, 53, 53, 56, 57, 57, 58, 58, 58, 60, 60, 61, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 88, 88, 89, 89, 89, 90, 90, 90, 96, 97, 98, 99, 99, 100, 100, 101, 101, 102, 102, 103, 103, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [43, 47, 83, 84, 85, 54, 86, 55, 87, 59, 91, 92, 93, 62, 94, 63, 95, 43, 54, 47, 55, 104, 43, 105, 43, 106, 108, 47, 109, 47, 62, 110, 54, 55, 59, 115, 54, 116, 55, 117, 120, 59, 121, 59, 62, 122, 62, 124, 63, 125, 83, 84, 85, 86, 87, 104, 105, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 83, 85, 83, 86, 92, 120, 91, 93, 121, 91, 94, 122, 104, 105, 106, 107, 115, 108, 116, 109, 117, 110, 118, 111, 119, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0x3fffffffffffffffffffffffff
def pool6G : List Nat := [51020777597800, 56338584654902, 50712195781419, 86995341424212, 51021834577963, 124344459277908, 97990705113171, 125787482499955, 56209737012278, 67204853355307, 113384169886774, 99085754782548, 113513594054699, 62789625538603, 49817849320552, 99090166409299, 25731924912212, 97990705108051, 98119303194708]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 250
  | 7 => 1519
  | 8 => 1070
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x292da791
  | 5, 0 => 0xdf4401a1b995d279b87080fb7bc92d7c77f9ff6759d06d8e542117792c2983901633c49a
  | 6, 0 => 0x3a2975ea3701c37136f53c66359ad449356de7d433fdc52533c5ecb533354f0432de89b632788ba93231392a31df878c3116447e30d6b87e30bc59a830b9101b2fff4e112ff749c42fda68312db2f07e2d22c7d52c8ffb792c0753bf2ba6934a29392be328367baa28011cc92540b77c232f8d6f22d54b3b21fe232b21e4b552210c06b61ff1882f1de152401d37679a19d7171817f6bf5a1713d3cc1699835716928db3163917b414e6531a14820ea5132a24d111ff2779117be1b20f42895c0f2139620f1a9bce0d5160710863b3ff073d9568047c4d10046a92d603eb20ac032d7a3502b1f2ae022c309301d11ff101c6b55201b1e652011ae4e60100b666
  | 6, 1 => 0x7da649837cdc68657a77c3cc7a6a839e7a2ea6e179bb56d3789afcba76e9c1b174af6549741a191f72c38ca871c3e30d70ed799f7009635a6c84e1ee6c15be2c6c0e77f46bfcf97e6bc72a046ae96d6d6a306d8369d6dec868cf4a8567721c61665c888f661891cf65f0d27f643a9c6e640a6a6064015fe763db8789636591d6616b166d60e5b90b5e0cd01e5c2317b95bdbc9c9597920c0594311d4591270ca5369cf05508b4d324f30967e4e860ff44e571a5c4e347c394c1d56244bd608344b7ccac04b721e044aea0f814a219f00482345d7476b5dcf45d08528427e4d3e415b07813fe2a9ff3fb3ec073e36f30b3e0c10933d6d9c853d3eb9ae3d28896a
  | 6, 2 => 0xc30fe650c17db9e9c067cfb8c001035dbfee22e0be9d1648bd99f469bd60903bbc0c4ddfbbc44fa2bb2f5fb1b96108cfb7bdabbab77271b5b63afdeab620e98bb2222922b1c02771b0de2749af0d5ea6adf4fb33adf00aa2ade2787fac068c4aabd9196dab2308f4a8a2a233a778307da5e60416a4ee98f7a26647dea1c8da68a0f2c70e9e501ca59defb1029b02ade39aadd0439a68e59c9936ed77984d252c97ecb98997a51c2c95932e6095840a6f953ec1f49464c08e93291f42915047f390efdc508dec3d968cf978fa8cdb9e198b72df238b31e7248b2e11ce8a7d8561888a818b844ae6878371525d81daf97481c294987ff6089d7f959cfa7f733d5c
  | 6, 3 => 0xfed3f6a6fdb22e5afc30d252f97cee42f5d78a13f56dc1a5f4c09420f3988693f28e4b8ef19eeec4ecf4d4e2ecb51c57ea98630bea5cf426e7eae8f8e704dad0e6fe585de6f91584e69a245be54397e4e3770be9e34217c4e31fcbfae2c0d0dee2bf6057e064267fdf4548b4dec35cedde069cccdc67c65adc242db4daf6f65dd98973b9d84b7e77d80dd50dd7ba627cd5b20becd4ec7731d385eaa1d363ba75d2df57c4d2a61254d12d4ba0d0d970c8cd380ccfccff3469cc9ec8c6cc4a1eaacc3e4f03cbf7ae1aca69676fc880580bc69243edc63c0ad2c4c5b7f2c4654c4fc440181ec405e489
  | 7, 0 => 0xa7e38a70a6e173a0a61ec200a5779500a43a2c80a35e04f0a15f3e7098f4acd09886791097f320209380fd40908571508b20ca80894db8b0891d3ec0863fbfc0846faa107b3f6a507986884079798d6076ca8b50752c675072f7f9a072f29c406e6829306e007f306cb4f90069ee059067fba6506702c4b06287a7605f27b2705adbcb6059368410587632c05809f57052a474c0529624204efe59204c274a2049854cd0484cc9b045ad5920419f0d503e5d379037b8987034602490307533202f6ee5302dd727602d6b59702c3a51a02b1f2ae0285c8da0220a75201d9bbc601c1d4af014b17eb012c324b00e3454100d8376400bd3370008b908d002734cd
  | 7, 1 => 0x1700d23a16f7b6e316d9da46169f43ad169dd27e16998357166030cc165ad6cc164c7bca163917b4161db57d160187df15e1007b159bd47414e9bf2214a2713213ecef1313cca60e13a9910b138e4896137d159a132087721302902812c994d312542bc412373fbc1234443f122f385d120d0f3e11ed677b11b5688e119b4df511474bc3113ef7131129b4bb11168ddb10c2f5050fc703630f2360c70eff823a0efd1d8f0e977a600e6fa2b50e64937e0e4917a70e150fb00d9699ce0d65691d0d37c6c30d1cb5990ce706bd0cd661dd0cd582ae0cd2d6e20ca660d80c7697f70c7135af0c6102920c0d50d00c0222b40b4e86960b37ca880b1c73410a91bd83
  | 7, 2 => 0x20a9d5a3208cfc25204044352014f6c6200418631f5c86281f3a4eb11efb0e661ee5a4951ebb6f221e99ebb21e8148d51e54eed61e2997161e0e51b91df8bd821df416091dca04221d6063d91d4ced161d1043301cf51ab41ceaccc41cd9d5571cd19f961cbc460c1caf01861cadccc41c71e4881c234b381c21da8b1c1b4f211c0c404f1bf5e1041bbeeaa01bbca6341b56186d1b36d1f21b22c89e1b1bdf051aefe2661ae187861abab8251a8af6b41a74c3591a609bfb1a48036e1a468bb51a20c47019f1e1991935201219011df918660f52182d10ee1815c0da17e67a6017de2a0417bf34b4179f56e01776e90c176750a9175808f0173cff5e172f8364
  | 7, 3 => 0x2ae907422a9d14172a994cca2a6230c029ffda8d29e3487529c0dace2963ae35293ffe7429019fa529018c1128e7344628c82b4228c747de28a985ec2891e9e228727a44286efd59285ea28a2823bbeb27e9a6bc27b71d74279ef9052763609f274327e326bde4b6268b5817267a268c265d76572650a4c8261f05832608a2b82605cd0d2604191425fb628a258993a2254d36b0252dcab125293389250f6c4024d9ce6d24b2ba8124a7126b24a340dd24115f1d23daaaca235ca74e233bb58923283cb8231f235d231151c222ee679722e8322522c533c922776461221de1df2203a0be21af3d442174f91120d44a1520c57e8d20bf63c920b904b820ae5540
  | 7, 4 => 0x35001e8d34f3975f34c0a98034932bbc347febe234169700341521d833a2557d3383cfea33476c913315346132ff6be832f2c27532dee43232988ce5328181fc327dfa0532607e9c32593d73322e896b31d5f72f31d1db6931980a4b311bb38730f8a76830e893b330c1874830be633530ae3fcc3096061d307b14fa30672346305d900f30166e8630096b342fda68312fa1bc442f9746aa2f890e292f3605002f2ce4cc2ea2529b2e4f5a0a2e30869a2e2d98992df7d7e62dc2dfc42da4c5112d920e5c2d6bd8602d3c4e342cc663a72ca68d6a2c8ff57a2c6d3d172c5b01772c46766c2c0bc31d2bdcebf62bbf38c12b895bc02b6264c42b41ce8e2b18875c
  | 7, 5 => 0x4412fe8643f6585d43c02be1434ed347434e2aa443442cca4336aed8428bfec14286ca78427d6d0042671da641c2214a41af948d41597799413538524128b8584089a6054084be1e4062af3140560b3740383abf3f66c3a93f61959f3f2e5e1d3ef440913e9e3d9f3e5784fc3e06d4c33dbcd7213da1925e3d7d44913d6d90453d57ec1e3d2edc593cca105d3c338dad3c23905f3c1464d73b6cdcb23b4f2ebc3acbcd503a6dfa2b39c157c73976a0a939696fca395d73d2393eacb7392b66a4390150a3388cd08736c2c61036b4cd4d36ae2358367e9fd2366f70bd3652973f360e644d35de418835c164b135b226313589976c3582d567355ae642354c3743
  | 7, 6 => 0x4e637f3c4e04f6154df743f24dd8066a4d2bcbe84cdeec904cafc42b4ca055284c905d3b4c8404be4c83a5fa4c5619084c37c6724c30b8a94c1cf3cc4bfed9194bd606374b4f885c4b453a6c4b068b554b00a1724af7ca634ac5b9a74abd17144a394cfa49f9119749dd75b74982a83a49680422495a95974954d005494dc8ea494aa0a1494a500e493c1125493bd0c7491384b748eba98648e27d6448d1af4748a9d430485aadf0484b38dc48471d16481ce81547f4ffc147f4248546d50fe246b8b69246b03d2f466de16746401453462b4d6946163cbf4611317c45f9c48845f90d0d45ec0c4145553f884537fad144c3d0ab44acb68144904b14446036eb
  | 7, 7 => 0x59b96e775973576b593f69f95911a69158990b0c586e969a5843081a584294d25835900e581b6bcf57f23d15577cac465777430657725e5656fee7b256cf2e8f56b5173b56b3e7e056a56c2056903c2055eca32755e5f96d55cf124055b2637e558f5dc955590d9a5539e7a654984cb3549807fa5497707f549072755462dc16540c3a3953fe502253be1ef9533f520a532dee84529265b7523518725208a87851d60f3151b27c0b5149e0dc5143c95d508cb81250495e42501af78e4ff417044fdeef984f95f2914f73a01a4f5960a04f56601e4f52bb704f475a144f3dc68f4f2eb7bd4f18773d4ef101be4eaa93d94e8f5bf94e8a9fb74e6f646e4e669058
  | 7, 8 => 0x66028f3c65a3f96a65a1aa9e657fbfff651a5e0d6512986864f452d764e7d4c564e4a61b64cfb05664c9de65645d12ab644620496401096263e67dd563db878963d7187c631b172862f9466b62e9a1cf62e09b426261d50e621d1b6e61cbdcd661c4ca0961ba7c196183c214617bcd02607c51dc5feac0205fe8db155fbf91bb5f76212f5f57bf115ee1b02f5eb4d85a5e20bb495e0501665ddd22a35da43b845d8b50955d414e7f5d3e28165d2251fb5cffb3df5c6f06355c09abb45bff5dc45bd404c65bcfa0de5bc1c96e5bc0aead5b6d81d35b5bdba75b2f385c5b04f3075acaf7bb5ab49b4a5aa9b1995a9e3d925a85d80d5a25d2055a0bd02f5a047366
  | 7, 9 => 0x71f0a6017188028c715367b1713c407e70ff6b9a70e66c69708c04e0705a60a2702f26526f2fc79b6edb41df6e85793c6e6c0d696e4e2b0c6e295eb96e1219f96e0351376def1a866ddd75e16d97da976d88cbc56d61a6ed6d25bd346cf2899a6cec92016c8a5b1b6c895a616c5157fa6c37439b6c30ddd46bfb4b7e6b8bccd76b7f01cc6b34f9f16af397156ad57c626ab02d106a9942516a5d6d8d69fe468069d744bb69d17f0b69a99c646983ba136974e5666971b3f8692ad355688b2a53684f5e5468493ead681958196808106467daed8f6770f19467690736675bbe4b671f0b7467185fea66fc8cd366e73e2f66deb584669ef612664bf56966411bde
  | 7, 10 => 0x7d4b6f667d3bc4377cfd474b7cd4847c7c99a72f7c5e48357c35fc257bf58cb67b7c66037b7562417b6994847b4e4f277b4e07a07b3f20127b35e3317b2246947b205a2c7af082727ad042277abe18eb7aa4048c7a7d51517a7966027a7313217a43d3547a1ed5ca79f6d084799058d5795538f87920274f78dfec1578bfb35978ba07ce7890ebe8786ac26e77cf2def77a1618777967ecd775bb9297756b3d077353d2376e0eed276a18abe768628ac762f5c28761d8de0761b003275eb62dc75b65fd375ae762f759330d2758401bd7570a5497567283f75517b8274ffc07c743ee0ce7393fbae73631c917318b35072f1848772d6cc9f72d5e80772bce2ca
  | 7, 11 => 0x85ef033385ad787d85966c7e855e2f0d854bebae85325e868505c93884e66f24848f9194847892e484554d61842ce847841b5931840328a083fe0d7283f5178d83e9904a83d9d40783b5fb2483a310fb8399996c8395fa12836bd5b083631c42834e66df8327345183203149831cc39282af60f1827fdacf82649a2081e3ab3c81a811558159c9f08142ead88138274680c3d5ef80b06233808c08aa807d561d80761e00806bd010804e4356802d20f9801ede117fa2c0f47f7740317f480f877f16c98d7ee850bf7ebd748f7eb5b3787eaf71887e931dec7e738c597e1cc0b37e09bf007e0913087e01dd267de9c7417dd0fff87d6c15fc7d65569f7d5c7fdc
  | 7, 12 => 0x91462c02913b08ea913362cd9113a2ba9110daea90fb7e4b90faa97290f0952e9041c92b901edd428ff1716e8f9568fc8f599bbe8f1e1dd48f156fc48eea1bbb8e51afca8e0bc07a8da4a5348da15e9c8d86b0a18d5841f38d391bff8d31ab898d03730c8cdf8d448c6299ca8c5bedf68c5bbf9f8c492e8e8bf5056b8bea85a18ba7fbe18b58077c8b27fb438ac96ee18a543bd98a3541e589e1cbbf89da4aa78986d059897912928973e9a48961623c8959ec9e8956a05b895177728928276c88c3331f887c4c23887a3a628850a225881d97e087f8a54687ef607b87e6404787930151875cc5a7875bae1686f378b4868e90528687d5498676cf7185f34bf9
  | 7, 13 => 0x9a90102d9a552cae9a53094c9a1ae87b99ffa31e99f0740999d39a8b99c3a88c99b1f7a49982f66d99774455993a6305991a769d98f6b6c898d7655998d1428798c4220c98c009e398b731ef987606ad9845fb439841accc97de27bb97cdb1f897b68f5e97ad9c0c979656a2978066b89751a6df97486225973dfc1f97332a1497014a5796a9cbfc962941f796150724960312b095fee26795ee74c195dcf3a895a3c70c9599045f958f3d2395280ea8949cb6d394750ca2946084ed943f0d8693ab894c937bc7e49366e3c2935d90219334d6a19304fbbf92a543ce9278a4a59248a43492479861921add9c91efb2f691d10b0191c827d091bbdcff91bb27d0
  | 7, 14 => 0xa6076445a60554f0a5e60416a5b70c88a571eccba4a026aea45efae6a44f2b4aa408e3d7a3b624f0a39daa41a38b0130a367fac8a31ddd0da2feb719a2d4b0bba2d128c4a2af6169a257c8cfa1f52c42a1d88848a1d49452a1c5e9b8a17419bfa13bc272a12ecd69a0f73425a0d8e4b1a0801229a0040e1d9fabd1cf9f2e7a269ef5815a9ee672889ed032089ebae6bd9e5b78069e58e0729e5494c79e0b91d79e0187559dede79d9dd2a47e9daefebd9d94ea5e9d68ba619d1992669d12b76f9d1299bd9cbc98229c8253ef9c811ab29c7455d99c5f68719c542b6c9c39a28a9c1267809c0dd3d39c0371299b9919d19b99000f9b8fb2109b7673659a9a9c9d
  | 7, 15 => 0xb1fd7ea3b1c24a7fb1935d20b17be717b11cd10cb0b93c27b07fffe4b03607c1aff01394afdf39f1afd6c359afa095e0af72edb3af5c0aa0af489187af1e4397aeb1f0d4ae996afaae536968ae46bcf3ae42d19aae1cc239adc0bf04ad414d38ad1f0da9acbd1471acabc3d2ac9d4b7eac910fbfac65e7a8ac5c4aceac5bd2c7ac564c50ac52b293ac2c6002ac013418abc7603faba17a17ab933007ab7527d1aafa63baaa1d5a1ca9f31830a9ef7099a9e9659da9c4022ca9c19100a99be060a98b533fa9430d46a93de178a8d2b317a8984b13a88a8f0ba82e5aaba80442f3a7b400a6a7b04a97a763ef54a71f7285a71a47eba6d67604a638dc61a610798b
  | 7, 16 => 0xbe05e5d7bda6d551bd816734bd7512f2bd6fdd6cbd482c64bd166e26bcac7970bca947c7bc1a0e58bbe8989fbbc864ccbbc40b66bb8d5eefbb68980ebb55d3a8bb4387a2bb33d263bb0a98bebace1b3bba7e2584ba5d8531ba2c554eb9ef2732b966b376b9509c4ab9375b9fb8e23f5db8a4789eb89a4bd5b88c586ab88b3d03b874fc83b8428aa3b7ae08a2b7a1f54db753c938b739b4d9b71e3614b710088cb6d3855ab6c11026b678c9cab6595b28b60c7992b5f12616b5c738d6b5b6ba14b5b29e4eb55bb435b5582c3eb5422f97b4cd11d0b4ac0da2b45bd7dfb458f66fb398956eb34f9867b2df2d80b2de4f3db2789a5bb2754e97b272050ab21ad128
  | 7, 17 => 0xc77b0414c72cc71fc68757acc67ed741c639282cc61e73d1c59dffe7c5938544c579d2b2c56630fac55bb7ffc55a2346c5464492c537b917c53766f3c5321e52c522a6e1c46a68eac45f68f8c45d8058c45af3f8c4564cc0c4552337c3e25d53c33b081fc3376a2fc3246cf4c313fc70c2d18c7bc2cf7a4ac2ac82fec2931cfdc2236c9fc21038f8c1ef4465c19d0f9bc18604b2c1609695c158cb21c1275bc5c0e15136c0c99b53c0b3ed53c0ad224fc0aad342c09c8d01c07bc497c06a3f94c05b6139c047c27ec000232dbffec577bfd866efbfa099aabf9f4a40bf9a88d3bf6e1062bf6ba5fcbf6b2baebf55ebf3bf51482dbf4c849dbf2e94b3be642bab
  | 7, 18 => 0xd130158dd1012d1bd0d9e56ad0d19668d0cfb8d0d064c7a3d0563805d02fd559d02833bad0100f4bcfed7128cfcce651cfc159bbcfb91ec9cf304b41cf007eb0cefcf6b9cee74e3ace860bb7ce2a00c4ce143b7dcdf4cdc0cdd1fc9ccd97494dcd8e717ccd8a2246cd88ff95cd679067cd3d5fe9cd2dcdf1cd2b12f3cd2a2ddccd274301cd12eb77ccd76c62ccc34049cc9ce5a2cc88d239cc3e4f03cbcd89eecb9b6140cb82671bcb66181bcb64243acb214f4fca6ad993c9e74de4c9dbe0cfc9da876dc94813a0c945605bc92452bec91bed65c90df1b9c8d9030bc8c84686c8af9a56c8755623c861f688c83e3575c838947ac820d431c81e1634c7adb006
  | 7, 19 => 0xdc198727dc02a276dbef145fdb8828b0db6cb036db4036e2db035bcfdae8fa02dad2c205daa84752da208f12d9ec8cf9d9c529f5d972d370d969bdaed944bbf7d92f797bd8fd944dd8c02ba6d8b3a6c1d86c86d8d8034276d7f715ffd74fbb92d74b9fccd7377236d72631afd71006a7d6ecf6dfd6e6c563d6e66c72d68ad725d682427ad64c5e49d633f60ad615db57d600bbaed5fe0f03d5f4d95dd5d1d8d7d582a74bd5669d3bd517a3b0d4cc00b5d4b36f30d4a27a0dd4a25d6ad43ee6d4d40d082cd3e51f19d39c51fed3984e2ad32725d8d323907bd2c617f7d240b5b8d23122e5d2218c4dd1f2a976d1f036bad1e85b86d1b12bfdd1a9ac6fd17678ae
  | 7, 20 => 0xe772088ce76805c1e758663ce73c13c8e735b29ae7241447e6fbda0de6cf6a2be668c321e619fd63e603d098e6036a68e5fdd998e5eb0704e5d3c32de5c35f4fe5ae36e0e5947c78e592816be51bf545e4cb9d88e485ba91e40d0bf6e3fe676ce3f062c0e3d9d697e38b623be37f76d6e356e414e3540c96e3240b5ce2ecde1be2c0d0dee2646d41e243d4c0e2326e0de1e899f6e1df7134e182e072e1693461e13de105e12bb335e123dac1e10faff6e0ad0c15e0753ed0e02ea024e01c9ac7dfc005fcdf7e4a35df358e02deea97d0de5a3219de50faa1de1776d9de096a95dda7b50cdda2ff2fdd8c6fafdd61ac73dd455094dc9f5b07dc3e8f5edc3351e5
  | 7, 21 => 0xf0af8180f09dda25f092b589f08b36edf0804fb8f0759afdf007e2e5eed2b9b3eec41471ee5d2287ee5c41c7ee545ea6ee0f2c2aedceb31bedc8dd90edb5ee6dedb4ffc6edb1d2a7ed8a5f49ed784389ed4a3ecaecc85af6ecb0f16cec5b0c38ec4ee1c8ec4e636debcdba36ebc656c8eba62559eb9773f1eb8497c7eb8441e4eb7c2e94eb7388ebeb6cff7feb502601eb477ce2eb3c8130eaf38a52eae5d354ead7139aead19e9beab89a10eab87239ea883f74ea86bbdde9d6bf0ce9d2a346e9c7d1f7e9ba4ae3e95de944e8d515bce8bdf12de8b9d05fe8b96856e8aaa14ae88dc7cce88adf22e87bdcd7e7f9ecdfe7ed8c62e7d186bee7ce666ee776c717
  | 7, 22 => 0xf8652d4af85763bff84907b6f7f60feef7aedcd5f7ae3510f79fce03f798801bf7958be8f766e720f72cb833f702fcf0f6ea807df6e335e7f698a31df6685a38f64e45d9f5ef30d3f5edb246f5aa601df5603df3f53c2b1cf53ae9b1f4dc82a0f4d944e9f4cad83af4c72f4ef4a87c20f4a67251f4a16f80f494a606f48dc47df481db33f47c8197f3e928d1f3d87f7ff3d57e77f3c09ea2f3a0b23af383f695f3667e36f35513bef342bbfbf33ec79ef2fc3cbbf2f00546f2cf0fadf2c69273f29ddfbef2967310f264f621f2467e6df23ccafbf21c923ff1fdc921f1f7d9c2f1ee5b8bf1e4141cf180fe26f1378f9cf12f6228f0cbc6f1f0c94cbff0befecf
  | 7, 23 => 0xffd52eb8ffc34869ff797c13ff5f3e72fef2d90efe955d54fe399fe7fe204b9ffdd85e3dfdcf3e09fdac0e7dfd9c6aa0fd85953bfd82303efd5aec58fd576461fd44abd8fd0886c5fd00ea34fc792c06fc6db308fc699d43fc5978d2fc23788dfc09642efbc6e395fbc1fe0ffbbbc07bfbaa49f4fb44f4a7fb160008fb0291e7faf3cfb5faa06856fa824da3fa63eaaefa2f5512fa2780ecfa16eee0f992519bf98415fcf97bbcf7f968ac25f91d0ef5f8e4b3acf8aa079bf88a6de2
  | 8, 0 => 0xfc3b1df0f5790440f3fa5900f0eb80d0ebf39420ebc67fb0dcb36fc0dadfa5a0d4b7f020d3268a60cf90b1c0cd5cba30c773f860c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109c00ece09b19a3509362f25090539cd08f35af2089092cb0833f08107c4f17b078c2302074f616d072f7f9a069910f8068a022604d9263804c06354039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d03025d084f02364b0c02211b0c0207384501dbcf080149a9e5012c952501203cb5011ae94c00ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x1d6cc1251d29cf891cf51ab41cca14431cb620801c4f9d401c429a3b1bfa5e071b7a5e6c1afe2ed51ac0a6871a8a871e1a69146e1a468bb519f1e19919d9378519cec22119adf713191da05119056fde18f6971718d249fc17e236e617beeb92179e92531795e897176750a917483212172f836416bebe4f168f19c116410bfc15ecdf7b15c9f8f41526407d151fd8b114e4c63814a557e0143b447a13e03d4013d5d67113b9b29913a62290139e092c1398ef50137f559c137eadc713741cbf1344524f13172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b10cf47f71081f41a100ddd37100673930fd78a7a
  | 8, 2 => 0x2e5ad0f42e4d59812de250752dc2dfc42da4c5112d8ab2772d85324f2d194d4a2ca68d6a2c54b4db2c07c3d52b7606152b61d0852b1fd4852b18875c2adb030f2a92cbe42a709c152a56ef152a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2299e18fb292cd5a028e43b1e28d3e30728d33cda28c93b4a285ea28a27fb74ab27e9a6bc27b71d74279ef90527700177264ef7d7263c19f42629e4ba2617efd5261184d22603f20d25b8ea7e254a64ef25050bbd24582c842406283b23d4433c239cfdf32337f35b224ab5592240676921973671211ed87820e76f1520d53b2f20d44a15209f67772073dbac1f6c42e51f598dcd1f1de2f31da0ad9c
  | 8, 3 => 0x404bf1993f6bf1183f3c68383f2081f13ea9d6383e8e344a3e70b6583e110dca3dd5d1c13d79f0be3d4653de3cecc7523caadeff3c5a87423bef7fd43b6409d33ac240543ab9038339c157c739a231d3394fb8b4392c4c5d38e1339038b5980338334b8d379bce5137933a5537839df33758d8c136c21e2336b8da2f36703f8936650291360b263135d682b23570ed58351f28e73517af4534f24128342fa7293415ef49340a2dc33380ffa732f7a626326090e2321af59831e4c1ee31cf51d531a90883316461b03152d1b930f8a76830ef0df930dfb2f830be633530672346304d10ac2fa0f73f2f2a78582f0cf3a02efa42272ee480802ecb0af82e816181
  | 8, 4 => 0x4ee79c974ea4dd984df743f24ddd2f934d8b8bdc4d54562f4d1f0d0a4c976bcf4c5619084c197ce34beff0934b8bd0864b7de2204b68370a4b4f885c4a91f7fa4a3e12424982a83a493fdda948ecdfec48c49ed048be4be24881287348729a87485d335648262bfc47aa8650479eb2bf4747e7a84732c7a14729fcca4719203d467d24f346710d20466ebc01465f8381462e36a1462a81b7460f732745ec0c41454ab35b451c491b44cc331244a1f9124464ac9d44474d2343baff444328eb0143193243431145a44273a13c426ce242423aaae8422334834210a9cf41ce8a6741bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374404f1c0b
  | 8, 5 => 0x5d2251fb5d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c6d87de5c4f4d0e5c2fe5c95c09abb45be9bf4c5bc117205b9c324c5b642e405b104e755b03cc9f5abc8ed05ab837c45aaf22835a85d80d5a718fc25a659f515a3189ca596d879458afec955843cc1457fc45db5709eed657071c3856fbbfa656e8bb2356e4d51856cab36256bc14ea55ca6f1f55802c59555817c9551c322b54faa4b654c402305497707f547a381d53af9a6d53a138d5536d36bc52f4ce4052da947052c74340529774c25288adbf5259d3f651e8ca4851b693ab5146eedb5024b8534ff417044fd860234fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54f18773d4ef8d9b4
  | 8, 6 => 0x6be59fe46bdfc9916bc50eb06ba28d866b6945db6aad1ab56aa615616a49ed7c69a020e96990f250698745fb692341af6905f1de68d49d9f68cac95767f4ec4c67c38335670c27f966a00faf668492776633c4bb65a3f96a65a07173658d4dec6589e6d065386bc5650d018564f452d764bf7039649c97a1648b31c7640b0b2163edca6b63e0daa36379968f632cf89862f571bb62e4a8246256236e623d59bb61ea5a3f61c4ca0961aab76f619d587e6182ff0961437d3a611f4c95610435b360de9ed75ffebdc45fe8db155faa0f485f42f66a5f0070025ee1b02f5ed814615ec4e5225ec0a0d45e76f40d5e46c38d5e10b92b5df314645d7a95f95d2578a0
  | 8, 7 => 0x79eac4a4799058d5796de2c778bbf1df789c2ad678684b4e781bbe8877e702e177cf2def7761408c7703944876f5200b76c6f065769239d8768099a47656ba3b763302ef7610422375ae762f75a3384475846a72757993917546e97a74b531aa744b2fc67433b9e77432ac4a7404923073f5bfea73f2d57473effae773d6544573c806ee739aba4d72f0848b723112c2716e180b712eded37124643070c409cc709f29e0709007b36ffb47d66ff842d26fe72bac6efb5b9c6ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d9071996d7021b16d4e497e6d0443e06ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c
  | 8, 8 => 0x863e8dca863dcb3485e9baae85d2e5c4852a6cca84bd328384a4eb09848e733984833e2e846c584a84554d6183f51b858379858d836bd5b08335bccb82912c538269d182823aeeab81825f1680f8674380bf2f2980761e00805cdfa18059a252800163fe7fd0a08c7f7890767f4e6f717f3218677f07cb617ed6088b7eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17ddf8e827dbe67387d7af2fe7cd1c3137cacc4a47c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47aa961167a915ed17a7d51517a72d5957a4a86af7a0189a879f7875079eed83c
  | 8, 9 => 0x973ed5bb972cc7c8971b78fa971576b396bfd52d95a5e402943c37c09415222e93ef512a93ed392e936e5d7d93676f2d92e0a5cc92b76c1d925f47ca924c0e4492271bc392251e76916cbbed913f15cc913ca0a89132947790bdf75290bb5efa904481bd9016997d8fd5b8278f9deae28f7e85b78ed83cbc8e51afca8dbb17a38d8d8c8c8d7d2b808d7050208cf9d90f8cf5db518ca131358ca08ee28bfe1f158bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38ac9c9408abc432d8a80765f8a59084f8a31c075896abc1d891d8b73890870db89002969887fc3178836d17687b9792f878f7c00878bfb77873abcfc873a7812872eb1a7869920c38679d8ee
  | 8, 10 => 0xa6762c30a641cd3da6132c8fa5b90342a5979a20a5131d6fa443ceb6a408e3d7a3bc95ada390573ea2dc573ea2856c09a230c1eda22ad984a1f93924a1817081a1227608a11191f4a0cdf1f5a0580e3aa01ea3699fe86e8d9fdffdca9fabd1cf9f7083209ea809f79e7fde839e57715f9e3da5289e2ebeaa9ddc40279dd2a47e9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79d31aa1e9cf9dcd99cc887c49c8387569c702a6a9c2db8489bccdcfc9b3bcf879b2729919af4a6149ac5a49b9a412a469a24df759a1f04419a1ae87b99f3538199ef25fd99e605dd9980045f99563c299953801d98c4220c98a02c339856c76d980b9786977ecc11
  | 8, 11 => 0xb6ad522db54ee1f2b5416367b4cd11d0b3f98d29b3a73663b398956eb38e477eb38bd90ab36f1e86b34f9867b3294770b2eae545b2840b19b270e6dfb1b9b89cb1935d20b1902a73b1835a13b12b8a76b0ba412eafe6373aafb0ccd5aedf1bd4ae9e95c5ae42d19aadeac070adba9d43adb40031ad414d38ad3efc7bac857047ac6a2aeaac0707d9ac040c56ac03c689abdc3790aba938e9aba72f48ab8d39dcab623f55ab5143c1aaf8f363aaab0016aa8f5ebaaa83b7faaa3c91deaa179779a9dcb0daa9c4022ca9a9ef92a9167427a8d2b317a87d0737a854886da850758ba8249728a7d6ccb2a7b45779a7451c10a7325707a707e295a6c36e48a69ea38a
  | 8, 12 => 0xc6d9260ec6b13515c666052ec665ab70c61b6dcdc5af4d4cc5abd254c56e85b2c4fea445c4c3a943c401c7bcc397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc249bed2c23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c174ce48c1162fb5c0b1d38bc0acaabbc05ae385c01f313fbf6ba5fcbeb27013be9151c1be46a967be3cff8dbe33af47be137c31bdadf2e6bd29a123bceb6dddbca947c7bca839f7bca76cc7bc61b383bbe65413bb57e24fbaf6b536ba84f501ba7e2584ba6412eaba5dd02cba304ae5b94a71c2b91fb8a3b91bb9acb917cd8fb8a6039ab87c35b6b7f3667ab777c4cfb7304f88b6e81122b6c6f64cb6b87180
  | 8, 13 => 0xd4f91132d4f48d21d4950c5cd46d5c29d4029aa7d3c19d67d3803890d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd1f2a976d1bae1c4d170931fd14d2c02d134612bd0cad57cd0a58c92cfa4cb5dcf7e006acf304b41cf2bfc21cf1e1ca8cee4c0d7ce8acdcdce791111cdfdc547cd75390ecd3d5fe9cd221a8ccd12eb77cd087d4bccf611f9cbf8a2e1cbf453a8cbc2a3a1cb9ed109cb64243acb56f0a8cb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944ca247a61c9819739c95ae30ec93813c2c9317ce4c8ddcc02c88e04d1c8755623c871ab81c8281008c8056c20c7bf2e41c7b2b977c78ef939c74fc98cc749d4ec
  | 8, 14 => 0xe4ee52bee48b24f7e3e7eb29e3db6be9e3c899bae2b31bb3e2699555e1daa23be1693461e152439de145aa89e1063b85e052c65fdffc3c88dff6d8e6dfdf8bdfdfb9ecf3df995cf2df7e4a35df752a01df632782df333469df3041e7df14aed6deea97d0ded08536dec9a6b6de979f3fde8fe568de2301cdddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc6d9039db9cc1d4db22e5a3db1f1e4fdb1011a3dadfddefda67937eda3e4308da3bba91d9d7a6ccd9ab3204d980a4dad92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d70629ebd6d9413cd6d774dfd64c5e49d5d1d8d7d5a17579d58cc4afd56e1b5dd54d50f2d4faffb6
  | 8, 15 => 0xf3a764faf3481209f2d80fa1f2d2750bf2b86089f2721ab8f2301733f1b3c92ff16dda4df1585dc2f1551f9cf11ca230f0fd7c3cf0ed0e96f0e506c5f0ca0198f0c94cbff09436ceef8f5aa1ef602a22ef56e089ef463ff4ef3c85c6eee682d4ee9ef714ee43f5cfee2ab061ed4cb68ced407379ec49cb77ec02065ceb9a0147eb9773f1eb6e52dfeb629153ea1cb7a9e9c11186e9b0e5b2e9ac4e8ae98519f3e955a311e8d515bce8a0331ee857eb01e815afe5e7b46f4be7ab06f8e7a23e5ee7919837e75a5974e7484ecae6c9add1e6b6c017e682d354e646e807e60659a2e5b9d19ce5b3348ae5947c78e548998ee5439b84e5427ecae4fa4eb6e4f1973b
  | 8, 16 => 0xff4ee851fef2d90efea82cddfe1aa226fe02d276fdcbb131fdae81a5fd23babefcfd74c7fc959272fc566e63fc481500fc278b8cfbd7cab9fbb7c077fba678c4fba4bd59fb97cd91fb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efac7f7bafa8ae9a3fa615c89fa3b72c5f9cf5244f98822def98415fcf9652d57f886cad6f8213c27f7e6f7f4f7705476f6b1a46cf5fca222f5d284e5f589f083f50052a3f4ea3e47f4e5aef1f4a87c20f43ab31cf4063ffcf3f7ad9d
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae823aeeab7f7890767be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000cccc000000000000f0f00000f0f00000f0f00000f0f0000088888888888888888888888888888888fff0ff0000000000fff0ff0000000000f8f88888f8f88888f8f88888f8f88888cccc0000cccc0000cccc0000cccc0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000fff0ff00f0f00000fff0ff00f0f00000c8c88888c8c88888c8c88888c8c88888cccccc00cccc0000cccccc00cccc0000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffff00000000000000000000ff00ff0000000000ff00ff0000000000
  | 0, 2 => 0xffffffffffff00000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0aaaaaa00aaaa0000aaaaaa00aaaa0000f0f0f0f0f0f0f0f0c0c0c0c000000000fff0ff00fff0ff00fff0ff00fff0ff00ffffffff00000000ffffffff00000000
  | 0, 3 => 0xfcfc0000fcfc0000cccc0000cccc0000cccccccccccccccccccccccc00000000a8a88888a8a88888a8a88888a8a8888800000000ffffffff00000000ffffffffff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000
  | 0, 4 => 0xffff0000ffff0000cccc0000cccc0000f0f00000f0f00000c0c00000c0c00000ff00ff0088008800ff00ff0088008800cccccccc00000000cccccccc000000007777777777777777777777777777777733333333cccccccc33333333cccccccca8a8a8a8a8a8a8a88888888888888888cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 5 => 0xff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f00000f0f0f0f000000000cccc0000cccc0000ccccccccccccccccffff0000ffff0000eeee0000eeee00000000000000000000ffffffffffffffff
  | 0, 6 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc000055555555555555555555555555555555cccc8888cccc8888cccc8888cccc8888aaaa0000aaaa0000aaaa0000aaaa0000ffffffff00000000cccccccc00000000ff00ff0000ff00ffff00ff0000ff00fffcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 7 => 0xaa88aa8888888888aa88aa88888888883333cccc3333cccc3333cccc3333cccc37377777373777773737777737377777a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a588888888888888888888888800000000ffffff00ffff0000ffffff00ffff0000ff00ff0000000000cc00cc0000000000f0f08080f0f08080f0f08080f0f08080
  | 0, 8 => 0xffff0000ffff00000000ffff0000ffffaaaa0000aaaa0000aaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f000000000000033333333333333333333333333333333fafa0000fafa0000fafa0000fafa0000ff00ff00ff00ff00aa00aa00aa00aa00aa55aa55aa55aa55aa55aa55aa55aa55ffffffff00000000eeeeeeee00000000
  | 0, 9 => 0xfcfcfcfcfcfcfcfc000000000000000000000000ffffffff33333333fffffffff0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaaaa88888888aaaaaaaa88888888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aaaa8888aaaa8888aaaa8888aaaa8888
  | 0, 10 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffccffcc00000000ffccffcc00000000cc00cc00cc00cc00cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f33333333ffffffff33333333ffffffff
  | 0, 11 => 0xfafafafafafafafa0000000000000000333333333333333333333333fffffffffff0fff000000000fff0fff000000000f0f0f000f0f0f000f0f0f000f0f0f000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffcccccccc00000000aaaaaaaa55555555aaaaaaaa55555555
  | 0, 12 => 0xcccc3333cccc3333cccc3333cccc33330000ffffffff00000000ffffffff0000ffffffffffffffffffff000000000000ffff0000ffff00000000000000000000ffccffcc00000000cccccccc00000000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 13 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffff0000ffff0000c0c00000c0c00000cccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa000000000f0fffff0f0fffff0f0fffff0f0fffff0000ffff0000ffff0000ffff0000ffff
  | 0, 14 => 0xfafaaaaafafaaaaafafaaaaafafaaaaa0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fffffff0000000000ffffff0000000000ff000000ff000000ff000000ff000000ffffff00ffffff00000000000000000000ff00ffffffffff00ff00ffffffffffc0c0c0c000000000c0c0c0c000000000f0f00000f0f00000f0f0000000000000
  | 0, 15 => 0xffff0000ffff0000ffff0000ff000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0000f00ffffffffff000f00ffffffffffff00ff00ff00ff0000ff00ff00ff00ffaaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc3333333333333333ffff0000ffff0000f0f0000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0000ffff0000ffff3333ffff3333ffff3333ffff3333ffff3333ffff3333ffffffffffffffffffffcccc0000cccc0000cccccccc33333333cccccccc333333333333333333333333cccccccccccccccc99999999999999999999999999999999
  | 1, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0fffffffffaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffff0000000000000000ffffffffcccccccccc00cc00cccccccccc00cc00eeeeeeee00000000eeeeeeee00000000ffffffff00000000ffff000000000000cccc000000000000cccc000000000000cccccccccccccccccccccccccc00cc00
  | 1, 2 => 0xf8f80000f8f80000f8f80000f8f80000cccccc00cccccc00cccccc00cccccc00ff00ff00aa00aa00ff00ff00aa00aa00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0cccccccc88888888cccccccc00000000f0f0f0f0f0f0f0f0c0c00000c0c000000000ffff0000ffff0000ffffffffffffff0000ffff0000ffff0000ffff0000ff
  | 1, 3 => 0xf0f0f0f0f0f0f0f00000000000000000ffffffffffffffffccccccccccccccccffffffffffffffffffffffff00000000aaaa5555aaaa5555aaaa5555aaaa5555cccccccccccc0000cccccccc00000000eeee0000eeee0000eeee0000eeee00000000ffff0000ffffffff0000ffff0000c8c80000c8c80000c8c80000c8c80000
  | 1, 4 => 0xfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ff00ff00f0000000ff00ff00f0000000cccccccccccc8888cccccccccccc8888ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000cccccccccccccccccccccc00cccccc00fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 5 => 0xffff0000ffff0000f0f00000f0f00000ff00ff00ffffffffff00ff00ffffffff000000000000ffffffffffffffffffff44444444444444444444444444444444fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffffffaaffffffaa0000000000000000
  | 1, 6 => 0x33333333333300003333333333330000ffffffff00330033ffffffff00330033eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeebbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbf0f0fffff0f0fffff0f0fffff0f0ffffffffff00ffffff00ffffff00ffffff00ffffff00ff00ff00ffffff00ff00ff00ffffcc00ffffcc00ffffcc00ffffcc00
  | 1, 7 => 0xff00ff0000000000ffffffff0000000000000000ffccffcc00000000ffccffccffccffccffccffccffccffccffccffccccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ffffffffffff0000ffffffffffff0000fafafafafafafafaaaaaaaaaaaaaaaaa8888aaaa8888aaaa8888aaaa8888aaaa
  | 1, 8 => 0xffffffff00000000ffffffff00ff00ffffffffff00000000ffff3333ffff3333ffff3333ffff3333f0f0fff0f0f0fff0f0f0fff0f0f0fff00000ffff0000ffffffffffffffffffff0000cccc0000cccc0000cccc0000ccccf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 9 => 0x2222222222222222222222222222222200ff00ff00ff00ff00aa00aa00aa00aa000f00ff000f00ff000f00ff000f00fffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffccccccccffffffffccccccccffccffccffccffccccccccccccccccccf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffffffffffffffff000000000000ffff
  | 1, 10 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0505ffff0505ffff0505ffff0505ffffaaaaffffaaaaffffaaaaffffaaaaffffffcc00000000ffffffcc00000000cccccccccccccccccccc8888cccc8888ccccffffccccffffccccffffccccffff0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 11 => 0xfffffffffffffffff0f0f0f000000000ffffffffffffffffffff0000ffff000000000000fffffffffffffffffffffffffcfcfcfcfcfcfcfccccccccccccccccc00ff00ff0000000000ff00ff00000000bbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 12 => 0xf0f00000f0f00000f0f00000f0f0ffffffffff00ff00ffffffffff00ff0003030303030303033333333333333333fffff0f0fffff0f00000000000000000fffff0f0fffff0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000ffff0000fafa0000ffff0000fafa0000ff00ff00ffffff00ff00ff00ffffff00
  | 1, 13 => 0xffcc0000ffcc0000ffcc0000ffcc000000000000f0f0f0f000000000f0f0f0f0ffc0ffc000000000ffc0ffc00000000000000000ffffffff00000000ccccccccffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000f000fffffffff000f000ffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 14 => 0xffff0000ffff0000000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffccccffffccccffffccccffffccccffffffffaaaaaaaaffffffffaaaaaaaa55554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f005050505050505050505050505050505
  | 1, 15 => 0xff000000ffffffffffffffffff303030303030303030303030303030300f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa0f0f00000f0f00000f0f00000f0f0000ffff0000ffff0000fff00000fff00000ccccccccddddddddccccccccdddddddd
  | 2, 0 => 0xff00ff00ff00fffffffffffafafafa0000000000000000ccccccc0ccccccc0ccccccc0ccccccc0ff00ff00f000f000ff00ff00f000f000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa0011111111111111111111111111111111ccccccccccccccccccc0ccc0ccc0ccc0
  | 2, 1 => 0xcccc8888cccc0000cccc8888cccc00005555555555555555550055005500550000005555000055550000555500005555ffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f33333333333333333ccccccccccccccccccccccccc0c0c0c0f0f03030f0f03030f0f03030f0f03030
  | 2, 2 => 0xffffffffffffffff3333333333333333ff00ff00ff00ffffff00ff00ff00ffffccccccccccccccccc8c8c8c8c8c8c8c80f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cbabababababababababababababababa03030303030303030303030303030303cccc0000cccc00000000000000000000
  | 2, 3 => 0xfcfc0000fcfc0000fcfc0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcc8c8c8c888888888c8c8c8c888888888ccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000000000ffffffff33333333ffffffff33333333
  | 2, 4 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff0000000000000000000000005555555555555555fffffffff0f0f0f0ffffffff00000000ffff0000ffff0000ffff0000aaaa0000fcfc0000fcfc0000f0f00000f0f00000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000
  | 2, 5 => 0xf0f0fafaf0f0fafaf0f0fafaf0f0fafa0000fafa0000fafa0000fafa0000fafaffff0000ffff0000ffff0000f0f00000ccccccccffffffffccccccccffffffff00003333000033330000333300003333ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000ffff0000ffff0000fcfc0000fcfc0000
  | 2, 6 => 0xfffc0000fffc0000fffc0000fffc000033333300333333003333330033333300fffffffffffffffff0f00000f0f00000cccccccccccccccccccccccc888888883333333333333333ffffffffffffffffc0c00000c0c00000c0c00000c0c00000ff00ff00ff00ff00ff55ff55ff55ff55fafafafafafafafafafafafafafafafa
  | 2, 7 => 0xff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffff000f000fffffffff000f000fff00ff00ffccffccff00ff00ffccffccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000ffffffffffffffff00000000ffffffff
  | 2, 8 => 0x33330000333300003333000033330000ffffffff00000000ffccffcc00000000cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd333333333333ffff333333333333ffff00000000cccccccc00000000cccccccc0303ffff0303ffff0303ffff0303ffff00000000000000003333333333333333ffeeffee00000000ffeeffee00000000
  | 2, 9 => 0xfff0fff000000000fff0fff0bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cccccccccccccc00cccccccccccccc00ffff0000ffff0000ffffffffffffffffffffff00ffffff00ffff0000ffff000055555555555555554444444444444444
  | 2, 10 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f00ffccffccff00ff00ffccffccff00ff00ccccccffccccccffccccccffccccccfffffafffa00000000fffafffa00000000ffaa0000ffaa0000ffaa0000ffaa0000000000000000000000000000ffffffff
  | 2, 11 => 0x333322223333222233332222333322228888888888888888aaaaaaaaaaaaaaaaffffffff00000000ffffaaaa000000005555555555550000555555555555000000000f0f00000f0f00000f0f00000f0f8888888888888888ccccccccccccccccc8c8c8c8c8c8c8c88888888888888888ffffccccffffcccccccccccccccccccc
  | 2, 12 => 0xccccccccfcfcfcfcccccccccfcfcfcfcffffffff000000ffffffffff000000ffff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff0303fffafffafffafffa0000000000000000ffff0000ffff0000ff000000ff000000f0f0f000f0f00000f0f0f000f0f0000033333333000000003333333300000000
  | 2, 13 => 0xf0ff00fff0ff00fff0ff00fff0ff00fff8f8f8f8f8f8f8f88888888888888888ccccc8c8ccccc8c8ccccc8c8ccccc8c800ff00ff00cc00cc00ff00ff00cc00cc888888008888880088888800888888000000000000000000ffff0000ffff0000ff00ff00fff0fff0ff00ff00fff0fff0ffffffffffffffff000000ff000000ff
  | 2, 14 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0fff0f0f0fff0f0f0fff0f0f0ffcccc8800cccc8800cccc8800cccc8800ffffffffffffaaaa0000000000000000ffffffffccccccccffffffff0000000088888888888800008888888888880000ff00ff00ff55ff55ff00ff00ff55ff55ffffffccffffffcc0000000000000000
  | 2, 15 => 0xcccccccccccccccc00ff00ff00aa00aa00ff00ff00aa00aaf0f00000f0f0f0f0f0f00000f0f0f0f037373737373737373737373737373737ffff0000ffff0000ffff0f0fffff0f0fddddddddddddddddccccccccccccccccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 3, 0 => 0xffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555ffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffffffffcccc0000ffffffffcccc0000ffaaffaaffaaffaa0000000000000000ffff8888ffff8888ffff8888ffff8888
  | 3, 1 => 0xfffa0000fffa0000fffa0000fffa0000ccccccccc0c0c0c0ccccccccc0c0c0c0f0f00000f0f00000f0f0f0f0f0f0f0f0ffccffccccccccccffccffccccccccccffff0000ff000000ffff0000ff000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000cccc0000ffff0000cccc0000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 3, 2 => 0xaaaa0000aaaa0000aaaa0000aaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaffffffffcccccccc000000000000000033337777333377773333777733337777cccccccc88880000cccccccc88880000ff00ff00ffffffffff00ff00ff00ff00
  | 3, 3 => 0x333333337777777733333333777777770f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c32323232323232323232323232323232cccccc88cccccc88cccccc88cccccc8800ff00ff00f000f000ff00ff00f000f0ffffffffccccccccccccccccccccccccffccff0000000000ffccff000000000000330033003300330033003300330033
  | 3, 4 => 0xf0f0fffff0f0f0f0f0f0fffff0f0f0f0f5f55555f5f55555f5f55555f5f55555ffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffffffffff0000ffff0000ffff0000fffcfffc00000000fffcfffc00000000ffffffffffffffffc0c0c0c0c0c0c0c0ffffffffffffffffffffffffff00ff00
  | 3, 5 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55445544554455445544554455445544ccccddddccccddddccccddddccccddddaaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ff00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0ccccccccc8c8c8c8ccccccccc8c8c8c8
  | 3, 6 => 0xfffffff0fffffff00000000000000000aaaaffffaaaaffffaaaaffffaaaafffffcfcccccfcfcccccfcfcccccfcfcccccffffffff00000000f0f0f0f000000000cccccccccc88cc88cccccccccc88cc88fff0fff0f0f0f0f0fff0fff0f0f0f0f00000000055555555000000005555555500000000ffffff0000000000ffffff00
  | 3, 7 => 0xfefe0000fefe0000fefe0000fefe0000ffffaaaa00000000ffffaaaa00000000ff00ff0033003300ff00ff0033003300ffffffff00000000ffffcccc00000000cccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 8 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00330033ffffffff00330033ffffffffffffffaa00000000ffffffaa00000000000f000f000f000f000f000f000f000fff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffffff00000000fafafafa00000000
  | 3, 9 => 0x5055555050555550505555505055555ffff0000aaaa0000ffff0000aaaa0000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000000000ffffffffff000000ffffffffffffffffffaaaaaaaaffffffff00000000fafafafa00000000fafafafa00000000
  | 3, 10 => 0xff00ff000000ff00ff00ff000000ff00aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00ff008800880088008800f0f0f0f0f0f0f0f0f0f0f0f0ffffffff0000ffffffffffff0000ffffffffffff555555555555555555555555000000000505ffff0505ffff0505ffff0505ffff
  | 3, 11 => 0x33333333222222223333333322222222fffcfffcfffcfffc0000000000000000ffffcccc00000000ffffcccc00000000ffffffffffffff00000000000000000055555555444444445555555544444444ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00fffffffffcfcfcfc0000000000000000
  | 3, 12 => 0x54545454545454545454545454545454333333333333333333333333000000000000000000000000ffffff00ffffff0000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fcccc888888888888cccc888888888888ff00ff0000000000ff00ff00ff00ff0000ff00ff00ff00ff00cc00cc00cc00cc
  | 3, 13 => 0xffffff00ffffff00ff00ff00ff00ff00fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f00000000000000000333333330000000033333333ccccccccccccccccfffffffffffffffff0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 3, 14 => 0xff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000fff00000fff00000fff00000fff00000333333ff333333ff333333ff333333ff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ffabababababababababababababababab
  | 3, 15 => 0x550055005500550055005500550055fafa0000fafa0000f0f00000f0f000000000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000ffff0000ffff0000fafa0000fafa00000000ffff0000ffff0000ffff00000000ff00ff00ffaaffaaff00ff00ffaaffaa
  | 4, 0 => 0x33333333333333330000000000000000ffffccccffff0000ffffccccffff0000ff00ff00ff0fff0fff00ff00ff0fff0ff0f0f0f0f000f000f0f0f0f0f000f0000000000000000000ffffffffffff00000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0aff00ff00ff33ff33ff00ff00ff33ff33ffff0000ffff0000aaaa0000aaaa0000
  | 4, 1 => 0xffffffff00000000ffffffffffffffffaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555500555555005555550055555500aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0aafaaafaaafaaafaaafaaafaaafaaafabbaabbaabbaabbaabbaabbaabbaabbaa00000000ff00ff0000000000ff00ff00
  | 4, 2 => 0xffffffff00000000ff00ff0000000000eecceecceecceecceecceecceecceeccffffffffaaaaaaaa0000000000000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff
  | 4, 3 => 0xffccffccffccffcc0000000000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccc
  | 4, 4 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffff000000ffffffffff0000000f0f0f0f000000000f0f0f0f0000000055555555555555550000000000000000faaafaaafaaafaaafaaafaaafaaafaaa
  | 4, 5 => 0xffffffffffffffff8888888888888888ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff0000ff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000ffccccccffccccccffccccccffcccccc
  | 4, 6 => 0xffffccccffffccccffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000
  | 4, 7 => 0xffffffffff00ff000000000000000000ffffffffffffffffff000000ff00000000aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 4, 8 => 0xf0f0f0f0f0f0f0f000000000000000000ff000000ff000000ff000000ff0000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 4, 9 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaaffffffffff00ff00ffffffff00000000eeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 4, 10 => 0xfffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaa00cc00cc00cc00cc00cc00cc00cc00ccffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfc
  | 4, 11 => 0xffffaaaaffffaaaaffff0000ffff0000fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 4, 12 => 0xffffffffffffffffaa00aa00aa00aa00ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffaaffaaffaaffaaff00ff00ff00ff00
  | 4, 13 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0ececececececececececececececececfffffffffffffffffffff0f0fffff0f05555555500000000555555550000000055550000555500005555000055550000ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 4, 14 => 0xffff0000f0f00000ffff0000f0f00000faf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 4, 15 => 0xffaaff00ffaaff00ffaaff00ffaaff000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffaaffaaffaaffaaaaaaaaaaaaaaaaaa55005500550055005500550055005500
  | 5, 0 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0f0f0f0f0fffff0f0f0f0f0f00f000f000f000f000f000f000f000f00ffffffffffffffffa0a0a0a0a0a0a0a0ffffffff00000000aaaaaaaa00000000fffffffffffffffff000f000f000f000cccccccc000000000000000000000000
  | 5, 1 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000ffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeeccccccccccccccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
  | 5, 2 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc02004004
  | 5, 0, 0 => 0xf00c0202c00500c0502c1300140f02012010005040110080100141003c0e03400500c050300a0014030140b028095020070180400140301401010005
  | 6, 0, 0 => 0x400f0542601000603c2501c2401000603c0801c2408c00603c1501c0a088006040150140b04c0060581501c1e0281a60401501c1f0840060400f01c200280060401501c1f01000603c0801c1e028006040150140107400603c150140d0700060581b01c0b0281a60641801c0b028176058080140b0280060400f05414010006
  | 6, 0, 1 => 0x3c080141e0280060580801c0b0d400604015014340cc006058080b00b028006054050c80102800603c3101c0b02800604015008070040060400f054070340060203001c2402800603c0301c0b0280060400f0bc2e0282d603c150b01e0281a603c080ac0b0280060a010054050a80a60401501c290100060a0100540709c046
  | 6, 0, 2 => 0x3c0801c240fc00603c080b00b0d400603c1501c320100060401501c0a0f80060580801c1e0280060400f054070f40060400f0540b0f000603c0801c1e0ec0060e8030140b02800603c070c839010006040150e0010100060640801c0b0281760581501c0b0dc1a6040080140b04c0060641501c360281760400709c2f010006
  | 6, 0, 3 => 0x3c0802c120280060401501c0b0284760640801c0b0280960a00f0200709004604015008050040060400f0202e0100060a0100540502c46603c150b00b0dc1a603c081140b0280060580801c0a1100060400f020070340060400f0440202c0060404301c0b1080060400f01c0b10400603c1501c400100060540500404070006
  | 6, 0, 4 => 0x401510c0703400603c0801c320100060400f054050f400603c151440b028006040050042f02800603c0801c0414000603c1501c320284f603c080b00a11000603c1501c0413800603c0801c1e0d40060400f0544d01000603c0801c24130006040150c04b1280060401512401120006040150140112000603c080b01e028006
  | 6, 0, 5 => 0x3c5a01c2401000603c0801c590282d603c1501c0b1600060a00f0202c02c0a603c080b00b0dc0060400f0542e08c00615c0f0540702c0a60400f1580b02800603c0301c0b0d40060400f0200503400603c5501c5414c00603c0801c241280060401509c0414800603c15014320100060a0160200702c0a60580801c0b0dc006
  | 6, 0, 6 => 0xa00f020070780a60400f0b80418000603c0801c1e0dc0060400f054621840060400f01c0d1800060401510c0503400604011014010100060400f01c0b1085f603c0801c0a17800603c150c82e01000603c0301c0a11000603c5d1700b02800604015124010100060400f0541201000604015014010100060401516c340cc006
  | 6, 0, 7 => 0x3c5501c5401000604015004041a40060580801c0b01000602007090041a00060543001c320280060400f01c621080060401501c670280060400502c3310800603c0809004148006054070c8270282d60540709c0407000603c030140b0d400603c1501c3208c0060540702c0a1980061940801c0b02864603c1501c63010006
  | 6, 0, 8 => 0xc0502c0a0cc0060400f0545b188006040151bc0b0280061b81501c0b0280060400f0540702c6d60580802c0a1480060401501c6c01000603c080b00b0100060400f0140d18000603c030140a11000603c070c80418000603c0801c6b1a80060a01003c150b80460a01003c1501c0d60a00f00c0702c0a60400801401010006
  | 6, 0, 9 => 0x202c02c0a1a00060a01003c150140d60a00f00c0502c0a60400f0387702c0060400f0542e12800603c0801c1e0100060a00f054070c8046040150140103400600c0502c010280060400f054041d80061d47401c0b02873603c07090041c800603c0801c710100060400f0bc2e01000603c081c00b028006040150140d0cc006
  | 6, 0, 10 => 0x3c1501c321280060400f054070287a6020070780a1a0006020071e40b0280060400f0547802800603c0301c0b0100060200702c060280060580702c0a1c800603c070c82f01000603c080780a148006040150142a028006040150140c0280060401501c27010006040150140108c0060400709c2f0282d6040150140b028096
  | 6, 0, 11 => 0x40080140c0280060400801c270100060400f054072040a60400f054072000061fc0801c0b028006040150147e010006058081c00b028006040080140b02809603c2c02c0a1c8006040150c04b01000603c0702c0a1f40060400f01c0b0287c603c1501c590101a60400500404180006020050900102800604015014011ec006
  | 6, 0, 12 => 0x400f0540b0288660401501c042140060a01005405004046040150140d00064600c0502c0a00064603c030140b01000603c0801c2401000603c070780a1c8006040150140b1180060401501404210006040150b8041a00060401501c830106460401501c0d1a000600c0702c0a1a0006040150142701000603c1501c82028006
  | 6, 0, 13 => 0x3c1501c0b0288d603c0801c8c010006054070c8041a000603c0801c8b0100060401509c2e0100062280801c0b02864603c0502c0a1f400603c150c8041480060401510c070d00060401501c060100060580801c0b0281a603c0801c8901000603c0801c8802800603c5a01c241300060401509c2601000603c0821c0b028006
  | 6, 0, 14 => 0x401510c6225000603c0801c9302800603c08014240100060400f054920100060200702c0a2440060409001c0b02800603c0802c0a23c0060401501c2708c00603c150c82e0282d603c150b80407000603c1501c0d0700060641501c0b238176040150140d1a00060580801c0b02800600c0502c0a1a000603c0801c59010006
  | 6, 0, 15 => 0x401501c0b27000603c0801c9b028006040150149a0100060400709c04180006040990540702c0a6040150140d2600060401525c4b010006054070c8270100060407401c9602873603c9501c6b1a8006
  | 7, 0, 0 => 0x400f0543402852001c1003c1501ca40280070400f28c0b02852289c100540702c0a1a01770000f020070780a00181003c1501ca10280070a0100544301c0b029c1003c070780a1800070400f0540700448001c0f054070c80a110007040080140b0040a001c1003c152800a1109f70400f01c9e01060001c9d0581501c0b0281a70400f0440702c04001c7503c1501c0b028007
  | 7, 0, 1 => 0x400f054072a40a001c1003c152580a1480070400f0540702c0a2a1ca703c152980b01000703c0702c3202860001c2803c0801ca602c0a70400f0545b02c35001c1003ca002c0a1809f70a01003c1502c0a1a5c0f1541501c0a1100070400f0600b02852001c1005407014010100070400f2940502c0a001c280400f0540b0b80a70400f01c0a10844001c1003c1501c0a110737
  | 7, 0, 2 => 0x40b21d00702c04001c280400f0542c02c0a72c40f0200702c0a001c102c01501c010280070400f0542c02c37001c10054af02c0a1480070400f01c0a11060001c280400f0200502c0a70400f01c0b028601cdc0f2b80801c0b0280072b41003c1501c0b029c0f0540702cac07000703c151dc0702c1c001c1003cab2a80a110007040151dc0502c68001c0f2280801c0b028007
  | 7, 0, 3 => 0x400f0200702cb9001c280400f0540702c3570401501c0b2e068001c0f0540702c8e0700070400f054071ac35001c100540a110521a00070401801c0b02868001c1003c1501c0a2dc00703c1501c0b08c1c001cb603c1501c0b02800703c1501cb50101c001c280400f054072d04470401501c3402868001c1003c152cc0b0d4007040a301c0b02868289c0f1540702c0a180007
  | 7, 0, 4 => 0x40150140b0281a191c1003c153040b0280070401501c0b1b00a001cb21d47401c0b0280070400f054c002c35001cbf03c1501c0b0280070400f01c010bc0a001c1003c1501c590282d703c1501c0b028be001c1003c0801c351100070e8190200702c0a001c1003cbd01c540100070401501c9602868001c1003c1501cbc02800703cbb0200702c0a001cba0641501c0b238007
  | 7, 0, 5 => 0x40152cc0b01068001c1003c153240b0280070400f0540702c0a321cc703c0801c0b0280072740f0542c02c0a069c0f020070900a0002d70400f054050d444001cc603c0702c0a180007040c50540502c0a001c10054c402c0a1a00070a01003c151700b029cc3040150140b028007040150140b028c2001c1002c0a148601a00070400f2540502c0a001c280400f0540b010527
  | 7, 0, 6 => 0x400f054070d804001c10054d002c0a1a00070400f054072d0cf001c1003c0702c0a3380072740f0540702c35069c280401501c0b0106870400f0140b0d460001c150c00702c0a0700070400f01c0b028cd001c10054cc12c0a1a000732c0f0540709004001c2803c5d0540702c0a70401501c0b02868001c1003c1501c0a1780070400f0540732804001c100540702c271ec007
  | 7, 0, 7 => 0x401101c0b02868001c0f0200702c710280070400f0540734c0a001c100549701c0b0100070a01003c1501c9e011c000400f0540703400603c1502c351481c001c10054073480a3080070401510c071880a001c0003c0301c0b0280060400f02c2f0b80a001c1003c1502c4c1480070400f0540b028d1001c0f01c0b028720700070a01003c1b01c0b029c1003c1b01c0b0dc007
  | 7, 0, 8 => 0x400f0544902c04001c1003c150140b010007040d50540b0cc52001c102c87402c0a1480070001003c150b80400180f0540701044070007040650540702c0a191cd403c1501c0b02800703cae0140b0281c001c1003c1501c9e1ec2d70a01003c1501c1e029c1003c1516c0a11000703c190200702c0a001c1003c1501c1e0dc00703c0702c2402872001c1003c0801c0b010007
  | 7, 0, 9 => 0x3c0702c041801c001ca7054a602c0a1a00071d40f0200702c0a001c100540702c4c1a00070400f16c0b02860001c10054050040a0100070400f01c0b010db001c1003c152cc0a1100070a00f0540702c32029c1003c1501c0b36800703c1501c0b1ec1c001c1003c1501c0b028d970400f0540736004001c7503c1501c0b35c007040d60540702c0a001c100540502c0a000647
  | 7, 0, 10 => 0x400f3800702c0a001c0f0200737c0b0280070400f0540737021001c9d03c080140b0280070400f01c0b0bc35001c280400f054070284470a01003c0702c0a109c1003c1501c5311000703c1501c0b2d01c001c1003cbd1500a148007040de0540702c35191c1003c1501c371100073749d03c1501c0b029c1003c1501cdc01000703c0801c0b0780a001c1501c0b0d468070007
  | 7, 0, 11 => 0x400f01c6b02860001c1003c0702c371800070400f0542401052001c280400f2acaa02c0a73880f0540702c0a001c1003c153000a110007040110140b02800191c1003cb302c0a1800070400f0440502c04001c103841501c0b0280070400f0540718835001c7503c150140b0280070400f1680702c4c001c2803c550540702c0a703c550540702c53001c9d03c1b01c0b0281a7
  | 7, 0, 12 => 0x3c1501c0b028e9001c10054e80140b028007040152cc0b028e7001ccb03c150900a1480073980f0200702c04001c100540502c010d4007040bd01c5402868001c1003c1501c0a3940070400f0540734804001cba0641501c0b02817703c1501c0b0281c05dc280400f01c0b028607040150140b02800391c1038c150140b0100070400f01c0b14c60001c9d03c1501c1e0281a7
  | 7, 0, 13 => 0xa01003c0801c0b0d5c9d03c1501c0a1101a70401501c2401068001c1003c05028441800070400f0540b250f0001c103bc150140b028007040150140b02864289c0f0200702c0a3b800703c151dc0502c1c001c1003c1501c481100070400f0543602852001c0f3b41501c0b02800703c1501c0b028ec001c280401502c0a1486870400f0200702ceb3a9c1003cc002c0a180007
  | 7, 0, 14 => 0x400f0540b3d852001c7503cab01c0b0280070400f0540700404001c100540712c041a00070400f0200b02852001c103d41501c010280070401501c0b09c0a001c0f054070d00a07000703ca301c0b0281c289cf403c1501c6a1100070400f0540b35c52001c1003c1501c0b3cc0073c81003c153c40b029c1003c1502c4a1480070400f0540502ceb3a9c100581501c0b010007
  | 7, 0, 15 => 0x40f90540702c0a001cf403c0702c6a1800070400f054073e00a001c10054070d80a1a000703c1501c960281c001c9d03c0702c0a1801a7040150140b028003ddc9d0580801c0b0280070400f01c9e0bc04001c7503c7401c0b0280072e8190600702c0a001c0f0540a110520700070a01003c150140b0d5c0f0600702c0a07000732c1501c2402868001c1003c0702c48180007
  | 7, 1, 0 => 0x3c0702c320bc0a001c1003c1501c6b1a80070400f054074000a001c0f02c0a148600700070400f2b80702c0a001cff0400f0540702c0a70400f2540702c35001c1003c1501c043f80070401501c0b35c68001c100540702c4a1a00070400f02c0a148db001c1501caf02c0a0700070400f0540b028fd001cfc0400f0540702cfb732c0f168070900a001c1003c1502c0a3e8007
  | 7, 1, 1 => 0x400f0540702c0a419c1003c1501d050280070400f0540702c0d001c0003c1501c3201000629c0f410a602c0a001c1003c070bc0a1100070400f054072784a001c103781501c0a1106470400f40c0740844001c1501c0a11068070007040150140a0cc44001c1003c1501c0b2381770401501c0b3d868001c1003c1501c044040070400f054072780a0b5c100200702c0a1a0007
  | 7, 1, 2 => 0x3c153400b0281c001c1003c1501d090280070400f0550802844001c100140b028331800070400f0540b0b804001c2803c1501c0b0101c70400702c0a36c68001c280400f0545b02c0a72e8190540702c0a001c0f054cc12c0a0700070400f01c0b02907289c0f0540702c0a0700070400f0140b028cd001c100544902c0a1a00070401510c0702c04001c100540502c0a1a0007
  | 7, 1, 3 => 0x400f01c6202860001c000400f054050340060a01003c152cc0b029c0003c030140b0280060401501c0b0cd0d001d0c03c1501c240280070400f0550b028fe001ce603c0802c0a14800703c0801ca602c04001c100540b02869000647040de01c0b02860191c1003c5a0140b0280070400f0540b01069001c1003c1501c0a4280070401501cdc02868001c0702c0a18068070007
  | 7, 1, 4 => 0xa01003c153000b029c280400f02007028447040160540b02852001c0f2b80702c350700070400f0540702d0e001c280400f0540702c5370a01003c1501c6b029c280400f0540702c3770400f0542c02c04001c100200502c0a00064703c190200502c0a001c0f0440702c0a0700070400f0200502c04001c1003c1801c0b238007040110140b02868001c10054050040a110007
  | 7, 1, 5 => 0x1d40f0540702c35001c1003c1502c0a44c0070400f0545c02c04001c1003c1501d121100072740f0200702c35001c1003c1512c0a4440070400f01c0b0cc42001c280400f05405028447040150140b02800441c0f0540702c4c0700070400f0540702cac001c0f0540702c590281a72740f0202c02c0a001ce60200702c0a1a00070400f0540743c0a001c100140b0040a180007
  | 7, 1, 6 => 0x3c5d0540702c04001c1003c1501c0445c0070a0f403c1501c0b1a9c100540502c7e0280073d00f054071ac6a001c1003d1601c0b0280072740f0540702c37069c280400f0140b0286070400f2540702844001c1003c1501cb91100070a01003c1501c0b121c1003c1501d150280070400f0540b02914001cd50540702c33070007040150c00b12c0a001cb21d00702c0a070007
  | 7, 1, 7 => 0x400f4100502c0a001c1003c0801c010100070400f054074700a001c103d40801c010280070400f0540702d1b001c1003c1b01c0b0100070400801c0b09c0a001c2803c1502c0a1481c70400f0540746844001c1003c0702cb91800070400f0200702d19001c1003c1501c621a80074600f0200702844001c7503c151700b0280070401510c0b02852001c0f2f4071500a070007
  | 7, 1, 8 => 0x400f0540500404001c1003c0802c0a3e8007054b302c0a1a01c001c103d415124010280070401501d2202c0a001c10054cc0c04b028007040f5054050040a001c1003c1501c1e010007040150140b09c0a001c100543001c0b0280074841501c0b02920001c100540702c0a47c0070400f0551e02c0a001c0f05407090040700070400f054074740a001c1003c070d444180007
  | 7, 1, 9 => 0x40d50544301c0b001c0f0540702c320100070a01003c0702c2f029c0f2b8070284407000703c1501c360281c001c1003c1501c0b494ea70400f054a002c0427dc280400f40c0702d0274900f0200702c0a001c1048c1501c0b0280070401502c2e02868001c280540702c0a1a01c70400f054b411052001c100540702c830286470a0100540502c0a0cdc0f0540712c04070007
  | 7, 1, 10 => 0x40154a00702c0a001c1003c1501c041100070400f01c0b10804001c1003c1501c0b0107370400f2b80502c0a001c0f0540702cd70700070a01003c1501c62029c0f0540702c4a070007040150140b02884001c0801ca602c0a1a000749c1501c0b02926001c1003c1502c351480070401502c0a1a468001c1003c0801c9e0282d72740f020070780a001cba0641501c36028007
  | 7, 1, 11 => 0x400f0540502c0d001c104b41501c0b02800703c0801c0b0900a001c10054072d0441a000703c1501d2c0101c001c0f0540702cf60700070401501c010292b001c1003c1801c0b0281772e8190200702c0a001c0f1541501c0b010007040150b00b02868001c0f0200702c0a0700070401501d2a02868001d2903c1501c0b0280070400f054052780a0b5c100200502c0a1a0007
  | 7, 1, 12 => 0x1d40f0540702844001c7503c1501c0b0287370400f054074c804001d2703c0801c0b0280070400f4c40702c0a001cba064150140b02800703c151240b0281c001c100540702c351a00070400f01c0b01060001c0f0540502c0a0700070a0100540502c01029c9d03c0801c0a1100070400f0213002c94001c100552f02c0a1a00070400f2acaa02c04001c100540702c0a4b8007
  | 7, 1, 13 => 0x3c110140b0281c001c1003c1b02c0a1480071d40f01c0b02860001c100545c02c0a1a00070401501d3502c0a191c100540702c0a2140070401502c0414868001c0f0540801c240100070400f1680702c35001c1003c1501d3402800703c1501cdc0281c001c0f1741502c0a1480074cc1003c1501c9e029c0f01c0b028db0700070401510c0702ceb001c1003c1501c0b2d0007
  | 7, 1, 14 => 0x413a0540702c0a001c1003c150780a14800703c0801c0b2240a001c0f020cc01c240280074e40f0540702c0a069ce30540502c0a0700070400f054070d88e001c1003c152780414800703c0801c0b02938001c1003c0801c0b2b00070400f0207701c0b001c100540b09c2602800703c190200702c35001c1003c1501c0b028177041370540702c0a001c1003c1501c0a4d8007
  | 7, 1, 15 => 0x401b01c0b02868001c100540702c060280074f40f0540702c0a001c1003c0801c0b2380070a01003c9501c0b029c1003c9501c6b0280070a01003c1501c0b2e5c1003c0801c0b08c00703d3c01c0b0281c001c1003c150140b2b00070400f020072d404001c1003c1501ceb110ea7040150140b0d400191c1003c0702ceb108ea71741501c0b02868001c1003c1501c0b4ec007
  | 7, 2, 0 => 0x400f0540502c8e001c100540702c0a5080070400f05407029410b5c1003c1502c0a1487370401501c9e01068001c1003c0702ceb180ea70581501c0b0281c001c1003c150140b08c00703d400540702c0a001c1003c15014b50100070400f4fc070293e001c10054071e40b0280070400f054070d00a001c280400f054070d44470400f0940702c04001c0f0540b0c80a148007
  | 7, 2, 1 => 0x400f0545b02c04001c10054a002c0a1a09f70401501caf02c0a001c10314150140a11000703c0801c8b02c0a001c280400f01c0b0d46070401502c270b80a001c1003c1501d450280070400f0540702944001c100540709c0a01000703c550540b02852001c1003c1501c9602800703c0801c0b02943001c10054070780a1a00070400f0540a11052001c1003c0b02842148007
  | 7, 2, 2 => 0x3d460540702c0a001c1003c152cc0b0100071541501c0b02868001c1003d0401c0b0d40070a00f2b80702c0a071cf403c9501c0b1a800703c0801c0b1640a001c1005405090010280070401501c0a11068001c1001c0b028421a0007040080c00702c0a001c100540702c0a1a073703c0801c0b2300a001c100543001c0b1280070400f02c0a14860001c1501c0b0c80a1a0007
  | 7, 2, 3 => 0x400f0540702d48001c1001c0b028601a00070544301c0b0281c001c1003c0e01c0b0280070400f0200b0d452001c0f01ca602c0a1c80070a01003c1501c0b011c103d41501c010d4007040ab2a80b02868001c100540702c270d40070400f054071ac04001c1003c5a01c0a110007040150c00502c0a001c1003c152782e0282d7040c50540702947001c000401501401010006
  | 7, 2, 4 => 0xa09d03c0801c0b029c1003c1502c353e800703c1502c0a1a41c001c9d03c0801c0b0dc007040154c04302c94001c1003c1501d4b028007040d5054070d033001c1003c153000b01000703c190200702844001c1003c0502c0a1c800703c1502c2e0281c001c1003c0801c0411000752828040150140b029c0f05407090040001a70400f0540702c0a025c105241501c0b028647
  | 7, 2, 5 => 0x407f0540702c0a001c0f0542c02c0a0700070400f05407278350b5c100200702c351a000703c080140b0281c001c1003c1501cda1100070414d01c0b0294c001c1005405028440006470400f2b80702c35001c102c87401c960280070400f0540501044001c281d40f0540702c0a70400f0200702c7b001c1003c1501c0108c007040160547002c0a001c160540801c0b028007
  | 7, 2, 6 => 0x2740f0540702c04069c0f0540702c350700070400502c0a18000191c100540502c351a00070400f0140b01060001c10544150140b0280070400f054070a80a001c0f0540702c0a5401a70400f054070d80a05dc0f0540702c0a53c00703c1501cb41101c001c0f0200502c240280070400f0540502c7b001c1003c1501c0b5380070400f054070300a001c1003c0801c0b2d0007
  | 7, 2, 7 => 0x3c151700b0281c001c10055350140b0286470401555c0502c0a001c1003c1501c0b5580070401501c9e09c04001c0f0540b010520700070a01003c0702844181c1003c1502c0a5540070400f0200702c0a05dc0f5500801c0b0280070400f0540701147001c100547710c0702c0070400f0540754c0a001c1003c150140b2d00072e8190540702c35001c0f5481501c0b028007
  | 7, 2, 8 => 0x5740f0540702c0a001c280400f0540b0285270400f0540b14c52001c1003c151ac0a1480070400f4100702844001c1003c1502c371480070540702c3209c0a001c1003c1501c0b5700070400f060070d80a001c1003c081dc0502c00703c1501c32028000b5c100540502c0a56c0070400f0540502c0a05dc1003c1501d5a0280070400f0540702d59001c100540756001028007
  | 7, 2, 9 => 0x400f020072580a001c0f054080b00b02800703c1b01c0b0281c001c1003c1501c240100070400f0200a11052001c1003c0702c2f0100070400f05407258d7001c100540709c0a110007040de0540702c04191c100e8150140b0280070540702c041a01c001c1003ca301c0b3d8a270a0bf03c1501c0b029c1003c0801c340280070a01003c1501c0b579c100545b02c0a1a0007
  | 7, 2, 10 => 0x3c1501c1e0281c001c1003c0801c0b0fc0070400f0540a110fa001c0f02007090010280070400f054070047b001ccb03c1501c240280070400801caf02c0a001c2831c0f0200702c0a70400f0600502c0a001c0f05407278040700074600f0540702960001c10054b302c0a1a00070400f054070295f001c1003c1501c620100070400f054050d00a001c1003ca30140b028a27
  | 7, 2, 11 => 0x40150140b00404001c10054af0140b0280070400f0540702c0a58dc10055620140b0280070400f0216102c0a001c1003cae01c0a1100070400f054070d80a001c1003c07004041800070400f054052580a001c0f05407278320282d70a0100540702c0a1a1c100540702c531a0007040f501c0102860001c10054071ac0a1a00070400702c2702860001c100540702c371a0007
  | 7, 2, 12 => 0x400f054072200a001c100549701c0b0280072740f0540b02852069c0f0540759c0a0700070400f02c0a3e860001d3903c0801c0b0280075980f0540702c0a001c1003d6501c0b0280070400f054cc12c4a001c0f054a002c0a0709f70a01003c5a01c0b029c10054052680b028007040153000b02868001c1003c1502c48148007041640540702c0a001c1002007028441a0007
  | 7, 2, 13 => 0x3d6901c0b0281c001c1003c072780a1802d7040160540702c0a069c1003c083400b0280070a00f0640801c0b029cba0641501c0a1100070a01003c0801c0b011c1003c1501c8901000703c1501c0a1101c001c0f01c0b028420700070400f054074b004001c0f0540702c0a070737040150140a11068001c1003c083304b0280073d00f0540b1a852001c1003c1501c0b029687
  | 7, 2, 14 => 0x400f0540702d6e001c1003c0e0140b0280070400f054075b40a001c28040150140b02864703c0801c2402804001c0f2acaa02c0a0700070400f01c0b028db001c1003c0702c0a5b00070a01003c150140b011c100540702c481a00070400f054071f804001c100543001c0b0d40070400f0553025044001c1003c1501c965ac007528105a81501c0b029c1003c0801c0b028097
  | 7, 2, 15 => 0x400f01c0b0d472001c1003c1501c0b0297470400f054072d004001d7303c0801c0b0280070400f054070d972001cf40540702c6a1a00070400f5c40702c0a001c100540702c1f0280072e81901c0b02860001c9d0540702c0a1a01a703c0702c0a1801c001ccb03c1501c241300070400f0540b0b87b001c1003c1501c0b0297070400502c0a18068001c1003d6f0140b028007
  | 7, 3, 0 => 0x400f0540709c04001c0f0540801c1e0280070400f054075e004001c1003c0b0bc0a1480070400f054075dc04001c1003c1501c8b010007040de0540b02852191c1003d0302d021480070400f020070300a001c1003c155d80b0280070540b028521a01c001c1003c9501c0b0100070400f4c00b25060001c102281501c0b0286470400f0540702ceb17dc1003c1501d75028007
  | 7, 3, 1 => 0x400f01c0b0297e001c1003d3c01c0b02800703c0801c0b09035001c102c87401c0b35c0070400f0540723004001c0f0557d02c0a0700070400f054070297c001c1003c151880a14800703c0801c0b0d41c001c1003c1501cac1100070417b0540702c0a001ca703c082980b0280070400f0547701c44001c1003c1501d7a0280070400f0557902c0a001c1003c0801c0b130007
  | 7, 3, 2 => 0x40160540702c0a001c1001c0b0bc0a1a0007041800540700404001c1040c0702d021a00070400f054075fc04001c1003c0702cac1800070400f1dc0702c60001c1003c1501c8e1100070400f0540701084001c100547710c0502c0070400f0540708c44001c103d41501c0a210007040d50200702c33001c0f0540502c350700070400f0540716404001c1003c150140b130007
  | 7, 3, 3 => 0xa01003c0802c0a149c0f2b80702c04070007041850540702c0a001c28040f5054070040a70400f01c0b23860001c280401501c0b09c0a703c152980b02984001c1060c1501c0b0280070400f01c0b08c60001d8203c1501c240280070400f01cb501060001c10054071880a1a00070400f01c0b40800605c10354150140b0cc0070a01003d0401c0b029c102c8740140b028007
  | 7, 3, 4 => 0x3d8b0200702c0a001c100540702c0a2440070400f0200709004001c100544301c0b4080070401501c2902c0a001c0f020070b00b0280070400f2f4051500a001c100e8080140b0280070400f0558a02c0a001c10624150140b0280070400f0558812c04001c103540f05407188007041870540702c0a001c1003c1501c0b0d41770400f0540702d86001c280400f05407004047
  | 7, 3, 5 => 0xa0100200702c0a1a1c9d03c0801c0b0100070400f0540509004001ccb03c0801c240280070a01003cae01c0b029c100547701c0b0cc007040150140b3ac33001c1003c1501d8e010007040150c00702844001c0f0200702c0a5400070400f0200712c04001c10020b302c0a1a000703c1516c0b0281c001c280400f0540b028fa70a01003c156340b029c0f6301501c24028007
  | 7, 3, 6 => 0x401510c0702c0a001c1003c1501c623ac0070400f0540702992001c1003c07028441c80070400f0540724c0a001c0f054b302c0a0700071d40f0540702c04001c1003c0801c360280070400f054070d035001c1003c9502c0a1480070400f28c0702c35289c0f1940801c0b0280070400f054076440a001c0f6400702c0a070007040150149e0040a001c1063c1501c0b028007
  | 7, 3, 7 => 0x400f054050d80a001c282e8190540702c0a70400f0540725835001c2803c1501c0b0281c703c1501c0b14c1c001c0f054071ac0a07000703c1501c0b0dc1c001c28040150140b0286870400f0200702cd7001c100c00702c0a1800070400f0200702c4a001c1003c150d4441480070400f0600702c35001c0f054070900a00193732c0f054050900a001c103d41501c01120007
  | 7, 3, 8 => 0x3c1501c1e02800069cba064153000b02800703c153000b0281c001c1005405004540280070400f0540502cd7001c100540502c0a65c0070a01003c154c00b251c1003c150140b1280070401501caf02c35001c0f020070284407000703c030540702c0a001c1003c0801c0b3d80070400f0553001c34001c0f0540702c321ec0070401501c0b65868001c0f0540702d95650007
  | 7, 3, 9 => 0x401501c3511068001c1003c070104418000703c150140a1101c001c1003c1501d9a0100070400f0540502cf6001c0f6641501c0b0280070400f0545c2580a001c1003c1501d2a0280070400f0204902c0a001c1003c071500a6600070400f0200502c0a001c0f020070900a1100070400f054071ec44001c102540702c0a1a00070400f02c3514860001c100540702cb91a0007
  | 7, 3, 10 => 0x400f054d002c35001c0f0140b028600700070400f054070299f001c0f2b80b0285207000703c1501c0b1201c001c1003c1502c0a6780070400f0140b028db001c1003c0702c7b1800070400f054cc12c35001c1003c1501c0a67400703c1100c0702c0a001c1003c1501d9c0280070400f01c0b0299b001c1003c0801cdc0280070400f054072d044001c1003c1501c04580007
  | 7, 3, 11 => 0xa01003c1501c0b08dc1003c1101c0b0d4007000100540709c040018280400f054072d40470401501cdc07c0a001c1038c080140b0280070400f0540768404001c1003c1501c0a1101770400f0540b01052001c1003c151dc070340070400702c270bc0a001c1003c0702cb41800076800f0200702c0a001c280400f0540702cac70a01003c151dc0702dc1001c0b0d4601a0007
  | 7, 3, 12 => 0x3980f0200502c0a001c1003c1501c9b0280070400f054c002c8e001c0f1741501c0b0280071d40f0540b02852001c1003c1501da50100070400f01c0b0286005dc1003c1501da40100070400f0547701444001cae01c0b028680700072740f0200b02852001c10054b30140b0280070400f0540756004001c280400f0540702c8e7041a30540702c0a191c0f6881501c0b028007
  | 7, 3, 13 => 0x401501c0b029a9001c0f40c0702d0207000704015280af02c0a27dc1003c1501da80280070400f01c0b108003a9c1003c1801c0a1100070400f1dc0502c60001c150140b0283307000729c0f054a602c35001c1003ca301c0a110a270401569c0b02868001c0f01c0b0c839028007040160200702c0a001c100540702c041a00070400f01c9e0bc0a0b5c1003c156980502c007
  | 7, 3, 14 => 0x3c1501c0b6b01c001c10054072bc0a1100071d41501c0b02868001c0f054071880a0700070400f054070780a001c1003c070d00a180007040b21d00702c35001c1003c1501c9e0100072740801c0b02868001c0f01c0b0bc0a070007040160540502c0a001c101d00702c0a6ac0070400f054072580a1cdc0f0540702c0a4e1aa70400f1680702c04001cde0540702c0a070647
  | 7, 3, 15 => 0x40150140b01000191c102c8741700b02800703c1501c0b0c80a001c1003cbd01c540d400703c1501c0b029b0001c1003c072580a1800070400f0553018894001c1003c1502ceb148ea70400f054076bc04001c1003c1501c0b6b800703d8c020070900a001c1003c0a110521800070640801c0b02800191c1003c1501dad0280070a0100543001c0b029c0f0640801c0b010007
  | 7, 4, 0 => 0xa00f0200702c0a071c1001c0a110601a00070400f054d002844001c0f6c8152980b02800703c550540702c0a001c280400f054070104470400810c0702c0a001c10054770140b0cc0070400f0540702844001c1003c1501c0b0287370a01003c1502c35149c0f0540702c6a6c4007040072bc0b02860001c0f054071000b0280070540502c010281c001c280400f01c0b028727
  | 7, 4, 1 => 0xa00f0540502c0a071c1003c150140b07400732c0f0540709035001c1003ccc12c0a1800070a00f0200702c24029c280400f0540702c7b70401510c0502c0a001c1003c1501c0b029b770400f0200b02869001c10054b302c351a00070401501c0b6d997001c10055b501c0102800703c0801db402c0a001c100540702ceb1a0ea70400f054076cc0a001c1003c0802c2e028007
  | 7, 4, 2 => 0x400f020072d044001c1003c1501dba0100070400f0540712c23001db90400f6e00702c0a70401502c0a14868001c0f00c150140b02800703c15330070c80a001c1003c080b00b0280070400f054070d835001c280400f0540702cb470400f3400b02860001c1003c1501c2408c0070400f054070b804001c280401501c0b0d46870400f0440702844001c280400f01c0b010607
  | 7, 4, 3 => 0x400f054052d044001c0f054070d44407000729c0f054a602844001dbe03c0801c0b0280070400f4100702c04001c1003c1501c4c1100070400f1680b02852001c1003dbd01c0a1100070400f0200702c35001c0f2540702c0a0700070400f0540753844001dbc03c1501c0b02800703c1501c0b2e41c001c1003c1501dbb0100073180f0540702c0a001c10054770140b004007
  | 7, 4, 4 => 0x400f054c002c0a05dc102c87401c0a110007040157040502c0a001c102c87401c0b02873703c190200b02852001c1003c0802c0414800703c157000702c0a001c1003c151240b0d4007040f50540700404001c1003c150140b0d4007040153240b02868001c100540702c2701000703c1100c0502c0a001c1003c151700b35c007040156fc0702c0a001c1003c1516c34028007
  | 7, 4, 5 => 0x40150c0070900a001c1003c151dc050340070400f2a80b029c4001c1003c1501cdc0d400703c0702c351801c001ca703ca602c0a1800070a01003c151dc0502dc1003c0702c4c18000703c0801c0b02920001c1003dc301c0b0280070400f0540726804001c0f0540702dc20700070400f0205c02c0a001c1003c0702c3536c007040d5054070cc44001c100540700404000647
  | 7, 4, 6 => 0x3c1501c0b029ca001c0f1740801c0b0280070400f0440502c35001c1003cae01c0b010007040d501c0b0cc60001dc903c0801c0b028007040152bc0b0280027dc280400f054070d00a703c087200702c0a001c1003c1501c9e0284f70400f0540702dc7001c0f0540702c0a1380070405a01c0b02868001c1003c1502c043e800703c1501c0b029c6001dc503c1501c0b028007
  | 7, 4, 7 => 0x41ce0540502c0a001c0f174150140b0280070400f054075e835001c280400f054072580a7040e30540502c35001c0f054074b00a50c00703c160200702c0a001c190200702c0a1a00070400f05407278040b5c280400f0540a1105270400801c0b01068001c0f7341501c0b0280070a01003c1801c0b029c1003c1501c0b73000703cbd154071500a001c0f055cb01c0b028007
  | 7, 4, 8 => 0x400f020070780a001c10054b3028441a00070a01003c0b02852181c0f0200702c0a1400070401501c0b029d0001c1003c1501c0b73c0070400f0200727804001c10058150b00b0280072e8190540702c04001c0f0540702c040700073980f0200702c35001c280401501caf02c0a72740f01c0b02872001c1003c0702cf6000a27040150140b01068001c1003c183000b028007
  | 7, 4, 9 => 0x40b302c0a18068001c1003c1501c6b02800703c0801c0b029d2001c1003c082800b0289f70400f054050780a001c1003c1501c0b7440070000f020070900400190c03c1501c240100070400f0540527804001c100581501c0b0d40070400f01c2401060001c1003c152cc0b0280070a01005407028441a1c1003d9001c0b0280070400f06c0502c0a001c1003c0702c2f1ec007
  | 7, 4, 10 => 0xa01003c153400b029c1003c0801c0b028737041d50540702c0a001c1003d0402c0a14800732c0f01c2402860001c1003c1501c0d0280070400f0540735c44001c1003c1501c4a1100070400f01c4b01060001c1003c0702c047500070400f0540702cd71cdc280400f054cc12c0a70a01003c1501c0b029c1003c1574c0b02800703c0801c0b0c80a001c1003c150080702c007
  | 7, 4, 11 => 0x400f0540702c0a761c1075c0702c0a1a000703db2020a602c0a001c100641501c0b0281770400f0540101052001c0f1540801c0b0280070400f0540702dd6001c1005407348041a0007040f50540102852001c100540b09c0a14800703c150140b0c80a001c1003c070d80a1800070400f0542e02804001c1003c1501cf61100070400f0200702844001c280400702c0a180687
  | 7, 4, 12 => 0x3c07028441801c001c104100702c0a1a000730c103781501c0b029c1003c0702cf618000703c550540502c0a001c1003c070284436c0070400f0540702ddb001c1003c1501dda0280070a01003c1101c0b029c1003c151240a1100070400f0540502844001c1003dd901c540280070400f0140b02842001c1003c0702cd71800070400f0540502c0a1cdc1003c0702c4a180007
  | 7, 4, 13 => 0xa01003c1501c2a029c9d03c1501c0b0281a70400f0549e028520b5c100200b028521a00070400f1240b02860001c100581b01c0b0280070401510c0702c35001c1003c0502c0a18000703c1501d9a0900a001c1003c1501c0b029de70400f2b80b02852001ddd03c0801c0b028007040156d4050040a001c0f0540702ceb070ea7040d50545b02c33001c1003c1501c0b029dc7
  | 7, 4, 14 => 0x3c1502c0a1481c001c0f020072980b0d4007040e30540502844001c100581501c1e0280070400f0540b0d469001c1003c073700a1800070a01003de101c0b029c1003c1502c2e0d40070a00f0540702c35071c1003c1501c1e0ec0070a0a703c152980b029c1003c0702c0a7800070a01003c1501c0b131c1003c1501c0a77c0070400f0440502844001c1005407004041a0007
  | 7, 4, 15 => 0x400f05407029e6001c1003c1501c624080070401501c9e028680b5c1003c150b00b0d4007041e503c1501c0b029c1003c1501c045040070400f0200502c35001ce603c0801c0a110007040ae01c0b02868001c1003c0702c0a7900070a0103541501c0b0cdc28040b21d00702c0a70400f0540b029e327dc1003c1501de20280072e8190540b02852001c100540b028fa1a0007
  | 7, 5, 0 => 0x3c157a80b028ee001c103781501c0b0286474e4190540702c0a001c1501c0b0286807000703c1501c320040a001c1003c1501c0b7a40070400f0543802c04001c100581501c0a1100070a01003cbd01c54029c100543001c0b0100070400f2f40715053001c1003c0301c0b0280070400f055e802c0a001c1038c0502c0a1800070400f0540702de7001c280400f054075680a7
  | 7, 5, 1 => 0x160200702c0a00181003c1501c340cc0070400f0545c02c35001c1003c1502cac1480070401601c0b02860001c0f021ee01c0b02800703c5a01c0b0281c001c1003c1501c62028007040de054d002c0a191c280400f05407090047040154c00b25068001ded03c0801c0b02800703c1901c0b02872001c1003c0702c041c800703c1501c24029ec001deb0400f054075fc0a7
  | 7, 5, 2 => 0x3c0801c0b09004001c100540502c010280070a01003c1501c36029c1003c1502c231480070400f054b501052001c0f0200702c0a7c400703c0801c0b0101c001c1003c1501c0b7c00070400f7bc0702c0a289c2832c0f054070900a7040110140b02833001c1003c152782e0100070400f0205b02c0a001c280400f0540712c04703c5a01c0b0900a001c28040152cc0b028687
  | 7, 5, 3 => 0x400f05407029f4001c1003c150140b73c0070400f0200702c13001c280400f0540702c4a703c1501c3202804001c150140b0281c0006470400f020b302c0a001c0f0540502c040700072e81501c0b029d2001c100540702c0a7cc0070400f06c2c02c0a001c0f1741501c0b0d40075cc0f054070900a001c1003c1502c8e1480070401501c0b029f2191c100544902c01028007
  | 7, 5, 4 => 0x400f054070904c001cb203c5d01c0b0280070a01003c1501c0b3d9c280400f0200702c0a70400f06c0702c35001c1003c0801c0b14c0070400f0542c0780a001c1003c0801c6b0280070400f0200702c37001c102c9f501c0b0280070401510c0702844001c1003c15300360280070401501c0b2b068001c0f0540b0c82e028007040151dc0702c68001c280400f0540702cd77
  | 7, 5, 5 => 0x400f0540502c53001c1003c1501c1e0d40070400f054051ac0a001c1003c150140b0dc0070401501c0b029f9001c1003c083000b0280070400f0540a11069001c0f7e00702c0a0700070401501c0b08c68001c0f3800702c0a0700070400f01c0b029f7001c1003c1501df6028007040110140b0040a001c10054072d4041a00070400f0542e02844001c2803c1501c0a1101c7
  | 7, 5, 6 => 0x401501c0b029fd001c2803c0702c0a1801c70400f0200502844001dfc03c1501c0b0280070400f0540702d96001c280400f01c0b028db70400f0540702c0a7edc1010c0702c0a1800070400f054050340a001c1003c1501c0b010177040157e80702c0a001c280400f0544902c0a70401501c0b23868001c280400f0540502c0a703c0801ca602844001c1003c150080502c007
  | 7, 5, 7 => 0x400f01c0b409ff001c10054077f80b0280070400f0200702c48001c280400f0440502c0a70400f0540702c351cdc3a0641501c0b028007040151dc0502c00191c1003c0b0286918000703c1501c0b0c835001c100543002c0a1480070400f054a002c3527dc1003c1501c9e08c0070400f0542c02844001c0f0540702c630280070a01003c1501cdc029c1003c0b0b80a180007
  | 7, 5, 8 => 0x3d00f0200702c6a001c0f4100702c0a0700070a01038c150140b029c1003e0101c0b0280070400f054070d004001c1003ca301c0b010a2703c550540702c35001d1803c0801c0b0280070400f0b00b02860001c9d03c0801c0b0281a70401501c9e09c0a0b5c1003c1501c830100070400f02c0a14872001c100540502c0a8000070400f054070d444001c1003c0702c420d4007
  | 7, 5, 9 => 0x400f0545c02c0a1cdc1501c0b09c0a0700070400f2acaa02c35001c0f0641801c0b02800703c0801e0402c0a001c1003c15010441480070400f0600702c04001c1003c151240b12000780c1003c1501c0b029c1003c150140b1200070400f01cb411060001c1003c1502c0a8080070400f0540701050001c100551e02c0a1a00070400f0540702d1a001c0003c080b00b028006
  | 7, 5, 10 => 0x400f0540b1ec52001c1003c1b01c1e02800704180054070040a001ccb03c1501c0a1400073d00f0540502c6a001c0f054070040407000704206054070040a001c1003e0501c0b0280070400f0540725804001c1003c151700a11000703c0802c0a1481c001c1003c0702c351800072740f0540502c0a069c1003d3001c0b1080073d41501c010281c001c283980f0200702c0a7
  | 7, 5, 11 => 0x400f0540b2d052001c0f2b80702c0a8200070a01003c1501c0b119c0f0540b028fa0700070401502c3514868001c28040160540702c0a70400f02c0414860001c100540b028331a4007040150c0072780a001c100581501c0b0dc0070400f054070291781dc1003c1501c320100070400702c0a1c868001c280400f054075fc0470401501caf02c04001c0f0200b0900a148007
  | 7, 5, 12 => 0x400f0540702e0c001c0f054072783201000703c1501c9e0281c0b5c0801c0b028680700070400f0558812c0a001c100200502c0a0cc007040150140b02a0b001c1003c1501c241280070400f01c0b82860001c0f2b80702c0a0700070401501c0411068001c7503c1501c960280070401510c0702c6a001c1003c1501e091100070400f1700b02860001c0f1741501c0a110007
  | 7, 5, 13 => 0x400f054d002c04001c150140b028680700070400f0540b0285205dc1003c0801c6202800783cc703c1501c0b029c1003c1501c0b83800703c5d01c0b02860001c190540702c0a8340070200702c2402868001c100540702c7b1a00070400f055a702c0a001c1003c153304b0100070400f00c0502c0a001c0f2ac5d2a80b0280070400f06c0702844001c103780801c0b028647
  | 7, 5, 14 => 0xf0553002c940700070400f054051880a001c1003c158440b02800703c5501c0b1500a001c9d03c0801c0b0280070401502c0102869001c1003c0502c2f0280070401501c0b2d068001c10378150140b0286470400f40c0502d02001c10054d002c0a0006470401501c0b02a103ddd270200702c0a1a0007528100540502c0a001c1001c0b010601a0007
  | 8, 0, 0 => 0x400f054070280411000832c1003c1501c0b0d40080400f40c1501c0b0100080400f0540702c890280080400f054cc01c240280080400f054074b00b0280080401501c0b6d80a1a00080400f0540702c040009f80400f0561301c0b0280080400f0540702c0a4e000803c1501c0b1500a0700080400f0540b028351480080421203c1501c0b0280080400f0641501c0b0d40080400f01c0b028521800080007503c1501c0b028007
  | 8, 0, 1 => 0x400f0561701c0b028008040d503c1501c0b0d40080400f0540702c0a50c0080400f4fc1501c0a1100080001003c1501c0b3acea70400f054078580b0280080400f0540702cb40280080001003c07028441800070401501c0b028351a00080400f01c0b028041800080400f0540702c7e0280080400f0553002c0a1480083980f0540702c0a0700080400f0540702c0a0021580400f8501501c0b0280080400f0540702c0a4ac008
  | 8, 0, 2 => 0x400f0540702c8c02800803c1501c0b0281c0002d80401501c0b028684980083d00f0540702c0a070008040f503c1501c010280080400f0540702c27028008040154c00702c0a1a0008040de03c1501c0b028008000280400f0540702c3570400f0540702c351100080400f054075e00b02800803c1501c0b028600700080400f0561801c0b02800804015280072bc0b0280080400f0540722c0b0280080400f0540702c0a36c008
  | 8, 0, 3 => 0x400f0540702ceb0d40080400f054770140b0280080400f0540702d7f0280080401501c0b0286865c0080400f054a001c0b0280080400f0540702c0a2100080400f054072d40a1100080400f0540702c5902800829c1003c0801c0b0280080400f054078680b0280080400f044150140b028008040d503c154c00702c0080a01003c1501c0b0283380400f8641501c0b0280080001003c1502c0a148007040de03c153400b028008
  | 8, 0, 4 => 0x400f0540502c0a1a00080400f40c1502c0a1480080400f0641501c0a1100080400f28c1501c0b0d4008000100540702c0a1a00070421d03c1501c0b0280080400f05407029171100080400f2ac1501c0b0280080400f01cb502c0a1800080400f0561c01c0b0280087ac1003c1501c0b0280080400f0540702c0a7c80080400f0200702c0a1a000829c1003c150140b02800803cbd0540702c0a07000886c1003c1501c0b028008
  | 8, 0, 5 => 0xa01003c1501c0b0285280400f0540702c0a0021f832c1003c1501c0a1100080400f0200702c240280080400f0540702c0a6100080001003c5a01c0b02800703c1501ca602c0a0700080a09d0400f0540702c0a82e80f0641501c0b0280080400f0540702c0a4940080400f0553001c0b3ac0082e81003c1501c0b0100082741003c1501c0b0dc0080400f0561e01c0b0280080400f0200702c0a0700080a01003c1501c0b0040a8
  | 8, 0, 6 => 0x40152cc0702c0a1a00080400f0540702c0a6c40080400f0540702c0a84000832c1003c0702c0a1800080400f054072780b1ec008041030540702c0a1a00080400f0540502c240280080401501c0b028680009f80400f0540702c0a0001780400f0540702d8e0280080000f0640801c0b0280070400f0200702c4b0280080001003c0801c0b0100074301003c1501c0b0100080400f0640702c0a1800080400f0540502c0a070008
  | 8, 0, 7 => 0x400f28c0702c0a000a280400f0540702c0a710008000280400f054070284470400f0540702c350022180400f0562001c0b0280080a01003c1501c0b0280480400f0558801c0b0280080400f0540702c35000648040d503c1501c0a110008040f503c1501c0b0d40080400f5501501c0b0280080400f0540702c0a00181838c0f0540702c0a070008000100540502c0a0006470001003c150140b0100070400f0540702c0a0001a8
  | 8, 0, 8 => 0x40b203c1501c960280080400f054080140b028008040c503c1501c0a1100080400f054073ac0a1100080400f01c0b3ac0a10800803c15020072980b02800888c1003c1501c0b0280080400f0540702c0a5800083c81003c1501c0b028008000280400f01c0b0286070400f01c0b028441800080400f054076680b0280080400f0540702d95028008040d503c0702c0a1800080400f0540702c0a8880080400f054cc01c0b010008
  | 8, 0, 9 => 0xa01003c1501c0b0100080001003c0802c0a148007000103d41501c01028007000100540702c270280070a01003c1501cb502c0a80400f05407090010280080422403c1501c0b0280080400f01c0b3ac0a1800080400f0540702da1028008040de03c0801c0b0280080a01031c0f0540702c0a80001003d0401c0b02800703c1501c0b028350700080400f28c1501c0a1100082e81003c1502c0a1480080400f0540b0286a148008
  | 8, 0, 10 => 0x40b203c1501c0b02800803c1501c0b0281c6500080400f020a001c0b0280080400f054076940b0280084e41003c1501c0b0280082e8100540702c0a1a00080422503c1501c0b0280080401501c0b0286a1a00080400f054076900b0280080414d0540702c0a1a000803c154c00702c0a0700080400f28c0702c0a180008040de03c150140b0280080400f054075600b0280080400f0543001c0b0280080001003c1501c01010007
  | 8, 0, 11 => 0x400f054cc02c0a1480080400f0540702c352b000883c1003c1501c0b0280080001003c1501c9e0282d7000100200702c0a1a00070400f2ac0801c0b028008040f503c1501c0a1100080400f054a00140b0280080001003cae01c0b0280070a01003c190540702c0a80400f8a01501c0b0280080422703c1501c0b028008528280400f0540702c0a80400f0540702c0a7b00080001003c1502c0a3e80070422603c1501c0b028008
  | 8, 0, 12 => 0x400f054076bc0b028008040f503c0702c0a1800080400f0540712c0a010008000ba0641501c0b0280075cc1003c1501c0b0280080400f054740140b0280080000f0540702c0a070007000100540502c0a1a00070400f2ac150140b028008040d503c1516c0b0280080400f054070900a0100080400f0200702c0a000ea80400f054072780b02800829c1003c1501c0b0d40080a0cb0400f0540702c0a80400f0540702844000648
  | 8, 0, 13 => 0xa01003c1501c0b0284480a01003c1501cf102c0a80400f0555701c0b0280080400f0200702c0a0001a80a0103540f0540702c0a80400f0540702c3507000829c1003c152980b0280080400f0540502c0a408008040153300702c0a1a00083f0280400f0540702c0a80a01003d6a0540702c0a80001003c154c00b2500070400f01c0b028600006480400f0540702c351a00080400f5441501c0b0280080400f0540502c0a000ea8
  | 8, 0, 14 => 0x400f8a81501c0b0280080400f0540702c0a0022980001003c1501c0b2b00070001003c151dc0702c00703c1501c0b0281c4800080400f6c81501c0b0280080400f0540702c4b0d40080a01003c1502c0a1480080400f0540502c0a0001a80400f0540702c0a56c0080400f054cc01c9e02800803d030540702c0a0700080400f0540702c0a78c0083981003c1501c0b0280080400f0540702c240d400803c1501c0b0281c0009f8
  | 8, 0, 15 => 0x400f054070284451c0080400f8b01501c0b0280080400f62c1501c0b0280080400f0540702c0a0002d80a01003ca30540702c0a80400f0540702c0a0022b80a0100540702c0a1a00080400f020070140b0280083d01003c1501c0b0280080001003c1501c0b2380070400f0540702dbb0280080400f0540702dba0280080001003c1501c0b08c0070001003c1501cb50100070a01003c1501c0b3ac0a80403a03c1501c0b028008
  | 8, 1, 0 => 0x400f0540702e2f0100080400f1941501c0b0280080400f0540801c0b0d40080400f054072680b0280082741003c1501c0b0100080401501c0b0040a0006488b81003c1501c0b0280080400f0540702c010100080400f054072bc0b02800832c1003c1501c2402800829c1003c1501c0a1100080400f0556201c0b0280080400f0540702c0a540008040f50540702c010280088b41003c1501c0b0280080401501c0b028941a0008
  | 8, 1, 1 => 0x423703c1501c0b0280080400f0540702e360280088d41003c1501c0b0280080400f0540702e340280080400f8cc1501c0b028008040b203c0801c0b0280080400f0563201c0b028008000100543001c0b02800729c1003c0702c0a1800080400f0563101c0b028008040b203c1501c0b35c0080400f05407028441a00080400f0540702c0a0023080400f0540702c041480080418003c1501c0b0100080400f2f41501c0b028008
  | 8, 1, 2 => 0x400f8e41501c0b0280080001003c1502c351480070400f054070900a110008040b203c150140b0280082e80f0540702c0a0700080001003c0702c0a1c80070400f01c0b028601a000803c1501c0b0286a0700086e41003c1501c0b0280080a01003c1501c0b028648040de03c1501c0b0d40080400f05407028440700080400f0540702c0a8340080400f054072780b0282d80a0103d40f0540702c0a80400f0540b028528e0008
  | 8, 1, 3 => 0x40f503c1501c0b1200080400f0540702c0a3c00080000f0200702c240280070001003c1501c0b1ec007040e303c1501c0b0280080400f054052780b0280080400f01c0b0900a1800080401501c0b0286839c0080000f0200702c0a0700070400f0563a01c0b0280080400f054a001c0b0d40080400f0540b028331480080400f01c0b028600700080400f0540712c0a1100080001003c1501c041100070400f020072780b028008
  | 8, 1, 4 => 0x400f0540502c540280080400f0540b0040a1480083981003c0801c0b0280080401501cd202c0a1a00080400f0563c01c0b0280080401501c0b028331a00080400f0540502c0a000a280001003c1501c0b2d00078ec1003c1501c0b0280080400f0547401c0b0d40080400f01c0b12c0a180008000100540702c351a00070001003c0702c041800070400f2ac1501c0b0d40080000f0540502c0a0700076801003c1501c0b028008
  | 8, 1, 5 => 0x400f6241501c0b0280080400f0540702c0a0023f80400f054072d40b0100082e81003c1501c0b2380080400f0563e01c0b0280083981003c150140b0280080400f0540801c0a1100080400f6c80801c0b0280080001003c1501c0b0281770400f01c0b028608f40080400f0540702db6028008040d503c1501c0b0cc008040b203c7401c0b0280082741003c1502c0a148008040b203cab01c0b02800803c153300702c0a070008
  | 8, 1, 6 => 0x401501c0b028521a00080400f0200702c0a0002d80400f0641501c0b0100080001003c1501c340280070400f0540702ceb0cc0080001003ca301c0b028a27040de03c1501c0a1100083d01003c0801c0b028008274100540702c0a1a00080401501c0b0040a1a00080001003c151dc0502c0070400f0540702c350001a80400f054072d00a1100080403a03c0801c0b0280080400f0553001c0b40800803cab1741501c0b028008
  | 8, 1, 7 => 0x1003c1501c960280070a00f0540702c0a0700080400f0540702c0a5040080400f0540702c0a4980080400f01c0b0286036c0080424003c1501c0b0280080400f054b302c0a1a00080400f0553001c0b0280083d01003c150140b0280080001003c15028441480070001003c1801c0b0280070400f05407278010280080400f0540502c0a1800080400f0540b028041480080a0a70400f0540702c0a8040190540702c0a000648
  | 8, 1, 8 => 0x90c1003c1501c0b0280083741003c1501c0b0280080001003c0b028521800070400f054070140b0d40080400f0564201c0b02800803c1501c0b0289407000800010054072bc0b0280070400f7bc1501c0b0280089041003c1501c0b0280080400f2f40801c0b0280080400f054a001c0a1100080a01003c1501c0b028688040de03c0702c0a1800080400f0540702c0a4440080400f0540502c0a0002d832c1003c1501c0b010008
  | 8, 1, 9 => 0x400f9101501c0b0280080001003c1501c0b028007040d503c1501c0b0100080400f0540702844000ea80400f020072980b0280080a01003c1501c0b0900a80400f2800702c0a1800080400f0547401c0a1100084cc1003c1501c0b0280080001005407028441a00070400f2ac1501c0a1100080400f054076d00b0280080400f2f4150140b0280080a01003c1501c0b0281c80401501c0b028041a00080400f0540700454028008
  | 8, 1, 10 => 0x40b203c1501c0b0d40080400f01c0b02860000ea80400f0540702c0a6ac0080400f054b502c0a14800803c1501c0b0281c001aa80001001c0b028601a00070001003c153400b0280070400f05407029021100080400f2ac0702c0a1800080400f0549e02c2e0280080a01003c1501c0b12c0a8000280400f0540702c0470400f0540702c041100080400f054072780a0100080424503c1501c0b0280080001003c153304b028007
  | 8, 1, 11 => 0x40e303c150140b0280080400f054072a80b0d4008040b203c151700b0280080400f054b301c0b0280080400f0641502c0a1480080424803c1501c0b0280080400f40c1501c0b0280080400f0540702ceb0100080401501c0b028685300080400f05407028440001a80400f0540b02852002478040e303c0801c0b028008041be03c1501c0b0280080001003c1101c0b0280070400f0540702c0a918008040153303001c0b028008
  | 8, 1, 12 => 0xf0540702c3507000732c1003c1502c0a14800892c1003c1501c0b028008000a703c152980b0280070400f0540702c0a0024a80001003c1501c0b1300070400f01c0b028600001a80400f8f00801c0b0280080400f28c1501c0b0100080400f0540702c0a6600082e81003c1501c0b0281780400f0540702c0a4800080400f055b501c0b0280080401501cb502c0a1a00080400f054072780b0d40080400f9241501c0b028008
  | 8, 1, 13 => 0x400f0540b028523e800832c100540702c0a1a00080400f0540702c830280080400f054070140a1100080400f0540702c540d40080400f0581501c0b028008040190540702c0a1a0008000103541501c0b0cc0070400f0540702844580008000102c87401c0b0280070400f1741501c0b02800803c1501c0b028330700087241003c1501c0b0280080400f0540702c35000a280400f055c801c0b0280080a01003c150200702c0a8
  | 8, 1, 14 => 0x32c1003c5a01c0b0280080400f01c0502c0a180008000280400f0540b0285270400f9301501c0b028008040f503c1501c0b0100080400f0540b028441480080400f0540702c0a0020780400f0540702c0a1400080001003cbd01c54028007040d503c1502c0a1480080400f054a002c0a0009f80400f0200702c0a0d40080400f0540702c340280083981003c1501c0b0d40082e81003c1801c0b0280080a0103780f0540702c0a8
  | 8, 1, 15 => 0x9381003c1501c0b02800800010054b302c0a1a000703c1501c0b028520700080400f0540702c320280080a01003c1501c0b5fc0a80400f0540702c0a7480080a01003c152800702c0a80400f0213001c0b0280080001003c1501c240100072740f0540702c0a0700089341003c1501c0b02800803c1501c0b0040a0700080400f0540502c0a0d40080400f0540702c960280080400f0540702c040006480400f0540702c0a000738
  | 8, 2, 0 => 0x400f0544301c0b0280080400f5341501c0b028008000280401501c0b0286870400f0564f01c0b0280080a01003cab0540702c0a80401501c0b028441a00083d01003c1501c0b0d40080400f0540b3ac0a1480080400f055300140b0280087ac280400f0540702c0a8000cb03c1501c240280070400f0540702c35180008040b203c1501c0a110008040b203c1501c0b0287380001003c1501c4b010007040d50540702c0a1a0008
  | 8, 2, 1 => 0x400f054072a80a1100080400f0565001c0b028008040b203c0702c0a1800080400f054074d40b0280080001003c1501c0b35c0070001003c1501c0b1280070400f28c1502c0a1480080400f054cc02c4b0280080a01003c1501c0b028ea803c1501c9e02c320280080400f0540702c350002d80001003c1501c360280070400f1541501c0b0280082e81003c1501c0b0280080a01003c151d00702c0a80400f0540702c0a7fc008
  | 8, 2, 2 => 0x1003c151240b0280070001003c150140b0280070400f0540702844000a280401501c0b028683080080401501c0b3ac0a1a00080000f0540702844070007041dd03c1501c0b0280080400f2f41501c0b0d40080001003c1501c0b3d800703c1501c0b028040700080001003c0801c0b02800703cae0540702c0a0700080a01003c1501c0b0290284301003c1501c0b0280080401501c0502c0a0cc0080400f054072780a110008
  | 8, 2, 3 => 0x40f503c1502c0a1480080400f40c0801c0b0280080400f054cc01c0b0280080401501c0502c010280080400f0200702c0a0009f82740f0540801c0b0280080400f9441501c0b0280080400f054072980b0d40080400f055c101c0b0280080001003c1501cdc0280070000f01c0b028600700070400f054071500a110008040a30540702c0a1a00080001003c0702c0a36c0070a01003c1501c0b0281a80400f01c9e02c0a180008
  | 8, 2, 4 => 0x3981003c0702c0a1800083c8280400f0540702c0a829c1003c1501c0b0100080425703c1501c0b0280080001038c150140b0280070400f40c150140b0280080a01003c156e00702c0a89581003c1501c0b0280080400f9240801c0b0280089541003c1501c0b0280080400f0540702c0a9500080400f0540b028520006480400f94c1501c0b0280080001003c110140b0280070425203c1501c0b0280083981003c1501c0a110008
  | 8, 2, 5 => 0x3d01003c1501c0a1100080425903c1501c0b0280080400f055ee01c0b0280080400f05407028441800080401501c0b028680006480400f0540702c041a0008041ed03c1501c0b0280080400f7381501c0b028008040f50540702c0a1a00080a01003c1501c0502c0a80400f054079600b028008000e603c0801c0b02800703c1501cb502c0a0700080400f055b50140b028008040e303c1501c0b0d40080400f7d41501c0b028008
  | 8, 2, 6 => 0x400f0540702c0a0005f80400f01c0b028600022b83d01003c0702c0a1800080400f0540702c240100080414903c1501c0b028008040154c04301c0b0280080400f054070284433c0089681003c1501c0b0280080a01003c1501c0b0280080400f0540702c0a7c400803c190540702c0a0700080400f0540702c040700080400f0540702c0a4340080400f05407028440002d8000100581501c0b0280070400f2f40702c54028008
  | 8, 2, 7 => 0x83c280400f0540702c0a80400f0200702c0a1a80089701003c1501c0b0280080400f054072980a1100080400f2f40702c0a1800080400f0540702c360280082e81003c1501c3602800803cbd1541501c0b0280080a0102c80f0540702c0a832c0f0540702c240280080400f054073280b0280080400f0540702c4b0100080400f2f41501c0a1100080400f01c0b028600002d80425b03c1501c0b02800832c0f0540702c0a070008
  | 8, 2, 8 => 0x9781003c1501c0b0280082e81003c150140b02800829c1003c1502c0a1480080001003c1502c2e0280070002803c1501c0b0281c70400f9741501c0b0280080400f0540502c0a1a800803c1501c0b028440700080400f0553001c0b0d40080400f0540702c0a001aa82740f0540702c0a0001a8000100544301c0b0280073540f0540702c0a0700080a01003c1501c9e02c0a80a01003c1501caa02c0a82e81003c0801c0b028008
  | 8, 2, 9 => 0xa01003c1501c0b1500a84601003c1501c0b02800803c1501c0b0281c3b80082741003c1501c0b0281a80400f0540b028521a0008040e303c1501c0a11000803c190540801c0b0280080400f0540801c0b0100080425f03c1501c0b0280080400f055350140b0280080401501c0b02868000f780400f0540702cd80280080000f020072980b0280070001003c1502c0a1a40070a01003c1501c0b028a280400f01ca602c0a180008
  | 8, 2, 10 => 0x40e303c0702c0a1800080001003c1501c0b0d40070400f7641501c0b0280080400f0540b028520700080a0e60400f0540702c0a80400f054cc01c0b12800829c100540702c0a1a00080001003c1501cb411000703c1501c0b3ac0a0700080400f0540702c0a8e00080400f0540702c0a0026180001003c150b00b0280070400f9801501c0b0280083d01003c1501c0b1a80080400f054073700b0280080001003c080140b028007
  | 8, 2, 11 => 0x400f054a001c0b0100080400f0540702cb90280080401501c0b028680700080400f0540702c0a9900080400f0540702e630280080001003c151700b0280070400f054cc0140b0280080001003c1502c041480070400f054073480b0280080400f0550b01c0b0280080426203c1501c0b028008040de0540702c0a000648040de03c1501c0b01000803ca30540702c0a0700080400f0540b0900a1480080400f020cc01c0b028008
  | 8, 2, 12 => 0x401501c0b12c0a1a0008000100540702c041a00070400f2ac1501c0b01000849c100540702c0a1a00080000f1741501c0b0280070a01003c1501c0b0282d80a01003c1501c0b028fb80426503c1501c0b0280080400f05407028351100080400f40c1501c0b0d40080401501c0b0900a1a000803c157a80702c0a0700080a0f40400f0540702c0a83d01003c1501c6b0280080400f0540702c350009f80a01003c1501c0b028608
  | 8, 2, 13 => 0x400f2f41501c0b14c0080400f0553001c0a1100080418003c1501c0b0280080400f01c0b028351800080a01003c0801c0b0280080400f0540702c0a41c00803c1501c0b0281c0006480001003c1b01c0b0280070400f0540702c0a8bc0080420603c1501c0b0280080400f01c9e02c2f0280083d40f0540702c0a0700080400f0540702c0a0026682741003c1501c0b0280080400f0547401c0b0100080400f0540702c01028008
  | 8, 2, 14 => 0xf0540702c320280070400f0540702c040001a80400f2281501c0b0280080001003c152800b0289f70a01003c1501ca602c0a80400f4c00702c0a1800080400f0540702c0a4040080400f054079a40b0280080a01003c150140b0280080001003c1501c1e0280070400f0566801c0b0280080400f0200702c0a2500080400f0540802c0a1480080001003c1501c9e0100070400f0540702c0a99c0080a01003cbd0540702c0a8
  | 8, 2, 15 => 0x400f2ec1501c0b0280080400f0540702c0a8000080400f0540702c0a9ac0080000f1541501c0b0280070400f0558801c0b0100084840f0540702c0a0700080001003c1501c0a1100070001003c0702c0a10800729c1003d0401c0b028008040150200702c0a1a00080001003c1501c0b028737040b103c1501c0b028008040de03c1502c0a1480080400f9a81501c0b0280080400f2b81501c0b0280086e4280400f0540702c0a8
  | 8, 3, 0 => 0x100540b028521a00070400f2ac1502c0a1480080400f40c1501c0a1100080400f054070140b0100080400f05407028440009f89781003c150140b0280080400f0540702cb41100082e81003c1501c0b0d4008040de0540702c0a1a00080400f4fc1501c0b0280080426d03c1501c0b0280080001003c0702c0a1800070400f054a002c0a1480080a01038c0f0540702c0a80400f0540702c0a9b00080001003cab2a80b028007
  | 8, 3, 1 => 0x29c0f0540702c0a0700080400f0540b029021480080400f40c0702c0a1800080400f054079b80b0280080400f054072d40b028008040b003c1501c0b0280080400f01c0b028600009f8040152800702c0a1a00080001003c0801c0b0d40070400f0553001c0b1a8008040c703c1501c0b0280080400f01c0b028609180080400f0540b02852000ea80400f054070900a0002d80400f0547402c0a1480080401501c0502c0a000648
  | 8, 3, 2 => 0x40de03c1501c0b0286480400f0540b028520001a8040b203c1501c0b0100080400f0540702c0a45c0085281003c1501c0b0280080a01003c1501c0b02835803c1501c0b028680700080401501c0b02868000ea80400f0540502c0a0cc0080400f0540702c0a002478040151d00702c0a1a00080400f2b80702c0a0700080400f0566f01c0b028008040ab0540702c0a1a00080001003c150140b0d40070400f0200702c0a0cc008
  | 8, 3, 3 => 0x2c87503c1501c0b0280080400f054072780b0100080400f054072a80b01000803c1501c0b0900a0700082741003c0801c0b0280080400f0200702c010280080a01003c154c00702c0a832c1003c1501c0b0280080400f05407028440020789c41003c1501c0b0280080401501c0b029021a000803c1501c0b0281c8200080427003c1501c0b0280080400f054cc01c0b0d40080400f0641501c0b028008040d503c1501c34028008
  | 8, 3, 4 => 0x400f5a81501c0b0280080400f0540702c04000a280400f0540737c0b0280080400f0540702c0a0027283d01003c9501c0b0280082741003c150140b02800803c1501c0b12c0a0700080000f0540702c040700070400f0540502c010280080400f0200702c0a1480080401501c0b028680001a80001003c1516c0b0280070400f0540702c1e0280080400f0540b028528880080407503c1501c0b0280080401501c0b02a101a0008
  | 8, 3, 5 => 0x280400f0540702c0a70001003c1501c0b14c0070001003c1501c6b0280070400f0540702c0a1100080001003c1501c0b0dc0070400f0540702c0a9d40080400f0540702c54010008040d503c1501c0b0280082e81003c1501c0a1100080001003c152cc0b0280070400f0540702c0a3e80080400f054070286a1100080400f0540702e740280080400f0540702ceb000ea83f01003c1501c0b0280080400f9cc1501c0b028008
  | 8, 3, 6 => 0x400f0540702c0a0686480400f9dc1501c0b0280080400f0540502c0a010008041a303c1501c0b0280080400f0567601c0b0280080401501c0502c0a1a00080001003c153000b0280072e81003c0702c0a1800080001003c0801c0a1100070400f01c0b0286a18000832c1003c1501c0b13000803c1501d2c02c0a0700080400f0200702c0a0100083981003c1501c0b01000803c1501c0b029380700080a01003c1501c0b0d4008
  | 8, 3, 7 => 0x400f0540702c04180008274100581501c0b0280080400f0540702c0a0004f80400f0567a01c0b0280080a01003d030540702c0a803c150200702c24028008040c503c1501c0b0280080400f0540702e79028008040b203c1502c0a1480080400f0540702c359e00080a01003c1501c0b0289f830c1003c1501c0b0280080400f0540702c0a3080080400f0540702ceb02800803c150200702c0a0700080001003c150140a110007
  | 8, 3, 8 => 0xf0540b02852070007040b20540702c0a1a00080400f01c0b028609f40080400f0549e02c0a1480083780f0540702c0a0700089f01003c1501c0b028008000f403c1501c0b1a80070400f0540702c359ec0080400f0540702c040002d80009d03c1501c0b0281a70001003c0502c0a1800070400f054cc01c0a1100083d01003c1501c0b01000803c1501c0b0281c50c0080400f28c1501c0b0280080001003c1501c0b120007
  | 8, 3, 9 => 0x400f0540702c0a0028080401501c9e02c0a1a00080401501caa02c0a1a00080400f0540b1500a1480080400f054052d40b02800803c152800702c0a0700080400f01c0b028609500080400f9fc1501c0b0280086081003c1501c0b0280080400f2f41501c0b0100080400f055ea01c0b0280080400f0540b028529f80080400f0540b02852000a280400f0553001c620280080400f020072d40b0280080400f3300702c0a180008
  | 8, 3, 10 => 0x400f054070040a0100080400f0540702c0a002218000103781501c0b0286470001003d0301c0b40800703c151d00702c0a0700083981003c1502c0a1480080400f6301501c0b0280080400f054072980b0100080001501c0b0286807000703cab0540702c0a0700080400f0540702c0a000648000100540502c0a0cc0070400f0640801c0b0280080400f0540702c0aa08008040f503c1501c0b0280080400f05407a040b028008
  | 8, 3, 11 => 0x398100540702c0a1a00080400f0540b02852a100080400f0540702c0a0019380a01003c0702c0a18000832c1003c150140b02800803c1501c0b029020700080401501c0b1500a1a00080400f05407028941100080001003c1501c620280070400f064150140b0280080400f0540702c0aa0c00832c1003c0801c0b02800803c1501c0b0281c000ea80a01003c1501c0a1100080401501c0b02868000a280001003c0702c2f028007
  | 8, 3, 12 => 0x400f0540b028520002d8040d503c0801c0b0280080400f0540702c010d40080412103c1501c0b02800803c1501c0b0281c0001a80400f0540702c6b0280083d01003c1502c0a1480080428503c1501c0b0280080400f01c0b028941800080400f0540b02852180008000100540502c010280070400f0540702c0a000e480a0ba0400f0540702c0a8040e303c1501c0b0100082741003c150b00b0280080a01003c1501c0b0286a8
  | 8, 3, 13 => 0x280400f0540502c0a70401501c0b028601a00080400f0540502c0a110008040d503c150140b0280080400f0540702c351480080400f3bc1501c0b0280080400f0540702c0a190a280400fa201501c0b0280080400fa1c1501c0b028008000280400f0200702c0a70400f0200702c0a11000803c1501c0b0900a0001a8a181003c1501c0b0280082741003c1501c0b0d40082e81003c153000b0280080400f054e801c0b028008
  | 8, 3, 14 => 0x1003c1501c351100070400f0540702c0a51c008a281003c1501c0b0280080400f05407a240b02800803c1501c0502c0a0700080a01003c153300702c0a80001003c9501c0b0280070001003c1501c0b2e40070400f0441501c0b0280080400f0540702c0a000f780400f0200702ceb0280080401501c0b028680002d84601003c1501c0a11000803c1501c0b6540a0700083d0100540702c0a1a00080400f2f41502c0a148008
  | 8, 3, 15 => 0x400f28c150140b0280080400f0550b01c0a110008a301003c1501c0b0280080400f05407028331100080401501c9e02c270280080400f0540702c359ac0082741003c1b01c0b02800829c1003c1501c0b0280080400f28c1501c0b3d80080400fa2c1501c0b028008040bd0540702c0a1a00080400f0540702c0a2b00080400f0547701c0b0280080400f0540502ceb0280080400f28c0801c0b0280080400f054072780a0002d8
  | 8, 4, 0 => 0x40f503c0801c0b0280080400f0540702c0aa380082e8100641501c0b0280080400f0540702c0a0700082c80f0540702c0a0700080400f01c0b02833180008040e303c1502c0a1480080428d03c1501c0b0280080401501ca602c0a1a00080400f05407028444f80080400f0540702c0a1a00082741003c1501c1e0280080001003c0702c351800074901003c1501c0b0280080400f0553001c0b0100080400f0540702c359b0008
  | 8, 4, 1 => 0x40e30540702c0a1a00080429003c1501c0b0280080400f9101501c0b0100080001003c1501c0b01000703c1501caa02c0a0700080a01003c1501c0b0289480400f054072d40b0d400849c1003c1501c0b0280080400f0540702c620280080400f6300801c0b0280080400f0540702e8f0280080400f0200702c0a0006482741003c1501c0a1100080400f054070040a1100080400f0540702c240280080000f2b80702c0a070007
  | 8, 4, 2 => 0x400f0540702c0a0011080009d03c0801c0b02800703c1501c0b0281c000a282741003c0702c0a1800080400f0540702e930280080400f05407028443f80080400f01c0b0040a1800080400f0540502c0a000648a481003c1501c0b028008a441003c1501c0b028008040f503c151240b0280080400f0540702844148008040f503c150140b02800803c1501c9e02c0a070008
  | 9, 0, 0 => 0x400f0540702c0a000a280000f0540702c0a0700070400f054072780b0280080400f054072a80b028008040b203c1501c0b0280080400f054070140b0280080400f0540702c0a0001a80400f0540702c0a4080080400f0540702c0a000ea80400f0547401c0b028008000100540702c0a1a00070400f2ac1501c0b0280080400f054a001c0b0280080001003c1502c0a148007040de03c1501c0b0280080400f0540801c0b028008
  | 9, 0, 1 => 0x1003c0801c0b0280072e81003c1501c0b0280080400f0540702c0a1a80080400f40c1501c0b0280080400f0540702c0a0009f80001003c1501c0b0280070400f0553001c0b0280080400f0540702c0a0d4008040e303c1501c0b0280080400f054072980b0280080400f2f41501c0b0280080400f0540702c0a0002d83d01003c1501c0b0280080400f0540702c0a1800083981003c1501c0b0280080400f0540702c54028008
  | 9, 0, 2 => 0x40d503c1501c0b02800832c1003c1501c0b0280080400f0641501c0b0280080400f054072d40b0280080001003c0702c0a1800070001003c1501c0a1100070400f0540702c0a0100080400f0540702c0a1480082741003c1501c0b0280080400f0540702c010280080400f0540702c0a0cc0080001003c1501c0b0d40070400f0540702c0a2500080a01003c1501c0b0280080400f054cc01c0b0280080001003c150140b028007
  | 9, 0, 3 => 0x400f0540702c4b0280080001003c1501c0b0100070400f0540702c240280080400f0540702c0a0700080400f0540702c0a1a000829c1003c1501c0b0280080400f0540702c0a000648040f503c1501c0b0280080400f28c1501c0b0280080400f0540702ceb028008000280400f0540702c0a70400f0540702c0a110008
  | 10, 0, 0 => 0x1003c1501c0b028007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xff00003fc1ef03c3f077e7ebfc001fff00000380f000000000000000000000f03c00007e7e003030000c0c44000e001b87870000000000000fffc3ff80000003030000c0c47c0fe001bffffe0000706000000e03c00079f93ffffffffffffc000000000000
  | 0, 1 => 0xff0007ffc0000ffffc0007fff00000000000003fff0ffe1f9f800c0c0003031100038006f9f9f80001c1800000380fe301e7e4e0f0e7063c3990e03f8c7f9f9c73334386ccd5706ce18db9797ff0007ffc000000000000000000000000000003ff00ffe00000
  | 0, 2 => 0xffffffffc00000000000000003fc001fff00003ffff00000000000007f83ffe0ffc03ff87f80c03c00000f00600000e01de1e21c0000e180000c1b3863065e5003fc0000ff0780000e01c0000000007f83ffe0fffc3ff87ffefffffe00000003fffffffe0000
  | 0, 3 => 0xe0000706000000e03c00079f9383c39c18f0e64380fe31e000000c0c00030311c0338006e5e5c00001fffffffc00000001ffff000007f83ffe0ffc03ff800003ffffe00000000000000000000ff00000000000ffffc0000000000001fe000003ff00ffe1fe00
  | 0, 4 => 0xff0007ffc00000e03c00079f90000000000000000000001e1e00000000030300ffc03ff86180f83c3800000000380fe31e0000ff3f3fffcfceefffc7ff91e1e07c3c7c18f0e67c7f01ce1e7e700ccc0003331500038006e1e1c7c3c7c07f0e1838f0e301e61b
  | 0, 5 => 0x7f83ffe00e0038c07980c03fc0000ff0780000e01de1e2e0f0e7063c399000000000000003fc0000ff07bc0f0fc1c000000ff000000000f03c3f070000380001c1800000380fe31fe7e7ff0007ffc0000cfb3c0007dfd00000000000003ffffffffffff
  | 0, 6 => 0x1cccd0e1b3355c1b386368000383c39c1800000380fe31fe7e4e3332f1e4ccaa3e4c79c91a1a383031c18c0c44380f001be7e71c0000e180000c1b3800065e53ffffe00000000380fe31e000000000007c001fffc03ff8007f380001c1800003f8ff0001fffc
  | 0, 7 => 0xc0c00030311c1838636e1e1c7fc383e7f0e67c7f0e31e181bff3f3fffcfceefffc7ff9060638f30bc79cc2d339c11b39919200c0c000303110003800680003fc001fff00003ffffffe1fffc00000000000000e0038c00000003000000c0043c0f00019f9fa
  | 0, 8 => 0xff0007ffc000000003fff8000c700003860000306ce18db979700ff00003fc1ef03c0000000007c3c63e70f19bc7f01ce018181c0000e180000f1bf80007fff000001fe0fff83060018c19603e33328e67334ac18c4631659afffffe000000033ecffbde0000
  | 0, 9 => 0xe0ffe7063ff9f000000000000000001ffffffffc7f01ce1ffff00ff00003fc1ec0303e077c7c873334000c0c4706ce18db878700f000003c018000038077878803330000ccc5700ce181b979700f000003c018f03c38077e7e873030386c0c4706ce001b9797
  | 0, 10 => 0x7fffffffffffffff80003fc03e01fff007c00ffc03f806e0f0e00000000ffc3ffff8000000001c00f0e003800e301e60300c0c0e033351c1838636e5e1ffc03ffff00f843f0f03e2060500ff07ffc03e1f03c3f07018147c3c7ffffffffc7f01ce1ffff
  | 0, 11 => 0x1cffd0e1bff5f00000000000007c3c63e70f19bc7f01ce1ffff00ff000000000fffc3fff0000000000000ff003c0f0fc01f9fa00cc000033014f03c06067e7e800001c00f0e03ff00ffe1e603fffffffffffff0e03f8c78000073335c79332ab06ce18da6868
  | 0, 12 => 0xe00f1f0603c660e03c73879f9003ffffff000000000fffffffcfffffffffffffffffc00000003fc001fff00000000000000000e0f0e000000000e03f8c78000003c30000f0c64000ee01fe7e700ff00003fc1ec03006066464bffffe01f0007c00ff001e01fc
  | 0, 13 => 0xf800003e1f03c00f8fe7e7fc000000fffffffff000000031cccd0e1b33553e4c79c91a1a3fc001fff0000000000001e1e0e0f0e000303110e03f8c7e1e1c733340000000306ce18da0000fffffffffffff0fc3ffff8181c03ffe000ffffc0000fffe0003
  | 0, 14 => 0x1cccd0e1b3355f1bf8636ffffffc03ffff00f87ffff1fe21e1dff00000000000fffffff80000000001fe000003ff000001fe00ff0007fffffe00000000000003ffffffffffffc00ff001fffff00f000000000000003807000000000000000003c0f000000000
  | 0, 15 => 0xff0007ffc0000ffffc0007f80383c01c18f0060380fe01de7e6fffffffffffff0003c007ffffc00001fe0fff8000ff001e01fc1cccd0e1b335500038006e1e1f83c39c18f0e67c7f01ce01818ff0007ffc0000f03c0000000007fc063e7f01e00700e0fde1e2
  | 1, 0 => 0xff00003fc1ef03c3f077e00803fc0000ff0783f0f03e2060500fff8003fffff1fc3fff8606c7fffe3e7fffffc7f0fffe181bfffffffffffff0e03c00079f9383c383e70f198380fe31e18181f0f18f9c3c660e03f8c7f9f9c0f0f2061c3cccc13e043b8f8f
  | 1, 1 => 0xff00ffffc03e10fc3c0f8ffffc733343860000306ce18db9794fffff80000000000000007ffff83c39c00f0e00380fe31fe603fcfcf00000000cfb3fef780003ffffe00000003ffff00000000e0000000000000e03c0000000383c39c18f0e64380fe31fe603
  | 1, 2 => 0xf03f80007fff380001c18f0e00380fe301e7e7000000e033340ffc03ff86580c03300000cc05300c018199192e0f0e000303110e03f8c78000003fc0000ff07800000001e1e000fff8003ffff00003fffffffc03ffffe00007fff00001ffe00
  | 1, 3 => 0xff00003fc1e0000000000003ffffffffffffc380fe31fe7e7fffffffffffffffffffff8000070cca386332ab06cee7259794e0f0e706000000e03f8c780003f0001f9e000033ecf0001f7f400fff8003ffffffffc0007fff00000000000000000e0001e7e4
  | 1, 4 => 0xfffff8003fc1efffffffffe7e803fc000000003c0f0fc1c00000000000000000ffc03ff87e00383c39c18c0c44380fe31fe7e7fffffffffffffffc03ff87f80c00001fe0fff80000000000000e0f0e7063c3990e03f8c079f9ffffffffffffffc0f0fc1df9fa
  | 1, 5 => 0xff0007ffc0000f03c00007e7e000001ffffffffff00ffe1ffff000000003fffffffffffffffff80c09c18302203801e304606000ff07f83fffefffc3fff7ffec00000000ff003c000fc01f80200f0c7003c3990e03b8c7f9f9fff335ffffffd4000000000000
  | 1, 6 => 0x1f0f18f9c0000f1fc073806063ffffe0070001bfffffffe0018fcfcf7e7bf3ddcfb3fef7fdfdc7f3f63e7cfddfc7fe1cfb9f9f00fff8003fffff03c3ffffe7effc001ffffff83ffffffe1ffffff0007f83ffe0fffffff87f80ffc001ffff0e03ffffe301ffff
  | 1, 7 => 0xffffffff8000000001ff8fffe400000001ffe7e0f0e7fe3fff9ffc3fffffff9f83c39c18f0e64380fe31fffff00ff07f83ffe0fffc3fff7f80fffffffff00003fffffffffffc1cffd0e1bff5fc1b38636e5e5c03334000ccd54000e18db8787
  | 1, 8 => 0xffffffff80003ffffe01f0007ffffffffe0000ff0f1fffc3c66ffffc7387fff003fc0000ffffbc0f0fffdf9fb00fff8003ffffffffffffffffc03c38000f0e640000e31e000300ff28003fcbef03c3fcf7e7e803fc000000003c0f0fc1df9f8
  | 1, 9 => 0x1c0c10e183044c1b0063004043ffffe01f0007c00ce001a0194fffff807c001f0003c0078001383ff9c18ffe7ff8ffff1fffffffffff063c399fffffffff9f9f83c39ff8fffe4380fe31fe7e700fff8003fffff03c3f077e7ebffffffffffffc000000000003
  | 1, 10 => 0x1c0000e1b3340c1b3863065e5ffc00bfff00283ffff0321fffcffccd7fff3355ffffc636fffffffc3800000003fffffffe0000e0f0e7063c3990e03c006f9f9f83fffc18ffffc380fffffe7e7ff00ffffc03e10fc3c0f88000003fc0000ff07bc0f00001f9f8
  | 1, 11 => 0xffffffffffffff03c3f0700003fffffffffffffffff0001fffc000007ffffffffffffffffffff83ff9c18ffe7c380fe31fe7e7fffff80000000003fc007800007f3343e7ccd57c7fe18db9f9fffffffffffc1e000000000000383c39c18f0e640000e01de1e2
  | 1, 12 => 0xff00003fc1e00003f070000bffffffe0fff83fffffffffe031f0018f9c0060f1fc073806063fffc1fffff078000000000000ffff07ffffc1effffff077fffbffffe00000003ffffffe00000ff0000e180000ffffc0007fff000001ffffff83ff00ffe1ffff
  | 1, 13 => 0xe00007fe00000ffc3c0007ff9000000000ff07800000001f9fa00f0000000000ffc03fff0000000001fffffffc00000001e7e7fffffffffffffc1b38636e5e5c73334386ccd54000000000000ff00fffffffff0003c000ffffffffc1fffff07bc0f0fc1df9fa
  | 1, 14 => 0xfff8003ffff000000000000073334386ccd57060018c19603fff0e7fffc399fffff8c7fffffffffe386ccd57ffffffff9797e330271e4c0883e4c78c11a1a003fc0000ff07bffffffffffff0000000000000f03c3f077e7eb8c00bc7900280390103200000
  | 1, 15 => 0xfff8000001fffffffffffffc003c00000f01bc0f01c001818ff00ffffc03e10fc3c0000181073334386ccd57ffffffffffff0000000000000c1b38636e5e5ffc001fff000003f0f00000604ff0007ffc0000fffc00007ffe383c39c79f3eec380fe31fefef
  | 2, 0 => 0x3fc007807f3ffffe386ffd7c000000000000e0f007063c3980e03f8c779f9c00000000ff003ff00ffe1f8021cccd7f9bfff5fff3bffeffe5c00000380ccd03060018c196030303081840c22304c01080202383c39c18f0e643800e31de7e3
  | 2, 1 => 0xe0c0c706000000e03c006f9f938cccbc79332a8f900e7206800003328000ccaa000039c900003ffffe000c0c47ffffffff87871fff18f9ffc7ef1fc3f3f7e7e87ffc63e7ff1fbc7f01ce01818e0f0e7063c3990e03f8c7f8788003c00000f01bc0f01c01f9f8
  | 2, 2 => 0xffffffffffffff1fc07380606000001fe0fffffff00ffe1fe03e0f0e7063c3990003b807f9f9ffc03ffff000003f0f03e20604ff00e7ffc03810fc3c0c081814733f4386cfd5fc6fe1cdb9f9f1f0018f9c006001c000380000380001c1800000000000000000
  | 2, 3 => 0xffe0003ff9f00003fc78000c03ff8000ffe7fc0f0ff1ff9fb00f0c000303110003b807e1e1f83c39c18f0060380fe31fe7e61cccd0e1b3355c1bfc637e5ffc7f3f63e7cfddf06ce18db97971cccd0e1b3355c180063000003ffffe3e70f19bfffffffe1818
  | 2, 4 => 0xfffff8003ffffffffffff8000c03ffe000000000000fffe000000000000000003e4c79c91a1a3ffffe000ff07bfffffffe0000ff0007ffc0000ffffc00065e5380001c1800003c0f00001f9f8ff0007fffffffffffc0007fffc00001fff0000000000001fffc
  | 2, 5 => 0xffd0003ff5ff03c3f37fe7ec03ff4000ffd7c0000fcde0003ff0007ffc0000ffffc0007e7e383c39fffffffc380fe31fffff000f180003c66000007380000383fffc18ffffc380fe31fe7e7ffff000000000ffffffff00003fc001fff00003f8ff0001fffc
  | 2, 6 => 0xe00007fe00000ffffc0007fff07c0003e70f183c7f01ce01818ffffffffffffff03c00007e7e383c39c18f0e64380fe31f87871f0f18f9c3c66ffffffffffffc000000000000000000001e1e0000007f83ffe0ffcc7ff97f9ac73ff4386ffd7fc6fefcdfffff
  | 2, 7 => 0x1f0f1ff9fffe6fffc3ff87f86c000003e00f183c7001ce01800fffff807c0001ffffffff8001000001ff8fffe7ff00ffe1ffe71cccd0f9f3f77c1b38636e7e7ffc001fff00003ffff0001e7e4ffffffffc0000ffffffff80003ffffffffffffc00000001ffff
  | 2, 8 => 0x1f0000f9c0000f1fc000006063ffffe00000003ff0ffffe0000e3f0ef1e7c3b90e43f8cff9f9c7c3c63e7fffffc7f01ce0181b000007063c3990000000079f9c7fffe3e7ffffc0700fffe00030000000000000f1fc073806063f3f3c00000003ffcffffe0000
  | 2, 9 => 0x7f83fffe000000007ffec7f3f6386ccd57c7fe1cfb979700fffff83ffffffc03fffff80c00000000fff800000ffe00003e0f0e7063c3800e03f8c7f9f9ffc001fff00003ffffffffffffff0007fffffe0ffffc0007fff38cccbc79332a83801e3046060
  | 2, 10 => 0xe0ff07063fc1efe3fff077fff873ffe386ccd7f06ce18df9797ff0007ffc03e00fc3c0f80181783c39fe0fff83ff0ffffffe03e0ffff063c39f0e03f8c7f9f9c73ff400000003fffefffe00001c0007f980000fff380007fe50000000000000000000001ffff
  | 2, 11 => 0x1f0c10f9c3044f1fc06300606003030000c0c4706ce18db9797fffff80000000ffffc636800038cccbc7900000f931e72468680000f800003e1000000f88000403030000c0c44380fe31fe7e700f0c0003c31900038006e1e1fffc39ffff0e64380fe31fe7e7
  | 2, 12 => 0xe0f0e7063ff9f0e03f8c7fffffffffe0000007ffffffffe0000000007f83ffe0fffc3ff87f86ffc007fff00183ffff00e1fffc1cffd7f9bffff0000000000003fc001fff00003ff000001fe000000000000000f03c3f007e7e07c3c600000003c7f01ce00000
  | 2, 13 => 0xfffff807c001ff03fc007fe7f003ff0000ffc7c000e001b8787e0f0c7063c3190e03f807f9f9fffffe0180006400ff001e01e400000000303000003800061e1c0000000000003ffff0001fffc000007f83fffeffc03ff87ffefffffffffffffc0000001e0000
  | 2, 14 => 0xfc00003f01cc0303e077c7c803ffe000ff07fc0f0fc1ff9fae0000706303000e03c00079f9fffffffffccd54000000000000ffffff063c399ffffffff800000303000000000000e001b8784000007fe7ffeaffc03ff87f9afffc39ffffffe4000000000000
  | 2, 15 => 0xe03f8c7f9f9fffffe0060005400ff001e0194000000003fc1ef03c00007e7ebfc3cffff0f39bfff11fe01818ff0007ffc0000ffffc0f8ffff78fcfbc79f3eec380fe31fe7e700ff00003fc1ef1fc3f3f7e7ebf3f3c386ccd573ecffbdf9797
  | 3, 0 => 0xff0007ffc0000ffffc0007ffff8c00bc7900280f931e7246868ff00070600000ffffc0007fff000001fff00f84000000000605ff0007ffc0000ffffc7387fff3fffffc1800003ffffffffe7e41cccd7f9bfff50000000000003ff031fffc0c47ffff001bffff
  | 3, 1 => 0x1c0007f980000ffff80007fff383c38000f0060380fe31fe1e20000000000000f03c3f077e7eb83c39c18f0e67ff0fffffe7e7ff0007f800000ffffc0007f80003fc0000fffffc0f0fc1df9fbff00070600000ffffc00079f9003ff0000ffc7fc0fefc1fffff
  | 3, 2 => 0xccd00033355000006368000c73ffe386fffff06ce18db97971cccd7fffffffc1b38636ffffc00000386ccd54000000019797ffffff063c39900000000000007cfce3e73f3bbc7f0ffe41818e0f0e000000000e03f8c7e1e1000001ffffffffff00ffe1fe03
  | 3, 3 => 0x1f0f1fffcfceef1fc07381e1e3fc03ffff00f84380f030206051c0f10e183c46f1bc07300606383031c18f0e44380fe31be7e7fffff8000001e003fc007807e3fffffc18f0e64380fe31fe7e7e000000000000ffc3fff8000007c3c60070001800f000000018
  | 3, 4 => 0xfff8003fc1ef03c3ffffe7eb8cccbc79332abf9f1e725f9f8fffffffffffffcfb3fef7fdfdc73f34386fcd7706cef8dff7f7ffffffffc0000ffffc0007fff383ff800000003fffffffe0000fffffffffffff000038077878bffffffffffffffffffffffe03
  | 3, 5 => 0xfcccd7e7b3355cfb3c636fdfdf80c09c78332a0f901e7246860e0f3ef063cfbb0e03f9cff9f9c73334386ffd7f06ce18dbffff00fff8000001f000000078000000001fffffffc00000000000000fff8003ffff00003f070000b83c38000f0c64380fe31fe7e7
  | 3, 6 => 0xffff07ffffffe000000000000073ffe386fffff06ceffff9797e0f0e7063c399fe3ff8c7fffffffffe00000003c0f0fc1c0000e0f0e7003c3910e03f8c7f9e1c03fc0000ff07bfff0fffdf9fa0000071e4ccaa000000001a1a000001ffffff8000000001ffff
  | 3, 7 => 0xfc0007e780000ffbfc0007fff3ff33400000003ffff18da0000000000f803c60ffc03ff806003ffffe00000003ffffe31e0000e0f0e7063c3990e03c00079f9003c01c00f0e603800e31de7e3000007f83ffe0ffffffffffffc0000000000003ff00ffe1fe03
  | 3, 8 => 0x1cccd0e1b3355f1ff873ee7e7c7c3c7fffffffc00f00001ffffffccd00000000fffffffe80003fc03e01f00004000f00020004000007f83ffe0ffc03ff87fffc03030386ccd54000e001b97971cff00e1bfc1ef1bfbf077fffbffffe00000003c6fefcde0000
  | 3, 9 => 0xe3332f1e4ccaa0e4079c900003fc00038600003ffff00019794fffff80000000fffc3fff0000073334386fffff06ce18db9797fffff80000000fe3fffc78000003ffffffffffc0000001ffffffffff8e1b3355ffffffff8000073ff400000003c6fefcde0000
  | 3, 10 => 0x3ffe0ffc03ff80000c7f3f6387ccd5f06fe18db979fff0007ffc0000ffc3c0007ff9000001fe0fff8000000001860300ff00003fc1ef03c3f077fffc03ffffffffffc0000ffffffffe3332f1e4ccaa3e4c79c9000038ffffc79ffffc3901fffe0003
  | 3, 11 => 0x1f0f18e183044f1fc07380404383ff9ff8ffffc000000000000fff0e00000000fffff8c780003fffffffffff80000000000000e3332f060c0883e4c79c91818383c39c18ffffc380fe31fe7e7e00007fe3ffe0ffc3fff87ff9ffffffc18ffe7c000000000000
  | 3, 12 => 0xe03327060cc8a3e0c79c11a1a07c3c63e70f19bc7f01ce000000000000000000fffffff87ffffffffe01f0000000ff001e01fc00000000000000fc3c0f88181783030000c0c44380f001b87870000000000000ffc03ff87f80fffffe01f0007c000f001e01e4
  | 3, 13 => 0xff0007fffffe0ffc03ff87f80f83ff800000003f8ffff1e0000ffff000000000ffffff0700000000003e70f198000000001818e0f0e7063c399ffffffffffffc03fc1ffffffffc0f0fc1dffff1cccd0e1b3355c1b38636ffffc03fc0000ff07bc0f0fffff9fb
  | 3, 14 => 0xfffff807c001f003fc0078000383c39c18f0e64380fe31fe7e4000007f800000fffc00007ffe07fffe3e70f1ffc7f01cfe181800fff8003ffff0fc3ffff8181c00000000000000000fffe000300000007c001f00000000007f07f3363e7ccdd707ce18fb9797
  | 3, 15 => 0xe33328064000a000c4001001a07000038600003c0f00001f9f800fff8003ffff000038c78000fffffe00000003fffffffe1818fffffffffc3990000000000003fc001fff00003c6fe0001fffc00fff8003ffff00003fff8000000001fe6fffd7ff00ffe1ff97
  | 4, 0 => 0x1f0f18f9c3c660000000000003ffc39fff00003ffffe31ffffc000007fffffe1ffc03ff87f81c03fc0000ff003c0f0fc1df8020000000000000ffffffffffff3fc035fff00d043f0f00c20605000007f9fffe6ffc03ff87f86ffc001fff0000306ce00019794
  | 4, 1 => 0xfffff80000000ffffffffffffc733f6386cfddf06ce1cfb9797000000003ffff000000000000f8c001c7933280f931e72068681ccc00e1b3014c1b3860665e5873ff4386ccd7f06fe18df97ff1cccd0f9b3f75f1f3873ee7e5c00001fe0fff8000000001fe03
  | 4, 2 => 0xfffff80000000ffc03ff80000383c39f98fcf673e0ffbdff7e7fffff8e1b3355000000000000073335fe6ccd57ffce18dbff971cffd0e1b3355f1bfbf37e5e5ffc001fffccd03ffff18c1ffff00ff18003fc7ef03c3f3f7e7ebffffffffffffc0000fffe0003
  | 4, 3 => 0xe0f0e7fe3fff9000000000000073ff4000ff07bc6fefcdff9fafff0e7ffffff9fffffffffffff83ff9c18ffe7fc0f0fc1df9faffffffe7bf3ddfffffffffdfdff3c39f9ef0e673ecfe31ff7f7e0ffe7fe3fffffffffffffffff83c39c18ffe67f80fff1fffe7
  | 4, 4 => 0xffccd7ffffff5fffffffeffffffffffffffffffffff18dbfffffff0e7063c399fffff8c7f9f9ffc001fffff003fffffc01fffefffffff800000ffffffffff803fc03e000000003f0f03e20000e3332f1e4ccaa000000000000073334386ffd57c6cefcdbff97
  | 4, 5 => 0xfffffffffffff00038006e1e1ffffffff8fffe7ffffffffffe7fffffff83fffefffffffffffec03fc1fe0ffffbff00ffe1fe03fffff807c001f0000000000003f3f3dffeffff7ffcffffffff7fff0e7fffc399000000000000383c39ff8f0e67ff0fe31fffe7
  | 4, 6 => 0xfff0e7fffc399ffffc0007fff003031c00f0e44380ee31be787fffff8e033340ffffffffe580ff3f3df9efcf7706ce18db979700ff07f83fc1efffc3f077ffebfffffffffffffc6fefcdffffffffff8003fc1ef03c3f077e7ebff335fffccd54000000000000
  | 4, 7 => 0xfffffff83ffe00000000000003fffffffffffffff000001fe001cccd001800150033800680653fffffffffffffff00ffe00000ffffffffffffffffffffffe7ebf3ffdf9efff7ffeffffdfffff00f007f83fff8ffc03fff7ff8f80039c1800e04380f03020605
  | 4, 8 => 0xff00ffffc03e10000000000003fc00001f0000000ff000001fcffff07ffc0000ffffff077fff003031fe0fffc7ff0efffbff87fffffffffc399fffffffffffff83ff9c18f0e67f8ffff1fe7e7fffffffff3355fffffffffffffff334386ccd57ffff18db9797
  | 4, 9 => 0xff07003ff9efe3c3fc77ffefffffffe6fffd7ffffffffff97fffff8e1bff5fffffffffffffffffffffffffffffcefffbff97fffffff83ffe0ffffffff80003f3f3df9efcf740000000000001cccd0e1b3355fff3bffee5e5fffff9fffffe7fffffff1fffff
  | 4, 10 => 0xffffd7fffff5fffffff37ffffffffffc00f0e03ffffffffe603fffffffffffffffffffffe5e5f83c3801800064000f001e01e4fffffff83ffe0ffc03ff87f80ffffffffffffffffffe31fffffe0f0e7fe3fff9ffc03ff87f80fffffffffffffff8ffff1fffff
  | 4, 11 => 0xffccd7fff3355ffffc0007fff3ffffe00000003fffffffff9f8fffffffffffffffc3fffffff9ffffffffffff83fffffffffffffff007fffc018fffff8077fffbffffe000ff003fffffffff802ffccd7ffc0000ffffc636ffff073335f86fcf573ecefbdbf797
  | 4, 12 => 0xfffffffffffffc18006306580ffc00000000000000000000000ffcc07fff3014ffffc6067fffbfffffffffffff06ce18da0000fffffffffffff0e0038c07980ffffc1fffffffbfffffffdffff00ff07f83fffe000000000000073335fe6fffd7ff00ffe1fe03
  | 4, 13 => 0x1cffd0e1bff5ff03c3f077e7eb83f39c18fce7738cffb1ff7f7fffffffffffffffffff077fffb8ccca00000000f931e7240000e300071e400003e4c40001a1a073335fe0fff83ffcefffbfe03fcfcf7063c399cfb3fef7f9f9c03fc1fe0ffffbc0f0fc1df9fa
  | 4, 14 => 0xff00000000000ffffc0007e7e003fc0380ffd7bc6f0fcddfffbe0f0e7063c39900038006e1e1fffffe386ccd5706ce18db9797ffffffffffffffffc3fff7ffefffffe000ff078000000000000fffffffffffffffffffffffff3fff3dffffcf77fffffbdfffff
  | 4, 15 => 0x1c0007f9bffe0fff3bff87fe5c7003438600d04060e00c2060500ff00000001e003c0007007e3fffffc18ffe7fffffffffffff003300000cc0a300c39011a1a383ff8000ff07bf8ffff1ff9fa1cccd7f9bfff5c1b38636e5e5c00001c6033280f900e7206800
  | 5, 0 => 0x1cffd7f9bffffffffbffffffffffffe000cc053ffffffff9192ffff00003fc1effffff077e7e800001fe000f803f0003e00601fffffffffffffc03006066464bffffe0000000306ce18da0000ffffffffffffff0003f007e00b83c3800000000000000000000
  | 5, 1 => 0xe0f0e7063c3990e0038c07980ffffffffffffff06ce00019794ffffffffffffffffffff87ffffffffffffff07bfffffffffffe1cccd00000000fff3bffe80003ffffe000f0063ffffffffe1e2fcfcf7e7bf3dd0e03f8c7f9f9c03301fe0fffd3ffc0fff9ff93
  | 5, 2 => 0xffccd7fff3355c1b38636e5e5ffffffffffffffffffffffe7e7fffff8e180000ffffffffe5e53fffc1fffff07bffff0001fffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x49ff024d7fc1ef43cff077e7ebfeaa1fff5547fffff4015fffc49aa024d5541ef43cd0057e7e09303048ac0c450a4e295b8787dbff7c902aae0fffdffffa8a8db7ab0dbfd5c7fdaff695fffffe4a08726941195e97d00579f93ffffffffffffea5a896a15d5c
  | 0, 1 => 0xffaa87ffd551fffffd0057fff36ffdfb75ffbfbfff7fffffbfb64e0c326b43195697da57f9f9f93c39c9af0e657a5feb5fe7e7e4f0e726bc3995e97fad7f9f9cf333478eccd570ece39db9797fffffffffffffa96a25a8575724955f240aab83ff04ffeaa203
  | 0, 2 => 0xfffffffffffffa96a25a857573feaa1fff5547fffff4015fffc92557ff83ffe0ffc13ffaff80d27e80935f507bd0f3e81df9fa3cccd1e3b3355c3b38e76e5e5d27fc0935ff07bd0f3fc1df9fadbff7ffd7fffefffdfffffffeffffff240aab83fffffffea2a3
  | 0, 3 => 0xedaa876fd551ffebfd0057fff393c39c9af0e657a5feb5fe7e72cc8c163b1315c2b38a56e5e5c00000dbf5547c000000015d5c92557ff83ffe0ffc13ffaff80ffffff240aab82a5a896a00000ffaa849000000ffffd00528a824955ffe0fff83ff04ffebfe03
  | 0, 4 => 0xffaa87ffd551fffffd0057fff126a809355507bd0f34015f9f892557db03abe0ffc13ffae980f93c39000a0a017a5feb5ea2a3db3f3edd4fceebd6c75a91e1e06c3c6eda5a5e685a014a145442cccc163b3315c2b38e56e5e5e25699c85f0e197aa4eb4be61b
  | 0, 5 => 0x92557ff83ffe0ffc13ffaff80d27fc0935ff07bd0f3fc1df9fae4f0e726bc399080220805151127fc0935ff07bd0f3fc1df9fa49ff024d7fc1ef43cff077e7eb92821c9a504657a5f695fe7e7ffaa87ffd551fffffd0057fff000000000000015a57695ea2a3
  | 0, 6 => 0x3cccd1e3b3355c3b38e76e5e5f93c39c9af0e657a5feb5fe7e7c3332e1c4ccaa3c4c71891a1a393831c9ad0c657a5f695fe7e73c8881e391115c3b3800465e53fffff240aab83fffffffea2a392557c97eaaffffc13ffaa8d7fb6aa1dbf5547ffaff4015fffc
  | 0, 7 => 0x34c4d1a2b2351c3938e76e1e1c6d698365a5a1a85a0ab4a181b9b1f3cd94bce6a96825a8060622b30b144cc2d321c23a39919224c0c122b031142938a56e1e1ffffffffffffffffffffffffff92557c902aae0ffc13ffaa880d27a80935d507bd0f3681df9fa
  | 0, 8 => 0xffaa87ffd551fa96a0a52d757cf222078e444570ece295b979749ff024d7fc1ef43cf5057e7e06c3c63650f19a85a014a018187daa83efd551ff7bfd0057fff24955ffe0fff83af04bfebde03516651e47334ac38d4e73e59affffff240aab83fffffffea2a3
  | 0, 9 => 0xedffe76ffff9fa82a25805757000000dbf5547c000000015d5c49ff024d7fc1ef43cff077e7e8f333468ac8d470ece39db878740f002043c0185414fa0778788b333058eccc570ace395b979749fa024d7d41ef43cfa077e7e8f323078ec4c570ece295b9797
  | 0, 10 => 0x36fd551f5695da57ffffc9156092aff007d008fc09f806f6f5fc902aae0ffd7ffffa8a8e01419c80f0e017a04eb4be60334c4d1e2b3351c3938e76e5e1ed803f6ca00f842f0c03e2060549ff0122aa901f43cff07292986c3c6fff5f5fe85a014a15d5c
  | 0, 11 => 0x7dffd3effff5fa12a2520575706c3c63650f19a85a014a01818dbff7c902aae0fffdffffa8a8d27fc0935ff07bd0f3fc1df9fa49ee024d7741ef43cde077e7ea4955fec0faf83ff04ffebe603fffffffffffffffffffffffffcf3334a319992b0ece39dacacb
  | 0, 12 => 0xe4a59f26969795e97d52d79f900155edbfffffc0000bfeb5d5fffffffffffffffffff5ad7fff3feaa1fff5547ea5a800015d5cf6f5fc902aae0ffd7ffffa8a8d93c30c9af0c655a5fe95fe7e749ff024d7fc1ee038af0676769b6aa001f0007c00fb001401fc
  | 0, 13 => 0x49aa7a4d556fef43cd0fdfe7e7feaa124000003ffff4014a2a03cccd1e3b3355952654214d4d3feaa1fff5547ff5fb4015fdfce4f0e522b83915e97fad7e9e9cf3334200889030ece39da8283b655fdb2aabe10bc32ffa8181c0155e000aab800000bfea0003
  | 0, 14 => 0x7deed3eff775ff7bfde77ffffed803f6ca00f842f0c03e20605fffffc902aae0ffffffffa8a8e48001fe055403ff044001fe00fffffffffffffa96a25a857571b6aa0dbf5547c00fb00155dfc40f00000280005414fa072828926a809355507bd0f34015f9f8
  | 0, 15 => 0xffaa87ffd551fffffd0057fff393c21c9af04657a5fe81de7e62400836fd551f00020000575724955ffe0fff82a55396b55ca03cccd1e3b3355c3b38e76e5e5f93c39c9af0e64200882014544ffaa87ffd551ffd7ed0057f7f14bc06a50f01e15553e8bde1e2
  | 1, 0 => 0x49ff024d7fc1ef43cff077e7e927fc0935ff07a8aa495435b59005578002aae000002ffa8000c6d7de365afb9a85a0bfea181bffffffffffffffffff5ad7fff393c39125a5a197a5feb5ebabb1b0f18d943c66f7fddf7faeaec9f0f24ebc3ccd8b6e2d7b8f8f
  | 1, 1 => 0xb600fdb2803e10bc300f881814f333478eccd570ece39db9797fffffc902aae0a96a25a80000393c39c80f0e017a5feb5fe6a3fcfcf4802a2c0dfb7fef7a8a8ffffff240aab83ffffd6b4a2a0e4a08400000005e97d00528a8393c39c9af0e657a5feb5fe7e7
  | 1, 2 => 0x6daa836fd551ff6bfd0057fff393c39c9af0e657a5feb5fe7e792557df03bbe0ffc13ffaed80c23300104cc05300c238199192e4f0e522b83915e97fad7e9e9d27fc0935ff07bd0f3d415f9f8005578002aae000002ffa8000e48001fe055403ff044001fe00
  | 1, 3 => 0x49ff024d7fc1ea028250056563ffffffffffffffffffffffffffffffffffffffffffffffffffcf266a78e666d70ece86319794e4f0e726bc3995e97fad7f9f9ff2a21f9e544777edf4015f7f4005578002aae05695f5ad28a8192820c9a504655a5f4015e7e4
  | 1, 4 => 0xfffffedd7fefefffffffffefed27fc0000aa003d0f3fc1ca0a292557ed83fee0ffc13ffafe80f93c39c9af0e657a5feb5fe7e7fffffffffffffffeb3ffaffd7e4955ffe0fff82a50096a15c00e4f0e726bc3995e97fad7f9f9fffffffffffffff5fbfebdfdfe
  | 1, 5 => 0xffaa87ffd551ffd7ed0057f7f24955fffffffffff04ffebff5f00000000000005695da57a8a8f00c09810302207011c2046060dbff7ffd7fffefffdfffffffec01540920ff003d000fc09f802e4f0e726bc3995e97fad7f9f9fffffffffffffea5a896a15d5c
  | 1, 6 => 0x1b0f18d943c66a168052806063fffff245aab9bfffffffea2bbfcfcf7e7bf3dddfb7fef7fdfdcff3f67efcfddf8fee3dfb9f9f49ff7a4d7fefef43cfffffe7efffffffffffffffffffffffffffffffff83ffe0ffffffffffa8fffeb9ffff5e7fffffeb5fffff
  | 1, 7 => 0x92557c902aae0ffd5ffffa8a8c00000dba55464000000015d44f6f5fffebfff9ffd7fffffff9f93c39c9af0e657a5feb5fe7e7dbff7ff83ffe0fffdffffffa8ffffffffffffffffffffffffff7dffd3effff5fe3bbaf76f7f7c9313448ac8d450a4e39db8787
  | 1, 8 => 0x5695da57a8a8ffffff25faabfffffffffea3ffffaf9fffd7d7fffffd52d7fff127fde935ffbfbd0f3fffff9fb005578002aae05695ffffa8a8c01418000a0a000000ab4a000349ff2a4d7fcbef43cff8f7e7e927fc0935ff07bd0f3fc1df9fa
  | 1, 9 => 0x180c10c1030448120042004041b6aa001f0007c00ea001001dc24008002800010002000000013b7ff9dbfffe7ffaffff5fffffffffffb6bebf9fffffffff9f9fdbd7fffafffe7ff5fffffffe749ff7a4d7fefef43cffaf7e7ebffffffffffffea5a896a15d5c
  | 1, 10 => 0x3cccd1e3b3355c3b38e76e5e5ffeaabfff556ffffff4235fffcffeed7fff775fffffde77ffffffffff240aab83fffffffea2a3e4f0e726bc3995e97fad7f9f9f93d7fc9afafe57a5fffffe7e7b600fdb2803e10bc300f88181527fc0935ff07bd0f3d415f9f8
  | 1, 11 => 0xffffffffffffffd7effaf7f7fbfffffffffffffffffd6b5fffc0000036fd551f5695da57fffffb7ff9dbfffe7ffaffff5fffff6daa800000000003ec00500280ff3b47efcdd5f8fee39db9f9ffffffffffffffa96a25a85757393c39c9af0e65705bea1de5e6
  | 1, 12 => 0x5500002a80000002f020000bffffffe0fff83fffffffffea312001890000600140002800003fffe1fffff47ea5a894015d5cffff87ffffd1fffffff077fffbfffff240aab83fffffffea2a3ffaa87ffd551fffffd0057fff24955fffffffffff04ffebff5f
  | 1, 13 => 0xf6a087fe95519ffd7d0057ff900000093555078000000015958d2f57c902aae0ffd5ffffa8a8c00000dbf5547c000000015d5cfffffffffffffebfbaffef7f7cf333478eccd560488108115142400836fd551f0002000057573fffe1fffff47ff5fbfc1dfdfe
  | 1, 14 => 0x5578002aae0000025a800000f333478eccd570e8c39cb9717fffae7fffd79ffffffad7ffffffffff7ceeefd7ffffffffb7b7c332261c4c48a3c4c70811a1a127fc0935ff07bdaf7fd5ffbfb00000000000005414da072828a0800b04000280210002200000
  | 1, 15 => 0x5695da57a8a8c243c01250f01a80a014001818b600fdb2803e10bc300a801810f333478eccd575edf79dfb7b7000000000000042918a56a0a0ed80216ca004042f0c00000604ffaa87ffd551fffffd0057fff393c39cbbf1e6d7a5feb5fefef
  | 2, 0 => 0x14c00500283ffffffffffffea5a896a15d5ce4f0e726bc3995e97fad7f9f9e4955fb60ffb83ff04ffebfa03beddfffbbfff5fff3bffeffe5c41114780ccd030e0439cb96030303081840c22204801080202393c39c9af0e657a5feb5fe7e7
  | 2, 1 => 0xe4e0c726b43195e97da57f9f9f0cccb871332a8f120c620684800112800088a00000218800003fffff6caeafc7ffffffffa7a75bff1add7fc7ef57cff2f7e7e96ffc6b75ff1fa85a094a15958e4f0e726bc3995e97fad7f9f9d26bc09355f07bd0f35415f9f8
  | 2, 2 => 0xfffffffffffffa96a25a8575724955ffe0fff83ff04ffebfe03e4f0e726bc3995e97fad7f9f9ed803f6ca00f842f0c03e20605b600e5b2803810bc300d081814f73f47afcfd5f8eee3ddb9f9f1200189000060014000280000392821c9a50464200800014544
  | 2, 3 => 0x5560002aa8000002fd28000d27fd8935ffa7bd0f3ff5ff9fb64f0c122b83115697fa57e9e9f93c39c9af0e657a5feb5fe7e73cccd1e3b3355c3b7ce77e5edcff3f67efcfddf8fee3dfb9f9f3cccd1e3b3355c3a30e72e5c5ffffff365afb9bfffffffebabb
  | 2, 4 => 0xfffffc902aae0ffffffffa8a8c0155e000aab800000bfea000300000000000001404500108083fffffb75ffbfbfffffffffbfbffaa87ffd551fffffd0057fff3b6aa1dbf5547ff0fb4015fdfcffaa87ffd551fffffd0057fff000000dbf5547c000000015d5c
  | 2, 5 => 0x49ff524d7fe5ef43cff77fe7ec01554000aa9000000bdca0003ffaa87ffd551fffffd0057fff393c39dbff5e7d7a5feb5fffff0005180002860000005280000393d7fc9afafe57a5fffffe7e7fffffc902aae0ffffffffa8a8ffeaa1fff5547fffff4015fffc
  | 2, 6 => 0xffaa87ffd551fffffd0057fff06c3c63650f19a85a014a01818ffffffffffffffd7ef5ad7f7f393c39c9af0e657a5feb5fe7e71b0f18d943c66f7fddf7faeaed028008105006150534015e1e092557ff83ffe0ffc57ffbff88df7ff4fbfffd7fdefffddfffff
  | 2, 7 => 0x9b5f7ff97ffe6ffe93ffaff86c481463600f182850014a01800fffffc92aaae1ffffffffa8a9e4955fffafffe7ff04ffebff473cccd1ebf3757c3b38e76e7e7ffeaa1fff5547fffff4015fffcffffffffffffffffffffffffffffffffffffffea5a896a15d5c
  | 2, 8 => 0x1b0a00d941406a168000006063fffff240aab83fffffffea2a3e6f0ef36bc3b95ed7fadff9f9c6c3c63650f19a85a014a01818000003269411900000000515104955e240aab800500bfea000300000000000000000000000003fbf7f240aab83ffdffffea2a3
  | 2, 9 => 0x36d5551e0000000057560ff3f67cecedd78fee3dfb979792557ff83ffe0ffc13ffaff80c0155e000aab800000bfea0003e4f0e726bc3995e97fad7f9f9ffeaa1fff5547fffff695fffffffffffffffffffffff5ad7fff30cccb871332a8f131c6246868
  | 2, 10 => 0xedff876fffd1ffebfff077fff8f333478eccd570ece39db9797b600fdb2803e10bc300f881817dbd7ffe0fff83ff5ffffffea3e4f0e726bc3995e97fad7f9f9ffffff240aab83fffffffea2a3be8887fb95515fff390047fe500000000000000000000000000
  | 2, 11 => 0x1b0e10d943446a1680420060609303048ac0c450a4e295b8787fffffc902aae0ffffffffa8a8f0cccb871332a8f131c624686800007800002e0000000f8800049303048ac0c455a5f695fa7a764f0c326bc3194293aa56f1f1fffeb9ffff5e7fffffeb5fffff
  | 2, 12 => 0xe4f0e76ffd79f5e97fad7ffffffffff240aab83fffffffea2a392557ff83ffe0ffc13ffaff80ffeaa7fff555ffffff40b5fffcfffffffffffffa96a25a857573feaa1fff5547fffac4001ff5c49ff024d7fc1ef43cff077e7e86c3c62400a18285a014a00000
  | 2, 13 => 0x6daa824fd541ff43ed0057e7f1b7ff0dbfffc7f8aeebd5bdfdfe4f0c726bc3195e97fa57f9f9db6aa001a0006400fb001401e424c0c122b031142938a56e1e1c00000000000015a574014a2a092557ffd7fffeffc13ffaffd6fffffffffffffea5a896a15d5c
  | 2, 14 => 0x48fc02453f01cd434fe077c7c927fc0935ff07bd0f3fc1df9fae4e0c726b43195e97da57f9f9fffffffffffffea5a896a15d5cffffffb6bebf9fffffffff9f9c9303048ac0c450a4e295b878792557ffc7ffeaffc13ffaff92fffffffffffffea5a896a15d5c
  | 2, 15 => 0x5695da57a8a8db6aa000e0005400fb001401b449aa024d5541ef43cd0057e7e26c3cf3650f39aa5a016a01818ffaa87ffd551fffffd055ffff79fcfbcfbf3eedfb7fef7fefef49ff024d7fc1ef43cff077e7ebf3f3d78eecf577edffbdfb7b7
  | 3, 0 => 0xffaa87ffd551fffffd0057fff20800b04000280711142242020ffaa87ffd551fffffd0057fff00000048a00404000000000404ffaa87ffd551fffffd0057fff3fffffedafafe7ffffffffe7e7beddfffbbfff5a96225a857453ffab1fffd5c7fffff695fffff
  | 3, 1 => 0xffaa87ffd551fffffd0057fff393c39810f0a617a5feb5fe3e349aa024d5541ef43cda077e7ebdbd7fedafafe7ff5fffffe7e7ffaa87f815500ffffd0057fa8127fc0935ff07bd0f3fc1df9faffaa87b694119ffffd00579f91b7ff0dbfffc7fdafffd5fffff
  | 3, 2 => 0x4450002224000000e728000cf377e78eeefd70ecebffb97973cccd3eff775fc3b38e76f7f7c0000058e44454000000011514ffffffb6bebf9a96a25a8515106c7ce3652f39a85a096a01818e4f0e522b83915e97fad7e9e9e4955fffffffffff04ffebff5f
  | 3, 3 => 0x1b0f1add47c6ea168052816162d803f6ca00f842f0c03e20605190f10c943c46a12805200606393c39c9af0e657a5feb5fe7e76daa80054001e003ec005007e3fffffedafafe7ffffffffe7e7f6f5fc902aae0ffd7ffffa8a8c242800050001800a000000018
  | 3, 4 => 0x49ff7a4d7fefef43cfffffe7ef2eecb975772fbf1f3c635f9f8fffffffffffffffffffffffffdf3f34f9efcd775edff9dff7f7ffffffffffffffffff5ad7fff3fffff240aab83fffffffea2a3ffffffffffffffd7effaf7f7fbfffffffffffffffffffffffff
  | 3, 5 => 0xfcecd7e7b735ddfb7de77fdfdf08c4b870332a0f111c6246860e4f1ef26bcbb95e97fbdff9f9cf3334fbfddd7f0ece39dbdfdf0000000000000000000000000000000dbf5547c000000015d5c005578002aae000002faa0000b93c39c9af0e657a5feb5fe7e7
  | 3, 6 => 0xfffffffffffffa96a25a857570f377e78eeefd70ecebffb9797edfae76ffd79ffebffad7ffffffffff240aab83f5fbfebca0a2e4f0e722bc3915e97fad7f9e9f6ffdfb75ffbfbfff7fffffbfb0000020c4440a000000001212000000dbf5547c000000015d5c
  | 3, 7 => 0xfdaa87efd551fffbfd0057fff3ffbb524088903ffff79dea2a392557cd82bee0ffc13ffaae80ffffff240aab83fffffffea2a3e4f0e726bc3995e97f08579f9303c19c90f0e617a57eb5fe7e392557ff83ffe0ffd5ffffffa8c00000000000015a04694aa203
  | 3, 8 => 0x3cccd1e3b3355c3b38e76e5e5c24280dbf5547c00a000015d5cfffffc902aae0ffffffffa8a8c9002000a0000400080000000492557ff83ffe0ffc13ffaff80c9303058ec4c550a4e295b97977dff83efffd1ff7bfff077fffbfffff240aab83fffffffea2a3
  | 3, 9 => 0x82112c10088a00840218800003feaa17ce44457ffff4015b7b4fffffc902aae0ffffffffa8a8cf333478eccd570ece39db9797fffffc902aae0ffffffffa8a8c00000dbf5547c000000015d5cfffffdf3bbbf5ffffffffededdf7ff4200aa903defffddea2a3
  | 3, 10 => 0x92557c902aae0ffc13ffaa880cf73b478fccd5f0eee39db979fffaa87ffd551fffffd0057fff24955ffe0fff83af04bfebde0349ff024d7fc1ef43cff077e7e80155edbfffffc0000bfeb5d5fc3332e1c4ccaa3c4c71891a1a20955f040aab802100bfea0003
  | 3, 11 => 0x1b0f18d103864a168052804043ffffffffffffea5a896a15d5cfffae49028280fffffad7a8a8fffffffffffffea5a896a15d5cc3332e140c8a83c4c71891818393c39c9af0e657a5feb5fe7e7f6f5fffebfff9ffd7fffffff9fffffffffffffea5a896a15d5c
  | 3, 12 => 0xc133260c4cc8a3c0c71811a1a06c3c63650f19a85a014a0181800000000000005695da57a8a8db6aa001f0007c00fb001401fc000000000000002810050808079383148ac0c457a5f695fa7a792557c902aae0ffc13ffaa880db6aa001f0007c00fb001401fc
  | 3, 13 => 0xfffffffffffffffeb3ffaffd7fb7ff9000aaa03faffff5ea2a3ffff84902a800ffffff0728a880000012505018000000001818e4f0e726bc3995e97fad7f9f9d27fc0dbfff47fd0f3fc1dfdfe3cccd1e3b3355c3b38e76e5e5d27fc0935ff07bd0f3fd5ff9fb
  | 3, 14 => 0x6daa8007c001f003ec005007f393c39c9af0e657a5feb5fe7e7dbaa07fd5551efffdd0057ffe06c3c63650f19a85a014a01818005578002aae002812ffa8080c00000000000000000294a000300000007c001f0000000000570fb3367ceccdd70fce39fb9797
  | 3, 15 => 0x412200044000a000c4001001a1f6aa0fbf5547fd4fb4015fdfc005578002aae000002ffa8000ffffff240aab83fffffffea2a3fffffffffffffa96a25a857573feaa1fff5547fffff4015fffc005578002aae000002ffa8000e4955ffeefffd7ff04ffebff17
  | 4, 0 => 0x1b0f18d943c66a168052806063ffeb9ffff5e7fffffeb5fffff92557ffabffe1ffc13ffaff81d27fc0920ff003d0f3fc1df8a200000000000005695da57a8a8ed80356ca00d042f0c01c2060592557ff97ffe6ffc13ffaff86ffeaa1fff5547fafee0011dfdc
  | 4, 1 => 0xfffffc902aae0ffffffffa8a8cf337678ecedd70ece3dfb9797000000000000000000000000030cccb871332a8f131c62468683ccc81e3b3115c3b38e0665e59f7bb479fccd7f0eff39df97ff3ecdd9fbb3f75e3f38f7ee7e5c00000da055400000000015c00
  | 4, 2 => 0xfffffc902aae0ffeb3ffaa880fd3d3df9afcf677e5ffbdff7e7fffffdf3bbbf5a96a25a845452fb335feeddd57ffce79dbff977dffd1e3bbb55f7bfff77ededfffbb5fffddd7fffff79dfffff49ff1a4d7fc7ef43cff2f7e7ebffffffffffffea5a8bfeb5d5f
  | 4, 3 => 0xf6f5fffebfff9a94225a857511f7ff4b35ff97bdefffddffbfbffffffffffffffffffffffffffb7ff9dbfffe7ff0fbfe1dfdfefffffff7bfbfdfffffffffdfdff3e39f9ef4e777edfeb5ff7f7ffffffffffffffffffffffffff93d79dbaffe67fa5fff5fffe7
  | 4, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffae7b6bc399fffffad7f9f9ffffe1fffff47ffffffc1dfffefffffff83ffe0ffffffffffa8ed803f24000b802f0c03e20201c3332e1c4ccaa2848218812120f3774faeffd57decefddbff97
  | 4, 5 => 0xfffffffffffffebfbaffef7f7ffffffffafffe7ffffffffffe7fffffffd7fffefffffffffffef6ffdfff5ffffbffa4ffebff5b6daa8007c001f002a000000573fbf7fffeffff7ffdffffffff7fffae7fffd79fa96a208057573dbc39ffaf5e67ff5feb5fffe7
  | 4, 6 => 0xfffae7fffd79ffffff0857fff293439c8af0e457a4eeb5be787fffffdf03bbe0ffffffffeda8ff3f3df9efcf772ecebbdbd7d7dbff07fd7fd1efffdff077ffebffffffffffffffffffffffffffffffedd7fefefd7effaf7e7ebffbb5fffddd7ea5a810815d5c
  | 4, 7 => 0xfffffff83ffe0a96a25a857003fffffffffffffffacd6a1ff5c2c888003800150032800400653fffffffffffffffacffebff5ffffffffffffffffffffffffffff7ffdfbffff7ffeffffdfffffd2f57ffc3fff8ffd5fffffff8e9003948a00e042a0c03420605
  | 4, 8 => 0xb600fdb2803e1094200a801011b6aa001f0007c00fb001401fcffff87ffffd1fffffff077fffadb57ffeafffc7ff4efffbff87ffffffffffffffffffffffffffb7ff9c9afae67faffff5fe7e7ffffffffffffffffffffffffffffbb57ceccd57ffff79dfb7b7
  | 4, 9 => 0xc9ff676d7ff9efebdffd7fffefffffffeefffd7ffffffffffb7fffffffffffffffffffffffffffffffffffffffffeefffbffdffffffff83ffe0ffffffffffa8ff3f3df9efcf76248892815554beddfdf3bbbf5fff3bffeede5fffff9fffffe7fffffff5fffff
  | 4, 10 => 0xffffd7fffff5fffffff77ffffffffffec0faf83ffffffffe6a3fffffffffffffffffffffffffd9282001a00064005b001401e4fffffff83ffe0ffeb3ffaff80fffffffffffffffffffffffffff6f5fffebfff9ffc33ffaffd1ffffffffffffffffffffffffff
  | 4, 11 => 0xffeed7fff775fffffd4257fff3fffffb75ffbfbfffffffffbfbffffffffffffffffffffffffffffffffffffffffffffffffffffffa87fffd51ffffffa077fffbfffffb60ffb83fffffffffaa3ffeed7fff775fffffde77ffffef373df8efcf577ecefbdbf797
  | 4, 12 => 0xfffffffffffffebeb2ffaf7d7ffeaa124000002a5a800000000ffee87fff751fffffde077fffbfffffffffffffafeebffbdfdffffffffffffffffeb3ffaffd7ffffffffffffffffffffffffffdbff7ffd7fffea96825a857562fb77ffeefffd7ff8cffebff17
  | 4, 13 => 0x7dffd3effff5ff53eff277f7fbb3f39d9efce777adffb5ff7f7fffffffffffffffffffaf7fffb0cccb04022280f131c6242020c322061c4440a3c4c50011a1a2fb77ffe0fff83ffcefffbfe83fcfcf7a6be3d9dfb7fef7f9f9f6ffdfff5ffffbf5f3febdfdfa
  | 4, 14 => 0xffaa86dd5541effffd0057efe167fd4fb5ffd7bdef7fddffffbe4f0e726bc3994a93aad6f1f1ffffff7ceeefd7afeebffb9797fffffffffffffffffffffffffffffffb75ffbfaa5a896a15958fffffffffffffffffffffffffffffbdffffdf7ffffffbdfffff
  | 4, 15 => 0xbeddfffbbfff5fff3bffeffe5cd003468a00d040e0c01c2060549aa00054001e003cc005007e3fffffffffffffffffffffffff4133020c4cc0a340c71011a1a3b7ff9935ffa7bfaffff5ffbfbbeddfffbbfff5ebf3affef7e5e0844b86033280f100c6206800
  | 5, 0 => 0xfffffffffffffffffffffffffffffff344eebd3ffffffffb3b3ffff86dd7fc1effffff077efea4801f6c000f802f0403e20601fffffffffffffe97aafae7777bfffff240aab83afeebffa8283ffffffffffffffd6a3faa7f57b93c39000a0a00200882000000
  | 5, 1 => 0xe4f0e726bc3995e833ad2f9d1ffffffffffffffafee96b1dfdcfffffffffffffffffffffffffffffffffffffffffffffffffffbeddfc902aae0fff3bffea8a0ffffffa50fabe3ffffffffe3e3fcfcf7e7bf3dddfb7fef7fdfde6b75ffe4fffd3ffc6fffbff93
  | 5, 2 => 0xffeed7fff775febfb8e76f7f7fffffffffffffffffffffffffffffffdf3bbbf5ffffffffededffffe1fffff47fffffd415fffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 102 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 102 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 660 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 660 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 660 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 660 then wireAt i else 0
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
  | 6 => 20
  | 7 => 356
  | 8 => 244
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf2c69273e195a339c0365556bf0a999dbeaa2dfab093ee6aab4b7e4f80c797197a77d6f5620ae0bd576b5a804df4783b4d940c9846cb4c1a39e75a5b34f3975f34932bbc19a327f318660f520a5482ec
  | 7, 0 => 0x3272b14032574ada2d2626e52cdd6e902cd3970b2bb7946e2ba14e5f2b03ffa72aafe87f26eb0ba526cf67d326c7c58d25b8ea7e2465667b241bded523f414232398168022d4f880228d49a222689d9620e552502095c4822086e9f0200d1e751fd4b6831dd37b561bc856901ba8c35019f6988819a37236195e111b1931313f184c68341838238b16db87d516d19f1c154aff0b14a557e0146ac20b130cb9c812344f2212244500122108601145b3e5105286ac0db22c3a0d69f8b30d4096dc0ce2fe170cbe7aec0c51f0e90b9cd77b0975d7d2091783d608d2564307c4f17b06d3d5a7060a6a3f0562d82e04bc783901c0a2e70140500400ddacaa002bd691
  | 7, 1 => 0x64b2fce3640b0b2163e0daa361b8fef3617e618d6101f15c5f58cc9f5ec9c80b5da550395d81b6995d2738d75cf008d75cbea7345ca815a85c3cee1c5c35b7855be9bf4c5ba40c035a659f5159b50b9859b2f5d35908c12d588dd5fc584ff6c557fc45db548979ee5476faa353f4d42853e2c529510572814fee32ef4deb8f024ddd2f934dcababa4d23f2344a9105ab48be4be247f53279466083eb449cab7f443df342421dfd19420d370440cfa0e0407c88213ef08c283eb9fe2e3e63a63f3db5a0413d7fd1de3d79f0be3caadeff3c7aba583c5a87423c3132a73bf15eaf39a231d337235dc336e9b4de35d32f5834a4212b335a973e32f7a626327e91ab
  | 7, 2 => 0x8b313f378a6c67b389aeb17089a81592893e637789253c35890870db88db1f0e876543ae872eb1a78698f62585d32e1385820d0484e0a4b3846c584a846045eb83d55b4e83b3d10982b9ab558269d182823aeeab816145a280957546800163fe7f7890767e36f1407e1a41d17ddf8e827d6d98b07bfd909a79f7875079a807f8794fb8d078273e627791050e764e922d758df98c756ed074746f70fc744b2fc673fad5ba725cd043719899b970fd26b770c409cc709007b3705096566f63ad416e9a90b96dcdb4226dc9ac696da735336d9071996cf6ca2c6cf4bea56cf2dada6c15e9156bc734426acb282d69af682568d49d9f679e922065a07173659b0385
  | 7, 3 => 0xbaaa81e8ba26f104b7a087e6b777c4cfb7599c14b73af671b6b87180b5a4d64fb38e477eb1bad7c1b14d27d4b12b8a76b076beafb00c6a1baffadb47af12edf9ab8d39dcaa06e06ba890d603a7ce4ed5a616e4bfa5d11986a5131d6fa4acc873a454e127a355d875a2c66c52a2b7fc6fa20951b7a17cfcbda11191f4a02f9283a00816c69ec525f09e57715f9dbfc3e49d8085719d693aad9bccdcfc9b69b2ca9b3bcf879adddd159a80fad19a1f044199e8769b98519b5897acbdb19757991a95c5ea9c94c45f1a93646bf0928f3749916babf390da2e518fcb74758eec82708e13ba918dfc33d78df3f5888deb1aab8dbee48b8cd57b3f8b7973b78b41cc58
  | 7, 4 => 0xe5d9d306e5cf861ae5ba54d6e58bbf71e53031e4e52a800ee3cd5a8ae2a182a8e270f368e2134819e13cfe9de13c4d92e0f0d7fce0943642e0277a65dfdf8bdfdfcc4edcdf752a01df6afa58df293675dedfcd84debad3e1de979f3fde6f68a2ddf1c139dca5f28adb57c61adb126aabdaf427ebdaeafa2fd9310d54d8c49050d8bcdf0bd70629ebd6cee20ad4faffb6d1b7081dcfa4cb5dcf1008b0ceb9b6ddcddc2cc9cdd53e1bcd88a925cd5ae5fbcd221a8cccf611f9cbc0b069c9ebb9fdc952a32ec8844109c7bf2e41c7a5d554c4e86bb0c490a242c254dd41c24e5a2fc16ce0f6c03691f8bf42b562bebb03bdbe31eb63bdb64b1ebd57b953bc40f28b
  | 7, 5 => 0xff71ab92feff169ffef5b678fcef2995fcd4e632fc3f4841fb97cd91fb7b65c8f9ff19d6f905cab7f6819ca5f55246cef51d45bdf4b8e350f477ebd1f3cf99bdf3b14701f3034888f2eaf353f0efa983f01e2c64ef3c85c6ef393e75eefdf988eee682d4ee9f484bee587d50edd6913fed489653ed3d216ceb5b6847ea43a18ae804970ae6e9c486e69c1567e6054f28
  | 8, 0 => 0x3ad1ad2e3a93fdb63a5d6d8d3958a0f3378e462f375cae673681c0203674907335758c3a353ad8eb34b61b21343d60ba31cd2cc231caa44b316d48f4315793512eaf12402e1d54c32dbc729b2d8692982ccb26342b6edaf12aa02e0c29d9da5e298a64c92946da27281f5435276d1af324ebbc0223c8f7f122a83ace227957f71f233dd11dedaf2f1b5837d81b23c1681aea0a4d1a0a9047194af0fa166637bb165c071915d5932113753dcd134c04e312859ef01203cd3d1133706110fb98ac0fccaf800f2555520e0eabe20e0815b50dd52f760d82bce409d68ccf07db97c805dedabf0542e9eb053879fc0449746d03b7b6530373a72900e490f200e34df1
  | 8, 1 => 0x75835276757c98e97506df3b748f851c73ce2ab66ffad12e6fe334a96fdeeb236ce1db266992b6f7696c7d4d68fd01ac687be4eb686b79bd67fd978d6673a3f3661c891c65b7cff065a9e554657e3cb1653f837664fe0ced62c0d36d628e8b8f615fcb716123ef4760e283725dfdfb1f5df503545d9313835b8e454f5ab1743c59d44cdb58d9d417586cdc5d56f6dacc55eec6f453064a7252d9dbb35169f3c250a5f51e4fd5168d4d654bd94d625a1e4d0926484a46c8134999d4f8475dbbe8455186bb4518904744fac76444bce07c43007ac441063c8740fbaa5140c7e7073ff68f7c3ef803273e95daab3d5b38783d421e443c82caf53c1a0eb13b7a38d3
  | 8, 2 => 0xbf203be4bf043721beaa9bedbc493651bbec2fc5bb73ec4ebac7e909b91526ddb8d96746b8c5c946b873dd03b5f3d32ab359fd8cb2f317fab1c03c6db07cfb78aec60e88ae13f666ad8c860fad2b887facd12ef0ac905a35ab8343f3ab2c30bba787170ba58c2264a54897d8a4219285a31aba40a02f27be9f665d639e6b37349db428559a6fb15599a889eb98cdf0cd988a940b96d0746a95f6170295cf9faa95beaa369575775e92e93b1e9222e7708e6174548c564a1f8bbd1c568a1e349e87eccaff87d44ae686ca8c4985618e778552cf1785096e75847d64f584515c62835820f58245fc6c81a96b4a7df89e587c5cd0ed7b9511f57a73dcc5775fe21d
  | 8, 3 => 0xff42f187ff1600c5fbb07c3ffb741cc7fa15893bf9305a69f83aaf27f6ba45b7f65a6128f4d53b27f4985f28f4062968f3b5d1abf110d2ecf0cb414af08bbb4af023cf4befced22eef86a911eb937f53ea6b2033ea52f08fea205b2ae98d012ee90c618ae39c45fae1b418c1e04b7191e02ff8c6dfdc66f4def13f23dccf8335d9ce1a0cd8a178c2d85ec19bd7202886d5785759d3360f72d12c9509d0a04b2ccf539ec1ce88a557ccaea0ebcaea6e3dcad798a1c6961c3bc5d12534c3c94e1ec28895cfc2838668bffa6377bf932072
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x840804204021020004100840804204008020040100020801004021020004100840801004000820040100840801004008020108100
  | 7, 0 => 0x62081000008000004010062081000004000020000200001000000000040000000000800008000000000084080000008000000000200000000008000000000200000000008000000000200000c204000000400002
  | 7, 1 => 0x100000400004000000000080000800002000000000080000400004c4102000008000058820400000000010000040000440100000010000000000200000000000000098820400000000008000000000000000
  | 7, 2 => 0x100000800002000000000080000400000000028408000000a102004010000000b104080000000001000000000080000400002000010000080000000001000000000000000400001000008000000000400002
  | 7, 3 => 0x10000000000400000000010000000000400000000008000000000400000000000000040000200002000008000000000200002000000000000000404100000000000080000200002000008000080000400001
  | 7, 4 => 0x2c4102000008000040000200001000004204000000000000000010000040000000002000009004000000000002000010000080000200001000000000021020000000000000000000000000001
  | 7, 5 => 0x8000080000400002000014204000000000001000008000000000200002000010000040000000002000000000040000000000000000000058820400002000008000000000400002000010000008020000001
  | 7, 6 => 0x800000000010000000000a1020000000000000000040000000000000011004000000400000000010000040000000000620810000000000000002200800000000000000000000010000080000400002
  | 7, 7 => 0x4204000000400001000010000080000000001000008000080000400000000013104080000400002000008000000000400000000008000080000000000000000000040000000000000000000040000400000
  | 7, 8 => 0x10000080000200002000000000000000000002000000000040000000000000010000080000508100000000000000000000000000008000040000200001000000000088020000000000010000080000000001
  | 7, 9 => 0x1000008000040000000000000010000000000000002000008000080000200001000010000088020000000000000000098820400000000008000040000200002000010000098820400001
  | 7, 10 => 0x1100400000040000000000000000000000000100000000004000040000200001000008000040000200001000004000020000000000000004000030810000000b104080000400002000010000040000200001
  | 7, 11 => 0x8000040000400002
  | 8, 0 => 0x8000000000000000000010000000000200002000000000080000400002000008000000000200001000000000000000400000000010000000000000000000000000040000400000000000000080000400002
  | 8, 1 => 0x10000000000000001000008000080000200002000010000080000000001000010000040000200001000000000040000400002000008000040000400002000010000000000400000000010000040000000000
  | 8, 2 => 0x40000400000000010000080000200000000010000040000200001000000000040000400000000000000080000000002000000000080000000002000000000080000000000000008000040000200000
  | 8, 3 => 0x10000000000200002000010000080000000002000008000000000200001000010000000000000002000008000000000200001000008000080000400002000008000000000400001000008000080000200001
  | 8, 4 => 0x10000040000000000000000000080000200002000008000040000400002000010000080000400000000000000040000400001000010000000000400002000000000040000200002000008000080000000001
  | 8, 5 => 0x10000000000400000000008000040000200001000000000080000000000000008000080000400000000010000000000400002000000000000000200002000000000080000200000000010000040000000000
  | 8, 6 => 0x10000080000200001000008000040000200002000008000040000400002000010000080000000000000000000000000000000000010000040000000000000010000080000000000000000000080000000001
  | 8, 7 => 0x8000000000000001000008000040000000001000008000080000000002000010000080000000002000010000000000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 250 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 250 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1519 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 1504 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1519 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 (range_split z7_864 z7_880)) (range_split z7_896 (range_split z7_912 z7_928)))) (range_split (range_split (range_split z7_944 (range_split z7_960 z7_976)) (range_split z7_992 (range_split z7_1008 z7_1024))) (range_split (range_split z7_1040 (range_split z7_1056 z7_1072)) (range_split z7_1088 (range_split z7_1104 z7_1120))))) (range_split (range_split (range_split (range_split z7_1136 (range_split z7_1152 z7_1168)) (range_split z7_1184 (range_split z7_1200 z7_1216))) (range_split (range_split z7_1232 (range_split z7_1248 z7_1264)) (range_split z7_1280 (range_split z7_1296 z7_1312)))) (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split z7_1376 (range_split z7_1392 z7_1408))) (range_split (range_split z7_1424 (range_split z7_1440 z7_1456)) (range_split z7_1472 (range_split z7_1488 z7_1504)))))))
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
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1070 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 1056 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1070 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784))))) (range_split (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848)) (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912))) (range_split (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976)) (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 60 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340246000637571212071728186625980628992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [16, 13]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100867__k11_aux

theorem PEqualNP.Outside.V_meta_100867__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246000637571212071728186625980628992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246000637571212071728186625980628992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100867__k11_aux.upper, PEqualNP.Outside.V_meta_100867__k11_aux.lower⟩
