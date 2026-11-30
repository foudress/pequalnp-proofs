import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113627__k11_aux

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

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfc008000fc0080000000000000000000fc008000fc0080000000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffc0c0fc000000c000c00000000000ffffc0c0fc000000c000c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xc0c0c0c080008000c000c00000000000c0c0c0c080008000c000c00000000000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffc0c0fc008000c000c00000000000ffffc0c0fc008000c000c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_95
def pairsG : List (Nat × Nat) := [(15, 79), (26, 90), (27, 91), (28, 92), (29, 93), (30, 94), (31, 95), (71, 79), (74, 90), (75, 79), (75, 91), (76, 92), (77, 79), (77, 93), (78, 79), (78, 94), (82, 90), (83, 91), (84, 92), (85, 93), (86, 94), (87, 95), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [15, 26, 27, 28, 29, 30, 31, 71, 74, 75, 75, 76, 77, 77, 78, 78, 82, 83, 84, 85, 86, 87, 88, 88, 89, 89]
def r2sG : List Nat := [79, 90, 91, 92, 93, 94, 95, 79, 90, 79, 91, 92, 79, 93, 79, 94, 90, 91, 92, 93, 94, 95, 90, 92, 91, 93]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [98179954465882, 98188510845532]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1def408d
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00ffffffff0000000000000000ffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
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
  | 0, 0 => 0x3c0ff7fffffe03ff007e0f3e3e433c7e7ca8db57c0ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffffffffffffad7eaf3ebe573d7e7ca9db57ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 46), (26, 90), (28, 92), (30, 62), (30, 94), (38, 46), (38, 102), (42, 46), (44, 46), (48, 112), (50, 114), (52, 116), (54, 62), (54, 118), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (70, 102), (74, 90), (76, 92), (78, 94), (78, 110), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (96, 112), (98, 102), (98, 114), (100, 102), (100, 116), (104, 120), (106, 110), (106, 122), (108, 110), (108, 124)]
def r1sG : List Nat := [14, 26, 28, 30, 30, 38, 38, 42, 44, 48, 50, 52, 54, 54, 56, 58, 58, 60, 60, 70, 74, 76, 78, 78, 80, 82, 82, 84, 84, 86, 86, 88, 88, 88, 96, 98, 98, 100, 100, 104, 106, 106, 108, 108]
def r2sG : List Nat := [46, 90, 92, 62, 94, 46, 102, 46, 46, 112, 114, 116, 62, 118, 120, 62, 122, 62, 124, 102, 90, 92, 94, 110, 112, 90, 114, 92, 116, 94, 118, 90, 92, 120, 112, 102, 114, 102, 116, 120, 110, 122, 110, 124]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [116918914264688, 66221288217134, 94687758020698]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 7
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d177c76deb4d54fdfa4900c2cb14e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000000000000000000000000000000000015555555555555556aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | 0, 1 => 0xaa00aa00aa00aa00aa00aa00aa00aa00015554000155540001555400015554282828282828282828282828282828280000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5421b065321a0654319064321806532107665432165432106
  | 7, 0, 0 => 0x5432106
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ff0000000000007ffffffc0007ffe0003ff07fe1ef8380f7c19fc6078ee397d31866d9b4fbffffff80000
  | 0, 1 => 0x7c7f083e60ffc00f801e139f8711c682003fff8001f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff756e16000000291a9ffe558fffe9ad7ff77fe1ef83aaf7d1bfd6978eeb9fd738e6dbb5fbffffffd6e56
  | 0, 1 => 0x7c55082e40528008801e129687114602001aa700016
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 7 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (15, 79), (26, 90), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (38, 46), (38, 102), (39, 47), (39, 103), (42, 46), (43, 47), (44, 46), (45, 47), (48, 112), (49, 113), (50, 114), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 120), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (60, 62), (60, 124), (61, 63), (61, 125), (70, 102), (71, 79), (71, 103), (74, 90), (75, 79), (75, 91), (76, 92), (77, 79), (77, 93), (78, 79), (78, 94), (78, 110), (80, 112), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 112), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (100, 102), (100, 116), (101, 103), (101, 117), (104, 120), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123), (108, 110), (108, 124), (109, 111), (109, 125)]
def r1sG : List Nat := [14, 15, 15, 26, 27, 28, 29, 30, 30, 31, 31, 38, 38, 39, 39, 42, 43, 44, 45, 48, 49, 50, 51, 52, 53, 54, 54, 55, 55, 56, 57, 58, 58, 59, 59, 60, 60, 61, 61, 70, 71, 71, 74, 75, 75, 76, 77, 77, 78, 78, 78, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 89, 89, 89, 96, 97, 98, 98, 99, 99, 100, 100, 101, 101, 104, 105, 106, 106, 107, 107, 108, 108, 109, 109]
def r2sG : List Nat := [46, 47, 79, 90, 91, 92, 93, 62, 94, 63, 95, 46, 102, 47, 103, 46, 47, 46, 47, 112, 113, 114, 115, 116, 117, 62, 118, 63, 119, 120, 121, 62, 122, 63, 123, 62, 124, 63, 125, 102, 79, 103, 90, 79, 91, 92, 79, 93, 79, 94, 110, 112, 113, 90, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 90, 92, 120, 91, 93, 121, 112, 113, 102, 114, 103, 115, 102, 116, 103, 117, 120, 121, 110, 122, 111, 123, 110, 124, 111, 125]
def mpG : Nat := 0x7ffffffffffffffffffffff
def pool6G : List Nat := [98317928132698, 42946574378542, 91513394310768, 98326486675548, 66221305060142, 94687774863706, 98317410905712, 117781883924047, 95791581392988, 67204852379694, 95791585046095, 98317930295386, 94790454423408, 93927955126896, 97990705311834, 116918914264688, 65005829255214, 90409584778352]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 6
  | 6 => 253
  | 7 => 1477
  | 8 => 791
  | 9 => 45
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe289c31f68a647284efe12374a692a193b30838b2c59e029
  | 6, 0 => 0x3204159c319ed99730f33ee8305f99e9303904592dd5a38a2ca0f2f82c37b41b290057a9275ead37270d9af62554cb7b24f74fc1228eb915227f91d721e9184021e9032521a6e7b1213c20d720df12ea205caa80202af72b1f8354b01ea083ca1e09e8df1d6016c51ca7590f1b7d1bfb1a527232198de5fc1849ce9517f6bf5a16eef7de16acae381679f3b214fd1ab31486977c14820ea514705970143726141392437d1382e79a133958aa12a3172311cc76e711a6ed7a0fbb9c320fa8b2f00f8157ff0f1a39050dfdc9e40aa1914809925fae08d0c58a079d6c2406061b6505d6ca4e05730ba2047c4d100425aabe03eb20ac0349388001c6b55201219ede
  | 6, 1 => 0x6f0b996a6d4d492d6c6528196a22ec2767b553d06791845a66f10473665dcb1e6631ae7d64706d476442bbde63187572622bb4b860cce5f66060114a604df15b5f4d35705f0ad68e5f0090775eddcfe05e8ce9ad5c0521f65bbe0abb5bba091b58c0880a55f1f0d754ebdcaf5471ae52500f70394e3ca28f4ad08b3a4a722e714a219f00486797c748401b45473c67834694c090454981f34525d655442f1a9042a3cf6d410eccb240f291f640b313ba406b17813f8ac88b3f2916b53ee075de3ddbb5d13bf33cf83945415c3846918c37ea9a4a37e1ea7f37dbcef5378053da3701c371368cab0d34dac273342c55b933915a293367634333530b4d32a8b629
  | 6, 2 => 0xac9832e5ac0054b3a7fe0acba6f8ae38a54fc23ea4416bbaa26647dea0a5a9f9a03c5d07a038174ba035da689e6f3c0c9c091d259bac10fa9b69fad99b2fb6a699cd5d7a98aa92bf97ec4790965048c5963ab999951fdce3925b8a38907e80cf900e6e2d8fddd0fb8f53a7978cdb9e198960f985885ee98c8828271487dc5ec087bad80586d45a28865e3c67858214c684d9a14184c119e580a051e9802fb1347fd678f87dda87867d50f09b7c7e62af7c60249c7a193e5479cd74b179b0c5b77923f449791d589178c8d2e6789afcba785a6b48777b720276e08272766e88ec752128087475fd1671fb035871882c837096cdb56f757dd26f617d356f54b340
  | 6, 3 => 0xfdb72b8df7644e26f3a3e8bff3284a41f0d00408edbc9b7cec79bb8deadc0106ea1f7193e98ea022e704dad0e4a3bb6be3a55859e391c077e3577c44e32aa96de3157cc8e2bd823fe26ebe1be1a06740e0a272b6e05d2cebe0247e7edf4548b4dcafa99fdaaf6c77da330bd0d3feda02d1ef4e40d07fd519cf8ef8eccec49cddcebdc6aaceadb294ce6db12dce522e14c9c92c99c8425451c7c79299c4a6284dc360cc60c2dbc266c18e893ec18e6182c07b6d12bf2e0c2ebe358edfbdf8c20abcb0bba9b96108cfb8775904b78ef1bab5a9a660b3a0530ab36cc8c7b3444b07b2d9ff5cb1c02771af516600ae8590bcadf4fb33
  | 7, 0 => 0x60034db05fab79005e8b3f905d5497305cb050505b5f86d05adbcb6059c0ea305809f570538722e05386cf705362ebb0534e27e052e909a052a474c0508f76c04d04f7504c8ed3704c274a2047e33be046c66430453a716044f8bc20439375003d1490503bc41f303b4ae7b03ab2eb5039fdf87037b898703688d65031330370308337903037fac02e3c52702dd727602d6b59702bc342702af43b602a8b17402a5da070285c8da027938940268c7ad02451e7e02225ac9021f21580218019b0217f6ea01db182601d9bbc601c8edaf01c1c8eb01c0a2e701844485014b17eb010daddf0104198300e3454100bd3370005fcfe3005a07ef002483ea0009e06e
  | 7, 1 => 0xdebac260dba13390d69f8b30d65691d0d634f9d0cea597a0cd142340ccb350e0c902a490c7697f70c5e15e80c56ccd00c52c6710c52304c0c51f0e90c3a54940c22cb6f0c18f2de0c0222b40bfe21200bda75390b918e6c0b74babf0b719dfe0b66c6c60b4507a70b37ca880b35b8ad0b20eeb60b1cf3e20aec1de60ac3c2f00ac27edd0a9bb57a0a606dbb0a3ba75e0a3ab76a0a35e04f0975d7d20908571508ff05a508ec05ad08d25643089a90f10891d3ec085d631f0846faa108439c0e084304f007c812d807b3f6a5076ca8b50752c675072f7f9a06eb86ba06ea8bbd06be0791069ee05906931115067fba650679547206702c4b065e0f15064302cb
  | 7, 2 => 0x15c9631715a27d0d157da31b15622a0e153e33c3153bfe36153835661536f5a0152fb4ee152e3375151fd902150382cc14e9bf2214ba806414a27132149189b6146ac20b1424fd271403919013f7d32513f42cec13f3707213ecef131385109f137d159a13525e1413208772130d36ff12e3be4f12a42c2b12a19c30124bebdf124b489e124acf1412373fbc1234443f1217d21811ed677b115dfe31115b862311427efe1105c6a51101aadf10c61fff10c2f5051090d493107ee145106f59aa1050cf870fd04d310fbd7eb90f9bb3750f944e600f68d49d0f51ff090f03be340ee0f71e0ebe6b3c0e9ae28d0e7231730e586b1a0e262e370e150fb00e02eb10
  | 7, 3 => 0x1caf01861cadccc41c98c68b1c8e841f1c76082a1c60ea6b1c58d3871c1b4f211c0c404f1bf5e1041bd7173a1bbca6341bb5f8361baa94c31b8667f21b81a0291b6db82a1b4450571b436b241ae869901ac96d751ac5485f1abab8251aa030a61a8af6b41a7a907b1a756e8c1a20c4701a1c587a1a05dbac19fed26a19edad7f19d9ebef19a37236195e111b1939f47c1931313f19230430190d62d619011df918b82046188ddd571881bb0a1874ded0182d10ee1823ad11180d010817f3691517bf34b4178e88c917643bc316e0664516a86d3f1679f3b2166030cc1651f184162a77ff1625dedb161db57d160187df15f90cac15eb2b8c15e1007b15cf7b88
  | 7, 4 => 0x24b2ba812490f636248f15d72457c973241e76af24115f1d23f4142323ec7f8923e6a35b23daaaca23c61b78237f6d08237cdf75233cdc41231afa2f22ee679722cbbd5722bed4602290d028227764612273fc402271615e22508b89224177ba2238671a22296db4221a2c9c21e866892192358f215ddf9721418647210621ad20df12ea20d44a1520bf63c920b904b820a3fdbf208cfc252086e9f0205bea2e205b4efb202fec442022f7f5201b7f3d2014f6c61ff036351fd811c61ef8e0651ec773911e8624621e502afe1e4bb9171e42d59d1e22fe391e164d8a1e15127d1df8bd821de50b0d1d74b63d1d172a851d1043301cf51ab41cdae5cf1cd19f96
  | 7, 5 => 0x2cc663a72c76e7bc2c6000622c5edd722c46766c2c1954252c0bc31d2bf013192bc090202bbf38c12bba257a2ba56a5f2ba14e5f2b92157d2b57f9062b2ee6b12adb17f52aafe87f2aaf75172a4e6ff52a23f4e02a23497e2a1bc42929e3487529c92c4f2993a3d4293cc1c1293a71f92931c02928fb3b4428e734462899f5ac2891e9e2287a1f8428727a44285c4dd92838604428124cda27daf619279bda77275e42542757fe68274327e3271f0ea227081a1826bb0ee1268b5817267a268c2665a623265d76572650a4c82634f4c426089d152604191425fbf88525ea264325de164a256d331d25615580252993fe251ff9a02514ff3e24e08d7224d1ae5b
  | 7, 6 => 0x33aaa62733a2557d33444f003315346132f0501732bf0662328181fc328060c9326d855932607e9c324a0f433233e70f322ea591322685853204fa4d31fa49f931d5f72f31b117213164e7e8314437103109063e30fc9c9530ea050630e893b330c187483096061d301b0d4630166e8630096b342ffe65202fce003c2fb9dcdc2fa77c282f9746aa2f96fda92f43a2ce2f3605002f30353c2f2788eb2f01fb1e2eeb9d9e2edfd7012edc79862ea3725f2ea2529b2e9e7fe92e802f4d2e6adfe22e44bd4a2e31ebd12e2d98992e2bc1752e2af0ab2e1b1a982e17c79a2e00737b2dd1e7c02dcef4e22dc2dfc42d920e5c2d3c4e342d3b36c72d36a8552d2583f2
  | 7, 7 => 0x3df663cb3d87d9ec3d6d90453d3fa6333cabcc2d3c766e513c763adf3c7613233c5ebc873c338dad3c26095c3c1480e13c1464d73bf33cf83bdd40a63bce382f3bb7bdcc3b8dcaae3b8824803b8770e43b6eb6af3b523aaf3b3596cf3afa2f403ae486833a6dfa2b3a15bdcf39f0f12a39c9e253395d73d23904278738d1d5df38b4604b386169bc384b60d237c0811937b76ed937a12713378487de373c43c536eed57536c2c61036bea9dc36ae2358367e9fd2367e3a4736630e693652973f364a85543633f71236286a7d35e429ae35d2ac59357a787a35286c363524f82634fd8f9434dbcbf634d3c21a34b1ebf234a6bbf3347ab70e343c79b933abf1fe
  | 7, 8 => 0x47cdac8a47bfe51347bc7a9a478b049c47839bf64776b23b472c79c2463da08d4634331746168c2a45cebaee4598f8e745791cda454df6fc452fd3f844db246f448f6a41448c154e44607cb8446036eb443b71ab44390ab243dd4b3943c3903843a169a24398d6e6436df6ca434e2aa44345535f431e0f9142c2937d42b5b8a042a3cf6d429614b6428bfec14286ca7841ebe01041e127b141c1df4a4195e459417fc0944128b85840bdba3d40b572d740ace5ed40445748404389863fd77e7f3fc23a413fb0c2a33fa462ac3f8ec7693f7537c33f61959f3f0ca2f23f0028873ec585cf3ea6761b3ea0d5ee3e87bd2c3e5784fc3e43a00d3e4366243e06d4c3
  | 7, 9 => 0x4fdab0ff4fd24aa64f9b58fd4f8361d94f794c924f475a144edfaee24eddeff44ec9c2a14ea8df604e6f646e4e0cadc64dec75334deb8f024deb255e4de81f684dd8066a4daf738d4da34dc14d974eeb4d7ce0cc4d5c95d24d3320ad4d0eb2024d005ddb4cdeec904cd215fd4cd089404cbf4ce24cafc42b4c83a5fa4c350c634be803844be2eb4c4bda97b44ba9c4c84ba432784b582f4a4b4d97c54b4903c74b49022a4afb42544af7ca634abd17144aa167104a77870c4a50ca294a38a5ba4a1ccfee4991c11b498c6bec496638ed493c11254937278048e27d6448adea2e48a6f85548a0f85a48977e174884a17c485b9b8f48471d16481ce815480faa5d
  | 7, 10 => 0x59775ad4596704bc594ce299593190ac5913de89586b5a9a5821f3d6580bbd9558024fba5801c42a57bd690357896fd057628f555744d1d657070c4f56f8a74456c64e4356bd3f8856b3e7e056b3893556a319c956832d6156650c99560ede9a560b054655e5f96d55d15a3455c1e82855b731dc5595cf54556ef3b3556324d554ff352254ff0d6654ef064354e40c8854c5c3a1549851f0548765b65463fdb55442c47554357bce5428944e5410e65d53fe502253e2c52953d021ab53877f1852b0354c529eb8125270df8152351872522f72ed51f84f4f51b27c0b5155b478513fe7ec5127d968510d252c50977e4d505c8c795025c54b4ff417044fdc9dd4
  | 7, 11 => 0x6289c89c6259bdeb6252acaa6236c44d62369c9161d0533a61c56d4a61c4ca0961b2090b6105ed1760ad96c660927ba8604d690f603d677f60171ebd600897565feaad155fe26b085fd8ab745fd6473d5fb81e025f722f0b5f57bf115f24d4995efdb0f25ef28c9d5ece81bf5ea479365e21f32a5e0501665dfd2e695dfc1d035ddd22a35ddd122b5dd1ec855da366f15d8215b45d2a089a5d2039a05ca815a85c6f7e7f5c5e381e5c4423e25c13b8715c09abb45bf9ce315bf0fa2a5beec3b25bee5de45bc1c96e5ba7b3515b2f385c5b1e81915aaa0b085aa9b1995a9eb6445a659f515a51b0685a3f1ea55a25d2055a04736659fde2ca59e6eac659b96e77
  | 7, 12 => 0x6e3ddf2d6e295eb96dff6f096dee6d9f6d069cc06cf2899a6c9e0db56c895a616c8448876c0ef7276bdbbe3f6bd7c96d6b9f19b56b7c236d6b40a50a6b34f9f16b2975c86b1e4e316b12ba756af45aa56af397156acca3e36a7750716a7398016a3f64176a38353a69fa57be69bac9776989a0f669840b4f694cec216927007e68c920746880bd9d68631a7e67fe436467bbe753679d2e7c67607f7d67479495672b654a66f141da66e9484066b815de6602c52a66028f3c65a3f96a6566451d6548fcf36501af0364f20fea64e7d4c564cfb056641f1403640b0b216401096263e67dd563dcb7f263686534630a18df6309a56b62f2ad8e62ed7c3f62d1bbfe
  | 7, 13 => 0x786ac26e7856e101785591a878273e6277f5cd5477eb28e977d7ebe677d0a06477967ecd7791900277658d677713c9a176ec3a3b76b37fda768628ac766efcd776658cb37664c19b76547652763c33367625c9ff761b0032760eb67b7603029975d8b59375d861e6759330d2755bd4ce75517b8274c34c0c7481677e746f70fc744b2fc67447234b7404f1e473a2ad45739859d4738459b9736600f473631c9172226be5721d0e8e71ee1d6671c4e781719afeef718e1014713c407e70e66c69709b34bc708c04e070509656703d20ac702ed8587020e91c701d973e6fea429c6fe36aab6f14064c6f0d31046ef1ab4c6ee49ddb6e93a4626e7d7d3d6e57fb53
  | 7, 14 => 0x82483f6781d5aa268168d1ec81141d2980b06233809a223980761e00806b993a8031dae57ffcc4f07ffa9d427fefb15a7f6653577f570ff07f0d5c5f7ef8e5e47eeebb767edf43b67ea358697e8f65687e5bbcb07e36f1407e1cc0b37e1641fe7e09bf007e0913087dc3de7e7d7fd5b67d78da657d58310d7d573e807d0d2faf7d0a8db37d06107c7d033f977cff4c067caee35a7c8e66227c8b92417c09507f7bfd909a7bd4fcb57b7562417b6994847b6057077b4e07a07b35e3317b35cfc17b286e4b7b2246947b0f8c157af6e92c7aa2ea437a9af9cf7a58dc8c7a33cbf279f6d08479a807f879507ed479269ed078d1f4b478af36c178975718787a557c
  | 7, 15 => 0x8d1a424e8d0962348cb4192a8c8f94688c4661908c3351a28bee0bd78b34b7658b0bbf8b8ac96ee18aa8e5f58a93a1ca8a891d6489fc154189f3052f898c180c897912928973e9a4896d434e895177728900c82c88eb1ddf88dc4f8288d4e9c9884a06e7883da61f880498fa87e2a9a887e11ea18737080086e9adc286d2dcde86a4b7d68698f625868ac88b864f6fe985caad4c85b558cd85ad787d856969d584c8866884b54a5f848f9194847892e4845e76be84554d61842ce847840328a083d8973a83c67bf483bdb7d783bc0cd483b5fb2483af9dc383a36f53836a57f8832734518320314982be731782bdd06b82b9ab558269d18282649a20824d892a
  | 7, 16 => 0x99890587997bbba7993a6305992c23bd98f0df7498c5d58398935c5e98840e31983c5c4797bb0c79979656a297422e43972ba9739709c67596e4dc7b96908a20965f42d8963ad88e95ffada995738f3a950e31d494e3145094cd206b94b45690948a098a9458c1d993e5cbe993da54a193b4f316939971f69329b46892addc809254013c91d10b01919a97cf91945fd991594fe8913fc5b29113a2ba90fc68cc90fb7e4b90faa97290c3ec4d9079741d90660a74902e9d638fae9acb8f7116658ed7b53c8eb62a0d8e999fa78e756af48e4eecf88e4e612b8e1d882c8e112fb38e0bc07a8de4625f8dc931fe8d8fe7568d4c72af8d391bff8d2739828d1c1ad5
  | 7, 17 => 0xa5df2d46a56f79faa5577d20a541e7aea500c3e0a3c6529da3b43106a38b0130a323c780a3120dc9a30fcab5a2feb719a2d4b0bba28f9fb3a28ae4e9a279b444a2470266a1d88848a1b31c21a1631757a13bc272a0c97d869fd19a899fabd1cf9f7181e09f4f3b7b9f473ef19f3b1ca49f215fbd9ef5815a9ee672889e85bb699e6b8d929e57715f9e3c8ef89e1e2fe69e0341399dede79d9dbfc3e49d94ea5e9d6834e89d577f529d0b531e9cc42ee09ca0039b9c444d279c1b8ba89c1426b59bab27c59b92527f9b680f909b0d9c679b02a3d69a71029c9a5d01ff9a552cae9a3e72399a1ae87b99d39a8b99a96ef699a7df6a9997dd09998ff080998be164
  | 7, 18 => 0xb5371cfab50cda0bb4ec0e2bb4acccbbb4ac0da2b48a66c7b3cdb8f7b32dd002b2d0ee38b2b65ccfb24ac5edb2115aa0b1f69d32b1cfdef2b17be717b16d63a3b0eb5c7fb0a24d24b0a1dc5ab0040d53aff6235bafa095e0af9c5338ae996afaadc0bf04adbefb81ad7b7eb6ad633cd1ad3a037dacf8b329ac9d4b7eac82173dac5bd2c7ac564c50ac2c6002ac05a4c8abdbf015abbc4773ab90ada9ab8d39dcab5dfb1eab4a57d0ab40e85fab3fa912ab392a54ab2b35feab1e6490aafa63baaaf7b587aa9420a4aa85986ba9de97f6a9998792a8d1e28da84c7657a8472532a7df69cca7699ab9a75ba966a7466edca6eefa16a6a8f0bfa67dce7da626a7f1
  | 7, 19 => 0xc5bbbe75c5afee9bc56630fac506b13dc4ab7bbcc47e3942c3636e54c3246cf4c24e5a2fc1dcdf04c1bd966dc18604b2c17e92afc1609695c11c134cc10ff2eac1031900c0f11e14c0c99b53c049af93bfee87bcbfdf6843bf7ad17dbf6e1062bf6b63e0bf55ebf3bf40bc43bf3fd4d6bf071140beb062d7bdd2b3b4bdab94d2bd67066dbd0920ddbce80808bcb499b3bcb49530bbed455bbb8b5491bb0557aabace1b3bba9aa7d2b9f86aa8b9d3c315b9bf6210b951b987b9509c4ab8dfe71fb8c36772b89a4bd5b87b23b3b875425cb84bc6d0b80069d2b7e32fddb7a1f54db777c4cfb64e9fcbb5f03dbbb5e996d6b5c72fceb5a4d64fb5663557b54488ca
  | 7, 20 => 0xd723b091d71006a7d6cee20ad69cd7bbd66a4724d654ba97d5fe0f03d56132d8d4b8aee9d4ac1b9bd4820b5bd43ee6d4d3984e2ad345fb93d2f06e18d1c1258dd1b12bfdd17678aed15ac8aad14c61b5d130158dd0e5cc5ed0e5aa67d045cd86d02833bacf765337cf407144cf007eb0ce85770ace522e14ce26e691cddc2cc9cdd53e1bcd679067cd3d5fe9ccfe52cecc88d239cc6544b9cbedf5bbcbc5e90bcbb78f08cbaf31f0cb82671bcb37e1d1cb308965ca4e20e1ca0578e5c9dbe0cfc9bcb42bc9363893c8ca003fc8c84686c871f6cbc861f688c8425451c813aa97c7d6f5bac7699c7ac73325f5c72e71cbc6f4f36dc6ac3bd8c66a243dc5eadf37
  | 7, 21 => 0xe776c717e74bdd42e73c13c8e716cb7ce685ffaae65869afe603d098e5e5d6b4e5d3c32de5661d35e4fa7372e4d7559fe485ba91e4205b86e3fe676ce3e634bee37b7936e2aa5bc4e1e899f6e1dce7c6e18005fce144e1cae0f8803fe0a04c60e02fe6a6dfdd4bbcdf281c36deea97d0de50faa1de1a2cf5dd53bd86dc8abbcedc71d6f2dc3e8f5edc2fbf57dbb82133db8828b0db57c61adb234179db2135bedb0b6f7cdaf1cd85da5b08afda17b84ada117184d9ec8cf9d9e84218d9c18a4bd98405e5d8c49050d8b8d13ed8444f58d83a5d53d8233b4ed7eff94dd7b888aed7b762f6d7a57b10d7835ce7d76134f7d755e02bd74b9fccd73a597fd72631af
  | 7, 22 => 0xfc16a82bfc098cb2fb9fd784fb5e3d05fb0291e7fb0084e5fad40a08fa5e49b4fa06cc4ff9ceb346f9a9375ef9573119f90b2011f8d54773f86ff6def7f624edf7ae3510f7a09d8df78595cbf766e720f72cb833f6e9a8adf6be1b59f6ba9977f665e77af5dd898ff5c84f53f51b9b1bf50b5f9ef4c4b163f48dc47df417d57ff41548bef29d48ebf2713c5bf26323a3f09c7637f06eead0f008d9a9efd70c9eef2bee39ee587d50edb1d2a7ed565736ed36b700eca9b022ec7bd2e2ec171f70eb63acf4eb50b2f4eb477ce2eb22e140eb1ba777ead661aceab89a10eaa3ed8be95de944e8bdf12de8b96856e8439837e824142ae80056d4e7ffb40ee7e1bd1e
  | 7, 23 => 0xfe8e9fb3fe3e28e3fd1e2335fc792c06fc5978d2
  | 8, 0 => 0xfccaf800f4b63b70f3fa5900ebf39420e0815b50dadfa5a0d1f0d050cd5cba30ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c0d30c80bfe0a830bec28f30b8bc3500b66c6c60b0609310abeb7b10ab35a530a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a2c15650a1fa6d609de22d109d68ccf09c00ece0958a757091c8009089092cb0833f08107db97c8074f616d072f7f9a072b442106f8520306eb5efe05dedabf05133d1404d9263804c06354048b09aa0449746d03b7b653039fa6b50335e21d030b9f2e02c61e3b02b2e7c002b1b26b029f3d03019e540101701e9d0163536b0149a9e5012c9525011ae94c006724390028e6e600274461
  | 8, 1 => 0x1df557b81dedaf2f1da0ad9c1d6cc1251d29cf891d12c60c1cf51ab41cb620801bfa5e071b7a5e6c1b5837d81b2c93f61afe2ed51ac0a6871ab270b81a8a871e1a69146e1a19358c1a0a904719adf713198c7073194af0fa19056fde18f6971718d249fc1884162217beeb92179e92531795e8971783eafc168f19c115ecdf7b15c9f8f41526407d14e4c6381472a59a1467593814577e26144d75e41424fd2713f2b34813e03d4013b9b29913b0aa69139e092c1398ef5013741cbf13525e1413172ba712afea60127e084312125046120d0f3e1203cd3d12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b10fb98ac10cf47f7100673930fd78a7a
  | 8, 2 => 0x2e5e87332e5ad0f42de250752dc2dfc42d9c2f0a2d85324f2d137bb42c6d94d32c6412602c54b4db2c07c3d52b7606152b61d0852b57d14a2adb030f2a92cbe42a7f57d22a4383fa2a23fcd82a134ad92a03bd0c29cf964b29bd37e2294880552946da27292cd5a028f77bf628e43b1e28d33cda28501ec7283e128927b71d74279ef9052770017726e82b0126404a90263c19f42629e4ba2617efd52603f20d25cf8ed2252c39f925050bbd24bbdf5924582c8423c8f7f1237cdf7523771c992337f35b22cbe4a522643afd224ab559224177ba21746136216a7a5e211ed87820fe59dd20d44a152073dbac20413c611f598dcd1f233dd11e8624621e4a28f4
  | 8, 3 => 0x3c82caf53c5548163c47a3c83c1a0eb13bef7fd43b6409d33ac240543ab903833a5d6d8d39def1f939c157c739b9f00639a40a0839a231d33958a0f3394fb8b4392c4c5d391d2efe38e1339038b5980337db8c5937839df337599ab23758d8c136c21e2336b8da2f36703943360b263135d682b2357b3705351f4ba5351f28e73517af4534fd8f9434a6bbf3348ca9593415ef49340a2dc333fa8a6f3380ffa73320e7c33271372f326090e2322fe9df321af59831caa44b31b98c5b31b1172131a90883316461b0315b8c383158e5f73157935130f8a76830ef0df930be633530ba657c2f407caf2f2788eb2efb36e42eeb9d9e2ecb0af82eaf12402e816181
  | 8, 4 => 0x4bb054c54ba432784b7de2204b68370a4b4f885c4a3e124249d14abc4982a83a497468f2493fdda948c49ed04884a17c48812873485d335648262bfc4824f9f147aa8650479eb2bf4747e7a84732c7a14729fcca4719203d46a7880d467d24f346710d20465f838145c4a49d4553225e455186bb451304ac44fac76444cc331244a1f912449bf73f4464ac9d4424224d43ef3faf43ce3f71431145a443007ac4428f55044273a13c41f729fd41dca50e41ce8a67416b83fa4129e34b4123d2d440fbaa5140cb005240bb7374404bf1994005044c3fb6052e3f96d4a93f6bf1183f2081f13ea9d6383e95daab3e8e344a3e70b6583d421e443cecc7523ceb4816
  | 8, 5 => 0x5ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d7a22bc5d2578a05d220a4f5d16d8ca5ccd19515c99a7b05c5f392f5c09abb45b0a368f5abc8ed05ab1743c5a659f515a3189ca595bcad858d9d41758afec9557b36da457897d185709eed657071c3856f6dacc56bc14ea561f193b55b0691a555817c954faa4b654b439e85464510053580fea52f4ce4052d9dbb352c743405288adbf5287781551b693ab5148bef54ff417044fd860234fb656414f8361d94f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d625a1e4d2c78994d1f0d0a4c976bcf4c3413564c197ce34beff0934bda97b4
  | 8, 6 => 0x73d65445739aba4d736600f4735d9251731551ac72f0848b72d33a1172973ea371ed8a39709f29e0709007b3706ee5426fe334a96efb5b9c6ecdba586e9f6f316def1a866ddf391b6dc9ac696db13d6a6d7021b16d58edfc6c21c35c6bdfc9916bd100ab6aad1ab56a9e979869a020e96990f250698745fb67fe436467fd978d67c38335679d2e7c66a00faf66963696668492776633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb16548fcf3650d0185648b31c7641f1403640b0b2163ce40ab62e4a8246256236e6252acaa623d59bb61ea5a3f61c4ca0961ba2ea661aab76f615fcb7161437d3a6123ef4760de9ed75fdbcaf95faa0f485f42f66a
  | 8, 7 => 0x85618e7785096e7584554d6183f51b858379858d8335bccb8319792382bdd06b8269d1828245fc6c81a96b4a81825f1681609163815e91d780bf2f29808328c380761e007fdacc907faddb687ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e22d36f7dc3de7e7caee35a7c64df8a7c5139427c29ac4f7be7163e7be224367be06ce07bc5fc4b7b6994847b4f81ea7a915ed17a72d5957a4a86af79eed83c79eac4a4796de2c779413ee2781bbe88781b5a2d7761408c775fe21d76f5200b76ce8273768084537656ba3b7610422375f5044775d9148e75a3384475846a72757c98e9757993917546e97a7506df3b744b2fc67432ac4a74202eff73f2d574
  | 8, 8 => 0x9ac5a49b9a74c3bf9a6fb1559a1ae87b99f3538199563c299953801d98a02c33988a940b980b978697a08bf0973ed5bb971b78fa971576b3960e6f8095f617029575775e9422854893ef512a93bc194993b4f316936e5d7d92e0a5cc92b76c1d925f47ca924c0e4492251e769193bfe8916cbbed913f15cc913ca0a890bff9e9904481bd9016997d8ff294fe8f7e85b78f1371988e53f6198e51afca8d8d8c8c8d3fc2168d0962348cf9d90f8c11d1b58bf9ac1f8b313f378addefd28a59084f896c6154891d8b7388f3d1a288d9bf08887fc317887d9a7e8836d176878f7c00873a7812869920c3867a87588679d8ee863e8dca85e9baae85d3cf8785a5fba6
  | 8, 9 => 0xb359fd8cb3491b5db3294770b2de2e72b21132e4b1e4d48fb1b9b89cb1a8d921b0a24d24afb0dd90ae97cbcaada8e087acd12ef0ac905a35ac72f642ac36fad4aba938e9aba72f48ab8d39dcab24231eaaf8f363aa83b7faaa2928b5aa0ea173a9fe99aea9dcb0daa9a9ef92a8b166afa8836763a87d0737a86d7689a7b45779a7a52599a7699ab9a7325707a729c84aa6cad64ca69ea38aa6132c8fa5e1048ba5979a20a595d4a4a53e5d47a51d260fa4c972f6a2bcd0bba2856c09a22ad984a1798e48a0cdf1f5a01ea3699fe86e8d9fabd1cf9f7083209ed6f20d9ea809f79e80c2f39e6b37349e57715f9d7dd3be9d4e86f59c8471599c702a6a9b272991
  | 8, 10 => 0xd271b2e9d134612bcfe6e6c3cfe6bf07cf7e006acf2a06eacecdbb2dcd8669b3cd75390ecd3d5fe9cd1d64afcb0bf4d2caea6e3dcaada87dca5fb61aca4e20e1c9d64155c93813c2c8ca003fc88e04d1c8056c20c7d6cdfec6baaf4ac57e8c6bc57678aac56e85b2c4c3a943c397ce49c31a71ffc29e68eec2938dd3c2797b39c23db30dc22f99e2c2054b3fc1c7c6d9c01f313fc007f3c7bffa6377bf6fd654bf45b7d7be91cc00be3cff8dbdab94d2bda79e73bd919daabceb6dddbc61b383bb73ec4ebb314856bb004d94b94a71c2b9344ae2b917cd8fb91526ddb8d96746b8a6039ab88be143b77b7096b777c4cfb5c96880b4c678f3b428e0a8b36f1e86
  | 8, 11 => 0xf16dda4df0f52b22f02010b5f00a7f76efd70c9eef8f5aa1ef83ac5cef463ff4ee5c5056ee43f5cfedc89cd9ed235708ec02065ceb6e52dfe98d012ee90c618ae7b46f4be7489cb8e56d3d5be5439b84e4fa4eb6e4ee52bee48b24f7e3db6be9e39c45fae25122e0e1b418c1e144e1cae02ff8c6dff6d8e6df7e4a35df632782df3590d5df281c36deea97d0deb32517de635fcdde1a2cf5dcdb46dbdbfc84aadb9cc1d4db6181a4db194a79da117184d980a4dad96314cbd8bf007fd8a058a1d85ec19bd8233b4ed7575791d744e4e4d702bf77d6d774dfd64c5e49d5e16ecbd5785759d54dbb4ed54d50f2d513ef94d4f48d21d4950c5cd4029aa7d3261dd9
  | 8, 12 => 0xffdc5800fea82cddfe1aa226fe02d276fd7c02acfbec77adfbb07c3ff7e6fda7f7705476f6e3b16bf6ba45b7f685e5c2f65a6128f649ea54f5d284e5f52ca743f4eb2b32f4a87c20f425906ef3e99500f29d48ebf2806609f2301733
  | 9, 0 => 0xfbec77adfbb07c3ff7e6f7f4f4ea3e47dec9a6b6dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95b777c4cfac905a35aa83b7faa11191f4904481bd867a875885e9baae7be7163e6aa6156163e0daa35e7a48b85c4f4d0e5c19f3644d8b8bdc475dbbe83f2081f13dd5d1c13d421e4436c21e2331caa44b30be63352eaf12402a92cbe4227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffffc0c0ffff80800000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000fc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c080808080c0c0c0c080808080ffffffffffffffff0000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ff00ff0000000000ff00ff0000000000ffffffffff00aa000000000000000000ffffffff00000000ff00ff0000000000ff00aa00ff00aa000000000000000000ff00ff00ff00aa00ff00ff0000000000ffffffff000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xf0f0f0f0f0f0f0f0f000f00000000000ffff0000ffff00000000000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaff00ff00aa00aa00ff00ff00ff00ff000000000000000000ffff8080ffff8080ffff8080ffff8080
  | 0, 3 => 0xa080a080a080a080a080a080a080a080cccccccccccc8888cccccccc0000000000ff00ff00ff55ff00ff00ff00ff55fff000f000f000f000f000f000f000f000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cccccccccccccccccccccccc0000000055555555555555555555555555555555cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 4 => 0xff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f0f0f00000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffffffffffffffffff00aa00ff00aa00ff00ff00ff00ff0000000000ffffffff00000000fffffffff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f000f000f000f000ffffffffff00ff000000000000000000ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000cccccccc88888888cccccccc88888888f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0aaaaaaaaaaaaaaaa0000000000000000ffffffff00000000f0f0f0f000000000
  | 0, 6 => 0xffff0000aaaa0000ffff0000aaaa0000ffffffffffffaaaa0000000000000000ffffffffffaaaaaa00000000000000000ff00ff00ff00ff00ff00ff00ff00ff0ffffcccc00000000ffffcccc00000000ff00cc00ff00cc00ff00cc00ff00cc00cccc0000cccc0000cccc0000cccc0000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 7 => 0xff00ff0000ff00ffff00ff0000ff00ffffffccccffffcccc000000000000000033333333333333333333333333333333ff00ff00ff00aa00ff00ff00ff00aa000000ffff0000ffffffffffffffffffffffffffffaaaaaaaa0000000000000000ffff0000ffaa0000ffff0000ffaa0000ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 8 => 0xaaffaaffaaffaaff0000000000000000ffffffffffaaffaa0000000000000000ffff0000ffff0000fffffffffffffffff0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000fff0fff0fff0fff00000000000000000
  | 0, 9 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0aa00aa00aa00aa000000000000000000ffffffffaa00aa000000000000000000ffff0000ffff0000f0f00000f0f00000ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00ff00aa00ff00ff00aa00aa0000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 10 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8cccccccc888888880000000000000000f0f0f0f0f000f000f000f000f000f000cccccccccc00cc00cc00cc00cc00cc0033333333333377773333333333337777ccc0ccc0ccc0ccc0cc00cc00cc00cc00ffffcccc00000000cccccccc00000000ff00aa00ff00aa00ff00aa00ff00aa00
  | 0, 11 => 0xff00ff00ff00a000ff00ff00ff00a000f0c0f0c0f000f000f0c0f0c0f000f000ff00ee00ff00aa00ff00ee00ff00aa00fcfca8a8fcfca8a8fcfca8a8fcfca8a8ff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffff0000ff000000ffff0000ff000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 0, 12 => 0xcccccccccc00cc00cccccccccc00cc00ffffccccffff88880000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000aaaaaaaaaa00aa000000000000000000aa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff00000000ffff0000ffffaa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 13 => 0xffffffffffffaa000000000000000000ffffaaaaffffaaaa0000000000000000cccccccccccccccccc00cc00cc00cc00fc00fc00fc00fc00cc00cc00cc00cc00f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0fffff0f0ffffa0a0fffff0f0ffffa0a0f0f00000f0f00000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 0, 14 => 0xffffffffffffaaaaffff0000ffff0000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8cccccccccccc8888cccccccc888888883f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ff0f0f0f0f0f0a000f0f0f0f0f0f0a00000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffff00000000cccccccc00000000
  | 0, 15 => 0xcccc8080cccc8080cccc8080cccc8080ff00cc00ff008800ff00cc00ff008800ffff0000ffff0000ff000000ff000000fc00cc00fc00cc00fc00cc00fc00cc000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0000000000005555ffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 1, 0 => 0xffff0000ffff0000000000000000ffff0000fcfc0000ffff0000fcfc00000fff0fff0fff0fff0fff0fff0fff0fffffff0000ffff0000ffff0000aaaa0000ffff0000ff000000ff000000ff000000ffffffffff00ff00ff00ff00ff00ff00f0f0f0f0f0a0a0a0f0f0f0f0f0a0a0a0ffffccccffffccccffffccccffffcccc
  | 1, 1 => 0xffffffff00ff00ffffffffffffffffffffffaaaaffffffff00000000f0f0f0f0f0f08080f0f0f0f0f0f08080cccc3333cccc3333cccc3333cccc3333f0f0c0c0f0f08080f0f0c0c0f0f08080ffffaaaaffffaaaaffffaaaaffffaaaa0000ffff0000ffff0000ffff0000fffffffff0f000000000fffff0f000000000
  | 1, 2 => 0xfcfcfcfcfcfcfcfc0000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffff00000000cc00cc0000000000ffffaaaa00000000ffffaaaa0000000088008800880088008800880088008800ffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffaaaaaaaaffffffff00000000ffffffffffff88880000000000000000
  | 1, 3 => 0xffffaaffffffaaff0000000000000000cccccccc8c8c8c8ccccccccc8c8c8c8c0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ff0000000000000000000000ffff00000000ffffffff00000000ffffa800a800a800a800a800a800a800a800f0f0f0f0f000a000f0f0f0f0f000a000f0f0f0f0f0f0a0a0f0f0f0f0a0a0a0a0
  | 1, 4 => 0xff00ff00ff00ff00ff00fffffffffff0f0f0f0b0b0b0b0f0f0f0f0b0b0b0b0ff00cc00ff00cc00cc00cc00cc00cc00aa00aa00aa00aa00aa00aa0000000000ffffff00aaaaaa00ffffff00aaaaaa00ff000000ff000000ff000000ff000000ccccc0c0ccccc0c0ccccc0c0ccccc0c03c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c
  | 1, 5 => 0xfffffffffcfcfcfc0000000000000000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c00000000000ff00ffffffffffffffffffffff0000ffff0000cccc0000cccc0000ff00ff00ff00ff00cc00cc00cc00cc00ccccc8c8cccc8888ccccc8c8cccc8888ffffffffaaaaaaaaffff0000aaaa0000
  | 1, 6 => 0xffffff00ffffaa00ffffff00ffffaa00ff00ff00ff00ff0000ff00ff00ff00ffffffaaaacccc8888ffffaaaacccc8888cccccccc00000000cccccccc00000000ffffc0c0ffffc0c00000000000000000808080808080808080808080808080800f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0cccccccccccccccc3333333333333333
  | 1, 7 => 0xff00f000ff00f000ff00f000ff00f000fffff0f0fffff0f0000000000000000003ff03ff03ff03ff03ff03ff03ff03ffffffffffa0a0a0a00000000000000000ffffeeeeffffaaaa0000000000000000ffffffffff00aa00ffffffffff00aa00fffffffff0f0a0a0fffffffff0f0a0a0aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 1, 8 => 0x55555555ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffffffffffff00ff00ff00ff00cccccccccccc8888cccccccccccc8888ffffffff0000000000000000ffffffffffffeeee00000000ffffeeee00000000cccc8888cccc8888cccc8888cccc8888fafafafaaaaaaaaa0000000000000000
  | 1, 9 => 0x888888888888888880808080808080800000aaaa0000aaaa0000aaaa0000aaaaff00ff00ff00ff00ff00ff00aa00aa00ffff0000ffff0000aaaa0000aaaa0000ffffc0c0ffff8080ffffc0c0ffff808000ff00ff00ff00ffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff00ff00ff00aa00ff00ff00ff000000
  | 1, 10 => 0xffffffffff00ff00ffffffffff00ff00ffffffffffffffffffff0000ffff0000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffff5555ffff5555eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000
  | 1, 11 => 0x5500550055005500000000000000000088888888888888888800880088008800aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeecccccccccccccccccccccc00cccccc00ffa0a0a0ffa0a0a0ffa0a0a0ffa0a0a0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffff8888ffff88888888888888888888
  | 1, 12 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa33333333777777773333333377777777afafafafafafafafafafafafafafafaf00000000550055000000000055005500ffffcc00ffffcc00ffffcc00ffffcc00ff00ff00aa00aa00aa00aa00aa00aa00faf0faf0aa00aa00faf0faf0aa00aa00cfcfcfcfcccccccccfcfcfcfcccccccc
  | 1, 13 => 0xffffffffaaffaaffffffffffaaffaaffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8aaaaaaaa88888888aaaaaaaa88888888fffffffff0f0f0f0fffffffff0f0f0f088888888888888888888888888888888ffff0000ffff0000fffff0f0fffff0f0333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaa
  | 1, 14 => 0xffffff00ffffff00ffffff00ffffff00aa00aa00aa00aa00fffffffffffffffffcfc0000fcfc0000fcfc0000fcfc00008888888888888888000000000000000044444444444444444444444444444444fafaaaaafafaaaaafafaaaaafafaaaaafff0fff0fff0fff0fff0fff0fff0fff0f8f8f8f888888888f8f8f8f888888888
  | 1, 15 => 0xff00ff55ff55ff00ff00ff55ff55ffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f0f0f0f0f0f0f000f0f0f0f0f0f0f000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaa0000aaaa0000fafafafafafafafafafafafafafafafaaaaaaaaaafafafafaaaaaaaaafafafaf
  | 2, 0 => 0xffffffaaffffffaaffffffaaffffffaaffccffccffccffccffccffccffccffcc55505550555055505550555055505550ffffeeeeffffaaaaffffeeeeffffaaaa11115555111155551111555511115555ccccccccccccccccccccccccffffffff00000000aaaaaaaa00000000aaaaaaaa00000000555555550000000055555555
  | 2, 1 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaa00ffffaa00aa00aa00aa00aa00bbbbbbbbbbbbbbbb33333333333333330f0f0f0f0f0f0f0fffffffffffffffffffff0000ffff5555ffff0000ffff5555fffffffff000f000fffffffff000f000ffffffffffffffffcccccccc00000000ffffffffaa00aa00aa00aa00aa00aa00
  | 2, 2 => 0xffffffffccccccccffffffffcccccccc333333333333333333333333ffffffffffffffffffffaaaaffffffffffffaaaafffff0f0fffff0f0fffff0f0fffff0f0aa00aa00aa00aa00a000a000a000a000ffffafafffffafafffffafafffffafafffffffaaffffaaaaffffffaaffffaaaaffff888888888888ffff888888888888
  | 2, 3 => 0xafafafafafafafaf0000000000000000cccccccccccc0000cccccccccccc0000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffff0000ffff0000ffffffffffff000088ff88ff88ff88ff88ff88ff88ff88ffffffeeeeffffeeee0000000000000000cccccccccccccccccccc0000cccc0000
  | 2, 4 => 0xffffaa00ffffaa00ffffaa00ffffaa0050505050505050500000000000000000bbbbbbbbbbbbbbbbffffffffffffffffffff5050ffff5050ffff5050ffff5050f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffbbbbffffbbbbffffbbbbffffbbbb
  | 2, 5 => 0xaaaaaaaaaaaaaaaa8888888888888888ffffffff88888888ffffffff88888888aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeffffffff888888880000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa000f0f0f0f0f0f0f0f0f0f0f0f00000000ff00f000ff00f000f000f000f000f000fafaaaaafafaaaaa0000000000000000
  | 2, 6 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fc00f000fc00f000fc00f000fc00f000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fffffffffffffffffcccccccccccccccc
  | 2, 7 => 0xffff0000ffff00ffffff0000ffff00ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8faaffaaffaaffaaffaaaaaaaaaaaaaaaaffffccccffffccccffff0000ffff000000ff0fff00ff0fff00ff0fff00ff0ffffffffffffffff0f00000000000000000fa00aa00fa00aa00fa00aa00fa00aa00f0f0f0f080808080f0f0f0f080808080
  | 2, 8 => 0xff00ff00ff00ff00ff00cc00ff00cc008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffff5500ffff5500ffff5500ffff5500aaffaaffaaffaaff00ff00ff00ff00ffaa00a000aa00a000aa00a000aa00a000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8
  | 2, 9 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0bbbbbbbbbbbbbbbb0000000000000000ffffffffcccc8888ffffffffcccc8888ffffaaaaaaaaaaaa0000000000000000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaafffff0f0fffff0f0f0f0f0f0f0f0f0f00000333300003333ffffffffffffffffffaaffaaaaaaaaaaff00ff0000000000
  | 2, 10 => 0xeeccaa00eeccaa00eeccaa00eeccaa00aaaaaaaaaaaaaaaafafafafafafafafaffffffffffffffffc0c0c0c0c0c0c0c0aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaa2222222222222222afafaaaaafafaaaaafafaaaaafafaaaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a00000000ffffffff00000000cccccccc
  | 2, 11 => 0x888888888800880088888888880088000000ffff0000ff000000ffff0000ff00ffffffffaa00aa00ffffffffaa00aa00ffffffffffffffffff00ff000000000055554444555544445555444455554444ffffaaaaffffaaaafffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 2, 12 => 0xffffffffffffffffcc00cc00cc00cc0033333030333330303333303033333030ffccaa88ffccaa88ffccaa88ffccaa88ff88ff8888888888ff88ff8888888888f0f0f0f0a0a0a0a00000000000000000aa00aa00aa00aa00aaaaaaaaaaaaaaaa00005555000055550000555500005555ffffccccffffcccccccccccccccccccc
  | 2, 13 => 0xccccccccccccccccccc0ccc0ccc0ccc0cc88cc8888888888cc88cc8888888888aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a005050505555555550505050555555555fe00fe00fe00fe00fe00fe00fe00fe00ff00ee00ff00ee00ff00ee00ff00ee008888888888888888ffffffffffffffff33ff33ff33ff33ff33ff33ff33ff33ff
  | 2, 14 => 0x33333333333333333030303030303030f0f08080f0f08080f0f08080f0f08080ffffaaaaff00aa00ffffaaaaff00aa00a0a0a0a0a0a0a0a0ffffffffffffffffaf00af00af00af00af00af00af00af0055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff55555555505050505555555550505050
  | 2, 15 => 0xaaaa8888aaaa88880000000000000000ccccccccccccccccccccccccc0c0c0c0fafaaaaafafaaaaaf0f00000f0f0000050505050505050505050505050505050000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc0c8c88888c8c88888c8c88888c8c88888e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a0
  | 3, 0 => 0x5f5f5f5f000000005f5f5f5fffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffaaaaffffffffffff00003333333333333333ffffffffffffffff5555555555555555550055005500550055555555550055005555555555005500ffffaaaaffffaaaaffff0000ffff0000ffffffffffffaaaaffffffffaaaaaaaa
  | 3, 1 => 0xffffffffffffa0a0ffffffffffffa0a000ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555babababababababababababababababa03030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00cccc888888888888cccc888888888888bb33bb33bb33bb33bb33bb33bb33bb33
  | 3, 2 => 0x8880888088808880888088808880888088cc88cc88cc88cc88cc88cc88cc88ccffff0000ffff000000ff000000ff00003333333333ff33ff3333333333ff33ffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffaaffaaffaaffaaffaaffaaffaaffaaccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0ccccccccccccccccc8c8c8c8c8c8c8c8
  | 3, 3 => 0xffffffff50505050ffffffff5050505000ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafff0f0f0f0a000a000f0f0f0f0a000a000eeeeeeeeeeeeeeee00000000000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaf0f0a0a0f0f0a0a0f0f00000f0f00000
  | 3, 4 => 0xccccccccccffccffccccccccccffccffa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaffaaffaaffaaffffffffffffffffffffffffff55005500ffffffff55005500cccccfcfcccccfcfcccccfcfcccccfcfffffaa00ffffaa000000000000000000f0f0f0f0f000f000f0f0f0f000000000ffff8888ffff8888ffff8888ffff8888
  | 3, 5 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffff0000000000000000000000003333000033330000333300003333f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff0000000000555555555555555555555555f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3
  | 3, 6 => 0xff00ff00ff00ff00f000f00000000000cccccccccccccccccc88cc88cc88cc88f0f0f0f0f000f000f0f0f0f0f000f000ff00ff00ff00f000ff00ff00ff00f000ffffffffffaaffaaffffffffffaaffaa0000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaafffffffffffffffffa00fa00aa00aa00fa00fa00aa00aa00
  | 3, 7 => 0xffff8888ffff8888000000000000000000000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefff0fff0fff0fff0f0f0f0f0f0f0f0f000007777000077770000777700007777cccccccccccccccccccccccc8888888800555555005555550055555500555555
  | 3, 8 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaffffaaaaffffaaaafafafafafafaaaaafafafafafafaaaaaa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff0000ffff0000ffff0000aaaa0000aaaaff00ff00ff000000ff00ff00ff000000aaaa8888aaaa88888888888888888888aaaaafafaaaaafafaaaaafafaaaaafaf
  | 3, 9 => 0xff00ff00aa00aa000000000000000000ffff0000ffff0000ffffff00ffffff00ffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee00000000000000000033333333333333330000ffff0000aaaa0000ffff0000aaaaff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300
  | 3, 10 => 0xafafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffffccccffffcccc000000000000555500000000000055558a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8aaa00aa00aa00aa00ff00ff00ff00ff00
  | 3, 11 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00000aaaa0000aaaa0000000000000000ccccccccccccccccccffccffccffccffccccccccccccccccc0c0c0c000000000bbffbbffbbffbbffbbffbbffbbffbbffffffffffa0a0a0a0a0a0a0a0a0a0a0a0f000f000a000a000f000f000a000a00055555555555555554444444444444444
  | 3, 12 => 0xfffffffff0f0f0f0ffffffff000000000f0f0f0f0f0f0f0f0f000f000f000f00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecc888888cc888888cc888888cc8888880000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00aa00aa00aa00aa
  | 3, 13 => 0x8888888888888888aaaaaaaaaaaaaaaaa0a08080a0a08080a0a08080a0a08080fffffffffafaaaaafffffffffafaaaaaffffaaaaaaaaaaaaffff000000000000ff00ff00aa00aa00ff00ff0000000000f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0f0f0a0a0f0f0a0a00000000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 3, 14 => 0x33333333000000003333333300000000ff00ff00ff00ff00fc00fc00fc00fc0055555555555555550000000000000000aaaaaa00aaaaaa00aa00aa00aa00aa00ffffffffffffffff0000000000ff00fff000a000f000a000f000a000f000a000af0faf0faf0faf0faf0faf0faf0faf0f0000000000000000ffffccccffffcccc
  | 3, 15 => 0xff00aa00ff00aa00aa00aa00aa00aa00ffffffffffffffff0f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcccccccccccccccccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0c000c000c000c00000005500000055000000550000005500ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff33333333
  | 4, 0 => 0xffff0000ffff0000ffffffff00ff00ff00ff00ff00ff00ffffffffffffffaaaaffffaaaaffffaaaafffffffffffffffff000f000f000f000ff00aa00aa00aa00ff00aa00aa00aa000000555500005555fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f000f000ff00ff00ff00ff00ff33ff33ff33ff33
  | 4, 1 => 0xffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaafffffa0a0ffffa0a0a0a0a0a0a0a0a0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaaff00aa00ff00aa00ff000000ff000000ffffffccffffffcc0000000000000000ffff0000ffff00000f0f00000f0f0000ffffaaffffffaaffffffaaffffffaaff
  | 4, 2 => 0xf0f0a000f0f0a000f0f0a000f0f0a000b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b00f0f0f0f0f000f000f0f0f0f0f000f00ffff5555ffff5555ffff0000ffff0000ff008800ff008800ff008800ff008800aaffaaffaaaaaaaaaaffaaffaaaaaaaaffff0000ffff0000ffff0f0fffff0f0ff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 4, 3 => 0x5555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fff00ff0088008800ff00ff0088008800cccc8888cccc88888888888888888888ffccffccaa88aa88ffccffccaa88aa88ff00fc00ff00fc00ff00fc00ff00fc00aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 4, 4 => 0xfafafafaaaaaaaaafafafafaaaaaaaaaffffffffffaaaaaaffffffffffaaaaaaffffffffffffffff333333333333333388aa88aa88aa88aa88aa88aa88aa88aaff00c000ff00c000ff00c000ff00c000ffffffffbbbbbbbbffffffffbbbbbbbbffffaaaaffffaaaaff00aa00ff00aa00ffff0000ffff0000ffff0000ffffffff
  | 4, 5 => 0xff00ff00ff00ff00ff00ff00cc00cc00ffffffffafafafafffffffffafafafaf0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff00000000000055ff000055ff000055ff000055ff00005050000050500000505000005050
  | 4, 6 => 0x44004400440044004400440044004400ccccccccccc0ccc0ccccccccccc0ccc0ffffaa00aa00aa00ffffaa00aa00aa0000000000555555550000000000000000ffffccccaaaa8888ffffccccaaaa888800000000aaaaaaaa0000000000000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033
  | 4, 7 => 0xafafafafafafafafaaaaaaaaaaaaaaaac0c0c0c0c0c0c0c00000000000000000ececa0a0ececa0a0ececa0a0ececa0a0000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaa0000ffff0000ffff0000f0f00000f0f0aaaaffffaaaaaaaaaaaaffffaaaaaaaa00000000505050500000000050505050
  | 4, 8 => 0xffffffff0000aaaaffffffff0000aaaaffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc0000000055ff55ff0000000055ff55ffffffaaaaffffaaaaffffaaaa00000000ffffffffffffaa00ffffffffffffaa00
  | 4, 9 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00f0f0f0f0a0a0a0a0f0f0f0f000000000c0c08080c0c08080c0c08080c0c08080ffff0000ffffaaaaffff0000ffffaaaaff0fff0fff00ff00ff0fff0fff00ff00ffffffff00000000ffffffff00ff00ff00000000ffffaaaa00000000ffffaaaa
  | 4, 10 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00005555ffffffff00005555fffffffffafafafafffffffffafafafaffaaaaaaffaaaaaaff000000ff00000000ff55ff00ff55ff00ff55ff00ff55ffeeeeeeeeaaaaaaaacccccccc00000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000
  | 4, 11 => 0xffffffff00000f0fffffffff00000f0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f00550055555555550055005555555555000000005555555500000000ffffffff00005555555555550000555555555555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbccccccccccccccccccccc0c0ccccc0c0
  | 4, 12 => 0xbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbf33333f3f33333f3f33333f3f33333f3ff0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffffff55555555ffffffff0000000000ff00ff00ff00ff00cc00cc00cc00cc00005555000055550000ffff0000ffffffffffffffffff000000000000000000ffffffff00000000ffffffff0f0f0f0f
  | 4, 13 => 0xffff0000ffff0000000000ff00ff0000000000ff00ffababababababababababababababababaaaaaaaaaaaaaaaaaaaaaaaaffffffff54545454545454545454545454545454ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00c000c000c000c000ffffffffffffaaaaaaaaaaaaaaaaaaaa
  | 4, 14 => 0xff03ff03ff03ff03ff03ff03ff03ff03ffaaaaaaffaaaaaa0000000000000000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ffaaffaaffaaaaaaffaaffaaffaaaaaa0000000000000000ffffffffff00ff000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 4, 15 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff5555555555555555555500005555000055555500555555005555550055555500aaaaaaaaaaffaaffaaaaaaaaaaffaaff3333333333333333000000000000000040404040404040404040404040404040
  | 5, 0 => 0xccccccccccccccccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e000000000cccccccc00000000ccccccccf0f0f0f0f0f0f0f0f0f00000f0f00000fffffcfcfffffcfc0000000000000000
  | 5, 1 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0ffccffccffccffcc0000000000000000a000a000a000a000a000a000a000a00000000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeee
  | 5, 2 => 0xfffff000fffff000fffff000fffff000ffffffffff000000ffffffffff000000ffffffffccccccccccccccccccccccccffffffff0f0f0f0fffffffff0f0f0f0f000f000f000f000f000f000f000f000ffaaafaaafaaafaaafaaafaaafaaafaaaff0fff0fff0fff0fff0fff0fff0fff0fffaaffaaffaaffaa0000000000000000
  | 5, 3 => 0xffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000000000000f0f0f0f0f0f0f0fffffffffccccccccffffffff00000000ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
  | 5, 4 => 0xf000f000f000f0000000000000000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefffffafafffffafafffffafafffffafaff00ff00ff00ff00aa00aa00aa00aa00
  | 5, 5 => 0x50505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefecc88cc88cc88cc88cc88cc88cc88cc88eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffffff000000000000
  | 5, 6 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff000000ff000000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 5, 7 => 0xffffffffffffffffffaaffaaffaaffaaffffffffffffffffcccc0000cccc0000f0f0f0f0f0f00000f0f0f0f0f0f00000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f000000000000000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000
  | 5, 8 => 0xffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccffffff00ffffff00ffff0000ffff0000ffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfc00550055005500550055005500550055ffffff00ffffff000000000000000000
  | 5, 9 => 0xc000c000c000c000c000c000c000c000ff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00ffccff00ffccff00ffccff00ffccff0000000000f0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffcc
  | 5, 10 => 0xffffffffffffffffffffff00ffffff00ffffffffc0c0c0c0ffffffffc0c0c0c0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffff0000ffff0000ffff0000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffff0f0fffff0f0fffff0f0fffff0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10100080f001403038070180d500c0c01c0602d403028070180950100801c0601540400c02004005
  | 6, 0, 0 => 0xc080a8060880060200c01c0605829600c2809c0604c266010100202503c0060900400c2301c06600c0203c13088006010030842007c00601003020070780060100301c06074006010030701b0640060540801c1a04c09600c0c01c060641160100301c1804c0060100805c0604c1660541401c0604c0960100304807018116
  | 6, 0, 1 => 0xcc0801c3104c3e600c0c01c130f4116010030f0070180060ec04020070183a600c1401c0606409600c080c01a04c096010390e00701800601003020070180d60103702007018366010030200701835601003018130d00060cc3201c3104c00600c140c00604c096010030bc0604c2e60b42c0202a01800601003008070ac006
  | 6, 0, 2 => 0x104f020070183e60cc081383104c00600c0c01c060444d60100801c060e81660100801c061301660100812c4a04c2660100312407018006010030280701800601003020070f43660100701848058476010030e0070184661140408c07018006020440181310c16601008108130584160101c0181305840600c3f01c0604c006
  | 6, 0, 3 => 0x100316c0f04c0060900400c1c06c1360100816813058416010590e007018006010030205815c0060100801c060585660104f0204e018006010031545404c006010100204e018006010030200714c00600c1401c130f409600c0e01c060642e6010030705204c006020071441305841600c0c140070180060100301c06120366
  | 6, 0, 4 => 0xc0c01c06194116010030080f04c0060100302064018006010030f00701836600c0e01c060b86360202812c0604c26600c0e01c130f42e601003084201880060100801c0604c616010030080f180006010080bc06058296010030080f0002960100317c07018006010031782004c0060100317407018006010030205c03c006
  | 6, 0, 5 => 0xc081c40604c006020071c013058416010031402f01800601003020071b46e601003020070186f611404020070186e6010030842019400600c0c01c6d04c116010030202a018006010031b00f04c006010031ac2004c0060106a0206901800600c1401c061a00961640e01c6704c006010030701b1940060100302007018666
  | 6, 0, 6 => 0x1003080131ec00600c0e01c061942e603007018130581161e80400c0801c0661e40400c0203c006010780205801800600c080a04a04c266010370f0070180060107702007018166010030080f1d800601003020071d4006010030202500400601003008131d000600c1401c061940960100302073018006010031c807018136
  | 6, 0, 7 => 0x100306c1321400601084020070183a6010031540604c2e6010831540604c006010030e0070182e601003208070186e601003020810180060100801c060d8166010030f0070f4006010030202a01836601080020071fc006010031f80701800602030018130241660107d01c6d04c116010031f00f04c0060101c06c13000166
  | 6, 0, 8 => 0x10030080f064006010030208d0180060108a00c1c06c0060100801c8c04c006010030208b018006228030300701811600c0e01c6704c2e60101c06c13224006030070181322411601007018480e816622003020580180060100801c061b88760100801c3d0e816601027018130582660500701813024166010860200f04c006
  | 6, 0, 9 => 0x100803c13058976010082580605826600c070189504c1160500701813224096114240102301c0660102f01813058116250030202a01800603807018130b81660900400c3c01c066010030842024c00600c92030070181160100801c062243662440801c06024166010030200701890600c070181323c1162380302007018096
  | 6, 0, 10 => 0x10a32880701800622803038070182e6010030205828400603807018132242e6010030a80612000600c1c06c13088006010030202a0f4006010030201328000601003020070189f6010030209e27400603807018130b89c626c0801c0604c006010030080f268006010030209901800601008260060001662280305007018096
  | 6, 0, 11 => 0x10030f02a0180060900400c080a806600c08030070186e601003080ad04c0060900400c0203c1362b00303807018136010072acaa04c41601003020072a4006010a80200701816600c070181329c0960100308c0701800601003020a6018006010072941305841600c1401c062900960b42c0200701836600c0801c06088366
  | 6, 0, 12 => 0xc0c01c060442962e4030204401800600c0e01c062e02e6010b7288070180060100301c0604cb662d403020072d00060104901c060001660108a02007018b36010030080f2c800601003020b101813601015020070183a6010030080f194006010030200704cb06010030200f04caf60103c01c0600016601003020ae04c006
  | 6, 0, 13 => 0x1003050070183a600c1401c06024296010bf1a40604cbe60100303c132f40060108201c060582960100801c062f016601003020070183660100801c06058476010030701b04c0060100302007018bb60103c01c062240062e80303807018006010030701b1800060307d01c0604c11600c0c01c06180116010030701b000296
  | 6, 0, 14 => 0xb42c0f00701800600c3c01c0608800631c040200701816600c0c01c0631811600c0e01c061802e601003314070180b6010030202a3100061640e01c0604c2e600c0e01c060b8296010081383104c3e600c0801c0604cc363080302007304006010080a8060001660100801c06058c060100203c1300016600c1401c06180096
  | 6, 0, 15 => 0x1003334070183a60100801c063303a6010cb020070180063280303007018136010080a80622400602007018220e81660108a00c0203c0061e40400c1c06c0060100203c132240061e40303007018116010c901c0604c00601003320070180060100301c061209f6
  | 7, 0, 0 => 0x1e4043580801c06059c0301c27018130880070100301c1a04c48001c0400c071803d120007114790100801c06001c0435407018133500071e40801c0622422001c03020071c0130f4007010d30200701813001c04020073480622400701003020d104c3d099cd00540801c0604c0970100302007128cf001c0400c0801c580f4007010080189d224ce001c042280701848000167
  | 7, 0, 1 => 0x1003020e101c06001c0400c083801327400701003020070180037dc0400c0801cc404c007010033140604c9d045c0400c0801c6d3780070100301c0637448001c8800c0801c06064007010dc00c0801cc1001c0400c0801cdb04c0071e40400c07018aa001c0400cda02007018007010030205e01813001c2401003020073640670100302007018d8001cd700c0e01c06194007
  | 7, 0, 2 => 0x10590200604c9d001c0400c0801c063a0007010033440604c48099c0400ce7020070f40070100302007018e6001c0402007018e52240070100302007018e4001c0400c071600612000709003020070a00604dc0400c0801c060e81671e40400c0801c6d001c0438ca201c0604c0070100801c060002921dc240100302006168137010b500c0801c06001c0400c0801c06388007
  | 7, 0, 3 => 0x100801c061800021dc0801c060642200016701003020f001c06001cec0204401813000167010030e00701800045cef010030200701800701003020073b813001c0402007018ed0001673b00302044018eb001c040540801c06194007010ea0200701813001c041a803020070180070100301c0629413001c0400c0801c06000c0700c070187004c48001c0400c0801c133a4007
  | 7, 0, 4 => 0xec040200701813105cf60900400c0801c0670900400c080c00604dc0400c080c0061a00070100812c0604c9d001c0400c0704c3d120007010081f40604c9d001c0400c083d40f04c0070100801c06058413d1c0302007018f308800700c0801c062e022001c03020f201c060880070900400c080840604dc0400cf1070130f4007010030202101862001c0400c0201813274007
  | 7, 0, 5 => 0x35c0400c3801c06001c0400c0801c061942e70100302007018ff001c040200712c063f80070100801c063f400059c04020130f49d22400701003020fc01813001c2401003020073ec3d7010d602007018fa059c3300c0801c130f400701003020f916006001c0400c0801c063e0007010c501c0604c89045c0400ce701c06120007010f728807018eb001c9101003020070f4007
  | 7, 0, 6 => 0x2440400c0701848001c0441c03140070180070100341807080eb001c040080701813224007010030200701905001c044100302007018007020070181308816099c040c807018130001670100801c0604c0021dc0400c0801c0640c007010030200740813001c043dc0314007018007020070182240400059c0400c3201c063ac0070108a00cc501c06045c0400c080189d400007
  | 7, 0, 7 => 0x1003020070190d001c2401008018132741674300400c083440604dc2401003020063ac9d7010030203801c3d001c0442c0302007018007428030204401813001c3300c07018131200070108a00c080f49d001c0400c0801d0904c4170100801c06058410a5c044180708013000167010032080701813045c0400c0801cc10f4007010030200604c9d001c0400c0801c06420007
  | 7, 0, 8 => 0x100301c2701913001c0400c081ac0604c0070100801c0604c3e059c0444803020062740070900400c0801c06405c0400c0801c063ac3e7010031400707006001c0444403020070180070111000c0801c06001c0402007018600584170900443c0302007019c0400c0801c064380070108a00c0201c06001cc701003020070180070100604c9d12089001c790100302007284007
  | 7, 0, 9 => 0x108a020070f489001c04020070191804c167010080940f04c89001d1700c0801cb43ac007010032fc0701819001c0400c0801c134580074540400c3c01c06001c03020070a006194007010030e00701848001c0400c080185a194007090030200701865089c244540400c0801c067340030203001813025c04450081a4a104c0070100801c0622500001c04228030189d120007
  | 7, 0, 10 => 0x100348c0604d22001c040200701813058417010030202101865001c0400c084840f04c0070112000c0801c06001c0400c0801c060011f70100302007478eb001c03020070191d088007340030200701819025d1c01003020070180070900402007018eb225c2446c04020070181370900400c0801c06339c3b1e404020070180070100301c0646848001c042280302007019197
  | 7, 0, 11 => 0x10080bc0604c89001c0401d29018130001670100302007018004a1c450900801c0604c227010030203001865001c0449c0828807018007010030200701800499c79010030200719c007220030200704c3d001c2401003020070f42974940400c0801c06001c0449003020070180070900400c1401c0604dd1c0900402007018167010030500701868001c04228030202503c007
  | 7, 0, 12 => 0x1003020074c12f105c2401003020071803d74b80400c0801c3d001c0400c0801c064b40070100302007018004b1c00010030f00701800600c080181927422001d2700c0801c060880070108a01c0612089001c04020070192b00016701003018aa16813001c0400c08018ed274007010030201c28413001c040200701876000167010030200604d2a001c240108a02007018167
  | 7, 0, 13 => 0x1003020074e006001c0400c084dc134d8007010030200604d35001c030200725806088007010030213401813001c0400d3301c0604c0070900400c07018480a5c043dca20181327400700c0801c06088000e9c034c80801c060880070200704c3d08800059c240100302007018dd700c0801ceb0f422001c04228030202f0180070100801c0631800059c0400d3101c0604c007
  | 7, 0, 14 => 0x900400c0701860121c04020061949d0001674b80400c0701848001c0400c07018134ec0070100801c4a04c00059c04020061081300016700c0801c064bc22001c0400c08018fd2740070100302007018134e9c0400c0801c062f8297010081380604c00059c0400c08138063ac007010030213901c06001c0400c08140070f40070900400c0801c58019cd700c0e01c6704c007
  | 7, 0, 15 => 0x10d60200701819059c0400c0801c680f40071e40400c080a806001c044fc0801c0604c00701003020064f89d001c070181312022000167114040200701819001c0801c060648908800700c07018eb12022001cec0204401813224007010030c80604c9d001c0402007018ed224007010030200706c000a5c0400c070193d12000700c080189d08901001c044f00801c0604c167
  | 7, 1, 0 => 0x100301c0650c48001c790100801c060001673b08a00c0811006001c0400c0801c6d064007010032fc0701942001c240100339c0801c067010030200706c60001c790100302141018007340030500701813025c0400c5001c06120007010030214001c06001c0420003020073040070100301c062a819001c24010030200704c3d70100302007018602f9c0302007018fb088007
  | 7, 1, 1 => 0x4020070183a0598240100301c0604c4870111402069018eb001c0400c0701862120007010030214801c06001c0400c07018681200070100351c0701813001c0400c0801d30104f470100801c063f489001c0400c0801c06518007010030200604c9d0f9c0400d450700604c0070900400cf10700604dc042000801c310002970100801c062ac000a5c045100302007018007
  | 7, 1, 2 => 0x10030200701800531c0400c0852c062740070903300c0801c0604dc044180708013224007010030500701865001c0400c0801c6704c2e701080020070c460001c0400c0801c0604cbe70100801c062ac60001c040200704ccc0f4007010085280604c16099c242440400c0801c0670103201c0604c89001c04020070191d058267020070188908901001d490100302007018137
  | 7, 1, 3 => 0x1003020075503d001c0801c06224ce08800701003020070f553001c0400c080195227400701003020065449d001c030200701813540007010030214f01813001c04228030c807018007010034180708093001c240100801813274897020070185104c00059c0400c0801c3d0014e7010030200706c13001cd703807018130001675340400c0801c06001d1700c082d013274007
  | 7, 1, 4 => 0x568450900402007019d59010030215801813701003020061d89d001c240108a00c080189d7010070181333048001cd000c0801c130f409701003020074c0410a5c0400c0801d570180070100801c0604c890f9c0402007018fa000167010030215601c06001c0400c0801c1a194007470240100302006275c0402007018001b8167010030200755413105c042280341807080007
  | 7, 1, 5 => 0x100301c0655048001c03020070187019400701003020063189d001c0400c0801d301804170108a00c0801c060f9c0400c083440619426701003020070f561001c0400c0801d6004c417010030200719d5f001c04020070181357800700cc501c0604c22045d5d0100801c060001670900400c080e007019c040215c01c0604c16701003020064ac9d001c0400c0801c0656c007
  | 7, 1, 6 => 0x470240100801c06225c0400c070196704c11700c0201c0604c22001c3300c0801c06550007010030200704d66001c0400d6502007018007010035900801c06001cd000c07018131200971e40400c070f448001c0400c0801c060016371640801c0604c22001c0400c071b4130001170b42c02007018000a5c24010030200701962700c0804c3d27422001c0400c0801ca1064007
  | 7, 1, 7 => 0xc0604c9d12022001c04450081a4065b400701003020070196c001c0400d6b01c0604c0070100801c064ac89001c04228035a8070180070100801c061d889001c240108a020070188970100801c0604c2e059c0801c4b018130880070100301c0612161001d690900400c0801c067010034180704d68001c2d0b00801c061800070207d01c0604c22001c0400c0812813274007
  | 7, 1, 8 => 0x10030201701813001cd70100301c6d04c0070100801c0631889001c0400c0801c065cc007010030200604c7b001c0400c0801d720f40070100302007128fe001c790100801c0600087701003020075c43d001c0400c0801c065c000701003020074c013105c0301c061c0aa04c00701003020075bc13001c3b0100801c060640070100301c27018000a5c0400c0801c065b8007
  | 7, 1, 9 => 0x10030200704d77001c0400c072a8130f40070100301c2701860001c0400c0801d76018007010d60200704c3d059c03020070182240000701003020070182b001c042088301c0604c0071e40400c080189d001c450100801c130f40070117500c0801c06001d7401003020070180070200704c3d22422001c0400c0801c2004c3e70b40400c3c01c06001c04020074743d000167
  | 7, 1, 10 => 0x100302006168eb001c0400c0701971120007010080186527489001c0400c8201c0604c2e70912e0100302007019c8a00c0801c3d0880070100801c4a04c89001c030202503c130880070100301c0604d7b045c040204e018132240070cc030200701865001c0400c0801d7a04c007010030200701979001c0401c4b09c0604c007010030200719c19001c0400c0801d78018007
  | 7, 1, 11 => 0x900400c0814007019cd700c0e018132740070108a00c0801c4a001c0435807018131201670108a00c0813806001c45010070181312000701c0604c4822422001c0801c280181300016701003020070183e5fdc0400c0801d7e04c007010070191d12000059c041640801c062e000701003020075f406001c24020070181308816701003020075f03d001c0400c0701972120007
  | 7, 1, 12 => 0x10030200701982001c042280302007018367010080180f04c16099c0400c070197c12000701003020063e89d001c0400c080189d0006e7010080840604c00059c0460403020070f40070100301c2701813001c8a00c07018480880070100302021018eb001c0400c071b4131200071e4040200701889001c030202f018130880070108a00c0801c57001d800100302007018007
  | 7, 1, 13 => 0x100302007019861b9c033140c01c0604c1176140400c0801c06001c0400c08094070ac0070100801cfb0f400059c0400c070706704c0075740400c080189d001c042003201c3104c007610040200701813059c0405408018132740071e4040200701816105c0400c0801c0660c0070900400c0801c06189c8800cbf01c0604c007010080c00604c00059c240100302007018687
  | 7, 1, 14 => 0x35c8a00c0e01c06001c0402007018fa22400701080020070c4130f9c0400c0801c06624007010033140801c061b9c0400c0801c066200070100801c06224001b9c0400c0801cc103c0070100801c0604c2e271c0302007018ed08800700c0803007018000a5cec0100302096018007010030200701987001cd703807018132240070118100c0701848001c0400c0801cb4304007
  | 7, 1, 15 => 0x63c0400c0801c06001d15010030202a0180073dca201c0604c22001d5d0100801c062240070100301c0604d8e001c0400c0801c066340070200c1f40701813001c030200c01c06180007220030200701865001c0400c0801d8c0f4007010030200604c9d0b9c04020063ac9d000167010030200f04d8b001c00010030080f04c006010036280701813001c240100801c0604ccc7
  | 7, 2, 0 => 0xec040200704c3d001c0801c0619422000167010030200704d94001c241e40400c0801c3d7454040200701800059cd000c0801c061a009700c0801c063f422001c0400c0728413120007010030200764c06001c0400d920e007018007010032080701819001c0400c0801d9104c0070900400c0801c06551c24010032fc070181370100801c0640400059c0400c0801d9004c007
  | 7, 2, 1 => 0x400c080a80600180400c0801c06668007090030200604c9d089c0400c0801d990f4007010030200766006001c0402007018132242e75680400c0801c06001c0400c0801c1b65c0070900400c0801c06585c034180708013088007114240100801c060a5c0400c07019961200070104f00c0801c3d001c0401c0604c4865400700c3201c0604c22001c0402007018ab04c417
  | 7, 2, 2 => 0xc0801c0604c220f9c0413c0301c06120007011a000c0801c3d001c0400c070643d1200070108a00c0801c060b9d9f01003020070180070100801c3d000160a5c0400c07018136780070ec0401c0604c48001c040500701813000167090790100301c06121c0400c0801c06674007010030700604c00101c450900402007018607010030200767006001c0402007018130599b7
  | 7, 2, 3 => 0x100302007019a6001c2401003020070197270100701848000160a5da501003020070180076900400c0801c06001c240100302007019717010030200768c13001c04020071803d0001670100301c6704c48001c79010030200706c00700c0801c28018fe001c030200c0bc0604c007010030200701800689c03020440181300043701003021a101813001c790100302007018be7
  | 7, 2, 4 => 0x10070186012000059c0400c086a00604c0074702400c0801c06089c0400c0801da704c0070900400c07018aa04dc04020d10181305826701003020d1018eb099c040200716006000167010030200701813119c0801c28018132240070100801c060640021dc4509004020070181370100301c061200011dc24020070181322422701003020fb0f49d001c240100801c06474167
  | 7, 2, 5 => 0x10036ac0801c06001c0400daa01c2004c0070100302007018000e9c2401003020070197c70100801c130f400059c0400c0801c060004c70100302007019a9001c040202101813224007010036485001c06001c8a00c0801c2801800700c0801c064ac22001c0302007018760880070908a00c0801c06089c2401003020071b41371e4042000801c31001c790100801c062ac007
  | 7, 2, 6 => 0x100801cfb0f489001c0443c03020062740070108a00c0808406001c0400c07018136c80076c4240100302007019c0400c086c007018007340030200701865025daf00c0801c44018007220030200728413001c0302007018c6088007010e70200701800059c0400c0801c066b829700c080300701813045c04020070c4136b4007010080c00604c89001c0400c0801c066b0007
  | 7, 2, 7 => 0x4540400c080189d001cac010030200701813700c0801c4a04c22001c0401c0604c4800016701003020076d813001c030204e0181308800701003021b504c3d001c042280302030018007090046040302007019c0400c080189d404007010033c41c018eb001c0400c080701b04c0073088a00c0801c06001c0400db401c0604c0076cc0400c3801c06001c8e0100302007018007
  | 7, 2, 8 => 0x10036ec1c01813001c0400cc501c060442970100302007019ba001c04020063ac9d22400701003018e527448001c0400c080189d33800701003020076e413001c0402007018190584170cc0801c0604c00059c0400c8201c130f40070100801c063380021dc910100801c060001671e40400c0801d30105c0400c0801c066e00070100302007018fb001c0400c076dc0604c007
  | 7, 2, 9 => 0x10c51f40701813045c0400cc501c061801170100302007018006fdc04228080189d0001670900400c0801ca104dc041640801c06000297010030205c01c06001c040200701889404007010030203d274000a5c0302007018136f80070100301c0604dbd001c2401003020076f0067010030500604c9d001c0400c5b01c0604c007010a300c0801c06001c0400c0801c5404c007
  | 7, 2, 10 => 0x100301c062a865001c0400c0801c060e8117010030201a04c9d001c040207d01c0600029701003020600f49d001c0400dc201c06180007010d60200701865059c450100801c061940070100300807018000a5d140206901813088007020070186522422001c0402007019c1000167010080e00701800059d150100801c062240070100302007019c0001c0400c020180f04c007
  | 7, 2, 11 => 0x10030214503c13001c3b09004020070181373bc0400c0701848001c24011c600c0801c067010081f40701860001c0400c0201c06180007010030189d120000a5c0400c0871407018007011a00200701831001c0400c0801c6d1940070100302007019c4001c0400c08018dd274007010030702003c13001c04020070181370c00701003020075b43d001c041640801c06180007
  | 7, 2, 12 => 0x1003020070ac31001c0400c0801c1372c4170100801c06225ca001c1502007018130880070100801c130f40021dc2d010030202a018007010037240704dc8001c0400c8201c0671c007010033140701813045c240104f00c0801c06700c0801c063e822001c2401003020070643d700c080187004c9d001c04020070f48900029700c0801c06088001b9c040500701813224007
  | 7, 2, 13 => 0x1008018ab16813001c0401c0612089000297010030080701813001c0400c0801d0d0f40070900402007018160a5c0400dcd01c2004c00700c080500701813025c0400c077300604c007010032fc0728413001c04020071803d224007010030202503c000a5c04228030500701800701003020130f49d001c24010030200719c137574030200701822001c0400c0816813000417
  | 7, 2, 14 => 0x10032085501813001c240100801c0618016701003020070180073dc0400c080bc060002974b8040200701800059c0400c0801c06064be7010083440604c89099c24011ce0200701813701007018131200021dc0400c0801cfe0f40070100801c5801889001c0400c080940f180007010033142f01813045c240100301c0606448700c0803007018c6001c0400c250080f04c007
  | 7, 2, 15 => 0x900474c0801c0604dc040205001c06000167010030200701900001c040207d0bc0604c007010030202f01860001c0400c0801c06748007010030200701813465c040200704c3d2240070108a00c0834406099cd700c0e01c062e0007010030200706c19001c0302007018130882e701003020067449d001c0401c06180482240070900400c0874007019c041e08a02007018007
  | 7, 3, 0 => 0x90040200701813059c0402007018680001670100302007018c4001c042000801c310640070100801c062ac19001c0422803020070f4007010030202503c13001c0400c084c05a04c417011d60200704dd5001c040200704c3d05841701003020077503d001d1c01003020070f40071e4040e40801c06001c0439c0801c062240070100301c061b013001c0400c07018fe120007
  | 7, 3, 1 => 0x10f728807018000a5c0400c070701b04c0073b0030204401860001c042280301c06120007010070181312016105c0400c080bc0604c0070cc0801c0604c89001c0400c07019d4120007010030200776406001c3b0100801c061940074700400c0701848001c910100801c062240073b00302044018000a5c0400c0801c06760007010070181312089001c0400c08019d7274007
  | 7, 3, 2 => 0x10f72880701860001c45090790100801c067010030200777413001c79010840200701800701003020074c019105c2401003208070181370100301c064b448001c0400c0801ddc04c0070100302007019db001c0400c0801c0676800700c080840604c22001c3322803020070180070100302007018b80b9c0400c0801c67194007574030200e01c06001c040201c01813058267
  | 7, 3, 3 => 0x1e404020070f400059c2d0b00801c06064007010030c80701860001c030200e01c0604c2e70100801c0655000059c030200701813784097010032fc07018eb001c03020073ec3d0880070100341807080000a5c0400c070184878000701003021df01813001c040203801c06224007010030c807018000a5c04020070180021dde71e40400c0801c06119c030203001813088007
  | 7, 3, 4 => 0x10d600c0801c061b9c240100301c130f448779c030204401813001c0400c08018137980070100801c0658400059c3300c0801c2004c0074b80400c080189d001c0400c0801de50ac0070100305007018a4001c0400c0801c067900070100801c0604de3001cba0100302007018007010034180708060001c0400c0801c067880070100301c2108013001cd00200701813024167
  | 7, 3, 5 => 0x10034180708013001d1500c0801c0608800701003020070193e001c240100801c062242977b40400c0801c06001c040200701813058407010030c80701813001c03020071c0130004170100801c0622400779c790100701848000167010037b00801c06001c0400c087ac070180070100302007019ea001c0400c0801c06001e970100302007019e8001c03020063ac9d088007
  | 7, 3, 6 => 0x1003020067c49d001c0302007018ce088007010033c41c06c13001c047c003020070181370100801c065c400059c240100302007019ef701003021b501865001c240100801c061808974b8040200701889001c0400c0701813120be701003020061889d001c0400c08138067b800702007018702ac13001c240100801c0604c8774542d0b00801c06001c0400c070181329c007
  | 7, 3, 7 => 0xc1401c0604c22001c0400c8201c06194007010032fc070196d001c0400c08094131d000701003020070f4007d5c0401c062a8130001670100801c067d000059c0400c0201c061d80070100301c062a8eb001c0400c0801c0604df3701003020077c806001c0400c0706c13120007010030209607006001c042dc03020070180070100331407018c6045c040200701972000167
  | 7, 3, 8 => 0x100302007019fa001c04020070186822400700c0801c600f422001c0400c0801c4a000297010030204e018000a5c040207d01c063180070100801c065f000059c0400c0801c06001f977e0030200704df7001c0400df601c0604c0072280801c0608800059c04020071b41300016701003020071b4eb001c03020070f4220002970900400c0801c063f9c040205001c06224007
  | 7, 3, 9 => 0x20033020070c413001c0402007019ff000167010030204e01860001c790100331407018117470240100302007019c0301c061202200029701008018137f89d059c0400c080480701800701003021fd03c13001c0400c0701848001f5700c0801d301c013105c240100801c0604c897010037f00708013001c04200070c41312000701007018ab04c48001c0400c08019fb04c007
  | 7, 3, 10 => 0xc070186012022001c0400c0801c2b0f40071e40400c080f49d001e0201003020070180070108a00c3c01c06001c0400c088040604c007010038000701813001c0400c071943d120007010030202503c76001c03020d101813088267090042280302007019c030200716006088007011810200701800059c0400cbf01813274007010030200712860001c240100302007019d47
  | 7, 3, 11 => 0x10033442701813099c0402044018130582670100301d710f448001c79010081f4070180070b42c0200704c3d001c0400c070181381800700c0801c130f422001c790100300807018007010030200714813001c0481403020070180070100302007018091b9c0400c088100604c267010030220301c06001c0400cc501c0604c2e700c080300701819001c790105902007018007
  | 7, 3, 12 => 0x2200302007018132f9c040200604c9d824007010030202f018c6001c041dc0302007018007010030200715c13001cd71640e01c0604c0070120800c0801c06001cd700c0e01c060002970100801c0655089001c0400c0801ca13ac0070100301c060ac48001c0400c0801c4a04c007010030200610813001c0400c081380604c0071140481c0801c0604dc040200701865000877
  | 7, 3, 13 => 0x1e40400c080940f001cca01003314070181370101502007018000a5c04020070188958400735c030380701860001c4509004020070181970100302007018130d9c9100c0801c06088007010030220b01c06001c0400c0709c130f40070b42c01c0604c48001cd002007018132240971e404020070f489001c0301c0604c4808800745c03020072d0ed001c0400c0801c0604e0a7
  | 7, 3, 14 => 0x1003020073cc3d001c048440801c0604c00701003020072e03d001c0400c088400604c0070104f0200701800059c040540801c061800070120f0200701813001c04020070643d000167010030200701a0e001c7901007018482240070108013c0801c06001c241e404020070181670100801c0683400059c0400c3201c0604c3e70100301c0683048001cd02280302007018097
  | 7, 3, 15 => 0x10030200604e15001c0400c0801c060006e7010070181912000059c0402007019722240070100801c065c489001c041640801c0604c2e701003020070182e0a5c0485003020070180070100801c0619416105c043dca201c064ac0070100801c6704c00059c0400c0884c0701800700c080e00701822001c0303007018130001170100301c0684848001c0400c081b413274007
  | 7, 4, 0 => 0x1003020072856d001c0400e1a020070180071151c0100801c06001c7901003021df0180070100801c130f416099c0400c0801c061802e7010030300701813045c0400e1901c0604c00701007018aa04c89001c0400c086d46704c007092180100302007019c0400c0801e170180070100301c062e048001c0400cf201c0612000700c080c00604c00025c0400c0801e160f4007
  | 7, 4, 1 => 0x900302007018220a5c048800801c0604c0070900400c0801c067d5c030200c01c130f40070100302007018000d9c0400c0801c060021f7090042000801c3104dc0487803020070186e70900402007018ab04dc030204401813874007010030221c01c06001c04020070197c2240070108a00c07018aa001c040200701a1b000167114042280801c06001c8a0200701889088007
  | 7, 4, 2 => 0x1003020074743d001c0400c081380604c3e71e40400c3201c06001c03030070181312000700c0801c2801860001c0400c0701a241200070100388c0701813001c2400c0801c061802274b8030200701822001e220100302007018007010030222101c06001c0400c08284132740070100302007018130b9c046040801c062240071e4043dca201c06001c03020070a006000297
  | 7, 4, 3 => 0x10030222701c3d001c04208070181300016701003020190f49d001c0449c03020070f4007010030203001860001c0400c0801cd90180078980400c0801c06001c2401003020070182b7114240100801c130f5c240100301c06194487010033140701819045c04020070181389416700c081400701822001c450100801c0604c1671e40400d0601c20001c0400c080c006000297
  | 7, 4, 4 => 0x10081f40701819001c0400c0801c3d0003a7010034c80801c3d001c240100301c065c4487010030080701819001c0400c270181300026700c1401c0604c00025c240b42c020070181370100301c0647448001c2400c0801c0604c22700c0801c061a022001c0400c0801c0604e2b78a8030200701813025c0400c0801c068a4007010590200701819001c0400c0801c068a0007
  | 7, 4, 5 => 0x3d80400c0801c06001c0400c080c00604c0070100801c0604c43059c030200701a31088007090790100801c06225c0400c07080138c0007010038bc0701813001c0400c0801d2f0f40070100389c0701848001e2e01003020062740070112700c0701848001c0400c08018138b400700c0801c0604e2c001c0400c080f007018007114240100701813121c0400c0801c960f4007
  | 7, 4, 6 => 0x1010020070180f001c0302007019540880070100801d5801813059c04164070700604c007010030202503c19001c040200719c1322400700c0801c06088008c9c0400c0801cfb0f40070100301c06120000e9c0801c0604ccc088007010034c80701848001c0401c130f4480001670104f0200701889001c04020070643d2240070100301ceb0f448001c0402007018ab194007
  | 7, 4, 7 => 0x1003020073943d001c0400c0801c060023471e40400c0801c4a001c0400c0801c061b841700c0801c0658422001c0400c1401c060002970123300c0801c06001c0400c07018fb1200070108a00c0801c67001c240100302007018b871e403020070f422001c2401003020f201c067010070181912089001c0400c0801cd20f4007010c502007018160a5c240100801c06064167
  | 7, 4, 8 => 0xc0801c065c422001c040200701a392240070108a00c080a806001c0400c0801c068e00070100801c0604c1625dc0400c0801c068dc00701003020078d813001c7901003020070183670b42c0200701865001d150100302007018007244030200701800025c0402007018fe0001671e40301c0612022001c048d403020070180070100801c0643800059c0400c1401c06180007
  | 7, 4, 9 => 0x3580801c0604c22059c0402007018138e8007010083444b01813099c4502007018130880070100801c063ac16105c0402007019d4000167020070191d08800059c0400c1401c0604c007470040200701800059c0401c061208933800700c0801c065c822001c0400c0201c06268007090030200c01c0604dc0303807018130002e7568240100302007019cec00c0811006064007
  | 7, 4, 10 => 0x1e4040540801c06001c0400c0801c580180079000400c0801c06001c2401003020070191d70105901c0604c48001c0400c130f49d1200070108201c0604c89001c040200712c130f4007010f72880701819001c0400c0801c068fc0070100302007019ca001c04020070181305a3e701003020063a09d001c0400c0801e3d018007010a201c0604e3c001e3b01003020070183a7
  | 7, 4, 11 => 0x900400c0801c060e9c24010034c80801c067010030200701a42001c0400cc501c060444d70900400c0801ceb0f5c0490403020070180070cc030200701860001c24010030222701c0670900449c0302007019c0400c0803c13000977604030200701822001c041f407018131200070108a00c8201c06001c0400c0825806000267010034180708019001c3300c0801c06000297
  | 7, 4, 12 => 0xc080300701865001c240100801c0606489792c030200701822001c0400e4a01813274007924030200701813001c03020070182292000791c040200701889001c0400c2503c131200070100301c0604c48001c7901003020070182e7010033145001c06001c0400c0701848400007010039180708013001c0400c070181391644790c0400c0803c13001c24010036ac0801c067
  | 7, 4, 13 => 0x100801c063f889001d5a11404020070180070ec0801c0604c22001c0400c0801e510180070907900c0801c06089c042280801c06000877010030203001a50001cd700c0e01c0604c2e793c0400e4e01c0604dc0400c0801e4d0180070100302007018eb2f9c0400c0801c060000b7010030200701a4c001c03020070a04a04c0070900400c0801c063edc240100701813120167
  | 7, 4, 14 => 0x200701822000160a5c7901003020300180070100395c0701813001c040200701800059f57010030200712819001e56010030200701800700c0801c6704c22001c042000801c313ac007114240100801c06195c0402007018ab3ac0079540400c0825806001c0400c0895007018007010030200701a53001c0400c0801c0694800713c030200701822001c0400c080e007018007
  | 7, 4, 15 => 0x90041640801c0604dc0400c0801c065b4be70900400c0804c3d275c0400cf1070063f40070108a0200701816105c0400c0801c06968007020070186008800059c0400c0801c069640078a8030380701813001c0402007019d4224007010030200203c13001c0301c0606448088007470040200701889001cec00c4401813120007010030200796013001c240100801c06224ce7
  | 7, 5, 0 => 0x10070197112000059d150100302007018367020070181308800059c04054080c00604c007010030200719cb8001cd700c0e01c060640070000400c1c06c1300180400c0801c064f4007090040207d01c0604dc0400c0801c130f43e70100801c060ac00059c24010030080701813700003030070181304580301c0612022404007010070186512000059c0400c0801c0696c007
  | 7, 5, 1 => 0x10030f00701813001c24010030202503c1370900400c0801c0604de5f00c0801c0604c007010030200701a5e001c0400c0801c0604e5d7010030201b04c9d001c0400c0801c06970007600040200701800059c240100302007019007010150200701819001c0400ca802007018007010030200701943001c0400c0814007018007010030200752c3d001c0400c07018aa4bc007
  | 7, 5, 2 => 0x100301c064ac48001c0400c0701876120007090042280301c06121c0400cc501c061941170100302007018132bdcd000c0801c061800970100302007018190b9d1c0900400c07018487010800203104c9d001cd001003020070183a7980030200701813001c2401007018131208973400302007018090a5c0001003020070183661e40400c1401c06001c041e0081a40604c007
  | 7, 5, 3 => 0x200701889088000a5c0400c070181398c007010035700701813045c0400c08019732740070100801c06224007d5c0400c0712813120007010150500701813001c040207d01c06194007010030080701865001c0400c0801c069880070100801c0663400059c0400c0801c0604e6170100301c0631848001c041640801c0619400701003020650f49d001c0402007018b8000167
  | 7, 5, 4 => 0x20070186022422001c0400ccd01c0604c0070100301c1c018130b9c0801c0604c220008770100801c0604c3a059c0400c0801c06584007010030200704e66001c0400e6501813120007010d602007018160a5c03020070a0060640079900400c0801c06001c450100801c0600029700003050070181302582400c0801c060642270120800c0701848001c243b00302044018137
  | 7, 5, 5 => 0x90030200701822405c0400c0801c069ac007090040200701865059c0400c080940f2c8007010030203001819001c0400e6a01c0604c0070100301c069a413001c0400c0801c069a00070100801c060c4130f9c0400c080940f194007010030200701a67001c043580801c061801671e40400c0701848001c24010f7288070181370200c01c0604c00059c450100801c06180007
  | 7, 5, 6 => 0x1003020070182e18dd5d0100301c061200070101501c0604c48001c040222701c06000167011270200701800059c8a00c0801c060880070100301c063e848001c0400c07018480006e7470030200701822001c0401c065c448224007114040200701813001c0801c0604c89088007010030200701a6c001c0400c0801c065c40070100801c060ac89001c0401c0619448224007
  | 7, 5, 7 => 0x900400c0801c064adc0400c07018131202e70900400c0801c061d9c040200701809058297010030e0a201c06001c2d0100302007018367010030503001813001c0400c0e140070180070100801c0604e6f059d1525003020070180070100302007019ff001c0400c080bc6d04c00700c0e01c0604e6e001db10100302007018007010030200701a6d001c0402007018000e8167
  | 7, 5, 8 => 0x1e40801c0608800059e7201003020070181370100801c0604e71001c0400c0801c06920007010590200719c13001c0400c0801c670002970100301c0604e70001c3b0100801c061800070900400c0801c06319c0400c1401c06064007010030203006813001c3b0100801c060002970000303807018130b980400c0801c0604cb370100801c063ec00059c0402007018b8224007
  | 7, 5, 9 => 0x100804c3d27400059c0400c0801c6704c007010c501c0604c16045c8a00c08030070180070100301c0604cbd001c79010030f0070180070200c01c0604c89001c241e40400c0801c0670100302007018009d9e7500c07018139d00070900301c0604c48089c0400e7302007018007010030200719c60001d15010370200701800701003020070198c001c0400c0801c06004007
  | 7, 5, 10 => 0x90040540801c0604dc0449c0801c062240070100302007019860e9c040540801c061a0007010030200704e259e5c0400c0801c069e00070900400c0801c063e9c0400c08740070180070900400c0801c061b9c040080701813000167011ce0200701813001c030200701822001f571e40402007018cc001c0400c0801c06000477090d700c0e01c0604dc0400e7701c0604c007
  | 7, 5, 11 => 0x10080940f04c00059c0400c8201c06180007010030200701a7c001c790100333407018007010030200701a7b001d150100301c061200071e404020070183a059c0402007019000001670100801c06224000e9c0400c07018484040070100320807018000a5c0400c0801c069e8007114240108a02007019c0443c0301c061200070915d0100302007019c45470240100801c067
  | 7, 5, 12 => 0x301c065c448088007010030200701813a01c0400c07018483380079fe7e00c0801c0604dc2c02007018139f4007
  | 8, 0, 0 => 0xd700c0801c0604c220020000100302007018130003a80000400d3202007018130020000100302007018136b4008000043580302007018000a6000011920200701813000168001170100302007018190020000100801c0604c0005826800000010032080701813001c001e40400c0801c060001680000400c0801c063ac0009a000010030222701c0604c00800003020070182004c220020001e40420003020070180080000400c2c02007018190020000100301c0604c9d120008
  | 8, 0, 1 => 0x7901003020070182b002000010030200701813a080080000400dc90200704c3d00200001003020070bc0604c0080000400c0801c063ec130020000000400c0704c3d1200070002401003020070186500200001003020d101c060002980000001003020061809d001c000100302007a040604c008000043580302007018600020000100302007018a104c0080000400c083e40604c9d0020000000400c080189d0002970000400c080940703c1300200001003020072580604c008
  | 8, 0, 2 => 0x450900402007018130020000000402007018130008770000402007018132268500200001003020a201c060002980007900c0801c0604c22002000010083e4070181322400800004358030200701813002000000240100302007018197000000100801c06224000a5c000100302007018190f40080000400cf102007018000a600000c0801c0604c480880080000400c08a1007018130020000100302007a0c0604c00800004020d101c4b0181300200001003020d101c06180008
  | 8, 0, 3 => 0x400c0801c0604c740020004540422803020070180080000400c0801c06a1c1300200001003020d101c0604c008000ec00c0801c440181300200001003020070190904c0080000400c0828807018600020000108a00c083e407018008000000100801c0618089001c0035c0400c0801c062e00080000400cf1020070186000200001003a180801c0604c00800000010030200604c9d001c0001003020070186704c008000030200701813088001060000111400c0801c0604cbe8
  | 8, 0, 4 => 0x400d920200604c9d002000010030b00801c130f40080000400cc50200701819002000010030200701800024298000000100801c0604c89001c00010030200604c9d00026800004a2c030200701813002000010030200704e250f40080000400cf102007018130020000100301de5018131200080000400c08a280701813002000a240400c0801c0604c008000d700c0803807018130020000100302007018139bc008000034180801c0604c22002000a200400c0801c0604c008
  | 8, 0, 5 => 0x400c0801c0604c00a3a00045c0400c0801c130f40080000400c0801c0604e1d002000010030200701860000098000000108a00c0801c06001c00010030200707006a34008000ec1e40400c0801c060020000000402007018130584170002d0100801c0604c0005a000090d001003020070181380000400c0801c0604e8c0020000000400c0801c067500070002d0100302007018eb0020003400400c0801c061a00080002401003020070183104e0000011c0100302007018007
  | 8, 0, 6 => 0x11400c0801c0604c220020000108a00c0801c060002680000400c081a40603c13002000010030200701813400008000042289400c0801c06002000010030212301c0604c008001170100301c0604c4800200001003020074c0064bc008000046480801c0604c890020000108a00c0801c580180080000402007018132240009a000010030200701813001ae80000400c0801c06a3c130020001e40400c0801c062240080000400c2c01c0604c480020000900400c0801c0604c9d8
  | 8, 0, 7 => 0x40202501c0604c0005a000a500400c08018132740080000400c0809407018eb0020000100331407018130001180000400c0801c0604e9300200001003020071a406180008000000900400c0801c130f5c00010030229201c0604c0080000400c0801c060640005a0000108a00c0801c130f40080000400e9102007018130020000108a00d920200701800800004200030200701819002000010036a80801c0604c0080000400c0801c69018000a6000010030200701813002908
  | 8, 0, 8 => 0x4758030200704c3d002000010f700c0801c06000298000d70100331407018130020000100302007618130f4008000000100302007018132f9c00010030200701813058268000d0010030200701865002000a580400c0801c0604c0080000400c0801c060c465002000000240100301c0604c4870000400c0801e9501813002000010033c40801c063f4008000042280301c0604c48002000010030224e01c0604c008000001e4040200701800059c001e40400c0801c0603c008
  | 8, 0, 9 => 0x100801c062ac13001c000900400c0801de50181380000400c0801c1c018000a6000010030201c0180f04c00800004a5c0302007018130020000100301c06618131200080000400c0801c0655413002000090049f80302007018138000790100302007018000ea000010f700c0801c061800080000400cc50200704c3d0020000100302007018130241180002d010030200604c9d00200001003020070181391400800000010030200706c13001c00010030200701865274008
  | 8, 0, 10 => 0x1003020071943d001c000100302007a6c0604c0080029a0100302007018130020000b40402007018132240080000400c0801c06000110a60000129900c0801c0604c0080000400c0801e9801813002000010030200707006180008000044500801c690181300200000c083e407018130880080000000c0801c06088000a5c000100331407018131200080000400c0801d6001813002000090040200701813000168000000100302007018007d5c00000042000801c3104c007
  | 8, 0, 11 => 0x100301c0619448001c000100302025018132740080027f0100302007018130020000000400c0801d3004c4170000400c0834407128130020000108000c0801c130f400800079010d600c0801c060020000b40422803020070180080000400c0801c06180000460000900400c2c020070181380000400dcd02007018130020000110700c0801c0604c008000450900400c0801c0604e00000003020070186008800700004878030200701813002000010f700c0801c0604c008
  | 8, 0, 12 => 0x400c0801d4b018130020000108000c0701813120008000d70100302007018600020001e40400c08344070180080000400c0805007018130020000002d0b00801c0604c0070029c010030200701813002000000030200701813088007000006bc0400c0801c06001c0035c041640801c0604c0080000001003020070182b001c0035c0400c0801c06000298000001e40400c080189d001c000911701003020070181380000400c0801c1c01813002000010030200704c3d000168
  | 8, 0, 13 => 0x400c0801c06064220020000000400c0709c0604c007000001e4040200701889001c001e40400cf102007018008000040202501c0604c89002000470240100302007018138000043580302007018fa0020000900400e0702007018138000800cc030200701813002000a207901003020070180080000400c07018131200005a0000108a00c08140070180080000400c0801c06064890020000100302007018130001180000400c0801c06000413d20000000400c0701971120007
  | 8, 0, 14 => 0x400e9e02007018130020000000402007018190001670000400c0801c0603c190020000900400c08018132740080000400c0801c061804800200000d9202007018130880080000400c0801c06000410a6000010030200701813a74008000d70100302007018130020000100302007018b406400800004228030202501c060020000900400c0801d580181380000400c0848407018130020000100302007018480002980007901003020a201c06002000090042280302007018138
  | 8, 0, 15 => 0x400cf10201c0181300200045c0400c0801c0619400800079010030200701900002000010030200701813a900080002401003020070198604e000012a300c0801c0604c0080000400ea202007018130020000100302007018130003e80000400c0801c0616813002000010030b00801c06194008000000100302007018f3001c0001003020070186000041800004a848a00c0801c060020000000400c083c8070180070000400c0801c0604ea000200000c0801c0604c22a7c008
  | 8, 1, 0 => 0x400c084dc0604c9d002000090042280302007018008002a6010030200701813002000010030200704c3d754008000042280302007019610020004702401003020070180080000400c0801c44018000a600001003a940801c0604c0080000400c0801c0604c001060000900400cc5020070181380000400c0801c3001813002000010030200701813002448000240100801c0604c890020000100302007018131200080000400c0801c0606c130020003b00400c0801c06374008
  | 8, 1, 1 => 0x400c0801c130f4890020000100801c0604c9d0001680000400c0801c0604c001ba0000002401003020070186570000400c0801c061943d00200045c0400c0801c0f04c0080000400ea80200701813002000010030200701813002a78000d00100801c0604c0005a000010030200e01c060640080000400c0801c4401860002000000030200c01c0604c0070000400c0801c060c4eb0020003b00400c0801c130f40080000400c0801c0604de10020000100801c0661813330008
  | 8, 1, 2 => 0x4358030200701819002000010030200704c3d0880080000400c0801c0604e7d00200001003020074c00604c418000240108000c0801c0604e000010030200604c9d4d80080000001003020070191d001c000113c00c0801c0604c0080000400c0801c06ab013002000010030200701aab04c008000044500302007018000a600000c08344070a00604c0080000400c0801eaa018130020001e40400c0801c690180080000400c0801c0604ea9002000010f700c0801c064ac008
  | 8, 1, 3 => 0x10034c80801c06001c00000040200704c3d0001670000400c070181312022002000010030200703c130f40080000001003020073ac3d001c00010037f00801c0604c00800000010030222701c06001c000000400c0801819274007000000112700c0801c06001c0001003020072d0130f40080002d00c0801c0604c220020000004509004020070181370000400c07018131208900200093c0400c0801c0604c0080002401003020070181305a0000111400c0801c06180008
  | 8, 1, 4 => 0x10070181312000059c000100301c0603c13120008000000100801c0606489001c00010033c40801c06064008002b00100302007018130020000108000c0801c065500080000400c0801c0604eaf0020000111400c0801c0604c0080000400c0e01c0604c000460001e4043dc03020070180080000400c07018b404c480020000100801c0604c89ab80080000400cc5020070186500200001003022ad01c0604c0080000400c0834407018190020000000400c0801c060003a7
  | 8, 1, 5 => 0x400c0801c061940005a00001003022b301c0604c0080000400c080380704c3d0020000108000c0801c06194008000790100302007018000460000007900c0801c06088007000d0010030200604c9d0020000100301eb201813120008000030202501c0604c2200200001003020060c4132740080000400cc5020071b413002000010030215c01c0604c008000790100302007070060020000000400c0801c063ec007002b101003020070181300200001003020a201c06064008
  | 8, 1, 6 => 0x1003020130f49d001c003400422803020070180080000402007018132748900200001003020bf01c0604c00800000010033140701813045c00010d600c0801c130f4008000d71e40400c0801c06002000010030380701813120008000d00100801c0604c890020000000402007018893380070000400ca201c1c018130020000100302007018190000980000400c0801cfb04c3d002000010033c4070700604c0080000400c0801c0604c000ba0000100801de501813000168
  | 8, 1, 7 => 0x400eb402007018130020004540400c0801c0604c00800000010081f40701813001c0001003020d101c130f400800024010030200701813226000010d600c0701813120008000ca01003020070181300200001003020070181362c00800000010030080701813001c0045c040200701813000168001170100302007018eb0020000900302007018130880080000422803020070189d0020000100301c0604c489d00080000443c030200701813002000000041640801c0604c007
  | 8, 1, 8 => 0x42280801c0604c0005a0000900400c0801c062d01380000400cd101c0604c480020000000400c0801c064000070000400c082880704c3d0020006100400c0801c0604c008000000100801c130f489001c001e40400c0801c060004180000400cf10200704c3d0020000100302007adc0604c0080002401003020070181308a000010030200603c13000268002b60100302007018130020001e40400c0801c061200080000400c0801c690181900200001003022b501c0604c008
  | 8, 1, 9 => 0x43dc0302007018190020000000400c080bc0604c0070000400c0801c0604e3c00200035c0400c0801c0604c2e80000400c087940604c9d00200000c0801c0604c22002b980000400ca201c0604c480020000100302007018aa04c00800000010070181312089001c00010033c4070181312000800004354030200701813002000000240100801c0604c1670002401003020070180f04e000012b800c0801c0604c008000000108a00c0801c3d001c000000400c080940f04c007
  | 8, 1, 10 => 0xc0801c0606422001c008a80400c0801c0604c008000003b0030204401813001c000100302007018130019b80000400c070181312000026000010c502007018130001680000400ce702007018130020000100302007070060640080000400c0801c0619489002000012bc00c0801c0604c00800004020070198604c0005a0000100801c0604c89aec0080000400c0801c130f400026000010030200604c9d002ba8000000108a00c0701848001c0001003020071600604c008
  | 8, 1, 11 => 0x24010d600c0801c0604e00045c04020070181322400800000010030c80701813001c0001003020070180f2c80080000000c0801c0608901001c00010030200701abe04c008000000100801c0619400059c0001003020070180f1940080000400c081101c01813002000010030200704c3d7dc00800000010f72880701813001c000100302007018b41940080000400c0801ebd018130020000100302007018190001180000400c0801c06194220020000900400c0803807018138
  | 8, 1, 12 => 0x400c070700604c000460000b40400c0801c061800080000400c0801c0604c00b020000100301c6901813120008001170108a00c0801c060020000108002007018130001680000400ebf02007018130020000108000c0801c063ac00800294010030200701813002000010030200604c3d2740080000400c0801c0604c009e6000010030203801c0604c00800000010034180708013001c0001003020d1018130002680002d0100302007018000a600035c0400c0801c06064008
  | 8, 1, 13 => 0x400c0801c0604ec100200035c0400c070700604c00800000090040200701813225c000900400cf102007018138002890900400c0801c0604e000010030200701819120008000043dc030200704c3d0020000108a0200701813224008001b301003020070181300200000c0801c0604c9d0880080000400c0707006080130020000900400c083440701813800004450030201c018130020003400302007018130880080000400c07018139144800200000c0801c060c413088008
  | 8, 1, 14 => 0xc0801c130f422001c00010030940201c0604c008000040214a01c0604c0005a0001e40400c083e4070180080000400c0801d3004c3d0020000100302007070130f40080000400c08b080701813002000010f700c07018131200080000400c0809407018000a6000000240108a00c0801c06700000470240100302007019c0001003418080840604c0080000400c0801c0606400106000010030200e01c061940080002d0100302007018130020000900400c0828807018138
  | 8, 1, 15 => 0x400c0701813120000460000100302007018134880080000000c070181312022001c000100302007080130f4008000043140801c0604c890020000900400c0801c0604c098000042280302007019860020000000400c0801c4a04c00700000010030204e01813001c000100301c1c018131200080000400c081400701813002000010030200704c3d0001180000435803020070186500200045479010030200701800800004020070198604c89002000010030202501c06180008
  | 8, 2, 0 => 0x400c082880701865002000012a100c0801c0604c008000000100801c0619489001c00010033c40801c0619400800024010030224e01c0604e0000900400c0801c06000298002c40100302007018130020008ec0400c0801c0604c0080000400c820200701813002000012c300c0801c0604c008000001e40400c0801c06001c0035c0400c0801c130f400800004200030200604c9d002000010030202501c0604c00800004228033140801c0600200001003020d101c06194008
  | 8, 2, 1 => 0x240100302007018130020000100302007018139b80080000402007018130880005a000010030200701813584008000005740400c0801c06001c0001080228030200701800800000010150200701813001c001e40400c0801c130f400800079010036480801c060020000000400c0801c060006e70000400c0801c130f4480020000100302007018000444d8000042000801c0604c89002000000d700c0e01c0604c0070002401003020070186000200035c0400c0701813120008
  | 8, 2, 2 => 0x400c0801c065c413002000010030201c0181300026800024010f700c0801c0604e0000100801c0603c13000168000000100302007018130b9c000100302007b180604c0080000400d060200704c3d0020000100301c0604c48000418000041e003020070181300200045c0302007018130880080000400c0701813120009120000100801c062d013000168000790100301c0604c480020000100302007018b43ac00800004b14030200701813002000010030200701865000098
  | 8, 2, 3 => 0x2ca01003020070181300200000003020070a00604c0070000400c08b2407018130020000002400c0801c0604c2270000400ec80200701813002000010030200701813002b98000d000c0801c0604c000260002280302007018130880080000400c0801d37018130020000900400c0801c1c01813800079010030203801c060020009fc240100302007018138002c70100302007018130020000100302007110130f400800004020070191d04c0005a0009d40400c0801c0604c008
  | 8, 2, 4 => 0x43dc03020070186500200001003b300801c0604c0080002435c0400c0801c0604e000010030202501c061d80080000001003020073ec3d001c0000c0801c06618130880080000400c0801c063949d0020000100302007018134d80080002d1e40400c0801c06002000010030200701813ab800800000010030203001813001c0000c0801c0604c22b2c008000040200e01c0604c0005a0006cc7901003020070180080000402007018132240021e0000900400c0801c0604c118
  | 8, 2, 5 => 0xc0801c0619422001c00001150100302007018007000241e40400c0801c0604e00001003020070186027400800004020d101c0604c0005a0000900400c0801c0604c4880000402007018132242200200001003020074c0061940080000400c0801c0659c13002000010030200707006194008000000110f00c0801c06001c003400400c0801c061800080000400c0801c06274000a60003400400c0801c06000298000043580801c0604c0005a00000cc50200701813088008
  | 8, 2, 6 => 0x400c0801c0604d7b00200000c0801c0604c2200016800000010030500701813001c000100302007018201940080000400c074c0062a8130020003400400c0801c0604c0080023b1e40400c0801c060020000108a00c0801c062d0008000043c40801c0604c0005a0000100801c0603c132240080000400cf102007018eb00200001003020070186500011800079010030202501c060020000900400c0801c0604c418000042280302007018220020000100801c062d013224008
  | 8, 2, 7 => 0x400c08b38070181300200000cc50200c01c0604c00800004b34030200701813002000090790100302007018008000000100301c0618048001c000100801c0604c000241680024f0900400c0801c0604e00400c0801c0603c1300009900000010030200716006001c000000400c070184800029700079010030dc0801c0600200035c0400c0801c061940080000400c081100604c0009a000010030200701813274008000000108a0200701800059c000108a00c0801c0603c008
  | 8, 2, 8 => 0x400c0801c0604ebb002000010030b00801c0600029800004228d600c0801c06002000010030200704c3d000268000000cc030200701813001c000b40400c0801c06064008000043540301c0604c48002000010030200701acf04c008000043580801c0604c890020000009101003020070180070000400c0801c065c4480020000000400c070181312000700004228030200e01c060020000000400ce7020070180070000400c0801c0619448002000010080380701813224008
  | 8, 2, 9 => 0x400c0801c0604e25002000a680402007018130001680004501003020070181300200000c0801c0604c89088008000043c40801c0604c8900200045c0400c0801c0618000800004b400302007018130020004542d01003020070180080000422803020d101c060020000111400cbf01c0604c0080000400d9201c0604c480020000000400c080e007018007001170100302007018000a6000010030b00801c0618000800004020d101c0604c890020000100301c0604c48350008
  | 8, 2, 10 => 0x402007018130001604600001003020070181300043800000020070181308800059c0000c0801c0603c130880080000402007018132240002600000024010030200701860700004020070700604c0005a00035c0400c0801c6704c008000000900400c0801c060a5c0045c0400c0801c0604c008002d201003020070181300200000c0801c0604c22b440080000400c080940701819002000010f70200701813000168000000108a0200701889001c000108a00cf102007018008
  | 8, 2, 11 => 0x100801c0604ccc001c00012d300c0801c0604c00800004314081f40701813002000010033140801c061800080002d0100301c0604c480020001e40400c0801c06274008000d70100801c0604c0005a000010033140801c0600029800024010030200701819002000000240100302007018137000793400400c0801c060020000100302007019d404c0080000400c081a40604c9d0020004700400c0801c0604c008000042280302007018000260000000400c0814007018007
  | 8, 2, 12 => 0x400c0801c0604c008fa0000000400c0801c06584007000d600c0801c0604c2200200090c0400c0801c0604c0080000400c0801c06000160a60000100302007018eb00041800000340030200701813025c001e40402007018130001680000400c0801c0604c850020000100801c0604c480001680000400cc502007018130020000111400c0801ca104c008000d001015020070181300200001003020070181300097800024010036480801c0604e000010030200701ad404c008
  | 8, 2, 13 => 0x4228030200707006002000000450100801c0604c00700000020070181322422001c0000004020070191d00016700000010030200701972001c000000400c0801c065c400700004020070700604c8900200001107228030200701800800003020d101c0604c220020000121e2280302007018008000043dc8a00c0801c06002000000790100301c061200070000400c2501c0604c48002000010030200701860000168000043dc0801c0604c890020000100301c0604c48488008
  | 8, 2, 14 => 0xd001003020070181900200035c042280302007018008000000118100c0801c06001c000902d0100302007018138000d001003020300181300200035c0402007018132240080000400c0801813276a40020000900400c07018131200080000400c0800807018130020000108a00c0801c060001180000400c0870807018130020000008a00c0801c060880070000400cc502007018130460000100801c0604c8900011800000010d60200701813059c0000c082880701813088008
  | 8, 2, 15 => 0x400cc502007018c60020000000413c03020070180070000400c0801c06088000a60000003b0100801c0604c00700000090790100302007019c00b540400c0801c0604c0080000400c0801c06180890020000900400c0809407018138000790108a00c0801c0600200001003020070181300087800004228030200701848002000010030200701889000298000790100801c0604c890020000100801c0604c48224008002750100301c0604c480020000100301c065c413120008
  | 8, 3, 0 => 0x79010033140801c060020003dc03020070181308800800004ad00801c0604c0005a000010030200701813b44008000000100801c0618000059c00010f7020a201c0604c0080000400c0801c0603c60002000012d600c0801c0604c008000790100302007019860020000108a00c0801c060006e8000000100301c0606448001c000000402007018000582970000400c0801c0603c000a60000000400c0801c6704c0070000400c0801c06180220020003400400c1401c0604c008
  | 8, 3, 1 => 0x10030200e01c06180008000030200701813088000460003400400c07018131200080000400c0801c0647413002000010030200e01c06000298000000100801c0604c00059c0001003020070180f04c008
  | 9, 0, 0 => 0x1003020070181312000835c0400c0801c0604c00801003020070181300011800003020070181308800701003020070700604c008010f700c0801c0604c00801003020071a40604c00801003020070181300009800004228030200701800701003020a201c0604c008000040200701813224007010033c40801c0604c00801003020d101c0604c0080000400c0801813274007010d600c0801c0604c008010030200e01c0604c008
  | 9, 0, 1 => 0x100302007018132740083400400c0801c0604c0080000400c0801c060640070900400c0801c0604c008000790100302007018007010030202501c0604c0080b40400c0801c0604c008010036480801c0604c0080000400c0801c0604c0070000400c0801c0618000701003020f901c0604c0080000400c0801c060002970111400c0801c0604c00801003020071100604c0080100302007018130004181e40400c0801c0604c008
  | 9, 0, 2 => 0x4020070181300016701003020070180f04c0080100302007018130880080100302007018132240080100302007018130001680000400c0801c06194007010033140801c0604c00801003020070198604c0080002401003020070181370108a00c0801c0604c00845c0400c0801c0604c008010030b00801c0604c0080000400c0701813120007
  | 10, 0, 0 => 0x400c0801c0604c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xf03c003fc0fc7f03f0cffce1e07807879c7e1e7987fe7c00003ffffc0180000000007ffff800000007ffffff80000000fffff000fffff00ff1fe00000001ff1fe001e1ffc000000c00001800f003f037ffffffffffff8000000000
  | 0, 1 => 0x3c00e07003c00ff0fff80000000001ff801e0003ffffff00006c00000000007ffff800000007fe0078000cc800fc0001b00000000001ff801f8000361ff801e0003ffffc000000000000000007fe007e0007fc7fe00787ff
  | 0, 2 => 0xf03c003fc0fc7f0000c000000001ffffe000000000000000003ffffc003ffffc00007fe007e0007fc7fe0078000ccb32e33321b6ccb2aaccadfffffc666436dff801e195bff003f0003fe0000000000000007ffff8037ffff867fe
  | 0, 3 => 0xc000003000186c03008cc8c1e0780787806c1e7987e00000ffc0ffff93c00ffc3c00f8000000007e078000607e70f00003c00e3f0f3c03ff3e1e07807879c7e1e7987e000cd33473337924cd3554cd4879e1801e1f1c078199879f
  | 0, 4 => 0xffc00fc000ff8f0000c0fcfe078007f81f8e0000000003fcff00fff3ffffcff3ffff80000000000007fffffffffcc800fc0001b0ffc00f0ffe00001fffffffe0000001fffc00000f003f1fc0f033ff3878000000071c078001879f
  | 0, 5 => 0xf03c003fc0fc7f0000c0fcfffffff8001ff00000000003fffffffffc003ffffffffc00000000000007ffff800000f03c030300360f3cc3fc2de078007f8030de07e19ff9b32ccb8ccc86d80000000007ffff80000000781f867800
  | 0, 6 => 0xe3332000fffff00ca1fffffffffe36c0000000003ffffffccc86d800000000007fe07ffe001f87ff81f8180f03c00000000fffff3f0001e001f8001c71ff80061ffc000000f0f00003cf3003cc781e001fe07e3f81f867800
  | 0, 7 => 0xffc0003fff007ffc00f00001e079fffffc7e0000000003c3f0ff0f0c703c30cf00307fe007e0000d87fe00787fefffff00000ffffffffffffffffffc666436c000000000000003fccc8003ffffc03fc7fe00700000d87fe0078656
  | 0, 8 => 0xccbffe3fff1b70000000001ffffffe665ffc000000000000003ffffc003ffffffffff81e000000000781f867800fffff03fc0fc700000000000000007f81c0e007801fe1c3c0f00f0f38fc0000000007ffe07ffe07ff8000000000
  | 0, 9 => 0xc0300fffff186fffff8cffc0000007f81c0fe07e01ff9f32003800006c00000000007fffff00000d8000000000000000fffff000f03f000fc01e07807879c7e007801fe1fff003f00006c3ff003c32b001ff81fff803801ff87800
  | 0, 10 => 0xc03003c3ce370f3cc2ff3e1e0780606006c0000000003c0f0000003f03c000303f38781e0000071c078001879ff0fc3fc3c3fc9f0c33c00c21e00007801c7e1e00061e7c3c0f0000000003cf30fc00664007e0000d87fe00507fe
  | 0, 11 => 0xffc00fc000180ffc00f0ffde000000001f81e07819ff9f3e003f00006c3ff002c3ff6619801ffe0db7f9fe567feffc0000000ff8ffc00f0fffe078007f81f8e007801fe1c00003f0000003ffffc03fc6018001fe00c3781f8467e6
  | 0, 12 => 0xf03c00000e380f3cc3ff3e1e079ffffe06c000000000300c000cc0061b00c823323781e001fe00c3781f867fe0ccb32e00001b0000000000199061c606036d996115995800003ffffc00000003fc03e6400700000d86640050656
  | 0, 13 => 0xffffffffff1b0000000000199665ffffe36c00000000003c0f00f0f38fc3c000c3cfff800000007fc078001879f0000003c00e07f03c00ffcfe0781ffffe30dfffff9fff8000000ff00003c0fc003f066599719990db6659556000
  | 0, 14 => 0xffffffffff1b6fffff00ff1986600666036d98651599583c0f00f0f00d83cf30ff0b7fffffe1ff8fc7fe1ff8078f03c003fc0180f03f0cffcc007fe07ffe00fff801e1fffc0f03f00fc0e3c0fc33c0c7ffff80000000079e61f800
  | 0, 15 => 0x3c3c0060f3cc0cf3c1e001f8000061ff80061ff800003ffffc003ff00003fc078000000071c7f800187ff0fffffc3ff0380fc3f300300000000001c93fffffffffffffff8ccc86dbfffffff2b000007fffff03fffff87fff
  | 1, 0 => 0xfffff00000fff00000000000000007ff8001ffffe01fe03ffffffffc0fc3fffcfc0c000007ffff8007ffff8065000000fc000000ffc0000ff1ffffff8001ff1ff801e1fffc0f000cc0061bc0fc33ff30781e7fffff1ffffff9ffff
  | 1, 1 => 0xffffffff003ff0fffffffffffffe36dffffffe003c0f000ff0001bc0fc33ff3787e181e1e0e0079e6607980000003fc0006f03f00ffcd99665ffffe36dfffff59ffbffffc00003ffc00003fc03f81e0000000007ffffe7800
  | 1, 2 => 0xff3fc03ffcfff0000000001e07800660030de07e19f91bffffc000000003c000c00066599000000007ffffd60000c000000000300c00020c2dfffffc666436dffe55f995bfffff8ccc86dbffffffc007fffffffff81b0000000000
  | 1, 3 => 0xccbfffffff1b700000000001e0780607807c1e7987f8783f0fff00fc0e03f03cc00c000007e00000000000000000000000000ffffffff0000f9800000000361980014195bc0f0000000603c0fc33ff3781e001fe00c3781f867e46
  | 1, 4 => 0x3ff03fff007003ff0ffffe07800678038de07e19f9983c003f00038e03c000c3cfe6400700000d86640050000ffc00e33321b0ffffff0cac00001f8000001ff80001fe0000000f0f381c3cf303fcfff9fe001fe0fc7f81e78078
  | 1, 5 => 0xfffff03ffcfff000000000001807ff807c0e01f861fe1fc00000f003f1c00f003fc38000001fff803ffffffffff00000fffff0000f3cc00f31ff801f8001ff01e00061e7c300c00f0f00d83cf30bfcf7fffff19990db7ffff80650
  | 1, 6 => 0xffc00fffff1b0ffffff0ffdff801f8001ff0007fe1e00332cc80f0f00dbffffeb3cf0781e00000000079e61f80000000fffffe070000000000000000600000c00600198183f0fff00fc0e3c0fc33ff38781e01e1e71ff8619e0060
  | 1, 7 => 0xf0000fc000fc0ffc00c0fffe0781ffffff8e000000000003fffffffc01c03ffc3c007ffff819800c30000000000cfb3efffff1b60000000001ffffff8000361fffffffffbffffc0ff0061bffffffff366599700000d86659556656
  | 1, 8 => 0x1cccde49ffffffffff99665c666436d990014195bfffffffffffffff003c3ff8781e01e1e01b079e61ff9efffff000000000000000fff9f67c00000001fffff7e000300c00f0f00d83cf30b3cf7e5f9719990db0000000000
  | 1, 9 => 0xc03003030036003000cc0d996640000036c000015801bff003f0003fe3ff003c32b000007ffff800665950065000000fffff006fffff0fffc007fe07ffe00ffffffffffc00ffff000001fff0003ffc7fe007e0000d87fe00787f8
  | 1, 10 => 0xffffffc000ff8fffffffffffffffffffffffffffe01fe000fffffffc01fffffc3ffc0000001fff800001ff8000000000fffff000fffff53ff39f67dc666436d9f7dd7f95bfffffffffffffc0fc33ff3ffffffffffffffffffff800
  | 1, 11 => 0x334001c000e480000000000180600606006c180004185b32cc80cc0061b32caab32367d9f7fffffdffffffdffff0f03c03c3ce3f0f3cc30f3f80601fe60030dffe4119ffb00c000cc0061bc0fc33ff3860187ffff81b0618416616
  | 1, 12 => 0xfff32e33321b6fff2afccade1f87f9f9ff93e1867807a73fcfffccfc6fb3fcbef32f000000e00072400000001a90f000fffffe38fffff30fffff801c0000361990014195bf2f03800006c3f2fc3bf2b07e1f81e1e71f87fe79ff9f
  | 1, 13 => 0xfffffe3fff1b7fffffffcac1e06007861c7e1e7907fe7f32cc80c0c00db32caab30b7ffff81fe07e3ffffffffe70c030030300360c3082cc2c00001ffffe001fffff9ffffc3f0ff0f0c703c3fff3c3067f997f9990df67f955e65e
  | 1, 14 => 0xffc00fffffff8ffffff0fff99001c0000361fffffffffc000000fff0003fcff003fc060180181801b00000000000300c00c0ce09030c41331399665c7fe436df97f559fdbfff03fff03ffffffc3fffffe1f80181801b7e1fc77e16
  | 1, 15 => 0x3ff1ffffe4f003ff0f35399665c666436d806411991b32c038cc006db32c82b32b781e001fe07e0781f867fe7fcff3ff3f31f6fcf3becced99665c666436d9965401943f2fcb8ffcbfdff2febbffbe65997f99f8df665955665e
  | 2, 0 => 0xfff32fffffffeffffffcfffff879ff879ffffff99ffffccd30073303924cd3414cd4e7d9f7ffff8db7ffffdfffe334cd1c0c1e4930411530421e07807879c7e1e7987fffc000038ccc86d800000032b000000e666f2480000001a9
  | 2, 1 => 0xccb32e33321b6fffffaccad99001ffffe361990014195bf3fcffcfcc7dbc30cf003007e1ffe01f81c7fffffffff00000fffffe49fffff00ff3ffffe00001f81ffffffff9fffffffffffffc3cf30fc007fffff00000d86640050656
  | 2, 2 => 0xfffff03c3ce3fffffffff3fe1f87f8786381e186781ffffffffffffc6dbfffffffff781e07fffffe3fffffe7fffcc800e00001b0c000080c8d9fe7fffffe37dfffff79ffbffccbffffc6dbffffff3ff060180181801b7ffff96616
  | 2, 3 => 0xcff3fff33f1be00000000001e078078780001e7987fe6332ccbffffc6db32caab32b66599719990db7fffffffff00000fffff000fffffffff0187fe07ffe06e187fe5f85b3ecfbfffffefc0000000000781e01e1e71f879e600798
  | 2, 4 => 0xcc800fffff1b0fffffa0ffc6018001981c820000000003f3fcffcfcc7dbfffffffff980607fffff20fffffa1ff9f03ff03ffffc7f03ffcffce0078007f8000e007e01e003c0f000fff3f1ffcff33ffffe7f9fffff8fb7fffff67fe
  | 2, 5 => 0xccb32e33321b60c3082cc2dffffe0606006dfffffff85b32cfb8fcf86df32fbabf2b7ffff8181801b0000000000cc800e33321b0ccb2aa0cac1f87ff807e0701f81e60003c0003f0003f03c000303f3e659971ff90db0000000000
  | 2, 6 => 0xfc3fffc3fe3f0ffcf3ff3e1e078000780701e018600603f0fff00fc0e3ff0ffc03c781e001fe07e3f81f867fe0f000000000fc0ff000c0fff99665fe66436dffe5559ffbff0fff0003fe3ff003c3fffffffffffffff879e61ff9f
  | 2, 7 => 0xfffff007fffff00ff01f87ffe07e07c1fe1e7987b32fff8fffc6df32caab32b0781e7fffff1ffffff807f80ffff03fff03f003ff3f001fffffffffff8e000000000332003800006c3f200283fb781e001800003781f867e06
  | 2, 8 => 0xffc00fc000ff8ffc0030ffe1e0780607807c1e6187987bfcf000ff03ffffcfc3ffff99a007fffff247ffffa87f9ccbffe3fff1b7003ff0f00180001c0000301990010195bc0f000ff03f1fc0fc33f237f9fe019980db7f9fe7fe56
  | 2, 9 => 0xf03c003fc0e07f03f0cffcff9fe7fe7e63ec0000000003ffffc0f0f00dbfffffffcf66599719990db0000000000ccb32e3f3e1b6cfbeeacfbde0781ffffff8fe07e19ff9fc3f0c00000703ffffffffffff99719990db7fe0078000
  | 2, 10 => 0xcc800e3c3c1b0cfbcca0fbd99665c666436df97f5dffdfffffffffffffc00f003fc3860187199901b6659516656ccb32e33321b6c08228008199665fe67e36d9fe5f5997b320cb800c86c33202a832b000007fffffff800000079f
  | 2, 11 => 0xc030000000300c3082cc2dffffe00001ff000001fe01ffffff800006c3fffffff2b7ffffffffffffffe00780000300c1cccde09334d51335399665ffffe36dffffffffffc0f000ff03f1ffffffffff8000000000000781f867fe7
  | 2, 12 => 0xfffffffffffff0f00030f3fe0781f8786381e186780183320c3ff0f06dbfff32b3ff7fe180181801b7ff847e616f03c003300186000000000199001c00003619965559958cd33400003924000014c008781e7fffff1f879e61ff9f
  | 2, 13 => 0xf03c03c3ce3f0f3c03ff3e1e0600606006c1e6107985b00c038ccc861b32caa332b01a068e666f2481a02881a9ff800e0000ff8ff800f0fff9f001f8001f71ff80161ffc300c00c0c00dbffffffffff87fffffff8e3f87ffe7860
  | 2, 14 => 0xf0fc3fc3c31c0f0030c00c00000007f8000de07e019f9b32ccbf00006c3ffffeb3ff60180019800c37fffffffffcfc00fc0001b8cfc00b0cbc6680038001c9066800a06a732fff8fffc6df32ffebf2b19a668066072099a6aa99a1
  | 2, 15 => 0xc030e333203600000000001e07807879c7e1e7987fe1f32ccb8ffc86dbc0fc003f0180600066072098068219a10000000000000003ff0f0001e00007879c7e1e7987fe7c300c00f0c00d830f20b3cb60180019800c3601f047e46
  | 3, 0 => 0xfccffe790000000373fffffffffffff996555995bfffffffffc6dbffffffffc787e1fe1e18e07fffffffff334cd1cccde4933400503526699a38001c90669aaa66a732ccbffffc6dbffffc03fc7fffffffff8db7ffffffe56
  | 3, 1 => 0xffffffffff186fffffffffc0078007ffe00e007fe1e000cd33400003924cd3554cd4fe5f9719f90fb7e59d7667600c03fc00300000c0300001f9001f8001fe1ff801c1ffc300c00c0c00d83cf30b30b7e7e1fe1e18f87e619f0676
  | 3, 2 => 0xc000030000360c3002cc2c180780787806e187985f85800003ffffc00000ffc0000787e1fffff8e3f8619e0060fffffe33321b6f03f0cfc8dffe65fe665ffdffe55f9ffc3c0000f0038fc00f003fc38781e01e1e71f861e417f97
  | 3, 3 => 0xfffff00cc0e41fffffff342007fe07ffe00e1fffe7e06332ccb8ccc86db32ffebf2b781e0000000c0781f867e46cfb3ee3f3efbf00000000007f9fff807fcf21f81ee6067f3fcffcfcc7db32caab32b6018001fe00c3781f8007e0
  | 3, 4 => 0xf03c03fffe3f0f3cc3ff3f8078007f8030f807e11f91b32fff8fffc6dfffffffffffffff8e0007247ffffff9a90fc3f03c3ce3f0f3cc3ff3f99001ffffe3600000000003c0f0000003f03c0fc33c00060187ffff81b7ffff967fe
  | 3, 5 => 0xfffff03300186fffffffc8dfffffffffe0000000000003c3f0c000007000000300006018001fe00c36019046646ccb32e33321b6fff2afcfffff879f8001ff1fff99ffffc0000073337924cd3554cd4f81e181fe1fe3f81f9e7fe7
  | 3, 6 => 0xffc00fc000ff8f0000c00001e07807879c7e1e61079e7fc0f0000003f03c0fc33ff3ffe007e0007e07fe00787fffffffff332ffefffffffffe0000007ffe00e007fe1e003fffff8ccc86dbffffffffffe400700000d87e40070656
  | 3, 7 => 0xc030fffff036000000000000001fffffc7e0000001ffc00ff00fff001c00ff03c0066599719990db67df75ffdffffc0fffc0ffff03f0cffcfe7f9e00001f9200001a60043c0f00f0f38fc3cf30ff0b19a6680666f248006aa9801
  | 3, 8 => 0xccb32e00001b0cc800a0cad99665c666436dfffff59ffbf2fcb8ffc86dbf2febbffb601ff81fff8c3e01ffc7e46fffff00000fff00000ac00dff801f8000001ff801e1fe0300c38ccc80d830c20b30b67f9ff19990df665955e656
  | 3, 9 => 0xffc00e00001b0000000000000001ffffe001fffffe1ffc3c0f3ff0f38fffff30ffffffe007e0007fc67c00587df0000000000000f0c33c00c1ffffe0000036c00001fe01bfff0ff0f0ffe3ff0cfc3fff86007e0000e07860060060
  | 3, 10 => 0xcff3fe33321b6cff2fbccade1f87ffffe381fffff81fe000003f0f0c003c30cc00307fffff19990db665955665600000fffff000fffff3fffe0000000001c920000000004320cb8c0c80d832c28b30b66400700000d87fe00787ff
  | 3, 11 => 0xf03c003300fc6f03f0cffcf996640000036c00000000003c0f00f0f38fc3cffcffcf8781e01e1e71f801e007800fcffffffff1f7fcfffefcedffffe0660030d806411991bc000000000603c0003032319a668e666f248186209989
  | 3, 12 => 0xfffff03fc0fc7fffffff0001f87ff807e0701f800600633ecfb8fcfbeff3efbaffef860180181801b079841679efffff00000fff00000f000f99665c666436d99655ff95c00000000000000000003ffe6599719990db0019506000
  | 3, 13 => 0xc03003030036ccb2aaccac000000660000d806401991bfffff8ffc86dbffffffffb66599719990db7ffff80000ffc00e00001b0ffc00f0001e07800660030d806411991b00c000ff00618000000000665fff19990dbe659557e56
  | 3, 14 => 0xf0fc300000000f0c33c0001ff801f8001ff1fe001e1ffccd3347333792400000000066400719990d86640050656fffffffffffff00000000018000000000301e000101f9b3f0fff00fc6e33f03ec32f00000000000007ffff9ffff
  | 3, 15 => 0xcc800fc0001b0cc800a0cadffffffffffffe1f81e60063fcff00fff3ffc3cf30ffcfffe007fe007fffffe07fffff03c003fc0fc70000000f0e6680000001c9000000a0007ffccb8ccc86d80000000007fffffe1e18e07ffffff860
  | 4, 0 => 0xfffff00ff1ffffe07ffe00e007fe1e003fffffffffc6dbffffeb3ff7fffffffffffff8000607e7cc800e00001b0ffc00a0cac6699a00001c93ffffffffffc0f000ff03f1fc0fc33ff3ffe007e0007fc7fe19f87ff
  | 4, 1 => 0xfffff000fffff0fff19967fc667e36d9965f5995b00c03ffffc61b00c8233236659971fff8db665ffd6656cc800fc0001b0ffc0000ff1ff879fffffffe000000000000003ffffc0003f03c000c665fffffff8dbfffffd7ffe
  | 4, 2 => 0xc000003fc0180f03f080fcde07800678038de0661999983f0fff00000e03f03cc00c19a66ffffff24fffff807f80c000fc000030ffc0020ffd997ffc666436d997ff5f95800003ffffc003ffffcc3fc781e001fe07e3f87f9e7fe7
  | 4, 3 => 0x334cd00000e490000000001ffffffffffffffffff59ff800003f00fc0e000000000c7fe00000000187fe00786160c03003c3c0360c3082cc2dff879c606036dfff99ff95bfc003f0003fe3ff003c3ffe6599719990db7ffffffe56
  | 4, 4 => 0xfcbf2e33321b6fcbfaefcadffffffe66436dfffffffffbfffffffffffffc30cf0030061990199901b061951661600000fc000e00ffc0000fffffffffe7e63edfffffff9db32ccbffffc6dbff00283ff000007ffff8007ffff807ff
  | 4, 5 => 0xffc00fc000ff8ffc00f0f3fffffffe67e37dfffffff9783f0f3f00f00e03f030c00c000007fffffff80000007ffffffffffc0fff0000000001ffffff8001ff1ffffffe000cdffc0000393c000017c0098060000007208000021801
  | 4, 6 => 0x300000000e0803000103121e07807801c7e1e7987fe7f32003800006c3ffffe832b000000e666f2480000000000f03ce3332036fffff3fcac00001c666436c000000000332ccbffffc6db32caab3ff001e1801e18000001980000
  | 4, 7 => 0xcff3fff33f1beccb2aaccac0000007801c0e000000000300c000fcf061b3cfb233ef001ff800000038000007800ffffffffffffffffffffcadffffe00001ffe000019e01ffffff8ccc86db32cabff2b000000066072080000001a1
  | 4, 8 => 0xfffff000001b6fffffff00dff879ff879fffff801e1fffffffffffffffc00ffc3c00001ff81fff8038000000000fffff03ffcffffffffffffe000003ffffc9e00000006a732ccbffffc6dbffffeb0007fffffffff8d87ffffffffe
  | 4, 9 => 0xffc00fc000ff8fffffffffe0000000000001ff801e1fffc0f000cc0061bc0fc33c000000001e00003001e00678600000fffff1b6fffff00ffdff87ff8001ff1ff81fe1fffffffc00000003ffffffc00000007ffff8db00000007fe
  | 4, 10 => 0xffc00fc000ff8ffc00f0fffffffe00001c93ffffffe007fffff8ffcbfdfffffffffbe65997f9990db7fe00007f8337ff03fffe4f003ff5f0039f67dc666436c1e7987e00332ccbffffc6dbc0fc233f360180019800c36019046000
  | 4, 11 => 0xfffff00000038fffffff0006699a3999bc92669aaa6003ffffffffffffc00000c000000668e666f248006a819a9000001cccde490000000ffe6699a3999bc9200000a66a732ccb8ccc86dbf3cefb33b0781e01e1e71f879e607f9f
  | 4, 12 => 0xfffffff3ff1fefff3ffccfdffffff87863f1e1867e0183c0f000fffff1fc0fff3ff3fffff8e666f24fffffff800003ff03fff007003cc0f0006699a00001c9200001fe01ffffffffffffe00000000007ffff800000007ffffff818
  | 4, 13 => 0xff00e0000007ffe00e000000000333ccffcccc6db33caeb32b66599719990db66595567ff330cc00ccce49330d453353ff801f8001ff1ff801e1fe3ff003f0003fe00000003c3ffffffffff8db6659556656
  | 4, 14 => 0xffc03fc003ff8ffc03f0fff99665fe66436c0000000003ffffc0fffc01fffffffc00001ff80000000001ff87800fff32ff3321b6fff2afcffc0000000000001ffffffffffffffc00003ffc00003fc00001ff81fff803801ff87800
  | 4, 15 => 0xfffff00000000fffffffffe0000000000001ffffffe0000000000003ffc00000000399a668e666f2499a6a801a8334001cccde48334d55035399665c7ffe36f996555995bc3f0ff0f0c70000000000000000006007008006001981
  | 5, 0 => 0xf3cc3ff3fffff9ffff9fffffff9fffffffffc0000000000003fc007f81e01e1e7ffff9e67ffffc030003f00f87c03e08ff8e0000007879c7e0000001e7fc0f000ff03f1fc0fc003f07f9fe7fffffff8000000000
  | 5, 1 => 0xf03c03c00e070f3cc3ff0fff879ff879ffe00000000030000000000603000020323000000000000019a6aa99a9ffc3cfffffffffffffffffffe7f807ff9fffe07e19ff9c3c0f00f0f38fffffffffffffffff1f9f7dfffffffffdf
  | 5, 2 => 0xf0000ffffffc0fffffc0fffffffff8000001ffffffffe3ffffc0f0f38fc3cf30ffcfffffffe01f81c7ffffff8180003f0003f0000000f00001f9665c6665fedf9655d9fdfff0fff00fffe3ff03fc3fffff997f9997ff0000000000
  | 5, 3 => 0xfffff0000000000ff1fff8007f81f8ffffe1fff9c00000000000003f03cc00c7ffff81e1e71ffffffff800fffffffffffffcfbeebffbffffffffffe001ffffffe0003c0f00f0f38ffffffcffcfe659971f997dbe65f557fd7
  | 5, 4 => 0xf000000000fc00000000001ffffffff81ffffffffffffffff03fff03fffff003c3ff87e007e00001c07e0018018ffc00fffff000ffffff0ff1ffe7dffe7dffffffddffffff2fcbffffffdffffffbfffffe007e0007fc6640050656
  | 5, 5 => 0x340d1c00d0080340510011e078000001f8e000019e01ffeffb8fffbffffeffbffff878180181871f079841e79fcfb3ee3f3efbfccb2aaccade000007f81f81e07e181f9fc0f000ff03f1f00c8233237fffffffffffffffff80000
  | 5, 6 => 0xcf800e0000fb8cf800b0fbfffffffffffc7ffffffffffffcff00f0f38fffcff3ffcfffe007ffffffc7fe00787fffffffffffffffffc0000ff01e7fe07fffc7e1e7fe7fe7ffffffffffffffffffffff3fffffffffffffffffffffff
  | 5, 7 => 0xffffffffffffffff2afcfffffffffffffffe1e79801e63c0f000ff00003c0fc33ff07f9fe7fffffffffffffffffffc0000000ff800000f000e1f87ff807e070000000000000003fffffffc000000000781e07ffff8007ffffe7ff8
  | 5, 8 => 0xffffffffffff8ffffffffffff879ff879ffe1e7987fe7fff003ffffffe3ffffc03fc7ffff8000071c7fffffff9fffffffffffffffffff3ffffffffffffffffffe7f9ffffc0033403334004003540c007fe007ffffffc0000000000
  | 5, 9 => 0xe000000000f0fff801f8001ff1ff80001fe3ff003f0003fe3fffffc3ffffe007fe1e7fc7ffe6787ff0000003fc0fc70000000fcfffffe07f80001ffffffff83ff000000038e3ff003c3cfffffffffffffffffe67ffff
  | 5, 10 => 0x1ffffffffffffffffffe1fffffffc0f00381ffffffffc3fff997f9997ff6659556656ffffffffff000fffff00ff1fffffffffffffffffffffe000003f0003fe00000003ff87e1ffffff81c7ffff987f8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf53d44bfc0fd7f53f0fffcebe2f84f879d7ebe799ffe7fffffffffffffeabafc2abe7ffffc9555c02fffffffa83aaeabfffff568fffff00ff1fe000daaa9ff5fe281ebffd545500e002a5d54f03ff43fffffffffffffd575f8557c
  | 0, 1 => 0x5515403c00e97553c0fff0fff80120001001ffa81eaa0fffffffffffffeabafc2abe7ffffc9555c02fffffffa83eec00fd5547faaac0000af9ff801faaa9ff5ffa81ebfffffffe4aaae016abafc28007fe007eaaa7fd7fea07afff
  | 0, 2 => 0xf53d44bfc0fd7f53f0fffcf55d57ffffead155d7e015e2abaafffffd5a3ffffc03fc7fe007eaaa7fd7fea07afffccb32e33323b6ccb2aaccadfffffe777776ffffffffb5fff003f5553feaab00002be777ddfffffbff7ffffd67fe
  | 0, 3 => 0xc411043100396c4300acc8cbe2f84f879d7ebe799ffe7c00ffc0aaac01400afc28007a80024aa07e97a8a07afe75f15427c14ebf5f3c0fff3ebe2f84f879d7ebe799ffe7ccd33473337124cd3554cd4af94192b4bf5d2f8b9faf9f
  | 0, 4 => 0xffc00fd554ffaffd40f5fffea7a897f81faf4056015593fcff1bfff3ffffcff3ffff80000000000002a8a07aa83eec00fd5547faffd40f5ffe00000daaa8ff400000015f3d45512f503f5fd4f03fff3af80012a0a75d2f8a07af9f
  | 0, 5 => 0xf53d44bfc0fd7f53f0fffcffffffffffffff55d7e155f3ffffffffff5b7ffffffffdd5755c95558007ffff802805f17c23838ab75f3ccffd2fea7a897f81fafea7e1fff9f32ccb8ccc8eda228a8222a7ffffc9555c02fffffffa83
  | 0, 6 => 0xaaeabf3bbb120fffff00da1fffffffffffff55d7e155f3ffffffffffffeabafc2abe057ea5b54a0168575805018fffff92aab805fffffff507ff801faaa9ff5ffa81ebffc280a09f0f10a17cf3003cc7a9ea25fe07ebfa9f87ffe7
  | 0, 7 => 0xffc0090000800ffd40f5507fffffffffffff55d7e155f283a0f60f0c502830cc00307fe007eaaa7fd7fea07afff5515400000a9755140ff50ffffffe777776f55d7e15152abaafffffd5a3ffffc03fc7fe00788885d97fea07aed7
  | 0, 8 => 0xccbffe3bbb3b788abf0a8a9fffffffffffff55d7e155f2abaafffffd5a3fffffd7fdfa9ea01540402fa9f87fa83fffffdbfebfd7aaebf0aac9ea7a897f81fafea7e1fff9d7c5f09f0f3afc28a302a8e7ffea7ffea7ffd57580557c
  | 0, 9 => 0xeefbbfffff7fefffffacffdea7a897f81fafea7e1fff9f3200384440eca22000022a7fffff9dddddbd575f85454aaeabfffff568fffff00ff0be2f84f879d7ebe799ffe7fff003f5553febff503d7ff801ff815558028015f85000
  | 0, 10 => 0x5f17c27c3cebf5f3ccfff3ebe2f84707156e1451815053d4f512ff03f5fd4fc3fff3af8be13e1e75faf9e67ff9fa0e83d83c3140a0c33000c0be2a84f829d7ebe781ffe7fffffe4aaae017ffffffd41f76007eaaa3fd7fea0527fe
  | 0, 11 => 0xffc00fd554ffaffd40f5fffea2a897a81fafea781fff9fff003f5553febff503d7fff71dc37ffe3ff7f9fe567feffc00fd554ffaffd40f5fffea7a897f81fafea7e1fff9eabaafffffd5a3ffffc03fc721c825fe03eb7a9f8567e6
  | 0, 12 => 0x5f17c27c3cebf5f3ccfff3ffffffffffffff55d7e155f310c410cc00e5b10c82b3237a9ea25fe07ebfa9f87ffe7ccb32e33323b688a2a088a999261c626076d996115995aabaafffffd5a2abaffd6bde6400708881d96648052656
  | 0, 13 => 0xfffffffffffffaaebf0aaf9ddf77ffffeffd55d7e115f17c5f09f0f3afd7cf33ffcfff80036aaa7fd7f8a07affff51544bd40fd7f53c0fffcfffffffffffffffffffffffe80a012ff01503d4fc003f066599719991db6659556656
  | 0, 14 => 0xffffffffffffffffff0aff998660c666076d98651599597c5f09f0f3afd7cf33ffcfd5755fe1ff8b45561f80078f53d44bfc0fd7f53f0fffce007fe0555600aaa7fffea0fd4f509aa520b7d4fc3fd4dfffffc9555c02fffffffa83
  | 0, 15 => 0x4e13827c3c6be5f3ccacf3dff801faaa9ff5ffa81ebffeabaafffffd5a3ffffc03fc7f80036aaa7fd7f8a07afff0aeabb42bf0280ac3f000300000000000000aa281eaa0ffffffceeeeedffffffff6bfffffffffffffffffffffff
  | 1, 0 => 0x5515400000a97000000a00955d57ffffead1ffffe01fe02bffedaafc0b42bafc280c55755fffffab47ffff807f8aaeabfffff568fffff00ff1fffffffffffffffffffffffd4f512ff03f5fd4fc3fff3fffffffffffffffffffffff
  | 1, 1 => 0x6d5547fa0000000af9fffffffffffffffffffffffd4f512ff03f5fd4fc3fff38501413e1e2142f9e600798f53d44bfc0fd7f53f0fffcfddf77ffffeffdfffff59ff95455000002a5c00003fc03fffffc9555c02fffffffa83
  | 1, 2 => 0xff3fc6fffcfffaa2bc0aaf9ea7a88770172fea7e1ffb1fffffe4aaae017ffffffd41f77ddc95558027ffffd62824c000210102b24c100a4c2dfffffe777776ffffffffb5ffffffceeeeedffffffff6bfffffffffffffd575f8557c
  | 1, 3 => 0xeeffffffff7ffaaebf0aaf8be2f84f07957ebe799ffa7c2b0aed00fc0a02b03c000c55755fffffab45575f80578aaeab92aab292fffff0050998000c2220765982014995bd4f512ff03f5fd4fc3fff3fa9ea25fe07ebfa9f87ffe7
  | 1, 4 => 0x3ff02aab005002bf0a001ea7a8977817afea7e1ffb9fff003f5553febff503d7ffe6400708881d96648052656ffeabf3bbbbb2ffffff5daf55801faaa8ad1ffa8001fe17c5f09f0f3afd7cf33ffcfd5154361fe0b45501e00078
  | 1, 5 => 0xfffffffffffffaaebf0aaf8abaaf27807d2eabf87ffe1fd45512f503f5fd4f03fff380000000000002a8a07aa83aaeabfffff568fffff00ff1ff801faaa9ff5ffa81ebffd7c5f09f0f3afd7cf33ffcfffffff9dddddbfffff856d4
  | 1, 6 => 0xffeabfffffffaffffff5fffff801faaa9ff555800015f3bbeeedfafdafbffffeb3cf2f8be01414402af9e67fa83fffffffffffffaaebf0aaf8882200600052c88601598182b0aed00fc0a17f53fd54daf8be13e1e75f851460551c
  | 1, 7 => 0xffc00fd554ffaffd40f5ffffffffffffffff55d7e155f003ffe4aaac01403afc28007ffffe9dd5dcbd575f85444fffffffffffffaaebf0aaf9ffffffffffffffffffffffffffff6ffaff5fffffffff3e6599719991db6659556656
  | 1, 8 => 0xc44444855140f575799665c666476d996555995bffffffffffffffffffffffaf8be13e1e75faf9e67ff9ffffff92aab805aaebf0a001fffff2555700bffffffea0d384e09f0f1af97cf32b3cf7edfb71dd95dbd455d05454
  | 1, 9 => 0x4c130230302b64c308acc2c882200000052c000015801bff003f5553febff503d7ffd5755fffffab4777df80778ffffffffffffffffffffffe007fe0555600aaa7fffea0eab553f55515b7ff5002bfc7fe007eaaa7fd7fea07afff
  | 1, 10 => 0xffffffffffffffffffffffffffffffffffffffffe15ff2abfffffffd5b7ffffc2bfc00155815558000015f80000aaeabfffff568fffff51ff3bf6fdc767576fbf7ddffb5ffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 11 => 0x334001c444c482240000250982604606056c986115985b32ccb0cc88e5b32caab3237ffffffffffffffffffffff5f17c27c3cebf5f3ccfff3fdde21feea8ffdffec159ffb10c410cc00e5b54d83f763f77ddfffffbff777dfd677e
  | 1, 12 => 0xfff32f3332bb6fff6afddaf41d07b8f8ea9141866005a33bcefdccfcefb3bcbeb32f00000062222240000000128ffeabfffffffaffffff5fffff801e2221765dda014995bf6f538ee42edff6fc3ff6bafebfdbe1ff5faffe7fff9f
  | 1, 13 => 0xffffff3bbbbb7fffffffdaebe2e84f869d7ebe791ffe7f32cca8c8c8adb32caab30b7ffffedff5febffffffffe74c130230302b64c308acc2d55d57ffffead1fffffebfee83a0f60f0c502830cc0030677997b99b1df677955665e
  | 1, 14 => 0xffeabfffffffaffffff5fff99001c2220765bb281ebb5ea8aa1bfff15a3fcff003fc260981181815b04104044141304c04c0cc09130c453313d9765d7fe4fedfb7f559fdbfff53fff53ffffffc3fffffe9fa11d5855bfe9fc7fe97
  | 1, 15 => 0x3ff0eeef44d002bf0a25199665c666476d996555995b32c438cc40edb32c82b32b7a9ea25fe07ebfa9f87ffe7ecfb3fb3f33f6ecf3bacced99665c666476d9965411953f6fdbaffcbfdff6febfffbe65997399b1df665955665e
  | 2, 0 => 0xfffbbfffffffeffffffdfffffaf9ffaf9ffffff99ffffccd31073313124cd3414cd4fffffffffffffffffffffff314c5180c18412041153042be2f84f879d7ebe799ffe7c0000184440ec800000022a00000062222240000000128
  | 2, 1 => 0xeefbbf3bbb3b6fffffacdadddd57ffffeff5ddf7f49dfbb3ecfecfccfdaa38ec223a05615da01f8142fea7faa9baaeabfffff568fffff00ff1fffffb7fd7fafffffffff9fffffffffffffffffffffffffffff9dddddbf77dfd7656
  | 2, 2 => 0xfffffb7ebfebfffffffff3f41d07b07862814186600183fffffffffffffffffffffffffffffffffffffffffffffcc800e11103b2cc900a4cadddf77ffffeffdfffff59ffbffeeffffffffbffffff7fff77ddd9d5d95b7ffffd6696
  | 2, 3 => 0xcef3bf733f3be8ae2f088b8be2f84f87985abe799ffe6fbbeefffffdffbbbefeb3bf66599719991db6edb57eed7aaeabfffff568ffffff5ff6987fe4757656e9877f5d85bffffffffffffeabafc2abe2f8be13e1e75faf9e60579c
  | 2, 4 => 0xeeeabfffff7fafffffa4ffc62188119818824012004483b3ecfecfccfdbf7deff77bddf77fffffeb4fffffa9ff9f53ff4bfebfd7f53fffffce007a80550000a0056014003fcff1bfff3ffffcff3fffff77ddfffffbff7ffffd67fe
  | 2, 5 => 0xccb32e33323b6ccb2aaccadfffff6757756ffffffffa5f32dfb8ece8edf32ebabb2b7ffffd9d5dd5bd575f85414cca22e33323b2ccb2aa4cac158576807e0501581e00063ff003f5553febff503d7fff65d975ff93fb5455d04574
  | 2, 6 => 0x5fd7fb7c3febf5ffcffff3e140504807805014018000602b0aed00fc0a02b03c000c7a9ea25fe07ebfa9f87ffe7ff0006d554ffaff140f5fffdde65feeecffdffed559ffbff003f5553febff503d7fffffffffffffffffffffffff
  | 2, 7 => 0xaaeabfffff568fffff00ff09da776e07e57c9de1f5987b32fff8eeecedf32efebb2b7fffffffffffffffff857fc003ff02aab005002bf0a001fffffffffffff55d7e155f3b2003a5541fcbf650293fb7a9ea01d4054bfa9f87fe87
  | 2, 8 => 0xffc00fd554ffaffd40f5ffe9c2704e07857c9c6195987bfcf51bff53ffffcfc3ffffddf55fffffeb47ffffa8ff9ccbffe3bbb3b788abf0a8a999001c2220765992014995bd4f512ff03f5fd4fc3fff3ff9fe31ddc5dbff9fe7fed7
  | 2, 9 => 0xf53d44bfc0fd7f53f0fffcfd9f67f67e67ed51c76111d3ffffedfaffafffffffffcff77ddf9ddd9db5575f84454ceb3ae7f3e7bedfbeeacfbdffffffffffffffffffffffc000000000000154503d541fff99799995db7ffb57eed7
  | 2, 10 => 0xce828e7d3c7badfbcca4fbd99665c666476dbb6d5fbb5fffffffffffffffffffffffe6599719991db6659556656ccb32e33323b688a2a088a99de77ee67e77d9de5f5997b3208b844c8ecb3242a932b0000036aaa3fd000000057c
  | 2, 11 => 0x4c130230302b64c308acc2caa2a80000152e00001fe01ffffffceeeeedffffffff6bfffffffffffffffffffffff334cd1cccdc49334d553353ddf77ffffeffdffffffbfffd4f512ff03f5fd4fc3fff380000000000002a8a07aa83
  | 2, 12 => 0xfffffffffffffffffffffff41d07b07862814186600183bb4e3ff5f1ffbfff32b3ff7fe985981855b7ffa47ee97f53d443b80b97a02b00a88999001c222076599201499584411000002004000014c00fffffffffffffffffffffff
  | 2, 13 => 0x5f17c27c3cebf5f3ccfff3ebe2604606156cbe691fba5f32ccb8ccc8edb32caab32b012048e226a240120280128ff800ed554ffaff940f5fffff801faaa9ff5ffa81ebffd304c08c0c0ad974d23f74bd07ffed5f58a2d075f85060
  | 2, 14 => 0xa0e83d83c3140a0c33000c1c872097f80fadea7e159f9bbbeefffffdffbffffeb3ff62188219801cb6a9b07eec7cec00f51143baced00a4cbc668003888989066880a26a732fff8eeecedf32efebb2b19a668c664e2099a6aa99a1
  | 2, 15 => 0xccb32e33323b688a2a088a8be2f84f879d7ebe799ffe7fb2ecbaffc9fdbf6fe823fa188620466062098868299a100000000000000000000000be2f84f879d7ebe799ffe7d304c08f0c1ad974f22b3cb6a9aa21d805cbea9f07fec7
  | 3, 0 => 0x2c4544680000000271fffffffffffffddf7f5ddfbffffffffffffffffffffffd0741ec1e18a07aeb9faae3334cd1cccdc49334d5533526699a3999b892669aaa66a7bbeefffffdffbffffc23fe7ffffffffffffffffffffff
  | 3, 1 => 0xffffffffffffffffffffffe007fe0555600a0057e140004411000002004441014c40f65d9759f91fb7659d5667600c039000300000c0300001ff801faaa9ff5ffa81ebffd384e08e0e0ad97cf32b34b76741fc9e99f976699d2676
  | 3, 2 => 0x4c110230102b64c300acc2c982f84707056e987195d85aabaafffffd5a2abafc02bc50741ec1e18a05061980060ffffff3bbbbb7fffffffdafffe65feeedffdffed5fbffd7c5509f053afd7cf03ffcfaf8be13e1e75faf9e67ff9f
  | 3, 3 => 0xfffff9aeebc45fffffff746007fe0555600a0057e1400332ccb8ccc8edb32caab32b7a9ea21dc05cbfa9f87fec7dfb7ee7f3efbf8aaae0aab8378df6807f0521581ea6067b3ecfecfccfdbb3ceeb33b721c825fe03eb7a9f8047e4
  | 3, 4 => 0x5f17c27c3cebf5f3ccfff3f887a88770072f887615d91b32fff8eeecedf76fffff6bfffffcf777e26fffffffbab5f17c27c3cebf5f3ccfff3fddd57ffffeff555d7e015f3d4f512ff03f5fd4fc3fff3f77ddfffffbff7ffffd67fe
  | 3, 5 => 0xfffffd3babb97fffffffd8fffffffffffadb55d7e155e00000000000000000000000721c825fe03eb721d856766ccb32e33323b6ddb6afddafffaf9ffaf9ffffff99ffffc00000311111204410144d4fa9eba5fe1febfa9f9fffe7
  | 3, 6 => 0xffc00fd554ffaffd40f5ffebe2f84f879d7ebe799ffe7fd4f512ff03f5fd4fc3fff3ffe007eaaa7fd7fea07afffffffffffffffffffffffffe00000000000000000000003fffffceeeeedffffffff6bfec00708885d97eca07aed7
  | 3, 7 => 0xeefbbfffff7feaaebf08af800000daaa8ff400000015f000ff00aaa001400af0280066599719991db6edb57eed7fffd4fffd4fffffff0ffffe220880000100200000a60057c5f09f0f3afd7cf33ffcf8886680444c008004aa9801
  | 3, 8 => 0xccb32e33323b6ccb2aaccad99665c666476dbb6d559b5bf6fdbaffcbfdff6febfffbe21ffa1dd59cbe21dfd76465515400000a9700000ae00dff801faaa9ad1ffa81ebfef32ccb8ccc8edb32caab32b66599719991db6659556656
  | 3, 9 => 0xffc00f1110bb2aac00008a955d57ffffead1fffffebfefff5f3ff5f3ffffff33ffffffe007eaaa7fd7fea07afff00000000000000000000000aa2a80000152e00001fe01fffa0ff5f5ffebff5cfd7ffd06006c0a00a05060000060
  | 3, 10 => 0xcef3bf333b3b6cef2faccad55d57ffffead1ffffe01fe283a0f60f0c502830cc00307fffff9dddddbf77dfd7656aaeabfffff568ffffff5ff600000000000000000000001324ca8c0c8ad932c2ab30b66400708881d96eca07aed7
  | 3, 11 => 0xf53d44bfc0fd7f53f0fffce882200000052c00000100117c5f09f0f3afd7cf33ffcfaf8be13e1e75faf9e67ff9fecffffbbfb3f7ecfbfaecedfffffa775772fddf7f5d91bd400104402e4bd4503d76399a668e666e2499a6aa99a9
  | 3, 12 => 0xfffffdbfebfd7ffffffffce158576807e0501581e000637edfb9fcfbeff7efbbffefa709813a1a35f2f9a45679e5515400000a9700000ff00f99665c666476d99655fb95c000000000000000000000066599719991db4451504454
  | 3, 13 => 0x4c130230302b64c308acc2d886208660072d886415991bfffffeffeffdfffffffffbf77ddf9ddd9db7ffff846d4ffc00f1110bb2ffd40f5dafea7a88770172fc87615d91b90e412ff01f5a80ac022b2665bb719991dbe659557656
  | 3, 14 => 0xa0e8390283000a0c3300001ff801faaa9ff5ffa81ebffccd3347333712489254089466511719991d96659552656fffffffffffffaaebf0aaf9c800092a80fa5ea28149f9b3b0afd44fceeb3b43e932f00000000000002a8a07aa83
  | 3, 15 => 0xeec00fd5547faeed00a4efdfffffffffffff55d7e155f3fcff1bfff3ffffcff3ffffffeaa7feaa7fffffe07fffff53d44bfc0fd7f53f0fffce220000000100000000a2007ffccbccccaedaab8a8222a7ffffed5f5ca2fffffffae3
  | 4, 0 => 0x5514000501fffff2555700b55d7e14003fffffffffffffffffebbff7ffffffffffffffffffffffeec00f11103b2ffd40a4dac2208800001002aa281eea0fd4f512ff03f5fd4fc3fff3ffe007eaaa7fd7fea07afff
  | 4, 1 => 0xaaeabfffff568fffff00ff199677c667676d9965f5995bbbeefffffdffbbbefeb3bf665ddf1ddd9db665dfd6656eec00fd5547faffd4000ff9fffffffffffff55d7e155f2abaafffffd5a2abafc02bc777fffffffbfffffffd77fe
  | 4, 2 => 0xe42804bfc07d2f53f0a4fcdc8720967807adc8661599982b0aed00fc0a02b03c000c5df77fffffeb4fffff817f8eec00fd5547faffd40a4ffd997ffc777676f9977f5d95aabaafffffd5a3ffffc03fc7a9ea25fe07ebfa9f87ffe7
  | 4, 3 => 0x11044000008010000002001ffffffffffffffffff5dff800000900500a000000000c7fe00588085597fea07ae974e13827c3c6be4e38cace3dffaf9e727176ffff99ffb5fff003f5553febff503d7ffe6599719991db6edb57eed7
  | 4, 4 => 0xfdbf6e3bb2bb7fdbfaffdaffffffffffffffffffffffffffffffffffffeabafc2abe261991191915b2619556616ffc00fd554ffaffd40f5fffffffff77f77effffffffbdfbbeefffffdffbffffeb3ff55755fffffab47ffff807f8
  | 4, 5 => 0xffc00fd554ffaffd40f5ffffffffef77f77ffffffffb7c2b0a2d00f00a02b030000c0000036aaa3fd000000057cfffffffffffffaaebf0aaf9ffffffffffffffffffffffc4455000002014000016c0088822000004008000029801
  | 4, 6 => 0x1300004404c081304051312be2f84f879d7ebe799ffe7fbbaafceeececbffffe936b00000062222240000000128ffffff3bbbbb7fffffffdae00000c2220764000000115332ccbbddd9ffb32caab3bf00141801418000001980000
  | 4, 7 => 0xcef3bf733f3becef2faccbcaa2a807801d2e005001541338ce19fcf1efb7cfb2b3ef000aa000000028000005000ffffffffffffffffffffffeaa2a80000152e00001fe01f76ddb8cccaedf32cabff2b80000042202200000000120
  | 4, 8 => 0xfffff92aaba97fffffff50fffaf9ffaf9ffffff99fffffffffffffffffeabafc2abe001ff815558028015f85000ffffffffffffffffffffffe000001888889000000004a3bbeefffffdffbffffeb3ff7ffffffffffffffffffffff
  | 4, 9 => 0xffc00fd554ffaffd40f5ffe0000000000000aa281eaa0fd4f510ee02e5fd4fc3ff63a208801e0034b2a9e056786aaeabfffff7fafffff00ff9ff857faaffff5ffa9febfffffffe4aaae017ffffffd418000036aaa3fd000000057c
  | 4, 10 => 0xffc00fd554ffaffd40f5ffffffff2555700bffffffea0ffffffeffeffdfffffffffbf77997fbbb3ff7ffb5047fc113ff02aab805002bf5b003bf6fdc767576fbf7ddffb5fbbeefffffdffbffffeb3ff62188219801cb6219056646
  | 4, 11 => 0xfffff92aab805fffffff5066699a3999b892669aaa66a7ffffffffffffeabafc2abe0006686666a248004a81128000000c4444480000000250220881888989200000a64a732ccb8ccc8edb32caab32b2f8be13e1e75faf9e67ff9f
  | 4, 12 => 0xeefbbff3ff3feeef3faccfd41d07b07862814186600183d4ffd2ffaff5fd4ffffff3fffffcf777e26fffffffbab003ff02aab005002bf0a000220880000100200001ee00fffffffffffffeabafc2abe7ffffc9555c02fffffffa83
  | 4, 13 => 0xf50060000000000000000000000333ccfcccccedb33caeb32b66599719991db6659556656330cc0ccccc49330d453353ff801faaa9ff5ffa81ebfffff003f5553febff503d7ffffffffffffffff77dfd777e
  | 4, 14 => 0xffc03fd557ffaffd43f5fffdde65feeecffd55c54115f3ffffe4aaae017ffffffd41801ff815558028015f85000fff32ff776ffefff6afdffe0000000000000aa281eaa0d5455000002a5c00003fc03801ff815558028015f85000
  | 4, 15 => 0xfffff92aab805fffffff5060000000000000aa281eaa0c0000000000a4800000000219a668e666e2499a6a811a8334891cccdc48334d55135399665c666476d996555995a83a0f60f0c502830cc003008822006006008886029981
  | 5, 0 => 0x55140f5507ffff9ffff9fffffff9ffffd545500000201400003fc01ff8be37ebe7ffff9e67ffffd535443f00f97d53e0fff8e000004a828d740000001473d4f512ff03f5fd4fc02bf27ffffffffffffd575f8557c
  | 5, 1 => 0x5f17c03c28e975f3ccfff0fffaf9ffaf9fff55d18155f31000104400e4b10402932300000000000000882028881ffffffffffffffffffffffffe7f8dfff9ffffe7f9ffffd7c5f09f0f3afd7cf33ffcfffffffbfdffdfffffffffdf
  | 5, 2 => 0xffeabfffffffaffffff5fffffffffffffadbffffffffefffffedfaffafffffffffcffffffdb55fc16fffffffa9b0002b0002b0000000f00001fb665d6ee5fedfb6d5fbfdfff0aff55fffebff53fd7fffff997fbbb7ff557150457c
  | 5, 3 => 0x6d5545680000000af1fffa9b7f81faffffe1fff9c00000000000000000000007ffffdbf5ff5fffffffff9ffffffffffffffffffffffffffffffffffadbffffffffefffffedfaffafffffffffcfeedbb71f997dbeedf57ffd7
  | 5, 4 => 0xf500049540fd2a000000ac9ffffffffffffffffffffffffff53fff53ffffffc3ffff856005a00a0140560000018ffeabfffffd68ffffff5ff7ffefdffefdffffffddfffffffffffffffffffffffffffffe007eaaa7fd776805277e
  | 5, 5 => 0x24091400d0080240500010aa2a80000152e00001fe01ffeffbbfffbffffeffbffffaf89813a1a75f2f9a47ef9fdfb7ee7f3efbfcebaeaeebdea50097f81fa5ea7e1ebf9fd4f512ff03f5f90ec2bbb37fffffffffffffffff857fc
  | 5, 6 => 0xdf800e5514fbadf940f5fbfffffffffffffffffffffffffcff09faf3afffcff3ffcffff55fffffffd7fffffafffffffffffffffffffff0aff8be7fe4fd7fd7ebe7ffffe7ffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 7 => 0xffffffffffffffffffffffffffffffffffffffffe15ff3d4f512ff03517d4fc3fff1fffffffffffffffffffffff5500000000a9200000f500e158576807e0501581e0006000001b5551fe80000002be7fffffffffeb6fffffffffb
  | 5, 8 => 0xfffffffffffffffffffffffffaf9ffaf9ffffff99fffffffaafffffffebffffc03fe7ffffdbf5ff5fffffffff9ffffffffffffffffffffffffffffffffffffffffffffffc00334022240040025408007ff55fffffffd5575f8057c
  | 5, 9 => 0x5500001400e9255140f5f0fff801faaa9ff5ffa8001ff3ffaafffffffebfffffd7ffffe147febe7fd7ffe67afff00000495407d20000000ac9fffffb7fd7a8bffffffff8fff002d5053aebff503d7cffffffffffffffffffffffff
  | 5, 10 => 0x1fffffffffffffffffffffffffffe4faafa5ffffffffc3fff997fbbb7ff777955677effffffffffd6dfffff0aff1ffffffffffffffffffffffc00001b5551fe80000002be55755fffffab47ffff807f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 91 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 91 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 727 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 727 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 727 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 727 then wireAt i else 0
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
  | 6 => 13
  | 7 => 435
  | 8 => 305
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf9ef8ce0ebe6640ce824142ae750de15d755e02bc6f4f36db169cf968725aff17ba544233909b27a1d7b666a0abdc0df0a7760ca
  | 7, 0 => 0x1dd37b561daf3f791d63285b1c71e4881bd03fd319f69888199cc2f11935201218780cfb1815c0da17e67a601724e31416aed34e1666cf1b165ad6cc1467593813b0aa6913a9910b137c4e3812595b2412344f2212210860120d0f3e11bef23910cb24df10215d4f101631ce0fa26a3a0f682ec40f3ad1d20f00ef090ddfc2d80db22c3a0d3721ed0cebf57e0ce706bd0ce5b7c40cbe7aec0ca67d530b9cd77b0b20270b0b106e100a6e173a0a4627ff0a448bfe09c352630988679109380fd4080d9ecc077c0398074f518406eb5efe05f4b6be057cac9404f27c6e04bc783904a619a8048b09aa0469870f02df34f901701e9d0145ee0800fe0bba00ddacaa
  | 7, 1 => 0x39c157c739b5888339a231d3399419c3398eef703976a0a93926d0fb391d2efe391876fc389f2402375409f437126a6836e9b4de347febe2343e2e1c330fd5ca3202a67731e4291430f8a76830be633530ba657c2f2ce4cc2f24dae12e8bd2fe2e5e87332e51cea52dc2b55f2b6264c42b57d14a2b45ab802ae907422a9d14172a7f57d22a5c92ff29a144a828f77bf62879f2b5283e128928370b7227b71d74279ef9052795f4ba278a8ea8278a5c5027848d5326cf67d326bde4b62690bff926668a43260f2fa5254d36b0249f76b32409cb5223bd7fd623576d9f231f235d220049b5218e6eda2116864820e5525020cdd001200418631ec9a6f71e9c7e4d
  | 7, 2 => 0x63340903621c3cdc61f528b45f58cc9f5e7a70745e7a48b85d2738d75c5f392f5c19f3645b5bdba759a76ea15973576b585f81d557b36da4577cac4656d2ddef5679e50d5633a517553fd7bd5476faa353ba1c825392541d536a91e253580fea529265b74f3dc68f4e04f6154cc975b84c76b6584bd606374bb054c54b4f885c4a4638e349dd75b749d14abc4982a83a4981728e497468f24958754d48eba98648d1af47485aadf0483e998a47f4ffc146a7880d45553f8844ea75fb4424224d4238d4a842281bed41dca50e414c2a24406ff8b64062af313ed82e5f3e2400eb3e02b9c43dab0aa53da1925e3d49fa513d0d0d823caadeff3b7ba0d23a136117
  | 7, 3 => 0x89aeb17089a8159288f3d1a288bb8eed86a6bff6868e9052867a8758861c2e0f85c8c0fd85966c7e85325e86846045eb8400712082f8317e82c7909582af60f181f9df8781a401858114bdd581123de1809d161e800163fe7ed72b9e7e1a41d17ddf8e827d7f39fa7d3698b97cd8d37e7c23b9497b3c6fc47b2cdee6792b006d77fcaf747780c70b774daf857655c9c175fda0f173dba24373998dbf731551ac72d33a1172562a0c722f1a60721be5d9709007b36f11c6f56def1a866dc9ac696d9071996cd6c8606c543ca86b7f01cc6b606f4e6a5d6d8d698741c96889e0736748e19f67133864664e8db9660321b86522b22b647651c363e0daa363d7187c
  | 7, 4 => 0xafb0dd90af4ca8e9aec2a81dadcaebecad3c9579ac72f642ac65e7a8ac52b293ab87eb42aa66fef0aa10cf39a9873909a920185fa86b7947a7a52599a7776998a76d6ab2a637c91aa6076445a53e5d47a4d55030a30438a1a25a43c8a1bba7cca11191f4a0b572eaa090fe0ba04b1ff39fd08e859f3571869e7e74ea9d693aad9c6c5b109c542b6c9ad50d409a74c3bf9941015498a1d40c97acbdb195cf48e8940676a0937bc7e49334d6a19172b724913362cd9114064c90f27a009063591e9041c92b9004c8ca8f1371988ef38f198e51afca8e2cdb3d8da15e9c8d6196138d44168d8c5bedf68bba7e6e8b313f378b05909f8a6c67b38a11c34589ba2550
  | 7, 5 => 0xda208f12d9b7986dd64c5e49d63069a2d5c22955d4f9c91cd4b67c09d4a27a0dd39c51fed2f411f7d2d12ce0d271b2e9ced100d5ceaaa3afce4da72fcdf784aecdc71827cd0b20feccf611f9cb1b72d4cb034330caaacbaac7f433a2c7d6cdfec6ccbd27c61e73d1c57678aac5321e52c47709d4c45af3f8c412c2bac3f6374ac3487105c2938dd3c244f79fc1a882d3c1322c55bfd66a53bfa191c4bf9eb5febf96f89dbe28080dbdbe8c31bd343ab3bd0f724abd0e7074bc9c0c5fbbacd4a2b9344ae2b9042b79b8d96d0bb88be143b822591eb7a087e6b76678ceb5f12616b5386053b4c678f3b3a760c3b2de4f3db2754e97b21132e4b14e9730affadb47
  | 7, 6 => 0xffed5e5cffdf9f6aff8e117afd9c6aa0fd0dbf9cfcef2995fbec77adf9dc8960f926833ff8e60afef85763bff838a23cf685e5c2f55246cef4d3bca8f4b52652f4a87c20f4737d4cf425906ef0f52b22f0efa983f0af8180f00a7f76ecad6d1ce96612c8e668c321e56d3d5be3bbf1cfe2a5312be17f25fde13c0a65e123dac1e0f3cd27e0c3e70de08e32fbdfcc4edcdf7e4a35df6be908df358e02dedfcd84deb32517de635fcddc1e7956dc16dd87dbcdf797dba99926db8df0b5db89aee9db640746db126aabdac79d07
  | 8, 0 => 0x2a2e847a29c14690299e18fb298a64c928c93b4a281f543527dc96a02795f4ba254a64ef24ebbc022406283b227957f71f6c42e51f3737ef1f1de2f31cca14431c4f9d401c21cf931aea0a4d1a80a4a919d9378519cec221191da05116bebe4f15d5932115837862143b447a13d5d67113a0aeff137c4e3813753dcd12859ef0113370610fc3b1df0f3ad1d20f0eb80d0ebc67fb0dd52f760c773f860a944c7d0a7c280e09cffd8209b19a3509362f25090539cd08f35af207c4f17b074f5184069910f8068a0226060e48370542e9eb053879fc0455b23902aad2c5025d084f02364b0c022591170207384501dbcf0801203cb500e490f200e34df100ddf2a3
  | 8, 1 => 0x5c4f4d0e5c19f3645b642e405b03cc9f5a9e160e586cdc5d5843cc1456e8bb2356cab3625679e50d5628883b55ca6f1f548865cf547a381d53af9a6d53a138d5536d36bc5259d3f65146eedb4d654bd94b8bd0864979bcf248729a87475dbbe84518904744bce07c4319324342a96605429afbc4426ce2424223348341579f7d41082a16404f1c0b3f3c68383ef803273dd5d1c13caadeff3c72e43a3b26574a3a909cad3a3de66b39b58883386f3fd6378e462f375cae67362d840b360eea8235758c3a353ad8eb351a71ab34fa3e9534f24128330fd5ca32f7a62631e4c1ee31cd2cc22e4d59812dbc729b2d8692982d4e2c012c1b908a2b6edaf12a709c15
  | 8, 2 => 0x8fd5b8278f50254b8ebfc4d98e6174548d7050208d6196138cf5db518c564a1f8bfe1f158bbd1c568a80765f88d6de5484515c62805cdfa1800163fe7f4e6f717f3218677e1a41d17df89e587ddf8e827cd1c3137b9511f57b71e4607b06891278684b4e7583527674b531aa737eae2a722f1a6071d9b716712eded37124643070c409cc701cc08b6ffb47d66ff842d26fdeeb236dbc6b376d9071996c7230226ba28d866af34b896aa61561696c7d4d6905f1de68cac957687be4eb6820446d670c27f9658d4dec653f837663e0daa3632cf89862df2e22628e8b8f619d587e60e2837260b4fdac606bdc575ffebdc45f0070025e7a48b85d9313835cd9d496
  | 8, 3 => 0xcb56f0a8cacc134fca247a61c9a9074bc74fc98cc749d4ecc65c11b6c5b466f5c57106b6c401c7bcc3fbbc62c37a77fbc30c1d85c2f82f95c28895cfc2838668c25b793ec1c961a3c1a17268c1905420c0b1d38bc0847af0bf203be4be28080dbd343ab3bca76cc7bc493651bbec2fc5b893fc46b7687b7fb54ee1f2b4bc9425b3a73663b270e6dfb1c03c6db1835a13aec60e88ade1302bad2b887fac03c689ab80dad7aa913bfaaa8f5ebaa9873909a9167427a854886da7d86a90a7d6ccb2a7451c10a637c91aa58c2264a570bcdca31aba40a11191f49e2ebeaa9d74f3089980045f96d0746a9676bde99501a08592e93b1e9222e7709176e31190bdf752
  | 8, 4 => 0xfb692170faea3f8cfa551912f8213c27f7e6f7f4f6b1a46cf4ea3e47f4d53b27f412b20ef3f7ad9df2721ab8f1585dc2f110d2ecf0cb414af0787967ec49cb77ea52f08fe6c9add1e6b6c017e591dc4ae4f1973be2b31bb3e2a438f4e052c65fdfdc66f4df752a01dec9a6b6de2301cddbe4cf51db8df0b5dac79d07d9ce1a0cd98aad38d8a178c2d70629ebd33ae6d7d2ef6187d2e7ae7fd292fa8ed220727dd20732cdd12c9509cf2bfc21ce88a557cdfdc547cdf784aecd2c68a3ccf611f9cbc2a3a1
  | 9, 0 => 0xa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd4101010808000082c2020a101420810484041c2020610100000530401a820000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2112111211210
  | 7, 0 => 0x5baa0500a9587660404560054003300
  | 7, 1 => 0xba3aa340a3c36a03b0a00a885aca0ab
  | 7, 2 => 0xba06a00aa00490b9a040306a08a003a0
  | 7, 3 => 0xa3a30c0090050000a30b8080096ba8
  | 7, 4 => 0xa3400c99aaaa3990030a9aa336a0000
  | 7, 5 => 0xb300a00a08aaa5b00cc333a3a5a30aab
  | 7, 6 => 0xacbc63c6ca03ac63005a5a30085c3303
  | 7, 7 => 0x5a88033b503abb030aa00003095081
  | 7, 8 => 0x9963b0030aaaa0938a03a050aa336065
  | 7, 9 => 0x81b30a36c0800660a09aac3300aaca20
  | 7, 10 => 0xaaa539c030a0036030c000a5a3063800
  | 7, 11 => 0x9c3a50c6a0acb0303c0ccca9a3933800
  | 7, 12 => 0x8aaca0aaa550030a3a3a0033300000
  | 7, 13 => 0x69aa00aaa333c8a386c
  | 8, 0 => 0x3005a09aa033300058030ab0a03a3004
  | 8, 1 => 0xc5a0a030604a303093033aa0003ac00a
  | 8, 2 => 0x5a0003ca300a0300000300a000030a6
  | 8, 3 => 0x4aa0a0a03008a0a35a40630000aaaa
  | 8, 4 => 0x36000aaa083a008b00b00300036003
  | 8, 5 => 0x3aa030a0a0aa0303900090a0a03a0caa
  | 8, 6 => 0x33030c08caa0a900300a00030000003b
  | 8, 7 => 0xa0a33a00050aaa30a95aaa00033a03a0
  | 8, 8 => 0x333960630a3000000000a030a8330000
  | 8, 9 => 0xaa338a030030ac30
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 253 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 253 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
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
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1477 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 1472 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1477 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split z7_1152 (range_split z7_1168 z7_1184))) (range_split (range_split z7_1200 (range_split z7_1216 z7_1232)) (range_split z7_1248 (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split z7_1296 (range_split z7_1312 z7_1328)) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 (range_split z7_1408 z7_1424)) (range_split z7_1440 (range_split z7_1456 z7_1472)))))))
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
private theorem z8_784 : ∀ i, 784 ≤ i → i < 791 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 784 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 791 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))))) (range_split (range_split (range_split (range_split z8_400 (range_split z8_416 z8_432)) (range_split z8_448 (range_split z8_464 z8_480))) (range_split (range_split z8_496 (range_split z8_512 z8_528)) (range_split z8_544 (range_split z8_560 z8_576)))) (range_split (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672))) (range_split (range_split z8_688 (range_split z8_704 z8_720)) (range_split (range_split z8_736 z8_752) (range_split z8_768 z8_784))))))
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

def target (x : Fin 7 → Bool) : Bool := (340281084136521859446944326562871246848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_113627__k11_aux

theorem PEqualNP.Outside.V_meta_113627__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281084136521859446944326562871246848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281084136521859446944326562871246848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_113627__k11_aux.upper, PEqualNP.Outside.V_meta_113627__k11_aux.lower⟩
