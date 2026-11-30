import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105676__k11_aux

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

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffaaaa0000ffff000000000000ffffffffaaaa0000ffff000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_79 : Nat := 0xffff000000000000ffff
def goal_79 : Nat := 0xff80ff80ff80ff80c000c000c000c000ff80ff80ff80ff80c000c000c000c000
def roots_79 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffaaff00ffaaff00f0000000f0000000ffaaff00ffaaff00f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffaaff00ffff000000000000ffffffffffaaff00ffff000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffaaff80ffaaff80f000c000f000c000ffaaff80ffaaff80f000c000f000c000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffff80ff80c000c000c000c000ffffffffff80ff80c000c000c000c000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffaaaa8080ffff000000000000ffffffffaaaa8080ffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffaaff00ffff0000f0000000ffffffffffaaff00ffff0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffff00ff00ffffc000f000c000ffffffffff00ff00ffffc000f000c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffaaff80ffffc000f000c000ffffffffffaaff80ffffc000f000c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_113
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (17, 81), (32, 48), (32, 96), (33, 49), (33, 97), (64, 96), (65, 81), (65, 97), (80, 81), (80, 112)]
def r1sG : List Nat := [16, 17, 17, 32, 32, 33, 33, 64, 65, 65, 80, 80]
def r2sG : List Nat := [48, 49, 81, 48, 96, 49, 97, 96, 81, 97, 81, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36357994012720, 71610280259680]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x33225868
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000c000c0000000300000003000000030000000300008000800080008000800080008000b0003000300030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 114 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x78c07366f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafbd2f766fd4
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_113 roots_113 goal_113 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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

end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 5 := S_113.noCircuit

namespace S_79
def pairsG : List (Nat × Nat) := [(6, 14), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 77), (64, 72), (65, 73), (66, 74), (67, 71), (67, 75), (68, 76), (69, 71), (69, 77), (70, 71), (70, 78)]
def r1sG : List Nat := [6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70]
def r2sG : List Nat := [14, 15, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 77, 72, 73, 74, 71, 75, 76, 71, 77, 71, 78]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73714645798472, 12125821421582]
def xsM : List Nat := roots_79.map (· &&& dom_79)
def goalM : Nat := goal_79 &&& dom_79
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9b00a32b
  | 5, 0 => 0x8d990af8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0cccc000000000000ccccff00000000000000ff00c0c0000000000000c0c0aaaa000000000000aaaaffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 80 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f03e381e7003ff180001cdaccb7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8f53eb8be7adfff7a42a9ddaccb7ff55c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_79 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_79 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_79 == dom_79) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_79 goalM u ys) : RunD dom_79 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_79 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_79 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_79 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_79 roots_79 goal_79 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_79 goal_79 := by
    have h0 : isConstB dom_79 goal_79 = false := by decide +kernel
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

end S_79

theorem low_79 : Lower dom_79 roots_79 goal_79 6 := S_79.noCircuit

namespace S_93
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (17, 81), (20, 28), (21, 29), (21, 85), (24, 28), (24, 88), (25, 29), (25, 89), (64, 72), (65, 73), (65, 81), (68, 76), (69, 77), (69, 85), (80, 81), (80, 88), (84, 85), (84, 92)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 17, 20, 21, 21, 24, 24, 25, 25, 64, 65, 65, 68, 69, 69, 80, 80, 84, 84]
def r2sG : List Nat := [72, 73, 28, 76, 29, 77, 81, 28, 29, 85, 28, 88, 29, 89, 72, 73, 81, 76, 77, 85, 81, 88, 85, 92]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [75922494528584, 23146741712924, 75956716587089]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x333300000000000033330000cc00cc0000000000cc00cc030303030000000003030303088888888000000008888888b33333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003c3fce03bc0db372ffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fd4a6fdbfce17bc5db372ffea6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000300030003000300, 64, 72)] (by decide +kernel) (by decide +kernel) low_113

namespace S_95
def pairsG : List (Nat × Nat) := [(6, 14), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 28), (12, 76), (13, 15), (13, 29), (13, 77), (17, 81), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (24, 28), (24, 88), (25, 29), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (64, 72), (65, 73), (65, 81), (66, 74), (67, 71), (67, 75), (67, 83), (68, 76), (69, 71), (69, 77), (69, 85), (70, 71), (70, 78), (80, 81), (80, 88), (82, 83), (82, 90), (84, 85), (84, 92), (86, 87), (86, 94)]
def r1sG : List Nat := [6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 17, 19, 20, 21, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 64, 65, 65, 66, 67, 67, 67, 68, 69, 69, 69, 70, 70, 80, 80, 82, 82, 84, 84, 86, 86]
def r2sG : List Nat := [14, 15, 71, 72, 73, 14, 74, 15, 75, 14, 28, 76, 15, 29, 77, 81, 83, 28, 29, 85, 30, 31, 87, 28, 88, 29, 89, 30, 90, 31, 91, 72, 73, 81, 74, 71, 75, 83, 76, 71, 77, 85, 71, 78, 81, 88, 83, 90, 85, 92, 87, 94]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [14393597708302, 14410744025372, 28957056389448, 73766283266129]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x82533c
  | 6, 0 => 0xf614cee4981c673a83d52acc755dd7702045feb608bdcc87
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0fffffffff0000000000000000aaaaaaaa0000000000000000ffff000000000000ffff0000ff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccffaaffaa0000000000000000
  | 0, 1 => 0xffaaffaa00000000ffaaffaa5555555500000000555555550000000000000000ffffffff00ff00ff0000000000ff00ffaaaaaaaa00000000aaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4c321664321b66a432186421896643187664321656
  | 7, 0, 0 => 0x4321866
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fff8181f8fffff80000000003bb00000000ff0007fff8000000007f807ff8f0fc0007e7e07ccc3c787101e7003bb00000000
  | 0, 1 => 0x3bb7fedfffeffc4499920e69000007ffffffffffff807f8007003bb666df196
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf037d5018158fffffd549c95c557bb4449c114ff2227fffa400aa955ffb67ffbf0fc82afe7ea7cccbc787113e7fffffd549c95c
  | 0, 1 => 0xfffffffffffffaa84499920e69000002ab636a3556aa00498004557bb666df196
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe90c564eecf016cdc0183aab6d73b308babdc23
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 1 => checkCutEntry dom_79 roots_79 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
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
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff000000000000ffff00000000, 64, 96)] (by decide +kernel) (by decide +kernel) low_79

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc00cc00cc00cc00cc, 69, 71), (0xf000f000f000f000f000f000f000f0, 67, 71)] (by decide +kernel) (by decide +kernel) low_113

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 28), (12, 76), (13, 29), (13, 77), (16, 48), (17, 49), (17, 81), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (32, 48), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (80, 81), (80, 88), (80, 112), (84, 85), (84, 92), (84, 116)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 20, 21, 21, 21, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 64, 64, 65, 65, 65, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84]
def r2sG : List Nat := [72, 73, 28, 76, 29, 77, 48, 49, 81, 28, 52, 29, 53, 85, 28, 56, 88, 29, 57, 89, 48, 96, 49, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 72, 96, 73, 81, 97, 76, 100, 77, 85, 101, 81, 88, 112, 85, 92, 116]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [40773287501872, 76059933482056, 76060000006240, 23284180666396, 75974034136136, 92549119299888, 45188514145328, 75957256335441]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xf476c5d5d61221bdab927ca75ee3a7ef5c549113328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888888888888a2222222222222220000000000000000cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc030303030303030303030303030303030444444444444444444444444444444473333333333333330000000000000000
  | 0, 1 => 0x8888000088880000888800008888000000033330000333300003333000033330000000000000000cccccccccccccccf3333333333333333030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5432b065327a069543276543870654320665432106
  | 7, 0, 0 => 0x5432706
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x39ccccce39b2039c0000000000000ffff00000fc000000fffc00000ff00fc03fe3e0f0f003e3cfc6333331c64dffff000000000
  | 0, 1 => 0xe398003ffffff0003f0000ffffffffffffff0f003e3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x279ccccce39b2279c8888821229252ffff494c0fd085555fffd448a5ff00fca3fe3e0f0f027e3cd86333331c64dffffaaaa9212b
  | 0, 1 => 0x25084444e399002f7aaaa0002b000055556ded4fffffafab7f3f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 5 => 1
  | 6 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x9cb977d3
  | 6, 0 => 0xe15f7ebed2953b03cfc91526ce189fc0c3e03a508b63455073bf584e7330ab0927f2bb8820e0c8c4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x66468
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 14), (8, 72), (10, 14), (10, 74), (12, 14), (12, 28), (12, 76), (16, 48), (18, 50), (20, 28), (20, 52), (22, 30), (22, 54), (24, 28), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (64, 96), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (80, 88), (80, 112), (82, 90), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118)]
def r1sG : List Nat := [6, 8, 10, 10, 12, 12, 12, 16, 18, 20, 20, 22, 22, 24, 24, 24, 26, 26, 26, 32, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 66, 66, 68, 68, 70, 70, 80, 80, 82, 82, 84, 84, 86, 86]
def r2sG : List Nat := [14, 72, 14, 74, 14, 28, 76, 48, 50, 28, 52, 30, 54, 28, 56, 88, 30, 58, 90, 48, 96, 50, 98, 52, 100, 46, 54, 102, 56, 104, 46, 58, 106, 46, 60, 108, 72, 96, 74, 98, 76, 100, 78, 102, 88, 112, 90, 114, 92, 116, 94, 118]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [42151249981536, 48748517273628]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffff80000ff0000007ff800000ff007e07ef0f0e0f801e71cccc1ce67190dffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xaaaaffffa5580ff00494afffa05555ff207ea7ff0f0e4f813e75cccc3ce67191dffff92954804a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
def pairsG : List (Nat × Nat) := [(6, 14), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 28), (12, 76), (13, 15), (13, 29), (13, 77), (16, 48), (17, 49), (17, 81), (18, 50), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (23, 31), (23, 55), (23, 87), (24, 28), (24, 56), (24, 88), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 72), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 76), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (70, 71), (70, 78), (70, 102), (80, 81), (80, 88), (80, 112), (82, 83), (82, 90), (82, 114), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118)]
def r1sG : List Nat := [6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 67, 68, 68, 69, 69, 69, 69, 70, 70, 70, 80, 80, 80, 82, 82, 82, 84, 84, 84, 86, 86, 86]
def r2sG : List Nat := [14, 15, 71, 72, 73, 14, 74, 15, 75, 14, 28, 76, 15, 29, 77, 48, 49, 81, 50, 51, 83, 28, 52, 29, 53, 85, 30, 54, 31, 55, 87, 28, 56, 88, 29, 57, 89, 30, 58, 90, 31, 59, 91, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 46, 54, 102, 47, 55, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 72, 96, 73, 81, 97, 74, 98, 71, 75, 83, 99, 76, 100, 71, 77, 85, 101, 71, 78, 102, 81, 88, 112, 83, 90, 114, 85, 92, 116, 87, 94, 118]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [42980867137584, 49577969798158, 48490903187740, 76034561951815, 28957060042568, 94743141298272, 73766521605703, 73783903793233, 92549085877040, 94752435816462, 47447632463886, 49577462738972, 94725894910048, 42980900692016, 46292287967536, 49595116114204, 94674621456456, 49594642608156, 76059966377544, 73852353197152, 74037301489745, 43048846241840, 94674355293768]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 167
  | 7 => 948
  | 8 => 653
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x9664bcee454e5730
  | 6, 0 => 0x511aa85550f3a6b6504f97584f869ce04c30a11e49b5ba81481a4f0247b2910f43f9a17f437093fe4256378b3f77e2873e62e63939bcc43238e73bd3382d9d293828e4cc3701c371362ec87035b88cbc341445e633911ca5314e323231299c063107556e30d6b87e2e1eaa4f2e108af82de81a302daaf8e42d57218b2c2646882c0753bf2bc5d5e62b93358e29fce26426ba45e626a2059225ed591723b58d4f21c05f40213764f720692d561f1ad9c11dc8ca321d4a3d99186b6d161453e0d412faedfc111453b711109ff4101c60430fab67ab0f87263c0f5f37010cde007d0c6860860b57f8c809d5873b05f6bbac04fdce1104fd96ed0186c20a00049073
  | 6, 1 => 0xc0e173cec0062f81be78d736bdb895c7bda4f045b96108cfb4c9ec92b42428d7aca55dadab969846a9cdab92a8cd4008a6f1974aa62aa0f6a5c07517a3edcb03a0781cbd9fed336f9f33f77d9cc5ccb399afcbbc9946918894aa9f52927aa515917cbaae914badec910f91e990ec19bd8cf978fa8b72df238a4e619c896e5c638968b4e78867817c8840435387b7365c8541628c851a7300824fa7bb81c7f25c8082a3867c7b654d7afe77c57831272677c4adf275f94b5b75435970730829886e5a1c336ddacbff6abd086c68484bb7676bbbac673af39166900e95613302665fbcea9a5bfe397b5a6bf88c59a288f055e04f495456d59152f63e955234f8ed
  | 6, 2 => 0xfed3f6a6fdb92ec3f9c18b22f4f01ba0f1c862f0f19cfc3dee997e15ed3f37c2ebfb69c1eb5b3a09ea66c375e704dad0e59e32bee4e4d1ffe4e29818e3320c1fe10368b7dffc6899df2a8086dafb0c80da140eb8d5ea677fd42177a5d3b1cc2dd31093b0d2b0c906d2566eebd20f20fbd12d4ba0cdc20302ccd2432acba93f99ca8f87acca4dc763c99e3179c7f1acecc7a8893dc55abec1c14b14a2
  | 7, 0 => 0x132f3bae131ee00712ff122812d1ff7e12aa55281247350611ef46d711a83f7a11949130115b71501145afce10d0e741107ee145102d9294101329a20ff995ac0f92de010f7a366a0edc26a30eda3acc0e262e370e150fb00dbf61cd0d05d0f30c3670f10c22cb6f0befe3130bc14fd20ba052fb0af09fa90ad0f4b90ac3c2f00a9cbbfd0a8682730a6e173a0a4627ff0a35e04f09e815d90969881f08ff05a508c5f60d0891d3ec0857419008439c0e08188a6807df2d3d079c6dbe0733596006e6a5af06c3818c067b72fa0679547205e56fe50580333b05097b74048b09aa0430e60a02b5072002553d4c0247ab3101db1826018e46f801716bb20099c770
  | 7, 1 => 0x2378220f236c03ce230c2f3f22b8d011229214d4224850102224a68421fc0c0b21e8668921e34000218e6eda2160763320d44a15208cfc2520173dd72014f6c61fe02fab1fc888ca1fc4db351f3f09f71e99ebb21e4bb9171e142fe71daf3f791caf01861cadccc41ca7503e1c5bf2c51c1b4f211bb5f8361b06643c1afada881abab825193f3be619352012191c3bc9190d62d619089647188e4ccf188abbc4187b7614187aa23a181c0ca317f479d317bbf6e51735268417261e40171c5af616fee69616658c1a166030cc1626646715c96317158ea45c157a2934152e33751475d86e143cdd42142c76a413db80c413d8484413c77ffc13870ab213525e14
  | 7, 2 => 0x304603d9300cc5472fabdae62fa77c282f8cbdb42f6a0f682f3605002f01caf22ee83a8a2ea2529b2e7439b22e5488252e2d98992e1cd4c82e17c79a2e10974f2df9b0962de1a7bd2dba14ed2d72c6fd2d46e0c92d4018832d36a8552ce16d0d2cc663a72c76e7bc2c4f87552bebff812bd1ffa62b6264c42adb17f52a974a332a23f4e02a1141062a0f7f3f29c92c4f295b615629059b4d28e734462899f5ac289969d02891e9e22877ab4128727a44283e12892831dca6282aaa3b27c9f28b278b7ca5274327e3271b94882686edaf267a268c265d765725fe02b425f32dae254d36b0253a3e042525f79c251ff9a02501d77b24100aab23daaaca23d79136
  | 7, 3 => 0x42eee0c342e4dc3642d04324428bfec141b9b3a1415f7a8a40ef33fa407773e1406732c93ff1df053fd212853f9cedd33f8ec7693f4904683ec585cf3e5784fc3df1af803dcb5fbb3d2edc593ced208a3cab25403c4a7a0a3bdb2d253b8dcaae3b56b80b3b0d46bc3a8e26883a7944eb3a67699539c4b5a939ac2e7f39319ee8390ddb2c38dddf4338c026b3375409f436ff408436eb9b0236ae2358369a158a367d70b23652973f35d7723735d2ac593577b4ba356e6ab7356a1b793511e8b534d99d89347febe2347ab70e3413512933f944ca331534613313e5fc32ef4f81328181fc325076db32385ea931df1fd5318250eb30ea050630c187483096061d
  | 7, 4 => 0x54c5c3a15452cfc05442c4755400ab9953f79ead53b74a9a5374d84452f5349d52b2bba452a49ade529eb81250da979f5053c1a2503ee0055025c54b4fc893494f475a144f3dc68f4ec64ed34deb255e4db3d8414d7ce0cc4cdeec904cc6422d4c940c4e4c573e6d4c430bcc4bf834c04bb611254b55cbb84b4b224f4b4903c74b38e61c4ae021dc4add0e754ad4bf8d4ac5b9a74a77870c4a256f294a011a04498c6bec4982a83a495953bc49489e2a48eba98648d1af4748a6f85548471d16475f0fc347596af5472c79c246dbfe3246c10f3d46bee00b46690a4245cce87f459b64e0446036eb442b17de43d6326943a9c225436df6ca434e2aa4432c711e
  | 7, 5 => 0x65392d3d6507beae64e4a61b64bc79c5642cf16c6403b6576351347a632f3cb5632d3374630a18df62fa3f2962d1bbfe6181971b6176ff9361685c10615a61ae6133026661109d0b60fcf78960ad96c65ff631175fd6473d5fc198275fb2d2c55f57bf115f543a115f4173ee5ef28c9d5ecd45525e0501665dde03f45ddd122b5da43b845d85eb5f5d4a518f5d1f060f5cea680c5cc422255c8581a55c4ac3c15c1a795b5bf685265b5bdba75ae63bb05a705b715a3f1ea55a25d2055a170aed59fde2ca59e74cbe59936b9e593190ac58fc3f3e58712b435821f3d657973c49578f333a577cac4657070c4f56bd3f88563d0efb556ef3b35525312454e2d8f7
  | 7, 6 => 0x77befed67753c4ef770b5dba7708dc6a768628ac76689af4762ce7f975ae762f7567283f754e146e73ff150c73cf131873a2ad457318b350730835df72b157127294d83772378e61722e46e5712878ae710a37f770bbaed670abd6ca708c04e0703e3a6a703d20ac6fc629b76fbf24636fb786d66edcaf6d6e93a4626e36c65d6e290c286de78ef06cf638bd6ccea5ed6c5f0b096b40a50a6b3c4b4b6b12ba756b0090816aeacc3e6ac2dd036a31dc9469fc764669fa57be69f72db06938c57868f9e9a568c9207468afb5526841a67f67cc06886788e50e67828600675e6a2866e9484066cbbb6066b815de6683e52d66028f3c65f7add965a3f96a6542147e
  | 7, 7 => 0x880cee8687ef607b875bae1686f6db9086a6bff686a47f5d8624ab3a8612a8a985af0b43857d0f57852758b684eed7ce8496e31e84948c638470c927845e76be842d8d9383bdb7d78395fa12838f5540834e727a8327345182eac36982c79095828287ca82649a2081e30ec38150ff198141899c81039ef480fa3ff27f6a15a97f570ff07f4282d97f1933517ea358697e69d7817e0913087e014e3d7d746d6d7d6c15fc7d2405427cff4c067caee35a7c8e66227c4788747c23b9497c0960437c09507f7bf4613e7bd4fcb57b6994847b3cfa317b2246947af6e92c7aa2ea437a52780479f31e1879decae47945febf78bfda4378af36c17897571877f5cd54
  | 7, 8 => 0x9810e8aa979656a297826af9977856cc97258909971b8fdd96cdc56796b54cb9965daa8995e60261957a44989564ff67955d90bf9555e7ed950e8f5a938c8ace93745b2a92cbdb9a9258c1369254013c92451e0391c74ca491b217d3919a97cf916f59219162ab09914badec9112bb2190e847ba903084ac8fd9e90b8f9a66c78f9568fc8f77ebe88f6852a28f5a87fa8f5371058f4736618ed7b53c8ebddac68e756af48da56d178da15e9c8d9a8b918d7b4f1b8cdd274a8cd964bb8bee0bd78bb22fc58bafc4db8ba4d5568b93965a8ab0e49f8a36db3189825051897430fa8956a05b89250e10890e9ee688cdd0f988bac78d88a5e1be883da61f8822531b
  | 7, 9 => 0xac9d4b7eac82173dac574cb8ac52b293ac523555ac2d1129aac12804aa04b88ca9ff5d3ea9f54c86a978411ba964a337a8c8c70fa7beda6da7b41aaea75735b5a75597eda6a46309a69dcc48a6988a60a62aa0f6a5ecd2b1a56f79faa5196083a5037e37a4cde5cda4b936b7a3e62296a3db9fefa3b43106a37f2e3ea2d4b0bba231eccca1d88848a1b458e3a17419bfa12ecd69a03c146b9f7181e09f3403d49f1e984e9ef5815a9eefbd1d9ed43a009e7c33f89e5a14da9e0341399dab915d9d1992669ce38a169c9822559c6c5b109c542b6c9c33970f9b92527f9b890ca29b0cbe509b0709fd9afabf3e999572f6994f0535993a6305984822e4983a80e4
  | 7, 10 => 0xbafc974ebae25455bace1b3bba7e2584b9be1247b9279b05b89a4bd5b863d9fab819a5a7b7d46b43b7abe818b77241e9b764878cb73dbb3eb739b4d9b72f2cf1b6f26fbbb6c626e1b6a0808bb633bef0b620173eb5f12616b5e996d6b57b861fb55bb435b54488cab5371cfab50de9bfb50cda0bb5062ef2b4dfba77b4b41887b46c44ecb3bfe351b369570fb35b6a3bb30675b2b2e6f780b2e488ceb2df2d80b2b73e45b2ab907ab2966412b20a6775b1ea7882b195638cb16f8f89b12eba5eb0c05a58b03607c1b00631f0afc40f18afc067caafba7b93afb0dd90af9cc6fcaf7c2f46aef18a41ae59e497adc0bf04adadf519ad5af0a3ad4b575dad166f31
  | 7, 11 => 0xcb214f4fcad384d9ca8a5dd7ca8794b4ca3a5173c9f7080bc9505111c945605bc8b0bf57c8753608c8595042c819e380c80e3263c7e261f9c7cd16c0c68757acc639282cc620ae6ec5eadf37c5d78b1bc5c38ed1c57678aac56630fac5186684c4852277c465a25dc45af3f8c4449004c403ad38c3abf1b9c32c8b33c3246cf4c2e1893ec2cf61aec23c49c4c1f3b497c1cbe2fcc18604b2c17e92afc0eda9cac07bc497c0659019bfee87bcbfb67be1bf9a88d3bf40bc43bf3fd4d6bdfd3ea6bda6d551bd67066dbd3de92cbcb4949dbc9c0c5fbc96a868bc90d3d1bc5c52a1bc4b637fbc464da1bc389642bc315068bbd88bbfbbc3745abba4b099bb1f6992
  | 7, 12 => 0xda89dfb6da665ff4da4d867dda208f12da140eb8d9ec8cf9d9c529f5d9b38a9fd9adeb45d9a24d22d9541a87d9521e35d7b888aed7b762f6d7ac0990d78c4370d7835ce7d74b9fccd723b091d66a4724d62b2b33d615db83d5b7f70fd528abd2d4a27a0dd46da0e1d42cda16d41d58d6d40d082cd400d373d3c5372bd3bf3db6d3984e2ad3977de8d3462c4fd2566eebd1d4c5dad1a91410d168923cd151425bd0f9b3c2d0f91e54d0e504acd0dbb2a3d0af28cfd0a2f2ecd045cd86cfe00e55cfb91ec9cf007eb0ceb75b5dceac732ece6bcf8acd9d804eccf20270ccd2432acccb1e18cc9c318dcc8bc1fbcc88d239cc864a19cc669e25cbaf31f0cb37e1d1
  | 7, 13 => 0xee199bd5edde4b17edb1d2a7ec4ed445ec2c76f0ec1a55b1ebc656c8eba35667eb9028f0e9d2a346e984d8d0e95de944e956365ee8a85c02e8773174e7911db5e6e25abfe6422b07e5d3c32de5c79adee5abbc3ae580e850e519a276e4d20265e4205b86e403b329e3e75bade3cb277ee3a3e955e3a2571ce35afae6e354e3a5e329c42fe2e68686e293de15e25d25b7e24be533e18f4f1fe18ef674e13c0a65e123dac1e0f8803fe0b26669e0a5088ee07e1902e05786c3e02fe6a6dfd6b952df565032de50faa1de435df9dde8cb00dd749ccbdd2b985edd1950dedd17d239dc3351e5dc185a64dbe7d667dbe64988db8dc863db80ec10db2d59dedb1f9f47
  | 7, 14 => 0xffed5e5cffdf9f6affd52eb8ff797c13ff68985bff0e5f39fe880d49fe611dbdfe0093cffd9ba2b8fd998430fd3b8b21fc6db308fc09642efb9fd784fb763187fb0e9d19fa979d7ffa06cc4ff9c94e43f8d3c12bf8b68fc1f82972b5f7c9170cf7b43823f7aedcd5f78595cbf6ccd831f6be1b59f68d021cf6606554f65f197bf64e45d9f60933aef5c285e8f5c26990f52ec368f51b9b1bf4a87c20f4694b06f44badfaf40e2feef3e928d1f383f695f30616abf264f621f0af8180ef2bee39ef23c38bee70aa8cee67cfafee5c41c7
  | 8, 0 => 0x18d249fc17f479d317beeb9215ecdf7b14e4c63814d8760713e03d4013c77ffc13b9b2991398ef5013525e1413172ba71297dbf8127e0843120d0f3e12034bf411aa665d1134d98b10cf47f7100673930fd78a7a0fc3b1df0f6354fd0f3ad1d20f0eb80d0ebf39420ea43b7c0dac57240d7d6c860d3268a60d0d0f390cd062b30c773f860c51f0e90b006cfe0abeb7b10a7b81a90a79ceff0a6e173a0a4627ff0a2c15650a1fa6d6093852f108f35af207c4f17b074f5184072f7f9a06f8520306e1b524069910f804da411704c06354048b09aa0335e21d030b9f2e030285c302c61e3b02b2e7c0029f3d03018e46f800ddf2a300cfb35b009aa86a00672439
  | 8, 1 => 0x2e8161812e33970b2de250752dba14ed2d9c2f0a2d3767d92d137bb42c3f58a52b7606152b61d0852adb030f2a92cbe42a4383fa2a03bd0c292cd5a028f77bf628e43b1e28e371b928d33cda283e1289278bc2742770017727335ae826e82b0126516308263c19f42629e4ba25eb3ab625cf8ed2258b0893254a64ef25050bbd24b7414724582c8423d8dc0a22cbe4a522643afd224ab55921fceae3217a73ff20d53b2f20d44a151f714bb31f598dcd1ec5cdd51e9031351d6cc1251cf51ab41cca14431cb620801ca7503e1c92f1f71c4397801bfa5e071bcad3701b7a5e6c1b2c93f61afe2ed51ab270b81a8a871e1a69146e19adf71319056fde18f69717
  | 8, 2 => 0x485d335648262bfc47aa86504763d5124729fcca466ebc01460f732745c4a49d454ab35b44a1f9124464ac9d44542e9c4210a9cf416b83fa4129e34b411db98440bb7374404f1c0b3fb6052e3fa2db913ea9d6383e8e344a3e70b6583c47a3c83bef7fd43b6203c23b20111c3ac240543ab9038338bf936638b59803386f3fd6379bce5137839df33758d8c136703f89360eea82360b263135d77e8e35ca05f6357b37053577b4ba351f28e734fd8f9434a6bbf3348ca9593415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca330faf9232f7a6263271372f326090e2321af59831aa84b7316461b03158e5f72efb36e42eeb9d9e2ee480802ecb0af8
  | 8, 3 => 0x61cbcfb861c4ca096176ff9360de9ed75fe8db155fdbcaf95faa0f485f0070025ed814615ec4e5225e76f40d5e46c38d5e2929975e10b92b5d2960755d220a4f5cf92bd15c4f4d0e5c19f3645c09abb45bbbe13e5b104e755abc8ed05a659f515a3189ca59e3bf5459ad0f6d58afec95582b812f56bc14ea555817c9548865cf547a381d5464510053ad0ab152ffcd5b52f4ce4052c743405287781552307e335193eedc5148bef550f2b44d4fd860234fb656414f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984ddd2f934d8b8bdc4d2c78994c976bcf4c197ce34beff0934bda97b44bb054c54b9d19a84b8bd0864a225d60498803884982a83a48812873
  | 8, 4 => 0x79eac4a4796de2c778ef5fed781bbe88781b5a2d77a9b5ef77180559770394487656ba3b7652482575ae762f75a338447433b9e77432ac4a74202eff73f2d57473f1f2d173d6544573c806ee739aba4d7349f8067289c442728000f8726fb1a870c409cc709007b370253891701382ee6fe72bac6f3bee466efb5b9c6e2fbe2a6def1a866ddf9bf86ddf391b6db13d6a6ccea5ed6c3fb0cc6c2af9786bdfc9916af684036aad1ab56aa6156169f4777369a020e9698745fb68f9e9a56820446d67c38335679d2e7c67887f66670c27f966d67f9366a00faf6684927765c297b665a3f96a655ad6176342d33f632f3cb5632cf89862df2e226256236e6252acaa
  | 8, 5 => 0x8d6196138d3fc2168d1ef3018c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b0f80e88af104c38abc432d8ab1aaa88a59084f8a31c0758a2c30a9891d8b73890870db88d988be887fc317887d9a7e878f7c00873abcfc869920c38679d8ee863e8dca862c0e7884833e2e84554d618379858d8324efd282912c538269d182815e91d7814eb24380bf2f2980761e008059a2528028538a800163fe7f3218677f1aac2e7ee8f9c37e64327c7e439ce07e29b6107e29734e7e22d36f7dbe67387cd1c3137caee35a7c6b15987be224367be06ce07bc5fc4b7b6994847b4f81ea7b0689127b0410d47adff66a7a915ed17a72d5957a4a86af79fe75a079fcbc3979eed83c
  | 8, 6 => 0xa7325707a6c36e48a6b6a45ca69ea38aa641cd3da4c972f6a3a5a005a2dc573ea2bcd0bba2856c09a22ad984a1227608a11191f4a01ea3699fdffdca9f7083209e5286c59e3da5289dbed3489d5b548d9d4346a79d1eedb49d1ccf2c9cf57c319cc887c49cc2dcc39c8471599c702a6a9b35b8879b2729919a24df759a1ae87b99f35381999d40fd9980045f98a02c339856c76d980b978697a08bf0973ed5bb973ed327971b78fa9676bde99570bdbb9501a08594a40e8993ef512a9247594f92271bc392251e7691d4f78c916cbbed913ca0a8913b183990f3b9b090bb5efa906cc8fd904481bd9016997d8f7e85b78f76f72b8f2bc7448e158a828d8d8c8c
  | 8, 7 => 0xc401c7bcc3fbbc62c35c2706c31a71ffc28f7a3bc2054b3fc1c961a3c1a17268c15b53dbc1162fb5c05ae385c01f313fbe3cff8dbda79e73bceb6dddbccc0212bc96a868bc61b383bc358b80bbe65413ba7e2584ba5dd02cba193071b917cd8fb8e99161b8a6039ab89f86c5b893fc46b88be143b7f3667ab777c4cfb7304f88b6e81122b6b87180b64c94f2b63c66bbb521d7e2b4bc9425b34acaf8b2eae545b2de2e72b1b9b89cb12b8a76afe6373aafb0dd90afb0ccd5af1e1cf4ae5f719fae0840e0ad3efc7bac857047ac0707d9ac03c689abd1ae2fabb93d63aba938e9aaab0016aa2928b5a8f285a3a8836763a854886da850758ba8249728a7d6ccb2
  | 8, 8 => 0xdf7e4a35df752a01df333469deea97d0ded08536dd836026dd2676c2dcdb46dbdb9cc1d4db1f1e4fdaaf06cdda79ad23da3e4308da117184d9d7a6ccd92f797bd909a4cbd8bf007fd76b586dd7575791d744e4e4d702bf77d6d9413cd6cc961cd6324223d6069045d54d50f2d548069cd513ef94d4faffb6d4029aa7d3261dd9d303e22ad2ef6187d2ef3c3dd292fa8ecfd519a2cf7e006acf2a06eacdf784aecd8669b3cd75390ecd3d5fe9ccf611f9cbeb459bcbc2a3a1cb9ed109cb510693cb4a5d35cb29cfb9cb22ca65cacc134fcaada87dcaa8a944ca0f6bfbc992ca3bc954b4f9c93813c2c5abd254c57678aac50d2899c4c3a943c4852277c45d8fa7
  | 8, 9 => 0xfa46cffdfa3b72c5f9eda84ff886cad6f7e6fda7f7705476f6b1a46cf5fca222f5d284e5f52ca743f4d26aa8f4a87c20f43ab31cf3c280c9f2d80fa1f2d2750bf29f9c74f284aa95f2721ab8f16dda4df1551f9cf0fd7c3cf0fa02bdf0c94cbff0c136c1efd70c9eef602a22ef463ff4ee5c5056ee4e9137ee43f5cfed235708ece089b5ecd2ff23ec02065ceb6e52dfe9ece1f0e9c11186e956365ee955a311e905cf20e815afe5e7b46f4be7a23e5ee79942e3e715d5c7e6f73c5ce6e25abfe6666fb2e646e807e548998ee5439b84e4ee52bee3db6be9e2e68686e2b31bb3e145aa89e0ad28e6e052c65fdffc3c88dff6d8e6dfdbee33dfae7212df995cf2
  | 8, 10 => 0xfea82cddfe1aa226fe02d276fd6c77f0fcfd74c7fc566e63fc53be82fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb443382
  | 9, 0 => 0xf4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c45d8fa7be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faa31aba40a11191f49222e770904481bd867a875885e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc4328eb013dd5d1c13d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ffff0000ffff0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffffaaffaa0000000000000000ffffffff00000000ffffffff00000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0ff00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffff0f00000f0f00000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000ffff0000ffff0000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaabbbbaaaabbbbaaaabbbbaaaabbbbfffffffffaaafaaafffffffffaaafaaafffffffff000f000fffffffff000f000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000
  | 0, 2 => 0xffff0000ffff0000ffff0000ffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff00ff00ff00ff00f000f000f000f000aaaaaaaaaaaaaaaaaaaa8888aaaa8888aaaaaaaaaaaa8888aaaaaaaaaaaa8888555555555555555555555555555555550f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3f
  | 0, 3 => 0xffaaaaaaffaaaaaaff000000ff000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0faaafaaafaaafaaaf000f000f000f000ffaacc88ffaacc88cc88cc88cc88cc88aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffffffffffffffff
  | 0, 4 => 0xffffffffaaaaaaaaffffffff00000000ffffffffff00ff000000000000000000ffaacc88ffaacc88ffaacc88ffaacc8800ff00ff00ff00ff00ff00ff00ff00ffffaaff88ffaaff88ffaaff88ffaaff88ff00cc00ff00cc00ff00cc00ff00cc00f0f00000f0f00000f0f00000f0f00000ffffff00ffffff00ffffff00ffffff00
  | 0, 5 => 0xffffcc88ffffcc88ffffcc88ffffcc88ffaa0000ffaa0000ffaa0000ffaa0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0aaaa8888aaaa8888aaaa8888aaaa8888ffffffff00000000ffff000000000000ffaaffaaffaaffaa0000000000000000aaaa8888aaaa88880000000000000000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 6 => 0xaa55aa55aa55aa55aa55aa55aa55aa5500000000ffffffff00000000ffffffffffaacc88ffaacc88ff00cc00ff00cc0055555555555555550000000000000000ffff0000ffff0000ffff0000f0f00000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c055554444555544445555444455554444
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5555555555555555ffffffffffffffffffff0000ffff00000000ffff0000ffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffff00ff00ffffffffff00ff00f0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c08888888888888888ccccccccccccccccffaac080ffaac080ffaac080ffaac080
  | 0, 8 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa880000000000550055fffffffffffffffffafac8c8fafac8c8fafac8c8fafac8c8a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffff0000ffaa0000ffff0000ffaa0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffffffffffaaffaaff00ff00ff00ff00ff00ff00ff00ff000000000000000000
  | 0, 9 => 0xaaaa8888aaaa8888ffffccccffffcccc55557777555577775555777755557777aaaaaaaaaaaaaaaa8888888888888888cc88cc88cc88cc88cc88cc88cc88cc88aaaaaaaaaaaaaaaaa0a08080a0a08080ffffffffaaaaaaaa0000000000000000ffaaffa0ffaaffa0ffaaffa0ffaaffa0f000f000f000f000f000f000f000f000
  | 0, 10 => 0xffffccccffaacc88ffffccccffaacc88ffffffffaaaa8888ffffffffaaaa8888aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaa8080aaaa8080aaaa8080aaaa8080ff00ff00ff00ff00ff00cc00ff00cc00eeaacc88eeaacc88eeaacc88eeaacc8800000000555555550000000055555555ffffffffffffffffffff0000ffff0000
  | 0, 11 => 0x553377005533770055337700553377aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8aaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffaaffaaffaaffaaff00ff00ff00ff00f0f00f0ff0f00f0ff0f00f0ff0f00f0faaaaaaaaaaaaaaaa5555555555555555ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 0, 12 => 0xffffffff00000000ffffcccc00000000ff55ff55ff55ff55ff55ff55ff55ff55ff00ff00ff00ff0000ff00ff00ff00ffffffc0c0ffffc0c0f0f0c0c0f0f0c0c0ffffff00ffffff00ffff0000ffff0000ffffccccaaaa8888ffffccccaaaa8888faaac888faaac888faaac888faaac888ffffffffff00ff00ffffffff00000000
  | 0, 13 => 0xfff0fff000000000fff0fffffff0000ffff0000f0f00000f0f00000ffffffff55555555ffffffff55555555ffaaf0a0ffaaf0a0f0a0f0a0f0a0f0a0aaaaaaaaaaaaaaaaaaaaaaaa00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00550055005500550055005500550055ffffffffffaaffaaffffffffffaaffaa
  | 0, 14 => 0xaaaa5555aaaa5555aaaa5555aaaa555500003f3f00003f3f00003f3f00003f3fffffccccffffccccffffccccffffccccf0a0c080f0a0c080f0a0c080f0a0c080ff0000ffff0000ffff0000ffff0000fff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e033333333333333333333333333333333cccccccccc88cc88cccccccccc88cc88
  | 0, 15 => 0x3333000033330000333300003333ffffccccffffccccccccccccccccccccffffffff00000000ffffffff0000ffff00aa00aa00aa00aa00aa00aa00aa00aaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffccffffffccffffccccffffccccffaaffaaffaaffaaffaaffaaff00ff00
  | 1, 0 => 0xffffffffaaaaaaaaffffffffaaaa0000ffaaffaaffaaffaacc88cc88cc88cc88ffffffffffff0000ffffffffffff0000ffff0000ffff00000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffffff00ff00ff00ff00ffffffccffffffccffffffccffffffcc
  | 1, 1 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0fffffffff0f0f0f000000000000000000000cccc0000cccc0000cccc0000cccc0000000055555555ffffffffffffffffffffffff0000ff00ffffffff0000ff00fffffffff0f0f0f0fffffffff0f0f0f0ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0ffccccccffccccccffccccccffcccccc
  | 1, 2 => 0xf0f0f0f0f0f0f0f0faaafaaafaaafaaafaaafaaafaaafaaaffffffffffffffffffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0ffaaffaaffaaffaaffa0ffa0ffa0ffa0ffffffff555555550000000000000000f0f0f0f0f0f0f0f00000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0
  | 1, 3 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000fffffffffffffffff0f0c0c0f0f0c0c0fafaeaeafafaeaeafafaeaeafafaeaeafff0fff0fff0fff0fff0fff0fff0fff0f0f0f0f0f0f0f0f0f000f000f000f000aaaaffaaaaaaffaaaaaaffaaaaaaffaa00000000000000000f0f0f0f0f0f0f0f
  | 1, 4 => 0xccddccddccddccddccddccddccddccddc0c0c0c0c0c0c0c0ccccccccccccccccffaaeeaaffaaeeaaffaaeeaaffaaeeaacfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cccccccccccccccccc00cc00cc00cc00ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffeeeeffffeeeeffffeeeeffffeeee
  | 1, 5 => 0xffffff00ffffff00ff00ff00ff00ff00cfcfcfcfcfcfcfcfccccccccccccccccffccffccffccffccccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffffffaaffaaffaaffaaffffffffffffffff05050505050505050505050505050505fffffffffff0fff0f0f0f0f0f0f0f0f0ffff5555ffff5555ffff0000ffff0000
  | 1, 6 => 0xfffffffffffffffffffffffff0f0f0f0faaafaaafaaafaaa0000000000000000fffff0f0fffff0f000000000000000000000000000000000aaaaaaaaaaaaaaaa33333030333330303333303033333030ffffffffffffffffccccccccccccccccffffccccffffcccc0000000000000000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 7 => 0x55555555555555555500550055005500eaeac0c0eaeac0c0eaeac0c0eaeac0c000005555000055550000555500005555ffaaffaaffaaffaaff88ff88ff88ff88ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 8 => 0x3030303030303030303030303030303000000000ffffffff00000000ffff0000aa00aa00aa00aa00aa00aa00aa00aa00ffffffffaaaaaaaaffffffffa0a0a0a0ffffffffaaaaaaaaf0f0f0f0a0a0a0a00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00550055005500555555555555555555ff55ff55ff55ff550000000000000000
  | 1, 9 => 0xfcfcccccfcfcccccfcfcccccfcfcccccf0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffff00aa00aaffffffff00aa00aa00000000000000005555555555555555cccccfcfcccccfcfcccccfcfcccccfcffffffffff0f0c0c0fffffffff0f0c0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffeeeecccceeeecccceeeecccceeeecccc
  | 1, 10 => 0xf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0ff00ff00ff55ff55ff00ff00ff55ff5500aa00aa00aa00aa000000000000000000555555005555550055555500555555ff00ff00aa00aa00ff00ff00aa00aa00ddddddddddddddddccccccccccccccccffffffffaaaaaaaaffffffffffffffffcc88cc88cc88cc88cc00cc00cc00cc00
  | 1, 11 => 0xf0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffaaffffffaaffffffaaffffffaacdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd00ff00ff00aa00aa00ff00ff00aa00aaff55ff55ff55ff55ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccaaaaafafaaaaafafaaaaafafaaaaafaf
  | 1, 12 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffffaaaaaaaaffffffff8888888855555555555555554444444444444444ffffffffffffccccffffffffffffccccffffffffffaaffaaaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f000f000f000f000ffaaffaaffaaffaaffaaff00ffaaff00fafafafafafafafafafafafafafafafa
  | 1, 13 => 0xf0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f000f000f000f00fffffcfcfffffcfcfffffcfcfffffcfcaaaaaaaaaaaaaaaaaaaaffffaaaaffffc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ccccccccccccccccccffccffccffccffaaaa8888aaaa88888888888888888888ff000000ff000000ff000000ff000000
  | 1, 14 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa00003333000033333333333333333333ffffffffaaaaaaaaff00ff00aa00aa0033333333333333333300330033003300ffffffffffaaffaaffffffffaaaaaaaafffff0f0fffff0f0ffff0000ffff0000ffffff00ffffff000000000000000000ffffffffaaaaaaaacccccccc88888888
  | 1, 15 => 0xfffffff0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0ffcececececececececececececececece33223322332233223322332233223322f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffffffffffffffccccffffcccc
  | 2, 0 => 0x32323232323232323232323232323232ffffccccffffccccff00cc00ff00cc000055005500550055000000000000000000000f0f00000f0f0f0f0f0f0f0f0f0ffafafafafafafafaf0f0f0f0f0f0f0f0ffffccccffffccccf0f0c0c0f0f0c0c0005500550055005500ff00ff00ff00ffaaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 1 => 0xfffff0f0aaaaa0a0fffff0f0aaaaa0a00f0f00000f0f00000f0f00000f0f0000ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055005500550055ffffffffffffffffcccccccccfcfcfcfcccccccccfcfcfcf0000000055555555000000000000000000000000005500550000000000550055fffff000fffff000fffff000fffff000
  | 2, 2 => 0xff00ff00000000ffffffffffeeccccffeeccccffeeccccffeeccccffffffffffffffffffaaffaaffaaffaaffffffffaaaaa0a0ffffffffaaaaa0a055555555555555555050505050505050ffffffffffaaffaaffffffff00000000000000ff000000ff000000ff000000ffffffffffffffffffffffffffaaaaaaaa
  | 2, 3 => 0xfffffffffffffffff000f000f000f000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00000000ff000000ff0000ffff0000ffffffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 2, 4 => 0xffaaffaaffaaffaaffaaffaa0000000005550555055505550555055505550555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbccccc0c0ccccc0c0c0c0c0c0c0c0c0c0fffffffffafafafafffffffffafafafaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffccffffffcccccccccccccccccc
  | 2, 5 => 0xffffccccf0f0c0c0ffffccccf0f0c0c0ffffffffffffff00ffff0000ffff0000ddddccccddddccccddddccccddddccccff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffffffffaaaaaaaaffff0000aaaa0000ffffffffccccccccffffffffcccccccc000000005555555500000000ffffffff
  | 2, 6 => 0xffff3030ffff3030ffff3030ffff3030ccffccccccffccccccffccccccffccccaaaaaaaaaaaaaaaaaaaaaaaaffffffff5555505055555050555550505555505011113333111133331111333311113333f0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffffff55555555ffffffff00000000ffffffffaaaaaaaaffffffffaa00aa00
  | 2, 7 => 0xf0f0f0f000000000f0f0f0fffaaaaaaffaaaaaa0000000000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffaaffaaffaaffaaffaa0000ffaa000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff0c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0
  | 2, 8 => 0xffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffaa00ffffaa00ffffaa00ffffaa0000ff00ff00ff00ff00f000f000f000f05555555555555555555500005555000033333333303030303333333330303030ffffffff00550055ffffffff00550055ffffffffffaaffaaffffffffff00ff00
  | 2, 9 => 0xffeeffeeffeeffeeffeeffeeffeeffeefffafffafffafffafffafffafffafffafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffff00000000ffffffffffffffffffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffffccffccffccffccffccffccffccffcc
  | 2, 10 => 0xf0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffcc000000000000000000000000ffffffff00ff00ff00ff00ff0000000000000000
  | 2, 11 => 0xfffffffffffffffffcfcfcfcfcfcfcfceeeeeeeeeeeeeeee00000000000000000000ff000000ff000000ff000000ff000f0f0f0f0f0f0f0f0000000000000000ffffffffffffaaaaffffffffffffaaaa00000000000000003333333333333333ffffffffffffffffff000000ff000000ffffffffffffffffffffffffff00ff00
  | 2, 12 => 0xffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffaaaaffffaaaaffff0000ffff0000fafafafafafafafa00000000000000000000000000ff00ff0000000000ff00fffffffafafffffafafffffafafffffafafafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 2, 13 => 0xffffffffffffffffffffffffffff000000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f011111111111111111111111111111111ffffffffffffffffaa00aa00aa00aa00ffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0
  | 2, 14 => 0xeeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffa0a0a0a0a0a0a0a0ffaaff00ffaaff00ffaaff00ffaaff000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfc5050505050505050505050505050505055005500550055005500550055005500fffffffffffffffffff0fff0fff0fff0
  | 2, 15 => 0xffffffffffffffffffffffffccccccccffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffa0a0a0a0ffffffffa0a0a0a0
  | 3, 0 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x807010180aa040180802005
  | 6, 0, 0 => 0x100e020e02410c000201c04190d821800180501c04090d300008030100434086000100e020c8240ac000c0100e020304580004010182e080030000807010182c006000100e020305410c000201c28090400180004038080c1304300008070101824086000100e020884010c000203c040e0682180004038080c0c043000160a0380812086
  | 6, 0, 1 => 0x100e02068c810c000c0100e021886980004038080c30043000082f1700832086000100e02168b010c00038ac0419068a9800180201c0c1a12300008070101810296000600807140080cc001381c04190689980004038943224043000080711888320860006008030108434c00020803e19068218001e0201c04060430000807010183a086
  | 6, 0, 2 => 0xf808070101810c0002008320d0d0f5800180201c4a020cb000780403850120861d8100e020302000e000201c043a08821800180203c04191cb00030040380834106000100e380106410c000201c320d1b821800040388c04060430000e02030d810006000100e021a86410c000201c0c2c1202180004038080c081a300008330102434086
  | 6, 0, 3 => 0x100e020312c10c000201c040604129800040385012110430000807249201a086000100e02210340ac000201c040623821800460201c041906b000080701114880860001086022103410c000c0100e02030b18000403904320d20300008020c8342e0560002806070106810c000201c040d1f8158000403808581004300008070a0342a086
  | 6, 0, 4 => 0x60080f010381ac000210c04190681580004030684817043000080701018102a6000100e020314410c040194004480d021c0004140080c1704300008070101810006000600807010e834c000213c0e020c8218000403808324c02b0000807010189c0860002804090d05c10c00020080c110b82180004038080c4d04300008430106498086
  | 6, 0, 5 => 0x10ae070106410c002b0100e020302180004010185817043000080712808840860001c5002030d810c000201c04062a82180004038080c540430003c180201c04066000600802030682ec000c0100e14048698000412808321704300008072986458086000100e020c94810c000200834100b8218000403894043f0430000e02030446c086
  | 6, 0, 6 => 0x100e020c97c10c000501c04090400180018038080c1a1b3000080701018bc0860001c4a020c8d810c000201c045c0681580007010682036043000080701018ba086000100e020082400c000201c0419068158000421808b80d04300008072d8641a26600010045a0686810c000201c0419069658000403808b0090430000e060d0906c086
  | 6, 0, 7 => 0x19c0e020306810c000201c0410040018000403850121d0430000807330080c0860009c08070101810c000201c320d0d19580004038184808003000080701190340860001006021082000c000218cb61906821800040181c281a0430000862038080c0860001c0406160d810c000201c0406088218000403808c219043000c0072d8641a086
  | 6, 0, 8 => 0x1006023706810c00368100e02030218000403808d80d0430003004038080c1a6000100e02031ac10c000201c040d0d1a98000401808425404300008071280832086001800e020c83494c000c0100e02030018000a1e01c0409043000080701018d2086000101e020c8e410c00340100e0203021800180213c0e020cb0000814048682e086
  | 6, 0, 9 => 0x100e25011d010c000201cb60203021800040389404060430007804038082008600010e6190686810c000201c0472160218000a03808121104300008070c83448056000100e020c9c00ac000201c041938815800070a0243436043000780403818480860001086020c9c010c000201c0406160218000701024346f043000c007010641a056
  | 6, 0, 10 => 0x2008320d3b8218000401084347604300008070304448086000607804038080cc00021d40e020c815800040180842110430000807010e810006
  | 7, 0, 0 => 0x1f40e020c83434087000280e020c834220870006008070c834487c7000600807011ec1a1a7000100e023d03410007000f00875038080c087000100e022402410007000100e02068fc1000700010ea6203808320870001c32090d0906c087001d40e020c8b06c08700010f20701064340870001c3214068686c08700010ea070106422087000100e020c81810007000100e78010641a087
  | 7, 0, 1 => 0x21c0807010641a087000100e020c8350c087000600807010641a1170001004190685c1000700010041a388fc2e087000105002068fc2e087002144e07010641a08700010a0020c834ba847000100e0241a0834087000110219068682e407000100e6601064e20870009c080701064e20870001100071106434087000100e0203068fe087000100e020c9f81000700180ea070106434087
  | 7, 0, 2 => 0x10a0070101834087000f008070120c1208700010ea630106434087000100e020c8342c2a7002300807010641a087000101a1a1f8902e0870022c0419068682e0870022808070102422087000100e660c834480870009c08070c83448087000f0080701064fe087000100e020c824ba087000100e02068fc102a7000100e020ca2434087000100e880106410007000100e02068fca2087
  | 7, 0, 3 => 0x2540e020c834342670000008070a024340860002928070103434087000100e93010641a087000100e020c83410927001a0080701064e2087000100e02418342a08700010ea070120c34917000100e81010641a2a70001004190685c102a7000100e02480351e087000100e0241834348e70001004190685ca208700010ea070c8901000700060c007010641a1a700010041a1f85d1a087
  | 7, 0, 4 => 0x100e0221034100070001c0419069f06c0870001c040d088fc6c087001a008070c8344808700010049a068682e08700010041906a642e087000100e02048693008700060080701064e2007001a0080701064e0087000100e020c9c4d20870006008070125c121a70001c56020c834ba087000100e02418183408700010ea0714008320870001004960c8342e087000780807010641a087
  | 7, 0, 5 => 0x1c0419069346c087000600807010381a1a7000113e0206a787e08700010ea0733008320870006008070c834480070009c08750380832087000100e020306810007000100e024e81834087000100e024e01834087000600e020c82434367000100e1906890d208700010ea070c86848087000600863010641a1a700010ea074d92034087000000802030682e0860001100070101834087
  | 7, 0, 6 => 0x100e02370243408700078080f010641a087000100e02520fc100070022808071400812087000100e020ca8c22087000100e020ca8822087000100e0221034102a7001b4080701064e208700010a0020c83422847000100e020c9ace208700060080714008320d7000105002210342e08700008320d0885c6c087000100e020ca8410007000114007010645808700010ea020d0fc2e087
  | 7, 0, 7 => 0x600807010654c1a70022808070486848087001a00875038083208700060080701064348d70022808070a03434087000780807010647208700010ea07528083208700060080733008320d7000604e0403808320d70002c1407010641a087001b408070c83448087000100607010687e0870006008070c83434247000100e19069ac4808700010ea0701018220870006008074d9201a1a7
  | 7, 0, 8 => 0x1c56020c834220870001d0219068686c4070001006020c8682e087000100e020c844fe087000100e020c83460087002b008070125c1a1a7002ac0807010641a0870006008750380832007000100e020691154087000100e020c93010007000100e025483434087000783004038081a3f700010ea0701064d20870001150020c83410347000600802068687e177000100e28010654e087
  | 7, 0, 9 => 0x100e020c86966087000100e02418242208700028ea070106434087000f008070c9c448087000100e020cac834b17000100e23010641a0870001c041a388fc6c087000100e020cac0220870001c5002068fc6c087000100e19068b048087000100e28578641a087000100e02069547e087000100e020c83410347000100e020cab834087000100419568682e0870001040072d8641a087
  | 7, 0, 10 => 0x2dc08070102434087000600807010641a69700060087503808321a700010ea0701064d6087000100419520682e087000100e020c83410b67000100e190a03410007000100e024183434b570001c1a1a1f8906c087000112802108342a087000100e020c930102a700060d00403808320d7000f00807010640c087000780807010641ab47000783004010641a1770001050020c9302e087
  | 7, 0, 11 => 0xf00807011e81a0870001c0419068d8102a70001040070101834087000100e020c8697208700010ea07010b434087000f00807011201208700010a0020c868e2847000100e5b0c8341040700010a028010641a84700008321a3885c6c087001b408750380832087000a004190685c6c087000100419069542e087000100e0241a8434087000100e020cae03a087000100e190489010007
  | 7, 0, 12 => 0x100e020c8701a08700010041906a797a0870001c049a068686c087000100e02032c834087000ec08072d8641a08700010a0190686848847000100ebc010641a087000601407010641a1a7000641a1a1205c6c08700010ea07140080c0870001c04960c8346c087000100e02240342a0870006008bb03808321a70001004195c0682e087000100e190686974407000100406068682e087
  | 7, 0, 13 => 0x100e020c83410c070001004090d0fc2e087000100e2801064fe08700060da0403808320d7000100e6601064120870009c08070106412087000100e020c8357e087000100e5b01064e208700010ea070306848087000600807010641a6b7000000e02030686c086000100e02069747e08700010ea070106458087000100e2e011081a087000100e020caf834087000100e020ca9cd2087
  | 7, 0, 14 => 0x1c56190686848087000100e021082422087000100e020686984087000100e190d090fe0870001006500106434087000100e280120c12087000ec08070101834087000100419069742e087000100e020ca08220870001c5002210346c087000f008750386448087000100e5b0c83448087000100e020c835820870001c5628010641a087001d40e020d0fc6c08700061140403808121a7
  | 7, 0, 15 => 0xf008070101834087000100e020c824d20870001004190d31c2e087000600e02068687e36700010ea070106820087000f00807011081a087001a008070106412087000100e8304868480870001c0419068698c08700010ea07140658a087000100e020306810b17000100e0248034100070006078040380832717003100807010641a087000100e020cb0c1a087000600807010641a2c7
  | 7, 1, 0 => 0x10ea072d80832087000100e196406848087000100e020cb2c340870001c0419568686c08700010a007010641a2a700010ea071280832087000100e020c818220870000c0e020c8686c087000105e071400832087000100e19089c44808700328080701018340870006008070106412007000100e2e0106498087000607804038641a247000100e020c83592087000100e280106590087
  | 7, 1, 1 => 0x100e026786410007000100e28013381a087000100e023d03422087000100e660c834d208700060080701065461a700060080701065441a7000f00807012907e087000100e022402422087000783007010641a367000100e02068447e0870033408070c834480870001c50020c9306c087000100e020c83598007000600807140641ac57000100e020c83434057000600419068682e367
  | 7, 1, 2 => 0x1c0406068686c087000100419068442e087000100e023dac834087001a00807698641a087000100e020cb481034700344300403808320d70001c0419069546c08700010f2630106434087000100e020c9f822087001b408070106412087000600875038080c1a70001c0419520686c087000100e5b01065a0087000100e020c824d608700010320d121f02e08700010047b068682e087
  | 7, 1, 3 => 0x60080701065601a7000100e020c83410057000100e02388fc1000700010ea070101858087000100e026b83410347000600e2b010641a1a7000100ed6010641a087000100e190689010d5700060080701064347f70001128070101834087000100e810c83480007000100e0211064580870006078043a81c041970006008072d808320d7000100e020c835a8087000100e880106422087
  | 7, 1, 4 => 0x1004193885c10007000ec08072402434087000100edb010641a0870006008da03808320d7000100e026c8687e087000f008070c82448087000100e0d1f89010007000f008070c8501a0870001c04090d0fc6c087000100e020c858e2007000100e020c854e2087000100e020c834944070006008070120c121a7000100e020c835b008700010ea070c84448087001800419068682e087
  | 7, 1, 5 => 0x100e020cb7434087000100e0203068220870000832090d05c6c08700060080701065901a700010ea0701064180870001040030106434087000100e02418343a917000100e020082434087000100e0267034d2087000100e022103422087000100e190685848007000100e190685448087000100e020c8b0fe0870001c0419069746c0870006008070106422717000100e020c835b8087
  | 7, 1, 6 => 0x8070101810006000100e66010347e0870009c0807010347e087000100e020ca842208700010ea070137c34087000100e024d034100070001004190ba34100070001150020c83434087000100483068682e917000780807010381a08700011bc2e010641a087000100e020c874e2087000100e2801064fc0870006008070c8342224700010a0020c8243484700010320d1205c10007
  | 7, 1, 7 => 0x10ea07010642608700010ea07010fc10007000113648068682e087000100e02520447e087000ec0807010641a057000100e020c835c6087000100e027103410007000100e020c834102a7000100ee1010641a08700078080701064e2087000100e193f06848087000100e1906874480870001c04190d31c6c0870001050020c8342e087000100e02700183408700010ea070106424087
  | 7, 1, 8 => 0x80701018340860001040e80c83410007000100e0206869ce08700010ea07010642c00700010ea07010642a087003980807010641a08700060080701065041a700010ea0714064480870007808070c8344808700010cc020c8342e0870009c08020c8342e0870022808030380834087000100e020c835ca087003900807010183408700010320d0d0902e087000100e5b0106412087
  | 7, 1, 9 => 0x10ea07011e834087000600807010347e007000100e02068fcd208700010ea07010687e0870006008071400832717000f00807010641a057000600807013ac1a1a7000100e020cba834087001a00807010347e087000600875038083211700010ea020c85c10007000100e020c930220870001c320d121f06c0870001c047b068686c08700060080701084121a7000100e020c9f9d2087
  | 7, 1, 10 => 0x600807010640c1a7000100e020cab410007000100e190a034220870001006070106410007000100e022286434087001a008020c8342e087000600807010641a1570006008070c868e2247000600807140641a247000100e0206869dc08700011da070101834087000100e28010183408700010ea07010643a0870002808070102434087000100e020c835d80870006078040380832097
  | 7, 1, 11 => 0x280419068682e087000100e020ca901000700010a0020c83434f17000600807011e81a1a7000100e810c834aa407001b40807010347e08700060080701120121a700060080701034343f7000100e02069ac7e087000100e020c835e00871d8100e19240341000800078087503808320870006008020c8342e00700010042106869de087000100e190484448087000100419069a42e087
  | 7, 1, 12 => 0x100e027a8641a08700060080744008321a7000100e1906890103470006008020c834341770018c0419068686c087000100419069ac2e087000100e020cae010007000100e020303410007000100e020c81858087000100e020c869e8087003cc0807010641a08700010eaf2010643408700060080701064fc1a70001c0419388d810007000600807010641a1d7000100e020c9c410347
  | 7, 1, 13 => 0x100e810c8343426700010ea07011083408700010ea070106410297000f00807011c47e0870001128070a034340870001c0483068686c917002280802048682e087001a00807011081a087000100e02068b07e087000600875038a004197000f00807408641a40700078300403808320d70001c320d120d81000700010ea0701065ee087001b408020c8342e087000100e020c869ec087
  | 7, 1, 14 => 0x100e250106434087000100e024d034aa0870001d3648068686c0870001006070120c34087001580807010641a087000100419068b02e087000100e02048fc10007000f8080701064e2087000f00807068fc48087003e808f9010641a1a7000100e020c830fe0870006008750386434247000112802108341000700010ea07298643408700011f0070106434b17000100e0221034d2087
  | 7, 1, 15 => 0x100e027f0343408700010a002068687e847000081a1a1f85c6c08700010ea070106460087000f808070c83448087000100e020cac858087000100e020c8242c007000100e027e8687e087000100e020c8242a0870001ccc020c8346c087000600807010641af77000100e026f868fe087000100e020c869f8087000100e02480342208700010ea07013ec34087000f008020c9c42e087
  | 7, 2, 0 => 0x11f0070101834087001a0080701064980870007830040380832397000007804038080c086000100e027f83434087000f00807012681a08700010ea071180832087001d40e020c8d810007000100e020cb483408700078300407808320d700010ea070c8b048087000600807010641211700010ea0701064103470001004190485c10007000f00819068902e087000600807011081a1a7
  | 7, 2, 1 => 0x100419518682e0871d810ea070106410008000f00875038087e087002ac300403808320d7000100e5b010347e087000100419510682e087000100e020cac02a08700060080701400320d7000f00807011701a087000100e020c930d208700010501906b142e087000100e020c8243a087021400e5b010641a088000100e020cb1c1000700060080701065421a7000100e020c8344c007
  | 7, 2, 2 => 0x10ea0701380880870001c5602068687e087001800e810c83434087000600e020c8346c00700010060701064a8087000100e020d0fcfe0870007808070106412087000600807010641a347000100e0203068580870001c0419069a46c087000000807010641a05600010ea02030682e08700060080701290343f7000100e026786422087000108628010641a087000100e026b83434087
  | 7, 2, 3 => 0x100e28010641a057000100e810c834224070001004190d05cfe0870001006070101834087000100e020686a08087000100e0248068e2087000100e28012401a087000100e02818241000700060080701064981a7000100e020cc083408700010ea070c85034087000100e020c836020870006008070101834087000100e023d8341000700010b6020c8342e087000f808750380832087
  | 7, 2, 4 => 0x100e0d088fc480870001150020c83422087000f00807010655a087000f8300403808320d7000600807013801a447000100e02640687e087000100e020c9c4104a7000f008030380832087000100483048682e0870006008071400832097000100e900686848087000100419580682e087000100e020c83411057000100e02089c47e087000607804038081a3f7000100e02418243a087
  | 7, 2, 5 => 0xed140724034340870001c0419068b06c087000f008070106548087000100e190693448087000100e020c86a0e087000100e028306434087000100e1906890104a70006008070c82434247001a00843010641a087000100419089c42e087001800e020c8341000700060087503808322c7000100e0281824340870006008070c8501a1a7000607804010641a17700010ea070106984087
  | 7, 2, 6 => 0x1a00807010641a057000100e02210353c087000100e020c8241034700010c6020c834100070000008070101822086000100e020cc2c34087000100e020c834110a700010ea07010648e087000f00807010181a087000100e024d034220870001004190885d1a087000100e020c83612087000121075010643408700010c407010641a087000100607011203408700010320d088902e087
  | 7, 2, 7 => 0x11d0190686a22087004400807010641a4a700010ea0701064104a70001c501906b146c087000100419410682e087000100e020c9601a087000100e49010641a08700010ea0701064f808700010ea07010447e087000121e07010641a087000100e020486a1c087000100e024183522007000100f0d010641a087004300807010641a08700000140701024340860001c0419048d810007
  | 7, 2, 8 => 0x600807012401a1a7000100e02068587e007004500807010641a087001d40e02030686c087000100e02068547e08700010ea020c8442e087000100e1906890100070025408070101834087000100e020c83626087000100e9b240341000700010ea07010649a0870001040e80c83422087000100e1906891b80871d8100e020c82410008000f00807010247e087004480807010641a087
  | 7, 2, 9 => 0x80301084340860001cb6020c8346c087021400e022402434088000100e020c8041a007000f008020c8242e087000100e020c9c4102a7000600807010641a7c700060080701034223f700010040d1f85c100070001c04190686a2e087000100f161400832087000100e020c9c4a2087000100f15010641a2a7000100e020ca3410007000f8080701064120870001050020c9c42e087
  | 7, 2, 10 => 0x1050020c85d1a087000100e1906890102a7000100e020cc68340870001c04190d1fc6c0870001006070106422087000100419068582e007000100e1906890a2087000100419068542e08700010321a388902e0870006008078c808320d7000600807010641a4a7000105019068902e0870006008078c008320d700010ea07010649c087000100e020c9313c087000ec08074d03434087
  | 7, 2, 11 => 0x100448048682e08700010ea0740864344070047808078e8641a1a700010040d0d0fc2e0870001c0483048686c0870001004190686a380870006008020c83422177000000807140080c086000100e2801035ce087000100e023f0687e087000100e02068747e087000100e020cc6c34087000100419030682e087000f00807010658e087000600807010641a4d7000100e020cab422087
  | 7, 2, 12 => 0x1c0419089c46c087000100419068742e087000100e41010641a087003ccc007010641a087001b40e020c834a208700010ea07010641000700000080703068480860006008070133c321a7000100e020ca9022087000100e020cc803408700010ea07140087e0870002c0807010641a08700010047a068682e087000780807010347e087000100e028f8243408700010321a1205d1a087
  | 7, 2, 13 => 0x100e024848c3408700010ea0701064a2087000100e020c868ec08700010ea28010642e087000280e020c834100070001c320d088906c0870007808020c8342e087000100e020cb4010007000113e020ca78e208700010ea070d0fc48087000100e020cae022087000f00807011ec1a087000100e020303422087004880807014841a087000100e020f8641a087000100e830a02434087
  | 7, 2, 14 => 0x112802108342208700010ea190d0902e087000100e020c8365008700010ea070125832087000100e024802434087000600807010641a00700060080701068e23f7000600807140081a3f7000100e020c834d2087000100f27010641a087000113e1906a7848087000ec4e07010641a087000100e020c8364c08700010ea0701064102a7000100e020349434087000100e020c83648087
  | 7, 2, 15 => 0x6008020c868e2177000600828010641a177001a00807011701a087004a408070101834087000100e020c824104a700010041906bdc2e087000f0c007010641a087000600807068687e247000783004038081c0d70001140070101834087000100607140083208700010ea0701268340870022808070102410007000100e02048447e0870000008070106820086000100e020cb4822087
  | 7, 3, 0 => 0x100e020c954e2087000600819068684817700060080701258320d700010ea071400884087001d40e020c8446c087000100419048442e087000100442068682e0870000008071280832086000100e026b83422087000100f2c0c83434087000600807010641a2a7000100e020c836560870001006070c868480870007830040380832717000600807010641a517000100f2a010641a087
  | 7, 3, 1 => 0x100e190695448087000100e281280832087000125c020c83434087000003004038080c1a6000100e020c8458e087000100419508682e0870001c040d1f8d810007000100e020ccb422087000600807012681a1a7000f00863010641a0870006008020c8682e8d7000113e070101834087000100e02068fc10347000100e02570687e087000783004038641a2470001c50020c9c46c087
  | 7, 3, 2 => 0x4c40807010641a087000600e020c8342236700008320d0b8d8100070001004190685c1034700060087503808343f70001c0419030686c0870001004a40d0fc2e087004c00807010641a0870001c0419068586c007000100e020ca9c340870001c0419068546c087000125e0701064340870001c321a388906c087000100e2801065f8087000f008070120c1a9170001c5019068906c087
  | 7, 3, 3 => 0x1c047a068686c087000100e810101834087000100e023d8342208700060089f010641a9e70000008070101858086000600820740641a1a7000100e02068693091700060080f010641a1a70001c0448048686c087000100e020ca8c10007000100e020ca8810007000f008074d9201a087000100f32068684808700010a0020c83508007000100e02030583408700060080714008840d7
  | 7, 3, 4 => 0x100e199b06848087000100e020c8366a08700011f007010645808700010ea07010b07e087000100e020c836680870007830043a81c04197000100e020c974e2087000f00802068fc2e08700060080701064721a70001c0419068746c087000100e020c86a660870006008750106434177000ed14070102434087000f80807010347e087000100419260682e08700010ea070101810007
  | 7, 3, 5 => 0x103214068682e08700010ea0701018340870001c56020c83410007000126e07010643408700060080303808321a7000100e020c9fc10007000100e020c824102a7000f808020c8342e0870001004e0069102e087000100e190697448087000100e020c824a2087001d40e28010646c08700010ea0701064aa087000100e190a0343a087000780e020c8346c0870001050020c8242e087
  | 7, 3, 6 => 0x100e5b010641a087000100e25010641a0870001004190686a7684700060080714008324c7000100e020c83674087004e408072403434087000100e024182410007001d40e190d0906c087003440807010641a0870001032090d0902e087001800e020c83422087001580875038083208700010ea020c8b02e087000100e020cac010007000600807010655a1a7000100e020cce010007
  | 7, 3, 7 => 0x100e5b013881a08700010ea0701064ba087000600e1906868483670001c0419048446c087000287807010641a08700060080701065701a7000600807010181a1a70001c0442068686c08700010c6020c83422087000600e020c868e2367000600e28010641a367000600807010641a557000100e020c868fe0870001c041906bdc6c08700060080701065481a7000100f3c010641a087
  | 7, 3, 8 => 0x5000807010641a0870001c0419068d810347000100e1906844480870001c04a40d0fc6c087000100e02068fc104a700060080701024343f7000100e9b2403422087000100e020303458087000100e020486a7e087000600894010841a1a7000100e1906b14d2087000100e020c834113e7000113e020c8253c08700010ea07011c83408700010ea07014f434087000100e024183422917
  | 7, 3, 9 => 0x100e021082410007000100e020c86a8408700010ea0701064bc0870001c041906868de087000100419069f02e08700010040d088fc2e087000100e020c8342c4a70022808070101834087000600807010641a5d7000100e020c8451a087000000807010e834086000100e020ca0810007000100e02069347e087000100e0241ac034087005040807010641a087003340807010641a087
  | 7, 3, 10 => 0x100e193889010007000100e190686a880870001c50020c8246c087000100e020c824aa0870006008070106434c7700010ea070c890f808700010ea07011ec34087000100e020ca88aa087000100e020c83418087000100419069342e087000100e020c83686087000100e026703434087000783004038083209700060ea0701064343670001004190685c104a70006008020c82434177
  | 7, 3, 11 => 0xf80e020c8346c087000780807010641a0070001c04e0069106c087000100e026f83434087
  | 8, 0, 0 => 0x807140641a2404380008020c83434110b822000001e0100e020c82410e000201c04e0068687e088000000807010347e080038000807010641a1a0412a0000403c6004190686811000000100e2801064e2087000100e020c834347f044000085003808320d04002001290201c0419068441100000010ea070106422087000100e0206868223f044000094503808320d0d022000000201c04210486810e001e010ea07010641a088
  | 8, 0, 1 => 0x600807010641a1a4f40000004038081a1a1f821c0095021d40e020c868110000201c04e80c834100080001004e00c8343417044000085003808320d0d022000000c0100e020c83422e000001004190685c10007000100e9b010641a080040000e020c83434241b022000000201c04190306810e000227c0e020c83422088000000807010641a16003800000403808320d0a821c00000201c321a3889010e000201c04830c83410008
  | 8, 0, 2 => 0x100e19928343424044002920403808320d0d0220000403808320d0d4ec1100003d200419068686c0880051c0807010641a1a0440000807010641a1608822000000201c04193f06810e00000100e020c8343a087000100419068682f4604400008070120c320d0d022000180201c04190486811000000100e023d03434087000100e28010664a0d044000080701065900d0d022000043a81c04190d0fc11000000100e022402434087
  | 8, 0, 3 => 0x1050020c834341704400000043a81c321a12021c0004010641a1a0b821230000c0100e020c834343f8000100e020c834353f0440025204038a0041906822000184a8100e020c8343500000010ea071400832087000100e020c83434cc0440012a0403808320d35822000000f0100e020c83410e000201c5002068687e08800000080744008321a043800080740808320d088220000002008320d0d05c10e00022000e020c83434088
  | 8, 0, 4 => 0x100e020c83422081a4000080701258320d0d022000000c0100e28010641ae000201d36024183434088002280807011201a1a0440000807010641a1104212000000201c041906bdc10e000227c0e020c868e2088000113e0714008320d044000087503808320d088220000403808322106820010000201c041906868102a8002500e020c83434360440000807010641a1a28822001290201c320d0d090110000201c0419590349a088
  | 8, 0, 5 => 0x100e2840808320d0440010a04038081a1a1f82200004501d40e020c86811000020800e020c83410008000ec0807408641a1a0440000807010642c1a3882200004038a0041906858110000201c0419048693c088002b00807010641a1a04400000180201c320d0d091c00000201c04190484410e000227c0e190686848088000000807011081a1a04380008750380833250d0220000403a04320d0d020810000006008070106434717
  | 8, 0, 6 => 0x100e810c83434240440012a040380832090d0220000403808327e0686811000000100e020c8341034700000080701290343f04380030040380833250686a000040380832b206820010000201c04192403410008000f0080701066420d044000090803808320d0d02200004038641a160d0901100094810ea070106434088000f00807010641a08254000080714008840d0d02200007010641a1a088d8110000201d02020c868e2088
  | 8, 0, 7 => 0x100e020c868e208424000080714008320d042120014c0201c0419068681100000060087503808321a7000100e0241865701a0440000875038a00419068220003c021400e020c83411000021d53e07010643408800011bc07010641a1a044001f4180201c04190686a00004a581c04190686811000020800e020c83434088000100e020cd281a1a0440000807010641a08200020000701380320d0d0d8110000001c0419068d810007
  | 8, 0, 8 => 0x10a007010641a5d044000080714008324c0d022000180201df2020c83435000000f80807010641a08700010ea07010642c1a044000000403809c00d22021c01471e0100e020c834110000201c320d0d09010848000100e020c83422170440000004038a0041904821c00043a81c320d0d090110001e0100e02418641a088000ec0807010641a08004000003c0201c040d1f821c008a0201c041906844110000c4a40807010641a1a8
  | 8, 0, 9 => 0x100e020c83434ef0440000e28010641a1a1b0220000403808320d0d2601100003808320d0d0d810918000f00807010641a0800400030040380832970686a000000201c32090d09010e00021d40e810106434088000100e020c834480800400000043a81c041916021c00180227c0e020c83435000000100e190a03434087000007804010641a17043800780403a6c0419068220000401534320d0d05c110000f0600807010641a1a8
  | 8, 0, 10 => 0x4e40807010641a1a04400008020c83434440b8220001e0c0100e020c8341100042810a0020c8343408800060080740808320d0d40000807010641a1a045420001802008320d0d05c110001e0100e020c834a2088000600807010641a160d40000807a4008320d040020008a022500e0206868110000201e9e020c83434088000100e020c834340858c0000807a70a0041906822000180201c040d0d0fc110001e0100e020c8358a088
  | 8, 0, 11 => 0x4780807010641a1a044000300403808320d0d212000042801c04190684411000000100e02480343408700060087503808320d0d4002aa0403808320d0d022000040380aa8190686811000022500e020c834100080022808070c834342404400008070106434710b8220000403808320d0d022a70000201c50020c8342e088005480807010641a1a044001140403808321a388220000403808320d0d54411000450100e28010641a088
  | 8, 0, 12 => 0x10ea07010641a2c0440000807010641a1a55022000000201c04190693410e00022500e020c83434088000f0082003808320d04400008020c8343417ab822000040380aac1906868110000201c04830c83422088000000807010641a08253800000403c60041906821c00000c0100e020c82434e000201c040d0d2787e088000113e0701064121a044000000403808320d3e021c00000201c040d088fc10e000201c320d0d0902e088
  | 8, 0, 13 => 0x100e1906868487c044000780403808320d041020000403a0404190486811000000100e02678643408700254080701034343f0440000e02a68641a1a1b0220000403a040419510681100045010ea070106434088000f0080701065640d044000780403808324806822000040380832090b068110005b8100e020c83434088000100e02740641a110440000004010641a110b821c000403a6c04190684411000ac0100e020c83434088
  | 8, 0, 14 => 0x100e020c834355a044000080701380320d0d022000000201c04190682000e00000100e020d1c47e087000000807140081a3f043800308a0201c04190686a00004010641a1a1f85c11000000100e810c8343440700010a0070106434710440000850038a0041906822000043a81c04220c868110004a8100419068682e0880001128070120c1a1a0440000807010641a1a0409a000040380ab21906868110000201c04e00c83410008
  | 8, 0, 15 => 0x100e020c834109100400000040106434710b821c0000020a004190685c10e00720100e020c83434088000000807068687e24043800780403808320d1202200004038083221068441100003808320d0d1106c088000100eaf010641a1a044002b60403808320d0d022000040380906190d1c4110000c0100e020c83434178000100e280120c320d0440000850038641a1a12022000040380832090d021090000c01c0419068686c088
  | 8, 1, 0 => 0x104007010641a11044000000403809340d0d021c000002008321a0ba3410e000201c320d0d0901000800010a0020c834349e0440000807010641a1a88822000040380a4a0d0d0fc110001e0100f48010641a0880000008190686848170438000004038092c1906821c00043a81c04190d1fc11000000100e020c834102a7000100e020c868e208004000080714008320d040020000403a0c320d0d09011000000100e020c834a2087
  | 8, 1, 1 => 0xe020c83422360438025204038081a1a1f822000600201c041906868110000201c041906868115e800000087503808343f04380008020cc941a1a0b822000040380832b206844110000201c0419240342208800010ea5003808321a04400008ed03808320d0d02200004038a0041906868110000201c50020c834102a8000100419068682f5d044000080701034343f0457200000000100e020306810c00138100e020c83410008
  | 8, 1, 2 => 0x10ea0701064340800400030042801c04190686a00004038081a1a1fc3811000948100419068682e088000100e020c824341704400000043a808321a0b821c0004401d40e020c86811000021d40e9b010643408800000089f010641a9e0438000004103a0320d0d021c003c022500e020c83411000450100e020c824340880009c0807010641a1a04400008750380906190d0220000403808320d0882081000000100e28011081a087
  | 8, 1, 3 => 0x1a00807010641a1a0440000e020c834343f1b022000000200c0e020c86810e000c0100e02418641a1a8000112807011201a1a04400076041001c320d0d022001290201c04195906811000910100e020c83434088000100e020c834340878c000087503808321a62822000000c0100e02068687ee000201e2a020c83434088000113e0701034343f04400008070120c1a1a04246000850201c041906820010001d8100e020c83422088
  | 8, 1, 4 => 0x3c180201c041906b8000004038a0041926021c00180201c04e80c834350000201c041906868d2088000ec08070c9201a1a044000001802008320d0d05dc00180201d36020c834350001e0100e020c83422088000100e0206858343f04400008de038a0041906822001490c0100e020c834350000201c0419068444808800010400701064347104400000040380832ad0d021c00041001c50020c834110000227c0419068682e088
  | 8, 1, 5 => 0x100e2817008320d04400008020c8342c1a0b8220000003808321a388d810e000201e90020c83422088000000e28010641a36043800000403808320d2a821c00180201c0419068698b000000100e020ca9034087000f0080701380320d04400008071400832b206822000040380abe190686811000020800e190686848088000100e020c8041a1a044000080701534320d040020000403a04040d0d0fc110000c0100e020c83434008
  | 8, 1, 6 => 0x10a00701064121a04400030040380a3a190686a000180201c04190682001000880100e020c83434088000100e02068687e0842400008f803808320d0d0220003b0201c04190d1c411000021d40e02068687e088000ec080714008320d044000080701580320d0d02200000038641a1a120d810e00022040419068682e08800010ea07010640c1a04400008070cac81a1a12022000000201c04060686810e00ad8f00807010641a088
  | 8, 1, 7 => 0x807010641a5d0438007804038a00419068220000403809061904868110001e0100e020c8341091800010ea020c834341704400114040380832820d022000180201c0419108343500002080ea0701064340880001c0419928343436044000089403808320d08822000000201c04090d0fc10e001d8100e190686848088002b0300403808320d0d40000807a78a004190682200004b081c041906868110000001128021083434087
  | 8, 1, 8 => 0x100e020c8343408b1c00008070c834342404542000040380832090d020010001e0100e19068684808800010c607010641a1a044000007503808321a1b021c0050038ac04190686811000050100e020c834340880000008020c8243417043800300403808320d0d0220000403808320d0d588110000201c0419068697a08800010ea0701065641a04400008750380832480d02200095021400e020c834350001e0100e020c868e2088
  | 8, 1, 9 => 0x100f66010641a1a044002443c0201c0419068220000403809c01906844110004f81c0419068686c08800060080701065640d0d400030040380832480686a0003c0201c04d30c83411000a60600807010641a1a8000ec087503808321a044002ca0403808320d0d022000040396c04190682001000340ec0807010641a08800012c807010641a08004000000403808321a63821c0018020800e020c83435000021d40e020c86810408
  | 8, 1, 10 => 0xf0087503808321a04400008072d808320d0d022000043a81c04190d090110000201c040d0d0fc2e0880001128070106434710440000004038641a243e021c00000201c047b0686810e00022500e28010641a08800012c807010641a1a04400008070120c1a1a22022000681e0100e020c8341100002008320d0d05c1167800010ea0701064340858c000300403808320d0d1020008a0201c040d0d0fc11000000600e020c83434367
  | 8, 1, 11 => 0x60780403808320d0d40000807010641a1104246000003001c04190686810e000c0100e020c83434248000100e020c836d21a0440000807010641a3f04002000043a81e90020c86811000025a00e020c83434088002540807010641a080040000850010641a1a042120000740808320d0d0d811000022500e190686848088000000807010641a11043800303b0201c04190686a0008a02008320d0d05c1100003808320d0b0686c088
  | 8, 1, 12 => 0x11287503808321a0440000807010641a1ab5822000180201e90020c834350000201c04e00c868e2088000100e19068682224044000000403808327104001c0004038a004e00c834110000201c04190686974088001d40e020c8343436044002203c0201c041906822000041001c041904868110001e0100e02a68641a088000600807010641a1a5a4000096a03808320d0d0220000403808321a089c4110000201c50020c83422088
  | 8, 1, 13 => 0x60089403808320d0d4000000403a6c900d0d021c000403808332506820010001da540e020c83434088000ec080701064121a044000780403808320d22022000000201c50020c83410e00021400e02068687e08800060780403808320d0440023c180201c04190686a000000201c04830686922e000201dc01906868480880000008070c83448080038000807010641a1ab6022000000380832090d0d810e0000010c6020c83434087
  | 8, 1, 14 => 0x87503808320800380008070c8343424b70220003c0201c041904868110000201c040d0d0fc10008000000802068687e17043800080714008321a38822000040380906190687411000428100e020c8342208800010ea070106434110440000850010641a1a0b822000000201ccc020c83410e000201c05030c83410008000004e0403808320d043800096d03808320d0d022000000201c320d0d09010e000201c0483068687e088
  | 8, 1, 15 => 0x100419068698a17044000089f03808320d04002000045001c041906868110000201c054d0c8342208800000d00403808320d043801f40403808320d0d022000180201c0419068682300002008320d0d05c1000800390087503808321a0440000807010641a1a04572000040380a061906868110000226c0419068682e088000100e280c8343424044002520403808320d04002000040120c320d0d05c11000021d40e027006434088
  | 8, 2, 0 => 0x100e28010641a6904400008ed3a81c04190d022000043a81c50020c868110000201c04190685810008000780807010641a1a0440000807b8008320d0d022000043a81c04190d02123000000280e020c83434087001a0080714008320d0440000807010641a1a0423a000180201c04e00c83435000000600807010641a007000100f1514008320d044002de0403808320d0d022000000201c0419069a410e0000010ea070106434087
  | 8, 2, 1 => 0x10400701034343f0440000807010641a11b8822000180201c041906869230000201c0419068583408800001140403808121a0438010a04038641a1a120220003c0201c0419068fc11000001b40807010641a087000100e81010641a08004000300403808320d08822000000c0100e020c83434e00000100e020c834d608700011280701064121a044000089f03808320d0d022000850201c04190d1c411000428100e28010641a088
  | 8, 2, 2 => 0x100e81012681a1a0440000820010641a1a0b8220000403809640d0d0fc110002801c0419068686c088005cc0807010641a1a0440000807010641a08420020000403808320d08dc8110000201c04190486822088000007804038083271043800087503808320d040020000403a04041906868110042801c0419240343408900011280701065601a044000000403808320d16021c00180201c50020c834350000201c041906bdc34088
  | 8, 2, 3 => 0x850010641a1a4238000004038a0320d62821c003b0201c040d0d0fc1100000008320d0d05c6c0870001d36020c83434360440000807010663e0d0d0220000401065640d0d05c11000020083248068682e0880001c04830c83434360440000807ba808320d0d0220000403809c0190486811000000100e020c82410007000100e02068687f74044000003c0201c320d12021c000403809c01951868110000001c040d0d0fc6c087
  | 8, 2, 4 => 0x10ea0701534321a0440007804038081a1a1f8220000403808320d0d0216b0000c2140807010641a1a8000ec08020c83434170440003004038641a1a1202200000021d40e020306810e0003808320d0d3146c088000100e020c834357604400078040380833250682200007010641a1a1b020010000c0100e020c868e2088000100419068682e08204000080741864280d0d022000180201c50020c834110000201c04190686810348
  | 8, 2, 5 => 0x8070120c121a043800087503808321a160220003c02008320d0d05c1100002008320d0d0902e088002280807010641a080040000807010641a111f822000000201c04190d1fc10e000201e9c020c83434088000100e2801064121a044002f00403808320d0d022000950201c041906844110000201c04900c83434088000100e020cddc1a0800400008f83a81c04190d022000001e010ea070106410e00000100e5b010641a087
  | 8, 2, 6 => 0x10ea07010643444044000080714008320d4f0220000403808320d08de8110000201d02020c834aa0880001290020c83434170440000807015e4320d0d022000044a01c04190685411000000100e020c844e208700060087503808321a04400000181e0100e020c835c000403808337706868110000c0100e02a68641a1a8000f0089f03808320d044000082028008320d0d0220000403808320d0d022cf0000201c04190685c10008
  | 8, 2, 7 => 0x214080701064121a0440012a0403808321a38822000950201c50020c834110000201c04190686afc088000f0080740808320d0440004007010641a1a1b02200004038641a1a4f09011000022500e02068687e08800012fa07010641a1a044000780403808320d0b0220000403d2004195906811000000100e190684448087005f00807010641a1a04400000040380832c80d021c017b0201c041906868110000201c04190d278e2088
  | 8, 2, 8 => 0x3808320d0d0d8104080025408070c83434240440000807010641b800d0220003b4501c04190686811000bf8100e020c8343408800010ea07010181a1a044001140403809060d0d0220000701065640d0d0d811000022500419068682e08800011e407010641a1a0440000e020c9201a1a1b022000180201c041906868890000201c04199283422088
  | 9, 0, 0 => 0x201c041906868480881d8100e020c834340880201c041906868104080001c0419068686c0870201c041959034340880201c04192403434088020800e020c834340880201c041910834340880201c0419068698a0880201c041906868100080201c04e80c83434088000100419068682e0870201d36020c834340880201c04830c83434088000100e02068687e087021400e020c83434088
  | 9, 0, 1 => 0x201c0419068693c088000100e020c834220870201c041906868880880c0100e020c83434088000f00807010641a0870201c054d0c83434088428100e020c834340880201c50020c834340880201c04190686810918000100e020c834340870201c04e00c83434088000100e020c834100070201c04190686822088022500e020c834340880201e90020c834340881e0100e020c83434088
  | 9, 0, 2 => 0x450100e020c83434088000100e020c824340870201c04190686810848021d40e020c834340880201d02020c834340880201c04190685834088000600807010641a1a70227c0e020c83434088948100e020c8343408800010ea0701064340870201c04199283434088000100e190686848087000100e020c868e2087000100e28010641a0870201c0419068687e0884a8100e020c83434088
  | 9, 0, 3 => 0x201c0419068682e088
  | 10, 0, 0 => 0x100e020c83434087
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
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
  | 0, 0 => 0xfff00000000000003ffffffc0007e07000000007e000001ff80001c00079e70000000000000000000000000001ffffffff80000000000fffe00000000fc003ffffffc003800000007fff80001ffe0001ffe3fffffffc00000000000ffc000000003cf380000000000000000000
  | 0, 1 => 0x3ffffffc0000000f0007e007fe00001ff81f81f8e381f800fc3f0f0fc0f83803ce0003ff3fff1fc7e7f1c739b7f9e0001e79cfffffffff8e39cdbfcb000000007fffffffe0000001f803803800000003f000000f800000ffffffffe0000000000000000000
  | 0, 2 => 0xfffffffffffffc0000003ffffffffffff1c671999c71ce6dc6580007800380038c00e38e736e00c00000001f800000000000007e000001e79c0380e03038e39cd80c3000003c071c671999c71ce6c061bfff8618c71cc73331c718c91cd207e3fffffffe07fffff801ffff8
  | 0, 3 => 0x1e79c000000003ffc00000000000f3ce7ffffffffffffffffffc00079e7380038c00000e700e00c0003cf39f800000000000007e000000078003f0e0303f0380c00f30000f3ce71c671999c71ce6dc65bf03fe003f003ff00000ffc0fc0e00000001fffffffffffffffffff
  | 0, 4 => 0x1e79cffffffffc0000000000000000000000000000000000000000001e000fc380c0fffe73603cdfffffffe0001ffff8007fff800700000780ffffe0303fff9cdbfff0000000001f800001ffe00000783f000000000000000000ffc00001ffe00001fffe00007fffffffff8
  | 0, 5 => 0xfff0078003f0e0303ffffffc0f300000000000000001fffce6c0003f03fe0000003f000000ffc0000e00000f000701c06071c739b01860000000000000000000000000000000f3ce0000000000000000000000001e0000000000000000000000003cf39ffffc6667fff39b7ffe
  | 0, 6 => 0xfffe1863e38c1cccf8e063278c8ffffffff800000001ffffffffffc00001e000fc00000fff000003c1fffc30c60000000000000000000fff00000000000000003ff0000001f8f031f039f186638fce13c1bb803800000003f000000ffc0000ffffc00c000e038180e38c648061
  | 0, 7 => 0x3f007ff03ff003ffffc00fc0fc7fff0c31ffffffffffffffffffffffc00003ffffffff0000000fffe0003cf39fffffffff1c739b719600000000fffffffffffc0003ffc7007000000007e000001f000001c00001e000fc3f0f0fc0f83803ce000000000001c0007fff39b0006
  | 0, 8 => 0x780e38ce03038e39cdb8cb7fff0c31fffffffffffffffffffff0381e000e03f0c0e38fff6030e0003c001c001c6000007380700600000000000000003fff9cd80000000f0007e0071800001ce01f81800079e73fffc0000fff0000fff0000000000000000000000000000
  | 0, 9 => 0x78003f0fc3c3ffffffc0f3fffffc3ffe3f8fe7e38e3193f9e400079e700e0380c0e00e030030c00000f0007e1c0607e0701801e60001e79c0000e00000039c000030000f3ce0000000000000000000000078003ffff8c00fffe736fffc00000001f800000000000007e00
  | 0, 10 => 0x78003f0fc3c3fff9cd80f3000003c07ffffffffc71ce6c061800079e738e300000e380000e320000000000001c00071c739b00060000000003f000003ffc00000f0000003c001f870181ff1ce6c079bfff8618c000000001c718c91cd3fffffffe000000007ffffff8000
  | 0, 11 => 0xfffff87ffc0f1fcfc0006327f0c8000f3c071c071981c71ce6dc61800079e7000000000e38e73600000003c001f801ff8000073807e060001e79cffff00003ffc0003ffc7e0003ff81ff801fe001ff8007e000079e7071cc73331c718c91cd20003cf39f801c60000073807e06
  | 0, 12 => 0x3f0fc3c000000000007fff0c31ffff8e667ffe3193ffe4000000000003ffff000ffff000ffffc00000001f8000007fe00007fff00000000000003ffffffc000000003c001f87e1e1c71ce6c061800001e000e0380c0e38e736030c00000001ffffffff80000000000
  | 0, 13 => 0xffffffff000000003ffffffc0fffff80000000000000001ff800003fff8618fffffffff1c718c91cd20003c001f801c60000073807e060001e79ce38ce333000000000007e07fc0001ff801ffffe007e07e3fff8618c0000733300018c900020003cf39ffffffffffff39b7ffe
  | 0, 14 => 0xe18631c731cccf8e39cd87348000ffffffff81ffe0000001ffe3fff81f800fc3f0f0fffffff03ce000000000001c00000073800006000fffff0000fffffffc0000003fe07f00070007f800001ff81c01c71c7e07ff03c0f0f03f07c7fc3000000f0007e1f8787e0701801e6
  | 0, 15 => 0x1f81ffc0f03c3c0000003f0c7fff03f001f87e1e1f81f070079c00000003ffffffff0000000fffe0003cf380001c666000739b0006e00e0000fc00fc000003e003f03fe07fc007e007fe00001ff81f81ffff81f800fc3f0f0fffffff03ce0003cf39ffffc6667ff80007ff8
  | 1, 0 => 0x1e79cfffffffff8e39cd80000000f3ce01f870181f81c060079bffc00003fffffffffffffff0001ffe000000000000000000000000fffffffffc00ffc00003ff03f03f007000001f87e1e0001f000001ffffffffffffc0000fff0000fff1fffc0fc1fffff8787ffffffffff
  | 1, 1 => 0x1e000e000e30000039c038037e07fc000000000000000000000000381f800fc3f0f0000000003cffffc30c7fffffffffffffffffff00000000ffffffffc0000003ffc7e07fc007fffffffe001ff81f81ffff800000003f000000f800000fc71c0fc007e1f8787fffc1c01e7
  | 1, 2 => 0xfc00ffc00003ff03f038000f3ce7fc671999c71ce6dfe5bffffffffffffffff00000000001fffff001f801ff807fffffffe070001e79cffffe3003fff9c03fff7fff0c3180000000000000000003f03fe0000000000000000000001fffff001f801ff800007fe07e07
  | 1, 3 => 0xfff1e79ce38ce3333fffffff8cb00000000000000001c71ce6c0003fffffffc0003f000000ffc0000ff81fcf39c719fe6671c7ffb7197fc0ff800ffffffc03fffff03ffffe07fc007e00000000000001f80000079e73ffff8ccce38e736fffc0000000007fe007ffff801f81f8
  | 1, 4 => 0xfffe1fe303f0fcfcff03e3e40f3f007000001f87e1e1f81f070079c00079e738ff38cccfffe736e3edc7fc0ffe07fff87fffffc1f81ffe00e07800380fc303803e0c00c3f1c703f001f800001f8000000783803800000fc3f000fc0f80003cfffffcff9c7f9fe7e7fffffff1f7
  | 1, 5 => 0xfff00000ffff00003ffc0003ffc71ff03ff81f87e1e1f81f070079f8e381f800fc3f0f0fc0f83803cff81ff001fffffffffffffffffff0001e79cfffffffffffffffffff81f8003180398006638e001201a3f03fe003f003ff00000ffc0fc0ffffc30c6000000007ffffff8000
  | 1, 6 => 0xffffffffffffffffc003ff03f038000f3ce00000000000000000003ffffe000000000000000000000000000001c719c66671c739b71961c71f800fc0003c000fc1f1ff007fffffff81f87e1e1f81f070079ffff81f800000000000000000001c71c00000001f8007e07c1c0007
  | 1, 7 => 0xfffe18631c730000071c00007347007000000007e001c71fe6c001c0038618c71cc733300000001cd20003cf39ffffc0607fff0187ffee38e07e003f0fc3c3ffffffc0f38000000000007fffe001fffe001c71c7e07ff0000f0000007c0fc01c71c0fc00001f8000007c000007
  | 1, 8 => 0x1c01f800fc0003c000001f03f007fffffff800000001ffffffe0000000000038e300000e380000e3200003cf39ffffffff800738070060001e79cfc00ffc000039c0380301f803f001f8001e1ffe007e0783fff8618c71cc73331c718c91cd3fffc30c60000000000000000000
  | 1, 9 => 0xff8e07e003f0fc3c3f03ffe00f3fffffc31fe007fe66001ff93f81c00079e73ffffffff000e736000c0000000038e639998e38c648e69e38e07ff03fffc3fff03e0e00fffe0700007fffffffe001ff80001c00079e738e33ffffe38ffffe32fc71c0fc007e1f8787fc7f9f01e7
  | 1, 10 => 0xfffff863fc00ffc00003ff03f03ffff0c31ffff80001ffe3193ffe400079e700000000000000000001fffc30c638e639998000c648e6900000000ffff000038e000038c87fff0ff181f87e1e1f81f070079c00079e73ffffffffffffffffffe00000f0007e000007e0000001e0
  | 1, 11 => 0xfc0ff81ffc0fffc3c003ff03f0ffff8f3ce7ffff1999ffffffffffb8ff81f8c0fcff0f3fc7f83903de0003cf380001ffff800739b0006fffe1863ffff00003ffc0003ffc0000f3ce71c671999fffffffc65b8ff81f800fc3f0f0ffff83f03ce0003cfffc7ffc67ff1c739b71fe
  | 1, 12 => 0x79c03ff00333ffc00d80fc0000f3ce7ffffffffc01c060061bfff8618c01c070301c0180800c3fffc0fc1fffffffffffffff81e70001e79ce38ce33338e39cdb8cb0000f0007e00000000000001f80000079e73fffc0000fffe736fff1f81fff39ff19ffe671c7ffb7f97
  | 1, 13 => 0x7ff03ff003fc00000000fc01f803ff81ff80001ffe000007e3ffffff83ffc3fff0fffffffffce0003cf39fffffffff1c739b7fffe00e0000fc00ffc00003ff03f03f1c703f001f87fffff81fffe079c00001e000e0380c0e00e030030c00000000000000007ff80000000
  | 1, 14 => 0x1e79ce38ce33338e39cdb8cb0000fc0ffe0781e1e07e0f8ff86000079e73fffc0000e380000e32038e3f03ff81e000001f80007e180001e79cfffffffff8e39cdb8cb7ffffc00000000001ffffffe0003ffc0000000000000000000000000003cf3807e1f87870070180186
  | 1, 15 => 0xfffff800fc00ffc00003ff03f03fe07fc007e007fffe001fffff81f8e381ff00ff3f0fcff8f83e03ee0003c039f81e060601f83837e18fc0e0000fc00ffc00003ff00003fff800007ffffffffffffffffffc0000000000000000fffffff0001fffffffe07e1f8787ffffff81e7
  | 2, 0 => 0x1c01f81cfc0c03c300e01f1bf087fff03f001f800001ffe00000783fff8618c000000000000000000000000ffe07fe007ffff801f81f8fc0fff9cfc00ffc00003ff03f03ffff03f000007e000001ff80001ffff8618c0003ffff000ffff000e0003cf39ff19ffe671c7ffb7f97
  | 2, 1 => 0x1e000fc00ffc038e39cdb80301f80000000000001ffe007e000000078003f0038c00fffe736fc0dfffc30c7fffffffffffffffffffe3fe07ff03f0fc3c3fffe0fc0ffffff0c3180000000000000000003fff8618c0000000000018c90003ffe00001f80000007fffffffe00
  | 2, 2 => 0xffffffff000000003fffffffffff1c703f001f87e1e1ffffe7c079fffffffffffff8cccfffe736fffc0003c001fffffffff1c739b7006fffe18631c001cc0000063007008000f3ce7fffffffe00000000000003ffffc0003ffff0000000000ffffffffffffffffff1c739b7196
  | 2, 3 => 0xfffffffffc00000000000003f00000000007ffffffffffffffffffc00000003fffc0000fff0000fff0001fffffffffffff80000007fffe38e07e003f0fc3c3f03e0e00f3f1c703f001fffe1ffffff07e07fc00079e73ffff8cccfffe736fffc0003cf39c719c6667fff39b7196
  | 2, 4 => 0x1e79cffffe333000000000007fff0c3180398e66638e319201a78e3f9ff38ff3fcfcff8ff3ee3ee0003cf39ff1fc7e7f1ff3fbff9ee38e00000000fc000003e000003fe07ffce7ffffffffc71ffedfe5c00078003f003ff00000e700e00dfffc0fc007e1f8787e07c1c01e7
  | 2, 5 => 0xfc0e000003f0fc3c0003ff00003fff80000000000001ffffffe0003fff81f800fc3f0f0fc7f8f903ce00000001fffe007ffff801ffff8fffe18631c731cccc00000000000000f3ce000000001c71ce6c00038e381f83fffffffffc0f83803cffffc30c6000000007ffffffffff
  | 2, 6 => 0xfff1f800fc0003c03ffffffff007fff03f001f87e1e1f81fffe079c00079e738e338cccffffffffffffffc3000380039800e38c648e011c71f81ffc0f03c3c01c0307f0c7ffffc007e007fe00001fffff81ffff8618fffffffff000000000000003cf39fffffffff1c00007190
  | 2, 7 => 0x3f007ff000000003ffc00fc0fc0000f3ce00000000000000000003f0380003f003f000000ffc0fc0e0003cf38000000007fff39b000000000000ffffffffc0000003fff8000f3ce71fff19fffffce7fc7fbf03fe003fffffffffffffc0ffffc01c0f000001f8000007c000007
  | 2, 8 => 0xe38fe7fcffffffffffe3fcfb8fb8000f3ce71c6719980000001c65bffc000038e300000fffffffe321fffffffe0001ff800007fe00007fffe186300000000071c63240000e00fc007e0781e1e0000f81f803fff8618fffffffff00018c900020003cf39fffffffffff80007ff8
  | 2, 9 => 0xe38fe7fcffffff3f3ffffcfbffffe07ffce7ffffff99fffffedfffffe3fff83ffc3fff0fc0fff8ffce00000001fffffffffffffffffffffffffffe38ce3333fffffff8cb7ffffffff1fe7f9f9ff1fe7dc7df8e381f83fffffffffffffffffffc71c0fc1fffff8787fffc1c7fff
  | 2, 10 => 0xff800fc00ffc000000003f03ffc7fffe7ffe7fff9ff1fffdffdc00000003ffffffffe380000e321ffffffffff19ffe671c7ffb7f97fff1e79c000000000000000000071c703f07ffffffffffff071fffc0000000000000000ffffffffffffffffffe0000000000000000000
  | 2, 11 => 0xfffffffffff0fffc3f03ffe3ff3f1c7f3fe0000000000000000000000000003fffc00000000000fff007e00ffe0000000000000000000fff1e79cffffffffffffffff8cb000000007e0781e1e07e0f8ff863fffffffc00000000fff00000001fffffffffffffffffff80007ff8
  | 2, 12 => 0xfffff00000000000000000007ffffffffffffe1e1ffff071ffffffc00003ffffffffffffffffff1ffe3cf38000000007ffffff8000fc0fff9c00000000000000000007fffffff800000000001fffe001ffffffe73fe33ffccfffffffff2ff81ff001f801ff8071c7ffb7e07
  | 2, 13 => 0xfffffffffffffffffffffffc0007ff80000000000000001fffe0003fffffffff003ff00ffffffffc0e38e030063806018180380608e08ffffffffe38c000038e000038c87ff8f000700071801fffffffc01bf03ffe738e338ccce38e736e32dfffff001ffffff807ffffffffff
  | 2, 14 => 0xe38fe7fc03f0fc3c3f03e0e00f3fffffffff00071800001ce01c01800000003fffc0000fffe736fff000000f380718006671c001b0190ff8fffe0ffffffffff03ffe3ff3fe070c000e000e600000318038040000000071cc00001c700001cd1ffffffffffffff807ffffe07fff
  | 2, 15 => 0xffffffffffffffffff03e0e00f3ffffffff800000001c71ce6c0003fffffffffffc0000ffffffffff1f81ff001ffffffff80000000000fffff800fffffffffffffffff03fff8000000000000038e31920003f0079e738e338ccce38fff6e32c0003c001ffffffff80073807006
  | 3, 0 => 0x1ffe3cf39c719c66671c739b7196
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff08208492549557ffffffd2007e07504036487ea00493ff80da9ffffffffe492a4aaa924842492b9249228a5ffffffffa49294d8000fffea2886db5fd557ffffffdb53a4922492ffff92001ffe5281ffefffffffff692b6faab6dffe4dab84927cf390411044441042124114
  | 0, 1 => 0x24908208492549557beffffd2001201f040764877a00493ff81da9f8e389f809fc3f0f0fc0f83827ce4927ff3fe71dc76771c739b799efedfffdefffffffffbeffffffdbed26ae297fffffffedb6f7b7fa8f803882009243f000240f800254fffffffff249525554924212495c
  | 0, 2 => 0xf7df7b6dab6aa80000002dfffffffffff9e779ddde79ce6de778924f8a2386138c44e38e736e10c9248924bfdb448005b694a07ffb2493e79ce38ce33338e39cdb8cb1249d3cc71c671999c71ce6cc61b6db0618c71cc73331c718c91cd207e2beff26de057fedb001fc958
  | 0, 3 => 0x6db3e79ccb2d82223ffeb59328a1249f3ce77def7bbbdf7ffffdedc924f9e738a238c88a28e724e32cd92fdf39fd314c44534d6b27fb76db6a7a827f0e4303f93b0d09f39249f3ce71c671999c71ce6dc65bf03fe203f243ff00249ffc0fd4e00000000db6adaaab6dbdedb6a3
  | 0, 4 => 0xb6dbf7defffffffff2cb5afe08a6db6aebbc9254955524800012561b6da9ea1bfd794c4fffef766fcf6db76db40001b7ff8006b5f80046db6efadffffe5313fffbddbfffa492009037fa92001ffe5280df8ff002000120012500249ffc04801ffe9965bfffedaaaffffffffffb
  | 0, 5 => 0xfff6a7a86ff5ed757ffffffdbf3b6d841042492a0889fffdeec9003f03fe203f243ff00249ffc0fd4e49254f10c709c26271c739b318692491452db6fdbffd2494a6c00036dbf7dec9254111124908492570924a9e200802008082084240208db6fdf7bffffce667fff7bb7fff
  | 0, 6 => 0x92485146e38c38ccf8e0c6278c936db75d68000000016db5ac9fffdb6da9ea1bfd69080fffad646fcfb6d830c62084211108200000848fff08208492549557ffffffd20013b1f071f071f186671dce13c33b80388201b243f500249fbc06d4fb6d800c018e238988e38c648661
  | 0, 7 => 0x3f0077f036f003ff6d800fc0ac6db60c31befbbeeeefbef7b6fbafffc2082092409000924842425476db7efbdfffffffff5d7bdff196db6d5d77fffffffffffdef6fffdf407104036487e000493f280da9c82089e009ec3b0d0ec0f838274edb6d4510db6bca227fff7bb36a7
  | 0, 8 => 0x2492e78ce38ce13138e39cdb8cb0000000036dab6aaadb6f7b6da8ff27a9e21be53f5c4e79fff66f4e4807c101c101c60010473807086fff08208492549557ffffffd2003603f4407e4873800493de81fa9ffffffffffffedaaafffad64fffe9248924b2494000049200004958
  | 0, 9 => 0x2492a7886fb5ed757beffffdbd3edb6ac3bce3d8f67638e319339e4924f9e728e2388c8e20e434a32cc30c4f404fe1c8607e0741813e72493e79ce288e32228a39c938cb5b6dfbef49254955504108490451b6dfaeb7ffff9c44fffef76fffe90089001f920480012494a07ea3
  | 0, 10 => 0xfffea7e86ff5fd7d7ffffffdbf3db6ddbed7ffffffffd75ef7ec618924f9e738e328888e38a524e32c49254510c309c22271c739b308649244925ffff24003ffca503ffdb2cb53d433fa72989ff1de6ccf9d249020840000000014508401cd3ffffffffb6dfb7fffffffffed5c
  | 0, 11 => 0x92495857900a1acec000422640c1249f3c471c271989c71ce6dc618924f9e730c330ccce38e736c229f81ff101f921ff80124ffe07ea76db7efbdffffa6223ffeb593ffffe0042bba52524b54493ff809560924f9e7238e639998e39ced8e6adb6fdf7bfdb5ce445b6f7b27fff
  | 0, 12 => 0x92491452ffffffffd2494a6c0006db62cb3ffff9e667ffe7393ffed2491249649292555924529b92b1fffd4510d921fa805b6fff236a7fff4cb2ddb6f49557fffffff6ac5b6d53e437fafebebd75ef7ec619b25a9e21be5394c4e79ef766f4fb6dabaefffffffffedb294dc958
  | 0, 13 => 0x25b2a3ad00000000249210900ae7ff84104240024a016dbffc890036db471cfffffffff5d75adb1cd2db6fd511f921ce005b6f7b27ea72493e79ce38ce33330c318da08a7e07fc404892c94aa92508372012492041080000633300010890001fffffffffffffffffffffffffff
  | 0, 14 => 0x249c9a6b55565599b8e39cd95348000aebbc9250155400000012563fffa9fa1bfd7f5f5fffffff6fced80d4100d921ca00124f7a036a7492b34d2492592aabffca5012027e07f04076487fa00493ff81da9c71c7607f603c0f0f03f07c7d831c71c4fc04fe1f8787e07c1c13e7
  | 0, 15 => 0x15817900a02828000000240c7fff53f413f87e1e1fc9f8784f9e4924514bffffffff492529b254649274d3000018666000631b0004e80e6880fc90fc000927e503f53fe97fcd2ff6d7fe016dbff81fffffffbbfb7fffff5f5ffffffffffedb6fdf7bffffce667fff7bb7fff
  | 1, 0 => 0xb6dbf7defffffffffaebdeff08a36dbf7dedbfd73191fc9d8696fffffe6596bfffffffffffffff4801ffe104100000000049242120000fffffffffedaffeaadb7ff93ffff107126013f87e1e0d81f0304a9ffffffffffffedaaafffad64fffffffddfdbfffffafafffffffffff
  | 1, 1 => 0x2493e288e080e30028a39c938437f27fe6949254955400108012010003897809b42d0a0000000027ce92481042db6adaaabefbdedbeeb924d5d77ffffffffd2494a6edfdff27fe697fffffffedb7ffb7fa9ffffa8a209243f000b64fc24254fd75c4fc0dfebf8787fffcbc37e7
  | 1, 2 => 0x6c906d400925ef01b51b64bf7ce7fce73999cf3deedfedfffffffffffffffffdb6d6bf92b9fffff511fb6bffaaffffffffea76db7efbdffffe7223fffbd93fffedb68e39c9254955420800002123f03fe20240024a0000084009009fffff511f921ff805b6fff27ea7
  | 1, 3 => 0xfff3e79cebadeb777fffffffacb12484104208220889c71ce6c8003fffffffffb6bffaab6dffe4fffff93fcf39df39fee673cfffb77b7fd2ff9a5ffffffc03fffff03ffffe07fc407e485b4004935a81fa9c925fbef7df7b9ccce38e736f7fe00000000024a002aa49000d8000
  | 1, 4 => 0xf3ce37e227f0fcfcff03e2e49f3f007104012d87e0a0d81f0304a9db6df9ef3bff79cccfffef76efefc7fc4ffe4ffff87fffb7c1f93ffe08e27802790fc303903e0c09d3f1c713f013f85a141f8150404f9f843886809fc3f000fc0f80027cfffffcff9dffbfefeffffffff7f7
  | 1, 5 => 0xfff4cb2dffff24003ffeb593ffdf1ff13ff93fd7e1f5fc9f0784fffaeb9bf96dfebf0f0fe4f838b7fff81ff101fb6bffaab6dffedfea76db7efbdffffef777ffffffffff81b0003180318006630c00120123fdbff7dffb6bffaab6dffc0fffffff934d6b2ceb3bbfffffffac48
  | 1, 6 => 0xfffffffffffffffffffffffffffb64bf7ce49044111104108492453ffffea2240024a009248424900800000000c308c22230c318930821c71d808d80503c140fc1f1f6007fffffffdbfd7f5f5fc9f8796ffffffa9fa0090240a092484240289c71c45004b61f8287e07c1c12a7
  | 1, 7 => 0xdb6c18631c731488871c2100734f24f514432ca7e889cf1fe6cca9c0030618c51485222000000014d2db6fdf7bffffcc647fff6ba7fffe38e27e06ff5fd7d7f6fefedbf380000000000024aaa000a536000071c7607f60280f0a02d07c4d831c71c4fc04da1f8505a07c1013e7
  | 1, 8 => 0x1c01d800d80003c000241f0360036db75d68000000016db5ac9b570000104138e308000e382100e3256db7efbdfffffffff5d7bdff196b6dbf7defedaffeaa8a3de938cb01f803b401b2801ebb6c007e05024920410830c473330c318c90c43b6d8b2cf2494211149200004958
  | 1, 9 => 0xff8ea7e06ff0fd7c3f27ffe1bf3ff27fc617e487fe66493ff93fa9edb6edb6bffffffff492d6bf000800000000186218888618c648621e38e27f727fafc3ebf03e0e09ffff27da697fffffffedb7ffb6da9c924f9e738e33addde38f7bfe32dcf3d4fd0cfe9fa7a7fc7f9f33e7
  | 1, 10 => 0xff6ff8e3fcd2ffc88d37ff03f77a4922492ffff92001ffe5281ffec924e9a600002088800084240009249830c628a4399980008448a6900004104ffff24003ae884038c97df71ff19bf97e5e5f89f0706fbedb6fdf7bffffffffefbffffef6ec30c4f404fe148407e0541013e7
  | 1, 11 => 0xfc0ff897fc9affc28927ff03f5ffffbf7defffff7bbbfffffffffff8fb89f8c9fcff0f3fc6f83927df6db76db40001b7ff8006b5f8004db6c5967ffff3488bffca503ffd9249f3ce75d6f5bbbdf7ffffd65b8ff89fa09fd7f0f5ff6f83f27ce4927cfffc79dc67771c739b71de
  | 1, 12 => 0x1b0073d036f003336d800d80ac5b6dfbef7ffffffffd65ed7f465b6db0618c51c872321c4180814d3ffff6ff5fffffffffffffffb7e7fffffffff3cef3bbbcf39cdbcef3603f4407e48530004935a81fa9db6dfbef7ffff9cccfffef76fffff93fff39ff39ffe673cfffb7fb7
  | 1, 13 => 0x577024a002a800000000ac01f803bf81b780155b6c00480563ffffffa3ffd7fff5fffffffffce4927cf39cf39ce6671c739b73b7e00e20806c90fd400927ef01b53f1c713f013f87ebebf81f5764f9c924a9e208e0380c0e20e434230c92400000924a00007ff94a02400
  | 1, 14 => 0x6db7efbdf3cee3333cf39cdbcef0000ac0bec0781e1e0360787b062db6fdf7bfffedaaaebaa524e32c38e3b03fb01e050501f82a26c18fffffffffffffffffefbdeffcef7ffffd446c92edeabfffffffb013ffd32cb649280000924842492b16db7efbd6ff5fd7d7507a1e5196
  | 1, 15 => 0xfffffbadfedaffc02db7ff93ffffe07fc407e487feaa493ffb7fa9f8e789ff09ff3f0fcff0f83e27ee1863903bb01e060601f83a36c18fc0fb080fc90ffc00927ff01b53fff8410436dab6aabffffffeda8c00000001249525556db7bdb4801fffffffffffffffffffffffffff
  | 2, 0 => 0x1c11d81cd80c03c300e41f1b6087fff53f437fada141fff5ac8df9e49204108000042220000000000000000aee06de007fa49000d8158fc9fff9cfe98ffe229a7ff93fdbffff53f437687eb416dbffc8df9e4920410800016777000529b00004927cf39df39dee673cfffb77b7
  | 2, 1 => 0xb6dbf288fdb5ffd57aebdeff84301f801040092800abb6c007e0001b6dfaa23f6d79c44fffef76fd4f24902084db6afbbbb6dbdedb6a3e3be27ed27f0fc3c3f93e0f09ffa492041080000000020800002120000000000000000000000000001ffe99411fb6adaaaffffffffea3
  | 2, 2 => 0x2492a288000000000926b591b53f7df53f437fafe9e9ffffefcdf9fffffffffffffdeeefffef76ffff6db7edb5fffffffff5d7bdff086db6c18631c521cc885146300734fffffffffffffffffb6dad7f2570002cd34800024aaa00000000009fffffffffffffffffdf7bdff9de
  | 2, 3 => 0xfffffffffedab6aaadb6b593fffa4922492ffffb6aabffef7b7ffec00000001b6d490006db29406d46001669a449216d55000000012a7fbef7ff7b7fafebebf93e0e2dfff1c713f013fafe1ebfa5f0764f9c924f9e73bef79cccefbef76ef6edb67cf39d75bc6667fff7bb7596
  | 2, 4 => 0x6db7efbdffffe73336db18da4ae49b4083180318c66630c211201239e7f9ff39ff3fcfcff8ff3ee7ee4927cf39d71bc6e6f1df3fbf596e38e22802490fc002d03e080953ff6fffef7ffffffffdf7fffffeded02fc203f243ff00208f780e10dfffddfdb6ff5f8787f27e1e5bff
  | 2, 5 => 0xfe4ea4c06ff5fd7d5b6fff6db53fffeefbfedb7edffffffffffb563efb89f80bfc7f1f1fc7f8f92fce9248924bfffe482afff94adfffbdb6c18631c731cccc61842244245b6dfbef6db7edfffd75ef7f8453cf3cdfcbfffffffffd2fabb27ce92481042000000001a694a03eeb
  | 2, 6 => 0xfff1da08d9254bd57fffffff6007bef53f413f87ebebf81fd7e4f9c924f9e738e338ccce79ef76ef6fb6d83000386239888e38c648e2118615817980b02c2c01c030660c7f6ffd447e487feaa493fffffa9f6db471cfffffffff596529b10916db7efbdfffffffff5d7bdff196
  | 2, 7 => 0x1b0032d00000000249000900ac36d9f3ce41044111124908490453f03ba203f243f500249ffc0fd4edb6fdf7bb6df86667fff7bb6d5c0000000024902400000000009519249f3ce71d6f19bbd75ce7fc65bfdbff7dffffffffffffffdbffffc11c4f004d21f8405207c1013a7
  | 2, 8 => 0xf7dff7feffffffffffebfeff9fb8001b2ca5144511100000001465bffc30c33aeb5a555fffffffeb256db76db40001b7d50006b520004db6c1863186318ccc71c63246240e20ec096c0781e1e0360f87b0024924514bffffffff492529b0001fffffffffffffffffffffffffff
  | 2, 9 => 0xefbfeffdffffff3f3ffffdfbffffedfffdefffffff99fffffedfffffe3fff83ffc3fff0fc9fff8ffcf249228a5ffffffffb6dbdedb6a3fffffffffbeffbffffffffffeef7ffffffffbff7fdfdff9fe7defff8e389f81bfd7f5f5fdbfbfb6fcfd75cdfcbfffff8787fffcbc7fff
  | 2, 10 => 0xf7880b490b68000000002d53ffcffffe7ffe7fff9ff3fffdffde4925555bffffffffeba739be325ffffffffffbdfff77befffb7ffffff3e79c820882222492109208a7df7bffbfffffffffffff7f7fffc000000000000000024929406d476db76db40001255500042120004
  | 2, 11 => 0xfffffffffffafffebfb7fff3ffff3cff3fe4124491512410849055000112496db6890000000000b7f607e00efe0494005549200120158fffbf7deffffffffffffffffacb00000000240280a0a03607869003ffffffff6dbe4aaafffad64dab9fffffffffffffffffffffffffff
  | 2, 12 => 0xf7df7924a92aa800000024ae7fffffffffffff5f5ffffaf9fffffff77dffffffffffffffffffff7ffe7cf39965b96eefffffffe514fc9fff9c920892a22082109248a1249514400000000000108480013fffffe73fef7ffddfffffffff6ff93ff511fb29ffa273cfffb7ea7
  | 2, 13 => 0xffffffffffffffffffffffff6ae5b684104000024aaa001ad7e0003ffffffffffffffffffffffffffe30c030063006018180380608c08fffffffff3ceb2aabcf29493cef7ff9f14474d2f5aabfffffffd21bf27ffe73ce33cecce38e736f32dfffff75bffffffaafffffffffff
  | 2, 14 => 0xe79fe7fca7f8fe3e3f83f0f29fbfffffffff96579d55659ce49e779b6d32cb7fffd9444fffef76fff601200e3806180066618001b0110ffcffff2ffffffffff6fffefff3ec060c000e080e600082318038852490208471cc10001c708401cd3ffffffffffffffd57fffff27fff
  | 2, 15 => 0xffffffffffffffffffdbfafedffffffffffe9a769ddde79ce6da573ffffffffffffffffffffffffffffc9ff9a5ffffffffa496b4dc804fffffedafffffffffffffffff53edb0000004108422238e31921003f24f9e73ae33adcce79fff6eb2d6c97e9a5ffffffffb4d7bcdf086
  | 3, 0 => 0x1ffe7cf39c719c66679e739b7196
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 385 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 385 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 385 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 385 then wireAt i else 0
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
  | 6 => 90
  | 7 => 816
  | 8 => 662
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xb89c1280b863d9fab73efa59b46c44ecb37880a1b0dcc4a7ae39ff0eabcfb35ea7b41aaea48c99efa237fcb6a1d4b87c97d1c7b4936abecc904a4e398b93965a8149cd7e7ba76f88782e60ae75dd18ce75a916b57216674f6adde75e6a73e51968f9e9a564f4dabc636380146288d05c5f7eae535e29367e58711eec545b2b1a4ea1128a4ca6193549f74f804877f9ed45ca55a940bcfef83a169e9639bfcaf535d77237335b830f3079c1d22f044c5f273b1348259ff8f224a89ec02260eead21e4e0ab20e3e272207173c11de258bd1c8c1b951c478a001b6400ec18fa12091737071517261e40131ee0070f92e9b20bfac426081b36f308032f1803d63541
  | 6, 1 => 0xffab988bfb4b04daf71e0b03f6606554f231b960ef73d456e4975937e48e3903e403a6d2dc1f38eddc19fe4cdb656d4bd8df1580d74473b0d705f1a1d0d3abc3ceabd93dcd6d25c8ccc098bec7cd16c0c6c10082c6260684c33dede6bc90d3d1bbd04defba47d7b3
  | 7, 0 => 0x1297dbf8124f981e12373fbc120d0f3e1164664f10a7b39f1090d493105fae6e0f6354fd0f3ad1d20e4a5e270e02eb100dcbec5d0dac57240da73adf0d69f8b30d2eb4f20cf472090cf334f70c51f0e90a5bf8ed099da5100990f8f609882cc4097a4108093852f109380fd4091783d608c63b20080ed28007c4f17b07682a9a074f5184072f7f9a0703f3cf06e1b52406702c4b05adbcb60531292b04c274a204bc7839046c56c704311bd20402e11603b4ae7b03afe778030285c302f837d302d6b5970285c8da0217f6ea01f65bcb01dfc60501c0a2e70184448501701e9d01520e14012c01f600fcbcf600e3454100ddacaa00c98b4100a5aff200957acb
  | 7, 1 => 0x24b2ba8123f41423239816802372d72e236cd5f92334551f231151c222ee6797228d49a222776461226f8be6220049b521418647213c928e20ec95f42086e9f0203fc949200418631ff036351fdd55ed1f83d1e61f714bb31f545e271f4709081ef246871ec5cdd51ebb6f221e9c7e4d1d29b4671cf51ab41c6a61181c4519d01bf5e1041bcad3701b8667f21b7ea7731b7c88eb1aeea2231a3b5f2419f69888199b8946194a850619011df918fcba9018f6745818ee90b718b82046188ddd57185335d217bf34b4179eadf2170c0ba61677a176165c2d7e15f90cac15bdb96715323cde14cb53df14b6dbab14415da413b0aa69137d159a1347375a130cb9c8
  | 7, 2 => 0x37ffac033782deef375008ca36e9b4de36e3b34d36c9134d35d77e8e353188ad35001e8d34fd8f9434b1ebf234a6bbf3346607f833c8214233a2557d338d7ef4335a973e330fd5ca32f7a62632607e9c31fd01b231aa84b73171993f30f3381a30e893b330d324b630be63353084f21b30166e862f8b44352f30353c2f2ce4cc2f296df12eeb9d9e2e31ebd12e2af0ab2df7d7e62dc2b55f2db8c1c32d5eedfb2d3c4e342d0125432cbf2b5e2c8ec7e42c3751c52bb7946e2b2ee6b12aff62512ad8a0572a9d141729e348752931c02928f77bf628b5cf0b28ab0abf28a985ec279266f9278bc27426bde4b62604191425fbf88525b64e9e25165e1b24dc2bde
  | 7, 3 => 0x4e04851c4ddd2f934d8ff10f4d51dbb64d3e1ed84cc975b84cafc42b4c87408b4c76caea4c3be6884bda97b44bb054c54b9d19a84b49022a4b1ddb444b032b994ad77a584a50ca2949f3b1cf49d14abc49c3ddf9498803884841fa0347f283fa4763d51246401453461ee80046168c2a45c7f05645c6b7f8459003fa449cab7f443f9e3a443990f343c3903843c02be14345535f42d14849425b2d46421dfd1941c9edef41551bd74128b858406ff8b64062af313ffaff393f674cd43f61959f3f0028873ea6761b3e06d4c33da1925e3d6d90453d1524cf3b54e5a03ad32eb03a12801f399a680e399419c3395d73d239566fbc393e2975386fe1ce38460891
  | 7, 4 => 0x6309a56b62ccf2c4629bae85628166f96201cc4d61cd611161c4ca096143415060fd27c860674cdf5fe8db155fd8f5d75fb94ce95e5e75555e21f32a5dd4e3c05d81b6995d6411ef5d2738d75d1647795ccf3d1d5c64ed535c4423e25c3a53085c19f3645c09abb45bc1c96e5bbbe13e5b2b97465a659f515a53194659a76ea158a2434658952d38585f81d556d087e556996fef562127cf562077c355e5f96d5565e3aa5517ad0b54efd2e654ac180854aaae38548979ee5431929654096d6653da855c539de95c535ab97552ffcd5b52d7e4e85258715f51bceae6511fbe8b506bb8a3505c8c79500498bf4f9b58fd4f9ad1f84f794c924f27baa24e04f615
  | 7, 5 => 0x782763937814fb147752afe977210dc976f5b2c976abe47e765476527618654275b65fd375997a1073dafdd97332ee9472d6cc9f72ba791d72b66a127289c4427282524b725cb8017203e08171e382527188c43a70c409cc709007b370833a4e70570559705255ab6fea429c6f61bd9c6eabc5f96e7d88a06e2fbe2a6e295eb96df680d76def1a866da735336d6340dd6cf2899a6cd6c8606c8448876bdbbe3f6b828e3b6b7f01cc6b181bb96af397156a5d6d8d69fd81c769cebe9e68ba7f13683c854e680b800c679e9220679d2e7c67887f6667506bad662ec6246602c52a65f834e6655ad6176522b22b64e7d4c564dca5dc64b2fce3647e4f7463e0daa3
  | 7, 6 => 0x8a222c1b89da4aa789a8159289a49466898c180c890870db88de689b881bae09880948ff87e6404787d9d223873f709d86edd94586a4b7d68698f625869476eb868e9052867a875885c575298575eea3856969d585416ee385325e8684b54a5f84b352ac848f9194847892e484677fe984554d6183fff40483d55b4e83b5fb24836a57f882c4879382bdd06b82af60f182483f678159c9f08100254080b0623380ae20f780980f6f806297bd8028538a800a23d0800163fe7fefb15a7f7740317f1aac2e7f16c98d7ebd748f7e36f1407d8aee9c7d87add67d2cd0197c6b15987b9f24317b4e07a07b22aca079fe75a079a807f878ef5fed78e6f50e787d4dbb
  | 7, 7 => 0xa1bba7cca13bc272a11191f4a0d8e4b19fd19a899f473ef19ee33ce79ecddde99e2165459d94ea5e9d693aad9d46d0fb9d3b690a9d2587949d1eedb49cf080119cc227399cb2a2349b680f909ad50d409a71029c9a5a1d339a552cae9a2a8d2f9a1ae87b99d39a8b993fbe5398e9397c98d1428798b8596998935c5e9886f9ef97b27a7e97acbdb1974973f597457b0a973bf67297033c9d96e4dc7b969ecea0952370f794a40e899401c94a93da54a19329b468913b18399113a2ba90faa972906cc8fd8ff1716e8f6d02cd8f2bb52c8ef38f198eac1c1c8df3f5888deb1aab8d6196138d289ce68be79df08b7973b78b4205528b02c9b08b00c48f8a6c67b3
  | 7, 8 => 0xb398956eb35d4953b34acaf8b30c7f63b2de4f3db2496974b1bad7c1b1a96937b17be717b1575fe5b12b8a76b07fffe4afe2b6a0afbc9eafafa095e0af91e392af586127af52cb6aaf30a67baec6dd05ae5f719fae57ae2cae46bcf3adf88a58ac5bd2c7ac2d09c9ac013418abd1ae2faba21d90ab739c09aafa63baaacff15eaa1d5a1ca9cf8fa6a951a90da93fb1fca89574a1a890d603a84df81ca84c7657a833c942a7e08a16a7d3d57ba75ba966a6eefa16a6b6a45ca6971700a696b787a668c145a637c91aa628c0c7a5b7b460a5b70c88a5577d20a53e5d47a4e4364da4dddfcfa48c7509a488fc3ea454e127a30fcab5a269bdb0a20951b7a1eeb564
  | 7, 9 => 0xc6ac3bd8c5d24de4c5aec93ec47709d4c45d8fa7c43ee5bfc43be9b6c33a5035c30144a4c3013315c2cd0c77c28f7a3bc219e298c1ef4465c1c6a856c1ae50e5c1609695c124028bc11c134cc0c41093c0a0095bc047c27ec03691f8c00c683dbff9f808be874e86bde778f5bdb64b1ebd8f8998bd816734bd339cbebcb49530bbc864ccbb45ae94bb3418a8bb08f23eba1b9cc9ba1050b3b95c4acbb918c9e5b8f1c043b89f86c5b88be143b846c6edb8326cf4b80c26fcb7ae08a2b78e6097b777c4cfb7599c14b754e947b745e89db73af671b7071ed1b6fad843b678c9cab5c738d6b5a4d64fb5663557b51290e2b4c678f3b3e83fc9b3d4c4eeb399a7cc
  | 7, 10 => 0xdae8fa02da9b2f8cda79ad23da1b9afdda117184d969bdaed92f797bd8fdc39bd8c55910d8c02ba6d8726130d860e58bd79fc674d72631afd654ba97d633f60ad600bbaed5723b89d4faffb6d4f9c91cd46a395dd3e96be5d39c51fed39206b0d2b1965ad28a48fcd227c0c0d2218c4dd1d3c1d7d1b7c9a9d140bed0d10cbcb7d02833bad008803ed001ffc4cfd87c68cfd519a2cf765337cf1008b0ceb9b6ddce9ae0cdce85770ace849c83ce46616dce143b7dcdf784aecd955fcccd7830fccd679067cd3d5fe9ccf611f9ccf4def1cc3ce952ca82e4d1ca3cff01ca100e84c9e741a6c992ca3bc96865f5c8b49109c8894cafc861f688c8113e97c7e7bd47
  | 7, 11 => 0xee95e064ee573222ece089b5ecdf4bdaecd6a87fecd489f7eca9b022ec8f77e9ec86bf81ec296628ebfb998aebc13645ebba8284ebadf43beb693e5beb5b6847eb1bcae4ea86bbddea5ac554ea43a18ae9dfdecfe98525dfe85339ade83af8b5e7e61875e6f73c5ce618b202e5fce83be53031e4e4d7559fe4cb9d88e485ba91e40dfedee4002b32e3f14ce3e3e2b5b8e3d9d697e3ba8fd6e2e25028e270f368e2409462e1693461e13cfe9de11b01c6e0c3e70de01c9ac7df7e4a35df75648adf752a01df5e8ecfdeea97d0dec90c15debad3e1de4894d4dda7b50cdd6ea5dadd375138dca9fd68dc9f5b07dc71d6f2dc40dd8fdbef145fdb640746db126aab
  | 7, 12 => 0xffa51c9eff8e117aff5e4a71fea131e0fe49696bfe172c6afdc961f4fd9c6aa0fd0006f6fcef2995fca4eae2fc792c06fbc92630fbb3eaeffb70e3a1faa06856fa4d8e88fa034d49f9deadd5f9dc8960f9b12052f905cab7f7f01294f7410804f6819ca5f66e5f27f62094b1f5fe56ccf59009adf55246cef52985d6f494a606f48dc47df4216b0bf3c280c9f35e7998f26ec657f1f919cef1750b6bf0c94cbff0b3b958f05a6807f042d506efd70c9eef08c131eeefc172eece64ceee9f484b
  | 8, 0 => 0x165c071915d5932115c9f8f41526407d144d75e413d5d67113753dcd13741cbf136fccfe12afea6012859ef012621fea121250461203cd3d11f56dd811f2fca411984aaf1148f4dd10fb98ac10bf01891082a12f0f3fa5900e6e27760e0eabe20e0815b50dd52f760dcb36fc0d82bce40c5d09e50c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a39349c09de22d109d68ccf09b19a3509362f25091c8009090539cd0833f08107db97c8078c2302068a022606507192060e483705dedabf0542e9eb053879fc04d926380449746d03b7b653039fa6b503976f44025d084f01dbcf080163536b011ae94c00e490f200e34df10028e6e600274461
  | 8, 1 => 0x30be633530290db42efa42272eaf12402eada9342e5ad0f42e4d59812dc2dfc42dbc729b2d85324f2d0125432c76797b2c54b4db2c07c3d52b6edaf12b1fd4852af013f42a709c152a23fcd82a134ad929c14690299e18fb298a64c92946da2728c93b4a281f543527dc96a027b71d7426404a902603f20d24ebbc022406283b23c8f7f1237cdf752374e4992337f35b22e9472922a83ace227957f7211ed878209f67771f233dd11f1de2f31e4a28f41dedaf2f1d29cf891c726da01c4f9d401c21cf931b5837d81b23c1681aea0a4d1a80a4a91a0a90471a017ca419d9378519cec221194af0fa191da051179e92531795e8971783eafc168f19c1166637bb
  | 8, 2 => 0x45189047451304ac44fac76444bce07c43ce3f714328eb0143007ac44273a13c426ce24241bedf3841a5e6104157e95441579f7d4127055140fbaa5140e84f8e40c7e70740c24e17404bf1993ff68f7c3f96d4a93f6bf1183f465bba3f3c68383f2081f13ef803273e95daab3dd5d1c13d5b38783d4653de3d421e443cecc7523c82caf53c7335f03c72e43a3c5a87423c1a0eb13b7a38d33ad1ad2e3a93fdb63a5d6d8d3958a0f3394fb8b438e13390378e462f375cae6737599ab23739210536c21e2336b8da2f367490733665029135758c3a353ad8eb351f4ba53517af4534f24128343d60ba32fc606631e4c1ee31cd2cc231caa44b3157935130f8a768
  | 8, 3 => 0x61aab76f619d587e615fcb71615cecf961437d3a611f4c9560e2837260b4fdac5dfdfb1f5df314645cd9d4965ccd19515c2d31435b642e405ab1743c5a04d7e2595bcad858d9d417586cdc5d5863acf85843cc145709eed657071c3856f6dacc56d70d6f56cab36256be7b5a55eec6f455ca6f1f5566f34b54faa4b654acda4053af9a6d53a138d5536d36bc53580fea53064a7252d9dbb35288adbf5259d3f651e8ca485169f3c25146eedb50a5f51e4f8c4ec84f47666b4d654bd94d1f0d0a4b7de2204b1a6c944a65ae6f4999d4f848f2133348c49ed047e83f48479eb2bf475dbbe84750e8494747e7a84732c7a14719203d46710d20462e36a1455186bb
  | 8, 4 => 0x7646b1b37610422375835276757c98e9757993917506df3b74a06e04748f851c744b2fc673f5bfea73ce2ab6731551ac730253f4723112c271e3484c716e180b712eded371246430709f29e06ffb47d66ffad12e6ff842d26fe334a96fdeeb236ecbe70b6e9f6f316def14606dc9ac696dbc6b376d7021b16ce1db266ccba2d86c6fb5386be59fe46ba28d866b6945db69f7689d6992b6f76990f250696c7d4d694327da6905f1de68cac957687be4eb686b79bd67fd978d6673a3f36633c4bb661c891c65bf9eef65a9e554658d4dec6589e6d0657e3cb1653f8376650d018564fe0ced649c97a1640b0b2163e0daa362e4a824623d59bb61ef8f4561ba2ea6
  | 8, 5 => 0x8e6174548e2c693f8dbb17a38d7050208cf9d90f8cf5db518cac0e998ca08ee28c564a1f8bfe1f158b313f378a80765f8a5c00318a4c211087d44ae6878bfb7786ca8c49867a875885e9baae85618e778552cf1785096e75848e7339847d64f584515c6283a7510f83a2a3aa8335bccb82f60cfb82bdd06b8245fc6c81a96b4a81825f1681544ac5813494a080f86743805cdfa17fd0a08c7f4e6f717eb1fcf27e66cd0b7e1902957df89e587d7af2fe7c64df8a7c5b23ec7c5139427c493b477bf5a68f7be7163e7ba151157b9511f57b71e4607b34b1e67a7d51517a73dcc57a55ec8978bbf1df789c2ad67761408c775fe21d76f5200b76ce8273769239d8
  | 8, 6 => 0xa9dcb0daa9167427a87d0737a81cf1a1a7da70eca7b45779a787170ba7451c10a6132c8fa477a994a4219285a3bc95ada31aba40a250b03aa1f93924a0d911b6a0580e3aa02f27be9f9d36f59f665d639ea809f79e80c2f39e7fde839e6b37349e2ebeaa9ddc40279d99e6009d7dd3be9d74f3089c2db8489b53d3019af4a6149ac5a49b9a6fb15599e605dd99a889eb9953801d988a940b9838f144971576b396d0746a96c7ac3d96bfd52d95f6170295dafd7595beaa3695a5e4029575775e94ba15be946101d894354ce09422854893ed392e936e5d7d92e93b1e92e0a5cc92b76c1d9292db56924c0e449222e77090e558af90bdf7529052b6638e8a7246
  | 8, 7 => 0xc397ce49c2f82f95c2838668c25b793ec24ca125c24a4dcbc1c7c6d9c188a4c0c13ca045c0b1d38bbffa6377bf932072bf203be4bf043721beaa9bedbe9151c1be46a967be33af47be137c31bd29a123bcb2b5c1bca76cc7bc493651bbec2fc5bba1d803bb73ec4ebb314856baf6b536bac7e909ba6412eaba1050b3b95c4acbb94a71c2b91526ddb8fca74cb8d96746b8c5c946b6c6f64cb5f3d32ab54ee1f2b5416367b3a73663b398956eb36f1e86b359fd8cb2f317fab1c03c6db1835a13b0ba412eb02a5e0aaec60e88ae97cbcaadeac070adb40031ad59fbe6ad2b887fad0ecbffac905a35aba72f48ab8343f3ab2c30bbaa8f5ebaaa83b7faaa179779
  | 8, 8 => 0xdec9a6b6de2301cdddcd7784dcae7700dc63cb42dc11c6f9db9620ccdb22e5a3da3bba91d9ce1a0cd980a4dad8a178c2d8a058a1d85ec19bd7202886d70629ebd64c5e49d5a17579d58cc4afd5785759d56e1b5dd553ab03d4950c5cd3360f72d2e7ae7fd2cc32a8d20732cdd18f0176d170931fd12c9509d0cad57cd0a58c92cf539ec1cf2bfc21cee4c0d7ceb0de56cdfdc547cd1d64afcd087d4bccb1442eccaea0ebcbf8a2e1cb56f0a8cb4cccc0caff024acaea6e3dcad798a1ca247a61c89dcc01c88e04d1c8056c20c7ca2bc0c7b2b977c78ef939c74fc98cc749d4ecc6961c3bc5d12534c5bd75a7c5b466f5c56e85b2c541960cc4fea445c3c94e1e
  | 8, 9 => 0xf65cc7a3f65a6128f589f083f50052a3f4ea3e47f4d53b27f3f7ad9df3e99500f3b5d1abf3481209f1c13b9ff1b3c92ff1585dc2f11ca230f110d2ecf0cb414af0ca0198f08bbb4af023cf4bf02010b5efced22eefa22a00ef56e089ee9ef714ed4cb68ced407379ec49cb77eb9a0147eb693e5bea6b2033ea5ac554ea52f08fe9b49d18e9b0e5b2e98d012ee98519f3e945017fe90c618ae8083267e7f270b6e7919837e7484ecae682d354e5b9d19ce5b3348ae591dc4ae4f1973be48b24f7e3e7eb29e39c45fae2a438f4e2699555e2409462e1daa23be1b418c1e18cd7c5e1693461e11b01c6e0d994a5e04b7191e02ff8c6dfdc66f4df632782def13f23
  | 8, 10 => 0xff4ee851ff42f187ff1600c5fe2600bafdcbb131fdae81a5fd7c02acfc959272fc481500fbfa4a8afbb07c3ffaea3f8cfad91c3efa8ae9a3fa551912fa15893bf9f4cbb4f98822def98187cef9305a69f8213c27f7e6f7f4
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4cd087d4bc2f82f95b2f317faaa1797797b9511f5475dbbe83f2081f1343d60ba19d937850542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2022080050041000010810000e1040001420400048410000a0810008410200014208002044100000002000000030000000e00048408000000100000000000aa208000000223242102000c4104000902019430480b10829010004810700108206981548100000003000000050009020600210400004208380000001
  | 1 => 0x1192108080082882001091040002c2040050040800828810000e1020000c204003044080060082000061040002820800008410000b08200084104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x52052010031c0000180000000145100003002040000000
  | 6, 1 => 0x28014c0050c014b0071432471c524b2c01452401c000a240
  | 6, 2 => 0x10452432c00c91492851c31420050000c0340
  | 7, 0 => 0x3974531550003804c41115930155131534914503c538c380
  | 7, 1 => 0x4d37124c515140e0441535c539101b250605585699018385
  | 7, 2 => 0x4936c08000130850137c565451e2c039414e54e31445d14e
  | 7, 3 => 0x94538584742439c00e4808131518d446215324540e4e14d4
  | 7, 4 => 0x15b10588e39155500650e153528a1964515c0859e78e6000
  | 7, 5 => 0x42900e0295d40130125056e214e3955164ce680440545740
  | 7, 6 => 0x4cc4d501300e394690ad052a01355450538010e452313140
  | 7, 7 => 0x16300e45171624c65385300151f5d108e00540c14445600e
  | 7, 8 => 0x14c000e29460005814e02000595055301555f004115010
  | 7, 9 => 0x50e4e44c571338100584e0004c039300f8c1664840393010
  | 7, 10 => 0x45d8e0ace8c50101624144c47051457104d951346238e155
  | 7, 11 => 0x40039602415c45472c54e8d004015014e4d340455314501d
  | 7, 12 => 0x6405450170e72409a644e15b1556c55455966170134d51ce
  | 7, 13 => 0x50538015099044000569f4c50115496404803a8493a00155
  | 7, 14 => 0x40e08514e7c551514552985b71799544e1453a696538540e
  | 7, 15 => 0x46275565302439e3904c54c9a5801d000ac0aea000955514
  | 7, 16 => 0x1300500e4152d0559a131404113938444534457059c0410
  | 7, 17 => 0x5409917633858851451400076003024c5104510563500745
  | 7, 18 => 0x4400005555454ce6444cc893a0e153380150553b45440a41
  | 7, 19 => 0xa0555155101a4009e654001fa0d5505003904c000e4279ab
  | 7, 20 => 0x905015b5914e1190295dd4c786b65678e4405934d58dd240
  | 7, 21 => 0x9e68c0a1b6c400500402b02400594e41542900400c018410
  | 7, 22 => 0x5b4b84514e5551553a141439549338084015f02b51c38e
  | 7, 23 => 0x8d13c002050001838e4e954e55c44e9900001690054c5928
  | 7, 24 => 0x4cb1104450a21404d9413b9aac038560062200402b580413
  | 7, 25 => 0x39038c0004d024e16b6c515a
  | 8, 0 => 0x4554221454517d15450173e315139554545059051a38e740
  | 8, 1 => 0x44e0154513a15674e664554041545515500e455545015692
  | 8, 2 => 0x4d5a554c54145d345f1405a17c515144c391413414554a0e
  | 8, 3 => 0x453553385895395563ac04c415151449038540e45582b39b
  | 8, 4 => 0x4d54554d094515346254e8d54623a138e51d4553903934d1
  | 8, 5 => 0x55414e5554dd4105584151553a655164041054e1511554d5
  | 8, 6 => 0x41041139391140540e557457a1640e5914e7466515915005
  | 8, 7 => 0x114c0adc3994c54685644d54683a971d5457d054e5509e6
  | 8, 8 => 0x15041b4459d39914111453914e94c00134e13955558404df
  | 8, 9 => 0x6003859134ce55565140502241255139415146b5513a84c0
  | 8, 10 => 0x2c4dc45a45515339501589345141141c553a518514da4d5
  | 8, 11 => 0x4555510104d13904503905d539155338574e39662b4154d3
  | 8, 12 => 0x5136854456273a60135935535530055405555c044e015016
  | 8, 13 => 0x710855a5c1514959103a39056d35455510054458514553a8
  | 8, 14 => 0x1530157511504115524d5391ac045401b54e1455138d1455
  | 8, 15 => 0x45139041b5154d01553853910055401514530136404c0555
  | 8, 16 => 0x3a845145155f15542798555055a48555b450385614563545
  | 8, 17 => 0x4115645294d700e00e0151514557d3680145415380415010
  | 8, 18 => 0x4d04c0b53445922540011ac011339c5454c0555a4e4d150e
  | 8, 19 => 0x55349540e7635558d145539054e8996df50071544054e44e
  | 8, 20 => 0x5531555576541405505554d5615593451
  | 9, 0 => 0x15551551555451555451
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 3 => checkCutEntry dom_79 roots_79 6 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 5 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 6 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 7 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 8 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_79 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 167 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 167 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_944 : ∀ i, 944 ≤ i → i < 948 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 944 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 948 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336))) (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)) (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464))))) (range_split (range_split (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split (range_split z7_528 z7_544) (range_split z7_560 z7_576))) (range_split (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)) (range_split (range_split z7_656 z7_672) (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 (range_split z7_736 z7_752)) (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816))) (range_split (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880)) (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944))))))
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
private theorem z8_640 : ∀ i, 640 ≤ i → i < 653 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 640 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 653 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920835702425970796226087534592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105676__k11_aux

theorem PEqualNP.Outside.V_meta_105676__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920835702425970796226087534592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920835702425970796226087534592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105676__k11_aux.upper, PEqualNP.Outside.V_meta_105676__k11_aux.lower⟩
