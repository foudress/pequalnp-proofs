import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105502__k11_aux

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

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xcc88cc00cc88cc00cc000000cc000000cc88cc00cc88cc00cc000000cc000000
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffff88880000ffff000000000000ffffffff88880000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfca8eca0fca8eca0fc000000fc000000fca8eca0fca8eca0fc000000fc000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffa8a8a0a0ffff000000000000ffffffffa8a8a0a0ffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffcc88cc00ffff0000cc000000ffffffffcc88cc00ffff0000cc000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffff0a0a0a0ffff0000f0000000fffffffff0a0a0a0ffff0000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffca8eca0ffff0000fc000000fffffffffca8eca0ffff0000fc000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_91
def pairsG : List (Nat × Nat) := [(10, 26), (10, 74), (11, 27), (11, 75), (18, 26), (19, 27), (19, 83), (24, 26), (25, 27), (66, 74), (67, 75), (67, 83), (72, 74), (73, 75), (81, 83), (82, 83), (82, 90), (88, 90), (89, 91)]
def r1sG : List Nat := [10, 10, 11, 11, 18, 19, 19, 24, 25, 66, 67, 67, 72, 73, 81, 82, 82, 88, 89]
def r2sG : List Nat := [26, 74, 27, 75, 26, 27, 83, 26, 27, 74, 75, 83, 74, 75, 83, 83, 90, 90, 91]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [20939095099930, 73714847914570]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c1f0c631e639fe36b67fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7c9f5e6f7fffffe76b67fe4a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (18, 50), (19, 51), (19, 83), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (64, 96), (65, 97), (66, 98), (67, 83), (67, 99), (80, 112), (81, 83), (81, 113), (82, 83), (82, 114)]
def r1sG : List Nat := [16, 17, 18, 19, 19, 32, 32, 33, 33, 34, 34, 35, 35, 64, 65, 66, 67, 67, 80, 81, 81, 82, 82]
def r2sG : List Nat := [48, 49, 50, 51, 83, 48, 96, 49, 97, 50, 98, 51, 99, 96, 97, 98, 83, 99, 112, 83, 113, 83, 114]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [38565640888368, 73817927135328]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x353c489
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f00000000000f000f00000000f0000000f0000000f0000000f000080008000800080008000800080008f000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31cf0e1b599a003fc1f0007c18c0c7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35cf0e3b599aadffdff42afd58c0c7ff550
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (18, 26), (19, 27), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (23, 31), (23, 87), (24, 26), (24, 28), (25, 27), (25, 29), (65, 69), (66, 74), (67, 71), (67, 75), (67, 83), (68, 69), (70, 71), (70, 78), (72, 74), (73, 75), (73, 77), (76, 77), (76, 78), (76, 92), (81, 83), (81, 85), (82, 83), (82, 90), (84, 85), (84, 92), (86, 87), (86, 94), (88, 90), (88, 92), (89, 91), (89, 93)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 18, 19, 19, 20, 21, 21, 22, 23, 23, 24, 24, 25, 25, 65, 66, 67, 67, 67, 68, 70, 70, 72, 73, 73, 76, 76, 76, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89]
def r2sG : List Nat := [69, 71, 26, 74, 27, 75, 28, 29, 77, 30, 78, 31, 79, 26, 27, 83, 28, 29, 85, 30, 31, 87, 26, 28, 27, 29, 69, 74, 71, 75, 83, 69, 71, 78, 74, 75, 77, 77, 78, 92, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [25354321480218, 98227181995347, 97956448060700, 97922088912156, 94622814902858, 97922239306778, 73766319495763, 15763659508506]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 71
  | 7 => 38
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf93a8fcb
  | 5, 0 => 0xe5d572d4a101d681a0059b2796e4ed357817551065f52b845bc9bcb35b7e623b4d3b5e8a
  | 6, 0 => 0xe976a105e6298117e5580a5de393840ddd84f47edd46188ddc60e246db39348ad9667cead48f48f4ce12ca03c884586cc819a5d8baaba8f4b9a2527cb6d73b30b1ad1672b09173a9af7f30faa9a734dda8beb3d0a6646c86a21a204d9e2506ba9c0e13db9b7b146c981c673a97ed192a92613ec4901bf64485baf2e1848c29c183ffe23783d52acc83ab731980d06db976f757e6755dd77073da725172f21ec06db588ec6636d4ed5fd5ebf55eaae2525a855e08525fead351b368b950338ef64d1d8e3c4d02479342d540703ff00e5c355f92e03178bb002d07f6ce2b4d0e411dd6fe441d317e9213f27ec211cf43e608bdcc87039f88ee0285775d0007b398
  | 6, 1 => 0xfe90c564fbb499c7fb1bb63cfa348c1cf928bfa5f5c2c6e4f3a76d4a
  | 7, 0 => 0xfe90c564f0660ed2efc707c4ec0b32d9e63e0d27de7714cdde02a806dc0183aadbe94161d89c0bcfd6cbe2acd309f04abf6890afb94a8c52b6d73b30b146d476abd398e1a3407d8c98d50eed981c673a937eb99491cea01a83d52acc7fb0708f755dd770681b177264d78d5f635a9ce34bba737539b48ded315bc645263adc022045feb61a9ed4b00ab1a88408bdcc870837428402700567
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000ccccccccffcc000000000000ffcc0000f0f0f0f000000000f0f0f0f0ff00000000000000ff000000fcfcf0f000000000fcfcf0f0cc00cc0000000000cc00cc00aaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | 0, 1 => 0xeeaaeeaa0000000000000000ff00ff0000000000ff000000cccc000000000000cccc0000cccccccc00000000cccc0000aaaaaaaa0000000000000000ffff000000000000ffff0000cccccc0000000000cccccc00ff00ff0000000000ff00ff00
  | 0, 2 => 0xffffffff00ff00ff0000000000ff00ffeeeeeeee00000000eeeeeeee888888880000000088888888a8a8a8a800000000a8a8a8a8cc88cc8800000000cc88cc88ffff000000000000ff000000ff00cc0000000000ff00cc00
  | 0, 3 => 0xffff000000000000000000000000ffff000000000000ffff0f0f0f0f000000000f0f0f0f555555550000000055555555ffffffff00000000ff000000333333330000000033333333ffffffff00000000ff00ff00ff00ff000000000000000000
  | 0, 4 => 0xffffaaaa00000000ffffaaaaaaaa000000000000aaaa0000eeaaeeaa00000000eeaaeeaaffaaffaa00000000ffaaffaaaa00aa0000000000aa00aa00aaaaa0a000000000aaaaa0a0aaaaaaaa00000000a0a0a0a0ffffffff00000000ffff0000
  | 0, 5 => 0xffaa000000000000ffaa0000ffffffff00000000aaaaaaaaffaaaaaa00000000ffaaaaaafcfcfcfc0000000000000000ffffffff00000000cccccccccccccccc0000000000000000ffffff0000000000ffffff00aaaaaaaa00000000aaaa0000
  | 0, 6 => 0xcccccccc00000000cc00cc00ffffcccc00000000ffffcccc555555550000000000000000eeeeeeee0000000000000000fcf0fcf000000000fcf0fcf0fc00fc0000000000fc00fc00aaaaaaaa0000000088888888aaaaaaaa00000000ffffffff
  | 0, 7 => 0xfff0fff000000000fff0fff0fcfcfcfc00000000fcfcfcfcfffff0f000000000fffff0f05555555500000000ffffffffffaaffaa0000000000000000fcfc000000000000fcfc0000ffccffcc00000000ffccffccaaaaaaaa00000000aa00aa00
  | 0, 8 => 0xffffffff00000000f0f0f0f0fafafafa00000000fafafafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x406080805
  | 5, 0, 0 => 0x100a34080500284050e3d400a1c1438b508146820201800a101460b51420182020180040a2408051010187020180060a080805
  | 6, 0, 0 => 0x141028704040380142039d002d800a1004d1d00c00b8a101439c600284030e040300141439c2c01800a106c28702c005080a6800b60028c850e04c3002e282870259800a1014a9400c005080a1c980600284050e005b0a10146820201c00a101490100c004110a1c0806
  | 6, 0, 1 => 0x28405560553002e284050e058029081438100c005080a30080600805080a1c5b0014143812c01800a10143a800c004050e70f006009c4050e98030014202a50e01800a48143a300c00b880a1c09e600284050e88030014202874201802010143813ec002870258f006
  | 6, 0, 2 => 0x284330e0403002e284050e2d8006101438100c005320a1c080600287050e0403002e284050269800a0a1cb0016c005080a1d880600288050e040300605c5080a1d800a101439c00c005050268b00600bc4050e04030014202875c2d800a5a2028700c005080a1c0ac6
  | 6, 0, 3 => 0x29c850404030014202877001800a1015b8100c004050e7800b600284050e605b006c2028d0201800a101ce1d00c005080a1c0356002028134780300142028702d1800a10143aa16c005080a240806005c5080e04eb00142029c3401800a0e04e9600c004050e04f006
  | 6, 0, 4 => 0x14202813401803c142028700c004070274f00600284050e05db08081438d0201c008741438100c0180a10143806
  | 7, 0, 0 => 0x5c5080a1c0b2014202870201c00a0a1c09600c284050e04a0071421f050e04038a10155870201c539101438100ef45080a1c080714202870298038a1014a870201c00a101c09d00c9c5080a1c080714202050e0403801420287002d85080a1c09600e284050e0400b7
  | 7, 0, 1 => 0x14220050e040380142028702018519101438100e284050e05180714202870201538a101438d0201c5080a1c09e00e5c5080a1c080700202870278030a10143820201c53f101438100e284050e04d00714202875c040380142028738019b0a101438100e284050e04e007
  | 7, 0, 2 => 0xa101409a00ca45080a1c080714904050e04038a1014381007dc5080a1c08030e284410a1c0807
  | 8, 0, 0 => 0x5080a1c0806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 39
  | 5 => 46
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc037838fe3efcc0003f8e0000f0e3803f1fc3f000003c000000fce3803fffc30000000001e3cc03187736d9b3ffffffc000000
  | 0, 1 => 0xc031874000000f00fc03c000000cc000038e0000cc037838e000c031874000000fff0003ffe0000cc000038fe3cf00fc03c01ffc
  | 0, 2 => 0x3ffffff0ff03fc3fe003ccf1b7f3effbf000007030d832000007036d9b3000007030de3efff0003c00000f000003c01e3c
  | 0, 3 => 0xfff0000000000000fffc001ffff0f1c7fc0e03c3fce788c9264cfffffffc00000f33fc87c701c1fffffffc01ffcf00fc00000000
  | 0, 4 => 0xfff1877fff9b3c03000336c000c03187736dfbff03fc77f6dfffc0018030019b0c03000336d983c031874361983fffffffffe000
  | 0, 5 => 0xf030003f6c000fffffff36d9b3f031877f6d9b30fce3f8000000ffffffc38fe3e0cc0378000000ffffc03fffffcc03187736c000
  | 0, 6 => 0xcc0378001e3cfff037bfffe3e3fce788000000ccf1b7c0000000f0e3803f1fff000e000001ffcc03187430d832c031877ffffff
  | 0, 7 => 0xff0ff83ff1fff0fce3f83ffffffffe383ffffc33fce78bfffffff03fc740000000fc00003fe000fccff7bf8fffec0318770019b0
  | 0, 8 => 0xffffffc3f1fc3cf3fbf73fdff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5cd4f7978fe3efed8043fbead4af2f396bf1fc3fa88003db6ad4ffff3d7ffffd75884e29587e3cc5739f736d9b3ffffffc24952b
  | 0, 1 => 0xddf7ffc24952bfa8fe2bdb7ffc5cd004178ea145cd4f7978fe3ec5739f4249123fff8043ffead45cd4e6978fe3cfa8fe2bdb7ffc
  | 0, 2 => 0x3db6ad405701d4248003ddf7fff7effbf445097130d832c5739f736d9b35cd4f7978fe3efff8043ffead4fa8ce2bdb7efc
  | 0, 3 => 0xfff80402480000007fbc00152b50d0c6940e03c3a8c608c9264cfffffffffffffa32b0868701c1ffffffffffffffa8fe28001528
  | 0, 4 => 0xfffb9f7fffbf7c57004336c890ddf7fff7effbffffffffffffffc0038231259b0c5731d736d993c5739f63699a3fffffffffffff
  | 0, 5 => 0xfff8043ffead4fffffff36ddbbfffb9f7fffbf7ffffffc24952bffffffd7cff3f5cd4f7820942affffe6bfffffcc5739f736d9b3
  | 0, 6 => 0x5cd4f7978fe3efffcf7bfffefe3a8c608000408ddf7ffc24952bffaffbfff7ffffa8fe2bdb7ffcc5739f534d933c5739f7fffbf7
  | 0, 7 => 0xffaffbfff7ffffffffffffffffffff3d7ffffd73a8c60bdb6edcffffffc24952bfff8043ffead4fedff7bfbfffec5739f736d9b3
  | 0, 8 => 0xffffffebf9febef7fbf7bfdff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
  | 6 => 11
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aad4d159abca612a65a8bf9914a7c2754f8f0f263d533aeb844e5a15a941e9521b3d43f7052045feb6
  | 7, 0 => 0xfa27f0cbf37fab4add0337f18d056f3f59870de0305b944b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 71 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 71 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 38 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 38 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 9 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 9 := S_95.noCircuit

theorem low_119 : Lower dom_119 roots_119 goal_119 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 65, 69)] (by decide +kernel) (by decide +kernel) low_115

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 18, 26)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 69), (12, 28), (13, 29), (13, 77), (16, 48), (17, 49), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (24, 28), (24, 56), (25, 29), (25, 57), (32, 48), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 53), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (64, 96), (65, 69), (65, 97), (68, 69), (68, 100), (72, 104), (73, 77), (73, 105), (76, 77), (76, 92), (76, 108), (80, 112), (81, 85), (81, 113), (84, 85), (84, 92), (84, 116), (88, 92), (88, 120), (89, 93), (89, 121)]
def r1sG : List Nat := [5, 12, 13, 13, 16, 17, 20, 20, 21, 21, 21, 24, 24, 25, 25, 32, 32, 33, 33, 36, 36, 37, 37, 40, 40, 41, 41, 44, 44, 45, 45, 64, 65, 65, 68, 68, 72, 73, 73, 76, 76, 76, 80, 81, 81, 84, 84, 84, 88, 88, 89, 89]
def r2sG : List Nat := [69, 28, 29, 77, 48, 49, 28, 52, 29, 53, 85, 28, 56, 29, 57, 48, 96, 49, 97, 52, 100, 53, 101, 56, 104, 57, 105, 60, 108, 61, 109, 96, 69, 97, 69, 100, 104, 77, 105, 77, 92, 108, 112, 85, 113, 85, 92, 116, 92, 120, 93, 121]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [98051085328432, 98050165256288, 23284294639664]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fff8000ffc0000007ff0f03f07f80780e0e38c787807cfc18636666672dfffff80000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa965affffd2b0ffd002aaafff6f43f07f80794e5ebad78782fcfc38e76666672dfffffd5550409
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(5, 69), (7, 71), (10, 26), (10, 74), (11, 27), (11, 75), (12, 28), (13, 29), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (16, 48), (17, 49), (18, 26), (18, 50), (19, 27), (19, 51), (19, 83), (20, 28), (20, 52), (21, 29), (21, 53), (21, 85), (22, 30), (22, 54), (23, 31), (23, 55), (23, 87), (24, 26), (24, 28), (24, 56), (25, 27), (25, 29), (25, 57), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (64, 96), (65, 69), (65, 97), (66, 74), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 69), (68, 100), (70, 71), (70, 78), (70, 102), (72, 74), (72, 104), (73, 75), (73, 77), (73, 105), (76, 77), (76, 78), (76, 92), (76, 108), (80, 112), (81, 83), (81, 85), (81, 113), (82, 83), (82, 90), (82, 114), (84, 85), (84, 92), (84, 116), (86, 87), (86, 94), (86, 118), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121)]
def r1sG : List Nat := [5, 7, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24, 25, 25, 25, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 64, 65, 65, 66, 66, 67, 67, 67, 67, 68, 68, 70, 70, 70, 72, 72, 73, 73, 73, 76, 76, 76, 76, 80, 81, 81, 81, 82, 82, 82, 84, 84, 84, 86, 86, 86, 88, 88, 88, 89, 89, 89]
def r2sG : List Nat := [69, 71, 26, 74, 27, 75, 28, 29, 77, 30, 78, 31, 79, 48, 49, 26, 50, 27, 51, 83, 28, 52, 29, 53, 85, 30, 54, 31, 55, 87, 26, 28, 56, 27, 29, 57, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 53, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 96, 69, 97, 74, 98, 71, 75, 83, 99, 69, 100, 71, 78, 102, 74, 104, 75, 77, 105, 77, 78, 92, 108, 112, 83, 85, 113, 83, 90, 114, 85, 92, 116, 87, 94, 118, 90, 92, 120, 91, 93, 121]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [94756845412400, 97956448060700, 98227181995347, 94725894123616, 21076534053402, 98059527865628, 98041608877152, 98051085328432, 90341471641904, 74050811075667, 74037925846099, 94760253856330, 94760187670624, 42151938580784, 98059678260250, 94755958894944, 25491912530992, 46549245964384]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 33
  | 7 => 462
  | 8 => 526
  | 9 => 43
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa7d84651
  | 6, 0 => 0xfed3f6a6f9552484f5d78a13f42830d4edf5f389e704dad0e6c9c847d12d4ba0c40d5021c245bce8c001035db96108cfb1c02771af48405eadf4fb33a8824925a7a406749aa0f1cd8cf978fa8bad57da8b72df23789afcba6a78910967ca7745562fdaf03e4cc3143701c37130d6b87e2e1d99fe2c0753bf2abec39a1d4a3d9903eb20ac
  | 7, 0 => 0x254d36b0253a3e04251ff9a023daaaca23981680239689392375ecbc231151c2228d49a222776461220049b52192358f2102540b2014f6c61ff036351fca07e01fa1abf61e4bb9171caf01861c0f84c21bcfa1fa1ad32a7719352012190d62d61848586617bf34b41776e90c16fee69616a1a8521677a176165ad6cc15c96317152e337514cb53df13cca60e13525e14130cb9c812373fbc115dfbf90f3ad1d20e204cb00e150fb00d1cb5990bfe21200b4e86960b20270b0a35e04f095a8f6008ff05a50891d3ec074f518406e6a5af06702c4b060a6a3f0593684104efe59204bc783904359a7403aa9cce0369e46e02df34f9012c01f6011c0bc300e34541
  | 7, 1 => 0x4d5727714d51dbb64cafc42b4b38e61c4a77870c48eba98648d1af4746013ee44474265b446036eb43c44e01434e2aa4421dfd19420c42fc41c9edef416b5cbc407d2a903fabc5ec3d45f12b3c7aba583c1464d73b8dcaae3b7ba0d23b54e5a03af7f12a39f0b0df393676773927368d373c43c536e9b4de36b1bf2b36ae235835d2ac593526312034b1ebf2347febe233153461330fd5ca31e42914311bb38730c187482f3605002f2ce4cc2e2d98992df7d7e62dc2b55f2db8c1c32c76e7bc2c0bc31d2bb7946e2b895bc02b6264c42adb17f52a6ac1fd29f1fcab28727a44283e1289265d76572650a4c826256a5225fbf88525c8bcd825a9658c259602d1
  | 7, 2 => 0x6de78ef06de223726da735336d32df956cd6c8606c8448876c3f9c766b9f19b56b12ba756af397156ac05b686a5d6d8d6a31dc9469d17f0b68c9207468afb5526834ef7c66e9484066028f3c64e7d4c564e4a61b64b2fce3639336866351347a630a18df62d1bbfe62ccf2c46107235260fd27c8600cf9fc5fd6473d5f57bf115ef28c9d5e0501665ddd122b5dd98a345c8581a55c4423e25bf685265bc1c96e5b5bdba75b2b97465ae63bb05a25d20559fde2ca593190ac5821f3d6577cac4657105f8757070c4f560b0546556ef3b3555b6abc5462dc165442c4755428944e5410e65d52effc05529eb8125249aa2d5141d9ee5025c54b4f9dc3754ddd2f93
  | 7, 3 => 0x919a97cf9113a2ba903084ac8ff1716e8f6380b78f58542e8f4736618f212ce38ebddac68eac1c1c8dd132278da15e9c8d6196138d32f1478b4205528afb01f28a8a0eb689a81592898c180c89626d6d8943d5b08919c8438822531b880cee8687ef607b86a6bff685fcbcd38496e31e846045eb83ff811583bdb7d782c7909582af60f182649a208215a0808159c9f08141899c80980f6f800163fe7e09bf007ddf8e827d475ee27caee35a7bd4fcb57b4e07a079f31e1878975718787d4dbb77f5cd5477d0a064776d562d76f25705768628ac75eb62dc73a2ad457318b35072ba791d70abd6ca708c04e0703d20ac6f3a71526e93a4626e7d88a06e6c0d69
  | 7, 4 => 0xb754e947b739b4d9b6fad843b678c9cab5f12616b5e70ba7b57b861fb55bb435b5582c3eb54488cab50cda0bb35b6a3bb2df2d80b2b73e45b17be717b0b93c27b096b845b03607c1afc067caafa095e0af7c2f46aef18a41ade8247dadc0bf04ad89a750ac9d4b7eaa1d5a1ca964a337a92d13a9a89574a1a8227b78a668c145a5b70c88a4cde5cda2d4b0bba2d128c4a17419bfa13bc272a0898e4ca02cd5ed9f73db939ef5815a9e2165459dede79d9d94ea5e9d693aad9d1992669cfce02b9c6c5b109c6c15489c542b6c9bdb0cb99b680f909b02a3d69a53094c999fc4e3993a630597acbdb1979656a297033c9d96ec295d965daa89944781f69342b018
  | 7, 5 => 0xd8c02ba6d7b762f6d79fc674d6d07c34d66a4724d633f60ad5723b89d4f9c91cd4a25d6ad46da0e1d39c51fed3984e2ad350b9d6d2c8d0b7d275bea4d202a09cd1a22157d17678aed0f9b3c2d0af28cfd045cd86d02833bacfb91ec9cf81ad46cf4d4a37cf007eb0cefcf6b9ceb9b6ddcd97494dcd679067ccf20270cc669e25cc478247cb214f4fc945605bc915ee4fc8d006c4c8894cafc72e71cbc67ed741c639282cc57678aac56630fac45af3f8c4198dc8c3246cf4c31dbbbfc17e92afc0eda9cac07bc497c047c27ebff84702bf3fd4d6bec27b49bea24833bd67066dbc5c52a1bbc3745abace1b3bb94cd0e8b9475578b89a4bd5b7abe818b7599c14
  | 7, 6 => 0xfab9d6acf9dc8960f7aedcd5f737422cf6be1b59f64e45d9f614ce6af477ebd1f417d57ff3e928d1f33ec79ef2eaf353f264f621f0af8180efd50b66ef2bee39ef2a22eeee5c41c7ee0fcaf2edd7fa87ed853575ebc13645ea86bbddea43a18ae95de944e92f0392e83f33b2e81cdc32e804970ae7e61875e73c13c8e5d3c32de5abbc3ae4d7559fe4cb9d88e3fe676ce35265bbe270f368e2279065e208b0c0e1f47ebbe13de105e13c0a65e123dac1e0f8803fe0943642e01c9ac7debad3e1dda7b50cdd749ccbdd455094dd1950dedcc2863adc3e8f5edbef145fdbbbd8b2db89aee9db80ec10db640746db2d59deda208f12d9ec8cf9d9c529f5d9541a87
  | 7, 7 => 0xffdf9f6affa51c9effa1574aff8e117aff68985bfef49eacfe3ef408fd9c6aa0fd3b8b21fcef2995fcd4e632fc09642efb9fd784fb763187
  | 8, 0 => 0x1c429a3b1bfa5e071b7a5e6c1b2c93f61afe2ed51ab270b81a8a871e1a017ca419cec221191da05118f6971718d249fc17beeb9215ecdf7b15c9f8f413ed5e2f13b9b29913741cbf13525e1413172ba7127e084312034bf411aa665d11a74fbc1134d98b10cf47f70fc3b1df0f3ad1d20f0eb80d0e0eabe20dcb36fc0d7d6c860d3268a60c773f860c5d09e50c3965cf0abeb7b10a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a39349c0a2c156509de22d108f35af207c4f17b078c2302074f5184072f7f9a06f85203069910f8068a0226060e4837053879fc04c06354048b09aa030b9f2e02c61e3b02b2e7c001dbcf0800e34df100ddf2a300cfb35b
  | 8, 1 => 0x35758c3a353ad8eb351f28e73415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32f7a626326090e2321af59831e4c1ee31cd2cc231a90883316461b02fa0f73f2eada9342e8161812e5ad0f42e4d59812dc2dfc42dbc729b2d8fa4172d85324f2d0125432c76797b2c07c3d52b7606152b61d0852adb030f2a4383fa2a03bd0c29d9da5e29bd37e2299e18fb28e43b1e28d33cda28c93b4a283e1289281f543527b71d742770017727335ae826e82b01263c19f42629e4ba2617efd5258b089325050bbd23d66c0123d4433c22cbe4a5224ab55920d53b2f20d44a15209f67771f598dcd1ec5cdd51d6cc1251cf51ab41cca14431cb620801c4f9d40
  | 8, 2 => 0x53af9a6d53a138d5536d36bc53064a7252ffcd5b5288adbf5287781551e8ca485146eedb50a5f51e4fb656414f3dc68f4f23b3f54ea4dd984ddd2f934c976bcf4c197ce34beff0934bb054c54b8bd0864999d4f84982a83a48812873485d335648262bfc47b97a1f47aa86504729fcca4719203d467d24f3465f8381460f732745c4a49d44bce07c44a1f9124464ac9d426ce24241bedf3841579f7d41063c8740c7e707404f1c0b404bf1993fb6052e3fabc5ec3ef803273ea9d6383e8e344a3e70b6583c5a87423bef7fd43b6203c23ac240543ab9038338e1339038b59803379bce51375cae6737599ab23758d8c136650291360b263135d682b2357b3705
  | 8, 3 => 0x7432ac4a73d6544573c806ee736600f472f0848b723112c2716e180b70c409cc709007b36ffad12e6efb5b9c6dbc6b376db13d6a6ccba2d86c6fb5386c3fb0cc6c2af9786be59fe46bdfc9916ba28d866aad1ab569a020e9698745fb68cac95767c38335679d2e7c670c27f966a00faf6684927765a3f96a65a07173658d4dec650d0185640b0b2163edca6b632cf89862df2e226256236e623d59bb61cbcfb861c4ca0961aab76f611f4c9560e283725fe8db155faa0f485ed814615e76f40d5e46c38d5e10b92b5df314645dd1ec855d2251fb5cf92bd15c09abb45b642e405abc8ed05a659f515a3189ca5843cc1455eec6f4555817c9548865cf547a381d
  | 8, 4 => 0x8d6196138cf9d90f8cf5db518c564a1f8bf9ac1f8bd5dd3d8b44b64e8abc432d8a5c00318a31c075891d8b73890870db887fc317887d9a7e873abcfc86ca8c49869920c3863e8dca84a4eb0984833e2e847d64f58379858d82912c5381825f1680f8674380bf2f298059a252800163fe7fdacc907f3218677eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7df89e587ddf8e827dbe67387cd1c3137caee35a7c5139427be224367be06ce07ba151157b71e4607b6994847b4f81ea7b34b1e67b0410d47a915ed17a72d5957a4a86af79eed83c789c2ad6781bbe887656ba3b75ae762f75a33844757993917546e97a748f851c744b2fc67433b9e7
  | 8, 5 => 0xb1b9b89cb12b8a76afe6373aafb0dd90afb0ccd5ad3efc7bad2b887fac857047ac0707d9ac040c56ac03c689abd1ae2faba938e9ab623f55ab2c30bba9dcb0daa87d0737a854886da850758ba8249728a7d6ccb2a6c36e48a69ea38aa641cd3da5979a20a4c972f6a4c3c76aa3bc95ada2dc573ea2856c09a250b03aa1227608a0cdf1f59fe86e8d9e3da5289ddc40279d99e6009d5b548d9d4346a79cc887c49c702a6a9b53d3019b27299199f353819980045f9856c76d980b978696d0746a96bfd52d9676bde9959819669501a08593ef512a93bd7363936e5d7d92e0a5cc92b76c1d925f47ca9250f5f592271bc392251e76913ca0a890bdf7528f7e85b7
  | 8, 6 => 0xd4029aa7d3e96be5d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd20732cdd0a58c92cf56029bcf539ec1cd8669b3cd75390ecb56f0a8cacc134fcaada87dcaa8a944ca6f605dca247a61c7bf2e41c749d4ecc6ac745fc6961c3bc5abd254c57678aac541960cc4fea445c401c7bcc3fbbc62c35c2706c31a71ffc25b793ec2054b3fc1c961a3c1a17268c1162fb5c10e3cb7c0b1d38bc05ae385c01f313fbf203be4beaa9bedbe3cff8dbe33af47bdadf2e6bceb6dddbc61b383bbe65413ba7e2584ba5dd02cba193071b94a71c2b8df237ab8a6039ab893fc46b7f3667ab7304f88b6e81122b6b87180b64c94f2b54ee1f2b5416367b2eae545b1c03c6d
  | 8, 7 => 0xf4a87c20f3e99500f3b5d1abf2d2750bf2721ab8f16dda4df1551f9cf0fd7c3cf0fa02bdf0ca0198f0c94cbff09436cef08bbb4af023cf4bef602a22ef463ff4ee43f5cfed529dd5ed4cb68ced235708eb9a0147eb6e52dfeb5d2db6ea6b2033ea52f08fe9c11186e9b0e5b2e955a311e7a23e5ee79942e3e7919837e7484ecae6666fb2e548998ee3db6be9e2a438f4e2699555e1daa23be145aa89e11b01c6e04b7191dffc3c88dff6d8e6df995cf2df7e4a35df752a01dd836026dd2676c2dcdb46dbdb22e5a3db1f1e4fdb17a115da3e4308d9ce1a0cd980a4dad909a4cbd8bf007fd76b586dd702bf77d6d9413cd6069045d5a17579d4950c5cd4289873
  | 8, 8 => 0xfe02d276fdcbb131fdae81a5fc481500fbb7c077fba678c4fb7f6cb6fb443382f886cad6f7071055f6b1a46cf5fca222f5d284e5f50052a3
  | 9, 0 => 0xfbb07c3ff4ea3e47dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1be137c31b777c4cfb398956eb2f317faac905a35aa179779a31aba40a11191f49222e770904481bd85e9baae6aa615616992b6f75c4f4d0e5c19f364586cdc5d4d8b8bdc4328eb013f2081f13d421e44343d60ba31caa44b2efa42272eaf12402a92cbe4227957f715d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffffcc00cc00ffffffffcc00cc00ffff0000ffff0000ffff0000ffff0000ffccffccffccffccffccffccffccffccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffeeaaeeaa0000000000000000
  | 0, 1 => 0x33ff33ff0000000033ff33ffff00ff00ff00ff00ff00ff00ff00ff00a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a500330033003300330033003300330033ffffff00ffffff00ffffff00ffffff00ffaaaaaaffaaaaaaff000000ff000000ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaa5555555555555555cccc3333cccc3333cccc3333cccc33330000000000000000fffffffffffffffffcfcccccfcfcccccfcfcccccfcfcccccaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a055555555555555555555555555555555ffff0000ffff00000000ffff0000ffffaa55aa55aa55aa55aa55aa55aa55aa55
  | 0, 3 => 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffa0a0a0a0ffffffff00000000fafafafafafafafaf0f0f0f0f0f0f0f0ffcc0000ffcc0000ffcc0000ffcc00005555aaaa5555aaaa5555aaaa5555aaaaf0f00f0ff0f00f0ff0f00f0ff0f00f0fff00cc00ff00cc00ff00cc00ff00cc00fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 0, 4 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffeeaaeeaaffffffffeeaaeeaaffffaaaaffffaaaaffff0000ffff0000ffaaff00ffaaff00ff00ff00ff00ff0099999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc33333333333333330000ffff0000ffff0000ffff0000ffff
  | 0, 5 => 0xaaaa5555aaaa5555aaaa5555aaaa5555aaaaaaaaaaaaaaaa00000000000000000000ffff0000ffffffff0000ffff0000ffffaa00ffffaa00ffff0000ffff0000ffaaffaaffaaffaaff00ff00ff00ff00fffffffffcf0fcf0fffffffffcf0fcf0ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaa
  | 0, 6 => 0x13131313131313131313131313131313ffaa0000ffaa0000ff000000ff000000ffffffffffffffffff000000ff000000aaaaaaaaaaaaaaaaaa000000aa000000a8a8a8a8a8a8a8a80000000000000000fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000
  | 0, 7 => 0xfff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000dddddddddddddddddddddddddddddddd44444444444444444444444444444444cccccc00cccccc00cccccc00cccccc000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaaaaaaaaaaaaa8888aaaa8888
  | 0, 8 => 0xaaaaaaaaaaaaaaaa8888000088880000ff00ff00ff00ff00ff000000ff000000ffffffffffffffffffff0000ffff0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000ffff0000ffff00000000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffff00000000ffffffff0000ffff
  | 0, 9 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0eeaaeeaaeeaaeeaa0000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ecececececececececececececececec00ff00ff00ff00ff00ff00ff00ff00fff0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 10 => 0xffffffffffffffffa0a0a0a0a0a0a0a0ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccf0f0f0f0f0f0f0f0f000f000f000f00055555555555555550000000000000000f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaaaaaaaaaaaaaffffffffffffffffaa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 11 => 0xffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffccccccccccccccccaaaaaaaaaaaaaaaa8888888888888888cccccccccccccccc0000000000000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a05555555555555555ffffffffffffffff
  | 0, 12 => 0x555555555555555555ff55ff55ff55ffff555555ff555555ff555555ff555555fcfc0000fcfc0000fcfc0000fcfc0000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000cccccccccccccccccc00cc00cc00cc00cccccccccccccccccccc0000cccc0000cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 13 => 0xf0f00000f0f00000f0f00000f0f00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505cc88cc88cc88cc88cc88cc88cc88cc885555ffff5555ffff5555ffff5555ffff0000ffff0000ffff0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0
  | 0, 14 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4aaaaaaaaaaaaaaaaaa00aa00aa00aa00f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8dd55dd55dd55dd55dd55dd55dd55dd55
  | 0, 15 => 0xffaaffaaffaaffaaffaaffaaffaaffaa8888888888888888888888888888888811111111111111111111111111111111aaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a0ffffffffffffffffaaaa0000aaaa0000fffff0f0fffff0f0fffff0f0fffff0f0ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 1, 0 => 0xaaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa01155115511551155115511551155115555555555555555555500550055005500aaaaffffaaaaffff000000000000000000005555000055550000555500005555a8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0000000000000000000ff00ff00ff00ff
  | 1, 1 => 0xffff0000ffff0000ff000000ff000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa03030303030303030303030303030303a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0a0a0a0a0a0a0a0a00000000000000000ccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfccccccccccccccccccc000000cc000000
  | 1, 2 => 0xf0f0a0a0f0f0a0a0f0f00000f0f0000000555555005555550055555500555555ffffa0a0ffffa0a0ffffa0a0ffffa0a0000033330000333300003333000033330000000000000000555555555555555500000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffff5555555555555555
  | 1, 3 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcaaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeefafa0000fafa0000fafa0000fafa0000
  | 1, 4 => 0x55555555555555554444444444444444ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0a0f0a0f0a0f0a0f000f000f000f000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a055555555555555555f5f5f5f5f5f5f5fffffffffffffffffffffaaaaffffaaaa00000000000000003333333333333333
  | 1, 5 => 0xaaaaa0a0aaaaa0a0aaaa0000aaaa0000ffffa0a0ffffa0a0ffff0000ffff0000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ff000000ff000000ff000000ff0000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aff000000ff000000ffffffffffffffff
  | 1, 6 => 0x3333333333333333333300003333000000000f0f00000f0f00000f0f00000f0faa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffa0ffa0ffa0ffa0ff00ff00ff00ff00eeeeeeeeeeeeeeeecccccccccccccccc
  | 1, 7 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ff33223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8fafafafafafafafafafafafafafafafaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff000033333333333333333300330033003300aaaa0000aaaa00000000000000000000
  | 1, 8 => 0xffffffffffffffff5555000055550000aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a803030f0f03030f0f03030f0f03030f0feeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafafafafafafafafa55555555555555555555ffff5555ffffaaaaa0a0aaaaa0a00000000000000000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00
  | 1, 9 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaafffffffffffffffff0f00000f0f0000055555555555555555050505050505050000000ff000000ff000000ff000000ffffffffffffffffffcccc0000cccc000055555f5f55555f5f55555f5f55555f5faaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 10 => 0xff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffaaaaaaaaaaaaaaaaaa88aa88aa88aa8803033333030333330303333303033333aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaaffffcc00ffffcc00ffffcc00ffffcc00
  | 1, 11 => 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ececececececececcccccccccccccccc000000000000000000ffffff00ffffff88888888888888880000000000000000ff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbcc88cc88cc88cc88cc00cc00cc00cc00
  | 1, 12 => 0x54545454545454545454545454545454aaaaaaaaaaaaaaaa8080808080808080aaaaaaaaaaaaaaaaa000a000a000a00000000000000000000f0f0f0f0f0f0f0fccddccddccddccddccddccddccddccdd0000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000eeaaeeaaeeaaeeaacc00cc00cc00cc00
  | 1, 13 => 0xababababababababababababababababffffffffffffffffaa00aa00aa00aa0000ff00cc00ff00cc00ff00cc00ff00ccffffffffffffffff8888888888888888ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 1, 14 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f800550055005500550055005500550055ffaaaaaaffaaaaaa000000000000000055555555555555557777777777777777f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcaaaaaaaaaaaaaaaa8800880088008800aaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 15 => 0xffffffffffffffff0000ffff0000ffffaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8888888888888888855555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffc0c0ffffc0c0ffffc0c0ffffc0c057575757575757575757575757575757ff03ff03ff03ff03ff03ff03ff03ff03
  | 2, 0 => 0xfffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000fcccfcccfcccfcccfcccfcccfcccfccceecceecceecceecceecceecceecceecc00aa00aa00aa00aa00aa00aa00aa00aaffffaa00ffffaa00ffffaa00ffffaa00aaaaaaaaaaaaaaaaa0a00000a0a00000ffaa0000ffaa0000ffaa0000ffaa0000
  | 2, 1 => 0xfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0faaafaaafaaafaaafaaafaaafaaafaaaffaaffaaffaaffaa0000000000000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0eeeecccceeeecccceeeecccceeeecccc
  | 2, 2 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffcccccccccccccccccccc
  | 2, 3 => 0xffffaaaaffffaaaa0000000000000000eeee0000eeee0000eeee0000eeee0000ffff0000ffff0000f0f00000f0f00000222222222222222222222222222222223333000033330000333300003333000000ff00ff00ff00ff0000000000000000ffeeffeeffeeffeeffeeffeeffeeffeeffffccccffffcccc0000000000000000
  | 2, 4 => 0xff000000ff000000ff000000ff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffff00ffffff00ff00ff00ff00ff00fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafa
  | 2, 5 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaa333333333333333300000000000000000f0f00000f0f00000f0f00000f0f0000eeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000
  | 2, 6 => 0xffccffccffccffccccccccccccccccccfafafafafafafafa0000000000000000ffffff00ffffff00ffff0000ffff0000aaaa8888aaaa8888aaaa8888aaaa8888fffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00aa88aa88aa88aa88aa88aa88aa88aa88
  | 2, 7 => 0xffff0000ffff0000aaaa0000aaaa0000ffff8888ffff8888ffff8888ffff8888fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffccffccffccffcc
  | 2, 8 => 0xfffffffffffffffff000f000f000f00000cc00cc00cc00cc00cc00cc00cc00ccffaaff00ffaaff00ffaaff00ffaaff00fcfcfcfcfcfcfcfc0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0
  | 2, 9 => 0x30303030303030303030303030303030fffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff0033003300330033003300330033003300fafaaaaafafaaaaafafaaaaafafaaaaafffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000
  | 2, 10 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x403802090d8158100e0d0240c0560400c3218030158100307004121760403802160301582a0401808020660200c1c01048018100307050260560200c0401090158100e008240c1160400c02090801580602008181e0560400c1c09068158080300818180560402c140104815810030081c0c056
  | 6, 0, 1 => 0x200c0401028b98102d0700412066040b056010481585404018080c056040a40209030158100307004122860400c1c090309d84c040180802056040944801048158100307004460560400c02090308981003070040c21602008020610015810030707c0c0560f00c1c1d04815808030e0040c056
  | 6, 0, 2 => 0x100e008245e056
  | 7, 0, 0 => 0x208a0e0082488437000208401048184041700020060e008242605700100060e008240c05700020063f1f0186205700020060e008f47805700020060e1d8187405700020060e1c8242405700020060e008247005700020060e008186e0570400c1c36008240a2e800020060e1a8041234700020060e008240a337000201c140081840057000000803010040c05600020060e1901862307
  | 7, 0, 1 => 0x54100307004622e700020060e008245c537000201c520481840057001441003070041205700020062b00824a0057000201c4f270184005700020060e008240a4d700020060e008249805700054100307004960670002012061d1284005700020060e248240c0570002090010481840057000201c011d8184005700020060e008248e057000201c06188e840057000208a0323004122e7
  | 7, 0, 2 => 0x200648008180a5a700020060e0098824057000208a0e008242443700020060e009840a2e7000200624008240a2e700020061c009800c05700020be0e049787405700054100300824942e700020060e2e8242405700020060e00970b65a700020060e1c8186205700020060e2c8240a2e7001601045018380209700020060e00824ae2e7000201c012b018aa057000201c540481840057
  | 7, 0, 3 => 0x20060e049b8da05700020060e009b00a2e7001442a0801838123a700054100e048187420700020be0e00824d6057000200624008240c05700020060e008245c6a7000201c6904818d005700020060e00824ce0570002004013001840057000200666070041205700020320104818400570400c1c65008240a2e80005410031f8f81206700020c80e0098c0a2e704094062b0700412058
  | 7, 0, 4 => 0x201c01049c44005700020f20e00824f005700020060e04818ee0570014410030700412767001442a080700412207000540803070041206700020060e3a8242405700020060e049d07405700020060e008240a537001cc1003071c81206700020060e049c47405700020060e009c01205700020060e00970b42e7000200646008240a2e700020060e378242605700020060e291840c057
  | 7, 0, 5 => 0x20060e049107405700020060e008240c8370002006013101894057000201c010497904057000208a010481894437001601003070041205700020060e0082502057000541003070e4120670002006010481900417000208a0e008186243700020067f0094062057000201c01049d04005700020060e009f8fa05700020060e00824f805700020060e00824f62e700020f40e3782426057
  | 7, 0, 6 => 0x201c35008240c207000208a0307004122e7000541003070051c09700020060e0092cfc05700020060e270191a057000201c01049104005700020060e008251805700020060e0e8240a8b700020060e00a280c057000541003072240206700020060e1a80510067000201c01048810e05700020c8190098c0c05700020060e008250c05700020060e008250a05700020060e0082508057
  | 7, 0, 7 => 0x20060e0098488057000212a0e00824bc057000201c01318192805700020060e0a0040a2e700054100307004c406700020060e00825262e70005410033f8041250700020060e00825242e70005410030717412067000200601090c494057000201c18048184005700020060e008252205700020060e0082520537000208a0e4780412067000204a0e00824bc057000208a0307148122e7
  | 7, 0, 8 => 0x200646008248805700020060e0084c62057000200648008240a2e700020060e008253805700020060e008ec0a2e700020060e008193605700020060e188e80a2e700020060104819340570005410030700532097000201c01258184005700020064200824822e700020060e4c024dc05700020060e4b8240a2e700020060e008252c05700020060e1c824bc05700020060e00824b6057
  | 7, 0, 9 => 0x20060e009306205700054100300824244a7000200209250800a2e700020060e290240a2e700020060e190249830700020060e279380a2e700020060e2c8242405700020060e00819405a700020060104a74942e700020060e4f824dc0570002006010484c940570005410030700424317000201c01188800a2e700054109e01838020970002006091d1280a2e700020060e00a74622e7
  | 7, 0, 10 => 0x2a010030700412067001441003008249405700020060e008254e05700020c80e0098c24057000207e3e04818400570002006a6008254a057000208a03070041274700020060e520240a2e70014410030700462057000200601049309405700020060e008254605700020060e009842405700020060e008254405700021420307004122e700020060e2a0240a2e7000201c320481840307
  | 7, 0, 11 => 0x54100307024742e70002006b1008240a2e700020060e00ac0fc05700020060e0c0251805700020060e008255e057000200602009800a2e7042b8060e008240a2e8000200619008240a2e700020060e00ab40c05700020060e00970245a70002006460082424057000215801048195605700020060e009b0240570002016aa008ec0c0570002016aa008240a2e700020060e0481952057
  | 7, 0, 12 => 0x20060e008c40a53700020064800824e2057000200601308189405700020060e008196e05700020064200824e8417000201c39048184005700054100e00824402e7000201c6f048196c05700020062b008240ab57000541003070041213700054100300818624a700020060e0481968057000101c01048184005700020060e008256605700020060e2c8186205700020060e00ac80c057
  | 7, 0, 13 => 0x20060e5e1b862057002ec10ba0700412067000201c0147024400570002006012e018945a700020f40e378240a2e7000200601360189405700020060e00824e805700020060e27938e205700020060e00824e20570002006460081862057001442a080183802097000200601049280a53700020c801318189405700020060e008197205700054100307004124c7000204a0e008240ab87
  | 7, 0, 14 => 0x20060e1a804122e700020060e008258005700020060e3101874057000215c0e008240a2e7000201c5d048184005700020060e2782426057000541003071641206700020060e5f8240c057000208a0e048187443700160100300824940570002006aa008ec0c05700020060e008197c05700020060e008257a057000980803070041205700020060e2a024e80570016010030700462057
  | 7, 0, 15 => 0x541003070041253700054106407004c606700020060e0a00424057000200601621f894057000208a0307004622e700020f40e328240c057000201c01310184005700020060e29024880570005410030730c0209700020060e008258405700020060e0c0240a2e700020fe01049404005700020060e008248805700054100307004c206700020060e008240ac1700020060e008250e057
  | 7, 1, 0 => 0x1602a08018380209700020f403070500c057000541003072f0126e700078060e008240a2e70002006c80700462057000200648008242405700020060e008ec2405700020060e008240cc7700020060e090c47405700020060e008258c057000200642008242441700020060e0e824dc057000541003230041206700054100307004d806700020060e048198a057000208a0300824942e7
  | 7, 1, 1 => 0x54100307005887e700020060e2a02424057000200209091284005700020060e29024240570002006010496c9405700020060e279382405704254060e008240a2e80002006190098c0c057000208a0e009840c437000201c01090c44005700020060e0082594057000200601300181805700020060e0096c6205700020060e0082592057000200609090e89405700020060e0092c0a2e7
  | 7, 1, 2 => 0x200619008242405700020060e04a74742e700020060e0484c74057000200606188e89405700020060e008259a05700020063f1f0240a2e7000a80803070240c0570002016aa008242405700020064800818620570002154010481998057000200642008186241700020060e19024602e7000208a46008240c43700020067f009b0a005700020060e00825962e700020c80e328040c057
  | 7, 1, 3 => 0x20060e2a0186205700054100307004125b700020060e00819a6057000201c0104b49a2057000201c0104a74402e704340060e008240a2e8000201c010484c40057000200206189284005700020060e29018620570005410036783802097000541003640380209700020060e00b38122e700054100307024243a7000201c091d0800a2e700020060200980240570002006011d81894057
  | 7, 1, 4 => 0x20060e00b600a2e700020be0e00978620570002016aa008186205700020060e1c8240a2e700020060e050041205700020060e0092ce205700020060e00b10e2057000201c010493040057000541003070500206700144100307024740570035c10036b004120670002006d5008240c05700010060e008240a2e700054100e008242420700020060e049307405700020060e00825a8057
  | 7, 1, 5 => 0x20060e308187405700054100e008186220700054100304818744a700020060e00b740a2e700020060e008240cdc700020060e00ac00adb70005410032400412067000541003070047606700020f40e378242405700054100307004122e700054100307018623a700020be0104978940570002006da008240c05700020060e00825b2057000200619008186205700144100e0082440057
  | 7, 1, 6 => 0x201c01048805c6a7000200601049c494057000541003071501206700020060e048e80a537001442a0801804124a700020c80e318187405700020060e009d06205700020060e1a8041212700020060e00825c00570005410010481894207000541003071481206700020060e6f825bc05700020060e009c4620570005410030713c9c067000201c590481840057001442a080183802317
  | 7, 1, 7 => 0x20f40e3781862057000208a0e00824862e7000200642009880c41700020060e0082424c77000201c01048800a53700020060e2e018745a700020060e360187405700020060e008246805700020be0e1c824bc05700020060e00b8c0c0570038810450700412067000200601049d09405700020060e2e8240a2e700020060e0c0242405700020060104819c2057000201c013081840057
  | 7, 1, 8 => 0x54100301004c006700020060e00825d205700020060e740240c05700020060e00910620570005410030c8041206700020060e00825ce057000201c012e018405a7000208c01048184005700020060e00825cc057001601003070247405700020060e00825ca057000201c01360184005700054105f07004125e700054100b550041206700020060e04819c830700020060e009880a2e7
  | 7, 1, 9 => 0x20060e00825e005700020060e2a1880c05700020060e621f87405700020060e00825de057000201c01048184083700020060e00825dc2e700020060104819da05700020060e1a8040c31700020060e0092c24057000208a0e290240c43700160100e0082440057000201cbc049b840057000200601049109405700020060e00825d82e7003ac100307005d406700160100307004129d7
  | 7, 1, 10 => 0x20580e008240a2e700020060e19024243070000c1c01048181e057000208a0e00824402e7000200646009840c0570016010030700412537000201c01621f84005700020060e00825e605700054100307004127470002006180481894057000541003073c812067000208a0307024742e700020060e00825e205700020060e2c9b00c0570005410030700412717000201c010481924437
  | 7, 1, 11 => 0x21f4030713c0c05700021900e0082440057000201c09090e840057002ec100307004122e7000541003070041244700020060e0496c7405700020c803070600c05700020060e00825f20570002006f8008240c05700020063f1f0242405700020060e04819ee05700020060e7b024dc05700054107a071bc1206700020060104941ea057000213c03070041205700020060e008240af47
  | 7, 1, 12 => 0x144100307004122e700020060e0082602057000208a0307004c22e700020bf000700412057000200601189280a2e7000541003070601206700010060e0082424057000201c0104819fe6a700020060e00988e805700020060e00825fc05700020060e00825fa057000201c010496c4005700020060e00825f805700020060e7d8240c057
  | 8, 0, 0 => 0x20060e0082426057000200601030c4940570400c1c32008240a2e804038020903048400580400c0209031f8940580400c1c01048145cdb80400c1c0104818b60580400c1cbc048187405800020060e048e80a2e70400d900e008240c0580400c1c01048192805804114060e008240a2e804038020969018400580400c1c010481a060580400c1c09030487405804408060e008240c058
  | 8, 0, 1 => 0x400c1c01840240c0580a820060e008240c5e80400e0e0e008240c05804114060e290240c0580400c1caa008240a2e804190060e0098c0c0580400c1c0104c180c05804039780104818400580005410030700412127000201c01048800a2e70400c1c0104848620580400c7e0e008240a2e80400c1d05008240c0580417c060e008242405800020060e008253a2e70400c1c01820240c058
  | 8, 0, 2 => 0x400c1c0104819260580a820060e00824c606800144100307004120570400cfe0e04818740580400c840e008242405804428060e008240c0580400c02c404818940580400c1d09008240c05875820060e008240c0580400c1c0104819240580400c1c0104a742405800020060e008249805704038020903081a20580400c1c01049400a2e80400c1c0162018620580400cfe0e00b1012058
  | 8, 0, 3 => 0x400c1cf6008240c0580400c1c01048480a4380417c060e00818620580417c067f070041205804190060e00824240580400c1c01378240a2e80400c1c01048180b0c80400c1c0104978dc05804038d20104818400580400c1c0104819fe0580400c1c012e024b6058041fc1c010481840058040380209030800a3080a820060e008240c3a80400c1c01048180b0b80400c1c4f04818dc058
  | 8, 0, 4 => 0x400cfe0e2c8240c0580400c840e008186205800020060e009840c0570402c060e008ec0c0580402c060e008240a2e80400c1c014e8186205839820060e008240c058000541003008240c4a70400c0209030c4940580417c0601048189405800020060e2c8240c0570400c8401048180a418000541003070040c3170400c1c01048480a5380400c1d0d008240c0580a820060e008240c7e8
  | 8, 0, 5 => 0x400c1c0104814822e80400c1c01049b8fc0580400c1c01888240c058042b01c0104818400580400c840104818940580400c1c01880240c0580400c1c65008240c05800020060e008240a5370417c1c0104818bc05800020c80e0098c0c0570a820060e00b10120680400c1c012e0240a2e80400c1c011f0240a2e80443c060e008240c0580400c02094e818940580400c1c0104c380c058
  | 8, 0, 6 => 0x417c060e1c8240c0580400c1c01048145c8b80400c1c01030c40a4380400c1c4f04818740580400c1c01048487805800020060e009700c5a70400c1cdf0082424058000200646008240c05704190060e008186205800020060e009b00c0570400c1c01049800a2e80400e280e008240c0580444c060e008240c0585d8541003070041206804284060e008240c0580400c1c01890240c058
  | 8, 0, 7 => 0x400c1c010481a2e0580400c1c0104818e20580a820be030700412068040389e010481840058288541003070041206804114060e00824880580400cfe0e009b00c0580a82006ba0700412068001601003070041205700020060e5e024dc0570400c0209031280a4380400c1c0104848400580400e000e008240c0580400c1c010481a2c0580400c1c018a8240c0580419006010481894058
  | 8, 0, 8 => 0xa8201c01048184005800020060e00b10fc0570a820060e008253a0680400c040e008240a2e80400e320e008240c0580400c1c01048180b1880400c1c0104938240580a820060e04818740580400c1c01048196c0580400c1c0104818e80580400c1c0104814b42e80400c1c0104819c80580a820060e008240c3180a820060e009c8120680400c1c18008240c0580400c1c01049280a2e8
  | 8, 0, 9 => 0x41e8060e008240a2e80400c1c0104818880580400c1c01030c4400580400c1c01048180b1f80400c1c018f0240c0580400c1c018e8240c0580400c1c8f008240c0580400c1c010481a380580400c1c010481920058040380209031b8400580400c1c01030c6360582885410030700412058000208a0307004122e70400c1c0104818ec0580a820064207004120680400c1c01048180b1a8
  | 8, 0, 10 => 0x400c1d24008240c0580400c1c3200824240580002006c807004120570400c1c0903178740580400c1c011e8240c05800020060e04848740570400c020903128400586b820060e008240c0580a820060e008240c4380400c1c4f008180a5a804114060e00824240580a820c80307004120680400c1c09030ea4605804488060e008240c0580400c1c0104c840c0580400c1d20008240c058
  | 8, 0, 11 => 0x400c1c0104b480c0580417c060e00824bc0580402c06aa008240c0580400c1c01049402405800020060e0a0040c0570400c1c0931818740580400c840e009880c058040380256048184005804038020903178400580400c1c01048480a2e80400c1caa0082424058000201c0104848400570400c7e0e00824240580400c1c0104818da05800020060e00824b605704038020903080d0058
  | 8, 0, 12 => 0xa820060e008240c20804114060104818940580400c1c01048191a058000200648008240c05700020060e008ec0c0570400c1c01048194005800020060e030c4740570400c1c09031f874058040380209030e840058000200642008240c41704114060e008186205804038020931818400580400c1c0104818d60580400c1c35008240c0580400c1cbc008240a2e80400c02090312a06058
  | 8, 0, 13 => 0xa820060e008249c06800020060e279380c0570400e4c0e008240c0580400c1c01030c40a2e80400cfe0e008240a2e80400c640104818940580400c1caa00818620580400c1c0104814602e8000201c01030c4400570400c7e0e0081862058040380209031f8400580400c1c0104819a2058000200609030e8940570400c1c0137824240580400e4a0e008240c0580400c1c320081862058
  | 8, 0, 14 => 0x400c1c012e02424058041e8060e378240c0580400c1c011f024240580400c1c69008240c058044a4060e008240c05804038020903081560580400c1c09030e80b2880400c1c010481a4e0580402c060e008242405800020060e2a0240c0570400c0209031280a2e80400c1c0104819980580400c1cc40481874058000200209031284005700020060e290240c0570400c1c010314062058
  | 8, 0, 15 => 0x400c1c32048180a3080a8208a0307004120680400c1c09030ea56058000200619008240c0570400c1c0104b2c0c0580400c1c0137818620580400c1c01049802405800020be0e00824bc0570002016aa008240c0570400d4c0e008240c0580400c1c01048480a4180400c1c01048145cb580400c1c01048180b2a80400c1c0104818180580400c1c14008240c0580403802c40481840058
  | 8, 1, 0 => 0x40380209030c4400580400c1c094e8187405875854100307004120680400c1c0104848940580402c060e00818620580417c1c0104818400580a820060e00825d40680a820060e19004120680400c1c01048180b2e8000541003070240c3a70400e5a0e008240c0580400c1c09030c4740580400c1c01048180b2c8041e4060e008240c058000200602009800c0570417c060e0481874058
  | 8, 1, 1 => 0x400c1d2f008240c0580402c060104818940580400c1c01670240c0580400c1c4f008240a2e80400c1c0104a402405800020060e00824e20570400c840e04818740580a820060e008240c2e8001442a0801838020970400c1c01048480a5a80a820060e55004120680400c1c0104819ea0580400c1c98008240c0580400d580e008240c05800054100e008240c2070a820063f0700412068
  | 8, 1, 2 => 0x44c8060e008240c05804190060e04818740580400e620e008240c0580400c1c9f008240c0580400c1c010481a60058041081c0104818400580400c025c04818940580400c1c01030c40a41804038020903080aa0580403802094e818400580400c040e008242405800020060e00824e80570400c9e48008240c0580a820060e008240c5080400c1c012e018620580400c1c011f01862058
  | 8, 1, 3 => 0x20060e00824880570400c1c01030c494058040380209030800a4380400c1c010481a68058041901c0104818400580a820060e009bc120680400c1c01470240c058041e8060e00824240580400c1c01049b80a2e83985410030700412068044cc060e008240c05800020f40e378240c0570a820060e6b004120680a820060e008240a2e80400c1c09030e80a4380400c1c011e82424058
  | 8, 1, 4 => 0x400c040104818940580400c560e008240a2e800020060e0c0240c05704094060e008240a2e80a820160307004120680400c7e0e278240c0580400c1c019b8240c0580400c040e00818620580400c0209031280a5a8043e8060e008240c05800020060e1a804120670400c1c01048180b3680400c0209031280b1a8044d4060e008240c0580400c1c01030c6380580400c1c010481904058
  | 8, 1, 5 => 0x400e740e008240c0580400c1c4f00824e20580400c560e008240c0580400c1c019c8240c0580a820060e00824c00680400c1c09030e840058041e8060e008186205804094060e008240c058040380209030800a6a80400c1c01049780a2e80a820060e008240c4180400e700e008240c0580400c1cbc00824240580a820060e00970120680a820060e008f8120680400cfe0104818a0058
  | 8, 1, 6 => 0xa820060e008240c5a80a820060e008240c76804254060e008240c0580400c1c0103048620580400cfe0e00824240580400c1c01048480a3080a820060e008240c4a80400c1c0104cf40c0580400c1c0104cf00c0580400c1c01048e80a2e800020060e0092c0c0570400c1c012b0240c058044ec060e008240c058041141c01048180a4380400c1c010498c0a2e8041e806010481894058
  | 8, 1, 7 => 0x6b8541003070041206800020060e190240c3070400d78010481894058000200601049280a2e70400c1c0104818fa0580400c1c0104819dc0580400d4c0e00824240580a820060207004120680400c1cbc0081862058044f8060e008240c0580400c0209030489405800020060e008c40a2e70400c1c0104819000580400c1c0104819d80580400c1c01049f80a2e80403802092701840058
  | 8, 1, 8 => 0x201c09030e8400570400cfe0e00818620580400c1c3200824980580400c1c01030c40a3080411406420700412068041141c0104818400580400c1c1d008240a2e804500060e008240c0580400c1c3204818740580a820f403070041206800020063f1f0240c0570400c1c01620240a2e80400c1c010481a7e0580400c1c0104818f005804114060e0481874058041e4060e0082424058
  | 8, 1, 9 => 0x5d820060e008240c0580a820060e008240c128040380209030800a2e80400c1c01048180b28800010060e008240c05704039540104818400580400c1c1d008240c058040fc1c0104818400580400c1c0104a740c2e80400c1c0104818260580400cfe0104818940580400c1c01258240c05804340060e008240c05804038640104818400580400c02090312a4e0580400c1c09030e80a2e8
  | 8, 1, 10 => 0x400e840e008240c05804114060e009840c0580400d740e008240c05800020060e1c8240c057040380209033fc400580400c1c4f00b100c0580400c1c0104818980580a820060e5e0041206800054100307004122e70400c1c01048c40a2e80400c1c01030c40b2c804038020903140400580417c060e008240a2e804504060e008240c0580400c1c4f008242405804114060e008240c438
  | 8, 1, 11 => 0xa820067f070041206800020060e00a38120570400c1c0104d0c0c0580402c060e04818740580400c1c01048494a0580a820060e008240c30871020060e008240c0580400c1c01048145cb8804038026f0481840058041e8060e278240c0580400c1c01049b8240580400c840e008240a2e80a820060e00824240580400c1c010481a560580400c1c0104a740a2e828820060e008240c058
  | 8, 1, 12 => 0x4038023e04818400580400c02090312a8c0580400e8a0e008240c05800020060e2e8240c0570400c1c09030ea2c0580400c1c01048180ab880400c9e0104818940580400c840e2a0240c0580402c1c0104818400580400c1c5c04818740580400c1c0104814862e80400c1c0104849bc05804190060e008240a2e80400c1c4f00818620580400c1c01048180b448041140646008240c058
  | 8, 1, 13 => 0x4190060e278040c0580400c1c01048180b4880a820060104818940582c020060e008240a2e804038020930018400580400c1c01031b8620580400c1c0104818ae05800020060e009880c0570400c1c0104978240580a820060e0081862058040380209030800a4180400c1c01048180a538000208a0e008240c43700020067f00824a00570400c1c01a38240c05804038025c0481840058
  | 8, 1, 14 => 0x400c1c01048180a6a8041900619008240c058040380209030800a5a80400c1c01048800a2e80400c040e048187405804038020903128400580400c1c4f048180a3082c020060e008240c0580400c1cbc04818dc0580400c1c0104848740580400c380e008240c0580400e940e008240c0580400c1d49008240c0580400c1c01580240a2e80400c1c09030e80a5a80400c1c010498c24058
  | 8, 1, 15 => 0x20060104848940570400c1c01049380a2e80400c1c0162018fc0580400c1c0103178620580400c1c0104848f00580400c840e00824e8058040081c0104818400580400c1d4b008240c058041e8060e00824260580400c1c012e0180a5a800020060e00848620570400c1c010481a360580400c1cdf008240c0580400c1c01049f8240580400c1c01580240c0580a820060e2780412068
  | 8, 2, 0 => 0x400c1c0104d400c0580400c1c01030c69e0580400c020931818940580400c1c01030c474058041e81c01048184005804538060e008240c0580a820060e008240c6e80400c1c0162024240580400c1c0104818f605804114060e008240c2e80400c02090317894058041e8060e048187405804534060e008240c0580400c1c01030c698058
  | 9, 0, 0 => 0x400c1c01048180a5a80400c1c0104818940580400c1c01049800c0580400c1c01048180a4180400c1c012e0240c0580400c1c011f0240c0580402c060e008240c0580400c1c01378240c0580400c1c0104818a00580400c1c01048180a2e80400c1caa008240c058000201c0104818400570400c7e0e008240c0580400c1c32008240c05800020060e048187405704114060e008240c058
  | 9, 0, 1 => 0x20060e00818620570400c1c0104818fc0580400c1c0104818740580400c1c010498c0c0580400c1c0104818bc05800020060e00824240570400c1c0104818dc0580a820060e008240c0580400c1c4f008240c0580400cfe0e008240c0580400c1c01048180a3080400c1cbc008240c05800020060e008240a2e70400c1c010481824058041e8060e008240c0580400c040e008240c058
  | 9, 0, 2 => 0x400c1c01049380c0580400c1c0104818400580400c1c01048180a43804190060e008240c0580400c840e008240c0580400c1c0104a740c05800054100307004120670400c1c0104818620580417c060e008240c0580400c1c01620240c0580002006010481894057
  | 10, 0, 0 => 0x20060e008240c057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 76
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
  | 0, 0 => 0x71e00181fc3c03c3c007c1f8f780070701e6cccccccce39ce59b3ffffffffffc000000000000000000000000000ffffffff000001e3cffffe00000000000003fffff8003fe387ff9f8fffff0f0ffe0f9ffe03f01e0f803fc03fc000ffc07f0f80070701e600000000000000000
  | 0, 1 => 0xffffffffffc00000003fffff870ff0007fc000ffff0000fc0001ffc1c0e203006730cf30cc7e706e63c01c780060700000f0f001f06001fffffff0003fffc0003ffffffff3f0070701e600000000fc0000000038e000e7e3c3c3c3c00f83e78f80000000000ffffffff000000000
  | 0, 2 => 0xe001c1c0798cccccccc718c699300e387fc6070f0f0f0f03e0f81c100000000003ffffffffffffffffc0ff80039f8f0f0f0f003fff9e3ee001c000003300330038e739660c7ff8f8fe19333333331c631a64cffffe000003fffffffc000007fff8ff8873e19cccc3333e0631b9b0
  | 0, 3 => 0xff81e1fe01fc03fc03fff801f8080000000000ffffffff000000000e3f1dfcff9bfc03fc000ffc07f0ffe3800000000000000ffe0f80001ffe21c079b33333330718c6e6cc0fc007c1ff00ff00ff03ff0003cfc000000003c3c00003f000078f00ff8783e00ff00ff0003fff9fc3
  | 0, 4 => 0x3f01e0f80003fc03fff003f80f380070701e6ffffffffe39ce5fbfffffe1c079800000003fffff8003f0077fc000ffff0000fc0001ffc1c703e31f870f0f0f0c7e0f8e1cbf0007fc0000000ffff03fffe003038e000e7e03c3c3c3ff07c1870400007fffffffffffff000001fff
  | 0, 5 => 0xe001de3f864cccccccf8e739193380070701e60000000000000000000001fffffc00000003fffff8003ffff87000000000000fffffe000fc01dff079bfffc0003f00007ff00fc0783e00ffffffff03ff01ffffc00000fffc0003fffff0000000c7ff8f8fe19cccccccce39ce59b3
  | 0, 6 => 0xfc71fff181c0c3c0c3ff00c18103f00700000000000000fc0000000ffffffffffc00000003f0000000380070701e600000000e000000000000000078000000000000000003ffffffffffff00ff0003ff01fc3fc71fff181c3c3c3c3ff07c187040fc0783e0000000000000000000
  | 0, 7 => 0xfff01fff803fffffc03fffc07ffc0000780000ff000000000001fc01ffe3e3ffe7cfcfcfcc7f8fef9f80e380038183030303000601860c038e0000003c3c000000f83e78f3f03f87c1ff00ff00fffc00fe03c03f00000003300330000ffc0660f80070701e6c0c0c0c0e39ce5832
  | 0, 8 => 0xe001c1c0798000000000e0380003f0007fc00000000000fc0000000ffffffffffc00000003fffff800380070701e600000000e39ce4000ffffe00000000000000000000003ffffffffffffff0000fc0001ffcfc001ff0000000000000000000000000000000ffffffff000001fff
  | 0, 9 => 0x3fe1e0ffe3ffc3ffc00fffe7ffc0e00003800f000f00003e001e02e001c1c07980000000000000000380070701e6cc00cc00039c01983038e000e7e3f3c3f3c00ff3e7efc0fff803fff0000ffff03fffe00303f01e3f867fccffccc0ffc07f3c0000780000fff00000000001ffc
  | 0, 10 => 0xfffffffffff300330000e700660c0e387fffffffffffff03e0f9fff0000000e7e3c3c3c3c00000078f80fc0783e00ff000000000001fc01ffe3e3f864000000000000000000fc0783e000000000003ff00000e001c1c079bfffffffffffffffff8000070000cccc0000e000019b0
  | 0, 11 => 0xffffe1c079b33333333fffffe6cf800700000000000000e39ce400003f01e0f803ffc3fc000ffc07ffffffffffffff0f0f0f003e0f9e3ee001c1c079b030303000e03860c80e380039f80000000000000000000001e00003fc0330000e7007f0c7ff8f8fe19fffffffffffffffff
  | 0, 12 => 0x1ffe3e3f864cccffffc7ffff993ffff8f8fe1933333333fc631a64c03fe0000000000000000fffe0003ffff8039f8f0f0f0f0ffffffe3e038e0000000000000000f83e00000e380039f8f0f00000000001e3c038e000e7e0000000000f83e00000000000000f0f00000000001e3c
  | 0, 13 => 0x3f00000000000000000ffc000000000000000cc00cc00039c019831c0e203006400cc00cc70006803000000001e0f0f0c0c00380e1e3e1ffe3fffffffffffffc718c6fffc00007fffff0000000000000000003f01fffffffffffffc0ffc07ffc0000783e00ff00ff00000001fc3
  | 0, 14 => 0xfc0fe1f07fc00000003f003f80000000000000cccccccce39ce59b303fe1e0f863fcc3fcc00ffc67f3f80070701e6cccc0000e000019b003f01e0f803ffffffffffffffffc0000000000ff00ff0003ff01fc300000000783330333000e73866cc7ff8f8fe19f3f333331c631be7c
  | 0, 15 => 0xfc01dff079bffff3333fe7397ffc00000001e0c0c0c0c00380e18321c703e318040c0c0c0c700c081038007000000cc00cc00039c01983ffffffffffc000000038e7390003fffff83e00ff00ff00fffffffc3fffffe3f864cccccccffffff99307ff8800000000000001c631a000
  | 1, 0 => 0xe001c1c079b333333300000066cf8007070000cccccc00e39ce59b31ffe3e3f8640c0ccccc718c681007ff8f8fe19333300001c000064ce001dfffffc00000000000000000000078fe193333333300000064c00000000783300330000e700660c00000000000000ffff03fffe003
  | 1, 1 => 0xffffe00000000000003f0000000380070701e6fcfccccce39ce5fbffc01e1f001c003c003ff000180000000000000cc00cc00039ce198300000000000000000000000000000e380039f8ffffffff03e0f9fff038e000e7e3ffc3ffc00fffe7ffc0e380039f800000000000000000
  | 1, 2 => 0x3f00000000000000000ffc000000ff8f8fe193333333300631a64cffffe00000330033003fffffe60c00007fc6070f0f0f0f0000001c100000000000cccccccc718c699300000000000ffffffff000001fffe001c1c079b3333ffff8ffffe6cfffffffffff333333331c631a64c
  | 1, 3 => 0xe3f1de0f803fc03fc038fff97f0f80070701e6ccccccccffffff9b3fffffffffff333333338e73966cf800707c1ffccffccffe39ce59bffc71fff00003c3c0003f07c187000ff8003ff80000fff003fff8003e001c1c079bf3f3f3f38ff3f7eff8fc700000000000000e3ffe4000
  | 1, 4 => 0x1ffe3e3f864c0c0c0c0018061833fff8fffe19ffff3333fc631bffc1c001e30000cccc00007000019300000780000ff000000000001fc0e001c1c079b300330038e739660c7ff8f8fe1933ff33fffc63fe67cfffffffffff33333333fffffe6cc00000000000f0f0f0ffc1f061c1
  | 1, 5 => 0xe001c000000000000038e7390003ffff80000000000000fffffe000038e000e7e3c3c3fffc0fffff8fff0007ffffffffffffffc0001fff00001ff0003fffc0000000007ff3f00000000000000000fc0000000fc01c1f079803fc0333f003900f3f000000000fffffffffffffffff
  | 1, 6 => 0xfc71fff181c00000003f07c18000000007c1ff00ff00ff00000003ce00001c000000000000000000003f03f87c1ff00ff0000fc000003ce001c1c079bffffffff8e7397ffc0e38003ffff0f0ffff03e0f9e3ffc001ff0003fffc0003f00007ff38e3f0739fef0f0f0f003e0f9e3e
  | 1, 7 => 0x3f01e0f803fc03fffc0ffffff0ff0077fc0060f0f0c0cfc1c041c1e00001c0783333333038e73866cf8fc77f3fe6ffccffcce3ffe5ff3ffffe000003ffffffffffffffffc000000000000000000fffffe000fc71fff181c3c3c0003f00000703800700000000000000000000000
  | 1, 8 => 0xffffffffffc00000000718c6800380070001e0ccc0ccc0e39ce59b3fc01e1f07fc03fc03fff000180f38e3f0739fefcfcfcfce3fcfdfbfe001c1c079bff33ff338fff97fcc7ff8f8fe19ffffffff1c631bfffe001c0000000000000000000000380070701e6cccc0000e39ce59b0
  | 1, 9 => 0xe001c1c079bffff3333fe7397fffffffffffff0000000003ff000001ffe3e3f864cc00cc00018c019000000003fff0000ffff000000003ffffffffffc000000000f83e00007ff8ffffff33ff33ff1c631a67ce001c1c079b333330038e70066cff0070701e6ccccccccff9ce59b3
  | 1, 10 => 0xfc001ff0003ffffffffffffffffc0000000000ffff0000fc0001ffcfc001ff0003fffffffff00007fff80070701e6ccccc0c0e380e19b2fc01fff181c3c3c3c3ff0001870780077fffffffffffffe39ce5fff000001c079b333333300000066cfffff800000f0f00000ffffffe3c
  | 1, 11 => 0x1ffe3e3f867fccffccc7ffc6ff3c0fc0783e0033003300006300640038e000e7e3c3c3c3c00f83e78f80000000000ffffffff03fffffff0000000078000000000000000003f0007fc607ffff0f0ffc0001ffde001c1c079b3f3f3f3ffe7f9e7cc00000001e0f0f00000000001e3c
  | 1, 12 => 0x3fe1e0f860ccc0ccc0018c6193380070701e6c000c000038001802e001c1c079b30000000000006600000000000000ff00fffc00fe03c03fe200ffe7c3c3cfcc0f8fef8f800007ffffffffffffffffffffff03ffe00fffc000000000ffff800380070701e6f0f00000000001e3c
  | 1, 13 => 0xfc01e1f079f333f333ffe739e6cfffffffffffcccc0000e000019b003ffe00e7e00003c3c00ffff800bffffffffffc0c0c0c00380e1832038e000e7e3ffffffffffffffffc0000000000f0f0f0f003e0f9e3e1ffe3e0f800cc00cc00718c699000fc0783e00ffffffff03ff01fff
  | 1, 14 => 0xfc0fe1c079803300333f003f80c00fc0783fe0ffc0ffc003ffe1ff303fe200f8640000cccc018c68003f0070701e6000000000000000001ffe3e3f864fcfcfcfff1fc79f340fc0783e00fff0fff003fff9fffe001c1c079b030000000000060c380070701e6ccffccffff9cff9bf
  | 1, 15 => 0xffffffffffffffffffc000007fff80070701e6ccc0ccc0039ce19b300000000783030303000e03860c87ff8f8fe19000000001c631a00003fe3e0f867fc03fccc0ffc6ff0fffff803800f000f000ffffffe02ffffffff87cccfcccfff18c79933f007ffc007ffff000ffc0007ffc
  | 2, 0 => 0xfffe1ffffe3ffffffc3ffffe7fffffff8000000000000003e0f8000038e1e0e7e3ffc3c3c00f83e7ffb8e380739f8fcfcf0f0e3e0f9fbe0001c000798000333300e739000fffff870000cccc0000ffffff9b0e001c1c0798000000000e7000003f00700000000000000ff9ce4000
  | 2, 1 => 0xfffffe00003fc000003fffffff03fffffffffff000f00003e001e02e001dfc079bff3333338e7397fcff0077fc1e600000000000000000ff8e1ffe7e000000000000000003fffffff9f8fffff0f0ffffffffe03fe1e0ffe3fc03fc000ffc07f0f8e3f0039f8f0f0f0f0e3fcfde3e
  | 2, 2 => 0xe001c1c0003333000038e73966c380070701e600cc00cce000e4030e38fc1c079b333333338ff3f66cffe380039f8f0f0f0f0ffe0f9e3efffffff079bffff3333ffffffffffffffffffffcfcfcfce3fcfdfbfe381c1ce79bf333f3338ff397ecfffff8039f8f0f0f0f003e0f9e3e
  | 2, 3 => 0xffffe1c0798000000000000000038e3f00000000000000e3fcfc000ffffe000000000000000ffc0000380070700060c0c0c0ce01c04181fc71e00000000000003f07c180000fff803fff00000000000000000ff8fdffe7fbfffff3f3fff3f7fffffff8039f800000000000000000
  | 2, 4 => 0x3ffe000000000000000ffff8003f0007fc1e0ffffc0c0ff80e1ffefffffff0003fffc0003f00007ff38fff7f3ffefffcfffce3fffdfff000e00007e003c003c00003e00f3ffff8039f800000000fffffe000e38fc1ce7fb333333338e73966cfffffffffffffccffcce3ffe5ff3
  | 2, 5 => 0xfffffffffffffc3ffc00fffe7fffffffffc00000000000000000000fffffffffffffff3333fe7397ffff1c7ffc60700000000000000000fc0fe00000000000003f003f80038e3f0739fe00000000000000000fffffe0ffe3ffc3ffc3ffffffffff03f87c1ff00000000000000000
  | 2, 6 => 0xff8e1ffe7e3c3c3c3c00f83e78fb8fc77f3fe600000000000000000fffffff000000000003fffff800380070001e0c0c0c0c0e39ce5832ffffffcff9bff33ff33fffffffcffffffffffff0f0f0f0ffffffe3eff8e1ffe7e3fffc0003f00007ff380000701e0ccccc0c0e380e19b2
  | 2, 7 => 0xffffe000000000000038e7390003ffff8001e0c0c0c0c0ffffff832e3f1dfcff9b333333338e73966cffffffffffff0f00000000001e3cffffffff803fffffc03ffffffffffe387fc000ffff0000ffe0f9ffc03fe1e0ffe3c3c3c3c00f83e78fbfffffffffffffff0f0ffe0f9ffe
  | 2, 8 => 0xffffffffffffc000000000007f000e380039f80000f0f003e0f8002fc01dff0003fffc0003fe7397ff00ff8783ff800000000000000000fc01dff079b333333338e73966cfffffffffffffffff00ffff01fffffffe1ce7fbf3f3f3f3ffffffeffffffffffffff00ff00fffffffc3
  | 2, 9 => 0x701e018003c003c00007c00707fffff83e0000000000fffffe000ffffffffffffffc0003ffffffff3f0007fc0000f0f0000fc00001c0e3f1c1c079b333333338fff966cfffc77fffe6ffffffccffffe5ffffffffe0f803fc03fc000ffc07f0ffffff83e0000000000000000000
  | 2, 10 => 0x3ffff8701e6cccccccce39ce59b3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2555a45593fc3c03c3c92e8bf8f7824f0f0be6cccccccce39ce59b3ffffffffffeaaaaaaa80842054aedd34d5f55dffffffffb5ea7fe3cffffe80020155555557fffffab53feb97ff9f8fffff0f0ffe5f9ffe4bf09e8f88bfc03fc012ffc07f0fdf7fdfffffaaaaaaaa02108152b
  | 0, 1 => 0x48b2ca82a880000000128560070ff4907fd048ffff0000fca529ffc549ca2b28ef30cf30cd5e706e63c014680060700000f0f001a06001fffffff4323fffd5557ffffffff3f6df2f0be6dddd8888feb5a9bf7278e445e7e3c3c3c3c09f83e78fa4924c4a515ffffffff914a56000
  | 0, 2 => 0xe093c3c2f9a6666666479ce6cd9c9e394e86875a5a5a5a27e0f8b150000000000155555557f7bdfab51bffb3179f8f5f0f5f06ffff9efee093c282a8b311331138e739664c7db0f0f419333333331c631a64cffffe8002000000000008420000389208f2451cccc3333e0c6339b0
  | 0, 3 => 0x9381252e097c03fc03e4f801f80b4b66ceaf37ffffffff935a57103ebf3dfcff9bfe23fe212ffe07f8ffeb920008055555050ffe5f8ad41f6c2bc2d9a66666664718c6cd9d2fc225c15d55aa55aa4bff00ae8fd240c54123d7d40003f294a7bf1bffb7a3ea2ff50ff506ffff9fd7
  | 0, 4 => 0x4bf09e8f88aa956a956d841fd45fdf7fdffffffffffffff7fefffbfffffebc2f9b77777777fffffefdff6df7fd0c8ffff0000feb5a9ffc38e278637870f0f0f0cee0f8e1cbf4907fd048aaaa5555014a57528278e445e7e296969697683e1d3a800005fff7faaaaaaaa00000152b
  | 0, 5 => 0xe093d43d2659999999b8e7393263824f0f0be688888888021081123000017ffdfffffffffff7bdfffffffffaf00c0dddd5555ffffffbf4fdb7dff6fbbfffe2223fad6a7ffffff6ffff7fffffffffffff7fffffd24080bcdd5556aaabf294a2b5c7db0f0f41966666666e18c64c98
  | 0, 6 => 0x986139210140c3c0c3e600c18103f6df20008055550000feb5a8ad4ffffffffffffffeaaabfad6a7fff824f0f0be6cccc8888e294a19b36092c2c2f8a2202220008420448fffffffffffffaaffaa4bff81febd871bba181c3c3c3c3f607c187052fc27a3e22aa00aa00021001503
  | 0, 7 => 0xfff49fff9abfffffc03fffca7ffd24807a1000ff00000048a501fc03fee7c7f7e7cfcfcfccff8fef9f81c301070183030303004601860c278e4454323c3c141409f83e78f2d03d85c1dd00ff00ffb400fe03c4bf08a8288b740374012ffc06f0f824f0f0be6cccccccce39ce59b3
  | 0, 8 => 0xe093c3c2f9b232323208e43864cff4907fd048ffff0000fca529ffcffffffffffffffffffffffffffff824f0f0be6cccccccce39ce59b3ffffe80020000000000084200003ffffffffffffffaaaafeb5a9ffffd241ff4122aaa800000000054a24924c4a515ffffffff914a56000
  | 0, 9 => 0x6ffededffebffc3ffc1bfffe7ffc0e00103820f000f00003e001e02e597c7d6fbaa2a222200842054af824f0f0be6cc88cc88439c819a3679ec6defebf3c3f3c19ff3e7efc0b6f802fb70000ffff035ad60034bf09ebf8effc8bfc892ffc07f2db4907b5048fff000006ca529ffc
  | 0, 10 => 0xfffffffffffbaabbaa90e72076ac9e395ffffffafafafa27e0f9f3f0000045e5e2828282800000050a92fc27a3e22ff00aa004ab501fc31f6c3c3d064888888880000010212fc27a3e22ff00ff004bff01fc3e093c3c2f9b77777777fffffefdf80000f0040cccc0000e084219b0
  | 0, 11 => 0xffffebc2f9b77777777fffffefdf824f00008044444444e39ce48906ff49edf9abffc3fc01bffca7ffffffffffffffafafafa27f0f9f3fe093c3c2f9b232323208e43864cc9e391179f8a0a0a0a002008142a49b09e8688bfc0330012ef407f0c7db0f0f41977777777fdef7eedc
  | 0, 12 => 0x1f6c3c3d064cccddddc75ad79933fdb0f0f41977773333fce73aedc6ffec80020155415541bfffe2b53ffffb179f8f5f5f5f5ffffffefe278e4000201414141409f83e28509e391179f8f0f0a0a026a0a9e3e278e445e7e3c3c3c3c09f83e78f89410115048f0f0000024a029e3c
  | 0, 13 => 0x4bf08800001540154012ffc02b0102420a0a22cc00cc00439c01983140c203006400cc00cc50006803096191159e8f0f0c0c027a0e9e3e1f6c3fffdfeeeeeeeec718c6ddbc00005fff7faaaaaaaa00000152b4bf09fffdfffeabfea92ffc07fac00005a3e22aa00aa00000001503
  | 0, 14 => 0xb40f617077403fc03fed003f80f0000000000044444444e18c648904ffc9e9f8ebfcc3fcc13ffc67f3f824f0f0be6cccc8888e294a19b34bf09e8f88bfd57fd57fffdfff5c00000000005500550049ef00ac06092c2c2f8b330333018e73866ccfdb0f1f459f3f333333ce33be7c
  | 0, 15 => 0xfdb7dff6fbbffff3333fef7b7ffc82090109e0c0c0c0c02380e1832186038210040c0c0c0c600c08103824f0a0aa2cc00cc00439c81983fffffffffffbbbbbbbb8e73976effffffa3ea2ff55ff55fffffffd7fffffc3d265dddddddffffffbb707db0a00000111111111c631a244
  | 1, 0 => 0xe093c3c2f9a2222222008420448f824f0f0ae2cccccc44e39ce59b31a6838290440c0ccccc610c481007db0f0f419333322221c210864ce093d7ffffeaaaaaaa80842054ac000050f419222222220000004086092c2c2f8b320332010e720668c000000000000005555014a56000
  | 1, 1 => 0xffffe80020155540003fad6a2b53965f1f5beefcfccccce7bcedfbf90012120014003c003e400018001824b0a0aa2cc40cc40639ce19934090828288a2002200008400440c9e391179f8f0f0f0f027e0f9e3e278e445e7e3d7c3d7c1bfbfe7bf89e391179f8f0f0a0a026a0a9e3e
  | 1, 2 => 0x4bf08a8288b740374012ffc06f0c0920d0f41922223333004212408ffffea82a8b75577557fffffef5c00004e86070a0a0a0a0000001010000000000044444444718c68910000000000000000000000000000e093c3c2f9b333377778f7bde6cfffffffffffbbbbbbbb1e739b76f
  | 1, 3 => 0xebf3de8fa8bfd13fd13afff97f4f824f0f0be6ddddddddffffffbf7fffffffffffbbbbbbbb8e73976ef824f0fcbffcceecceee39ce59bbd871bba00003c3c1417607c187000b6b002fb20000fff0035ad0003e093c3c2f9b737373739ff3f6edfafcf20008055445544ebffe4ad0
  | 1, 4 => 0x1f6c3c3d064c8c8c8c8118061833fdb0fff459ffff3333fce73bffc1d241c34020cccc000070842193126c27a1a22ff0088004ab501fc3e093c3c2f9b333333338e73966cc7db0f0f41933773377bc637e65cfffffffffffffffffffffffffffc000000000005050505d80f060c0
  | 1, 5 => 0xe093c282a8b311331138e739664fffffaa0aa2dd55dd55ffffffbd7278e445e7e3c3c3d7d49fabff8fbf4907fff7fffffaaaafca529fff000017f4122aaa800000000054a3f49020000055550000fca528ad4b407417073003fc0332d003b00f3f49020000055555555fdef7ead4
  | 1, 6 => 0xd871bba181c3c3c3c3f607c18704000005c15d00aa00aa000000028e00003c010222200000000004482d03d85c1dd00ff00aab400a803ce093c3c2f9b333333338e73966cc9e39117ffff0f0fafa27e0f9e3ffdb49ff69abfffe2003fad4a7fff9e7f1f7bfef8f8f8f827f0f9f3f
  | 1, 7 => 0x4bf09e8f88bfc03fd552ffd5ff0f60c66e82060f0f0c0cd81d041c1e092c3c2f8b333333038e73866cfafcf7f3fe6ffccffccebffe5ff3ffffe80020155555557fffffab50000000000055555555fdef7ead4d871bba181c3c3c282b605400707824f00008000000000021080000
  | 1, 8 => 0xffffffffffeeeeeeeec79ce6ddbf824f0b0be2ccc4ccc4e39ce59b39001217057402bc02be4000180a39e7f1f7bfefcfcfcfce7fcfdfbfe093c3c2f9b77337733afff96fcc7db0f0f419333333331c631a64ce093c282a8a2002200008420440f824f0f0be6cccccccce39ce59b3
  | 1, 9 => 0xe093c3c2f9b77773333fef7b6fdfffffffffffffaaffaa4bff81feb1f6c3c3d064cc88cc88218c019200000002f370000aaaa000000003fffffffffffebebebe89fc3e7cfc7db0f5f55d33bb33bb1c631a66ce093c3c2f9b333332238e72866cff6df2f0be6ddddccccffbdedbf7
  | 1, 10 => 0xfd241ff4123fffd5557f7bdffff0000000000055550000fca528ad4fd241ff4123fffc0003f294a7ff3824f0f0be6ccccc8c8e394e19b3900133a181c283c283e400018407824f5fffffeeeeeeeee39ce5dbb000003c2d9a2222222000000448fffffb150c8f5f55555ffffffefc
  | 1, 11 => 0x5ffcbebf8effccffccd7ffc6ff3c2d8070340033003300086300640679ec6defebe3c3e3c09fc3e7cfc000000000000005555014a56000208240427820202020008020408bf4907fd64fffff0a0afca529ffde093c3c2f9b37373737ee7f9e7cc96191159e8f0f0808026a0a9e3e
  | 1, 12 => 0xf6c1c1d060ccc0ccc0318c61933824f0f0be6c888c888039081923e093c3c2f9b322222210a520668c000000000000550055b4007e01427ce645f7e7c3c3cfcc9f8bef8f800005fff7ffffffffffdef7ffff02dbe00bedc0003fffc0d6b5800f965f1f5beef8f8888826b0a9f3f
  | 1, 13 => 0xf093e3e2f9f333f333fce739e6cfffffffffffeeeeaaaae294a1dbb02dbe00a6c00003d7d40d6b5800bffffffffffeaeaeaea2390e1d3b278e445e7e3d7d7d7d7ffbfffbf800000000005050505025e078a141f6c3c0d000cc44cc44718c699112fc27a3e22ff00ff004bff01fc3
  | 1, 14 => 0xb40f614071003740376d003f80d1afcb7b3fe2ffc0ffc06bffe1ff3024820090440000cccc010848003f6df2f0be6888888880210811231f6c3c3d064dcdcdcdf71bc79b312fc27a3e22ff50ff506fff79fd7e093c3c2f9b232222208a42864cf824f0f0be6ccddccddf79cff9b7
  | 1, 15 => 0xffffffffffeaaaaaaa80842054af824f0f0be6ccc8ccc8639ce19b36092c2c2f8b230323008e43864cc7db0f0f419333333331c631a64c4bf8be8f8cffc03fccd2ffc4ff0fffffb038a0f555f555ffffffed69f6d3d3d074ccfcccfe718c79933f494ffd04dffff000ffca52fffc
  | 2, 0 => 0xfffedffffebffffffc3ffffe7fffffffa000805050505027f0f8a146fae5ede7e3ffc3c3c1bf97e7ffb9e391f79f8fcfcf0f0e7e4f9fbe0093c002e98000333300c631000fffffaf00c0dddd5555ffffffbf4e093c3c2f9b322332210e720668ff6df20008055554444ffbdecad4
  | 2, 1 => 0xfffffe84203fd555557fffffff53fffffffffffaaafaaa03f081f2be9b3dfc6f9bff333333aef797fcff6df7fdbeeaaaa888802108152bffae5ffe7e2aaaa82800802054abfffffff9f8fffff5f5ffffffffe6ffededffebfe83fe812ffe07faf9e7f1179f8f4f4f4f4e7fcfdebe
  | 2, 2 => 0xe093c3c0303333111138e73966c2800d0501c400cc00cca000e4030e79fc3c2f9b737373739ff3f6edffeb93179f8f5f5f0f0ffe5f9efefffffff6fbbffff7777ffffffffffffffffffffefefefee7fcfdfbfe393c7cef9bf333f3338ff397ecfffffb179f8f0f0f0f027f0f9e3e
  | 2, 3 => 0xffffebc2f9a2222222008420448f9e7f00008054545454e7fcfca94ffffe800201540154012ffe02b0300460e02060c0c0c0cc01c04181d871a80000014141417607c183000b6f802fb70000aaaa021080003ffbfdffeffbfffff3f3fff7f7fffffffb179f8a0a0a0a002108142a
  | 2, 4 => 0x2dbe000200000155540d6b58003f6997fd9e8ffffc0c0ffa5e9ffefffffff4323fffc0003fad6a7ff3bfff7f7ffefffcfffceffffdfff240e405076003c003c09003e00f3ffffb179f8f5f5f5f5ffffffefee79fc7deffbb3b3b3b38e73976efffffffffffffeeffeeebffe5ffb
  | 2, 5 => 0xfffffffffffffebffe9bfffe7fffffffffd0c8aaaa0000021081528fffffffffffffffbbbbfef7b7fff61c6ee86070a0a0a0a001000101b40f600020001540156d003f80539e7f1f7bfea8a8a8a802108152bfffffedffebffd7ffd7ffffffffed03d85c1dd00aa00aa000080028
  | 2, 6 => 0xffae5ffe7e3ebebc3c09f83e7cfbafcf7f3fe6aa88aa88021081523fffffff4323fffd5557ffffffff3824f0109e0c4c4c4c4e39ce58b2ffffffcff9bff77ff77fffffffdffffffffffffffffffffffffffffffae5ffe7e3fffe8283fa96a7ffb82090f09e0ccccc0c0e384e19b2
  | 2, 7 => 0xffffe800201111111138e7392243ffffa109e0d5d5d5d5ffffffaf6ebf3dfcff9bbb33bb338e73976cffffffffffffafaaaaa26b0a9f3fffffffffbabfffffd57ffffffffffeb97fd0c8ffff5050ffe5f9ffc6ffededffebebc3ebc09fc3e7cfffffffffffffffffafafff5f9fff
  | 2, 8 => 0xffffffffffffeaaaaa92ad607fac0a290029b00000f0f00340d0002fdb7dff4323fffd1113fef7b7ff1bffb7b7ffaaaa0aaa002108152bfdb7dff6fbbbbbb33338e73976efffffffffffffffffaaffffa9fffffffefdeffbf7f7f7f7ffffffffffffffffffffffffffffffffffff
  | 2, 9 => 0x48709a818083c003c01207c00707fffffa3ea2ff55ff55fffffffd7ffffffffffffffffffffffffffff60806e80000f0f0000d805001c0ebf3cbc2f9b77337733afff96fcfffdf7fffeeffffffccffffedffffffffe8fa8bfc03fc012ffe07f0ffffffa3ea2aa00aa00021081503
  | 2, 10 => 0x3ffffaf0be6cccccccce39ce59b3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 337 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 337 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 337 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 337 then wireAt i else 0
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
  | 6 => 6
  | 7 => 537
  | 8 => 581
  | 9 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe93b85b5df824d9fa98d22095cb52d1555f1f0d70003ca91
  | 7, 0 => 0x1b5765041b56186d1b2429571abab8251a95aa831a8bf3a019f6988819a3723619011df918c4be3a188ddd571744b8a917291e9616d9da46166030cc15e7beba15d297c9154ba2b414d6184c14a526e313db80c413a9910b128d62b5126ee6ee12244500120d0f3e116af14110c5f782100e52e10fdcf1730fa5401f0e68cf550e2526c20d943bdc0d69f8b30c894e7e0c51f0e90c22cb6f0ac65b250a9cbbfd0a899ff4098bc15f09380fd4092bffe9086f3aa90864d64e08439c0e079798d607950f8f064302cb06121adf05adbcb60508f76c04c274a2047966d903b4ae7b03ab2eb502d6b59702cd2a11029be8b60285c8da0217f6ea01c0a2e700e6e354
  | 7, 1 => 0x3a12801f3944da05375409f4372418d337235dc334cc2cbc347ab70e341521d8335a973e328181fc327dfa053245056c30e893b330166e862f4f3ae72eae8b412ea2529b2e31ebd12d8fa4172d404b2c2d3c4e342d0125432cc663a72c9534402c89e7172c5edd722ba14e5f2aff62512ad8a0572acf5be02aaf751729ffda8d29ef0c8229c92c4f28e7344628d519c928ab0abf282e8b20279c0d672792ed33278b7ca527805611274327e326d21f0125302d0b24f5ea6823d66c0123a126b02335644721e86689218e6eda210055f020a45b0a2095c4822086e9f0200418631fdd55ed1ec5cdd51daf3f791cbc460c1c9b82401c1b4f211c072f171bd7173a
  | 7, 2 => 0x58c271c2585f81d557e9e983578501455767d8d7575d120a57589504562127cf55e5f96d54dbdb8654663b8f53b74a9a53387eaa52ffcd5b528bda6c5263eb3151a1f3b550bac269508cb812505c8c79502950cc4fe2b4ad4f9ad1f84f794c924f6d14b64f594f494dabed604d7ce0cc4d5c74de4d34ddb04cdeec904ca8ccdc4c84b7a04bb054c54b6671c54b49022a4abd17144ab6d73b4a50ca29498c6bec48471d1647fa2491467018b6436df6ca428bfec14193f4d4415f7a8a4128b85840b9507d4094529b404389863f8ec7693f4904683ee93cf43e9ab4e33df1af803de036ca3da1925e3d6d90453cd24bcf3cc63f523b71b4d33b0067963ac20c3b
  | 7, 3 => 0x75997a107554fc9474d4d27e74ce077f73da92ed736600f47332ee94725cb80172311bb171b9222871a14ffc715db38f70ed560c7086f366705bd5bb6d95e93e6d33b51a6cf2dada6bdcb7e06ba5a53a6b7413c26b181bb96a43689a6a37df896a0c04bf697f52fd68fe19c468f20d47679e9220679d2e7c6788e50e66e3910766b815de65f834e665a07173647e4f7463e67dd563e0daa36275a1f861dfb50660fcf78960fa863460ae44c56069481f5fe378585f2e7e875e588f0c5e248cf35e21f32a5dfc1d035dd1ec855d81b6995d2a089a5d2251fb5c51bbdd5c19f3645bffbf695b7021465aa9b1995a3f1ea559b2f5d3596e5c37593c8cc25908c12d
  | 7, 4 => 0x92cbdb9a92584caa9254013c9250f5f591a06b6c9066cae38f9cdb348e2be50c8e1e958b8e112fb38df3f5888cc2aff78c5bedf68b02c9b08a36db318971714d88ea6e9b883da61f883a1e2887e6404787c9891e875bae1686e6653886a4b7d68698f625868e9052845e76be83d55b4e83b3d1098395fa12836a643882ddfc28828287ca823ec0d7806b993a8026bfd58021e164800e90317fefb15a7fe57b357fbbfeb07ea358697e0913087d6d98b07cff4c067c8e66227c5a822b7c51e9927c23b9497bfef9227b92d5907b2d98fc7b1569587af61b537ad9c9cf7a180f4e79a807f8798842d378af36c17827639378273e6276689af475b65fd375ad6749
  | 7, 5 => 0xb4098ec8b398956eb30afdeab2b75b7eb2ab3aa7b121f52cb00631f0afbaf1aeaf1f112caedbb414adf88a58adc1bc9cadbe34a5ac5bd2c7ac52b293aba21d90aa5056b2aa393c06a92095bfa890d603a8069e47a7f529a7a696b787a5efafb7a5475634a4c3c76aa46037bda454e127a3e7e7a7a2836283a20951b7a1bba7cca11191f4a0d8e4b1a0c6f477a016b7669f9ed0dc9f473ef19f0023059e0341399d4562d09d09b6859ce760869c54b09a9c1db3cb9b69b2ca9af4199e9a5a1d339966336f98c73ed098935c5e9886f9ef984822e4975b89c197457b0a96e4dc7b9699924595ffada995faf2c59598196695100f30949cb6d393ce17f79329b468
  | 7, 6 => 0xd3e96be5d3c5372bd1f036bad17891dad168923cd12d17d1d126340dcfd87c68cf1008b0ceaf8706cd77485ecd3d5fe9cd3bfd52cd184e09cd12cf75cd09af41caf6788dc9c5cd65c9a734e5c8df6f7dc8b49109c8807e8fc844a082c81f2730c7bf2e41c7a5d554c75d741fc74f970ac625b09dc5fd51b4c4cca68cc38757b6c3455f8dc2c5603ac1ef4465c18604b2c17df125c1498822c11c134cbe57f228bddaf3d7bdcc3961bda6d551bbc864ccbb83c426bb3418a8b9944523b9375b9fb8e1ccfeb8adcae5b89cd3d3b8734063b831c61bb7a1f54db78e6097b777c4cfb7551651b73af671b673bd26b5c72fceb5a4d64fb5663557b4eaa2aab4b41887
  | 7, 7 => 0xf55246cef51b9b1bf4e3d6c4f4c404daf494a606f42db7bff4216b0bf35e7998f1dab175f0b3f493f09c7637eeb9d944edd511b0edb1d2a7edaa811feda1b045ed755617ec1a5c24ebd59006eba35667eb81f638ea58daf6e9e8a78fe9d2a346e8d49d57e772088ce5e7e021e580e850e54fd431e453c108e4205b86e3cd5a8ae2af0371e293de15e23d0160e11b01c6e10370dce02fe6a6df67e000de5dd1ffddb5dc98dd17d239dc9f5b07dc826413dc185a64dbf4f892db17a115da78801eda706628da6eb927d9521e35d7afbafdd7835ce7d74b9fccd739dc77d723b091d61f5ae6d600ba5dd57f5945d528abd2d508b2f7d4a27a0dd42cda16d40d082c
  | 7, 8 => 0xffed5e5cffd52eb8ffcb5020fed634b2fe427481fdb14dcafd04cf7ffccf5712fbb3eaeffb70e3a1faa06856fa6d2ca9f9deadd5f9494da8f905cab7f8e8983af89f776ef85ab196f8029c7af7daad3ff7cea0c2f72cb833f6b09231f6819ca5f55976bb
  | 8, 0 => 0x1c8ec7671c4397801b5837d81aea0a4d1ab0bdc01a69146e1a5449f41a1f6756194af0fa19056fde18d98dac182751241783eafc168f19c1166637bb165c0719155b231b1526407d13e066d313e03d4012afea60121250461203cd3d11f56dd811984aaf11337061102bbd8d100ddd37100673930fd78a7a0fccaf800f3fa5900ebc67fb0dd52f760d82bce40bfe0a830b2a663c0b0609310a1fa6d609d68ccf09b19a3509362f25090539cd0833f08107db97c8074f616d06313f6305dedabf04d926380449746d036a186102aad2c5029f3d0302364b0c0163536b011ae94c0109c30d00e490f200af7f79006724390028e6e600274461001a2430000a0205
  | 8, 1 => 0x3d0801793cecc7523cd658e83c82caf53c1a0eb13b7a38d33b20111c3a93fdb63a5d6d8d3958a0f3386f3fd6378e462f37839df336b8da2f3674907336703f89360eea82351f4ba53517af4534a6bbf3348ca9593158e5f730ef0df930bd70412efb36e42eeb9d9e2ee480802ecb0af82de250752d137bb42cb507312c54b4db2be090c12b6edaf12ae4618f2ad6a3842a23fcd82a134ad929c14690298a64c92946da27292cd5a028f77bf626e769e82603f20d25eb3ab6254a64ef24582c842406283b23c8f7f12337f35b22a83ace22643afd21d1e5fa211ed87820e76f151fa9e4991f5f298b1f233dd11f1de2f31e4a28f41dedaf2f1d6b14241d29cf89
  | 8, 2 => 0x5968daf458d9d41758afec95586cdc5d583a9aa15790b90a57273c375709eed657071c3856f6dacc56dcfc7456d70d6f55ca6f1f54faa4b6546fb41b5464510052f4ce4052d9dbb352c74340529792315193eedc5169f3c25148bef54fd860234f47666b4ef8d9b44d654bd94d2c78994d1f0d0a4b7de2204b68370a4a3e124249e3d24e49ae78a4493fdda948c7664a479eb2bf4732c7a146710d20466ebc01462e36a14601619d455186bb454ab35b45189047451304ac44fac76443ce3f7143007ac44273a13c4210a9cf42012852416b83fa4127055140fbaa5140f5ba4240bb73743ff68f7c3fa2db913f96d4a93f6bf1183d5b38783d4653de3d421e44
  | 8, 3 => 0x709f29e0702538916ffb47d66ff842d26fe72bac6fdeeb236f9042026ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6d7021b16ce1db266be756ea6b6945db6a971b2969dfb6346990f250696c7d4d6905f1de687be4eb686b79bd6820446d67fd978d661c891c65c297b665a9e5546589e6d0657e3cb1653f837664fe0ced63e0daa362ec7d2c62e4a82461ea5a3f61ba2ea6619d587e615fcb7161437d3a610435b360de9ed760b4fdac608c27d85fdbcaf95f9c88fb5f23f9495f09e6af5f0070025ec4e5225dfdfb1f5df356535d220a4f5d17cb925cd9d4965ccd19515bd6234d5b9300ff5b104e755ab1743c5aa50f235aa362225a2ad2705a10bfd6
  | 8, 4 => 0x8c376bfc8c2c63ac8b46ae338af104c38a80765f8a59084f8836d17687eccaff87d44ae6878f7c00878bfb77873e45238679d8ee85618e77855fe1768552cf1785096e75848e733984554d618418d0d183f51b858335bccb8245fc6c81a96b4a81544ac580761e00805cdfa17fd0a08c7fb76cb07f07cb617ee8f9c37ee18e567dd906fd7d7af2fe7c5b23ec7c112c327bf5a68f7bc5fc4b7b560a617b0689127a73dcc579eac4a479e8677d796de2c779413ee278bbf1df77a9b5ef775fe21d771805597703944876f5200b76ccd572769239d87610422375835276757c98e974202eff73f5bfea73f2d57473ce2ab6739aba4d737e3fee72b08f1671246430
  | 8, 5 => 0xa8836763a7b45779a787170ba7325707a6132c8fa583c668a54897d8a50c4a0fa46d1040a445f1fca437b696a4219285a390573ea2bcd0bba22ad984a1f93924a12d1aaea08a9f8fa0879d3aa0580e3aa02f27bea01ea3699fdffdca9f7083209ea809f79e7fde839e6b37349d88b8ae9c2db8489af4a6149ac5a49b9aa275e79a24df759a1ae87b99e605dd99a889eb98a02c33988a940b97ac1cb9973ed5bb971b78fa971576b395f6170295cf9faa95beaa3695a94f0e9575775e9422854892e93b1e916cbbed916ac2ce90f3b9b090bb5efa90af3f80904481bd903fd50c8ed83cbc8ea617348e158a828dbb17a38d8d8c8c8d7050208d3fc2168ca08ee2
  | 8, 6 => 0xc8056c20c78ef939c74fc98cc5d12534c5b466f5c4c3a943c3c94e1ec2e1d632c28895cfc2838668c24a4dcbc23db30dc1c7c6d9c0277fcebffa6377bf932072bf043721be46a967bda79e73bd29a123bcb2b5c1bca76cc7bc493651bbec2fc5bb73ec4ebb314856baf6b536bad1e529bac7e909ba9d028bba6412eab95728e1b917cd8fb91526ddb8d96746b8c5c946b88be143b87c35b6b7bcff6cb6c6f64cb6a9a102b5f3d32ab4bc9425b36f1e86b359fd8cb2de2e72b2c3d893b1b07a29b1835a13b0ba412eb07cfb78aec60e88ae13f666adeac070adb40031ac905a35aba80171aba72f48ab74272caaab0016aa8f5ebaa9663719a930dd6fa9167427
  | 8, 7 => 0xe5b3348ae5439b84e4f1973be4ee52bee48b24f7e39c45fae2b31bb3e27ec387e18cd7c5e0ad28e6e052c65fe02ff8c6dfdc66f4df632782df39d17bdf333469def13f23deea97d0ded08536de2301cddd5b6bc8dd4e61d9dcae7700dbced63cdb9cc1d4db1011a3da40aaa2da3bba91da117184d92f797bd8a178c2d8a058a1d86244efd85ec19bd7575791d744e4e4d7202886d6324223d58cc4afd5785759d53e2f9dd3803890d3360f72d305d437d300a4b9d2cc32a8d12c9509d0cad57ccf7e006acf2bfc21cf2a06eace077de0cdf784aecd087d4bccb1442eccaea0ebcc5e2bf6cbf8a2e1cb9ed109cb61fcc4cb4cccc0caea6e3dcad798a1c88e04d1
  | 8, 8 => 0xff1600c5fea82cddfe1aa226fd7c02acfcfd74c7fc959272fc53be82fbd7cab9fb8c9ad2fb10db2cfaea3f8cfad91c3efa8ae9a3fa551912fa3b72c5fa15893bf9cf5244f9a74440f9305a69f80e543ff7e6fda7f7705476f72e8184f65a6128f60d202bf589f083f52ca743f4ea3e47f4ae1d67f43ab31cf4062968f3f7ad9df3481209f2d80fa1f2355aabf1c13b9ff1585dc2f11ca230f0cb414af031a44bf02010b5efd70c9eefced22eefa22a00ef8f5aa1ef56e089ee9ef714ee5c5056ee287bffed407379ec02065ceb937f53eb387d72ea5ac554e9ece1f0e98d012ee98519f3e945017fe92f5526e90c618ae815afe5e7b46f4be646e807e5b9d19c
  | 8, 9 => 0xffa1947eff958801ff8781e4ff4ee851ff42f187
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fc56e85b2c2f82f95b0f7c4aeabfe9dd5aa83b7fa867a87587be7163e7b9511f563e0daa351755fe3475dbbe83dd5d1c136c21e2330be633519d937850542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x192641000018143080000ca004400004150420000004051000000e04880000c222a40000304c0200003108090000016038800000b02840000000000030022a0a10000180454800000b00c40000000c410000082201000000e05080000030284000026504200003086a9000000a04880000000000040045514200000000000200181058803988a828601c445414300000000000080000010404000008020200314c4200
  | 1 => 0x310609000018025480000c620a400000580a2000022a07100001014008000086a1840000454062000002c011000018835480000c422a40000214842000000c09100000d821480000c221a400000180e200000140710000115008800006a9a8400000180a200001326210000002038800000d02840000000000000030a8410000002018800000102440000604c4200000aa2a1000018c45480000c00aa40000610c1200
  | 2 => 0x8688000000404400000002c20000001081000000062880000001504000000024200000000e100000002088000000300400000022820000000141000000003080000004144000000004200000010c100000002008000115048800008a8144000025494200000b240100001954308000084a104000005915200000240a1000001505080000c02124000020480200003006a9000000a050800000b0244000060085200
  | 3 => 0x208200000010010000000400800000021440000001822000000094100000006488000000254400000022a2000000081100000006a08000000210400000001420000000d5100000002a88000000320400000002a2000000109100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2840608080
  | 7, 0 => 0x2054a13143849222247901e38689140c389120c60b0e0c48a1220386
  | 7, 1 => 0x460d1214024394067cf030624d873a70b872424a9b2868c89305c396
  | 7, 2 => 0x1ec162f28ac4185c1d6a412b0489565552452503a84e513031295203
  | 7, 3 => 0x7079b832805b092869ab36824187662c3931225788581c4871025931
  | 7, 4 => 0x121d90780c4e0682b4c967901f80129de917cf5e3b4ce9ca55484383
  | 7, 5 => 0x401da37131df29931a2c83451bc784ac4a345190098ace20654521c2
  | 7, 6 => 0x8e20a1412a060084f4c866129d39060c3940e25f470e184922824b94
  | 7, 7 => 0x4e7499c281c00328265833250ec3121df878050331220e09628510bf
  | 7, 8 => 0x5e1d9291710a4a62b26095a3818d4a0c3a988491a00e58694126d422
  | 7, 9 => 0x9b2ca8736244891e1ca131251b0f8869a8326283b40e0d9940e7c509
  | 7, 10 => 0x4a25227121c3c11c244a526510831a78f4e7894a0036f5089125cf39
  | 7, 11 => 0x44ccab512d22b606cc59a6a20c4932c56075eac1b2125049404b4a28
  | 7, 12 => 0x6f01aa489849a74f13287a0d38374e5794180c39a2851f890ed2536
  | 7, 13 => 0x1330489841e489282e141650c41880181b6130404328525942700341
  | 7, 14 => 0x184d509281a52618281837c1c4920f28fb03adc3c7920c9430f1a2b0
  | 7, 15 => 0xe762b0380c1949664398125838922d41bf125c391282439f1224314
  | 7, 16 => 0x2988d4fcc5689f14288d12098506cb06de38e1224a46
  | 8, 0 => 0x1224a5aaf66c1450a14092826b941252b09a2a2a90a8529d2a20e84f
  | 8, 1 => 0xc788a28c382ed30f62f5fb360a28bb4ef5da750a0928a2c5cb75c489
  | 8, 2 => 0xaa1e958ab66c8329a2a55bb4a8e5ca1c494c842828c39c3a8cd97203
  | 8, 3 => 0xb2241870e53014281eb09db44a6ca9428d9d7aad5ba9968ddbba6d5d
  | 8, 4 => 0xd1529e6a6244d60744a581370a662946dd9a624a07d6a34d406504d8
  | 8, 5 => 0xcb62cd1dba76511253510134f2e7ca1f769c65316a079145fb160483
  | 8, 6 => 0x515ae89b4a03dd134aa54b142cebdf783d6ba1d458d552e870f42ceb
  | 8, 7 => 0xa781470a8a2e28bb472e7b01c4e5b82698750a0a54281ed87061c394
  | 8, 8 => 0xba2486351881d129b73e50ea2f87c7a38e2120c3e5a8268d4b3bafd9
  | 8, 9 => 0xb5b2dd707608140f844daa61ec512946c531374387214d44fdf3f467
  | 8, 10 => 0xcb76994bc538ddbf4ec280f8039413604e9c5c2edb1347489a6a36a8
  | 8, 11 => 0xdd64a5db3443d8d026a141353265a7467e50f76ce1120ca531362e60
  | 8, 12 => 0xa21c4d1a8276a8d8537d90f776ec5174a28280f2e5af544d251a2a59
  | 8, 13 => 0xb395414e1a4a645147289b384a09280ea0328a14070f501dd0f4c1de
  | 8, 14 => 0xba274ee294e794ca24a14dc24483b1632eea34f894aa269d2a6504e6
  | 8, 15 => 0x776ed9061eb59075ea0751437e50f675a8baa0189d5c7783b194383
  | 8, 16 => 0x13838d45024a70a9772d3cd701dea34ec89e0a2a58079a887df47283
  | 8, 17 => 0x299ec54c7c3563c53ec89121e98713943e9c97f88713670d9cbb04d1
  | 8, 18 => 0x59b1ac487
  | 9, 0 => 0xa142850a142850a142850a142850a1428
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 3 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 33 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 33 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_448 : ∀ i, 448 ≤ i → i < 462 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 448 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 462 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)) (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 526 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 526 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 43 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 43 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366919904740410199956490979115008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [7, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105502__k11_aux

theorem PEqualNP.Outside.V_meta_105502__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919904740410199956490979115008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366919904740410199956490979115008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105502__k11_aux.upper, PEqualNP.Outside.V_meta_105502__k11_aux.lower⟩
