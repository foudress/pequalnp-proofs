import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110883__k11_aux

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
def goal_120 : Nat := 0xffff0000ff000000ff00000000000000ffff0000ff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffaaaaff000000ff00000000000000ffffaaaaff000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0ff000000ff00000000000000fffff0f0ff000000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffaaaaff008800ff00000000000000ffffaaaaff008800ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffafaff000000ff00000000000000fffffafaff000000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0ffc0c0c0ff00000000000000fffff0f0ffc0c0c0ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffafaffc0c8c0ff00000000000000fffffafaffc0c8c0ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (40, 56), (48, 56), (48, 112), (72, 88), (80, 88), (80, 112), (96, 112), (104, 120)]
def r1sG : List Nat := [24, 24, 40, 48, 48, 72, 80, 80, 96, 104]
def r2sG : List Nat := [56, 88, 56, 56, 112, 88, 88, 112, 112, 120]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [52880986888248]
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
  | 0, 0 => 0xc70db89fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe77ff9bff2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (25, 57), (25, 89), (33, 97), (40, 56), (41, 57), (41, 105), (48, 56), (48, 112), (49, 57), (49, 113), (65, 97), (72, 88), (73, 89), (73, 105), (80, 88), (80, 112), (81, 89), (81, 113), (96, 97), (96, 112), (104, 105), (104, 120)]
def r1sG : List Nat := [24, 24, 25, 25, 33, 40, 41, 41, 48, 48, 49, 49, 65, 72, 73, 73, 80, 80, 81, 81, 96, 96, 104, 104]
def r2sG : List Nat := [56, 88, 57, 89, 97, 56, 57, 105, 56, 112, 57, 113, 97, 88, 89, 105, 88, 112, 89, 113, 97, 112, 105, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [53984810260536, 45188582037560, 89168644487256, 114560356923504, 26836186259768, 80440867698785]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x163bf989
  | 4, 0 => 0xc9cf8eb3448077d4
  | 5, 0 => 0xf8140cfee05f77b27aa9aa2145c27d022d7be47205a02c92
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080808080808080808080808080b030303000000000303030300000000c0c08080c0c08080c0c08080c0c080b030000030300000303000003030000c000c000c000c000c000c000c000c03030202000000000303020200000000c0000000c0000000c0000000c000003030303030303030000000000000000
  | 0, 1 => 0xc0c00000c0c00000c0c00000c0c03000300030003000300030003000300000000c0c0c0c000000000c0c0c0f030303000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6510424304
  | 5, 0, 0 => 0x6543050637b050647a05043790564370860641705
  | 6, 0, 0 => 0x643705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcdcdcf00ff00fdfdf0f0f0fc0e0ef000fd000000ffff000
  | 0, 1 => 0xf0f0f03f1f100ff00ff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5cdcdcfa9ff5ffffffaf6f6fc5e5effa9ff585656ffffa9a
  | 0, 1 => 0x5090903a1a1005600afa9a90
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c86966c9c10d96fa97
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

def isoMv_124 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_124 : Lower dom_124 roots_124 goal_124 7 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 75), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 97), (35, 99), (40, 56), (41, 57), (41, 105), (42, 58), (43, 59), (43, 107), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (65, 97), (67, 75), (67, 99), (72, 88), (73, 75), (73, 89), (73, 105), (74, 75), (74, 90), (80, 88), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (96, 97), (96, 112), (98, 99), (98, 114), (104, 105), (104, 120), (106, 107), (106, 122)]
def r1sG : List Nat := [11, 24, 24, 25, 25, 26, 26, 27, 27, 33, 35, 40, 41, 41, 42, 43, 43, 48, 48, 49, 49, 50, 50, 51, 51, 65, 67, 67, 72, 73, 73, 73, 74, 74, 80, 80, 81, 81, 82, 82, 83, 83, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [75, 56, 88, 57, 89, 58, 90, 59, 91, 97, 99, 56, 57, 105, 58, 59, 107, 56, 112, 57, 113, 58, 114, 59, 115, 97, 75, 99, 88, 75, 89, 105, 75, 90, 88, 112, 89, 113, 90, 114, 91, 115, 97, 112, 99, 114, 105, 120, 107, 122]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [91478967203952, 116768003668080, 47396195227704, 55088647987512, 91445010708555, 116664923011160, 116905945946224, 80381039294552, 91376292214872, 91444606613601, 53984842959672, 80449491187809]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 4
  | 5 => 32
  | 6 => 90
  | 7 => 29
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf2ddfffac241c06c416973ab3796f303
  | 5, 0 => 0xff64d68eebfe58d0e5fd55dce2b47150e24f52dedc07f1c7d5f44b4bd348239fd02b860ccd6f9761c13d28deb4f72436a5bf617aa2abe411995c4363906988a48e89ef11821a10e97b49a58463e6a86359ad8ba85697198e567011124c7245af44f6693b3d611de0391090083572e9fd2b751e9a20e045191085804b104e12f3
  | 6, 0 => 0xb84c1055b82792ccb71ac66cae29c769a8d83e35a394ede8a30c47c7a2ade1ff9f6f52749edcd323976974ff956147db9382feaa90c94cf58edd92938e2dc6118b786f96849e699d80aa256e7f14f5127d3b66707373bd03671db64463e6a863625ec7066191650a611e890c5f42c0555f2f82615ebc9a965b089e3155b280305548aee35531b6fe52ff57d24d73d5954b4ae3804a9cdd7d48585125435caf9d38c7d61c38bcabf337abcd053341d9a732c2e5303219026631d2fa822eca0ab92c0e1c0e29cc76da2712f18a26ca6ecb1ff75add1dcb418515dd0da210c68f3a0fc770d10bdf423f06f8bd6405c48a2b045de627014a68be0006692b00036e50
  | 6, 1 => 0xfd50be05fc45a9d0fc153af2fbf8fdf6fb7f7199fa294a6cf3ef82caed2873bee9f1b767e02d6806dedcc2c7deb3bc9adead62f0de82192ddd4895a6dab825c0d4cce91cccdeb539c9fc9a2dc7c87d5dc2e0e9d6c11bfd75c015c6afbf3040f1bc803c24bc72156c
  | 7, 0 => 0xe8ecd955df0605d7daef8eb2d717d1f4cd1a0691c8bc1351c8901368c2852d10b313b80ca097e2039f9a649690717f2f7dacd9be7d4e94aa569c0c2d4e9cd50441e4e9c0418bafcc3a0d165434901c96344d270631d42deb2a4cf9df1a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce3
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000c000f000c000f000c000f000c00f0f0a0a0f0f0a0a0000000000000000f0f00000f0f00000f0f00000f0f0000f0f0a0a0f0f08080000000000000000f0f0f0f000000000f0f0f0f00000000f0f0a0a0f0f0a0a0f0f00000f0f0000f000f000f000f000f000f000f000f00f0f0c0c0f0f0c0c0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0fa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0000f0f00000f0f00000f0f00000f0ff0f0a0a0f0f0a0a0f0f0a0a0f0f0a0ac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000000000000000000f0f0a0a0f0f08080f0f0a0a0f0f0808f0f0f0f0f0f0f0f0000000000000000
  | 0, 2 => 0xf030f000f030f000f030f000f030f00000000f0f0f0f000000000f0f0f0ff000f00000000000f000f0000000000f0f0f0f0f000f000000000000000000a0a0a0a080808080a0a0a0a0808080800f000f000f000f000f000f000f000fa0a0a0a0a0a0a0a0000000000000000f000f000f000c000f000f000f000c00
  | 0, 3 => 0xf000f000f000f0000000000000000005050505050505050505050505050505f0000000f0000000f0000000f000000f000a000f000a000f000a000f000a00f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0c0c00000000000000000000505000005050f0f0f0f0f0f0f0ff0f0a0a000000000f0f0a0a00000000
  | 0, 4 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c5050505050505050000000000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cf0f0a0a0c0c08080f0f0a0a0c0c0808f000f000f000f000f000f0000000000f0f0f0f000000000000000000000000f0f0f0f000000000f000f0000000000
  | 0, 5 => 0xf0f0f0f0c0c0c0c0000000000000000f0f00000f0000000f0f00000f000000c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0ff0f00000f0f00000f0f000000000000f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0af0f0f0f0f0f00000f0f0f0f0f0f0000f0f0000000000000f0f000000000000f0f0f0f000000000f0f000000000000
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f000f000f000f00f0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0f000f000f000f000f000f00f0c0f0c0c0c0c0c0f0c0f0c0c0c0c0cf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0cf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af0f00000f0f00000f0000000f000000f000f000f000f000f0000000f000000
  | 0, 7 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000000030303030000000003030303f0f0f0f0f0f0f0f0f0f0f0f00000000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ff000f000c000c000f000f000c000c00f0f0f000f0f0f000f0f0f000f0f0f0000005050000050500000505000005050000303000003030000030300000303
  | 0, 8 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0c0c0c0f0c0c0c0f0c0c0c0f0c0c0c0000a0a00000a0a00000a0a00000a0af0f0c0c0c0c0c0c0f0f0c0c0c0c0c0cf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6083884061438640614084406080804
  | 5, 0, 0 => 0x301408b0ca0c281004541851c5c42830a0458650a045960ca14a8b1c5147830a049a83024c688506145920ca0c287104541852038428f061438e5061c70d10a0c6050e214182022c528312140885
  | 5, 0, 1 => 0x3014e0b10a90185021941a30a044285442c72150a8058e3ea0c2873c2142812658428336080885060458d0ca0c09d16194185264842850e38b0850614e0b0ca0cd85021941850238d299061408b5
  | 6, 0, 0 => 0xc6013a2c4305520458e1085c003580458e10c001855604588600a948116384300066c2811045800f066c2811cc002a8022c70860614e8b1c20fb80066c08e1a218027061408b10c012030a04f086000c605382c4300066c605022180030a0530e10c00185022c4256
  | 6, 0, 1 => 0x3c185022c8b00480c08e1a21800302c458e10c00185602c7086000c08b1a208b00480c605022180030a047085ec00783022c70d6003c18c0a045b00066c2871c218005163891610c001ae022c708600b47830a0473035204e8b1c21c0030a0458e0cc0018c022c6886
  | 6, 0, 2 => 0x60281163843006c14a8b1c218003361471210c001856a2c7086009c7830a045b000a0459e2c218024061408822c000030a045865000c2b4023843000a0500b1c2180030a0470800c019830a047086003d2030a047300061459e242180030a0458a22c001b20a045886
  | 6, 0, 3 => 0x30281165843001e0c28b1c49803d0a0458e42c0018b1c486886000c2bc1c484300063028b24218024061409310c00185382c7086000c2817638430006e8e8b1c2180030a0438e10c00d850238b086000c605022c3300061408b722180030a0473810c001856e2c71f6
  | 6, 0, 4 => 0xc28182384300481408e2c2180030a8858e10c00185022e0086000df8116385300061408e7c218005022cb0822c00785022c716600901851c48430006140bc1c218001163869610c00185022c4066000c28b24208b00000c2871c21402d061408e10c0019b0a04f086
  | 6, 0, 5 => 0x30b1008e10c00185022c7146000c08b1b0c4300060828116218185022c42122e001c20a047086003c185022cf300186028116218003022cf0d10c000030a049885
  | 7, 0, 0 => 0x61408b1c210b800a0458e2c218185025458e10e00185163890868c0c281163843830a0458e1029c185022c70d10e3c185022c7087061409d163843b6061408b1c21c185022c71210e0c281163841f7061408b1c584383741408b1c21c1856e0458e10e0c2c5022c7087
  | 7, 0, 1 => 0x12030a047086000c28116208b2a061408b1c21c00f061408b1cc001811638688606fc281163843830aa408b1c21c003181408b10cf4185022c7087061408b8e384380066c2811c21818c0a0458e10e00185022cf086
  | 8, 0, 0 => 0x185022c7086
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc000c000707fc03fcee00000000ff007f807f803fc0c000000ff00007fff80003fceffe01fef000fc007e7ff33ff0c000000
  | 0, 1 => 0x7fffffc0330ef99b799ff00ff807f80403fcefffb7ffccf0c3787178403fc0000000000ff037fedffffffffe000000
  | 0, 2 => 0x3fff3fff8f80003fffe0001fff00000007e003fc03f000000000c003666de043ffc0ffe060000cc3b8000003c0030001f9ff
  | 0, 3 => 0xf000fc0000003fccf1066486600000000007f80000e001b1ffccffc37ff17ffffff0c000000ff00c47fffffc000001ffb600
  | 0, 4 => 0xcc3bfffffffffc30de1c5e1ff33c40000003ffc30dffffe100f0037fedf87c003f001f800ff00000000003fc000001f800
  | 0, 5 => 0xfff0c30000000000001fe01feccf0c37fffffc03fc01fe000000cc3be66dffffffc01fffffe0000007f80003fc0001fe0000
  | 0, 6 => 0xffffff807e7fffc03f1ffffffff00fc007e7fff3c30de1fde1ffffc37fffffc0330efffb79900ff0000007fbc003f00001fe
  | 0, 7 => 0xffffffff807f8003cf200001effffffffff8033fff0fffc7e1f000c0007e787c3fff1fff9ffff00c40012000cc00f2003a00
  | 0, 8 => 0xffffffe66de67ff30efffff99f0ccffe67ffff33c30de1c5ff00003b806d80733c30dffc5e1ccffc3787178403fcef99b799
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe055dd2af67ffffffff552755aaff947fb67fbffffff552755ffaa22ffffaabfffffffffffff055fd2afe7ffbbff7d550555
  | 0, 1 => 0x2ab62a95731ef99b79955006b8049807ffffffffffffccf0cb7871786abfe51540154fffffffffffffffffff552755
  | 0, 2 => 0x1faa22d509800015774000155f000202afe2abffffff55275555c86be66de243ea80b54060055cc7bc449c47c157f4abf9ff
  | 0, 3 => 0xf055fd0048556a8ce10664866a055942ab67fbc157f4abf9ffeeffdf7ff77ffffffff5527550000002ab62abfea88bfffeaa
  | 0, 4 => 0x55cc7beeffeefffebaff5e7e1aa33841100113ffebafffffebfffaebfffffafc157f4abf9ffffaa22d549803fea88bfffeaa
  | 0, 5 => 0xfffaebd549d06abfe51fed9feccf0cb7af77aeabfe51fed9fef5ddffeeffffffffedbfffffeaaaa007fb62abfea88bfffeaa
  | 0, 6 => 0xfffffffffffffffffffffffffffffffffffffff3c3adebfdebfffffffffffffffb9efffffbbaaff947fb67fbc157f4abf9ff
  | 0, 7 => 0xffffffffffffc001450000014fffffffffffff3feb2ff5c7e1f050e92afe7afebfff5fff9ff0000000000000440082002200
  | 0, 8 => 0xfffffff76df77ffb9efffffbbf5ddffeefffffb3d77debddff55006b8049807bbeb2dffddebeeffdf7d717d7ffffffddb7dd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 72 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 72 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 72 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 72 then wireAt i else 0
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
  | 4 => 1
  | 5 => 14
  | 6 => 59
  | 7 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf62abb08
  | 5, 0 => 0xf57ab8f1ca2e674fbf3040f1afbd2c48a0505750977e11f766ac2f6464db00185617b73454c93fb546aae23c45af4bc83641784e2331b2d0
  | 6, 0 => 0xf0de0ea0ee0e3d00e3f498aae3965396dffa5d8cd80c29a9ce0e5e46cb1180a7c948e0c5c37984c5c19369e0bf4b1562bd59e7d6bce3cb19b4b63be1b1f9aa30ae19ba25a82ca8aca54966e9a22e638c9e5d4a479e5110449662dc6192fbb26a8fd05d498c6510fe82ec016c81d0377d7ea131737de128657d0f120e7c11cded7a82c5b96b31d87f64c96fc560d528e85d22ec495a8f5192579063e248cd1afe454dc4c3439962c142d941753d5f90e03cf7e42b3415f89133d004ec3361c57d2f3cf4a12a91b45b291c484a28ccebfc2630013825f99cd315e7169a1205ab7f07cc8ec406381e05012ff42d
  | 7, 0 => 0xe388f41bda6193eace6c705ec71ce7d4acf257f69c90aff18dcd670d8048d79661c9809d60d528e860128e285f6186d85ae762a9530637b94b992bdd3f074be339f6e6712748436a23b408a92020335501e41728
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd0100000001010000000121000000002100000000a10000000811000000000000000000e1000000006100000008410000350812000020484200000000000100540812008454081300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x21544221131121
  | 6, 0 => 0x9b8822d28a577d86cb62a22892278726
  | 6, 1 => 0x82bedca2c92a879826988dc82a8
  | 7, 0 => 0x882828828888882882888
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 32 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 90 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 90 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 96, 97)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (14, 78), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (40, 56), (42, 58), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (66, 70), (68, 70), (68, 100), (72, 88), (74, 78), (74, 90), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [6, 14, 22, 24, 24, 26, 26, 28, 28, 30, 30, 36, 38, 40, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 66, 68, 68, 72, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [70, 78, 86, 56, 88, 58, 90, 60, 92, 62, 94, 100, 102, 56, 58, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 70, 70, 100, 88, 78, 90, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [90289715820632, 84019533334116, 116677857917016, 48500052351032, 55088633632824, 90392389630064, 116780937132144, 83760960125028, 90289713068120, 83692643301464, 59504262666296, 57296246954552]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 74
  | 7 => 28
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x37753047
  | 5, 0 => 0xe6c8f419e4b32c2cd8ce8bd2c2579abaabd6bdaf64a499ed61786a495eae91e032b1bf2928b890ad280c2912221e26b9
  | 6, 0 => 0xe0d02338dd97778ad80c547fd7e49649d53f521ed2f2f7e6d2881f25d13923f7ca6240cec3728cb5c0e5ddb8b6213bcdb07a5041affe837bae5a0ed7ad722658abe7c392aab263cfa91deb29a7e88b66a5fb77a3a419e321a0aa4f929d1a1e159406effe88224fa486a2d2a27d7a4f2c7bebb8af721a0e6b6be1709762e1810160b214fe5de9309555e7fa53548c194f5204903b4f3ab7d24c33556349292ca147d0e34d46c0ecab3e29456d37c11af0321fc6b12f2285752ded25b22d59dd0c2cc3c19829f9e92f24ddc68924d1f13f233de51b2208855820b6c2f5194f897816aba0df149880961361871f10cc2e1b0e0255b20bd32a630474f4880114de3f
  | 6, 1 => 0xfe916982fdfd1678f77c9c79f14685faeed5a2e6eb478e99e90c0443e29b301ce28b4b38e20582fb
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66caad8994c9dcc0d1c4b9451aafb03a38ade52d54a95904f9a6db65159f0900429eb586be9ea5623e9629d1cc91edaff877c76deb74fd9582743552236b3ea21163fab46e635d6ed14900c2cb47cb630845cf79b5407e183834e3af232cdfff6117d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a155555554000000015555555400000002aaaa828282828282aaaa8282828282844444444444444444444444444444444aaaa000000000000aaaa00000000000154000001540000015400000154000002828282820202020282828282020202055555555555555550000000000000000
  | 0, 1 => 0xaaaaa0a0aaaaa0a00000000000000001555400015554000000000000000000028282828282828280000000000000000000000005555555500000000555555550000000000000000aaaaaaaaaaaaaaab55540001555400015554000155540002a802a802a802a802a802a802a802a8055555050000000005555505000000000
  | 0, 2 => 0xaaaa0000aaaa0000aaaa00000000000155555555111111100000000000000002aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000000000000000000000aaaaaaaa88888888aaaaaaaa88888888015401540154015401540154015401540002aaa80002aaa80002aaa80002aaad5550000550000005500000055000000
  | 0, 3 => 0x8888888888888888aaaaaaaaaaaaaaab54015401540154015401540000000000000000008888888800000000888888885050505050505050505050505050505aaaaaaaa00000000aaaa000000000001555555555555555555540001555400028282828282828282aaaaaaaaaaaaaaad5005555550055555500555555005555
  | 0, 4 => 0xaa00a000aa00a000aa00a000aa00a00155554141555541415555414155554140282828282828282800000000000000055444444554444445544444455444444aaaaaaaaaaaaaaaaaa00aa00aa00aa0154015401540154000000000000000002aa22aa2222222222aa22aa22222222255554444444444445555444444444444
  | 0, 5 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa000154015401540000015401540154000002aaaaaaaaa802a802aaaaaaaaa802a8055005500000000005500550000000000aaaa0000aa000000aaaa0000aa00000001555554015555540155555401555556aa828282aa828282aa828282aa8282855555500555555005555550055555500
  | 0, 6 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155555555111111111111111111111112a802a802a802a802a8000002a80000055555555550055005500550055005500aaaa0000aaaa0000aa000000aa00000001540000015400000154000001540002aaaaaaaaa8000002aaaaaaaaa80000055555555000000005500550000000000
  | 0, 7 => 0x2aaaaaaaa82828282aaaaaaaa828282855505550555055505550555055505550
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x4c308701462814805189051014640710051821c43d4608438d528904c014628204052c6289054a0c904052021c401461421005
  | 6, 0, 0 => 0xa24470c018018a084700600a6c91c401804c6289040600b1891c4458018911100d60066891c4398020a24710060192c6289118018a607100600614a24401804ca247300601318a087018019724710060062891c0598054a2471146
  | 6, 0, 1 => 0x62a71c40180287112300600628910e35801a608710060091c444c01801821c44406006289100958018a9021c060062a31c4898018a8491c0600680a24701807c62891c0600629e1c401802c62871126006284480358018a2477406
  | 6, 0, 2 => 0xb2891c4318028910c00d600b18a087118018a08400d6006ac91c4018018911c44060060c21c4018018a24710f601318a1d201804c6247440600628712a018018aa49100600b18a24435801a8087100601f2c62891d804c62897006
  | 6, 0, 3 => 0x1318a240358018aa42100601328324701802821c430060061c44910180189cc710061832421c401c018a1c4c80618324710039f118a087100700a2701c40180bc324710060062ae1c4018018a11c480602d2ac1c401801821c400e6
  | 6, 0, 4 => 0x18a24101402c628911c60062891f6018018ad471006006607111018018ad0710060062a4247018628910050d701918a24401802d318a2476
  | 7, 0, 0 => 0xb462891c401f918a247100718a0c91c401c02891c430060062821c401862b8247100718a24710089c668a24710071a82891c401c02c62891c46006289100358698a247100718a24711101d518a247100718a24711201c6289dc71007
  | 7, 0, 1 => 0x628711201801891c44406bc62891c401c62891c4300700628911c018b18a247100718a24710051c04c62891c0618a26c1c401c6289087100718a8c91c401c62891c400e7
  | 8, 0, 0 => 0x18a2471006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0e37879f87ff00007fff80000e0e37ff9f87cc1c18e6656670000007f8000000000000007f80000007879e07ffffff8000000
  | 0, 1 => 0xffe3000000000ff00000000000e0e3000000000ffff80007ff0000007ffffff00ff007f807fcf000fc007e7fa0000007ff9800
  | 0, 2 => 0xff007f80000ff1c188000000ffffffffff800ff00000000000ff1c18ffffe670fff03ff81805ff00ff807f80300000000007f8
  | 0, 3 => 0xcc1c18ffffffff000fc007e00000e3e70000198ff1f1c8786078ff00007f80000ffffffff807fc00e0e37ffffffff00ff807fffb
  | 0, 4 => 0xe000787fa00ffe37ff9fffff1f1c8000000cc1c18e6657ffffffff807e7faf000fc0000000fc1c18e67f667cc1c18ffe5667
  | 0, 5 => 0xffff007fffffcf00000007e7f8ff00fc7fffffaf00000007e0000000007f807f8ffffffffff80700e0e37879ffff0fffc7ffe7fe
  | 0, 6 => 0xfffffff879f87ff1c18e665667f000fc00007f8ff00fc007e7fa00ff0000007f800ff007f80004ff00007fffff8ff0000007e000
  | 0, 7 => 0xffe0e37ffff87f0e0ff787ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x55e4ebf879f87ff92827fffaa8fff6ebfffffafcc3c39e665667aa92007fae2a8a049542aae7f855a4abf879e87ffffffd551d57
  | 0, 1 => 0xffffffd551d57aaff54550055455e4ebd051d07006d7d80005570000002aae2a8aaff547fae7fcf049fc2afe7faff92827fffaa8
  | 0, 2 => 0xaaff547fae7fcffbebbd551c47fffffffffffffff92825551800ffbebbffffeef0fb603d5018055500ab8051803aadb547fae7f8
  | 0, 3 => 0xcc3c39eeef6eff049fc2afe7fa0041440000110aa1b140786078ff92827fffaa8fffffffffffff55e4ebfafffaff549ffaaffffb
  | 0, 4 => 0xf049fc2afe7fafffffffffffffaa1b140500050ec7d7deeef7ffffffffffffffff049fc0050552fc3cb9eeff6efeebe39ffef6ef
  | 0, 5 => 0xffffd67fffffcf049d42afe7f8ffdbfe7fffffaf000802afe2a8aadb547fae7f85fb6abd551807f5edfffaffffffafffc7ffe7fe
  | 0, 6 => 0xfffffffd79fd7ffbebbf775e67f049fc2afe7faffdbfe7fffffaaaff547fae7fc0ab6005500004ffdbd67fffff8ff92827fffaa8
  | 0, 7 => 0xfff6ebfffffaff5edfffafffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 58 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 58 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 58 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 58 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 2
  | 5 => 6
  | 6 => 42
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xaf6ccab033375f4d
  | 5, 0 => 0xdbecbaedb2946dd2a0b02b169e777fb73e395786247abfb3
  | 6, 0 => 0xe399ed5fd6936ff5d55e1032cf097fc5cd301b53c44f0aa1b9965a73b82a80b4b2630033adb1ba19ac45e05a97485f958eac80a88d5c9d228894dcf88870eb768329b9df7cb03c9e78a8109f7829dace6806fd8b576f6dfb45a37942427ffe9d3d42e762365b989034efbed1345918ca3391c0273225e6682c0bc92f29bc49472735acdb1f376cbd1c041e2e154a00fa14e06d240794ed70065f8dad062913b1055a1b15029042ac
  | 7, 0 => 0xffa47019d37497c9d208be0ace630649ce5d6c26be7047f6a2731a4e8ed503768a8e20287d93125060b05f565f44859744996c483b20f4e12faee1db2ebb9d3527880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x811000000006100000000a100000000210000000d0100000000000000000101000000012100000000e10000000841000020484200003508120000000000010054081200d8204843008454081300
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0x534332
  | 6, 0 => 0xdaa3ec3da33c3ab77366aa93a7a89876
  | 6, 1 => 0x3893f3eead
  | 7, 0 => 0x3aa3aaaa33aaaaaa3aaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z7_16 : ∀ i, 16 ≤ i → i < 28 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 28 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (11, 75), (14, 78), (15, 79), (22, 86), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (41, 57), (41, 105), (42, 58), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (65, 97), (66, 70), (67, 71), (67, 75), (67, 99), (68, 70), (68, 100), (69, 71), (69, 101), (72, 88), (73, 75), (73, 89), (73, 105), (74, 75), (74, 78), (74, 90), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (96, 97), (96, 100), (96, 112), (98, 99), (98, 102), (98, 114), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [6, 7, 11, 14, 15, 22, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 35, 36, 37, 38, 39, 40, 41, 41, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 65, 66, 67, 67, 67, 68, 68, 69, 69, 72, 73, 73, 73, 74, 74, 74, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85, 96, 96, 96, 98, 98, 98, 104, 104, 104, 106, 106, 106]
def r2sG : List Nat := [70, 71, 75, 78, 79, 86, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 99, 100, 101, 102, 103, 56, 57, 105, 58, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 97, 70, 71, 75, 99, 70, 100, 71, 101, 88, 75, 89, 105, 75, 78, 90, 78, 92, 108, 79, 93, 109, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117, 97, 100, 112, 99, 102, 114, 105, 108, 120, 107, 110, 122]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [91591609435723, 91496214181985, 116785250646128, 84019547431268, 84787741738584, 60607683385400, 47396263058488, 84856192779873, 91496213002352, 91393536440395, 84864784676961, 116677874760024, 91461853263969, 84796466673752, 116664989140568, 116785248876656, 59503874367800, 91393539192920, 116682674755640, 84797324081240, 56192456022072, 93592559695960]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 51
  | 7 => 659
  | 8 => 405
  | 9 => 28
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x24d0bbe3
  | 5, 0 => 0xef309901ded380148d139cb3589f78451223db05
  | 6, 0 => 0xfbaca352fa4c1bbffa451e10f8c627e8f5d78a13ede5d557e7ac0757e704dad0e34db345df4548b4cc269f36cb78c11aca9e0d1ac9439cb4bf6a4d27b96108cfb3d10753a9f3d39ba9335d32a0eebaaa9b41eb6b99259f9c93a5e6348cdb9e1988c4b2de812efffb802aa9d07f54d1e87e5740ad7bea158a74d9b5557009635a64dd002d6462f37f594311d44f1d40b14a722e714a46ab3146c61725442f1a90414fcab93701c371347aa6c631e1b69f3099690921b7d72217f6bf5a0d4dcd0509d6b75e090a9dea047c4d10
  | 7, 0 => 0x19f6988819574436188ddd571815c0da179f56e01706bbbc16cea18816c6989e16672ff0162a77ff15f2029c15e7beba15c215b015a62dff14e9bf22147ae8ee1385109f12dfbd1b12a578e812a0fbbf1297dbf8126f1d51124b489e1218da5a11afeca811a7f589118f859a1092fa65105fae6e0f951dac0f4dab8f0f4c529b0f00ef090e9ae28d0d8014360ce5b7c40c5d80320c18f2de0b37ca880aec1de60ab151050a16031a0a0336380891d3ec0877477e0797afc70703f3cf06e6a5af064eee3f049e409403d63cb303ac647f03688d650350ee2d02bd11b101eef99d01d9bbc601c0a2e701701e9d01520e140106d9fe00bd33700026efe00016ae53
  | 7, 1 => 0x2ec3067e2ea2529b2dfeff862d8fa4172d45d8872c1954252bf013192bba257a2b57f9062adb17f52a79db8b2a5c92ff29e3487529ce02d52962a4fc293cc1c128b48a2f284e5eaf284cb1ae28453d9727daf619279c0d672773b8db2757fe68274327e327085b0226668a43263cde68263428a326041914255ab8c625079966246cacb823ec7f892337d4dd22cbbd5722c9928a223de12e221d02492192358f2116864820ae55402086e9f0207ba2a3204dcd23204a2fe52040fe80200418631f4709081ec9a6f71e6a217b1e65b7b01e483a121e2ef8a01e0eed781df8bd821d79596f1d73a4101d63285b1c8e841f1c71e4881c355ec21bce40da19f6e381
  | 7, 2 => 0x49dd75b749a8dea7498de1cf498c6bec498b73c248471d1646250cd245d1dfad45553f8843ed5e42434e2aa442b7951a427afdc542669154421a610e41dca50e41c1df4a417fc094406732c9404389863f939def3ed82e5f3e7ea2cb3df1af803d8a41553d6d90453d3953f53cd70c963c766e513c763adf3bb7bdcc3b614e5e3b3596cf3af7f12a3a2fe2a03a12801f39ab11f4395d73d2393e2975386169bc38460891352a871634dbcbf634ceb49e34b1ebf233d4889233c5d8a83352c39633278c3d33153461328181fc32788886325fc72432111a5b318250eb311d507830fc9c9530c18748300855542fe6a9472f3605002f1cdf502f01fb1e2edc7986
  | 7, 3 => 0x6937a9b768f20d4767dfa94067bf8cc667506bad670e1cb866e94840662ec62465f834e66546d6d46526cf0a63f6989a63d7187c630a18df612176f45e7a70745cf5910d5caf013e5c6f06355c5f392f5c13b8715beaa7ec5b7021465b2f385c5a9addfb5a91c50559e6eac659b96e77593190ac58d0f778587d3034585f81d5577b60b056cf2e8f56b5173b56764bea5596417f5584b28754ff352254a6ceaa5476faa3541c01f053b74a9a536a91e252ab43455282debb51bd31125127d968510e3f3a5025c54b50216f3b4ed921a54e13becf4d974eeb4d745a754d00fea84c1f5fb94bea8d404be803844b8650974b5bdbda4aa167104a77870c4a1e2fb0
  | 7, 4 => 0x7f570ff07e8f65687e5bbcb07dd76e347d7f39fa7d475ee27d2177ed7cfc958b7bf4613e7b205a2c7b0c71ee7afe81e17aa2c48d79f31e1879bc33b4796f7775794318fc791cc79979166a9a78dc266778c7fc7178a679a978a437e778804a33786ac26e776d562d76f257057646d89f75be4e0675ad6749753cd87c74871450746f70fc73ec8ea573dba2437372886072cd55e772562a0c721be5d97105f28b709b34bc708c04e070607915702172806f0d31046ed9ebf36e9fc14b6e93a4626e354fdb6dd475796d5cf94d6cf2899a6ce793366c84b2156c1996f76b7f01cc6b1610486b12ba756acca3e36a5d6d8d6a2a681b6a09992e69944ca769837526
  | 7, 5 => 0x9886f9ef9861ccf4981f8bc4981c1dba978636a297558bde96ec295d96b9a3f3965f42d89650510e957fab2195738f3a93e5cbe993ce17f7937bc7e4929de29c91d10b0191945fd99172b724913fc5b290fc68cc9004c8ca8f7116658f4736618ef38f198ee5efd18ec54b3f8e8f31768e51afca8de5b3888dc931fe8dbf47778d32f1478c00033589fc154189fa684089d827e989957f5189517772891d3bda88dc4f8288bb8eed880cee8687bd0df2872572fa86e9adc286d2dcde86be76698698f6258645f25585c8c271857a9b8084f4cfc8848f9194847892e484634d4483af9dc38266625e82649a208259ad8b80dbab6280b06233809a22397f967fc2
  | 7, 6 => 0xadc1bc9cad49e388ad0c770eac9d4b7eac65e7a8ac5bd2c7ac2a84c5ac16f3faabc3169aab915a7fab8d39dcab392a54ab2b35feab1e6490aa5056b2aa1d5a1ca92d2baba92d13a9a881cff4a84b7043a7ba4c2da76d6ab2a736751fa6b712faa699e0a7a69833a6a5f12649a500c3e0a4d55030a49337c9a47cfc61a3ead092a314a13ba2836283a1feadeda14e09a6a11e80c9a0ba5741a08d7b9c9f73db939f473ef19f3571869eecf1c19eddb0b79ed9d81c9ed2da6d9e1e2fe69dbfc3e49d6cec519d5946cc9d4cdf899cc20a7c9ca0039b9c8b4a339b680f909ae143e99a819ee69a79d5be9a5d01ff9a552cae9a3e723999f2fabf9964da9a995eda82
  | 7, 7 => 0xc5bbbe75c5ab5ab7c59b4121c53386e3c53154c8c4cca68cc4a55fa2c4a27a40c47e3942c4198dc8c3ec82f8c38757b6c33fde0ec3246cf4c31e5a8dc24e5a2fc244f79fc2366b3dc1d7e97bc17e92afc0e62d03c0c99b53c0c41093c047c27ebfdc2143bf57f4fcbf16cc31bea16afebe8be309be0edd4dbc53f60abbc864ccbb83c426bace1b3bb94cd0e8b9113bbdb8adcae5b84bc6d0b7b5fe2fb78a7264b75a353eb6d0dfbbb5a4d64fb55bb435b54488cab530286ab50cda0bb4b86120b48a66c7b4098ec8b29efa65b2115aa0b1f69d32b1556ce9b05ddf64b01c0696b0040d53aff6235baf9c5338af6debc9af24759caee092f6ae322b3fadf88a58
  | 7, 8 => 0xde096a95dd777b33dd455094dd3d3700dcc2863adcc11cffdc198727dbbbd8b2dbb49797dba99926db57c61adae8fa02da7d8061da706628d9ec8cf9d9653f2fd8b3a6c1d79fc674d739dc77d6dd880bd6cee20ad66f72fcd63069a2d5fe0f03d55aab20d5272566d5221d85d46a395dd42dbc0fd40d082cd3e17c61d39c51fed34f0269d2bf91f9d28a48fcd27a56d6d275bea4d202a09cd1d9204fd15ac8aad140a754d04e8caed045cd86cf007eb0ce98c8f3ce860bb7ce4da72fcd886acdcd7b9949cd2dcdf1ccb0237dcc731093cc669e25cb214f4fca78034cc9b8d592c8b49515c8a9b9b4c825cba5c805a4b1c7d6f5bac623ea69c5e1a1b0c5c05a0a
  | 7, 9 => 0xf7c4f1aef7ae3510f665e77af64e6eebf5ef30d3f5a78820f4f61812f4d3bca8f4b52652f48dc47df483539cf3f424f1f3aafd0ef2c866d9f2aeff2cf26323a3f2536c16f246c421f2366f09f0ca90eaf0b3f493f008d9a9efd50b66ef5f6388ef2bee39eed4678eee587d50ee0d9087edb1d2a7edaa811fed853575ed5c2079ed10be9eecb0f16ceb477ce2eab89a10ea5ac554e9d2a346e7d97a98e668c321e5dd8716e5d3c32de5661d35e523c675e485ba91e45caeaee2a5312be2a40986e28e07fae238abade2279065e1e899f6e17f25fde0a04c60e062fcdbe02fe6a6e0277a65df8a22f0df75648adf6be908df358e02de8d753ade50faa1de1622ac
  | 7, 10 => 0xff3a73d5fe8323fafd9c6aa0fcead502fc792c06fc5978d2fc1d4b35fb44f4a7fa6d2ca9fa67561af9dc8960f9b12052f9a1a99ef986b781f9573119f93ef24ef926833ff8d54773f85763bf
  | 8, 0 => 0x2de250752d8fa4172c6d94d32c54b4db2c07c3d52c05ae5b2b6edaf12b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda26e769e82603f20d25eb3ab625050bbd242898c823c8f7f122643afd211ed87820d44a152073dbac1f233dd11d6cc1251d6b14241cf51ab4198c7073191da05119056fde179e9253177f261c168f19c115c9f8f4155b231b13e03d4013d5d67113525e1412afea601297dbf812034bf411afeca81134d98b10fb98ac10cf47f7105fae6e100673930f4b63b70b15f2c70b0609310a7c280e0a1fa6d609362f25090539cd072f7f9a0703f3cf0455b239039fa6b502c61e3b0207384501701e9d01203cb5
  | 8, 1 => 0x5aa50f235aa362225a659f515a3189ca5a2ad27058d9d41758afec9556cab36256bc14ea555817c954faa4b6549491a2536d36bc52d9dbb352979231528778155259d3f65214412e51e8ca4851b693ab4ef8d9b44d654bd94d625a1e4d60ad1d4bb054c54b7de22048c49ed048812873485d335648262bfc479eb2bf4747e7a84729fcca46a7880d45c7f056451b37f944a1f912431145a44210a9cf41dca50e41579f7d4129e34b40cb00524005044c4004bb263fb6052e3f3c68383ea9d6383e8e344a3e70b6583db6d5af3d0801793b6409d33ab90383394fb8b43380ffa7326090e2322fe9df316461b03157935130f8a7682f407caf2ecb0af82e816181
  | 8, 2 => 0x7b6994847a915ed17a4a86af79e8677d7947844078dc266778bbf1df78684b4e7761408c775fe21d771805597656ba3b75f5044773e2a59b73d65445739aba4d737eae2a736600f4733d97b772b08f16712eded371246430709007b36f7703606e9f6f316ddf391b6d7021b16ccba2d86c7230226c53776b69a020e96990f25068cac95767fe43646722695266a00faf6633c4bb661c891c65a9e55465a3f96a657e3cb1641f1403623d59bb61f6fab761c4ca0961437d3a612176f460de9ed75ffebdc45f9c88fb5ed814615e7a70745e46c38d5e10b92b5dfdfb1f5d220a4f5cf92bd15cd9d4965ccd19515c851c6a5c5f392f5bd7019d5b0a368f5b03cc9f
  | 8, 3 => 0xa0996627a01ea3699ee876949d74f3089c702a6a9b2729919a6fb1559a1ae87b99f3538199563c299953801d9856c76d973ed5bb971d1063971b78fa96bfd52d95f6170295d9731593ef512a936e5d7d924c0e4492251e76913ca0a890f3b9b09016997d8fd5b8278f50254b8f0d1f5a8ebfc4d98e53f6198e51afca8d0962348cf9d90f8cf5db518bf9ac1f8b46ae338b313f378a59084f8a2e6d01887fc317873a7812869920c38679d8ee85d3cf8785618e77855fe17684c7ef0684554d618379858d8335bccb8326c83f82912c5381825f168096d1e380761e00805cdfa17f4e6f717edfe1557e29b6107dc3de7e7caee35a7bf5a68f7be224367b71e460
  | 8, 4 => 0xca6f605dca5fb61aca247a61c87dfbd2c8056c20c74fc98cc749d4ecc712a95cc5c05a0ac4c3a943c404d970c397ce49c30c1d85c2938dd3c25b793ec2054b3fc1c7c6d9c1905420c13ca045c0b1d38bbcfc50b1bca76cc7bc61b383bbfe3380bbec2fc5bb73ec4ebb004d94b9b6b765b91526ddb8a6039ab7687b7fb6b9fdb8b5c96880b3a73663b36f1e86b359fd8cb3491b5db3294770b270e6dfb1c7f7b8b1b9b89cb1835a13acfa78fdac857047ac65906aaba938e9aba72f48ab8d39dcaaab0016aa913bfaaa8f5ebaa9167427a8fc6209a86d7689a69ea38aa6132c8fa5efcd55a570bcdca53e5d47a4df4548a3bc95ada3a5a005a2856c09a22ad984
  | 8, 5 => 0xf3af6996f39a63bcf2a17b2cf28e22a6f2301733f1551f9cee43f5cfedc89cd9ed529dd5ec628b55eb6e52dfea5ac554e9f35729e9b0e5b2e98d012ee7c3012de7489cb8e6c9add1e6b6c017e5439b84e4ee52bee3e7eb29e3db6be9e28d7487e25122e0e1b418c1e144e1cae02ff8c6e02eee7cdffc3c88dff6d8e6dfdc66f4df80c0bcdf7e4a35df632782df3041e7deea97d0dd2676c2dbfc84aadba8f6f6db6181a4db194a79d8bf007fd86244efd8233b4ed7575791d64c5e49d63718a9d4f48d21d4555e61d4289873d3dcceafd2e7ae7fd220727dd134612bcfe6e6c3cfc39cc5cf7e006acee4c0d7ce88a557cdfdc547cc498e70cb9ed109ca78034c
  | 8, 6 => 0xff958801ff42f187ff11ddb5fea82cddfe1aa226fcfd74c7fbd7cab9faea3f8cfa551912fa3b72c5f9305a69f891dd94f8213c27f7c4f1aef7705476f6ba45b7f65a6128f5d284e5f4eb2b32f4e5aef1f412b20e
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eabfe9dd5aa83b7fa904481bd7be7163e4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe425b09a1419d937851467593812859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff00ff000000000000000000ffffaaaaff00aa00ffffaaaa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ff000000ff000000ff000000ff000000ccccccccccccccccccccccccccccccccfffffafafff0faf00000000000000000
  | 0, 1 => 0xffffffff000000000000000000000000fffffafafff0faf0fffffafafff0faf0ffffaaaaffffaaaaffffaaaaffffaaaaff00ff00ff00ff00ff00ff00ff00ff00ffffffffffccccccff000000ff000000ffff0000ffff0000ffff0000ffff0000ffccffccccccccccff00ff0000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 2 => 0xff00ff00ff00ff00ff00ff0000000000ff00ff0000ff00ffff00ff0000ff00ffffffffffff00ff00ffffffff00000000ffffffffcccccccc0000000000000000ffffffffffcccccc0000000000000000ffccccccffccccccff000000ff000000ffff0000ffff0000ffff000000000000cccccccccccccccccccccccc00000000
  | 0, 3 => 0xffffffff00000000ff00ff0000000000cccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff000000000000000000ff00ff00ff00ff00ff00ff00cc00cc00ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0fffffffffffffffffafafafafafafafa0000000000000000ffffaaaaffffaaaa0000000000000000
  | 0, 4 => 0xffffffffccccccccff00ff00cc00cc00cccccccccccccccc0000000000000000ffffaaaaff00aa00ffffaaaaff00aa000000ffffffff00000000ffffffff0000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffccffcc000000000000000000000000ffffffffffffffff0000000000ff00ff00ff00ffff00ff00ff00ff00
  | 0, 5 => 0xffffffffccccccccffffffffccccccccffffaaaaff00aa00ff00aa00ff00aa00ffffffffccccccccffff0000cccc0000ffff00000000ffffffff00000000ffffffffffffccccccccffffffff00000000ffffffff00000000ffff000000000000cccccccccccccccccccc0000cccc0000ffff0000ffff00000000000000000000
  | 0, 6 => 0xffff000000000000ffff000000000000ffffffffffff00000000000000000000ffffaaaa00000000ffffaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ffff0000ffff00ff00ff00ff00ff0000ff00ff00ff00ffffff0000ffcc0000ff000000ff000000ff00ff0000000000ff00ff0000000000
  | 0, 7 => 0xfffffafaf0f0f0f0fffffafaf0f0f0f00000ffff0000ffffffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffff0000cccc0000ffff0000cccc0000ffffffffffffcccc0000000000000000ffffffff0000000000000000ffffffff
  | 0, 8 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffcccc00000000ffffcccc00000000ffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffeeeeccccccccffffeeeeccccccccffffffffff00ff00ffffffffff00ff00ffff0000ffff0000ffff0000cccc0000
  | 0, 9 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbb00000000333333330000000033333333000f0f0f000f0f0f000f0f0f000f0f0fffffaaaacccc8888ffffaaaacccc8888ffffffffffccccccffffffffffccccccffffffffccccccccffffffffffffffffffffffffff000000ff000000ff00000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 10 => 0xccccccccccccccccffffffffcccccccc33333333333333330000000000000000ffffffffffffffffff00ff00ff00ff000000ffff0000ffff0000ffff0000ffffffffaaaaffffaaaaaaaaaaaaaaaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffccccccccccccccccccccccccffffffff00000000ffffffff0000ffff
  | 0, 11 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ffff0000ffff0000ff000000ff0000000000000000000000ffffffffffffffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaffff0000ff000000ffff0000ff000000ffffffaaffffffaaffffffaaffffffaaccccccccccccccccccccccccffffffff
  | 0, 12 => 0xffccccccffccccccffccccccffcccccc3333333333333333333333333333333300000000cccccccc0000000000000000aaaaaaaaaaaaaaaaffffffffffffffffffffccccccccccccffffcccccccccccc00000000ffffffff00000000ffffffff00000000cccccccc00000000ccccccccccccccccccccccccffffffffffffffff
  | 0, 13 => 0xffccffccccccccccffccffccccccccccffffffffffffffffffff000000000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3fffff0f0fff0f0f0fffff0f0fff0f0f0ffffccccffccccccffffccccffcccccc00ff00ff00ff00ff00ffffff00ffffffffffffffffff0000ffffffffffff0000fff0faf0fff0faf0fff0faf0fff0faf0
  | 0, 14 => 0xff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaffaaaaaaffaaaaaaffff0000ffff00ffffff0000ffff00ff00000000ffffffffffffffffffffffffff00ff55ff00ff55ff00ff55ff00ff55ffff0000ffcc0000ffff0000ffcc0000ffffff00ffffff00ffffff00ffffff0000ffffff00ffffff00ffffff00ffffff
  | 0, 15 => 0xffffaaaaaaaaaaaa0000000000000000ff00cc00ff00cc00ff00cc00ff00cc00ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f000ff00aa00ff00aa00ff00aa00ff00aa00005555000055550000555500005555ffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffff
  | 1, 0 => 0xffffffffffffffffff000000ff000000ff00ff00ff00cc00ff00ff00ff00cc00ffffffffffffffffffff0000ffff00000000ffff0000ff000000ffff0000ff00ffff0000ffff0000ff00000000000000ffffffff00000000ffffaaaa00000000ffeeaaaaffeeaaaaffeeaaaaffeeaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 1, 1 => 0xffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffff0000ff000000ff000000ff000000ff00ff00ff00ff00ff000000ff000000ff00ee00ff00ee00ff00ee00ff00ee0000000000333333330000000000000000
  | 1, 2 => 0xffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff0000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555ccccccccccccccccccccffffccccffffffffffffffccffccff00ff00ff00ff00ffccffccffccffccffccffccffccffcc00333333003333330033333300333333
  | 1, 3 => 0xffff000000000000ffff00000000ffffffffccccccccffffccccccccccccffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccff000000ff00ff00ff000000ff00ff00
  | 1, 4 => 0xccccffffccccccccccccffffcccccccc005555550055555500555555005555550000000000ff00ff00ff00ff00ff00fffffafafafffafafafffafafafffafafafafafafafafafafaffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaa00000000ff00ff00ff00ff00ff00ff00ffffffff0000ffffffffffff0000ffff
  | 1, 5 => 0xffffffff00000000ffccffcc00000000ffffaaaaffffaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffffccccffffffffffffccccccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff00000f0f0f0f0f0f00000f0f0f0f0f0fffffffffccccccccffccffcccccccccc
  | 1, 6 => 0xff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccf0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffccccffffccccffffccccffffccccffcc0000ffcc0000ffcc0000ffcc0000ffffcccccccccccc0000000000000000
  | 1, 7 => 0xffff0000ffff0000ff000000ff00ffffffff33333333ffffffff00000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff
  | 1, 8 => 0xffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaa3333333333333333330033003300330000330033333333330033003333333333fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0000033333333333300003333333333333333333333333333333300003333000000ff00ff00ff00ff00ff00ffffffffff
  | 1, 9 => 0xffffffffffff0000ffff0000ffff0000ffffffccccccccccffffffccccccccccff00ff00ff00ff00ff00000000000000ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffff00ff00ff00ff00ff00ff00ff0000555500005555ffffffffffffffffff00ff00ff00aa00ff00ff00ff00aa00
  | 1, 10 => 0xff00ffffff00ff00ff00ffffff00ff00fffff0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffffff0000ff000000ffff000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffff
  | 1, 11 => 0xffffffff00000000ff00ff00ffccffcccccccccc0000000000000000ffccffccffccccccffccffccffccccccffffaaaaffffaaaaff00aa00ff00aa000000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 1, 12 => 0xffffccccccccccccffff000000000000ffffff00ffffff00ff00ff00ff00ff0000ff55ff00ff55ff00ff55ff00ff55ffffffffffffffffffffffffffccccccccffffaaaaffaaaaaaffffaaaaffaaaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaffffffffff000000ffffffffff0000000000000033333333ffffffffffffffff
  | 1, 13 => 0xffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffaaaaffffaaaaffffaaaa00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0000000003333333300000000ffffffff000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000
  | 1, 14 => 0xcccccccccccccccc00cc00cc00cc00ccffffff00ffffff000000000000000000ffffffff00000000ffffcccc00000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ff
  | 1, 15 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccccccccccccccffcccccccccccccc00005555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff33ffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff000000ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffff
  | 2, 0 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffffffffffffffffccccccccccccccccfffffafafafafafafffffafafafafafa00ff00ff00ff00ff00ff000000ff0000ffccccccffcccccc0000000000000000ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccccccffcccccccccccccccccccccc
  | 2, 1 => 0xffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ffffffffffccffccffffffffffccffccffffff00ffffff00ffff0000ffff00000000ffff0000ffffffffffffffffffff
  | 2, 2 => 0x3333333333333333333333330000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffffffffffffffaaaaffffffffffffaaaafff0f0f0fff0f0f000000000000000000000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff00ff00cc00ff00cc00ff00cc00ff00cc
  | 2, 3 => 0xffffff00ff00ff00ff00ff00ff00ff00ffffffff00000000ff00000000000000ffaaaaaaffaaaaaa0000000000000000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff0000000000ff33ff00ff33ff00ff33ff00ff33ff0000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 2, 4 => 0xffffffff00000000cccccccc00000000ffffffffffffffffff00000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffffffff00ff00ff00ffffff00ff00ff00ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff0000000000ffffffff00ff00ffffffffffffffcccccccccccccccccccccccccccc
  | 2, 5 => 0x3333000033330000333300003333ccccccccffffffffccccccccffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffccffcc00000000ffccffcc00000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff
  | 2, 6 => 0xff00000000000000ff00000000000000ffffff00ffff0000ffffff00ffff0000ffffccccffffcccc0000000000000000ff000000ff0000000000000000000000ffffccccffffccccccccccccccccccccffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccffff0000ffff0000cccc0000cccc0000
  | 2, 7 => 0xffffffffffffffffffffccccffffccccffffeeeeffffeeeeffffeeeeffffeeee00330033003300330033003300330033ff00ff00ff00ff00cc00cc00cc00cc0000000000000000003333333333333333ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffffffffffffffffffffffffffffff00ff00
  | 2, 8 => 0xff00ff00ff000000ff00ff00ff000000ff00ff00000000000000000000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffff0000000000000000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffcccccccccccccccccc
  | 2, 9 => 0xffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x307008020450000c140c008014060d0602c0a0460002812050401d406060101402046
  | 6, 0, 0 => 0xc14170282028c000182840050082180015050300a080a300c1a0c0101408147000283e050f0203ac0001828380504051800030601402080db000340305030021960000c220c0282028c000182818050a0618000a0b814200807b000141602804100460a82818050401028e000182818050404d80003068302405023000220c02840100f6
  | 6, 0, 1 => 0x1780c18020281030e00018285c05008118000a0b814100f133000062d0601410286000b018050082008c000507c0a080e8998002a060141028133000560a0601410076000a818051482050c00018284e05040758001106014100f13300006250101402046000300a010409008c000182846050408982a03068080a01023800420a0601402086
  | 6, 0, 2 => 0xc7e0a1a00408c00018f81805008218002b050f40a08023000140500820780460000c76050082008c00018e81805040e58000a0601402081c300c0c0a0601402047000dc1805040d84cc00178d41434028118000302804103302300c140c05814100470000c14050082064c03060c40a0802051c000a180141007133000060e0503002046
  | 6, 0, 3 => 0x208281205040118060a0601410070a380006400601410146
  | 7, 0, 0 => 0xac140c02820080f70000c140c0293c9c0470000c140c008209a04700028181f02820082670000c980a06014020470012c060a060141004700128060a060141004701828184902804100480000c140508020900470000c8e05008208c0470000c143d0280410047000bc8a0a0601410047018281823028200814800110220c02804100f70000c144306004100470000c840d050300a047
  | 7, 0, 1 => 0xc1a0c2f0140204700174065c050300a0170000c145b06014082670000c1a5a06014020470000c1a0a06014085670000cb20a1a014020470000c140c02960100470000c1a0a2a814021d7000bc060d06014a80470015c060a06014100470000c180504150085670000caa0500820a81d70000c140c0294c082670000ca40a06020082670000c140c029441004700140140c0280410047
  | 7, 0, 2 => 0x2818050094cc4047001a4a437060041004700148140c00820c40470000c1a0a340d0020470000c146706014100470000c180202804a60470000c1a0c02998a804700028180504188086570000c140c028209c04700180ba0306828180570000ca40c010041004700180c85d01828180570000cc60a0601410047000280a0824188c204700180ba03060141054700174060a2f83002087
  | 7, 0, 3 => 0xce20500820e00470000c146f028209004700028b60c02804c40470000cdc0c028041028700174060a06014200870000c140c368209c047208bc143706014100480000cd85a06004100470000c140c028206c2670000c1a0500920a80470000cd65a06014100470000c140500820d404700174060d050d00a017000bc060a060141022700174060a0b8140208700068c0030503010047
  | 7, 0, 4 => 0xce26701014100470000c180500820f0047000bc880a06014100f70a80c1a0a06014020480000cd80a06004100470000cb40c02820082670000c1405041200814700110141702804100f70000c1a0a3b814020470000cd60a06014100470000cec0c2f014020470000cea0c0280410047001d0880a06014020870000c1455028203a2670000c1a0a3981402047000bc06720601410047
  | 7, 0, 5 => 0x200060a06014020470000c1a0a3f0140204700104560a06014100470000c140c02804087f70000c147606014020470000c1a5f06008020470000c14673f014100470000cfc0500820a80470000ce20d010140204700110140c02840100f70000c147d02804100470000cf80a06004100470000c1a0a02804f60470000c185e0282008267000bc060a06014f4047001e4140c0280410047
  | 7, 0, 6 => 0x28180504188085670000c1a0202804081d7000bc060d060080a047000bc060a43014100470000c140c02998f4047000bc068506014102870000c0a0824150082670000c1805008210804700028aa0500820c41d7000bc180504150c40470000c1883028041004700035040a06014020470000c1481060140204700110140c02820cc0f700174140c02820c46170000c14340280408187
  | 7, 0, 7 => 0x68060c00820a8047000300a0833150c404700180ba0a06014106270000c148a028041004700104060d01014020470000c1a0a448140204700174060d06014025470000c140500920f404700030bc0500820c404700190ba0306014025470000c140c02820088870000c1887028041028700110140500820900f70000c1a0a0292008267000bc1a0a06014c404700168180500820c4047
  | 7, 0, 8 => 0xc1a4706014020470000d0a05008209028700014020824150c4047000bc142a06014100470000ce202028200826700068ba2f018281808700174068d050300a08700068060d050300204700034140c02998c40470000c140500821181d700068c80305030020470000c1a0c01014cc0470000d0a0c02820cc28700174060a378300a0870000c7a8b02804100470000c4a0a0601402047
  | 7, 0, 9 => 0xc180500950081870000c140c02a4c1004701829240c028200814800028540c02820cc04700068ba03050301066700104600500820a80470000c14913f0141004700028aa1f02804101d70000c140c0282120047000281805008211e04700034140500920c4047000bc060a06014103970000c14050f0209004700174060a06014101470000c1a0202804900470000c140c028051c047
  | 7, 0, 10 => 0x25c060a060140204700174060a06014027a7000281805008212c04700028fc0500820c404700174060d050300a2670000c1a11060140204700190ba03050300a267000285405008209004700068ba030500410487001c4040500820c404700174060c02820a82670000d2a0a06014020470000c140c0280528047000303e5e0280410047001041a0a18014020470000c140c0901410047
  | 7, 0, 11 => 0x2801805008213e0470000c6a0a1a01402047000bc060a1e8141004700190ba0a060140262700174060d060080a01700174180500820a8627000280a08241880826700278142a060141004700274180500821380470000c149b06014100470000c140c02805340470000c140504120c20470000c140c02a641004700068060a060200826700029300500820c404700028181f0280410047
  | 7, 0, 12 => 0xc140c02a9c100470000c140c028054c0470000c220c02820082670000c140c028103026700110060a06014101470000c1405008214a04700068140c00820c404700104143002820082670000c14a42f830020470028c345d01828180170000c14a20601402047000bc064c050300a04700180060a0282090047001741a0a060140262700174060a060143c0870000c14a10280410047
  | 7, 0, 13 => 0x2b0063a06014100470000c140c028049e0470000c800c02804100470000c1a0a2f830020470000c140c02aac100470000c140c028200e2670000caa5e02804101d70000c145f338301004700104140500821540470000cbe0c00820a804700174142a06014020870000cb80c02804a80470000c140c008215204700029500c0f814100470000cc65c050300a0470000c143d02820cc047
  | 7, 0, 14 => 0xc140c02ab8020470a828180500820080f80000c180508020a80470000cb40c02804100470000c1a0a0b8140204700174140c02820c4267001905e03050300a04700044180500820c40470000c140528820900470000c1a3402804a804700028180500988081870000c2e0500820a80470017406ad050300a0170000c1802028040818700174060a06014106170000ce25b0101402047
  | 7, 0, 15 => 0xc140c3680410047001745e03050141048700175660305030020870000c145f06020082670000d64b106014100470000cb80a060140826700190060a02804900470000c1467028209004700214540c02804102870000c1405041209c0470000c140c0282008b070000cc60a0282090047000295e0c028041004700190060a06014cc04700180ba03050300a0870000c185e0280410047
  | 7, 1, 0 => 0xc1a0a1a014082670000c140c5e004100470000c1417028200826700028180500821760f7000281805041897404700034140c02988c204700128ba03050300a0870000d720c0280410047000ac060a02820900470000c140c02ae01004700174060a1e814020870000d6e05008216c047000300a082a188c20470002818055a820c40470002818055a020c404700174060a2183002087
  | 7, 1, 1 => 0xc140500821800470000cde0c02820a804700110143d02804100f700174ae03050300a08700028be0c00820c4047001a4b837060140204700170140c02804c40470000cb80c01014020470000d0a0a060140218700174060a02820cc48700174060a06014a20870000c143402804f40470000c1805008217e04700028dc0c02804100f7002f8060a06014100470000c140c028057a047
  | 7, 1, 2 => 0x34143402804c40470182818020282008148001a45e370601410047000bc140c02820c40470000c140c02821880470000c14c306004100470000c180504150081470000c140c0282184047000282e0500820c40470000c140514820900470000c140c02821820470000c1a0a378300a0470000c140c0481410047000bc060a45014100470000c149802804100470000c14a80601410047
  | 7, 1, 3 => 0xc1455028041007700324060a06014020470000c1a0a640140204700068c05d01828180870002818c702804100f70000c148a02820cc04700044180500820080f70000d8c0a060140204700174060a338300a08700028180508020c404700174060a06014104e70000c1a0a06014081470000c1a0a34030020470000c140c028218a047001740663050300a08700110140c02944100f7
  | 7, 1, 4 => 0x340060a2a814020870033c6e0c02804100470000d9c0a06014100470000c14cd0280410047000bc0695050300a047001a46e05008209004700110180500820a80f70000c1a0c029500826700104b4300280410047000a8180500820082870033006cb06014020870000c140c0282028287001745603050300a087001a46e0c02820cc0470000c140500821940470182804050082008078
  | 7, 1, 5 => 0x174060a06014520870000c140c0082008d67000283e0500820081d7000bc140c0f8141004700174067c05030020870000c1a0c02804e00470000c140c6a804100470000c1a0c028056c0470000da80c02804100470000da60c02804100470000c140c69004100470000c140c02805a20470000ca45c05030020470000c140500a3890047001101a0a06014020f70000c1a470280490047
  | 7, 1, 6 => 0xdb40c028041004700028181f02820cc0470000c188b02804100470000c140c0280408d970000db00a06014021870000c1a85060140228700034180500950c40470000c18050f020a804700104141f02804100470000c1a67060080a047000bc060a06014a60470000dae0500820a80470000c220c0280410047000bc06520503010047001750003050300a0170000c145f2d83002047
  | 7, 1, 7 => 0xa8180500820a804701828180504010281d800068ba03060041054700110140c028201e2671580c140c0282008148000281805041880814700174060a45014020870a80c140202804100480000c140c0294ccc0470000c14dd06014100470000ca40a06020cc047000283e0500820900470000c140c6e01402047000bc060a2d8300a0470000c180500821b604700028de0c02820c4047
  | 7, 1, 8 => 0x7080c1a0c01014020482080c140c02820081480000c180504150c204700380060a060141004700028180500821be0470000c140c0282008de70000c145b06014cc04700034142a0601402047000bc1a35050300a04700068ba030682818017000282e0500820080f700174d23706014020870000c14050094c900470000c140c029e80826700068c85d01828180170000ca40a0082090047
  | 7, 1, 9 => 0x34140c0298808267000bc060a2a814101d70000c1a0c01014082670000d0a0c02820502670000c1a0a02805ca047000300a082a1880826700390060a06014101470000d0a0c028a4102870000c145b02804900470000dc65a0601402047000bc060a060149e0470000c1acf06014020471780c140c0282008078000bc0640060141004700028180500b88c40470000c141c0280410047
  | 7, 1, 10 => 0xc140555820900470000d0a8a02804102870000c14e7060141004700180060d050300a047208bc060a01014100480000d8c11060140204700180c803050300a0470000dc60a06014020470000cbc0500820081d7000bc060c2f0141004700180060c02820a8047000281805009e8c40470000dcc0202804100470000c143d0294410047000bc065a06014100470000c180202804f4047
  | 7, 1, 11 => 0xbc060504120a804700174060a4d8300a08700034180202804c40470000c040500821d404700028180500821d2e8700214180500820c428700028540c02820082670000cb40c02820cc04700068ba03050301026700104065e02804100470000c1417028041004700174140c0f8140208700028600500820080770025cba03050300a01700028540c028a4100470000c145502820cc1d7
  | 7, 1, 12 => 0xdda0a060140204700028548a02804100470000ce25f01004100470000cbc0500820900470000c1a0a1e81402047000bc060a061b4100470000c140c7600410047000bc060d050149004700174060a06014025370000cb40500820900470000c7a0500820a80470000c1405041200856700174065205030020870000c140c02821d60470000c185e02820cc0470002818050f020c4047
  | 7, 1, 13 => 0xbc060a3f01410047003d0060a79814020870000c14f202804100470000c180504151e2047000bc06710101410047003c0140c02804100470000c1a0a02998900470000c1a0a06014a20470000c1ab1060140204700068ba0a06004106270000c140500821deee70000c0a0833120a804700174060a510300a0170000c180528820a804700174060a2d8300a01700180ba030501410487
  | 7, 1, 14 => 0xd0a0c02804a62870000c1a0a060149c047003e4140c028041004700190060c02804a80470000cc60d050300a0470000c14f802804100470000cce0c02820a80470000ce20202820cc0470000c1805041509c0470000d3c0a060141004700028181f02878100470000c142d06014100470000cc60c02820a80470000c140504121ee0470000c04050082008f67003d4140c0280410047
  | 7, 1, 15 => 0x174065a0601402087000ac060c02820a80470000d1405008200828700174060a06014105670000c140c02805fe04700190ba2f01828180570000c14fe060141004700180140c02820c40470000c140c02805fa0470000c14fc02804100470000c140c02805f6047001745e0306014105470000c143d02820082670000c140c02805f40470000c1a0a338300a0470005414300280410047
  | 7, 2, 0 => 0x174060d050300a6670000c140c8080410047000dc18050082008367000bc140504120c404700190ba03050300a66700174060c02820cc5470000c140c02820081470000c140c02c0010047000685e0305030100470000c7e0d05030020470000d1a0a0601410047000ac060d050300a04700174060c2f014020871580c140c0101410048001745e0306828180570000c146f0601410047
  | 7, 2, 1 => 0x1045e0a18014100470000c150706014020470000c140c02c18101470000e0a5205030020470000c140500822080470000c180514820a80470000ce40c028041004700174060d05014024870000c140c02805c404700068060a06020cc04700190ba03050140248700174060500820905470000c140c02820090370000e040c0280410047000287a0500820c40470000c140c0280410227
  | 7, 2, 2 => 0xc220c02840100470000c145502878101d70000e120202804100471780c6e0c01014100480000c14c702804101d7000bc06110601410047003846e0c02804100470000c221702804100470000c140c02820281d7000bc060a060140818700190060a06014082670000d643a060141004700068060a0082090047000280a0833120c404700028180528820c40470042006850601402087
  | 7, 2, 3 => 0xc220c02820cc047001a4c63706014100470000c140c86804100470018c140c02820c404700174060a3f014020870000c140c02998081870000c140c02822180470000d140500820a80470000c185e0287810047000287a3002804100470000c150b028041004700104143002820cc0470000c149111814100470000c148702804101d7001740671010140208700428060a1181410047
  | 7, 2, 4 => 0x28c34030503002047001745e0a06014106270000c140500822200470000c22050082090047001a41a3706014020470000c140500920081870000c14d7028041004700190140c02804c40470000c148602804100470000c147302804f404700028ce0c02820c4047000287a1f02804100470043c6e0c0280410047000281805041889c0470000c140c028061c0470000c1a0a4501402047
  | 7, 2, 5 => 0x104146f18014100470000c140c02804103970000c180500822320470000c1405008223004700028540c028041004700174140c02820cc6270000c140c028222e047001a41805008222c047000bc060a0e014100470000c1805008222a287004506a0a06014020470000c140c00820091370002860050082224047000ac140c02820c40470000c1805008222204700174060a0282090267
  | 7, 2, 6 => 0xc140c02c80100470000ca46305030100470000c151f028041004700028191e028041004700028180514820c4047000303e0500820a80470000d5a0a06014020470000c148a02820082670000c140c02804091d7000bc2a0a06014100470047014050082236047000bc060a2f8301004700174140500820906270000c140500822340470000c148a028a410047000bc065c050300a047
  | 7, 2, 7 => 0x180060a0601410047001740611060140208700174060a06014021870000ca40d05030020470000c141702840100470000c145f06020cc0470000cb80a06014cc0470000c18050094ca8047000281805008224204700174820a1801402087000bc060d050d00a0470000ca40c00820a8047000bc060a0b81410047001a46e0c02820082671780c1802028200828800034140c0f81402047
  | 7, 2, 8 => 0xbc152b0601410047004aa520a0601402087000dc180500822500470000c1a0a1a014cc0470000c141702820cc04700029140500820c40470000c14672d8300a0470000cb60c02804a8047000bc140c02c9c100470000c140c93014020870000c145f00820900470000c140c028064a0470000c140c13814100470000e480202804100470000cb80a02804900470002a46050082244047
  | 7, 2, 9 => 0xc180553820a8047002cc060a06004100470000c1805008225b2c7
  | 8, 0, 0 => 0x29220c0280410620240022803068281805008120002f018286e0c0282009000018300a01041513e0480000c140c028066008024000140c0280410483101200003050300a010446c0900001828181f028041004800000060a02820cc480238000003050300a5104011c00032e0286e0c028040900020828180500820c40480000c140c02804112f024000060a060165c010401200000018287a050082008e0001828180500821d2048
  | 8, 0, 1 => 0xc140c0280410041b4000002b01828180504011c0003050dc0a010412009000018281805008200932800000ba2f018281805043800ba440182818050082200069050dc1805008200900000190060a06014020470000c143706014106602400000030519c180504011c000398828180500820090000000c140c028209c04700180060a060140208024000820a060c00a010401200003050300a0104454090000000cc60a0601410047
  | 8, 0, 2 => 0x1740729050300a010440005e035902818050401200003051541805041980900030174060a06014100480000c140c0280410ef0240008203051540a0104012000e1018281805008200900000174060a02804104870000c140c029440208024000060a063cc0a010401200003051540a01040103b0001780c1455060141004800000ba03050300a08333800060d1a82818050081200003050300a01044b4090001780c14050082090048
  | 8, 0, 3 => 0x4a8060a0601402080240000003052280a0104011c006901834140c02804090002e80c143706014020880000c14670601402080240005e03050300a080205200003050300a01040126900066174060a06014020880000c140c02804104e0240021e03050300a010401200069018300a0104150090000198c140c02804100480000d6e0c028041054024000060a2a81402082401200003050300b3300820090001780c140c0282008288
  | 8, 0, 4 => 0xc140c028041004774000ba030601402082a01200069018281805040104d0001780c140c02820a80480000e6c0a060140208024000060a060140208024d60000a06014020831270090002e80c14cb06014020880000c1405008209004144000060d0503068050081200003590280a010412009000018281817028041004800000d23706014020802380082032d0300a01040120005d1780c140c02804110000182818050419808288
  | 8, 0, 5 => 0x17406b2050300a010440000003050300a0129811c000001948140c0082008e00720bc060a06014100480000c140c02820cc54024000060a370300a01040120010a018281805008200900000028181f02804100470000c140c2f0140208024000060a0601402085d8120005d01834140c028040900001834140c02804f4048000bc060a060141062024000c85d018281805008120000305168180500820090002e80c14550601402088
  | 8, 0, 6 => 0x104060a180140208024000ba03050300a080209a0000306016720104150090000182818c70280410048004e0060a060140208024000060a064dc0a010401200003050c00a01040103b0001780c140c180141004800000060a2d8300a01023800060a0280410483101200069050300a010418809000018280a0104120a8048003d0060a060140208024000ba03050300a01040a200003050300a0833188090000182818050082250048
  | 8, 0, 7 => 0xc14020280410040ec0005e03050300405040120000001828aa05008203ae0001a14140c02820cc048000005e03060141054023800060a1801402082401200044018300a01041500900001828740c02804100480000c140c02804100403c000060a0621c0a010401200003050306005041980900001828be0c01004100480000ce20a010140208024000060a02ce80208240120002f01a14140c028200900001828aa0c0287810048
  | 8, 0, 8 => 0x1d0060a0601402080240008203050080a01040120000305398180500820090000000c185e028041004700174060a0601402082a4000068505014020824012000d001828180500820090002e828180500820c40480000c140c02804113b024000060a0601402084f812000030501402082446c09000000bc060d050300a04700000065a0601402080238000003050300a0802159c004401834140c0280409000018dc18050082008288
  | 8, 0, 9 => 0xc140c0280410460240000003068280a0124011c0003051bc1830028200900001828180500821d404800028180500820c404744000060a0101402082401200003050300a019e020090000000c0a0104120a80470000c8e0a060140208024000000306828180533011c000305030040504198090001780c140c02820080f800000060c02820cc54023800ba03050300a010418a0000030174060a0601410e005600c140c0280410048
  | 8, 0, 10 => 0xc1a0a1b8300a010240000003051f80a0104011c002f01828180504138090001780ce20a06014100480000c141106014020802400006370601402082a01200000019c404050082008e000198c1437060141004800174060a060c00a010440002a03050300a010401200003050140208240101f000018281805008227a0480000c140c02804109c0240008803050300a080209a000030601402082a2d80900001828180504198080f8
  | 8, 0, 11 => 0xba030601402082a3800c05d018281805008220000338828180504198090001780c140c02820081d800000060a028209004133800002f050300a0831011c0003050300a019382009000018281805008222c04800110140c028041062024000060a0280410ef240120002f01828180583020090000182818050082008f68000bc060d050300a01024000073e068281805008120005d01a14140c02804110001780c180500820a8048
  | 8, 0, 12 => 0xcaa0c028041054024000ba03050300a010403e00003050300a083118409000018280b0600820900480000c140c02820cc040ec000001a01828180104011c0000050300a083318808e0001914140c02804100480002a460c028041062024000822f0182818050401200003388280a01041200900000174060d050300a01700000c85d01828180500b800060a958300a01040120005d0182818020280411000018296e0c0280410048
  | 8, 0, 13 => 0xc140c02820cc48024000060c028041054020a200003590300a0104150090001780c1491060141004800000820a1801402080238008203050140208240120010a1780c140c02820090002e80c140c79814020880000c143d060140208024000073f050300a010401200041018281805041980900001834145506014020480000c14050082090040ec0005e03050300a082401200003050dc1805040104d000000280a0104120c4047
  | 8, 0, 14 => 0x470060a060140208024104060a1b8300a01040124005d019c4140c0280411000018281805a000410048000bc140c028041062024000060a028041048023ba00003848281805008200900042828540c02804100480000c140c02804111202400014370601402083101200003068281805008105100000174060a06014102670000c6e0c01014020802400006b206828180500812000000184418050082008e000000c140c0280408187
  | 8, 0, 15 => 0xc140c028200828134000ba41018281805008220002f01828740c02820090002200c140c02804100f80000c180500820a804964000ba03050300a010407600003050304605008200900000174140c02804106270000c1542060140208024000060a060140208023a200044050300a01040101f0002e80c140c02c1802088004a8ba03050300a01044000060a2a8300a080209a0014101828180500820090000182922050082090048
  | 8, 1, 0 => 0x2c8140c028041062024000060c010140208020a200003050300a0104012870005000c180500820a8048002b05e03050300a08024000060d050300a01310120005d0182818050082091000018300a0104150c404800000060a2f8300208023800060d050300a012a0120000001970140c0280408e0001948143706004100480000c140c02ce4020802400006b20524418050401200003428300a01040105100005154180500820c4048
  | 8, 1, 1 => 0xc1a0a060c00a010240013a0a0601402083101200003060c00a01041500900001828188a028041004800028aa0c0f81402080240000724050300a0104012000030548c18050082009000050dc180500820080f8003d0ba03050300a01044000060a150300a01040120001a2e80c140c00820090002e80c1491060140208800000060d050d00a01023800060a060140208460120000a06014020831010510000000c14170280410047
  | 8, 1, 2 => 0x28180500820a862024000060a060140253020a2000030519c1802028200900001830040500820a80480000c140c02944100407c0000729050300a010401200003050140208241180900000028180504188c20470000c140c028041070024000060a0601402085b0120000306a14140c028040900001828180504188082680000c8e0a02804104802400006850601402082a01200003050f40a01040101f0000182818050415008268
  | 8, 1, 3 => 0xd0a0a060145208024000060d050300a010203e000030532c1805008200900305030040500820080f90000c180500820a80407c0000745050300a0104012000030601402089695009000018281830028200826800000060a378300a080238028803050300a0104012000691780c140c0282009000050300a010418a440480000c1a0a060080a010240000003068300a012a011c000342828180500820510006600c140c0280410048
  | 8, 1, 4 => 0x1100611060140208024000060a060080a080209a0000342829140500820090000000c1805041500826700420060a060140208024000140c1801402083101200003678281805008200900001954185e02804100487080c140c010140208024800d203050140208240120000a060165c010418809000018281805008215404800028180500821d2620240000685050300a080209a0006901828180504198090000000c140c0282008147
  | 8, 1, 5 => 0xc1a0a060160c010240000003428300a01040a1c000a060080a01041880900001828de0c028041004800000180500820a862023800060c02c1802082a012000032c834140c0280409000018281805040101e2680000db00d050300a0102400006710682818050081200003388300a0104150090002e8bc060a060141004800000060a06014027a0238010a0a0601402083101200000220281805008201ee000000c1a0a0601408267
  | 8, 1, 6 => 0x104060d050300a01024000069d050300a01040120000a060140208310101f0002e9a4060a060140208800104060c028041054024000060a060140208020520005d018280a0104120090001780c140c11814100480000c1a0a0601402040ec000060a0651c0a0104012000000682818050098808e0001828aa0c02804101d800000060d060080a01023800ba03050300a0833012000030601402082a0103b0000182818050082009468
  | 8, 1, 7 => 0xc1a0a488300a01024000060a0601410040e89a0002f2200c140c0282009000000281805041880826700110060a0b814020802400006910601402082a01200003050300a01040125900001834140c02804900480000d640a3f01402080240000671050300a080209a00003060140208241500900000028540c028041004700000345d018281801043800060a588300a01040120011c018280a010412009003050300a01040101e1d9
  | 8, 1, 8 => 0x390060a060140208024000140c02c18020831012000a0018281805008200900001828b60c010140204800110060a060141066024000060a061f80a010401200041018281805040104d0003480c6e0c028041004800000c003050300a08023800e20a0601402083101200003050300a010448809000019c4180202804100480000e900a060140208024000060d050300a010206200044018281805080200900005030600500820080f8
  | 8, 1, 9 => 0xbc060a02820900470000c140c02ce80208024000060a0601410480209a0000a060140208310103b0002200c14050082090048
  | 9, 0, 0 => 0x2e80c140c02804100483480c140c028041004801829220c028041004801828180500820900482080c140c028041004801828180500820081d800028180500820c40470182818058300410048019c4140c02804100480000c140c028200826701828180500820080f80000c1a0a060140204701828180202804100480000c180500820a804701a14140c02804100480182818300280410048
  | 9, 0, 1 => 0x1828180500820c404801828180500820a8048018281805008200828801ac8140c028041004801828aa0c028041004800174060a06014020871780c140c0280410048018286e0c02804100480000c140500820900470000c140c02820cc047000bc060a06014100472200c140c0280410048
  | 10, 0, 0 => 0xc140c0280410047
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfff0000fff800000000000000000000000703801ffff99b56000000003f003f01e0ff00ff03cff00f7ffffffffffff800000000000000fff0000000003ffffffffc000000000000000000000000001fffe038e00fc00e01ef0f0f0e32f0f0fe001f801f8ef0000000000000000
  | 0, 1 => 0xfff0000000000000000000000000007e007e3bc1ffffffb7ffffffc003ffff81d9dffffccdabffffedf800001fff0000007ffe07fff9cfff03f0038078000000003fffc00007fff800001fffe00001ffff83fe00fc00e01e0000fffc0000000001c719c0ecee666666d5e66656
  | 0, 2 => 0xfc00000fff8000003fff00000007e07fff8003fe0001fff8000018fffc0003ffe00fffffffff000001ffe07e00700f000000000000000fff03f00380780000000000000071c01f801c03c000000001fffe00003fffc00000ffff00000000001c7007e00700f787878719000000
  | 0, 3 => 0xfff00000000000003fff000000071c01f801c03c0001e1c01e1e073f000003ffe00000000000000001f800001fff0000007ffe078781c000ffff0000000003ffffc0000f8007e007e03c1ffffffffffffffc003fe33f1dfd000000000000000001ffffc0ece800000000000000
  | 0, 4 => 0xfff03f00380780003fff03c3c0e71c01f801c03c000000000000000000000381c00ffffccdabffff29ffffffe0000000007ffffffffe0fc000000380000003fff03c3c0e7ff81f87ffc3c000000000000000003ffffffffffffffffff00000007ffffe000ff80007ffe07fff9c
  | 0, 5 => 0xfff03f003807bfffffffffc3c3f8000000703800000199b01fffe53ffc0fc00e01effff00000f0f0c00000001fffffffff8000000001ffff03f003807bffffffffc000007ff8000000001fffe000000000038e00fc00e01ef0f000000f0f0c0001fffe00000000000000000000
  | 0, 6 => 0x3fffc00000000007ffffff800000000000000000000000000000000ffffccdab0000000000001c0e000000666c07fff94fc0fffffff803fffffff000003e7e000007ffc01fffe0007e00018c0000fc000000000000000ffff01f8000000000000007ffe0000000
  | 0, 7 => 0xfc00fc0783ffffff6fffc03dfff80007ffffffffe00001ffff83ffc0003ffe000000fffc0ffff3807e0001fff007fff8001fffff9c03f00000007fc0000000fffffc180001f8000001fffe00001e1e183ffffffc0e01e000000000000001ffe0000000000000000007fffff
  | 0, 8 => 0x3fffff0007fffffc000ffffff18007fff800001fffe000000001838e0000000000fffff0e32000001fffffffffffffffffffff800000000fc00fc0783fc03ffff3ffffff1c01f801c03dfffff9f77e1e1ffffc0003ffe00fffffffffffff38001fffe000007fff80000787860
  | 0, 9 => 0xff8ffc7ff73333336af3f3eb0007e07fe3fc20000000001e1e03ffc0ffc0fe1f00ff00fc300000800007e00000e7fffe66d5f87876fff03f003807bfffffffffffffffff81f801c03dfffffffffffffffffc000000000000000000ffff0007ffffe000ffffff8001f800063
  | 0, 10 => 0xe3803f003807bfffffffffc3c3f8e3fe07fe3fc2000000000000003ffffffffffff0000fffc0ffff39ffe0001fffff80007ffff80001f000ffffe076773333336af3332b0007e007e03c1fffffe079fe01efffc0fc00e01ef0f0f0e32f0f0ffffe0000000007ffffffff80001f
  | 0, 11 => 0xfc00fc0783fc03fc0f3ffffd8007fff800000000000001fffe00000000000000ffffffffffffffe001c719c0eceffffe66d5e66656000e38ce076773333336affffeb0000000000001fffe00001fffe03f03fffffff9dfffffffebfffffdc7007e00700f7878787197fffff
  | 0, 12 => 0xe3803f003807bc3c3c38cbfffff8e3fe07fe3fc21e1e1e39a1e1e000000fc00e01e000000000000000001c719c0ecefffffffffffffffe3803f003807bffffc38cbc3c3f8007ffffffffe000000001fffffc0000fc00e01e000000000f0f0ffc7007e00700f7ffffffffffffff
  | 0, 13 => 0xff803f003807bc3c3fffcbc3c3fffffffffffffffffe00000000000003f03ff1fe1ff00ff03cff0ff6001f801f80f07fffff81e7ffffbe3803f003807bffffc38cbfffff81fffff8003ffffffffffe0001ffffffffc00000fffffffffffffc0001f801f8ef07f807fede7fffff
  | 0, 14 => 0xfc00000fff800000333603fffca0007ffff03b3b999999b57ffff58003fffc001ffffff00000ffffc6001fffffffffffffffffffffffffff0000fff9880003fff53fffce80001f8000001fffe00001ffff83f03ffffffe00fffffffc0fffff9fffffffffffffffffffff80007f
  | 0, 15 => 0xe38ce0767400000000000000700000001c0000001e1c01fffe73f000003ffe000000f0e00ffff38001f801f80f07fffff81e7ffffb000ffff000677fffc000ac000317ff80000fc4c40000664a8000027ffc000000000fffffffc0000001ffffffffffff80007ffff80007f
  | 1, 0 => 0xffffffffffffc000000003fffc07e0000001c0000001fff81fffe73ffffffffffffffff00000ffffc1ffe0001fff0000007ffff80001c000ffff000000000000000000007ff8000000001ffff99b560000000038ff381d9dfcfcccdabffffec001c719c0ecefffffffffe66656
  | 1, 1 => 0xfffffffffc0003ffffffffff8007ffff03b3bffff99b579999db8e00fc00e01efffff0e32fffffe0000000000007fff8001f8000630000000000000000000003fffc07e000007ffc00000000001fffe0380000038fc000000fcf80ffff38001f81ff8ff0800000000000000
  | 1, 2 => 0xffffe07677ffffffffffffff8007ffffffffe000000001ffff800038ff381d9dffffccdabfcfcedffe00003f13119999992a1999a9e3803f003807bc3c3fffffc3c3ffff81f87ffc3c0001fff81fffe73fe00fc3ffe1ef0f0ffff2fffffe38ff81ff8ff08787878e6800000
  | 1, 3 => 0xfff00000000000003ffffc000007ff81f801c03dffffe1c65e1e1fc003fffffffffffff00000fffffe001fffe000000000000007fffe0e3803f003807bc3c3fffcbfffff80071c6703b3bffff99b7f9999dffe00fc00e01ef0f0f0e32f0f0fe0000001fff000000000007fff9c
  | 1, 4 => 0xfff03f003807bc3c3fffffc3c3ffff8e398fc4c46666664a80000a4003fffc001ffffff0003f0000c6001ff19f8efeffe67fedfffffff000ff8cfc77f7ffffffffffffff80071c6703b3b9999fffd7ffff780000003ffe000000fffc0ffff39ffe0001ffffffffffffff80001f
  | 1, 5 => 0xfff0000000003c3c3fffc8000000007ffff03b3bf9f999b57f9f9d80038e3381d9dffffccdabffffedffffffe0700f7ffffffffffffffe3f03f003807bffffc38ffc3c3f81ffffffffffffffe0007fffffffffc0ffc0fe1f000000fc300ff09ffe07e00700f78787fff978787f
  | 1, 6 => 0xfff0000fffffc0003ffffffffcffe000007ffc000001fff800000738000fc00e01e0000f0e00f0f0fe00007e00700f78780000078787f000fc00fc0783ffffffffffc03df1c7fff81c03dffffe1c65fffffc0000fc000000f0f000000ffffc1c7007e00700f000000000000000
  | 1, 7 => 0xfff0000fffffc0003fff000000e7fffe07fe3fc3ffffffffe0000000038e3381d9dccccfffffccccbe001f801f80f07f807f81e7f807b0000000000000000000003ffffff1c01f801c03c000000001e1e1fc003fffc00000ffff00000ffff01c7007e00700f7ffff871ff8787f
  | 1, 8 => 0xffffffffffffc0003fff00000000007ffff03b3bffff99b5799995871ff03ff1fe100000f1c00f0f0000ff81ff8ff0878780006878780000fc00fc0783fc03fc0f3fc03d8e3fe07fe3fc200001e39a1e1e0071ff03ff1fe10f0f000000f0f0007ffffe000ffffff8001fffffff
  | 1, 9 => 0xfffffff000003fffc00003ffff07fc01f801c03dfffffffe5e1e1fff000003ffe00000000000000000001fffe000007ffffffffffffff0000000000003fffc00003ffff07ffffff8003fffffe0007e00018fffc00007e262ffffffffffffffff800001c0e0000007ffe07fff94
  | 1, 10 => 0xfff0000fff8000003ffffffffce0007e007e03c0000000000000000003f003f01e0ff0fff1fdff0ff6001fffe000007fff8001fffffe30000000000003fffc00000000000007e007e03c1fffffe07ffe01ec0038e3381d9dccccccdabccccac07ffffe000fffffffffffffffff
  | 1, 11 => 0xfffffffffc000000003fffce7fc01f801c03c000000000000003fe00fc00e01ef0f0ffff2fffffe001ffffc0ece8000666c07fff94fff0000fffffc0003ffffffffff8007fff800001fffe00001ffffffffc00007e262000000000000001ffffffffffffffffe66d5fffff6
  | 1, 12 => 0xe3803f003807bfffc00000000007e07ffffffc000001fff81fffe73ffffffc7e3ffffff3327f0000d7ffffffffffffffffffffff8787f000e38ce07677ffff336affffeb0007ffff03b3b999999b57ffffdbffc000000000fffffffffffff00001f81ff8ff0fffffffffffffff
  | 1, 13 => 0xffffffffffffffffc000fc0003181fffff8003fe000000000000000003ffff81d9dffffccdab000000001f801f80f07f807f81e7f807b000fc0ffc7f84000000003fffff81f80000003fe00000007e00000fffffffffffff000000000fffffe001fffffffff800000000000000
  | 1, 14 => 0xe3803f003807bc3c0000c800031fe07ffffffc00000000000000003ffc000000000fffff0e32000001f800001fff007ffffffffffffff00000000000000003fff03fffce7e000007ffc000001ffffffffe7f8e00fc00e01e0000f0e3200003fffe0000000007ffffffff800063
  | 1, 15 => 0xe38ce076773333336af3332b71c01f801c03de1e1e1c65e1e1ffffc71cc7e262000033254333353f8e0001ffff080007ffe6ffff9c000ffffe07677c3c30308bc3c3b00071c6703b3b9f9f9fbdf9f9f5bffc000000000fffffffff000001f800001fff0000007ffe07fffff
  | 2, 0 => 0xe38ce076773333336af3332b7ffffffffffffe1e1e1c65e1e1fc003fe33f1dfdffffffdbfffccfe07ffffe000ffffff80000000060e3803f0038078000000000000000007fff800001e1e000001ffff80003f003f01e0ff00ff03cffffffc7007e00700f78787871978787f
  | 2, 1 => 0xfffffff000003ffffffffc0000000071c6703b3b999999b57fffffc003f003f01e0ff00fffffff00fe38ff81ff8ff08787878e6800000fc00000fff8000003fff03fffc07ff81f87ffc3dffffffffffffffff03ffffffe00ffff00000ffffc1ffe0001ffffffffffffffffffff
  | 2, 2 => 0xfc0ffc7f843c3c3c7343c3c07fffffffffffe0001ffffffffffc0000000000000000fffff00003ffffffffc0eceffffffffffffff6000fc00fc0780000000000000000007fff8003fe00000000000018fffc0003ffffffffffffff0000fe071fffe0000f7fff80019000063
  | 2, 3 => 0xfc00000fff8000003fff03fffce7ff80000000000000000000000000038e3381d9d000000000000001ffffffe000fffffffffff80006303f0000000003fffc000fc000000fffffffe3ffffffe1e3fe00018fffc0003fffff0000fffff00000007ffffe000ffffff8001f800000
  | 2, 4 => 0xfff0000000003c3c3c38c8000007fffffffffffe000000000000000003ffff81dffccccccdabcccceff800001fff007ffffffe07fff9cfc0fffffffffc0003fff03fffff80000007ffc00000000001fffe70003fffffffffffff0003fffffffc7007e00700f78787871978787f
  | 2, 5 => 0x1c70000fc7f8400003c7340000071c7fffffffffe1e1e1c65ffffffffffffffffff0000fffff00003fffe0001fffff800000000000000ff80000000003c3c3fffc8000007ff8000000001ffffffffffffffc000000000000fffffffff0000000000001fffff80000000000001f
  | 2, 6 => 0x7e07fff800001fffffff81ffff838e3fffc0e01e000000000000000000000000000000000000000000e38ffff03807bc3c3c38cbc3c3fffc01f87ffc3c000000000000003fe3ffffffe1effffffff2fffffe001fffe00000787800000787860
  | 2, 7 => 0xfffffffffffffffffc38cbffffff1c7ffff1fb3ffffff9f77fffffc01ff03c001e10f0f0000d000001f800001fff0000007870078781c00000000000003c3c3c7343c3c071fffff81c3ffffffe1c7fe1e1ffffc0fc3ffffff0f0ffffff0f0fffffffffffffffffffffffffff9c
  | 2, 8 => 0xfc000000000000003fff03fffc07e00000000000000000000000003f00000000000fffffffc0000001fffffffffffffffffffffffffe00000000000000000000000000007ffffffffffffe1e1fffe5fffffffffffffffe00ffffffffffffff9ff007e1fff0f78787871978787f
  | 2, 9 => 0x1fffffffffffffffffffe07ffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffdb6ffffd66aaaaaa4feaaa8e5b6edb7f57e33ffffbbfd7fffe5124bf243f41e6ff00ff03cff00f7ffffffffffffd5555549fd5557ffff924a904547ffffffffd555404802492a51400aaaaaad81fffe038e09fc09e4bef0f0f0e32f0f0ffffffffffffffd5555549fd5557f
  | 0, 1 => 0xfff924a904546aaaaaa4fc000007ffffffffffffffffffffffffffedb7ffffabf9dffffddfebffffedf80924bfff042aaafffe07fff9cfffffffffffffffffffffffffffc927fffa51401fffeaad81ffff83fe09fc2df4bef5f5ffff2f5f5fe493c719c1ecee666666d5e66656
  | 0, 2 => 0xfc04925fff8215557fff03fffce7e0124848214caaabfff80aaab8ffff6dbffff59fffffffffffff39fff6ff56faffd5555549fd0507fffffffffffffeaaaaaa4feaaabff9c37fab7dd7debebebde5fffffe493fffd28a00ffff556c0ffffc1c704fe04f25f78787871978787f
  | 0, 3 => 0xfff924a904547ffffffffd5554071c13f813c97de1e1e1c65e1e1fff012497ffe080000aa900aaaa39f80924bfff042aaafffe07fff9c924ffff4a2802aaa800002aaab02497e487e83cdfeabfedf9feabedb6ffe73f7dffaa88aa93faa88ff6dbffffd5fced55544495d55576
  | 0, 4 => 0xfffb7fab7d7fffffffffffd7d7ff1c13f813c97d4141410654141fedb76dbfabf19ffffddfebffff28db6db6bb4da880005549fd55560fc00120b7d0215557fff03d7d4e7ffffffffffff55555527f5555fc001b6d5beeae5555556c0fffffe07f6db4000fbffffaab7faaaae3
  | 0, 5 => 0xfffb7fab7d7fffffffffffd7d7fdb6edb7f57e33ffffbbfd7fffe53ffedfeadf5ffffffffffff5f5ff24924944b2577fffaab602aaa9ffffb7fab7d7fffffffffffd7d7ffffc9254822a3ffffffffeaaaa038e09fc09e4bef0f0f0e32f0f0ff249fffe94500555500000555560
  | 0, 6 => 0x924924a000003fffd55b01555407ffffffed36a355555527f555582db6492a01111ffffddfeb555501680924bd5f042aaaeefe07fff946e4b6dab5d022aaaaaa4000003e7e02492fffc10000155201555472493fffd28a00ffff556c0ffffc1f800001208002aaafffe02aaa80
  | 0, 7 => 0xffffedafd47dfffffffffffd57db6d80005aebfeaaabffffeaaaa7ffff6dbffff59fffffffffffff3807fb6dedf7acd5550001fd5551c91b49254a2fdd555555bfffffc1c925bfd010001fffeaad81ebeb83ffffffffffffaaaaaa93faaaafffff2495208a8d5555549f800000
  | 0, 8 => 0x93fffff4a2fdffffd55bffffff18125b6d000001555400000000183cf2492800010fffff5ef2555501fffffffffffffffffffffffffff492fc90fd079bfd57fdbf3fd57dfbedbfd53eb7ffffffbff7ebebfffff6dbffff59fffffffffffff39249fffe945007fffaab607fffe0
  | 0, 9 => 0x249eb8de8fe773333336af3b3ab0002402a414000000000001414009b409280341900aa009030000096db6ff545aceffffeeff5fafaf6ffffffffffffffffffffffffffffffdbfd5bebfffffffffffebebfffff6dbf69b51fffffffffffff0007f6db4000fbd5550001f800063
  | 0, 10 => 0xe3827f02792fbd7d7d7bcbd7d7f8e3ec07ec368214141421a141403ffffffffffffffffffffffffffedb600016baff80005549f80001fb6dffffeafe77bbbb336afbbbbb6db7f6d7e83cdfffffedf9feabefffedfeadf5fffafafaf3ff0f0fffff2495208a8fffffffffaaaa80
  | 0, 11 => 0xd92fdb5ff2f9bfd57fdbf3ffffdc927fffa51401fffeaad81ffff800000000000005555556c05555016dbe79dc1eceffffeeff5eeeed6b49ebadeafe77777777faffffeb4926db7a51401fffeaad81fffe03fb7fffffff9dfffffffebfffffdc704fe04f25f78787871978787f
  | 0, 12 => 0xf386ff56fbafbd7d7d7bcbfffff8e3ec07ec36821e1e1e39a1e1e0000096c09e4ae000000000a0a0fe493c719c1eceeeeeeeff5eeeed6f3cb7fa2792fbffffd7bcbd7d7f80036dab7dd5c0000000015555fc00096c09e4ae000000000a0a0ffc704fe04f25f7afafaf797afaff
  | 0, 13 => 0xff827f0b7d2fbd7d7fffcbd7d7ffffffffffffffffffffffffffffd24bf257f4be6ff00ff03cff0af7b6dfffffe5f37fffffb7e7ffffbf3cffff6fbafbffffd7bcbfffff81fdb6d0003ef55540007e00018ffffffff69b51fffffffffffffc1fa5fb6bffff77faaffffe7fffff
  | 0, 14 => 0xfc04925fff8215557fff03fffce5b6fffff57f3bffffbbfd7ffffda493fffd28aa6ffff556c0ffffc6000db6adf7572aaaaab607ffffffd24925fff9a95557fff53fffcec927fffa51401fffeaad81ffff83f93ffffffe08fffffffc0fffff8dff6db56baffd5555549f80007f
  | 0, 15 => 0xb6df3cee0f676aaaa224ae2222b7802492b7dc10aaabebd81fffe73f012497ffe085555fffc0ffff38925f921fa0f37faaffb7e7faafb02db6da000656aaa8000ac0003124900000a80c4000044028000027ffe492a41151fffffffff555500db649216baff80005549f80007f
  | 1, 0 => 0xffffffffffffffffffffffffffffe02492fffc10aaabfff81fffe73ffffffffffffffffffffffffffedb600016baac80005549f80001c924ffff4a2803fffd55b03ffff07ffc9254822a3ffffffffeaaaa02da7bff7abf9dfdfdddfebffffec493c719c1eceeeeeeeff5eeeed6
  | 1, 1 => 0x6db56fbab8000000002aaabf936fbef707b3bdddd99b579999db8e09fc09e4bef5f5f5ef2f5f5fe000000000000000000000000000924db6f4a2803fffd55b03fffc07e02492fffc10aaabfff81fffe73d012497bfe085555fdfc0ffff38000900a90500000000000050500
  | 1, 2 => 0xb6dffffeafe77ffff77fafffffb00036dab7dd5c0000000015555fedb7dffb8bd9dffffddfebfdfdec92400002a03108889992a088889e3827f02792fbc3c3c38cbc3c3ffffffffffffffffffffffffffffffe1bfd7ffebef5f5ffff2fffffe18f2015208a0850505086800000
  | 1, 3 => 0x6db00009045440002aa4fc000007ffdbfd5bebfffffffffffebebfe493fffdbeeaeffff556c0fffffe000db6a94500000000000555560e3827f02792fbd7d7d7bcbd7d7f924f1c6707b3b999999b5799995bfe09fc2df4bef0f0faf32f0f0ff200924adf7042aaaaab607fff9c
  | 1, 4 => 0xefb27f0b7d7ffc3c3ebcffc3c3fa5b0a290a80c44444440280000a40009240000a60000000000000c7fb7ff7bfffffffeefffffffffff6dbff9cfdf7ffff77fffffff77f924f1c6707b3bbbbbbbfd7bbbb580012495bee085555556c0ffff39fff24956bafffffffffffaaaa9f
  | 1, 5 => 0xfff924a904547ffffffffd555405b6fffff57f3bfdfdb9f57fdfdd89278e3383d9dddddddfebddddadfffffffffffffffffffffffffffe3fb7fa2797ffebebc38ffc3c3f81fffffb7dfff55540007f5555fc92404940be1900000090300aa09fff6ff56faffffffffffffafaff
  | 1, 6 => 0xfdb4925fffffd5557ffffffffcfb6000005ae81000015520000007380096c09e4ae5050f0e00f0f0ff0404fe04f25778782830078787f492fc90fd079bfd57fdbf3fd57df9e7fffb7dd7dffffebde5fffffe481bfd528a00f5f5556c0ffffc1e796ff44f25f55555041950507f
  | 1, 7 => 0x6db0000b5d7fc0002aa4fc0000ffffed27ec36a3ffffffffebebe009278e3383d9dccccccdabccccadb6dfdb5fa0f37fd57f81e7f807b00000000000000000000000000071c13f813c97d4141410654141fe493fffd28a00ffff556c0ffffc1c704fe04f25f78787871978787f
  | 1, 8 => 0xfffffffffffffffffffffffffffdb6fffff57f3bffffbbfd7ffffd871f603f61b410f0f0f1cd0f0f0000fb01e905a0850500006850500d92fc90fd079bfd57fdbf3fd57d861a402ec368200001421a14140071f603f61b410f0f0f1cd0f0f0007f6db4000fbd5550001f800063
  | 1, 9 => 0xfffffffda6d47fffffffffffff07fe5bfd5be97dfffffffe5ebebfff012497ffe085555fffc0ffff39249fffe945007fffaab607fffe00000000000001555555b01555407ffdb6d4823ef55555527e00018d2480000540625555776d4555513f80924bf5f042aaafffe07fff94
  | 1, 10 => 0xfdb4925fffd655557ffffffffce6db7f6d7e83cd5555540795401ed24bf243f41e6ff05ff0fcff05f7249fffe945007fffaab607fffe0924db6f4a2803fffd55b03fffc02497e487e83cdfe01fe079fe01eed27aeb7abf9dccccccdabeeeeac07f6db4000fbffffaab7faaaae3
  | 1, 11 => 0x6db56fbab8000000002aaabfffc13f85be97d4141552654141fffe1bfd7ffebef5f5ffff2ffffff6dbffffd5fceffffeeff5fffff66db0000b5d7fc0002aa4fc0000fc927fffa51401fffeaad81ffff81248000054062000022014000013fffffffffffffffffffffffffff
  | 1, 12 => 0xf3cb7fa2792fbffffd7bcbd7d7fff27ffffffc11fffffff81fffff12fedb68541f7aaaa2203f0000d7fffffffffffffffffffffffffffb6dfbefeafe77ffff77faffffeb124f7def57f3b999999b57dddddbfff6dbf69b51fffffffffffff00000900a905002aaaaab602faf80
  | 1, 13 => 0xffffffffffffeaaaaaa4feaaabf81fdb6d0003ef55540007e00018edb7ffffabf9dffffddfebffffedb25fb6bfe5f37f807f81e7fd57b00048054828000000000002828000d80000003ee00000007e00000fffffffffffffaaaaaa93faaaafe000db6adf75700000000055557f
  | 1, 14 => 0xe3827f02792fa8282820ca8283fff27ffffffc115555552015555f3ffe492a41151fffffffff555501f80924bfff042aaafffe07fff9c0000000000001555555b01555407e02492fffc10aaabfff81fffe738e09fc09e4bea0a0a0832a0a0fffff2495208a8fffffffffaaaa80
  | 1, 15 => 0xb6df3cee0f677bbbb336af3332b79c13f813c97debebebde5ebebfd24830c47c262000022014222253f86924bfffa4aaaafffe6ffff9cb6dffffeafe77ebeb63cafebebb124f1c6707b3b9b9b9bbd79b9b5bfff6dbf69b51fffffffffffff01f80924bfff042aaafffe07fff9c
  | 2, 0 => 0xb49e38ce0f677777777faf7776b7fffffffffffff5f5f5e7ff5f5fffffff7bf7dfffffffffffffddfe07f6db4000fbd5550001f800063f386ff56fbafa8282820caaaabfc927fffa51401fffeaad81ffff8124bf243f41e6ff00ff03cff00f7e70dfeadf75f7878787197d7d7f
  | 2, 1 => 0xfffffffda6d47fffffffffffff0124f1c6707b3b999999b5799995924bf243f41e6ff00ff03cff00f638fb01fb0da08787878e6878780fc04925fff8215557fff03fffce7ffffffffffffffffffffffffffff93ffffffe08fffffffc0fffff8db600016baffaaaafffffaaaa9f
  | 2, 2 => 0x48054828001414143003c3c036db6dafffffe00015527f5555fc000000000000000000000000001ffffffff5feeffffffffffffff6d92fdb5ff2f9aa802a80f2aaabd800124800014c00000000000018db6c0002d75ff0000aa93f00003e0796db40005b555500019000063
  | 2, 3 => 0xfe4db6ffff823fffffff03fffce7ffc9254822a3ffffffffeaaaa02d27aeb7abf9d88888892baaaaadfff6db5208fbfffffffffaaaae303f924a000546aaa8000fc0000007fdb6d4823ef55541427e00018db6c0002d75ff0000aa93f00003e07f6db4000fbd5550001f800063
  | 2, 4 => 0xfff924a904547ebebebcfd414007ffffffffffffffffffffffffffc9279e7383dbfccccccdabcccceffc9b6dffff047ffffffe07fff9cfc06db5fffab95557fff03fffff8002492b7dc10000000001555470001b6d5beeae000000000aaaaffe796ff44f25f7d7d7871978787f
  | 2, 5 => 0xc300009045040000284340000071c37fab7dd7de1e1e1c65f5f5ffffffffffffffaaaaaa93faaaafedb600016baff80005549f80001fff80240904043d7d7fffc9555407ffc9254822a3ffffffffeaaaa000000000000005555556c055550000000004b25700000000000001f
  | 2, 6 => 0x9000000000001555555b01555407f27fffed3401fffffff81ffff83cf3fffdbeebeaaaaa0832aaaaff200924a94500000000000555500f3cffff6fbafbebebc38cbebebfffc37fafffd7d4141552655555ffff3ffffffebeffffffff2ffffff249fffe945007d7d283007d7d60
  | 2, 7 => 0xffffffffffffffffffffffffffffbefffff7ff7ffffffbff7fffffc01e4028001410a0a0000d000001f80924bfff0428287d7807d7d1c00000000000001414143001414071fdbfd13cbfff5f5e1c7fe1e1ffbec9fc2df5fff0f0faf3ff0f0fffffffffffffffffffffffffffff
  | 2, 8 => 0xfc04925da68015557fff03fffc07e00000482000000155200000003f92492a41000fffffffc0555501fffffffffffffffffffffffffff924924a000002aaa800000000007fffffffffffffffffffffffffffffffffffff59ffffffffffffff9ff0dfebfff5f78787d7997d7d7f
  | 2, 9 => 0x1fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 329 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 329 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 329 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 329 then wireAt i else 0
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
  | 6 => 22
  | 7 => 601
  | 8 => 547
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfc533bfafb3d48acf14572d9ea458708ddbc1001dda1e803cbc1d730cab14746c773ea9ac0a0005c830c9d947f2d6e337845aabd7793769a70fa969064d6f5564d9787323cc953332c68667520fbb69c11cc76e700fd2301
  | 7, 0 => 0x1823ad11177f261c175f864b175808f0169a057a165ad6cc1626f00815c963171557faf4152e33751513d52b14eff6b114a271321467593813db80c413cca60e137d159a13525e1412e3be4f12344f22120d0f3e11d90372110d86001100ace410c2f505106f59aa0ffd77280fb83edd0e602a860e150fb00d943bdc0c902a490b8b2b4e0ae507220ad0f4b90ac65b250ab1d04f0a61ec200a35e04f0a106d0709e9056909928d3a09451ef708ff05a50898c72f0876b70807b3f6a507a8ba9d06eb86ba06d3820c0693111505f4b6be04f632b004d04f7504bc7839044817e3039d8bc8037b898702f1115b02d6b59702a5da07029be8b60285c8da00ddacaa
  | 7, 1 => 0x2f4f3ae72f3b37e52f3496002eecde952e8bd2fe2e44bd4a2e2d98992cc663a72c5fa0942b6ded562b6bd6b12b33cd122b03cfe62b00135a2ac11b1e296ceded2931c02929118cb728e7344628b46a2128a985ec283e1289280700db278b7ca5277030e427240e7a26cf67d32634f4c425c8bcd825b09a14259602d125592b36251ff9a024d1ae5b2490f63623f4142323daaaca2277646121b89a8621aab8b821811b9d2179fbd52171a688214d3cad20e5525020d7c66920917237208cfc251ffdbfd21f0aba111e7de7211caf01861cadccc41c1b4f211bd7173a1bbca6341b5f839e1abab82519e0043c19832d151931313f190d62d619011df918780cfb
  | 7, 2 => 0x4cdeec904cafc42b4c83a5fa4aa582d648fb6fdc487a7262484b38dc4842a79c48171bd147c2e0ae46b854d245a261844598f8e7453b51c844f1bd3d446036eb445e0ad84434ab20428bfec14283469f4238d4a8420439e541d1236f4128b85840a8b0033f61959f3ea0d5ee3e0109173d96ae563d7fd1de3cc63f523bbfd1513baa8bb13b8dcaae3b1ec6503abf5c353a6dfa2b3a15bdcf395041b73927368d38d819b0377e35a0373c43c5371bbcba36c2c6103652973f357a787a3535c06534fe19b334f5a8ff349f4f66347ab70e343e2e1c33a2557d33a14aa832b0d2f1327dfa053245056c3233e70f30cc821c30be63352feb76542fbed9f72f75b368
  | 7, 3 => 0x6903158268c920746889e07367ba188f679e922066fc8cd366e391a56508fb09646f49c663e0daa363da6966628ff35b6236c44d61e772176105ed17602730d05ec9502f5e7334735e21f32a5e0842b65e0501665dfd2e695ddd122b5d3864b65d2a089a5d2738d75c75eba05c35b7855c19f3645bd7019d5bc1c96e5a9eb6445a3f1ea55a25d20559fde2ca595a8fb558924e1e58603fab580195ae57d5a1bc57b36da457105f8756b38935566e4b1d54d6a6b054afdd6d549851f054101a5e53fe502253ab03fa52c314aa529eb812528bda6c5263eb315172d67050f659634fce385c4fc893494f3155844ee0a3f94eddeff44daf738d4d9065bf4d572771
  | 7, 4 => 0x842f35f48418d0d183b3d109836a57f882f8a7a782efcd10828bbd5d82688dbc81f6aa9281d34bb5817ed1338159c9f08096d1e3809451947fee75a57f16c98d7f0d5c5f7ebd748f7ea82eef7e36f1407cf299247caee35a7c8e66227c7c8b577c5bf14e7c4de4f57b4e07a07b2246947ace96237a9af9cf78cfeaa478c5d11c78af36c1788a254d782d25ae780b4f0077235fb0768628ac7664c19b75d3217673c3aba073a2ad45738999e3736600f472e9199272226be5720bcf6a71809d01712f4fe971153f286ea2cc196e3170506e295eb96ca2f2a26c7766d76c11d7556c0ef7276b9f19b56b56f87a6b34f9f16b04a4196ac05b686a77f32169c0783c
  | 7, 5 => 0xa544fc09a3c6529da3120dc9a2d7f20ba2d4b0bba2349ef6a17419bfa03607f4a00a0aa49fd130d69fa729839f8d98769ef5815a9e9fc99c9e522e459e28e6169dede79d9d89d64e9d7261319d2c109c9cea299f9cb6c4159c115c8e9bab27c59b78c7539b3dfa729aff38ec9ad556c599d39a8b998ff0809907b8ee980446f1979656a2975b89c197577c66966c1a7095faf2c59392007b9303171f92cbdb9a9254013c91a1805b919a97cf9113a2ba8fe0a3e08f0d1f5a8ec5d16a8e1b7a948d4c72af8d0962348afb01f28a6c67b38a344baf89b5f81089a815928985c13e896d434e88a004c287ef607b875bae168746381b868ac88b864f6fe98647bd1d
  | 7, 6 => 0xc2aac395c1f88f72c1d2ac37c1894602c18604b2c14a74a5c1275bc5c10ff2eabff03c62bfd91259bf9e4578be3316a8bdf972cbbdcc3961bdc78934bda6d551bd343ab3bd0f724abc8c5f21bc7cbc86bbfe3380bbc3745abb3418a8bb08f23eba5aac42ba2102eeb9ef4e69b98de3f4b9375b9fb8d0c4b4b89a4bd5b777c4cfb7599c14b754e947b739b4d9b6783b91b60cddb8b5a40fa5b5582c3eb53d267fb47928f6b4374c41b3a760c3b398956eb1d6f7a8b1a32fb5b123c7cdb096b845afcd29d1afbaf1aeafa095e0af750a15adc0bf04adbe34a5ac1afb15abfe9dd5ab4a57d0aa7b3ef3a9e134e3a9873909a8069e47a76b286fa7501816a6b7216c
  | 7, 7 => 0xdd191330dc1e7956dbef145fdb620d20db2e107ddb126aabd969bdaed8d973fcd83d9c09d7b762f6d7afbafdd74b9fccd723b091d6ecf6dfd6037abbd600ba5dd5f633f0d57f5945d515bb5fd4f9c91cd45cea96d4279a42d40fa247d3984e2ad0f9b3c2d020475ccfd2ecdbcfb91ec9cfb41cb4cf64d7cccf1008b0cefcf6b9ce85770ace7c4248ce143b7dcd71b66ccd3d5fe9cc446739cc3dd6abcc15e770cb82671bcb176c72ca146dc4c992870bc9544dabc945605bc8c84686c873b82fc861f688c81f2730c76058dbc7383d11c694e9fcc61e73d1c5d810bac5bf53d9c57678aac5687563c56630fac3f6374ac3ede37cc3418c63c31dbbbfc2b11c0d
  | 7, 8 => 0xf4216b0bf3c522d2f27cd53cf1ee5b8bf1c5bab3f1a4fc3bf1558e16f0a4b23ff0934123effe0a6fef20aaeeef189e53eefdf988ee5ea42fee0f2c2aedb5ee6ded755617eca061deec1a5c24eac73b67eab87239ea4dbb54e9f35729e9c8c069e95de944e913cc9ce8eb90d0e8d9930de8d49d57e8bdf12de8b96856e88dd33be7e1bd1ee6753491e603d098e5e99108e56d3d5be4d7559fe441dd62e3d9d697e3ae8bf7e3375186e32084a6e2e25028e293de15e23cc773e22c6feae2225662e18e958de17c80c5e13de105e0f8803fe0dd078ce0a2eb0ae02eee7ce02ea024e01c9ac7debaf748de6f68a2de4f996fde495e59de297fe9dda7b50cdd1950de
  | 7, 9 => 0xffdf9f6aff8e5b83ff68985bff3d0c90fd3b8b21fd1e2335fd115b82fc09642efb8547f4faa06856f9a9375ef93ef3d4f92eead1f928661ef900f0f7f88b93dff7cea0c2f766e720f6be1b59f6a6a6fdf6819ca5f5ffd47cf494a606f4809262f473714b
  | 8, 0 => 0x1a19358c19cec22119532120194af0fa190c087618f6971718d249fc1884162217beeb92166078f4165c071915ecdf7b1526407d143b447a13e066d31398ef5013741cbf127e08431212504611f56dd811aa665d117210dd113370610ff72b020fd78a7a0f5b4b4d0f3fa5900f0eb80d0e5087eb0c96cc030c773f860c5d09e50c3965cf0c0d30c80bfe0a830abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff092d7b59089092cb084ce4640833f081082f42f207db97c8069910f8068a02260681adb406313f6305dedabf053879fc04f8aa72040b5797030b9f2e02b2e7c0029f3d0302364b0c01dbcf08011ae94c00e34df10028e6e600274461
  | 8, 1 => 0x37839df3375cae6736703f893670394336650291360b263135fd6649357b370535758c3a351f28e73517af453415ef49340a2dc333fa8a6f32b0d2f1321af5982efb36e42dc2dfc42d85324f2c75d4d22b7606152b6276682ae1f8ba2adb030f2a709c152a4383fa2a03bd0c29c14690292cd5a028f77bf6286ba29d27b71d742770017727335ae82629e4ba254a64ef24ebbc02247c3e7f24582c8423d66c0123ba19b02337f35b22cbe4a522a83ace224ab55920d53b2f209f67771fdcceb81f6c42e51f62a8161f598dcd1ee09f861e1f0c7f1de9b2d51ceb37d71c4f9d401bfa5e071b7a5e6c1b23c1681afe2ed51aea0a4d1ab0bdc01a69146e1a3c9bce
  | 8, 2 => 0x5709eed657071c3856dcfc74547a381d546fb41b53f2a6e153af9a6d5398c6f25320374052f4ce4052c743405146eedb4fd860234fb656414f47666b4f3dc68f4ddd2f934d1f0d0a4c976bcf4b8cf701487a726248729a8747aa86504732c7a14674aa7a465611ed462e36a1455186bb454ab35b451c491b44bce07c443d19be43ce3f714340ea8c43007ac44273a13c41a5e610416b83fa4127055140bb7374404f1c0b404bf1993ff68f7c3ef803273eaffdf93e95daab3d64d1663d5b38783d4653de3d421e443bef7fd43b6203c23acd677c3ac240543ac0c3fa3a909cad3a5d6d8d39d18c6139b5888339a40a08392c4c5d38fa1ff638b59803378e462f
  | 8, 3 => 0x709f29e0700d6a296ff842d26fed42076fe334a96efb5b9c6e6019a66def1a866ddf9bf86d9071996d097f346ce1db266c3fb0cc6c2af9786c21c35c6ba5f3e66ba28d866b6945db6ab65cf36aad1ab56a971b29696c7d4d687be4eb67c38335679d2e7c670c27f966c3c21665a07173658d4dec6589e6d065386bc5650d018564ea79b163e0daa36341849a632cf89862e4a82462e151656256236e61aab76f611f4c9560e283725fe8db155f0070025ec4e5225e76f40d5df356535d9313835d5a6afc5d17cb925d16d8ca5c99a7b05c2d31435c09abb45b9300ff5b104e755aec5f875abc8ed05a9e160e5a5db14f5a10bfd65843cc1457f54dac57b36da4
  | 8, 4 => 0x8d6196138c564a1f8bd5dd3d8b240d1c8af104c38a31c075887d9a7e87d44ae6878f7c00878bfb77873e4523873abcfc863e8dca85f394f385096e75847d64f584515c62843c13038418d0d18245fc6c8162dfe380f8674380bf2f298059a252800163fe7fd0a08c7f4caa8d7f3218677eb1fcf27e66cd0b7e5546467e439ce07dbe67387d8efbe07cd1c3137c5b23ec7b4f81ea7b34b1e67ae5581c7a7d51517a73dcc57a72d59579eed83c79eac4a479dacc40796de2c7789c2ad6781bbe8877f911f877d546257780824676f5200b76ccd572769239d87610422375ae762f75a3384475835276744b2fc674202eff73f2d57472ddcc4d723112c271d18b37
  | 8, 5 => 0xae42d19aadeac070adb40031ac36fad4ac0707d9ac03c689abd1ae2faa0ea173a9dcb0daa9873909a89c5e09a87d0737a854886da8249728a7b45779a7451c10a7325707a46d1040a437b696a2dc573ea2bcd0bba2b5914ca23a47c4a1227608a08a9f8fa0580e3a9fdffdca9f9d36f59f7083209f665d639f1e214a9e6b37349e57715f9d99e6009d7dd3be9d5b548d9d4346a79c35912b9af4a6149a2e810c9a1f044199e605dd98a02c33980b9786978a38e5973e1753971576b39631d63d95a94f0e95a5e4029575775e946db52f9462b9ff93ed392e92e0a5cc92b76c1d916cbbed90bdf752904481bd90063eec8f7b7f1a8dbb17a38d9263128d8d8c8c
  | 8, 6 => 0xd2ef3c3dd2cc32a8d1c2410ad157a9bfd0a58c92d0a04b2cd08ef8b3cfa4eee7cf2bfc21cf1e1ca8ce21b05ace077de0cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcb4cccc0cb0bf4d2caada87dcaa8a944c88e04d1c7b2b977c665ab70c5abd254c57678aac4fea445c401c7bcc3b2d527c35c2706c3031b4ec2797b39c24a4dcbc1c961a3c1a17268c11ea7c2c01f313fbf932072bf45b7d7be9151c1be3cff8dbda79e73bd29a123bcfa3e40bceb6dddbcd86f7ebc493651bb314856baf6b536ba7e2584ba5dd02cb94a71c2b917cd8fb7f3667ab6e81122b5ae34cbb38388a0b2eae545b2c3d893b1b07a29b0ba412eafe6373aafb0dd90aec60e88
  | 8, 7 => 0xf0ca0198f0c94cbff07ed1b1f02010b5efa70086ef56e089ef463ff4ef20aaeeed4cb68ced407379ed235708ed11c5d7ec49cb77ec02065ceb9a0147eb96dffceb387d72e92f5526e90c618ae7b46f4be7a23e5ee60659a2e5b9d19ce5b3348ae4fa4eb6e4f1973be4c3df4fe4491768e2b31bb3e2699555e1daa23be15a8946e11b01c6e052c65fdf3590d5df333469ded08536dd4e61d9dcdb46dbdc73032bdb9cc1d4db22e5a3da67937eda40aaa2da3bba91d9ce1a0cd980a4dad92f797bd909a4cbd8a178c2d8a058a1d7a55292d76b586dd744e4e4d702bf77d6069045d56e1b5dd544fd3ed4029aa7d3c2bc15d3770f2dd3261dd9d303e22ad2ffd68c
  | 8, 8 => 0xffa59132ff4ee851fe120a71fe02d276fdcbb131fdae81a5fd7c02acfc481500fbb7c077fb8c9ad2fb7f6cb6fb10db2cfa8ae9a3fa15893bf88aecd1f7e6f7f4f7e43a7df6b1a46cf5b7f4c5f589f083f518ded3f50052a3f4ea3e47f4d53b27f4ae1d67f4abbd70f4a87c20f3481209f2d80fa1f2d2750bf2becd6af2355aabf16dda4df110d2ecf0cb414a
  | 9, 0 => 0xfbb07c3ff98822def1b3c92fd292fa8ecd087d4bcbc2a3a1c9544dabbe137c31b2f317faac905a35aa179779a4f402a5a31aba40a11191f49222e77085e9baae7b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21209100800000384040060a0a400006310920000328031000001615480000c0a10402002549420000000608810010503880000000000040000000001093286098032194304c03a8608a8601d463505300e431a8298003994304c01aaca18260188650c13000030a6410082994304c000cca18260195650c130082b286098041588314c01b84ca2860308651093008e12a4a18007994304c03908aa286019c30505300
  | 1 => 0x1aa0710000115450804000002c202000580e2010001c0910080188304800000702840200621152000022a8a100000c1028800000002c204004641420100000000000000a038800008082c402003040620000328829000018132080400c0a18400000640e2010000c0710000181320800000d20240200614162000020205100800d535080400c0a1840200304c82000002c8a90000194404804006c12a4000061508200
  | 2 => 0x30a0b1008001630480000c41aa4020004814201003086a90000181058800000b01c4000002854200000b00910000105048800006a9a8400004540a2010001c0910000016404804008a80440200620c5200002020710080015048804000b01440200324c8200001824a900001804548040082814400000000e102001826a9000009503880000000242040005802201002028a9008000e15080000c422a40200460d5201
  | 3 => 0x3460900000c1150800006a81c4020040412201002304a90080195038804000b0a84000065505200003188a90000016454804000019020400604162010012a091000010942080000090a84000000016100001aa091000018c42480400ca18240000620d52000012a071008000a048800000b20a40000460d52000031282900000c1320808004a8a8400004350c2010000c091000001a414800006081c4000035454200
  | 4 => 0x18018d414800000b00c400000280e201001aa0910080002038804008c8a840000424c8201001b04a9008019400880400c299040000254942010030a86100000d50508040060a2a40000600d52010012a091008011503880000608aa4000063501201000aa0710000006028800002ca284000030412200002304a90000002028804000ca284020005812200001328a10000095050804004ca28402006150c201
  | 5 => 0x2a051008011504880400c420a40000404152010002c0910080115050804008481440200000d410100212011008001605080400c622a4020040509201000140910080000028408008a81c4020041416200000040910080000320404000c9a8400006500e2010021a861000000a05080400ca81440200620c12010022a09100001894048040064990402004640e201000aa09100000160288000084a104020045454200
  | 6 => 0x3088a900001090388040082a2a4000061095200001820b100001051548000000228204003540a201001aa0110080099038804008298a40000404d52010032a0510000095028804000b12a40000430c82000012a0110080016354800008092a40200654c12000032a0910000059038800004a814400003540a2000012a0310000016054804006a80c40000060122010020a4a9000010535480000caa024020005909201
  | 7 => 0x6088000000038400000012a2000000012100000008a880800002544040000228202000011510000000848808000021440000001aa2000000012101000002a08000000050404000001420200001051000000086080000003544040000202202000010c101000000508000180254804000a81c4020042414201003288490000016354804008a81440000654122010022a0310000055028800000b12a402006540e200
  | 8 => 0x25040000001922000000055100000008688080000450400000021020200001091000000040880800004204000000128202000010d100000006488080000350400000018a2000000002101000006088080000320400000000c2000000015101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x2612088401e0e0680c180b050241007030140801018080200
  | 7, 0 => 0x178545c15168b0562a148a04e26128904622108803e1e0e870281b0a86832180b8582a14
  | 7, 1 => 0x258546e4a249208e4622910864220850803f1f0f478141d8e872381b8d86a34198c86230
  | 7, 2 => 0x2d05c76332c920b0140a0c0ae560a0ccaa54299482a26288eca04f149383a39199349814
  | 7, 3 => 0x36054b4140a0ccd66a349a03a200b99ccc6532058c66224050c2403017c285e2e970b636
  | 7, 4 => 0x3f1f4bc333e1ec847a141e4ea783b9d8da750a9d02e730a1c8e27037920dc151d8bcb86d
  | 7, 5 => 0x479211c8d46055168a44959102443854aa8629a1508830a0cd0445248f902803f8504e37
  | 7, 6 => 0x4d91134744ca24e2980f1752e691d0d0dc961c254c4942913d2645340b92429488b44a90
  | 7, 7 => 0x5329428a419a8d06492b8509e9810a8942a04fa78309d269ed38283a8502a140a0546a81
  | 7, 8 => 0x578bd5c95312507693568f03a7517ab156aa0b1f0d82032229129e54aa072a7309742a3a
  | 7, 9 => 0x2285564a14021cf89d19ad066b22f9fcc2153d8dcfc334c8f566151110964b15825cbe5a
  | 7, 10 => 0x4a13cdaab5e1f8d8685da7c7a352b0d574155cae028143822028155b890aa535b2d43ca2
  | 7, 11 => 0x60905802b4e0a17e280a93d3e214d220e80b5909038150d85564970c058e2225f1b92cbd
  | 7, 12 => 0xa31d8caa3e0558a332831028af1a93054a819b0d148952b095a294e055061424a690e32
  | 7, 13 => 0x6607438635986c4e3c4c8602ccb0c9a4beaf0a05194592296992952c188ac146424c78b3
  | 7, 14 => 0x1f12564365d9c96c395a8c85e3019a88ee6d50b353e2b14114b4341e9a93a14109c0ea22
  | 7, 15 => 0x6b05090d54205156500b89964bb1d948986c0bb51a6144f88828d2689e5a0cf369dc66ce
  | 7, 16 => 0x6f37470630a370d2355736c163320368be5a6c8bcaad82ca155c451a96066560ba646ad7
  | 7, 17 => 0x151dcdae52813c6672169d188ad19b91c6e21a8e0d05c0aa1cbe6a70a65c04c19905be2f
  | 7, 18 => 0x3d422190aea4e15dd2e822a0534c47385c2a275ab9890333f914f214
  | 8, 0 => 0x7a8548aae7a0543c3d0f3cc2a150abc8661e78bc1da330a055deae773b42a1e22851d8eb
  | 8, 1 => 0x7fbfa04eb80c003cff7f3f466700abf1dafb1abe9f21578bc02af876bcc2a1e383dc7af6
  | 8, 2 => 0x1ec01e2f40a05e10150a8560e33821c165067a3c1e305793c9d63d5c41067030a3b5f8f2
  | 8, 3 => 0x7a051f8ff1a9c1fcf10a0f5e8fe1ebb8e01e7b8542af283bcde0ee7a402121e7a3d1de15
  | 8, 4 => 0x78414670d0ac042b0c0f0546614570cde4330abc47b0b8142dfa1e19bc028ff853f0e015
  | 8, 5 => 0x7cc11e0f1783c83d027f3e1f81e7c2b9d61e0a2c9fcf50abd1dc150ac2a043375c382906
  | 8, 6 => 0x79051e1041abc9d7010f051d6f487c05da147e1d5feec82c05da70873f82efe78121da1e
  | 8, 7 => 0xac41e8f519c25e6f478051daeb0f4021b117f3be1505783c4290719bc5e633823ae2070
  | 8, 8 => 0x7e85c7a1538120661519bc43cf77fbf06a7081431fc4578055d6707d0502b0f7bc4a02fc
  | 8, 9 => 0xa050e0f37a1c07ab27d8542b0682bb466140a3d82aeb0a9203d0b0a3d21c3d0ac05d710
  | 8, 10 => 0x198d5f8fe80c31d6f319915e8705744a02fc78055e310790542ab278c107b1178055e504
  | 8, 11 => 0xac4a14ff823c608177f051ec351ec1090fc1ebb5db117dbadfeeb76bf1fc157a0cc2a33
  | 8, 12 => 0x870f43c157f055fefc78bb5d7087f3fc66ec813fa090187bd4e0ed79bd5daf0383c5e214
  | 8, 13 => 0x38055fe707f0cde6f278bb5e6f07d0f6081419c11f23d7ebf02a451e8f42a1e76c0de0ff
  | 8, 14 => 0xabd1ff0c7e055fcf07e2c9f8ed89051d6fc7e851d6f2883c1710322bc87af379c2622ff
  | 8, 15 => 0xac11e6f40bbf0e015240543cf07a079ecf876bb5e2fb833bde2eb7c0f42ef37a1220908
  | 8, 16 => 0x5c405650d80bf9f83d768542aeb7a3fde2707f3642a1e0a3c202f180c2208150abe82833
  | 8, 17 => 0x3c82aff
  | 9, 0 => 0xa05428330a05066151985028141985028330a0502814198cc2a140a8cc66140a0cc6633
  | 9, 1 => 0xcc2a33
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 51 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 51 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 659 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 659 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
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
private theorem z8_400 : ∀ i, 400 ≤ i → i < 405 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 400 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 405 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 28 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 28 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282265112673209414691586021559107584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_110883__k11_aux

theorem PEqualNP.Outside.V_meta_110883__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282265112673209414691586021559107584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282265112673209414691586021559107584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_110883__k11_aux.upper, PEqualNP.Outside.V_meta_110883__k11_aux.lower⟩
