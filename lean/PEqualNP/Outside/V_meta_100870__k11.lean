import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100870__k11_aux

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
def goal_122 : Nat := 0xff00ff00cc000000ff00000000000000ff00ff00cc000000ff00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0ff00f0f00000ff00000000000000fff0ff00f0f00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xff88ff88cc000000ff00000000000000ff88ff88cc000000ff00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0ff00fcf00000ff00000000000000fff0ff00fcf00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8ff88fcf00000ff00000000000000fff8ff88fcf00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(24, 56), (26, 58), (26, 90), (40, 56), (40, 104), (42, 58), (42, 106), (48, 56), (50, 58), (72, 104), (74, 90), (74, 106), (82, 90), (88, 90), (88, 120), (96, 104), (98, 106), (112, 120), (114, 122)]
def r1sG : List Nat := [24, 26, 26, 40, 40, 42, 42, 48, 50, 72, 74, 74, 82, 88, 88, 96, 98, 112, 114]
def r2sG : List Nat := [56, 58, 90, 56, 104, 58, 106, 56, 58, 104, 90, 106, 90, 90, 120, 104, 106, 120, 122]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [46292404955192, 81544691202152]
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
  | 0, 0 => 0x781f8ce30e1b9fe8eb37fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7cbfbceb5fffffe9eb37fe54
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

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (28, 60), (28, 92), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 84), (72, 104), (76, 92), (76, 108), (80, 84), (88, 92), (88, 120), (96, 104), (100, 108), (100, 116), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 24, 28, 28, 40, 40, 44, 44, 48, 52, 52, 68, 72, 76, 76, 80, 88, 88, 96, 100, 100, 112, 112]
def r2sG : List Nat := [84, 56, 60, 92, 56, 104, 60, 108, 56, 60, 116, 84, 104, 92, 108, 84, 92, 120, 104, 108, 116, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48500052612152, 83752337553512, 57365267764280]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x21e0e213
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22222222000000002222222200000001100110011001100110011001100110088880000888800008888000088880004400440000000000440044000000000202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x3e03f80370fec70e1e0003c0c3766fff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2bfb4f73fee75ebf394fd9cf766fffca9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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

namespace S_123
def pairsG : List (Nat × Nat) := [(24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (35, 99), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 56), (49, 57), (50, 58), (51, 59), (51, 115), (67, 99), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (82, 90), (83, 91), (83, 115), (88, 90), (88, 120), (89, 91), (89, 121), (96, 104), (97, 99), (97, 105), (98, 99), (98, 106), (112, 120), (113, 115), (113, 121), (114, 115), (114, 122)]
def r1sG : List Nat := [24, 25, 26, 26, 27, 27, 35, 40, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 51, 51, 67, 72, 73, 74, 74, 75, 75, 82, 83, 83, 88, 88, 89, 89, 96, 97, 97, 98, 98, 112, 113, 113, 114, 114]
def r2sG : List Nat := [56, 57, 58, 90, 59, 91, 99, 56, 104, 57, 105, 58, 106, 59, 107, 56, 57, 58, 59, 115, 99, 104, 105, 90, 106, 91, 107, 90, 91, 115, 90, 120, 91, 121, 104, 99, 105, 99, 106, 120, 115, 121, 115, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [47396228327480, 98214919485530, 124430359672936, 124568435583075, 56192456153656, 82580064450650, 98041677363304, 46292421796664, 125667847133800, 47396882638904, 44359687035448, 91582315903066, 82581238855770, 125728479983706, 46296716699704]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 7
  | 5 => 72
  | 6 => 157
  | 7 => 43
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xeb840c48e7fa0041d1c314c9c3b8022e6df5ccb9692e7d80166cf658
  | 5, 0 => 0xe70d3fc0e56cea8ae2b47150e24f52dee0e0b360db28d1b6d3f9edb3ceb61558cb481527c94ce2a9c545be07c50f604bc45a7cfbc0a3c7eebad64390baa59854ba3fca7fb8feb37cb8eba250b66aab33b4931b1fb2ec0a56b163c4a6ae8071f9a780fc3ca61f2123a4b471dfa1b388c69a7b552491329c8a8da8908388be8f4d851d3b6880c580d47feed25b7f67ae617b6c065674b4d4056f4bb27a61d541ac56a41fb25697198e56863f6f53c7f5314a2ee81946344ee043bd68ff407359d940108b413b52095731543df43097264a2e984f492ce8a5972b19ffea2a2cb6ec28e92e8d26eb86da26420a6c2553118f1c2e782c19d8f9140b9e2e450a857406
  | 5, 1 => 0xf8aeba05f70829e0f2ca5170f2477e4befe9ed82ed37dee5ed0a5e7dea4e6fd2
  | 6, 0 => 0x5ebc9a965886b916569c0c2d5548aee354c47c1953da3c6552ff57d24eb1d2f34d73d5954b4ae380488ef4d54819b5bd4810444f47f8c55b4762a5f9454dc4c3439962c1435caf9d425eb76941e4e9c040a0c0f23dd727943d5f90e03cf7e42b3c0289243992de3f37fd27b937f61ac437abcd053623bdfa3361c57d3341d9a7330ac20b32c2e53030a5d6d22dbcfe092c9017ea2c3c2ef52c25f2972be56df5296a03ec291c484a2712f18a26ca6ecb2628d3da25ea2b6725d2c4cf21b5bff220203355201409b61ff75add1dd91d001905db9c15e7169a1368e6a610c68f3a0ec029060e74a1110c076f2d07cdb0cd06f8bd6401fd4dba012ff42d00036e50
  | 6, 1 => 0xc0d56ca3c0a3c7eec024fb2bc02397b1c015c6afbfcb28acbe4972d8bd59e7d6bce3cb19bc803c24bad819c4b82792ccb71ac66cb5a7f833b4e493f0b2f3e1c2b26dae0fb1f9aa30b12d60a5afd93876ae38c3d0ae29c769ab6dd8bea8515acca82ca8aca43af86da28cf180a22e638ca17f09c2a0f0d5c69edcd3239e5d4a479e5110449e3dd9b09dad3fee9662dc6192fbb26a90535dc98e901a0d8e2dc6118c6510fe89a922538660fe84849e699d84589637833c3f8a80c580d47f2c1f5b7d3b66707773e10e76c2c74b7373bd037063da316cc4fbe86af44e496a1ca4466a090d3d66c7dd2b65b10be96568570f62b20a18625ec7066191650a6022c58c
  | 6, 2 => 0xffd68f9ffc45a9d0f7412531f6470184f3ef82caefe1089ee9f1b767e735c8bce6d783a8e3f498aae2a9b6aee18fdf17dfec8ff4dead62f0de623581dd4895a6dc5a80b0d717d1f4d645b68cd4cce91cd1ce7d2bcd1a0691ccdeb539ca5e17e6c9182312c71ce7d4c50f604bc2e0e9d6c1282dd8
  | 7, 0 => 0xe388f41bdf0605d7daef8eb2da6193ead717d1f4cd1a0691ca5e17e6c8bc1351c8901368c71ce7d4bfe114eeb313b80ca097e2039c90aff190717f2f7dacd9be7d4e94aa60d528e860128e285f6186d85ae762a9569c0c2d4e9cd50441e4e9c0418bafcc3f074be33a0d165439f6e67137f61ac434901c96344d270631d42deb2a4cf9df23b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f0000f080f08000000000f080f0800000000c000c000c000c000c000c000c000c00f0f0f0f0f0f0f0f0000000000000000f0f0f0f000000000f0f0f0f00000000f0000000f0000000f0000000f000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf080f080f080f080000000000000000
  | 0, 1 => 0xf0a0f0a0f000f000000000000000000f000f00000000000f000f0000000000c080c080c000c000c080c080c000c00f000f000f0000000f0000000f000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ac0c0c0c0c0c0c0c0000000000000000f0a0f0a000000000f000f0000000000f000f000f000f000000000000000000
  | 0, 2 => 0x8080808080808080808080808080808f0f00000f0f00000000000000000000f0c0f0c0c0c0c0c0000000000000000f0f0f0f000000000f0f000000000000f000f000f000f000f000f000f000f003070307030703070307030703070307f000f000c000c000f000f000c000c00c0c0c0c000000000c0c0c0c00000000
  | 0, 3 => 0x30303030303030303030303030303030000000000000000f0f0f0f0f0f0f0fc080c080c080c080c080c080c080c080000f0f00000f0f00000f0f00000f0ff0f00000f0f00000f0f000000000000f0f0f0f000000000000000000000000c080c080c080c080000000000000000f0a0f0a0f0a0f0a0000000000000000
  | 0, 4 => 0xf000f000f000f000f000f000f000ff0f0f0f0f000f000000000000000000f000f000f000f000f0000000f000000f0f0000000000000f0f000000000000f0f0f0f0f0f00000000000000000000f0f0f0f0c0c0c0c0000000000000000f080f080f080f080f080f080f080f08f0a0f0a000000000f0a0f0a00000000
  | 0, 5 => 0xf0f00000c0c00000f0f00000c0c000080808080c0c0c0c080808080c0c0c0c00000000f0f0f0f000000000f0f0f0fc0808080c0808080c0808080c080808808080808080808000000000000000000500050f0f0f0f000500050f0f0f0ff0a00000f0a00000f0a00000f0a0000c080c080c080c080808080808080808
  | 0, 6 => 0xf0a0f0a0f0a0f0a0f000f000f000f000050005000500050f0f0f0f0f0f0f0fc080c080c080c080c000c000c000c00f0c0f0c000000000f0c0f0c00000000a0a0a0a0a0a0a0a0000000000000000f0a0f0a0f000f000f0a0f0a0f000f00a0a0a0a000000000a0a0a0a00000000f0f0f0f0f0f00000f0f00000f0f0000
  | 0, 7 => 0x50005000500050005000500050005f0c00000f0c00000f0c00000f0c0000c0c00000c0c00000c0c00000c0c0000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f5050505050505050000000000000000c0c0c0c0c000c000c0c0c0c0c000c00f000f000f000f000f000f0000000000f0f0f0f000000000f000f0000000000
  | 0, 8 => 0xc0c0c0c0c0c0c0c0f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cc0c0c0c0c0c0c0c0c000c000c000c00f0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a4040404040404040404040404040404f0f0f0f0f0f00000f0f0f0f0f0f0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0ae0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a
  | 0, 9 => 0xf0f00000f0f00000f0000000f000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c08080c0c08080c0c08080c0c0808c0c0c0c0c0c00000c0c0c0c0c0c0000a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f505050505050505050505050505050500f0f0f000f0f0f000f0f0f000f0f0ff0f00000f0000000f0f00000f000000
  | 0, 10 => 0xf0f0f0f0f000f000f0f0f0f0f000f0050505050000000005050505000000000000f0000000f0000000f0000000f00f0f000f0f0f000f0f0f000f0f0f000ff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0c0f0c0c0c0c0c0f0c0f0c0c0c0c0c00a000a000a000a000a000a000a000af0c0f0c0f0c0f0c0000000000000000
  | 0, 11 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cf0f0f0f0f0f0f0f0f0f0f0f000000003030303030303030000000000000000c0c0c0c0c0c0c0c0c0c0c0c00000000c0c0c0c0c0c0c0c0c0c00000c0c0000f0f0f000f0f0f000f0f0f000f0f0f00b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0bf0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 12 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af000f000f0000000f000f000f0000003030303030303030f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f0f0f00000f0f0000f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0af0a0f0a0a0a0a0a0f0a0f0a0a0a0a0ac0c0c0c0c0c0c0c0808080808080808
  | 0, 13 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe3808f40e3868440c080844063058a40e2408840e18284406080804
  | 5, 0, 0 => 0x1d0133e11401e061c99d5000c99d3811438e022cd086000c9823a1140032604e185006c9811669400326080985000c393086540030e4cc0a5000c3912e11401426045965000c39316554007284c58a5000c3932411400722405845
  | 5, 0, 1 => 0xc39302014007404c0845000c3933e614187266852b6001c98154114020524c0845000c3935011400740053845000c393306540071c045a65000c3a51629402426045a35000c3932e89418e042c20a6000d082021140070c4c0845
  | 5, 0, 2 => 0xd81316294003524ce8450e4c70b3429800726056985000d49302614007404ce845000c10b10294007404c0985000d7932e1140030e753845000c3935c1140030e053985001c9ae5a1140030e4c08f5000c3931a1140030e4d6045
  | 5, 0, 3 => 0x1d01308294187265cd0a6001dc811669400770045885000c3b7022140030e84284500d8187260540030e4da845001da051611400304044335001d90e021140030e4ce8450038101621140030e4c0985001c99d5a11400318045845
  | 5, 0, 4 => 0x1c73a1611401e0e809815000c3933a61400326096045064c10b342980072624084500809813811402026080845
  | 6, 0, 0 => 0xc393167c2300061c98b10298042484c08b08c0018726042186000c3c1029c23000e4c59f5a1180030e4e00108c0039426045846000c393022d1b00061c9817e1180037c4c08b08c0018726f4b84600f018726042300061c881161180030e2cfa708c00187260423b6
  | 6, 0, 1 => 0x1c98e02c423008e78187262d8003260858414c003c126056846061c701161043808c1c990161180032604b9c08c001c1524c0846000c982025c2300061c9c516118003364c08b08c00187884c0846000c3932e105300061c98116898007828098108c0018726061846
  | 6, 0, 2 => 0xc3939a2c23003c0c981167180030e4e60b08c00187022d3846007819304045b000e4c0cb5a11801e061c98b14c001872728f846000c3a026042300064c08b921180030e4c08866c00187824c0846001c08b4eb423003c0c393025d8003262ce0414c001c826045846
  | 6, 0, 3 => 0xc381949c2300061c0a7a211800726045ad08c00f030e4c0b36000d493022c2300061c98117418003273c08b08c003a026045846000c3a5022c2300064c09c08cd8003260808466c00187273858a6000c393032c23008c0c3932e1181871c0808b08e0018726105336
  | 6, 0, 4 => 0xf0f030e4c0b00061c981ac11801e061c98162c0039303296846000c98117542300064c0b1381180030ec898108c00187824ce846000c98202c42300061c9b1082980030f0498130c001d4022d3846000c3d30a2c2300061e9131611800726e008b08c001876e4c0846
  | 6, 0, 5 => 0xc3933e119b00061e093082980030e4ec9f08c00f030e4c59f6000c3933a2c23000710982021180030e4c08b30c00187b0045886000c98b3e702300064c10b3e1180030e4c59a14c02b871c045846000ea13022c230006bc981161180000e8098108a00187265cf846
  | 6, 0, 6 => 0xc3a126042300061c9dc16118003604c08b08c1c98e022c21a70078187824c0b0006045a73811800304045a708c00182022c2086000c38b4e105300070498138118007684c08b08c00187276c5846000e09304042300061c0974e118003b40808b08c0018726e85846
  | 6, 0, 7 => 0xc3930a5c2300000c3930261401304045ad08c00187261052b6000c3814e119b00061c9b13e1180030f8498108c00187262f0046001c98b5a1053008e0c39316118003be4de8b08c00f030e045a760178393022cd3000e4c0975a118187263858414e00187262c25d6
  | 6, 0, 8 => 0xc3b9022c2300061c981b2118003c64c08b2cc0c393025c21a7007818726045b030e4c08b3421c007260568466c001e30e4c58a6000c981167023003c1c98116b58003260808b08c0018726071046000c39316105300000c3933a114013022ce2d08c0c393022cd0a7
  | 6, 0, 9 => 0x1872604e846000c393022d3300061e0933e11800726058ad08c00f030e4c0ca6000c3e5022c2300064c0ca3811800326080ca08c0c982022c21a7000c39394105300c80c393161180030e058a708c0018e04045846
  | 7, 0, 0 => 0x61e993022c2380061e09302118187260459c08e7818726045847061c982022c23d7061c9811611e3030e4c08b08e00187262cf846061c981169c23830e4c08b0821c18726045ad08e0ed0726045847061ec13022c23830f049811611c187260458414e0018726058846
  | 7, 0, 1 => 0xbc0c393022c23830e4c0e91611c187260428b08e0f40726045847000c393032823030e4c08b0869c0030e4c08b08c0c393ce045847061c981202c23830e4c08b3e11c00726045ad08c0c3931c045847000c381169c2366061c9811611c187273808b08e0c393022c2167
  | 7, 0, 2 => 0x30e4c0bd1611c0030e4c08466d0818726045847077c393022c23803c0c393022d8003260459c08c0019304045846078c393022c23830e909811611c0030e4c58414c001872604b846
  | 8, 0, 0 => 0x18726045846
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 46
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
  | 0, 0 => 0xf83f80f803f000000c7fc00000780783cffffff00000ffc000fffc0003c000003fc603f9e787c003f7f00000
  | 0, 1 => 0x31bc7e0000000000007f80000078c787c003c000003f31b365d6672c603f90000031800007f80003c7e00000
  | 0, 2 => 0x361c6070f83f8000000c603f900000ffc000f8000003c7e07fbffffc863878300007807fbcc60000e7840
  | 0, 3 => 0x39fc0618783000000fffff000379c787c07c07f07fc0f83f80f8000ffc000000000003790000031bf7f00000
  | 0, 4 => 0xffc381f8040fffc7e00000003c7e0003ff80000f8000ffff8000000ffc3f900000003f7fc7fff318000d7fc0
  | 0, 5 => 0xf80380f803c0003f9c607c003fff0003f000361c607c00036100000ce7fff2803f303f00d003f000379c6070
  | 0, 6 => 0x31bf7f07fbfce4080fffff0003790783cc60000e7fc031b3650000031bc7ed7fff318000d6640ffff80f803f
  | 0, 7 => 0xce408028000c03f80e003fc00380e003c31b365fffffce4c9a00000c60078e787c003c7e07f80ffc00007f80
  | 0, 8 => 0xc603f9fffffffc3f9ffffcc603f90783c31bf65d667fc600982180cffff80fffff31bf7fd7fff31b37dd7e7e
  | 0, 9 => 0xf83f800003fffffffe787cc003e1e607cc60380e787c31bfffd667fce4c9a2998dffc3fffffc0f83c00f803f
  | 0, 10 => 0xfffc7efffffce40002998000007e07f80ffff81f807fc63fffe7fffc603f9e7ffc318301d0040c63fff00000
  | 0, 11 => 0xfe3ff9ff87ffffffffffc039fc0600000c603f9e7840c603f9e003cf83ffefffbf39ff67de7f3ffffff07fbf
  | 0, 12 => 0xf7b3fdf7e7efff365ffff2003c0007fbf39fc06ffffffffffff803f31bf7fd667231b365d7ff2c603f9c6070
  | 0, 13 => 0xffffffd6672f9bfe5fe67f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fa8faabfffea57fffd78415f86783cffffff85568ffea57fffd7a83da87aabfd697f9e787cffffff85568
  | 0, 1 => 0xffffff85568ad68567ff97d697f9e787cad7dfe7ffbf73b365d6672d697f985068ffea57fffd7ad7dfe05528
  | 0, 2 => 0x529361c6070f83fa880028ffffff85568ffea57fffd7ad7dfe7ffbf29680618783ad7dfe7ffbfd68251e7854
  | 0, 3 => 0x296806187830000007aa97d697f9e787c07c05705540f83fa8faabfffea5785540d697f985068ffffff85568
  | 0, 4 => 0x52820180040ffffff85568ad7dfe7ffbff82a00faa97ffffff85568ffffff85568fffffffffffffea57fffd7
  | 0, 5 => 0xf83fa8faabf5297e9c60780015a800028d297e9e687c529361840600015a800028f83fa8faabfd697f9c7078
  | 0, 6 => 0xfffffffffff0000007aa97d697f9e787cffea57fffd773b36584460fffffffffff73a245d6652fffffffffff
  | 0, 7 => 0xf83fa8faabfd017a8e283c73b365feef78c4c9a01108d697f9e787cad7dfe7ffbfffea57fffd7
  | 0, 8 => 0xd697f9ffafffffffffffffd697f9e787cfbbfedfeeff8404982180cfffffffffffffffffffffff7b7fdf7e7e
  | 0, 9 => 0xf83fa8faabfffffffe7d7cd297e9e687cd697f9e787c73b7edd667a8c4c9a2998d57c25785540f83fa8faabf
  | 0, 10 => 0xfffffffffff8c48122998505405605500fabfa9faaffffffffffffffffffffffff52820180040ffffff85568
  | 0, 11 => 0xfebff9ffafffffffffffff29680600500d697f9e787cd697f9e787cfd7ffefffbf7bfb67de7f3fffffffffff
  | 0, 12 => 0xf7b7fdf7e7efffb77ffff7ad7dfe7ffbf2968067af97fffffffffffffffffd777afffb77ffff7d697f9c7078
  | 0, 13 => 0xffffffd777afbbfedfeeff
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
  | 6, 0 => 0xee0e3d00df0605d7d1a44cfacb1180a7c70b1730c19369e0bfe114eeb37edee2a98cc057943e010084574ada7dacd9be7c11cded7a82c5b97776f83e60d528e859dbd8c5549050572a91b45b2630013825f99cd31af4975a128789690e53edc406d6224f06381e0500801e3f
  | 7, 0 => 0xce6c705eacf257f68dcd670d8048d7964b992bdd2748436a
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
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (24, 56), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (50, 58), (52, 60), (52, 116), (54, 62), (54, 118), (68, 84), (70, 86), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (82, 90), (88, 90), (88, 92), (88, 120), (96, 104), (98, 106), (100, 108), (100, 116), (102, 110), (102, 118), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 22, 24, 26, 26, 28, 28, 30, 30, 40, 40, 42, 42, 44, 44, 46, 46, 48, 50, 52, 52, 54, 54, 68, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 88, 88, 88, 96, 98, 100, 100, 102, 102, 112, 112, 114, 114]
def r2sG : List Nat := [84, 86, 56, 58, 90, 60, 92, 62, 94, 56, 104, 58, 106, 60, 108, 62, 110, 56, 58, 60, 116, 62, 118, 84, 86, 104, 90, 106, 92, 108, 94, 110, 84, 86, 90, 90, 92, 120, 104, 106, 108, 116, 110, 118, 116, 120, 118, 122]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [50707698444344, 125474086074458, 85959984298088, 48500086298168, 46292473238584, 96955907200056, 85891534567508]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7c9c242
  | 6, 0 => 0xfb022fceade52d549eb586be77c76deb5672e9504900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab54015401540154015401540154015402222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401100110015401540110011002828282828282828282828282828282855555555555555550000000000000000
  | 0, 1 => 0x550055005500550055005500550055aaaaaaaa88888888aaaaaaaa888888895554000155540000000000000000000000000002aaaaaaa800000002aaaaaaad5005500000000005500550000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4315c060b436106436150a7036159060368150607436156
  | 7, 0, 0 => 0x4361506
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 32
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
  | 0, 0 => 0x7fffff0038fe01fffccc86cd65999affc0007ffe00f03f007e01ff0000cc01ff980f00f1f9e1e3ffffff800000
  | 0, 1 => 0xffc701fe0003ffc6cd7fff9af03f00000000003fff8001ff00000001fe00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2eaaaca5fcfe2ffffccc8ecd65999affe0aa7ffeacfa3f55feabffa5ecee2fffbc5f13f1f9e1e3ffffffd15553
  | 0, 1 => 0x5a0301d00003ffeeef7fffbefa3f55d00153001f55800153a5e0aa2ffeac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 5 => 1
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x93a5a483
  | 6, 0 => 0xd37497c9c9dcc0d1b75da4bb83f0f7ea47cb63083134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0xc4100
  | 6, 0 => 0x10000100000000010000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (24, 56), (25, 57), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (49, 57), (50, 58), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (67, 99), (68, 84), (69, 85), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (83, 115), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 104), (97, 99), (97, 105), (98, 99), (98, 106), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 21, 22, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 35, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 49, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 67, 68, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 83, 88, 88, 88, 89, 89, 89, 96, 97, 97, 98, 98, 100, 100, 101, 101, 101, 102, 102, 102, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [84, 85, 86, 87, 56, 57, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 99, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 57, 58, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 99, 84, 85, 86, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 90, 87, 91, 115, 90, 92, 120, 91, 93, 121, 104, 99, 105, 99, 106, 108, 116, 103, 109, 117, 103, 110, 118, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0x7fffffffffffffffffffffffff
def pool6G : List Nat := [51811521816632, 98214718171226, 124430424233064, 87098167408739, 85891551017300, 98197538296922, 56192456153656, 58469091136568, 111391475918947, 91393537357914, 82648579724392, 86995357939802, 112490887469672, 59503875416888, 111184613750869, 45463561000504, 111253467117672, 87063808063592, 98058923948136, 48500101833528, 97991379866714, 59572897797432, 111184613423189, 51811588925496, 58400069343800, 91393403140186, 125728278669402, 86995358202964, 56261478208568, 112348682860904, 85960001141096, 50712011101240, 51811907692600]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 25
  | 6 => 365
  | 7 => 1233
  | 8 => 662
  | 9 => 41
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfbdad12af72f2f99f626e082ecaceaccd12440c1cddb7b3ecdb1092acbdf5650c5208c96aa0705c585645ed87cef67a378b6ca6465375670647ba56e40af066333e71b0f30e7d99830bce6642db3e4e021e27fa51cc442441b6e01e0189af56c075074dc
  | 6, 0 => 0x311fd280309eb6542fdecf212fc7ee0c2e85bf0b2c14dabd2be8beab29f2476b28396680266a5817263c34b823d20f752398fbd7232f8d6f2281a70121fe232b2100b335207af5c21fe0988f1fc407ce1fb82d731e2d045a1ce117df1a734302191e13d418dd9d3017f6bf5a174c636316232391147b072312f62ab61293f0651273cb661167a13510c8355c10add7591052256b0f16fb550ec930df0db140450d4025d70bf7060f0ad2b5cc0a595e970a2f024c09d210e409a901a90984466e078ae0c1075a15f806b895a505686bdd047c4d1003eb20ac03d0530a02c4d64a02146de901fe591601e21a6a01c6b55201b1e6520190ece2010185fd003fdc58
  | 6, 1 => 0x60cce5f65ffc8eae5fc9eb835f40440d5ea46c3d5e6cf0895db0e8885d3febd55b5bddee5b3e08ee5b3810755aecfd9b5960bc74594311d45912f1fe576e165957163378568bc85c5597e4b154421a1353a1a545522f309251d1490751a00bb950ba279b5054ef3e4f97e1c44f4bdbdb4c21a7304a7e01a04a722e714794859f4793156a47114a0d46d9b8fa459642d444e65d7043e7156242bda79f4283636c418ac4e34118978c40fdf3594067eae43fe254fa3f54a44e3f4582c03d95d2413d10f8ba3cd6709f3cb683bb3c83480e3bda709f3952d1053701c37136aac16b355946ea34a43e0b341e809833f29f743310a8c532ca0ff832994a4c324bf9a6
  | 6, 2 => 0x8f8bb3668f8a75da8dfce7db8d2e94bb8cdb9e198c9852738be0f9628b55590c8b29a01c8a5d387b890e09fe8883fccc883b283784a4ea32843d2150833ed3bd82a68bb2825507ea81a52a9f812efffb7f83abaa7f54d1e87f3cd25b7d1305f07cbcaea97c19726d7bea158a7bcd63687bc612d07ab5cbe678c24ec9789afcba77e0581a7768f9a175c8eaa174f661f974979d61744938a872d47e9a70b86e00703f70ab70151aeb7009635a6dba9e766daebf836d6e146b6d0915d56c8ff7f26c2a9f886b44e2696add63436acaa5946a01ee9269797c04695943486786c2d56771090c665c70b664f030cc6476afec63f4c9f3638b147662889ba462534b7f
  | 6, 3 => 0xbbdce0babb1c93a7bae746eeba80ddd3ba6e315aba1a5619b96108cfb8f4670ab798594bb56b23e4b5210f05b37d4853b2536edab1c02771b177612bb068ef45afcc88a8af6cd9cfae9274d3ad53efd2acf59652ac3c6165abdfe8b2aab2e348aa924d59aa5a789fa93b089ba87602c3a84dc8a1a7f6a02ca7e18708a76556e8a5af0ee7a5627e44a5514e80a169a27da15ff497a02b8d43a016b0019f90a9f59f4f9c8f9f0916c49e00c3519d4553c19d2d7b759cf63f6e9c7e2a929c62e12c9c37ba849ac1b0b29854dd2697f2084f9773a2c096765a54966fbb0e961a4d98942e5406941b8b30941383c0938a871592ec62f192b067a9925bd21a91b32a88
  | 6, 4 => 0xe2d072a6e1861436df4548b4df026020dec35cedde36cf32dd386a9edd292471dce21512dc3103e0dbcbd794dbab466dda57c831d9c44134d9848634d8948672d722778dd4b3fe01d4581d34d15bf8d4d0e3481bcf5cfcfccb98b5cdcb7dcd9bcb78c11aca978591ca8a95c9c98b56cbc9439cb4c93cc506c70d6dcec6f9422dc6921207c66b68c6c62f25fdc5e5ab53c5cf0c20c4c4a869c4badccdc463debec405e489c30365e9c2bb316cc28c3965c289b0abc281eb75c242ca35c242bbdcc2067bf2c18e893ec17c5efbc14d4ac5c11adedcc11182b6bfee9379bf857b3bbf5f408abf446e33bf191d62bf00a3b5bedce13abd523a13bd367591bc9598eb
  | 6, 5 => 0xffb3482efea85c92fdc4165ffc8ff7dbfc48e837fc1fc58bfbdad12afbb85760fb47d06bfb029a42facd380ef8e6fb20f8bf57faf7ba3bc9f74b0d6af6ad61fff5d8101ff5d78a13f5389e9af3cec7c3f3b5db85f185ecf7f1434a6cf0af9807f00ea5bdeecc2cb8ee75e24dee71ee2cedce7a6ded45b218ecff3b30eba1fd7fea49b1acea28a88bea20fdd5ea0b450ce9200bcfe8dffbfae867a518e8115e80e7ac0757e704dad0e5229816e36144d8e34217c4
  | 7, 0 => 0xc7135af0be626c50b9a2f320b802fe30b37ca880aea28e30a91bd830a8682730a61ec200a5779500a1830860a16031a0a15f3e70a03363809ff173d09e8b8d709abf82b09a901a9098f4acd097f3202093d95ef0908571508ff05a508b20ca80894db8b0891d3ec087bc6d50863fbfc085d631f0846faa107dca6b807cfc75b06e6a5af06e1b52406da9beb06cb4f9006af3e7e069ee05906931115067ddc87067b72fa061fa530061b55f705d95f520587632c0531292b0484cc9b047e33be0448e2bc0437022503dde23e03ac647f031d5df902f837d302f1115b02c3a51a024a685701f2ab5901d9bbc601c0a2e700bd33700052c17c00296a2e0026efe0
  | 7, 1 => 0x19574436190d62d618b6bc66188ddd57184dc4d1182d10ee181c0ca31815c0da17e67a60179f56e01707ea2216c0768316ac913716a5f85a16672ff016658c1a165ad6cc163d2d1715ef054815eccee515e7beba158ea45c1557faf4153fddbe152e3375152a4a5f1525feb914e9bf2214cf928c14a557e014a27132147ae8ee143cdd4214368de213ef030c13db80c4137d159a13525e1413208772124f981e11fd0d5211ca90d311949130116c38d1115b7150115946a011474bc3113ef7131129b4bb110d860010fe772e109319551092fa65105286ac0ffd77280fb5dcca0f4dab8f0f00e8f20eda3acc0e977a600e34febe0d8014360d1cb5990cde70a1
  | 7, 2 => 0x26668a4326653d7e26566d84261946f32608a2b82604191425fe02b425c8bcd825b64e9e24fefc26246cacb8244a9f2723d7913623d20f75238fa2e9238c1e28237f6d082346bf0422e83225227764612203a0be21af3d4421aef5ac217942e72174f91121665c9f2100b33520b904b820ae554020a3fdbf208cfc252086e9f0207ba2a3204a2fe5200418631efb0e661e54eed61e2997161e22fe391e0e51b91df8bd821db97ebd1ced1ce61cd19f961caf01861c71e4881c3ecf361c355ec21c1b4f211c0c404f1be5404a1be0f1111bcad3701bbca6341b1bdf051b10e6f41ae187861ace148f1abab8251a82b8fc19f6988819edad7f196d72f6195c0e28
  | 7, 3 => 0x34a43e0b3435bb9833215d3933153461328181fc325fc72431db9e1631d1db69318250eb30c1874830a4d5ff3084f21b300cc547300855542fbed9f72f3605002f266f2c2f1cdf502f01caf22ee83a8a2ec3067e2eae8b412ea2529b2e5b0b2a2e5488252e30869a2e2d98992dfeff862de1a7bd2d8fa4172cd3970b2c4f87552bbd11232bb31bf82ba56a5f2b9e37bc2b57f9062b41ce8e2adb17f52a974a332a81916a2a6230c02a5c92ff2a1bc42929e3487529e0b7ed297e2b152931c02929018c1128ccdb7c28c747de28b48a2f28a985ec2891e9e2284d8d9527c5edf3278b7ca5278056112773b8db2763609f274327e327240e7a26c41248267a268c
  | 7, 4 => 0x40bf425e40be4842406732c93fd7371e3f66c3a93f61959f3f4384b93f197d7d3f1870c53ea6761b3e7ea2cb3e5784fc3e47ef593df1af803dede61e3d8a41553d6d90453d45f12b3d41f7523d3b064c3d3953f53d0b30453c763adf3c57cc1b3bf4c93a3bc9b6a93b8dcaae3b6978c93b6018463af7f12a3a7944eb3a6dfa2b3a69aa0c3a6769953a36cbd73a15bdcf3a12801f39fd135939db5d6439c4b5a939ab11f439866fdb397755e639751d053960c47f395d73d2395d477e3927368d38697423386169bc372418d336ae235836a54b32369a158a367e9fd23652973f364a85543582d567355f2be7352a87163511e8b534f5a8ff34c0a98034b1ebf2
  | 7, 5 => 0x4cd089404cc975b84cafc42b4ca055284c9f76b04c87408b4c8404be4c35c23b4be803844bb611254bb054c54b5bdbda4b4b224f4b49022a4b0f9b704b0b215c4ae07b7b4ab3b23d4a77870c4a4c441249dd75b749b5e44b498c6bec496638ed494dc8ea49489e2a491384b748be5a6148871e5a485aadf048471d1647ea3dfe47555d4e472ee203471a17ac470c69ff46998366466de1674634331746250cd245deb83b45b5c21a45553f884482dbe74474265b446036eb43ed5e4243a9c225438fa482434e2aa443442cca433104b142eea78f42ba03f84286ca784283636c427afdc54266915442482ee84207394041f812fb41dca50e4128b85840d865e5
  | 7, 6 => 0x5c6f06355bf9ce315bf34b495beaa7ec5be9bf4c5bd7019d5bc1c96e5b2f385c5acaf7bb5abeb49d5abda2825a3f1ea55a25d20559fde2ca59b96e7759b0721d59936b9e595eac26595a8fb559571cb4593190ac585f81d5581dde9757e3f66c57105f8756cf2e8f56b5173b56b3893556996fef55eca32755a41e6f5564b11754ff352254f1538154edeb3854d16d1a5497707f5476faa35422d80d5410e65d54101a5e53b74a9a53b5266e5302960f52e70f8f529eb812521c8ef852112df651d60f31512a4ed8503ee0055025c54b50216f3b4f9ad1f84f97e1c44f7e7cf44f2366ae4f071e7b4ebfaadc4e1425e84dd8066a4d745a754d00fea84cdeec90
  | 7, 7 => 0x6cfe579d6cf2dada6cf2899a6cec92016ce793366c895a616c5f0b096c30ddd46c0ef7276be08eaa6bb9b00a6b93c19d6b828e3b6b7f01cc6b12ba756ac05b686a9942516a5d6d8d69fc76466983752668c9207468c831296810f87c67f8662167dfa94067ba188f67b8fd8167886c83676ab94367626fc166e9484066028f3c65f834e665cb6ba3648545f6645d12ab640f483563d7187c637f1e3c632f3cb5632a5d31631b1728630a18df62f9466b62f2ad8e622ef63a6227006461824b9e6105ed1760b4ef9f60b0a0666090e5c3608021b6607c51dc606b45c5604301865f4173ee5ef15f8d5eeead255e7a70745e0501665dfd2e695ddd122b5d774cf8
  | 7, 8 => 0x7b2246947b205a2c7b1a1ca07b1567537a9af9cf7a68497c7a33cbf279f31e1879e783ce79700894796ca7a0795538f878cfeaa478c7fc7178af36c178a679a9786ac26e77f5cd547791050e776d562d77353d2377210dc976f2570576a18abe769cd14176963864768628ac7684d74776382ba3761b003275be4e0675b65fd375b2caa275a5dada758df98c756ed074751f57d874ffc07c74fe44c974ea0b1f746f70fc743ee0ce73ec8ea573a2ad457372886073405c5672d47e9a72b15712724ec127721a85c371c9719671809d01708c04e0703e3a6a6f61bd9c6f2fc79b6f0d31046edb41df6ed9ebf36e93a4626e623f736e295eb96e0351376d5cf94d
  | 7, 9 => 0x86cc72ee86c4cffe8698f625868ac88b8687d5498654e1e88645f255860575f985ad787d857a9b80852758b68515652084a63bd98496e31e8496dc3b848f9194847892e4840328a083f759d683b3d109836a57f883631c4283420aeb8327345182bd5958828b4d8e8266625e82649a208215a0808211b84281aa4a1781a629c481a40185816145a28159c9f08142ead8812d36fe80b0623380980f6f806297bd7f6643967f61f45d7f0d5c5f7f02f3137e2c17d27e01dd267dfe23147dd76e347dc6b32f7d89fc987d8745187d7f39fa7d4e079d7d475ee27d2cd0197d2177ed7cf9946c7caee35a7c8e66227bf58cb67bd4fcb57bc612d07b4e4f277b4e07a0
  | 7, 10 => 0x965daa8995738f3a9564ff67950e8f5a94e3145094b35c5a943f0d86938c4e49937bc7e492f47ab592ec62f1929de29c9254013c9248a43491d10b0191c827d091bb27d0919a97cf91945fd99162ab0991519451914695639126fbd29113a2ba9110daea90dcb83e8ffcd42a8fea9de18f7be49c8f5a87fa8f4736618f0d1f5a8e7641ac8e51afca8de891008dc931fe8dac16758da56d178d93fd858d5841f38d4c72af8d44168d8d33e3ab8d32f1478bc9a4fc8bafc4db8b5a150b8adaba358ad410d78a45159489fc154189d827e989b4ce24895177728943d5b088de689b88dc4f8288db1f0e88856b3a880cee8687bd0df28768387b875cc5a78746381b
  | 7, 11 => 0xa52e01a8a4d55030a44f2b4aa40160d4a3c6529da38b0130a359989fa31ddd0da3120dc9a2d4b0bba23c6f93a23591f7a20981f4a1d88848a17cfcbda17419bfa14e09a6a0efc996a0c97d86a0c6f477a0ba5741a0a291f79f73db939f473ef19f3825b49ef5815a9ee672889ee33ce79ebae6bd9e522e459e4b06549e1e2fe69dede79d9dbfc3e49cf785229ca0039b9c8b4a339c115c8e9bab27c59b680f909ab2a5309a8db0ae9a8d30b19a5d01ff9a552cae9a06c13999ffa31e99d39a8b998c3f89997540cc996851049964da9a994f0535991a769d9907b8ee9886f9ef987fe3d69841accc981f8bc4981c1dba97e462b7979656a2974c7aef96ec295d
  | 7, 12 => 0xb4098ec8b3bfe351b2e6f780b2e488ceb25f9167b2115aa0b1ea7882b1d6f7a8b12eba5eb08b6749b07dc9feafdf39f1afbdde2caf6debc9af5c0aa0af36190aae322b3fae1cc239adf88a58ade460c9adc0bf04ad97e07ead8ac0eaad49e388ad17eb54ad121609ad062a91acab8bacac9d4b7eac65e7a8ac5c4aceac5bd2c7ac2a84c5abf45c4dabc3169aaba17a17ab8d39dcab88b128ab53afa1ab40f1f2ab392a54ab2b35feaa5056b2aa34e810aa1d5a1ca9f31830a9efc862a9cf8fa6a966df96a954f54ba92d13a9a92cf8e1a8b21a30a82e5aaba816a15ca7f529a7a7beda6da76bb016a736751fa6d67604a699e0a7a638dc61a616e4bfa5f12649
  | 7, 13 => 0xc18604b2c17e92afc17a63ddc177af10c13b6b54c1384c06c1275bc5c0c99b53c0ad224fc047c27ec03e47a5bff9f808bfd66a53bf96f89dbf7ad17dbf6b2baebf5f408abf3fd4d6bf16cc31bf127549beedb58fbedce13abed35d5dbe0edd4dbdf972cbbdc78934bda6d551bcf88021bc53f60abc48b831bc42ac35bc2fee86bbe8989fbbc864ccbba7e2a8bafdfc0cbae4bf4cbace1b3bbabe8c3aba1a5619b9775bf1b9509c4ab94cd0e8b9113bbdb90b3b70b89a4bd5b88b3d03b84bc6d0b7c8b347b739b4d9b6d0dfbbb6c626e1b6c11026b6783b91b5a4d64fb55bb435b54488cab50de9bfb50cda0bb4f05d68b4cd11d0b4c678f3b4b86120b4ac0da2
  | 7, 14 => 0xcd30a384cd2dcdf1cd274301cd072028ccd6c374ccb0237dcc8bc1fbcc88d239cc669e25cc493475cc3dd6abcc15e770cbc5e90bcb9fec7acb82671bcb214f4fcad384d9ca961a2ec9f7080bc9e741a6c9b4237fc9517423c94813a0c93cc506c8fa492ac8b17495c8af9a56c861f688c825cba5c8064942c7d6f5bac74dacedc675d919c66b68c6c628f1cdc61e73d1c5fce653c5d447b1c5c05a0ac59b4121c5469705c5464492c537b917c53766f3c53386e3c4a55fa2c4a27a40c4852277c465a25dc4497720c42598aac3e25d53c3b5201bc39d3cfbc3246cf4c2d18c7bc2ac82fec2931cfdc28c3965c25696b2c24e5a2fc248e519c21db6f2c1a7f180
  | 7, 15 => 0xd85bfd9ed84cc917d7b762f6d79fc674d786c149d74b9fccd739dc77d73385e9d723b091d6ecf6dfd6cee20ad68ad725d6751751d670a0d3d66a4724d61e9a62d5fe0f03d56ceadad5623b39d5221d85d511be73d4eae177d4bd2fccd46da0e1d46229a9d43ee6d4d42dbc0fd40d082cd400d373d3c7b23dd3bf3db6d39c51fed3984e2ad387fbd7d3804a83d2c617f7d2bf91f9d275bea4d240b5b8d202a09cd1ffc9acd1ebd38cd16d7dc2d140a754d120e6c4d0e8f49cd0d19668d0563805d04e8caed045cd86d02fd559d02cc86ad001ffc4d000c238cfe00e55cfcce651cf007eb0ce860bb7ce85770ace6cd0a9ce1c219ece143b7dcdd53e1bcd69eea3
  | 7, 16 => 0xe5272d10e4ae3a4ae485ba91e457fac5e440f4e9e3d9d697e31ab5a9e2f63e9ee2ecde1be2acace3e2a5312be2a40986e293de15e22c6feae1e899f6e193e6c9e1869e85e182e072e0f8803fe0efbecce0cf0ae9e02fe6a6e02ea024e0277a65e01c9ac7df358e02df1f8867df026020de770fafde50faa1de096a95ddbba01fddb4c4c7dda7b50cdd9a92e1dd87a3d8dd455094dcae06e2dca5f28adc3103e0dc198727dc16dd87dbfc2142dbef145fdbc2816ddbbbd8b2dbb49797dba99926db57c61adb2d59dedb2656a1dae8fa02dab64798daa84752da9b2f8cda7d8061da706628d9ec8cf9d9e945bed9a07129d99397fcd95954fbd8c49050d8b3a6c1
  | 7, 17 => 0xf008d9a9effe0a6fefed1434efd50b66ef9277bbef660c43ef5f6388ef2bee39ef08c131eeaa9cb3ee5ea42fee587d50ee2afce0edbd4aadedb1d2a7ed853575ed565736ed1ba3cfed10be9eecfdd758ecd6a87fecc11b7becb0f16cec8630b2ec84cd3dec581153ec4e636dec48cf8febff8874eba62559eb8a2c20eb600aeeeb477ce2eae63e18eac73b67eac536a7eab89a10ea5ac554ea0dd1fae9d38161e9d2a346e984d8d0e95de944e8bdf12de8a85c02e8a59ddce8a1d7a6e857d366e8438673e83f33b2e82947f4e7ed8c62e7e1bd1ee7911db5e7125129e692b248e668c321e6422b07e5f53b92e5ef5695e5d3c32de5c79adee592816be55f3bdf
  | 7, 18 => 0xfbccd2cafbc6e395fb9fd784fb44f4a7faf72a31facd6278faa06856fa73d564fa6d2ca9f9f6ba5df9deadd5f9dc8960f9a1a99ef97bbcf7f9573119f946cffaf906bdb1f8e4b3acf8d869e2f87247fdf85763bff8452433f7b43823f7ae3510f76bee8ef766e720f7481018f6be407ff6be1b59f6af56e8f6a6a6fdf6316362f60ee08cf5ef30d3f5c329f8f53c2b1cf51b9b1bf4cee2faf4b52652f4b04334f494a606f48dc47df47a0e00f44aa8f3f3a0b23af39b116df38df48bf3667e36f35013a3f342bbfbf2f00546f2cf0fadf2c866d9f2467e6df234ecb7f21c923ff20a2c41f1ff58a8f1fdc921f1e1c55ef0ca90eaf0b3f493f08ea6edf042d506
  | 7, 19 => 0xffe7ba53ff8e117aff797c13ff68985bfecbfadffe8323fafe204b9ffdffbc67fdacc1effd9c6aa0fd5aec58fcead502fc792c06fc6db308fc5978d2fc4a3acdfc09642e
  | 8, 0 => 0x1a8a871e19adf713191da05119056fde18f6971718d249fc1849a47e17d0b1b8179e9253168f19c115c9f8f41526407d14d8760714a557e013f1825713e03d4013d5d67113b9b299139e092c1398ef5013741cbf13525e1412afea60127e084312621fea1212504612034bf411aa665d1134d98b10fb98ac10cf47f7100673930fd78a7a0dadfa5a0d7d6c860c96cc030bfe0a830b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a6e173a0a4627ff0a1fa6d609362f25090539cd084ce464072f7f9a06e1b52404f8aa72039fa6b50335e21d030b9f2e030285c302c61e3b02b2e7c0029f3d030207384501dbcf0801203cb5011ae94c0028e6e6
  | 8, 1 => 0x2de250752dc2dfc42d964cd22d8fa4172d85324f2d3767d92d0125432c75d4d22c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd4852adb030f2a4383fa2a2fc9032a23fcd82a134ad92a03bd0c29cf964b299e18fb28f77bf628e43b1e28d33cda285ea28a283e128927fb74ab27b71d742770017727335ae82629e4ba2603f20d25c7729b25050bbd24b74147242898c823d66c0123c8f7f123511c7e22e9472922cbe4a5224ab55921fceae3213adaef211ed87820e76f1520d44a15209f67772073dbac1f6c42e51f598dcd1f233dd11de9b2d51d6cc1251cf51ab41ca7503e1c726da01bfa5e071bcad3701b7a5e6c1b2c93f61afe2ed51ac0a687
  | 8, 2 => 0x48262bfc47aa8650479eb2bf4750e8494747e7a84729fcca467d24f34674aa7a44a1f9124464ac9d44542e9c43b590c3431145a44273a13c423aaae84210a9cf41dca50e41a5e61041579f7d4129e34b40c24e17404bf1993fb6052e3f3c68383f22939f3ea9d6383e8e344a3e70b6583e26646d3db6d5af3bef7fd43b6409d33b6203c23ac240543ab903833a4ff25939fd135939c157c73958a0f3394fb8b437839df33665029135a63ddb357b3705351f28e73517af4534ee810e340a2dc333fa8a6f33c660013380ffa7326090e2321af59831e4c1ee316461b03157935130f8a76830f503c130ef0df92efb36e42ecb0af82e8161812e33970b2e1d54c3
  | 8, 3 => 0x60de9ed75ffebdc45ed814615ec4e5225e7a70745e46c38d5e10b92b5dfdfb1f5d2578a05d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c6d87de5be9bf4c5bd7019d5b03cc9f5aaf22835aa50f235a85d80d5a659f515a3189ca59e3bf5458d9d41758afec955843cc14583fe4dd5709eed656cab36256bc14ea5628883b55802c59555817c955432b3054faa4b654acda405497707f53af9a6d536d36bc52d9dbb3528778155259d3f65214412e51e8ca4851b693ab4ff417044fd5168d4fb656414f3dc68f4f2eb7bd4ef8d9b44ee79c974d654bd94d625a1e4d1f0d0a4bb054c54b7de2204b4f885c48f2133348c49ed048812873487a7262485d3356
  | 8, 4 => 0x7656ba3b763302ef75a5dada75a3384475846a727546e97a751a8a697506df3b744b2fc674202eff73f2d57473effae773d65445739aba4d72f0848b72de8bd972d47e9a7265fc27712eded371246430709f29e0709007b36fefbffa6efb5b9c6e9f6f316def1a866ddf391b6d7021b16d0443e06ccba2d86c9dac1a6c7230226c53776b6c3fb0cc6c2af9786c21c35c6ad2bbe869f4777369a020e96990f250694327da6905f1de68cac9576810f87c67c38335672269526718f76466a00faf6633c4bb661c891c65a9e55465a3f96a659bd6d4657e3cb164f452d7632f3cb562e4a82462e15165623d59bb61ef8f4561c4ca096176ff9361437d3a612176f4
  | 8, 5 => 0x8a2c30a9887fc317887d9a7e8836d17687d44ae6878f7c00873e4523873a7812869920c38679d8ee862c0e78860986fd85618e7784c7ef0684a4eb0984554d6183a7510f8379858d8335bccb82912c5381a96b4a81825f16814eb243813494a080f8674380bf2f298096d1e380761e00805cdfa18059a252802bb5fe8028538a7f4e6f717eb1fcf27e64327c7e29b6107caee35a7c6b15987c35fc257bf5a68f7be224367be06ce07b71e4607b6994847b34b1e67adff66a7a915ed17a7d51517a72d5957a4a86af7a32246e79fcbc3979eed83c79eac4a47999b958799058d57947844078bbf1df789c2ad678684b4e7761408c775fe21d76f5200b768099a4
  | 8, 6 => 0x9f7083209e7342159d9b0b2d9d99e6009d74f3089d1eedb49cf9dcd99c702a6a9b2729919a6fb1559a1ae87b99f3538199e605dd99563c299953801d98ede31198a02c339856c76d973ed5bb971d1063971b78fa971b0b0c96bfd52d95f6170295dafd759575775e9462b9ff943c37c09415222e93ef512a936e5d7d92e0a5cc92b76c1d9292db56924c0e4492251e7692239134916cbbed913ca0a89117501e90f3b9b09016997d8fd5b8278f9deae28f7e85b78f532f108f15c2b78f0d1f5a8e8a72468e51afca8d9263128d8d8c8c8d3fc2168cf9d90f8cf5db518cac0e998ca131358bfe1f158bf9ac1f8b46ae338b313f378af104c38aebb8cd8a59084f
  | 8, 7 => 0xbda79e73bd678d02bca76cc7bc61b383bbec2fc5bb73ec4ebb314856ba5dd02cb9b6b765b917cd8fb91526ddb8a6039ab6b9fdb8b54ee1f2b4cd11d0b4c678f3b3e7ae38b3a73663b36f1e86b359fd8cb3491b5db3294770b288bb04b2846bcbb270e6dfb1c7f7b8b1b9b89cb1902a73b1835a13afb0dd90ae42d19aacfa78fdac928002ac857047ac6a2aeaabd1ae2faba938e9aba72f48ab8d39dcab5143c1aaab0016aa913bfaaa8f5ebaaa3c91dea9c4022ca9167427a87d0737a7b45779a7325707a69ea38aa6132c8fa5979a20a54897d8a3bc95ada381d7eaa2bcd0bba2856c09a230c1eda22ad984a0cdf1f5a0996627a01ea3699fabd1cf9f9d36f5
  | 8, 8 => 0xd8bf007fd7575791d702bf77d64c5e49d6069045d56e1b5dd4f91132d4f48d21d4555e61d4289873d4029aa7d3e96be5d3dcceafd3c19d67d3261dd9d2e7ae7fd220727dd1bae1c4d134612bcfe6e6c3cf7e006acf1e1ca8cee4c0d7ce88a557ce791111cdfdc547cd8669b3cd75390ecc498e70cb9ed109cb64243acb510693cb4a5d35cb0bf4d2caada87dca6f605dca247a61c9819739c954b4f9c87dfbd2c8755623c8056c20c74fc98cc749d4ecc712a95cc6b13515c665ab70c5c05a0ac57e8c6bc57678aac50d2899c4fea445c4c3a943c4852277c397ce49c35c2706c267a10bc25b793ec249bed2c2054b3fc1c7c6d9c0b1d38bbe3cff8dbdadf2e6
  | 8, 9 => 0xf7c4f1aef7705476f6ba45b7f65a6128f5d284e5f50052a3f4e5aef1f4a87c20f412b20ef39a63bcf2becd6af29d48ebf28e22a6f2301733f16dda4df1585dc2f1551f9cf0ca0198f0c94cbff09d6ea6f09436cef02010b5ee43f5cfed4cb68ced235708ec628b55ec49cb77ec02065ceb6e52dfea5ac554e9f35729e9b49d18e9b0e5b2e98d012ee90c618ae7b46f4be6e25abfe6c9add1e6b6c017e5439b84e4ee52bee3e7eb29e3db6be9e2699555e1b418c1e11b01c6e02ff8c6dffc3c88dff6d8e6dfdc66f4dfae7212df7e4a35df632782df3041e7deea97d0de2301cddd2676c2dcc6191bdc400327dba8f6f6db22e5a3db17a115db1011a3dadfddef
  | 8, 10 => 0xffa59132ff6babe3ff42f187ff11ddb5fea82cddfe1aa226fe02d276fdae81a5fd7c02acfcfd74c7fc1715cdfbd7cab9fb28c0b0faea3f8cfa551912fa3b72c5fa15893bf9eda84ff98187cef9305a69f891dd94f8213c27
  | 9, 0 => 0xfb97cd91f98822def7e6f7f4f4ea3e47dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb34acaf8aa83b7faaa179779a11191f4904481bd7be7163e6aa615615c19f3644328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe425b09a1419d9378512859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffff00000000000000000000ffaa000000000000ffaa000000000000ffffffaaffff00000000000000000000ffaaffaa00000000ffaa000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffff0000ffff00000000000000000000
  | 0, 1 => 0xff00ff0000000000ff00ff0000000000cc88cc88cc00cc008888888800000000ffff0000ffff0000ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc0000770077ffffffff00770077ffffffffffffffffffffffff0000000000000000ffff000000000000ffff000000000000cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 2 => 0xfffffffffffffffffff0fff0f0f0f0f0fff0fff0f0f0f0f0cc88cc88cc00cc00cc88cc88cc00cc00ff88ff8800000000ff88ff8800000000ffffffff00000000ffffffff00000000fff00000fcf00000fff00000fcf00000ff00ff00cc00cc00ff00ff00cc00cc0088888888888888888888888888888888
  | 0, 3 => 0xffffffff00000000000000000000000000ff00ffffffffff00ff00fffffffffffff8fff8f0f0f0f0fff8fff8f0f0f0f00000ffff0000ffff0000ffff0000ffffcccccccc00000000cccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000ffaa000000000000ffaaffaa000000000000000000000000
  | 0, 4 => 0xfffffffffffffffffffffffffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cc888888cc000000cc888888cc000000ff88ff88cc00cc00ff88ff88cc00cc00ffffffff00000000ffff000000000000cc000000cc000000cc000000cc000000cc88cc88cc00cc00cc00cc00cc00cc00ffff0000ffff0000ffff000000000000
  | 0, 5 => 0xffffffff00000000ffffffff88888888cccccccc00000000ccccccccaaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffaaffaa00000000ffaaffaa00000000cccccccccc00cc00cccccccccc00cc00ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 6 => 0xffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaa000000000000000000000000ccccccccccccccccffffffffffffffffcc88cc88cc88cc880000000000000000cccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33cc888888cc888888cc888888cc888888cccccccccc000000cccccccccc000000
  | 0, 7 => 0xcc88cc88cc888888cc88cc88cc88888800ff00ff00ff00ff00ff00ff00ff00ffffeeffeeccccccccffeeffeecccccccccc88cc8800000000cc88cc8800000000ff00aa00ff00aa00ff00aa00ff00aa00ff88ff88ff88ff88ff88ff88ff88ff8800000000ffffffff0000ffffffffffff33333333333333333333333333333333
  | 0, 8 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaa00000000aaaaaaaa00000000ff00ff0000ff00ffff00ff0000ff00ffffffffaaffffffaa0000000000000000ffccffcc00000000ffccffcc0000000088888888cccccccc88888888ccccccccffaaffaaff00ff00ffaaffaaff00ff00cccccccccccccccc0000000000000000
  | 0, 9 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000000550055ffffffff00550055ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000cccccccccccc0000cccccccccccc0000ffaaffaa00000000ff00ff0000000000ff000000ff000000ff000000ff00000000ff00ff33ff33ff00ff00ff33ff33ffcc88cc88cc88cc888888888888888888
  | 0, 10 => 0xffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000cccccccccccccccccccc0000cccc0000ffaaffaa00000000ffaaaaaa00000000cccccccccc00cc00cccccccc0000000088888888cccccccc8888888888888888cc88cc88cc88cc88cc888888cc888888ff00ff00ff00ff00ff000000ff000000
  | 0, 11 => 0xffffffffffff0000ffffffffffff0000ffaaffaaff00ff000000000000000000cc88cc88cc88cc88ffaaffaaffaaffaa88888888cccc888888888888cccc8888ffffffffffffffffcccccccccccccccc33773377337733773377337733773377ffaa0000ffaa0000ffaa0000ffaa0000ffff0000ffff00000000ffff0000ffff
  | 0, 12 => 0x3333333333333333ffffffffffffffffffffffff00000000ff00ff0000000000ffff0000ffff0000ff00000000000000ff00ff00cc00cc00ff00ff00000000008888888888888888000000000000000000ff00ff00ff00ffff00ff00ff00ff00cccccccccc00cc00000000000000000055555555555555555555555555555555
  | 0, 13 => 0xcc88cc88cc88cc88cccccccccccccccc88888888ffffffff88888888ffffffff00000000cccccccc00000000cccccccccccccccccccccccccc88cc88cc88cc88cc88cc88cc88cc88ffffffffffffffffff88ff8888888888ff88ff8888888888ffffffffcc00cc00ffffffffcc00cc0000000000ffffffffffffffff00000000
  | 0, 14 => 0xcc88cc88cc88cc88cc00cc00cc00cc00aa88aa88aa88aa88aa88aa88aa88aa88cccccc88cccc0000cccccc88cccc0000ffffff00ffffff00ffffff00ffffff00ffff0000ffff0000ff000000ff000000cccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff000000000000000000ffffffffffffffffffaaffaa00000000
  | 0, 15 => 0x888888880000000088888888000000000000ffffffff00000000ffffffff0000ffeeffee00000000ffeeffee00000000fcf0fcf0fcf0fcf0000000000000000033333333333333330000000000000000cccc8888cccc8888cccc8888cccc8888ffffffffffffffffff00ff00ff00ff00ffaaffaa00000000ffffffff00000000
  | 1, 0 => 0xf0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffccffccffccffccffccffaaffaaff00ff00ff00ff00ff00ff0033773377337733770000000000000000fcf00000fcf00000fcf00000fcf00000ffaaaaaaff000000ffaaaaaaff00000088888888880088008888888888008800cccc3333cccc3333cccc3333cccc3333
  | 1, 1 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaeeaaeeaaffaaffaaeeaaeeaa3333333333ff33ff3333333333ff33ff33223322332233223322332233223322f0f0f0f0f0f0f0f0fffffffffffffffffff0fff0fcf0fcf0fff0fff0fcf0fcf0ffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000
  | 1, 2 => 0xff88ff88cc88cc88ff88ff88cc88cc88ffaaffaaff00ff00aaaaaaaa00000000ffffffffff00ff00ffffffffff00ff0088888888cc88cc8888888888cc88cc88cc88cc88cc88cc88cc88cc8888888888ffff0000ffff0000ffaa0000ffaa0000ffaaffaaffaaffaa0000000000000000f0f0fffff0f0ffff0000000000000000
  | 1, 3 => 0xffccffccccccccccffccffcccccccccccccccc88cccccc88cccccc88cccccc88ffaaffaacc88cc88ffaaffaacc88cc8800770077007700770077007700770077ff88ff8800000000ff00ff0000000000cccccccccc00cc00cc00cc00cc00cc00cc88cc88cccccccccc88cc88cccccccccccccccccccc00000000000000000000
  | 1, 4 => 0xffaaffaaffaaffaaffaa0000ffaa0000000000000000ffffffffffffffffffffffffff00ffffff000000000000000000fff00000f0f00000fff00000f0f00000ff00ff00ff00ff0000ff00ff00ff00ff030f030f030f030f030f030f030f030f0000ffff0000ffffffffffffffffffffcccccccccccccccc3333333333333333
  | 1, 5 => 0xff00ff00ff00ff00aa00aa00aa00aa0000000000ffaaffaa00000000ffaaffaacccccccccccccccc8888888888888888aaaaaaaa00000000aaaa0000000000008888888888888888fffffffffffffffffcf8fcf8f0f0f0f0fcf8fcf8f0f0f0f00000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffff
  | 1, 6 => 0x550055ffffffff00ff00ffffffffffffffffaa00000000ffffffaa00000000ffffffff00000000ffaaffaa0000000000ffff0000ffff0000ffff0000ffff0077777777333333337777777733333333ffffffff00000000ff00000000000000cccccccccc88cc88cccccccccc88cc88cccccccc33333333cccccccc33333333
  | 1, 7 => 0xff0000ffff0000ffff0000ffff0000ffccddccddccddccddccddccddccddccddaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffccccccccffffffffccccccccffffffff0000000000000000ffffffffffccffcccc00cc00ffccffcccc00cc00ffffffaaffff0000ffffffaaffff0000ffaaaaaa00000000ffaaaaaa00000000
  | 1, 8 => 0x330033ffffffff00330033ffffffffff00ff00cc000000ff00ff00cc0000000055005500ff00ff0055005500ff00ffffffffffffffffffffff0000ffff0000cccccccccccccccccc88cc880000000088888888cccccccc0000000000000000ffffffffffffffffffffffff0000000000ff00ffff00ff0000ff00ffff00ff00
  | 1, 9 => 0xffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaaaaaaaaaaaaaaaa00aa00aa00aa00fff0fff0f0f0f0f00000000000000000ffffffff00550055ffffffff00550055aa88aa8888888888aa88aa88888888880000ffff0000ffffffff0000ffff0000
  | 1, 10 => 0x33333333333300003333333333330000ffffffff00330033ffffffff00330033bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbccccffccccccffccccccffccccccffccffffffff00000000ffffffff0000ffff4444444444444444444444444444444400aa00aa00aa00aa00aa00aa00aa00aa33333333333333332222222222222222
  | 1, 11 => 0xff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffffaaffaaffaaffaacc88cc88cc88cc888888aaaa8888aaaa8888aaaa8888aaaaffffffffccccccccffffffff00000000ccccccccccccccccffffffffcccccccc8888888888888888aaaaaaaaaaaaaaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 12 => 0xffffffffffffffff000000000000ffffaaaaaaaaaaaaaaaaffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0ffaaaaaaffaaaaaaffaaaaaaffaaaaaaf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f500000000ffccffcc00000000ffccffccffccffcc00000000ff00ff0000000000
  | 1, 13 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaf0f00000f0f00000ffff0000ffff000000550055005500550055005500550055ffaaffaaffaaffaaaaaaaaaaaaaaaaaabbbbbbbb00000000bbbbbbbb00000000ddddddddccccccccddddddddcccccccc55555555000000005555555500000000f0f0fffff0f0fffff0f0f0f0f0f0f0f0
  | 1, 14 => 0xcccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00ffffffffffffffffffffffffff000000000000ffffffcc00000000ffffffcc00000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccaaaaaaaaffffffffaaaaaaaaffffffff00ff00ff00ff00ff00ffffff00ffffff
  | 1, 15 => 0xffffcc88ffffcc88ffffcc88ffffcc88ffaaffaaaaaaaaaaff00ff0000000000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000aaaaaaaa88888888aaaaaaaa88888888bbbbaaaabbbbaaaabbbbaaaabbbbaaaaaaaaaaaaaaaaaaaa8888888888888888
  | 2, 0 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa55554444555544445555444455554444aaaaaaaaffffffffffffffffffffffffffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffaaaaaaaa33003300330033003300330033003300bbbbbbbbbbbbbbbb0000000000000000ffaaffaaffffffffffaaffaaffffffff
  | 2, 1 => 0xccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ffffffffff00ff00ffffffffff00ff00ffffaaffaaffaaffaaff00ff00ff00ff0000ff00ff00ffffff00ff00ff00ffffffaaaaaaaa00000000ffffffff00000000ffffffffffffffffff000000ff000000aaaa8888aaaa8888aaaa8888aaaa8888
  | 2, 2 => 0xffffffaaffffffaaffffffaaffffffaa00550055005500555555555555555555ffffffffffffffffcc88cc88cc88cc88aa88aa8800000000aa88aa8800000000aaaaaaaaaaaaaaaa0000aaaa0000aaaa5555555555555555550055005500550055555555550055005555555555005500ffffff00ffff0000ffff0000ffff0000
  | 2, 3 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffccffcccccccccccccccccccccccccc00000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaa8888888888888888ccccccccccccccccff88ff88ff88ff88ff00ff00ff00ff00ccccccccccccccccccccffffccccffff
  | 2, 4 => 0xccccccccccffccffccccccccccffccffffff0000ffff0000ffff0000aaaa000055555555000000000000000000000000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaa00000000ffffffffffffffffccccccccccccccccffccffccffccffccaaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 2, 5 => 0xffffffffaaaaaaaaffffffffaaaaaaaa00003333000033330000333300003333aaaaaaaaaaaaaaaaffaaffaaffaaffaaff88ff88ff88ff888888888888888888aaaaaaaa00000000aa00aa0000000000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffeeffeeffeeffeeffeeffeeffeeffee
  | 2, 6 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeaaaa00aaaaaa00aaaaaa00aaaaaa00aa00555555005555550055555500555555
  | 2, 7 => 0x55555555555555554444444444444444ffffffff00000000ffccffcc00000000ffffffffcccccccc0000000000000000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffffff0000000000ffffff000000000000000000000000003333333333333333ff55ff55ff55ff55ff00ff00ff00ff00ffffffffcccc0000ffffffffcccc0000
  | 2, 8 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaaaaaa0000aaaaaaaaaaaa0000aaaa
  | 2, 9 => 0xffff0000ffff0000ff000000ff0033330000333300003333000033330000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
  | 2, 10 => 0x5555555555555555000000000000000033333333333333333333000033330000ffccffccccccccccff00ff0000000000ffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff0000005555555555550000555555555555000000ff00ff00ff00ff00ff00ffffffffffffccffccff00ff00ffccffccff00ff00
  | 2, 11 => 0xccffccffccffccffccffccffccffccffffffffffffffffffff00ff0000000000ffaaffaaaaaaaaaa000000000000000033333333333333333300330033003300ffaaffaaffaaffaaffaaaaaaffaaaaaa3333222233332222333322223333222200330033333333330033003333333333fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
  | 2, 12 => 0xffffffccffffffcc0000000000000000ffffffffcc88cc88ffffffffcc88cc8800cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000
  | 2, 13 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000ffffffffffffffffffaaffaaffaaffaa
  | 2, 14 => 0xffaaffaaffaaffaaeeaaeeaaeeaaeeaaf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff00000000ff00ff0000000000ff00ff00f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ffff00ff00ee00ee00ff00ff00ee00ee00
  | 2, 15 => 0xffffffff00000000ff00ff00ffccffcccccccccc0000000000000000ff44ff44ff44ff44ff44ff44ff44ff443333333333003300333333333300330000550055005500550000000000000000005500550055005500ff00ff00ff00ff88aa88aa88aa88aa88aa88aa88aa88aaf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 3, 0 => 0x55005500550055ffffffffffffffffff00ff00ff000000ff00ff0000000000000f000f0f0f0f0f000f000f0f0f0f0fffffff00ffffff00ff00ff00ff00ff00ffffffffccccccccccccccccccccccccaaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 1 => 0xff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffffffffff00ff000000000000000000f0f0fffff0f0f0f0f0f0fffff0f0f0f000000000333333330000000033333333bbaabbaabbaabbaabbaabbaabbaabbaaffffccccccccccccffffcccccccccccc
  | 3, 2 => 0xff00ff00ff00ff00ff00ffffff00ffffcccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ccccccccccccccccdddddddddddddddd55445544554455445544554455445544ccccddddccccddddccccddddccccdddd
  | 3, 3 => 0x88888888aaaaaaaa88888888aaaaaaaaffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000cccccccccccccccc00cc00cc00cc00ccffffffff00000000ffffcccc0000000000550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 3, 4 => 0xffccccccccccccccffccccccccccccccffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffff00ff00ffffffff00000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaaff00ff00ff00ff00ff00ff00ffffffff
  | 3, 5 => 0xff55ff55ff00ff00ff55ff55ff00ff00ff00ff00ff00aa00ff00ff00ff00aa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee5555555555555555555555550000000000550055555555550055005555555555ccccccccffffffffccccccccffffffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 3, 6 => 0x55555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffff88ff88ff88ff880000000000000000aabbaabbaabbaabbaabbaabbaabbaabbfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffcc0000ffcc0000
  | 3, 7 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000ffffaaaaffffaaaaffffaaaaffffaaaa00ff00ff00ff000000ff00ff00ff0000ff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff0000ffff0000cccc0000ffff0000cccc0000ffffffffffffff000000000000000000
  | 3, 8 => 0xffaaffaaffaaaaaaffaaffaaffaaaaaa0000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffffff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000
  | 3, 9 => 0xaaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff00000000ffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffff
  | 3, 10 => 0xff00ff00ffffffffff00ff00ffffffff00000000ffffffff00ff00ffffffffffff888888ff888888ff888888ff888888f0f0fffff0f0ffffffffffffffffffff0000000000000000ffffffffffff0000f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcff00ff00ff33ff33ff00ff00ff33ff33ffaaaaaaffaaaaaa0000000000000000
  | 3, 11 => 0xffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000ffffffffffffffffff00000000000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa
  | 3, 12 => 0xffffffffffffffffcccccccc00000000ffff0000ffff0000cccc0000cccc0000ffffccccffffccccffff0000ffff0000ffffffffaaaaaaaa0000000000000000aaaaffffaaaaffffaaaaffffaaaafffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 3, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccffffcccccccccccccccccccc3333333300000000333333330000000000000000555555550000000055555555ffccffccffccffcc000000000000000000000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee
  | 3, 14 => 0xffccffccffccffccff00ff00ff00ff00ffffaaaaffffaaaa0000000000000000ffffffffffccffccffffffffffccffccffff0000ff000000ffff0000ff000000ffffccccffffcccc0000000000000000ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaa
  | 3, 15 => 0xffffffffffffffffcccc0000cccc0000ffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000
  | 4, 0 => 0xaaffaaffaaffaaffaaffaaffaaffaaffffccffccffccffcccccccccccccccccc00005555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffffcccc00000000ffffcccc00000000ffffffff00000000cccccccc00000000
  | 4, 1 => 0xffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff00ffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ffffffffffffffffcc00cc00cc00cc00ffccff00ffccff00ffccff00ffccff00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 4, 2 => 0xffffffffffffffffffffff00ffffff00ffcc0000ffcc0000ffcc0000ffcc0000ff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00
  | 4, 3 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x3c020541c02940d074140300a504c1200c100294140080c0700a505c0d03c020554120441b0680a50640300801061417034140080c50341603c1502940d050110080a504c120441002940d03c020380a5034020300b02940900c02020075018030080101540400c02004005
  | 5, 0, 1 => 0xd03c020540a50341400c2602940d03c020940a50342403c0202942300c02020005034140082202940d03c020840a5080030080807d40d008150780a5
  | 6, 0, 0 => 0x1300c260401c029800080030080107c366000350342a00c020298000342a00c020283460002000c020cc1a07d80004c0d008320680a60001300c020c41c02980005c0d050030080160000d03c020c01a029800034030082f0b80a60000900c02004070b58000802c008010681f6000090ac020041a01d8000342a00c020a40a600013034280080802980009c2000c020041a6
  | 6, 0, 1 => 0xd008420f82f0298000344103c020284060001704c0d00c0205580004c0d0ac020fc0a60000d008290681e02980008c030081a0e0006000230dc0300801001800080020041a0f81f60000d0f4030083c029800034030082f0283460000d0a83b0080102980004c0d0e8030980a6000030080106839001800080030081a0e01f60000900c020041a01d8000803700c020041f6
  | 6, 0, 2 => 0x2a00c020041c02980000c4b008010700a604c0d03c4a00831029c0004c0d008101240a60002300c020044600180004c0d008480f80a60000d03c020a44702980008003008011181f60000d0dc110081b02980003441008010780a60000d114020041a02980004c0d00c020204460000d0a8020e03e0298000342a00c0200444600023008010683e0018000344300c260680a6
  | 6, 0, 3 => 0xd15050008010298000340f008530680a60000d00c021482f02980005c0d0a8020043e600013034500085102980004c500080113c006000170342a00c020e180000c020044e0700a60001703403008420bd80004c0d044020200a60000d00c260402f02980004c03008080700a60000d0a8110080102980008003008011341f60000d00c020c42f029800024030084c068076
  | 6, 0, 4 => 0x342a03c4a00801029c000342a00c020040560000d0a8030085b1018000342a140020040a600013034021683e02980004c5900c020044460001300c020041a16180015c2a00c021580a60000d10c370080c0298000342a00c020284060000d00c4b0080a10180005c130340300848600017034110081b0698000342a00c021540a60001704c0d008080f98000340400c020040a6
  | 6, 0, 5 => 0xd03c020680a18580005c130343a0080c60000900c020046001d80004c0d008420f80a60000d00c020204e02980004c0d0e8110080a60005f024030080802980003403008080bc0a60000d03c020040a17980004c11008100700a6000130345d00c02029800034030085c0bc0a604c0d03c4a00808029c0004c0d140020200a60000d03c020a40a0b5800034030084e028406
  | 6, 0, 6 => 0x2300c02004100018000340206c1a1240a60001300c020541c0298000341d050030040a60000d00c660080802980000c65008010681f60002000c020041007d80005c13034030085a600013034640080a18d8000341400c020300a60000d1040f0080102980005c0d10c020301a60000d10c110081a0298000344103c020540a600013034620080106980005003008010700a6
  | 6, 0, 7 => 0x131cc021c81a1c58000347000c020041860000d044020402f02980005c13034030086f60000d00c021b86d0298000342a00c021b00a60006b04c0d00c02029800024020041a0f80760001704c0d00c0210980004c0d1a8020300a60000d050030080a1018001a40d03c020400a60000900c020683801d8001a00d00c020041a6000090dc030080101d80019c0d0a8030080a6
  | 6, 0, 8 => 0x1303479008081c580004c0d00c100287c60000d0a82b008010298000342a00c020287b60000900c020044601d8000342a00c021e80a60000d0a879008011c58001e00d00c020040a60000d150030080102980004c0d00c0202007600013034021dc3e02980004c0d044021d80a60000d0a803008750298000342a00c020040760000d050030080802980004c74128020c40a6
  | 6, 0, 9 => 0x110081b0681c02980004c020203e0700a600013034110087f02980004c0d03c260400a60002a008010f81c02980003403008150bc0a60000d0a803008010298000a803008380700a60001300c73008080298000d4170342a00c02600003008010687e0298000342a00c020540a6000130342b008080298000a8031cc020040a600003008420702f0298000347d00c020200a6
  | 6, 0, 10 => 0xd2140f0080102980004c74128020200a60000d00c0f0081502980008c030081a000406000740a84a0080102980008c030085506800600013034030080a21180004c0d00c830400a60000d2080f008010298000341603c290680a60002000c020681f1018000340f008292040a60000d00c020044e02980005c13034030087760001300c021201c02980004c03008800680a6
  | 6, 0, 11 => 0xd0a8020203e02980022c0d0a8030040a6000130348a0441002980005c1300c020201c60008900c020041a029800024030080101c886000130e8020301c02980004c0321c080700a60000d0a8030084c02980005c2a00c020041c600023140020041a0018000a80321c010700a60000d0a8020f80a101800034161040f0040a60000d03c020a460029800034860a8020300a6
  | 6, 0, 12 => 0x2a248030080102980004c031cc020049160001300c1a070901018000348f03c020a40a60000d00c021202f0298000343703c020a40a60001300c021681c029800034020203e0bc0a60000d238110081b02980010c020301a0700a60000d03c020688d0298000342a00c022300a600013034110081002980004c0d0083e0283460008b04c0d00c0802980004c0d050020300a6
  | 6, 0, 13 => 0xd00c022642f02980004c730081a1c4406000170342a00c02021800024030081a01c9860000900c020041001d80004c03008420700a600013080030080802980004c0d25c110080a60000d1040f0083802980004c9200c020200a6000170342a00c021018000802a00c020040a60000d03c02004960298002540d03c020200a60000d00c022502f02980004c0d0b00224c0a6
  | 6, 0, 14 => 0xd0a8030089e02980004c12044010680a60000d0a8030085a0298000349d00c0206c0a600013034260403e02980004c0d0080c2700a60001703403008080bd80004c0d058030200a60000d0e8020302f02980005c130345d00c02600013034020c43e02980005c13034030083460000d00c9b0080a1018000340f0089a0680a60000d0582a00c010298000340f008291180a6
  | 6, 0, 15 => 0xa6024030080106980004c4a0081a29440604ca403c4a0041a029c000342a0b0020040a60000d12c020040a1c580008003008010681f600013034020041a28d80005c0d1040f0080160002300c02004000b580004c0d00c102880a60000d00c021682f0298002842300c020041a60002000c020041f0b580004c0d00c02068a060000d27c4103c0202980005c0d03c020a41a6
  | 6, 1, 0 => 0xd00c4b0083802980019873008010687160000d0a803008ad02980008c03008012b00060001303479008481c58002ac13034030084060000d0a8032a80102980004c03008770700a60002300c020041a00180000c020041a2a41f60000300801068a801d80005c13034030083160000d00c021082f02980004c0d0b0020200a60000d0a8030083302980004ca700c02004006
  | 6, 1, 1 => 0xd10c03008080298000342a008010f80a60000d05003008560298000344b008010f80a6000032c8020041a0018000348a0441b0680a60000d0a803008b102980004c500081a0004060000d00c022c01a02980004c0d03c020540a60001704c0d00c260418000342a00c020e00a600013140021541a0018000342a008012bc0a60000d00c02020ae02980003414128020040a6
  | 6, 1, 2 => 0xd00c4b008770298000349f0a8030080a6000b60340300808029800034b500c020200a6000171e00d00c02005800034020043e1380a60002a064030080102980003403008381380a60000900c02068071018000343a050020300a600000034140080c02940004c9200c020049160001300801068b402980004c0d008080f80a60006b05c130340300980003403008b30bc0a6
  | 6, 1, 3 => 0x2a00c020700a1018002f00d050030080a60000d00c020041a2ed80005c13034030080860000d03c020a41002980003403008770bc0a6000130348a00c1002980004c0d00c870200a60000d2e80f0081a02980005c0d0a803008016000131cc02004710b580005c0d00c4b0080160000d0a80321c010298002e40600c020040a6034b803c4a00801029c0003403008012dc0a6
  | 6, 1, 4 => 0x1300c020700a0d180003414008010f80a60000d00c020040b0298000342a00c0230c0a60001303403068901018000a803008080700a60000d0a803098010298000341400c020e00a60002300c020044f001800034030082f028c26000c1034030080807d800034020041a3000a6000132fc020041a02980005c0d00c020044e60000d0a803008be02980002403008012f4076
  | 6, 1, 5 => 0xca034030080802980008003008011801f60001303411008c902980004c0d190020400a600013320030080106980003c020a41a0700a60000d0080c068c702980004c0d318020400a60001312802004a50b580004cc400c0202000600003008080702f0298000342a00c021c80a6000130349700c020298000340f008013140a6000c40a8030080100180004c0d04402028636
  | 6, 1, 6 => 0x4c730080133071600013048030041a0298001040f008010700a60002300c020046000180005c13034110081060000d08c03008080298000000d03c020540a50008b05c13034030218000349f050030080a600013034020543e02980004c50008010002d60008b05c0d0a80300580004c0d00c1a32c406
  | 7, 0, 0 => 0x1303403128020c40a70000d10c3700c020040a70000d0a803008010700a70000d00c660081a028407000130342a00c020200a70001303437008012bc0a7000130349f00c021800a70001300c020041a0700770001704c0d058030041a7000130343700c022b40a700013034020cc1a0f80a70001333c020041a3380a7000c108003008010681f70000d27c0303c021180a7000130343a008010f80a700013034cd00c010680a7
  | 7, 0, 1 => 0xd303403008010680a70001303437008010f80a70000d0a803008010bc0a7000a604c0d00c020041a70001303403008080700a70000d00c02004d20bc0a70000d00c02004470bc0a70006904c0d00c020400a70001704c0d008010f8d170001303402068ad0f80a70001303402030100f80a700013034030081a3400a7000130340300801068447000130343700c022c40a70000d10c030081a0e00a7000130348f00c020e00a7
  | 7, 0, 2 => 0x1303403008080bc0a700000024030080106807600013034030081a35c0a7000d603403008010680a70000d0a803008011380a70001704c0d00c0235438700013310030080113c0070001300c021e81a0700a7000130340321c011800a7000131e4020041a0707170000d0a8030080106c0a70000d10c020041a0f80a7000130348f008010f80a7000131d04a008010400a70001300c023501a0700a7000170340303c02004467
  | 7, 0, 3 => 0xd00c020041a3840a7000130342c008011180a70000d00ce0008010680a700013034df008010680a70001303403008de0680a704c0312802004460280080005f02403008012f40a70001303403008013740a70001300c02004dc0700a70000d00c02004bd0bc0a7000db04c0d00c02028637000da04c0d00c020680a7000130ac020041a0700a70001300c020681c0287b70003505c1303403008d970000d00c02004d80bc0a7
  | 7, 0, 4 => 0x130340300801068e770001300c021801c02840700013034020403e028407000bc03403008100bc0a7000353981704c0d00c027000130349f0080c0680a70003504c0d00c02068407000130348a044010680a70003505c1300c020681c70000d0dcb500c020040a70001303403008013949170001300ce40041a0700a7000130340f008290680a700013034e300c020284070001303403388010680a70001303411008010282d7
  | 7, 0, 5 => 0x1303403008383b40a70000d0a80303c020040a70000d00c0f0080111c0a70000d08c030080113c0a7000c103403008011801f7000e604c0d00c020040a70001704c03008010401c70001303479008013b0717000b60343700c020040a70001303403008013ac0a7000130347900c020049170001303403008ea3a40a70001300c020041c0289170000004c0d00c021dc0a60001300c87004100700a700013034033a0010680a7
  | 7, 0, 6 => 0x1300c023cc1a3c80a70001300c02004f10700a70001704c0d0e80300801704c0d38c0f128020040a800013034020041a3c00a70001300c02004ef0700a700067034030081a0bc0a7000bc04c0d00c021d80a70001704c0d00c020e02d7000130349f0dc030080a70000d10c03008011180a70001704c0d0b0020041a700013034ee00c010680a70001303411008010680a7000130342c008011340a70008b0d413034030680a7
  | 7, 0, 7 => 0x130349f0081a0f80a70001704c0d008010f82d70001303403044020400a70000d38c03008010bc0a70008b04c0d00c010400a70000d00c02040380bc0a700013034020043e3b40a7000133d40300801068007000f403403008010680a70001704c0d00c020cc1a7000130340303c020200a7000130344103c020040a70000d27c4300c020680a7000130349f23c030080a700013034030081a01c4070000d00c02004d10bc0a7
  | 7, 0, 8 => 0x3008011801c0bc0a70000d008010403e0bc0a70001704c0d00c02068ad70001704c0d00c020301070001303403008013b00a70001300c02004fa0700a7000130340321c1a0e00a70001303403008010009170001303403008013e40a7000130343700c870040a70000d00c02004f80bc0a700013034023dc1a0f80a7000131d0020041a3d80a7000950340f008290680a7000c40342a00c020040a70340303c0200446028008
  | 7, 0, 9 => 0x133f00d00c010680a70001300c730081a028407000fb03403008010680a700013034870041a0f80a70001303411008013e80a7000170344300c020041a70001704c0d23c030080170000d10c03008011d80a7000c10342c008010681f7000130342b0081a0284070340f128020041a0281f80000d00c02004d50bc0a7000133100300801180007000273040d00c020041a7000133100d00c020200a700013034790081a1c4407
  | 7, 0, 10 => 0x130340300838029017000130dc030081c028407000950340f008010400a700013218020301a0700a70001303403008f30400a70005f02403008010680770000d40003008010bc0a70000d0a803128020040a70000d00c020041a0bc077000133fc0d00c020200a7000000a803008010700a60001303402004760f80a7000c103403008330681f700013034033f8020040a700013034020044d0f80a700013034fd008010680a7
  | 7, 0, 11 => 0x1300c65008010680a70010504c0d00c020040a704c0d03c4a008010282d8000130349f00c021180a70001308003008010400a7000c1034030081a0e01f70010404c0d00c020040a70001303450008010282d7000c10343700c020041f700013034030080a2444070010304c0d00c020040a70001303403128020200a7000130343700c022f80a70000004c03008080700a60001303403008104080a7000c1034030080107c367
  | 7, 0, 12 => 0x5f0242b008010680a70000d0a803008010281f70000d0ac020041a0bc0a70000d00c020682f0287b7000bc00c0206c1a0700a70001303402005080f80a7000130348200c020040a7000370a803008010700a70000d08c03008011800a7000130340241c010f80a7000130081a0f81c0284070000d00c021e81a0bc0a70000d1e4020041a0bc7170008b05c13034030046070001704c0d00c020404070001303403008014180a7
  | 7, 0, 13 => 0x130340321c011180a70001704d0a03403008017000ab05c13034030080170001303403008080281f7000031cc020041a0bc0a7000bc034110081b0680a7000e605c1300c020041c7000130dc03008080700a7000130343700c260040a70001300c021301a0700a70001300d0900801068007000130346a00c020040a7000c1034020041a0f81f70001303403008f10284070000d0a803008010289170005f02403008010282d7
  | 7, 0, 14 => 0x10d03403008011180a70001704c0d27c030081a7000130350c00801028717000133103700c020040070008b04c030041a0700a700013034260041a0f80a7000030081a0e01c0bc0a7000130348e00c020040a70003700c020041c0bc0a70001303403008012f40770001300c02004cc0700a70003505c0d00c020682f70001704c0d00c02004ed70001303450008010680a700013034020041a42c0a7000130340300808028917
  | 7, 0, 15 => 0x342a00c020284060001300c021181c0284070000d00c020041a1380a700013310020041a0f8007000020041a0f81c0bc0a7000131d04a0081a0284070001344003008010680a70001703403008010402f70001704d0f034030081a700013034020041a438717000130341600c010400a7000130343700c021c80a70000d00c020042f0289170008b39813034030040a70000d00c021802f02840700013310030081a0e0007
  | 7, 1, 0 => 0xd0a803008010281870000d1e4660080106871700013034030041a2880a70001303403008014480a7000c103403008011181f7000130350c00c020e00a70001704c0d00c020047670001704c0d00c020044d70001303403008014440a7000130342b008012f40a7000ca0343700c020040a70000d00c020041a0e40a70001303403008be3b40a70003504c0d00c021800a70001704c0d00c870041a700013034021c81a0f80a7
  | 7, 1, 1 => 0x1170342a00c020040a70001303403008014580a70001303403009150200a70000d00c66008010282d70000d08c030081a0e00a7000130342a00c020040a70001303403008ec1200a70000d08c3700c020040a70008b05c1303403068387000740342a00c020040a7000130340312c020040a70000d10c03008014500a700013034640081a0284070009503c020041a0700a70008b05c130343700c0170001300c020041c44c0a7
  | 7, 1, 2 => 0x74128020041a0bc0a70001704c0d00c0241c0170001300c02004080700a70001345c0d00c020200a70001704c030081a0704070001303403008013600a70000319873008010680a7000131d00d00c020200a7000000342a00c020200a6000130351900c020284070001300c020044f0700a70000d0dc2a00c020284070001300c870681c0284070001303403009180680a7000130350c008010f80a70000d00c02004fa0bc0a7
  | 7, 1, 3 => 0x13034030085b0200a70000d0a803008010287170000d00c020041a4740a7000133100300801118007000130351c008010680a7000c103403008011341f700003008011181c0bc0a70000004c0d00c02028346000130351b00c020040a700013034370a0020040a7000e605c13034030084070001704c0d00c020050870001704c0d00c020051a70000d08c020041a0f80a70000d0a8030085b0040a70008b05c13034010683e7
  | 7, 1, 4 => 0x1303403008080287170001303403008014800a7000130342c008010400a70000d0a803008010300a70001303403008011380a70000d0dc2a00c020200a700013034030091f0e00a70000003403008080bc0a600013034030091e0680a70008b04c0d00c1a02840704c031280200410028008000130343700c020a40a70000d0dc030082f0284070000d00c66008010680a70000d218020301a0bc0a70000d0a85900c020040a7
  | 7, 1, 5 => 0x1303403008010292570003504c0d0dc030080a700013058030041a0700a7000000340f008290680a6000ca03403008013b40a70000321c010681c0bc0a700013034020a41a0f80a70000d0081a0f82f028407000130343700c02028347000950342a00c020040a70012400c020041a48c0a70012205c13034030080170001704c0d00c260041a70001303402180380f80a7000130352100c020680a7000130345900c020200a7
  | 7, 1, 6 => 0x130344100c020e00a70000d08c03008011180a70001704c0d00c021c81a70008b05c13034030044670012a00c020041a4a40a70000d4a02a00c020040a7000e605c0d00c020042f70001303403009270680a70005f024030084c0680a70000d0dc03008080bc0a70000d00c021301a0bc0a70001303403008012580a70009504c0d00c020200a70001349803008010680a70001700c020041a0702f70001303403008d50287b7
  | 7, 1, 7 => 0x13034030080101c2d70012f0342a00c020040a70001300c021581a4b80a7000130342b008010680770000303c02004460700a7000130352800c020200a70000d10c03008010400a70000d0a803008010f80a7000130352d00c020040a7000130350c00c021dc0a700013034e300c020040a70003504c0d0081a0f80a700013008010f8d10700a700013034370ec020040a70001303403008014b00a70000d00c66008014ac0a7
  | 7, 1, 8 => 0x1303411008011800a70001303402005310f80a70001704c0d430030080170001303403008014c00a700013080030081a0284070012f04c0d00c020200a7000000344103c020040a60000d00c110081b0680a70001303403008e90e00a70001303403008080f80a70001303441008010f80a70000d0a803008010284070001300c02354380700a70008b034030041a0bc0a7000950340f0081a0284070000d00c02004cc0bc0a7
  | 7, 1, 9 => 0x131e47300801068717000130343700c02004447000130348600c020200a7000130350000c020040a700013034030080106807700095034020041a0780a7000130342b008010282d70001704c0d00c024c801700013034030080a0b47b7000170342300c020041a70000d00c020402f1b40a70001303402004e90f80a70000d00c021182f0284070001303479008011c42d70000d2182a00c020040a70000d0a803008010f00a7
  | 7, 1, 10 => 0x130353900c020040a70000004c0d00c260400a60003505c13034030082d70013804c0d00c020400a70001704d3703403008017000131d0e3128020040a70003504c0d00c021180a70001303403008014d80a700013034500080113c0a70001303403008014d40a7000134d003008010680a70001300c73008010282d70001303437008380f80a70013303403008010681f70000004c0d00c020c40a60000d0a803008010200a7
  | 7, 1, 11 => 0x1300c020cc1a0700a70001704c0d00c020a41a70000d00c02004080bc0a700017034030081a0bc407000130342b008010680a700013034030081a0287b700013034030081a4e84070002000c020041a0bc0a70000d1f403008010680a7000130e803008010700a7000130341600c1a0284070000d00c020044f0bc0a70001704c0d00c021803870001300c020e01c0282d7000130b0020041a0700a70001303403008d40680a7
  | 7, 1, 12 => 0x950340f0080111c0a70001300c02068ad0700a70001300c02030100700a7000130341400c020040a70013b03403008011180a70000d03c02004290680a70001303403390010680a70000d00c0f008460284070001345c5900c020040a7000130348a00c010680a700013034020f8d10284070001300c73008010680a70001704c0d008011803e70000d00c66008013300a700013008010f81c0282d7000130349f00c020400a7
  | 7, 1, 13 => 0xc408c03008010680070000d058030041a0bc0a70001704c0d1040300801700013034110081a0e00a70001303437044020040a70000d4f803008010680a7000130343a00c020300a700013034030080102891704c0d0580f128010680a8000130340321c010400a7000e604c0d00c020e00a70004300c020041a0700a70001323c03008010700a70001303403008100293d70001303403008014f00a70001303403008eb0e00a7
  | 7, 1, 14 => 0x1303403008f90e00a700013510020041a50c0a70000d008010f8d10bc0a70001704c0d334030041a7000131d04a008010282d70001704c0d00c02004e970001303403008013c40a7000130354200c020040a70001750413034030041a70001300c02005400700a70000d00c02004460780a70001303402118380f80a70000d00c020046e0bc0a70001303403008013bc0a7000e604c0d008010f80a70001303403008014fc0a7
  | 7, 1, 15 => 0xd00c020054c0bc0a7000130354b008010680a70000d00c020041a5281f700013034030084c0680770000d00c020682f5240a70000d00c02354380bc0a70001704c0d0dc030083870001303403008015200a700013034020043e51c0a700013034020f80a1006370000d10c030080c0680a70001300c020401c0284070001303403008ec0e00a70001351803008010680a70001303403009450680a70001303450008011800a7
  | 7, 2, 0 => 0x340312c020040a60001303403008010281870001300c870041c0282d700013034020f80a1002d70001704c0d0081a0e03e70001704c0d0dc020043e70001303402004ec0f80a70000d5400f008010680a70001300c020041a53c0a70001303403008105380a70000d3d403008010681f70001303403008015340a7000130343a00c020284070005f02403008011800a7000c103403008010401f7000130342c0081a028407
  | 7, 2, 1 => 0x130343a00c020200a70000004c0d00c020200a6001530340f008010680a700013034c6008010680a700013034030081a2944070001303403008015480a70001303411008011180a704c0d2900303c010680a800013034020041a5440a7000130342b0084c0680a70001327c030081a0700a70001704c03008010702d70001736813034030081a7000130343700c021540a7000000342a00c020040a60001300c02004ed0700a7
  | 7, 2, 2 => 0xd0b0020041a0bc0a70001303403008380295770001303464008010680a700013034021541a0f80a70001331003008010400070001315c3700c021580a700013034030081a5580a700003008010401c0bc0a70000d10c030081a028407000130348f00c02028407000130347900801330717000130349f044020680a70000d00c02068420bc0a70001704c0d00c02004d970001303403554020680a70015403403008010680a7
  | 7, 2, 3 => 0x1300c020044d0700a70000d00c020cc1a0bc0a70001303403008012700a70000d23c2a00c020040a70001300c73008013300a70000d00c023c4420bc0a70001303403008010295d700013034030081a5700a70000d0a8030081a0e00a70000d0e803008010bc0a7000130355b140020040a700013034030081a5680a70008b04c0d00c010282d700013034030081a5640a70000d00c020e02f0282d7000130355800c010680a7
  | 7, 2, 4 => 0xd0a8020041a0f80a700013034030095f0400a704c0d0dc0f128020040a80000d00d5e008010681f70001704c0d00c0211838700013034500081a0e00a7000130343700c0216c4070002000c020041a0281f70001303437140020040a7000e605c13034030080170000d008010f82f0282d70001303402158100f80a700013034020043e0295770000003403008011380a60001300c02004760700a70001315c021581a0f80a7
  | 7, 2, 5 => 0xd23c03008010bc0a7000135804a008010680a7000130340216c1a0f84070001308003008010681f70001704c0d008011183e70005f024030081a0e00a700013034020201a0f80a70005f0243700c020040a70000d00c02068ad0bc0a70000d00c02030100bc0a70000d00c66008011800a704c0d23c0f128020040a80001704c0d3b8030041a70001704c0d044020041a70000d00c020042f0283670008b0d41704c0d00c1a7
  | 7, 2, 6 => 0xc100c020041a0701f70001303403008010696770016604c0d00c020200a7000130340257c1a5940a7000950340f008010282d700013034020041a5900a70001303402005630f80a70001300c02005080700a70010d03402004460f80a70000d0dc03008011380a70002300c020041a0280070016204d6100c020041a70001300c0241c010700a70000d08c03008010400a70008b05c13034030041070001704c0d00c02100637
  | 7, 2, 7 => 0x900c020041a07c007000130351b0b0020040a70016c04c0d1e4020041a70001308003008010282d70001308c03008010680070001303403008ed0284070016b02403008010680a70001303403008420bc0a70001303403008010696a70001303569008010680a70001704c0d00c02004ec704c0d2e003128020040a80000d00c023c4380bc0a700013034030081a2300a70000d5a02a00c020040a70005f024020041a0f80a7
  | 7, 2, 8 => 0xd0a803008013b40a70000d00c020402f0284070000d198020041a0287170001704cfc034030041a7000130342a00c020e00a700013034035cc010680a70001300c260041a0700a7001720342a00c020040a7000135c403008010680a70001303570008010680a70000d008013c43e0bc0a700013034035bc010680a70001303403008015b80a7000130356800c020200a700013034035b4010680a70001704c0d00c021002d7
  | 7, 2, 9 => 0x4c0d03c4a008011180a80001308003008010680a70001303450008011180a70001740c13034030080170005f04c0d00c020200a70001303403008083b40a7000130342a008010f80a70001303402004d20f80a70001303402004470f80a70001324803008010680a7000130340321c1a0284070001704c0d00c021541a70340303c02004100281f80017204c0d00c020200a70000d00c0f008010283670005f0342a00c020040a7
  | 7, 2, 10 => 0x1704c0d00c021581070001704c0d00c020055770000d00c660081a0e00a70000d00c02004ed0bc0a70005f02403008011180a70000d0dc03198020040a7000130341600c010282d70001704c5700c021581a70001303402004bd0f80a700013034110081b0680a704c0d27c0f128020680a80000d00c02004465d00a70003504c0d00c020400a70010405c13034030080170001300c021c81a0700a70001704c0d00c02068407
  | 7, 2, 11 => 0x1704c0d00c020201a70000d198020041a0f80a70001303403008015e80a70001343003008010700a70001303402005790f80a700013034035e0010680a70000d27c030081b0680a7000170342a00c020041a70001300c020041a2a40a70001303403009770040a70000004c0d044020400a60000d27c030081a0bc0a70001703403008010bc2d700013034035d8010680a7000135d403008010680a7000130340300801180077
  | 7, 2, 12 => 0x1300c010681c0289070000d0e81400c020040a7000000341400c020040a60008b3981704c0d00c0170001303403008010297b7000130342b008011800a70001303403008600287b70002300c020041a0700a70001303403008480287170000d00c870041a0bc0a70008b05c1300c010681c7000c1034030081a07c4070006704c0d0dc030080a7000130347900801180717000bc04c0d008100f80a70001704c0d140020041a7
  | 7, 2, 13 => 0x13034020301a6040a70001303580008010680a70000d08003008010681f70000d00c020041a5fc0a700013034030081a0297e70006704c0d0081a0f80a70001300c73008011800a700013034e300c020e00a7000130357d00c020040a700013034030081a5f00a70001303403008011b80a70000d0b0020041a0281f70001717c0900c020041a70001303403008013140a70000d00c02004760bc0a70000d00c020044d0bc0a7
  | 7, 2, 14 => 0x13310030081a000407000130348600c260680a70001300c020a41a0700a70000d00c0241c010bc0a7000030081a0702f0284070003504c0d00c023640a700013310030085506800700013034e3008010f80a7000170342a00c020040a70001300c02180380700a70001303402040380f80a7000130343700c021b00a70001303403009830400a70003505c13034030086070001703403008013c42f70000d00c02005820bc0a7
  | 7, 2, 15 => 0x13034030041a6140a7000136104a008010680a700013034030081a0e0077000130343700c02004077000130342c008010282d70001303402004d50f80a70001704c0d0a8030080170001704c0d00c02004d270001704c0d00c0200447700013008011803e0700a70000d08c03008010680070000d00c66008011180a70001704c0d00c020200a70000d00c02005080bc0a700013034020041a1240a70001303402004f80f80a7
  | 7, 3, 0 => 0x1303403008106280a70001310403008010700a70001331050008010680070001303403008016240a7000130350c00c0202840700013034020041a0f8077000136200d00c020400a70000d00c260041a0bc0a70018704c0d00c020040a70000004c0d00c020540a60003539813034030080a70001704c0d00c02004bd7000131cc020041a028717000135ac03008010680070001303586008010680a70003504c030081a0700a7
  | 7, 3, 1 => 0xd08c030081a0284070340303c020041a07c0080008b05c1303403068407000130342b0081a0e00a7000130342c008010680a70001303403008012942d700013034370ac020040a7000130343700c020287b70001703403198020041a70000d03c020041a0298c70000d08c03008550680a70000d1f43700c020040a700013034790081a0e07170001300d8b0041a0700a7000130343700c021e80a700013034371e402004717
  | 7, 3, 2 => 0x1300c730081a0e00a700013034021e81a0f80a70000d00c021c81a0bc0a7000130dc031cc020040a7000131d04a008011800a70001300c02004e90700a70001303403008f11080a70001704c0d484030081a700013034430080c0680a7000172f013034030081070000d10c03008010282d70000d4300312c020040a700013128020041a63c0a70000d00c020041a6398d70001303411008010400a7000c400c020041a0bc007
  | 7, 3, 3 => 0xd08c50008010680a70000d43003008010bc0a70001303403008380289170001704c0d00c02004d170001303403009920680a7000131cc020041a0f80a7000130356800c020049170006705c13034030081a7000130dc03008380700a70003505c130343700c0270000d00c020041a2b80a70001303403008016440a7000130355b00c020040a700013034020683e0287b70001303403009900680a7000db04c0d00c020400a7
  | 7, 3, 4 => 0x1303403008f10e00a70001704c0d00c02004f870008b05c0d00c010682f700013034020043e0289170001300c87004600700a700013034021803e02840700013034020041a651937000130081a0e03e0700a70001704c0d4b403008017000130dc020043e0700a70001704c0d38c030080170001303403008011180770000d10c03008010680a7000130348f00c020040a70003505c13034020683e70001704c0d00c02040387
  | 7, 3, 5 => 0x1303403009480e00a70019b03403008010680a70001303402004f10f80a704c0d12802004460287180001303403008016680a70019904c0d660020041a70001303479008011187170000008003008010681f6000c10342a00c020040a70001704c0d00c02004d570001303597008010680a70001300c020681c6580a70000d0a803008011580a70001704c03008011801c70001704c0d008010403e70019503403008010680a7
  | 7, 3, 6 => 0x8c03008010680060001303403678020040a70000d00c66008720680a70000d00c020042f0299d70000d0a80600c020040a70000003403008420bc0a60001300c73008011180a700013034020683e6700a7000130349f00c020282d70008b04c0d00c011800a70000d00c02180380bc0a7000130344100c0202840700013128020041a028a57000c104c0d00c020200a7000130342b008011180a70001303403008460287b7
  | 7, 3, 7 => 0xd008011803e0bc0a7000e604c03008010700a70003505c13034030084670000d1042a00c020040a70001303403008e9028407000130349f00c023240a70001303402004fa0f80a700013035a0008010680a70000d00c020059f0bc0a7000131d04a0081a0e00a7000950341603c010680a7000131d037128020040a70001704c0d00c020046370000d2d403008010680a70000d00c020a41a0bc0a70001300ce80041a0700a7
  | 7, 3, 8 => 0x13035a600c020040a70000d00c02005a50bc0a70000d00c02005a40bc0a70001704c0d00c021e81a700013034860dc020300a7000130340321c010282d700013034030080168c0a700013044020041a0700a70000d00c020041a31c0a7000b603403008010680a7000000342a00c020e00a6000134280d00c020040a7001a20340f008010680a7000ab04c0d00c020040a70001300c02118380700a700013035a100c020040a7
  | 7, 3, 9 => 0x1300c020700a100637000000342a008010f80a604c0f128020041a0280080000d00c026a41a1b40a700013008011183e0700a704c0d03c4a008010400a8000130349f00c020680a700013140020041a0280070001303450008010400a70001704c0d0ac020041a70001303403008016a00a70000d218430080c0680a70001704c0d00c020687b700013035a700c020680a700035034030081a0bc0a70001303403008013b40a7
  | 7, 3, 10 => 0x1704c3700c020041c70000004c0d00c021200a60001300c02004ec0700a7000bc0343700c0206c0a700000034110081b0680a60000d0dc2a00c020e00a70001300c87068380700a70000004c0d008080f80a6000130dc0321c010700a700013034370083e0284070005f02403008010400a7000950340f008011800a70001343c0d00c020680a70000d10403008010bc0a70001704c031cc020041a70000d03c4a008011180a7
  | 7, 3, 11 => 0xd0dc2a008010f80a700013034036b4010680a70001321c010683e0700a70000d0a803009ac0040a70000d00c0f008290680a70000900c020041a0280770001704c0d00c020049170001303403008016ac0a7000e605c13034030083870000d00c02004e90bc0a70001704c0d00c021804070001300c020700a1002d70001303403008016a80a7000130343700c021300a70001308003008011800a70001704c030081a0e01c7
  | 7, 3, 12 => 0x8b04c0d00c1a0e00a7000e605c13034020043e70001300c023cc100700a700013034036c4010680a70001303437008080f80a70008b04c0d0dc030040a70000d0dc03008380bc0a700013034021301a0f80a70001704c020041a0f81c7000136c003008010680a7000c1034030080107c2d700013035af00c020040a7000130340f0080c0400a7000bc0340206c1a0f80a700013035ae008010680a70000d00ce00081a028407
  | 7, 3, 13 => 0x1303402004cc0f80a700013034a400c010680a70000d0580303c011180a70001303403008016dc0a700013035b600c020040a700013034020041a6d40a70001303403009b40680a70001300c021541a0700a7000130340300801029b370000d0242a00c020040a70001704c0d00c02004f170001303403008016080a7000130340257c100f80a7000131d04a008011180a70001302403008010680770001303403008016c80a7
  | 7, 3, 14 => 0x130802c008010680a7000130343a128020040a70000d1040303c020040a7000e604c0d00c0202840700013035b900c020400a70000d0f42a00c020040a7000130340900c020200a70001303403008be0680a7000bc0342a00c020040a7000130340300801069b870008b04c0d0041a0f80a70000d0081a0e03e0bc0a7000130343700c022300a70001303403008010290170000d0dc020043e0bc0a7000a104cc400c020041a7
  | 7, 3, 15 => 0x2a00c020041a0700a70000d00c02004420bc0a70001331003008010002d700013034790087206871700013034030080101c8870001703403008011802f7000136e84a008010680a7000bc04c0d00c020200a700003008010702f0282d70001704c0d00c02004fa7000130355e008010687170001300c02158100700a700013034110081a02840700013034b800c020040a70001300c020041c029577000130341600c011800a7
  | 7, 4, 0 => 0x13035be008010680a70001300c020201a0700a70012204c0d00c020040a7000950340f0081a0e00a7001bd0342a00c020040a700013034020041a6f00a7000950343703c020040a70001303486044020680a70001303509008010687170001704c74128020041a70001300c87004460700a700013034021183e0284070000d00c66008010400a7000130343a00c021580a700013035bb008010680a70001308003008330680a7
  | 7, 4, 1 => 0x4c0d0e8020300a60001704c0d218020301a70001303403008ec028407000136f40d00c020200a70001303403704010680a7000130dc9200c020040a7000690340f008010680a70000005c0d0a80300801600013034030081a7000a7000950348f03c020040a70000d0a803008010e00a70001300c0216c1a0704070001704c03008011181c700013140020041a0700a70001300c73008720680a70000d6fc0f008010680a7
  | 7, 4, 2 => 0xd0a803008013940a70000d044020041a0bc0a700013034020044f0f80a70008b04c0d00c011180a70000d00c02118380bc0a7000e603403008010bc0a70000d00c0206c1a6280a700013035c4008010680a70003504c0d00c0270c1a70013302403008010680a7000130348e044020040a70000005c13034030080860001704c0d0dc030084070001303403008017080a700013080030081a0e00a7000130803700c020040a7
  | 7, 4, 3 => 0xd00c020bc0a1006370000d008011183e0bc0a70000d03c020041a7180a70001303403008083940a70000d0a87900c020040a7000172f00d00c0206c1a700003008013c41c0bc0a700017034370a8030080170001704c0321c010681c70001303402004080f80a70001300c020041a7140a70001704c0d0081a0f84070000d08c03008010282d70008b05c13034030042d700013080020041a0f80a70000d10c03008560680a7
  | 7, 4, 4 => 0x4c0d00c021680a60001704c0d00dca0041a7000130a803008010700a70001300c02004d20700a70001300c02004470700a700013034a700c020040a7000130347900c020200a70000d03c02004460287170005f00c020041a2a00a700013035c900c020040a7000ca03403008010680a700000034430080c0680a60001300c020041a7200070001704c0d0dc030080870001704c0d00c021301a700013035c70ac020040a7
  | 7, 4, 5 => 0x1300c020041a7300a70000d1c02a00c020040a70000d00c020bc0a1002d700013034030091f0287b700013034020041a72c0a70000d08c03008010680a700013034030080a101577000130341623c030040a700017034030081a0e02f7000170343700c020042f70001704c0d00c02004cc7000130342c008011800a70000d00c02004ec0bc0a7000130341600c1a0e00a704c0d0a803128020040a800013034160dc030040a7
  | 7, 4, 6 => 0x13035c700c020040a70001303403008010285e7000950349f03c020680a700013034030041a0287c700013034020e03e3440a7000570342a00c020040a7000130340300801069cd70000d024030080106807700013034160041a0f80a700013034030081a01c9870001303403008010400770000d08c03008012b00a70000d0a8030081a0284070001300c02004bd0700a7000950340f008011180a700013034030041a028907
  | 7, 4, 7 => 0x3198020041a0700a70003504c0d00c020282d704c0d03c4a0081a028408000134dc0d00c020040a70001315c0d00c020200a70001704c0d00c0211840700013034500081a028407000130340300801029d07000130343700c021680a70001308003008011180a70000d00c020042f73c0a70010d034020041a7380a70000d00c0f008460e00a70000d0a8030080102800700017034020041a0f82f70001303450008550680a7
  | 7, 4, 8 => 0xd0a803008080680a70001303402354380f80a70001300dd20041a0700a700013034030080147c0a70005f024030081a02840700013035d1008010680a70001303403008010299d70001303479008010407170000d03c02004460f80a70000004c0d00c021080a60000d10c03008011800a7000bc04c03008100700a70000d00cb2008010680a70000d00c021541a0bc0a7000130340300808028007000130343700c022780a7
  | 7, 4, 9 => 0x130344100c020540a7000130342c008330680a700013034030080a2443470000d00c02158100bc0a70000d00c020042f02957700013034e300c020c40a70000d00c020041a7580a7000bc04c0d0e8030080a70005700c021581a0bc0a7000172540d03c020041a7000bc04c0d044020400a700013035d500c020040a7000130342b008010400a7001d404c0d00c010680a70001303403008100287b7001d304c0d00c020041a7
  | 7, 4, 10 => 0x1704c0d00c02005d870001303403009890e00a70003505c13034030081070001704c0d00c020040870000d75c020041a5d00a7000130349d00c020040a70001300c02004d10700a70001704c2000c020041a70001303403008016940a70001308003008011340a70001303403008016900a70000d00c023c42f0284070001704c0d00c020044f7000130340f098010680a70006704c030081a0700a70001300c73008010400a7
  | 7, 4, 11 => 0x130342a00c02028407000130340362c010680a700013034030080176c0a7000130342c0081a0e00a700013034370b0020040a7000130341627c030680a70000d00c0216c1a0bc4070001703403008011182f70000d140020041a0bc0a700013034030041a028cb70000d00c020201a0bc0a70001338c03008010700a70001303403768020041a70001300c02040380700a70001303403008017640a7000130341600c011180a7
  | 7, 4, 12 => 0x136f45900c020040a70001303403788010680a700013034020e03e0282d7000130340320c010680a70014104c0d00c010680a70001300c02004d50700a7000b90342a00c020040a7000130343700c020cc0a70001300c020041a785e0700013008010403e0700a7000bc0344300c020680a7001df7780d00c020041a70001303403008017740a70000900c020041a7700a7000130343a00c020e00a70001300c02004f80700a7
  | 7, 4, 13 => 0xd0dc03008012b80a7
  | 8, 0, 0 => 0x137940d00c020680a1020000001303402068380f80a70000004c0d0dc020043e029c0004c0d218030081a0284080009503403008010682f02a00004c0d00c020041a029e4800013034e300c020041a02a000000130343700c020e00a70001303403008010692e02a00004cc403403008010282d8000bc04c0d00c020046002a00004c0d00c026a4010680a80001300c02005e30681c02a00004c0d00c020041a6380a80000d00c020040c0682f02a00004c0d02403008011800a8
  | 8, 0, 1 => 0x1e804c0d00c020041a02a00004c0d00c02005e70680a8000130343700c026b00102a00025413034030080111c0a80000d00c020041a0bc0a10200004c03008010681c4a40a8000c104c0d00c020044602a00004c0d00c4a008010282d80012f03403008010682f02a00004c5703403008560680a80001303403008017981a02a0000001704c0d00c020046070000004c03008010700a0b5c0003403008010683e0bc0a8000130340300801069ce02a00004c0d00c66008010680a8
  | 8, 0, 2 => 0x5f0340900c020041a02a00004c0d00c020041a7a80a80005f04c0d00c020041002a0003041303403008011340a80001704c0d00c020045606a000000e604c0d00c020040a7000130340900c020683802a00004c0d1e403008011800a800013034090dc030080102a00004c0d00c020040a07c2d8000137a40d00c020041a02a00004c0d009ac0041a0f80a80003504c0d00c020041a02a0002540d00c0f008010680a8000130340300801069c802a0000348600c020041a0bc0a8
  | 8, 0, 3 => 0x1303403008010680a24600004c0d00c020041a7b00a8000130340300801069e102a0002f013034020041a0f80a800013034030085b004f802a00004c3700c020041a0700a80000004c0d00c020284018dc000001303402004460f80a70001303403008010680a01e00004c0d024020041a0f80a80001303403008010680a7ae0002f013034030081a0e00a8000bc04c0d0dc030080102a0000001303411008010680a70000004c0d00c0211838029c0005cc104c0d00c020041a8
  | 8, 0, 4 => 0x13034020041a0e03e02a00004c0d00c0260c010680a80001303403008013c41a02a00004dbd034020041a0f80a80001303403660020041a02a00000013034030080a1002d70001303479008010680a1c60000001704c0d00c020683870000005c130343700c02005c0004c0d0dc03008010e00a80001303403008011800a0020000001303403008013b00a7000136f40d00c020683802a00004dbd0343700c020040a80001315c0d00c020046002a00004c0d54003008010680a8
  | 8, 0, 5 => 0x1704dde034030080106a0002f01303403008011180a8000130347900c020683802a00004c0d0dc7900c020040a80003505c13034030081a02a0000001303403008550680a70001303403008010699402a00004c0d02403008011180a80001303403008010f8d102a00004c7403403008010282d80001303403008e50683802a00004c0d0dc03008013940a80001303403008e5068ad02a00054c1303403008010680a8000130340300801069ed02a0000001704c0d008010683e7
  | 8, 0, 6 => 0x342a00c020041a029c004cc1303403008010680a80005f04c03008010681c02a00004c0d00c020040a1c42d8000136200d00c020041a02a00004d4400c020041a0700a80000003403008010bc0a0b5c0004c0d1e4020041a0f80a80001303403009ee0041a02a0000001303403008560400a70000004c0d00c020040a55dc0005c1303403008010400a80000004c5700c021581a029c0005c1303403009ac0041a800013034030085b0040a0b600004c0d008013941a0f80a8
  | 8, 0, 7 => 0x1df04c0d00c020041a02a00000013034030085b0684070000005c130340300801119c000001303450008010680a70001315c0d00c020683802a00004c570343700c020040a80000004c0d00c020201a029c0004c0d0dc030081a0284080001704c0d024030080106a00004c0d7c803008010680a80001345c0d00c020041a02a00004c0d00c020041a029f180016205c13034030080106a00004c0d00c020041a6280a8000137c00d00c020041a02a00004c0d00c027bc010680a8
  | 8, 0, 8 => 0x133100d00c020044f02a00004c0d0dc03008080680a80001704c0d584030080106a00004c0d008010683e0280080001303403008011801c02a00004c0d16403008010680a80001315c0d008010683e02a00004c0d00c2c008010680a80000017c0900c020041a029c00034370a803008010680a8000db04c0d00c020041a02a0002541303403008010282d8000172f013034030080106a00004c0d00c0206838028008000130343700c020040a00200004c0d03c4a008010680a8
  | 8, 0, 9 => 0x130348600c020040a0b600004c0d4a003008010680a80001303403008010680a7ce00004c0d0580303c010680a80000004c0d0a80300801029c000001303403008013480a7000130340300801068af02a00003403008010682f48c0a80000d0dc03008010682f02a00005c130340300801068388000130347900c020044602a00004c0d00c020043e0282d80001704dbd034030080106a00004c0d00c02004600bc0a80000003403008013c42f029c003981704c0d00c020041a8
  | 8, 0, 10 => 0x3403198020041a029c002f013034030081b0680a800013034031cc020041a02a00004c0d00c020041a5280a800013034370a8030080102a00004c0d00c02068385380a8000e605c13034030080102a00004c0d7d003008010680a80001303403008011180a00200005c130347900c020041a80001303403008010680a64e00005c1300c020041a0700a80001315c0d00c020044602a00017c13034030081a0284080001704c0d00c02004e506a00004d6003403008010680a8
  | 8, 0, 11 => 0x1704c0d00c020041a00200004cc403403008011800a800013034030081a0e02f02a00004c0d0dc03008010bc0a8000130340300801069dc02a00005c1315c0d00c020041a8000137940d00c020041a02a00004c0d7dc030081a02840800013034030081a0e01c02a00004c0d00c020041a029f68000130343700c020041c02a000000bc04c0d00c020400a700013034f500c020041a02a00004c0d00c0f008011800a8000c104c0d00c020041002a0007d41303403008010680a8
  | 8, 0, 12 => 0x1303403128020046002a0000001300c02004600700a70000004c0d008010403e029c007e41303403008010680a80001315c0d00c020050802a00004c0d00df8008010680a8000130340f008010680a1c600004c0d0080106c1a0f80a80000004c0d38c0300801029c0004c0d008010683e0bc0a80000004c0d00c0204038029c0004c0d0dc030080106c0a80005f03403008010682f02a00004c0d008010683e0700a80000019c13034030081a029c006641303403008010680a8
  | 8, 0, 13 => 0x5f04c0d00c02004bd02a00004c0d00d09008010680a80001303403008011181c02a00004c0d00c0f0081a0e00a8000130343700c0f0080102a00000013034030080106807700013034030080178c1a02a00004c740344a008010680a8000130340257c010683e02a00004c0d1e403008720680a80009504c0d03c020041a02a00005c13034030081a0284080001300c023cc010681c02a00004c0d00d5e008010680a80000004c0d00c02004d5029c0004c0d03c020040c0680a8
  | 8, 0, 14 => 0x4c0d00c020680a1edc0004c0900c020041a028008000130340900c020041002a00004c0d128020041a0287180000004c0d00c021e81a029c00000130347900801068717000133100d00c020683802a00004cc40343700c020040a8000130340f008010683e02a0003041300c020041a0700a80001300c02004560681c02a00004c0d00c02004460bc0a80001303403008011800a07e00004c0d6e403008010680a80001303403008010680a63200004c0d23c0303c020040a8
  | 8, 0, 15 => 0x1fc04c0d00c020041a02a00009c1303403008010680a8000130358400c020041a02a0007ec1303403008010680a80000004c031cc020041a029c0005c1303403008010681c8000133100d008010683e02a0005b01303403008010680a8000bc04c0d00c020041002a00005c0d00c020041a0bc0a80001303403008010693a02a00004c0d00c020041a4a40a800013034020041a0f9ce02a00004dfa03403008010680a8000130340321c010681c02a000000130342b008010680a7
  | 8, 1, 0 => 0xd00c020041a0bc0a63600004c0d128020041a0f80a80001303403008017f41a02a00000013008010683e0700a7000130340303c020044602a00004ccf03403008010680a80000005c130340300801041c000001303403008010289170001704c0d00c020041b06a0000001303403008600284070001303403128020683802a00004c0d0dc03128020040a80000004c030081a0e01c029c00000130dc03008010700a70001704c0d00c020041a0be0000003505c13034030081a7
  | 8, 1, 1 => 0xc104c0d00c020680a10200004c03009ac0041a0700a800013034030085b0046002a00004c0d23c03008010680a8000133100d00c020044602a00004c0d0dc03008010289180001300c020041a0714302a00004c0d00c02068380281f8000130343700c020040a07e00004dfe03403008010680a8000130340300801068ce02a0000001303403008013c40a7000131d00d00c020046002a00004c0d27c0303c020680a80001303403008010281f0da00004c0d00c020041a63c0a8
  | 8, 1, 2 => 0xd0a803008010298000001300c02004460700a7000130342000c020041a02a00004c0900c020041a0700a800013034030081a0e1ed02a000000131d04a008010680a7000130348600c021581a02a00004c0d00c02004600287180001704c0d00c0f0080106a0000000d00c02004600bc0a7001a204c0d00c020041a02a00004c0d008010683e0281f8000130347900c020041002a00004c0d00c020041a6040a80005f04c0d00c020041a01e00004c0d00c020041a48c0a8
  | 8, 1, 3 => 0x1303403008010680a2960002f01303411008010680a80000000013034030080802980004c0d5a003008010680a80001315c0d00c020041002a00004c0d00c020041a0287b80000004c0d0dc030080a101c0004c0d00c28008010680a80000004c0d218020301a029c0017c1303403008010282d80009504c0d00c020046002a00017c130342b008010680a80001704cc4034030080106a0002f01300c020041a0700a80001303403008017fc1a02a00004c0d00c4a008011180a8
  | 8, 1, 4 => 0x1303403008011803e02a00004c74034030081a0e00a80001303403008011180a07e00004c740343700c020040a8000136f403008010681c02a0005c81303403008010680a800000034370a80300801029c000001300c870041a0700a70000004c0d0081a0f80a101c0004c0d00c02006000680a80001704c0d00c02005c306a00004c0d00c020041a2a00a8000c103403008010682f02a00004c0d00801069940f80a80000d00c02004560682f02a00004c0d00c0200410028008
  | 8, 1, 5 => 0xd75c03008010682f02a00004c0d00c0216c1a0e00a8000130343700c0216c0102a00004c74034020041a0f80a8000003981704c0d00c02005c00000130343700c020200a70000004c0d00c021301a029c0004c0d10c03008010680a80001704c0d00c4a0080106a00004c0d00c020041a3b40a8000130354400c020041a02a0000001704c03008010681c70001300c020041a0e01c02a00004d170343700c020040a80003505c13034030080106a000000bc034030081b0680a7
  | 8, 1, 6 => 0x130343700c020040c02a00004c7900c020041a0700a80001704c0d00c020041a07e00004c0d0085b0041a0f80a800013034030ec020041a02a00004c0d00c02068380287180001303437164030080102a00004c0d0dc03008010287180001300c020041a070f202a00004c03008013941a0700a80000022c13034030041a029c000000d00c02068380bc0a7000138040d00c020041a02a00004c0d21803008011800a804c0d00c0f008010680a0024000000d0dc03008010bc0a7
  | 8, 1, 7 => 0x13035280dc030080102a00005c1303403660020041a80001704c0d00c020040a0b60001a41303403008010680a800013034020040c0683e02a00080c1303403008010680a8000bc04c0d00c020680a10200004c0d6fc03008010680a8000138080d00c020041a02a00025413034030081a0e00a80009504c0d0dc030080102a00000013034030084602840700013034020041a0f80a1c600004c0d024030081a02840800013035f700c020041a02a0000000d008010683e0bc0a7
  | 8, 1, 8 => 0x130343700c020040a1020000001308003008010680a7000136f40d00c020680a1020004bc13034030081a0e00a80012f04c0d0dc030080102a00004c0d00c02068380f80a80001300c020041a0700a00200004c0d0dc03008010f80a80001303403008010401c02a00004c0d81003008010680a80001315c03008010681c02a0002f0130348600c020680a8000002540d03c020041a029c0003403009ac0041a0bc0a8000131d00d00c020044602a00025413034020041a0f80a8
  | 8, 1, 9 => 0x13034020041a0f80a10200004c0d2183700c020040a8000bc03403008010682f02a00004c0d008010683e0299380001303403008011180a1c60004bc13034020041a0f80a8000136e80d00c020041a02a0000000d00c02004460bc0a7000c40342300c020041a02a00004c0d00c020041a7180a80000d02403008010682f02a00004c0d00c02004100bc0a800013034030080106a0502a00004c0d00c0216c011180a80000004c0d00c0200408029c000001704c0d00c02068407
  | 8, 1, 10 => 0x1bd03403008010682f02a00005c13034030085b0041a8001df05c13034030080106a00004c0d1e4030081a0284080020804c0d00c020041a02a0002541303403008011180a80001303486008010683e02a0004341303403008010680a8000130343700c020040802a00004c0d00c02006070680a80001303403008e50680a10200017c13034030084c0680a80000d2184300c020041a02a00005c131d00d00c020041a8000130340300a060041a02a00004c0d218030081a0e00a8
  | 8, 1, 11 => 0xd00c02004e50682f02a0000000d00c0f008011180a70001303403008011183e02a00005c1303403008010301a8000c104c0d00c020041a07e00000013034020043e3440a7000130340303c020041002a00004c03008010681c029e080001704c0d00c020041a1c600004c0d00c11008010680a80000005c0d00c020041a0bdc0004c0d82403008010680a80000d00c020041a0e02f02a00004c0d00c020041a0298d8000c103403008010680a07e000000130341600c010680a7
  | 8, 1, 12 => 0x174bc13034030080106a00005c1303403008010683e80001300c020041a0702f02a00004c0d00c020060b0680a80001303403008010690202a00004c0d00c023cc010680a8000130348600c020044602a0003041303403008010282d80001331003008010680a00200004cc403403008010400a80000d1e403008010682f02a00004c0d82803008010680a800013034030081a0280010200005c9504c0d00c020041a80000004c0d00c0235438029c0004c57034030081a028408
  | 8, 1, 13 => 0x4c0d0e80300801029c0005c130348600c020041a8000130348600c020047602a0000001303403008380282d70001303403008010690e02a00003403008010682f0280080000004c0d0b0020041a029c0004e0d03403008010680a80005703403008010682f02a00004c03128020041a0280080001303403008010680a83200004c0d00c4a008010400a80000004c03008010401c029c004a81300c020041a0700a80001704c0d00c020041a10200004c030080106c1a0700a8
  | 8, 1, 14 => 0x4c0d00c0f128020041a02a4004900d00c020041a0bc0a80001300c0f008010681c02a00004c0d00c50008010680a80000d1e403198020041a02a00004e0e03403008010680a80000004c0d00c02068ad029c0000013034030080c0400a700013035d700c020041a02a0000340900c020041a0281f80019905c13034030080106a00004c0d00c02004100281f8000130342300c020041a02a00000013034020043e0282d70000004c0d00c020cc1a029c0022c1704c0d00c010680a8
  | 8, 1, 15 => 0xbc04c0d00c020040a0b6000000130340300810028407000137780d00c020041a02a00004c0d008010683e3380a8000130340300801068f602a00004c0d00c020041a50c0a8000130340900c020040a0b600004c0d0dc030081a0e00a800013034030081a0bc0a10200017c1303403008011800a80001333c0d008010683e02a00004cc400c020041a0700a800013034030081a0700a10200004c0d00c020041a83c0a8000000344300c020041a029c00000130348f00c020040a7
  | 8, 2, 0 => 0x9504c0d00c020a41a02a0000001704c0d00c020042d700013035680dc030080102a00004c0d00c02068380287b80021204c0d00c020041a02a0000001303403008013b40a70000d00c020041a0bd7402a00004e1103403008010680a8000136f40d00c021e81a02a00004cc40340300801068008000131d00d00c020041002a0005881303403008010680a80000d00c020041a0702f02a00004c03128020041a0700a80001303437008010683e02a00004e1003403008010680a8
  | 8, 2, 1 => 0x130343700c02004ed02a00004c0d00c02006130680a8000e604c0d00c020041a02a00004cc403403008550680a8000130356100c020041a02a00004c0d00c02004100287180017204c0d0dc030080102a01303403128020041a0281f90000003403008010402f029c0004c03008010681c0281f8000134ec0d00c020041a02a00004c0300801069e10700a8000130340303c020680a10200004c0d00c0216c010400a80000d00c020041b0682f02a000000130349f00c020680a7
  | 8, 2, 2 => 0xd00c0f008010682f02a00004c0d00c020041a07c008000135ac0d00c020041a02a00004c7900c73008010680a80005f04c0d008010683e02a0002f01303403008013e80a80000d00c026a4010682f02a00004c0d00c020041a0780a80009504c0d00c020041002a00003403008010698e0bc0a8000130347900c020040a0b600005c1303403008011800a8000133100d00c020680a10200017c13034030081a0e00a80000004c0d00c870041a029c0017c130343700c020040a8
  | 8, 2, 3 => 0x131d003008010681c02a0003100d00c020041a0bc0a8000130340300801028000b6000000c103403008010681f70001315c0d00c020040a0b600003403008010682f1b40a80001303403008010403e02a0003041308003008010680a80001303403128020680a10200004cc403450008010680a80001704c0d0dc030080106a0000001303403009070040a70000004c030081a0700a101c000340303c020041b0680a80001303403008013b01a02a0002841303403008010680a8
  | 8, 2, 4 => 0x1300c020041a0700a1c600004c0d00c020041a02a1580001704c0d0dc030080102a0000001331003008010680070000d00c4a008010682f02a00004c0d27c03008010680a80000000c020041a0702f029c0004c0d00c020041a8500a80001300c0216c010681c02a0135800d00c0f008010680a90005f04c0d00c020044602a00004c0d00c020680a07c40800013034020041a0f96502a0000001303403098010680a70013804c0d00c020041a02a00004c0d21803008010400a8
  | 8, 2, 5 => 0x130361600c020041a02a00043413034020041a0f80a80001303402006070683e02a0003041303403008011800a80000004c0d4300300801029c0004d2403403008010680a80000d00c020041a0bc0a07e00005c5f04c0d00c020041a80009504c03008010681c02a00004c0d00c020041a0293d80001704c0d008010683e02a00004c03008010301a0700a800013034030ac020041a02a0000001303403008720680a7000130347900c020041a1c600005c13034030081a0e00a8
  | 8, 2, 6 => 0x1321803008010681c02a00004c0d00c0216c1a0284080000004c0d00c0218038029c0005c1303403008011180a80001303403008010694e02a00004c0d00c020042f0282d80001303403008010680a78200004c03008010681c0284080001303403008010700a0b600004c74034030081a0284080000d00c02004f10682f02a0004bc1300c020041a0700a80001300c020041a0f81c02a0000000d08c03008010680a70000022c1704c0d00c01069c0004c0d00c02004ec028718
  | 8, 2, 7 => 0xd413034030081a029c001d00d00c020041a0bc0a80001303403008010697402a00004c7400c4a008010680a80001385c0d00c020041a02a00004c0d00c02068384080a8000c104c0d00c020cc1a02a0000001303402004600f80a70000d00c0f008010680a07e00004c0d00c020680a1c4408000db04c0d00c020680a1020000001303403008290680a700000034030081a0bc0a101c00304130342c008010680a8000130347900c02004cc02a00004c0d0a803008010680a8
  | 8, 2, 8 => 0x1303403008018681a02a00004c0d008011581a0f80a8000130340303c020040a0b60008641303403008010680a80001303403008013c42f02a000034030085b0041a0bc0a80000004c0d1040300801029c004a81303403008010680a800013034e300c4a0080102a00030413034030081a0e00a8000130348600c020301a02a000304130343700c020040a8000130343700c020045602a00004c0d00e18008010680a80009504c0d00c020680a10200017c1302403008010680a8
  | 8, 2, 9 => 0x12f04c0d00c020680a1020000001303403008013a40a700013034030095f0041a02a00004c0d00c020683e0284080000d00c020041a0bc0a1c600030413034020041a0f80a8
  | 9, 0, 0 => 0x4c0d21803008010680a804c0d00c020041a0284084bc1303403008010680a804c0d00c020041a0f80a82541303403008010680a804c0d00c020040c0680a804c0d00c020041a0287180000d00c020041a0bc0a704c0d00c0216c010680a804c7403403008010680a800013034030081a02840704c0d00c020041a0281f804c0d00c4a008010680a80001300c020041a0700a704cc403403008010680a804c0d00c0f008010680a8
  | 9, 0, 1 => 0x4c0d00c020041a0e00a804dbd03403008010680a82f01303403008010680a80001303403008011180a704c0d02403008010680a804c0d00c026b0010680a800013034020041a0f80a700013034030081a0e00a7000130343700c020040a73041303403008010680a804c0d00c02004560680a80001303403008011800a705c1303403008010680a817c1303403008010680a804c0d0dc03008010680a80001303403008010282d7
  | 9, 0, 2 => 0x1303403008010400a704c0d00c020041b0680a804c0d00c020041a0bc0a804c0d00c020041a0700a804c0d00c020041a02800804c5703403008010680a804c0d1e403008010680a804c0d00c02004e50680a80001704c0d00c020041a7
  | 10, 0, 0 => 0x1303403008010680a7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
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
  | 0, 0 => 0xffffffffc0000000000000000038000000000006668000000003fc70dfff000000000000000000e0e180000000199a000000000000007e03fff00001fffe7ffe001fe00007f81f7f83fc02ff03f8383007cf0f39f0e78787e1e67f8003ffe00000000000000000
  | 0, 1 => 0x1fffe0000000000000787806063030300003fc001fff00000fff80001ffff800000001e1e00000f0f03c3c0fffffffffffffcfce00007fffffffffffffffff8000000000003fc00000000000fff8000000000000000e1e1e63818f0f0fc3c8
  | 0, 2 => 0x3fffffffffffe01fe00007f81f7f83fffeff03c00000000f0f00c0c78787e1e000000000000001818ffffc0000fffff800000003fffffff8000000000000000007f800000fff3c00000000f0f000007fff9e1e00000000e181863818c0c0f0308
  | 0, 3 => 0xfffff800000000000000000001ffffffffffffffffc0003ffffc03fc0000ff03effc7fffffe07807ffc001ffffe000ffffc0000e0e0c000000003c39e1e18000038386e396665ae66b3333cccabfc001fff00000ccd0000000000e0e1800000000000000000000
  | 0, 4 => 0x7fffffffffffffffffffe01fe00007ff9f7f83ffc2fff3c0000000000000c0c60607e1e0000000001e1e01818fffffc3c0fffff800000003ffe000000000000000000000000000000f0f0000000000f0f0000078781e1e07f8003ffe00001fff000000000
  | 0, 5 => 0x7fffffffc00000007fffe0000003e7879c80000000f0f307070dc72cccb5000000000000000003f01fff80000ffff00000000007e0000000001fffe7ffe03838600000000666bffff0000383830000f0f00f0e78787e1e000000380199900000ffff33320
  | 0, 6 => 0x1c1c37fcbfffd7335ffffffff4383860000000000000000000038383007cf0f39ffffffffffff8000000e1e1e62000000000000e0e0c01f3c3ce7c39e1e1800003e3e7001f8783078fc3c0f0f0c00000070c0c31c0c60607e1e470706000000001e1cf0f0fc3c0
  | 0, 7 => 0x1c3030c7031e1e1f8791fffff03f8001ffffc00030003ff3f3c07cf0f39fcf7ffffe1e600000000000001818f0f0c0000000007e033320000199987ffe000000ff87fff8e063fffffffe000001ffffffff0007ffffffff8f8f9ff061e18c1e30f0f03c33
  | 0, 8 => 0x1c1c37003332033359999e66403838600000000666b3333000000000007f0003f0007fff80007ff8e1bffffffea000000000000e0e0c000000003c39ffff800000000003e7879ce0630303f0f307070df80fffc0ccd7fffffff87070600f9e1e72000000000000
  | 0, 9 => 0x1c1c371cb332d7334000066655c7c79ffffffff99940000ffffc7070dc72cccb5ccd6666600007070600f800001e1cf0f0fc3cc1c1c3000000000001fffe0000000000fc00000000000000fffc3ffffffff0f0fffff800061e1f8000000e1e1e63818c0c0f0308
  | 0, 10 => 0xffe0c7fffc3ce7fffe1e1fffffc000003e0000078700000f0f338383007cf0f39f0e00001e1e60e0e180000000199accccc0000e0e0c0003c3c03c39e1e1800000000003e7879ce0630303c0c2000000070f0f31c0c60607e1e4000003f01fff8000000003fff0
  | 0, 11 => 0xffffffffc00003fffffffffffe38386fc07ffe0000000000000000000070f0f31ccd7fffffffd0000000f981863818c0c0fc3ccffffffffffffffc39e1e1f8799ffffffc7878671f9c3c3c0f0dc70001ff200000ccd00001fffd7f8003ffe00000000ffffc0000
  | 0, 12 => 0x1f1f3fe0c3c31bfffffffffffffffff000000000003fffc00003fc001fff00000000000000000000000001e1e00000ffff000000000001c3030c4000000000001fffff03f8001f8003fffcfffc383830000f0f0000000000000071f1e471a6669466533330ccd5
  | 0, 13 => 0x1c3c3cc7c39e1e1f879800000ffffffffe0630303ffffc0000007cf0f3900000001e1e67070600f9e1e73818f0f0fc3c80000001c3c3cc7fffffffffffe0000003860618e063ffffc0c23ffffe000f0f00ffffffffe1e0000003fffffffffffffffc0000
  | 0, 14 => 0x1c3c3cc4001e1e07878000000e3866658e0633333ccca38000007c00000f0e78787e1e67f8003ffffff81fffffff3ffffff0007ffc0000000000007ffe1c1c1803e7879c8003c3c0f0f0000001f80fffc00000000000007fffffffffffff99affffc0000
  | 0, 15 => 0x303181818000001ffffff800000003ffffffffff3f3c00000000fcf7fffe0000007f80001ffe7c0000000000001f1f3fe0c3c318000000000001c000003e60618f8730303f0f33fffffffffffff0007fff9fff80e0e1800000001fffffffc0000
  | 1, 0 => 0xfff8003ffffffc1ffffff81fc1c18ffe7fffcf873ffffffff07070df80fffc00007fff9fff87ffffff1e1e19c00000000000000000000000003fc000007ff9e38386fc000000666b3333fffc000000000c0c00c0c606078180700f9c0f81e18de1c0f0f3c3cc
  | 1, 1 => 0x1c1c371cb332d7335ffffe665438386e397e7dae66bfffffcfa87c7cffff0f0ff0f1878781e1f8e0e1bf041e1881820f0f03c3200ff00003fc0fbfffffffffffe01fe00007ff9f7f83fffefff3ffc000000ffffffff8000000000e0e1b8e400000000000000000
  | 1, 2 => 0x1c3c3cc7031fffff879038386fc07ffe0666b333300003ffffff80fffc0fffffffffff80000000e1e1e63818c0c0fc3c80000001c3c3cc7031e1e1e0611fe000fff8000066680000fffe87070dff2ffff5000000000000007ffc001ffffe000000000000
  | 1, 3 => 0xe0e0c01f3c3ce7c39fffff8799c000003e78798f873c3c3f0f307070c070f0f31ccd7ffffe1e47ffffc01e0001c7e700000000700000000000000001fffe00001c1c18000787800003c3c0f0f000000007cf0f39c0c78787e1e67070600f800000000000000000
  | 1, 4 => 0x1c1c37fcbfffd733400007fff4000000007ffffffffffffffffffc001ffffffc000000000000000000000000001fe000003fc0f000007e03fff03ffe00018001ffe01ffff80060807c003d000c003ffe000ffffffffffffffffff070600f9e1e721e30f0f03c33
  | 1, 5 => 0x7e03fff0000199986664000000ff97fffa80000000fffeb8383007cf0f39c0c6060781840e0e180000000199a0000000000000001c3030c7fffffffffffe01fe00007f81f7fe3ffc3ff03c03ffe000fffff0007ffffffff807ffffffffffe000fffffffff
  | 1, 6 => 0xe3e3cfffffffffffe0001ffffffe386000000007fffffff00003ffffe00000000ccd7fffe00007f80000fffff81fffffff0000fffffffe0c3c318fce7e7e07867fffff00000000000000000000383830070f0f31f0e78787e1e4707063f061e18de1cf0f0c3c33
  | 1, 7 => 0xffffe00000fc0000001fffe1c7c7903ef879df9f7c3c3f0f347070dc7200000ccd6666799957ffffc0f9e1e73ffffffffc3ccfffff80000000000000007ffffc1c18000787807873fffff0f03fc70dfff00000ffffffffffff8e0e180000000199accccc0000
  | 1, 8 => 0x1f1f3ffffffffc3c600007fffe00000000000000003fffcf0f038f8f207f0003f332800000007fffffffffffffffff00003ffffe0e0c01f3c3ce7031e1e1800000000003e7879c8000000000003ffffffffffffffffffffe00007ffffff01fff81fff0000ffff0
  | 1, 9 => 0xffffffffc000ffffe0001ffffffe00003f800007ffc00000003c03fc0000ff03eff07fffdffff8e0e1b8e59996a000cccc3332000ff00003fc0f8000000000001fffff006800057fffffff0001400000070c0c31c0c666678184007ffc001ffffffff00003ffff
  | 1, 10 => 0x1f1f3fe0c000003c61e1e07867fffff001800037fffffff0000c7c7cfff3cfcf7cfde7e7f9f9df070600f9ffff3e1cfffffc3ccfffff800000003fffffff80001c1c18006181841810c0c0303107070c07200035ccd0000600050f8f9ff061e18c1820c0c03022
  | 1, 11 => 0x7e000000000000007ffe1c1c1803e7879cf873c3c3ffffc7070dff2ffff5c0c78787e1e4000e180e19996b818ccccf0308fffff81f3c3ce7fffffff80001c1c1803e7879cfffffffff0f3000000070c0c31ccd6666799950e0e1bfe5fffeb99accccffffa
  | 1, 12 => 0xfffffffffffffc00000000000038386e396665affffffffffffffffffffffffffccd666679995007f80001ffffdfe0ffffbfc0f1c1c37fcb332d73359999ffff401ff90007f9bf7f83fcceff03c00001ffcffff900000001fffe70706000000000000ffff00000
  | 1, 13 => 0x1c1c371cbfffd7335ffffe665400000000000007ffc0000fffff8f8f200d0000a3328000000028e0e1bfe5fffeb99accccf332a1f1f38000000033f79f9f80001c7c7903e7879cf9f7cfcff0f338f8f200000000332999980000007ffc001ffffffe0ff00bfc0f
  | 1, 14 => 0xe0e0c01f0000e7c380001f8799fffff03ffffffffffffff0003fffffffffffffffff8000000007ff06000000001fffffffc0000e0fff81f3fffffc39fffff879801c180007879c8003c3c3000007070dffffffffccd66667fffffffffc0fe0007ffffffffc000f
  | 1, 15 => 0xff0007fffc3cc7fffe1e1ffffe38386e396665a8003fffc0000000001f80fffc000078781fff8007f80001fe07dfffff00bfffffffff800000003ffffffe000003838603860618e66b3333c0c207c70dff3cccb5cfde66679f9d8e0e1b8e59996b818c0c0f0308
  | 2, 0 => 0x1c1c371cbf3ed7335f9f9fe7d5c7c181c6981841994c0c0333547070dffffffffffffffffffff8e0e1bfe5fffebffffffffffff1c1c371cb332d7fffffffe665400000fc00786000003c3c0f0c07c7cfff3cfcf70000000000000e0e1bffffffff99afffffffff
  | 2, 1 => 0xe0e0c01f3c3ce7fffe1e1ffffe00000000000007ffc00030003fffffe07f0003ffffffffe00078e0e1bfe5fffea000ffff3fff0fffff81fffffffffe00018001e38386000000007fffffff00003fffffffffffff00000001fff80e00038e58186399ac0c0f332a
  | 2, 2 => 0xff1c37ffffffd7ffffffffffffc7c79006800051994cccc33357fffffffffffffc0c78787e1e400000000000001818ccccc00001c1c371cb332d4001999980001c7c791c6999a50000cccc333438f8f2380333403329999866687f8003ffe00001fff00003ffff
  | 2, 3 => 0x1f1f3ffcf3f3df3359999e6655c1c1803e7879cf873c3c3f0f3000001ffffffff00000001ffff800003f01ffffe000ffff3fff01c1c37fcbfffd7335ffffe66540000003860618f873c3c3f0f3000001ff0ffff10007fff9fff87070600f9e1e73e1cfffffc3cc
  | 2, 4 => 0xe0e0c01ffc3cffc39e1e1f879ffe000fff800007ffc0000cccab8f8f2000000000000000000007f8003fffffffffff00003ffff000007ffc0000000000007fffe38386000000007ffffffffffff8383007cf0f39f0e7fffffffe0e0e1b8e59996bfffccccf332f
  | 2, 5 => 0xffffff1cb332d7fffffffe6654003e70000786300003c3c000007070dc72cccb5ccd7fffffffd000003fe1fffe3818c0c0f03081c1c3000000000001999800001fffff0007ffffffffffff0000003ffe000000000007fffe00007e7e7bffdffffbf9effffffffe
  | 2, 6 => 0x1c1c371cb332d7fff9999ffffe3838600000000666b3333000007070dff3cfcf7ccd666679f9dff8003ffe00001fff00003c3ccffffffffc00003fffffff8000038386e396665afe7bf3f3fcfb87070dc7200035ccd00007999571f1e401a66694665333300005
  | 2, 7 => 0xe3e3c8e34ccd28c08606018189fffff000000007873ffff00003ffffe07cf0f390000000000000e0e1b8e59996b99accccf332aff000000000003ffffffe000000000000000000078c3c3c0f0cf8f8f3f8dfffca0007fff9fff87ffffc0f800001ffffffffc3cc
  | 2, 8 => 0x1c1c371cb332d7334000180015fe000fff800007ffc0000fffc38383007cf0f39ffff8787e1e7807ffff01ffffe000ffffffff0000000003fff00001fffe0000038386ff900000666bfffffffe803fc0000ff03efffffffffe078e0e180019996b99accccc0000
  | 2, 9 => 0xfff8003ffffc001fffe000003e000fc180000078c00000f0cc7070dc72cccb5ccd7ffff99950e0e1b8fdf9f7b99accccff3ee000007e03fff0000199987ffe0000000000000000000000fffff8383007cf0f3900000001e1e60f8f9f8e59996b9fbcfcff332a
  | 2, 10 => 0xe3e3c8e34ccd280000000000003e3e7fc187863078c00000f0cf8383007cf0f390007fff800007ffffc00000001fffccccc0000ffffffe0000003ffffffffffe1c7c791c6800001994cccc33357ffffe07f0003ffff80007fffff07063f01fff81e1cffffffff0
  | 2, 11 => 0xfffff81ffc3cfffffe1e1f879ffffffffffffff8003fffc000007070dc72cccb50000000000000f8f9ff061e18c0000f0f03c301c1c37fcbfffd73359999ffff43e386fc186042078c30300f0cc7c7cff830f0c60f1800001e19807f80001fe07dfe0ff00bfc0f
  | 2, 12 => 0xffe0c7ffffffe4000000000001fffff03878798fffffffff0f238383007c00039f0e0000600067ffffc0f800073fff0000c000c1c1c301c8000d7335999980015fe000fff800007fffffffffffc0000000000000fff80001ffffff8003ffe00001fffffff3ffff
  | 2, 13 => 0xff00003fc0fbffffe01ff81e38386ff96665ae66b3333ccca803ffe000ff03fff07f807fe07fffffc0fe0007fffffffffffffffffffffc00003ffe00007ffffffffffffe665a800000000000000001f80fffc00000000000007fffffffffffff99affffffffa
  | 2, 14 => 0x1c1c37fcbfffd7335f9f9fe7d401fe00007ffffff83fc02ff03ffc001fff00000fff80001ffff800003f01fff8000000003fff000ff00003fc0fbfc7fe1f7f87ffffffff97fffafffffffffffebfc001fff00000fff80007ffff800003801f9f00000ffff3f3e0
  | 2, 15 => 0x7fffffffc00000007ffe1c1c1803e7879c800000000000383831f8cfffc83027fff9fffa0f8f9ff001e1801e30f0f03c30e3e3c803400028000000000001c7c79006800057ffc00030003c7070c072c0c35ccd606078185007f80001fe07dfe5ff33bfcdf
  | 3, 0 => 0xe3e3c80340002bfffffffffffe00000fc0000000003fffc00003fc03ffff00fc100f8000201f87f8003ffffff80000ffff3fff0fffff81f3c3ce7c39e1e1f879838386fffe665ae66b3333ffffc7c7ce003000060f1800000001800003f01fff80000ffff3c3c0
  | 3, 1 => 0xfff8000000fc000000180001fffffffffffff80000000ffffc00001ffffffff0000000000007ffffff01fff8000000000000000fff8003fc0fbfc1ffffff81e00000fc187863000000000f0cc7070dff2cfcf5ccd67e7f9f9d7ff0600f9e1e73ffff0f0fc3cc
  | 3, 2 => 0x7e03fff00001fffffffe1c1c1803e7879c8003c3c300003ffffe00000000fffffffe0007fffffffffffffffff0000c000ffffff81fc000fc000000000001c1c1803e7879cf9f7cfcff3f778383038c3334830219998666a7071e40f9e7ef7e1cf3f3fc3cc
  | 3, 3 => 0x71cb332d70318181e665438386ff96665a80000000fffc07070dffffffff0000000000007070600f9e1e73e1c0000c000cfffff800000003fffe1e180001c7c7900000000199400000000000001f80fffc0ffffffffffff80000000000000000ffff3fff0
  | 3, 4 => 0xe0e0c01f3c3ce7c39e1e1f879838386ff97fffae66bffff000007070dffffffff00000001ffff8e0e1bffffffff99accccf332a1c1c371cb332d73f79f9fe7e77ffffffc07ffe07fffffff000007070dff2fcfb5ccd7e7e7fffd000003f01fff80000ffff3ffff
  | 3, 5 => 0xe3e3cfe03fff00ccbfffe7ffe000000fc0666400003fffcfffc003fc0000ff03eff07f805fffffe7e7b8fdf9f7bf9efcfcff3eee3e3c8e34ccd28cca666600001c7c791c6999a5199400003335783831fffffffff0e78787ffff8e0e1b8e5fffff99accccf332a
  | 3, 6 => 0xe3e3c8030c0c20cca66661818838386e396665ae66b3333cccabffffe07f0003ffff800000007f070600f9fffffe1cf0f0fc3cc000007fc3fffc40000000000003e3e7e39e665be7ef3333cccac03fc0000ff03eff07f805fe07ff8003ffe00001e1c00003fffc
  | 3, 7 => 0xffffffe03fff00001fffe7ffe000000fc07ffe00003fffcfffc3fc70dfffcccb5fffe6667fffffffffc0fe00001fff0000c000f000007e03fff00001fffe66641fe000ffffffe07ffc0000ffffffc00007c00000fff80001e1e67fffffffffff80000000000000
  | 3, 8 => 0x1c1c37fcb332d7335ffffffff40000003f8001f800000000003c03ffe000ffffffffffffe0007800003f01e1e00000ffff3fff000000000000003c39e1e1f879838386e396665ae66b3333ffffc03fc0000ff03eff07fffffe078f8f9ff061e18c1e30f0f00000
  | 3, 9 => 0x1c1c371cb332d4000000066655fffff000000007ffc000300003fffffffff0f39000000000000007ffc001ffffe000ffffc0000fffff81fc000ffffe00018000001fe00007f81f7ff3ffc3fff3c70001ff2f0f31ccd78787fffd00000000000000000ffffc0000
  | 3, 10 => 0x7fffffffc001fffe7fffe00000fffffffffffc0003ffffc00001ff0c0c31c0c60607fffc007ffc001fffffffffffffffff00000000000003fffffffffffe01ff80007ff9fff83ffc3ff03c00001f83fffc60007fff9fff98e0e1bfe59996a000000000000
  | 3, 11 => 0xfffff800000003fffffffffffe00000000000007fffffff00000707cfc72cfcf7ccd67e7f9995000000001ffffe000000000000e3e3c8e34ccd28cca0000199abfffffffffffff80000000000007070dc7fcccbfccd6666799978e0e180000000199accccf332a
  | 3, 12 => 0xffffffffffffffc39e1e180001fe000fff8000078700000f0f33ff831ffff0f39fff80001ffffffffff8e59996a0000000000001cffff1cbfffff335ffffe665401fe70007f87f7f83fc3eff03ffffffffffffff0007fffe0000007ffc001ffffe000000000000
  | 3, 13 => 0xfffffffffffffff3df9f9fe7ddffc18ffff879cf873c3c3f0f307c7ce000000000f187878000000000071a6669400000000ccd5e0e0c7ff3fffe400000000000000000000000001994cccc33357ff831fffffff9ffffffffffffffffff8fdf9f7bfffffffff3ee
  | 3, 14 => 0xe0e0c7ff3fffe4001fffe7ffe1fe386fffe665a8000000000003fffffffcffff9fffffffffffe7f8003f0000001fff00003fff0ffe0c7fffc3ce4000000000001c1c18ffe7879cf873c3c3ffff000001f80000000000000000007ffffffffffffffffccccfffff
  | 3, 15 => 0xffffffffffffffc38000078799fe386000000007fff33330000000001f80fffc000078781e1e07ffffffffe1e73fffffffffffffffffffff332d7fffffffffffffe386e396665affff3333cccabffffffffffffffffffffffff800000000000000000000000000
  | 4, 0 => 0xffffff1ff332fffff9999e665fc1c18ffe7fffcf873c3c3f0f30038f20003334a0001999800007f80038e400001fff00003332afffffffffffffffffffffe6655fffffffffffffffffc3c3fffffff83000000000ffff878600007ffffc00000001e1cf0f0c0000
  | 4, 1 => 0xff0007ffc00003334000066655fe000fc07ffe07ffffffcfffc3ff831fff00000ffff8787ffffff800000000000000000000000fffffffffffffc001e1e078781c0000ffe7ffe07873fffcffff3ffffffffffffff0e7fffffffe7fffffffffff81ffffffffffff
  | 4, 2 => 0xffffffffffffffffffffe7ffffc0000ffe0000078700000ffff000000000000000000000000007ffffc0000000199accccc0000ffffff1cb332d73359999e6655fffffffffffffffffffffffffffff3dffffcfbdffffe7e7ffffff8003fffe1e01ffff0f03ffff
  | 4, 3 => 0x1fe386fffe665ae66b3333cccabfffffffffffffffffffffe1e6000003f01e1e00000f0f03fff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffeaa15555d551f7c200920000006efd5554555c3fffffffffffffaa8555575547df3efe481555c3bbfffffd55709249afea3fff0155ffffe7ffe093fe048bff81f7f83fc02ff03f939344fcf0f39f0e78787e1e67fc903ffeaaa3d55000002aa8f
  | 0, 1 => 0x9249ac802aab0155ffffe2aae148c9a27478790e0638383e0e03fe481fff5551efffaaaa9ffffc02040951e1e00a0cf0f03c3c04992036fd55478a8000005551ffffffffffffffd542aaabaaa3ffe48124000000fffaaaa8aab85232689f1e1e63a1cf0f0fc3c8
  | 0, 2 => 0x155eaaaa2aae1b7ff5d8bffd7f7fbffffeff5fe919344e8f0f21d0e78787e1e05b36fe481555c3abfffffd5570fffffc902aab87fffffffaaae1b7240fdfaaa8f7fbd5554ffffe4926b6a8fafc0557ffff9ebf81212288e181863818c0c0f0308
  | 0, 3 => 0xfffffc902aab86aa1555580000db6ca6ffaaa9fd5400003aaa3ffffffb57ffafffffffffffebf8036fc001555c2000aaaac0000e4e4d010282887c39e1e1a82807878ee396665ae66b3333cccabfe481fff5551efffaaaa9ffffdf3efe481555c3110aaaac0000
  | 0, 4 => 0x36fd5547955eaaaa7ffff93ff06dffff9f7fb3ffc2fff3e909144e8d0d21d0e68687e1e05b36fedd1f5fc3abffffffd7f0fffffc902aab87fffffffaaae1000002542828028314140f0f02919344e8f0f21d0e78787e1e07fc903ffeaaa3dfff55553ffff
  | 0, 5 => 0x36fd5547800000005551e4848a27e6869cc0420203a0a30f0f1dc72cccb58884444711054924d7f51fff80aafffff3fff09249afea3fff0155ffffe7ffe17cfbf92055570eeffffff555c3939344e8f0f21f0e78787e1e04924d7c41ddd80aafffff37770
  | 0, 6 => 0xbe7dfffebfffd777fffffffff47878e82044450c442222300003939344fcf0f39f5ffafafebfe5232689f1e1e63010a0a0e8288e4e4d13f3c3ce7c39e1e1f879912a50255f87832d33c3c0f0f0e909144f8d0d31d0e68687e1e47272689d1e1e43e1cf0f0fc3c0
  | 0, 7 => 0xa464d13e3c3cc7439e1e1f8790db6ca02b8001fd54000030003ffbf7f6fcfaff9fdffffffebfe52326808141443a1cf0f0d4140920827ea37760155fbbba7ffe16cdbfffc7fff8eafffffffffe000000dbf5551e0000000155478d8d976061e18c1e30f0f03c33
  | 0, 8 => 0x3c3c77183332873359999e66407878e82044450e66b3333444824926b217aaade557ffff8aabfffffffffffffff550aaaaeaa8ff6edfc902aab87d7fffffaaae04848a27e6869ce0630303e0e32f9f7ffe8fffe1ddfffffffff87272689f9e1e73410a0a0e828c
  | 0, 9 => 0x3c3c771cb332d73359999e6654830406dfaaa8f11000000aaa3cf0f1dc72cccb5ccd6666799957272689f9e1e73e1cf0f0fc3ccbe7dfc902aab8777fffffaaae124000fd42aa802abd5554fffc1b6d949570503faa8000061407d232689f1e1e63818e0e0f8388
  | 0, 10 => 0xfff6d7fffd7cfffffebebfffffc900027e2828c78714140f0f33939344fcf0f39f0e78787e1e65f3efe481555c3bbfffffd5570e4e4d13a3c3c87c39e1e1f87804848a27e6869ce0630303e0e32919344f8f0f31d0e78787e1e44924d7f51fff80aafffff3fff0
  | 0, 11 => 0xffffffffffffffffffffffffff7cfbfff47fff0c442aaabaaa02919344f8f0f31d5ffafafebfc1212289f9a1a73818c0c0f838cffffffffffffffeb9f5f5fd79eb7365d8387867178c3c3c0f0def8401ffa55514ddfaaaa9fffd7fc903ffeaaa3d55000002aa8f
  | 0, 12 => 0x1b1b2ec0c3c3197debebe2fae7fffff92055570ffffffff555c3fe481fff5551efffaaaa9ffffc924d6d51f5f80aafffff3d7f02424511c3030c60210101c0410db6ca02b8001ffffd5557555ff939344e8f0f21a0850507414061e1c471a6669466533330ccd5
  | 0, 13 => 0xa464d13e3c3cc7439e1e1f87904848a6ffeae9fe0630303eae3c000004bc505180000000141467272689f9e1e73e1cf0f0fc3cca464d13e3c3cc757febebfaff16cdbfb3875778eaffffffd5de3fffff6e8fafe1ffffffffebf8000001b7eaaa3caaf55553ffff
  | 0, 14 => 0xa464d13e3c3cc7439e1e1f87906858ee3866658e26b3333ccca3939344fcf0f39f0e78787e1e67fedd7ffffffbdfffffff3ffffff9207ffd5547bffeaaaa7ffffc9c9a27e7879cf873c3c3f0f324926bfa8fffc00005555155407fffffffffffffffffffffffff
  | 0, 15 => 0x242450102020870318181a020000dbf6dffffff8002aaabaaa3ffbf7f240aaae1fdfffffeaab864ffc1b7fffe7d540aaa0aaa8f1b1b2ec0c3c318280141405007c948a27e6869cf8734343f0f33fffffffffffffffffffffffffdf3efe481555c3bbfffffd5570
  | 1, 0 => 0x49fffa45ffebfffc1ff55ff81feddbfffe7fffcfaffffffffff2f9f7ffe8fffe1ddfffffffff82dcd9760e1e19c5400a0a02807c992036fd5547bfd8aaa07ff9f7c78eff46eed0eeff7777fffc090914460c0c21c0c6060781807244949f8b4bb1e1c5a5a3c3cc
  | 1, 1 => 0xbe7dff9cbbbbd777fffffeeef57cfbff7d7f7faeefffffffdfe86c6cbb170f0de0f1878781e1f8d0c976041e1881a30f0f03c3249ff0245ffc0fbfdffeab7faffb7ff5fdffffff7fbffffeffffffe48124000000fffaaaa8aab81e1e3b8e59996b1108888e220a
  | 1, 2 => 0xb66dfdbe3ebfc757ffffffaff17cfbfff47fff0e66bbbbbeee83ffffffe8fffe1fffffffffff81212289f1a1a63818c0c0f8388a464d13e3c3cc7439e1e1f8791ff240fffaaa8f7ffd5554ffffef9f7fffaffff588855557554524fffd22fff5ff540aaaaea80f
  | 1, 3 => 0xf6edfdbf3ebfe7d7ffffffaff9c9c9a27e7879cf873c3c3f0f32f9f7f6f8faff1ddffffffebfc24c90000e0001c540000000007b66dfc902aab8757fffffaaae1c9c9a27478790f873c3c3f0f02919344fcf0f39d0e78787e1e67272689f9e1e73410a0a0e828c
  | 1, 4 => 0xbe7dfffebfffd777fffffffff400000000000002abd5554555c3ff6ebffffffdeaa8555515547edc90362eaa03dfef55553fd7f9249afea3fff000015554555006c00f92000060804c003d000c001b7e000aaae1557ffffeaab87272689f9e1e734b3a5a5e96bc
  | 1, 5 => 0x9249afea3fff01115dddc77740000006dd2aa8a00000000aaa2b939344fcf0f39e0c70707c1c61e1e3a0811114399accccd11202424511c3030c757fababeaef1dbffa4abffd1ffff3ffc3ff53c01b7e000aaae10005555600000036fdb7fffffe000aaaaeaa8f
  | 1, 6 => 0x4182036fd5547888000005551ffffff92055570ffffffff555c3fffff240aaae1fffffffeaab836edd40af555bd550aaaa0000fdbdbaec0cbcb18fce7e7e0f8e7fffff92055570ffffffff555c3939344f8f0f31f0e78787e1e47272692874b44fe1cf0f0d6943
  | 1, 7 => 0x922457ea15548555eaaabfffe1cbcda27ef879df973c3c3f0f34f0f1dc72cccb5ccd6666799957ffffedf9f5ff3ffffffffd7fcfffffc902aab86aa1555580001eddbfb747d7f0fafffffff5fc3fffffffffffffffffffffffffdf1e3a48111143bbfddddd5570
  | 1, 8 => 0x912036fd5547828000005551f24935b547d7e02abffffcf5fc1060800170001e220000000007ffffffffffffffffffffffffffe4e4d13f3c3ce7c39e1e1f87984848a27e6869cc0420203a0a33fffffffffffffffffffffffffb6db29bd0aaa435500000eaa80
  | 1, 9 => 0xffb657ffd554ffffeaaabffffedb24002b8000f554000000003d27fc0917ff03eff7ffaadfebf9e1e3b8e59996b99accccf332adbffaec5ffebfaa8155555501ffffff922d5575ffffffff555d4d0b1d470c8cb1c4d6666789940036fc001555c2aafffffd5570
  | 1, 10 => 0x1b1b2ec0c3c3183c61e1e07867fffff921d5573ffffffff555ccfcfdff73cfcf7cfde7e7f9f9df276fc9f9f5ff3e1cfafafc3ccfffffc902aab87fffffffaaae181810046181841810c0c030310b0d14052000358880000600050d8d976061e18c1c20e0e03823
  | 1, 11 => 0x9249afea3fff0155ffffe7ffe1c9c9a27e7879cf873c3c3f0f32f9f7fffaffff5d8e7d7d7f5e51216388e191963818c8c8f0308fffffdbf3ebfe7ffffffffaff9c9c9a27e7879cfaffd7d7f5ff090914470c0c31c4d6262789941e1e3bbf5bbb6b99accccfbbaa
  | 1, 12 => 0xfffffffffffffeaa15555d551e7878ee396665aeeff7777dddebfffffffffffffeed77777ddd7a4ffd522fff5fdfe0ffaabfc0fbe3c77feb776d777fbbbbffff493ff148bff93f7f83fc8aff03c00000dbc555180000000155467b76fe481555c3ebfffffd5570
  | 1, 13 => 0x3c7dff1cbbbbd7335dddde66549324048baa80f7fbd5554ff5fd060800050000a220000000002df3effff5fffeb99aeeeefbbaa3f3f7c9022a3873f79f9fa2a61cfcfb37e797bcf9f7cfcff1f730f0e22002224033299998222824fffd22fff5fffe0ffaaffc0f
  | 1, 14 => 0xe4a4513f1414e7c38a0a1f8798dbfff02bd557fd542aaab0003fffffffffffffffffffffffffffffffe481555c3fffffffd5570e4edf93f3ebfe7c39f5f5f879800c9a000505108002828300000f0f1ddffdddbfccd66667ddd7b6db280ae0007f5500000c000f
  | 1, 15 => 0xfff6d7fffd7cfffffebebfffff7cfbff397777aeeffffffdddea4926bfa8fffc0557ffff9fff824ff8122ffe07dfefff55bfd7ffffffc902aab87fffffffaaae07878ea3864658e66b3333c4ca0fcf9df73cdcb7cfde6e6f9f9d9e1e3b8e59996b918c8c8f230a
  | 2, 0 => 0xbc7cf73ebf3ed773df9f9fe7d5878501c6989851994c4c433354f0f1ddffdddbfddfeeeefffffdf3effff5fffebbbfffffffffa3c3c771cb332d777fbbbbeeef424125d8007860028c3c3c0f0c0fcfdff73cfcf78a8454571505df3effffffffffbbffffffffff
  | 2, 1 => 0xe4e4d13f3c3ce7d7febebfaff800000000000000000000000003fffff257aaafffffffffeaabfdf3effff5fffebbbfffffffffa6db65015c000feaa000018001e7878e82044450eeff7777555c3fffffffffffffffffffffffff9e1a2b8e58986b99ac4c4f332a
  | 2, 2 => 0xfffffffffffffffffffffffffe83040002800051994444411157ffffffffffffffae7d7d7f5e79a163a0811114389accccd11203c3c771cb332d62211111c4415878711c6999a51994cccc333570f0e2388333403329999866687fedd7ffffffbdfffffff3ffff
  | 2, 3 => 0x3f3f7fdcf3f3df3b59d9de7657eddbfb7e7d7fcf873ebebf0f3000000dbf5551e000000015547c924d7f51fff80aafffff3fff0be7dfffebfffd777fffffffff44848a23860618e8734343d0d22d9b7fff8ffff1d5fffffffffc7272689f9e1e73e1cf0f0fc3cc
  | 2, 4 => 0xe4e4d13ffc3cffc39e1e1f879fff240fffaaa8f7ffd5554fffff0f0e2200222402201111000007fc903ffeaaa3dfff55553ffff0000036fd5547800000005551e7878e82044450eeff7777555c3939344fcf0f39f5ffafafebfe1e1e3b8e59996b99accccf332a
  | 2, 5 => 0xffffff9cbbbbd7fffffffeeef400125000050600000282800000f0f1dc72cccb5ddfeeeefbbbd5b36ffff1fffe3818eaeafab883c3c74102222873359999a2241fffff92055570ffffffff555c001b7e000aaae10005555600007f7effffdffffbfbfffffffffe
  | 2, 6 => 0x3c3c771cb332d777fbbbbeeef57cfbf92055570e66bbbbb44480f0f1dd73cdcb7ccd666679d95ffc903ffeaaa3dfff55553fffffffffffffffffffffffffffffe7878ee396665aee7b7373dcda8f0d15c7244435ccd22227999520e1c400a44494440222200005
  | 2, 7 => 0xc3c388e34ccd28c8864641918bfffff92055570ffffffff555c3fffff6fcfaff9aa85555741465f3effce5dddeb99aeeeef332affdbac902aab03ffffffe2aae00000000000000028c1414050c34f2ebfadfffca777ffff9fffafffffedf9f5ff3ffffffffd7fc
  | 2, 8 => 0x3c3c771cb332d62211111c4415ff240fffaaa8f7ffd5554fffff939344fcf0f39f0e78787e1e64936fff51fffc2aafffffffff00049a8002aab000015554000017cfbfffd7fffaeefffffffffe927fc0917ff03eff7ffaadfebf9e1e3a0811114399accccd1120
  | 2, 9 => 0x6df8002aab8400155558000036240d8182803078c14140f0ccf0f1dc72cccb5ccd6666799951e1e3b9fdb9b7b99accccfb3ae9249afea3fff0155ffffe7ffe000000000000000000000000003939344fcf0f39a085050741461f9fbfce59d9eb9fbcfcff373a
  | 2, 10 => 0xc3c388e34ccd2888044441110a36365d8187863078c3c3c0f0cfdbb7f6fcfaff9f5ffffffebfe7ffffe481555c3fffffffd5570fffffffa3fff87ffffffffffe1878711c6999a51994cccc33355b6d940570003faa8000060007fb76fffd1fffc3ebfffffffff0
  | 2, 11 => 0xedf6d13ffc3cffeb9e1e1f879ffffffffffffffffffffffffffef9f7fe72eeef58885555711050d8d976061e18c1e30f0f03c33be7dfffebfffd777fffffffff436344d8186843078c34340f0cc24480903050060a0000001401edff8362ffe07dfefff55bfd7f
  | 2, 12 => 0xfffffffffffffeaa15555d551ffffffb7c7d7f8fffffffff5fe19291405400039a0800006000636db280a8000735500000c000c3c3c7414a222d73359999a2255ff240fffaaa8f7ffd5554ffffc0000000000000557aaaa8aab87fedd7ffffffbdfffffff3ffff
  | 2, 13 => 0x49ff0245ffc0fbfc1fe017f81f7c78effd6eedae66b3333eeea927fd4917ff03fff07f807fe07b6db280ae0007ffff5555d557ffffffffffffffffffffffffffffffffffffffffd542aaabaaa3e4926bfa8fffc0557ffff9fff87fffffffffffffffffffffffff
  | 2, 14 => 0xbe7dfffebfffd773dfdfdff7d493fe048bff81f7f83fc02ff03ffe481fff5551efffaaaa9ffff800001b50aaa0000000002aa8049ff0245ffc0fbfc7fe0b7f87ffffffffd7fffafffffffffffebfe481fff5551efffaaaa9ffffc924d7d51fdf80aafffff3f7f0
  | 2, 15 => 0x36fd5547800000005551feddbfb7e7d7fcd042aaaba0a334b26bfacfffc8757ffff9fffa0d8d976001e1801e30f0f03c304182000140002888000000000a83040002800051100000000014b0d14472c0c35c8c60607818524ff8122ffe07dfe5ff11bfc5f
  | 3, 0 => 0x41820001400029ddeaaaa2aaeb24935fd47ffe02abffffcfffc0900144e8005010080000201407fedd7ffffffbdfffffff3fffffffffdbf3ebfe7eb9f5f5f87987878eeffeeedfe66b3333eeebc24480003000060a0000000001c924d7f51fff80aafffff3fff0
  | 3, 1 => 0x245000000084000000180001fffffffffffffd542aaabaaa3c00000dbf5551e000000015547fffffffd1fffc3550aaaaeaa8049fffa45ffebfffc1ff55ff81e0000048182803000000000a00cf8f5ff72cfcf5cdde7e7f9f9d7ffb6adf9e1e73ffff5f5fd7fc
  | 3, 2 => 0x9249afea3fff0155ffffe7ffe1c9c9a27e7879cd0428283a0a33fffff240aaae1fffffffeaab87fffffffffffff550aaaaeaa8f6db65015c000feaa000018001fc9c9a27e7879cf8f7c7c7f1f730b06238c3334831299998666a7272ec9f9e5ef3e1cf2f2fc3cc
  | 3, 3 => 0x2424531cb130d70318181e46157c78effd6eedaeeff7777fffe8f0f1ddffdddbf888444475547f272689f9e1e73410a0a0e828cfffffc902aab87fffffffaaae0830400000000011000000000024926bfa8fffc0557ffff9fff800000000000000aaf555515570
  | 3, 4 => 0xf6e4d5bf3c3ce7d7febebfaff97cfbfffd7fffaeefffffffffe8f0f1ddffdddbf8884444755479e1e3bbffbbb7f99accccfbbaf3c3c771cb332d73779b9be6e75fffffff47fff0fffffffffffc2f9f3dffafdfb5ddffefeffffd4924d7f51fff80aafffff3fff0
  | 3, 5 => 0xd3cbafea3fff01ddffffe7ffe124935fd47ffe02abffffcfffc127fc0917ff03eff07f805fe07fe7e7b9fdf9f7bf9efcfcff3eec3c388e34ccd28cca6666199aa830400c688885110000002221793934dfff5f3ff0e78787f5e79e1e3b8e59996b99accccf332a
  | 3, 6 => 0xc3c388a30c8d20cca6666189a97c78ef396665aeeff7777ddde9b6d940570003faa8000060007f272689f9e1e73e1cf0f0fc3ccb66dfffe3fffc60215555d55107a7cee39e665be76b3333cccaf6ffebb17ffafeff07fd55fe07ffc903ffeaaa3dfff55553ffff
  | 3, 7 => 0xfffffffa3fff87ffffffffffe124935fd47ffe02abffffcfffc3fef9dfffdddbffffeeeefffffb6db280ae0007f5500000c000f9249afea3fff0155ffffe7ffe1ffb75ffffffef7ffffffcffffffe4816fc50518fffaaaa9ebfe7fffffffffffff550aaaaeaa8f
  | 3, 8 => 0xbe7dfffebfffd777fffffffff40000000b8000f000000000003c01b7e000aaae10005555600004924d7f51fff80aafffff3fff000000000000001418a0a0282807878ee396665ae66b3333ccca927fc0917ff03eff07f805fe078d8d976061e18c1e30f0f03c33
  | 3, 9 => 0x3c3c771cb332d62211111c4414db6ca02000010d540000300003fffffffffffffaa85555755478036fc001555c2000aaaac00006db65015c000feaa000018001e93fe048bff81f7fb3fd42ff53ef9d35ffaf5f35ddffafaffffd00000000000000000000000000
  | 3, 10 => 0x9249afefffff7955ffffe7fffe000006dfaaa8f00000000aaa3ed8915ff8d5d31d5feaeaffffc24fffd22fff5fffefffffffd7f0000000000000155eaaaa2aae093ffa48bffd1fff83fe83ff03e4926bfabfffc6557ffff9fff9df1e3bff5bbb6b1108888eaa8a
  | 3, 11 => 0xfffffc902aab87fffffffaaae000000000000002abd5554555c0f0f5fc72cecf5ccd67677999500000000000000000000000000c3c388e34ccd28cca6666199abfffffffffffffffffffffffffcf0f1dc77cccbfccd6666799979e1e3a0811114399accccd1120
  | 3, 12 => 0xffffffffffffffeb9f5f5fd79fff240fffaaa8f7d714140faf3fffdb5ffff5f3fffffafafffffffffffce5dddeb550aaaae220a3c7dff1cbbbbd7335dddde665493fe548bff87f7f83fc2aff03ffffffffffffffaa85555755478036fc001555c2000aaaac0000
  | 3, 13 => 0xfffffffffffffffbdfdfdff7dfffedaffffaf9ffd73c3c3faf3c6c6cb2000a0c00f1878780a1800000031a22214000000008885f6edffff3fffe68215555d551800000000000000894444411143fffffffffffffffffffffffffffffffdfdfdffbfffffffff7fe
  | 3, 14 => 0xf6edffff3fffe7d7fffffffff9ff7cefffeeedfd5422223aaa3ffffffffcffff9fffffffffffe7fc903fd0aaa01fff55553fff0fff6d7fffd7cfeaa14141d551fedc9affe7af9cfaffd7d7ffff248001fa8555000000000155407fffffffffffffffffffffffff
  | 3, 15 => 0xffffffffffffffeb9f5f5fd79fff7ce92044450ffff7777555c24926bfa8fffc05067d7d1f5e07fffffffffffffffffffffffffffffffffffffffffffffffffffff7cef396665affff7777dddebfffffffffffffffffffffffffc9000240000000aaf555515570
  | 4, 0 => 0x7dbe771df332ffbb59999e665feddbfffe7fffcf873ebebfaf3001062000222400001111000007fc903ce488829fff55553777affffffffffffffffffffffffffffffffffffffffffffffffffffffdb5240a0a21ffffafaeaab87ffffe481555c3f5cfafad4140
  | 4, 1 => 0xff9207ffd5547bbb488887775fffb75ff47ffe07ffffffcfffc3ffdb5ffff5f3fffffafafffffffc90248000001550000000000ffffffffffffffeb9f5f5fd79fed935ffe7ffec7afffffcffff3fffffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 2 => 0xffffffffffffffffffffffffffed000ffe2aa8c7afd5554ffff24926b200aaac00005555000007ffffe481555c3ddaeeeed1120ffffff9cbbbbd7bb5dddde6655fffffffffffffffffffffffffffffbdffffdfbfffffefefffffffe943fffebe3dffff5f53ffff
  | 4, 3 => 0x1ff7cefffeeedff76b3333eeebffffffffffffffffffffffffffc92043f51ebe00aaff5f53fff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 103 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 103 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 539 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 539 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 539 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 539 then wireAt i else 0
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
  | 5 => 18
  | 6 => 252
  | 7 => 1069
  | 8 => 621
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfdbfa0dbf168e79fe8e4a9d1e3f71617ca8a95c9a44be770a2f60dad90aa54ea8f33f9ca81e0b46272fbac0f614e44325cda828e5bee403741c15c3b31fc0fd32ffe08d11a34e532
  | 6, 0 => 0x44e1324b4475d32844479e1d432837cf424e3b35422c237d41d9674a41a476e840a34ca63fc5c7bb3f5ac73d3f197d7d3ef79b673cc953333cbc73f73c3b33d63b5d79373ac4d8b63830d09037fb2b2d3671fbb53520d08430098d362fb35aa82f2796872eb0380e2c9fd0ad2c6866752bdedbce2b69f9332ae8f9212a7d9c132a0d1068280315b127ffac6d26f3995324d2b392245054422437291623200de61f8dc9211e16f1201b8a1c861b4594e01abfd76d18a4f2b0154ab90711cc76e7115946a010e9cfd9108ea37210660fa810596cb00d78eb260cdf231e0cb76e090aa78ee607222a1f06e4dad0069d9a7b059b8de9049b476e04496a9d02ca91ec
  | 6, 1 => 0x805a86237f26a7247da649837c554ae47c347a3979622eb3788ea735776571aa76ccb9a87690d27375a5dada756cf2637494156a746c1ae073fe3277738a625273073074724ec127722539c571addb4c6f1c74b16edc7f0c6df1f5cc6afd4fab6a9761ca681f284367d056d0674df78065667e0764d6f59764cfb3426301468f628b6c5f6251d835616b166d60dd77745fc784265f807bf55d7391855d261d075cf627e65a4edd42593278155772cbb055f7e7d755a41e6f555348b454eb8b3954b681f352fe521351e198755191480d4fdcc65c4f30967e4e96d5f94de15f0e4db6f97b4d9787324b62c99d4a2b2ba1470c69ff46fd14e24648437e451f9775
  | 6, 2 => 0xc9b4237fc971c97bc81233afc76b4d5ac5c5c41ec1ed3c40c11ed75ac11528c3bb179177b9ca5ce6b97b41f6b7c2650cb6f7ec62b6d81da6b6815e4fb50b54ccb440c3a2b406c166b3c7c284b3b0020fb21a17efb14676f9b01c7196ad4b1556ac7fdd07ac0b3de5abe40478abbe2287a912a838a7f6d674a76bb016a48cf085a3e46ebaa2014932a1b7bf6ea1683c429d45752e9cf9c68b9a71bd949a706eee9a2026d89a17b11399685104982f7b2c950ae36094f379a4942ed1b993ffeee291cbb4bc915d7579912e92a290b49cb990a8d52f8fdfaf128f87f5038e606cdb8d4adf938cd4183c8bf111688945827d877376668674263d8625db0d84a21a26
  | 6, 3 => 0xfedbc40cfe1534b5fd5c7428fc0ed8cffa8b17e8fa1bb99bf85fd5f9f808f80af5e3bec7f490ecd5f1ff58a8ef7d8045ecdca14ceaf479b2ea8915f3e9d0148fe8f02e36e8438673e80e3787e796d90ee78a93c3e5ef5695e4c57ccee465df80e3fa7da6e32a30ebe29a955ce169cb94e13985d8e105aa3ce1039e56e0e64d6de01d0005de986f54de286f56ddb95492ddb4c4c7dd8ceebfdd36f542dd155451db194de2dae8244ed9842e78d8d18655d8746a21d847f1a2d7c2342fd6b2d238d3ff745fd363ba75d2904fdad279167bd16e1c26cfa0a200cebbd889cd735e91cc4325bbcbea7c49cab14746ca961a2e
  | 7, 0 => 0xe18e35e0e150fb00d757c760d6683470d65691d0cff68d80cd582ae0cbe7aec0cb1462a0c7697f70c60c8a70c3670f10c0222b40ba052fb0b9cd77b0b6f40850b57c2f90b5267ab0b4d23150b3b2a3a0b20270b0ae507220ac65b250aa420360a35e04f09e815d909928d3a098867910975d7d209380fd4090035de08b4d95c0857419007b3f6a5076ca8b506eb86ba059b8de9056c0a5805521b86053c6ec7051f44d70508f76c04e3e22c04bc783904b784ae04a619a8045ad592044817e303fae0d103e6b51d039d8bc8037b89870378c96602f6ee5302dd727602d6b59702bc3427029260bc0285c8da01c1d4af01b36e5000ddacaa00d8554d00a76d26
  | 7, 1 => 0x1cd9d5571cbc460c1cadccc41c9b82401c546d421c0f84c21bcfc3bf1b56186d1b4594e01ae00c811ad7126d1a7d1fc81a5924cb1a4084d81a39ebfb1a20c4701982d4b81931313f19011df918780cfb1849a47e1848586617fc2e0c17f7ded317bf34b41776e90c175808f017291e9616d9da46166030cc161f05b615c963171524509814c20e4a13ecef1313cca60e13b644a21302902812e1a7ed126cc616125c976f12344f221234443f1224450012210860120d0f3e1205f30a11ed677b11c3d675115dfbf9114521371100ace410f75cf310e836ae10c2f50510b9f68f10820ec20fd243600facef040f3775340f2360c70e9bbe830e6fa2b50e373765
  | 7, 2 => 0x2a2fc90329f8957f29bb323d296ceded28e7344628c82b4228a03c07289969d0283e1289279a9358277030e4275e425426cf67d326bde4b626921873260f2fa525fbf88525b09a14259602d1258993a2253bc92c253a3e04252dcab1251ff9a024dc2bde24c9371824b2ba8124a7126b23f4142323daaaca23d66c0123b7fcdb23a126b023576d9f233bb58922ee679722db000a2268e1c4220acf9e220049b521fc0c0b21d7624f21b89a8621aab8b821a9affa21811b9d215c99cb20e6a09b20e5525020d7c66920843979205bea2e1ff036351f5c86281f0ebbb21e9c7e4d1e4bb9171e16f1201dd37b561dc5bfeb1db2dd391d8ba0af1d6a60901d5ce725
  | 7, 3 => 0x3b0164463abf5c353a24e77839c157c7399a680e39886664395cdeed395041b7390150a33786d8fd377e35a036c2c61036b1bf2b36a3b886362ac5c0360e644d35d1fe1134ee810e347febe2347ab70e343e582e343e2e1c33a2557d335a973e330fd5ca32ff6be832b0d2f13293c93d327dfa05324b965f320b3f6d31d5f72f31ac721c316cfbee311bb38730cc821c30be63353096061d306723462ffdb8462fce003c2fab20bf2f97392e2f60310a2f4f3ae72f2ce4cc2e7a9d432e44bd4a2e2c100c2de8c92b2d2583f22cc7021e2cc663a72ba14e5f2b6264c42b33cd122b18875c2b03ffa72aff62512ae9ebb22acf5be02ac92e7d2a9d14172a71b0ff
  | 7, 4 => 0x4c7768cb4c55cdc74c1cf3cc4bf060da4be9b81f4be2eb4c4b5b394b4b1ddb444ad4bf8d4ac1297b4a47ad5a4a3fadf24988038848eba98648d1af4748c5f0bf4889dd0b487a7262484b38dc481ce81547d0da8747518ffe46e4585b46b8b69246982691468e74ce46401453463b9cb04611317c460260f145f9c4884598f8e7459003fa44f1bd3d449cab7f445e0ad8443990f343b590c342b550e6428bfec14230800941e1cfe041d1236f4173eeaf414c2a24411cef8640b38b23407412774062af313fa462ac3f2e5e1d3eb9fe2e3dda2b833db5a0413da2b6373da1925e3d7fd1de3d459d153cca105d3c43c6dd3bbfd1513b708dfe3b4f2ebc3b137ccc
  | 7, 5 => 0x5e5e75555e21f32a5dd98a345da366f15d8b50955d3e28165d3864b65d378f395d2738d75cbea7345c7f2fd35c5f2fc45c35b7855c19f3645beec3b25b5bdba75b56835f5af9d14a5af582115aa9b1995a1bef285991bd9f5922bc1f5889655a585727615821f3d6581b6bcf5810bbf3580195ae57c7afeb577cac46574f017356b3e7e0566cd1dc56515fdf563cbfc755cf1240558beff55503964854e28a365442c47553fe502253f4d42853877f1853489516533f520a52f635d452f5349d52e892b352bef0ce5235187251b27c0b519b33e6517586c750e58228508cb8124ff417044fce385c4f794c924f52bb704f475a144f3155844d5727714c83a5fa
  | 7, 6 => 0x6e3170506e144d456de78ef06d97da976d8d4b056d88cbc56d61a6ed6d3548756d0f56f16cf6ca2c6cf638bd6ca2f2a26c8448876c55282c6c15e9156bbc6e266b42f1056b34f9f16af397156a9dabb86a77f3216a31dc946a0a68cd69da8a6469a99c64699a39c26971b3f8692ad35568e894946889e0736875f8cb67bc2ba9679e92206770f1946769073667608054675bbe4b674c191666fc8cd366e2dce066d4866a66cbbb60668c1d8965d8a34865cee4de64e7d4c564df1eeb6401096263e67dd563e0daa36351ed806236c44d620fa4cb612176f4610723526101f15c609c33b86036b916602730d05fd6473d5f58cc9f5f508c135f4ccf1d5f16acb4
  | 7, 7 => 0x81f16497818950bd817ed133813e4678813b656d8096d1e380685adb801ede117fd1139b7f7b8afc7f34ac6f7f16c98d7ebd748f7e7c93037e36f1407e15482a7dd0fff87dbd17867d95f3627d4424c07cd4847c7c6b15987c5a822b7c4de4f57c35fc257b694c667b57b72e7b35cfc17ab94d377aa2ea437a6f46367a43d3547a3115a57a18cae879f6d0847999b958799058d57964f55f78dfec1578d1f4b478c5d11c78bfb35978865aee7843119675eb62dc746f14e6740f8717731dec5972f1848772f059f372ce940372b66a1271f0a60171ca9ab871b922287199e6aa719899b970e66c6970dab2b36fe18a426fb99b076f14064c6eb5dfa46e4e2b0c
  | 7, 8 => 0x8e1b7a948df3f5888deb1aab8dd215928dbd8f4f8db185918da4a5348da15e9c8d5a122c8d31ab898d2a907c8d03730c8cd57b3f8ca089dc8c6299ca8c5bedf68c492e8e8bc23f968b333b408afb01f28a88b5ec8a6c67b38a543bd98a3541e58a344baf89a81592898eedb2898c180c89791292896d434e8949df098923c46288aaf13188100a5d87ef607b875bae1686d79ddc86a6bff6866b0c8486543c5d8647bd1d85ab29b3859f038d85966c7e85820d04857d0f57854bebae85325e8684c8a231842f58ea842ce847841b5931840eb8c683fe0d7283bdb7d7835d25dd834e66df8340ba0682c7909582c4879382b9ab5582688dbc823aeeab821ac346
  | 7, 9 => 0x9a9a9c9d9a90102d9a8f70539a61f4169a3a2cdd99c7c0ee99c3a88c993fbe53993a630598d7655998d5e95c98d1428798bc42ff98b731ef98a1d40c97f3cd6097b68f5e97aebae597a1984896d95f6596cabf2796908a20966c1a709621f422960e62e59606b4f095b92b569560f37b94dd5ea5949cb6d3946084ed93ffeee29390c7cb93749e71933652cc9309bfda9303171f92cbdb9a92a543ce9274984b92581d029247986191748ace912e92a29117501e90da2e5190c0102f9066cae39041c92b901edd428ff1716e8fee5acd8fcb74758faa386b8fa33c0b8f5371058f212ce38f15c2b78ef1d9fd8eea1bbb8ec5d16a8e6aeefe8e1e958b8e1bccad
  | 7, 10 => 0xab739c09ab658904ab51ddd3aac1d3c5aa10cf39a98b533fa95aa311a9430d46a93de178a92903cba8d35f4ba8bfd6b0a89574a1a7dcc229a7501816a71f7285a67bea5ba6319fd8a6076445a5d9f735a5c41861a5b70c88a4cde5cda4639b05a46037bda423c22aa3e7e7a7a399d6f6a2d128c4a2af6169a1996e1ba144e972a1168b67a11191f4a0fb21b0a0d8e4b1a04492c9a04414b2a03607f4a00a0aa49ff6c8539fabd1cf9f9ed0dc9f7086619f34cacf9ed032089e97a83f9e8267929dba3eba9d94ea5e9d6c74449d4c36309d1eedb49d1992669d09b6859ce760869cbc98229c8253ef9c6c5b109b99000f9b0e5f319b08f7629aff38ec9ac529a0
  | 7, 11 => 0xbb3418a8badec4f6baa095d9ba0ae387b9e95d44b98de3f4b966b376b9375b9fb8adcfcab89f86c5b89c9b0fb874fc83b8364a28b7ae08a2b7a087e6b777c4cfb75f0935b7599c14b754e947b7071ed1b678c9cab5f12616b5d55140b5c738d6b5c72fceb5a40fa5b5678a0cb5582c3eb52b7830b50a61c8b4dfba77b4b13997b4a22ac5b41d8dc3b3a760c3b398956eb34acaf8b2df2d80b2de4f3db2b73e45b25cfa5ab20e5e37b1c24a7fb17be717b14d27d4b123c7cdb1209a82b0e5c4e7b0c2fb64affadb47afa095e0af716426af52cb6aaf12edf9ae5b70d8ae42d19aadede56aada54cd5ad6fd6bfad673362acabc3d2ac928002ac52b293ac0fcd90
  | 7, 12 => 0xc945605bc8c84686c8a2afbdc871f6cbc854c46dc81e1634c7f61b65c7dde41ec7adb006c75404f1c7383d11c6ebced0c6ea729bc6bb0aa1c6b66a53c694e9fcc660c04bc65ac91bc5f95e5cc579d2b2c57678aac56630fac5186684c4b81831c45af3f8c43be9b6c439c78cc3ede37cc3418c63c1e6bbf1c1816788c16ce0f6c15d3254c14a74a5c0db97f3c0babac4c07bc497c05b6139c041c7febff94b15bfd91259bf9a88d3bf6e1062bebb03bdbe642babbe555a6cbe3316a8be05e5d7bdb64b1ebd6609febd57b953bd482c64bd166e26bd0f724abcf6d852bccd561dbccb9742bc62989dbbdc97b0bbc3745abbacd4a2bb8d5eefbb83fe2cbb7901bc
  | 7, 13 => 0xd847f1a2d7f8017dd7d96f2fd74fbb92d7377236d6dac6d3d633f60ad6076318d6037abbd600bbaed600ba5dd58b596ad5723b89d515bb5fd4f9c91cd4eb6a13d4a41cafd4a27a0dd3f0c7d1d3e96be5d3628d8ed350b9d6d32725d8d3208cfbd2efe387d2a0df49d2218c4dd1d3c1d7d168923cd10e4e51d0f9b3c2d0e2cf0cd0de7fd3d0cfb8d0d0c93758d0af28cfd02833bad024ef3bcffe75a4cfd87c68cfb91ec9cf1008b0cefcf6b9ce0af198cdf7db18cdb430fbcd846b84cd3d5fe9cc9ce5a2cc700e40cc478247cc2a4790cb64243acb48f4f9cb176c72caec940acad3b8f0ca82e4d1ca67c5dfca2bc237c9e74de4c9c41893c994b0ecc9544dab
  | 7, 14 => 0xe8d49d57e8b96856e888e5d8e843caece804970ae7f9ecdfe6e25abfe6d02b6de6cf6a2be604c103e603d098e5fdd998e5e99108e5ba54d6e5b976dde59e1bbbe59bc692e56cbd64e4d7559fe453c108e41a6e12e406020be3d08cb2e3240b5ce2df367fe2c2be6be26e299fe2646d41e243d4c0e2326e0de2225662e1de88a0e1a96f2de13de105e13c4d92e13c0a65e11b01c6e0dd078ce0316550dff0c459df0d2c60decd7d82debaf748de6f68a2dd8c6fafdd5f9754dd1950dedc8ee90edc2f9540dc1e7956dbc1a10adb8828b0db4e918ddb194de2db126aabdad63e3ada925f1dda8dfd71da208f12d9bea2ced969bdaed9541a87d944bbf7d8780ade
  | 7, 15 => 0xf79fce03f76914c4f72cb833f72a3f4ff724aca4f6f0d14df68ac326f6819ca5f674c7e6f5aa601df55246cef53ae9b1f51d45bdf510cbeff4df953bf4d944e9f4cad83af4a67251f4920bdcf48935bff4809262f47d0dc4f47418e3f4264e6df4216b0bf3cf99bdf3c522d2f3c09ea2f3977d39f383f695f3643e79f323f456f29d48ebf2437fedf23ccafbf236e2b7f1ee5b8bf1558e16f0eb88a8f0af8180f0a4b23fefb97255eefdf988ee0f2c2aedc161b4edb5ee6dec26a709ec1a5c24ebc656c8eb81f638eb7cfa05eb7388ebead7139aead661acead07249eab87239ea86bbddea4dbb54e9f35729e9d6bf0ce9c8c069e988f496e9056eb7e8eb90d0
  | 7, 16 => 0xffed5e5cffdf9f6aff8e5b83ff7515ceff6babe3ff5f3e72ff5e4a71ff54216aff49b02ffefc7330feb90c99feb05e48fe7a9e70fdde9c9bfdd85e3dfd9364acfd576461fd44abd8fd3b8b21fd0dbf9cfd0886c5fcd99326fbc7885bfbb3eaeffba17b77fb97cd91fb911738fb8547f4fb7b65c8fb28c0b0fb1d43cffb1aa348fa77f12afa32d941f9ff19d6f9e8ef85f9b970c1f99d1572f928661ef8aa079bf8652d4af8534844f8494708f7c4f1aef7aedcd5
  | 8, 0 => 0x17beeb9216bebe4f165c071916410bfc15ecdf7b143b447a136e7e031344524f13172ba712dcf80211f56dd811a74fbc113370610ff72b020fc3b1df0f8b0a810f5b4b4d0f3fa5900f3808bd0f1efb710f0eb80d0ebc67fb0e6e27760dd52f760dcb36fc0ce9471e0cd5cba30c773f860c5d09e50c3965cf0c0d30c80a7b81a90a7084620a39349c0a332f510a2c156509d68ccf09b19a35092d7b5908f35af2089092cb0833f081082f42f207db97c807c4f17b074f616d06f85203069910f8068a0226068504fc0611f02b060e483705dedabf053879fc048b09aa0430c5bf03b7b65302aad2c5025d084f02364b0c02211b0c0149a9e500e34df100274461
  | 8, 1 => 0x36b8da2f36703f89360eea82360b263135d682b235758c3a3415ef49330fd5ca32ebe77732b0d2f1327bf05331b98c5b31a90883313616a930dfb2f8306723462fa0f73f2ee480802eada9342e4d59812dbc729b2d8ab2772d8692982d616a342c76797b2c1b908a2b6276682ae1f8ba2aa02e0c2a709c1529c1469029ad3a94292cd5a028d3e307286ba29d281f543526e82b01264ef7d7254a64ef24ebbc0224582c8423ba19b0239cfdf32386ef392337f35b22a83ace20d53b2f1e6c691a1e1f0c7f1da0ad9c1ceb37d71cca14431c4f9d401b23c1681aea0a4d1ab270b81a69146e1a3c9bce19f1e19919cec221194af0fa190c087618be3e0017e236e6
  | 8, 2 => 0x4ddd2f934d54562f4c976bcf4c197ce34beff0934bc1e32f4b68370a4b1a6c94498803884982a83a493fdda948ecdfec48729a8747b97a1f4732c7a146710d20465f8381462e36a1460f732745c4a49d455186bb454ab35b451c491b4518904744fac76444bce07c44474d23443d19be440aae1c43baff444340ea8c4319324343007ac4426ce24241ce8a67416b83fa41270551411db98441063c8740bb7374404f1c0b3ff68f7c3f96d4a93ef803273e95daab3d79f0be3d64d1663d5b38783d4653de3d421e443caadeff3c5a87423ac0c3fa3a5d6d8d39b58883392c4c5d38e1339038bf936638b5980338334b8d38066d96378e462f375cae6737599ab2
  | 8, 3 => 0x65a07173658d4dec6589e6d0653f837665386bc5650d018564ea79b164bf703963e0daa36379968f632cf89862df2e22628e8b8f6256236e61ea5a3f61cbcfb861aab76f6182ff09615fcb71615cecf9611f4c95610b409960e2837260b4fdac5fe8db155faa0f485f0070025efb95e65e76f40d5e2929975d9313835d7a95f95d5a6afc5c2fe5c95c09abb45c0969285bbbe13e5b9c324c5b104e755abc8ed05a5db14f59e10fc7586cdc5d57071c385679e50d55ce8c7e55ca6f1f551c322b547a381d53f2a6e153a138d552f4ce4052c74340529774c25288adbf520cb6185146eedb508cd7fe5024b8534fd860234f47666b4f23b3f54f18773d4e0283ef
  | 8, 4 => 0x7f3218677e66cd0b7e439ce07e22d36f7e1902957df89e587dbe67387cd1c3137c5139427b560a617b4f81ea7b42f7367b0689127b0410d47a74076c7a73dcc5796de2c7781bbe8877f911f87780824677039448769239d87610422375ae762f758352767579939174c2d76b74b531aa7433b9e7741b9d7c73f5bfea73d84285724be98d723112c271e3484c716e180b70c409cc6ff842d26fed42076fe334a96f18262b6e6019a66ddf9bf86dbc6b376db13d6a6d9071996ce1db266caaddd26be756ea6bdfc9916bc50eb06ba28d866b6945db6ab65cf36aad1ab56a49ed7c69dfb634696c7d4d687be4eb6820446d67fd978d679d2e7c670c27f966849277
  | 8, 5 => 0x9e6b37349e57715f9e2ebeaa9d88b8ae9d7dd3be9d5b548d9d4346a79cf57c319c35912b9af4a6149a412a469a2e810c9a1f044199b0d3c2980b9786973e1753971576b396d0746a96c7ac3d9676bde99631d63d95cf9faa95a5e4029501a08594964da3946db52f93ed392e93676f2d913f15cc90bdf752904481bd90063eec8f07ff298ed83cbc8e6174548dbb17a38d6196138c564a1f8bd5dd3d8bbd1c568b44b64e8b240d1c8abc432d8a31c075896abc1d891d8b7389002969878bfb77873abcfc86ca8c49863e8dca85096e75848e7339847d64f584515c6283f51b8582d244e08269d1828245fc6c8162dfe3800163fe7fe33ba27fd0a08c7f4caa8d
  | 8, 6 => 0xbb57e24fbaf6b536ba7e2584ba304ae5b94a71c2b91bb9acb8fca74cb8d96746b89f86c5b893fc46b87c35b6b7f3667ab6e81122b64c94f2b3f98d29b38388a0b2eae545b1c03c6db1209a82b0ba412eb074c118afe6373aafb0ccd5aec60e88ae9e95c5ae13f666adeac070ade478c5adb40031ad2b887fac0707d9ac03c689abb93d63ab74272cab658904a9dcb0daa9a9ef92a89c5e09a854886da8249728a7d6ccb2a7b6a8d1a7451c10a6c36e48a6762c30a58c2264a5131d6fa4c972f6a4bc5e18a493f4f9a445f1fca408e3d7a390573ea34944c9a2dc573ea2b5914ca250b03aa1f93924a1227608a0580e3a9fdffdca9f796eda9f665d639f1e214a
  | 8, 7 => 0xd3c2bc15d3803890d3770f2dd303e22ad2ef6187d2ef3c3dd2cc32a8d20732cdd1f2a976d1a4df00d12c9509d0a58c92d0a04b2cd08ef8b3d037d80cd0198869cfa4eee7cfa4cb5dcf2bfc21ce21b05acd221a8ccd087d4bccf611f9ccaea0ebcbf8a2e1cbf453a8cb75a411cb4cccc0caff024acad798a1cacc134fcaa8a944c9eba3e0c8ddcc02c8d4d1d4c88e04d1c871ab81c7bf2e41c7b2b977c666052ec5abd254c541960cc401c7bcc3fbbc62c31a71ffc319c056c28895cfc2838668c24a4dcbc23db30dc1c961a3c1a17268c18d666cc11ea7c2c01f313fbf932072bf6ba5fcbf203be4bf043721be9151c1bd803bb0bd29a123bceb6dddbc493651
  | 8, 8 => 0xeb629153ea1cb7a9e9ece1f0e9c11186e955a311e7ab06f8e7a23e5ee79942e3e7919837e7484ecae682d354e6666fb2e646e807e642a797e60659a2e5b9d19ce5b3348ae5427ecae4fa4eb6e4f1973be4491768e3c899bae2b31bb3e2a438f4e293db94e1daa23be18cd7c5e15a8946e152439de052c65fdfb9ecf3df752a01df333469df14aed6ded08536de745541dd4e61d9dcdb46dbdccf8335dcae7700dc6d9039db9cc1d4da67937eda3bba91d9ce1a0cd980a4dad92f797bd909a4cbd8a178c2d8a058a1d85ec19bd7a55292d76b586dd744e4e4d70629ebd6d9413cd6d774dfd5d1d8d7d5a17579d58cc4afd553ab03d544fd3ed4faffb6d46d5c29
  | 8, 9 => 0xff4ee851fdcbb131fd23babefc566e63fc481500fc278b8cfbfa4a8afbb7c077fba4bd59fb8c9ad2fb7f6cb6fb443382fb10db2cfa8ae9a3f9cf5244f7e6f7f4f6b1a46cf6288c93f60d202bf5b7f4c5f589f083f4ea3e47f4d53b27f3f7ad9df3e99500f3b5d1abf3a764faf3481209f2d80fa1f2d2750bf284aa95f2721ab8f1c13b9ff110d2ecf0ed0e96f0cb414af07ed1b1ef56e089ef463ff4ee40ed3bedd61869ed407379eb9a0147eb9773f1eb937f53
  | 9, 0 => 0xfbb07c3ff1b3c92fc9544dabb2f317faac905a35a31aba409222e77085e9baae823aeeab7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe82eaf1240227957f715d5932113753dcd11f2fca40ebf39420c51f0e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2404c9902020000000000c410190132420808010875099401000000010084101421c42650040000000001882020042059200c0800000006208080000000c410190132420808010871099401001288e1320a20000000000c410100000001882020000000310406404c90820200421c426500400
  | 6, 0 => 0x1882020043194434c00008e10203180001d546081300002386a9a86000017019048c00000f2304098000000000c4101003988aa286000071181210c000000000000008011c26500300002384c82860000000000000040000000620808011462115300000000000000200264c8100c0000e620a2018000000000c4101000b80c8246000065584204c0000e21328018000000000000010032a8c10260000001884048080000000620808001e61081300003b24a0286000075105100c00008c108429800010832100300
  | 6, 1 => 0x1882020005984204c000000000620808009921040300001b28c1026000003984204c00008e13220180000164608130000000000000020071181320c00008c01c409800000000000001003a8c2a106000072115450c00000000062080800001648020200080c420a6000000000000004000000000000801946548130000000000000020000000000004002e0324a180001c42641430000208c420a6000071081028c00000000062080800944609530000238408146000032054420c0000000000000080000000c4101
  | 6, 2 => 0x3988aa286000035184204c00000000062080800126108130000190c21026000047081350c0000ce0a84098000000000c4101001908c1026000046184204c0000ea102051800005c064123000000000188202000000000000400ea10203180000000000000100000000000020046054204c000000000000008000000000001003884ca006000000000310404008c0a86a980000dd610813000003cc21026000042194424c00008c108429800001e65081300000000018820200720d9450c00000000062080800d961081300
  | 6, 3 => 0x3a886a1860000610d8204c00000000062080801183608130000000000000020025584204c00000000000000800d561081300003884c8286000025518204c00000000000000801d44350c300001aa8c1026000075099100c0000e2302641800000000000001000b80c9286000000000420408008231082980001c42040a30000218ca21a6000047081028c000084132801800011c2040630000000001882020000080420808008e1aa6a1800005c064123000038884a1060000000000000040000000000008000000000001
  | 6, 4 => 0x12aca1026000047099100c0000000000000080118610813000000000188202000000000000400000b2401010005c064123000003c8c1026000046054204c000000000840810005c6508130000000000000020073115450c0000e210262980001c460484300000a8c41aa6000047081314c00008e132801800001e61081300002384c828600000000031040400ea13280180001182108530000000000000020075081350c000000000000008000e61081300003884082c6000003918204c00004c908201800011c20416300
  | 6, 5 => 0x1882020003918204c000000000620808019415081300003884ca006000000000310404006a2306a980000000000000100388c09906000071099050c000000000000008011c26440300003aac21026000071081324c00000ab08409800010826500300000002c9004040047081324c000007328409800001546081300003a886a186000010188414c0000e21028a9800011c205153000038884a1060000470d5350c00002ab084098000000000c410100238408aa6000004984204c000000000000008019c15081300
  | 6, 6 => 0x3c8c102600000000000000400ea1020a9800011c20406300001ba8c1026000047081434c000000000620808011c354d430000000001002040000000000004002e03209180001181508130000388c090860000000000000040060b0840980000000000000100228c622a6000047099400c00008e1320a180000c14608130000000c420240400000003104040000000000008001265081300001324a028600000000000000400ca3084098000000000000010001cc21026000065118204c00004a2304a9800000000000001
  | 6, 7 => 0x2384c8806000071181320c0000e21020b1800009921040300002384082c600000000000000400203108298000108265003000000000000002004518c454c00000000000000801c44250830000000000000020004984204c000000000620808000042080202000b80c9286000000000000004008231082980001c42040a300003382a1026000000000310404008e10205180001186108130000000001882020000000000004000000000000801c42050d300
  | 7, 0 => 0x4204000011505880000003008a900000003609520000000ca10240000000c94008000000000840810000026414200000000c80c4000000000000004000000062080800000000000200000000142040000000038408000031086900000006500620000000642284000000108400800000000000000800000585520000000c210240000001843048000000000000008000025095200000000000000200000180288000000000000008000000000001000000000000200000000000080000000000008000046081200
  | 7, 1 => 0xb02a400000000a0388000000308409000000000080102000000b08040000000000000040000004869000000000000002000006ca284000000000000004000032840900000000000a1020000000000002000019420480000000000000100000000000010000000000002000000215080000000000000080000000c0102000000000000400000000000040000000000008000046081200000000301c4000000081038800000030a0b10000000000121020000000000000000000004840800000000000000000460d5200
  | 7, 2 => 0x5028400000000005840800000000000080000038d520000000c222a400000000202880000000000a0810000045108200000002a1a84000000000000008000000000000800000000000000000000000040000016038800000013220100000000000000100000000000020000000000004000000c0a100000006211520000000c22124000000054048800000022a8a1000000016480202000000c8244000000054320800000000000000800001000e200000000100c4000000000000004000002c649000000000108102
  | 7, 3 => 0x20000084214800000000000000800000000000100000641a8400000000000000400000000000080000028c1200000008c10240000000c80488000000200071000000000016102000000000000200001182148000000302841000000031440200000004ca00400000000000000000001906490000000000000020000000028204000000000000400000b00a90000000210402000000000000002000000630480000000000000080000204c120000000000000020000002048800000030a0b100000002540e200
  | 7, 4 => 0x20000000048408000021a051000000041504200000002a08040000000004204080000230409000000000000002000000002c204000000610080000000a80510000000000000020000000000002000000000000800001020310000000460812000000000000004000000000000000003084090000000000000010000000000002000010d0188000000102869000000000000002000000000000200001842048000000000000010000046002200000008c102400000005420480000001a8091000000000000002
  | 7, 5 => 0x210204000001a204800000000000000800001509520000000030244000000002058800000001c0a10000000204122000000000000004000000020040800000a86a90000000000000010000000000004000000000840800000008088100000000000020000000000002000005402880000003086a90000000028062000000040814400000000020040800001b042900000006041620000000c21024000000000420408000000000000800006110d200000000000000000000160388000000000000008000061081200
  | 7, 6 => 0xc082c4000000118204800000002c6090000000000000010000003024400000000e314800000000007080000004350020000000000000020000000000008000000000000800000000000100000c41aa400000000000840800000a88010000000000000000000000004204000004004880000000000000080000000801020000005024400000000000000400000000b081000006150820000000000000000000000000000000000000000800000581420000000000000020000000000004000000005081000003640a200
  | 7, 7 => 0x4082c400000000000000000000324a100000000000000200000000000040000012400800000030242100000001500e200000000b21a400000018420480000000a80b100000006311520000000000000020000018150800000001480100000004544020000000c09904000000019048800000000007081000002541220000000c2102400000000000000800002128410000000000000000000000000004000018841480000000000b0800000000014102000006a82440000000064008000000000050810000010055200
  | 7, 8 => 0xc01440000000d5350800000000000001000000480e200000002a18a4000000000404408000000000000000000581220000000c21aa40000000000504080000000000008000000000001000000000000400000000000040000000000008000061081200000000002c2040000000000004000002c051000000000000000000000000000200000000000000000230409000000000012102000000000000400000000000040000192201000000015014200000008aa284000000000000004000002c031000000000000001
  | 7, 9 => 0x64210400000009905080000000a82a900000000590020000000c41aa400000000000000400003084090000000654812000000000014204000000002840800003108090100000000141020000000000004000000005840800000000b0810000035014200000008c1024000000000000004000001c2a9000000006406200000000002c2040000012050800000021080100000003104020000000ca00440000001842548000000188629000000032014200000006218a40000000000000040000000000008000046095200
  | 7, 10 => 0xc222a40000000000504080000230409000000000806200000000000000200001051008000000132201000000000000001000000302840000001884548000000000000010000000000001000000c824400000000e324800000000000000800000000a102000000a81c40000000003004080000080071000000000000001000006c8a840000000000284080000000000008000000000001000000c80c4000000118354800000000000000800004350c20000000628244000000000000004000000000000800004540e200
  | 7, 11 => 0x4000009425480000001aa0a100000000000000100000000000020000118214800000030a0b10000000605082000000000000004000000000000000002304090000000000000010000000000004000000e05080000000a82a900000000000a102000000000000200000580548000000108201000000000000001000000101440000000000384080000308409000000000000001000008c102400000000a05080000000b0011000000061109200000002a024400000000a1008000000000010810000000000001
  | 7, 12 => 0x400000006008100000001081020000086880400000000042040800000242a90000000150c9200000000d0a8400000000003840800000a80a9000000015040200000000000000400000000000040000230011000000015055200000000000000200000000000000000000000000000036095200000008288040000001850588000000000000008000000000000000004ca00400000011825480000000a88a9000000025414200000000000000400001842048000000000070810000000000001
  | 7, 13 => 0xc2a104000000184204800000002c0a100000000080e200000000b080400000000a10080000001b0409000000000014102000000000000400000000000080000034409000000002806200000000000000200000810288000000000000000000025108200000008c10240000001150488000000000000008000000000002000000000000200000002004080000302641000000000000001000000308040000000c84208000000000600810000063115200000008c10240000000000000080000102031000000000000002
  | 7, 14 => 0xca00c40000001884148000000000000008000046081200000000001c2000000006400800000030860900000000000000100000c082c4000000094254800000023040900000000001210200000071824000000000000004000000000000800000000000000000ca21a400000000000000400000000000080000000000010000064824400000000000000400000000000080000054122000000000000000000004004880000001906490000000008162000000007028400000000000000400000a86a9000000006406200
  | 7, 15 => 0x20000194204800000000000000000000649420000000010a840000000000584000000000000000000003806200000000710240000001850588000000000000008000000000001000008aa2840000000000000040000000000000000015114200000000721a40000000181508000000000000008000002900200000006c12a4000000184204800000030242100000001500e20000000000000020000000000004000030840900000000000000000000c621240000000c505080000000000a081000006210d200
  | 7, 16 => 0x400001aa6a100000000480e200000000000000200000000284080000032091000000065105200000000b0144000000000000004000000084081000000000210200000000000040000000048408000000000000800000000e1020000000202204000000000000400000000000080000600552000000000000002000000e02880000003004a9000000015014200000000b08040000000003004080000000010810000036481200000000000000000000160188000000000000000000020416200
  | 7, 17 => 0x20000000000000000000000000000003104020000000011a84000000194008800000000060081000000000e102000000010020400000000000040000188629000000000000001000000000000400000000384080000000010810000000000001000000102440000000000000040000004641000000000000002000000021020400000000000080000000000008000036412200000000002c200000000000000800000a86090000000610952000000000000002000000000000400003086a9000000000000001
  | 7, 18 => 0x64210400000005420480000000a82a900000000590020000000c41aa40000001183548000000108429000000061081200000000a0aa400000018c41480000000a886900000004608120000000000242040000000000000000001c80100000000000000100000000142040000000000004000000005081000001504020000000000000000000000000008000023040900000002641420000000c01aa400000000000000400000000000080000320c9200000000000000200000120508000000000808810000000000001
  | 7, 19 => 0x242040000184434800000000000001000000641220000000000000040000000050408000001c0b1000000000000001000000100c400000010541080000000000a08100000000000010000000000002000000000000400000000000100000460812000000000180204000018420480000000a805100000000000000100000000000020000115050800000021a8610000000250c8200000000000000200000941508000000000000008000000080102000008c10240000000c1048800000031a0b1000000061081200
  | 7, 20 => 0x8c102400000000201880000001b205100000000000000100000031a84000000000050408000030a0b100000000000000100000409a840000000000000040000000000008000046081200000002c00440000000060488000000000808810000020412200000006400c400000000000000400001026410000000324142000000000014204000000202880000000000000080000000000010000086a18400000001243480000000000b08100000610c120000000c2212400000018105880000000a8091000000061081200
  | 7, 21 => 0x4080c4000000000000008000000009081000000001410200000000142040000109420800000000000000800000000000100000c021a400000010510080000000000000080000610812000000000100204000011800880000002304a900000000000e1000000000000002000000000840800000000b08100000650812000000000210204000000005840800000044a90000000151002000000000000002000000a350800000030840900000002650020000000011aa400000000a0488000000190051000000000014102
  | 7, 22 => 0x508040000000c41008000000000000010000000806200000000000000400000020588000000000090810000003814200000002001c40000000004204080000190649000000000000001000000000000400001813208000000000000010000035100200000000308040000000000000080000014031000000004900200000004081440000000000000080000190801000000000000001000000d0a84000000000000004000030840900000001501620000000c622a40000000000000080000000090810000000000001
  | 7, 23 => 0x4a8144000000000300408000030840900000006510d200000000b1a8400000000000000800000000000080000028d520000000002102040000000000008000000009081000000581220000000ca10a40000000000000040000000000010000002806200000000b1904000000000000008000012a031000000025481200000000001c204000000003840800000000000080000000000010000000000002000000000000400000320310000000018d5200000004c8804000000081354800000000040081000000080e200
  | 7, 24 => 0xc421a400000019401880000000000000080000060542000000000004204000019443480000000148010000000610c1200000004a12a4000000002314800000000000000800000000000000000c21824000000184204800000032a09100000000640620000000000000040000118214800000000000000000000000000100000c420a40000000000000080000328409000000042100200000006c1024000000006400800000000000000800006041620000000000000040000000000004000023040900000000600a200
  | 7, 25 => 0xb014400000018c454800000032840900000000000000100000010a8400000000e100800000012a80100000004341420000000c421a4000000000000004000000c071000000000000001000004081c400000010840080000000000000080000614162000000000000002000005405080000001aa801000000000000001000000002c204000001601880000001020b1000000000080102000000001420400000192508000000014801000000036095200000000002c20000000004204080000000000010000000000000
  | 7, 26 => 0x4208040000000c41008000000308409000000065002200000006218a40000000d8254800000000000001000000000000100000000000020000000000000000002c6a9000000002814200000008c1024000000000000008000003209100000000580620000000c222a400000009405080000003086a90000000354d4200000000001c2000000194434800000001407100000002644020000000000000020000000000008000002c20100000000181420000000c422a400000000000000400000000a0810000000000000
  | 7, 27 => 0x8c102400000000000000800002000710000000008552000000000000002000000000000000000a82a90000000059002000000064192400000000a31480000003106a900000000000000000000c210240000001950288000000000000010000000000001000000000000200000000484080000000000008000000000001000000102440000000000000040000230429000000060508200000008c1024000000118204800000000c6290000000204c520000000090284000000040048800000012a0b1000000016015200
  | 7, 28 => 0xc221a40000000d5350800000000000001000000000e102000000000000200000160388000000000000008000041504200000008c102400000000000000400000a80510000000000000000000000000002000001904880000000000000080000000000010000000000002000000000000800000a82010000000009152000000000000004000018420480000000000000100000000000010000000000000000005420480000000000b08100000210852000000086a1840000000000000040000000070800000000000001
  | 7, 29 => 0x18445480000000000000100000350402000000000000004000018443480000000000000100000000000020000020024400000000000000400003108a90000000000000010000003024400000000000000000001902010000000000000010000040824400000005442080000003084a900000000000000100000c2a104000000000000004000002c0a10000000000c4101000000d10240000000c540080000002304090000000000c01020000001192400000005800880000003020b1000000061081200
  | 7, 30 => 0x20000181210800000000060081000001500e200000008a814400000000000000000000342a100000000000a1020000084a10400000000005040800000000000000000454062000000040a2a400000000a154800000020a2010000000460d5200000000b18a400000000000000400000a8801000000000000001000000001c204000000000000400000302a1000000000000001000000001c204000011825480000000000b080000000185520000000050244000000081154800000000062080800006540e200
  | 7, 31 => 0x5080400000001a32080000000000000080000000000020000000000002000009803880000000248010000000000000000000000000002000000000000400000000508100000000000010000000000000000000000000400000000a08100000000000010000003192400000011545080000001b2051000000061081200000002a02c4000000081324800000000c0a900000002041520000000c0990400000000000000800003188a90000000018402000000000100204000018031480000000b00a9000000000000001
  | 7, 32 => 0x400000d5350800000000000001000003544020000000070244000000000000004000000000001000006510d200000000000000000000000000040000000000000000000000001000000308040000000000000040000000000008000000000000000000000000400000000084080000308409000000040055200000000002820400000000000000000000000008000000000001000004208040000001944248000000192051000000006406200000000502a4000000118204800000030a0b100000000080e200
  | 7, 33 => 0x12102000000002c204000001604880000003084a900000000000000200000001882020000000000008000012a2010000000000000010000000014204000000e350800000022a801000000000014102
  | 8, 0 => 0x2000000000000400000000000080000000141000000000000000000000000000400000002a08000000000000020000000000002000000000000400000000000080000000000000000000000004000000000000400000000a080000000000e1020000000014204000000000840000000000000100000000000020000000000000000000000000800000000a080000000004010000000000000000000000008408000000000001000000000000100000002082000000000100400000000000001000000000a100
  | 8, 1 => 0x1c20000000000000080000000000000000000012100000000002c200000000004840000000000a880000000000e1000000000102200000000000000800000000000080000000541000000000000002000000045440000000000000100000000c410000000000a820000000000000040000000000010000000000002000000001c20400000000000040000000408800000000000002000000000000200000004004000000000608800000000016102000000010a2000000000354400000000000000800000000e100
  | 8, 2 => 0x2420000000003544000000000860800000000000002000000002820000000000000040000000090810000000000002000000021a200000000000000400000008408000000000411000000000000002000000000000000000000b080000000000000200000000a820000000001004000000000050800000000000002000000002c2040000000000000000000000001000000001410000000000242000000000050408000000020080000000000e100000000001420000000000184000000000408800000000104100
  | 8, 3 => 0x20000000048400000000000001000000001610000000001882000000000000008000000007080000000000000200000000000040000000058400000000003080000000000000100000000000020000000304400000000064080000000000e1000000000182200000000000840000000000a08000000000000020000000004200000000042040000000000000100000000000010000000000002000000000000800000002a0800000000105100000000008020000000000484080000000070810000000100100
  | 8, 4 => 0x40000000000008000000006100000000000000200000002044000000000000010000000109100000000001c200000000000000000000000a08000000000000020000000000000000000000000800000000a0810000000000000000000000000200000000284000000000000010000000000002000000012a200000000000000000000000000100000001081000000000004200000000020440000000000b0800000000114100000000002a20000000000000040000000000010000000000001
  | 8, 5 => 0x4000000015440000000000708000000000411000000000004200000000021440000000000308000000000811000000000000004000000000840000000000000080000000c91000000000024204000000015040000000000000080000000000010000000000002000000032040000000000a88000000000141000000000000000000000002840000000008a08000000000000020000000000000000000000000800000002008000000000d410000000000a820000000000000080000000628800000000000002
  | 8, 6 => 0x24200000000040440000000000308000000001001000000000102200000000002840000000000b080000000000e100000000001c20000000000000040000000010800000000000001000000000000400000004204080000000000010000000109100000000001420400000001504000000000000010000000115100000000002420000000002104000000000620800000000100100000000001c204000000000000000000004a08000000001151000000000014200000000000840000000000908000000000c8100
  | 8, 7 => 0x8408000000005080000000000000200000000aa200000000005840000000000a0810000000000001000000000000000000000000080000000010810000000000002000000000000400000000284000000000000008000000014100000000000c20000000002144000000000000008000000081100000000001c20400000001004000000000000010000000000002000000001420000000000084000000000090800000000104100000000000c20000000002044000000000000010000000054100
  | 8, 8 => 0x200200000000001840000000004088000000000000010000000000004000000004840800000006a880000000000000000000002002000000000150400000000082880000000000000200000000000020000000000008000000005080000000010010000000000000020000000008400000000064880000000000e100000000021820000000004204000000000628800000000000002000000010020400000000284080000000000010000000000002000000000000000000000000000000000050810000000041100
  | 8, 9 => 0x2c204000000001840000000002a88000000000141000000000102200000000000000800000004a88000000000161020000000000002000000021040000000000b08000000000000020000000000004000000005440000000000a080000000000000000000000242000000000058400000000064080000000000e1000000000202200000000000000400000000508000000000161000000000000004000000001840000000000a0810000000000001000000018220000000000000040000000000008000000100100
  | 8, 10 => 0x200200000000000000400000000000100000000000010000000000004000000000000800000000b080000000000000200000000000020000000150400000000001080000000001610000000000802000000000304400000000040880000000000000100000001a820000000000000080000000628800000000000000000000000420000000000000080000000000010000000000001000000020020000000000000000000000050800000000000001000000000000400000000000040000000090810000000114100
  | 8, 11 => 0x100000000000010000000024200000000003840000000000308000000000811000000000212200000000002840000000008688000000000541000000000000000000000021040000000000b0800000000094100000000000c200000000000000800000004088000000000000020000000024200000000000000800000000000080000000000020000000000002000000015440000000000000080000000401000000000000002000000000840800000000b08000000000c9100
  | 8, 12 => 0x1022000000000000004000000000001000000000e1000000000080200000000021440000000000b0810000000002102000000000000400000004004000000000090800000000002100000000008020000000000000080000000000000000000014100000000000000000000001504000000000000008000000040100000000000c2000000000404400000000064880000000000a100000000000000200000004104000000000050800000000012100000000001c20000000000000040000000000000000000000001
  | 8, 13 => 0x200000003204000000000070800000000040100000000000c200000000000000400000004088000000000000000000000000004000000005040000000000000080000000d5100000000002c2000000000000008000000020080000000005410000000001aa20000000000000080000000000010000000016100000000000000200000000284000000000000008000000000002000000002c200000000000000000000004a080000000010010000000002102000000000000008000000003080000000000a102
  | 8, 14 => 0x20020000000004544000000000000010000000012100000000018820000000000000000000000000008000000040100000000002c200000000000000400000000708100000000000020000000004200000000000000800000000000000000000000020000000228200000000000000400000000b081000000000e10200000000282000000000000004000000007080000000000000100000000042000000000000008000000000000000000001210000000000a820000000000284000000000070800000000000000
  | 8, 15 => 0xa8200000000000000400000002a08000000000c9100000000000000400000000584000000000000008000000000002000000000c2000000000204400000000000000000000000e1000000000000000000000015040000000008008000000000811000000000028204000000000000000000000508100000000541000000000000004000000001840000000000000100000000000000000000000002000000000000400000006a0800000000002102000000000000400000000000080000000000010000000095100
  | 8, 16 => 0x2122000000000100400000000009080000000000000200000000000020000000038400000000000001000000008410000000000822000000000048400000000009080000000009410000000000000040000000028400000000009080000000009510000000000000040000000028400000000000000000000001410200000000aa20000000004144000000000000010000000002100000000000000200000000284000000000030800000000000002000000010220000000000504080000000000010000000104100
  | 8, 17 => 0xc200000000030440000000000a08000000000021000000000102200000000043440000000006a080000000000000200000000a8200000000000000400000000000080000000c510000000002022000000000400400000000086080000000000a1000000000014200000000010040000000008a880000000001610200000000a82000000000414400000000009081000000000000200000002002000000000018400000000040880000000010d100000000021820000000000484080000000600810000000000002
  | 8, 18 => 0x20000000000004000000009080000000000a1020000000000004000000000000400000000b080000000000e100000000001c2000000000000008000000000001000000001410000000000000040000000254400000000003080000000010d1000000000004204000000000000800000000000100000000000010000000000004000000005440000000000000000000000541000000000024200000000005840000000006408000000000000020000000000002000000021440000000000b0800000000000001
  | 8, 19 => 0x1000000000c20000000003504000000000628800000000006100000000018a20000000002044000000000070800000000000002000000002420000000000584000000000000010000000101102
  | 9, 0 => 0x400000000000000000000000010000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_352 : ∀ i, 352 ≤ i → i < 365 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 352 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 365 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352)))))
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
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1233 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 1232 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1233 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752)))) (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832))) (range_split (range_split z7_848 z7_864) (range_split z7_880 (range_split z7_896 z7_912))))) (range_split (range_split (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072)))) (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 (range_split z7_1216 z7_1232)))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 662 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 662 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 41 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 41 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340246011413829582648315537532435562496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100870__k11_aux

theorem PEqualNP.Outside.V_meta_100870__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246011413829582648315537532435562496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246011413829582648315537532435562496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100870__k11_aux.upper, PEqualNP.Outside.V_meta_100870__k11_aux.lower⟩
