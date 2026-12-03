import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_131951__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0x1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f5a5f
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xf033f033f033f033f033f033f033f033f033f033f033f033f033f033f033f033
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b5a1b
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x9b9b9b9b1b1b1b1b9b9b9b9b1b1b1b1b9b9b9b9b1b1b1b1b9b9b9b9b1b1b1b1b
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfa5ffa5f5a5f5a5ffa5ffa5f5a5f5a5ffa5ffa5f5a5f5a5ffa5ffa5f5a5f5a5f
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfa9bfa9b5a1b5a1bfa9bfa9b5a1b5a1bfa9bfa9b5a1b5a1bfa9bfa9b5a1b5a1b
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff9bfa9b5f1b5a1bff9bfa9b5f1b5a1bff9bfa9b5f1b5a1bff9bfa9b5f1b5a1b
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(2, 0), (5, 1), (2, 3), (7, 3), (5, 4), (6, 4)]
def r1sG : List Nat := [2, 5, 2, 7, 5, 6]
def r2sG : List Nat := [0, 1, 3, 3, 4, 4]
def mpG : Nat := 0x3f
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944c4420860b9c4280c842da32b1283130f0b54efe3
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xee55f0330fccaaa0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2a27793ab1d30d166883
  | 4, 0, 0 => 0x1513
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe5e9216d69a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3b1c333cc380
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_13
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (5, 4), (8, 9), (8, 12), (13, 9), (13, 12)]
def r1sG : List Nat := [8, 5, 5, 8, 8, 13, 13]
def r2sG : List Nat := [0, 1, 4, 9, 12, 9, 12]
def mpG : Nat := 0x7f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f8960cc0d4322b11a3fc52530
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcf330c0c33008888303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4c9b34e326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x37fcde7319
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fca9e152b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_13 == dom_13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (6, 4), (6, 14), (8, 12), (10, 14)]
def r1sG : List Nat := [2, 8, 6, 6, 8, 10]
def r2sG : List Nat := [0, 0, 4, 14, 12, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3232d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (5, 1), (2, 3), (7, 3), (5, 4), (6, 4), (6, 14), (8, 9), (8, 12), (13, 9), (10, 11), (10, 14), (15, 11), (13, 12), (15, 14)]
def r1sG : List Nat := [2, 8, 5, 2, 7, 5, 6, 6, 8, 8, 13, 10, 10, 15, 13, 15]
def r2sG : List Nat := [0, 0, 1, 3, 3, 4, 4, 14, 9, 12, 9, 11, 14, 11, 12, 14]
def mpG : Nat := 0xffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3eeed1f
  | 4, 0 => 0xada95c95a05cdb588d41469a78fe133b6d261a8d59359c2e2e074ee3
  | 5, 0 => 0xe9dc3f85db2daeb8d5ebc1269a7ddb10251558931d130050
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc55550f0fffaaf0f0ffeef0a0aaaa
  | 0, 1 => 0xfafa00551111eeeeff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x4170447054370b4830a4890548765424304
  | 5, 0, 0 => 0x839040870540837648370558c3705043704
  | 6, 0, 0 => 0x83704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb8d91bcb1b0bff36e4f4ffffe434e434
  | 0, 1 => 0xe4f400c90302fcfdff02
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb898d2e32d1fff9cd2e0ff9cd2802d1c
  | 0, 1 => 0xfffc00634263bd9cff80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
  | 4 => 16
  | 5 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc2bca412b3874308af0b6c25abffb46ba8b59c1ea6bdc6d99b1aedc69a070b5194c51dbf8d022fb180d7527a7b9564e868d8224367e42cfb57e3d3b01a53bb74
  | 5, 0 => 0xfd8d7772ef2c2d88cb5d2961c43dd8e272cf6ba861952de657e3d3b040208292366ccbf5365e6ce42c89b5bf28b5d96322bb940816bd3049129291b90fdaabe90c3cc1b207006be5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x811020a100061020210241100000010000202100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x7226302604543210
  | 5, 0 => 0x111811121888188281
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 2 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (5, 1), (2, 3), (7, 3), (5, 4), (6, 4), (7, 39), (34, 32), (37, 33), (34, 35), (37, 36), (38, 36), (37, 39), (38, 39)]
def r1sG : List Nat := [2, 5, 2, 7, 5, 6, 7, 34, 37, 34, 37, 38, 37, 38]
def r2sG : List Nat := [0, 1, 3, 3, 4, 4, 39, 32, 33, 35, 36, 36, 39, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69eaee0345755965
  | 4, 0 => 0xfbf8623cf6c07d10f027716eeb0a78f0ea1d2f46e7213d63e1c9923ddb6b3943cbccc97ecb872bd7c7fb9ddec5a79aa887ebf7b47cde2aef79a08b4f6d592d15586896512ffd691d2bf217322a11f634192ff349
  | 5, 0 => 0xc694e452c4a547d2ba6e77ceb6f5a4a5a7119739a25e47989b5b931992bf07eb8fe2317a8ac538fc661cc8033bfcf2ea195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5f0000005fff00000000cc000000cca8000000a85500000055f0000000f0cc00000044aa000000aa
  | 0, 1 => 0xff0000000fa0000000a0fc000000fcc0000000c0ff00000055ee000000ee8800000088e0000000e0
  | 0, 2 => 0xfa000000fa0a0000000aff0000003333000000330f0000000ff5000000f5
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x411988203
  | 4, 0, 0 => 0x302514314144314714988a04308724794114340a04788a04588a34315c94335804588a04309494320a04314074308a44
  | 4, 0, 1 => 0x988124301d24354ae4315c34340a34
  | 5, 0, 0 => 0x3140e4308ac0299a2281406282280308124308a07280c228d0c22822a6a88a05308a01a98450494c25140a6114095
  | 6, 0, 0 => 0x308a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa97f80abb555aaa97d7aaa9555a
  | 0, 1 => 0xfe1555afffe868fe97fff0123d7a
  | 0, 2 => 0xf5e8000fe495120a17fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3efffc0c93324c32c7c70c90334e
  | 0, 1 => 0xff3f040f9f3040ffc734ec933040
  | 0, 2 => 0xfdf830effccdb30e3fcf1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 25
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfad95aa6edf04ad9eaf54d3adf3f491ac12d48f3b18e0946a1a9fbda9b64791399c59cf695f3f7ba8e460dcc8bc539667ea6ce1f7be12bfa76e5fe7b7379ba59702b27da6ec2c0b3630cbc9351c156e14504d59a3d9f30b02ffabb1e1e5b4ca90a789a53
  | 5, 0 => 0xbac9b47ca7717904a58940fe76e5fe7b717e631c708f56695e2627a44bb5933c3e9727f5385d57c42b6625b42b3eec7d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1000610002100411000000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5318b0162d84b8d1048
  | 5, 0 => 0x249249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(8, 0), (5, 1), (5, 4), (8, 9), (8, 12), (13, 9), (13, 12), (13, 45), (40, 32), (37, 33), (37, 36), (37, 45), (40, 41), (40, 44)]
def r1sG : List Nat := [8, 5, 5, 8, 8, 13, 13, 13, 40, 37, 37, 37, 40, 40]
def r2sG : List Nat := [0, 1, 4, 9, 12, 9, 12, 45, 32, 33, 36, 45, 41, 44]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca6bb188b06232e4
  | 4, 0 => 0xbbebc898a4f262658bd349dd8325b32f5d45a58f564318464623bc333708a55a0a4382de
  | 5, 0 => 0xddb0cf78b229b2e980b37b3d8009a0d86d6501a25044673d111e74520d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc000044473000000330044440000444730000001100c0c00000c0c33000000030088880000888830300000303
  | 0, 1 => 0x80800000808333300000303cc880000cc8a20000002200cccc000000cc03300000033cccc0000000222000002220
  | 0, 2 => 0xccc00000ccc323200003232
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830988203
  | 4, 0, 0 => 0x49a0f47186144b46c4498a044840a459861458c2a4498684398654
  | 5, 0, 0 => 0x49a030aa4c30b140918548930c2a5024c1022626185526185ea930c205
  | 6, 0, 0 => 0x498614
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc671f9c4671193b9b1193b9b119
  | 0, 1 => 0x3b9bf19fffc0e0fc18e06fc00ee6
  | 0, 2 => 0xfffcee6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff578f895578d0b3538a86aa932b
  | 0, 1 => 0x2203fabebe98a8fe1c707fe018a8
  | 0, 2 => 0xf3f3efe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 13
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xea773f6ab55469d290d2d75085cd98276fd065af5c81ec143acbca9337e188d5346b5c7224930f3a1b2bb570081c4f3a07dd3bd5
  | 5, 0 => 0x9877aea990d2d7508c23bb307fefc1c26f5bcf954800e4e8376cf2bb2b4b11831ab71f56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1008510006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3fe3824
  | 5, 0 => 0x3ffff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (5, 1), (2, 3), (7, 3), (5, 4), (6, 4), (6, 14), (7, 39), (8, 9), (8, 12), (13, 9), (10, 11), (10, 14), (15, 11), (13, 12), (13, 45), (15, 14), (15, 47), (34, 32), (40, 32), (37, 33), (34, 35), (37, 36), (38, 36), (37, 39), (37, 45), (38, 39), (38, 46), (40, 41), (40, 44), (42, 43), (42, 46)]
def r1sG : List Nat := [2, 8, 5, 2, 7, 5, 6, 6, 7, 8, 8, 13, 10, 10, 15, 13, 13, 15, 15, 34, 40, 37, 34, 37, 38, 37, 37, 38, 38, 40, 40, 42, 42]
def r2sG : List Nat := [0, 0, 1, 3, 3, 4, 4, 14, 39, 9, 12, 9, 11, 14, 11, 12, 45, 14, 47, 32, 32, 33, 35, 36, 36, 39, 45, 39, 46, 41, 44, 43, 46]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 113
  | 5 => 931
  | 6 => 1161
  | 7 => 290
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x50a48b36
  | 3, 0 => 0xde04f53383fa7de967f0dcfc47350e0140f9efe0322952e811ae2a710ddaf4e9
  | 4, 0 => 0x887caa628845841a869019ff855ad0bc8518df41849643bc82703401825807ff81fb196581e09f637e49554c7d9315867b93b0f37ae65b627aa7f2af75df966f6eefe60e6a788dfa6a6830b363f9b7d05a5bad3359fc635a59c381665746bf0154e6a9dd537692f64ef7fea14d137ece4af8314a46d860ad451ed14e4344a57242563d413c094ed1398c2335360b6b33355dc88b350878f03331e7a82f29a1042e9079592dfe9add2de22c7928fa7c372494231f221d2bf12168a0be1f1f1fc91c794bef17bc5cdf1796b8520cd120e10b00c7820afeb3cd0a108d99099744780949ab99083ead3c05ee850a032dd21502fcbd2902038f1b010ad54d0029742d
  | 4, 1 => 0xfd32cf0cfcfc229afabde6ddf88f49abf4a8c824f332f223f315d40cf1400e13eea82d95edf5e557ecd93974e99f5d0be93ee490e8b0f86de7ec745bdeafcb37de167cbcdb10b418da1940d0d75919aad670f4ebd2624238cc49f1a8c6f139d7c685ba1ec3c843edc3a36ff3c28f7de1bb60f421b82e5b43b1332342ac94f9c7a8f1d71ba72595fda6480b57a2f13c8ca1918f96a057bba89f0e946e9bfee7d09bcca1c49aed5cb195b687819129afc3909ef812906e2a458fc3ed6e8b86e91a8a96de4b
  | 5, 0 => 0x1015429a0ff1cd100fa708510f6d377e0ee9d37c0ee41c260ee3ccc80ecba0c60e76babc0e6eb22c0e44e3c10e271c3a0e1d1e090e0fd6dd0e0707670d61097f0cf320150cf080f10cd226d50c387eff0c36b6100bf65e8c0b80a1c80b3dd9ca0b0b07580add5ef30a892bec0a7b19d20a272d1609f9552c097ee7cd0978494109686994095c96ac09310e0308db2df608d6b9810864cbe60846c55f084212810829cc4c07e1ffe807d29db5078de1cf0779d1eb074f4f8307226302071d3be406ccd6fd0624ec6805b41ffc056c3ea40529ddef0432f78e04328022040fd94a035fdc7c03354d1303127a1902f4307202d19c680256f51001f68b8e01dd2b9f
  | 5, 1 => 0x1f1d679f1f161a171e3259031e0213c31d92308d1cb5bb411c9c8a891c71cf551c3ebf991c3786351be510a31afd7b021af286ee1acd20a11ac8375a1aba96981a7eaef31a7bf9501a6894871a57e43719bc497d195cd9ec1957593418c10cb2185b85bb18290f8817df380d172fc272172eb81e172dfb4f170e1ebf16f56df516ed0f701684170d16826d14163beb79163312ce1581f69415502ca9151356cd14f0432914ca51e014bf28ca14b8f6dd148032311477554b1412602913fa6d2f139df8e7138b4c4c133a892c130e94ac130ae7cf12cc991c127d961d1277b757120e226511dbd1d5119eed731153d36a10e7f5cd10bfcdee103ab46e101742e5
  | 5, 2 => 0x31af5dfe310b11c5306993132f8bf5b12f675a972f3e32042ee930052ea9b9ac2e9d06972e741f082d839eef2d7ccf962cfec02a2ccb546f2c49addb2c358ff02c1477fc2bf6f36c2bb017d32b9e15122b9c41752b822d352b40d1082b0367d12adb38fc2aa4fb9f29d61ddd2966c008294915fa2928f57028da9b9328d69448289c5bd728763b6a285ccb3c285539f227a228412760f57826d7c72225ef35b525e2745a259d7a83259cb7df2599aa03255dcc9024ce4da423faa9d423624371234e09a522e529212273dcf4220d617521d9582e21c6fc022194713b216c356c2149a36f210b31f320d1b13120c74b6820589d64205711c81fee8c891fadaefb
  | 5, 3 => 0x410563de4102565d4098cd1b405f1c2d404183424000e3303fc0df403fb0a4863f63041e3e9cb4c13e87ef7b3e47d47b3e2c55fa3de831f43dd930b13dc445fd3da9cbde3d253fc43ce9ed163c71a8673bd0e1703baf54193b7baa103b1dcdd23aff79e13aeb98dd3abb4dca3a40e8b339d7635e39b41dbe391743d238e9780938ab2e2f3850ecf138121552380ec5373802acf637d7dce137b2d3c3376da89236ec58e136c4a94936bf841d3671769d35d9ee8935d11bec35af75a93551a27b34aa543b344a4a503437869434338de33409ceae33f3fa4333f0919833b76f7932cbe4ce32b092ed325fcb13323015c8322781d13212d26431ebf31831c61891
  | 5, 4 => 0x50dd7942507257ef503bdcb450301e9b501708ba500d447f500ada184fb90f6a4fb1a4e84fada7394f89cc914edaecb74e22a4844da88a704d99b6b04d83e6f34d59560e4d3e60114cf642324cd5a8d34cd495444c2b4a1d4c256e204bfc22cd4ba512554b8e2b134b24b39e4b0c627a4acc91f54a86b2de4a1f79a54a1724e5499b460b4986499d4966d698492cf8b748e6d4644879b2fe4859ccee48031a8f47d6d73847d5ac79471b5d7e46cc3a9d462aaf8e45e1632d45b9572445b21eb6458ba7ac4585a2c04564ccd14559824d455823e54534c192451ff08544a1f40a44444a6243eea64e43ce917b4304b8a0428ffc884262beaf4256d1bb422bc67c
  | 5, 5 => 0x62eacd5362e48db262c64a3e62c4f5fc627e1a636239d61a60e14f3e60b67e7860af964160ac91965fba48f25fa496d85f9eeab35f443dfa5f144ed25e63e5eb5e495eb15e0edcff5dcf9a145d6c700f5cfd1d7d5cbeb56e5c9ddee35c806c895c6b23145c6aba6f5b72302b5b2556a45a890adc5a09111559c233e859bf22255941df84592ee0fe5927af0758530afb58175ad757743ea9570e514256d580b456ba42075660c396562d838f560e5f8255eb4a5d55286d7154dda42b548dbe9d5453fcb1543a624053d169dd53a924ff5380659e5362c6895327fc48530a1285520649ad51cb7d9251a8974d51a5ace4519e3fb95177c980510c4ba750ea1f2b
  | 5, 6 => 0x779fc6057747032576c614ed76b0c3107698ba787683683675c86d4475b27d5775874d837521af9674682a597465e99c744f798f73d5fc1672cf46c172a3952072753953725cf89e7176de2d713d3bf270e557e67063a8ee6ffde5bd6f7fceac6eb032e86db6e5e36d9f66f56d9e99026d4bd8aa6cb3e2f56ca7f1196c7d78396c3900b16c22bfce6b3bc00c6b24ee766a8a15836a03972769ff10a869fb765669995e48697e957d696ce2776947f5e768eb67e26894d7e3686329926850baa16809f99c680949bc67f69af067bfb92a67844cdf6780c557675219cc6751aa92668cd9976659f8416542219864f12b1863fadbc763c7786563bc5b4c6393c5b7
  | 5, 7 => 0x88f74911887d7a848848fffe8765c9cd8732520a8711e7ee86ed12d186db470f86d3d5bb860c6f7585ece5d885c5556485acc1db855156a58531437485242a088502e27284bd6b79849d25588455c0b48419d6bd8399f02283912fec838afa9982d8fa7c82949a568217833881feb06081aaf430818644a6816e7ef88154b56e8142a452811be44b80b7ac618048ae408020d8f07fdba5527f8532b27e7b4b727e715e797e347a177e2157027cfdf7567ce4fb997caf65bd7caccf897c8759b47c277b607c1a8e5b7bdb0eaa7b79a8ca7b26b2537ae77a997a9c940b7a697e1e7a4813b179befb37794e14ea7937fa7e78944f70782a48c377d058ed77acfb48
  | 5, 8 => 0x995b4fcb98f388cb98b2db8e9859a0939821910697d7005e97d65dac978b64f9977a94269748e97796f89969968f3254965f847996441c7b95dea29e955c0cc39547dd5f9422d38493cd489e93cb200d93831eb4936be173934351979333fa2392c28bdf9228e13691e3be7791db116d917484d39129afc391082d0390cab29d90ca6a2b90bb590f9038d4218ff7d0158fc3ed6e8fa16adc8f817fc18f47806f8f4244ce8f0969988e3771fb8e333d298e12cccd8dcedd008d8cc62b8d7e8e118d5cd80c8d0e49158c8dab7b8c8352068b8e72528b6ff7548af559758ad8f0648ab23e8c8a9dbfe78a5548b18a044f0389b8f8cf8953cf128949759d89367a7a
  | 5, 9 => 0xaddc3985add307e3ad88b5d9ad4ccb17ad2e59bfad23cad4ac520a3babc98b4eab127c0daa992b7aaa99039daa7f1340aa78921baa52a322aa197cc3a9a3eafba99e48f7a99d862aa996255ba9069dbea8baa005a896d0d5a834c53ca740e934a6cbe84da67a8be9a60835a4a4a451dba42ff5a6a406273ba34d7977a31362bea2ed1c72a27de15aa21f82b1a1fb6305a1f7f98aa1ac6518a19e2cfea0d8a906a0cc4ad2a0139d0ea00fd8729fb96a729f6fef179f62dc639f60e85c9f201bf79ed08dea9e888cae9e7e4be59e7dc5d89e77bb719df62bff9dd0d3d09db9d8839d02ae579c412cdd9c2182559be0a5be9b5ca7529af8552b9aa84f9999c90ebd
  | 5, 10 => 0xbe3c6e47be108a12be05c1d5bd960110bd0e88edbcf9dc1ebbf101d9bbc89e42bbc78618bb9d39cbbb8e1b65bb736b60bb6aa95fbb1a0bc8bb041220ba7233a4ba55c540b9e4f2bcb997e927b96a21e8b9653dafb913808bb9108581b9041d5fb8deb5d5b8d90734b8d8770cb85c246ab8398ef7b7c2a379b7956681b71fd69bb71c3f82b622fa1eb5a4d96cb577d4d1b5615e86b5572ac4b50b4e7bb4fa4e18b4ef5992b4d6a8c8b4968dc8b29d8d15b287dafbb24ee3c8b249ad4eb1b57d29b19ccc5fb16c871fb14b7a55b1487811b13de34cb0d7a25ab0641e1fafb00481af781b3baf1e4dabaeff8492aed047e8aead08a3ae8a8ec2ae32aab6adfc46a3
  | 5, 11 => 0xd22aa9e2d1ff4581d1dac996d1997859d196c956d11a9b6ed0814cf3cff40d37cfdcc9b6cf9c8dd9cf9098d1cf80de1ecef60aadcec1e1d5ce6af60ecdc69bf9cd99b756cd4522e5ccf24507ccba30cecc81b72ecc56bc68cc49f1a8cc2490b0cc0ba68fcc085308cb8ddb26cb18da3fcb0f6773cacbe0e1ca65107eca534ad4ca3ca0aec9cfe914c992aa21c9908e6fc924d60bc8d56905c81a36dfc7a29b81c6f139d7c6c2867ac5ffbbfcc509cee2c505748bc4cd126fc4ace77bc49cdf90c47087f8c413b2e8c409cb4dc4065c64c3243b7cc2ce0233c280d701c27f03fac2147488c1dbe4a7c1c35c05c0e742f2c0cfeee4bfa5806fbf2ade42bea2083e
  | 5, 12 => 0xe4ef0e4ee3dcda5ae3c7deb9e3ba57c8e3ae6312e3adf6c0e39ee5d0e39a91f7e38cd170e32382c6e31c1844e30b4a94e2f6aa66e2a139b9e28ed75ce25698ece21cda27e21c9f95e125855ce0f610f0e06b88bae060b58ee0401c2fdf686871df144f78def16cc9deeb7fcede4ad615de45543dde2330caddf3eefeddbe59a8dd82eb2add05b967dcf0bcf9dbdfa8a0dba9b4c7da500127d9be8b32d9b82e0dd980c6b5d93346ffd8cf402dd8c5fc1ad8713c1ed81bd0ecd7f5a269d7db6425d79528b6d71d46a2d70a9cc1d6026f1bd5b917b4d569fccbd530434dd46e0d21d4454fecd3bb295cd35d105fd31b17e2d30f2f6dd2f24b3ad27f3b4bd27a886d
  | 5, 13 => 0xf591c794f5678d60f4f0fb12f488e261f4699252f43b86e3f3d6f90ff3ab45a2f2d61301f25ae208f2138debf15c66dcf0eb4d58f0adadb7f06d5097f033403ff03191faf02f7cc6efacb865ef9a1894ef6e8720ef5f733bef1e2b1fef083a18eeac70a8eea9a09ceea21733edf37e38eddd8061edb170efed1d9f0dececf415ecac52e0ec72dbfcec45d761ebfa5b73ebc850a8ebc5012ceb499973eb28e89aeae9b0ebeab6e3a6ea4177fdea3d2f63ea1a61d8ea06a8f3e98061d4e952667de8d03897e8b01affe77d073de766cf93e75751f6e7130469e6cccc8ae67485e1e66ffc21e653f08ee61d868fe60a2784e5ce87f9e5b5006be591c219e57b4df8
  | 5, 14 => 0xffd7ecf4ff355c01fe6116eafe290784fd9ff3e1fd810b57fd698404fd3bcc1efd2a4323fd12ee0cfcf395e3fcc48a44fcb26943fc8a108efc679dbcfbe7d3eafb5ddce2faff8ef8fa8738f1fa197525f9d0f042f8fbcc90f86222d9f8607c5bf8246e41f81b2d75f7d62d11f7a36ebbf7915d9ff75d016bf6a292b8f691db94f66767c6f64e8573f630bd9a
  | 6, 0 => 0xd2566cf0ce735d90cdbc9ec0cd226d50cb8ef060c9d23ff0c1b28770b20c4200b05fbea0aec0c210ae4f7400a61f3bf0a0831df09ec0e3809634796092d1693091d939f08f19b6308d2a13f08a395a0088e27220818001807f233f607d29db507b89eda07a4266d070eb8350702f74d06e2258206e1bf7806c32a4b0692cc3b06653d6605f9c9dc05f33a2a05f0dc6f05c1adb105ab93450552c144054868320514dc9304a9ba690462d47804407216043f57a2038e260d037738b30352c6040330457902f700fd02f100d402e92d5f02a2fb11025be0c9025a0a1d01f19967018b3ef601675cc8011436ec008d2738007ae8710072984b0062d54200384072
  | 6, 1 => 0x1d43eef41d2ef1d61d2777031c42c22c1c3a42fc1c3786351bf470101be5e37d1bd0189d1b81de3f1b2aa6e91b24eacc1ac00a291a6894871a4d739c1a36cae11a2ad3771a1222ad1a0a128b19a4646e1981e1dc197f6a84196b3a75186912ff184a1d88183054c2178ca3f4173d961e172eb81e1725d753170c9fe716ed0f7016afde9316a8010416934367166371dd163312ce1569adc7155ab9b113f2ae041376022a1350804c130e81c812e1a01512c09ba212695a65123608d91210df1811958b271140a46111190915110ad0fb10bf218c105a510c102112420fc1b9c60fa8ef620f8615460f73c17c0f382d9f0e8f169d0e8d862e0df5eace0d4fe5bd
  | 6, 2 => 0x2cdeb0ac2bbb15d22ba0e59d2b93b4be2b82d0482b5124492a7baee5291d9294291398d728f9de4e28bba05c2857403328543e8527db42b2278d2eda27749f38276bd5cc274709eb273df2c627175e8c262cbb1825faca5325aaf473257dbca82565c534256128de251e7d0d25013f4b249ae5ff248352d5244a992524415c02240a682423ee2ced23e4002023cd8407236c323022efc18422d31d4022c95e0622523b65224a02d22202185b21f6eb2a21aa7d4f217576042168edd5216038a9213c51e821074a2320d08bbb20aa23b720a889ee20976a3f207e97861fdbeb931fb9090f1f3319b91f1d679f1f1140df1ef562e71ee9c97b1e1b95bf1d6e73c8
  | 6, 3 => 0x3b91e6723b731d593b71d4df3b6818073b43e0af3b133f053a9c9a683a2f3afa3a20c8943a07fc2a39d7635e39b868273997639b390eb71b390e616638d325e7388d4bfb386cd97438355f58382e3b9e382c1e1237ebb3b637c2f41c378d07713752c90a373184cf371896cc36eaac4d36c63be936c06916361783c23585e6253545cb6434f9426a34cc12b634a85e0333ccde0933ada9fd338b7bc53374502b3321440532596b61324cf3f3321400bd317c85df31629f13313427cb31113c1230faff2530b5a7a730a95f2830806817306ffb093050d7273042cb2d2f9f757d2f4eb1ae2eea24e32e931b782e6b92512e1ffddf2db8638a2d631f822d4c41cd
  | 6, 4 => 0x4807ec624801b42c47fd92ed47e8534847c8cd0546ea4795468e4a14465417d645ddbaaf45d8d67645c70ab445c40d0c456e9265454c0fd3453809744500f54e44b15d90446ab86344363c4044107d1b43f3695f43ce917b438880b24328939342c1fdc5429692e5428496d34277320a4262411f425cc50f4220badd420694b941fe2d0b41cc170841cac38b41ba7b4a41b02748418dc4e6409f551a4050b6003feeb72a3fbbd1853fb0a4863fa99daa3efa72ff3ef4a0a73eddb7a43eb059f33e96d6093e4cf7f93e4b89733e2c55fa3dc740113db028123d9a27c93d333ff63d16d9973d06448d3c83ca5b3c81f51c3c30518e3bbac43e3ba6b5dd3ba04c27
  | 6, 5 => 0x56fea4e556d2bc0756be426f56b039755601bdda55df436f55a375a75596535d5575390f551a2cc8541b670953f5799353f10e8053e0963753a8910d5355dc6e52b15e9c52a80c81529ced275264149d523f566b5209baea51e29375518e0cb95188f9895043836450301e9b4fefb5604fb1a4e84f96ee5d4f9403b04ef7528f4eb610b04e9ec8f44e5823cb4e11a79c4e10109f4da6c2214d8b9d944d706df64d4387ab4cf642324cf47dc54cd5a8d34cb46cdf4c9628bf4c5d11f44c067c424bfc22cd4ba6bac14b7266994b3137db4a9409a14a91dbf44a0882934a007e6e49ba381848d60bdc48c9f5c248a92a29489bea9f487e80374829ebc5480ea6f1
  | 6, 6 => 0x664ca8b2663472cc657ecc5b653994e1643bcb12641b4c9463edc54f63d3333063ca5619639b9f616390df69637ef8026304566562c64a3e62bc853c62ae7bae62915d786285f249626ee82d626bcfdd61fd1a04618031e860e1a5e860e1702b606c85b360092ec45f9f98b75f8068225f7f8cde5f3bcd5b5e6dba865e495eb15db115b95d3756e95cdee8a05cbd86995cabef005ca88a8f5ca54d995c105ab65b69a3745b68e88f5b3481295ae23bcb5a95d7b85a8973355a3a34c0598795cc596b71305965ddce5941df84591d6b6d58e09f9958b946d6582439a5581fa44158118ce657d76ba957d54cb357a8c74d578813f1575bfb4f57436d6c573913f7
  | 6, 7 => 0x723fd76f7228993272055ae071e14195716e3ff1711a30d970e557e6706e96d5705073217027ece6702733177026a4b67021fbd970006a376fd9e7236f44afce6ebbe92c6ea190fe6e9aaffb6e3463886e20cb9a6e1877056e0ce8406df3a8266dcdbae76dbd23096d91828a6d4bd8aa6cf46a376cecc84d6ccdcd166cb236616c980d6d6c87f32a6c2814d66c27c0096bca7cee6b4bdbc06b324b8f6b2d61ab6af061096ab4fc4b6ab072526aad8a366aa0825b6a11d46469ff10a869e0ebdb69d158c2698cf9bf697fe0c5696455c068ee386d689ec759684a886f68405b516814795067d0f26367542b2d67341cf76732b570670432826700c68a66c42665
  | 6, 8 => 0x7ecb957d7ea3af097e6e0aaf7e2157027e050aab7d8360d77d1d0ec37ca6d9067c8759b47c511e387c0db15b7b84d4597b7bd2df7b79a8ca7b66be5e7b6395e07b506fd77b4c71a07b1492e17aee91f77aec3c277ae77a997ae1eb097ac87f627a86d1cf7a32427779f6962378cea3c078cc42b47857869c784af7f07849095777d9f84377cfa831777d593577554efa773930c17705baf776edac4776dbe08576bcb9ba76b0c82a7689d415765bb436764423c075dafeab75b076507599fbc275630e0a7523b3c674a01bda7495cbc874682a59744f798f7446ee657439b311740f5e8f73a8733e73a2041c7372dd2a734ff7ac73121696727e0865727dc04b
  | 6, 9 => 0x8f579f108f0969988ed5ab748e97a4ff8e89fa008e39c7b08e29fddf8d3fb05b8d2b3d198ce156808c977a618c433b9f8c0363808b0ffa6e8ad519ba8aca8cd28a877a328a138ca88a0559848934d3db892a7a668926020a88ea68a188d7bd7a8864773b87e15c7187d1552287c2a25887a2f95b870e606986b8da3f868500fe86292d5186271f0d862573568602c54d85b73f7485ab2acb84df39cb8449c5d8843e70868405519283f4803583c280558394ae0e83829c1483162b7f82ed4aff829f8fb4829ce9fe821bf4bb816e44d5816493d98154b56e811ca2a280fce91480fa3de480af1faa8056eb2c7fb5da817f69ed2f7f62b4217f1dbeee7ed5eef2
  | 6, 10 => 0x9b61c45a9b4ff8989b09abac9adf77f89ac1cd489abbc7df9a8494db9a836fa49a792b919a3ce63a9a1089eb99abb96b98fa57c198e5036098ac17c698aa4ed798a08e68987f61ab9833a1b6981b4d9797c42f5197b7a722979ce99e9750f7ba96d7315496bc75a696739c06966bc4d59653a0bb964e6ab2960f470395dc025b956c20ec955102879531e87b949ee1f0948a52e89422bb7e934bd77f9333fa239309631e92e468d192a390a892a0eae7923307279232448391f3593491d7e4ca91cbeb6091b5f40891b409b19163da4890fc0b3d90a9c5df90a62d14909c2ce9907c30b490798cc4900b4531900b01e58fc90d548fbdd8338f6ec3e68f6cddfe
  | 6, 11 => 0xa8db2695a8c52d0da8666e14a7bae2b5a756cea1a7402bfda72e2f5fa6f535a7a6da4c8fa6c286e1a6670bf8a62b0efea6240a6ca5f7f6b0a561cc20a54758c0a4e67995a4c2fa4ba4b8024da45f851aa437aad2a3eb63f2a3e855aea366f433a31362bea2f61766a27d3e93a27a3280a26f7b2da2209275a1f989f9a1dc6bf1a1da96b2a1891de2a1704155a1605e2aa13deaa7a13b181fa11365d4a0f4ebbfa0ad4f9ba09c8d1ca01dd2159ff7813b9fbc3afd9fae21f39fa875ef9f461f919f2fe67d9ee6b60c9e7ba48e9e5c61f79e4f6a9c9e0de6089dc57b0a9dbe25049d908bc99d86dd349cf768439c8bb0799c1aa1189c0ebb329bbb0d569b77b64a
  | 6, 12 => 0xb815d232b8128e84b7625c80b71c3f82b70a2e66b6fe90b7b69bce7ab68d9660b5ec6233b5bcaec1b585de35b5234b8ab4931f91b3fe7b55b3719ddcb328517bb2daa725b2d295fab2c03c32b2bbf311b276efd1b24ee3c8b2213450b1ef0574b1c3f57bb1b5b38ab17dd128b0f29158b0641e1faf8891bcaf76c5faaf57cbadaf25892caf21df34af170be7aef84b53ae4e019eae13af7fadbbaed7ad9546d3ad7ecabaad675019ad54fc4fad4d82f6ad24af6cac966fd4ac773d11ac3ce991abeee3ceabe802cbab8fffa3ab46ce9eab45e697ab0a75d9aaf71750aae11617aa7a3043aa771343aa2fb46daa2d73b0aa1b1fe6aa0e2f0ca97f79baa94c0af5
  | 6, 13 => 0xc8ac770cc8a5e75ac7d4cd02c7bae348c76a2f79c6f234e7c63a11c1c555a841c54d109fc50ff528c4d469b1c4c485b8c47645bdc4518414c4266c8ac4092cefc3e14159c3d253cec3176c84c2c31033c216282fc2133436c17c594cc155fc66c1557cc2c0bda2e7c0492408c03a9dcfc02b3da5bfa54e06bf9efc0abeed43a4bec412c6be78a512be5d603ebe4790b4be108a12bdf8ab5dbde62241bda1d84bbd9c862cbd98df36bd3900e2bcf9dc1ebcf1613cbcb49ce5bca2d123bc60ce74bbf5bbecbbcdf3e0bb4fae9bbb3ec8a9bae0c83ebad0b3a7bac282c5baaffa71b9f737b6b9e776a5b9d5aae3b985009db972386bb949b016b8c0d6c1b81a93c0
  | 6, 14 => 0xd3e9b7d1d3cbb645d38d051ed356098bd3141106d2ec826cd2e23556d2dcbdc2d2bef257d24569e3d22fc6ead21458ffd1f19508d192e7add13f8310d104c6bfd0fa2656d0b7e329d0992a4fd088ee0dd070b7e9d06251bcd056b5eed029525bcff923f1cf8059f7cf785167cf4d643bcf1b7eedcf0346d8cf015c81ce68187cce46da03cdbdb488cd99ae56cd8a7836cd421e3acd330cb8ccd9da46cc9b3597cc9456b5cc792a77cc2dfcbccc22fe44cbd69ce5cb5642d0cb196045caf9728fcaea2997cacaad48cab2ec54ca4cc978ca46345cca4432e0ca01fcb3c9e4cd31c9bf24a8c994d2b2c96eed77c96d1838c9336b87c922f7afc917ea96c8f05981
  | 6, 15 => 0xe0adfb07e041ba57e0401c2fe03dffe2def4de06de9890adddfc4f50dda39986dd8f6551dd7ae48add72f5efdd087348dd042379dc937261dc7d394ddc155b50dbc435d3db8ab990db884e2edb5b38d8db4e857edaf79778daec7c9ddaa274e4da92c6f8d9f8bd70d9f77fbad9ee6d5ed9e1654ed9b2ee06d98186fad9668b60d9530fb2d9482e0bd9351a44d8faa5b2d8e99d71d8d2e58ed8a89942d8091aafd7c7d833d78115e9d75bfec9d6d6c9f3d68abdacd679973ed64f01d3d647aa91d6380d8ed62c7121d628af5ad6193349d5f9e264d5da6f5fd5c7386bd580f486d5710815d544ba16d52a6487d524eea6d509ca51d5040c6ad4b0e41dd48c2794
  | 6, 16 => 0xee333cbbee305f10ede57d1fed54e805ed202a5decc9bbcdec12837aebc30154eb8d48c3eb8a179deb28e89aeab6e3a6ea95a7b2ea5edaf0ea28b5cbe9ee8048e9c48fe1e9a8a9b5e95ed92de8f40550e8d6b2e9e8bd0804e88e90bce8837d25e872a216e84f650fe8447054e7e5fc7be77d073de75bcb49e74d932fe7130469e69f2c6ee6995140e6127fdde5efe1c4e5aa07d8e5a9c9c7e5a279c5e574bf9ce5734da4e4e47840e46f84e7e45d2a7fe456e83ce4471e6be43552a9e401a197e3f4c537e3eeff18e3503fede2d9b064e2d45c5de2b6055be2a11c56e275b059e2702b6fe26c0241e1f89aaee135a87ee0fb7640e0e50633e0dc319ce0cc0659
  | 6, 17 => 0xfd59b9f1fd3b7238fd38bbe2fcea5421fcdfa76dfca41264fc8a108efc8569dffc560ca1fbd7d172fb45fe2dfa949c83fa483469fa1139a2f9e2f47ef9a97421f823fef6f7f87894f79a094ef78ba577f78ae619f7534d6af729afb4f5f2c7b9f5d95b89f5d4d24af5bb8eaef5899a35f57ff545f5744e06f5627a6af54eb6f4f530d19ff524a83ff51a4ecaf503d698f4c6adedf4bdbfd9f4b040a6f47d9263f43885fff4070372f3dae930f3926946f3829f75f339b503f322a839f2f59253f2b8eb50f29851f1f27eca13f2015edef1eacbd6f1e07261f164c3dff14d1ceff0f26d41f06b10baf02a3ab2effac9d4ef6e8720ef351c58ef1d5d0dee8d3e2a
  | 6, 18 => 0xffe5ed26ffdfe63bffd7ecf4ffcad281ff0488a2fea2cf92fe8453fffe6d716efe617804
  | 7, 0 => 0x315a125c312b9b1430e710b830dc03ee2fda8cfa2f9f757d2f41e4922db05b7e2d532f8b2ba0e59d2b3f99ab2a8e380129ce8d86294a29892835f8ce267d034923f7e92423941d5b212ac2e4208b28801f7033c91e8492181c1e1e601bb76bd81a0ea87f19fcdcbd19898e1c187d8f6f16cbddfb16c3005416a3bbb0167dd83814bc681a11dce56411722359115886ef0fa8ef620f49110e0f1082c50f0fbf240e7023560e1eaa860dd0a4c30d8a78630d2f80320d066b980ca19b180c0f34a50bf0396e0b101f8208a447d607f750fe06fa6a9606a6168f0641460f0612cec7058fe465053fdb7b0514ee4f04b0da3b0352024a0301517902a5109902a1645a
  | 7, 1 => 0x6837ce9a67db8ad1672a29276631b1d6643bcb12626ee82d624070e56199633c60d0de43604338f9603106125ec168625c83587a5ac8c95f59dec8c059b5b701573d0018573077e954e4f1b35494817d53e31fd3532edde452247391520a4c4051eabfb350ec74e050dcab0f5014fdb04ff25d8b4f36a8fa4caa10e14c7768a74b8a6aaa4b5bf3624b0f7494494c888f493d8c3e47fb747d47e3055c462662154617139e45e89c5642dd373542aebfed3fcfbbf33d9a27c93c62f9e53afda5203adc66a7399bc383396f66ea38b88ae8380f406737ba67653752c90a374878f836dbc100365ed8e43654b14c3602a4dc35ad773a3587aec6346a59a633214405
  | 7, 2 => 0xa568b28ba53a3b43a522d89fa3e855aea3ae2370a16a22ab9fb6d0a99e1212839befbffb9b011ef59adb565a994ca46b9929642998fa57c198e7d3eb98cbe0799836724197945ce7958f6af29560f3aa93e75aab935188d7913072a39001bed48d9cd6c78d4355498ba6cd8389f567b689bd03a789202c73875596cd86e3004086b488f884c5e16684546d547fa40e6c7ec1478a7df175d97dd631057cb1d1a97c1ba1ea7b00d6f17ac87f6279baf373794e7baa7946e4da748120a374126c667377b22673774c1c72faca0a7167d63b704f9b9e6fe852a86eef96c16e9aaffb6dfce96c6ce020e06ccdcd166c7b909a6b2fc32c6a6fe8176975341168cf3d36
  | 7, 3 => 0xdb303c9fdaae03a9da270f2ed9e1654ed8bda17ad88393c4d7c2ee4fd70574bbd628af5ad5fa3812d583c511d3975d0cd1e789e0d1e22b2cd182b960d134b39dd0d157b6d08351f3cfd813ffcf99e309cf73437fcec1e1d5cc9ebb68cc15f4c6c8a932b8c8a5e75ac72b645cc5acfdc7c400a038c3f187f3bfeb6912be9f478ebdc0bc7ebd52b618ba05fa9ab9e02942b98a0a69b83c4765b7e37ecfb7009315b587319eb56b9880b5317743b49d7906b4931f91b37fd439b26e631ab1c4b535afbe2037aee8949fae962dd4ad1c22b5ac8443ceac515e29abc90794aa2fb46daa0e7879a91781c0a835d8cba8076183a7a8cba9a79e3fb0a6c6be5fa617fd35
  | 7, 4 => 0xffc986c7ff36778bff34a24cfe6d716efd31b98dfc9b85adfc4d7feafc1c99c2fbc9b57dfb6b3818fb1f86a4fae0e8cefa8c0fccf7ce6880f75d2e2ff72122fdf71d06d6f3adac55f08a0cd9ee03d179ed1d4acbe9fccae0e69c076fe5543860e4de95fbe412e5d9e38338ebe35cd0e7e34654cedf139509de30f886dcbcbfbbdc466ec9dbe19e49
  | 8, 0 => 0xe9475e4dddfd62dfdb303c9fd975ad84d0d157b6cec1e1d5cb56f506bcaa8a549836724186a435238151f4be7bde9db278a4c1496f36f0fe6bca2ef067219c703c6da0a33c08d0233b576e790bf0396e058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc00005544555500005555ffaa0000ffaaf0f00000f0f0ffcc00000f4caaaa0000aaaaf5c400005544f0a00000f0a0
  | 0, 1 => 0xaaaa00000000a5a50000a5a5ffcc0000ffccf5f5000055550f5f00000f5f554400005544ffcc00000000aabb0000aabb
  | 0, 2 => 0xffff000000000f3c00000f3cf0a000000000003300000033ffaa00000000aa880000aa88ff000000ff00cccc0000cccc
  | 0, 3 => 0xffdd00005555fcec0000000000330000aabbf0f000000000333300003333ffcc00000044ffff00000033ff8800000000
  | 0, 4 => 0xfafa00000000ffff00005a5a5a5a00005a5a00000000f0f000000000ffaaffff0000005500000000ffff0f0f00000f0f
  | 0, 5 => 0xffccaa990000aa99a0a000000000ffff00000f5f00ff000000ffaf8f00000f0ff0c000000000ffee00000000
  | 0, 6 => 0xcece0000ceceffff00000f0fffcc00005f4cf08000000000a5a500000505a0a00000a0a0ff0f0000ff0fafaf00000f0f
  | 0, 7 => 0xcccc00004444fcfc00000000ffec0000ffecf0800000f080fffa00000000f0c30000f0c3aa8800000000aaa80000aaa8
  | 0, 8 => 0xf0a0fffc00000000ff0a0000ff0affff00005555a5a500000000ffff00000505ffee0000ffeeff0000005500
  | 0, 9 => 0x557700005577aaff00000055005500000055aaaa0000aa88eeee00000000ffec0000000000000000aaaa556600005566
  | 0, 10 => 0xff00000055ffcc0000ff44f0e00000f0e0fcfc0000fcfc00000000eeee0022000000220f0a00000f0affff00000050
  | 0, 11 => 0xfff0ffff00005f5ff0f10000f0f1f0f30000f0f3003000000030fafa0000fafa00000000fafa00000000fffa
  | 0, 12 => 0xafaf00000000ffff00001010ffaa0000f0a0f0f300000033f0f00000f0a0aaaf0000000f313100003131ffce0000ffce
  | 0, 13 => 0xf0f000005050f0f00000f0f5ffaa00000f0affff0000545400000000fcfcf0f50000f0f5c0c40000c0c4f0c00000f0c0
  | 0, 14 => 0xffff0000005fffff00000a0affa80000ffa8aaa000000000faea0000faeaf5f500000000afaf0000afafaaaa00000a0a
  | 0, 15 => 0xaaaa0000fafa00000000a0a0ff0e0000ff0effaf00000f0ffff000000000ffff00005050ffff00005544fffc0000fffc
  | 1, 0 => 0x555700005557ff880000ff88ff000000cf00aaab0000aaabaaaa000000220a0a00000a0af0f000000050f0f000000030
  | 1, 1 => 0xff100000ff10ffff00000011cfce0000cfce0f0e00000f0ef5c40000f5c400000000ffeeffff0000f0f0ffff0000cccc
  | 1, 2 => 0x505000005050f0f500000055050500000505ffff00000e0effff00000f0cf5000000f5000f0f0000afafaabb00000033
  | 1, 3 => 0xf5000000f5ffcf00000f0fff220000ff22ffcc00000f0cffff00000003cccc0000ffee001100000011f5f50000f5f5
  | 1, 4 => 0xffcc0000ffeeffa00000ffa0ffff00005550ffdd00000000ffff000013135f5f00005f5ff0f000001010ffff00000005
  | 1, 5 => 0xffff00001111ff110000ff11005f0000005f00000000fffccccc0000eeeeaa0a0000aa0acfcf0000cfcf0f0c00000f0c
  | 1, 6 => 0xf0c0bbbb00001111ffff0000aaaaefef00000f0feeee0000eeeeff050000ff05c4c40000c4c4ffff0000afaf
  | 1, 7 => 0xffff0000f0a000000000ececff000000ffaaeeee00000e0e555400005554a8a8000000000f0f00000a0aabab00000303
  | 1, 8 => 0xfffa0000fffafafa000050500f3f00000f3fafaf00000505ffff00000303dddd0000ddddffff00000f0a00000000afaf
  | 1, 9 => 0xe0e00000e0e00000000fefeffff00001f1f0f0f00000f5f0f1f00000f1fffcf0000ffcf333300001111ffaf0000ffaf
  | 1, 10 => 0xfff00000555000000000aa88ff8a0000ff8af0e000000000aaaa0000aaa8f5f500000505ff000000ffa0f0f300000000
  | 1, 11 => 0xf1f100001111f0f00000a0a000000000ffa0555500005050ffff00005577ffff0000000ffafa00000a0a111100001111
  | 1, 12 => 0xffdd0000ffddeece0000eecef3f300000303000300000003ffff00000030ffff0000ffaafcec0000fcecfcfc00005454
  | 1, 13 => 0xe0e000000000efef00000000005000000050ffff00000f3ff0f00000f0e0ff0c0000ff0cf0ff0000000fff030000ff03
  | 1, 14 => 0xfefe00000000ffff00000101faf80000faf88a8a00008a8affaa0000ffa0ffa000000000ffcf00000000fac80000fac8
  | 1, 15 => 0xffc40000ffc40f0f00000f0aecec0000ececcccc0000ecec030300000303ff300000ff30ffff00000022ecec00000000
  | 2, 0 => 0xaaa80000000000000000e0e0ff000000ff0ff0f50000000000000000f5f5ffaf00000000ffff0000ffccfca80000fca8
  | 2, 1 => 0xffff0000f0c0dcdc0000dcdcaaaa0000a0a0aabb00000000cccc00000044ef000000ef00fff00000fff055550000f5f5
  | 2, 2 => 0xffff0000fafafefe0000fefee0e00000e0e0ff550000ff55f0500000f050545400005454101000001010a0800000a080
  | 2, 3 => 0xffe00000ffe0cccf0000cccf000000005050eeee0000e0e0ffff0000fff0000f0000000fa8a80000a8a8000000000f0f
  | 2, 4 => 0xffff0000ff00aaa00000aaa0ffff0000ff0fffff0000eeeeffcc0000f0c0ff500000ff50eee00000eee0ffff0000e0e0
  | 2, 5 => 0xffff0000ececaaaf0000aaafffff0000cfcfeeec0000eeecd0d00000d0d0ffff0000fffcf0f00000fafa000000000303
  | 2, 6 => 0xff000000fff0ffff0000ffeef1f10000f1f1000000000055efef0000efef00000000555500000000000f010100000101
  | 2, 7 => 0xfffe0000fffeffff0000aa88ffff0000fefeffff0000a0a0000000000505cdcd0000cdcdcccc0000fcfcffff0000fcfc
  | 2, 8 => 0xabab0000abab555000005550131300001313f0f00000f0c0000000001111000000000033eeee0000ececfcfc0000ecec
  | 2, 9 => 0xffff0000ffa0ffff0000fffafff00000ffa0ffcc0000aa88000500000005cccc0000cfcff0f00000e0e01f1f00001f1f
  | 2, 10 => 0xccdd0000ccddaaaa0000afaf
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x6830006030102cc0e00011824000a3048001060700018c0a0102180c00023
  | 4, 0, 0 => 0xc83400024068001e06408870200e40b8441c1b40d014080240c8000414406860000240b834220e4068240012404814080a40b8440416406854040b4048000414404814080840684c00124088401e0e4
  | 4, 0, 1 => 0x68001e124000081e14414034000240689c000240b800101441304420254068000424406870000640680004234110340002406808162140381408024038440c2040f844080a40687800024088100c1d4
  | 4, 0, 2 => 0xb8401c2b40883000104088401c214160340002403844042040b8340c0b40687000124068002a06408810041d40e000041440b8404a2b40b834000a408840540240b834000840880408064068a400024
  | 4, 0, 3 => 0x1b0340002406844540241a84408024068006802408840663240b834240b4068c4600240684c040b4068000c214068002a1240b8081614406800042f4000540414408804080240b844082e4088401c2d4
  | 4, 0, 4 => 0x21044200e400008282140b90400124200fc0c204068f80002406814180440b8f47802406800043941d834000240b84474024038440806406800243940b834003840b834040b4088dc6002406824040b4
  | 4, 0, 5 => 0x6870040b416034040b4200fc042040684c000640b8000c1440b844200e403844080240b844084840680004474068081e0b4230340002422840600242203400064088401c43406800242142082400024
  | 4, 0, 6 => 0xb800241440980004144068109c0241e8240002403814080640d010044d40b834004c40b8f40012422034000240b8444a1b40b8342225406800960240889c200e4250340002406824000640680004494
  | 4, 0, 7 => 0xb834004f4
  | 5, 0, 0 => 0xb844b8022da968200f190ad488110201828a0408008565950881020022c281020022b925488560881004a1706844aa06506814080f092844a8101800940810010aca6a0902800200250b84408082928443810011454a0110204004a130880836205
  | 5, 0, 1 => 0xb8340a6301284408103100942e112d0404aa1706800041450b844080230a86422040801941a110601004a4420010041b50005c00020a205c1a050202146c110801840a1730044080250884004202fa8342204031254bc110801840a1706844ba025
  | 5, 0, 2 => 0xb844d469012844a86814809422103380840a000684c0002406814042010a9982204080094220c0200836a44038440806506844b43210a85c1a6502009422040306c92a420896820325068441e0610285c08100315d422640204004a1708810200e5
  | 5, 0, 3 => 0x2304408020a29102006100ad42e0d028000ca6c088102006508810200635a8641a110108146211080c004a1308840040b50005c1a000920440010030854225a1906c42a00200107e0640b8340a04052834081c01135422101801840a110781836205
  | 5, 0, 4 => 0x3b84408100129d82002100ad42e0d3a81004a11080c00432508840047410285cb4320d8ad42e0d089cc64a0d0881096065089c8200610283462020788142210389c040a40021bc2006506800200207a84408021685142e113704004a6d0884004205
  | 5, 0, 5 => 0xb914200210284408800800941a112d0c85aa1102040fe7e521044081001285cfa10010814f8110204004a7b088100c1b51b044001001285c1a31020194f4110801840a7908810200250281038020a28001a09000090880408008aea173c03400025
  | 5, 0, 6 => 0x8800040f0da84408100308d488110201836a17068440887508968642d0da85c1a860201946c850800840a1708810208450881004830a285c223738a0942e78089a00ca112a1a0040f522034220403284408810800946c040801856a10011c0402b5
  | 5, 0, 7 => 0x8810200612285c228b0201941a1102008e0a7608810041b52d070203215a8342204012294080f0306c56a2808954200253c834220403285c22100102d512113784004a10010b4402b5088dc040f1028340a040e0494ec0d0881004a880b83400025
  | 5, 0, 8 => 0x6844080f1c285d24040106d4226f0800840a110204004915208a0220409284408104800941a110e01840a1102008e01b539010200615a85c1a040001942e8f0204004a360106c402b547034220401285c228d0114542e0d0880918a111f0400c205
  | 5, 0, 9 => 0x8830200610283422270108142e112a80828a0d0e0002002508a5808100128ec22000800948411080c92aa17068c4d00251b044200228a85c0a100908141a110108048a94088102002522100200610284438060d8814f4040801856a930884004205
  | 5, 0, 10 => 0xb84530970da8a01a1101081422270106c40a09028400420508810041424a814220c0204141a9c0880840a9b088102002508811340211a84408100314d41a110200906a170881024995068c4380210285c225a0803942e0d08a612ea110106c40245
  | 5, 0, 11 => 0x21bc200215aa8022040800942255080081ea1708008409f50484408024ca85c8a370108147c040801856a1706844aa125089503868012844040f1005142e0d000089aa9e06844080250881020062ca8447c000800942e9d0200828a09088100c145
  | 5, 0, 12 => 0x6824225501285c226308019432110201828a171e844d0025020700c1b15a85c0a000105142e400200836a11081c41e8255203422040328442002100bd4221c1b80840a17069a00002551844081001285cb410510ad4221c0000836a110228420025
  | 5, 0, 13 => 0x984408060da85c1a0503081408020d8ac48a1708a34042050681426000128300810030ad42e0d0000816a0d53010040f50b81c2204032844084b0105148211020a404aa5088102006508008402b24a90422040784941a111480840a113201004145
  | 5, 0, 14 => 0xba1808020a285c1a1138a094bc110800840a110204004ac508aac042024a824220403029488110200828a76088400c2050b81420aa10289c08020d8ad41a110207070a1706814001250b834225501285c22a9012a142e310200828aa70881004495
  | 5, 0, 15 => 0x2201c220401292c2002100ad56011081c040a17089c436825068240a0001285d24100308142e0408008aeaaf08810200250b8355c040128340a04010bd422103801840a11020400c5f50c8440810012844207133a0942e0d020095aa1706a7408025
  | 5, 1, 0 => 0xb844203810285c22100725541a091881004a1702950d00250b81000020a29b022040800946c0d0881840a4408800200650b835640401280080041f809022101800840a0d028100c215088405a0610285c22b103081422044000828a110a84004205
  | 5, 1, 1 => 0x881168100128d81a050200941a130200004a112d0406424508840e0321029e012113400946c110306c40a1722840e282508870aa10012844e41001081480043784004a0d08990080250b8456612102844380210051488100108056a190684408065
  | 5, 1, 2 => 0x899c041b10290422040e0494880d0881004a3602040042b51b034620210282422b3010814bc040800856a1708840649550b834080009284408105b0094221c081c504a04558085649522840040f1029e822100108141a113380840ab50b83400025
  | 5, 1, 3 => 0x9844d41001283400150800942200080088ea4408810041b508840040f05a808362015885476110800840a17301140802511044081001284408105c00942204378fc0ca0d53010380250881020025ba85c7a1102049422044800828a0006800040f4
  | 5, 1, 4 => 0x884004ba10285c1a450108141a110220004a3d04844080252103422040128d82210012e542e0d0800816a04080c0042b53c8342204012810202d030ad41a050204872a0d04810000250b811620615a85c1a05020e142e400801840a110800872205
  | 5, 1, 5 => 0x8810de10032afc2e0d0000942204080097caa75e8100449508af0200210285c8a020d8814225a080c8b2a170881020bb52104408020da85c1a050114542e0d010809aa1706844088451b0446e0210284420022888542e114581004a070881020065
  | 5, 1, 6 => 0xb844d41001285c2204610295821108008a2a11080184049508840042060285c22020d82d42e050108028a0d5e8100449503844080203283422040309142e112d0c828a4420040042054e044081001284400150106d4f4040800856a2806844aa025
  | 5, 1, 7 => 0xb8340a1210284c2200080194220408008b2a2806844080650889c08060da91438100108141a040113442ac302040042b54983422021028340a130108157a040106c92a1102018362450b83400b301283422270201941a110224004a110604004205
  | 5, 1, 8 => 0xbb1c1a000128458c04080194f6110801840a0d04844b432508870200205a85cf011013154f4114c0412ea05020082821516044200205a85c08100327d422040781828a0006870000240b9040a0409284408106200942e0d000f004a44088fc0c205
  | 5, 1, 9 => 0x52844081001285c2210070c9412110202004a176504404a8508800200224a844a83e34009432110200828a41048140802522044080664a8440810030bd46c110108028a1706b2008025068240a0210284496100308142227080c92aa9b0684408025
  | 5, 1, 10 => 0x66844081001285c221001331412110200814a170884004cb53b044200210296820321588541a11010805ea1007818402b51b044207141283422550103d418040800856a0d028102421522044200610285c0e110200940810030ac92a0d0881052065
  | 5, 1, 11 => 0x8818362010a9e02268148095a2040800848a1168010041450b845520267a85c1a5a0000942e920800840a110012c2002560844200210284408100133946c11020400ca0d0881840215088400470102908221003081488041f81856a22089a820025
  | 5, 1, 12 => 0xb818362015a8346202100854b410190b456a19068440802506800200210a8d81a110108142204080c00ca4408800200250b810201226a8342204012b141a05000081ea44068140806508b48081001285c22b1010814084b0801856a460884004205
  | 5, 1, 13 => 0xb844200628a834223001081422040105048a0902040044d53b010200215a844200f1925542ed50800840a112ab5020025068c4080207a8440810389c146c110106c40aaf06844080250b834220469a844081c030514da110204004a44020400c2b5
  | 5, 1, 14 => 0x8810204e01284400020d88542e1102049b0a1118008362052084408121caa78221001081422270200828a0408008e02b50b8342238102b5c22040801942e7d0204004a0d08810046b50684408026b29e022680103d422543400842a7a0881020065
  | 5, 1, 15 => 0xb8c4200228ab6c1a110200958611020400ca17022c4042b56d04408100328a0220401051438100308056a040306c562150b9002002102845b2100108146c850204004a362284004205160440810012844086f1f809422370108042a0d08870aa025
  | 5, 2, 0 => 0x1b010041b15a8001a000a8090225a138c836a17088c8369550984420061028342204012dd42002100ac48a0d08810047e506810000207a82422040136140e110204004a17069d4083850b8dc042015a834225a138c942e0d088c92aa76088dc04205
  | 5, 2, 1 => 0x881052020a28340a1c00009444110200836a9308810200250005c1a0205a0442a100102d422040132492a4108810043950b8447e06102844086f0800941a11010e440a174c0412e2b508810041b3f289c2002100ad41a11020e042a17089a020385
  | 5, 2, 2 => 0xb844080664a85c1a11022ed412110801840a11020400cc0508b7c081001285c0a040305146c116f04004a110800840495068447c02102844d4100103d4220408009baa0d03844080652204408106e28000e110201902e114c040e2a110200836235
  | 5, 2, 3 => 0x220447e021029e0221c34009422021005042a46068440838508aa42030012b882e0d0000941a9c0881004a1708840040e506814260403284438101925542e0d5300840a0d08810de0650b835c200012845c0040801941a310207004a172084424205
  | 5, 2, 4 => 0xb844d4020da845ca040800942e1134009c8a17020fc0c2b51b044b410192844207141085422c60204004a0d088100453571844081001285c22023088142e04080093ea1706814aa02520824220210285cc01101081422550800842a11021bc0c1b5
  | 5, 2, 5 => 0x8ba4081001285c2071410ad41a040e00004a7608840e282506814040f1028354c040108542ea63404004a1706ba00802506844b40f192834220401165482110204842a0d04814080650bb9c220405285c22e601081488110200992a0d0281004495
  | 5, 2, 6 => 0x9844200228a9082210010814226a0e04004aec08810200253e0442002102910083f010ad42e0d1881840a17068002006506844080617a85c22eb0800942e0d7500840a17088111a02508800200f032844b40f1906d422040106cb2a440884004205
  | 5, 2, 7 => 0x8878001001291022060d88142e112a1a00ca1177840042055804408103828354c04010b540017088404a817088414495508bb820021029101a110308142e113180836a1742840042051b0400c2015a85c1a04013b542e310800950a170695000025
  | 5, 2, 8 => 0x684404701029d822020d88142e111b81840a17020089a14579044200210285c22000306d42204080c004a173c014d00250819c042015a85c1a00010194880d0281004a17208340002578844200210285c1a110132d4ec0d0880840a1708bc020325
  | 5, 2, 9 => 0x3d044081001285c1af30200941a11010b440a1108009222050889c200610283426040113548a100108042a4606844042051b04408060da84404700d881422040106cbeabd0800840495088400c201229100810010ad42e0d0281098a360684408065
  | 5, 2, 10 => 0x8840040b10a85c1a860000943e0d088100ca36068c40802506814380210285c1a117a8c94ec450800840a940884004205088085a1b1029080810010ad41a050005404ad7088102002506844b41c1928001a000108502e0d020489aa1708acde8205
  | 5, 2, 11 => 0xb8340a0427ab0c22040800942e050204828a0d04810044d5220100c1b15ab6822040800941a11390100ca0d08955a80250284c08020a284438000801942e0d0280816a112d070641b508bdc2002102bd8220408009422000800846a220880020025
  | 5, 2, 12 => 0xb9e022681c2845f0100108142e450200836a0902810041450b904225509284418040825d46c11020dc04a1113800200250681426040929e822040306d40810030ac48a9e06844042050b8348a04012844001001091422720201836a7a0684408065
  | 5, 2, 13 => 0x6810001501285c225d08009422040800980a0d088f808065208242255012b8c220401051408021686c56a0d03844080250001c220401205c225508019450110004004a17088fc0420506844083903285c220610051422045e04004a27020400c2b5
  | 5, 2, 14 => 0xbbe808020a2a4c1a110200942e0d0200816a1706844b4a250b8c404200a283422043780940017088401c8112a92c2002508b8008100128640a040105142e000800828a1102008282f50b844080264a85c1a11340e15f2110200828a0d0481408125
  | 5, 2, 15 => 0x20824220403285c22687e80942e0d0004024a11023f0042450c844200210283412110308141a110108092a1708969441b50b844d0027da834260008009422043780836a1102018282150b8340a5a19285c22100108148856088100ca1706a9808065
  | 5, 3, 0 => 0x884060024128881a0401135422103381840a3608810041450883008060dac042e0d0000942e113984064a1706c00080250b8107e0215a844041b1012542eff088100caaf08840042050b844080630a85c2210013f941a11060100ca44200100c1b5
  | 5, 3, 1 => 0xc8340a0401284568100108146c0d0280840af90684408025068449602102b8c1a110200942006100ac42a1706800041255a844207010284c22000106d41a091880840a0d028101e0650b9050c040928442002101ad41a112a80842a0d0480020025
  | 5, 3, 2 => 0x60844081001284420021040d42e450801840a1108008407e52104408100329101a110108146c100108056a1102040048a50b835f4040129e422040801942e0d531a004a44020400c5753d844041b10282422543400942e11020e028b020884004205
  | 5, 3, 3 => 0x89aa08100128002e0d0001902e0d08bac04a1100054200654485c1a0001284420021008d42e414301004a44088083620506814000210a85cc04501081444110800840a8e088102002502008362b24a85c22100123142e0d4300840aaf02040042b5
  | 5, 3, 4 => 0x8810200283283462040108546c0d0881004a17068c404a8502040042b35a85c2237010814bc0d0881004a1018008402b50b844200605abb01a110200951211378400ca0d533c8080250103c362015a85c1a6a0113542e0d8281004a110204004475
  | 5, 3, 5 => 0x89bc2006102834220416819422040801922af106844042052303422040329e022680108542e0d08bc064a11138400420508840040f28a8d822040106d41a090881070a17068000420508840649510a97822040106d42e11020404aa110200872145
  | 5, 3, 6 => 0x2040042b3f2a78220408009422041681836a0d02810042350b83422041c287c1a1102009426112a84004a2206814080252d09c203215a8a022100108142e101925456a9c0884004205088f808020a283422041800942e920201836a0d0881071075
  | 5, 3, 7 => 0x8840642d4aa82422021005141a040000842b0908840600253d03422040128340a04010914221001080a6a110800a1020522010041b15a8d88a040800942ea60200828a1708954201250881060020da85c82110213d458110004004a0d0281038065
  | 5, 3, 8 => 0xb958220403288822048580942e0d020f004a1114840042050b8354c0409285e14100108147c100108056a1706a98b43253d04408020da85c22020d945412112a84004a0d020081e4d53c118226801285c0a040405142e041b80856a110800840595
  | 5, 3, 9 => 0xb90008060da85c1a05350095b4110200836a1908808401450e008362015a85c22540131540a040103c28a17028002012520824220409285c1ac80108142e112a84004a113504004215021bc200615ab0c1a1102009422048600828a171e83400025
  | 5, 3, 10 => 0x5c221038a0942e4508008a2a0d04a9808025
  | 6, 0, 0 => 0x88103810013ed82e112d000200260b83422040901982e0454840042b60b9041a110204982e110243820026088400406100858001720844081250b84420710308182e5408008402b6068242204080198225a020400c2160684408100112582e110200a1a1b60002422040801942e112d04064206
  | 6, 0, 1 => 0xb9e01a110108181a1102008282160b83422040325d80044088107e0250284400100103d8880508810200660881038fd080098001102008282150b9680810030ad8f07b08810200262084408100103d82e11020400c0a60b811bc10010ad8001706a98080250682422540200981a11080081e206
  | 6, 0, 2 => 0x22044086f0800981a0908810040660b8340a00080098820d048440802618844200210085a1e1706844080260010412110200940036088400c2050b8442032102099123608840042061b044b4040800982e1102008641460003412110108142e1001018402b60484408100108182e11081c404326
  | 6, 0, 3 => 0x4405c1a1101081912170684408066088102002121f9800110819c04205088400432100858225a020081e1b62a01020021588596a170681408026638ec2204080098225a02040642161884408100103d82e0d088100510608810200f0308181a11020716602606844b4040103d82e11020192e1b6
  | 6, 0, 4 => 0x204004061588582e10010c8402b63c03422040108582e78089a020026441102204080098880d08810200264485c22040306d832170881004146001102204080094001001080562150b9680810190ad82e0d43010041261b0440810012098000d02810040f50b83462040800982e0d0881024326
  | 6, 0, 5 => 0xb84408060d8818ec1708840042060b845e004080098225a02040642d60010822040800942e110244c200660b8440810012a1822040e0400c9760b83422040308181a0908810043262205c22100308182e11020400d1261b04408103880982e0508800041b60b84420061025582e110204005116
  | 6, 0, 6 => 0x1b05c22040801982e1108008e02068b85c1a1102009800000b8340002400044001508009476112d010200260b84408a9013ed82e118b454200260bc5022040306d82210010c85a2060b8c422040106d82e110800864956001101a11020194220400040040f60b844083708009800172284004205
  | 6, 0, 7 => 0x8b85c22040106d80a110e000200260bb1c221001081822541f010200660b8f42204080098001708840040b5020400432158858f046068440802620844081c0800982e0d08810044c60b834620401081822045992c200660684438100108180044088100c1b50bc2422100308182e0d0200020026
  | 6, 0, 8 => 0xc85c1a110200982e118a8400420606844b4040e00986c1706844042060b8340a045980982e0408008571860b844a8043400988811022cc2006608c584e0408009800bd0204004495000440810030916127b08840042060b84408020a16d8223e2d010200260b84408680801986c0408008402b6
  | 6, 0, 9 => 0x8968081c0106d80a1308810200661b05c22020d88182e1102000041b60ba98221001081a021708810041460b845c20008009822042584004d8618844081c0800988817020400c2b60bc246210010818001113810200650b83422f502009822040e0400c2060b84408100346982e0d0881005196
  | 6, 0, 10 => 0x20400432168ad82e1102470200260b8440802090518f41708810200663d8440810014698000d02810380250b9042204340098220408008402468d85c22040106d8121102040041460bb28221001081a1211020400c2160b8342268010818220437840040667105c22000800982e11020dc04206
  | 6, 0, 11 => 0xb844a80454809822048a840042160b844b4100108180a1102040044961b42422040800982e0d08811840260b84408a90801982e3102040051a60bb1c1a050200982e112a0400c2060b84530040825d8222702040042060b81422550800998e11020400421608aa420020788182e0d08810044f6
  | 6, 0, 12 => 0xb83422a9010819101708968203260b844091e080098f00908810200260b83422040116d82e0d08968203260b8122a10010ad8001708968203250684408680108582e1102040051d60881038000800980a11080081e206530440810010858822806844080260c84408100105182ee80881020026
  | 6, 0, 13 => 0xb834220401265a401708810200260b844086f0800982e31088400c2060b84408100400982254020400c2160682422040104982f0908810203860b84420021020982f1f088102002608810200207a5d82e0d088100c1460b8340a100108180017088100c1454485c220401051a1211020081e1b6
  | 6, 0, 14 => 0x2204420020308182e0d08a60080660b9500810030ad82e0d08968043260bc8822040801982e1102484200260b84408021005182e0d02968080260b8442071010818231602040040f60004420061008542ee706844080660b8440810013b5888112d010200660b844a8000800982e112d01020716
  | 6, 0, 15 => 0xb8440010010198880508810200264485c2002100ad82e112d008641b60b90422000800982e050880836206618440810013ed86c112a010200260684408100781982e1102040040a60005c1a112a80942e110215420026530440810010b582e0518810200260bc8c22040800982e11080c80c206
  | 6, 1, 0 => 0x88f80810013ed9b50908810200261b0342210010818001908810200250b844e604080098000d0484408065000d822100108142e7806844080660003422040112542e1102040e282606844a8040103d96a1706844042060681408100108582e0d08810049760b84530040306d8001708018402b5
  | 6, 1, 1 => 0x68440802078198225a02040042d6098440810011359603608810200262083422040103d82e0d088100c0a60b8342316020098001102008364950003422020788156a170880836206002bc22040800946c1102040040660887152100108182e11020092e1b60c834220408009910360884004206
  | 6, 1, 2 => 0x440810011ad4f411020400c9760004400100108541a0908810042064405c1a110201980011080c0042050b84408029306d800110103c36205928d822040800982ef308810200260b844aab30800982e110230804d869205c1a110200982e0408009042b60b844a804080e182204081c404216
  | 6, 1, 3 => 0x89684e100108182e0508840040b60b84420021025582e110204005286220102002030ada4e17088400c2060b8102071010ad8000408018562151b0c422040800980a110e040042060284408020d8858220459840044960005c1a050000940a11000542002608810040f0306d86c11020400c206
  | 6, 1, 4 => 0x5c22101925542e11610400c2060b8446e021020982e110244c200269505c22040800980017068c4080251b0440810010c9822040819c042060881038100125d88817088400420608ca408100112582e11020400512608acc200207881a121102070041b60b84408100346182e04080c80c2b6
  | 6, 1, 5 => 0x48440868080098231602070200260b9e01a113400982f1408810041b661844a80408009800173c044d0025000440810011f942e117e840042060b9142204080098004406844080257105c2210010818003602040042b5020400420158858f4110204004066068440802078c9800112d09c20325
  | 6, 1, 6 => 0x881020024a88582e0d0881004a860b844081003371800040103c362b50b84408100133d82e0d08acc042060b844081038a5581a1102070200660b844b404084358001102040042350011022040106d42e11024ac2006600088220408009422040103c641b60b844b8040800996a1702008362b6
  | 6, 1, 7 => 0xb844081097009800170681000025968d82204080098220400054200260881020027d885a127b08810200662204408b30800981a110204004246000447c100108142e11024b0200260b91408100108182ec7088102006606844a8040e00982e0d08bc0080260005c22041b80942e110800a1a206
  | 6, 1, 8 => 0x6844081c0101982e1102040040b600044086f080194820d08810380267105c1a050200998e7b088102002608811fa1001085a4e3608810200262205c0810010ad808b3080081e2b60b84409150801982f1402040044d6578440810013618000d08870042052d09c0810010ad82e04080092a2b6
  | 6, 1, 9 => 0x9785c2204080098220425c54200263d05c22040800981a11022cc042160b811fa10010ad8225a02040044960881038020306d82e11080192e2060b814225a080c982e0d08810d00662242422040801982e04610400c2b60004438020d88142e0408009f62b60ba9822040801982e3d0684408026
  | 6, 1, 10 => 0xb8102002868ad86c1154840042060b844b4040801982eca06844042060002422040105142e7808810041460b84600040800982e0d08810053260004408100114d4221c59840042060b8440808010518225a080081e2060b8440810014c582e1102040053060881020020785180017089a820025
  | 6, 1, 11 => 0x5805c22100108182e1102040053460b84666100108180a11020401e0660b84420020308182e1102008373260b90422100108198617088102002606844081c010c9822047e840042d611044081001135800112d0401e3254485c2210030818001102040045956d05c22040800981a090881004146
  | 6, 1, 12 => 0x1038020d8ad4f01102040040f61b04408100109186c0508840042060b834225a01081a6e1102040042460b8340a04080199101708810041469b05c2204080098225a0212c200269285c22100108182e119a810200263d844b40408009822040e008641b608840040f1020982204080192e216
  | 6, 1, 13 => 0x6844080207849888112d010200260b844b4020d881822048abbc200260881156100112582e04080192e2b608840e2020788182f14088400c2060b844093a08009822049c840042460c83422040105182e0d02950080269c05c1a1102009800170898c2002500064220401051488112a01020066
  | 6, 1, 14 => 0x2d0102002078ad8821102040042160b84420021908182e0d08a60080260b8440810388198001706814042055a8d822100108182f2208810200263c03412110200982e110204004c560684420021008580044088400c2050b8453010012558001706844b43250b844b404080c982ee70684408026
  | 6, 1, 15 => 0x4485c0810030ad82e1135040044d60bc1422040800982e05088100c1b60b84530040106d82e0d0881010026001d822100108142e0d08808408260005c22000801942e0d02810040668b85c2210010818001708968641b54485c22000800980a1100040042160b9041a05020098081c59840042b6
  | 6, 2, 0 => 0x8840e267010818621102040042160b834227101081a78170684408026000d82204080194001108008e0205088102006100859123608810200260004408100117d42e110106c4082606844b4040108582e1102040053b65a85c1a1102019884112d010200264405c2002100ad94cf20881020026
  | 6, 2, 1 => 0xb844e2020d881a781708810041b60b84420028c88182e0d08810040a69e85c22040800982e0d08810aa026089683810010818225a02008362160003422040781942e1100040042065a85c22040306d82e0d91844080260b84566a901081822040e040041460b844b4040846582e112d2cc20326
  | 6, 2, 2 => 0x9685c22100108182e4508008408260b83422730200982e0d02a180802600044b41c080c94003606844042055f85c22040800986c1102040042060b8340a04010c98f411020400497600044080f0306d42e0408018402b6000340a040108540011080085a2050b834220401289a36170884004206
  | 6, 2, 3 => 0xb844081003255800113901020065088702002102098003608808362050bb1c225a080c982204340a4200260684408020788180a110207020066001100810030ad58e1308810200260284408100108d82e1102009441b6110142204080098001906844080250b844b8040105182e5a02008362b6
  | 6, 2, 4 => 0x887020710108182e0d02810000260b8440810033ed82e116104004206088100010010858007a08810200658484408100112582204080c0042063c044081c0800980a11020400424608810040f0d88182e11021a00414608811661007819a2e1702040042b69f05c1a11020098225a1381020066
  | 6, 2, 5 => 0x2d0103810010ad82e0d02040044d60bb1c22040849986c1708008402b60b844092b0800995e11022cc2002608bdcb4040800982ea608968203260b84408fd0801981a110207004126848442002078819c41708810200661b0456610010818001722810200250881020020793582f3f0881020026
  | 6, 2, 6 => 0x8085c22100108182e05089a82002608c587c04080098225a13810203260b84408101925582ec808840042061b04420023808182e0d08811660660b844081001371a54170684408026939102204080198220434040040f60b84420021014582204080081ed860b81020028c8ad82e110204004e46
  | 6, 2, 7 => 0x6844a83e0200980011021bc200250b84420020908182f0918810200260b84530100308181a11022cc960260003422040e01946c1706844080260b84680040800982e0d08970080260b814081001051800111f010200650682422043400982204080081f1a60b9e0220434009826112d01020026
  | 6, 2, 8 => 0x8aa420021008582e4108954200260bb2822040800980011020700c1b52242422040800982e0461040042b60681426040800982f0908808362060b83422040136186c1708810041b60b84409410800982e112d010209760895008100112582e1102008364d621044081001255800170896820a25
  | 6, 2, 9 => 0x4408020d89142e1102040054360004418040801942e112d0102126606844081c010818220454840040f60b84408100150980011080084049504844b4040800982e0d0281020126088f808100108182254080081e2060005c0a04080494000d08810042450011080040801942e11080092e206
  | 6, 2, 10 => 0xb84420a203081a48170884004206000240a0408009422100103c0c2060881038020d88182e1102008371a65a85c22040105182e6508810200260881038b30801982e118b040042068085c1a050200982e110800a4c2060baa42002100ad8225a020401e0668b85c22040843582e050898c20026
  | 6, 2, 11 => 0x84844381001081a12110200836216000440802078514220459840042460b8340a040104982e4108810200665a85c226308009822040e040044d61b044b4100108180a1308810041b64405c22100308182e0d088400c2060005c22100308141a0902810200260004c22000800940a110800840216
  | 6, 2, 12 => 0x881038680800982e0d08811bc026088103810013618001125840042051884420020788182e1102510200260ba600810030ad8007b08840042050b83422045480982e5a08008642b62204408100325d82204080092e2160b81422000801982e0d08950042060684408020785182e113501020026
  | 6, 2, 13 => 0x5a85c2002100ad82e0d088080c20608c5808100108582e0d18840042060b8c422040801982e4106844042060b81020024b8ad82f140884004206089680810078c982e11020400545620844084b0800981a1102040042f60b834225a0201982e75088102002622044a804080098001102040042f5
  | 6, 2, 14 => 0x5c1a050201942e1101018362064485c1a050200981a11020400c2160b8442002550819124408810200660b84408103880982e0d53010043260011022100108142e112d0100c1b608810381001469822100103c642060001020021592542e1102378041b61b0442002102098a804080081e2b6
  | 6, 2, 15 => 0xb844b4101925582e110800840a860004408ab011256481702040042b602040040f030ad82e110218c200264405c220008009a2e1708810200663c03422040103d81a112a010042160881166100114d86c11081c404206638444e040800982f1602040042b69b05c1a1102009800100103c402b5
  | 6, 3, 0 => 0x2083422040108582e0d08808642060881038a90800982e0d0281004206440d822040800982e0d0881004c560b8c422020d88186c0d08810200262204408100308182e111b84004206000d82204080094000d08808402150b834225a020c9822540e040042060017822040800951017020400c2b6
  | 6, 3, 1 => 0x4408101681942e11010c8362068d85c2204080198001708811620650b844b4fd080c98ec11020400420608968081c0801986c17088400c2060b844080008019800110106c402150b844b4041906d82e112d454200260b84408b3010518001749010200650b9e02204080e181a11020080c216
  | 6, 3, 2 => 0x8acc20021008582e0d08810203860005c22045984942e11020400d46600044081c010514004402040042b50005c2204080e1400170106c402b508968081001091808100103c642b60881020023808182f090896820326000440810180094221c080080c2060881004060d885822047ebe020026
  | 6, 3, 3 => 0x1b03422040108182e1170810200260bacc2002100ad8007a08810200250005c22100114542e1108008413260684408021908582e1134040043260b814086808009862110e040042060881020021688182e110800840b960b84408100125582e0401018362b60b83422045984981a110207004146
  | 6, 3, 4 => 0x2105c22040800982e1102040054861b04408020d88182e0d0881005186068440802090e581a11021a0520268484408100781982e0d08810043860b8440010011358221c08008642060881004320d88582e11020428e026068242204598098a8040e040042b6000242204598094225a0207020326
  | 6, 3, 5 => 0x20702002030ad82e1102008371860b81004320d8ad8f00d08810380260030c22040800942e1108008401460b8455210030818001720010200656384408100103da4e4408810200269385c22020d881800da08810200252205c1a11020198001c08008402b500010041b158854f0111f01020026
  | 6, 3, 6 => 0x5304408100103d82e0d0881004e462084c2204080098001706810044d5022cc20021588581a1102008642d6088122a100103d8001308840042058085c220408019a701708840042060b844a8a90108182f3f06844080262205c22040306d8225a02040045960b844a85a080c986d090884004206
  | 6, 3, 7 => 0x881020020a08582e11020400c9768085c1a11010818004420010200250bc2422040306d82e0d53010200260b810200215cc982e4108810201260881004321686d81a11021a0040f60b84408020a14982e05088400c2060284c22000800982e114c040042060b84400100102d82e112d01004146
  | 6, 3, 8 => 0xb83422048a809a1e1708810200269e05c22100108182e110204004ad60682422100108182ec708810041b60004408100312542e0d0281004146089682002100858000908840042050895008100781996a17088400c2060005c0a04010514081c08008642b60b9e022100108182e112d040e2206
  | 6, 3, 9 => 0xb9682002100ad800112d040642151b044a8100108182e118b01020066000340a130200942e41088100412600044200f0308142e112d01020a260b844090e0801982e051884004206849ec22040106d82e0d08808242060bab82204080098820908810200260b844207101209800110601020025
  | 6, 3, 10 => 0x889c08100125582eb208810200260b83422040150982ea608810041b60b84420711020982204080084049606824225a0200980044088107e0659c05c0810010ad80017068140812502844081003085a481708810200661b04408a90800982e4106844aa0260bb281a110200982e110800944206
  | 6, 3, 11 => 0x9285c2204080098f01102040042160ba600810010ad88811021bc200661b044200203081823160212c200265805c22040800982e0d08950080662204408100125d800172d040642b584844081c0801982e11024cc200260681408100103d82e11025242002608840042041085a2e170896820326
  | 6, 3, 12 => 0x84844081001091a4a3608840042060b8440810030819121706844042061b0142204080098261102000200260b8400420410ad8000d048140802508840e202100858ec11080084082600044084b0801956036088400420663844081c0800982e780681408026089500810011ad8007b0881020065
  | 6, 3, 13 => 0x4485c22020d88186c31088400420600044b410190b54b4040800856216088103915080099b41102040051a65a85c0810030ad82e4106844080660881020710103d82e1102040054b60b844094a0800981a1102008242165a85c22000800982e11021a1660260b83422040114980017068440c205
  | 6, 3, 14 => 0x4405c1a05020098220425840042060284408020786d82e0d088128802653044081c080099104408810200663d84408100108196a3608810200262203422040801982e1038808402b60004400100103d6781702040042b6001102204080195124408810200260005c22060d88142e0da604408026
  | 6, 3, 15 => 0xb914221001081888110204004206000d82002100ad42e1102008368260b8456610030818f04608810200260005c1a310108142e0408009442b69385c225a080c98007608810200251b0442002190818001706800200250b8342204012098000d08810042f506844081c34009800040803c0c2b5
  | 6, 4, 0 => 0xa705c2204080098321708810200260005c22543400942e11022cd520260b81422100114582e0d08810640660b844200210135808100103c402b62203422040101982f4d08810200260881020713380982e0d08810e20260003422040308540011020400470508950081c0801982e118b01021196
  | 6, 4, 1 => 0x5c22000106d42e1108009b02060b8342202102a182e11020c80c1b62204408020306d82e110800840cf65f85c220008009822541f040042065785c2204080098225402040042460b84408710106d82e117a8102002608acc961001081800110e0400c2050004408060d88542e0d08950d0026
  | 6, 4, 2 => 0xb9e01a11020e182204598400c21606814081c0800997a11020400449608810207f010918001702018362b54485c08020d8ad82e11020400546608810200207a558001108008402457105c226308009a5a170881020026000d81a110200941a1102008402160b844d0100108180017088dc04205
  | 6, 4, 3 => 0x8484420021008582e04598400c2b608811fa100103d82204080089a2160284c22100108186c1102040051860b84400b30800982204080081efb60005c22980825d64e360884004206000444e10010814003608810041b508810041b1008582204080080c246968d8221001081a9e170881020026
  | 6, 4, 4 => 0x2205c1a110200986c1702040042b60684408b30103d82204340400421606844b4270200982e0d0881004956000443800080094220408009b02160b8440810a80098822808810200261b04408b308009823167b810200260005c1a11020e1422040e040e20260b810041b100ad82e0d02810044d6
  | 6, 4, 5 => 0xb8342204013ed8225a13810041b60b84408020da5582e116f040042060b8440810030518220408008642462a0f80810010ad82ec708800200260b844081001145a4e17088100c1b60b8342268010c9808b325840042b6000103810030ad42e0d02810d00260b84408100116d80a1102070041b6
  | 6, 4, 6 => 0x4c22040801942e1102040049960b8462c5a080c9a701708810200660001020021589142e0d08811fa0260b844a804010518881708810041b60b844b4100308182e0408009b02b60bb2022040800982e0d08811840661b0440810011c18441708810200268484408100117d822040800a34216
  | 6, 4, 7 => 0xb84420061020982e0d08954200260b83422040143586c1108008402460895020021008582e11020080c1460005c225508009422040803c0c9760b90422040105180017088107e0650b8342202100518001708808401450b8440951080099c41708810041b6020702002100ad912170896820326
  | 6, 4, 8 => 0x2e780881020066088103810012558001708840e28250b84420027a08182e11021bc200668085c1a11020198261102040042060b84408100125d822045484004216
  | 7, 0, 0 => 0x5c22040800840c1763c24220408009c001706844a804013002121102070200260b81422040800864e004405c220408019800170684408100332242e0d0881020027000002e11020400ca0002844081001085801240b84408100130002204080081e0660005c23160204004c000b84408100149982f090881166100138000011080081e205
  | 7, 0, 1 => 0x5c22b30800840c00000102002078ad42e112d01020024ab8002e11020080c1b60000088110204004a000005c22020d88142e050881000100138002204080081e326002d42e040800856c000b834220401019800172083422040130002f1408810200268bad42e110204004e880b844081001081c2e0d08810200210380000170684404205
  | 7, 0, 2 => 0x5c08b30800856c000b8440810014c982e11022cc20021938d82e1102040042070004408b30800842c000005c08020d8ad400110207020020330002e1102008641b600000221c0800840a000004408020d88542f090896808100138002e0d08810043260b84408b3080080ce0000034220401085400112a010381001305c8211022cc20027
  | 7, 0, 3 => 0x5c0a11020400cc890b814220408009c001708a60081001305c220454840042070ba9822040800864e000005c225a080c964e1708811661001385c225a0204004067004e02e110204004c000b844b4100108182e0d0881020020a38002e1102040041460049c2e110200836c00000103810010ad42e112a168081001380022040e04004326
  | 7, 0, 4 => 0x5cb4040800856d170b844b40408009c000008810200f0328002e0d08810041260b844b4040800864e1702844081001081c001708840e202103002781708810200260003412110204004c173c034220408009c00112d010200210b0016a1708810200660005cf0110204004d245a85c220408009c01010b83422040130002e110800840826
  | 7, 0, 5 => 0x5c2204598400cc890b84408b308009e481708811661001385c2316022cc200270005c1a110200840c890b844081001461c2e112a01020027dbc9c2e112d01020027000002e110201836a004485c22040106d800000b8342204032801121706844080260004408100103c40c00000d822100108156a170881020021038002e110204004a26
  | 7, 0, 6 => 0x44081c0800840c000b8440810014698000008810200212285c1a11021a0200270005c22043404004c000b84408100136182f0908810200203380022541f010200260b84408b30800840e0008811664b08009800000881038100328002f090884004206000d82e110204004c000b84408100113582f090895008100138002e110200836206
  | 7, 0, 7 => 0x4405c0a110204004e000b834220401051800000b84408020a2c6c2f0908810200270005c22100101840c000b844b40408019912170896808100138002e1102378200260b844a804080080ce000b84408a90800982e118b16808100138002e112a040042060bc2422040800864e008484408100108582e11023f420021938000a130881020026
  | 7, 0, 8 => 0x1a090881004a000b8102002030ad800173c0342204013000001708008402b50b84408100108104e000684408100103d8001102040040610b0002e1108008642060005ca8040800856c0000044200210085400170896808101932d42e0d08810200270b844a8040800864e000b8c4221001081800112a010200210b05c225a0204004207
  | 7, 0, 9 => 0x4485e12110204004e00088102002190b582f09088102002933800881708810200669385c2204080080ce000b8440810014618001702040043215b0024e170884004206000000810010ac42a1702844081001135c003608810200210300110170684408026000440810010c842d270b844a80408009c2e1102040e20210385c22540204005197
  | 7, 0, 10 => 0x5c225a0204004cb50b814220408009c00170895008100332242e112a010200270b8440810010192ee1708c58a80408009c00170684408680130002ea608810200260005c22048a84004c1784844081001081c01093d84408100132242e1102040050d70005d8e110204004d270b8440810010c9c000d0881038100130002f090881020066
  | 7, 0, 11 => 0x5c2204080c80cc890b8440810010c9c00440881020020330002e1102040e20260000022040801842a1708810200203081c00170881020024130002e0d02810200260b844a8040800840e000284408100103d91217088102002033a202e112d010200270b84408b308009b0e000005c22100308142e0d08968081001380112170884004206
  | 7, 0, 12 => 0x22040103c36b1b4485c220408009c001702040042015b05c0a11022cc20027000001a11020081ea005a85c22040106d82e11020400432103800003608810200250004408100108042c005a85c1a1102009800000b810200615a801121702040042b60005c0a110200836c1718844081001081e2e890b844081001380000170880020025
  | 7, 0, 13 => 0x4405e12110204004f380b844a80408009c001708811fa1001349c2e110204004207003882e110204004c000b84408c208019800170881020027db05cf10908810200270bb1c0a110204004e002205c22040800980011022cc200207b000225a13810200260005c2204080092ac009385c220408019800050881038100132d42e11022cc20027
  | 7, 0, 14 => 0x5c2204080080cc000b904220408009800880b8442002103001121708810200660005c1a110800840c000005c22100108140011020716610013000225a02040040f65a85c225a0204004e000b84408100325d800000881038020da85cf0112a010200270b814225a0204004e000003422040e0094001708810200286b0002e0d0881166026
  | 7, 0, 15 => 0x5c22040800864c000005c1a05020094000d08810200210b000004408810200650005c225a0200836c1784844081001469c00178a04408100330002e3108810200260005c22040801840c890b844081001081c001706844b40401305c220459c54200274405c2204080080ce000b81422000800982e0d08810200203385c820d0881020027
  | 7, 1, 0 => 0x4242204080081ec000b84408c20800996a17848440810013b896a1708810200270bb1c225a0204004ee20b814220408009c011b0b84408100130002e11020400519600044b4040e04004c001b05c22100108180017088100010013001101702040042b60b844b4045984004e008b85c2204080099101708810200219385c1a110204004327
  | 7, 1, 1 => 0x2d42e110800840c000b84408100125d800178484408020db05c0a1102040040670b9040a110204004e1706844081001049d6a170895008100138002e1102040041260005c2298020400cc000b844b410010c9800170284420021034042e0d08810200279c2242e110204004e1702844a80408009c01010b84408100130002e115484004206
  | 7, 1, 2 => 0x8810200224a800225402040040f6
  | 8, 0, 0 => 0xb844a8040800982f0908810200260b844b404080098001102070200250b84408b3080098001708810041b50005c1a11020094001102040040f55a85c22040800982e0508810200264405c22040800982e0d08810200260005c22040800942e1102040042060005c220408019512170881020026
  | 8, 0, 1 => 0x9385c2204080098001702040042b50b8440810010c98001102040042150b844081001019800170884004205
  | 9, 0, 0 => 0x170881020025
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcac1b65fe560db2fcd6ffe6c1fa7c9f4fcac1b6581a9f24d3f2b06d9606a7c934
  | 0, 1 => 0x350000079bfffcfff2bfffb7fff836cbfcac1b65fe560db2ff2b0000006a7c934
  | 0, 2 => 0xfffc000079be0d8bc0d40000006a00024f35800000001f2443c02ffc05994e71d9
  | 0, 3 => 0xfcac1b65e7fa000000d4f92681fa000003358c7137e5600327fff00049e0100000
  | 0, 4 => 0xfd000007ffe00300320001800007c9f40003ff9b7ffe00324000fffffe058360b
  | 0, 5 => 0x3ffed8001f24400d400001fff836cb0ff400fef8160d82c32000001fff80000
  | 0, 6 => 0xcca738ecfffe0d82ff2b06d9600000000f37c1b0581a9f24d3c0bffc17e6f8360b
  | 0, 7 => 0xcca41864e7fa00003fffffffe0007c910ffd800000641f27400000000006a7c934
  | 0, 8 => 0x3e49a7ffe00003c02ffc05fff836cbf37c00007ffe0d82fffffffffe0103602
  | 0, 9 => 0xfffc1b7787fa003243290019206a7c910cff400007ffe00000000f9269fff836ef
  | 0, 10 => 0xff40064fe57ffb2c3f4f93e99feff9fd0003fcfe81a800093c0206c05fff800c0
  | 0, 11 => 0x3fffb7ffe0db2c3f4f93e81fa7c9f40350001207e9f27d0000f93e80007fff6
  | 0, 12 => 0xf37c00007ffe00003cd6f92681fa000240fd3e49a01ba00024cd631c4df95fffdb
  | 0, 13 => 0xfd0006007e9f27f7cd606c05fff830c90003fcfe87fbf27f4329c83b21907c9d0
  | 0, 14 => 0xfffc0064fffe00003cd6ffe6c06a000000fd3e4fa7ffe00003cdfffe7e06a00000
  | 0, 15 => 0x353e4fa0001f24d3c0bffc17e6f8360bffd800007ffe00303fff06d97ffffffff
  | 1, 0 => 0xfcac1b65f805ffc4bc02cec0406a7c934035000120000000003f4001801fa00024
  | 1, 1 => 0xf00bff017ffe00003f2bcefb7e058360bfcafffed8001fffffffff93e9fffe71d9
  | 1, 2 => 0xc80006007fa00327c0b06c17fff83009fffc1b05f805ff80bc0bffe7e06a00024
  | 1, 3 => 0xff400fefe560d82fcd6ffc4df958360bfffc00006653ffffc00000001ffffffff
  | 1, 4 => 0xfcaffffff9adffcdbfff06d85f9580000fffc03017e560db2c3f400001fff80009
  | 1, 5 => 0xfffc03017805ff808329001920007ffffcca7fcfe8001f2003f2bcefb7e058360b
  | 1, 6 => 0x3e4e819ac0180bffff9269fff8360bcff7fcfef817ff82f329ce3b3ffffff3f
  | 1, 7 => 0xffffe49a0001fe7f7c02ffe6d9fe83009fcac1b6581a800003c0b0000066b00602
  | 1, 8 => 0xffdbfffb07e800303cdf06c5fe6f8360bfffc03017e579df6ffff06c040007ff3f
  | 1, 9 => 0xc02418048001fe7f7fff06c17e05836cbf02c1b05fe57fff6ccd600c05e6ffff3f
  | 1, 10 => 0xffd81b610001f2443c02ffe241fa000000353e49a7ffe0d82fc02ffe6c1fa00000
  | 1, 11 => 0x3fd8030107e9f24d0000ffe6df95800c0fffc1b77fffe000243f40000060100602
  | 1, 12 => 0xfcafffede653fe764ff600c0400000000fffc00127fffffcdb3fdff3fb9fe830c9
  | 1, 13 => 0xfd000007ffe0000032000181fff8362f0fd3e4fa7817ff82c3fd00013e017fe02
  | 1, 14 => 0xcff400007ffe018083f4f93e800064110f35bff9b79ac00003f2b000001907c9d0
  | 1, 15 => 0xfcafffedf8160d80b3fdff3fb994ff9fd3008030179adff89bfff000499fe80000
  | 2, 0 => 0x35000000001f27d3c02ffc161fe800000003fffff9be00003ffffffb786a7f934
  | 2, 1 => 0xffffe4e866539c7640d4f926806a00000cca40064f805ff80bff6fffedf95fffff
  | 2, 2 => 0xffffe4fa67fbfe7f43f4f93e9f95ffecb0c83e46066520c324000000000007c910
  | 2, 3 => 0xffdbfffb66539c764000001819fefc9f4fffffffb0012000240d4f92680000360b
  | 2, 4 => 0xffffff0101a9f24d3fffffc17fffff9fdfcafe4e87e45ffb0b3f4ff3e9ffffc9f4
  | 2, 5 => 0xfffffcfe81bbf24f7fffcefb79feff9fd0c8320e87fffffffc3f4f93e800000602
  | 2, 6 => 0xf00bfffb7fffffffcff6f9fec000000c9ffffffff80000db2c0000001260100602
  | 2, 7 => 0xfffffffffffff2443fffff3fbffffc93400001b05fe579df6f329ff3fbfffff9fd
  | 2, 8 => 0x335be79b7e440db08c0200c041fa7c9d0000003010000000933fdff3fb9feff9fd
  | 2, 9 => 0xffffff9b7ffffffdbff6ffe6df95fc91000240004e6539df6c3f4f93e9e058360b
  | 2, 10 => 0x3329ce3b206a7ff3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff23d2c05466a938ffccfff395f87a5e0ff22ad8c2b9956c72bc0f4b015e07a580
  | 0, 1 => 0x5732808003874040ffc8fff315f9fa5e350fc2d3fd400a9203fc8a0200affd5b7f
  | 0, 2 => 0xfffe80802870169e2bc0a020001b80067ff3280802b9156c63e80ffd019a467198
  | 0, 3 => 0xffefd2f1f791404000370b4ff5f85010032dcc733ff9140403fffa02cffe450100
  | 0, 4 => 0xfff280807fffffff3e3c5fdf80002a4e000017f4e7fff4058c0005fdfea0785a1f
  | 0, 5 => 0x17f4c2bf756dec1c0a0201fffd5b7f05fc00bfab9f56c7ebc0a0201fe650100
  | 0, 6 => 0xdd333dce7fff56c7ffc8fff315e050100070e8081838140403e8fffd3eae7d5b1f
  | 0, 7 => 0xcd2310c077f140403fc8fff315e07a580fff28080578fe961d5c8a0200ae455b18
  | 0, 8 => 0x152407ff140403e8cffd39ffffa5e3070e80807fff4040ffccfff39f407a480
  | 0, 9 => 0xa8dd5273abff4058c033000c6ae655b18df3280807f91404000000b4395022a484
  | 0, 10 => 0x5fc00b1ff91ffe02bc0f4b01dfc7f5f800013d4e00080001140c0b439fffd0160
  | 0, 11 => 0x17f707fffffffebf3f4bc75fbfa5e700c000307ff9ffff00005fdf80002fefc
  | 0, 12 => 0x573e80807fff61583fccf4b015fbd0167afc3d2c02b9f4047c8b3308c7fe67ff9c
  | 0, 13 => 0xafc3d2f057e1e978ffccab639ffffa5e000017a7c57e7e978e340c43015e07a580
  | 0, 14 => 0xfffe80bfffff56c73fc8fff30ae050100ff33ffce57e7404015cfab63eae655b1c
  | 0, 15 => 0x5733fffe000000003e8cffd39fe7d5b1fffc280807fffe9783ffff4b01ffc7fff8
  | 1, 0 => 0xa8dd5273ff91ffe63e80ef500ae7d5b1f57328082281816872bf0a02c15f850160
  | 1, 1 => 0xfac3ff707fff4058f74ccf738a0605a1caf03d2c00000bfa73ffff4bc1ffff7198
  | 1, 2 => 0xa8c1527057e74058c00300007fffd5b1cfffead8c5501e920140f0b43eaffd0167
  | 1, 3 => 0x5cc00b1ff9f56c7fe84ffd09fe455b18fffe8083e691bfe70033000c75f9fa5e3
  | 1, 4 => 0xff23ffce7f81ffe03ffff4bc1ffdd0100fffec7b3fc7ebfbfebf0b0ac1fffd0103
  | 1, 5 => 0xfffec2b1fd67ffb8c03f000fe0002fef8cd233dce29195687374fcf73ea0405a18
  | 1, 6 => 0x152403bff6158ffffab639be7d5b1fdf33bdce7d07ffa0e340c4301fffd5b1f
  | 1, 7 => 0xffffd2c000009c263e80ffd39be655b1ca8c1527023914040140f0b438ae7d0b07
  | 1, 8 => 0xfff3fffe7ff9e978143f0b4feae7d0103fffe8583f6f7bd7effffab63800005a1f
  | 1, 9 => 0x50302d0e0000bfbf3fffbbefea0785a7f50fc2d3fff9fffe7ccb7308c7fe7fff9f
  | 1, 10 => 0xffc3d2f0000016863fccfff395e0501005732ad8c57e74040fe80ffd015fbd0100
  | 1, 11 => 0xafcec2b1d7e1404000005fd01519aa4e0ffffd2f3ffff4047fffcab63841988463
  | 1, 12 => 0xffeffffdef99dee72ff7a160e00380007fffe80b07fffffe73bc8feb31dfc7a5e0
  | 1, 13 => 0x8f0280806f9f40400030000c1fffd5b7fafc3d2c07d11ffa62bffa023ff43ffe87
  | 1, 14 => 0xfff280807fff4040fff8ffff0aa645b1cff33ffc07f8140403fcfa0201fe47ff98
  | 1, 15 => 0xff03ffc0281e168733c8ee3319a467198101c0503fd61ffb83fffa02099e450100
  | 2, 0 => 0x57228080000088203e80ffd3f5f9d010000015271ff9f40403ffffff31de47f598
  | 2, 1 => 0xffffd2c076f1bd7e15cca0200affd0100cd2200806d01dea03ff0fffc1519aa4e3
  | 2, 2 => 0xfffffffe7ff9ffff23c0e4301f59ffee3aac3d2705460a9380830108c00e050100
  | 2, 3 => 0xff03ffc0669f9c67c000549c1be672180fffffff0001e0007d1c8aa23000005a1f
  | 2, 4 => 0xffffffc02b8156c03ffffff3fffff7b9cff23d2c07d61ffb837c0ef701ffff2180
  | 2, 5 => 0xffffb8cc2b9f56c7ffffef73fbe477b98adc352f07ffffffe2bf0ffff800000a07
  | 2, 6 => 0xfa03ff707fffffe72bf3f4bc600000063df3fbdcf8000a938c0000003e00180003
  | 2, 7 => 0xfff3fffe7fff56c63fffffff9fffd010000000001e6979c66f348debf1fffff5f8
  | 2, 8 => 0x573ead8fd460a9380c3711ccf5f87a5800000423180000019f7ccee331dfc77198
  | 2, 9 => 0xffffffc07fffffff3ff0fff01fe455b18000c0001e6919ee7ebf0e4300e1f8de7f
  | 2, 10 => 0x337bce3f6ae655b1f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 338 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 338 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 338 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 338 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 49
  | 5 => 1168
  | 6 => 2210
  | 7 => 466
  | 8 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff9889bffdef28b9fc2065e5f79ed0e5f71c64eff0be65b9e3f663dce3dcda5ae39c3fd8d032562ecf8b8bfec8b91100c8a54df7c7612793c33a0935bf567babb802458cb7c2a379b2b53419ac520a3ba033281091999d7f8d0e4915829d599c7f032dbd7ea0c2d26fdc473e6a6b9dfc69972e3d64f12b1858c245c94d83e6f34cd5cf884a704946493ba3a943eea64e42304a013a14bd2a33cfa42933b6b2cd24a9df5019a4646e1963c9ec18fbce041477554b0e76babc0e271c3a0c68bfed0829cc4c
  | 5, 0 => 0xc7f22610c7a271a0c5ad6db0c0f34a50bc0165a0b4006370b2d37360b145b990af1ee9b0ab94ae50ab3d4360aa48d4c0a78a5e60a53b1a80a38c9810a1c01eb09e91a72099f7e66098839c90954e06109096d0008ee9ef508c609e2086221b20830136f07f233f60752b5280752133e0746f60206e22582065910130631bf700631958a05f0dc6f05b855ee05b67d3b05a96de7058fe46505880a450508361804e97fe604d1100304a30e6a0478b769046b2bc1044e44ad041c008f03f0f66603688dc40322a40f02f994c602ec591102a1645a028e9d26026187230243d8e001f1996701aca91201991c31018e8e1c00ef531700b6c102003af8d2000d4ddc
  | 5, 1 => 0x1b05a4ea1aca19211a720e0c1a10c38b1a0ea87f19fcdcbd19ea1ad419e257bb19a4646e1981e1dc1962ae201920d99218cf6efa17c4138017a808b1179ea5da179d2b611744d28a1732ee101729e92f17149fe41702a26716f2164b16c3005416b552f51665ed5115b193c015939ace1542c8ab15170bcd14c97e9214700ca8145b447d145194c1137fdc2e1370d162135f5b9712f6678712ebbe1c129dc24812903608121b76f411dce56411d97a6411a32a2a11459d50112f477a10b14c0310851dce1069130c0fa8ef620f9ea8170f92bcb30f5e910b0f49110e0f10f2630ee011f10e8d862e0daf91e50d2f36a30cf7a48f0cb7c8ca0caa020d0ca5050e
  | 5, 2 => 0x2d1c8b702c19d1492c0b38ef2bf6e8582acc9fbc2a7948322a72665a2a5de6e129e72a4f298e4741294a298928f5553528d15c8628ba3aa62881d49d284942882748e4e4270bec3c2638306b25bcf4cd25b6c9ac2577a32c2574427925249b7b24f1469024eb69842444d815240ace2a23b5633f239e2736236e0b4b223a66102233900e21f6eb2a21b4f33021a0db1f21585d7f213eb13d20f9da9c20d3183c2044b57f1fab4cb81faa8c331f9c9feb1f88ee2f1f6ccb481f609b8b1e8492181e76174c1e3f81531e1f9d301e17ac541e09a7b41de106f91db4d3081d8fa2811d8d6eff1d7bcae31c483d071c3466721c1f256e1c0da7df1b5de11b1b429547
  | 5, 3 => 0x3bf7ecc13bbe91f73bb9d5a93ba04c273b9cfa2b3b8c8e133b576e793b520c2c3b1f6be53b10022b3b0bb7123a47511a3a2fbc3539ef9752396f66ea39223755390282c538f1b9b338d5db6e38d48b8a38671ec138312f9e37476e17371896cc36f3ffda36da0f6d36d9174b362a5f56361c826435bf566e35b8ddcf357151c634e8798834d838e933be1a05336e06553327125532d0f233324bcc6b31d28ccf319f5b863187f8fb317c2895317acda03175f9ab30cff24530b6b52f30821471305146322ff1a9912f9f757d2f8af6042f38649c2f3025692f2604472f1282542f0a6f862f0602762ed820f52eb5d9502eb216af2e5c9fe42deb890a2d8b1d09
  | 5, 4 => 0x4a91dbf44a53e64c49f754dd49d8ea5f49670979487ccac347c71e4d476ab43e4724981c46f6d18e46ecd13646309d204617139e4616535945b693b54567688344b15d90445e38c5445da16044363c4043a02965434f549e434d24f1432ab0f9431baac942f6c0b742dd37354262935f41fb39c641ec13f741e1173541d3a49841b87e91417a982d412c422440ea047b40bb848240b64eaa406c17604064196a405ea4e64050b600404710014016233a3ff8e5043faa620d3f97a8c93f5296dc3f28cce03eea7a0b3e73e5a63e2015ce3e14f8923db028123dafa0123d9a27c93d86c7533d6f326e3d16d9973d1521553d113fc73c83d0523c6f65653c2e994f
  | 5, 5 => 0x57278d8357112d8357063b5156d2bc0756cf34ac56c164b056911df756485ad655663098551ce4375518e6be54e4f1b354c728b654a5491b546a94925464297c543da16053ad3a4353a8910d53a6413b52901b7b527ae9fc52273bee520c43a151e6af8251dc704851a5e67b517afd6e50de7b3d50dcab0f50644f7a50438364503f735b4ffea7f34fd84d9f4fada1fc4f104d234eb22c394e5190914e465b704e341c414e17e8504e16afdd4de0f48a4dbb12004da6c2214d8b9d944d89c6894d662fee4d4e9b094d1e4e784d168a5e4d072c984ceebcb54cd368164cb9a05f4c94b2014c271faa4c067c424bca14724b2ca79d4ade08624ab4aedf4aafb27a
  | 5, 6 => 0x6413839b63fbf0cc63c74da8638f7dbb634c572f634a8f5f626d07c0626c17a26229d62562284c2f61fd1a0461d2c30361615ae3612be971611226aa606c85b36040d2465fb266ab5fa7689a5f9fd0845eb94c6d5e98e69a5e918ebb5e90d6ed5e5a9f295e10cc9c5d854c975d23d7da5cd640ff5cd4aca85cadb69f5ca73fbf5ca5eef55c59b22a5c4bc7025c1222845bf6fbec5bc017565b92d7155b66cb275b56fa845b0c4dc35b041cce5af93d455a95d7b85a64c40b5a5d08b45a162b1359dd31dc59b022cc5984d905595db4f65955ee205954b597588fe81757cbe90b57be753e57baf84757b4542657a28864575bfb8c575bfb4f572faa8b572b5a7e
  | 5, 7 => 0x7789871277321bfa772ca77676bcb9ba76232e3e756c5d1974daa429740f5e8f73e79fe273bed35473b7efa67377b22672ea4c6e729ee4007287d8397167d63b70a4fb3e7069fca37056ec05705073217026a4b66fad16566f6cc0ce6f36f0fe6e4eb4c96e2ea8d56df8b9b26df6925c6def90ba6daada666d5cb6096d1fc2f36cf84d1c6cf530866cecc84d6ce020e06c7e17916c3ac7186c1ed9c16a6efe646a11d46469a14833697987c669443b2868e368a968bae2d468936ee2684266346813567f679a16e3676bec18672a29276658f8946633304c65c5c65e65bed4b665a40b536593966c658da4eb657ede0b654d88d364f7af7d64b9fae564a11367
  | 5, 8 => 0x85388cc984e0bbcd84c721b88443a870840416e283d52f2883b1e69483a16aa683991d1c838ffdb683829c14836df5878349cc3c8303e68582f94cad825abc548213f09981dbe7e781838f10817db50a811d777f80ef1b7780e7f0bd8084cb73805e46808037d3bf7fec20777fa074737f3966c77eee7d127eb385337e9520dd7e0418e87d9e181d7c9d74207c979fec7c4a96577c4874ba7c4141777c3742a17c1ba1ea7bf7f0897be996867bce51fe7bc62dbb7b86ccb67b5768557b3fd3707aec3c277a1d572e79f6962379dd649d799ec5277967b37979453f917914af05790d8a72790be4c778f9c90c78ed9ef778c1a597786be01b7857869c782e7ba4
  | 5, 9 => 0x910c094c90fbde0990a5896c90952b39908cc9bc9022b8278f8969ac8f6f92df8f6cddfe8f526a308f4f16de8e99eb9b8e2bbfba8e29fe1c8de92f0b8dd5f3418dccda048db1dac38da270e78d90d6348d8e5f9b8d6613338d57508f8d380eee8d26087a8d05f8048cfef7b88cfb861f8cf2e4928c53b8008c49f3738c0fe4ea8c0c22868bf3afb68b95354a8b3897228b21ff418ae5bdd68aad38f88aabc59c8a5196998a22fba389ab87ce894520d4893fdee989005a1a88df73298893feac8873e90b883b464188382c7f882b5b3287cb42a687b821bb879307a6878813928722d77c87038e9486d8dca886a4352385f6345385c632078572862b8554ca59
  | 5, 10 => 0xa0ee7ab0a084f207a05b3eeaa045b99ca01952369ffba9289f90cd649f835b539f68d2479f461f919f3004f49ef557b79eaa79939e97fbd59e901ba19e169d1d9e105a449df156e99d3a90e99d33762c9d17a1159cbf53bd9c537a559c4597fa9c147bb19bf2d9049bef0a589b96b1819b7999689b5e1f6c9ac9f35c9a712aaa99f6107d9979a3b19913e14398fa57c198cbe0d198516f9e97dd1a2c9664082295fc684895a7733b95715d0d956c20ec9531e87b95144ff094f5afb194f1a92f946d889b94509e0b940ab84593ca843093a486c6937d66ff937a063792dd40f692a2323f9293d432928a9d5a9261473f9232448392147b8691f3593491ba281f
  | 5, 11 => 0xac8443ceac5eed54ac4c56e3ac39e256ac1863eaabf840e2abd3e4c3ab7d2437ab7ada60ab1d7c1faaeaab24aa9d616caa98285caa85cc87aa6d15c3aa4883cbaa2fb46da9ce8b64a9c4cedaa9b84efea98819e8a97f79baa95b35d9a859e0b9a84f624da835d8cba7ee5c98a7b7800ba7b35a76a7950685a75f2734a66c8552a617fd35a5f79b7ea5ad9864a58c4219a56f66cba541848ca5200450a51f1ee8a5000317a4f2595aa4e01856a4d03cfea4b010aca4978dcda42db614a3edc583a3ae2370a388997da308c9a8a2ecdc51a2b8e809a2b4f009a26f7b2da2699051a25301fba24a854da245024da19955e3a17c5082a17ac769a117d3d1a0f3b4ec
  | 5, 12 => 0xb9d4ac84b97d3294b9276829b90e63fcb8bcac4eb8a4108db8904d17b8719f96b85bbed5b845d6afb826042ab80de697b7db7aadb79561c3b77a1c22b7621e99b7453f1eb70a2e66b6b50649b652ccb7b64c5587b60fdba5b57c6108b55e9b0eb5393358b51210aeb4b60726b46faa19b46b391db4339179b3601d29b2e6dd8db2d6715eb26f6a28b2213450b1fb281db1c7db6ab1ab0259b1899fa3b1741b10b15cb15fb11d7817b0e86dc0b002a629aff5503bafe4e142afbe2037afa62509af9fa145af8998caaf2f9bceaf25892caef566a7aec15320ae892fabae7afdd8adf605b8ada43ed5ad9dc5f1ad932d0fad511126acf4318aacf4252dacea080c
  | 5, 13 => 0xca448d70ca40243aca01fcb3c97f7f5fc95d37bac92f49cfc90d48efc8fb76aac7d00106c7bae348c72b645cc700f1ddc61289acc5de8145c5cf1f01c59f0ba7c4f26c57c46175afc45f5642c3f18830c3f187f3c34c6083c3237253c321ba90c2ed928ec29077a3c28e146bc20ac5b3c1fd1e16c1f65c35c16bd900c159428dc113c41ac1002136c0e98955c0af9c1ac0a228fac049e9c0c03ee1e5c027a3acbff15edabfdec9acbf5f5862bedd7a9bbe02d055bde0fa24bd98ef7fbd568359bd48a95dbcb49ce5bc884c21bc71a0bdbc4b0027bc4088bbbc2b9c94bc27d642bbec5611bbcf1ee2bb13298bba3d6479ba39fe69ba3084c2ba262c2eb9eee2b2
  | 5, 14 => 0xd9351a44d8bad0efd8b46665d848c9f9d7e807d1d7bc7d40d7945daed6b7984dd692166fd6613413d651c36dd647aa91d62aee63d61b9b9ad5f96a96d5e5c506d58f97c7d5506f78d4da759dd4089379d38d564dd34f33f2d2ba3660d24569e3d2113e3bd1efdcc9d1eb0928d1d78001d18b2b14d14ca156d0d5f3afd0917be0d08ca72bd07f94b1d029525bcfe1e3d3cf8059f7cf40ac04cf2cd44acecf62bece9cdcbece762a6ece0540f0cdec8bd3cdec38dfcdbdb488cda103b0cd8d3c20cd5a0aaecd320ab2ccd9da46ccca6ad8ccc71312ccb95bc8cc971423cc7575cbcc7299dccbd2b566cb1a2cd4caf9728fcac5fe8bcabab982caa62a69ca66a291
  | 5, 15 => 0xe576b9d3e55122dee535de90e4ed1340e4bfd567e4aa83f8e4a4d498e4471e6be41acda7e3dd81ade3c91b9de3ac309ae34ec782e307e4e6e294ab90e25df9e8e16b63fce13b1853e0e50633e0d24a60e09c8df4e08d7aade0561c78e043ce32e0293869dfff255ddfcd4ecadfbccdfddf8c58eedee39130de868e92ddfcebf5ddfc4f50dd7fcdd1dd7ae48add160560dd0a9167dd09f1c9dd087348dd03601ddc937261dc7d57c4dc155b50dc0f871cdbe73e1fdbc23378dbc05beadbbf2592db5a576cdb53cc2ddb0b77d4dab9a4a8daae03a9da876d10da52c9efd9f8a273d9f77fbad9e1654ed9b54f97d9a4c37bd99b107cd98186fad9502391d949684f
  | 5, 16 => 0xf1b3e025f17efca4f174dc9df164c3dff1619402f1488858f0c267bdf070a657f04cb687f0432384f004ee8deff56ab9efde74dcef9c3698ef488259ef29c165eec6adb9eec4666bee7f2241edd570abed7c3bc1ed74807ced63cbdeed42a30bed3ccb9aed1a5817ecd024a6ec88cb0dec0735e8eb9fddf1eb8d48c3eb8409b6eb74420eeb0b8e28eacc7218ea5f12aaea2bd80cea012fdde9e3c2a4e98f793be96e513be96b8fa5e95d20eee8d69186e8c0e725e88d7d2de8653708e84f650fe842d56ee83c2d76e80be5dce7ecf4f9e7d56014e78e26e8e78d12e4e76eac82e753fa79e6dc30a6e69fbeb7e69f2c6ee675ff27e600b6d5e5d98053e5c0f458
  | 5, 17 => 0xfd6dfafafd2795f5fd0ff0bcfcd8f9befca003c5fbe7f6d4fbae6f97fb96a915fb048a3ffaef2b1bfae1b578faccfe9ffa95fc2dfa95c270fa472eeefa4511fdfa01efb5f9f174ebf9ac2fb7f95e7a33f8fcb5e5f8f81847f8e944a4f8c45ec5f7f09749f7e3367ef78ae619f7419bcaf7336314f7150a6ef6f63e66f6e7233df6b5e64ef6acffcdf62f5e44f62884e1f61173d4f5b8e8eef59b0184f53d365ff5247a5cf4f26856f4afda0df47c9a06f4578136f452d235f4118dcbf3a88438f369625ff3469011f3320809f32b62f9f31927bff2e977caf2a86389f2a1fc19f257994ef250928df238abeff21af5a4f210bb7ef20359f6f1c6d018f1b88bed
  | 5, 18 => 0xffc986c7ffa9719bff39f59fff3065b5fefba80dfeae4e27fea34f36fe9bb8acfe97b94bfe3fe84ffe36dc25fe29c508fe0d02dcfdcc85a3fdbc2385fd94e93f
  | 6, 0 => 0x6b133cb06a6168f06922bef068ca26d066da5f0065acf910650fd640641460f05afc93705ae651205a96de705a72fd6058fe465058847cc057e6b8d057b9d4005616d1d056137be053891a105361b0c05353e5e0514ee4f05138ccf04d6d11304b0da3b0435f9640401eaf903dc8df203d375ba03b7968403b4c4da03a0403d038afbb303890e0f0379658e03649d700352024a0301517902f994c602d1281402ccca4002a1645a029e8056029534ea028140a0023cffdf023a23f0021a9763019ee9320180eee40171f03a01487c4001468b47012b0094010505fb0101d65e00f3904e00e448e400b85f2a007e1eec005880d600345dfa00326c1b0012f3a3
  | 6, 1 => 0xe40927f0e3b34940e28fd9a0e1eaa860e10540d0e0805bf0df09feb0dee37fb0de2e4dc0dd0a4c30dbb5ba00d9bc4600d955a9e0d8a78630d8407540d25eaa10d15dc7d0d0e10880ceb988d0cce63120ca0a5620c8240e80c7f22610c7d2fa70c678d7c0c4291bd0c0f34a50bf0396e0bdc0e820bbbcef60ba270d40b9b29220b69e3d20b432dcd0b382fbc0b2c56a00af1c7830adf02e80aba589b0a817f370a7363370a5425c50a1745460a11b0e409dfeacd09d01d8d09bd6021098b4d37097b22780975abfc0941a120092674080923517c0914359208fca0ad08bc0d8108673eba07f750fe07cb011c07bfc32207baffa207a6a24307239e3707226a63
  | 6, 2 => 0x14f99a1c14ef6d5d14de6d0414bc681a14abc5461490d4a41452c78b1435616114313dd81411d72413fded1713e581fa13d66b1e13bdfd7813942d751377275b136930db1349d5d812f6657512f3178e12a2c9fe128e470e128872da127edd32127bf8c71239cace1218abb311e61ef211d7113011c8632011b590f411b37b981187e5fe1176efe11164114a115fceec115be935115886ef1156186d1146dcb311245d8e110a812c1100b5f310cd377610b74137109c4240105f43381047ecf11015036d0ffa72b80feba7040fb695700fa4accf0f9fdeba0f9401e00f7c6e260f49110e0f2f7dfc0f2a314a0f0fbf240ef6904d0e9f36a90e8e98420e77035d
  | 6, 3 => 0x1c0fb4e41bfd02731bf181331beb6c4a1bb76bd81ba79b191b8af34b1b5f9adc1b24daa91b0d84621ae6a9b31ad032d31ad010b41aae3e671a9f58811a74ad3d1a720e0c1a6a4a2b1a62c4691a58787e1a558ebe1a0ea87f19e257bb19a50bc1199f2bc4196f1ee61953025818ed7d2b18eb23cb18e54f9718d5e84618c750c718be188018b3cf6c18a94f3d187d8f6f17fa5bd417f2685e17ec674a17d9327e17b9864b178037c81747ef93173c536c1732ee10172126541720d1bf171b592b1702a26716f9767916c52f6016a3bbb01696946a1683b24116641808161da68c15e1e69c15c8237715ac595815a0be70156609b4154abe5c151a18fb1510411f
  | 6, 4 => 0x22d7a0e922a4b1e5223a6610222be8cb222a145e221b0c0221fcf57421e5d39421e353fe21de4b0821cebffc21c873e221c3601121b8d82e218fdabc2185dc32214b93ca20ec007520aee545209b4ff62093a79e2091f63020745a8a2073daab2060a37a2049d2cc20487984201256331fc4ee9d1fb93f411facb8561f9f0b141f9ac4421f829de11f57c60f1f2a5c971f17085a1f15cb061ee177821ed4e0061e8eebd21e78d96c1e2cc11c1e1a2fba1e0a5f821e09a7b41df9e6921dd36ff01dc24d771da25f031d92e6271d8fa3e31d70bd1e1d6753d01d3667181d04408e1cd0dba81c7f62d81c6435c01c60e7d91c2500341c1f256e1c1e1e601c139a9b
  | 6, 5 => 0x2b4d31872b13ed9b2b03c8442afe25bd2afc895b2ae799852adf57cb2ad312412ac1145c2a63a99a2a605bb32a1704bd29fb8b3329e43aaa29ce73c529c39fc329a70ef3298ad3c22988f4a62976bc8a297347f9296f9ffa2966ff6c291274e628bd821a28b930c12846b1d62842b051280986652800360327f6552627ee460627c7f5ed279f0646276b191027421708272f11302723449526efd9e426b5e28d267d034925cfde3a25abdd022574427925631d91251cb63825157a3824f14b7924c565e9249a1512246658272450b2f3244244162439f04923e9c987239343d52385a21d234f2385230fb4f9230ba6832301f35422fa2c5b22e1e22b22d8f44b
  | 6, 6 => 0x31f4d5ad31d28e0831ca0018319f5b8631739bde3165f221315b027a315a125c314741ec3130f11e311dcebd30e710b830a93f8c309ce17b30748fec30730705305d61bf305867f030378bb4302b5ca52ffc32442faf5bb52f7931982f64f1df2f64e3912f5fac832f4aba9d2f45ac242f3d4a832f01bb342eff09292ec06b532ea997912e8be8d92e8b00b22e6bf03e2e4cc1e92dd75fa92dc49a682dbd3bfb2db5bf032d8b6c982d55b0c42d555e912d532f8b2d35679c2d199d7d2d08502e2cdde00d2cced7b12cb952632c999f432c66de412c62f80d2c5399fb2c304d382bf6e8582bdc6b0e2bd1d9282ba742a72b907ffc2b7765592b54adef2b505de7
  | 6, 7 => 0x3a1ad8d539cf7df339cc30af396f66ea395285c7395098233940efa2392878a438f470d438e899f338bfefaa38b88ae838901a7f3848cab4383b123d37d9629c37cde79f37b6025237a4360f379a4ccd3763c881374baebc374878f837400ce8372683663710fa3336ea1f8436e0d3fe36d2a80236bc1c9236b08dcd368388973654b14c3645a9003642242b362be7c53623a790361d64f63602a4dc35cdb61a35ad773a35a2d5933593237a35832171355220483536883634ef909434da4762346a59a63434db8e3406307f3400e6f333eca6fd33d6670933924459338ab390331424d132f67c0032acd74432a7b33a32731c7c326b3445323d745e3205e4bd
  | 6, 8 => 0x418565dc4169fae841652c7940cc54ca40b127b2408d0d2d40594fc7404ea449402c9b03401bafd94000f4103fd834593fcfbbf33fbda6c43f84ea353f687b893f4a0a253ee302ef3e9c55553e8750fd3e72efb63e6ec0e43e4f292e3e4aa4293e3b74313e26948b3e084d953df64ad43df382973dd50fb43da88b793da7135b3da13f273d9ce2a63d8289b63d81b0ca3d6e2c573d5aa4fd3d5213f53cef0daf3ca7f3e73c78bddf3c7490ce3c6da0a33c19bdd03c08d0233c032a9c3bfd31913bf267513b74eea63b6bce423b64af123b576e793b502d9f3b28c1d23b26d2b43afda5203afcc8723adc66a73ad429363ad2bed03ace712c3ac6721f3a859914
  | 6, 9 => 0x4857c01c484382db483f416b48378624482dd17c4807ab6b47960377474a57734735c0cb472d45c8470ab2f146ff5dd146c8754846b7fec246b0fd4046a41d894672af5f466c4d4e46671f6b466023ac4648454b4642c8ea46309d20462daf784625a08e4617139e45f0cb5b45dc8d8145d2da7a45bf42a2459c1d884590cb5a457f4817456d3939456ba73d4544a3ce44e5385d44999cf1445c317e441f0b15441626ba43d9318343c6e0684391b9cc4386f196438160874380ce22437622bc435de18e434d24f1431eada9430718c442f6c0b742dd373542da9c4842d59a9c428fccee428d2e4b4269cd8042532b69424fa5db41da46ba41d06c1e41b18825
  | 6, 10 => 0x5084eb6c5084d2bb5061b4f9504e37ed503fa7425014fdb04ff25d8b4ff01cce4fb8063b4fa696b64fa254d74f9553574f4a8af24f4222d84f2a38344f2464004efe57524ee863a64ec8edda4eac10224e4e18234e2b8f8a4dccdb544d868cf94d4af6524d42742e4d3139814d15c1c14d10ee294cfeb0b14cf5d9cd4c9a35324c7768a74c1f97ab4bd2f1294bbd76264bb011d84ba3f42c4b8a6aaa4b4df22b4b0a01de4aeed4c64adae0e14ad7cb334abc2d084a8c00084a8168f64a6f9d344a4ec00f4a37336b4a2496634a21e74b49f61f1b49bc95e449b9948349ad79fa499a00154995e515498a56104970cc8e493d8c3e490921c648bdf19b48b42182
  | 6, 11 => 0x5784aef057739fe0574ce5fd5741dd3b573d0018572db98e572aeae957063b5156f5181f56da3b5856d3635a56c164b0569bfccf565a86705625c89f5619e38e56071f4555d9e04755bb59ff55a2e29655a2a075556ff8b7554397535518f21d55145780550a26cb54e8324a54e4f1b354dfc56454c7e922549adc595483fc3e547061935460e8b7545da6735407ed0954070b675389d78b5376750453622066535a8c1f5354a2a2534354f75329f937529ada1452928e33522bbfd45202ca4351f9b23f51f2dd3951e6af82519e134451918ca95166051e5142afcd51356abd5113558c510fac62510d910550e90fe250dcab0f50d3c35450cd2efe5097bce7
  | 6, 12 => 0x5f32d0da5f32001a5f10b2e15ecbf8cd5ec168625e98e69a5e837fdf5e81c4ba5e5e49815e4b18c85e10cc9c5e0f9ac35e09a81d5dee83095dae100b5d8f80015d83e51d5d747a785d498c765d4681f15d34cc855c2ffecf5c16ee815bf3f2be5bf08eea5be879b25bb444cb5b9368795b5b18b55b5966e95b3f2d405b38b71b5af1f2905aae514f5aaca2c35a8c2bac5a2de23b5a25a4bd5a1b90895a07824059d9f93f59d5a41259d2583e59cda37559bcea0059a5a379597a62735942a0165916ad9958f816ee58e90e9258d73f0d58d4a76858d02fc658c5430658c1b66f58b3d624586fd6e8583998ef57efe34557e5053057be753e57a8497457a065a5
  | 6, 13 => 0x67219c706718a584670f649166e558d166ac3273669d1fcd66977c59668c59c96643b58d66402f1b663088da662cdfd165c3bc5865a911276595a3c7652c7bf36523195664f7af7d64c6933d64b0ba19647f185d6467c4b1643589ab642eeec96407f675638bcb0a638a0c1f634917dd634254ed632b311462fe4fc8628871af6277460362657a4162630fda625fb24961e393d961d2c30361d226a761ad5a5b6199633c6174691e6173da80615f549861453bf4613533496132b2106117e7fb611226aa60e5074d60d17c1e60c4e68d60913a9b60735bcc6070ebc7604338f9604334d8601235f45ff763025fdcde005fd8988e5faeb4635f9de47a5f4ea808
  | 6, 14 => 0x6eb024076ea7652c6e72b8436e2ea8d56e0940f46dfabc486df6530a6ddefcc36dda5ec46db822146db7224b6da4cfdd6d828dc86d7d8c666d1eafd56d13ab906d1026bb6d0ef82b6ce020e06cacb9c36c84a0df6c605f256c3066c46c238bf96c0c3f446beb31a46bca2ef06b9134b16b8547cd6b27fb7d6b15673a6af01f846acf648b6ac63d136aadf5306a6fe8176a6af3746a51b02969ef469569c7776269a500b569a40b5c6966f6646951cd956935906969253ff168fed0ce68bd3f0668741d25684b788d6849dc2b6833f4b16832be596813567f67db8ad167d2b180679a16e36792ac3d67918a2c6762ccde67461a0f674109956728f69667254a60
  | 6, 15 => 0x7486cd1e74608dc0744e2b7e74420e79743351487419e2df7400abab73e79fe273e60f4f73dc82a673a548487392fbd07384dd6a73805da673774c1c736ab7c673646cba7342dc787342935e733a260d7329465973222f117304c75872faca0a72d17aa572ca5e15729c83647281564c7266d382725c5a2d7219e6e8721937e57206e5e27204dc4a71f6c46271c4bba57167d63b71471750714264e671186d5f70cb5ef3709a48e470824077705edff6705840647048d6886ffab5876ffa2a146fd089ab6fc4a5d16fc353656fc260496fa506c06f93bac36f7f5f9f6f577bd06f36f0fe6f1e6e0c6f0844576eef96c16ee0e4056edd27a56ed965846ebbc7d9
  | 6, 16 => 0x7baff10b7b439da47b0c15be7aed0da57adafec67a68e2b57a66fc7d7a4ed0b27a4229387a2ae12f7a2360f27a134c4a79eef98a79e9763a79ddb0ce79c81edb79ba337479ab6921797d52f57967b379795943e0794e7baa7914af0578a4c14978a2776e789ff635787614a27829b977781e0ff677c2c3da77c0b9cb77748f8c7762f0397753bf48773843f9772f8192772cb68d770e328a76ccd83976c17a0076b51d21769d883c768e4272767fc3f976575b6b7634a67376244b0c75ebfb7975e6061675e12d5a75dcd57775cd8f66759fbe6d7553144e7540f246753efa3075374a2f75347fec751b543074ec99cd74b3c61674b2041f748de45074881f92
  | 6, 17 => 0x837afb38835da4d3835abc04834534f0833d8da88329e051831acfd782fcd50682ed9a3b82cc691e82953fa2823124e482168d298204658181d8046e81bcd756819f81f9818a2f98817b0ff28151f4be814f6b86814a0f6b81205ee981073200810252a180f7c1c080bf41e680b280128047b8308006dffd800075717feecf987feb15de7fc0e5f37fba28d87fb720507fa40e6c7fa074737f9efbc07f8cc0867f841ff87f0206b27ef7c3627e4f3cbe7e2a97927e01af837df99dee7dd631057d93756e7d8c8e937d62a7a17d3521fb7d31d4147d00c8167ce43f1e7cd23d057ccd03947cb1d1a97c7887547c3a39737c33d7627c0fcf5f7bde9db27bbfbdee
  | 6, 18 => 0x8b68dee98b2d67068b2b1afd8ad1b0df8aafbc5e8aa3a3718a9f60008a8f73368a37a23a8a343b478a2cf1638a23defe8a23510b8a09c7898a0649c28a05310a89f7fbc789bd03a789b962cc894e5115893dff1889139c8c88c7b4cf88bf4757889245b988870dd7883135b58822085e88036d4d87d8f18987c58489879307a687848a618762c3e28752edfc8728a10887095b378706e75386fc89c286e3004086dce9bb86be1f5e86ba020786a7af5186a435238675887c8663bcba864a6bca86415843860b425985ec4934857e06388556609f84c5e16684c5bcaa8472cb3984319e2983ff3c1183d1e01083b6b2f883b53491838f031d8388a3358383750b
  | 6, 19 => 0x93b60d1d93989ec4938d61359354721593451e3193412b549330013f9327331792f4571e92dd031492917b79927d8a18926644ed922d183491de789591a0605f917bcedf9173a419916dcdb6916c85bd915c3daf91356300913072a390eb91b8908f99569071ac90904fc08c902cac2c9003d3339001bed48fc817318fab2dd28f8b541b8f6d2d8d8f21860d8ec562bc8e5832c98e2261468e120e2d8e0acc618e083f988dfb86978dcbe0b08db76d598d9cd6c78d6250808d40dfab8cf6301e8cdc54a18c8dc84e8c83fbca8c450a768c322c8f8c2210848c16bb3f8c14c4578c1199e38c0fe4ea8c05080f8bead2528be4cc038bd521648bac94fe8b7041cc
  | 6, 20 => 0x9b710cb19b6ac5ac9b62989a9b3f24359b2357249b011ef59a8bb4f89a5338359a52c89f99c2fb3c99a54ddc999ddcd29993434899897723995ed215994548939941458e993dc5af992db4d99913e1439910a1f19901af0398ff27d998f2bb2898d5d26f98cbe07998aced7a988c8010984eeb609845a4779836724198161c2f9813d6c79807e41597a4d52f979f7eae9799b0bb97348d9e97276cfd97233ca89721d772970309d196ac916196640069963d6fc295f5831195f0f0f495c6ffa795a8f474958f6af29578e5c1954fc74a95437004953b45e195215002950bc80e94f9d2b894dd9d5394d2f809947dcab9946a4f0c943492ea942e04ef94246b8d
  | 6, 21 => 0xa29eafa5a28fa68ca2869209a245024da2261213a1c67ec7a1c4a38da1851d38a17bf7c0a16c3686a145a79aa139b385a126a6f1a11f9084a0ca6832a0977373a08fa7bda06bd7d8a06a3b75a034f8f4a02712c29fd7adf39fd2f45e9fd0c2e89fcd9ae59fbc9ef99fb6d0a99faef6e69fa254ed9f48979b9f41e01d9f23346c9f0c3b679e325a1d9e25bdfa9e112c7e9e105a449de6a8149db8fb839db35b619d93b3d39d78867e9d69bf6e9d5a36519d52e1579d3b71db9d36b4d29d3204329d27d37d9cf2ee639ce595d49cd1e4529ccc3c139c888f039c7d44389c4036bc9c2082a89c1938909c1240de9c06557a9bd25efe9bcdf1409bc529e79bb01c53
  | 6, 22 => 0xa8f9c56ba8e73a75a8e292fea8cec452a8b9ed92a892be35a8640d78a84f624da848e060a835d8cba823e441a818b965a7e86e84a7e5cfe1a7db9f2ca7cc665ea7bd3ae7a7996183a7686073a76429e3a750faada74d65bfa6ded06ca6c95edfa6b44ec7a6b296d1a6a7635fa6a73267a6257e60a617fd35a5d646e7a5bf7563a5a745dfa58c2fe5a5823c0da5801129a568b28ba542ba15a541ae18a525a723a522d89fa51deef4a51ac1a1a5010919a4e60e66a4c4559aa4977c21a487ed92a4768d95a4637443a44d6ddca434fe06a432aba1a4123ea1a3ea729da3dcfabba3b47d6ea3ae8373a3ae2370a3a417dea37f62bba36816dea3332d5aa314574e
  | 6, 23 => 0xb019bbf8af81bd88af7a2840af664f3baf55dfa6af441732af42f712af1445d2aeff1c2daef711e4aec15320aeb5290bae966fb7ae962dd4ae8418a5ae4b5bc5ae1af280adb4dd14ad9adac9ad9a75f8ad97e301ad7e9473ad4ada1aacffce0dacf73a6bacf4318aace629e6acdc9ca5aca4cea0ac8e6261ac6dc0fdac635487ac2116deac1ee57fac1e24faac1c6f67ac146f38ac054cbfabf98d2dabd43452abb3858daba8b76eab8006afab4a3c3cab1cdda1ab0b1150aacabcc1aa9d4564aa8b451baa60fe60aa3d4fc4aa2c7fceaa0e7879aa033b48aa0107c6a9fc634aa9fadb5ca9cabb5ba9876f7ca97f40f2a96fda97a95037b6a940c4a9a925b061
  | 6, 24 => 0xb7ffbc90b7f046b8b7c05f00b7983c62b7965c42b7783a12b75b5db7b7403883b6cebc14b6c57d07b6b996e1b686cbfab65ac316b656a56fb6522288b64c5587b626eda6b625d094b5c990a3b5bc7b5ab56c21a9b56b9880b548be64b5317743b52dd36db50e0c9bb4faf66db4e52d70b4b60726b49d7906b46b391db45caaf1b4502f4cb4350234b40686c5b3dad92ab3d2fd2bb3cc1514b3cba2fcb38390f1b37fd439b37f8503b36863d9b363a27db358aa54b2ed113db2de50d6b2abc932b294cff3b27df39bb248a6f9b1e05bb8b1d4de15b1d0f85eb14b1a57b11c7d80b104dc88b0c49eecb091542eb08bc4eab0769929b06f81e1b05ee0eeb0306cc9
  | 6, 25 => 0xbf3be04cbf0f354abf02dacfbef7a065beecd4c9becbe1cebe8f3ee3be7e781cbe6e3ba0be3b731fbe310d79be07f550bdfb91c2bdeb0f97bde99272bde1813cbdac3e16bda0dcecbd880497bd7fabcfbd4c104fbd438b0cbd2a4df6bd0703b0bcd533e6bcd172c8bcc168acbcbc36e3bcaa8a54bca066bcbc865b24bc85a972bc4d537ebc24632fbc15134cbc08e257bbd0492fbbc8fe66bbc12426bb2383d5bab2167bba4e1ae6ba4c0f55ba3dfd29ba37939aba0c625bba05fa9ab9ff2479b9fceab1b9f6c2c1b9e8d267b99cb93cb9902437b98a0a69b9878c43b9844959b968f4bab932b118b8e1de6fb88d6a10b85bcb68b859688eb83c4765b807f33d
  | 6, 26 => 0xc62d303cc6174aa0c5ea423bc5e6a6bcc5e40ca4c5d27ceac5d05ce5c5aecc9bc5a3ae04c59e32cac56d5a1fc55acfaac53a7512c5263559c5262b05c5195ebac507ba1dc4eb5f49c49b647ac4856fe9c46f53dbc46175afc449e0cac4305310c3f18830c3cc50d2c396190ec38d12cec377027dc3657247c34cb012c31f4212c2f34348c2bab051c2aa303bc29f2387c2901b2bc25ae2bdc2555262c24b78e1c238e1ddc1b25c66c14bd1b0c12461f0c1002136c0f1539bc0ec8517c0e98955c0e5507cc0dab955c0881400c0734fb0c06b2d85c066cd23bfeb6912bfeb065ebfe19f1cbfd1519dbfbf85dbbfaf4f20bfa500d9bf677cd8bf63dff9bf448afa
  | 6, 27 => 0xcdc45730cdc2df21cd4f11a4cd39c765cd342c67cd28ab67cd14a0efcce85c4bccd23dadccba805dccab62fecc7481eccc1dfad4cc15f4c6cbfdeb76cbdc6ef8cbbd7371cba9b110cba44893cb8cd648cb716e96cb56f506cb5466f4cb38e721cb36eb97cb04c029caf0d516cad0e6a2caafa204caac5fc0caa3edaaca56ba1fca3c00b9ca37036bc9fa601ac987905fc954eb49c942223ac93e3c83c91b6331c908b568c8f42053c8bc95dac8b7bf7ac849636fc80026dac7fe9853c7fd0f2ec7eef38dc7eccc91c7dcc606c7c2ec79c7b99448c791691ac787001dc7853e77c762af4ec756fa31c75283dac70a5677c6d39360c68189f7c6633019c65da3a0
  | 6, 28 => 0xd57680fad5753975d566b803d55f4066d55536e5d552cbaad51bfb81d5199fced4fbed3fd4ebf4d8d4af6e71d46f2a42d45db04cd44e91f7d420e3e7d41b93ffd40006c2d3f9e431d3d71f83d3d10e8dd396532ed3910924d34b46c8d2ef5d91d2d94231d2ad1fe8d28898b1d25218e8d1fd94a8d1eadacfd1e22b2cd1db014ad1b99176d17462e7d0f33fafd0e8162ed0d1d1ffd0d157b6d0cb164fd0a61bdcd08351f3d0820db2d06145d8d028ea4bd00292edcff45cc6cfe3313bcfe1e3d3cfd813ffcfc3950acfc0bdb8cf99e309cf7af00acf73437fcf71078dcf4cbd80cf1cedf0cf054fc3cec1e1d5ceadf052ce51b5a5ce3e9c92ce240600cdfcb439
  | 6, 29 => 0xdbbf2592dbb410f6db9dd0fbdb97fcc7db657eb1db5e7f4edb51547ddb303c9fdb00ae31dafb7951dae446a2dabab6f9dab9f437da96fceada8b8117da66b141da548d51da4f77a6da36196eda0c67acd9fd5f50d9df6eb4d9d9c8b5d9d45671d9c826e2d981b566d979ea61d975ad84d9508552d94d0915d9483510d94700ddd91be42bd9119119d8bda17ad87057b2d865d07ed8536ba0d84e71c5d7ed9c27d7c2ee4fd7a900cdd7a6bacdd78c2da1d733c09ad714e24cd7104e0cd70574bbd6927b3bd691d8ddd67d5215d66be8aad64238dcd6400df8d6287913d61d95fdd6169a2bd6132cacd6032d7cd5fc8308d5f3b2cdd5dc1de8d5bd9ec5d583c511
  | 6, 30 => 0xe3be9f8ae3bda8dce3a302b8e38338ebe372d130e3655005e35cd0e7e34654cee32707bae2c1ab19e25df9e8e25ccc7ce2354b11e22ade9be1e8a0f2e1dbf94ce190cff6e0f3d9a7e0eb83bbe0dc44c2e0ccfef8e0a36057e06e05bbe061b3a0e053340ae04d4382e030e0aee025039fe020d30adfde9223df833448df7fd912df321008df16e2f0df0dcb2cdefc6026de9ee2e2de9ad4b5de9941bcde971f2bde5a4849de437bd3de348b6fde1cd909de0ee10addfd62dfddcca361ddb8521adda32940dd60eb97dd5822a9dd3e05addd38391bdd091a9bdcf70445dcf4c96cdcdb3feadccb243fdcbcbfbbdca7b937dc8d77f3dc7240badc2862e5dbe6e408
  | 6, 31 => 0xeb63e3efeb313c31eb039753eaf55d81ea9aeb45ea31a50dea274c68e9f8e55ee9bb13cde97bd03ce94b1b05e948456fe9475e4de94453a3e92fedede926e1aae919ed6ee8eb3cb1e87d4502e86a94b3e8555a53e8457dafe7ea8010e7e1fe44e7cb4b19e7bdfbcbe79795afe7827e65e7661fcbe76098bfe75f56bee6bd360de6a641a4e689c3dae6676291e6577042e6506356e645f105e610f9a2e603456ae5e01105e5cd0bbae5b16048e59e74eae5963330e5832b9be5591707e554b453e54bdee2e4f3e996e4ed1340e4de95fbe4bfd567e49349e7e4780461e44287ece43f81d2e432f9a3e42db610e418dcaae418a723e412e5d9e40ae089e406db61
  | 6, 32 => 0xf3adac55f39f7558f395a70af37aad20f369625ff354282df34f8eabf31c231df30b1520f2baf216f2a6c913f27d862af217a41af20812cff1eff7b3f1ef7f8af1e63184f1e45ebff1dc9d60f1c92560f1766fedf11a11e5f105962af0f9fa95f0cd2709f0b9db06f0b57935f0b03193f0a01b43f09d89fff049fedfeff74a55efbbb5eaee9be4f6ee750a47ee5c65ecee109c96ee075b1fee03d179ee01ea89edd570abedd4f3aaedcc9347eda648aaed698ceeed646bbaed385e7bed1a5817ed116a37ecf9848eecf4f036ecebe0cfecd2e958eccfa714ecbd7b82ec94a6d4ec8120f5ec1bc9eaec19ac9cec16c0f4ebe380a4eba23452eb8fab93eb8409b6
  | 6, 33 => 0xfb184a31fafbfd88fae0e8cefaccfe9ffac24d90faa79ad1fa8d29d3fa8c0fccfa6469a4fa4df55efa4cf9fdf9f6cd25f9d66c4ff9d04ed0f9c9b485f99d597df95670f4f93e1e1ff923c680f91d0e8df906e46df905b447f8e944a4f8d79b7cf8c3769ef8b75146f885d502f87fd4adf86aae08f826bdbbf82262e4f812dd0cf7fd9f15f7f587aef7e613a2f7e59e44f7d8e8e5f7cc09e0f7ba87a7f79e24d3f7974364f7789295f7561690f734eca4f72fb610f6f995def6d75d39f69f542df68fd81cf6891439f6875c01f63e28f5f614e0faf5b8a67cf50feb82f5036a60f4f98a48f4cace01f464486af44f7aa9f416d68ef3f81f52f3df84dff3caeb97
  | 6, 34 => 0xffc986c7ffb7a247ff72f83bff6f850eff5de535ff581883ff4da023ff34a24cff166e1cfeffb38afef6d3e3fed4d303fecc9ae3feb51ee1fe52269afe24fcc1fda1a749fd811e5cfd6ebdc5fd3fc563fd1ea46dfce54d30fcd9e891fca63195fc8fb34dfc5bab67fc495cb3fc2a3ab4fbddde87fbdc91b3fbc2ce4bfb8a11d5fb37e22dfb1f86a4
  | 7, 0 => 0x2194e8c9214b93ca1ff92f211f829de11f1124c81db20a241d26e0d21c8c6d131c1307991bd883b61b4ab5af1af698e819e066be19ba1ec419756bba193a5b4417e3da931614cd96160fcc4615f49f2e15aafbc6158fceae15118c4414f99a1c14de6d0414b23fdf137fdc2e12a80b8812a2c9fe12550207117b9b0a11517b4b112d08c510c838450ffda3820fdb77810f37dd2f0dff79080bde243f0ba2fd160af1ee9b0a53b1a809e86dfb09c790d609bd6021097b2278094cab300912d0dc069e79f606779f470639a976062b20790628cfec05a96de7058847cc057ad9f905616d1d05427a1e04e47804049d523e03eda5ec0345a2390144182d008b727d
  | 7, 1 => 0x413b5f0540c3c81340a89afb407063f94058deb63ff40e363f84ea353f42ac8c3f144ed93eeadb903d3837b33d1f024d3c78bddf3c6da0a33c08d0233b576e793b28c1d23967ca513940efa238551ee1384fac783815205b37bdd5033766734637397a4e36cc900f369b90633645a900362a5f5635fb084335d42d94349424f733ec86d532dabc3132acd744321432e1316976a1315275c33059e93d2ece6e812e6961b52deb890a2d8211bb2d7d106b2d2846762d1da0a42d183feb2c66de412c267a9e2a888a8429af788e2966ff6c29116a51282fd1562823b51a27f7ce2326e19bf926cd203e2694b11d242e517f22e1e22b22bc7a4a21de4b0821c36011
  | 7, 2 => 0x6b0cda836a9a7a2869b4311168f4ceb26832be5967d2fe1a67cd6ed167918a2c6779fa3d67219c7066e558d1638866ec637a6c02631ce8a562674b9460e5074d602b33ae5f507eba5e850c2e5cd99eb85af420615ad8f3495a6022245916ad9958a11c4f583c4bcf58310c3857be753e578aea2556115ce055d9e04755ae3e4a5580c95554ce01505406ddd25246ecec522bbfd450d50e7650cb257850ae33c7502e92734fd121974f66dc0f4d81105f4b82ce114ae581bd4a08bc2349ad0c0e4970cc8e4942554648f8b06448bdef8947971c9c460f770545dc8d81456c5a9345512d7b443e8d7143aa6ef042d59a9c42be05b742b403ca42b322a1428384d8
  | 7, 3 => 0x87ba674d87659d58870a39e186db63a786a43523855cdd6b853d32d1837dbab68355181c826826e8820e193782035668819395d9816ad5498151f4be80538a1c804e88cc7ffebd7f7fec20777fe9b84c7f841ff87f3856a27e7bab967df55b907cf4cfdc7c8fff5c7c3a39737c1933297bde9db27b86ccb67b34c34d7a2ae7427914af0578fd1a2078a4c1497857196b77af344e7620d9db759fbe6d73d43186737400997353b39b73222f11726164867234d19e71f6c46271d89de471c84d1a71bd70cc70aa25dc704d23286fb56d036f36f0fe6eb024076d6cc8776d13ab906cee0d7a6ce534486ce0611a6bf371d96bca2ef06b95402e6b6a5fa76b4aab85
  | 7, 4 => 0xab087c5aab028499aa738359aa585641a90a1d72a8d480a0a892be35a86fb020a8640d78a848e060a7be4e76a56115f2a50cf6aaa4f920a9a4ddf391a46eef40a413b06aa3f167cea3a686d7a38c974ea37fac28a30461a0a2db35a4a2d7b0cf9fa9b1759dfb7ec59db35b619da04c4f9d85706a9d84e4199d0893a99c21b0549b0231099a099c7098f2bb2898c5d9dc9774e46f96ac9161964cb5f7963188df9587ce5994d83cf5934b6f3192ce85cf920c23b3915af28d90253ae58f977ff88f6d2d8d8ebfa1028eb098a68e7b60388db76d598d09674f8bf27ac28bed52b38b6a6caa8aafbc5e8a8f73368a37eba78a2872cb8a2530878945e20987fdaa9c
  | 7, 5 => 0xd42c471fd3ae3228d3887c6dd37ae575d34df61bd2ad1fe8cfc0bdb8cf924670cf423319cf0cd2a7cef53eedcea5639bcd6708c2cc6d2730cc3fac67cc33711ecc0856b0cb56f506cb17515ecae5c4f2caa52767c9c5acbcc660f9f5c6174aa0c532dce7c2e989f0c2ce5cd8c20ac5b3c1e0c77ec1d923f7c13068fdc095c867bfd1519dbfbf85dbbe8f3ee3bdcaf761bd5bebfebd1a7810bcb27791bcaa8a54bc85a972bc6664ceb9c6c625b942854cb8b5244fb79f8e82b784616ab751b9acb716f59ab6522288b623ab40b4d26842b4b73b2ab469ededb37837a0b3515cf1b2fcac0fb2ce1606b0b497b9b0165ac6afab1719adb9fa1cac6dc0fdac3f49b5
  | 7, 6 => 0xf5a92930f34f8eabf30b1520f1ebed43efb05c7bedb8d4bbed387f54ed329c60ed2fdec6ed04d362eccb0e46ec8120f5ec4c3155ec224d2aec19ac9ceaf55d81ea5d9077e9f8bff7e9475e4de8d5bbe9e874b84be8457dafe78a70b2e5926511e57737f9e50ba146e4ed1340e36264dde34b7d3be2e6acbbe2354b11e1e8a0f2e1ccd6d3e14790c3e0288874df321008df1b7ab2df16e2f0df0398c0dee86ba8deaec489de5a4849ddfd62dfdd60eb97dc9e6a1edc175a6adbed0874db9dd0fbdad67346da8bdfaeda56ce15d9a484cfd975ad84d8de0600d8310eedd74381d4d721471ed62112c1d5fc8308d4fed372d4bc95c9d4ab1eebd491179fd4683e24
  | 7, 7 => 0xffba396cff78601fff45136cfd811e5cfcffa936fbf2f866fb710033faedbf6dfa4cf9fdf9f7dd24f8333900f7ccf55ef763b84bf6b8ddaff6af1dfef69f542df670dce5f5b2ae6d
  | 8, 0 => 0xec19ac9ce2354b11d37ae575a7be4e76a2db35a47f3856a2578aea253f42ac8c2c66de4114f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x210069000000000000c002801c402003000a2030000c051008004110080c00000000020031006201001a2051018009100880c000501c40000048c52000010205100d44c4028c0c00400044060034080203001a0041018008003880c000000000800320802030010240101800c020080c0000004208000000000262a10609800000803880d8a4818260000310802030008040101d20d1008c0688688046060020006203
  | 1 => 0x21060901800d101880c0024014406000000000500102641008000a03880c006000c4020000806203001900510180081200800006400c402003204120300000208800010c008800002098840600420c12000018820901800c5028800006201440600024082030000405100800060388040068804402000180e2030000000000000020188040068804406003100a2010019003101800c401880c000301c4000034081201
  | 2 => 0x1003101800910088000062900400000400e2030001401100000c5304800006810240600000021000019005100801042048040000014206000008010300180011018000830080c002401c406001044020100188011018009003880c0060004402000004010300208011000001102880400429804060002002203001a205100800c800880c0028004406000400a20300004031000000030040c0062804400000280e201
  | 3 => 0x2007100800c0028804006000c40600014c52000002440101800c002080c0064102406003408520300210209018010801480c0062004402000080a20300102601018004130080c0060102406000080e2010000003082800000084140062814406002400e2010001c011000000e0288000064010406000180a203000000408180000028400004299040600314022030018a2090000002028800004000c4000034406201
  | 4 => 0x10a051018000030440000648144000024006201000900310180081310804002081c406000480820300000030808010021480c004090040200000021030008005101800800088000040990406003140620300092241018008512080c0000100200000000a1040008205100000c9008800000301440000204c020100020031008004800880c000101c400000080e203000a007101801002148040064004402000440a200
  | 5 => 0x10a0110180090304800004000c40200204062010012001101800d012080c008418a4000001802203001020710180085210804008098a400000280620300102051018004102880c00800924060024041203001a020901800c902880c0042804400001440a20300000400808004100880c004001c40000104022000010a0710180051008804006098a400001440220300100051000009000880000000042020031048203
  | 6 => 0x6208080000038400000018020200310812030020062900000810088000000188206000280220300102031018004101880c0008014400003240620300182011000005002880c004080440200120802030019040900800c0104804004280c40600214c4203001020110180006008800004880c40200320482030019201101800810288000042814400002040e20100210011000004830080c0062082402003040a200
  | 7 => 0x64880000d10288000000092206000000610000182031000000020440c006280c40200244022010000040880800002044000068082402002000a203000000288180000038404000018a20600214c4201000000508080000320404000008020200044062010010a071000000030440c000000c206000008510300000628800000003840c000010a20000000c110100000208818000010440400001902060014002201
  | 8 => 0x820510080000020400002081c40200340852010010a01100800c0100804002080c40200000091000010a07100800c900880400288044000021406201000820710000000034400006080c406003140220100082621008008101880000001082020031481200000002408180000018410002881440000000c5101000006488080041300804006480c4020000085101001a201100000c502880400001922060010002201
  | 9 => 0x68080402001000a2010010a6010080040038804006480c40000000801040008003100800c100880c00608044020000009103002126290000041008804000011a200000000a1050002205101800c1028804006290a400003040a203001882010080081038800000000a2000030406201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x701c10010081c1a010380402010602c1409040040401008040407030080a04018080200
  | 4, 1 => 0x70104010070901c22020381c1007008401e07
  | 5, 0 => 0x150a450081389828251208c44211003440080407c3c1d0e020341b0d06430170b0542813
  | 5, 1 => 0x1e8f0763a1189c74301c86c0e380a8dc6c351489c681e198c84e31180bc042d170b4582b
  | 5, 2 => 0x412c4e4a249208e19158203846040788a1e2210c4a0a058f0540d0f1080241200fc763e
  | 5, 3 => 0x20820aa291b9004a272a0c0a646138204e2529148a2500f0509e28270789a36139301029
  | 5, 4 => 0x402038082e0989a3c0f078b45b2d020b2401290c7c552c020ae560b8441056228342827
  | 5, 5 => 0xc99c866632820102d320206e63208982c62190304a2723820c26004064be2b041786c5d
  | 5, 6 => 0x4138e2703101c4c380c86428260b1183c6f041b86c6d1c8204e08349b0d66a349a03808
  | 5, 7 => 0x139682a74139ec327a3c9e0c0773b180a637040784e083a894e8622b020e63539040ac53
  | 5, 8 => 0x1e0210281400ac70370e0f038633f9681014181d0fc4f2093cfa662e1701a192b1f03a70
  | 5, 9 => 0x2a89c788a0585c7a082587878893802110881e170100e0421d0c57138b908854220d0408
  | 5, 10 => 0x414c5210490203891480351e3c042391a341289428080d9a0744f0f2306c0f2389c108b
  | 5, 11 => 0x78352e54079f812620d08c604e4b15c54951287810531e144327e0f2512660041182e0d
  | 5, 12 => 0x18264c638068c8162f208204e68448ec10194c1113008040d47837139006e280a8b87829
  | 5, 13 => 0x220704e0d3114044080f0fc28430693d283c041406c170b10450431e1980e9a06a682e47
  | 5, 14 => 0x4020163a448b53a3e1f8a4482e37a7078564ba6c8c28321e0103705940324b1e09c3c08
  | 5, 15 => 0x51118a6411e095420d5016810224f8210a3a128c04e112827810272a0903c3c04134162e
  | 5, 16 => 0x29a9ca45604158aa7e1d1807c1e040642e171b298860e2689c781e13a941074520794625
  | 5, 17 => 0xe874100d0b0ac4e84068c01029040f01008040180ca8040201026428a43c27419888e86
  | 5, 18 => 0x180e90670568e43c385605c105f558c01610550203c3c1390552080507810274714c5c10
  | 5, 19 => 0x3a940fea51b204fe230405ca04658214b8af2d1f8ac5c3d9584a27148204a940cab8ac66
  | 5, 20 => 0x25938cc62138f0acb30c2c88c3c0407410530c850d200120e47827270209c3906ac44a60
  | 5, 21 => 0xe0a532445b20810b5148f0ee0833224185c508c168461e1104a190b8e42c163e8b8a63c
  | 5, 22 => 0x30447e585f2f45c242d2f048190b8686c41422ec9e8a3f2e81a290c05d72b80406d6e7f
  | 5, 23 => 0x3e9183cc03e82010b505820303a188e85c0d0b86010bf1682146890aa10503f040207e25
  | 5, 24 => 0x2d07904072b1fd2c62270c0100262064fcc4041d140c33a09c3c08128f0900813b0810c1
  | 5, 25 => 0x129518a3106938741e1b820b4740688488081391078080d9b8103034020c457139383023
  | 5, 26 => 0x41004e852d0204e3c14820a09804094028c138541a4720104780f04230108403878483c
  | 5, 27 => 0x20b041171344c0804094480d041804a9764b203285118204ec70cb194618138b8521e
  | 5, 28 => 0x149805262260944e080a9819a0b238d810cc3032cc4750432912aa3a9201a08040501a56
  | 5, 29 => 0x1b33c4e2b0094caa74020b8f4742b0c8f45a058659c380b0352a0b1393410af010f12803
  | 5, 30 => 0x2a820106604104a883419dd0ad10b86da2d01389c6e080f021982f051604e4f448983c09
  | 5, 31 => 0xc9d016270c9d03a62041c0b8310f34c381e4210410473a8509e4349348d85c040e412ba
  | 5, 32 => 0x41b8c0601c8642c251b820ea210f18056664230810170b8f03cd43f818100020020fe1d
  | 5, 33 => 0x435c100c071fdac254789508ad5889478460c05cde553f094fa3c0d8adaa081c0a41058
  | 5, 34 => 0x4b084c4081e0a56089150f088d8221f410250f01c9c5636971040812a081072330b8103c
  | 5, 35 => 0x40f062101505c2c1e5a09410db1e0342e081b8d836da6c9803c41200201a0b148344c1e
  | 5, 36 => 0x2e32010840e058380830180781e043705408
  | 6, 0 => 0x42820b097711503c240f199c21970079be973a820dc1e213788c2706a84b0744489d3cdd
  | 6, 1 => 0x4a2844e390439c1ca17309c4e1d2c07810e5139d0100852391c29e2c38dbedd33198fe53
  | 6, 2 => 0x13bb51ae913bb04ee975821d4a70cba5421b509506c5050ba1d05670b842e1450a84a8e7
  | 6, 3 => 0x71b79e69477ba5dee92c38dde673325084df2aa50b0f278b90aaf02ab98aa660f3bc10ee
  | 6, 4 => 0xc820309733285de8276bdd420806bd92e384225dd0f57a37442284b99d2e8d0425d2894
  | 6, 5 => 0x13bf032970f37caafb73be8c094148e8521e7cb9c9ade3310832677c14dde660c841ce17
  | 6, 6 => 0x7fb85c2540c821dee704b7c1066731803ce673bf958df0bbf1bed90c9f9bafd4a079d294
  | 6, 7 => 0x331fc881e7687928ed33118b008333c960552aa5c660e6c9984ef213a51e45421064a8ae
  | 6, 8 => 0x77878aa274613870392d3b5dea37316030272c0a8aa8c3328432546f10542f13ea50b0f2
  | 6, 9 => 0x59c081b010dac9ce9704399d227508201ae81399c6cef33865ce390e2844f002a10c4eef
  | 6, 10 => 0x425ccee38309d430546841ba3c13a3478e14bbb4bc5676bb83c190f1d011044bc0c3227
  | 6, 11 => 0xcb98aae9738f12e940f1d5bc627089caa192313929078087832e22c065cc977b09dc4a1
  | 6, 12 => 0x3339d421d70908a909792dd525384091be682026488f213be92866330a4101e0425dce08
  | 6, 13 => 0x2c19928194f2f1d2947b0784c0813865cc1b0ab8614ff5d9f9e4580402010087389c1008
  | 6, 14 => 0x7b15430bf043a0b05882285e4a121160c0f178a5dceef20c2c4650333c8325474845dead
  | 6, 15 => 0x7789c1058428204e4c19a843c4c30065ce551b8220e2e0cb651afc218e8cc082103432fa
  | 6, 16 => 0x7b93432e70c935ee1e2c434cc19620652e7455bf1bc270cc10aa4004079f489044304e58
  | 6, 17 => 0x300204a1477a8456544682010743337432df4f07a1ed52a8c16add2b3ea1c5a06821b242
  | 6, 18 => 0x2c285d2e10f279d08b043883294043893a1906a52030173a51ce1e73b99ce606f0201017
  | 6, 19 => 0x778641ae350ae4a80873a85421e50821081e0882054e112879f8086f284a8e604285c908
  | 6, 20 => 0x4ba5ca0ea6f0cd42970a86c78942aa10ccfc74c41285080899ce557e1544e582abbcce58
  | 6, 21 => 0x2ac44663c37954cc2e6ea51e4c704020841904385ccf7040783d040f09caa9e0f3b8ce19
  | 6, 22 => 0x3825012677e160104289b90a8898903432fc331603c5821325286613b7c2e3c2c065ce08
  | 6, 23 => 0x4161d44d330f1be977b959e4dd3e821286613865fe4d203992ee7709d52427139d62827
  | 6, 24 => 0x30021ba1e13909c6ff6fb8432606f32c66270f0ad5408138750e27508f028627309d3c55
  | 6, 25 => 0xcb7542ed4bb9cc69713abccc5546a85f8088b02128dd043aa2a4c1e3784aa17785c4ee6
  | 6, 26 => 0xa8844e3a043f010a146a8432f771b79ca084a160aaf150821bc977b821e43c7d0792f17
  | 6, 27 => 0xf301ba971389dc2390b835ba1e0f0f01a278089c100d77b94543c2aa84a808139d0b0f6
  | 6, 28 => 0x70820305573bc81008043bccca179199c21b6fba5ced12a25dd266748203c08198ac10df
  | 6, 29 => 0xca5078df118f0cc8484161cafc84020a8943a954ccd90f020b85c768204e4273235deed
  | 6, 30 => 0xf0a528742aba1fe1d1502016f62119c4e190e961ee1e33821d02e2125038582c021de97
  | 6, 31 => 0x1e05c103c043843cd91e09dde554f0d928fd269fcb02771b74b4e87bb74c42633299be55
  | 6, 32 => 0x7708cdd0712b78d09421109ce190b41156080c82209182a86d281e4b879f83c6f955ce67
  | 6, 33 => 0x34169dea87b250b08a743c60ef13e89010fc04154a8270f2343c196f394aafa2139a1a19
  | 6, 34 => 0x7938860e72c09cac6d4bb846c4c7b02030540410810706f3bc4a1973155081e040943219
  | 6, 35 => 0x2c3bc3ce90439918ff50bc91a080c8210a2b55a50cc192c020a80878b9c4a1422101cee5
  | 6, 36 => 0x80895282706b9dfe94839063208708dc50082c374ce192aa35d2ef7e250cc600589c1ae4
  | 6, 37 => 0x8d8655675138a474df6fba5f40833188cc2721bea34ee040a8b019728784e162c0cdc20d
  | 6, 38 => 0x708783ced33384cce18539c326676954aa1c4a021280d2c021c22750999ec580f25c1af7
  | 6, 39 => 0x5082052e70f02084197489dbeea738504f0b12b763a8d11bf216c6101504d1c2a1511aee
  | 6, 40 => 0x46c2db294043dc600b139084e1e8447dc80872a863ca10439e100d70a51fe5586a5dc49e
  | 6, 41 => 0x21021ce662c1084e3c13bc4326890021bc8526021086604020105570998cc0d2a8f1ece6
  | 6, 42 => 0x7e106424c50b4c78a16f37d420833079e255130544c1e4bba0cc190f020140b73b74aa97
  | 6, 43 => 0x7fb76100d0439d44603a90c323c918212e3c6d8208458913a492270416010090425db254
  | 6, 44 => 0x2a09d1a54043dd2e190405e4a66331612e08040dc67044b895ce940f404b07d72c9066e3
  | 6, 45 => 0x2c251cf2600250ccde4ba5032e96f398e0292a9c0c0ed7b865d26786864b8f620950a62a
  | 6, 46 => 0x158793cfc04285c8590402128e81385010e12aa50aa08331582ef204079d41c750203c08
  | 6, 47 => 0x5020ccdd93a512edd3389c4e5584155de08302d470e70699cde3c041091a4217379282b
  | 6, 48 => 0x2d3ddcaff7786484584a030523946955c225400e03c556e999ca554a250cc7f71b75d494
  | 6, 49 => 0x1e3fc10e72ab9c1a6504160e825320654297343791ae5739602add1307880f6333d84e1e
  | 6, 50 => 0xf251285873109e8547e3bcde194b821da556fbc812ef0cba83ce97309c4e67508794208
  | 6, 51 => 0x14b8df8e30f09c4eef2a87878420c8f02cf70439a54270c9183d291e25c00080f09e50e6
  | 6, 52 => 0x80bb43c7e3937410564b9609c8d791606e27040a0cce91489d1a1938199e496138203230
  | 6, 53 => 0x2aa5ddce36a198103c0437e08196e960840873bc8aa6275385c2946f1604e276e820e61e
  | 6, 54 => 0x2a0dcb92814b7ccc3304385c4dd711eccc5d0bbf1be506d3a418f29625e56fa6fb7cc01e
  | 6, 55 => 0x409ca80877820110b0e078cce94f3d83d072d064101972865bae1308b8b01874c28dedd
  | 6, 56 => 0x333bdc67e8396054087b8225aed0435caa584bb7928582c25c100d4a020cce97d225da1e
  | 6, 57 => 0x6b851a198586c2ee71386466e713b9cb0084a1052e27043a4b0260f25dce67042acce88
  | 6, 58 => 0x4035c419713a084084a156022721999e25577908162733154aa6650b9c10277d3e8c0fa
  | 6, 59 => 0x2a160841950930328d50b65beef48b981ae71e0225c241a4a04ae46fb64d0e63fbf0103a
  | 6, 60 => 0x2c28410270f065ee1e0f078101e148785258383c84ef70cbc9ce66313e9ecdf3814c72de
  | 6, 61 => 0xc99e1af62099ccc5473b7c3ce6558adde0877b9918e673a5dda501394df8df0f365281e
  | 6, 62 => 0x7b86432e76f06542274a2785c3c4ba51bd014a0f04f010c8202e271b954506e333b542fc
  | 6, 63 => 0x3f10810972a93410304a25cb09a0f4bc52941c225d20d123bd2808730f0a01e0f250b019
  | 6, 64 => 0x708fe3c603309d42632a834b0424f02010a12c25071082a4c208dd2a82032852a879d258
  | 6, 65 => 0x4ba8430970f378325470954f02705b9dce660c99928360f1b942424a07810e2044c5e419
  | 6, 66 => 0x7b89dc408748648cfc04108b03a753e9d45873c2c380814b7666194a365ce620ccc88c8d
  | 6, 67 => 0x73954100d3389dda5506ba44e392a82df8080409dec4250a843cff50bbde5344b8860897
  | 6, 68 => 0x6cd53e0d77999f8666ea5cb0977e285d227730cc5c2682390cc4250bb44ee7273918a08
  | 6, 69 => 0x4f1e
  | 7, 0 => 0xc8643c977287832081389c4e1e50a8610277889c3c3c0c89c3d071389c3cfa7225c10ff
  | 7, 1 => 0x8409dba1e468784ee42a0643c3c1e09c32e77b9084e19738643c270c9604eea333c84e19
  | 7, 2 => 0xcba032197f879c4191e09dc2271389dce272c234aa190f38d2e3c1e0643c1e0cba5bca1
  | 7, 3 => 0x83a79eeea0c86432197d06528190f06432192a9084e941e035d0df1e385c85513ba84e27
  | 7, 4 => 0x7e41010e70cb843c277119a020d71822101e2c09dc4dd2a3a5cc27720784e1e0f1504f04
  | 7, 5 => 0x7b879cea12a0784e1e068792e1e0c909f4586f8784e2719865ec1e0c8653c270c864321e
  | 7, 6 => 0xf0783c554a3bcaa942abb5ba3374251ed01710204ee41386608947e4044e1e1389c3219
  | 7, 7 => 0x1389c3c1e1387832087b864a81950c1c32e6138643ce74b89c4e190c8643c190c8643227
  | 7, 8 => 0x4a41caa270c89dff0474064320d040643c190f3bc3c1933375da1e6e89dbef20f035ece4
  | 7, 9 => 0xf278b0a113bc5281e3325c3c5406b94321e4bbc5cc1e138203cdf13865420d0cc21dee2
  | 7, 10 => 0x333f04e270f0792e1e73b943c270cb79de1e13a86108d76b883c27791544e2713bfd2901
  | 7, 11 => 0xc89c3c197525d29010cb79cc1e0f0651a190c86432660f3dc10971989e0e272c0643304
  | 7, 12 => 0xc8783c5876a844f080f0783cf273bd84e420409c4e1e13c11d4df041544ea150b8c3227
  | 7, 13 => 0x79065c21e06b8de3070ca8432557d0783297138783ce30f3a432664b8784ee9788783cef
  | 7, 14 => 0x1f49e7b89ccce80689c4e1e1e395da27199604eed
  | 8, 0 => 0xc878321e0f09c32191389c321e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 4 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 5 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 113 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 112 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 113 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112)))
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
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 931 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 928 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 931 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448))))) (range_split (range_split (range_split (range_split z5_464 (range_split z5_480 z5_496)) (range_split (range_split z5_512 z5_528) (range_split z5_544 z5_560))) (range_split (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)) (range_split (range_split z5_640 z5_656) (range_split z5_672 z5_688)))) (range_split (range_split (range_split z5_704 (range_split z5_720 z5_736)) (range_split (range_split z5_752 z5_768) (range_split z5_784 z5_800))) (range_split (range_split (range_split z5_816 z5_832) (range_split z5_848 z5_864)) (range_split (range_split z5_880 z5_896) (range_split z5_912 z5_928))))))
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
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1161 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1152 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1161 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560)))))) (range_split (range_split (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))))) (range_split (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))))))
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
private theorem z7_288 : ∀ i, 288 ≤ i → i < 290 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 288 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 290 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (18418590646284278299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [15, 12]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_131951__k11_aux

theorem PEqualNP.Outside.V_meta_131951__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18418590646284278299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18418590646284278299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_131951__k11_aux.upper, PEqualNP.Outside.V_meta_131951__k11_aux.lower⟩
