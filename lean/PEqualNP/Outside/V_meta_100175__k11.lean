import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100175__k11_aux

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

def dom_105 : Nat := 0x303000003030000030300000303
def goal_105 : Nat := 0xffffffffaa00aa00ff00ff0000000000ffffffffaa00aa00ff00ff0000000000
def roots_105 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffcccccccccccc000000000000ffffffffcccccccccccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffffffffeecceeccff00ff0000000000ffffffffeecceeccff00ff0000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeeecccccccc000000000000ffffffffeeeecccccccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffffffcfcccccfcfc0000f0f00000fffffffffcfcccccfcfc0000f0f00000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffaaaaaa00ff00ff0000000000ffffffffaaaaaa00ff00ff0000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffccccccccffccff0000000000ffffffffccccccccffccff0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffefeccccfcfc0000f0f00000fffffffffefeccccfcfc0000f0f00000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffeeeeeeccffccff0000000000ffffffffeeeeeeccffccff0000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffafaaa00fff0ff00f0f00000fffffffffafaaa00fff0ff00f0f00000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcfcccccfffcff00f0f00000fffffffffcfcccccfffcff00f0f00000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffefeeeccfffcff00f0f00000fffffffffefeeeccfffcff00f0f00000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_105
def pairsG : List (Nat × Nat) := [(8, 40), (9, 41), (9, 73), (32, 40), (32, 96), (33, 41), (33, 97), (64, 96), (65, 73), (65, 97), (72, 73), (72, 104)]
def r1sG : List Nat := [8, 9, 9, 32, 32, 33, 33, 64, 65, 65, 72, 72]
def r2sG : List Nat := [40, 41, 73, 40, 96, 41, 97, 96, 73, 97, 73, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [36323633750056, 71610145515616]
def xsM : List Nat := roots_105.map (· &&& dom_105)
def goalM : Nat := goal_105 &&& dom_105
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe6a9194e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0000000000000c0c000000030000000300000003000000030080800000808000008080000080b03000003030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 106 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_105 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_105 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_105 == dom_105) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_105 goalM u ys) : RunD dom_105 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_105 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_105 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_105 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_105 roots_105 goal_105 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_105 goal_105 := by
    have h0 : isConstB dom_105 goal_105 = false := by decide +kernel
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

end S_105

theorem low_105 : Lower dom_105 roots_105 goal_105 5 := S_105.noCircuit

def isoMv_114 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105

theorem low_107 : Lower dom_107 roots_107 goal_107 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c00000c0c00000c0c00000c0c, 64, 66)] (by decide +kernel) (by decide +kernel) low_105

namespace S_115
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (48, 50), (48, 112), (49, 51), (49, 113), (64, 66), (64, 96), (65, 67), (65, 81), (65, 97), (80, 81), (80, 82), (80, 112)]
def r1sG : List Nat := [2, 3, 17, 18, 18, 19, 19, 32, 33, 34, 34, 35, 35, 48, 48, 49, 49, 64, 64, 65, 65, 65, 80, 80, 80]
def r2sG : List Nat := [66, 67, 81, 50, 82, 51, 83, 96, 97, 50, 98, 51, 99, 50, 112, 51, 113, 66, 96, 67, 81, 97, 81, 82, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [71550685569090, 71618903749216, 71550450680401, 88039065080130, 71619407065666, 53958770967090]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb6e61cce
  | 5, 0 => 0xca06959dc3829f77796922924b59a25d
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a000a000a000a000a00000000f000f00000000000f000ff000f000a000a000f000f000a000af0000000f0000000f0000000f0000f000f00000000000f000f00000000f0000000a0000000f0000000a0000c000c000c000c000c000c000c000cf000f000f000f0000000000000000
  | 0, 1 => 0xf0000000f0000000f0000000f0000000000000000f000f000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x317905834175417605534105
  | 6, 0, 0 => 0x341705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cccb37f801fc73ffcdc1e07c00ffc00078190003cf7fe0000
  | 0, 1 => 0x7c3f0601ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cccb3368015efbffddd1ea7c92ffd4547a9b1157cf7ff55d7
  | 0, 1 => 0x5c2b0600aa28
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd568ac5a85190d11673f6bb03e6b0387
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 7 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 7 := S_115.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500050005000500050, 16, 20)] (by decide +kernel) (by decide +kernel) low_114

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030000030300000303000003030000, 65, 81)] (by decide +kernel) (by decide +kernel) low_105

def isoMv_122 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_iso isoMv_122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_115

namespace S_123
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (8, 40), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (24, 56), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 40), (32, 96), (33, 41), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (64, 66), (64, 96), (65, 67), (65, 73), (65, 81), (65, 97), (72, 73), (72, 74), (72, 104), (80, 81), (80, 82), (80, 112), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [2, 3, 8, 9, 9, 10, 10, 11, 11, 17, 18, 18, 19, 19, 24, 25, 25, 26, 26, 27, 27, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 48, 48, 48, 49, 49, 49, 64, 64, 65, 65, 65, 65, 72, 72, 72, 80, 80, 80, 88, 88, 88]
def r2sG : List Nat := [66, 67, 40, 41, 73, 42, 74, 43, 75, 81, 50, 82, 51, 83, 56, 57, 89, 58, 90, 59, 91, 40, 96, 41, 97, 42, 50, 98, 43, 51, 99, 50, 56, 112, 51, 57, 113, 66, 96, 67, 73, 81, 97, 73, 74, 104, 81, 82, 112, 89, 90, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [71619405045826, 38531246940200, 71584810418769, 53993514608690, 53993130705458, 53155612150056, 71585047324745, 96869517840706, 96967933962321, 96907804420192, 37427441912104]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 37
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe5ad19c7
  | 6, 0 => 0xff3c51d0fefb92acf3ef82caedf9ddc2e9f1b767e9e206b9dfe43b56df4f4114d4cce91cccdeb539c2e0e9d6bc9bb3cbb8f93e9fb71ac66cb12d60a5a1e4e598a06594479e5110449662dc6187ed1f4e7f14f5127d3b66707373bd03696640f25c5772a55548aee34b4ae38043c44d2d435caf9d3cf7e42b32ea681a15e7169a0e0656430868e51506f8bd640006692b00036e50
  | 7, 0 => 0xdf0605d7daef8eb2d717d1f4cd1a0691c8bc1351b313b80ca097e20392263c0990717f2f7dacd9be7d4e94aa739f5dad60128e28569c0c2d418bafcc3f074be3344d270623b408a92020335511d9147d
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f00000000000000005050505050505050000000000000000f0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0e0e0e0e0000000000000000
  | 0, 1 => 0x303030303030303030303030303030300000000f0f0f0f000000000f0f0f0ff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0f00000a0a00000f0f00000a0a00000000000000000000f0f0f0f0f0f0f0fe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ea0a0a0a0a0a0a0a0f0f0f0f0f0f0f0ff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c
  | 0, 2 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0ce0e0e0e0e0e0e0e0000000000000000f0f0f0f0f000f000f000f000f000f00f0f0f0f0a0a0a0a0f0f0f0f00000000a0a0a0a0a0a0a0a0000000000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0000f0f00000f0f00000f0f00000f0f5050505050505050505050505050505
  | 0, 3 => 0xf0f0f0f0a0a0a0a000000000000000000000000a0a0a0a000000000a0a0a0af0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0000000050505050000000005050505f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f000000000000000000000000f0f0f0f0f0f00000f0f00000f0f0000
  | 0, 4 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000f0f0f0f0f0f0f0f0f0f00000f0f0000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c1010101010101010101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40c20405
  | 6, 0, 0 => 0x92c40c205800c2050386600d0c204e19805040c2046600b1030814d8010205119360040c248119802c40811d160040c240f19803440c23c660030873ce1980344302046600b10308a05802440c204660040c220719801030811856
  | 6, 0, 1 => 0xb3440c20580344081446601d10308119800c204e193600b0c204739800811d138660040c205c19801030816c6601a0c204765801180811c665c40c20464dc010308119660040c23c64d802c40c21cf600308a04e19801035411c66
  | 6, 0, 2 => 0x10308180660040c20467d802c40c2050600308139e19801020504466
  | 7, 0, 0 => 0x1240c204719da1030811c671030818c719c010308a04661220c204719c010308140661030811c665c03440c2046610308a04719c00c204738663440c204719c40c28411c672c40c204719d71030811c670040c21cf19840c20473867
  | 7, 0, 1 => 0x40c20464da51030811c6700b1030811d801020474466
  | 8, 0, 0 => 0x1030811c66
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x79c7199b39afffe000000000ff860000000000001fffe00000fc01f801ffe00e3800001fc1fc000007e1e3de30078000000000
  | 0, 1 => 0xfffff81e1c21cfffe0001fffff0079ffff9b39a0001f8019b2000001fffffffff0079c7f9fbffb0079fffffffff000007e1e3de3
  | 0, 2 => 0x1ffffe3de30078000000000e3800001fc1fc0079fffe000000078000000000007807e1e3de303fe07fe001ffff8638e664c65
  | 0, 3 => 0x78000000000007800019b39a0079fffffbffb0079c7199b39aff86000064c65fffffffe000000000000000000fc01f801ffe00
  | 0, 4 => 0xfc01ffffffe00fffff801ffe00ffffc7199b39afc79ff19fff9afffe07e1e3de3ff86380604004
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24f9c7199b39affff249552b53db062084408419245fffead4acfc21fa41ffe00e390912bfc1fc490a4fe1e3de3ffff249552b53
  | 0, 1 => 0xb6f5b01e1c21c6dba000152b53b6fdffffbf7beb421fa41bf6000000db6aad4ac6dfbcff9fbffb24f9df7bbf7bedb4f6ff5e3de3
  | 0, 2 => 0xdb4fffffefdef6dfb049152b53f3d5b5bffc1fcb6fdffffbf7be24f90411123126dfb4ff1f3ff303de05be001ffdb0638e664c65
  | 0, 3 => 0xb6fd24951231224b8000112312fffffffffffffb6fde79d9b39a4902000040841fffffffffffff9245249400000fe65fed5ffe00
  | 0, 4 => 0xfe65ffffffeacfffffed5fff53ffffe79ddbbdbfcf9ff59fff9affff6ff5f3ff39204300604004
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 47
  | 7 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x1ee4b382
  | 6, 0 => 0xfe6b19b2fb3c217ef832fa7ddead62f0dd4895a6d768154fd4ccd2b4cb1180a7c2eeb304c19369e0c015c6afba73cf4cb8e136f3b82792ccb37edee2b1f9aa30ae29c769ac2eb2d4a22e638c9c431dc39bdde5738c6510fe8922bc2b84574ada83d3314b7a82c5b97335fce165620c9b653441d060d528e85ebc9a9654af1e85526a0d0b517146764819b5bd37abcd053080ca3e2c3c2ef52adad7442a91b45b2712f18a25f99cd32447df1d1ff75add1c59ab3a06381e05012ff42d
  | 7, 0 => 0xe388f41bda6193eace6c705ec8901368acf257f6a617022e9c90aff18dcd670d8048d79660d528e85f6186d85ae762a94e9cd5044b992bdd41e4e9c03a0d165439f6e67134901c9631d42deb2a4cf9df2748436a1a1e1dce17019fdc0d8d18330d6fd83d05e26ce301e41728
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x520c1200
  | 6, 0 => 0x600028400000000080000003000142000003840000000020000000100000004000000080000001000411000000c2000030440000000000000210000182200000000000000001800000030001c2000010440000000018000000300000004000000040000001000101000000000200048400000000100006100
  | 6, 1 => 0x10000000080000002000000000000000400208800000000200000004000084000000001000101000000000800304400000908000000002
  | 7, 0 => 0xc000000200000002000000020000000800000000000000000000004000000080000000000000030000000600000000000000100000000000000020000000000000008000000000000000000000000000000000000000000000000000000000000000000003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 1 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 3 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 4 => checkCutEntry dom_105 roots_105 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_125
def pairsG : List (Nat × Nat) := [(4, 20), (5, 21), (8, 40), (9, 41), (9, 73), (12, 28), (12, 44), (13, 29), (13, 45), (13, 77), (16, 20), (17, 21), (17, 81), (24, 28), (24, 56), (25, 29), (25, 57), (25, 89), (32, 40), (32, 96), (33, 41), (33, 97), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (48, 52), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (64, 96), (65, 73), (65, 81), (65, 97), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 73), (72, 104), (76, 77), (76, 92), (76, 108), (80, 81), (80, 84), (80, 112), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [4, 5, 8, 9, 9, 12, 12, 13, 13, 13, 16, 17, 17, 24, 24, 25, 25, 25, 32, 32, 33, 33, 36, 36, 36, 37, 37, 37, 48, 48, 48, 49, 49, 49, 64, 65, 65, 65, 68, 68, 69, 69, 69, 72, 72, 76, 76, 76, 80, 80, 80, 88, 88, 88]
def r2sG : List Nat := [20, 21, 40, 41, 73, 28, 44, 29, 45, 77, 20, 21, 81, 28, 56, 29, 57, 89, 40, 96, 41, 97, 44, 52, 100, 45, 53, 101, 52, 56, 112, 53, 57, 113, 96, 73, 81, 97, 84, 100, 77, 85, 101, 73, 104, 77, 92, 108, 81, 84, 112, 89, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [40738927239208, 75973899392081, 76077382767697, 96916361259104, 39910000118056, 53984606643240]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x61ae21e0
  | 6, 0 => 0xce189fc0ab927ca78b6345507330ab095c549113328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888800000000000000011111111111111111111111111111111cccccccccccccccc00000000000000033333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33333333222222220000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000ccccccccccccccce222222222222222222222222222222200cc00cc00cc00cc00cc00cc00cc00cf3333333222222223333333322222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x321ac56b4321a6431a956843215643215764321656
  | 7, 0, 0 => 0x4321a56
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
  | 0, 0 => 0x1ce000000003ff8c471cc6465fffff00000000000003fffc0000fc000fc00ff0038f8000003e3fc039f003f000f8c0073800000000
  | 0, 1 => 0x3ffffc0003ffff00000ffffffffc0073b8e339b9a1c1ffffff0700c0073bffff9b9a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24bce8208848436d0c471cc6465fffff924a84842494a7fffd414cfd094fd20ff28f8f9092257e3fc4b9f027f02bf8edbfbe492a1210
  | 0, 1 => 0x1b6b580002beb3000006db57b7bc92f3b8e339b9a1c1bdb76a0700edbfbfffffdbde
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe15f7ebed61221bdc3e03a5073bf584e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_105 roots_105 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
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
def pairsG : List (Nat × Nat) := [(2, 66), (4, 20), (6, 22), (6, 70), (8, 40), (10, 42), (10, 74), (12, 28), (12, 44), (14, 30), (14, 46), (14, 78), (16, 20), (18, 22), (18, 50), (18, 82), (24, 28), (24, 56), (26, 30), (26, 58), (26, 90), (32, 40), (32, 96), (34, 42), (34, 50), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (48, 50), (48, 52), (48, 56), (48, 112), (64, 66), (64, 96), (68, 70), (68, 84), (68, 100), (72, 74), (72, 104), (76, 78), (76, 92), (76, 108), (80, 82), (80, 84), (80, 112), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [2, 4, 6, 6, 8, 10, 10, 12, 12, 14, 14, 14, 16, 18, 18, 18, 24, 24, 26, 26, 26, 32, 32, 34, 34, 34, 36, 36, 36, 38, 38, 38, 48, 48, 48, 48, 64, 64, 68, 68, 68, 72, 72, 76, 76, 76, 80, 80, 80, 88, 88, 88]
def r2sG : List Nat := [66, 20, 22, 70, 40, 42, 74, 28, 44, 30, 46, 78, 20, 22, 50, 82, 28, 56, 30, 58, 90, 40, 96, 42, 50, 98, 44, 52, 100, 46, 54, 102, 50, 52, 56, 112, 66, 96, 70, 84, 100, 74, 104, 78, 92, 108, 82, 84, 112, 90, 92, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [83726331684960, 52941046289458, 96869501001794, 41893348512818, 74930808053826, 52889506687026]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xef1d8f74d37497c977c76deb6d2b30af4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa01555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x15554000155540001555400015554888888888888888888888888888888880000000555555550000000055555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4210a664321966321086643710665432106
  | 7, 0, 0 => 0x4321066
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
  | 0, 0 => 0xffff0001f0ff0ffff0000000000000fffffffff0000fffe00000fc00f001ff000e3e00001f0ff0039c0fc000f8e00000e39cee6d
  | 0, 1 => 0x3ff0ffe00ffffffff1c631192ffff0001fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffcb6ff8ff9ffff892508849000076daf77b69252fffea4530fd08f491ff286e3e0424bf0ff04b9c2fc053f8e24a51e39cee6d
  | 0, 1 => 0x2f70b6e00d79db5ae1c6311926dad00015bacf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 6, 0 => 0xfb022fcec9dcc0d1989b5701777b356614e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xd
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(2, 66), (3, 67), (4, 20), (5, 21), (6, 22), (6, 70), (7, 23), (7, 71), (8, 40), (9, 41), (9, 73), (10, 42), (10, 74), (11, 43), (11, 75), (12, 28), (12, 44), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 20), (17, 21), (17, 81), (18, 22), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (24, 28), (24, 56), (25, 29), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 40), (32, 96), (33, 41), (33, 97), (34, 42), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (48, 50), (48, 52), (48, 56), (48, 112), (49, 51), (49, 53), (49, 57), (49, 113), (64, 66), (64, 96), (65, 67), (65, 73), (65, 81), (65, 97), (68, 70), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101), (72, 73), (72, 74), (72, 104), (76, 77), (76, 78), (76, 92), (76, 108), (80, 81), (80, 82), (80, 84), (80, 112), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 18, 19, 19, 19, 24, 24, 25, 25, 25, 26, 26, 26, 27, 27, 27, 32, 32, 33, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 48, 48, 48, 48, 49, 49, 49, 49, 64, 64, 65, 65, 65, 65, 68, 68, 68, 69, 69, 69, 69, 72, 72, 72, 76, 76, 76, 76, 80, 80, 80, 80, 88, 88, 88, 88]
def r2sG : List Nat := [66, 67, 20, 21, 22, 70, 23, 71, 40, 41, 73, 42, 74, 43, 75, 28, 44, 29, 45, 77, 30, 46, 78, 31, 47, 79, 20, 21, 81, 22, 50, 82, 23, 51, 83, 28, 56, 29, 57, 89, 30, 58, 90, 31, 59, 91, 40, 96, 41, 97, 42, 50, 98, 43, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 50, 52, 56, 112, 51, 53, 57, 113, 66, 96, 67, 73, 81, 97, 70, 84, 100, 71, 77, 85, 101, 73, 74, 104, 77, 78, 92, 108, 81, 82, 84, 112, 89, 90, 92, 120]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [42997172016690, 76034631426114, 97054655845457, 38531314312232, 53993514608690, 75931385473097, 83726348527968, 53993197814322, 83623838699842, 76034262319712, 54044735444018, 75931554228297, 76077414356049, 96924984289376, 96908509799464, 75982924038737, 96873814766146, 38599125636146, 76034062493792, 41842735401256, 21058478155826, 42998080561202, 96967732635729]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 36
  | 7 => 431
  | 8 => 342
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x486434e7
  | 6, 0 => 0xfc51c887ebc75e12e07cf216dfee9539df4548b4db94e68ed3356cd7cdb522c6ae633b36a8bade5ba4c916889671ea59948665b090de15278ef2907e8cdb9e198af41a527bd9a40376a51748759866ed6e9306dc6db3152765cf040261065e8d60cd4dcf5b58b235594311d456e712f64ded72124bddf7873dedfaa33cd858763701c3713416897e213d9cae11b2202f
  | 7, 0 => 0x24ee0a3e246cacb82409cb5222cbbd5721e866892141864720ae5540200418631fb278471f83d1e61efb0e661e5468921e40eba91df8bd821caf01861cadccc41c71e4881c1b4f211c0f84c21b4ae3291abab8251a3cd7d11919e216190d62d618b82046185335d2179f56e0178158301779615f175808f017496375163e723d152e337514e9bf2213b0aa69137d159a13525e14113ef71310f0ded7107ee1450f944e600e9ae28d0e3a65150e262e370d77f2150d1cb5990c22cb6f0b37ca880a48896a09ecdd2d0969881f08ff05a50894db8b087b508f08439c0e0703f3cf06a874ac04e2684b02ed7fe90217f6ea01d9bbc6018444850173efe301701e9d
  | 7, 1 => 0x4d5727714cdeec904bec6c984bda97b44b4d97c54afb74aa4af7ca63498c6bec48471d164800f8fb47b536f446eb99b4467018b6466de16745553f88446036eb4434ab20436df6ca434e2aa4426d23c9426a40324234e40241ee1c4e411993223f8ec7693f61959f3ef440913ea2494b3ea0d5ee3e64f3fa3e60d2653e0eeced3cf23fa03b8dcaae3af7f12a399419c337246ae436ae2358369d1aea3652973f36269e4a35ecdf8f3550415f3504a78034c0a98033153461328181fc2f54374e2f30353c2ea2529b2e2d98992c46766c2bb276332b87e9732adb17f529e3487529c92c4f299da084296c0c4f2931c029272ca4862604191425c134f62559c8a3
  | 7, 2 => 0x71ee1d6671c9719671bb6861713c407e708c04e070607915705687a36ff9f4c36e93a4626e295eb96cf2899a6bc2002f6acca3e369bc5eab69944ca768d7f7bc6747949566e9484066b815de66028f3c6522b22b64bb477c6482279c63d7187c63686534630a18df6252acaa6200f11861b207b2618ded466107235260c2b5c8601628c45ffe7fcf5fa1511e5e0501665ddd122b5a9addfb5a3f1ea55a25d20559fde2ca59b96e77593190ac58990b0c57b3b768571f670654f92f2554b18e3254adaf955463fdb553d021ab5392541d53580fea530a146a52f0f793523ac7af5127d968510e3f3a50d1b4cd4f8194784e6491014dce60824d974eeb4d7ce0cc
  | 7, 3 => 0x99d39a8b996de2db988194bd9841accc9254013c9248a4349213dceb91e919b991a80fb1919a97cf917a4b4e912e89478ef38f198dc931fe8d32f1478ce6217b8cadea3e8be6761c8ba7fbe18b9bc9e58b71a471883da61f875cc5a7867e3c67861c2e0f859514ce856969d5850bda208505c938848f9194847892e4845e76be83779b3f83337b9382afd57982649a2081c1eef58022a2eb7f570ff07d76847c7d0d2faf7ca54b707c8e66227c2e1b827c09507f7bd4fcb57b32b7c17b2246947b205a2c7abc8ee4796f77757923b56e78af36c1786ac26e77f5cd54776d562d7763229c76f25705754e146e74871450744c28c073dba24373a2ad45721be5d9
  | 7, 4 => 0xc1d8c557c18604b2c17e92afc0c99b53c0ad224fc0026716bf6b2baebf0d2c90be2daaedbda6d551bcb49530bc1a0e58bb34bab4ba8d4357b9b17a84b89a4bd5b8327723b739b4d9b6d3c395b6c11026b5e996d6b55bb435b5371cfab530286ab20a6775b13fee63af9c5338af78afc3ae41a896ac82173dac65e7a8ac5bd2c7ac132a3dab74cbc3aa9420a4a9f31830a9db4af4a9472e0fa8bade5ba79f75eda75ba966a6eefa16a681b707a67bea5ba5eb437ea56f79faa497090fa49337c9a44775c2a30fcab5a2d4b0bba16164ffa05b11ed9f7181e09ef5815a9ef1b5419e2701e89e0341399d68ba619d16f8909c2a058a9bc9c8119b92527f9a552cae
  | 7, 5 => 0xe776c717e6904ae3e6311454e5d3c32de4205b86e3d7eb34e2ecde1be20e9720e08e32fbe02fe6a6deb3bb0dde50faa1dd455094dd1950dedc71d6f2dc198727d7bd0ddcd7b762f6d7835ce7d74b9fccd73642d7d723b091d66a4724d545c405d50076bdd40d082cd3e17c61d39f0defd28a48fcd146d3add0dc7e4fd045cd86d0298d22cfb91ec9cf765337cf007eb0ce85770ace5c2e9cce4da72fce26e691cdd1fc9ccd274301cc88d239cc669e25cc2e45ffcbaf31f0cb37e1d1cb214f4fc7c56163c7778c84c6db6c58c6ac3bd8c5eadf37c5786091c5330afec47e3942c47709d4c4449004c3aba13ac39d3cfbc39c7124c3246cf4c2cd0c77c1dcdf04
  | 7, 6 => 0xff68985bff3d0c90ff3a73d5fddd083afcead502fc792c06fc67ec09fc5978d2fc09642efbc6e395fba767a1fb9fd784fb5e3d05fb44f4a7fb0291e7fa06cc4ff9b12052f9a9375ef8e60afef8d54773f874c9fbf800df15f78595cbf6bee892f6be1b59f6331220f5ef83e5f5ef30d3f51b9b1bf4959a9af273dbfef0b3f493f06eead0ee5ea42fee573222edfdd0efedb1d2a7edae57cded0991efeca9b022eb7388ebeb6b3dcfead19e9beab89a10e9d2a346e95de944e7d97a98
  | 8, 0 => 0x28f77bf6283e12892770017727335ae82629e4ba2603f20d25cf8ed225050bbd22cbe4a522643afd224ab55920d44a152073dbac1f6c42e51f598dcd1ebe6d631cf51ab41bfa5e071b7a5e6c1afe2ed51a80a4a919adf71319056fde18f6971718d249fc179e92531783eafc168f19c11634e8be15c9f8f413e03d4013b9b29913b0aa691398ef5013525e14127e08431212504612034bf411d6327b11aa665d1134d98b10cf47f71088948f100673930fd78a7a0d7d6c860b0609310ab35a530a6e173a0a4627ff09b19a35090539cd072f7f9a0703f3cf039fa6b50335e21d02b2e7c0029f3d030207384501701e9d0163536b01203cb5006724390028e6e6
  | 8, 1 => 0x587c40115709eed656bc14ea53580fea528823fa5193eedc4f3dc68f4ef8d9b44d5b0f1f4d2c78994bda97b44b7de22048c49ed048812873485d335648262bfc47aa8650479eb2bf4747e7a84729fcca44e8ce4a44cc33124464ac9d431145a44210a9cf4129e34b3fb6052e3fa2db913ea9d6383e70b6583c72e43a3c47a3c83bef7fd43b6203c23ac240543a3de66b394fb8b43804dfb937839df3351f28e73517af4534a6bbf3340a2dc333fa8a6f3380ffa7331bd8e23271372f326090e2321af598316461b030f8a7682efb36e42ecb0af82ecb07db2de250752d137bb42c54b4db2b7606152b61d0852b1fd4852adb030f2a4383fa2a23fcd82a134ad9
  | 8, 2 => 0x8379858d8335bccb82912c53815e91d780bf2f2980761e008059a2527f4e6f717caee35a7bf5a68f7b6994847a915ed17a4a86af79eed83c79eac4a4799058d578bbf1df7824a8177761408c771805597656ba3b75a33844756a51b374202eff73f2d57473d65445739aba4d731551ac7014b70e6e99fac66def1a866db13d6a6d7021b16ccba2d86c3fb0cc6c2af9786990f2506905f1de67c3833566a00faf6633c4bb66337e2b65c297b665a3f96a6252acaa61c4ca0961437d3a60de9ed75ffebdc45fbbd8765ed814615ec4e5225e46c38d5e10b92b5d220a4f5cf92bd15cd9d4965c99a7b05ad63cb15a4f1bf45a3189ca595bcad858e90c7558afec95
  | 8, 3 => 0xb7687b7fb655f301b4e46663b3a73663b3294770b2de2e72b2aee19fb270e6dfb1b9b89cb1835a13afb0dd90afb0ccd5ae97cbcaad512624ac88f15aac857047abd1ae2faba938e9aba72f48aaab0016aa2928b5a7325707a6132c8fa53e5d47a4dddfcfa44f8f04a2bcd0bba2856c09a22ad984a1893cd7a01ea3699f7083209e80c2f39d74f3089c8471599c702a6a9abe4f199a1ae87b99f3538199563c299953801d98a02c339856c76d973ed5bb971b78fa93ef512a924c0e44916cbbed9016997d8fd5b8278f7e85b78d8d8c8c8d3fc2168c2076f38b46ae338af104c3887d9a7e878f7c00873a7812869920c38679d8ee84554d61841082cd83eba4b2
  | 8, 4 => 0xed235708ec49cb77ec02065ce8083267e7b46f4be6c9add1e6b6c017e591dc4ae5439b84e4ee52bee3e7eb29e3db6be9e0ad28e6dffc3c88df7e4a35deea97d0de2301cddd999779dd2676c2da117184d9997548d90dbaecd8bf007fd7575791d702bf77d64c5e49d6324223d6069045d4029aa7d395ba5ad134612bcf7e006acee4c0d7cdfdc547cd8669b3cd75390ecd6a2309cd1d64afcd1adb1fcc905a49cb9ed109cb64243acb0bf4d2caada87dca6f605dc9a9074bc9317ce4c8056c20c74fc98cc57678aac4c3a943c35c2706c2054b3fc1c7c6d9bda79e73bcfc50b1bcb08eaabca76cc7bb314856ba5dd02cba09eb20b917cd8fb8a6039ab88be143
  | 8, 5 => 0xfe1aa226fe02d276fcfd74c7fbd7cab9fa3b72c5f855826cf8213c27f7e6fda7f7705476f5d284e5f52ca743f4e5aef1f4a87c20f2301733f16dda4df1551f9cf0c94cbff02010b5efd70c9eee5c5056ee573222ee43f5cf
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eaa83b7faa11191f4904481bd867a87587be7163e6aa615615c19f3644328eb013dd5d1c136c21e2330be63352efa42272a92cbe419d93785120d0f3e0a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffffffff00000000ffffff00aaaaaa00ff00ff00aa00aa00ffffffffffffffff0000000000000000ffffffffeeeeeeeeffffffff00000000ffff0000ffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 1 => 0x11111111fffffffffffffffffffffffffafafafaf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000ffff0000ffffff00ff00aa00aa00ff00ff00aa00aa00ff00ff00ff00ff00ff00ff00ff00ff00fffffffffefefefef0f0f0f0f0f0f0f0ffffffffeeeeeeee0000000000000000
  | 0, 2 => 0xffffffff000000000000000000000000ffccffccffccffccffccffccffccffcceeeeeeeeeeeeeeeeee00ee00ee00ee0000000000ffffffffffffffff000000000000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffcccccccccccccccccccccccc
  | 0, 3 => 0xffffff00ffffff00ff00ff00ff00ff00eeeeeecceeeeeecceecceecceecceeccffffffffaaaaaaaaffffffff00000000cccccccccccccccccccccccc88888888ffffffffaaaaaaaa000000000000000000000000ffffffff00000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaeeeeee00eeeeee00eeeeee00eeeeee00
  | 0, 4 => 0xffffffff0000000000000000ffffffffeeeeeeeeeeeeeeeecccccccccccccccccccccccccccccccccccccccc00000000ff00ff00ee00ee00ff00ff00ee00ee00ffffffffcccccccc0000000000000000ffffffffffffffffff00ff00ff00ff00eeeeeeeeeeeeeeee0000000000000000ffff00000000ffffffff00000000ffff
  | 0, 5 => 0xffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffffffeeeeeeeeeeeeeeeeeeeeeeee00ff00ff00ff00ff00ff00ff00ff00fffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffff0000ffffffffffff0000ffffaaaaaaaaaaaaffff000000000000
  | 0, 6 => 0xccccccccccccccccccccccccffffffffffffffffccccccccffffffffccccccccaaaaaaaaaaaaaaaaaaaa0000aaaa0000f0f0fffff0f0fffff0f0fffff0f0ffff5555555555555555555555555555555533333333333333333333333333333333ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 0, 7 => 0xf0f0fffff0f0fffff0f0f0f0f0f0f0f00000000055555555000000005555555500000000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa0000000000000000ffffffffffffffff0000000055555555ffffffffffffffffffffff00ffffff00ffffff00ffffff00f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 0, 8 => 0xffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffffff00000000000000000000ffffffffeeeeeeeeffffffffccccccccffffffffeeeeeeeeccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00ff0000000000aaaaaaaaaaaaaaaaffffffffffffffff
  | 0, 9 => 0xfefefefefefefefef0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaa0000000000000000ffffffff00000000ffffff0000000000ffffffff00000000ffff00000000000000000000ffffffffffffffffffffffffcccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaa8888888888888888
  | 0, 10 => 0x55555555555555555500550055005500fffcfffcf0f0f0f0fffcfffcf0f0f0f0ffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffff0000000000ffffff0000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00aaaaaa00aaaaaa00aaaaaa00aaaaaa00fffffffff0f0f0f0fcfcfcfcf0f0f0f0ffff000000000000ffff000000000000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0faa00aa00aa00aa00ff00ff00ff00ff00eeeeeeeeeeeeeeeeffffffffffffffffffccffccffccffcc0000000000000000ffffffff11111111ffffffff11111111ccccccccccccccccccccffffccccffffffffffff00000000aaaaaaaa00000000eeeeeeee00000000eeeeeeee00000000
  | 0, 12 => 0xffffffffaaaaaaaaffffffffffffffff1111111111111111111111111111111100000000555555555555555555555555000000000000ffff0000ffff0000ffffffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 0, 13 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00ffffff00aaaaaa00ffffff00aaaaaa0000000000111111110000000011111111ccccffffccccccccccccffffccccccccff55ff55ff55ff55ff00ff00ff00ff0055555555555555550000000000000000ffffffffffccffccff00ff00ff00ff000000000000ff00ff00ff00ff00ff00ff
  | 0, 14 => 0xcccc0000cccccccccccc0000cccccccc55555555555555554444444444444444ffffffff00000000ffccffcc00000000ffffffffffffffffaaaaaaaaaaaaaaaaffff0000aaaa0000ffff0000aaaa0000ffeeffeeaaaaaaaaffeeffeeaaaaaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaeeeeeeeeeeeeeeeeeeee0000eeee0000
  | 0, 15 => 0x33333333333333333333000033330000ffffffffaaaaaaaacccccccc88888888ffffffffccccccccffccffccccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaffcccccccceeeeeeeecccccccceeeeeeee11111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffff
  | 1, 0 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffffffff00000000ff00ff00ff55ff55ff00ff00ff55ff55ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffffffff00ff000000000000000000ffffffffffffccccffff0000ffff0000ffffffffaaaaaaaaff00ff00aa00aa00
  | 1, 1 => 0xffffccccffffccccffffccccffffccccf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffffffffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000eeeeeeeeeeeeeeeeeeeeeeee00000000ccccccccddddddddccccccccdddddddd00ff00ff00aa00aa00ff00ff00aa00aa
  | 1, 2 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f000000000555555550000000000000000ffffff00ffffff00000000000000000011111111111111113333333333333333
  | 1, 3 => 0xeeeeeeee00000000eeeeeeeeaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaa1111111111111111ffffffffffffffffffffffffffffff00ff00ff00ff00ff00ffffffffffffffffeeeeeeeeeeeeeeeefffffffffcfcfcfcf0f0f0f0f0f0f0f0
  | 1, 4 => 0xffffffffffffffffcccccccccccccccc000000ff000000ff00ff00ff00ff00ff55555555555555555555555500000000ffffffffaaaaaaaaffff0000aaaa0000aaaa0000aaaaaaaaaaaa0000aaaaaaaa000000005555555500000000ffffffff00005555555555550000555555555555ffffaaaa00000000ffffaaaa00000000
  | 1, 5 => 0x33333333333333333333333300000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff33333333333333333333333300000000ffffffff55555555ffffffff00000000ffffffffffff0000ffffff00ffff0000ffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 1, 6 => 0xfffffffff0f0f0f0fff0fff0f0f0f0f0ff00ff00ff00aa00ff00ff00ff00aa00aaaaaaaaaaaaaaaa00000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffaaaaffffffffffffaaaaddddddddddddddddccccccccccccccccff00ff00ffffff00ff00ff00ffffff0000ff00ff00ff00ff00ff00ff00000000
  | 1, 7 => 0xffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000ff00ff00ff00ff00ff00ff00aa00aa0055555500555555005555550055555500ffffffff00000000cccccccc00000000ff00ff00aa00aa00ff00ff000000000000330033003300330033003300330033
  | 1, 8 => 0x5555555555555555ffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaa0000ffff000000000000ffff00000000ccccccccffffffffccccccccffffffffffccffcc00000000ffccffcc00000000ffffffff00000000ffffffffffffffff
  | 1, 9 => 0xffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccffeeffeeffeeffeeffeeffeeffeeffeeffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffffffaaaaffffaaaaaaaaaaaaffffffffaaaaaaaaffffffffffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 10 => 0xffffffffffffffffffaaffaaffaaffaa000000ff000000ff000000ff000000ffffffeeeeffffeeeeffffeeeeffffeeeeffffffffffffccccffffffffffffcccc00000000000000003333333333333333ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffaaaaffffaaaa0000000000000000
  | 1, 11 => 0xffff0000ffff0000000000000000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ff00005555000055550000555500005555ffffffffffffffffffffccccffffccccff00ff00ffffffffff00ff00ffffffffffffffffffaaffaaffffffffffaaffaa
  | 1, 12 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00ffffffffffffffffffffffffffff0000ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4030201005
  | 6, 0, 0 => 0x703160a010861203020100196070316011805612030201100d604030a0100176070316011505614030a01000d6070a01001308612110a01100d607030a01100860f07030a0100607030b0e00056070a01000d0c607030b010008607030a09000860703060100056
  | 6, 0, 1 => 0x30a01000d27607030a012623607030a01251b607032401000861d030a010023607030a0100086070316220121607030a01102161d030a011005607030201002161d03020100056200a01000d05607031f011e0561d110a010005607030a011c1b6030a01001a086
  | 6, 0, 2 => 0x70301002c08612110a2b000d62a1203020100629280a0100056
  | 7, 0, 0 => 0x3607030a010008700070301002c0521700291d030a010005700072f0a0100352e70007030a34003305700070130002c13057001d07030a01320570007030a01100d0570031070a01001305700030a0126001a0570007030a013000087002a072f0a01002e700070301250d2c057002a0a0100131a0570007030a012d000570007030201000d057
  | 7, 0, 1 => 0x3b07030a0132427003b07034101000d70007030a0100190570012030a010033177004007030a01000570007030a3f000d057002a07110a010005700070a0100133e057003b07030a01003d7003b073c030a01007003b07030a2b000d7003a07030a0100057000739031601300570007030a38000d057001d070301002c0570007030a01370d057
  | 7, 0, 2 => 0x4a12030a01000d7000a010033131a0570007030a0149054270007030a01150005700030a0100481a057000703470a01000570007030a010023427003b070301002c42700030a01001a051b700072f0a01000d467003b07030a01250d7004507030a01000570007030a0144000570007030a0125430570012030a2b000d1770007031f010033057
  | 7, 0, 3 => 0x7030a4f000d057004e07030a0100057002a07030201000570007030a0100054d7003b1d07030a01007000a0100131a3d0570012030a01250d177004c030a01000d057003b07030a010021700294b0a01000d05700070334000d2c05700310703160a01057003b070a0130001370012034101000d17700072f0a0100332e70007030a014332057
  | 7, 0, 4 => 0x30a01001a3e057000a010d32131a05700070a0100531305700070a01005213057000703240130000570007110a01003305700403b070a010013700120301000d2c177002a070301322c057002a07030a01100570007030a51000d0570029500a01000542700030130002c1a0570012030a010d321770007030a0118000570031030a01001a057
  | 7, 0, 5 => 0x3b030a0130001a700070a010035130570007030a015a0d057002a030a0100590570031030a0158000570007030a010057057000703560a000d057003b07030a01004370007030a010055057003b0703160a013070029540a01000d057000407030a0100057003b07030a34000d700072f01000d2c2e70001000d2c131a0570007110a2b000d057
  | 7, 0, 6 => 0x7030a011033057003b2a070301002c70007030a010060057000703022b000d057003b07031f01000d70007030a000d5f05700071101000d2c05700403b07035e01007003b2a07030a013270012030a0100431770007030b010d32057005d3b07030a01007000703020100330570007032201000d5c7005b07030a01000570007110a010d32057
  | 7, 0, 7 => 0x7030a01493505700030a0100531a0570007030100662c0570007030a0100051b70007030a01006505700070a01000d6405700030a0100521a05700403b030a01001a7003b0a01000d131a70007030a2b100d0570007030a2b3000057000763030a0100057002a07030a0149057000a34000d131a05700620a01000d610570007030133322c057
  | 7, 0, 8 => 0x7030a2b001905700070a0100133d05700076e030a010005700292a500a0100057002a030a01001a05700070a2b000d1305700361d030a01000570007030a01006d05700070302010d320570007030a016c0d0570007030a0e00051b70007036b0100056a7000703410130000570007036901000d05700070301000d6805700673b07030a01007
  | 7, 0, 9 => 0x7030a01000d087000703730b0100057000703720a0100057003b07030100332c7000701002c130542700070301100d2c05700030a0100351a057003b07030a013332700070a0132130542700074101000d13057003b0771030a01007003b07030b01000d7003b07110a01000d70007030a0170000570007031f01006f057003107030a0100087
  | 7, 0, 10 => 0x7030100192c0570040070301002c057001d070a0100130570007030a010076057002a030a015800057000703220a010021700070a010013052170003750a01000d0570007030a011932057004007030a01320570007030a01003e0570007030a010074217003b07030a0100667002a07030b01320570007030a0149330570012110a01000d177
  | 7, 0, 11 => 0x703280a010005700070a3400130542700030a2b000d1a0570007030a01007c057003b0703010d322c7003b07030a01100d700030a017b001a0570007030a0100057a70007030a0100790570029500a01003305700030a01000d781770007030a010005087003b07030201000d70007032201005205700030a01770d1a0570007030a0e000d057
  | 7, 0, 12 => 0x30a01250d1a0570007160a0130130570012030a01100d1770012030a01300017700030a01321a0542700034101000d1a0570007030a0132056a700070301490d2c0570007030a4f00052170007030a010d7f0570007030a01007e0570007037d0a010d057002a07030a011c0570012030201000d177003b070a010013427003c030a01001a057
  | 7, 0, 13 => 0x7038501003e05700030a01001a05217002a07030a0100087008407830a01000d7000a013000131a057003607030a01260570007032201000d82700310703240100057003b07030a01001970007810a01000d057000301002c1a05427000703160a01052170007030a80010005700070301002c056a7003b2a07030b0100700070a01004313057
  | 7, 0, 14 => 0x7030a0189000570007110201000d05700070301000d880570007030126002c057002a07030a0e00057002a0701002c130570007030a87000d0570012030a01100d0570012030a010019177002a86030a0100057001d030a01001a057001207030201000d70007038501000d05700295001000d2c05700120a01000d13177002a070a013213057
  | 7, 0, 15 => 0x30a0100431a0570003160a01301a05700078f030a012605700030a34000d1a057003b030a01001a4270007030a8e000d0570007030b0130000570007030a018d00057003b07035e01000d7003b07030a01006a70007110a01100d0570007110a013000057008c038b01000d057003b4e07030a01007003b07030a01490d70007030a018a00057
  | 7, 1, 0 => 0x70302013000057002a030a01321a05700070100332c13057003b07030a01260070012030a01000d23700070301002c051b700070a013332130570007032201000d9170007110a010019057003b2a070a010013700070b01000d130570007030a2b0005427002a070a3400130570007030a0100900570007030a0132051b7003b29500a01000d7
  | 7, 1, 1 => 0x31070301002c057002a070324010005700070a0100941305700070a93000d130570007030a0130100570007030a010017217000007030a0100086002a0703850100057001d030a010005177002a0301002c1a05700070a010066130570007030a01250542700031f01000d1a0570007030a0100059270007030a012d100570007030201100d057
  | 7, 1, 2 => 0x70316220130057003b07030a01004870007030a01101905700070a3400331305700070301002c3e0570007010d322c13057003b07030a01001b700070a01100d130570007030a01323e0570007030201001905700070201000d130570007030a98000d057002a0703010088057009707030a01001b700030a01000d96957002f0a01000d1a2e7
  | 7, 1, 3 => 0x3b3107030a0100700030100332c1a0570040070a0100130570007039d01000d05700030a01009c1a057002a070b01001305700070a3f000d13057009b07030a0100057000703160a016605700030a0133321a057003b2a030a01001a700030b01000d1a05700110a01000d1a0570007039a01000d0570007030a019900217003b070a010033137
  | 7, 1, 4 => 0x7030a4f3000057002a07030a2b0005700030a0100a31a057000301002c1a3d0570007030a0100a20570012030a8b01000d700030a0100661a0570007030a0100a1057002aa0030a0100057008c1d030a0100057003b07030130002c70007030a34000542700030a01001a9f0570007030a01009e05700030a01321a3d05700070a01001913057
  | 7, 1, 5 => 0x70301000da60570007030a015332057001207030a01001b7003b0701000d2c1370012030a0100174272907030a01000521800030201000d1a057002a07034101000570007030a015232057000734000d2c130570007030a0100a505700403b07030a013273607390316010d058003b07030a01003e7000703a40a0100057003b070a010d32137
  | 7, 1, 6 => 0x4007035e010005700072f0a01002e42700aa07030a0100057003b030a0100331a70007030b0100051b7000a0100131a0542700070a010013056a7005d07030a01000570007a90a01000d0570003010d322c1a05700030a01100d1a0570007a8030a01000570007030a01a70d2370007031f010005427002a07030a012505700403b070301002c7
  | 7, 1, 7 => 0x3b07030a01005270007110a01000542700070a0126001305700070a01000dae2e7006707030a0100057003107030b0100057003b070a34000d1370007030a2b003305700030a0100191a0570040030a01001a057002a030b01001a0570007030a0100ad0570007030aac000d0570007030a013532057003b030a01001a3d70007030a010dab057
  | 7, 1, 8 => 0x30a01490d1a057002a0703b6010005700030a01001ab50570007110a01000d057002a07030a3400057003b0301000d2c1a70007030b01003e05700030a0100b41a05700b307730a01000570007030a0125330570007030a01b2000570003b101000d1a05700070301000db0057003b030a010d321a7003b07030a01005370007030a010daf057
  | 7, 1, 9 => 0x70a010013051b70036030a01ba0d05700070302010005427002a12030a010017700073c0301002c0570007032b000d2c057001d0703b901000570007030a0100741b70007030a01009f057003b07030a01003570007030a0130b80570007030a01323d0570007034101250d05700030a01001a056a70007030a2b0d32057000703b70a000d057
  | 7, 1, 10 => 0x70301322c054270007030a01100542700070a016c0d13057000703160a0126057003603c10a010d05700c0bf030a01000d70007030a01009405700500a01000dbe05700070a010048130570007030a93000d057002a07031f01000570007030a0100bd057002a0703bc010005700070341010d320570007030a0100bb057
  | 8, 0, 0 => 0x3b07030a01003370000070a010013054270007030a0158000d0580007030a8b01000d05800000703010d322c057000007030a01100d057008c030a01000d1a0580007030a01000d051b800072f030a010005428003607030a0100330580007030a01c2000d058000007030201000d057002a07030a0100052e80007030a01000d96058002a078f030a0100058000703500a010033058
  | 8, 0, 1 => 0x7030a010019057001207030a01004305800004007030a0100057000703220a0100330580007030a010005174280007c6030a01000d05800002a07030b01000570007030130000d2c05800c507030a01000d0580007030a01000dae0580007030a013000052180003160a01000d1a058003107030a01000d058000703c40a01300005800070a01000d13c3058002a030a01000d1a058
  | 8, 0, 2 => 0x3b07030a010d3270007030a010033052e80007c8030a010d3205800078f030a010033058002a07030a01001a0580007030a01000d3e0580036070301000d2c0580007030a01a700480580007c40a01000d130580007030a01000d05468002a07030a0100130580007035001000d2c058000739032201000d0580007030a01000d055c8003b1207030a01000d80007030a01000dc7058
  | 8, 0, 3 => 0x30a01001a05427000007030a0100056a7003b07030a0130000d80007030a01a700054280007030100740d2c058003b07bf030a01000d8002a07030a0100051b8000703220a010d32058000739030a010005428008c07032201000d0580007030a01740d3205800003b070301000d2c70007030a0110000d0580007030a0100c90d0580007c80301000d2c058002907030a013000058
  | 8, 0, 4 => 0x7030a0100331305800078f0301000d2c058000029500a01000d057008c07030a010005428003b3607030a01000d8000703162201000d05800c007030a01000d058002a072f030a0100058003b0703500a01000d80007cc030a01000d05800843b07030a01000d80007030a01000dcb0580007ca030a01000d0580007030a0199000d058008607030a01000d0580029070a01000d13058
  | 8, 0, 5 => 0x3b07030a0100740d8000703160a010005428000703cd0a01000d0580007030a01001a3d05800030a01000d1a61058000007030a0126000570003c40a01000d1a058003b07c8030a01000d80007030a0100331a05800002a070a01001305700403b07030a01000d800072f030a010035058003b0703830a01000d8003b07030a01300005800312a07030a010005800070301000d2c052e8
  | 8, 0, 6 => 0x72f030a0100330580007030a010d321a0580007030a01000dbe058003b078f030a01000d8003612030a01000d058000739030a0100520580007030a01000d05d08000703cf0a01000d05800ce07030a01000d0580007030a01000d7805800403b07030a01000580029072f0a01000d058003b0703220a01000d8003b070a01000d13058002a07030a010005178002a07030a01003e058
  | 8, 0, 7 => 0x3107030a01000570007030a010033051780007030a01000d0582800002a030a01001a0570007030a01300066058002a07030a01a7000580000070a0100331305700d207030a01000d058001207030a013000058002a0739030a0100058000007030a0100051b700070301000d2c1a0580029030a01000d1a05800070301000d2c1305800d107030a01000d058003b07030a01000d2e8
  | 8, 0, 8 => 0x4a07030a01000d058002907390a01000d0580007031f0a01000d05800b307030a01000d058003b07030a01000d13800072f0301000d2c058003b030a01000d1a0580007030a01000dd30580007030a01000dc305800073c030a01000d0580007030a2b000d05178000007030130002c05700072f030a010d32058008c2a07030a010005800120703220a01000d80012070a01000d13058
  | 8, 0, 9 => 0x70301000d2c051780007030a01000db805800070a0130000d130580007030a01a700330580007030a010d32051780007a0030a01000d058000739030a0100330580007030a01000dd605800030a01000d1a059580007d5030a013000058002a0703160a010005800000701000d2c13057000007030a01003e0570000070a010d3213057003b07030a01000d1a800d407030a01000d058
  | 8, 0, 10 => 0x7030a0100ba0d058000703220a0130000580012030a01000d1a058003607030a01a70d0580007030a01000d05918000703d70a01000d0580007030a01300074058002907030a010005428008c07030a010033058003b072f030a01000d80036070a01000d130580000030a01001a3d05700003b07030a01300070007c8030a0130000580000030a0100331a0570007030a01000d05218
  | 8, 0, 11 => 0x7220a01000d13058003b07030a01000d17800070301a7000d2c05800b32a07030a010005800070a0100740d130580000030a010d321a057000703160a0100330580003d90a01000d1a0580000403b07030a01007000703c10a01000d05800003b070a01000d13700c53b07030a01000d8000739030a010d320580007c80a01000d1305800d807030a01000d0580000070a34000d13057
  | 8, 0, 12 => 0x7030a01000ddc0580003500a01000d1a0580007030a01000ddb058002a07030a010d32058002a0703c40a0100058360739030a01000d05900360703160a010d05800030a0130000d1a058003b07030a010005428009707030a01000d058000703020a01000d0580007da030a01000d058008c07030a010d3205800000301000d2c1a057000739031601000d058000703160a01300d058
  | 8, 0, 13 => 0x292a07030a0100058001207030a01000d17800d82a07030a010005800070a01000d1305df80007030a0130001a05800003b030a01000d1a7000703de0a01000d0580007030a01000d059580012030a01000d0517800c8030a01000d1a058003b07030a01a7000d800c03b07030a01000d800dd07030a01000d058003b0739030a01000d80036030a01000d1a058002a070301000d2c058
  | 8, 0, 14 => 0x7030a0132054270007030a01000de005800030a01000d1a052e8008f030a01000d1a05800972a07030a0100058003b2a07030a01000d800070a01000d131a0580000073c030a0100057000007030a2b000d0570007110a01000d05178001207030a01000542800072f0a01000d052e80003220a01000d1a05800078f2f0a01000d058003b8c07030a01000d800030a0100740d1a058
  | 8, 0, 15 => 0x7030201000d05178000007030a0100052170000070a013000130570062030a01000d1a0580007e1030a01000d058003b2a07030a0100058003107030a013000058000703d90a01000d05800d13b07030a01000d80007034b0a01000d0580000070301002c054270007030a01000d66058002a0703730a010005800072f030a0130000580007030a01305800058003b0703160a01000d8
  | 8, 1, 0 => 0x754030a01000d05800003b07030a010042700e207030a01000d0580007d5030a01000d058008407030a01000d05800030a01000d131a058003607030a0100054280007030a01100d051780007030a013000051780007bf030a01000d058000703500a010005428000703c40a010d3205800313607030a0100058002907030a01003305800072f0a01000d1305800001d07030a0100057
  | 8, 1, 1 => 0x30a01c2000d1a05800030a01000d961a058000703220a010005428003b07030a010033058000739030a013000058002a1207030a01000580007030a0199300005800000703160a0130057002907030a010d32058000007030a34000d0570007030a0100190d058004007030a01000d05800072f030a01490d0580007030a01001905178002a07030b01000d05800070a01000d1305178
  | 8, 1, 2 => 0x7030a01000d59058000703cd0a01300005800070a01a7000d1305800002a070301002c057008c07030a013000058000007031f01000d0570007390a01000d13058002f030a01000d1a0580007030a0100052e428000012030a01000d17700002a07030a013205700078f030a010005428003b0703c40a01000d80000030a0130001a057000711030a01000d0580029070301000d2c058
  | 8, 1, 3 => 0x7030a0100130542800030a0100c90d1a058002a070a01000d1305800362a07030a0100058001207030a010033058000762030a01000d05800030a01000d1a05178002a0703500a0100058003b2907030a01000d8008c070a01000d130580007030a01000d05238003b070301000d2c058002a07030a013000058003b07030a010d320580000072f0a01000d2e700000a01000d131a057
  | 8, 1, 4 => 0x2907500a01000d058002a0703220a01000580039030a01000d1a0580007e3030a01000d058002a07030a010074058001207030a01250d058000007030100332c057001207034101000d058000703220a0100530580007160a01000d13058000007030a0133320570007030a01001a0542800003b2a07030a01007002a07c8030a0100058000007110a01000d0570007030a01000d05df8
  | 8, 1, 5 => 0x12070301000d2c0580007030a0100e50d05800e407030a01000d05800030a01a7000d1a058001207030a010d32058000007030a010066057
  | 9, 0, 0 => 0x7030a0100330573b07030a01000d058002a07030a01000572907030a01000d0580703c40a01000d0580007030a0100054270703160a01000d0582a07030a01000d0588c07030a01000d05800030a01000d1a05707030a01a7000d0580739030a01000d05807030a01000d0517800070a01000d13057072f030a01000d0580007030a013000057
  | 9, 0, 1 => 0x7030a01000d1a05807030a01000d1305807030a01000d052e8078f030a01000d0580703220a01000d05807030a0100740d058003b07030a01000d707c8030a01000d0583607030a01000d0580703500a01000d05807030a0130000d05800070301000d2c0570007030a010d320571207030a01000d058
  | 10, 0, 0 => 0x7030a01000d057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 52
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffc000000000000000000000000038e0038e6600fffffff00000000000000000000001e3cfffffffc00000000000ff00000ff000003ffffc000000f0fe00000000003ff803ffff0000f1fc000fff00000003ff80fc000000000fc0fc3f07e3f078f3
  | 0, 1 => 0xfffe1c3fffffffffffffffffff00f1ffc00fff00000003ff80fc0001e3cf0e38e338e71b8e66caff0000000fffffc00003ffffff0000000000000038e0038e6600f0fe00000000003ff803ffff0000f1ffc00fff00000003ff80fc0001e3c0000000000000000000
  | 0, 2 => 0xf0fe00000fc0fc3fffe3fffff30001e3c00000003fe003fe7e00ffffffffffffffc0000000000000fffff00fffffc00003ffffffffffffffffffffc00000000000ff00000ff000003ffffc000000000000000fc0fc3f07e3f078f3
  | 0, 3 => 0xfffe00000000003ff803ffff00000000000fc0fc3fe7e3fe7ef30001e3cfffffffc00000000000000000000fc0fc3807038060c20001e3c0000000000000000000fffffff00000003fffffffffff0001e3cf0e38e338e71b8e66ca0000000f0000003fe7fbfe7e00
  | 0, 4 => 0x3fffffffffff0001e3c00fc0fc3f07e3f078f3000000000fc0fc000000000000000000000000003fe003fe7e0000000000000000000000000000fffffff00000003ff803ffff000001e3c000000000000000000000fffffff00000000003ffffff
  | 0, 5 => 0xfffffffff000003ffffc000000ff0000000000000000000000000001e3cf0ff8ff3fe7fbfe7efb0f01ffffffffffc007fc0000ff00f1fc000fff00000003ff80fc0001e3cffffffff8e71b8e66caff00000ffffffffffffc0000000001e3cff00000000000000000
  | 0, 6 => 0xfc0fc3fffffffffff0000000fffffffff07e3f078f30001e3cf00000038e71800000000fffff00fffffc00003fffffffffe1c30f1c71cc718e4719935fffffffff03f03c0f81c0f870c0001e3cfffffffffe7fbfe7efb0001e3cf0ff8ff3fe7fbfe7efb
  | 0, 7 => 0xfffff00fff00000003ff80fcfffe1c300000000718e47199350001e3c000000038e71b8e66ca0001e3cffe38e338e71b8e66ca0000000ffffffffffffffffffffffe1c3ffffffffffffffffffffffe000ff000003fffffffff0000fffc300fff1cc00003ff99fd
  | 0, 8 => 0x1e3cf0e38e338e71b8e66caff0000000000000000000000000001e3cfffffffff07e3f078f30001e3c00fc0fc3f07e3f078f30001e3cf0e38e30000000000000001e3c0000000000000000000f0fe00000000000000000000000001e3cfffffffffffffffffff
  | 0, 9 => 0xf1ffc00fff00000003ff80fc0001e3cffffffff8e71b8e66ca0001e3c00000000000000000000000000ff000000000000000000000000ff00000000000000000ffffffffffffffffffffffffff000000000000003f07e00000000001e3c00e00e03807038060c2
  | 0, 10 => 0xfffe1c3000000007180071990000f1fc000ffffc000003ff80fc0001e3cf0e38e338e71b8e66ca0000000ff000000000000000000001e3c000000038e0038e66000000000f00000038e71b8e660000f1fc000ffffc000003ff80fc0000000ff00000000000000000
  | 0, 11 => 0xff0e03fff000fffffffc007f03000000000000003ff803ffff000001e3cffffffffffffffffffff0fe0000000000000000000000fffe1c3fffffffc01804018104000000000fffffff07e3ffffff0000000f0e38e30000000000000000000f0ff8ff000000000000
  | 0, 12 => 0x1e3cffffffffffffffffffffffe1c30f00700c01804018104fffe1c30f1c71cc718e471993500fffff00fffffc00003ffffff0001e3cffe38e338e71b8e66cafffffffff000003fffffffffffff0000000000003ffffc0000000001e3cffffffff8e7ff8e66ff
  | 0, 13 => 0x38e0038e66000000000ff0000038e71b8e6600fffe1c30000000001804018104000000000fffffff07e3f078f3fffe1c300000003ff803ffff00fffe1c30000000000000000000f0fe00000000003ff803ffff000f01ffffffffffc007fc0000ff
  | 0, 14 => 0x3f07e3f078f3fffe1c3001c01c0700e0701831000000000fc0fc000000000000ffffffff0e38e338e71b8e66ca0000000ff0000038e7180000000001e3cf0ff8ff38e71b8e66ca0001e3cffe38e33fffff8e66ca0001e3cf0000003fe7f8000000
  | 0, 15 => 0xfffffffff0000000f81c0000000001e3c00fc0fc3807038060c2000000000fc0fc3f07e3f078f30001ffff0ffffff8e71b8e66ff0001e3c00fc0fc3fe7fbfe7efbfffe1c300000000000000000000001e3cf0ffffff8e71bffffff000000000000003fffffffffff
  | 1, 0 => 0xf1fff00fffffc00003ff80ffff00000fffffffc00000000000fffe1c300000003ff8e7ffff35ff00000fffffffffffffffffff0000000ff000003ffffc000000f0fe0000000000000000000000ff00000ff000003ffffc0000000001e3c000000038e0038e6600
  | 1, 1 => 0xff00000fffc0fc3ffffff078f300fffff00fff00000003ffffff0001e3cf0ff8ff38e71b8e66caf0fe000ffffffffff803ffff00000000000000000000000000000001e3cf0ff8ff000000000000fffe1c300fc0fc3f1fe7f1f9f70001e3cfffffffc007180000ca
  | 1, 2 => 0xfffffffffffffff8e71b8e66cafffffff00000003ffffffffffffffffff00000000000000000000001e3cf0ffffff8e71b8e66ca00f1fc000fffffc00003ff80fcfffe1c30000000000000000000fffe0000000000000000000000fffe1c3ff03f03c0f81c0f870c
  | 1, 3 => 0x1e3c00000003fe7fbfe7efb0001e3cffe3fe3f8ff1f8fe7cef0fe00000000003fffffffffff0001e3c00e00e038e71b8e66cafffe1c3ffffffffffffffffffffffe00000000003ff803ffff00ffffffff0ff8ff3fe7fbfe7efb00f1fc000fff00000003ff80fc
  | 1, 4 => 0xfffffff00fc0fc3f07e3f078f30001ffffffffffc007fc0000fffffe1c30f1c71cc000000000000001e3cff0000038e7180000000001e3cf00000038e71b8e66cafffe1c300000003ffffffffffffffe1c3001c71cc718e47199350000000ffe38e3000000000000
  | 1, 5 => 0xfffffffff03f03c0f81c0f870c000000000fffffc00003ffffff0001e3cf0e38e33fffffffffff00f1fc000fffffc00003fffffffffffffff03f03c00000000000fffe1c3fffffffc00000000000ff00000ff000003ffffc0000000001e3cffe38e338e71b8e66ca
  | 1, 6 => 0xf1fc000fff00000003ff80fcf00000000000003ff8038e66000001e3c000000038e71b8e66ca0001e3c000000038e71b8e66caff01e3cfffffffffffff8e66cafffe1c300fc0fc3f07e3f078f3fffe00000000003fffffffff000f01ffffffffffc00000000000
  | 1, 7 => 0xfffffffc0000000000000fffff0000000000003fffffffffe1c30f000000718e4000000f0fe000000000038e0038e6600fffe0000f000000718e4719900000000000fc0fc000000000000000000000000000000000000000f01fffff03f03c0001c00000c
  | 1, 8 => 0xf1c71cc718e4719935fffe000fffc0fc3ffffffffff30000000ffffffffffffffffffff0ffe3cf0e38e33fff1bffffca000000000fffffc00000000000fffffff00fc0fc3fffffffffff000000000fc0fc0000000000000000000fffffffffffffffffff
  | 1, 9 => 0xfffffffff00000000000000000f0fe000fffffffffffe3fffff3f0ffe3cf0ff8ff3ffffbfffffbffffe3cffe38e33fffffffffcafffffff000000000f81c0f870cfffffffffe38e33fffff8e66caffffffff0e38e33fffffffffffff01e3cffe38e33fffff8e66ca
  | 1, 10 => 0xffffffff0e38e33fff1bffffca0001fff00fffffc000000000ffff01e3cffff8ff3ffffffe7efbff00000ffffffffffffff078f30000000ff03f03c0f81c0f870cfffffffffffffffff803ffff00f0fe000fffffffffffffffffffff01e3c0000000000000000000
  | 1, 11 => 0xfffff0000000000000000000fffffff00fc0fc3fffe3fffff3fffe000fffffffffffffffff000f01fff00000000007fc0000ff00fe1c3001c71cc00000719935ffffffffffc0fc3ffffff078f3fffffff00000003ffffffffffff0ffe3cfffffffffff1bffffca
  | 1, 12 => 0xff01e3cf0e38e338e71b8e66caffffffffffffffff07e3f078f3fffffffff000003fffffffff00fffffffffffffffffffc000000f0fe000ff000003ff803ffff000000000fffffffc007fc0000ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x8889122fffffffd25241252b00999ac18cc249257af413af6f00fffffff8892492a484924854a3bbbff7fffffffff6d6d36d7fa3ff40890ff492483ffffc92805cf8ff52accb6db7fff803ffff0044f1fc022fff0009292fff80fc222424511fc0fc3f07e3f078f3
  | 0, 1 => 0x4440080776db6d5b7b6db7ab5cddfbffeaafff92a9ad3fffc4fe1113e3cf0e38e338e71b8e66caff408908824925648491252b00909a40844249257af003af6f00f0fe40844249257ff803ffff00fffffffaafff92adadbfffd4ffbbbff7f8892492a484924854a3
  | 0, 2 => 0x88891228892492800000000000f2fe64d55fc9fd7fffe3fffff33337e7dc0b68b73fe493fe7ea37776edd776db6d76d6d36d7fa300bf76f00b6db7c000036d7fa3fffffffffffffff6d6d36d7fa3ffc99b2ffdb6dabffffc92805caaad36799fe4febf07e3f078f3
  | 0, 3 => 0xfffec98cc249257ffc93ffff003336e5dd1fc8fd3fe7f3fe7ef3999bf3effffffff2d6532d6f82222424511fc0fc3e07c3e078e3999bf3e8892492a084120844827776edd00000002dadbedad4ff999bf3ef8f3cf3b8e71b8e66ca3336c18f16d86d3fe7fbfe7e58
  | 0, 4 => 0x8889122889249289292c92805c3337e7d91fe0fe3f87f3f87cf3222424511fc0fc3606c36078a3b0be40844249257ff003ff7f00aaad3678892492a404824050a3fffffffccb6db7fffc93ffffa33337e7d80920922484924854a3883664dff492481252424854a3
  | 0, 5 => 0xfffffffffdb6dabffffedad4ffff408908800000248490000000bbbff7ff9ffcffbfe7fbfe7efb0f01bf7bbdb6da8007fc0000ffccf9fe2aafff9289292fff80fc999bf3effffffffaf75baf6fcaffc99b2ffffffffffffdb7ab5c9913e3cffcb2ca32d652084482
  | 0, 6 => 0x222424511fc0fc3f2feff2f8ffaaad367fffffffff57e3f57bf31113e3cf0c30c238e71a8a44ca44fffef22fffb7c9292fffffffeeec1c30f1c71cc718e4719935dddbdbaee03f03c0f81c0f870cbbbff7fffffffffff7fbff7ffb3337e7df1ff8ff3fe7fbfe7efb
  | 0, 7 => 0x44fffef22fff9289292fffd4ff66640c100000000508a45090351112e1c000000028a51a8a44ca9913e3cffebaeb3af75b8e66ca0000000776db6d5b7b6db7ab5c66640c1776db6d5f7bedf7bb7dfffec98ff6db6d7fffffffff5c44fdfc322fff14c9292fff99fd
  | 0, 8 => 0x999bf3efcf7df7faf71baf6fcaffc99b28892492a48490000000bbbff7ffffffffffd7f3fd7ff3bbbff7f99fe4febf87f3f87cf31113e3cf0e38e330c6130c66821113e3c8082082208412084482f0fe408442492576d0036d7f001113e3cf7efbef7bff7fbfefde
  | 0, 9 => 0x77f7ffda2fff922dadbfffd4ff1113e3cf7efbef7af75baf6fca9913e3c88820822084120844828889122fffffffd25241252b008889122ffdb6da9252400000007776edd776db6d7fffffffffff222424511d80d83f07e2d050f31113e3c90e20e23887138864c2
  | 0, 10 => 0xeeec1c30c14514c71880719921c4f9fc077ffffd5b7b6fffabfcbbbff7ff8f3cf3bce79bce76eb8888000ff6db6d525241252b001113e3cc0a28a338e4138e66821112c18f06186138e71b8e6648ccf9fe2bbffffe9b2b6fffa8fc8800000ff49248125240000000
  | 0, 11 => 0x330601d550006d76d6d0007f03101240844249257bf803bfef003337e7df7ffbff7ffffffffffff2fe64d00900902484824854a3ccc91a2fffffffd25a4525ab04222424511fc9fd7f07e3f57bf38889122f8f3cf39042010422000001020f1ff8ff124241242a00
  | 0, 12 => 0x999bf3effffffffbff7fbfefdeccc81820e00700c0180401810466640c1070c30c4718e4719935003664d00249254000036d7fa3999be3cffefbef7af75baf6fcaff76eddff492483ffffedad4ff774089000000002dadbc92805c1113e3cf3ebaeb38e77f8e66de
  | 0, 13 => 0x1112c18c02082138e4138e6600999ac18ff6db6d7af75baf6f484440080000000000080400800422ad36711fedffff07e3f57bf3fefe5cb4c34d35fff883ffff21eeec1c30810410840080401021faff76fccb6db7fffc83ffffa30700ad533492480007fc0000ff
  | 0, 14 => 0x222424511480483f07e2d050f3eeec1c3091c41c8700e07018318889122ddfedffd25241252b00ffffffff8f3cf3bce79bce76eb9900810ff492483af758820048919be3cf5ff9ff7af75baf6fca1113e3cf7ebaeb3bff7f9ee6de3337e7df1db0da3fe7fada54fb
  | 0, 15 => 0xdddbdbaee0360280f81c0a840c999bf3e99fe4feba8753a86cc2aaad367ddfedffff57e3f57bf31113f7ff0f3cf3b8e71b8e66eb3336e5d11fc0fc3fa7fbfa7cfbccc818208004008000000000001113e3cf0e79e778e71baf6fca0000000000000009292c92805c
  | 1, 0 => 0x44f1fe722fff9289292fff80ffffc99b2ffffffff6d6d1252b00f6fe4c944249257ff8a7ffff35ff40890ff6db6d7ffffdb7ab5c000000077492481b7b6c92805cf8ff52a8892492a48002485400ffedbf7ffdb6dabffffed2d0ff999bf3eccb6db7faf413af6f82
  | 1, 1 => 0xff64ad5fffd2fc3ffffff2f8ff44f7fcd22fff0009292fffd4ff999bf3ef9ffcffbae75bae6ecaf8ff52affffffffffa43ffff008889122ccb6db7d25001252b003337e7df1ff8ff36c6d36c7ea366642c511fc0fc3f0fe7f0f8f70901b36bbdb6da8007580000ca
  | 1, 2 => 0xfffffffffffffffef7dbef7febfffffff8892492adadbedad4ff7776edd00000002484924854a3119bf3ef0f7df7f8e71baf6fca44f9fe222fffb7c9292fffabfc66640c10000000040080401021fffec988800000248492485400ccc81826e01f01c0780c07830c
  | 1, 3 => 0x3336e5d00000002da5bada54fb1113e3cf6e3be378ff1f8fe7cef0fe40844249257ff92fffff5c1112e1c10e00e038a71b8a64caccc81827f6df6ddb7b6db7ab5cffffdbaccb6db7fffc93ffff00ffffffff9ffcffbfe7fbfe7efbeefdfe7aafff92ad2dafffd0ff
  | 1, 4 => 0xfffffff99fe4febf87f3f87cf3000136733db6da80036c0000ffeeec1c30f1c71cc610c0611921999bf3effdb6dabaf75a8a44ca1112e1cf04104038e71a8a44ca66640c100000000d29acd2907d66ec1c30014514c508a47199358801020ffebaeb125241042200
  | 1, 5 => 0x5552c986601b0140f81c0f870c00000000024925400001252b001113e3cf0e38e339ef3f9ee6de44f1fc022fff2549292fffabfcdddbdbaee03f03c0d0100d0700eeed1e3fffffffd652c1653b21ffc99b2ffffffffffffdb7ab5c999bf3efffbefbbaf75b8e66ca
  | 1, 6 => 0xccf9fe2eefffb7db792fffabfcf0da40844249257ff803bfef001113e3c808208228a51a8a44ca1112e1c402082138e51b8e66caffdbfbefffffffffffffbfefdeeeec3c719fc4fcbf07e3f078f3f7fec9844249257ffdbfffff5c0f01bf7bbdb6da8006d00000a3
  | 1, 7 => 0x776db6d525241252b00003664d00000000000024854a3eeec1c30f186188718e4509035f0fe40844249257ef003ef7f00eeec0800f0c30c4718e4719914888912299fe4fe920241202800909a408442492572d0032d6f000d019b2aa0360280001c00000c
  | 1, 8 => 0x70c30c431864318914fffeeddfffdbfd7fffffffffff222424577fdbfd7f7feff7fbfff1ffe3cf4e79e77fff1bffffca008912200b6db7c00001252b007776edd11fc0fc3faffffafcff808800055fc9fd525241252b008889122fffffffdb7b6db7ab5c
  | 1, 9 => 0xfffffffffdb6dab6d6d24854a3faff76ffffffffffffe3fffff3f3ffe7df5ff9ff7ffffbfffffbffffebcffefbef7fffffffffde5552c98000000000a81c0a840cffffffffffbefbbfffffdef6ff7777efdf0e38e33defbfdef6ffff53ebcffebaeb3fffff9ee6de
  | 1, 10 => 0xffffffffcf7df7ffff9bffffeb000136700924928000000000a3ff77efdffffaff3ffffffefeffffedbf7ffffffffffffff7fbff00000006601b0140780c07830cfffffffffffffffffed3ffffa3f0fe408776db6d7ffb6fffff5cff53ebc8882082248492084482
  | 1, 11 => 0xbf76f00924928000024854a3fffffffddfedfffffff3fffff3ffffdbafffffffffffffffff5c0700ad500000000005bc0000ff00ac1430014514c00000611921fffffffffff6febffffffafcfff7feedd44249257ffdbffffffff9fff3efffffffffff5bffffca
  | 1, 12 => 0xff53ebcf8e38e33ce79b8e66caffffffffffffffffd7f3fd7ff3fffffffffffffffffffffffffffffffffffffffffffffffffffff8fe408ff6db6d7ffa43ffff000000000334924800036c00005c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 230 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 230 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 230 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 230 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 1
  | 6 => 11
  | 7 => 454
  | 8 => 586
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa14be901
  | 6, 0 => 0xf8729926c714f263bf5755099b7b64ce8f4d06aa7416b20b613e19f5512bf4a148f4d7141641fefc11ecef2f
  | 7, 0 => 0x259602d1258993a2255e07d7251ff9a023f4142323daaaca23bd7fd6234d7525233bb58922776461218e6eda21811b9d208cfc25202c095d202744751ff036351fca32a51f5c86281daf3f791c98c68b1c67affa1b8667f21b56186d1b1bdf051b0398801931313f1885cd5417bf34b41776e90c16d9da4616af9674166030cc14a2713213cca60e13675ed81302902812f79db512344f2212244500120d0f3e101631ce0f2360c70e6fa2b50e3120a60e150fb00de4d43d0cd582ae0cb1462a0ac3c2f00a35e04f0975d7d209380fd408e708080891d3ec0877c89807afb53306b831c8060dadcc04bc7839049c212e039d8bc802c0323a0285c8da00ed5657
  | 7, 1 => 0x4a50ca294a1e2fb049dd75b748eba98648d1af4748a7e7ea480d3d3747ea749447bb4e7547518ffe46982691449cab7f4444f1a242bf322f428bfec14128b858406abf2a4062af313fbe81843f2e5e1d3ea6761b3da1925e3d6d90453b6da7023b4f2ebc3a98b8af395d73d2390150a33804dfb9375409f434fe19b3347febe2335a973e330fd5ca32ed3975327dfa05320abe7131ac721c311bb38730cb4cad30c1874830be6335303046832f3605002f2ce4cc2e08965c2df7d7e62cf997152cc663a72b6264c42b18875c2b03ffa72aff62512a9d141728e7344628c82b4228c575b728a985ec28a03c07284b8a6b283e1289274327e326bde4b625fbf885
  | 7, 2 => 0x71b223f26fea429c6f18b6bf6e3b7b5f6df22b9e6de78ef06d97da976c8448876bec7d266af397156a9685666a34abbc69c6793a69a3cd4068c920746889e073680d4dc5679e9220665459e064e7d4c5648a54eb64131d2e63e0daa3639ff5ea627501436261d50e60fcf7895f1c13215ec709475e8b0b645e48c9a45dd98a345d557ca95d2738d75cbea7345c6f06355c19f3645bc1c96e5b5bdba759f28e5759a76ea15886daca587c40115821f3d6577cac46565ef3c15560122954ab2a7e5442c475536a91e2533f520a5300cffb52d7e4e8529eb81251faa84251b27c0b51b1cdbd511a28bf505c8c794f475a144deb255e4daf738d4cc975b84b03f502
  | 7, 3 => 0x90f3924a8ff1716e8f212ce38f0439188eaf71d78e6ecb168df3f5888deb1aab8da15e9c8c492e8e8ac96ee18a6c67b38a3541e589a8159288db1f0e88b31da288a95d98883a1e2887ef607b87bc9a84878ee184875bae168739ef8786a6bff6867a875885325e8683fe0d72836a57f882c79095828287ca8255a15a823aeeab81b21840817ed1328159c9f080b0623380acc0b2809a2239804918117f16c98d7ed72b9e7ebd748f7ea358697dd0fff87cff4c067caee35a7c23b9497c06d0a07be512117b4e07a07aa2ea437a4dbe1a799058d578a92ffc76d65419768628ac75eb62dc7501708f731551ac72b66a12727c228272562a0c71f0a60171d703ac
  | 7, 4 => 0xb5f12616b5c76baeb5582c3eb4c678f3b398956eb3798d95b2df2d80b2de4f3db2b73e45b17be717afa095e0af750a15adcaebecadc0bf04ac9d4b7eac52b293aa7b3ef3aa1d5a1caa06d6bfa9e134e3a833fadca71f7285a640357ba637c91aa5b70c88a53e5d47a5037e37a3c6529da3406834a2d128c4a2af6169a21cf4aea17419bfa16d9a7da11191f4a0c698b29fd19a899f73db939f6208409ed032089dede79d9dbfc3e49d4c36309d1992669d16fe069cbc98229cb6c4159c8253ef9c6c5b109b08f7629ad50d409a9a9c9d99c3a88c993a6305984822e4979656a296e4dc7b96c84868949cb6d3946084ed9329b468923e8a8f916f65b49113a2ba
  | 7, 5 => 0xd6e5f54bd600bbaed4b00709d4a27a0dd3e96be5d3cffe8dd39c51fed3014440d2f411f7d202a09cd168923cd0af28cfcfd87c68cf6c3629cf1008b0cefcf6b9ce143b7dce0af198cdf784aecdd53e1bcd3d5fe9cb64243acb405243ca2bc237c94813a0c945605bc861f688c7dde41ec7acca24c6adc326c681c795c61e73d1c5c05a0ac57678aac56630fac49e94e4c45af3f8c412c2bac398714fc1ae50e5c07bc497c047c27ebfcc71d9bf9a88d3bf8d67ccbf4c849dbe6838b1be4758f3bd57b953bc9c0c5fbc21c0afbbc3745abae5d9d9bace1b3bba4748c1b9375b9fb9042b79b88be143b874fc83b7ae08a2b777c4cfb7599c14b6a008e4b655f301
  | 7, 6 => 0xfd3cf676fbc92630fb9b0fd5fb1b8d44faa06856f9ff19d6f9fde3c6f9d49f2af9ceb346f86b858cf85763bff7efff24f7aedcd5f767cef4f4f61812f4cad83af4a67251f494a606f48dc47df48c562bf44badfaf3cf99bdf23e7812f1efce62ee1c3b25ebc656c8eaea6e51eab87239ea86bbddea58daf6ea14b0c9e8bdf12de828101ce734feb3e668c321e5d574bbe5331b8ce485ba91e3d9d697e3d08cb2e326e885e243d4c0e13de105e13c0a65e0f8803fe0c3e70de075f5ffe02ea024e01c9ac7dfcc4edcdda7b50cdd17d239dc01b27bdbef145fdb57c61adb126aabdae8fa02da7d8061da208f12d9ec8cf9d969bdaed944bbf7d90dbaecd8c49050
  | 7, 7 => 0xffed5e5cffdf9f6afeda9194fd9c6aa0fd5d2f32fd44abd8
  | 8, 0 => 0x1b23c1681ab270b81a8a871e1a69146e19cec221191da051185592fa17beeb92165c071916410bfc15ecdf7b1526407d144d75e4143b447a13d5d67113741cbf1344524f13172ba712afea6011f56dd810fb98ac0fc3b1df0f3fa5900f0eb80d0dcb36fc0cd5cba30c773f860c6a0e1c0c5d09e50c3965cf0c0d30c80bfe0a830abeb7b10a944c7d0a7c280e0a7b81a90a39349c0a2c15650a1fa6d609d68ccf091c800908f35af2089092cb0833f08107db97c807c4f17b06f85203069910f8068a0226064e1a2f060e483705dedabf053879fc04f8aa72048b09aa0455b2390437229603b7b65302c61e3b02364b0c01dbcf080177affb011ae94c00274461
  | 8, 1 => 0x38e1339038b59803386f3fd638334b8d375cae6737599ab236b8da2f36703f8936650291360eea82360b2631357b370535758c3a351f4ba534fa3e95348ca9593415ef49330fd5ca31e4c1ee3158e5f731579351306723462fa0f73f2eeb9d9e2ee480802eada9342e8161812e4d59812dc2dfc42dbc729b2d85324f2c76797b2b6edaf12a709c152a03bd0c29cf964b29c14690299e18fb292cd5a028e43b1e28d3e30728d33cda28c111d3281f543527dc96a027b71d7426e82b0126516308254a64ef251245d024ebbc0224582c8423d66c012337f35b22a83ace20d53b2f209f67771f233dd11e6c691a1e4a28f41d6cc1251cca14431c4f9d401c21cf93
  | 8, 2 => 0x5464510053f686ff53af9a6d53a138d5536d36bc52f4ce4052da947052d9dbb352c743405259d3f651e8ca485148bef55146eedb4fd860234fb656414f67b15a4f47666b4f23b3f54f18773d4ddd2f934d654bd94d54562f4d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934982a83a48ecdfec48729a874732c7a146710d20462a81b7460f732745f2116545c4a49d455186bb454ab35b451c491b451304ac44fac76444bce07c44a1f9124291700b4273a13c426ce24241a5e610416b83fa41579f7d4127055140bb7374404f1c0b404bf1993f96d4a93f3c68383ef803273e95daab3d5b38783d4653de3d421e443c5a87423ab903833a5d6d8d3958a0f3
  | 8, 3 => 0x6efb5b9c6e9f6f316ddf9bf86dbc6b376ce1db266c7230226bdfc9916bc50eb06ba28d866b6945db6aad1ab569f7689d69a020e9687be4eb6845dcd76820446d67fd978d670c27f966849277660fb0e365cf86ba65a9e55465a07173658d4dec653f8376650d018563e0daa3632cf89862e4a82462df2e226256236e623d59bb61cbcfb861ba2ea661aab76f6182ff09615fcb71611f4c9560e2837260b4fdac5fe8db155fdbcaf95faa0f485f0070025ec0a0d45e76f40d5d9313835ccd19515c6d87de5c2fe5c95c09abb45b104e755abc8ed05a659f51586cdc5d5843cc1457071c3856d70d6f56cab362566fec9355ca6f1f551c322b54faa4b6547a381d
  | 8, 4 => 0x89002969887fc317873abcfc86ca8c49863e8dca848e7339847d64f584515c628269d18281a96b4a81a0fddb81825f1680f8674380a4cea9805cdfa1800163fe7fd0a08c7f3218677ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e22d36f7e1a41d17df89e587dbe67387cd1c3137c5139427be224367be06ce07b71e4607b4f81ea7b34b1e67b0689127b0410d47a7d51517a74076c7a72d595796de2c7789c2ad678684b4e781bbe88775fe21d7703944876f5200b769239d87610422375ae762f7506df3b744b2fc67433b9e773f5bfea723112c2716e180b712eded37124643070c409cc709f29e0709007b3702538916ff842d26fe334a96fdfd470
  | 8, 5 => 0xa8249728a81a4110a7d6ccb2a7b45779a7451c10a6c36e48a69ea38aa637c91aa5131d6fa4d49b60a4c972f6a3bc95ada2dc573ea250b03aa1227608a0580e3a9fdffdca9f665d639e87d3649e6b37349e2ebeaa9d99e6009d7dd3be9d5b548d9d4346a79c5f7a039b2729919af4a6149a6fb1559a412a4699e605dd999d40fd980b978697c1956c97a08bf0971576b396d0746a96bfd52d9676bde995a5e4029501a085948b205493ed392e92e0a5cc92b76c1d923e8a8f92251e7690bdf752904481bd8e6174548dbb17a38d6196138cf9d90f8cf5db518c564a1f8c2c63ac8bfe1f158bf9ac1f8bd5dd3d8b313f378abc432d8a59084f8a31c075891d8b73
  | 8, 6 => 0xc7bf2e41c7b2b977c749d4ecc665ab70c5b466f5c5abd254c550af1cc541960cc4fea445c401c7bcc3fbbc62c397ce49c31a71ffc2838668c25b793ec24a4dcbc1c961a3c1a17268c0b1d38bc01f313fbf6ba5fcbf203be4bf043721be9151c1be3cff8dbd29a123bceb6dddbc61b383bc493651bb73ec4eba7e2584b94a71c2b91526ddb8acea46b893fc46b7f3667ab6e81122b64c94f2b55cf615b54ee1f2b4ca53c9b4bc9425b36f1e86b359fd8cb2eae545b1c03c6db1969067b0ba412eafe6373aaf29480eaec60e88ae9e95c5ae42d19aad2b887facade3f4ac0707d9ac03c689ab8d39dcaa8f5ebaa9dcb0daa9167427a8836763a87d0737a854886d
  | 8, 7 => 0xe2b31bb3e2a438f4e2699555e1f7d916e1daa23be1b418c1e152439de052c65fe02ff8c6e0197569dff6d8e6dfdc66f4df752a01df632782df333469ded08536dd4e61d9dcdb46dbdc6d9039db9cc1d4db22e5a3da67937ed9ce1a0cd980a4dad962ace9d92f797bd8a058a1d76b586dd744e4e4d714b7dfd70629ebd6d9413cd5d1d8d7d58cc4afd56e1b5dd4a1fb70d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d220727dd20732cdd1f2a976d1d1994cd1866965d0a58c92d0a04b2ccfa4cb5dcf2bfc21cf2a06eace077de0cdf784aecd087d4bccf611f9ccb1442eccaea0ebcbf8a2e1cb4cccc0cacc134fcaa8a944ca247a61c8ddcc02c88e04d1
  | 8, 8 => 0xfbb7c077fb8c9ad2fb7f6cb6fb443382faea3f8cfa8ae9a3fa15893bf9305a69f7e6f7f4f6ba45b7f6b1a46cf65a6128f589f083f50052a3f4ea3e47f4d53b27f3f7ad9df3e99500f3b5d1abf3a764faf3481209f2d80fa1f2d2750bf2721ab8f2510bcaf2355aabf1c13b9ff1585dc2f110d2ecf0ed0e96f0cb414af0ca0198f062e301efa22a00ef56e089ef463ff4ef3c85c6eef0d408ed4cb68ced407379eb9a0147eb9773f1eb6e52dfea35130dea1cb7a9e9ece1f0e9c11186e9b0e5b2e98d012ee955a311e90c618ae7ab06f8e7a23e5ee79942e3e7484ecae682d354e6666fb2e646e807e60659a2e6004226e5b9d19ce5443967e4f1973be3c899ba
  | 8, 9 => 0xff4ee851ff26a433fea82cddfdcbb131fdae81a5fd7c02acfd23babefc566e63fc481500fc278b8c
  | 9, 0 => 0xfbb07c3ff98822def1b3c92fcd087d4bb2f317faac905a35aa179779a31aba409222e77085e9baae823aeeab7b9511f56992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe83f2081f13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef011f2fca40ebf39420c51f0e90542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x2159c104c9400
  | 6, 0 => 0x651012010075181414c000000651012010063188404c0001d8404c93000000194404804019c104c93000075181414c0000c9104853000000194404804000065101201
  | 7, 0 => 0x180000038d5200000000010441000000280220000000000000080000000000020000000000000000003812200000000000000c0000008062000000016324800000040416200000000e028800000000000002000010d008800000036514200000001a4048000000038062000000000000000000000012102000004132480000000000e10400000413548000000000000050000041058800000000014101000000000000800000000e101000000000000400001040a2000000000000004000060505200
  | 7, 1 => 0x184354800000002806200000005945080000006041620000000000000000000038162000000000000008000000012101000010d02880000000000e101000000002840800000000000200000000000180000000000020000000104410000000014101000009945080000004340620000000000084080000635012000000000000014000006012200000000a3048000000000000050000000000004000000000000000004105880000000014010100000c1018800000000000001000001a104800000000812200
  | 7, 2 => 0x200000123248000000048d520000000194508000000604162000000016304800000036441200000000005841000000480620000001884048000000000000050000000008408000000041104000000000840800000000a101000000a0488000000000161020000000000000000000000000000000000001000000000a1020000012018800000000816200000000000001400000000e101000001403880000000000000400000000000080000000121040000000008408000000014101
  | 7, 3 => 0x404404000000000004000000000000c000000016102000000005840800000000000100000000084040000104c9200000000000000c0000048142000000194008800000000000002000000010441000000001610100000160488000000000121010000000038408000000016102000000000001000000281620000000000000100000000121020000000048410000000000005000001601880000000000000100000000384100000434162000000000000008000000016102000000000000400000000e102
  | 7, 4 => 0x41038800000000000002000000000000000000000000500000000000080000000161010000000028408000000000004000000000000c0000000000040000000404404000002814200000000000840800001641420000000000000040000000000030000014018800000000000003000000e32480000004040e2000000000000004000000014104000000000000c000000000001000009532480000000000000100000004044040000048c5200000000040441000006050c2000000000000018000062101200
  | 7, 5 => 0x101048800000000000001000000040440400000000000500000000000000000058142000000002038800000000014101000000002840800000000210100000c1104800000065101200000000000000400000000000500000000504100000000000020000000008408000000000000000000000001000000000210100000000284040000651012010000000000000000000000001000000000000c0000001081020000119050800000000012102000019410480000000010110400000143248000000050d5200
  | 7, 6 => 0x584080000264d42000000000028404000000000005000001a40480000000000000400001803248000000000000010000000000008000045514200000010101880000004340e20000000004044100000604162000000000038408000010412200000000000001400000000a1010000014314800000000000001000000003840000001040a200000018141480000000014010400000c1038800000010485200000000004840800000001410100000414348000000000000030000012324800000000002102
  | 7, 7 => 0x800000000a1020000180354800000000000001000000000001000001041620000000000000000000000000000000000038408000000812200000000030041000000000000200000d9048800000000000002000000000001000000010110100001013248000000404d520000000d43548000000000141010000000038404000003812200000000000000c00000000a102000010104880000000000e102000000a038800000000014104000000000840800004040a2000000000000014000000000000
  | 7, 8 => 0x1800000000000400000020188000000068412000000000048408000000000005000000000000c00000480620000000000284040000000000040000014324800000002802200000000040440400004350c200000000000000400004341220000000000584080000604162000000000048408000000012102000001603880000000080620000001010588000000000021040000000404404000036514200000001230480000006341620000000004044100000000000020000018048800000000016101
  | 7, 9 => 0x384080000018c9200000000635480000000000000400000160188000000434c92000000002058800000000012102000000e050800000000002101000000a0188000000165142000000000404410000000002104000000003841000000001210200000000000040000000061040000000028404000026514200000000040440400000000e10000000000484040000060122000000000058408000000000003000010131480000000000000600000023248000000008d5200000000a0488000000068c9200
  | 7, 10 => 0x10000000016102000001601880000000000210200000000284080000000000020000181430800000000101101000000000840800000000610400000000584040000008c520000000c92148000000600c9200000000005040400000000000300000000000000000000121020000019450800000060416200000000000000400000001610400001884048000000028d520000000000000080000000000020000016048800000000002101000000a0088000000000000020000000000004000000014101
  | 7, 11 => 0x1190508000000028c520000001941048000000000121020000000000004000000000005000000000000c0000000000020000000000008000000000005000001205080000006500220000000000000040000058c920000000000000000000058d520000000000284040000028142000000000000008000000000004000001601880000000000e10000000000000080000050062000000000000014000002816200000000000841000004341420000001013248000000000000010000000038408000000012101
  | 7, 12 => 0x104410000036514200000000000000c00000000a1020000000048408000000012104000000005840400000581420000000004044100000008c920000000d435480000000000e102000000000001800000000000200000590508000000000121010000000058404000000000002000000005840400004040e200000010505080000000000e101000000000001000000000000200000000184100000000000040000000058408000000016104000010d43080000000000e100000000000000c000000000004
  | 7, 13 => 0x104410000040412200000000005840800000004110400000000484040000000000000000000000008000000014101000000000001800004040a2000000000048410000000000002000000e0088000000264d420000000000000140000018c9200000011545080000000001210100000000584100000404062000000194404800000000000002000010143480000001041220000000000000080000058c520000000412148000000000000010000000038408000030501200000018c404800000000000006
  | 7, 14 => 0x484080000000161020000000000004000000000003000000000000400000480e200
  | 8, 0 => 0x50410000000000001000000000000c00000000e10000000000084040000000141000000000048410000000000000000000040440400000000000200000000000040000000000010000000000000000000000002000000005040000000000e10200000000284080000000c910000000000000080000000000000000000000008000000000001000000005040000000000000300000001044100000000000000000000000014000000000001000000000000c000000095102000000004840400000000a100
  | 8, 1 => 0x1410000000000000180000000121000000000038400000000000003000000000000800000000e100000000000000000000001210000000000584000000000000010000000404400000000012100000000000000c000000016101000000003840000000008110000000000000140000000000010000000000010000000000002000000000000400000000e10200000000000040000000c1100000000005840800000004110000000002144000000000d51000000000000004000000012101
  | 8, 2 => 0x1000000001210200000000504100000000000050000000038408000000000003000000004840000000000000400000003544000000000000050000000104400000000000002000000040441000000000000100000000504000000001011000000000048408000000041100000000000000800000010d100000000000000400000000000100000000000000000000161000000000028404000000000004000000000000800000010110000000000000100000000000020000000058408000000101101
  | 8, 3 => 0x8400000000016100000000000000800000011410000000000000080000000141010000000008404000000012100000000005840400000000000200000000584000000000141040000000000008000000101104000000010440000000010110000000000384000000000000020000000000018000000101100000000000001000000000e10000000003044000000001011000000000008400000000014100000000000001400000000000200000000000040000000021000000000000004000000014101
  | 8, 4 => 0x100000000151000000000000008000000014100000000000000000000000a10000000004504000000001011000000000000000000000000002000000000001400000010d10000000000084100000000000030000000000004000000006100000000000000c000000000001000000042440000000000e1000000000000004000000014100000000000000c0000000000020000000000000000000000000000000000000400000000a10000000000000080000000000050000000000000000000000004
  | 8, 5 => 0x404410000000000003000000000000c000000000002000000000001000000011510000000003244000000000000040000000048400000000000004000000000000c0000001011000000000038408000000115100000000000841000000004110000000000284000000000021000000000048400000000000002000000000001000000005510000000000284040000000000010000000038400000000041100000000000840000000000210000000003244000000000121020000000000004000000000001
  | 8, 6 => 0x504000000001011010000000018400000000085100000000000001000000000e10200000000000080000000000020000000028400000000101104000000000840000000001210000000000000100000000061000000000000008000000000004000000000000c00000010110000000000184000000000161000000000038400000000000004000000000840000000000e1010000000000004000000101101000000000000c0000000000010000000000008000000109100000000001841000000000a102
  | 8, 7 => 0x84100000000161040000000414400000000000002000000002840000000000000300000000084000000000c9100000000003840000000010c100000000031440000000010110000000000384100000000000020000000000004000000000002000000000000000000000a10200000001044000000000c9100000000000001400000000000400000000000000000000021020000000000008000000016100000000000000000000000210200000000584040000000000020000000028400000000006104
  | 8, 8 => 0x5840000000000e101000000000000800000001510000000000000040000000141000000000008410000000012100000000005840400000000000300000000584000000000000040000000404400000000012101000000000000400000000a100000000005840000000000000400000000000040000000c110000000000000040000000061000000000008404000000000003000000000000c000000000002000000000000400000000000400000004044000000000121020000000000000000000000001
  | 8, 9 => 0x204400000000016104000000035040000000000000200000003144000000000021000000000000008000000000002000000000000000000000000400000000000140000000061040000000038404000000000001000000000001400000000000200000000484080000000161020000000404400000000000001000000001840000000005510000000000000100000000141000000000000008000000000002000000025440000000001610200000000084040000000161040000000000018000000000003
  | 8, 10 => 0x5840000000000000500000004044100000000061000000000000008000000000004000000000000800000000000100000000000080000000411000000000000004000000000001000000002840400000000000200000000000100000000021020000000058400000000000002000000000000400000000000200000000184100000000000030000000000008000000101100000000000000c0000000000050000000058400000000000004000000000840000000000000400000000584000000000c1100
  | 8, 11 => 0x8408000000041104000000000000800000000e101000000004840000000000210000000000584100000000000020000000000000000000101100000000005040000000000000300000003244000000000141010000000028400000000012100000000003840000000000000000000001044000000000000000000000000008000000016101000000004840000000000e1000000000018400000000000001000000005841000000000a100000000000001000000010d1000000000048404000000101100
  | 8, 12 => 0x1000000000000200000000504000000000d510000000000584000000000000020000000104410000000000003000000010440000000010110000000000384100000000000040000000354400000000000002000000010440000000001610000000000284000000000411000000000000008000000016100000000000000400000000000200000001044000000000061000000000028408000000000004000000000000c00000000e100000000000000c0000001011000000000058404000000016102
  | 8, 13 => 0x1000000000000c00000001210100000000000080000000161000000000104400000000014101000000000000400000000e10200000000000080000000121040000000008400000000000002000000000000c000000114100000000005840800000000e102000000003841000000000e10000000000084000000000000020000000000000000000012100000000000001000000000a100000000003840000000000000400000000000000000000000040000000038400000000006100
  | 8, 14 => 0x284000000000000020000000048404000000041104000000032440000000000000200000000584000000000000030000000000004000000012104000000000000800000000610000000000000040000000411000000000038400000000000000000000000000000000000a1020000000404400000000105100000000000000800000000610000000000000080000001011010000000000000000000000001000000000840800000000000200000002544000000000000030000000454400000000012100
  | 8, 15 => 0x484080000000000020000000038404000000000001000000001840000000000000400000004304000000000121020000000000010000000041104000000003841000000000000400000000000080000000121040000000424400000000012100000000000000400000000e10000000001044000000000121000000000028404000000012100000000000000800000000a1000000000000004000000012100000000002840000000005510000000004144000000000000010000000000008000000002100
  | 8, 16 => 0x10440000000010110100000000484000000000161000000000000010000000041100000000003840400000000000100000002144000000000161000000000038410000000041100000000030440000000001410000000000084000000000000030000000000010000000081100000000000001000000010d100000000035040000000000000200000000084040000000000010000000314400000000101100000000043040000000000000100000000284000000000000050000000058408000000105100
  | 8, 17 => 0x384000000000121000000000058400000000000002000000000000c0000000000010000000000004000000000004000000004840000000000000400000000284080000000000040000000038400000000000001000000003840000000000000200000000000080000000141000000000000008000000095100000000001840000000010d10000000000084080000000000020000000354400000000000001000000005040400000000000600000000000080000000151000000000000000000000000001
  | 8, 18 => 0x40000000411000000000048410000000006100000000002840400000001410400000003504000000000c510000000000184000000000c5100
  | 9, 0 => 0x400000000000000000000000040000000000020000000000000000000000001000000000000800000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000080000000000000000000000000000000000001000000000001000000000000100000000000100000000000000000000000000000000000002000000000000800000000000400000000000000000000000000000000000000000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 5 => checkCutEntry dom_105 roots_105 5 s ws hint
  | 6 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 50 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_105 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 36 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 36 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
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
private theorem z7_416 : ∀ i, 416 ≤ i → i < 431 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 416 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 431 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 342 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 342 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920627688306718645670313459712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100175__k11_aux

theorem PEqualNP.Outside.V_meta_100175__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627688306718645670313459712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920627688306718645670313459712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100175__k11_aux.upper, PEqualNP.Outside.V_meta_100175__k11_aux.lower⟩
