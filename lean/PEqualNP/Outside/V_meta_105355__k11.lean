import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105355__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffccccffff0000cccc000000000000ffffccccffff0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xeeee880000000000eeee880000000000eeee880000000000eeee880000000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_107 : Nat := 0xf0f00000f0f00000f0f00000f0f
def goal_107 : Nat := 0xffccffccff00ff008800880000000000ffccffccff00ff008800880000000000
def roots_107 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffccccffff0000eeee000000000000ffffccccffff0000eeee000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffffff00cccc000000000000ffffffccffffff00cccc000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffffff00eeee880000000000ffffffccffffff00eeee880000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcffffff00fefef8f000000000fffffffcffffff00fefef8f000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(16, 80), (18, 50), (18, 82), (34, 50), (34, 98), (48, 50), (48, 112), (64, 80), (66, 82), (66, 98), (96, 98), (96, 112)]
def r1sG : List Nat := [16, 18, 18, 34, 34, 48, 48, 64, 66, 66, 96, 96]
def r2sG : List Nat := [80, 50, 82, 50, 98, 50, 112, 80, 82, 98, 98, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72645653705296]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef4f3068
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x500050000000000050005000000008000800080008000800080008000940000001400000014000000140002000200000000000200020000000050005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(11, 43), (17, 49), (18, 50), (19, 51), (25, 57), (26, 58), (27, 59), (33, 49), (34, 50), (35, 43), (35, 51), (41, 43), (41, 57), (42, 43), (42, 58), (48, 49), (48, 50), (56, 57), (56, 58)]
def r1sG : List Nat := [11, 17, 18, 19, 25, 26, 27, 33, 34, 35, 35, 41, 41, 42, 42, 48, 48, 56, 56]
def r2sG : List Nat := [43, 49, 50, 51, 57, 58, 59, 49, 50, 43, 51, 43, 57, 43, 58, 49, 50, 57, 58]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [61749452288561, 61723665707314]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f00000000f0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f00fd9e1c433b681edb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffabfd9e9c6b7b6abedb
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 6 := S_59.noCircuit

namespace S_107
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (34, 98), (35, 43), (35, 99), (40, 104), (41, 43), (41, 105), (42, 43), (42, 106), (64, 72), (65, 73), (66, 74), (66, 98), (67, 75), (67, 99), (96, 98), (96, 104), (97, 99), (97, 105)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 34, 35, 35, 40, 41, 41, 42, 42, 64, 65, 66, 66, 67, 67, 96, 96, 97, 97]
def r2sG : List Nat := [72, 73, 74, 43, 75, 98, 43, 99, 104, 43, 105, 43, 106, 72, 73, 74, 98, 75, 99, 98, 104, 99, 105]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73715113747016, 73817790302306]
def xsM : List Nat := roots_107.map (· &&& dom_107)
def goalM : Nat := goal_107 &&& dom_107
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xcb43d3d9
  | 5, 0 => 0xd9cde658
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f00000000c0c00000c0c00000c0c00000c0cf0000000f0000000f0000000f00c0c0000000000000c0c00000000a0a00000a0a00000a0a00000a0af0f00000f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x57085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 108 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c0ff00798fc003e3e0063833236d7fe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8ff42f9afca5febeb46ba33276d7ff5b7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_107 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_107 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_107 == dom_107) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_107 goalM u ys) : RunD dom_107 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_107 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_107 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_107 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_107 roots_107 goal_107 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_107 goal_107 := by
    have h0 : isConstB dom_107 goal_107 = false := by decide +kernel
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

end S_107

theorem low_107 : Lower dom_107 roots_107 goal_107 6 := S_107.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (33, 49), (34, 50), (34, 98), (35, 51), (35, 99), (48, 49), (48, 50), (48, 112), (64, 80), (65, 81), (66, 82), (66, 98), (67, 83), (67, 99), (96, 98), (96, 112), (97, 99), (97, 113)]
def r1sG : List Nat := [16, 17, 17, 18, 18, 19, 19, 33, 34, 34, 35, 35, 48, 48, 48, 64, 65, 66, 66, 67, 67, 96, 96, 97, 97]
def r2sG : List Nat := [80, 49, 81, 50, 82, 51, 83, 49, 50, 98, 51, 99, 49, 50, 112, 80, 81, 82, 98, 83, 99, 98, 112, 99, 113]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [73749477077328, 106803760353378, 106735362789425, 52928515813682, 73817924915298, 72645670547792]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9967dd29
  | 5, 0 => 0xdb51fd8eca06959dc3829f77aab5ee83796922926f441b576065c04b
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000fe000e000e000e000e000e000e000ef000f00000000000f000f00000000f000f000f000f000a000a000a000af0000000f0000000f0000000f0000e000e00000000000e000e00000000c000c000c000c000c000c000c000cf000f000f000f0000000000000000
  | 0, 1 => 0x300030003000300030003000300030000f0000000f0000000f0000000f0000000000000000f000f000f000fc000c00000000000c000c00000000a000a000a000a000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x538c05518b05a53185539805318705536105531405
  | 6, 0, 0 => 0x531805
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
  | 0, 0 => 0xfc03fe7c3ffbc0ff01ff8ce600383fe003e003c1ef1ff8000
  | 0, 1 => 0x1e1f087ffc7c0001fffc001e01990ce6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c02aefcfffbe8ff55ffdef7a5faffed0fea97c5ef1ffca55
  | 0, 1 => 0x141d0875a0500000d6a9685e51991ce6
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
  | 4, 0 => 0x48e39134
  | 5, 0 => 0xfeab89ded568ac5a673f6bb03e6b0387
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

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

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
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

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 64, 72)] (by decide +kernel) (by decide +kernel) low_114

namespace S_123
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 43), (11, 75), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (33, 49), (34, 50), (34, 98), (35, 43), (35, 51), (35, 99), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 58), (42, 106), (48, 49), (48, 50), (48, 112), (56, 57), (56, 58), (56, 120), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (96, 98), (96, 104), (96, 112), (97, 99), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 10, 11, 11, 16, 17, 17, 18, 18, 19, 19, 24, 25, 25, 26, 26, 27, 27, 33, 34, 34, 35, 35, 35, 40, 41, 41, 41, 42, 42, 42, 48, 48, 48, 56, 56, 56, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [72, 73, 74, 43, 75, 80, 49, 81, 50, 82, 51, 83, 88, 57, 89, 58, 90, 59, 91, 49, 50, 98, 43, 51, 99, 104, 43, 57, 105, 43, 58, 106, 49, 50, 112, 57, 58, 120, 72, 80, 73, 81, 74, 82, 98, 75, 83, 99, 98, 104, 112, 99, 105, 113]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [73843962765896, 61749452288561, 73749477077328, 45231934425131, 73818058737762, 38600001671473, 46356524839211, 61753730478386, 52927590443825, 38600001603627, 73848257733192, 73783934273616, 61724608843826, 72680144521296, 106760592122440, 106769722527793, 73818545735778, 61749453269809]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 3 => 4
  | 4 => 14
  | 5 => 191
  | 6 => 882
  | 7 => 572
  | 8 => 41
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfce8b7bb500676e4291d80c710842147
  | 4, 0 => 0xf460916ff44415a1e099da39ccf6c791ca7a689db89be802b11c20a1840a05be7a60af386d48a1f54a38aa2d4487b021394fd6b607fbfafb
  | 5, 0 => 0x596e82db5804588657bbf883565ce30c54e1e9af53c9a8d45255312b5171e0fb50ddffcb50d4ab6d4f2ee0d84d5f77bb4c72c8ac4b9342ca4a0ae89049dc4fff49cbdd71444cfa3043101e9e42f1ff4742a792c8427c4d0e4194630e419408133ff6b7143fde849c3ed4fd093bff89d53a5fa15b3912533b3814445a36cdd0a933936ffa332f54ba330e40fd32f0a1833095a6f7302956ef2afd061d2953948426bde76825fcefee2209b79d216ca98e1dc18c971d7a29c91cb893c719554a87170160861618781b15fc44e31539d2b21418b5741412eb7713fd9c5412e753bd11a567cf10aad8ae0efaa6a909ccf9190908448b05146234048c7e7e0419d313
  | 5, 1 => 0xa4e6d954a3fad618a1717ed2a14c30cf9ddf7ead9cf34a029cda84a099d76f9599bf66b2975e88bc975ba15f9661123e95f2c23193d443b893c8eee39366624b92778d0891c4ff4f8fc19b4f8f7c771d8e3faed38de1230e8d1ebd1c8c5b21278c118c428a708d8c8a42b80e89dc77d886e07e93857eabba857bb1498508a38b838d7e2e8320f1b982d67c2281f6c20f80ae35427f4aed977da20e787d56b22d7d4466c17c3680a07bbd69897b92f9a87990cdee789e9d7b7734a202754d22347351c6606fce3ef36d4f9a0f6bf7f9e667b062f0675abf0665c029c764c07ba963379ae361b9c3e6605aae6f604321135fee22595ee07ba75cd39d075af88fc2
  | 5, 2 => 0xfe5a5b1bf7fb78e3f7cdf899f75f2b46f43b47a9efd0e9f9efc8c3c9edb8894eebe7ef3eebbbef55eba3df30eb8fcb40eb771adaeb5acf4de8db0639e89195cae7f5147ce73c4fe9e610e7ffe13dfe1fe00ce740ddf7d42cddcbd443dd86ffc8dd3004f5dc131c9cdb8bcf54d943d1c4d891be78d77f0ae9d7470bc4d7252fe6d399a6f3cf460d2dce93f315cccd7592ccae339acac658a2c79790a5c762b524c5190814c410762dc375449ebdf4f9a3b7943d54b4a967cbb46387f8b3684165b363bd30b013c1b6aff745e8af3c4976addd366aadc28d01ad7351deab90987daac22547a8f239f2a8186230a7d3d7cba77ee38ba6d85003a5ddc0e2
  | 6, 0 => 0x14c53d8e14c4678a149ff35314124a60140f8577140d0c2b13f22532136f28ca132bb0751255e2d1120194a711ccc23511a43dcf11769f6810bb7a9f10b3c6781033b143100a41990f52ed2a0f05d05a0e899e580e60d6470d4befcd0ce583350cb486c50cb3678c0bd572eb0ba175f10b908f280b7576080b30a18d0aa227f00a5ae2dd091d41830908448b08a7bb900845a9cb083f47b40839435d0822b2620794a4e6075b4ebc0721de39059fb07d0581444d0522611e04d437010423a8c3041ad109040adae90352cc58031a7e4c02e4440602ce618b02b59c2902a7ba0a01a2faf8019c56300180e95e01071bb500fb3a0f00f784d200baea3200b5f0f2
  | 6, 1 => 0x2920052728e09174283c533c280d80ab2808526327e0bc0127a130a3265d14782657b0612656d23f25d8361725bf641125ba473b2581b04d2555d18e2522201a24df34b724c518c7249a5784246c707523d0112c237cbda6236e7841235fa41522fd3c662281c9322278c4542261d8c0215c430121571e2b21556d2520cb8b2520cb6e382020335520002e651ee6e86c1ea14e971e4628e61e3e87d91e07a5031e077b601dd463f01d8c1dbc1d6cf42d1cd9d4cf1c9870fa1c8eff8c1c3601ef1bab2dac1a613ac91939ce1118773351184e2f1c1820e1e017db6ada1748944c16dd72a616dc1410165a12fa1627f16315f0c39715e82b8515e7169a157e1dec
  | 6, 2 => 0x3716539d36f230e036edf54d36cd3d7836beeb7b36aefd3636915471360dd1b8360c8f9235c4b889355ed11b354893bd34f3007434d0163434b750d23477906033d5f4b833ba4d0d32e787b232cbeb1032bec7703239c0e83226272a31de8764318e57dc31702054313ac7da311ac2d030e4bd013095a6f7308a2cef308a2a8430557bc42fd1e4382faac86d2fa4fe702f9b17d62f993c9d2f2d86492ec2e42a2e4283e62dd847892d7245542d5ab3762d5482642d1433ad2cae80c02c9d25ad2c3c2ef52c3735b52c1006552bc7c3ba2ba73dd62b955fbc2b8b9bce2b5f9be52b39d3f52b30a43e2b1ac76a2b0b47432ac956882aa72e6e29fdf9c829297695
  | 6, 3 => 0x43cf73df438ef59543771317437574ff435caf9d43397453430b1c7e43059c5042eea0b04267d4c4425eb7694237e6d7419b7f05418a608d4182c2444172085a415429b34143b72540ca5cf44045ac4d3fd6fc893f2ea8c33f14d1663ef06d8d3ec0e0c03eb51c353e8c711f3e47f4553e3b013f3e20deec3e083f9e3dfd6dff3dedb0953de92aa33de099023dd727943dba91123d78a00c3cf7e42b3ccf0bb33c92ebc73c72dda33c04834f3b5cd85a3b390faa3b1dd9bc3a87f8523a87f5e73a64bd083a124cf039df956d39cdd026399b77f33977a99c39741860392392e2390c3cc238b50b6038a49ad238259aae37de341c37743cef37565e503738eb9f
  | 6, 4 => 0x5883a1e65865355257f1a12357e2fa2c57d28823570ee21256c5bbc356a51587569c0c2d55e47c34555bd81f550db61555070cfb54f00bfc54837ddb5460fe40544882365431a2d35400fd65529c695f52706976525fe3a25256bc91522b94fb521cd30051ce16a251a49f8751a343645140a8d45090892a5083c9ec4f45fdc04f3d9e324f00d2814ddc98624dd4bcc04dc9b2254d86ff3f4d373fb64d131e8e4bf29c4b4bbfae5e4bbb69e84b4182884af240994a2d14034939781f4913dfcb490f600648cafda648c6e59e484c85214810444f47f2784047e6f60647b33d344769d0ab475ae2c0474145b9472c726f46a6ba8c45fa763245155f0c43eaa260
  | 6, 5 => 0x7182f45b7177232470ef2ef470c32f0b708e25c8705860127049a8fe7016772f6fce3ef36f97aa356f83dcec6f5f33a06f5bbbcd6ee608b66e5a9ce36d74d1d66d3ac4536cc4fbe86c89aa906c7012c46bbf27576b5cd64b6b537dc56b37ba6b6aef79bd6ae1979e6ac7a9d36aafed866a62472a66cb785b6675558e655df06a64f1669364e08fe464b58e9d646e4b5d63900c8562bbebdb628bdf2d6274ec2462514dae624f156c622168a761ac7d1661957e866147fecd6139ef0860e3cc3b60c102ef6076d0cb6039003b603460735fdf0d295f36683f5f283ca45efba88d5ef0e93d5e43ecfa5d38037b5c4f3c3c5bd7035b5b46d3af5a830f1b58d60617
  | 6, 6 => 0x838965f68322aa5582ecd1ff82ca86cf8294af8d822bf44381d9a6fa817e298881734a998127353180de744d8060e2678051e9d47f4aed977e87b81e7e8440d87e6d78737df79b897de128657dd801547dbd1e917d588f0e7d18cb5b7d0708897cf38afd7c4569ba7c41fc3b7becc1687be6be387adff5087aa22cba7a98cb6d7a728ea07a1e2e1f795ddd25793b3f7b78fce36878e80e40784bdc18783772d277cb458b778dd2ac77807f5877757f367773e10e77729d3976c2c74b7665d0d975e3653475955ff37590aa3e754d223474ea75e27469896d73d957cf73d1b7e973a80baa7373bd03731afff873065b2972dc058472640fba71eef60571d8b132
  | 6, 7 => 0x9449e3e994242d8c93096b089302295d923e7a7c9220039691f69a5191cdc1d9915b58f9914f4949913740669123ea0b911a6f0890f7fa8f90ef576790df352d90d3e22690a3e3d5901c8fe2901a99958fb2179a8f24d3138f0262598ed6af438ed662708e918df58e33d09b8db3c1868d957a3b8d72c5778d3704d18cfef65b8c7dd6608c742c0c8c6510fe8c37a1c58c29bfa68bbc0fbe8b9981a98b6051ec8afb76a08a8b068f8a5c8b148a4fb53789ef66bc890568b988e1ad0888bd4aa7880a7de287bd7d9687879e5c877d525b8739750386a618728678656d85e3732785ca329985b7888785ac1be28558987c849696d08458713a83d2fadb839059b3
  | 6, 8 => 0xa555101ea5550db3a53a66b5a4eb2b92a4cdec22a3f0aaaea2bb2a26a27ed801a272918ca24747c9a185f912a15d7076a10dc442a0dae984a093aa7da043ec5b9fbe6ee49f903be49ed0914d9e7699159e5029b79e1295f19df86d5d9dcd239a9dab74a39d559a969d1644c09cf12e669cab9f309c93a0139c3c45df9c1292919be7da9c9b72afcc9add00909ab9c7b19ab8d93b9a4451e398edd79498e9588698c40a8398c40818989e1ded988e172f98810c9e983b546b982f0a25982a8744975fa513974f7c8297112ddb96e58ee19670be809662dc619655f0d0963a03e99612251d95966e54956afda895697b9694a006b69488d1f2946b23b694525e54
  | 6, 9 => 0xb5331699b486ad7cb45e9366b45521f8b4401bccb4351e65b4253becb419d0a0b3e3e03fb3b80182b33a8d37b26b3c40b2629710b227fa8cb1f9aa30b09efd09b0718491b0145188afd9b5fdaf6656b1af308227af0c1708aea39512ae4bcb92ae471e63adff4326adee7611addaea4badb6e603ad157273aca34f58ac9a8abbac8a89f6ac076195abdb61acabb65e48ab968d31ab7351e7ab4e1098aaf8af18aadb96e4aa956e47aa1c053daa1b47c1aa1732cbaa05859ba9d1c1cca9823401a94aa3eba93cc1d4a86ad086a83802c2a8372eeda7c98f4aa7c08d75a79b1f85a77ee38ba76f1f9ca72a4b21a7151a37a6804714a6230837a5db0c78a5579d9d
  | 6, 10 => 0xca19604dc973cc9cc971d635c9272b50c8727329c86e3e07c84cb5e3c76b303fc6dd73f7c6bde6e1c6212cbcc60a6f12c5f85444c4bf3087c4454f46c4454cdbc3b04ee8c365eac4c2f9af38c2e0e9d6c2c9be17c2af4e78c0d863ecbfec839fbfcb28acbfa25034bf91da05bf499a64bf0f077fbeebc695bedcb8b9bea2665ebe7072a4be58567ebe52ed5bbdf11e3dbb9bde58bb884fe1bb34fb1dbaffc826ba9cdd76ba54c1a2ba121cebba0c328bba0c3020b9d19ea1b999ef4cb9636cf9b8f3f8e0b8ba3ffbb8a16075b8812708b7b4b166b75a4d25b70d0600b6885559b685a3f7b67cbb63b670c0c7b5c033d6b5a2f3e0b5920bf1b5577a72b54bdbfb
  | 6, 11 => 0xdeb9c5f6ddc43cb1ddbc00cddd86ffc8dcc33839dc865482dc8042a9dbd37675db54dd8cdb2864f7da3fa1c7da0e06e9d9e8f875d9603e3dd8738f2ed84a5a62d7afca9ad784c0f4d756c25cd71c30ddd6f4cb2fd641d68bd604d237d56fade0d543adf7d50cfdbad4ff43a2d4fed97cd4a3a60cd4a10299d48bbdd6d48b62dbd476d661d4744635d448fc72d3f27742d399a6f3d30f78ebd28e5ed1d2801582d258b4aad2572626d2191c60d15e5e52cfaa184acefa545ecef6e49dcef5d029ced15b06cea772e8cd9ef831cd0eb38accdeb539cccd7592cbe7244ccba708accb330ea9cb0b9f22cb01783fcaca898ccac5bcc1ca9b50ebca8b2b42ca7babfa
  | 6, 12 => 0xf1690fc5f0c56ec5f09c2883f0790d24f05f954fefb78f61ef735297eedff606eeaafaf7ee7eda63ee6f66a7ee30933bedefea8aedb68a1aed1c19aaec0ea4a2ebd3534aebd2af47eb771adaead82026ead2cee1ea65d1d7ea5dfd7cea26060eea180563e9f1b767e9becb6fe9b6660fe88bc768e85fb0d0e856ab96e7c4ab14e7588b18e73a6786e70c202ce65dfbf7e65b9d67e6586b9be544a740e5315464e40bd24ce3f629b0e3bc8979e3b8beb7e329a39ee307a4f4e300fc6fe2d2a901e2c13769e24612dfe24031f7e22a0214e22842dde225a0bfe209acc0e16e1131e0f29692e0c51254e0c419b9e0c1cc36dfb89aacdfa28926df9f903cdf42654a
  | 6, 13 => 0xff90b6baff55e9befeaebfbefe83df14fe81f916fe543d5cfe3b77fafd860bacfd42d72dfd36b8e8fd223201fc9d0594fc8c3be8fbb4739dfb70fba1fb482792fad66b9efa99f3e6fa785810fa6a8375fa20467cfa0c2d95f9f80872f989e725f95de73cf91912c1f7d7b04bf7a52f95f764f651f6f6d772f6470184f5d234cff5679f6df51ccd03f50fc2f6f4f5115ff4e54f34f4e3c30df49eee92f423d171f3ef82caf3c60169f38740def33a7bdbf2c4e423f2b742dff25476f9f21d5fb3f1790bf9f16d60a1
  | 7, 0 => 0x1e4628e61d500fcb1cf98a011cce6d5a1bdd5a8a1b1cd72c1af4975a1ac3ec721a613ac919a3f21b197aebee1937359f19181ea518a376aa16da8b0f160a6b0915fc966e15e7169a159fdd6e157f5514155ce7de150b99b0140d0c2b13f04d2b1386072011d9147d11bbc5fe11b09f4c0f5e5a790e75a1ae0e53edc40e3f29530e3da5240e31fe6c0e0bfe4b0dfdec970dd1ecae0cf5850e0cdcbfac0c79c2e70bdf69080bc379b30b30a18d0ae4364a0908448b08cbe24308ae2ca306d6224f06b4283b05aa185c0550de6804f9368d04c3c981043839540410101903691b930353fb780336bb8202cc7a7f0247e62b012ff42d00d6ba3900801e3f0060a4f1
  | 7, 1 => 0x3ef06d8d3ed2bc743dd727943cf7e42b3c999f173bf723813acd987f3ab14e073a927a4d3a667a643977a1dc384236a837abcd053752931137390c4435c4b8893598b8a03553e4253500f0fa34f079c034ce2f283491496533e0421531dc96bc316df3dd30ebf214301c74862fd3f9992fbdc9b62f661de62eb0c5532e8e2d512e6a0a942e13187e2cc06d712c3c2ef52ba53df42b3a88602b1ac76a2a64c9092a56ffdb2a4789132a43c4c42a140a4b29566118280d80ab2712f18a25f99cd324ea1f08249a578423d7bcc423b408a9239ed24f229b70a420fec7bd202033552017e71a20170cbb2013dd241ff75add1f5d98951f5895b51ebbc7fe1eac9145
  | 7, 2 => 0x574e292056e4c72a56ce9747569c0c2d55d9716d557abcb1555f5b1755286a1d5436adcb52bead63529a7f28522b94fb51cd4fe7519295a95167cd6c515430d0513237be5124d7dc50ae45ee50a43cf64fbc899c4ed43b7f4db83a234d18717a4cccdad34cc5f5ae4c37fae64bfb4c3b4b30b7fc4945f05648ee38f048e6955d48b394a2482f38a64819b5bd4810444f47346c5b4724aab546b577e646a67193465ab11545899ee44560332d44e8fe0744af196a440e063243cf73df435caf9d4293be18427b9ebf425eb769418bafcc4172085a41600f2241224f004113c346408bb97f407147b04045ac4d4042d75a3f93e2033f0932ef3f074be33efebc5d
  | 7, 3 => 0x7a9a84097a82c5b97a0c894179d1f5dc79b4b5e6795180ae77bf137f77b8d3df7773e10e76d8e6a876c2c74b760fbadb75169d4074ba5f897373bd03731577ef725ec2797257cebc72274a8c71f115867181400770b786926fc3b5cc6f0a91e26eeeab586e28f4d16cc4fbe86c3d62636be599d16b99920d6aafed866a4add8f69f77e26686708a8683b08bf67d51b3e67d039c667035e4966cac20364f03a6c64c22747645d109f63e3779e62ce2b1d624c224a6237e403602f6f5a60128e285fe2ec705f6186d85ebc9a965eb59f145e97af495e6360a25e5e55825dc9f9d05c7de0145bdefcb95ae762a959cd143859cb9d27590d583a58bc97eb57b68b4f
  | 7, 4 => 0x965ec548962fb244958a6fa5942378e49231a16592319efa91f69a5190df352d90717f2f9015f7a18ff8e6528f89111b8f28ea918e918df58db77acb8d0ffddc8c9a536e8c8141ed8c6510fe8c5542048c54fc9f8b6051ec8a8805ea89fdeb3989ecafdc881bbd8988071dbe87f63b4c87db1dd58792734986e590be8638627485dcdae6852166c1846a0a0a84574ada83cfc13f83b2814983af7b7983944a528333e97282e0e5118273505481a7a2db8171133380f08819800865687fc9c6f97f637f2f7f463f397ea2a6287e6092157e4a996a7e1df2267e007b527de128657dcc87917dacd9be7d25e6bd7cea3efe7c3937ae7c2515ef7c11cded7ac74283
  | 7, 5 => 0xb18409d4b0ddb2dfb0398f7db03219afb0142933af6e49efaee04f27ae84dfb4ae29c769adf49517ade89a7badd08d75ad493005ad3b9333ad380d8aad1acd94ad061b83ac6e6b4cac65f51fac4e87a0abcd4d6dab968d31ab4c298caad2c5a2a9cbd429a9b5daaca99fd440a8da9b51a74e22b7a72a4b21a6668392a63bc41aa5bc7f85a5771cdaa4ffe906a33532b4a2eb2b9ba2d3fe88a2b93b3ba2577732a198c1cea18f0c7fa097e203a09204afa08fa2eb9ed7c9d69eb4bd4e9e5d4a479e26c2869d3ace8e9c2360db9b9d1d5a9add00909a3a991f9a2645809a09efa999f6b1b599ac9e57980b843197ea1b9d97bbc60f9691d7889670be809662dc61
  | 7, 6 => 0xcc03978acba66481cb1180a7ca018d11c9f7ef36c9e55015c9a79b7fc9a4c1e7c8bc1351c8727329c7487141c72c4052c6278140c5a945c4c52d7750c498b4f3c470e624c4454f46c4454cdbc43353a3c3f8c224c35efe00c2e0e9d6c1dbd4e9c1c29250c19369e0c14e80b3c12f2195bfcb28acbf396cd2bf1e7a2ebe82f696be56f6adbe45c73ebde62b99bd6f92d9bc9bb3cbbc791d33bbff4f8abbe62fe1bb9bde58bb7154c2bad819c4ba12d2b8b8e5c5a5b8be47cbb8a857b9b8803b1eb82792ccb7e890d8b7de0986b7d64162b7ce58d8b71ac66cb6b6b8e6b549f4efb486ad7cb3bb50bcb3997487b36216c8b313b80cb277a1dab1f9aa30b1e803c9
  | 7, 7 => 0xe657cfbae60c9330e593c427e567c43ee369d59be2ff1316e2f3d800e237fda9e1ee937ae18fdf17e136a523e049d22adedcc2c7deb2413ade82192dddd3771bdd61da18dd4895a6dcf592e0dc5212eddb34632ddaef8eb2da6193eada612820d9b80babd9a1dbc8d977f1cad94fd760d924799bd7e7d6d0d717d1f4d6f496aad662d265d6553734d5a42fe4d59e4319d4fed97cd481bb55d43b11edd3f81c5dd3259ac6d2ab8fe4d1e8f524d1b83b88d1a44cfad15246cfd137edd4d13506d9d12a0bb5d1241eead1202538d11839b4d0b671f7d028772fcfeb68e2cf4a147bce1c7235cd28a3efcd1a0691ccdeb539ccd822a0ccbdc9a5ccbae2aacc576bd1
  | 7, 8 => 0xffbd837fffa3ce09ff0c7c2ffecbb51cfe525650fdd244f0fdbc150dfcb65cd8fba95028fa925800fa1244b6f99db6f8f95820c1f941f0def91912c1f9142fe4f8c72963f8554b32f832c3e6f821172af81255a2f7c73f88f7aafa6df766629ef73a998af73944c0f68b80a2f6630dacf6470184f60c7005f5f9d2caf59f4918f4fa8aadf4f5115ff49eee92f43f5995f432769ff4168e98f3ef82caf3db2703f3983173f2e8d555f21f3e92f20664a7f1d3e984efa21211ee12287bed69d689ecc0d984eaff1a92eac77145eac16df2ea063cdae9f1b767e998044ce9937253e8f0e5ade8a0c683e7793745e690c685
  | 8, 0 => 0xe388f41bdaef8eb2da6193ead717d1f4d2ab8fe4ce6c705ecd1a0691c8bc1351c8901368b313b80cacf257f6a097e20390717f2f8dcd670d8048d7967dacd9be7d4e94aa60d528e860128e285f6186d85ae762a9569c0c2d4b992bdd41e4e9c0418bafcc3f074be33a0d165439f6e6713553e42534901c96344d27062a4cf9df249a578423b408a92020335511d9147d0d8d18330d6fd83d05e26ce301e4172800801e3f
  | 9, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f0f000f0f0f000f0f0a000f0f0a00f0f0c0c000000000e0e0c0c00000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0f0f00000f0f0000c0c0c0c000000000c0c0c0c00000000f0f0f000f0f0f000a0a0a0000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a00000000f0f0c0c0f0f00000f0f0c0c0f0f0000f000f000f000f000f000f000f000f00f0f0f0f0f0f0f0f0c0c000000000000a0a0a0a000000000a0a0a0a00000000f0f0f0f000000000f0f0f0f00000000f0f0f0f0f0f0f0f0f0f000000000000f0f0f000f0f0f000a0a0a000a0a0a00
  | 0, 2 => 0xf000f000f000f000a000a000a000a00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0c0c0f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0c0c0c0c00000000f0f0c0c0f0f00000c0c0c0c00000000f0f00000f0f00000f0f00000f0f0000f0f0f0f000000000a0a0a0a00000000f0f0f000f0f0f000f0f0f000f0f0f00
  | 0, 3 => 0xa0a0a0a080808080a0a0a0a0808080800f000f000f000f000f000f000f000ff0f00000f0f00000f0f000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0000000000000f0f000000000000f0f0c0c0f0f0c0c0e0e0c0c0e0e0c0cf0f08080f0f08080f0f08080f0f0808e0e0e0e000000000e0e0e0e00000000
  | 0, 4 => 0xf0f00000f0f00000f0f00000f0f0000f0000000f0000000f0000000f00c0c0c0c0c0c00000c0c0c0c00000000000000f0000000f0000000f0000000ff0f0f000f0f0f000f0f0f000f000f00a0a0a000a0a0a000a0a0a000a0a0a00f0f0f000f0f0f000000000000000000c0c08080c0c08080c0c08080c0c0808
  | 0, 5 => 0xf0f0f0f000000000f0f0a0a00000000f0f00000f0f00000a0a00000a0a00000000000000000000f0f0f0f0f0f0f0fa0a05050a0a05050a0a05050a0a0505e0e0c0c000000000e0e0c0c000000000000000000000000a0a0a0a00000000f000f000f000f000c000c000c000c00505050505050505050505050f0f0f0f
  | 0, 6 => 0xf0f0a0a0f0f00000a0a0a0a00000000f0f0f0f00000000000000000f0f0f0ff0f0f000f0f0f000f000f000f000f00a0a08080a0a08080a0a08080a0a0808f0f0a0a000000000a0a0a0a00000000e0e0e0e000000000e0e0a0a00000000c0c0c0c0c0c0c0c0c0c08080c0c0808f0f00000f0f00000f0f00000c0c0000
  | 0, 7 => 0xf0f0f0f000000000e0e0e0e00000000c0c0c0c0c0c0c0c0808080808080808a0a0a0a0a0a0a0a0505050505050505c0c0c0c0c0c0c0c0c0c0c000c0c0c00a0a0a0a0a0a0a0a0a0a0a0a00000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ec0c0c0c080808080c0c0c0c0808080830303030f0f0f0f030303030f0f0f0f
  | 0, 8 => 0xe0e0a0a000000000e0e0a0a00000000f000f000f000f000a000a0000000000c0c0c0c0c0c00000c0c0c0c0c0c00005050505050505050505050505050505f0f0f0f0f0f0f0f0a0a0a0a08080808f0f0f000f0f0f000c0c0c000c0c0c00c0c0c0c0c0c0c0c0000000000000000f0f0f0f0f0f0f0f0a0a0a000a0a0a00
  | 0, 9 => 0xf0f000000000f0f0f0f000000000f0ff0f00000c0c00000f0f00000c0c0000c0c0c0c0000000000000000000000000000f0f00000f0f00000f0f0f0f0f0ff0f00000f0f00000f0f00000a0a0000c0c00000c0c00000c0c00000c0c0000f0f0c0c0f0f0c0c0a0a08080a0a0808f000f000f000f000f000f0000000000
  | 0, 10 => 0xf0000000f0505050f0505050fa0a0a0a0a0a0a0a0a0a0a0a08080808f0c0f0c0f000f000f000f000f000f00808080808080808080808080808080810101010f0f0f0f010101010f0f0f0ff0f0f0f0c0c0c0c0a0a0a0a08080808f000f000f000f000c000c0000000000000000000000000050505050f0f0f0f
  | 0, 11 => 0xf0f0f0f000000000f0f0f000000000050505050f0f0f0f050505050f0f0f0ff0f00000f0f000000000f0f00000f0fc0c0c000c0c0c000c0c0c000c0c0c00f0f0f0c0f0f0f0c0000000000000000c0c0c0c0c0c0c0c0c0c0c0c08080808505050507070707050505050707070700000000f0f0f0f050505050f0f0f0f
  | 0, 12 => 0xf0f0f00000000000f0f0f0000000000f0f0f0f0f0f0f000000000000000000f0f0f000f000f000f0f0f000f000f00f0f0f0f000000000000000000000000f0f0f0f000000000e0e0a0a00000000f0f00000f0f00000000000000000000c0c03030c0c03030c0c03030c0c0303a0a0a0a0a0a00000a0a0a0a00000000
  | 0, 13 => 0xe0e0e0e0c0c0c0c0a0a0a0a00000000f0c0f000f000f000f0c0f000f000f00a0a0a00000000000a0a0a000000000090909090909090909090909090909093030303030303030303030303030303c0c0000000000000c0c000000000000a0a0a0a050505050a0a0a0a05050505e0e0a0a0c0c00000e0e0a0a0c0c0000
  | 0, 14 => 0xf0f0c0c000000000c0c0c0c000000003030303070707070303030307070707a0a0a0a080800000a0a0a0a08080000f0f0c0c000000000f0f0c0c00000000f0f00000f0f00000c0c00000c0c0000f0c0f000f0c0f000f0c0f000f0c0f00f0f0f0f0f0f00000a0a0a0a0a0a0000c0c0c0c0c0c0c0c0c0c0c0c00000000
  | 0, 15 => 0xc0c0c0c030303030c0c0c0c03030303a0a0808000000000a0a08080000000030303030c0c0c0c030303030c0c0c0cf0f00000f0f00000e0e00000e0e0000c0c0c0c0c0c0c0c030303030303030300000000f0f0f0f000000000f0f0f0ff0f0f000f0f0f000f0f0f000000000010103030f0f0f0f010103030f0f0f0f
  | 1, 0 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0ff0f0f0f0f0f00000f0f0f0f0f0f000000f000f000f000f000a000a000a000af0f0f0f0c0c0c0c0f0f0f0f0c0c0c0ce0e0e0e000000000a0a0a0a00000000a0a0808080808080a0a080808080808a0a0a0a080808080a0a0a0a00000000f0f0f000f000f000a0a0a000a000a00
  | 1, 1 => 0xc0c0c0c0c000c000c0c0c0c0c000c003030303000000000303030300000000f0f0f0f0f0f0f0f0505050505050505f0f0f0f0f0f0f0f0f0f0f0f00000000a0a0a0a0a0a0a0a0a0a0a0a0f0f0f0fc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0000000000000000505050505050505f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e
  | 1, 2 => 0x8080808000000000808080800000000505050f0505050f0505050f0505050fc0c0c0c0c0c0c0c0c0c0c0c0f0f0f0ff0f0f0f0f0f00000f0f0f0f00000000003000f0003000f0003000f0003000f0000000050505050505050505050505f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0ce0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a
  | 1, 3 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cf0f0f0c000000000f0f0f0c00000000e0e0e0e0a0a0a0a0a0a0a0a0a0a0a0a0000000000000000505050500000000000000000000f0f0000000000000f0ff0f0f0f0f0f0f0f03030303030303033030303030303030000000000000000f0f0f0f000003030f0f0f0f00000303
  | 1, 4 => 0xf0f0f0f0a0a0a0a0a0a0a0a0a0a0a0ae0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a5050500050505000505050005050500c0c0c0c0c0c0c0c0c0c0c0c0c0c0000f000f000f000f000f000a000f000a00a0a0a0a0a0a0a0a0a0a0a000a0a0a00f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0000000030303030000000003030303
  | 1, 5 => 0xf0f0f0f000000000c0c0c0c00000000f0f0f0f0f0f0f000f0f0f0f0000000000000000c0c0c0c000000000c0c0c0c3030303030003000303030303000300c0c0c0c080808080c0c0c0c00000000a0a0a0a0a0a0a0a0000000000000000f0f0f0f0f000f000a0a0a0a0a000a00a0a0a0a0f0f0a0a0a0a0a0a0f0f0a0a
  | 1, 6 => 0xe0e0a0a0a0a0a0a0e0e0a0a0a0a0a0af0f0f0f0c0c00000f0f0f0f0c0c0000f000f000f000f000f050f050f050f05f0f00000f0f0f0f0f0f00000f0f0f0f00000000f0f0000000000000f0f0000c0c0c0c0c0f0c0f0c0c0c0c0c0f0c0ff0f0f0f0a0a0a0a0f0f0f0f00000000a0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e
  | 1, 7 => 0xe0e0e0e0e0e0e0e0a0a0a0a0a0a0a0aa0a00000a0a00000a0a00000a0a0000c0c0c0c0c0c08080c0c0c0c0c0c0808f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0c0c0c0c0f0f0f0f00000000f0f0a0a0f0f0a0a0f0f00000f0f00005050505000000000505050500000000f0f0f0f0f0f0f0f0f0f0f000f0f0f00
  | 1, 8 => 0xa0a0a0a0a0a0a0a0000000000000000f0f00000f0f0000f0f0f0f030303030f0f0f0f03030303a0a0a0a0a0a0a000a0a0a0a0a0a0a00f0a0f000f0a0f000f0a0f000f0a0f00f0f0c0c0c0c0c0c0f0f0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0aa0a0a0a0a000a000a0a0a0a0a000a00
  | 1, 9 => 0xf0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c00000000000000000000f0f00000f0fc0c0c0c0f0f0c0c0c0c0c0c0f0f0c0ca0a0f0f0a0a0f0f0a0a0a0a0a0a0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0c0f0c000000000f0c0f0c00000000f0f03030f0f030303030303030303030000000000000000f0f0f0f00000000
  | 1, 10 => 0xe0e0e0e0c0c0c0c0e0e0e0e0c0c0c0cf0f0a0a000000000f0f0a0a00000000f0f0e0e000000000f0f0e0e00000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0000f0f0f0f010101010f0f0f0f01010101505040405050404050504040505040450505050505000005050505050500000000505000005050000050500000505
  | 1, 11 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c000c0000000000e0e0e0e000000000e0e0e0e1010303010103030101030301010303e0e0c0c0a0a00000e0e0c0c0a0a0000f000f000f000f000f000f000a000a00a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ff0f03030f0f03030f0f03030f0f03033030000030300000303000003030000
  | 1, 12 => 0xa0a0a0a0a0a00000a0a0a0a0a0a0000000000f000f000f0000000f000f000fc0c0c0c0f0f0f0f0c0c0c0c0c0c0c0cf000f000f000f000f000f000f0f0f0ff0f0f0f0f0f0f0f0a0a08080a0a08080000000050505050000000005050505f000f000f0f0f000f000f000f0f0f00e0e0c0c0e0e0c0c0e0e0c0c0e0e0c0c
  | 1, 13 => 0xf000f000f000f000c000c000c000cf0f0c0c0f0f0c0c0c0c0c0c0c0c0c0cf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b2020202020202020202020202020202f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0af0e0f0e000000000f0e0f0e000000005050505040404040505050504040404
  | 1, 14 => 0xc0c0c0c0d0d0d0d0c0c0c0c0d0d0d0df0f0f000f0f0f000f0a0f000f0a0f00a0a0b0b0a0a0b0b0a0a0b0b0a0a0b0bb0b0b0b0b0b0b0b0a0a0a0a0a0a0a0a505050505000500050505050500050000f000f000f000f000f000f00000000f0f0f0f0f0f00000f0f00000f0f0000c0c0c0c0c0c0c000c0c0c0c0c0c0c00
  | 1, 15 => 0xf0f0f0f0000f0f00000f0f00000f0f000000003030303030f030f03030303030f030ff0f0f0f0f0f0f0f000000000f0f0f0ff0f00000f0f00000f0f00000f0f0f0f0000000000000000303030303030303a0a0a0a0a0f0a0f0a0a0a0a0a0f0a0fe0e0e0e0e0e0e0e0e0e0a0a0e0e0a0a
  | 2, 0 => 0xa0a0a0a0a0a0f0f0a0a0a0a0a0a0f0f10105050101050501010505010105050000f0f0000000000000f0f000000003030303030300000303030303030000f0f0f0f080808080f0f0f0f08080808c0c0c0c0e0e0e0e0c0c0c0c0e0e0e0ea0a0a0a0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a
  | 2, 1 => 0xf0f0f0f0f0f0f0f0f000f000f000f00c0c0c0c080800000c0c0c0c08080000a0a0a000a000a000a0a0a000a000a00f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0af0f00000f0f0f0f000000000f0f0f0fa0a0a0a0b0b0b0b0a0a0a0a0b0b0b0b00003030000030300000303000003031010101010101010505050505050505
  | 2, 2 => 0xf0f0c0c0f0f0c0c0f0f00000f0f0000f000f000f000f000f0f0f000f0f0f00f0f0f0f0f0f0f000f0f0f0f0f0f0f00303030303030303030303030f0f0f0ff0f0f0f0f0f0f0f0e0e0a0a0e0e0a0af050f000f050f000f050f000f050f0000003030f0f0f0f000003030f0f0f0ff0f0a0a0f0f00000f0f0a0a0f0f0000
  | 2, 3 => 0xf000f000f000f000f030f030f030f03c0c0c0c0c0c0f0f0c0c0c0c0c0c0f0fa0a0a080a0a0a080a0a0a080a0a0a0800000000a0a0a0a000000000a0a0a0a5050505050505050505050500000000a0a0a0a020202020a0a0a0a0202020200005050000050505050505050505050000303000003030303030303030303
  | 2, 4 => 0x3030303020202020303030302020202000000000000f0f000000000f0f0f0ff0f0f0f000000000505050500000000f0f0f0a0f0f0f0a0a0a0a0a0a0a0a0af0f0f0f0f0f0f0f050505050000000000000000f0f0f0f0000000000000000303030303030f0f0303030303030f0ff0f0f0f0f000f000f0f0f0f0f000f00
  | 2, 5 => 0x1010101010101010101010101010101f000f000f000f000e000e000e000e00c0c0c0c0c080c080c0c0c0c0c080c08f0c0f0c0f000f000f0c0f0c0f000f00f0f0f0f000000000f0f0c0c00000000b0b03030b0b03030b0b03030b0b0303f0f0f0f030303030f0f0f0f000000003030303030303030303030300000000
  | 2, 6 => 0xf0f0c0c000000000f0f0c0cf030f000f030f000f030f000f030f00a020a020a020a020a020a020a020a02f0f0f0c0f0f0f0c0c0c0c0c0c0c0c0c000000f0000000f000f000f000f000fa0a08080a0a00000a0a08080a0a0000f0f0f0f0f0f0f0f0a0a0a0a0a000a00f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c
  | 2, 7 => 0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af0f0f0f000000000f000f0000000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0af0f0f0f0f0f0a0a0f0f0f0f0f0f0a0ae0e0e0e0e0e0e0e0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0c0c00000c0c0000f0c0f0c0f0c0f0c0f000f000f000f004040404040404040404040404040404
  | 2, 8 => 0xf0f0f0f0f000f000f000f000f000f00000000000000000000f000f000f000f50500000505000005050000050500000000000000000000c0c0c0c0c0c0c0cf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0cf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0000c0c00000c0c00000c0c00000c0cf0f0f0f0a0a00000f0f0f0f0a0a0000
  | 2, 9 => 0xf0f00000f0f0000000000000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0ef0f0f0f0f0f0f0f0a0a00000a0a0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0f0f0f0f0f0f0f0f0f0f0f0f0f0000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0cc0c0c0c0c0c0c0c0c000c000c000c00f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a
  | 2, 10 => 0x300030003000300030003000300030000a0a00000a0a00000a0a00000a0a0000000000f000f00000000000f000ff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f0f0f0f0f0f0f0f0f0f0f0f000f00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0ef030f030f030f030f030f030f030f03f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c
  | 2, 11 => 0xf0f0f0f0f0f0f0f0808080808080808f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c5050505050505050000000000000000f000f000f0f0f0f0f000f000f0f0f0fc0c0c0c0c0c0c0c0c0c00000c0c0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x48041060703000c0a0401980802003
  | 4, 0, 0 => 0x50240c0840d8041003405014340340806430034090102e03408024021640a834280b40801c0c0f401034260b40900400034080240c11408008020f407034180b4050080c004
  | 5, 0, 0 => 0x901c1a0607a8481a011500d424011482c06a1206804500350082c4e2601a8481a250580d436010e09006a230e8043803509004221e01a874021c0f00d414020308842a12068604003509034020b01a84024010880d424010f87806a100e80438035
  | 5, 0, 1 => 0x90341e3801a8481a011b80d43a0d0304406a12068183836509034021101a8486a010580d4240d0c0d006a12068046603509034640601a8281a311700d4600d0087006a2f068185c035168481a2b0e28400e060580d4140d030b006a12068ac2c035
  | 5, 0, 2 => 0x8004162701a840240b1c00d45a12068041ea0a0910838415050480c4010a8481a3f1f00d420070087006a100d81822035050481a061ea834023b1380d414121e07042a0a080080c0f509034763801a834020f1380d414100c8e806a10090e416035
  | 5, 0, 3 => 0x258340c1101a8281a4a2480d414060409c06a01058784e035050381a0c0e28b420120082d4243f0305c06a1224004760350902c701e01a8481a470080d424010791806a1d06914380350e834024401a848120d008594240d0090c06a2d09034023b5
  | 5, 0, 4 => 0x9034025601a8481a0b1c00d424550082c06a1206950a603509034025201a84802510580d4240d0094006a0a0901800035278340c1c01a8b414120302145a120082c3ca1027004380350c8481a1801a8481a140593541a010e13006a100d80488035
  | 5, 0, 5 => 0x9034303e01a834025e1380d4240d0098006a0a090682e0352f8480c1c10a8b4240d0082d4240d2f0e006a0a06818385d5050140c2e01a828245c0e16d4240d0083016a12069682203509034025901a8481a012c00d414120315c06a0d0082c4e035
  | 5, 0, 6 => 0x9034d00101a99c24060e19941a010f89c06a2d090343054532848020b01a8481a253000d45a1206804bca2d09034022a509034020f3228481a630300d4240d0f8e006a12068e42203509120020b01a83430541380d4040d0082cc4a0a0698438035
  | 5, 0, 7 => 0x806c383801a84012010e00d43a0d0085806a10090041e03509034081601a84802110b80d41a010889c06a1d0680476035168481a010fa84036011100d4240d088e006a1d0687070035050081a130e28381a6a0580d4240d031a406a120c0182e035
  | 5, 0, 8 => 0x91b8020b01a848020b1200d41410048182ca100d8042c03505048020801a848020f0f00d42012009b406a1d2400438035050481a6c01a82824083580d43a4803070c8a10090047603509004162601a8481a2b0e00d45a120680422a2d0e834021c5
  | 5, 0, 9 => 0x9034260b01a8481a011d80d43a0d0082c06a0d1c82c4e03509034020f01a8282a0d0a0714240d3b82c06a120682cec03509034027501a9d01a730e00d424720082c06a1b06818e203509034e01101a8481a013780d424011d87806a2d0806c021c5
  | 5, 0, 10 => 0xa834020b01a8281a7c1f00d4141206870f6a2d090341638509018107a01a9e424010e00d420020082c06a100d8041603508048020b01a848120d0304541a0b1c09c06a79090183864509034026d01a8b4240d1c82d40412068041ea1206870f0035
  | 5, 0, 11 => 0x481a014180d420120087c06a0a3e0182e03509034028201a8481a014080d414120320006a12069fc3803508048305401a82804060400d4141b0302006a1206804fc03516834020b13a82824060400d420120097806a1206870fa035
  | 6, 0, 0 => 0x481a062f1e806c00050481a014480d8000a09035103e01b000240d0082cd603600028ca120311006c000504802160b80d8000a068042c2701b0005a0a06870d6276000b414120687070c000903402873d00d800860d8348a1c01b0010c1b030703c0360002824060b21406c000901838243d00d8008408048021c01b000205f0901838036
  | 6, 0, 1 => 0x28240d05a3806c00050480c110f00d8000009034020b01a8001412068191a896000481a3a0082c06c00460481a700e1918002d050481a1635b000141d030703c036000481a060083c06c00050481a873580d8002d05034021c13b0001412068191603600028240d4521c06c000501424060b00d8002d05040240611300014150680438036
  | 6, 0, 2 => 0x28240d4785806c00050480c1c4980d8240706818021c01b8001412068192403600244e80d2507006c00090340c011d80d8008409004381e01b000141206a40a803600028201203070b6c0016828240d008598000a09034028701b00014020307048036000280c0b1389806c000506c0c1c1200d8000a09018382401b000140d478704e036
  | 6, 0, 3 => 0x481a1c1c23806c000504024064480d8002d050481a8f0e30012812068188803600028240d4825c06c0009035141c3d00d8000a080480c9601b0001410030584e0360002824880305c06c00080480c873d00d8000a090352a1c01b000240d0c0188803600048e4060e1e806c000504024443580d80012068183e7a01b001281206818c0036
  | 6, 0, 4 => 0x27820120307006c0009034021c3d00d8000009034305401a800240d1d060a80360004024060082c06c00050481a014e80d8002d050400c1c13b000141206819380360002820122287006c00000481a012f00d400100d834021c01b000360d03071360360002820120091006c00050481a1c4d2658001206870d67a01b00130120681838036
  | 6, 0, 5 => 0x28240d030cc06c00050481a1c3580d8000a030583c2701b000240643878f40360002824061705c06c00050481a8a0e00d8000a069c0382701b0001412221ac3c036000481a010e28006c00090340c113d00d8000a09034720b01b0005a0a080480c166000741a060e1e806c0005040249f0e1058000a080480c8701b0001412069c076036
  | 6, 0, 6 => 0x480c010587806c00050340c8d1380d8000a09034021c01b0005a0a030703c27600028240d3805806c00000481a010f80d4000a09114381e01b001180d030704e6460002824a30305806c000504802440f00d8000a080480ca201b00118120687070036000481a06509e806c00460481a061d9918000a09019121e01b000e80d030704e036
  | 6, 0, 7 => 0x2824064387806c00050340ca71380d8002d050481a700e3000141206818220360002824062209006c0046034021c1380d8000a090d40c0b01b000e812068182c036000281a061109c06c0016828240d530198008c09034023b01b0001410090194a036000481a3f0305806c0009034020b0199180074090340c3401b000141206a9038036
  | 6, 0, 8 => 0x210240d0087006c002f8481a060e00d8000a0682cd62701b000240d032a0f403600029220d250d006c00050481a065080d8001001018387a01b000201b03070f40360002824060b02006c0005070d6271300d8001009018387a01b00014120682c70036000b4e8120681838c00050481a061b80d8002d050480c160f300014124f8703c416
  | 6, 0, 9 => 0xb414120681844c000504890700e00d8000a008704e2601b00014120689438036000003a0d0087006a00050481a1c5600d8000a090340c895530005a0a090340c8d600028240d5587006c00050340c1613aa98008c09034021601b00014120681952036000481a140082c06c0005048521c3580d8000a48834941601b0001c120680416036
  | 6, 0, 10 => 0x2d01a060e2cc06c00488481a180e00d8000a09035641c01b00162120680438036000481a44359e806c00090340cb03d00d80012068195e0b01b0005a8c09034021c60002824011487006c005704024060e00d800120681816ad01b0005a0a48834941c6000481a8a221e806c00000481a010880d4000a068181e2701b000140d0082c4e036
  | 6, 0, 11 => 0x2ec240d0087006c00090241a010e00d8000a082e80c1c01b000e81206818fc03600028240d5c9ac06c00052e024060e0858000a090356e0101b0005a0a09034166b6000481a06449e806c000504004060e00d8008c090351e1c01b0016c12068043803600230244803070c8c00090182c173d00d8000d030584e7a01b00014125a81912036
  | 6, 0, 12 => 0x481a010782c06c00050481abf3580d8000a09018841c01b00014bc06af8d603600028240d5e87006c000501838171380d8008c09120021c01b0005a0d030704e7a60002820070307006c0005048e4062200d800bc09034020b01b000240d22870f403600048360d0e0e006c00178481a060e00d8000a06818762701b000240d00910f4036
  | 6, 0, 13 => 0x2824c30e1ac06c00050340c341380d8001206a7c387a20b000240d0321cf4036000481a1c058e006c00610481a010e00d8000a09034886b01b0010c1b068188803600029820d030b806c00050481a065800d8000a09034621c01b000141206b00d603600028240d00ae406c00050481a8a2200d8002d050481a0607b0005a0a09034020b6
  | 6, 0, 14 => 0xb414120681876c00050400c0b1380d800c809034021c01b0001412068191203600028240d00b0006c0005040241c4700d8000a090358e6b01b000140d030584e036000b414106301838c00168481a060b1e98000a0903402bf01b00014bc068057c03600314240d0302c06c000004036010e00d4000a090351e0b01b00014100901988036
  | 6, 0, 15 => 0x481a060082c06c00050481a016380d8000a06819982701b0005a0a0901838176000b4140d030704ec0006804380b1380d8000a090241a060b30019612068e41603600048360d0085806c000504986010e00d8000a090348a1c01b00024ca068181603600028240d0e32406c000504032060e00d8000a090340c4301b00014120680488036
  | 6, 1, 0 => 0x28240d0334406c000903402160580d8000a068197cd001b00014120691c0c03600028240d0321c06c00080480c443d00d8002d050481a061a3000240d03070a6036000299e122e07006c0016848360d008718000a090d4386b01b0013c1206818380360002824060791806c00050340c1c671898001206b34387a01b000141d0681888036
  | 6, 1, 1 => 0x358240d0087006c0009035141c5680d8000a08048446b01b0001406058784e03600354240d0307006c00658481a060880d8002d09034021c05b000141206819a8036000282012032e406c0005048388e0f00d8000a090d4021c01b0005a0a080480c0b60002890060e09c06c00698481a060e00d8000a090340cd201b00108120680488036
  | 6, 1, 2 => 0x2820120331c06c003a0481a060580d80012068600c5401b0001410010188803600028201b0311006c000504024390e00d8000a08048022201b0001410090188803600029b20d0e36006c0009035ae010e00d8000a09034e00b01b000240d03004bc03600028240d0329406c000504024066000d8000a091200c1601b0001410090197e036
  | 6, 1, 3 => 0x2824065c87806c000903430010580d80074090353e1c01b0001465090182c036000b414120302c3cc00082d00c1c3d00d8008c090340c0b3230017812068600c036000481a060e1e806c0005049b6060b00d8000a09034341601b00014124f8a4384160002824b50307006c001682824480307180012031103c7a01b00014120336848036
  | 6, 1, 4 => 0x481a060e37806c0009034388e3d00d8000a0903438dd01b0005a0a06818882760002820120e0e006c00050481a452200d8000a090340c5201b000141206b70380360002824390e07806c00090340c010f80d8000a090340c5001b0005a0a328480c1c60002824065f87806c00460481a010580d8000a48834940b01b0001410090e8a8036
  | 6, 1, 5 => 0x28240d4f91082c00050381a4a0e00d8001206b80387a01b00014120308848036000480c290e1e806c00050481a2b0e00d8000d0302c4e7a01b00014100101838216000b4140d0331c4ec00000481a390580d4000a09035be1c01b0000c1c13898f4036000481a8a0087006c000504168060e00d8000d0c018382701b00014100e1ac4e036
  | 6, 1, 6 => 0x481a065c9e806c00050340c0b1380d8002d090340c0b3d300014120e0e03c0360002824061100c42c00090340c010880d800120681816e201b0005a12068600c1c60002820120085806c001682820120e1ad8001270818387a01b0001412068711c036000741a060087006c000903430060b00d8000a080482c6b01b0001410008704e036
  | 6, 1, 7 => 0x481ae50e1e806c00050480c161300d8000209034020b01b000241b0680416036000481a065f9e806c000903402160880d800bc068197c7a01b000141206818b003600000240d058e006a00050481a5a0e00d8000a093900c1c01b000141206a98d6036000b414100900438c00050481a067180d8001206804163801b000141c358784e036
  | 6, 1, 8 => 0xb41412030704cc00050481a067400d80012068198e7a01b000000d0082c4e03500028240d1d08006c000930c0c1c3d00d8000a090354c0101b000e81206870d6036000481a390e1e806c00090340c443d00d8000a06819ce2701b00014120b1ac3c0360002820124787006c00050480c1c7300d8000a008703c2701b000240d03300f4036
  | 6, 1, 9 => 0x28240d0a0709ac000903474543d00d8000a09034446b01b00024e90681838036001d0240d1d07006c000806c0c010e00d8007409034021c01b000141d069c03803600028240d469ac06c00050481a062480d8000a090042c1e01b00014060e09c4803600028240d032e406c0016828241c358798002d050481a0605b001181206870d6646
  | 6, 1, 10 => 0x28240d031c406c0005049da5c0e00d8000a09034721c01b00014120680444036000486a060e1e806c00460741a060e1918002d050481a0673b0001412030584803600028040d0302cc4c00050481a014680d8000a09035d8eb01b0005a0a09004381e600028240d539ac06c00460481a010e1918000a750480c2201b000140d031784e036
  | 6, 1, 11 => 0x28240d0303cc8c00430481a010580d8000a09004a21c01b0001410093c03803600244240d0082c06c0006870d6273d00d8008c0e834021c01b000141203071de036000b414120307048c000903438383d00d8000a090342c6b5530001412068054e03600035141c139e806c00000b4240d0082d4000a09035dc0b01b000141009019b4036
  | 6, 1, 12 => 0x28240d0083c06c00090342c6b3d00d8000a09034888e01b000141206819e6036000281a060f89c06c000680438273d00d8000a08048e01c01b000240d45058f40360002824060e3c806c000519424060580d8000a083c40c1c01b0001412068042caa6000b4141206818bcc00080480c223d00d8002d050481a0615300014120683cd6036
  | 6, 1, 13 => 0x28241c0b9ac06c00050481af43580d8000a06870d62701b000240d00858f4036000b4240d0e1acf4c0009034024a0580d8008c080480c1c3230001412068707003600040ce120087006c0005035141c1380d8000a09034766b01b0005a1206a28387a600028240d3401806c00081d024060e00d8000a09154021c01b00014062209c4c036
  | 6, 1, 14 => 0x481a900082c06c00168481a010e1e98000a09035141601b0011810090043803600028240d7b87006c00050480c1c4280d8000a080080c2201b0001412068047603600028201b0308806c000504024061100d8000a09034281c20b0001412390182c0360002824f60305806c00050481a067a80d8000e0d834021c01b0001410090191a036
  | 6, 1, 15 => 0x282012059ac06c00090351e1c3d00d8000a091c0381e01b001081206870700360032c1a060589c06c00168282472030718000a090342c6b01b0010c1b068182c03600028240d7c01806c00050741a061d80d8002d050481a060fb0001412530183c0360002820120329c06c0005048021c0b80d8000a09034686b01b000140d008704e036
  | 6, 2, 0 => 0x400c1c139e806c00050481a0106071800120e834021c01b0012812068181603600028240d0085806c0016828240d0e1ad8001206804160326b0005a860d8340c1c60002820120305954c003a0480c1c0f00d8000a090340cf901b00014120680468036000481a180302c06c0016828240d450718000a09018221701b000140d030444e036
  | 6, 2, 1 => 0x29224a0e07806c000504012060e00d8002d050481a010e3000240d008701e03600028240d1c91006c00050340c1c7f00d8000a0903438fd01b000141d068182c0360002820120303c06c000504024010580d800120680438fc01b00014fb0681838036002101a010e09c06c00050481a1c7d1058000a080480c0801b0011812030703c646
  | 6, 2, 2 => 0x481b020e1e806c000504024061d80d800120681a027a01b0001410030719c036000b414120681822c00420481a010b00d8000a09120386b01b000141206c00d60360002824065387806c00168283a0d030718001206818720b01b000201203058f40360023024010e07806c00050081a1c359898002d658481a0605b000240d03071fe646
  | 6, 2, 3 => 0x2824060787806c0005048020b0f00d8000a080480c6d01b000141d24018380360002824350311006c00030703c273d00d8000a09034390401b0005a8409034021c60002824480087006c00050481a018000d8001206804383b01b0005a1009018387a600028040d00870c4c0005048166b0f00d800120680438ff01b00206120680438036
  | 6, 2, 4 => 0xbc240d0305806c0005034886b1380d800c509034388e01b0001412069107003600028240d0342006c00050481a068380d80012069c0387a01b0001410010182c03600000240d1587006a000504036060b00d8000a080480c1601b00014120681a0c0360002820060e41406c000504024061a00d8001206a980c7a01b000146509070d6036
  | 6, 2, 5 => 0x281a064489c06c00168282002030718002d0504036060e3008240d0300416037000b414100901838c0008048021c0580d8000a030582e2701b00014120681a140360002824060589006c00090340c0b1c00d8000d0321c4e7a01b000140d2507212036000481a010580c82c00050481a066d00d8000a32848021c01b00024060b078f4036
  | 6, 2, 6 => 0x480e0d0302c06c0006818020b1380d8001206818447a01b000140e069a83803600430240d0304406c00050481a063780d8000a06914382701b000141206bc038036000481a06469e806c0009034021c4700d8002d09018381e3d30001412068c42c036000281a012209c06c00090340c1c8580d8000a090182e8901b00014100901838666
  | 6, 2, 7 => 0xb4140d030584ec003a0481a060e00d8000a06a7c382720b000140d0321c4e036000481a180e1ac06c00050481a450b00d8000a090361c1c01b0005a12068190e7a6000481a3f0307006c0009035140b3d00d8002d050481a4435b00014650901a1a036000481a06539e806c000906c021c0f00d8000a09034e01c01b001220d25070f4036
  | 6, 2, 8 => 0x2825120311006c000903430010e00d8002d050481a450e3000240d0307222036000b414120680488c00090340c163d2a98002d640481a010e30005a0a090340c89600250240d0e1ac06c00338481a010e00d8011009034020b01b000201206804160360004a1e0d0082c06c0009034166b3d00d8002d050481ac735b0005a0a090182c176
  | 6, 2, 9 => 0x2820062209c06c00050080c1c0f1898002d050481a0643b000141206a281603600230240d0087006c0005048e4060580d8000a090351e4401b0012812068043803600028240d0e45006c00050481b130300d8002d090340c0105b000240d0303cf4036000481a01059e806c0016828240d00b1d8000a090351ec001b00014120307010036
  | 6, 2, 10 => 0x28240d0302006c0005048021c1300d80012030702e7a01b0001a060e09cf4036000b415160901838c000504024062000d8001206818767a01b0001412770703c03600028240d059ac06c004306c1a060580d8000a0901a001e01b000144b068182c03600230240d0304406c0005048386b1300d8000a08048781c01b0022a670901838036
  | 6, 2, 11 => 0x28240d8d1ac06c000804830060e00d8000e0d8340c1c01b00014120681a32036000481a060b1e806c00168282012031118000a09034391801b000240d030d0f40360002824b50305806c00050741a060580d8000a09035ce6b01b0012812068943803600218360d0339c06c00050422e060e00d8000a090340c0f01b00014120680416036
  | 6, 2, 12 => 0x28240d3811006c0009034021c8e00d8000a09034bc6b01b000240d4801816036000b4240d03070f4c00000481a010780d4008409034020b01b000240d0087166036000281a7c0305806c0005064240d1d00d8000a031103c2701b00014120681a36036000402406059e806c00050481a017380d8002d05040240663b00014120e1ac48036
  | 6, 2, 13 => 0x28240d0c15006c00091200c1c3d00d800120681a007a01b0011812068188864600000240d008ec06a00010340c1c3d1898000a09034392101b0024012068041603600028251f0307006c00050481b1e0e00d8000a09034025e01b000e81206818880360002820120347406c0005048dc010e00d8000a010481a0607b00014120087048036
  | 6, 2, 14 => 0x29220d2511006c00051e424060e00d800120302c3c7a01b0005a0a090198e1e6000281a1c4709c06c0009034026a0580d800120c018381e01b0001410010181603600028201b0302c06c00050481a069180d8002d050480c440f300014100901816036000481aee0e1e806c00090340c1c7e4898001203834021c01b000241b0681822036
  | 6, 2, 15 => 0x28240d0087c06c00050481a069280d8000a030584e2601b00000100900416035000481a010589c06c00050481a164700d8002d09034020b01b000ca1203070f40360002820120339c06c0005048e41c3580d8000a090343e6b01b0001406148704e0360002820120349006c00460481a450e00d8008c09034024401b0012812030703c036
  | 6, 3, 0 => 0x4a4240d0e1ac06c000903456060e00d8001206804160331300024ed0680416036000b414060e09c4cc00050481a1c9400d8000a090348a0b01b0001412069682c036000b41412068711cc00050481ae00b00d8000a09034392701b000240d030724c036000340c44139e806c0005048e4010e00d8000a09018521601b0010c1b06870d6036
  | 6, 3, 1 => 0x28240d089ac06c00090353e010580d8000a068197e2701b000141d06870d603600210240d0087c06c00050481a770e00d800cb09034166b01b0005a0a09035c01c6000b41412030a438c009019c24060e00d800860d834021c01b000140d032e44e03600028240d0e1d806c00168281a060589d8000a09036541c01b000141009018bc036
  | 6, 3, 2 => 0xb4240d0331cf4c00050481a010880d80000050480c0801a800141d0680438036004ac240d0307006c0008048386b3d00d8000a09034781c01b000140d1c8704e0360000024010587806a00050340c441380d800cb09034020b01b0005a1206818887a600040248a0e1e806c00050481a457380d8000a06819802701b000141206a7c16416
  | 6, 3, 3 => 0x481a010e07c06c0016829780d032f98000a068e8a82701b0001412618182c036000481ae01587006c00050481a390b00d8000a080480c1f01b000201200870f403600028240d1d0f806c000504a5c060b00d8000a090365a1c01b0001412068188003600048360d0091006c0016828240d032e58001296034020b01b000140d0331c4e036
  | 6, 3, 4 => 0x2820020e1ac06c000903430060e00d8002d0504986060e300014100d870d60360002820120e1ac06c0016828240d1c8718002d050481a0622300014120681a62036004c0240d0087006c00091381a010e00d8000a08049141c01b00014120684c38036000b414120681980c00090340c878e00d8001206b5c020b01b0001412069525e036
  | 6, 3, 5 => 0x32c20120302c06c00090340c870580d8000a010340c44313000141206cd4d60360002820129a07006c000504004010e00d8000a0806c021c01b000141009004380360002824060e4cc06c000503438381380d8000a09034033201b000241c35878f4036000481a06059e806c00050481a064180d80012030704c7a01b000248a0e078f4036
  | 6, 3, 6 => 0x481a060e4dc06c000504874060b80d8001206804381101b00014120b05cd6036000281a163589c06c00628481a0b3580d8000a094d8386b01b00014120685870036000481a87359e806c00090340ce73d00d8000a080480c1101b000141206bb88803600048021c0f1e806c000903514873d00d8000a08018442701b0005a0a0903474546
  | 6, 3, 7 => 0xa09035126b01b0001412450703c036
  | 7, 0, 0 => 0xb414bc090340c1c7000001412008703c0360032c141206804380370045414120681838037002101412030703c037002301412069c038037000b414120681838547000299e12068183803700040240d03070f40370004a1e0d03070f403700028240d4f80438037000297812068182c0370000014120e1ac3c0360032c141206870d6037000001412068181603600028240d0312888037
  | 7, 0, 1 => 0x2a2012068183803700028240d03071120370002825390681838037000282002068183803700028201b06818380370002824060b0702e037000281a060b0704e03700028240d031127003700048360d0300438037000481a0643870f4037000001412030704803600028240d0e110d60370000000120680416035000b41410090183803700028252c068043803700000141206819ce036
  | 7, 0, 2 => 0x28240d0321c3803700000240d0e1acf40360002824060e0784e03700028240d0307140037000b41412030703c037004301412068182c03700000240d45070f4036004f0141206818380370002820124f8183803700028240d03070f4037000481a06008701603700028240d9d8183803700028240d0087088037000282012768183803700000141206818bc03600028240d034e838037
  | 7, 0, 3 => 0x141206a2838036002301412068187603700028240d0302c0664700028240d9f0183803700000141239018380360002824060e07806627000001412068183e03600028253d068183803700000240d00870f403600028240d770183803700210240d03070f4037000281a060e09c06aa700314141206870d603700029e2120681838037000b41412068182c1c70032c14100901838037
  | 7, 0, 4 => 0x2301412068182c037000001412068043803600028240d1d0043803700210141206818380370002a7e1206818380370032c1412030703c03700028240d030713403700000141206870d6036000282012030708803700028249f030703c03700480240d03070f4037000010c1b068183803600028240d1d070d603700230140d030704e03700028240d031100641700028240d00870d6037
  | 7, 0, 5 => 0x282409068183803700244e8120681838037002d814120681838037000010812068043803600028240d0307282037005001412068183803700000201203070f40360002820120681888037000481a060e09cf403700028250f0681888037002c414120681838037000b4240d03070f4037000b5180a090340c1c7000001412068182203600000141d06818380360000196120681816036
  | 7, 0, 6 => 0x14100d81838036000001410090183803600028040d030704e0370002984120681838037000481a9f03070f40370002820121d01838037000282012030043803700028240d0303c1603700028240d030719c03700230141224018380370002978120681816037000481a060e1e80662700049da0d03070f403700028201203070d603700028240d03110f4037002ec14120681838037
  | 7, 0, 7 => 0x140d030584e036000b414120d8340c1c700000240d0321cf403600000141206910d603600028240d0e1ac066470002824060e1ac3c03700028240da181838037000281a060e02c4e037000280412068182c03700028241b068182c03700028240d030720a03700029901206818380370000024060e078f40360032c240d03070f403700028254206818380370000014100101838036
  | 7, 0, 8 => 0x481a060e1e95a03700028240d035103803700000141206914380360032c141206818380370000014120680488036000481a060e110f403700028243a030703c03700028240d00870066470021014120681888037000282406008703c037000001412068191203600028240d030581603700028240d0e2f8d6037000001412030582e03600028240d4f81838037000b41402090340c1c7
  | 7, 0, 9 => 0x28240d032fc38037000281c12068043803700000141206a7c38416000001412068190e03600218140d030704e037004801412068188803700029ac12068183803700029220d030704e03700028240d031128a037004801412068198003700028240d030717203700028252c0681838037000b4141206818380b700028240d008717c03700000240d0300416036000005a0a0681838276
  | 7, 0, 10 => 0xb50c0a090340c1c7000b414120681888037000481a060e1acf4037000b41491090340c1c700029781206870d6037000481a8a03070f403700028240d032bc3803700028240d0e150d603700028240d030715a037002181412068182c037000292212068182c03700028249f030a438037000292212068186803700028240d6b81838037000005a0a090340c16600028240d0a00438037
  | 7, 0, 11 => 0x282547068183803700028240d03110066270002824ed068188803700000240d03070f4036000481a3a03070f403700029b21206870d603700028240d031282c037000481a0600870f40370002978120680438037002301412068181603700029821206818380370000014100901888036000282012030700664700028240d00870a803700028240d031104e03700028240d030728c037
  | 7, 0, 12 => 0x28240d0b070d603700028240d0300438037000001412031103c03600028240d03071a00370032c1412068e4380370032c141206818880370002824060e078066470002824ca0681838037000282012030704403700028240d4f8188803700028240d03070d60370031414120681838037000b4141206818941c700028240d450183803700028240d008712e0370002a2e120681838037
  | 7, 0, 13 => 0x28240d030587c037000280412068181603700028241b068181603700480141206a3c3803700028240d030582203700210240d030043803700028201206818440370002820bc090183803700028240d0e1ad1c03700028240d008583803700028240d0352438037005201412068183803700028201203070a803700028240d0311172037000282435068183803700028240d1d01838037
  | 7, 0, 14 => 0x230141206870d603700230141206818386470002a980d030704e0370021918120681838037000297812030703c03700028240d0087006aa700028e81206818380370052c1412068183803700000141206b8038036000281a060e09c0641700000140d0302c4e03600028240d0e1ac06aa70000014060e09c4c03600028240d76070d6037000001412068711c0360052814120681838037
  | 7, 0, 15 => 0x218141206818160370000014bc068197c036000292212068181603700028200d030704e0370002a1e0d030704e03700230141d068183803700028240d03110d603700028254c068182c03700000141206819720360023014120680438037000005a0a090340c0b6000481a060e2f8f4037000282012030583803700028240d440183803700000240d03110f4036000481a060e1e806647
  | 7, 1, 0 => 0x282012068182c03700028250f068182c037000001412618183803600028240d030803803700028240d0e1adb0037000281a060e09cf403700028240d5301838037000001412068e43803600029221206a7c38037000001412068188803600028240d031143803700028240d1d0188803700028240d0300488037000b41412a60340c1c70000014120681980036000001412068197e036
  | 7, 1, 1 => 0x481a060e3f0f403700028240d0305038037000281c120681838037000001412068e8a8036000b41410090340c1c7000b41412878340c1c700028240d03058f4037000481a060e150f403700028240d031281603700028240d4f8183841700028206709018380370002824060b0703c0370002820120307006aa700218141206819ce03700028240d0305912037000001412068198e036
  | 7, 1, 2 => 0x28253d068182c037000280412068043803700000140d0e1ac4e03600028241b06804380370002820120317038037000001412068707003600028240d0329c3803700028240d030729a03700028240d0087070037000b4141206818387a700028041206870d60370000014121a8183803600028241b06870d6037002301410090183803700028240d03071c4037002f0240d03070f4037
  | 7, 1, 3 => 0x481a060b070f403700029b2120681838037002101412068182c037002301412030703c03700028240d030701e03700028240d008701603700000141206858d603600000140d008704e036000297812068183803700028240d03071f803700210140d030704e037000281a060e09c074f700028240d03071f4037000001410090184403600028240d0e02cd603700028254e0681838037
  | 7, 1, 4 => 0x29221206804380370002820020901838037004801412068182c03700028255106870d6037000005a0a09034021c600218141206870d603700028240d03110066470054014120681838037000b5080a090340c1c700029221206870d603700028240d03071fe037000281a060e09e820370040c1412068183803700480140d030704e037000001412068042c036000005a0a09034386b6
  | 7, 1, 5 => 0x281a060e09e0a03700028240d030711c0370054c141206818380370043014120681838037000282012030701603700028240d25070d6037000481a060e1e806aa70002aa4120681838037000001410030704e03600028240d0302c0641700028240d0305838037000b4140d030704e037000b6400a090340c1c7000292212068e838037002181412068043803700000141206a3c38036
  | 7, 1, 6 => 0x28240d0e1ac0699700028240d034003803700028240d480043803700028240d033b0380370002824ed068182c037000005a0a080480c1c6000281a9f030704e037000b414120681838277000280412030703c03700028240d700183803700028241b030703c03700230240d03070f403700028240d0092838037000001410090182c03600028240d030584e03700029da0d030704e037
  | 7, 1, 7 => 0x28240d0302cf403700028240d4f8182c037000b41412768340c1c700028240d0c0183803700000141206a980c03600218141009018380370002820910901838037000b414c8090340c1c70000014060e0784e03600028ce1206818380370002a201206818160370032c140d030704e03700029781206818880370055014120681838037000282012068181603700028250f0681816037
  | 7, 1, 8 => 0x5a0a09018381e60002820120307048037000281a060e1104e03700028240d0317038037000b5960a090340c1c700001181206818386460002970100901838037000b4141206a7c0c1c700000e8120681838036000001412030583c036000481a060e1e8072270032c1412068182c03700230141206818380370025014120681838037000001412069c03803600028240d00870064d7
  | 7, 1, 9 => 0x48360d03070f403700028ca12068183803700028240d03072aa03700028240d0305888037000001412068194e0360021814120691438037002181412030703c037000481a060e1ea380370000118120680438036000292212030703c03700000149106928380360000014120681844036000481a060e1e966037000b414120681a881c700028240d030e438037000001412068191a036
  | 7, 1, 10 => 0x298212068182c037000001412068181e0360000014120680416036000481a060e02cf4037000b414120681838c770021014120681816037000001a060e09cf4036000b414120681838447000297812068e80c037000001412068182caa6004811812068183803700028240d0e1ac064170000014120682cd6036000282012030700621700028240d1d018a803700008240d03070f4037
  | 7, 1, 11 => 0x2824070681838037000281a06008704e0370000014120681876036000281a060e09eac0370048014120681816037000297412068183803700028254c068043803700028240d0307212037000280412068183803700000240d03058f403605008240d0300438038000281a060e1ac4e03700028240d030707003700028240d008700641700028254c06870d6037000282406250703c037
  | 7, 1, 12 => 0xb4141206818386b700028240d0e1acf403700028240d030713603700000241b068043803600218240d03070f403700244240d03070f4037002301412068188803700028240d45070f403700029d410090183803700028240d030725e03700000140d030704e036000005a1206818387a600028201206870d603700028240d03058d603700028250f06870d6037000281a3a030704e037
  | 7, 1, 13 => 0x2820120307006417000b41412068e80c1c7000b4141206818021c700028240d00870f40370000014100901816036000283212068183803700028240d0302c4e037000b41412068181603700028240d03072ae037000001412068182c03600028240d1d0182c037000b41412630340c1c70000014120681868036000282012068043803700028240d030042c03700028250f0680438037
  | 7, 1, 14 => 0x2824ed06a7c38037000001402068183862600028240d0356038037000282551068183803700218141b068183803700218141206818380370002922120681838037000282012a60183803700028240d0302c066270002824ed06818160370045414100901838037000481a0625070f403700028240d0323c38037000299e100901838037000005a0a090340c1c600000240d0087016036
  | 7, 1, 15 => 0x28201203070f40370000014650901838036000280412068188803700028241b068188803700028240d030704803700210141206870d60370002824060e07806417000297012068183803700028201287818380370000014120302c3c0360032c1412068181603700028240d0e268d603700000141206bb83803600028240d4f818160370000014120681a00036002101412068183e037
  | 7, 2, 0 => 0x28240d009a83803700028240d030727003700480141206804380370002ab612068183803700028240d031c038037004c01412068183803700028240d03110075a70004ab20d03070f4037002d0240d03070f403700000140d031104e03600480141206870d6037000281a060e09c0664700028240d6b8181603700028240d4801838037002101412068043803700028240d440182c037
  | 7, 2, 1 => 0x240d0302cf4036000005a0a090340cc7600028240d030702203700029220d0312838037000282559068183803700000240d0c0183803600000141009070d60360002968120681838037000481a3a0c018380370002824720681838037000005a0a090340c44600028240d0e1ac4e037000b4141206870d60370002824060e078f403700028240d030597c03700028240d030585c037
  | 7, 2, 2 => 0x28240d0e1ac066270002824ed06870d6037000001410090043803600028240d0321cf403700028240d0e1add603700028240d008704e037002101410090183803700028240d030707c037000b4141206804380370021814120681888037000481a060e1e80641700028240d03072b803700001281206818380360002922120681888037000b414120681838be700230240d0300438037
  | 7, 2, 3 => 0x28240d1d0181603700028240d03058a803700028240d0300416037004801410090183803700028240d4f870d603700028240d00870066270002824ed068043803700029780d030704e0370004a980d03070f403700028240d0302cd6037000281a060e1504e03700029d4120681838037
  | 8, 0, 0 => 0x50481a9f0307006e0a090340c1c01989c1412768340c1c01b80014100901838036050481a060e09c06e2d050481a060e00de400a090340c1c01b8001412068043803642028240d0307006e00050481a1c3580d8141206818387a01b828201206818380370504a1e0d0307006e0a095301a060e00dc141206818380320b80014120681816036
  | 8, 0, 1 => 0x46028240d0307006e0a090340c1c01aa9c1412068182c1c01b82978120681838037050481a060e15006e0a090340c1c5f00dc000a090340c4401b028240d030700664700028240d0307006c0a0903474060e00dc141206818021c01b828240d03070d6037000481a060e1e806c0a090340c1c2200dc000a09018381e01b32c14120681838037
  | 8, 0, 2 => 0x28240d031283803743028240d0307006e0a488481a060e00dc002d050481a060e30001412068182c036050481a060e02c06e00050340c1c1380d81402090340c1c01b828241b0681838037
  | 9, 0, 0 => 0x14120681838036
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00fc000000000fc00e1f78f1c0000fc701fffe800000e1f00000ffff0000000003fffff0007ffe000000387c00000000001c000000
  | 0, 1 => 0xffff00772000000003fe1f7ffe00000e3f81fc07ffffc000000000e0000077200003f003ffff80000fffffc00000000000001c066cda
  | 0, 2 => 0x7019806bfffc01dce6cda0000fc001fff83fffc0e1f0000000000387c000000003f0007ffe0fc0000772000000003ffe07ffff
  | 0, 3 => 0xe3800077383063fffc701f80fe00000fc000000038e3001dce6cda0000fc000000000fc00e1f7efdc0380fc071fffe380000fdf80000
  | 0, 4 => 0xffff03ffe0007c00000fe00001f00000387c00003fffc001f800000000fff81fc07c000001c066cda000000000000000e00001c78f18
  | 0, 5 => 0xfc00fc772000000000000066cc00000fffffffffc71cc0e2366cc500000387c00000000001dc80000000003801e007071cffe237ffff
  | 0, 6 => 0xe0000077200003f00000007ffff0000e3f81fc07c0e00001c66cd8e0000077200003800001dc8000003f000071e3c600003f00078f00
  | 0, 7 => 0xfc0003f7e000000fc0001c60c18e38cff88c64c940fc00e0078f1ce38c00772000038ff00fdffefde03800387d83063fffff1e0fffff
  | 0, 8 => 0xe0000077200000000001c00000000000387de3c0071cffe2319325ffff007738306000000e0078f1c03f00000000003fffc01c066cda
  | 0, 9 => 0x3fffc0000007c0003f00078f0000000000000003fffc0ffffffff0000fc0019b3000000000078f0003f0000719b36000038fe000000
  | 0, 10 => 0xffffff8fe64c978e3001dce0c180000e3f81fc07c0e00001c60c181ffffc081fffffffc001dce0c18000003800000000003fe237ffff
  | 0, 11 => 0xfc00fff80000007ffffe237ffff000003ffe0007c00000e0078f1c03f000000000000fc00e1f60c181c7fff88c7cf9c0ffffe237ffff
  | 0, 12 => 0xfff8000003f0000000000000000fff81fc07ff000000000000fc0000772000000000000000000fc0f00783e3c0f800001dc80000
  | 0, 13 => 0xe3f0007720000000038fe07f01f000000700000007e0ff03c61c39fc0ffc7821c38c0000000000000e0730077264c97800001dcf8f00
  | 0, 14 => 0x387c00003f1fff1e09f3e7e00000773830000003fe1f00000000000001e3c0000038fe07ff1ffc00007739b3000fc00e1f00000
  | 0, 15 => 0xf0387c1c38c0000001c00000fff0fc783e3c70000000007efc003f0fc7821c38c0ffc00007ffff0000fff8000003fffff1e0fffff
  | 1, 0 => 0xe3ff00773ffffff003fffffffe0ffff0007203303ffc3fffff8f1ce00000772000000e00001c60c18e3800077200000000001c06601a
  | 1, 1 => 0x387de0073f003f1e080000ffffff88c64c97ffffffff80000e38c00773ffffc0ffc0e1f7ffff0000ff88c64c97fffc0fdffefde
  | 1, 2 => 0x7000003fffffe3f9932503f00387dffffff003ffff80000ffff1c07e0038001cffe231932503f0ff87dffff38e300fdfe6cda
  | 1, 3 => 0xffff0387de3c700003ffff00000e38c007739b3680003fe230000003ff000000007ffffff1e0870e3fc0f0000000003f03fffff80003
  | 1, 4 => 0xff8c007739b36b8e3001dcfefda0000ff88064c940fc00e1f78f000000e0701fc06b8e3001c066cdaffff00773ffffc003c0000070e3
  | 1, 5 => 0xfc000387c00003f003ffff8000003f000001e3c73f003f1e08700303800387c000038e30000000000fc00007739806b8e3001dcffffa
  | 1, 6 => 0xe38c007739b36bf003fffff8f000000fff8dfccfc0ffff0007ffff000000001fff800ffc0e1f78ffcff8cffffe000038ff001dcfefde
  | 1, 7 => 0xe3fc007739b3680000000066cc003800387de3c638e33f1dcffffafff0ffffe000038e33f0007ffe01c00ff88c00003ffffffe07ffff
  | 1, 8 => 0x7739b3680003f0007ffe0fc0fffffe1c38f800001dce6cda0000e3f81ff37c0fc3fe1f78f1cfffffc773fffeb800001dce601a
  | 1, 9 => 0x3f0ffffdffffc00000fff8001f03f00387dffff3fffc01dce6cdaff8cfffff9b36800038fff00000fc0ffc7821c38c0003ffff80000
  | 1, 10 => 0xe3f003f7fe3c738003f1dc80000e000fff7e00003fffc01dce6cc0fc03ffffe0408401c3fe03193241c00ff88c64c8071cc0e2300005
  | 1, 11 => 0x3f00387de00700ff000007efdefc0ffc7820408c00000e1f66cc00000e3f819806bfffc01dfe6cdafc0ffc783fff8c0003f000070e0
  | 1, 12 => 0xe000007739b303fffc001f80fe003ff0387de3c7000038fe07ffffffff000719b36001cc0000193250000e3f81ffffc0fc00e1f7efdc
  | 1, 13 => 0xffff0007c03c000fc00e1f78f1c03f0e3ffdffc7ffe3ff1fce7cfbe00c007021830b8e33fffcfffffe000e3ffe0000071c3fe2318304
  | 1, 14 => 0x3f30387de7cf400038fe07fcdfff8f007f39b36ffe3c01dce6cda1c00ff88c64017fffc701f80000fc00fc001fff8000000e1f78f1c
  | 1, 15 => 0x1ffffffffc0fff80000fffffc7821ff8ffffc00007ffff0000fc001ffffc0003f1e0870e3e3ff007739bfeb8ff001dcfefda
  | 2, 0 => 0xe3ff007739b37c71cffe2301025fc0003ffe00003f003f1e0870e0ff80fffff830600ff00e1f7efdee3ff007739b36b8e3001dce6cda
  | 2, 1 => 0xffffe3f81fc07c00000e1f60c000000007019806bffffffffe6cda03ff00001fffff8e3c01dce7cfbfc0f007820000c700ffe2319325
  | 2, 2 => 0x3f0fc001fff800003ffe07fffffc00fffffffffff03ff1e0fffffffff00773fbf680003ffe07f33fffff00783fffff8003f1dcfffe0
  | 2, 3 => 0xfff83fc3fc0ffc0e1f78f1f0380007719b3680e30000066cda1c73ff88c00003803001dc860c21c73ff88c64c97f03ff1e0870e3
  | 2, 4 => 0xfc0cfc782183080ffc00007fffffc00ff88c000038e3001dce6cdaffffff88c000000ffc000000000fffffc7821c3fff003ffffff01f
  | 2, 5 => 0x1c03fc0800408400000fc07e01e03800387de307000038fff7f01ffc00ff87c00003f03ff1e0e7ce3fc0fffffe00003f03ff1e080000
  | 2, 6 => 0x3f000001ffff00003ffe07f0ffe00c00703983680fc00e1f78f1cffff1c07e03f800000001c66cc0ffff007739806bfffffffff8f1c
  | 2, 7 => 0xe38cfc7739b36bf0038fe000000ffffe3ff3ff37ffe33ffffffffae3fc0387de3c73fffc000078f0003f0e3f81fc07c01c00e0318304
  | 2, 8 => 0xfc00e3f81fc07c0000701f80fe00000fc00064c8000000e1f78f1cfff00387de3c73ffff8fff7ff1f03f00387c00073f003ffffe6cc0
  | 2, 9 => 0xffff00000000038ff38ffffffdfffff000019b3038e338ffcffcdfffffffffffff83ffc3fffffff1f03f003801e0073fe33ffffffcdf
  | 2, 10 => 0xfc0f1c002003838e3001dc8001a03ff0000003f83fff3fffffefdeffffffffffc07f8ff3ffdfffffefc0ffff83fc3ffffc3ffffffffc
  | 2, 11 => 0x3fffc001c60c18ffffff87dffff071cc00000000003ffe3f81ffffc0fc0000078f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe40ff6eea95009fc12e5f78f1cd9bffffb7ffffed903fedfaa548ffff924c956adffffffdbbffff726404b97ca142366fedbecf7eff
  | 0, 1 => 0xffffb6ffbdfbfeddabfedffffe84895e3f91fc07fffff6d3b7dfb7e20024f7289123f903ffffaa548ffffff6effffdf66fedbecf7eff
  | 0, 2 => 0x4895a2f91dc07ffffedbfef7effb76aff26ffff83ffff6f7f7dfbfb76adb97df7ea244abf489fffe0fe40b6ffa8912366ffffedfffff
  | 0, 3 => 0xe38024f738b162dda8701b80fe0912afd227fff838e3093dce6cda9000fd226a9502dfebfedfffffcb3aafdb77fffe39901bfdfaa548
  | 0, 4 => 0x6ed502dd80007d22540b640001f27604b97de3c209900001200000d9bffffb7fffff063093cce6cdad9bf9248156adc8e81265d78f18
  | 0, 5 => 0xfe40ffffea952244aad088f7ee000006db36a9522356498aae6cc5a6406fb7ea9520000092cca24484895c3d91f407c71cf6c2319325
  | 0, 6 => 0xf32ab4f73dfba3f902493200000d9bff3f91feafe8e2092dce6cd8f200b4f72891239901bfdfaa54827f04b97de3c7244abf489fffe0
  | 0, 7 => 0xfe40ffffea95209fc00a5e70e1ce38c49445326489fc12e5f78f1ce38c24f739b36b9ff1bfdffefde27c04b97da346366fed1a0d7af7
  | 0, 8 => 0xe2006df76a952122568be47701f27604b97de3c2071cf6c2319325ffffb6ffbdfbff66ff6f6d7dfbf27f00204942853fffedbfef7eff
  | 0, 9 => 0x9095fd226a955e4483f489faf4026400204800001bb540b760001f912afd227fff800481240978f00b7fab6b7bdfbf122578fe47f01f
  | 0, 10 => 0x26404904c204038e3093dce6cda6ed5e3fd9fc07c8e00025c60c1819bf9008156adfffc2dbfef2e5c4895c3d91f407c0001240108100
  | 0, 11 => 0xfe40ffffea952077ff6c235dbb7912a9091156aa006c12e4d78f1cffff924c956adc9fc12e5f78f1c1c7fdb08c74e9c06fd24015dbb7
  | 0, 12 => 0xd800fffb6a9523fffe493255ab7d895fffb7fd57ff902493200000fe40ffffea952244aa400055aa04925494a5e3c0f8c2093dce6cc8
  | 0, 13 => 0xe7f026f7bcb9712257afed7f51fc00024f3289120ee0e427c61c39d80fb46821c38c0001240928500e23324f72cd9b78c81b7ddfaf48
  | 0, 14 => 0xb640db97ca142360fed1a0972e7e30024f738b122d903fedfaa548912ad9025f7e8126d7afed7ff1fff6ab6ffbdfba09fc12e5f78f1c
  | 0, 15 => 0x264f4b97cb56ae880092dca2448d9b0b46834a95244abf489fffe027f02624b4a95006fc000055ab7d9bffffb7ffffd66fe412055ab7
  | 1, 0 => 0xe3bf24f73dfbfffdabfffffffe8b76a1406a03b83ffc3fffffaf5ce64026f7a891228e0092dce2c58e38024f738b1636256dbecf745f
  | 1, 1 => 0x26d04b97de14736002d1a082040ffffdb4cd76edffffffffffffffe38c24f739b3689ffd2e5f7dfbf00004900420403fffffffffffff
  | 1, 2 => 0x22000097081020f9cf6c331932527f04b97de3c73fdabfffffffe8b64a1404a0038000cd240119325b7faffb7fffff39f31bfdfeedda
  | 1, 3 => 0xffffdbdfdf7efff903ffffaa548e7cc26f7b9b36800012401081000095000000005ffffed9b2d7af7d80f904801428ff917ffffaa54b
  | 1, 4 => 0xffccb6ffb9b36b8eb1b7ddfefda1833db08464c949fc12e5f78f1c4895e3f91fc07f8e3093dce6cdaffffb6ffbdfbfc003c0000050a3
  | 1, 5 => 0xfe40dbdfca1423fffffffffffff01b000001428536016d1a08704327c04b97da34638e30011044892fed5b6ffbdd17f8eb893dcf7efa
  | 1, 6 => 0xe38c6df77bb76bfd83fffffaf484895ebf95fc47e46fff489ffff7012a0000156a809fe92e5f78fbcffccfffffbb76b8ef093dcf6ede
  | 1, 7 => 0xe7fc26f7bdbb7a04209088e6cc027e04b97de3c63cebbf7ddffffafff0fffffebd73cebbf599ffff21c40db08c20403fffffffffffff
  | 1, 8 => 0x24b32891200001b489aa540fe4fffffebd7af8e3093dce6cdac99de7fb3ff37edfc3fedffaf5cffffffffffffff8a1093dce645a
  | 1, 9 => 0xfffffffffffffc000002440000827fa4b97df7ef3bf749bfee6cdfffccfffffbb769b903afff2a508d92fb46835eb8c0001b6cdaa548
  | 1, 10 => 0xe7f06ff7febd73c803f7ddaa548f640fff7ea9523fffedbfef7efffe43ffffead5a451cb6c03193241c62db08c64c803144082200005
  | 1, 11 => 0x27f04b97de3c7006f0000054a965807904800408e9d21bedfeedc84895e3f91fc07f9f3093dee6cdad92ffd6a7fff8e402ad080870e0
  | 1, 12 => 0xe30824f739b3209da8001200aa027ff4b97df7efd22578fe47f01fffffb6ffbdfbfc00cc00001122549bfe3f91feafe9fe1bedffefdc
  | 1, 13 => 0xb76a1806c03e82dfeb6e5f7dfbc6ff5ebffdffc7fee3ed3fce7cfbc00c246021830beefffffdfffffee40efffea952071c36c2318304
  | 1, 14 => 0x27f34b97de7cf766ffdfecffeffeb8d24ff39b36fee3ed3fce7cfb1c51db08c64416dda8701b80fe0ff6aff6effff809fc12e5f78f1c
  | 1, 15 => 0x1bb540b760001fd92fb46821eb8ffffe493255ab7912afd227fff800000908082040e3ae24f739bbeb9ff1bfdffefde
  | 2, 0 => 0xe39d24f739b37c714e4822010256e4002dd800023602ad1a0870e0ffc0fffffab5609ff12e5f7cf9ee3bf24f73dfbffcebad3dcf7efa
  | 2, 1 => 0xfffff3fd9feafc9d012e5f68d08c08424f339916bfffffffffffff91bf9000156adf8e3c93dce7cfb4805004800000c600f642109121
  | 2, 2 => 0xb7faff26ffffd12257bfedff55fffffffffffffff603ed1a0870e3fffffffffffffd62dfefe57f33f49bf0048156adfccabf7ddfffe8
  | 2, 3 => 0x4895e7f93fc17c9fd52e5f78f1fe38c24f739b36806300000448921c73db08c64c97883093dca64ca0c514b08c20415201491a082043
  | 2, 4 => 0xd80cb4682183080254000000017fe40db4cc20403eefedbfcf7effffffdb4cd76edc06fc000055ab7d89fb46821c3dffb57ffffff55f
  | 2, 5 => 0x1803900800408522578fe47f01f27d04b97de3471bb57afff7f51ffe40ffffea9523643ed1a8e7ce3fe4fffffebd7af603ed1a0870e3
  | 2, 6 => 0x1ba0000156ad3627fdfe4ff0ffc08c24f139836bffff6f7f7dfbf26400c06e015028c2092dce6cc8ffffb6ffbdfbfffffffffffffff
  | 2, 7 => 0xf38cfdf77bb76bf903cff62a008fffff7ffbffbffffbbffffffffae7fc4bd7df3e7bffff6d3b7dfb76ff5e3fd9fe87c11c12c0318304
  | 2, 8 => 0xfed5f3fd9fc07c00003009805401022d900464c800001264d28508fff0dbdfde3c73ffffefff7ffbf26d00295800073fd23ffffeedc8
  | 2, 9 => 0x6ed5024c80005fbff7bffffffdfffffb66ebdfbdfae779ffcffcdfffffffffffffffffd7fffffff5f27f043959e2873ff77ffffffddf
  | 2, 10 => 0x900a14002003818a1003540001a012a0000002a83fff3fffffefdeffffffffffffffdffbffdfffffed89ff7f93fc3ffffebffffffffc
  | 2, 11 => 0x3fffe4b7e75ebffffffffffffffc71ce48221122549bfe3f91feafc9fc12c1b78f14
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 349 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 349 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 349 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 349 then wireAt i else 0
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
  | 4 => 1
  | 5 => 47
  | 6 => 360
  | 7 => 308
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x45f03477
  | 5, 0 => 0xfa498ee9f7ebd4e8ea180563c4569461bbc893d1bbb54f8ea005abee989328f390c336138b69afd1888ea4637f5c6e2d7bfd9ec87565e7967022e4f16be0428c697bee93656ec65a624f156c5be53ed14d9bee834b7eb3354729d8e2470feec643699594435ed6443e20deec3aa5bec237bf0f0a3660e1b4313f9a0e2f9b17d62a15decd29c5738726d5c1cb24b11416237cbda62063d0531939ce11184e079d16dc141013c3c13412b070ed0d5ffc44092ee7b3068acf91030cfcf4
  | 6, 0 => 0x306d29043041e845303b678b2eb40edc2df10ceb2dd8bb682d33d1f829ce20342943375628f12d6828b773c2287bf339277e130f2712f18a25f99cd324495ef423f54c26206769f31ff75add1eba28821e4d9b7f1c786cfe1c5906dc1c28edca1c055b221bf6e47d1bdd5a8a1af4975a198191511933cd5518379b57151f7c2f1395782e13554fed12e1514f1277018f125e686610b33a1f0fa875670eb1b1cb0e99a0af0e53edc40d9051cf0d741e970d1f18640cb1ac660cb143380c23b7750ace55e00a5f2d710a171a0f095c5b7308c95f3007d5e89d07c094e407095dab06d6224f05aa185c0469a80a025cff6f012ff42d00801e3f0066810900042d0d
  | 6, 1 => 0x5e27dd905e1dbdaf5da177685d218ec55ce6a00e5b9286915b502f855af585eb595ca7ad58d751745878ed5d57bafac7564fa3fc55257399551f6bd354c4c239544b76bb525170d951f2f4ad50b329c34ffe6c304f3e79534f1efca24f0180f64dfa09174d78d07e4d7333684cc57cfd4c55f5554b21a0704ac6f6d648ee38f048e9baaf48639839481a6ab54819b5bd4745424b44e2956e44c3cb9443e9740a436d669542f68ce942da111b41e4e9c040f15ce9404dab623f7369f53f6504d33f0932ef3e87c87a3d5d175d3d2a84f23ac123283a3cdaea3835cb8837abcd0537a1efb9360082b03598b8a03553e42533cd6c58339fc7b532de5cd731e60067
  | 6, 2 => 0x89d8213a889c482988670fb0883b0fc78822383387f63b4c86e6e2a585b37a3b856bdf2a856a000a8492e47084735b8684574ada83f4a95682f2f85082e18985829a55b27fda55d77fc9c6f97f89baee7f6d0b1f7ea2a6287e5858477e57bdb07dacd9be7d9024487ca873677c29b3167b44655e7ac742837a82c5b97a69ebce7a4e55d676d447e175e04b6674b9908b74b4af4a73ae06487108a7a26eeeab586e9e26cf6dc929406da421ae6d8aad086d7d42966cddc14a6cd6168e6be599d16ac9a014697eb2c2692e017c69110086677573bb66cf1f3165670bb263a68497637f773362a201bf62572b02620bcf5861e6d7ca60d987d160d528e85ebc9a96
  | 6, 3 => 0xbf27a363beda8ed8be9301dfbd78622cbd152898bc9bb3cbbbb483f9bad819c4b9f01cb9b9353d5eb8803b1eb82792ccb8045782b7cd4e12b71ac66cb3bb50bcb35b7e04b3406d85b32d2942b300d46ab2b40dd2b1c750e3b126d56ab0142933ae29c769ae158886acaafffeac418ec9ac21417fab414b1fab0576e7a911690ba5c1afdaa596f4f1a52ec525a453bdcfa3a9617ea2a32ab8a198c1cea1761a739fdb0ea29f4bb17f9f0d008d9e5d4a479c72aa449b7a56fe9b2293909b0d9f27998ffbf6985042f99806159e96b2bc1096a45882961a82e694a3b668934730a492b5aedb9274dee19074b5f38f56d5018df630e78bc65c2e8b814d1c8aa0da16
  | 6, 4 => 0xe7e5e327e77c9ba2e7262030e6f3cdb2e60c9330e5f04f04e57b0ba5e4c8662fe40e1538e336942ee31bb8e4e21b56f5e18fdf17e188f6b5e113bc0be0862a6adfbdcf6adedcc2c7dead62f0de82192ddd4895a6db338901dae30478da07498ed8f4b324d81bcf7ed7e04ff8d7d8eb20d793bfecd75aa6cad717d1f4d6fdbf55d6f496aad4f8878bd4887114d2e0829bd2ab8fe4d2121ea4d1a44cfad11839b4d0bbab78d09eaf80cfbadcbbcf7b5f0dcef6e7c1ce2d337fcdfa975ecd32cbf3cd1a0691cbb954c7cb1180a7caafbe19c9182312c87e37b4c8657d93c818fbf5c7e7f7d9c662c55ec5308764c2513971c2268afcc19369e0c17f4a58bf34bb7f
  | 6, 5 => 0xffa0bc28fe4fb61bfe38e458fe1ad4a9fc73495bfc045832fbe0be6dfb91acc7fb8513c6fb2b5d0dfae112a9fa72a3baf9cca248f8662122f84eebaef81a7cf3f77f6e05f745300cf73a998af6cff0a7f674d099f60c7005f476161af43b18f5f3cc4780f15ae712f109eb8ff0e34746ef63ae9ceedc9999eed964e1eed704faed7bd9c2ece82b97ebb3215deaf3ee82eae783d1ead2c053ea0a7cc9e9f52fd4
  | 7, 0 => 0x3458409a344d270633d950b232c7f46631d42deb317a39872e36356d2e0f17ab2e0ebae82d785c642cf6ead22ca8ecb52aa341192a4cf9df2983003f287b75b527c82ae4279b11302748436a26730b352630013825ad09a32344337223350102231b904122ba1db9227ca276224e2fc91ff3cced1ec8bef21d70e6021d0f26af1bd630c31b06a7491a1e1dce1a00f79617df43a7174e6197174266fd17019fdc1591b07a14501b7e13a4c8d91395782e12d358fd126203a00fe501130e8bd1910e6716ed0de7df710d8d18330d6fd83d0cc883210ba3c4df0b5cbab709eedb43090ed7d308d58d9a06a815230652e92805e26ce303b933c801e4172800c7368e
  | 7, 1 => 0x6edd27e56ec29a046e9734406e51e6666dc929406d8a14846bf57e186b7485da6666fa1f6616008363f7cd6662b2378362b20a18622a531f6158986e612e28b860d528e86055de8d5dbcaf685cd79dab5bdfbe5b5bdbba5e5b75927c597afee25899568b56dbda3654c792d35341c51752439cf951bf836a4fcdd1c44eabdec14e9cd5044dc77db04db619184c9d4d4d4b992bdd4b27b88f49fe200c486f17d846025d4e45855553454f66e144beabab4463b849441ff440441ecddf43cdcf0941e4e9c03fdb71ed3c3ba5483aeb3e263a7deab83a51eacf3a0d165439f6e671397c1ef638e0a06838de045d36f5cea434d4f11134a25ea634901c9634829474
  | 7, 2 => 0xa3aa94e7a3443e13a2b924d3a09a34709f909f199edcd3239e9125bd9e190b949e1654d69d8aec769d79396c9d20886c9d0ecea59c90aff19be5b8609ab7efac9a5356d4991eaa6698fdd2c6981a8fbf94f7694f948258e5938d2113925793369060c6da8f7fbbff8f084f948ea719558e89078f8e625a068e2dc6118e0218ce8dcd670d8d4448e88bf484ca88d806d887ff24d7876d70e2866c8d3d8662fb77849e699d83467d85831f807981d68e23816b3101805a002e8048d796802ffdab7f0203f57d4e94aa7beb353a7b422a8c7ae7160d78cf9ff978344e507826c034777912767716073173ba7e24737d853272ecf2cc72e6ee54710f6b2e6ffe1171
  | 7, 3 => 0xd4e50f83d4c2746ed4247024d35bafd6d25ade2cd230a453d17f2342d07286f6cf42ac47ceeffb72ce6c705ece5802ebcdefc06fcdc2e1becd99213dcd32cbf3cce7e4cbccde6d14caf69941c9ca08ccc8901368c81a3cacc6f338c1c61f4c9cc4df7e10c4dd5b2fc31ee260c22797cdc0d024f1c0733c00bf90d5a9beff8efdbde3c01fbdd29142bdb330c0bc3a921ebbfa8f1fbb920fedbae1b2adba756dd7b9c91325b96860c7b814b033b807af58b7ba0699b6fb7880b6e696feb6ac9533b6970836b1d349e6b10f9177b04fbf60af7c3136ad4c55b8acf257f6abe37d50aaa517e3a816d6f7a651f3fda6238e02a58d623aa56c0001a54f0acfa422d9b2
  | 7, 4 => 0xffa0bc28fe693546fd2946c0fbc6fea7f87ff0f8f87e067af7476b78f5995c87f41c5357f3e5eef2f3cd93e8f3913db6f184d398f11f3858f098d230efddfad6ef24fba6ee9cd90bee7f9915ee47ca5bee22d52dedbb1116ed813fdaecb0e873ec8db53febc56f1feb805b19eb631b23eb442134eb0d7206eabab195eab2558fe8e0e979e6f22dbbe6934dd7e39f6d89e388f41be1f8dbbee073db88df679b93df54c39cdead62f0dde34c6adc60f330dc403fe3dac6ce78da3681c8d969283bd9151f8dd88b95bfd7d9f036d64caa49
  | 8, 0 => 0x9c90aff14e9cd50431d42deb2748436a1a1e1dce17019fdc
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80100
  | 5, 0 => 0xc010300000c410100000c410100000c010300000c410100300c420200000c410100000c010300310c020200000c0103000008010000000c410100000c410100000c410100300c420200000c010300000c4101000000000000000c010300000c010300000c010300000c010300000c010300000c010300000c010300000c010300000c410100000c0103000000000000000c410100000c01030000000000
  | 5, 1 => 0x80100000008010000310c020200000c010300310c020200000c0103d81548030200000c010300000c41010000080100000008010000000c010300000c4101000008010000000c0103
  | 6, 0 => 0x2000000000100000000040000080100000000000300000111020000000003000000000300000000030000000003000000000300000000000000000003000000000300000000020000000002000000000300000000010000000001000000e1020000000001000000000100000000010000000000000000000300000c4102000000000100000c01020000006102000000000300000000040000011102
  | 6, 1 => 0x2102000000000300000c0103000000a102000000000000000c01020000000003000000000300000000010000000004000000000300000c010300000000010000000001000000000300000c0102000000000200300c42020000000001000000000000000000030000000000000000000100000000030000000001000000e1020000000001000000000300000000010000000004000000e1020000012102
  | 6, 2 => 0xc4102000000000300000000040000000001000000000200300c420200000061020000000001000000000100000c41010000000002000000000400300c420200000000030000000002000001110200000c010200000c410100000c0103000000000300000000040000000004000000e102000000000300000c0103000000000100000000020000000003000000000300000000040000000002
  | 6, 3 => 0x61020000000002000000000100000c0102000000000100000000000000000001000000000100000000010000000002000000e102000000000100000c410100000c0103000000000400000000040000000001000000000100000c410200000000040000000000000000000300000000040000000001000000000300000061020000000001000000000300000c0103000000000100000000010000000004
  | 6, 4 => 0x300000000030000000001000000a102000000000300000000010000000003000000000300000c4101000000000200000c41020000000003000000000400000000000000000003000000a1020000000003000000000300000c410200000000040015480202000000000200000000000000000004000000000100000c4102000000000300000000040000000004000000000000000000020000002102
  | 6, 5 => 0x12102000000000300000000040000000001000000000100000000010000000003000000000300000111020000000003000000000100000c01030000000003000000e102000000000400000000000000000001000000a1020000000003000000210200000c410200000000030000000000000000000000000021020000000002000000000200000000030000000004000000000400000000030000000001
  | 6, 6 => 0x400000c410100000000010000000002000000000400000000000000000001000000210200000c01020000000000000000000300000c41020000012102000000000300000801020000000003000000000000000000030000080102000000610200000000040000000003000000e10200000000040000000002000000a102000000000300000000010000000004000000000300000000030000000000
  | 6, 7 => 0x2000000000300000000030000000001000000000100000000040000002102000000000100000000040000011102000000000300000121020000080100000001110200000000040000011102000000000100000c0102000000000300000000010000000000000000000100000000020000000001000000a102000008010000000c01030000000003000000000000000c010300000021020000000002
  | 6, 8 => 0xc010300000000020000011102000000610200000000040000012102000000000300000c410100000000030000000001000000000100300c4202000000a10200000000010000000003000000000200000000010000000001000000000300000c010300000000020000000001000000000300000c010300000000010000000002000000000300300c420200000c41020000000003000000e10200300c4202
  | 6, 9 => 0x300000c0103000000000200000000010000000001000000610200000c0103000000000200000000020000000003000000000400000c010200000000040000080100000000000100000000030000000001000000000200000000010000000001000000000100000c410100300c42020000012102000000000400000000030000000003000000000100000c410200000000040000000003
  | 6, 10 => 0x30000012102000000a102000000000400000c41010000000003000008010200000000010000000004000000000100300c4202000001110200000000040000000001000000000100000c010300000000020000000004000000a102000000000000000c410100000000010000000003003504120200000000020000000003000000000100000000010000000001000000000000000c4102
  | 6, 11 => 0x200000000030000000004000000000300000c4101000000000000000061020000000001
  | 7, 0 => 0x400000000020000000002000000000300000c01020000000002000001110200000000020000000001000000000400000000010000000002000001210200000c4102000000e10200000000010000011102000000610200000000020000000002000000e1020000000002000000000200000000000000000001000000a102000000000100000000020000000002000000000100000000040000000001
  | 7, 1 => 0x10000000004000000210200000000010000000002000000000100000000020000000000000000000100000000030000000002000000000000000000020000000002000000000100000021020000000003000000e1020000000002000000000200000000020000000002000000000400000000040000000002000000000000000000030000000001000000000300000000040000000004000000e102
  | 7, 2 => 0x200000000010000000003000000000300000000030000000004000000000300000000030000000002000001210200000000040000000001000000e1020000002102000000a10200000000030000000002000000000200000c01020000000002000000000400000000010000000001000000000200000000030000000000000000000200000021020000000001000000000300000000010000000002
  | 7, 3 => 0x400000000030000000004000000000200000000040000000004000000210200000000020000000001000000000200000000010000000002000000000300000000000000000001000000000200000c41020000000003000000000200000c410200000061020000000001000000000400000411020000000000000000000100000000040000000003000000000300000000010000002102
  | 7, 4 => 0x3000001210200000111020000011102000000000300000000010000000003000000a1020000000002000000a1020000000004000000000100000000030000000000000000000300000000010000000003000000000400000000030000000004000000000200000801020000000002000000000400000000030000000002000000000400000000010000000001000000000300000000020000000001
  | 7, 5 => 0x11102000000000300000000030000000002000000000300000000020000000001000000a10200000000030000012102000000000200000000030000000001000000000200000000040000000001000000000200000111020000000003000000000200000000030000000001000000a102000000e10200000121020000000003000000000400000000020000000001000000000300000000020000000000
  | 7, 6 => 0x300000000040000000002000000000100000000030000000004000000a102000000000100000c010200000021020000000001000000000100000000010000000002000000000200000c0102000000e102000000000100000000040000000004000000000000000000020000000003000000000400000000030000012102000000000100000000040000000000000000000200000000040000000003
  | 7, 7 => 0x40000000003000000000300000000010000000001000000000200000c010200000000010000000002000000000200000000030000000002000000000400000000000000000001000000000200000000040000000002000000000300000000030000000001000000000200000c0102000000000300000121020000000002000000000100000000030000000002000001110200000000030000000001
  | 7, 8 => 0x40000000004000000610200000000020000000001000000000400000000020000000002000000000300000c410200000000040000000001000000000300000000020000006102000000000200000000010000000001000000000300000000040000000003000000000200000c41020000000000000000000300000c4102000000000200000061020000000004000000000000000000020000006102
  | 7, 9 => 0x200000000020000000003000000000200000000040000000003000000000400000c41020000000002000000000300000000020000000004000000000400000061020000000001000000000100000000040000000002000000000200000c0102
  | 8, 0 => 0x200000000020000000002000000000200000000020000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_107 roots_107 6 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 40 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_107 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 14 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 0 = true)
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 191 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 191 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_880 : ∀ i, 880 ≤ i → i < 882 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 880 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 882 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432))))) (range_split (range_split (range_split (range_split z6_448 (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)))) (range_split (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))) (range_split (range_split z6_784 (range_split z6_800 z6_816)) (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880))))))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 572 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 572 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 41 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 41 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 10 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 10 := S_123.noCircuit

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 32, 36)] (by decide +kernel) (by decide +kernel) low_123

def target (x : Fin 7 → Bool) : Bool := (340282366683253971216589509020885188608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [8, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105355__k11_aux

theorem PEqualNP.Outside.V_meta_105355__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971216589509020885188608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683253971216589509020885188608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105355__k11_aux.upper, PEqualNP.Outside.V_meta_105355__k11_aux.lower⟩
