import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105453__k11_aux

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
def goal_94 : Nat := 0xf0c0f000f0c0f000c0000000c0000000f0c0f000f0c0f000c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000ff00000000000000fffffffff000f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff880000c0000000ff880000c0000000ff880000c0000000ff880000c0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc0c000008888000000000000ffffffffc0c000008888000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffff0c0f000ff000000c0000000fffffffff0c0f000ff000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffff0c0f000ff880000c0000000fffffffff0c0f000ff880000c0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 76), (14, 30), (14, 78), (22, 30), (22, 86), (26, 30), (28, 30), (28, 92), (68, 76), (70, 78), (70, 86), (72, 76), (74, 78), (82, 86), (84, 86), (84, 92), (88, 92), (90, 94)]
def r1sG : List Nat := [12, 14, 14, 22, 22, 26, 28, 28, 68, 70, 70, 72, 74, 82, 84, 84, 88, 90]
def r2sG : List Nat := [76, 30, 78, 30, 86, 30, 30, 92, 76, 78, 86, 76, 78, 86, 86, 92, 92, 94]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [77026318229068]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x30a64cc6
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaa8000000000002aaa8000444444440000000044444444aa00aa0000000000aa00aa0141414140000000014141414222200000000000022220000555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x56a05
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
  | 0, 0 => 0xf83e2363ec639cc7df880e3ff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93ea767ee6fbfffff991ebff95
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (24, 56), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 80, 84, 84, 88, 88]
def r2sG : List Nat := [76, 56, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 76, 100, 76, 104, 112, 92, 116, 92, 120]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [92548430051424, 57296278020152, 92480111927372]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3ff0f83c0ec603cf31b32dffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xad7ff6f83d4ed697cf73b32dffeab9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_63
def pairsG : List (Nat × Nat) := [(14, 30), (15, 31), (19, 51), (22, 30), (23, 31), (23, 55), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (29, 31), (29, 61), (35, 51), (39, 55), (40, 56), (41, 57), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 56), (49, 51), (49, 57), (50, 51), (50, 58), (52, 60), (53, 55), (53, 61), (54, 55), (54, 62)]
def r1sG : List Nat := [14, 15, 19, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 49, 50, 50, 52, 53, 53, 54, 54]
def r2sG : List Nat := [30, 31, 51, 30, 31, 55, 56, 57, 30, 58, 31, 59, 30, 60, 31, 61, 51, 55, 56, 57, 58, 59, 60, 61, 62, 63, 56, 51, 57, 51, 58, 60, 55, 61, 55, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [58390469615160, 31985514002462, 58373389039667]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffff0000ffc00fffc003fcffc3f83c2f03bc63330f3f31aabccb6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffaae4fffffffffad7fcffdbf83c2f53bd6b335f3f73aabccb6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_119
def pairsG : List (Nat × Nat) := [(19, 51), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (52, 116), (53, 55), (53, 117), (54, 55), (54, 118), (64, 96), (65, 97), (66, 98), (67, 99), (68, 100), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [19, 22, 23, 23, 32, 33, 34, 35, 35, 36, 37, 38, 39, 39, 48, 49, 49, 50, 50, 52, 53, 53, 54, 54, 64, 65, 66, 67, 68, 69, 70, 70, 71, 71, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [51, 86, 55, 87, 96, 97, 98, 51, 99, 100, 101, 102, 55, 103, 112, 51, 113, 51, 114, 116, 55, 117, 55, 118, 96, 97, 98, 99, 100, 101, 86, 102, 87, 103, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [78233220821856, 42980934574131, 78164767498326]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x50d24f2e
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff0000cc00cc00cc00cc00cc00cc00cc00ccff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0cc000000cc000000cc000000cc0000aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x267486
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xffc00ffc00f0f3ccc639cf00000fffff0f03f0f83e0e0f000c6000fccb2a31b5adfffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffd40ffd08f5f3ccd6b9cfaaebffffff5f53f0f83e0e5f140d6908fccb2a73b5adfffffad6f7a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 30), (14, 78), (22, 30), (22, 86), (24, 56), (26, 30), (26, 58), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106), (80, 112), (82, 86), (82, 114), (84, 86), (84, 92), (84, 116), (88, 92), (88, 120), (90, 94), (90, 122)]
def r1sG : List Nat := [12, 14, 14, 22, 22, 24, 26, 26, 28, 28, 28, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 80, 82, 82, 84, 84, 84, 88, 88, 90, 90]
def r2sG : List Nat := [76, 30, 78, 30, 86, 56, 30, 58, 30, 60, 92, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 98, 76, 100, 78, 86, 102, 76, 104, 78, 106, 112, 86, 114, 86, 92, 116, 92, 120, 94, 122]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [92548430051424, 99189154144312, 46566509136992, 77164290400332, 99154795061304, 59572376456248]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xfb022fceef1d8f74c9dcc0d14900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b555555555555555400000000000000000000000000000002aaaaaaaaaaaaaaad5555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282844444444444444444444444444444444
  | 0, 1 => 0x2a802a802a802a802a802a802a802a80005555000055550000555500005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4310966421086643207665432106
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
  | 0, 0 => 0xf1fc1878798e0fffff80000000000007fffffff000007ffff800ffc007f8007f8f03c0007f87e70e03e7878671fc1b39666650de
  | 0, 1 => 0xfc3fff807818003ff807ff807
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa1681878798a0fffffd5557c15000002aaa83eaa96a5fffffaa0ffc107faa87faf43ca2aff87ef5e97e7878675fc3b39666651de
  | 0, 1 => 0xbc35d5007810003ef80557805
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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
  | 6 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9d208be0aade52d5477c76deb606222843134806914e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 30), (14, 78), (15, 31), (15, 79), (19, 51), (22, 30), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (25, 57), (26, 30), (26, 58), (27, 31), (27, 59), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 101), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (50, 51), (50, 58), (50, 114), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 98), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 105), (74, 78), (74, 106), (75, 79), (75, 107), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123)]
def r1sG : List Nat := [12, 13, 14, 14, 15, 15, 19, 22, 22, 23, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 35, 36, 37, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 49, 50, 50, 50, 52, 52, 53, 53, 53, 54, 54, 54, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 74, 74, 75, 75, 80, 81, 82, 82, 83, 83, 84, 84, 84, 85, 85, 85, 88, 88, 89, 89, 90, 90, 91, 91]
def r2sG : List Nat := [76, 77, 30, 78, 31, 79, 51, 30, 86, 31, 55, 87, 56, 57, 30, 58, 31, 59, 30, 60, 92, 31, 61, 93, 96, 97, 98, 51, 99, 100, 101, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 51, 57, 113, 51, 58, 114, 60, 116, 55, 61, 117, 55, 62, 118, 96, 97, 98, 99, 76, 100, 77, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 105, 78, 106, 79, 107, 112, 113, 86, 114, 87, 115, 86, 92, 116, 87, 93, 117, 92, 120, 93, 121, 94, 122, 95, 123]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [93557761133654, 78233220821856, 31985514265630, 47671038862392, 99154106595680, 78268081922125, 99188362654520, 58373389039667, 25491827739678, 59499074500638, 58666390020147, 78267680569440, 92548346884960, 58666389364792, 78164902043734, 57295252954680, 77163774025548, 100258618433587, 99188366324576, 58468586638904, 78268100655180, 78298046029910, 78165002379350, 100257813115704, 31018641732408, 99189170987320, 93686513218400]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 1
  | 6 => 318
  | 7 => 1772
  | 8 => 975
  | 9 => 57
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2616c72a
  | 6, 0 => 0x3bdc90fc3bc6317b3a8344ec385faf29384c91563701c3713632757f360402143502832d34722c9b34446b4433711f333231ee4d319eea1e317ac3a5316b9a39302bd0f72ff112752ed01f892dd5c9662dcfa2bb2af0a848297fb6502917edf72839668027ca987d27524fb625a086ef259638ff242868b723a1f86a22ff32f421d8f0841fea604d1fd2b7cd1fbfa7491d6be70e1c3e38eb1898b6e0186a48c618514341182ff273180a07a117f6bf5a17d72e37177d525a14d380b112809aea1273cb66102d0aa50f303cf50cf95e9b0bf8020d0bc3fe380b3a1a510937657f08e7c17505b20abc0549c06c04ff16db03eb20ac02afa11d017a876f0037aeb9
  | 6, 1 => 0x6af726306ae96d6d6a708fe069d8401969628008674df7806726051766c3d65465920090650dcf4764fb8abb64fb4fce63ca26cc620ae0bd60909ba25fe4c5705fd164aa5f96fafa5e20d67f5dc526b45cf05e9a5bd298605b9114b05b64898c5b5bddee591270ca59113e0858b976ee57f368ff54916d7653ce98e551b9e6dd50fdfefe5016a4144fe1595f4fd41bfe4fa19f0e4eab4a874de981f44d5dc1f64b6f2da04a219f00464a36c445cb7996459642d44479f16c4456d299443bfc4143f3ec66432de64f428e3620408f186f4067eae4405ccce0400f026a3f45516a3ef57fee3e816c4d3e344ee33e2e2daa3d68660a3d2ad4bf3cf3df9e3c0e5eb4
  | 6, 2 => 0xa00ebe809fc2e4e29da0f08a9bda56029b912ddf9abcd2dd9aa5a5b09a706eee98e93bc6984294fa980b9fd997eea1a797ec637e9687e4ae949d582d918baf789150a60790edbfd490ccb4f08ea2c6d78e5145e68cf978fa8cdb9e198aea382c891c2c8f890e09fe885c050388238566881643ed87db557086c8799585b2876985b2849083ae5b998222a4ab813a184c801894327f142d067e59e26a7d70b6087c09354f79898feb7938e0d7792f912b789afcba7883a7497782534877794a07773488d276434fab75548abc7302176472eeee727198337a717522957145a1f37131eff77085f78e6f29979e6e3343176decd1786dbbdc706d0915d56ce433bb
  | 6, 3 => 0xcd15374bcc6d90d2cbfb5e32cb36d258ca90f517c9e61ce6c91e28f4c7870dcfc783e027c6f9422dc6e33a5cc5b1627fc4731d75c405e489c3bedc65c37d5164c3564d90c28603e3c20fbe94c1813e13c11ed75ac03980f3bf818b6bbf5b3aeebd829aa7bc230078bb431585bab47366b96108cfb85f9eb4b78e843bb7769a37b667e2cfb4aa0158b3d276a7b38c50ccb2f3673fb27d21f0b207a2b5b1c02771b113a808b0acc47ab0262ed9b00169feafe5ed07afa92db1aee1cf63ae63e354adf4fb33ad31bc10aa7230bca8301ef9a7fbe797a7e3fd93a79e3c7da5a863bda4a69190a48381f9a32f41dba2c654b6a155b542a0fa0577a092b4e6a02b8d43
  | 6, 4 => 0xff9aaaa2ff57df3bfec072e2feb34f33fe6ae497fdf334b8fc607739fc357b4afb6d40aafb280890f75f075bf5f808b8f4a8210ff4497d07f41d7484f3d42023f0cee823f0b0f64af0a51215ef4f9219ef4695beeded1784ec9d2fdbec3c05a8ebb4ec55eb9b40c6eaedb126eaa3b6c5ea0ff02be704dad0e508611de4f2dd2ae4c531f4e451d096e445ac0ee0e979afe0d5cf4ddf56d9e8df4548b4df216dffdecb4b77de5a7ae0dd0a9337dcb5818adc1e1a89db8f9b9fdb5b1482d9a51ffdd8de8b48d7d236f0d7167ccbd5f6cd18d5e8cc24d4a4528ad4475166d411ada9d3b52c54d12d4ba0cfcc1d97cfc79989cfb7ae9dcdebdbe4
  | 7, 0 => 0x98f4acd098a78780983d0930975d7d2095f58b0092077a60908571508ff05a508eebe4f08cc356508b20ca8089a90f10891d3ec0854b3340846faa1083bae34081f7bf4080ed28007dca6b807c1102c072f7f9a06f3af7a06e6a5af06d3b6a906d02214069ee059067b72fa0679547206702c4b065e0f15061aca100609641005f64e7405b0d54a05a204e905936841058c07d8056c0a58056536f8055d923e05566afd04e05b2604cf7e7604c274a2047e33be037b8987034829b803133342030285c302f6ee5302d6b59702af43b6024a68570231ddb8021f21580205049601dd0ad401adefc00186079701574ffd00e3454100957acb0037aeb900296a2e
  | 7, 1 => 0x13cca60e13c61a62139202bd13870ab21385109f13608136134d6fbe132087721295148f126ee6ee12373fbc122b4304122445001217d218120d0f3e11ded80711dcad8f11b5688e1184775f116af1411158592610e7060f1090d49310820ec2102d0aa51019c3b40fc21ad20f00e8f20efe9d130eeb83030eb85e880e6fa2b50e68cf550e1b05030e150fb00e0908ff0dffa8a60df55ab60dd33b290dcbec5d0dc3bf030d65691d0cd3c1610cc18da60c5d4fda0c51f0e90c4ff4620c451f2e0c33e2950bba4a710bb16cc90ba477470b54e87e0b4e86960ad0b24e0a8a9ccb0a899ff40a8682730a61ec200a3bd57e0a35e04f09e8b8d709e815d909ab03ee
  | 7, 2 => 0x1cda30641cd19f961cbc460c1caf01861ca7503e1c5e9a9f1c1b4f211c0c404f1bf5e1041bf17f6d1bbca6341bad57cd1baa94c31b637a221b61e0a31b5a390f1b5765041b2ad2121b248dd21b2429571b1e071b1ae187861ad7126d1a2c8aec19fe0bd519a7969619a372361960133a195e111b1958a0a71931313f19233267191fe157191b9f8b19011df918fa9369188ddd571874ded0182d10ee181c0ca317f36915175e0d31173fb097173e0bcc17219a4d17115e6916f6743716d19f1c166030cc165ad6cc163d2d17160187df15f327ca15ef054815c9631715a56327158ea45c154ba2b414dc0db01479277d14550642143cdd42140e205113f61b8c
  | 7, 3 => 0x268e3f46268b5817267a268c2650a4c8260d67ab2604191425f79ed725b64e9e25970400259602d125305469252081eb24fb646024f5ea6824a81ff224a7126b249ed59224974fb8248b05f62449b05c24032b8823e0a01d23daaaca231151c222fa8dcb22ee679722d2918722c9928a22776461226f8be622689d962203a0be21fd997521f97daf21833ea1216f51192140fd812109cec120de174e20d44a1520cdc9e520bf63c920b904b82095c482208cfc25208c4c272014f6c61ff503dc1fbfa7491fa8382e1ef403fe1ebb6f221e40051e1e22fe391e123e631df2154f1dc56f2a1dc012fd1db4c58e1d4a22ce1d3c2d0e1cfaceec1cf746f51cf51ab4
  | 7, 4 => 0x2f45eb3b2f3605002f1cdf502ee83a8a2ec005ad2ea2529b2e5488252e36f3962e2af0ab2e110d612de1a7bd2dcef4e22d475e712d0d35552d054bb12cf1b2a32ceadf432cc663a72c76e7bc2c6869772c5b01772c46766c2c3280dc2c0bc31d2bfd326e2bdfa4212bc41b672ba205482b91d9ab2b895bc02b4459db2af239c12abb391d2aba6c822aacedf72a6230c02a23f4e02a063f6b29ffda8d29e34875294ccd72293bf0c2290bafe228f4c9af28eb3d4b28e7344628d519c928b5cf0b28b5ac2028a985ec289969d02891e9e2284d8d95282aaa3b2823bbeb27ef95a927e6dd3527ca987d27a473212763609f275f683d275bfc032755dd07274327e3
  | 7, 5 => 0x381509df37ffac0337ccf3823786d8fd377d3bda37754f5e37737a393734ec3337235dc336f204e1367e9fd2367e6cc73652973f364a8554363e06d335d31eca35d2ac5935c8ed5935bce91335a1233635971c86359441ce35930a5e356879353547af68354007b035001e8d34d3c21a347ab70e34446b44343c0d4d33f4f10c33a88a1d33a2557d339a8ba2338cd1a7335a973e3315346132f7c6e732c06a0632bdc416328181fc327dfa0532385ea931d5f72f31d426d331d1db69315b24cc3154b12130f62e7f30e893b330d324b630cdbf4d30c1874830c0c03f3083e3a1307643023020404e300dcf042fe1a3912fbed3822fa1bc442f81dc8a2f4f3ae7
  | 7, 6 => 0x40b0f8cf4080d43740777f62406732c9405f465d401444b7400fab323ff1c1783fd7371e3f5170263f4384b93f0028873efcf6153ed3e4373e9e3d9f3e9ab4e33e9706b43e5784fc3e4b1ee13e43a00d3e1573a43e0eeced3dfd546b3df1af803dc122773d889c443d6d90453d45f12b3d41f7523d306db33cd24bcf3cca105d3cc33cfd3cabcc2d3c80d63f3c766e513c338dad3c24b81e3c1464d73bdc04213bc6ce883bac22e33b997b553b8dcaae3b8014423b24764f3af7f12a3ad32eb03a6769953a2e21c83a12801f3a0ea20039cae2fd39c5acda39c4b5a939c351b339886664395d73d23944da05392f8f263918c5e2390a1faa38e40d9c3878e26b
  | 7, 7 => 0x49dd75b749ceecd74991c11b496e2537494dc8ea491384b748e36a4a48e27d6448be5a614891a869484b38dc48471d16483e998a481ce815481a5d4d47fe851e47fa2491479ddf1847670017475c615a47554273472c79c2471a17ac46dbfe3246d50fe24616648d45d8022045b5c21a45901eb4459003fa45846e9c44c5664a44b67073449aec0f449786b144902830446036eb4412fe8644046dfa43beafb7437d31f94361a93f432f6783431a0059430dda2242b07a5d428bfec1428814b94286ca78427d6d00425cbab8424d1e514234e402422a4e4241f7fa2f41f4a30541ee1c4e41a383524183e57e41774a694128b85841108cbc40d0b94240cb0ceb
  | 7, 8 => 0x53387eaa5312a09a530a146a5302960f52ef5b5752ab43455288d817527fbf77523518725205269551fa356a51ea0e2251bceae6518a81b5517d032a5175d9c35171bdfd516870d55127d96850da0ef250d6549e508aa8df507e270f5044b8935025c54b4fd735c54f594f494f2366ae4f0b84d34ef179db4eec50ff4ec64ed34ebfaadc4e6f646e4e04f6154dd8066a4db453214dab52544d9dd3c94d9b1f0e4d974eeb4d8ff10f4cf7253d4cafc42b4ca95ac74c9e3ebe4c87408b4c37c6724c1372e34b8645984b4b224f4b4903c74b1ddb444b19bd6e4b0f9b704b01ae4b4afb74aa4ae07b7b4ad913654ac5b9a74ab6d73b4a80849f4a03ca2049f2ed70
  | 7, 9 => 0x5d1cc4d15cc5affb5cbb1baa5c8b7c2c5c6f7e7f5c69f2f15c631f915c5e68305c4bc5da5c09abb45bf34b495be1c1aa5bc1c96e5bbbe13e5ae63bb05abeb49d5ab8ede75a9addfb5a7aa1765a6aa0d55a5d21cb5a5679105a25d20559c7dc1a59571cb45883f03057efe95c57ba3e1f57896fd0572a366257105f8756d087e556cf2e8f56b5173b56ab2ee356996fef568b7174566de42456522feb5644c5d0563da6fe563011c756230bbf561afe2755e8acb955e5f96d559ae243556ef3b35517ad0b55170b405503964854edeb3854c5c3a154a67799549072755473a4ae546374ef5462dc16541e64175406d71e53c23a7953b74a9a538e8c5d533f520a
  | 7, 10 => 0x67429e44672ca39266fc8cd366c92d0466c3e85266b90421669c6e56669befb86689ded766028f3c65f834e665a3f96a65a0717364e4a61b648545f6647e4f7464067e8a64010962639973c263686534634816206307464163052a8962f5311d62f2ad8e62e9a1cf62b760136275014362551a0361dfb50661c4ca0961b8fef361b5560761824b9e618209996176ff936148733a610e0eaf6078bfb160601bda604d690f5ffa81675ff72cc25fe8db155fd8f5d75fd12aa25f57bf115f4173ee5f02e4255ea905645e84eea55e5e39bd5e4d2a625e248cf35e21f32a5e0501665ded0e415dbf7c615da43b845d85382e5d637a325d448e255d378f395d28b6d9
  | 7, 11 => 0x7116813770ff8aad70f0696570ec57cc70e66c6970abd6ca708d871c708c04e0705a60a2703e3a6a703d20ac70303bef7014f6926f41c2ea6edb41df6ece9a516e93a4626e6c0d696e3170506e0f47026e0aa3406df255666dd665b26dbcd8ca6cfe579d6cf638bd6cf5228b6cf2899a6c9e0db56c895a616c7422766c5f0b096c1d2efc6c15e9156b828e3b6b7f01cc6aef6af06ac05b686a9942516a5d6d8d69fc764669fa57be69d17f0b69ca81656931d89668fe19c468cee2c268c8312968b04f72683442a4681dfcc56810395f67f8662167dfa94067ba188f679e9220679d2e7c6792fae0678c0c9067886c8367828600675cdf6967501ccf67479495
  | 7, 12 => 0x7b3cfa317b35cfc17b32f8117b2246947b1a1ca07a8977857a5ea19079a8248379700894795538f87907e91678c7fc7178c3b678787729be785591a877e133107784e28e77794a07776d562d775abe127747599877353d2377210dc976f2570576edce1f76a18abe767f722f7671f94a766d0f6d76497d33763e5acb75f169c575d6697375ae762f75a999bc759330d27570a5497567283f74ffc07c74e94e5574a65cec73fad5ba73ed845973ec8ea573dedc4473b93c3b73a65ca773991b2e7387e253737b8eb1736e5d0673405c56731dec597318b35072b15712728ec54f7266aeab7228baab71f0a60171e9d2a171d4fb06719899b97186a607713c407e
  | 7, 13 => 0x841b593183fff40483f8cc0c83e9904a83af0ef98398e3328395fa12837178e8836a6438834dc4028327345183134f6282f8317e82c4879382a18ab2822613d18215a08081e2ca168159c9f08159c453812d36fe80b0623380761e00806c4422806297bd8028538a80199cab7fefb15a7fcbd2357f9565377ec7e80d7ebd748f7e9994d17e7800a17e4e4bd47e3fe02a7e3c34dc7e36f1407e0913087df9ddbe7de4305f7d9d1b4f7d6c15fc7d6aa5977d58310d7d4e079d7d475ee27d2cd0197d172f8c7d0e86b97cea88a37caa47f77ca9f5047c98be587c674eb07c5a822b7c049b887bfd909a7bf58cb67bce67de7ba40c627b6994847b4e4f277b4e07a0
  | 7, 14 => 0x8e3dd48c8e24fbd48e1497698e0f87228e0a9d458deb1aab8de891008d93fd858d5841f38d4c72af8d44168d8d40570f8d32f1478d20592c8cfaeb948cafb00e8c95051f8c3df0498c0fcc978bf404708b7c6a1c8b41456d8b2c5d868b25766d8ac96ee18ab372f48a89fb078a4cadd089e8d54489da4aa789b4ce248972a0688951777289260e2889253d29890870db88de689b88d88a2d88856b3a8882b637880cee8687ef607b87e2d2c087c77d8587c5dd0987af6dbb878029b28761a369875cc5a7875bae16873df436872c744a86e56b87864bb01b864a57048611d7678550838c8533706884b0128484a63bd9848f9194847892e4845a7d6584554d61
  | 7, 15 => 0x9886f9ef98342db3981e022997b27a7e979656a29758876c9757991a97537459974c7aef97457b0a97332a1497047a5c96ffd3bf96ec295d96cecf1f96c8486896c5f825965f42d896416d5295f7641a95e0fb97957fab21957ad5039531e0ab94e1a58794d7cd7594c26a9994640375944b299c93da54a193cbe0d293c53f13938157f1937ebed893646bf092cbdb9a92c9a7e9926ace639267466c926503fb9221ab1091bbdcff91bb27d091942c409162ab09913362cd9113a2ba9110daea90faa97290e931e490e37b6190e33b3890864efd90243caa9021a2cd8fd751e68f9568fc8f212ce38f156fc48f0e14ce8ec594d28eb24bdd8e8f31768e7b2473
  | 7, 16 => 0xa0df5038a0c6f477a0b45952a0801229a07618059fdbda659f73db939f41bdb99f2cd1209f25729f9ef5815a9ee672889ee33ce79ea443139e8aa9979e5494c79e4b06549e1e2fe69e176ecb9dfff9319dede79d9de7e4dc9dbd96649d8b78239d56dcac9d1ccf2c9d1992669d12b76f9cc42ee09c89ed749c780b329c5450049bf3f6df9be8896a9b956f4a9b7673659b69b2ca9b680f909b2c04f29abc16a09ab5ef7f9ab2a5309a9081629a552cae9a3e72399a383f6a9a2705429a1f04419a1ae87b9a06c13999e6ba9599be6726999ffc319995b958999572f69971b2cb996acc79996a544a995eda8299599e19993a630598dcbe0e98d1cf5498c009e3
  | 7, 17 => 0xa9e05fcaa9862eeba966df96a954f54ba92d13a9a90571e8a8c8c70fa8b2df49a830697da825fb50a818a017a7fa5f1ba7dcc229a7504c7ea6d67604a6c37a86a6971700a664adcfa6572f44a641fffca5ecd2b1a5ea3998a5bae45ca58a00bea54b9c4ea52e01a8a5131d6fa50c4a0fa4d3afe8a4cde5cda48ac15ca48755a1a474ba55a454e127a40dcb03a401d783a3f43a8ba3cd6544a399d6f6a38b0130a37e9414a378b4b9a359989fa31ddd0da3120dc9a3115b7ca2d4b0bba2d128c4a2c013dda2754b28a2332987a21bb82fa209c314a20951b7a1f1abc9a1d567b1a1d49452a1c4a359a1b19ad6a17419bfa16f16eaa16d31e5a12ecd69a12d1aae
  | 7, 18 => 0xb374fb76b30ac071b2e488ceb2df2d80b219a7b7b2050e1db1ea7882b1d7143db1c24a7fb15b0a64b12eba5eb11e3baab11c225ab0b93c27b06b73f1b061f5bdaff5525cafdf39f1afc067caafb28417afa095e0af9c5338af750a15af5c0aa0af52cb6aaf44ccefaf24759caeb1f0d4aea2c1f7aea20834ae556f7fae46bcf3ae34a141ae1cc239adc0bf04ad97e07ead977fb2ad94f1f2ad9295d5ad87244fad3a037dad121609acef2883aca355a0ac9d4b7eac8c4250ac5bd2c7ac523555ac1fcc24ac1622fbac124d99abdc731bab739c09ab6b9f0dab6989a8ab1c4cb0ab0462acaa9420a4aa8805b3aa5056b2aa1d5a1ca9f31830a9efc862a9e134e3
  | 7, 19 => 0xbc62989dbc21c0afbc1730b5bbe8989fbbc40b66bba7e2a8bb70eca8bb6cec2dbb4a70cabb3b416bbb3418a8bb1884c3bad1e529bac6341ebabe8c3aba7e2584b99e9bd5b9509c4ab94cd0e8b9375b9fb9279b05b9084571b8c5fb2db89a4bd5b8980e8cb88b3d03b87d3650b86da8c8b846c6edb7f81430b7e080c4b7c8b347b7a1f54db754e947b739b4d9b72f2cf1b7071ed1b6f86a00b6b254fab613cc58b5cf45d4b5b104b2b59d8709b57cd63cb57b861fb56e394bb55bb435b5582c3eb552ebcbb54488cab530286ab51290e2b50de9bfb50cda0bb50a61c8b4ccb289b4bc61d8b4ac0da2b4963ff4b45d2689b4098ec8b3e83fc9b3dd09e5b3ac33e9
  | 7, 20 => 0xc4b8d431c4852277c4731d75c465a25dc45e17b7c43be9b6c438ab07c42598aac4104d41c403ad38c3e25d53c3a8c66bc3a53f24c359e60cc35774aec33ed08dc3378b52c3246cf4c2c98d13c2c02331c27ba007c22a08b0c21db6f2c20441b4c1ef4465c1dcdf04c1af5cdcc19019f2c18604b2c17df125c179a459c16ce0f6c1609695c1275bc5c1141562c0f75b16c0e47d7ec0ad0e6bc0a2ffc0c057779fc047c27ec041c7febffe1095bfdddbd3bf58a440bf4c849dbf42b562bf198673bedce13abec49acdbe86551cbe47eddbbe2a8c2bbdde2517bdd6c696bdbffa35bda6d551bd91c566bd816734bd6fdd6cbd339cbebd0e6ebebce877c6bcc831c9
  | 7, 21 => 0xce135fd6cded8847cdbe22e3cda62531cd8e717ccd88a925cd679067cd12cf75cc88d239cc7f1d10cc478247cc34ea2ccb9fec7acb735301cb4a570dcb385833cb214f4fcb03894ccad384d9cad1201bcac3a190caa44540ca468591ca413250ca0183f6c9f7080bc9e741a6c9e5c2adc9e3a425c9bb2ccdc97b1a82c973b3c3c963e4c0c952a32ec945605bc91b24fdc8df6f7dc8c49cb4c8844109c83d4718c80901c9c8064942c7f61b65c7846e85c77d6521c6e5d93ac6e1bd74c6b2796bc67ed741c646d81fc63c9663c639282cc616139fc5fce653c5f95e5cc5d9fc4ec5cbca26c5bb06c0c5baed76c5b4b80ac56630fac5469705c537b917c5186684
  | 7, 22 => 0xd68ad725d65b3f0fd633f60ad6076318d600ba5dd5e8cc24d5a9bdf7d53e2f9dd52c3a82d511be73d4ff49d5d4f3ebffd46a1c4fd44bf036d4467142d4309aa7d40d082cd3e51f19d3dcf19fd3bf3db6d3b13f3bd382411ed30e7a80d2c617f7d275bea4d240b5b8d202a09cd1f00881d1d9f268d1d9204fd1d31f08d1b12bfdd1a4b4c8d17678aed16d7dc2d14ba1afd144a0a0d140a754d0f9b3c2d0e8f49cd0cfb8d0d0a2f2ecd082c6b3d07a79c9d0563805d02fd559d02833bacfe00e55cfcce651cf8fac33cf38cdaacf1008b0cf007eb0cefdb9a1cefcf6b9ced644e2ceb75b5dce860bb7ce80a2d6ce6cd0a9ce30afc8ce2a00c4ce2061b1ce143b7d
  | 7, 23 => 0xe0cf0ae9e02ea024e02af850e0119ff1df6afa58df12aa53df0df2f6deea97d0de9521c5de8e167bde8dc344de7b799bde5dd1ffde50faa1de02e232ddf25f6fdde397fcdde30552dda7b50cdd749ccbdd5f9754dd4c2fc8dd4a099fdd455094dd0fc000dcae06e2dc9f5b07dc7b0814dc420a23dc3e8f5edc33cd8bdc27e956dbf23e19dbef145fdbc2816ddbbbd8b2db5ce44bdb33a2eadb2d4183db264698dae8fa02dadd5fa0da576289da4d867dda1b7230d9ec8cf9d9c529f5d9b69e25d969bdaed95954fbd92f797bd8fdc39bd8c02ba6d8726130d84cc917d82b1f97d7eadbc7d7bedce9d74fbb92d74b9fccd73385e9d72631afd7244ef1d6ecf6df
  | 7, 24 => 0xe7e1bd1ee7d97a98e7c77049e7b8b762e7ab29c5e798ba22e7911db5e776c717e74ea068e744fa7de73c13c8e6cb2dc4e6cadd8ae69d1a69e65905a8e64b1501e6422b07e5eb0704e5d3c32de5cf861ae5a4353ce592816be563cd62e4e67999e4ae3a4ae49d734ee485ba91e4603d67e44dda14e43e99c8e43165f4e41e57c3e3fe676ce3e840e8e3e5fccbe3e02e5be3d9d697e37f4679e36fac04e3540c96e31ab5a9e2e25028e2e1055ee2acace3e29b2344e27107e0e26e299fe25b2778e2443485e243d4c0e23d0160e2326e0de2269ec9e21090ece1fd57a2e1d46842e19b7a2ce18d4dece17ae10ae17adff9e154300ae13de105e0f8803fe0e9f8b1
  | 7, 25 => 0xf0a51215f0a15c78f0970b03f06f9b64f043c8f6f042d506efeb3a30efcfb7edef7bc3b0ef57b508ef189e53ef03871eeefdf988eee42dfdee936416ee5c41c7edb5ee6dedb1d2a7eda63b9ded853575ed828e9eed7f06a7ed73e364ecdf4bdaecd6a87fecd489f7ec86bf81ec7bd2e2ec649995ec26a709ec25c5f2ec1a67ddec1a5c24ec0c0acfebba85faeba62559eb9028f0eb881cc9eb85c85feb7c9501eb7a9e3eeb0ec2d4ead1ba51eaa59ab9ea2a57a9e9f30323e9d6bf0ce9d2a346e9a35f3de99c96b3e988f496e984d8d0e9615dc4e9608915e8d49d57e8bd45f0e8a85c02e8a59ddce84f7ceae82947f4e81538b7e7ff7344e7f61a17e7ed8c62
  | 7, 26 => 0xf905cab7f8e4b3acf8b68fc1f8aa079bf87c35dcf874c9fbf87247fdf86e9ce7f8652d4af8633169f8452433f8029c7af7b43823f7aedcd5f79fce03f783f96ff719cb24f70c3badf6be1b59f6819ca5f64e45d9f62f1631f62ab9b9f5c805f0f55daa45f53c2b1cf4dc82a0f4d3bca8f4cad83af4c93604f4c404daf4b04334f4959a9af494a606f48dc47df47d0dc4f4763a64f4683be9f44aa8f3f447d024f43bbc7df42637cef4216b0bf3f424f1f3e928d1f3e65ab9f3c5772ef3c09ea2f3a93316f342bbfbf3412ecff30a39aef2f19ae5f2967310f264f621f2348f6af21c923ff1ff58a8f1f919cef1e1c55ef1965e2af14bf770f0b3f493f0b3b958
  | 7, 27 => 0xffcb5020ffa1947eff8e117aff58e65fff54216aff3a73d5fe204b9ffe172c6afdf39789fdc22a3efd9c6aa0fd8d0b63fd75bc15fd5aec58fd576461fd43a37cfd1ec5d8fcd48b35fc86c718fc84f220fc6db308fc5978d2fc4a3acdfc357b4afc09642efbcc198dfbb3eaeffb9fd784fb6d0003fb0291e7faa06856fa82cad5fa77f12afa73d564fa6d2ca9fa0eb0fffa0434e2f9dc8960f9b23920f9a96a0df97bbcf7f9573119f91d2114f90d2aac
  | 8, 0 => 0x12afea60127e084312621fea120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc10cf47f7100ddd37100673930fd78a7a0ebf39420e6e27760e0815b50dc84fe20dadfa5a0d82bce40d7d6c860ce9471e0ce1d5850c96cc030c5d09e50c51f0e90c3965cf0bfe0a830b907baf0b0609310adca4e30a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d108cc356507db97c807d6e69c072f7f9a0703f3cf06e1b52406d3b6a90630f1ee05dedabf052a6dd704e2615e04c063540449746d03c5ab72039fa6b5030b9f2e030285c302c61e3b029f3d0302794b78021425eb01dbcf0801701e9d0149a9e5011ae94c00274461001a2430
  | 8, 1 => 0x23c3d3e622a83ace227957f722643afd224ab55921fceae321d1e5fa21b11340211ed87820d44a15209f67772073dbac1f5f298b1f598dcd1e7a9e281e52e8751dedaf2f1da0ad9c1d29cf891cf51ab41cb620801ca7503e1c8ec7671c726da01c4397801bfa5e071bcad3701b7a5e6c1b5837d81b5611741b37b0251b2c93f61b23c1681afe2ed51ac0a6871a69146e1a512f1a19cec221191da05119056fde18f6971718d249fc188644d018275124182316f117d0b1b817beeb92168f19c115ecdf7b1526407d14e4c63814d87607149d587813f1825713e03d4013d5d67113b9b29913b0aa6913a62290139e092c1398ef5013741cbf134d6fbe13172ba7
  | 8, 2 => 0x32624d2e326090e2321af5983209bee431e4c1ee316461b030f8a76830ef0df930be633530bd70413061e1e02fb4642a2efa42272ee480802ecb0af82e8161812e5ad0f42e4ff8b42e33970b2dc2dfc42d964cd22d8fa4172d85324f2d5db3a82d3767d92cfa0dc62cb507312c54b4db2c07c3d52b7606152b1fd4852adb030f2ad6a3842a92cbe42a4383fa2a23fcd82a134ad929cf964b299e18fb2946da27292cd5a028e43b1e28d33cda28c93b4a285ea28a27fb74ab27b71d742770017726c7b7642651bd6226404a90263c19f42629e4ba2617efd52603f20d25c7729b25b8ea7e25050bbd24b7414724adcced24582c842456a36323d66c0123d4433c
  | 8, 3 => 0x423aaae84210a9cf41bedf38416b83fa41579f7d412b806d4129e34b411db98440fbaa5140c24e1740bb7374404bf1993fa2db913f6bf1183f565a033f4c73e93f3c68383f22939f3ee651823ed3e4373eb9d19d3ea9d6383e95daab3e70b6583e26646d3d6ce5633d5b38783d4090303ceb48163bef7fd43b860e3b3b7a38d33b772aa23b6409d33b20111c3ac240543a5d6d8d39fd135939c157c7394fb8b4392c4c5d3918c5e238bf936638b598033878e26b379bce5137839df33758d8c13740a3f836c21e2336703f8936650291360b263135d682b235a63ddb351f28e734ee810e346eef693464a5e4342ef2dd3415ef4933fa8a6f3380ffa7333debc0
  | 8, 4 => 0x546374ef53af9a6d536d36bc52f4ce4052c743405288adbf520cb61851e8ca4851b693ab51755fe35169f3c24ff417044fd860234fb656414f47666b4f402cf04f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d4d1ae64d1f0d0a4d0926484c976bcf4c197ce34beff0934bb054c54b7de2204b4f885c4b1a6c944a80849f4a3e124249e3d24e4982a83a48f2133348c49ed04881287347fe851e47aa8650479eb2bf4750e8494747e7a84729fcca4719203d46a7880d46a00c7e467d24f3462e36a1460f732745c7f056455186bb454ab35b451c491b44fac76444cc331244a1f91244542e9c44474d2343b590c34328eb01431145a4
  | 8, 5 => 0x65386bc5650d018564f452d764981988648b31c7640b0b2163e72fb76388f31c62e4a824629d57ab6256236e623d59bb61da8d7c61c4ca0961aab76f6176ff93616e6cfb615cecf961437d3a6123ef4760de9ed75fe8db155faa0f485f9c88fb5f42f66a5ed814615ec4e5225e9179445e76f40d5e46c38d5e2929975e10b92b5df314645d85382e5d2be6265d2578a05d2251fb5d220a4f5cf92bd15ccd19515c6f44e05c5e68305c09abb45bc117205bbbe13e5b75e7395b104e755abc8ed05a85d80d5a659f515a3189ca59e3bf5458afec955843cc14583a9aa15759a0dd57273c3756f6dacc56cab36255802c59555817c955432b30551bf51d54faa4b6
  | 8, 6 => 0x73c806ee739aba4d737e3fee72f0848b72de8bd97265fc27724be98d723112c271e3484c712eded371246430709f29e0709007b36fefbffa6fe334a96f18262b6efb5b9c6ece9a516e9f6f316def1a866ddf9bf86ddf391b6dd35ccc6dc9ac696d7021b16d0443e06ccba2d86caaddd26ca5b7746c7230226c6fb5386c3fb0cc6c2af9786be59fe46bdfc9916bc50eb06ba28d866b6945db6aef6af06ad2bbe86aad1ab56a9ca6ba6a08f33d69f4777369a020e96990f250698745fb697b9b7e694327da68cac957686b79bd6810f87c67fd978d67c38335679d2e7c66a83bea66a00faf668492776633c4bb65ac0cb865a3f96a65a071736589e6d0655ad617
  | 8, 7 => 0x80761e008059a2528028538a7eb1fcf27e66cd0b7e64327c7e439ce07e3c34dc7e29b6107e29734e7dd906fd7dbe67387cc8d37b7cc55b347c6652a27c64df8a7c35fc257be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47adff66a7a8977857a7d51517a72d5957a71b01c7a5260d57a4f05177a4a86af79fe75a079fcbc3979f7875079eed83c79eac4a479925e63796de2c7789c2ad6781bbe887761408c771805597703944876f5200b768099a47610422375df2cbd75ae762f75a3384475846a72757c98e975799391756a51b374a65cec744b2fc67433b9e7742490e173f2d57473ed845973d65445
  | 8, 8 => 0x924c0e4492251e7692239134916cbbed913ca0a89117501e90f3b9b090bb5efa90a7af9c9016997d8f7e85b78f532f108f15c2b78f07ff298f0439188ea617348e8a72468d8d8c8c8d3fc2168cf9d90f8cf5db518ca426748ca131358bf9ac1f8bf8ef468bd5dd3d8b46ae338b313f378af104c38aebb8cd8abc432d8a80765f8a59084f8a4cadd08a2c30a9896abc1d891d8b7389162207890870db887fc3178836d17687eccaff878f7c00873abcfc873a7812869920c38679d8ee863e8dca862c0e7885e9baae85096e7584a4eb098494356b845f52cd84554d618379858d834f78638319792382d244e082912c5381825f16814eb24380f8674380bf2f29
  | 8, 9 => 0xa0df5038a0cdf1f5a0580e3aa01ea3699fe86e8d9fdffdca9fb759849fabd1cf9f7083209f665d639eb37de09e6b37349ddc40279d9b0b2d9d99e6009d7dd3be9d5b548d9d4346a79d1eedb49d1ccf2c9cf57c319cacdeca9c702a6a9c5450049af4a6149ac5a49b9a6434249a24df759a1f04419a1ae87b99f3538199eba47299e605dd99d191d89917c93398ede31198a02c33988a940b9856c76d98183d3a980b978697ac1cb9976cea5a971b78fa971b0b0c971576b396c7ac3d96bfd52d969dce7696598bf095dafd759579d74f95244d06943c37c09430861d942285489403e07a93ef512a936e5d7d92e0a5cc92b76c1d9292db56925f47ca92586433
  | 8, 10 => 0xb38bd90ab36f1e86b34acaf8b3294770b30751c1b3030af2b2eae545b2b08fa7b2716118b1ce4cccb12b8a76b0def860b0ba412eafe6373aaf3dcd76ae5f719fae13f666adeac070ade478c5adb40031ad59fbe6ac928002ac905a35ac857047ac6a2aeaac4113c9ac0707d9abb93d63aba938e9aba80171aba72f48ab5143c1aaab0016aa83b7faaa57ed2baa3c91dea9dcb0daa9c4022ca9a9ef92a9167427a90a9eb1a8adeb37a7b45779a787170ba7325707a6c36e48a69ea38aa6762c30a641cd3da6132c8fa5979a20a5131d6fa50c4a0fa4dddfcfa4219285a408e3d7a3bc95ada381d7eaa2dc573ea230c1eda22ad984a1f93924a12d1aaea1227608
  | 8, 11 => 0xc520b378c50d2899c4fea445c4d96a24c4c3a943c4852277c3c94e1ec3a8c66bc397ce49c35c2706c31a71ffc2e1d632c267a10bc25b793ec24a4dcbc249bed2c1d0a481c1c7c6d9c188a4c0c0b1d38bc0277fcec01f313fbffa6377bf05185fbf043721bea0b357be91cc00be9151c1be47eddbbe3cff8dbdadf2e6bd29a123bd0b56b6bceb6dddbc99bf6dbc61b383baf6b536bad1e529ba9d028bba841ad7ba7e2584ba6412eaba5dd02cba304ae5b9a9397fb95728e1b94a71c2b917cd8fb8fca74cb8a6039ab89cf869b7f3667ab777c4cfb7304f88b6e81122b6d8d75bb6cc9902b6b87180b6ad522db68da774b5f3d32ab54ee1f2b4c678f3b398956e
  | 8, 12 => 0xd7575791d74a8cf3d744e4e4d7244ef1d7202886d64c5e49d5a17579d57b2f68d56e1b5dd56a2110d553ab03d54d50f2d53e2f9dd513ef94d4f91132d4e71ac7d46d5c29d4289873d4029aa7d3e96be5d3261dd9d303e22ad170931fd134612bd0a58c92d0a04b2ccf7e006acf1e1ca8ce791111cdd866edcd94c6eecd75390ecd3d5fe9ccaea0ebcc5e2bf6cb9ed109cb61fcc4cb56f0a8cb510693cb4a5d35cb10881bcb078035caea6e3dcaa8a944ca6f605dca247a61c9eba3e0c9dc7472c9819739c963e4c0c95ae30ec954b4f9c949d226c88e04d1c8755623c8056c20c78ef939c749d4ecc6b13515c666052ec6160ec4c5c05a0ac5abd254c56e85b2
  | 8, 13 => 0xeb693e5bea5ac554e9c11186e9b0e5b2e955a311e945017fe92c52d1e81538b7e7b46f4be7a23e5ee7919837e65117a9e646e807e642a797e6351d4ae61bc707e60659a2e605e7c2e5b3348ae5439b84e5427ecae4ee52bee48b24f7e43e99c8e3db6be9e27ec387e2699555e231d891e1e9a166e19a597ce1693461e06c94e1e0119ff1dffc3c88dff6d8e6dfae7212df7e4a35df632782df333469df3041e7deea97d0ded08536ddcd7784dd836026dd2676c2dcdb46dbdcae7700dc400327dc27e956db9cc1d4db22e5a3db1011a3dadfddefda3bba91d9d7a6ccd9d02d79d980a4dad9572f2ed953f517d92f797bd909a4cbd8bf007fd8a058a1d76b586d
  | 8, 14 => 0xfd3f6a72fcfd74c7fc53be82fc519ce6fc481500fbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2fb28c0b0faea3f8cfa7fc083fa3b72c5fa0434e2f9eda84ff98187cef889789af80e543ff7705476f5fca222f5d284e5f589f083f54c801ef52ca743f50052a3f4ea3e47f4d26aa8f4a87c20f498f3c6f43ab31cf406f4ecf3c5772ef2d80fa1f2355aabf1b3c92ff1714c2bf1551f9cf1009c85f0fd7c3cf0fa02bdf0f93e04f0c94cbff0af7675f09d6ea6f09436ceefced22eefbf048eef8f5aa1ef56e089ef463ff4eee682d4ee9ef714ee936416ee5db8d9ee573222ee4e9137ee18f3a5ed4cb68cec02065cebba85faeb9a0147eb94363ceb6e52df
  | 8, 15 => 0xffa1947eff8781e4ff6babe3ff59cf87ff1600c5feb4916afea82cddfe2600bafe1aa226fe02d276fdf39789fde618fefdcbb131fdae81a5fd6648a9
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faaa179779a11191f490a7af9c904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e51755fe34d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f00000000000000000ffffffff00000000ffaa000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc0000cccc0000cccc0000cccc0000ffffffffffffffff0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccfffffffffffff0f00000000000000000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffff0000ffaa0000ffaa00000000000000000000ffffffffffffffffcccccccccccccccccc88cc88cc88cc88ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8ffff0000ffff0000ff880000ff880000ffffffff00000000ffffcccc00000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f000aaaaaa00aaaaaa00aaaaaa00aaaaaa00ffff0000f0f00000ffff0000f0f00000
  | 0, 3 => 0x88888888888888888888888888888888f0f0f0f000000000f0f0f0f000000000ffffffff00000000ffaaffaa00000000f0f0f0f0f0f0f0f0f000f000f000f000ff00ff00f000f000ff00ff00f000f0000000ffff0f0fffff0000ffff0f0fffffffff0000cccc0000ffff0000cccc0000cccccccccccccccc8888888888888888
  | 0, 4 => 0xfffffffff0f0f0f0ff00ff00f000f000ff00ff00ff00ff000000000000000000ffffff00ffffff00aaaaaa00aaaaaa00000000000f0f0f0fffffffffffffffff88888888cccccccc88888888cccccccc00ff00ff00ff00ff00ff00ff00ff00ff00000000ffffffff00000000ffffffffff00ff00ff00ff00ff000000ff000000
  | 0, 5 => 0xcc88cc88cc88cc88cc88cc88cc88cc88ffaa0000ff000000ffaa0000ff000000ffcc0000ffcc0000ffcc0000ffcc0000ffaaffaaff00ff00ffaaffaaff00ff00fca8fca8fca8fca8fca8fca8fca8fca8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffaa0000ffaa0000ffaa0000ffaa0000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 6 => 0xffff0000ffff0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c8c8c8c8c8c8c8c8c888c888c888c888fffffffff0f0f0f0fffffffff0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff00000000ffff000000000000cccccccccccc0000cccccccccccc0000cccc0000c0c00000cccc0000c0c00000
  | 0, 7 => 0x5555555555555555555555555555555500ff00ff0fff0fff00ff00ff0fff0fff3333ffff3333ffff3333ffff3333ffffff00f000f000f000ff00f000f000f000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c033333333333333333333333333333333ff00ff00ff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00aa00ff00aa00
  | 0, 8 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000ccccccccccccccccccccccccc0c0c0c0f0c0f000f0c0f000f0c0f000f0c0f000aaaa0000a0a00000aaaa0000a0a00000ffaaffaaffaaffaaffaa0000ffaa0000ffaacc88ffaacc88ffaacc88ffaacc88f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 9 => 0xf0f00000f0f00000f0f00000f0f00000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffffffaa0000ffaa0000ffff0000ffff00000000000000000000ffff0000ffff00000000ffff0000ffffaaaaaaaa00000000aaaa000000000000
  | 0, 10 => 0xffff0000ffff0055ffff0055ffff88888888cccc888888888888cccc8888ffaaffaaffaaffaaffaaffaaffaaffaaffccffccf0c0f0c0ffccffccf0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00f888f888f888f888f888f888f888f888ff888888ff888888ff888888ff888888ff00f000ff00f000ff00f000ff00f000
  | 0, 11 => 0xffff0000ffff0000ffaa0000ff000000fffffffff0f0f0f0fffff0f0f0f0f0f088888888808080808888888880808080ff00ff00fc00fc00ff00ff00fc00fc00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f0000ffff0000ffff0000ffff0000ffffaaaaaaaaaaaaaaaa8888888888888888cccccc00cccccc00cccccc00cccccc00
  | 0, 12 => 0x88880000888800008888000088880000aaaaaaaaaaaaaaaaaaaa0000aaaa0000f00ff00ff00ff00ff00ff00ff00ff00fffffffffffffffffff00ff00ff00ff00ffccff00ffccff00cccc0000cccc0000f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0aaaaaaaa00000000aaaaaaaa00000000ffff0000ffff0000ffff0000f0f00000
  | 0, 13 => 0xffff0000fff00000ffff0000fff00000ff00ff00ff00ff00cc00cc00cc00cc00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ff880000ff880000ff880000ff880000ffcc0000cccc0000ffcc0000cccc0000ffee0000ffee0000ffee0000ffee0000f8f8f8f8f8f8f8f8888888888888888800ff00ff00ff00ff00ffffff00ffffff
  | 0, 14 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0cccc0000cccc0000cc880000cc880000aaaa0000aaaa0000aaaa0000aaaa0000fffffffff0f0f0f0ffff0000f0f00000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00ff00ff00ff00ff00cc00ff00cc00
  | 0, 15 => 0xaaaaaaaa0f0f0f0faaaaaaaa0f0f0f0fff88ff88ff00ff00ff88ff88ff00ff00fffffffff0f0f0f0aaaaaaaaa0a0a0a000000000ffffffff0000ffffffffffffffffff00f0f0f000ffffff00f0f0f000fff00000fff00000fff00000fff00000f000f000f000f000f000f000f000f000cccc3333cccc3333cccc3333cccc3333
  | 1, 0 => 0xf0f0f0f000000000f0f0f0f0fffffffff0f0f0f0ffaaffaaf0a0f0a0fffa0000fffa0000fffa0000fffa0000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffaaff00ffaaff00ffaaff00ffaaff00cccc8888cccc8888cccc8888cccc8888f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 1, 1 => 0xffffffffffffffff8888000088880000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffff00000000cccccccc00000000fafafafaf0f0f0f0faaafaaaf000f000fffffffff0f0f0f0ccccccccc0c0c0c0cccccccccccccccc0000000000000000ff88ff88ff88ff88ff88ff88ff88ff8888888888c8c8c8c888888888c8c8c8c8
  | 1, 2 => 0xfffffffffff0fff00000000000000000ffffff00f0f0f000ffff0000f0f00000ff00ff00ff00ff0000ff00ff00ff00ffaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ffaaffaafaaafaaaffaaffaafaaafaaacccccccccccccccc3333333333333333f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0c0aa88aa88aa88aa888888888888888888
  | 1, 3 => 0xffffffffffffffffff000000ff000000ccccccccccccccccc8c8c8c8c8c8c8c877777777333333337777777733333333ff00f000ff00f000ff000000ff000000cccccccc33333333cccccccc33333333aa88aa88aa88aa88aa88aa88aa88aa88ffaaffaaffaaffaaffaaaaaaffaaaaaafffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 4 => 0x8888ffff8888ffff8888ffff8888ffffffaaffaaf0a0f0a0ffaaffaaf0a0f0a0ffcc0000ffcc0000ff880000ff880000cccccc88cccccc88cccccc88cccccc88f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f333333333f3f3f3f333333333f3f3f3ffffffffffcfcfcfc0000000000000000ccccccccccc0ccc0ccccccccccc0ccc0
  | 1, 5 => 0xffffffffffffffff8888888888888888ffee0000ffee0000ffaa0000ffaa0000ff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a00055ffff0055ffff0055ffff0055ffffff88ff00ff88ff00ff88ff00ff88ff00ffffffff0000000000000000ffffffff
  | 1, 6 => 0xffff0000c0c00000ffff0000c0c00000ffffff00ffffff00ffaaff00ffaaff0088880000cccc000088880000cccc0000ffccffccf0c0f0c0ccccccccc0c0c0c0fffa0000fffa0000ffaa0000ffaa00000033ffff3333ffff0033ffff3333ffffff00ff00ff00ff00ff00ff00f000f0000000ffff3333ffff0000ffff3333ffff
  | 1, 7 => 0xffffffff000000000000000000000000fff0fff0f0f0f0f0fff0fff0f0f0f0f0ffff8888ffff88888888888888888888ffffffff0f0f0f0fffffffff0f0f0f0fffccffccffccffcccccccccccccccccc00000000000000000055005500550055fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000
  | 1, 8 => 0xff00ff00ff0fff0fff00ff00ff0fff0f000000000f0f0f0f000000000f0f0f0ffffffffff0f0f0f0fafafafaf0f0f0f00000ff000000ff000000ff000000ff00ccccffffccccffffccccffffccccffff00000000000000005555555555555555ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffffffffff00000000
  | 1, 9 => 0xffffff00ffffff00ffffff00ffffff00ccccffccccccffccccccffccccccffccfaaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000ffff4444444444444444444444444444444400aa00aa00aa00aa00aa00aa00aa00aafff0fff0fff0fff0fff0fff0fff0fff0aaaaffffaaaaffffaaaaffffaaaaffff
  | 1, 10 => 0x333333333333000033333333333300000033ffff0033ffff0033ffff0033fffff0f0f0f0f0f0f000f0f0f0f0f0f0f000ffaaffaaffaaffaaaaaaaaaaaaaaaaaafffafffaf0f0f0f0fffafffaf0f0f0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffffffffffffff0000ffff0000aaaaaaaaafafafafaaaaaaaaafafafaf
  | 1, 11 => 0xffff0000fafa0000ffff0000fafa00000000ffff0000cccc0000ffff0000cccc0000000000000000fffffffff0f0f0f0ffaaffaaffaaffaacc88cc88cc88cc888888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffffffffffff0000ffff0000ffff0000cccccccccccc0000cccc0000cccc0000
  | 1, 12 => 0xaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0affffff00ffffff00ffff0000ffff0000ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffaaffaaffaaffaafaaafaaafaaafaaafaaafaaafaaafaaaffcc0000ffcc0000cccc0000cccc0000bbbb0000bbbb0000bbbb0000bbbb0000ffffffff00000000ff00ff0000000000
  | 1, 13 => 0xffccff00ffccff00ffccff00ffccff00ffffaaaaffffaaaaaaaaaaaaaaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0cccccccccccccccccccc0000cccc0000fffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaffffffffaaaaaaaaffffffffffff0000cccc0000cccc0000cccc0000
  | 1, 14 => 0xcccc0000cccc0000cccc0000ccccaaaaaaaa88888888aaaaaaaa88888888aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffccccffffccccffffccccffffcccc33330000333300003333000033330000005500550055005500550055005500550000000000000000ffff0000ffff0000faaaf000faaaf000faaaf000faaaf000
  | 1, 15 => 0xf0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0f0f00000fafafafaf0f0f0f0aaaaaaaa00000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0fffaaaaaaffaaaaaaffaaaaaaffaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fffccffccffccffccffccffccffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 2, 0 => 0xffffffffffffffffcccc0000cccc0000fafafafafafafafaaaaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaa55555555505050505555555550505050ffffffffffffffffccccccccccccccccffffffffffffffffaaaaaaaa00000000bbbbaaaabbbbaaaabbbbaaaabbbbaaaa0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 2, 1 => 0xfffffffffffffffff0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaa00000000f3f3f3f3f0f0f0f0f3f3f3f3f0f0f0f0000000000000000055555555fffffffffffffffffafafafa0000000000000000ff00ff00ff00ff00ff55ff55ff55ff550000000000000000aaaaaaaaaaaaaaaaffff000000000000ffff000000000000
  | 2, 2 => 0xffccffccffccffccff88ff88ff88ff88ffffffffffffffffffaaffaa00000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffffaaaaffffaaaaffaaaaaaffaaaaaafffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 2, 3 => 0x5555000055550000555500005555000033333030333330303333303033333030030303030f0f0f0f030303030f0f0f0faaaa8888aaaa8888aaaa8888aaaa8888ffaaaaaaff000000ffaaaaaaff00000055554444555544445555444455554444a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffff3333ffff3333ffff0000ffff0000
  | 2, 4 => 0xffccffccccccccccffccffccccccccccffffffffff00ff00ff00ff00ff00ff000f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffffffffffaaafaaafaaafaaaffffffff00000000ffffaaaa0000000030303030303030303030303030303030555555550000000055555555000000000f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 2, 5 => 0xfafa0000fafa0000aaaa0000aaaa0000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffaaffaaffaaffaaffaaffaaccccccccccccc0c0ccccccccccccc0c0000000000000000000ff00ff00ff00ffff00ff00ff00ff00ffaaffaaffaaffaaffff0000ffff0f0fffff0000ffff0f0f
  | 2, 6 => 0xff0fff0f0f0f0f0fff0fff0f0f0f0f0feeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffff0f0fffff0f0ffff0000ffff000055555555550055005555555555005500ffff0000ffff0000aaaa00000000000000ff00ff00ff00ff00aa00aa00aa00aaffff0000ffff00008888000088880000cccc0c0ccccc0c0ccccc0c0ccccc0c0c
  | 2, 7 => 0xff00f000ff00f000ff00f000ff00f000005555000055555555555555555555babababababababababababababababa030303030303030303030303030303038888cccc8888cccc8888cccc8888ccccffaaffffffaaffffffaaffffffaaffffccccccccccccccccccccffffccccffff00550055005500555555555555555555
  | 2, 8 => 0xffaaffaa00000000ffaaffaa00000000ff00cc00ff00cc00ff00cc00ff00cc00bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0f000fffffffff0f0f000ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000ffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 2, 9 => 0xffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffffffffffff0000ffffffffffff0000ffaaffaaff00ff00aaaaaaaa00000000cccccfcfcccccfcfcccccfcfcccccfcfaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a
  | 2, 10 => 0xfffffffff0f00000fffffffff0f000000000000000ff00ff00ff00ff00ff00ff00003333000033330000333300003333ffeeffeeffeeffeeffeeffeeffeeffeeccccffffccccffffccccccccccccccccfafaf0f0fafaf0f0aaaa0000aaaa0000ff88ff88ff88ff888888888888888888aaaa000000000000aaaa000000000000
  | 2, 11 => 0xfffc0000fffc0000fffc0000fffc000033333300333333003333330033333300ffffffff00000000aaaaaaaa00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffffffffffffff0f0f0f000555555005555550055555500555555
  | 2, 12 => 0xffffffffcccc0000ffffffffcccc0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffff0f0fffff0f0fffff0000ffff0000ffffffffccccccccccccccccccccccccccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf
  | 2, 13 => 0xfafafafafafafafafafafafafafafafaffffffffffffffff4444444444444444ffffffaaffffffaaffffffaaffffffaaffeeffeeffeeffeeffaaffaaffaaffaacdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd0000000000000000333333333333333300000000000000000000ffff0000ffffffffffffffff0000aaaaaaaaaaaa0000
  | 2, 14 => 0x55555555555555554444444444444444ffffffffffffffff0000ffff0000ffffffffffff0000ffff0000ffff0000fffffffffffffff0fff0fffffffffff0fff0fffff000fffff000fffff000fffff000bbbbbbbb00000000bbbbbbbb00000000ffffffffffffffffffaaffaaff00ff008a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
  | 2, 15 => 0xffff0000ffff0000ffff0000ff000000ff00ffffff00ffffff00ffffff00ffffffff0000eeee0000ffff0000eeee0000ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaaaaaa0000aaaaaaaaaaaa0000aaaaf0f0f0f0f0f0f0f0f0f0f000f0f0f0000000ffff0000f0f00000ffff0000f0f0
  | 3, 0 => 0xf0f0f0f0f0f0f0f0f000f000f000f00ffffffffffffffff5555555500000000aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccffffffffffc0c0c0c0ffffffffc0c0c0c0aaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffff0f0f0f0f0f0f0f0c0c00000c0c00000
  | 3, 1 => 0x7777777777777777f0f0f000f0f0f000f000f000f000f00000000f0f00000f0f00000f0f00000f0ff0f0f000f0f0f000f0f00000f0f00000aaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffcc88cc88cc88cc880000000000000000aaaa0000aaaa00000f0f0f000f0f0f000f0f0f000f0f0f00
  | 3, 2 => 0x333322223333222233332222333322220033003333333333003300333333333333333333333333333333000033330000ffccccccffccccccffccccccffcccccc55555555555500005555555555550000ffffffffffffffffffaaaaaaffaaaaaa0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffccccccccccccffffcccccccccccc
  | 3, 3 => 0xffaaffaaffaaffaaf0f0f0f0f0f0f0f0f0f0f0f0f000f000ffffffaaffffffaaffaaffaaffaaffaaffff0000ffff3333ffff0000ffff3333fcfcfcfcfcfcfcfcccccccccccccccccf0f0f0f0f0f0f0f0c000c000c000c000aaaaaaaafafafafaaaaaaaaafafafafa00770077007700770077007700770077
  | 3, 4 => 0xffaa0000ffaa0000aaaa0000aaaa0000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffffffffffffffffffffaaaaaaaaffffaaaaffffaaaaffffaaaaffffaaaaff0fff0fff0fff0fff00ff00ff00ff00ffffffffffffffff000000000f0f0f0ffffffffffffffffff000f000f000f000ffff0000fcfc0000ffff0000fcfc0000
  | 3, 5 => 0xffff0000ff000000ffff0000ff000000ffffffffffaaffaaffffffffffaaffaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccf0f0f0fff0f0f0fff0f0f0fff0f0f0ff88888888000000008888888800000000005500ff005500ff005500ff005500ff00330033003300333333333333333333
  | 3, 6 => 0xff00ffffff00ff00ff00ffffff00ff0000ff00ff00f000f000ff00ff00f000f0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0aaaaaaaaaa00aa00aaaaaaaaaa00aa00ffffffffffffffffffff000000000000ffff0000ffff0000ff000000ff000000ffffccccffffccccaaaa8888aaaa8888f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3
  | 3, 7 => 0xffffffffff00ff00ffffffff00000000cccccccccfcfcfcfcccccccccfcfcfcffff0ff00fff0ff00fff0ff00fff0ff00aaaaffff0000ffffaaaaffff0000ffff05050505050505055555555555555555aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa88888888
  | 3, 8 => 0xff44ff44ff44ff44ff44ff44ff44ff440055005500ff00ff0055005500ff00ffccccccccc8c8c8c8ccccccccc8c8c8c8f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00ffffff00ffff0000ffff0000ffffffffffffffffffffaaaaaaaaa0a0a0a00f0f0f0f0f0f0f0f0fff0fff0fff0fffffffffffffffffffaaaaffffaaaaffff
  | 3, 9 => 0x32323232323232323232323232323232ffffaaaaffff0000aaaaaaaa00000000aaaaaaaaffffaaaaaaaaaaaaffffaaaa003300330033003300330033003300330f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0caaaaffffaaaaffffaaaaaaaaaaaaaaaa0f0f0f0f0f0f0f0f0f0fffff0f0fffff00550000005500000055000000550000
  | 3, 10 => 0xffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033aaaafafaaaaafafaaaaafafaaaaafafa0000ffff0000ffff5555ffff5555ffffaaaa0000ffff0000aaaa0000ffff00000f0fffff0f0fffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
  | 3, 11 => 0xafaaafaaafaaafaaafaaafaaafaaafaa000000ff000000ff000000ff000000ffaaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f000000000333333330000000033333333ffffffffffffffff5555000055550000000f000f0f0f0f0f000f000f0f0f0f0ffffffffff0f0f0f0ffffffffc0c0c0c0
  | 3, 12 => 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaaaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffaaffaaffaaffaa0000000000000000ffffffffffffffffffaaffaaaaaaaaaa55445544554455445544554455445544ccccddddccccddddccccddddccccddddffffffffcc00cc00ffffffffcc00cc00aaaaffff00000000aaaaffff00000000
  | 3, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffffff0c0f0c0fffffffff0c0f0c0bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffff0000ffff0000ffff000000000000ffaaff00ffaaff00aaaa0000aaaa0000ff00ff00ff00ff00ff00ffffff00ffff000000ff000000ff0000ffff0000ffffffffffffffffffff00aa00aa00aa00aa
  | 3, 14 => 0xffcc0000ffcc0000ffcc0000ffccaaaaaa00aaaaaa00aaaa0000aaaa0000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaa05550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb000f000f000f000f000f000f000f000f
  | 3, 15 => 0xff55ff00ff55ff00ff55ff00ff55ff00ffffcccc00000000ffffcccc00000000ffffffffffffffffff88ff88ff88ff880f0f0f0f000000000f0f0f0f00000000fffffffff0f0f0f0fffffffff000f00000000000000000005555000055550000ffffffffffffffffc0c0c0c0c0c0c0c0ffaaffaaffa0ffa0ffaaffaaffa0ffa0
  | 4, 0 => 0xffff0000ffff0000ffcc0000ffcc0000ff55ff55ff00ff00ff55ff55ff00ff00cccccccccccccccccccc8888cccc8888fffafffafffafffaffaaffaaffaaffaaff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f0055555555555555555555555500000000ffffffffffffffff0055005500550055
  | 4, 1 => 0xffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfcfffffffffcfcfcfcf0fff0fff0f0f0f0f0fff0fff0f0f0f0cfcfcfcfcfcfcfcfccccccccccccccccffffffffffffffffffffccccffffccccaabbaabbaabbaabbaabbaabbaabbaabbfffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0
  | 4, 2 => 0xcccccc00cccccc00cccc0000cccc000000000000000000000f0f0f0f0f0f0f0fffccffccffccffccaa88aa88aa88aa88ff00ff00fa00fa00ff00ff00fa00fa00ffffffffff00ff00ffaaffaaff00ff005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 4, 3 => 0xf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffffffffffffffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050fffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0fffff0f0ffff54545454545454545454545454545454aaaa000088880000aaaa000088880000
  | 4, 4 => 0x33333333303030303333333330303030fafafafafafafafafaaafaaafaaafaaa0000000000ff00ff0000000000ff00ffffccffccff00ff00ffccffccff00ff00fff0fff0fff0fff0ff00ff00ff00ff00ababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a000000000000000005555ffff5555ffff
  | 4, 5 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0faaa0000faaa0000faaa0000faaa0000fffafffafffafffafffafffafffafffaffffffffffffffffffaaff00ffaaff00f0f0f0f0f0f0f0f0f0000000f0000000fcccfcccfcccfcccfcccfcccfcccfccc00000000333333333333333333333333
  | 4, 6 => 0xffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000bbaabbaabbaabbaabbaabbaabbaabbaaffffffffcccc0000cccc0000cccc0000ffaaffaacc88cc88ffaaffaacc88cc88ffffffffffffffffeeaaeeaaeeaaeeaaf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffccff00cccc0000ffccff00cccc0000
  | 4, 7 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000555555005555550055555500555555000000000000000000aaaaaaaa00000000ffff0f0f0f0f0f0fffff0f0f0f0f0f0faaaaaaaaaaffaaffaaaaaaaaaaffaaffaa880000aa880000aa880000aa880000
  | 4, 8 => 0xafafafafafafafafafafafafafafafafeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcffff0000ffff0000cccc0000cccc0000fffffffff0f0f0f0fffffffff0f00000ccccffffccccccccccccffffcccccccc0000ffff0000ffff0000000000000000f0c0f0c0f0c0f0c0f000f000f000f000
  | 4, 9 => 0xfcfc0000fcfc0000fcfc0000fcfc00000000000000000000ffffffff00000000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffffffffff000000ffffffffff000000ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffff00ffff0000ffffff00ffff000000000000ffff000000000000ffff00000000000000000000f0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffffffffccccccccffffffff00000000ffffffffffff0000ffffffff00000000ffffccccffffcccccccccccccccccccc
  | 4, 11 => 0xffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefeffffccccffffccccffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000
  | 4, 12 => 0xffffffff0000000000000000fffffffffafafafafffffffffafafafafffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000
  | 4, 13 => 0xcccccccccccccccc33333333000000003333333300000000f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffffaaaaaaaa00ff000000ff000000ff000000ff0000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
  | 4, 14 => 0x5555000055550000555500005555fffffafafffffafafffffafafffffafa0000000000000000ff00ff00ff00ff0000f000f000f000f000f000f000f000f0ffccffccffccffccff00ff00ff00ff00fffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0
  | 4, 15 => 0xffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c000ff00ff00ff00ff0000000000000000fffffffff000f000fffffffff000f000
  | 5, 0 => 0xff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffccccffff0000ffffccccffff0000
  | 5, 1 => 0xfafaaaaafafaaaaafafaaaaafafaaaaafffff0f0fffff0f0f0f0f0f0f0f0f0f000cc00cc00cc00cc00cc00cc00cc00cc00000000cccccccc00000000ccccccccfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f00000000033333333333333330000000000000000ffffffffffffffffffffffffffff0000
  | 5, 2 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff0033003300330033003300330033003300fffffffff0f0f0f0ffffffff00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x400c02004005
  | 6, 0, 0 => 0x800823088210018000241006c0f01800600009080020041f001800040030780f01805600008074030700f0018000241b03c060680060000906403008180018000240800c1705800600009054030080f00180005003008010180060000904c1203c110018000241000c0f0180e60000902002034060018000240c00c020040060000b0240800c020298000240800c07018056
  | 6, 0, 1 => 0x340c8030040600180002420004060cc0060003200c020c4060018000240806c070180060000904003004060158000241000c30018056000090b4030082f0018000242e00c02004006000090b42c0080f0018000240800c2b0a8006000090a40200422001800020280080f0180060000904c12004060018000240809c0f0182660000904c0203c25001800090090201b03c066
  | 6, 0, 2 => 0x910803008010018000240800c410280060000908002004400018000241000c0f0fc0560000b0242900c020058000241003c060f8006000090300203c220018000242900c020f40060000b02003008230858000240806c0f018056000090203c0ec060018000240c00c020e8006000090300203c39001800024380080f0dc006000090b4030d8060018000240800c1c0d4006
  | 6, 0, 3 => 0x90400303c4d0158000241006c3001800600009020070183e001800024101300f0180060000912c030080f129800024030080f0184960003200c02004480018000c80311c010180060000807403008010018000240800c460180560003200c02004060018000241311401018006000090400303c440158000740c00c0203c0060000910c03008010018000240800c36060006
  | 6, 0, 4 => 0x90800216006001800024030080f15c006000090200f0183e0158000240800c0a0cc0060000800c02158210018000241000c060e8056000090405500c0f01580002c09030030080f6000090205414c060018000240800c520a8006000091440300801001800024100f00f018006000090200301c3f0158000245013c01018006000090401b004060018000240800c2a138006
  | 6, 0, 5 => 0x90400303c610158000246000c0f0180560000917c030080f0018001783200c01018006000090205500c070158000240800c07174056000090205c01c060018000241006c0f0fc006000090200301c4d0158000200316c0f0180060000900c020285a001800024190081f088006000090200208c220018000241900c021640060002000801018210018000241003c06088056
  | 6, 0, 6 => 0x90080101868001800024101541b03c0060003200c02004670018000c80300801198006000090201b01c3f0018000201d0080f0880060000b0241900c0207d8000241006c0f1340060000b0240800c0208d800024081940f0180060000902064008630198000240800c6206000600008074030083a0018000240806c010180560000902007018220158000241006c0f110006
  | 6, 0, 7 => 0x90201b01c4d0018000240800c721c4006000091c002004060018000246f06c0f018006000090b4021b8060018000200308c33084006000090a4031b40f0018000246c00c020040060000b0246b00c020198000d009080010180060000800c02028210018000240806c0f0fc056000091a8030082f0018000240800c2a1a4006000090200301c610158000241006c060e8006
  | 6, 0, 8 => 0x90205506c0f0158000240800c770bc0060000903003008760018000240806c0f1340560000904c1203c7500180002c08074030080f60003200c020043f0018000247400c01018006000090b47314c060018000241006c0f184006000090205506c070018000240806c07174006000090b013008010018000240c00c4103c0060000300823168210018000242900c010cc006
  | 6, 0, 9 => 0x9064030082f0018000c85500c02004006000090207e03c330018000241000c0f1f4006000090201b01c6100180000c02004061f0006000090300303c330018000247b04c0f01800600009020030a81f01580002c090401b03c0660000908047004060018000247a1e4010180060000900c021e0060018000241000c0f1d4056000090201b0183a0158000242000801018006
  | 6, 0, 10 => 0x2900c02004210018000242900c02160006000090200301c7d0018000240819002028266000090a40300882001800024032040f0180060008000c0203c060018000241000c070180560000b0240806c070198000c8200080f0184a6000090400303c1f0158000240806c0f184056000090200301c750158000c80200406088006000090200303c7f0018000d00902003028006
  | 6, 0, 11 => 0x8074031040f001800024082180303c0060000b0c803008010198000240800c1c028006000090201b0a81f0018000248500c1703c006000090640307c330018000240800c230cc0060003200c020183d0018000245013c0f1d4006000090401b03c750018000240800c0707c056000091404f210060018000248304c020040060003200c02004610018000240800c30018056
  | 6, 0, 12 => 0x902003238060018000244b00c02004006000090401b01c06001800064030088d018006000090400303c400158000241006c0f07c006000090201b01c750018000240800c8c03c006000091ac03018330018000240800c8b0188a6000090648900c02001800030030080f08400600009080020046700180002420008011980060000800c88084870018000240300823168006
  | 6, 0, 13 => 0x1d00c0203c5a00180002420008010fc006000091404f03c940018000246b00c02100006000090409306c0f0018000241006c0f018056000340242900c010018000240800c02018926000090201b0c0060018000201d00c0f0cc0060000902003244900018000242900c020c40060240304c020048f001c000240806c0f1d405600009020031cc2f0018000240301c06168056
  | 6, 0, 14 => 0x926420008010018000240824c1b01c006000090201b01c060158000240c00c020280060003200c4703c061298000241000c0f260056000090201b03c1f015800024101400f0180060001000c0f018210158000c803008011d4006000090201b03c0625d8000249600c0f018006000090200203c062558000240806c0f1f4006000090200301c400158000240806c0707c006
  | 6, 0, 15 => 0x800c07018210158000240c1900203c2660003200c020041f0018000240800c07018a16000090209306c0f0158000240806ca00180060240327c0200467001c000240800c9e1c4006000090401b03c40001800020030089d0840060000915420008010018000249c00801018006000090a40300801001800020030089b01800600009064030089a0018000d0090300303c006
  | 6, 1, 0 => 0x240241000c0f0198000240c00c1c03c006000090a4030480f0018000242000801184006000090201b01c400018000241b03c0616805600009030030080f0018000242900c02290006000091e87903c7500180002003008880840060000902003220870018000240800c0f018a36000090200301c980158000240800c0628805600009020891e42a0018000241b01c06168006
  | 6, 1, 1 => 0x900c0f018ac0018000240800c171c8006000090800203c370018000241304858018006000092ac0313c0f00180002403008012a80060000b0242000801019800024a904c020040060000800c0203c062a18000240806c0f1000560000900c02004a7001800024102980303c0060001006c0f018210018000c803004060cc00600009080020183d001800024a500c0203c006
  | 6, 1, 2 => 0x9020032441f0018000201d00c020280060000900c02018b2001800024082c40f018056000090400303c060158000240806c062880060000900c0207cb0001800024082980301c0060000806c07018210018000240303c060680560000902002028220018000c80300801100006000240240800c070198000241900c022bc006000092b8030080f001800024ad0080f018006
  | 6, 1, 3 => 0x240327c0200461001c0002420008011d400600008074640080f099800024b700c0207c006000092d8130080f0018000c82000801018006000091d00303c061298000246b00c020180060000800c022d4210018000240800cb4018006000090201b03c98015800024082980303c0560000806c0f01821015800024b300c0203c006
  | 7, 0, 0 => 0x90205500c020e80070000902003208060cc007000090206403c060cc267000090200203c4d0880070000b024082f80303c067000340240800c0f06000700009020030080f2f4007000bc0240800c010180070000902003008bb1d4007000090205000801018007000340240800c610e800700009020030080f2e800700009020032e4060e8b87000090205500cb903cb87000000240800c0701805600009020890080f088007
  | 7, 0, 1 => 0x800c01018330840070000b0240800c0203cc8700009020c703c063180070000902003160060cc00700009020033140f10000700009020030480f184007000340240803c610880070000900c020040631000700003008c30185a0840070000900c13004060cc007000090200303cc20cc00700009020b903c06088b8700009020c100c020e80070000b0240800c0f0d80670000b024030080f1d45a7000c00200300801018bf7
  | 7, 0, 2 => 0x340240800c0f0180e70003402003078070180070000900c0233806168007000340241000c3001800700009020020183a08800700009020033340203c007000cc020030080f018007000090b4030080f01800700009020030080a1000070000800c0203ccb0840070000b024080080f088ca70000b0240800c7303c06700009020c91e4060e800700009020031cc0f268007000340240800c011d40070000b0d0090200303c4d7
  | 7, 0, 3 => 0x9020030080635c007000090206400c020280070000900c0203c0635800700009020033540f018007000340240800c0f35000700009020d31540303c0070000b0240800c023483a700009344030080f1984a7000340241000c01018007000340240800c0f1000070000900c022080616800700009020030080f340007000091900203c061682670000800c021d43a0840070000933c130080f07c007000000201d00c0203c006
  | 7, 0, 4 => 0x80080f1d42208400700009344030080110000700003008010185a08400700009064030080f07c0070000900c0203c063780070000900c021600616800700034374090200303c0670000900c0203cc21680070000b0d009020030183a700009020030080f3700070000900c0203cdb1680070000b0d0090205500c0f70000900c060e8331680070000800c0203cda084007000091540303c331680070000936403008d8018007
  | 7, 0, 5 => 0xb0d0090200f0182270000902002004670880070000903c060cc221680070000800c0203ce508400700009020e400c020e800700009020e40080f0e4007000090205400c0f018007000090200338c0f0cc0070000902003008e20180070000b0240800c0f07c33700009020030080f3840070240800ce00700f018008000090200303c1f318007000090200303c060cc00700034024df00c0f0180070000934403008010184a7
  | 7, 0, 6 => 0x902003008821000070000902003008bb07c00700009020032e40f184b87000340240800ceb018007000340240820c0303c007000093a80313c0f1d4007000093a80313c84018007000090200303ce90cc007000000241006c0f01800600034020030780f0180570000902003008e8018007000081541d00c0203c007000090200303ce70cc007000090200301c0631800700009398030080f1840070000b0240800c1203c067
  | 7, 0, 7 => 0x900c4703c061680070000900c1300801100007000093bc13008010180070000900ce30080f1680070000800c0203cee08400700009020031003a0cc007000340240806c0f0180070000b024030080f07c5a7000090a4030080f0004a7000bc0240800c0f0fc0070000900ced0a8061680070000902003008c31d400700009020033b00f01800700009020500080f0fc0070000900c0203c0616800700009020e40080f088007
  | 7, 0, 8 => 0x800c0f0fc330840070000900c0230c063dc0070000900c0203ce9168007000090200303cf60cc007000340240800c0107c0070000b02408224030080f70000900c1c03c06168007000091ac030080f0180070000900c0203cf516800700034024f400c010180070000800c020044008400700009020030085810000700009020030083f3cc00700009020030083a3c8007000093c4030080101800700009020033c00203c007
  | 7, 0, 9 => 0x9020030080f3f40070000900c021003a1680070000933c1303c060cc007000090200303c063f0007000083ec030080f0840070000b0240800c0203c4d70000800c0207c3a084007000090200203c223c800700009020fa0080f018007000030080f3205a084007000090200f10033088007000093e42d00853018007000080c8030080101800700009020c91e40f184007000090200303c063180570000902003008f807c007
  | 7, 0, 10 => 0x340240800d030188a70000b0d0090200303c61700009020030080140800700034024080800f01800700009364030080101800700009020030080f4040070000900c0f18433168007000090400300830018007000083901d00c0203c007000090200303c0701805700009020033e006400007000090200303cd0318007000090200303c063fc007000340241000c0f0fc00700009020033f80f01800700009040031e40f018007
  | 7, 0, 11 => 0x90206c00c0203c0070000800c0203cd208400700009020f914c060cc00700009344030080f0fc4a70000b02408154030080f7000090640303c060cc007000030080f0fc5a084007000080080f07c220840070003400c1e03c061680070250800c0241c010180080000900c0203cf6168007000090200300801418007000090200203d05088007000340240800c0f41000700009020033b42a100007000090400300801018007
  | 7, 0, 12 => 0x240806c070180060000902003434060e800700009020030700f1000070000937c030080f01800700009020030080f4300070000b02408304030080f7000093442000801018007000340240800c0f0190b7000090210a00c0203c0070000b0240800c02005097000340241000c0f110007000090201b03c2a018007000dd0240800c0203c067000090080f10022168007000090200311c0f1000070000b0240800c020183a7
  | 7, 0, 13 => 0x90200303c361d40070000b020030080f1d4217000094400313c0f01800700009020020043f088007000d100c0200406084007000340240800c0f2600070000934403008580180070000b024080080f0182270000902003008012bc007000093a80313c0f07c007000090200203c9a088007000090200343c0f018b87000090200203d0e088007000340240800c010180570000b024083247903c067000340240800c46018007
  | 7, 0, 14 => 0x902050008060e8007000090211600c0203c007000090200313c0f01805700009020380080f100007000090202c04c0203c0070000b0240800c020046770000b0240303c060cc5a70000900d1503c06450007000090202900c0f0cc0070011302003448060cc0070000900c0f0185a318007000090211100c0203c007000093e40214c0616800700009020032ec060cc00700009020030a81f0cc0070000902003008c307c007
  | 7, 0, 15 => 0x90205500c023cc007000090200303c110cc00700009020030080f468007000090200303d190cc007000340240330c06168007000c002003008060e8bf70000946003008060e8007000c00205500c0203cbf7000090640300903018007000090200311ceb018007000090211700c0203c00700034020030780f10000700009020031cc0f1d4007000bc0240800c060e8007000bc024081540303c00700009020030c4060cc007
  | 7, 1, 0 => 0x90a4030080f1680070011300c0244806168007000081540303c33084007000090200203d1c088007000090211b00c0203c0070000900c022ec061680070000900c020a81f168007000090202c00c020040070000933c130080f100007000000240806c0f0180560000b02408390030080f70000800c0220806084007000340241000c0f134007000090207400c0f018007000340240800c0f32c007000081900203c06084267
  | 7, 1, 1 => 0x902002018f30880070000902003008010dc00700009020030080147c0070000900c020c4061680070000902003008064780070000800c010182121c0070000800c0216006084007000c00200203c06088bf70000304c02004060840070000800c0203cc2084007000340240800c750e8007000090200303c06474007000340240800c070fc0070000800c060e833084007000bc0240803c0608800700009020031e407018007
  | 7, 1, 2 => 0x340240803c750880070000803c060cc22084007000093a80313c0f25000700034024030040616800700009020030081f4880070000900c0203c111680070000902003008014840070000900c0203d19168007000090200303c40318007000340241000c060e800700009040030080f0fc00700009020f90085310000700034024101540303c007000090200303c0648000700009064030080f100007000090208900c020a8007
  | 7, 1, 3 => 0x90207a1e40f0180070000934403008060e84a70000b0240849c03008067000093445500c0203c4a7000340240800c0f39400700003008060e85a0840070005500c0203c5a084007000090212600801018007000090200303c06494007000340240803c060f80070000b0240800c0203cf2700009020030080f41000700009020034900203c00700123020030080f1000070000b0240800c0f10033700009020030480f1d4007
  | 7, 1, 4 => 0x340240800d2b018007000340240800c0f0fc0570000800ced0a806084007000090205500c021c80070000900c0230cdb168007000090200203c064a826700009020031e40f0180570000b024084a4030080f700009020030086301800700009040030080f110007000090200303d090cc007000340252800c0f018007000340241003c06088007000340201b0780f018007000091e8030080f1d4007000090202011c0f018007
  | 7, 1, 5 => 0x902055008010880070012e0212d03c060cc007000090b4030080101800700009020030083110000700009020031b40f018007000093440203c060884a70000902003008010180570000b024030080f1005a7000090200330c060cc0070000203c060885a0840070000800c4703c060840070000800ce30080f084007000090200303c3607c0070011302003009121000070000b020030080f07c217000090212c4980203c007
  | 7, 1, 6 => 0x90200303c660cc0070000900c0203d0916800700009020030080f4cc00700009440080f00f018007000bc0240800c0f184007000090200203c224c8007000340240800c0110000700009020030080f4c400700009020034c0060cc00700009020500080f18400700009020021c80608800700009020031cc0f07c0070000800c1c03c06084007000000c80300801018006000340240800c0f3b800700009020030080f4bc007
  | 7, 1, 7 => 0x340240303cc8168007000093a81000c0f0180070000800c021003a084007000090200303c2f0cc0070000902003008613cc007000090200303d360cc007000091ec0800c0f0180070000b0240800c020043f7000094d40313c0f018007000340240800c071340070000b0240800c0203c9a7000090201b03c063180070000b0240800c0203d0e700009020030080f4d000700009398030080f1d4007000340246f00c0f018007
  | 7, 1, 8 => 0x9020030080f4e0007000340240800c07174007000080c803008060e800700009020030ac0203c00700009040030080f13400700009064f900c02018007000080c85500c0203c007000090213700c0f0180070000800c0f184330840070012e4b40203c0616800700034024083ec0303c007000090201b03c070180070000902003004060cc00700009020032e40f1d4b87000340240800c1f0e80070000900c0230c06168007
  | 7, 1, 9 => 0x340240803c1f088007000090200203c064fc007000340241000c0f18400700009020030080f4f800700009020030093d0e8007001130240800c022bc00700009020030a8064f00070000900c0203d3b168007000090213a00c0203c007000080080f10022084007000340246000c0f0180070000900c0203c6616800700034024081300f01800700034024081540301c007000090200300939018007000090205500c02210007
  | 7, 1, 10 => 0x9020c91e40f1d40070000b0240800c0203d1c70000904003008060e80070000b024081400203c0670000902003009020e80070000936403008060e8007000090405500c0203c007000080c80203c06088007000093645500c0203c007000340240800c0f348007000cf04c0203c060840070000b0240800c025000f70000900c0203c2f1680070000900c0203d36168007000340240303c3f16800700009020030480f07c007
  | 7, 1, 11 => 0xb0240800c024243a70000b0240800c02018f370000902003008015080070000800c0203c06504007000093a80313c0f100007000340240806c01018007000090b4031cc0f01800700009344030083101800700009344030080f1844a7000340240801c06088007000030080f1845a084007000090200221006088007000340240800c0f1340570000900c02004061680070000902003009060e80070000b2f0090200303c067
  | 7, 1, 12 => 0x902003009450e8007000090200203d060880070000900c0f1d433168007000094a0030080f018007000090200303c06510007000090400203c0608800700034024d100c01018007000090200203d02088007000093640203c060880070000902003008c31000070000800c0f0182131800700034024081700f018007000083e40214c06084007001430240800c0f018007024080746400c0203c0080001900c0203c06084007
  | 7, 1, 13 => 0x90205500c020f400700009030030080f1000070000902002004610880070000b024080080f42422700009020020fc3a088007000090201b13c0f018007000090b4030080f0fc0070000902003008af0e8007000340240800c060e805700009020030080f0fc05700034024081540303c0570000900d46008010180070000900c0203ca71680070000b0d0090200303c7570000b0200303c060cc2170012e0212d0080f100007
  | 7, 1, 14 => 0x34024081900f018267000090200203caf088007000080a4030080f084007000340240803c06088057000090306400c0203c007000090200300949018007000092f80303c061680070000800c022ec060840070000800c020a81f08400700009398030080f07c007000090200303d480cc0070012e0214700c0203c007000094d40300801018007000090200f0cc223280070000b0d0090400303c067000090200303cc80cc007
  | 7, 1, 15 => 0x14e00c0203c06534007025083bc030080101800800009020035300f0180070000b02408154030080170014b42003008310180070000800c020c40608400700009020020183d08800700009020032e40f07cb8700009020030080f5280070000902003008013500070000900c0f0d8061680070000b00c0203c06168217000091bc030080f01800700009020033483a0cc007000340240800c82018007000090200300801100007
  | 7, 2, 0 => 0x340240800c0718400700009020030080f548007000090080f088ca1680070000900c7303c06168007000090205500c4103c00700034020030040608400700009020030080f544007000090200203d500880070000900c0203c0653c007000090202c00c020e8007000340240303c4d1680070000b0240800c021c8067000340240800c580180070000900c0203cc8168007000340240304c01018007000340240800c0f308007
  | 7, 2, 1 => 0x90202c0080f08800700009020c91e40f07c00700009180030080f0180070000900c023483a1680070003200c0203c010180070000902003008370e800700009020030091f0e80070000b0240800801018227000090200203c06558007000090205500c0201c0070000800c060e82121c0070000900c0200406554007000081540303c2121c007000090208304c0203c007000090215400c020bc0070000900c0254c06168007
  | 7, 2, 2 => 0xb020030080f10021700009020030080f1340570000902126008060e800700009020554980203c0070000803c060882121c007000090208300c02004007000340240806c0f0fc00700009020be00c0f10000700009020030080f56000700157420030080f01800700034024030183a1680070000902003009210e8007000340245500c0f168007001130242d00c0201800700009040030080f18400700009020031cd03018007
  | 7, 2, 3 => 0x340240f01822168007000094a00303c063180070000900d5c03c06168007000090200203d21088007000340240800ce303c007000090200303c0656c0070000b0d0090200303c1f7000090201b008010180070000900c0f07c33168007000091a8030080f01800700009020035680f018007001590240800c0f018057000090200201c06088007000090200203c37088007000090200203d1f088007000090200303c36100007
  | 7, 2, 4 => 0x90205500c020580070000b0d0090200301c067000090208900c0f0cc00700009020f900c020bc0070000b0240800c0221006700009020f90b00203c0070000957c030080f01800700009020031cc0f100007000093440300801018007000090200300806578007000340240800c0f184057000090400303c06000b87001130241900c0207c0070000b0203200c0203c0670000902003008015740070000900c1203c06168007
  | 7, 2, 5 => 0x9020030080f59800700009594030080f018007000095900303c060cc00700009020550083a088007000090b403008060e8007000090205500c0258c0070000900c0258806168007000090a4030084f03c007000090b45500c0203c007000090200303d610cc007000093440311c0101800700009020e400c4103c0070000902003008060e8057000ea00c4f03c06084007000090205500c0203c05700009020030080f580007
  | 7, 2, 6 => 0x900c02004065a4007000090200258c0608800700009020030080f5a0007000090b40203c060880070000b0240800c020046170000902020008010180070000b0240800c020fc3a7000090200203c06088057001670240800c0207c007000340240800c400e80070000b0241000c0203c0670000b0240800c0203d027000090200303c4d0cc0070000800c0230c0608400700009020200080f198007000093980303c060cc007
  | 7, 2, 7 => 0xbc0240800c0f1d400700009020500080f1d4007001130240800c020600070000902003008e10e800700009020500088401800700009020030480f100007000340240803c4008800700009020030080f308007000094205500c0200400700009020030183a0cc0070000800c0203c2f0840070000800c0203d360840070000902003008065a88a7000090205500c0f0cc007000090200203c9408800700009224030080f168007
  | 7, 2, 8 => 0x902003008753cc0070000b0240800c020183d7000340240806c0f1340070000933c2900c0203c007000090216c00c0203c00700034024cf04c0f01800700009020640700f0182670000b024080080f0fc22700009020030080f1380070014b420030080101800700009020030096b0180070000800c02004060840070000b0240800c0203caf70000900c0203c4d16800700009020c100c0f0cc00700009020030040621c007
  | 7, 2, 9 => 0x800c02004e90840070000902003009720e8007000340241900c0f01800700009154030080f168007000090217100c0203c0070000800c0f1d43308400700009420020040608800700009020031480203c007000090200303d700cc007000340240303c6116800700009020f900c36018007000090200f0183308800700009020035bc1703c00700009020030080f5b80070000900cb903c06168b87000095b42900c0203c007
  | 7, 2, 10 => 0x340241000c0f1d4007000090200340c360188a7000090200301c06000b870000902003009420e8007000090204b00c0203c0070000900c02004065d8007000340240806c060e80070000902003004670cc00700009304030080f168007000090201b0080f0fc00700034024081541b03c0070000900c0203c065d4007001740240806c0f01800700034024083e4530180070000900c020183a168007000095cc0313c0f018007
  | 7, 2, 11 => 0xb0240800c0203d1f7000090b4030080f1840070000800c0f0d806084007000030080f1d45a084007000090214700c0200400700009020e400c0f0cc007000340240303c065e00070000b0200303c0608487700009020030080f18405700009020030080f5dc007000d10c8030080f0184a7000090080f01822168007000090200311c0f018007000093247903c061680070000b024080b0030080f700009020031dc0f018007
  | 7, 2, 12 => 0x900c0200467168007000090200203c1808800700034024080a40303c007000095f4030080f018007000090217c00c0203c0070000b5ec090200303c0670000900c0203d7a16800700009020035e40f01800700009020030700f018007000340240800cbb018007000340240800c2a07c00700009020021843a0880070000b0240800c0201c06700009344030080f1d44a70000b0240800c0203c377000090200203d42088007
  | 7, 2, 13 => 0x90200200475088007000090200303d800180070000902003008d40e8007000095fc030080f0180070000902003008400e800700009020200080f0fc0070000902003009010e8007000095f80203c06310007000080080f088ca0840070000800c7303c060840070000933c1300858018007000340240800c310180070000800c0203cc80840070000b0d00900c0f0185a700009344030480f0180070000b0240800c0203d217
  | 7, 2, 14 => 0x9020030080f614007000090200300984018007000090212700c060cc00700009020c91e40f10000700034020030183a084007000090200300801394007001830240800c0207c007000340205500c0f0840070000800c0203d82084007000090200303c333c8007000bc0240800c0f07c0070000800c0203c06604bf700009020500080f07c0070000800c023483a08400700009390030080f1680070000b02408154030083a7
  | 7, 2, 15 => 0x9020030080f6280070000900c0203c062c0007000090201b0080f1340070000900c0230cc81680070000800c0f07c330840070000b0240800c0203c9470000b0240800c0203d8970000b02408008060e8227000090200303c066200070000b024081540203c227000090200303c0661c0070000b0242d00c0203c067000090b4030080f26800700009020030080f61800700009020030081f3cc007000090200203c40088007
  | 7, 3, 0 => 0x9020030080f63c007000090208300c020e80070000902003008013b8007000090205500c023ac00700009020036380f0180070000900c4f03c066340070000900c0203cf2168007000094400800c0101800700009020030082a2bc0070000b0d0090200303c4070000800c1203c06084007000340200f018220840070000900c0f1003316800700009020036300f0180070000942003008060f400700009020030080f62c007
  | 7, 3, 1 => 0x90200303c910180070000b0240800c0f0183370000900c0230c3f168007000090200303c9a0cc007000090201b008060e8007000090200303d0e0cc00700009020030080f64c007000090219200c0203c007000090200303c06318007000090200303c0664400700009064030080f0180070000949c0300806168007000340241000c0f07c007000096400300801018007000340240806c0f184007000340240800c071d4007
  | 7, 3, 2 => 0x949c6b00c0201800700000024200080101800600009020023ac0608800700009020830080f0880070000900c02004c816800700009344030080f07c4a7000093d05500c0200400700009020030080665400700008074030080f100007000030080f07c5a08400700009020030095d0e800700009040030080f1d4007000340241000c0701800700009020030043f0cc0070000b0250800c02004067000096500300801018007
  | 7, 3, 3 => 0xe600c0203c06084007000090200303d9a0180070000800c0f6642121c0070000900c0203d0e16800700009020030080f660007000090202900c0203c007000090200203d5d088007000080746400c0203c00700008224030080f08400700009020030080665c0070000900c0203c065e000700009020030080665800700009020031880f10000700009020fb00c0200400700009020500080f250007000340240800cc3018007
  | 7, 3, 4 => 0x90212700c02100007000340240800c30018007000090219d00c0203c007000340240800c0f0bc0070000b0d0090201b03c067000340240800c0f4d800700009670030080f01800700009020035000f0cc0070000900c020043f168007000090200366c2a01800700009020020041f088007000090a40300801018007000340240800c0f1d40570000b024030080f0185a70000900c0203c9a168007000093d00200406088007
  | 7, 3, 5 => 0x90219f00c0203c007000340241000c0f01805702508190030080101800800009344030080119c007000340240800c0101800700009020036780f0180070000800cb903c06084b870000b0240800c0203c18700009344030080119800700009064030080f3d8007000090200303d1c0cc0070000b024f100c02004067000090205003c060cc0070000b0240800c021843a70000902020008060e8007000090205500c0240c8a7
  | 7, 3, 6 => 0x900c025000f1680070000b0240800c02004757000090200240c060888a7000340240800c0f019a270000b024080080f1842270014b42003008060e80070000800c020183a084007000092dc030080f0180070014b4205500c0203c00700008154030080f08400700009020030183a21c00700009020036840f018b87000090205500c0f21c0070000902003018f30cc00700034025a000c0f018007000c00200303c060ccbf7
  | 7, 3, 7 => 0x90200303c361640070000902003008066a0007000090200f0182221c00700009020030080f1a400700009020030080f69c007000090205500da603c007000083247903c06084007000340240800c0707c007000bc0240303c06168007001a5020030080f5740070000900c0203d1c168007000091400203c0616800700009690030080f0dc007000090205500c6d03c0070000902003008c336c00700009021a303c060cc007
  | 7, 3, 8 => 0x9020036ac0f0180070000303c060cc5a084007000340240800c0f018977000090206400801018267000090200303daa0cc0070000900c130080119c00700009040030080f07c007000090201b0080f1840070000900c02018f3168007000090b4030082a01800700009020030080f6a40070000800c023a43a0840070014b4200203c06088007000c000c0203c06168bf7000340240800c0f1f4007000080080f01822084007
  | 7, 3, 9 => 0x9020036c00f018007000096bc0300801018007000090200300801308007000093a80313c0f018007001ae0214700c0203c007000090400300807018007000080080f3a422084007000090205500c010cc00700009020036b40f018007000093440303c060cc4a70000915403008c316800700009020036b0060cc00700009021a603c060880070000b0d00800c0f018217000340240303c751680070000800c0200467084007
  | 7, 3, 10 => 0xbc0240800c0f10000700009020500080f10000700009008c30182216800700009020032ec91018007000340240800c0f07c0570000900db200801018007000090201b03c06000b8700008390030080f0840070000933c130080f044007000340240803c223280070011306403009120180070000902003008c3018007000340240800c0f32000700009020031c8060cc007000090214700c020e800700009020030080f6c4007
  | 7, 3, 11 => 0x915403008011680070000902003009013cc007000340240803c066d800700009020030080f1d4057000340240800c0701805700009020036d40f01800700009020200080f18400700009021470080f088007000090200203ccb088007000090200203db408800700009030030080f018007000340240800cd20e80070000b0240800c023ac0670000b0240820c030080f7000096cc0300801018007000090200101833088007
  | 7, 3, 12 => 0x800c1e03c06318007000090800203c0101800700009040030080f0180570000902003008e50e80070000800c0f100330840070000b0240800c0203d5d700167420030080f01800700009020030080f6e40070000900c021c806168007000090200311c0f1980070000b0240806c0203c06700009020021d43a08800700009020030080f6e0007000090b4030080f1d4007000096dc0203c061680070000902003008403cc007
  | 7, 3, 13 => 0x340240800dbe018007000340241000c0f10000700009021bd1e40f018007000080c80303c060cc0070000900c0203dbc168007000090080101822168007000090200311c01018007000090200309c0f018007000090200338c0200400700009020030080f6ec0070000b0240800c020041f70000934403008010fc0070000800c0203cf208400700009680030080f0180070000b024f400c02004067000090200203dba088007
  | 7, 3, 14 => 0x9020030080f1f40070000902003008ee0e8007000030080f1005a084007000090400306c0f018007000340240800ca0018007000094400800c060e80070000900c0203dc016800700009440081540303c00700009020030080f29c0070000902003008013a4007000090200203ce5088007000090200307001018007000346fc0800c0f0180070000902003210060cc007000090212c00c0203c00700009020030080f019a27
  | 7, 3, 15 => 0x3200c0203c0616800702408190030080f574008000000240800c020280060000900c0203c0670c00700009020640080f0fc267000340240303c1f168007000090200303d060cc007000340240800c0f70800700113024080081f088007000090200303c0670400700009214030080f018007000090400303c060cc00700009020030080f2a80070000b024080800203c067000090200303d020cc007000093640303c060cc007
  | 7, 4, 0 => 0xb020030080f01821700009020030080f718007000340240301c061680070000b0240800c0f0188770000900c13008010fc007000340240800dc50180070000900c02210061680070000902003004610cc0070000902003009c407c0070000b0240800c0f424337000094400803c0608800700009020a900c0200400700009020030fc3a0cc0070000902003005800180070000900c0230c61168007000090200300872100007
  | 7, 4, 1 => 0x34024e600c0f018007000342f00800c0f0180070000902002004400880070000900c0203dca168007000090200303c0672400700009020fb00c020e8007000340240806c0f1d400700009020030080f7200070000800c020043f08400700009021c700c0203c0070003402003078010180070000b52d0800c0203c067000090200203cee0880070000900c023203a16800700034024082240303c007000090200303c36018007
  | 7, 4, 2 => 0xb020030080f3a42170000800c0203dcd084007000090080f32022168007000340241006c0f018007000090200214c0673000700009020030080f07c05700009020030183d0cc0070000b0240800da603c0670000933c130080101800700009020031cc0f018007000090200f0fc330880070000900c0203d06168007000090200303c0672c0070000900c0203d02168007000090200303caf0cc00700009020030080f320007
  | 7, 4, 3 => 0x34024081540303c0070000800c025000f084007000090640300801018007000090200203c066d8007000090200300807018057000090200303d500cc0070000934403008eb0184a70000900c9f008010180070000900c02004611680070000b024030080f4245a70000900c020fc3a168007000090200207c3a088007000090205500c0202800700009020030080f738007000090b4030080f07c007000090200304858018007
  | 7, 4, 4 => 0x902003008841000070000b0240800c010183370000900c0203caf168007000bc0200303c060840070000800c0203dd2084007000093a80303c06744007000340240303c061680570000b02403008c30185a7000090200303c06740007000081400203c06084007000080c8030080f100007000090200203c59088007000091a85500c0203c00700009020030040631800700009020030080673c007000340240800c060e8007
  | 7, 4, 5 => 0x1d80240800c0f0180070000975c0303c0675800700009754030080f0180070000800c02018f30840070000900c0203dd4168007000093445500c02004007000090202c00c0f0cc007000090200203cd208800700009020030080f74c0070000900c020183d1680070000b0240851c030080f70000b0240800c0203ccb70000b0240800c0203db47000340240800c07100007000090080f0fc22168007000090200311c0f0fc007
  | 7, 4, 6 => 0x90200301c060cc007000090200303c370cc007000090200303d1f0cc007000c0020030080f5740070000902003009be01800700009040030080f100007000090200303c8b018007000090200306c0701800700009020030080f768007000090200303c0676400700009020030480f018007000340240803c060880070000b0240800c021d43a700009020030700f0fc007000090200303c06688c6700009020031e42a07c007
  | 7, 4, 7 => 0x9020e400c020280070012e024130080101800700009020030081f76c007000090b0030080f16800700009344200080f0184a7000340400303c0608400700009020ab00c0203c0070000b024080080f1d42270000b02403008010185a7000090200300962018007000340240800c0119c007000093440200406088007000090200303d210cc007000090202900c020040070000b0240800c0203dba70000900c0200406534007
  | 7, 4, 8 => 0x900c0203c371680070000902003008c20e80070000900c0203d1f16800700034024083900303c007000090205500c3a0cc0070000303c061682121c0070240851c6400c0203c008000340240800c0f100057000340240806c0f07c0070000900c0203ddd1680070000b0240800c0203ce57000080c803008eb0180070000902064008060e82670000900ddc03c06168007000090205500c02208007000090212603c060cc007
  | 7, 4, 9 => 0x900c0203de01680070000902002208060880070000933c130080f0fc0070000900c0203d21168007000090201b0080f1d4007000090200306c0f018057000340240806c0701800700009020f91cc53018007000090200303ddf0cc0070000b44c09020030081f70000815403008010840070000902003008400f40070000904c0203c06778007000090205500c02160007000d100c0203c060844a70000900c0201c06168007
  | 7, 4, 10 => 0x90200203cc208800700009020030080f78c007000090200303c940cc0070014b0242900c0203c00700009020060e833088007000094980203c06168007000090200358c060cc0070000902003009e2018007000090205503c33088007000090b40303c060cc0070000b025100200303c0670000800c0203d99084007000347840800c0f018007000090200303c060cc057000090200303d9921c0070000800c021c806084007
  | 7, 4, 11 => 0x90205500ced0a800700009020031040f1000070000b0240800c0203cca70000b0240800c0f0fc337000340240800c0f3c80070000900c0203de616800700009020e400c0203de57000090200303c3f3180070000933c130480f0180070000b0240800c0200440700009154030083a16800700009064030080f0fc007000080080101822084007000090200216006088007000090401b0080f01800700009021e400c0203c007
  | 7, 4, 12 => 0x942003004060cc0070000b0240879c030080f70000900c0258c06168007000090200338c020e8007000091540203c221680070000b024083ec030080f7000090205500c4703c00700009020e41900203c2670000934403008011840070000b0240800c0207c3a70000800c0f1002121c0070000900c0203c06168057000080c8200080f018007000090205500c7703c0070000b024030080f3205a7000090400303c06000057
  | 7, 4, 13 => 0x9020ed0a8060880070000902003070060e80070000b0240800c0203c5970000902003008bb0fc007000090205500c1c03c007000340240303c4016800700009020036f806318007000340240824c1b03c007000093a80313c010180070240800c9f0080f184008000340240806c0f0180570000902003008071000070000900c0203c9416800700009020200080f1d400700009008060e822168007000090200311c060e8007
  | 7, 4, 14 => 0x94400800c3b0180070000b0240800c0203cd2700009021ea0080f018007000090204703c060880070000900c0203c067a40070000934403008060f4007000090200c00c0203c0070000b024030080f0fc5a7000340200301c060840070000b024080080f07c227000090b4030090301800700009020b600c0203c0070000800c02210060840070012e0212d00801018007000090200203c227a00070000902003008e90e8007
  | 7, 4, 15 => 0x9020031843a0cc007000090200303d420cc00700009398036300f0180070000902003009ed0e80070000800c0203d06084007000090200203ce90880070001000c0203c06084007000340240800c010fc007000340240800c062880070000800c0203d02084007000090201c03c06088007000097b003008010180070000b0d0090200303c06700009020030080f7ac00700009020640080f1842670000900c0f01833168007
  | 7, 5, 0 => 0x200300823084006000340240800c0f018a1700009020021003a08800700009020e400c0203c007000090b4030080f1000070000800c02004610840070000b020030080f4242170000b024d100c020040670000800c020fc3a0840070250800db20080f0180080003402003078060e8007000090201b0080f07c007000340205500c1e03c007000090200303c180cc0070016742003008010180070000900c1300801184007
  | 7, 5, 1 => 0x340201e03c06088007000090200203cf60880070000900c13008060f40070000902003004750cc0070000800c0203caf08400700009020031140f018007000340200303c060840570000900c0230c751680070000933c13008060e8007000090200f18433088007000090201b00807018007000090200303c4d318007001ee0240800c0f01800700009020030480f04400700009020033e01f0cc007000bc0200303c06318007
  | 7, 5, 2 => 0x902003008d23cc00700009020030080f7c40070000900c0203c181680070000902003008c332000700034024081400f0180070000800c020183d0840070000900c021843a16800700009020e400c1c03c007000090207903c067c00070000900c0203d4216800700009344030080f0dc0070000902003009ef060007000080080f0fc22084007000340240800d4003c007000340241b03c0616800700009020031880f018007
  | 7, 5, 3 => 0x340240800c063cc00700009020030080f3c8007000000242900c0200400600009021f400c0203c00700009020030183a318007000090200303cd40cc0070000942003008011000070000800c0203df3084007000090205500c0f31800700009020030080f7c80070000b0240800c02208067000090200303c400cc0070000906403008060e8007000340240800c0f260057000090645500c0203c007000090200301c06000057
  | 7, 5, 4 => 0xb0240800c0216006700009020030090306000700034024087e00303c007000093a80313c0f0fc0070003200c0213c0f018007000090080f18422168007000090200311c0f1840070000900c0203c067dc0070000b0240304c0200406700009398030080f7d80070000b0240800c0203cc2700009020be00c010180070000b0240800c060e833700009020200080f07c00700009020030080f7d40070000b024081540303c337
  | 7, 5, 5 => 0x900c0203c40168007000bc0200303c067f00070000b0240803c060cc227000090200300801320007001fb0240800c0f01800700009020030080f7e8007000090200303df9018b87000090200f01822318007000090201b0080f018057000080b0030080f08400700009020030700f184007000090640203c060880070000902003008c30fc0070000902003004360180070000b02003008010182170000900c0200475168007
  | 7, 5, 6 => 0xb02403008060e85a70000800c0201c060840070000b0245500c0203c5a70000800c0203c370840070000800c0203d1f084007000340240806c0f100007000097f80300801018007000090202900c020e800700009021fd00c0203c0070000900c0203cd4168007001130205500c0244800700009020020042232800700009020031cc010180070000900c130080f0dc00700009020033b00f100007000340240800c01134007
  | 7, 5, 7 => 0x90220400c0203c00700009020130480f0180070000902003008bb24000700034024081540300400700009020020a81f088007000090220303c068080070000b0240800ced0a806700034024d100c0f0184a700009020030080f8040070003400c0f0185a08400700009020033ac060cc007000090208300c0f0cc007000090205500c020c400700009020030080f80000700009021ff00c0203c007000091542900c02004007
  | 7, 5, 8 => 0x9020020c40608800700009020038240f1c4007000090200303d5d0cc00700009020038200f0180070000b0240203c060885a7000340240800c720180070000b0240800c4703c06700009020030080f0940070000b0240800ce30080f70000981c030080f018007000090202e00c0203c007000090220600c0203c007000090200300a05100007000090201b03c060cc00700009020290080f088007001130200244806088007
  | 7, 5, 9 => 0x90200357001018007000090200203d190880070000b0240800c0203ce970020e0240800c07018007000090220d03c0608800700009020030080f7340070000b0240800c1c03c0670000933c130080f18400700009020030041f0cc0070000902003830060cc0070000982c0300801018007000094401000c0f01800700009020030080f8280070000900c0230c1f168007000093d003004060cc00700008154030083a084007
  | 7, 5, 10 => 0x8008060e8220840070000906c0203c06168007000090221300c0203c007000081540203c220840070002d00c0203c06084007000090201000c0f0180570000800c0203c0608405700009020030080f848007000090200203c06844007000090200300a100180070000900c023ac061680070000920c030080f1680070000902003048010180070000983c030080f018007000340240800406088007000090200203c11088007
  | 7, 5, 11 => 0x900c020041f16800700009020030080f854007000090200340c060cc8a70000b0240800c0f184337000090202003c060cc007000000240c00c0203c006000340200303c40084007000bc0240800c0f01800700009020030080f748007000090201900c0207c007000090200303c613180070000900c0203d5d168007000091e803008010180070000b0240800c021003a700009064030080f18400700034024088500f018007
  | 7, 5, 12 => 0x14b4200303c060cc007000090208900c020040070000800c0f01833084007000340240800c84018007000093a80313c060e8007000093a85500c4f03c0070000800c0203c230840070000b024080080f100227000bc0240800c0f39c007000340240303c06068007000090200303c360fc0070000b020030080f0fc217001130240800c020bc0070000b0d00800c1e03c0670000902003008063cc0070000b0240800c0203cf67
  | 7, 5, 13 => 0x340240800c0f4080070000900c0240c061688a70000b024030080f1845a7000090800203c0616800700009064030080f860007000090200203d090880070000902003008eb1000070000939803008010180070012e0212d008060e8007000d10c803008010180070000902003008bb18400700009020031cc0f0fc007000093980300a170180070000b024cf04c0203c067000090200303c06858b87000090205500c0230c007
  | 7, 5, 14 => 0x90200230c06088007000090a4030080f0040070000b024083e40214c06700009020030080f8700070000800c0f3a4330840070021b0241000c0f0180070000b0241900c0203c06700009020038680f018007000090201b0080f100007000091540c00c0203c007000093a84f03c06088007000340240800c0f4180070000934403008011d400700009020030080f86400700034024082c40f018007000340241000c0f018007
  | 7, 5, 15 => 0x800c021843a0840070000800c024480676c007000340201b03c06084007000090205500c0200400700009020030a81f000b87000090206b00c02018007000093d00300801100007000030080f0185a084007000340240800c011840070000900c0f0185a21c0070000b0d0090200303d097000240d0090200303c067000340240800c3f0e800700009020030080f8740070000b0240800c0f018c6700009020032e401018b87
  | 7, 6, 0 => 0x9020640080f1d426700009020030480f0fc007000340240803c3f088007000090200303ccb0cc007000090200303db40cc00700009878030080f0dc00700009020030080f4c800700009020030080f664007000340240800c0f2bc00700009020c100c020040070000800c0203c1808400700034024082980303c007000090200203c67088007000093440311c0f0184a7000090200203c660880070000900cc301833168007
  | 7, 6, 1 => 0x9020030080f88800700009020031d43a0cc0070000b024080a4030080f700009020030080f8840070000b44c0800c0244806700009020c91e40101800700009020030080f8800070000b0240800c020a81f7000030080f3a45a084007000090200387c0f018007000340240800c060f4007000090200203c2f088007000090200203d36088007000340240831c0f018007000090214700c0f0cc0070000900da603c06168007
  | 7, 6, 2 => 0x90204200c0203c007000090200303dba0cc0070000900c0203c065a44a700009020035bc0f1c400700009020038980203c0070000b0240800c020c40670000800c020047508400700009020200080f100007000080080f1842208400700009020030080f6f0007000084b40203c0689400700009022241540203c0070000900c13008011d400700009020020040608800700009022231e40f01800700009020030080123c007
  | 7, 6, 3 => 0x900c0203db41680070000902003008068a0007000090200f1d433088007000090200303c4021c007000093900c00c0203c0070000b0d00902003004067000090204300c0203c0070000b0240800c0203c11700009020030080f7000070000900c01018331680070000b0240800c0203d197000093bc130080f018007000090202c1900203c007000092145500c0203c0070000900db20080f1d4007000340240800c0689c007
  | 7, 6, 4 => 0x900c021d43a168007000090200303ce50cc007000090205500c0f0d80070000b0205500c0203c217000093a80313c0f18400700009020038981c03c00700009020038a80f01800700034024080b00303c0070000800c0203cd408400700009020be00c060e80070014b420030080f1000070000951c030080f1680070000800c0203c4008400700009020038a42a0180070000b0240867c030080f70000900c0203ccb168007
  | 7, 6, 5 => 0x80c80311c0f0180070000902003008c80e8007000340240800c070180070000900c0203dba16800700009398030080f0fc007000340240800c0f0dc00700009020036980f100007001670240800c0219c007000340240800c0f47c00700009020e400c02004007000090201b03c060000570000902003008c31840070000900c0203c06068007000094e8030080f16800700009020030d8060e80070000b02003008060e8217
  | 7, 6, 6 => 0x90200f0d8060880070000b0200203c060882170000900c0230c010180070000902020008eb018007000090080f1d422168007000090200311c0f1d4007000090200311401018007000090222c00c1703c00700009020020e82232800700009020031cc060e8007000090205500c7303c00700009020030080f4f4007000340240800c4d0e8007001130240800c1f0cc007000090222b00c0203c00700009344030080107c007
  | 7, 6, 7 => 0x241000c0f0180560000820c030080f0840070003402408154030e80070000902003004400cc007000340240803c4d088007000090205500c02290007000090200203cc80880070000900c0230c4016800700009020030700f1d40070000900c0203ce5168007000090200303cee0cc007000090222f1e40f01800700009020038b80f01800700009020038b40203c00700009040030080f01800700009020032e40f0fcb87
  | 7, 6, 8 => 0xb0240800c0230c06700009020023483a088007000090205013c0f018007000090201006c0f0180070000900c0f320331680070000806c0203c060840070000b024ea00c4f03c067000000241900c0207c00600009020640080f07c267000000240800c0208c006000090200303c3332800700113024030081f16800700009020890087903c0070000902003008013c80070000800c023ac06084007000090207303c06088007
  | 7, 6, 9 => 0x902003570060e8007000f400c02004060840070000b4b8084b40203c067000090205500c1203c00700034024081540f088007000340242d00c0f018007000090205100c0203c007000090205500d5c03c007000340240824c0303c0070000900c130080107c00700009020fb00c0f0cc007000094400303c0616800700009020c91e40f0fc00700009020a600c0203c007000340240800c0f018057000090200307c3a0cc007
  | 7, 6, 10 => 0xb0240800c0203c677000340200303c0621c0070000b0240800c0203c66700009020038c40f018007000090200303c590cc007000340240800c0f3400070000900c020044016800700009020030080f75000700009020030089e1000070000800c020041f08400700009020c70080f0180070000900c0203cee1680070000902003048060e8007000090223000c0201800700034024080183a088007001130240822403008007
  | 7, 6, 11 => 0x90200303c068de367000090200300a350e800700009020030080689c007000090201203c0608800700034040030780f018007000090215c03c060880070000b0240800c0203c2f70000933c130080f1d4007000090200303cd20cc007000090200300a34018007000090223300c0203c0070000b0d0090200303c3f70000900c0203cca1680070000900c0f0fc33168007000090200f07c33088007000090200300a3203c007
  | 7, 6, 12 => 0x90c8030080101800700009020030080f8f00070000800c0240c060848a70000b0240800c0203e3b7000090200303c361840070000b020030080f184217000080800203c06084007000093a85013c0f0180070000b0240800c02004067000093ec030080f168007000098e80800c0f0180070012e024082240203c0070000900c0207c3a16800700009020030080f8e4007000090b4030080f8e000700009020030080f3944a7
  | 7, 6, 13 => 0x9020031cc0f184007000090080f07c22168007000090200311c0f07c0070000900c2000801018007000094400800c0f1000070000934403004060cc00700009020039000f018007000090200303c7531800700009020030080f8fc0070010800c0203c068f8007000090208900c020e8007000000246b00c020180060000900c0203c5916800700009064030080f1d400700009020031040f01800700009020030080f8f4007
  | 7, 6, 14 => 0x2430240800c0f018007000340240303c06168007000096902900c0203c007000090400303c0631800700009020030700f07c0070000900c02908061680070000900c0203cd21680070000939803008060e800700009020030080f0dc007000090200303c2a0180570000900c0203c065da4170000b0240800c0f1d4337
  | 8, 0, 0 => 0x9020035bc0f018330020000240800ced0082a0180080014b0240800c0203c750020004b80800c0203c0608400800009020fb00c0203c06002000000090205500c020e800700009020030080f0195500200044c09020030080f0fc008000340240800c0f018c60020000240819003008010180080000900c0203cc80185a00200000009021260080f01800700009020030080f07c002e2000020030080f14c06084008000090200203c060cc220020000d0090200304c0f018008
  | 8, 0, 1 => 0x900d6f0080f0185a002000024d1020030080f0180080000002c09020030080f0fdc00020030080f0182208400800009020038a40203c06002000000340240800c0f10000700009020030081c03c0600200059c0902003008010180080000002408008060e822001c0000009020030096301800700000024081540203c22001c00000090b4030080f018007000000240800c0203c06015c000240800c0211c0f018008000340240800c0f01c06002000024ea020030080f100008
  | 8, 0, 2 => 0x9020033b40203c750020000240800c0203e4801800800009020030080f91c06002000024081540300a4603c00800009020030080f184330020000000942003008010180070012e0240800c0203db400200002408914030080f018008000000240800c0f01833001c00024d10200311c0f0180080000800c0203c060840022a0000240800c02004060004a80000900c0203c061694d00200030009020030080f184008000093d00800c02004060020000240800c0203e44018008
  | 8, 0, 3 => 0x90210800c020183a00200002408190030080f0fc0080000902108154030080f0020000000900c0203c06168007000090200303c060cc002e20000264b020030080f01800800009020c900c0203c060020000240800a4603c0608800800009020039280203c060020000240800c0203c065a4008000340240800c4f03c06002000020f900c0203c06084008002490240800c0203c060020000240800cb90080f018008000090205500c0205c0f0020000d00800c020780f018008
  | 8, 0, 4 => 0xb0240800c0203c060ce00044c0902003008060e800800009020030080f018c600200044c090205500c0203c008000000240800c0203c18001c000000902003008610e80070000b30009020030080f01a00052c08420030080f01800800009020030080f018c200200000009020030080f50800700009020035bc0203c4000200052c09020030080f07c008000c00240800c0203d0e00200002c09020030080f004068000000d0090201b03c06001c00024081540303c060cc008
  | 8, 0, 5 => 0x902003009c403c06002000024f4020030080f0fc008000090222400c0203c060020003a80800c0203c0608400800009020640087903c06002000024034540203c0616800800009020030080f0197600200044c090200203c0608800800009020030090303c590020000245500c0203c06168008000000240800c0200475001c000d00933c0800c0f0180080000b0240800c0203c75002000000090200203c610880070000900c0203c06168002e2000024084200203c06088008
  | 8, 0, 6 => 0xbc0240800c0f018330020000240800ced0080f07c00800009020030080f019f00020000000b0240800c020183a7000090200338c0203c060020000000b02408154030080f7000340240800d0303c0600200002408154030080f0e8008000340240800c7903c060020000240800c0203c3f0004a8000000240800c0203cd4001c00025a402003008060e8008000090220300c0203c060020000240800c0230c06168008000000240800c0203c40001c00025a40205500c0203c008
  | 8, 0, 7 => 0x240820c030080f001c000240800c029340f01800800009020030084f03c060020004b809020640080f0180080000902003008400183a00200002408154030080f100008000340240800c0f14c060020000240800c02004061680080024c0240800c0203c060020000000b024080080f018227000090200203c060e8220020000240800c0258c0f018008000340240800c0f0180009a000025a40200203c06088008000340240800c0200406002000000340200303c06084007
  | 8, 0, 8 => 0x240800c0203d5d001c000250800c0203c0101800800009020031e40f0a80600200002573020030080f018008000090200203c40018220020000240800c0203df90180080000b0264e020030080f01a00044c09020030080f184008000000240806c0203c06001c000240819003008060e80080000902055190030080f0020000240800c02004060840080014b0240800c0f018330020004b8340240800c0f018008000000240800c023ac06001c00024cf0200300858018008
  | 8, 0, 9 => 0x340240800c0f01822002000024cf020030080f0180080000902003009ef03c0600200094409020030080f0180080014b024030080f0185a00200002590020030080f018008000095f8030080f0185a002000024ea00c0213c0f0180080000800d6f0080f01821002000024081900203c06088008000090200300a5003c060020000240800e4f0080f018008000000240800c020041f001c0002c09020030080f07c00800000024f400c0200406001c0002c090200300a4603c068
  | 8, 0, 10 => 0x9020033b40f018330020005d0340240800c0f018008000090205500c0203c0012a0000000902003009030188a70000002c09020030080f185c0000009020200080f018007000093d00800c020183a0020000240800c0203cc8168008000093d008154030080f00200002408390030080f100008000340240800c0f0180022a00002c090210800c0203c068000090219400c0203c060020000256d020030080f01800800009020030080f019db0020000261e020030080f018008
  | 8, 0, 11 => 0xc00240800c0203c75002000024080080f018220004a800009020030080f0fc5a0020000240800d2d00801018008000090202900c0203c06002000024f40200203c060880080000052d0800c0203c06001c0094809020030080f01800800000020030080f01821001c000d009020f900c0f018008000000240800c0f01887001c00024083906400c0203c00800009020030090303c060020000d009020030080f0fc0080000b44c09020030080f01a0000240800c020183a0004a8
  | 8, 0, 12 => 0x93440800c02004060020004b809020030080f0180080000800c0203c06084002e200002c09020030080f0183a80000b0240800c029500f01a0000240800e530080f018008000090206400c0203c6100200002c096900800c0203c06800000020030080f3a421001c000240800c0203c750cc008024084206400c0203c0600240000009020036980f0180070000900ced0080f0185a002000024d1020030080f1980080000b024083c4030080f01a00052c09020030080f100008
  | 8, 0, 13 => 0x240800c021d43a001c0002656020030080f01800800034024ea0200303c0600200002408550030080f01800800009020030080f0d806002000000090214700c0203c007000000240800c0203ccb001c00020030080f0182195400800009020be00c0203c060020000000902003004060cc007000090222c154030080f00200002c090200303c060cc0080000002403008c30185a001c000240800c0203c0663400800008154030080f018210020000240800c0203c06858008
  | 8, 0, 14 => 0x9021af00c0203c060020000240800c0203c610004a8001a50240800c0203c400020000000900c020040616800700009020c900c020040600200002c090206400c0203c068000090200300a5703c0600200002c0900c0203c06168008000093d00800c0203c61002000564340240800c0f01800800009020030087303c060020000240800ced0080f100008000340240800c0203c4d00200002c09020030080f10006800009020032e402004060020000240800c0203c06744008
  | 8, 0, 15 => 0xc00240800c0203c1f00200096409020030080f018008000090200300a5803c060020000d00902003008060e800800009020036c80203c0600200000009020030080f39400700009020030080f019810020000d0090205500c0203c00800009020033e00f01833002000024081554700c0203c008001740240800c0203c060020000240800c020183a3cc0080014b024d100c0203c060020000240888c030080f01800800000024080080f1d422001c000240800c1300801018008
  | 8, 1, 0 => 0x90200300801018002fe0000265b020030080f018008000090225a00c0203c060020000240800e090080f01800800000025100200303c06001c000240800c020480f01800800034024080080f018220020000240800d5c0080f01800800009020030080f01871002000024cf020030080f0440080000902003008060e85a00200002408154030080f16800800009020030080f07c33002000001130240800c0207c00700009020f900c0203c06002000024086cc030080f018008
  | 8, 1, 1 => 0x90205500c0203c2a0020000000900c0203cc8168007000090222f00c0203c060020000d009020035bc0f018008000000240800c0f0fc33001c0002408154030080f4480080014b020030080f01821002000024080080f01822168008000000240800c0200440001c00024d1020030080f0fc0080000902003008060e82100200002408154030080f08400800009020030080f01a3e00200002c093d00800c0203c068000090200303c060cd0000200000009020030080f3b8007
  | 8, 1, 2 => 0x24030080f0fc5a001c00000090200203c1f08800700009020c900c0203c3f00200097809020030080f018008000093d00800c0203d1c0020000240800c0203c06974008000093a80800c0203c0600200044c09020030080f1d4008000090200203d12018220020000240800c4f1e40f0180080000900c0203c06169140020000240800e5c0080f01800800009020032e40203c3f00200000009020fb00c0203c007000090200203c060882100200000009020030081f0e8007
  | 8, 1, 3 => 0x24d100c0200406001c000240800c0203cc80180080000933c0804c0203c06002000300090200303c060cc0080000800ced0080f018210020000240800c0f004060cc008000340240800c0203c6100200002403008c303c06168008000090200397c0203c06002000000340240800c0f01800700009020032e40203c062e200000009020030080f348007001590240800c0203c060020000240800c130080f0fc008000090200203c2a018220020000240800c0213c01018008
  | 8, 1, 4 => 0x240800c0220806001c0000009020640080f018267000093440800c020183a002000024d10205500c0203c008000c0024030080f0185a002000024030080f0040616800800034024081540303c06002000024cf0200300801018008000340240800c0f018002e200002408324021e40f018008000090201900c0203c0600200052c09020030080f6e8008000090200327c0203c060020000240800c0203c611680080000002c09020030080f1d5c000240800d2d008060e8008
  | 8, 1, 5 => 0x9020030080f0193c0020000000800c0200406084007000090206400c0203c7500200044c09020030080f07c008000000240800c0216006001c0002c0800c0203c0608400800009020030080f0196a002000024080080f01822980008000000240304c0200406001c0000009020030080f308007000000240800c060e833001c000240800c0240c0101800800000024081540303c33001c000240800c021e4010180080000b0d009020030080f01a000024030080f01833168008
  | 8, 1, 6 => 0x9020030080f00440002000024083245500c0203c0080000b0240800c0203c060860000240800c0f0a806000b88002640240800c0203c06002000000090200f0183308800700009020030084f03c3f0020004b809020130080f018008000090200398c0203c0600200002408988030080f018008002610240800c0203c060020000240800c020040600026800009020032e4020183a00200002c09020030080f0185a8000090205500cb90080f002000024d10200203c06088008
  | 8, 1, 7 => 0x90200340c0f0d80600200002c09020030080f0a80680000002c09020030080f07dc00998340240800c0f018008000099940800c0203c0600200000009020033b42a01800700009020030080f100330020004b80902003008010180080000b0240800c0203d1201a0000240800e530080101800800009020b90080f018220020000240800c13008060e8008000c00240800c0203c400020000000900c020183a16800700009020c900c020183a00200000009154030080f168007
  | 8, 1, 8 => 0x90205500c0203c002fe0000240800c0203c069a40080000975c0800c0f0183300200000009020030080f3a4007000090200300a6803c06002000024cf020030080f0fc008000000240800c1c03c06001c000240800c0203c750004a800009020030080f019de0020000240800e4603c060cc0080000800c0203c060840099e000024f4020030080f1d4008000000240203c060885a001c00000090200311c0f01800700009020c90080f01822002000000090200338c0203c007
  | 8, 1, 9 => 0x9020030090303c3f002000024ea0200313c0f01800800009020030087903c3f002000024cf020030480f01800800009020034540203c06002000024084200303c060cc008000000240800c021003a001c00024d1020030080f184008000099ac0800c0203c060020009a80902003008010180080000902003008010182200200002408154030080f001e580000900c0203c06168c40020000240800c020183a000bf8000090200303c060cc008da00052c340240800c0f018008
  | 8, 1, 10 => 0x9020030080f0fc0009a000000090200203c400880070000b0240800d2d0080f01a0000000800c0203c3f084007001130240800c0f018330020006fc09020030080f01800800009344030080f0040600200000034020030780f018007000090200203c06088002fe00002408190030080f07c00800009020030080f019cc002000000090200303c610cc00700009020030080f100370020000240800c0203c0695400800009020039b00203c060020000240300a4603c06168008
  | 8, 1, 11 => 0x90200303c060cdd600200044c0900c0203c06168008000340240800ced03c060020000240800c0203d07018008000090200304c0203c610020000000900c0203c6116800700009020c900c0203c610020000240800c0213c060e8008000090205500c0213c0f002000024087b0030080f01800800009420030080f0185a0020000240800c020183a9b800800000024cf04c0203c06001c00024083e40300801018008000090200300a6d03c060020000240800cb90080f184008
  | 8, 1, 12 => 0x9020030080f07c0012a000024080084f03c060880080000900c130080f004060020000000b0240800c0f01833700009020e400c0203c06002000024f4020030080f07c008000bc0240800c0203c060020000240800c0f0183a0cc008000090200300a4603c40002000000090200303c0631800700000024083e40214c06001c00025a40200303c060cc00800009020030081e004060020004b809020030080f0fc008000000241900c0203c06001c0002c093440800c0203c068
  | 8, 1, 13 => 0x93a80800c020040600200002408420030080f1000080000933c0800c020183a0020000000902003008bb0180070000933c08154030080f00200000009020030082a07c00700009690030080f0185a0020006b809020030080f018008000340240800c0203c75002000020030080f018330840080000b0240800c0203e6f01a00002c09020032e40203c068000c0020030080f0182100200044c090200300903018008002660240800c0203c06002000020030080f00406084008
  | 8, 1, 14 => 0x240800c020c406001c0052c09020030080f0180080000b0240800c130080f01a0000240800c0203c063c800800009020039c40203c06002000024085f8030080f0180080000002c0900c0203c06169c000240800e700080f0180080000b02408324030080f01a000024030080f0183a168008000090200303c40018330020000256d0205500c0203c00800000024080a4030080f001c0000113020030091201800700009020030080f0fc220020090206400ce00080f018009
  | 8, 1, 15 => 0x2003008060e821001c00024083e4030080f0fc008000000205500c0203c21001c000240800c0240c060e80080000902003008790183a00200002408154030090303c00800009020039c80203c06002000000340240800c010180070000933c080080f018220020000240800c0243c0f0180080000b0d0090200303c06002000024081900303c060cc00800009020030080f1d45a00200044c09020030080f100008000340241000c0203c06002000024083e4031cc0f018008
  | 8, 2, 0 => 0x12e02408154030080f0020000240800ced0080f01800800009020030080f01a74002000024089cc030080f0180080000002c09020030080f101c000240800c0203c400e8008000000200203c0608821001c000246400c0203c0616800800009020030080f10018002000025a4020030080f10000800009020030084f03c61002000024080090303c060880080000902003008060e80009a000024081542900c0203c0080000900c0203c06168f7002000024030080f10006168008
  | 8, 2, 1 => 0x12e024080080f018220020000000902003008c30180070000902154154030080f0020000d009020030080f07c008000099d80800c0203c060020000240800d6f0080101800800000024ea00c4f03c06001c0002c09020039d40203c068001e10240800c0203c060020000240800c4f03c06000b88001a50240800c0203c060020000240800c0f018330004a8000090212600c0203c060020000260b020030080f0180080012e0240800c020183a002000024f40200303c060cc008
  | 8, 2, 2 => 0x90205500c0203c0022a0009a80902003008060e80080026a02408154030080f0020000240800c020183a0880080000900c0203c061680012a00002408190030080f10000800009020030080f07c5a002000024f400c0203c06168008000340240800c0201c0600200002c09020030084f03c06800113024083e403008060020000012e0212d0080f0180070000800c029180f01821002000024cf020030080f184008000093a80800c0203c3f002000024081e8030080f018008
  | 8, 2, 3 => 0x113020030080f01821002000024080080f0182200279800009020030080f1840009a0009a8090200203c06088008000093980800c0203c060020000000800c0203c61084007000d10203200c0203c060020009e009020030080f018008000000240800c0200406001c000240800c0203c0689400800009020030080f01a770020000240800c0240c0f184008000000240800c0203c2f001c000240800c021e40f184008000000240800c0203d36001c00000340240800c0f0fc007
  | 8, 2, 4 => 0x9020032e40203c750020000240800c0200406000b88000090205500c0203c2f0020000240800c0203c40574008000093d00800c0203c4000200052c090200300831018008000000240800c0f1d433001c000240800c7903c06000b88000340240800c0203c0601600002c0933c0800c0203c0680000902003008bb03c06002000024083e403008060e8008000090200203c060880022a000024083e45500c0203c008000099e80800c0203c06002000024d1020030080f1d4008
  | 8, 2, 5 => 0x800c0203c060e82100200002408324030080f1d4008000340240800c1b03c0600200000009020be00c0f018007001a4020030080f018210020000240800c023e00f0180080000b0240800c0240c0f01a0000d0c00240800c0f0180080000b0240800c021e40f01a0000d0090200303c01018008000090205500c02004060020009ec09020030080f0180080012e0240800c0203c610020000240800c02078060e8008000090205500c020780f002000024083e40203c06088008
  | 8, 2, 6 => 0x90200303c060cc5a002000024ea02003008060e800800000024080080f088ca001c0000009020031cc0f018007000093a808154030080f002000000340240800c0f1340070000900c0203c061680090600000009020030080f32000700009020020780f0182200200055c09020030080f018008000090200304c0203c750020000d0090200303c060cc008000000240800c0f0d806001c000000b020030080f018217000090227c00c0203c060020000000900c0203c75168007
  | 8, 2, 7 => 0xd0090205500c0f001c00024083bc030080f018008000090200303c060cc2100200002d2e0240800c0203c06800009020033b40203d190020000d00900c0203c06168008000090200300907004060020000000902003008d20e80070000800c0203c40018210020000240800c029f40f01800800009420030084f03c060020000240800c0203c0645000800009020030099b03c060020000240800c0203c610880080000b0240800c0203c5301a000020030080f0182121c008
  | 8, 2, 8 => 0x9020030080f41806002000024030080f0185a08400800009020030080f9fc0600200000009020030480f018007000000d0090200f01822001c0000009020035700f018007000090200303c2a01833002000000090200303c1f0cc0070000902003008c303c06002000024083e4030080f184008000099f80800c0203c06002000024d1020030080f07c00800008190030080f018210020000240800c0f448060cc008000000d009020030183a001c00024ea0200203c06088008
  | 8, 2, 9 => 0xf4020030080f0182100200030009020030080f01800800009020030084f03c750020000240800c130080f07c0080000900c0203c2a0185a0020000000900c0203c1f16800700009020c900c0203c1f0020005380900c0203c06168008000340240800c0203c4000200052c0902003008010180080000900c0203d120185a0020000240800c0f01a370cc0080000b9a809020030080f01a0000240800c0203c3f000b880000b0240800c0203c0608a0000240800cb90080f07c008
  | 8, 2, 10 => 0x9020030080f019220020000240800e810080f018008000093a80800c0203c610020000240800d2d03c060cc0080000902003009030a806002000000090208900c0203c00700009020030080f0183300200002c09020f900c0203c06800009020f900c0203c9a0020000240800c0203c4016800800009020035bc020183a00200002408154035bc0203c00800009020030080f0192a0020000d009020039180f0180080000800c0203c060840012a00002680020030080f018008
  | 8, 2, 11 => 0x340240806c0203c06002000024034b40203c061680080000002408154030080f001c0002682020030080f01800800009020030080f0a8400020000d1130240800c0f018008000093440800c0f018330020000240800ced008010180080000933c0800c0203c75002000000340240800c0f184007000000240800cb903c062e1c000240800c0203d121000080000b0240800c020780f01a000024085bc0203c0608800800009020030080f1002100200000009398030080f018007
  | 8, 2, 12 => 0x90205500c0203c002e2000024d100c0203c0616800800000020030080f1d421001c0002684020030080f01800800000024080080f01822001c000240800cb903c060cc0080000b024ea020030080f01a0000240800c0240c0f1d4008000340240800c0f0180001600000009020c91e40f018007000090228300c0203c060020000240800c021e40f1d4008000090200303e47018330020000240800c0203c060dc0080000002408304030080f001c000000902003008060e8007
  | 8, 2, 13 => 0xb0240800c0200406002000024032e40203c0616800800009020034b40203c40002000024080080f018229a4008000090200304c0f018330020000000b0d0090200303c067000340240800c0f0183a00200000009020030080119c007000000240303c060cc5a001c00024083240303c060cc008000090205500c020183a0020000240800c0213c0f07c00800009020030080f1d40009a0000d0096900800c0f0180080000902003008060e8002e200052c09020030080f0fc008
  | 8, 2, 14 => 0x93440800c0203c40002000020030080f0185a08400800009020f900c020a8060020000240304c0203c06168008000340240800c0f10006002000024c900c0203c061680080000975c0800c0203c060020000d0090201000c0f01800800009020030081703c060020004b809020030080f1d4008000093a8081400203c060020000d00800c0203c060840080000002408390030080f001c00024081540203c0608800800009a140800c0203c06002000024080080f01822000b88
  | 8, 2, 15 => 0x9020030080f1d422002000024083905500c0203c0080000902003008060e800a26000838340240800c0f018008002880240800c0203c0600200000009020030080f3c8007000090220300c0f01833002000000090200303c400cc0070000800c0203c060868700200002686020030080f01800800009020033b40203c3f0020000d0090206400c0f018008000096900800c0220806002000024d1020030080f0184a8000090200303c060cc002fe000024cf020030080f07c008
  | 8, 3, 0 => 0x9020030080f07c0009a0000000900c0203c40168007000090200300a8a03c060020006b8090205500c0203c00800009020c900c0203c40002000020030080f0a80608400800000020030080f07c21001c00024030080f0185a000bf8000090200303c060cdfc002000024030080f0197616800800009020030090303c1f0020000240800c021e40f07c00800009020032e40203c40002000000090212700c020180070000b0240800d6f0080f01a00044c09020030080f018008
  | 8, 3, 1 => 0x2c09020030080f019c000240800c029500f018008000340240800c0f0180012a00052c0902003008060e800800034024f40200303c060020000240800c0203c067580080014b02408154030080f00200002408154030080f3c800800009020030080f100c2002000024083e4030080f1d4008000090200313c0f0183300200002408a2c030080f018008000093440800c023ac06002000024083c4030080f01800800009020030080f184002e20000240800c130080f100008
  | 8, 3, 2 => 0x9020036980203c06002000024d1020200080f0180080000b02408154030080f01a00000009020030094003c00700009020030080f35006002000024cf0200303c060cc008000090201000c0203c06002000024d9020030080f0180080000900c0213c0f0185a0020000240800c0203c0621c0080014b024080080f0182200200044c09020030080f3d80080012e0240800c0203c1f0020000000902003008010fc00700009020ef00c020040600200002c09020030080f0fc008
  | 8, 3, 3 => 0xd1020030080f018210020003000902003008010180080020e0240800c0203c060020000000902003008063cc00700009020031e40f01833002000000c0020030080f018bf700009020033b4020183a00200044c09064030080f0180080000800c0203c060868c002000024ea020030080f1d4008000090205500ced0080f00200002408190030080f018008000002f0090200303c06001c00024ea020030088401800800009020030080f07c2200200000009020500080f018007
  | 8, 3, 4 => 0xd0090400303c06001c00020032e40203c06084008000090200203c0608a8d00200059c09020030080f01800800009020f900c0203c1f0020000240800c0f0183300026800009020035bc021c8060020000240800c0213c0f10000800009020ed0080f018220020000240800c02004060cc008000000d0090200303c75001c000000800c0f01833084007000090206400c1c03c06002000024cf00c0203c06168008000090200203c0608a740020000240800d0303c060cc008
  | 8, 3, 5 => 0x24081540300801001c0002c0902003008060e80080000900c0203c061680009a00002c090205500c0203c00800000024d100c0203c06129c000200304c0203c060840080012e0240800c0f018330020000240849c030080f0180080000000c0203c0616821001c00020c900c0203c06084008000093d00800c0203c060020000240800c026840f0180080000900c0240c0f0185a002000024030087903c06168008000090200303c530183300200052c09020030080f184008
  | 8, 3, 6 => 0x94400800c0203c060020000240800c021e40f100008000090200303c060cc2200200002d4b0240800c0203c068000093a80800c0203c1f0020004b80900c0203c06168008000090200303c060ce020020000000902002004060880070000b024080080f018220020000d0090200303c061680080000900c0203c530185a0020000261e020030080f1000080000933c0800c0203c400020000240800c027bc0f100008000000240800c021c806001c0086c340240800c0f018008
  | 8, 3, 7 => 0x240800c0221006001c00000080c8030080f01800700009020030080f0fc33002000024080b4030080f018008000090222c00c0203c060020000d0090200303c2a018008000000d0090200303c1f001c000000800c0203c40084007000c00240800c0203c3f0020000240800e8e0080f018008000090200303c060cc0022a0000240800c0240c0f1000080026a0240800c0f018330020000240800ced0080f18400800009344030084f03c06002000024f90b4030080f018008
  | 8, 3, 8 => 0x1830240800c0203c06002000020030084f03c060840080000b0240800ced0080f01a00000009020030080f41800700009021bd00c0203c0600200000009040030080f018007000000240800c0203d02001c0000009364030080f0180070000933cd100c0203c060020004b809020030080f1000080000900c0203c061680022a0009a80900c0203c06168008000000d0090200301c06001c00024083e40303c060cc00800009020030080f14c40002000024030080f01822168008
  | 8, 3, 9 => 0xd0090200303c06015c0086c09020030080f018008001130240800c02004060020000d009020030080f01800800009020030080f1d4002e2000024f900c0203c06168008000000240800c0200461001c000240800e8f0080f018008000093a80800c0203c940020000000b0240800c0203d097000000240800c020fc3a001c000240800c0203c400e40080000b0240800c0203c610020000240800c0203c063cc00800009020030780f01833002000024084200300801018008
  | 8, 3, 10 => 0x90205500c0203c01002000025a4020030080101800800034024d10200303c0600200033c0800c0203c06084008000093a80800c0f0183300200002692020030080f0180080000900c020780f0185a0020000000902003008060f40070026a0240800c0203c400020000240800c020183aa4400800009020030080f0185a002000024083e4030090301800800000024080080f0fc22001c000240800c0203c40088008002900240800c0203c0600200000009020030080f2bc007
  | 8, 3, 11 => 0x200303c0608487001c00a4c09020030080f018008000340240800cb903c060020000240800c0203c401c40080000902003008060e83300200002408154030080f0cc0080000800c0240c0f01821002000024ea00c0203c06168008000094d40800c0203c06002000020030087903c0608400800000024080b0030080f001c0053809020030080f01800800009020f900c0203c400020003000902003008060e80080000002c090200300801019c00300090205500c0203c008
  | 8, 3, 12 => 0x340240303c0616800700034024083240303c0600200000009020030080f484007000090200300801100060020000240800c0203c068dc00800009020030081e03c40002000020030080f01821000268000000240800c0201c06001c00300090200203c0608800800009020030080f3b80600200000009020030080f0dc007000000240800c0203d1f001c000240800c020183a488008000090200203c01018220020000240800e090080f100008
  | 9, 0, 0 => 0x240800c0203c530180080240800c0203c060002680000800c0203c060840070240800c0240c0f0180080240800c021e40f018008024cf020030080f0180080240800c0213c0f01800800009020030080f1000070240800c0203c06000bf80240800c130080f0180080000900c0203c0616800702408324030080f0180080240800cb90080f018008000090200303c060cc007024d1020030080f0180080240800d2d0080f018008
  | 9, 0, 1 => 0x9020030080101800702c09020030080f0180080240800ced0080f01800852c09020030080f01800802408154030080f0180080240800c0203c06000b8800009020030080f0180070240800d6f0080f018008000340240800c0f018007024ea020030080f0180080240800c020780f018008024083e4030080f0180080240800c0203c060008a89a809020030080f0180080240800c0203c060880084b809020030080f018008
  | 9, 0, 2 => 0x2408190030080f0180080240800c0203c400180080000b0240800c0203c0670240800c0203c060e8008025a4020030080f01800844c09020030080f01800800009020030080f18400702408420030080f0180080240800c029180f018008000090200203c060880070000902003008060e8007000090205500c0203c0070240800c0203c060cc00830009020030080f0180080240800c0203c0101800800009020030080f0fc007
  | 9, 0, 3 => 0x240800c0203c2a01800800009020030080f07c0070240800c0203d120180080240800c0203c060840080240800c0203c061680080d009020030080f01800800009020030080f1d40070240800c0203c060004a8024f4020030080f018008
  | 10, 0, 0 => 0x9020030080f018007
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
  | 0, 0 => 0xfc038383c3c39c000fbccce32cce328707333335ae32e7200fc000ffc00000000000000000000000000007070000000000000ff000ff00000003fffc00fff03f00fc000ffc3fc03fc03e0fc0fbff003c000003838000000003cfc0ffffffffffc0000000000000000
  | 0, 1 => 0xf003cf0fc338383c3c39c03cffcfffff00ffc00000000000000000f0fc3f003cc7c7fc3c06303c03cfffff0000007070000000fffe4000000000003fffffffffffffffff003cf0fc300003c3c31803ce7c00000000003ffffffffff000000fffff000003fffc000000ffffc0
  | 0, 2 => 0xe0000e3007003fc0340fc0e3ff0030f0fc238003c3c39803cffcfffff0000000000000000fffe4000000000003ffffc3c39c000000ff0000000000000000000fff00000fc0000003fc03fc0000fc0fbfcce32cc00007073333000e32e7200fc0000003fffc000000fc0f80
  | 0, 3 => 0xc0030c0e0200003030318030e7000000000003fc03fc03e0000000000000000007073ffff5a00000000fc000ffc00003fc0000fc003f000000000000003fffc00fc003fff03ffffffc0003ffffff03f07ff003c000003fffc00000003cfc0f003cf0fc300003030318030e70
  | 0, 4 => 0xfc000ffc00003fffc00fc003fff000ff00000000000000000000fffffff00007073333000e32e72ff03fff003ffffffffffffffffff003cf0fc30000303031803cffc00fff00fffffffc0003ff000fc0ffffffffffc0000000000ffffffff000ff00000000000000fff000
  | 0, 5 => 0xf0030f0e0200003c3c31803ce7cff0000000007070000000fff000ff03c0000038380000000ffffc0ff000ff00007073ffff5afff03ff0e30f0e3207003ffc358ffce7f0000000fc038003c00380000fbcffe320000007070000000fffe4000fff00fffc0003fffc00000fc0
  | 0, 6 => 0xfffff0000007070000000e32e4000fc000ffc38003c00380000fbcc0030c0fc200003c30318030e7c00fc000ffc3fffffffffffc0fbfff03fff003c03fc03fc1f03f04000000000003fffc000000000000f003c0000038383c3c39c03cfc0000000000038380000000000f80
  | 0, 7 => 0x331cd331cd78f8ccccca51cd18dffffffffffffffc0003ff03ffc00ffc3fffffc7c7ffffffffc303f000000000000003fc0000fc003f0000000fc038383c00380000fbc0ffc30f03cc7c7c3c3c63fc3003ff000ff00000003333000e32032ff000ff00000003333000fff032
  | 0, 8 => 0xfc000ffc3fc00000000fc0f80f003cf0fc338383c3c39c000fbc000000000038003fc0000fc0fbf00e000000007070000000e00e00ffe32ffe3287070000000fffe40ffe32f0e0207073c3c318fffe7c00fc000ffc07003fc0340fc0e3fffffffffffc707333335ae32e72
  | 0, 9 => 0xfc0000003fc00000000fc0f80f0ffcf0fff07003330358e30e7200e0000e300707333335ae00e32ff0000000000003fffc00fff03fffffffffffc7070000000fffe40fffff0000000000000000000000fffff0000000003ffffff00003f000000000007070000000000000
  | 0, 10 => 0xffffff8f8fffffff0001bff003cc0e020000303031803cff0ffe32ffe3287073ffff5afffe7f0000000fc038383ffff9cfc0fbff0000f000000003c3c00003c03cc0030c0e0200003ff0318ff0e7fff030c0e0200003030318fffe70ff0000000000003fc0000fff03f
  | 0, 11 => 0xfffff0000007070000000fff00000fc000ffc3fffffc03e0fc0fbf0000000e0000003030318000e30f0000f000000003fffc00ffc03fff03fff003ffc03fc03e003f04000000fffffc0003ffffff00003fcce32cce3280003030318030e70f003cf000038383c3c00003cffc
  | 0, 12 => 0xc00300000000000000000030e40cce32cce3287070000000e32e400003f00003c03fffc001ffc007fffffffffffc0003fffc00fff03fff03cff0003838000000003cfc000fc000ffc3f003f003c0e00fbe00000000000707333335a000000fffff000003fffc000000fc0f80
  | 0, 13 => 0xfffc0000003fffc000000ffff80ff000ff00000003c3c00003c03c00fc000e303fc03fc0340fc0fbfff0300000000000000000fffe40f003c000003838000000003cfc0ffe3e000003f3f0000000ffffc0c0ff0c0ffe00003030318030e7000fff00ffffffffffffff000fff
  | 0, 14 => 0xe0000ff03f003fc03c0fc0fbff003c000000000000000003ce40cce320000007070000000e32e4000fc000ffc3fffc000000fc0f800000000fc038003fc0380fc0fbfc0030c0fc238003c30398030ffc00fc000ffc07003300340e00e32ff000ff00000003c3c000fff03c
  | 0, 15 => 0xff03fff003c707333335a03f040ff000ff00000003ffff18fff03f00fc000ffc0707333335ae00e32ffffffffffc0003ffffffffffff00fc0000003fffffffc00fc0fbffffc0000003fc00000000ffff80000000000000003fc0000fc003ff003c0f03cf83803c3c6303cfc3
  | 1, 0 => 0xfc000ffc00000000000fc0fbf00fc000ffc07073ffff5afc0e3fffff2000003fc70000000ffffc0f003c00fc038383c0038003cffcffe32ff00007073fffc00fffe7ff003cc0e023838303031803cff000fc0ff003ffc0003fc1ffc0f8000000fffffffffc00000000003f
  | 1, 1 => 0xffffffffffc0000000000030e400f0030ffc0f807fc03f83003fbc000000000038383c3c39c00000000fc000ffc07073ff335afc003f00fc000ffc38383c3c39c000fbcf003cf0fc300000000000000000ff030ffe0200003ffff18fffe7fc0030c0fc200003030318030ffc
  | 1, 2 => 0xfffc0ffffc0000000000000000000fc0000003fffc000000fc0f80ff000ff0003fffc0003ff000fc0cce3200e3007073300340e32e72cce32cce3287073ffff5aff2e7ff003cf0fc307c7c3c3c63fc30030000000fc038003c00380000fbccc030cce0200003030318030e70
  | 1, 3 => 0xffffffffffc0000000000fff000f003cf0fc338003c30398030ffc0ffc30f03cffffcfcfce7fc3003ff0000000000000000000fff0000ffc30f03cf8383c3c39cfc3003cc030cce0200003333318e32e72ffe32ffe328707333335afffe72ccff2ccffe8707333335ae32e72
  | 1, 4 => 0xc0030fffffc0003ffffff030e7f00e0000e3007073ffff5afc0e3fff03c0000000000000000fffe40f003cf0e0238383c3c31803cffc00fc000ffc003fc03fc1f03f040fffffff03fc7c7c3c3c63fff043f0ffcf0fff00000000000000000f0000f0fc038383c3c39c03cfbc
  | 1, 5 => 0xffffffffffc0003030318030e70ffe3e0000007070000000fffe40ff00000fffc00000003fffff000ff03f00ffc003fffc03e003f07fffe3200e3007073fc0340fffe7f001cdffffff8f8fffffff0001bfff030ff00000003fffc00fffe7f000000000000000000000ffffff
  | 1, 6 => 0x3fffc000000000f80fffffff00007073fffc00fffe7ff003c000000000000000003cfc00000000fc038383c3c39c000fbcffff20000007070000000fffe400ffc3fffffc7c7ffffffffc303fff000ff00000003fffc00fc003f0ffc3fffffc0003fffffffc303f
  | 1, 7 => 0xfc000ffc3fc03ffffe0fc0fbffffffc0e0200003030318030e70ff03fff003fffffffffff03f040ff03cfffc338383c3c39c03cffc000000000038f8c0000a5000180ffffffffffffc03fc03e0fc0fbf00fc000ffc00000000000000000
  | 1, 8 => 0xff03fff003c0003fffc00fff07fff03fff003c000000000003f04000fc000ffc3fc73ff33fafc0fbf00000ff00000003fffc0000003ff003cffffff8383ffffff03cfff000000000038f8ccccca51cd18dcce32cce3287073ffff5ae32e72fffffffffffffffffffff000000
  | 1, 9 => 0xfffffff0003fffffffc00fffffff003cfffc338383ffff9c03cfff000000000007073ff335afc003f00000000003ffffffffff00003f3000c301c138380c0c08400c18c00e3200e328707000035a000e40fffc0ffffc3fc03ffffe0ffffbfcce32fffffc7073ffffffe32e7f
  | 1, 10 => 0xffc30000007c7c3c3c63fc300000fc3fffffc7c7fffffff00003f00fc0000003fc03fc03e0fc0fbfffe32ffe328707333335ae32e7200fc000ffc3fc73fffffafc0fbfcfff3cfe3ec7c7f3f3f7bff3e73ffffffffffffffc000000ffffc0ffe3fffe33c707333335ae3fe72
  | 1, 11 => 0xccff2000003fffc000000ff2fc000000f0fc300003ffffff00003c00000000003fffffffffffc0fbfffe32ffe3280003c3c31803ce7cc0030cce328000333335a030e72ffe32ffe328707333335afffe7ffffff000003fffc000000ffffc0f003c000003838000000003cfc0
  | 1, 12 => 0xcc032cc0028707333335a032040fffffff0003fffc000000ffffc0ffffffffffc7070000000e32e40ffffffffffc7073ffff5afffe7fcce32cce3287073ff335aff2e7fff03c000003838000000003cfc0cfff30000007c7c000000ff3e40000000000000003fffc00000000
  | 1, 13 => 0xff03cff00038383fffc00fffffffffffcce328707333335ae32e72f0ffcf0fff3ff83ffc3fcffcfff00fc000ffc3fc03300340fc0fb2f003cf0fc33838000000003cfc0fffff00ffc3fffffc03e0ffffffffffffffffc707333335afffffff003c000003838000000003cfc0
  | 1, 14 => 0xf0fc300003c3c39c00003cc0030c0e020707333335a030e70cce32ffe3287073ffff5ae32e7fffffff0fc33ffffc3c39cfffffc0ffc30000007c7c000000fc3000001cd001cd78f8c0000a500018000000000003fffc000000ffffc0cce320000007073fc0000ff2e7f
  | 1, 15 => 0xff03fff003c7ffc3ffc7ffff04300fc000ffc3fc03fc03e0fc0f8000fc000ffc0707333335a000000ff03fff003c03fc03fc1f03f040ffe32cce328707333335afffe72ff000ff003c0003fffc1ffff03fff03cfffc338383ffff9cffffffff03ffffc3f83ffc3ff9f03fffc
  | 2, 0 => 0xfffffffffff838000000003cfc0ccff2ccffe8707333335ae32e72ccfffccfffc707333335ae32e72001c0001cc38f8ccccca51c018dfffffffffff8383c3c39c03cffcffffffffffc707333335a000000cfff3cce3287c7f33335aff3e72f003cf00030038003c01c03c040
  | 2, 1 => 0xffffffffffffc00000000fc0f80cce32cce328707333335a00000000fc000ffc3fc7ffc3fe3fc0fbf000000000038f8ccccca5ffffffccff2ccffe80000000000000000ff000ff00038f8ffffca5fff1bf00000000000707333335ae32e7200000000003fffc000000000000
  | 2, 2 => 0xff03cfffc300003ffff18fffe7fffffffffffc7073ffff5a00000000fc0fffffffc03fffffffc0fbf0000000ffc00003fc03e000003ff003cf0fc33ffffffffff03cffc000000000038383c3c39c000000fffffcce328707333335afffe7200fc000ffc3fffffc03e0fc0fbf
  | 2, 3 => 0x331cd0000038f8c0000001cd1800ffc30003c07c7c3c0060fc3003ff03fff003c007c003c0303f040cce32c0e0207073030318e32e70ff000000000707333335afff000331cd301c138f8cc0c0841cd18cc0e30c0e3207003330358e30e72fffff0f03cffffc000000ffffc0
  | 2, 4 => 0xf003cf0fc338383ffff9c03cffcff000ff00000003fffc00fff03ffffffff03fc7ffc03fc7f03f040ffffffffffc7073ff335aff2e7f00000000003ffff33335a00000000fc00003c07c003c0060fc0003000000000038f8ccccca5000000ff03fff003c03fc00000003f040
  | 2, 5 => 0xccff20000007070000000e32e40ff000ff0003fffffffffffff03f000000000000003fffc00000000ffe32ffe3287073ffff5afffe7ff003c00fc038383c3c39c03cffc00000000003fffc0003ff000fc0ff000ff00007073ffff5afffe7ffffffff003ffffc000000ffffc0
  | 2, 6 => 0xff03fff003c03fffffc1f03f040fce3efcff38707333335ae32e72fffff00ffc3fffc000000ffffc0330003300038f8ccccca51cd00dfffff000000707000000000000000fff00fffc707000035a000e40fffff0000000000000000030e40f003cf00033838003c01c03cfc0
  | 2, 7 => 0xfff00ffc3fffc0003e0000fc000000331cd78f8ccccca51cd18dccff2cce3e87c733f337aff2e730f0030f000c007c003c03003000c0030f0fc300003c3c39c030e7cffe32fffffc7073fffffffffe7ff003cf0fc338383ffffff03cfff001cd001cd78f8ccccca51cd18d
  | 2, 8 => 0x7073ffff5a000000ff000f000000003c3c000fff03ccfff3cfe3ec707333335ae32e72ff03fff003c03fc03fc1f03f04000fc0000003fffffffffffc0fbfcce32cce328707333335ae32e72ffffffffffc0000000000ffffc0fce32fce3287073f3f35ae3ee7e
  | 2, 9 => 0xfffffc0003ffffff00003f00000ffffffffffffffff00003f000000000000003ffffff00000000fc300ffcffc7ffc03e3fc0fbffffff000003ffffffffffffffc0ff000ff0000707333335a000000f003cfffc3f8383c3ff9f03cffccce32cc0028707003301ae32e40
  | 2, 10 => 0xfc0000003fffffffffffc0f8000fff00fffffffc0003ff000fc0000000f03cc00003c3c63000003ffe3effff3bf3f3ffffdefffffff003cffffff8383c3c39c03cffcccff200ffc07070000000e32e40ff030ffe0200003030318030e70000000000007070000000000000
  | 2, 11 => 0xffffc000003ff80000000ffffc00ffc30f00007c7c3c3c00fc300300000000000707333335a00000000fc000ffc3fc03fc03e0fc0fbfff03fff003c000003fc1f03f040ff03fff003f83ffc3ff9f03f040ffffffffffffffffffffffc0fbf001cd331cd78f8ccccca500018d
  | 2, 12 => 0xf003c000003ffffffffff03cfc0cfff3cfe3ec707333335aff3e73fffff000003fffc00000003cfc0fffffff003ffffc000000ffffc0f003cf0fc338383c3c39c03cffcf003cf0fff38383ffc3fc03cfffffe3fffe33c707333335ae32e72cce32ffe33c707333ff5fe32e72
  | 2, 13 => 0xccff2ccffebfc73ff33faff2ffffffffffffff8380c0c08400c18cfffffffe32bffffffff5affffffffe3effff387073ffff5afffe7ff303df3fc37838fc3cf9d03dffc000000000007c7c3c3c63fc3003000000000000003ffffff00003ffffff000000707333335ae32e40
  | 2, 14 => 0x331cd331cd78380c0c08400c18cffffffffffc0003ffffff00003f00000fffffc0003ffffff00003ffffc0ffffc3ffffffffffffffbffffff000003fffffc0000ffffff000000000007c7f3f3f7b000000ffffffffffc7073ffff5afff03fcc032cce028007303331a032e70
  | 2, 15 => 0xfffff000003fffc000000fff000ff000fffffc0003fffffffff03ffce3e000003fffc000000e3efc0ffe320000007073ffff5afffe4000fc000ffc3fffffffffffc0fbf00000cce328707333335a00003200fc000ffc3fc03fc0000fc0fbf0000000ffc00003ffffff00003f
  | 3, 0 => 0xff03fff003c000003fc0003f000fffffffffff8f8ccccca5000000cce32cce3287073ffffffe32e7ff003cf0ffff8383c3c3ff03cffc0000000fc03ffffffffff000fbcfce3efcff38707333335ae3effe000000000000000000000ffffff00fc000ffc38000000000000f80
  | 3, 1 => 0x3fffcfcfce7fcf18f00fc00000000003fc0000fc003f00000ff003c000003fc1f00000000fc0000003fc00000000fc0f80cce32ccfffc70733333ffe32e72ffffffffffc0003c3c31803ce7c000000000007070000000e32e40ff03fff000003fc03fc0003f040
  | 3, 2 => 0xffc30c03087c7c303042fc30020ffc30f03cc7c7c000063fc30030ffc30f03cc7c7c000000fc3000ff03cf0fc338383c3c39cfffffc331cd0000038f8ccccca51cd180ffffffffffc707333335afffe72ff03ffffffc03fc03ffff03f040f003cf0fc33ffffc3c39c03cffc
  | 3, 3 => 0x7073ffff5afffe7f00fc000ffc3fc03fc03e0fc003ffffffffe3287073ffff5afffe7ffffff0f03cffffc000000ffffc3f0ffcf0fff38383c3c39c03cffc00fc000ffc00003c0000000003cccff2ccffe8707333335aff2fff00fcf001fdffffc0000e7000180
  | 3, 4 => 0xffe320000007070000000e32e4000fc000ffc3ff83ffc3fcfc0fbffffffffffffffffffffffe32e72fffffcce32bffff33335afffff2ff03fff003c0003fffc00fff03fffffffffffc000000000003f040ffffffffffc0003fc0000fc003ff0ffc000003fffc000000ffcfc0
  | 3, 5 => 0xff000000003fffc000000fff000ffe32ffe32bfffffffffffffe7f00fc000ffc3fffffc03fffc0fffff03cfffc338383c3ff9c03fffc00fc000fffffc03fc03fffc0fbf000000000000003030318000000001cd00ffff8f8c0003ff00018000fc30003cc7c7c3c3c63fc3003
  | 3, 6 => 0xff000ff00000003fffffffff03f00fc000ffc3fffc0003ff000f8000fc000fc03fc03fc0380fc0fbfcc000cc0000707333335ae32032ffffffffffffffc000000000000fffff0000000000000000fff000ffffff0fc307073030318e32e7000fc000ffc3fc7ffc3fe3fc3fbf
  | 3, 7 => 0xff000ff0003ffffffffff000000ff03ffffc3f8383c3c39c03fffcfffc0ff0003fc03fffc00ffffbf00000fffffc7073ffffff00003f3300d3300178f8ccccca51cd18dcce32000000707333335ae32e40ff000ff0000707333335ae32032f003cf0fc30707333335a030e70
  | 3, 8 => 0xff00cff1c138383fffc84fff1bf00fff00ffff8f8c0000a5000fc0c0030c0fc238383c3c39c030ffc0000000fc03fc03fc03e0000fbcff000fffffc0003ffffff00003fffffffffffc707333335ae00e32ff03fff003ffffc03ffff03ffc0ffffffffffc7073ffffffe32e7f
  | 3, 9 => 0xcfc20c03c87c703c3062fc2003fffff000000707333335a000000fffffcce328707333335afffff200fc30003cc7c7c000063000000ff03cff0030038003fc1c03f040cce32fffffc707333335ae32e72ff03fff003c03ffffffff03f07f001cd0000038f8c000000000180
  | 3, 10 => 0xfffffff003ffffc03fc1fffffc0ff03f00000003fc00000003f040fffff0003cffffc000063ffffc0cce32ccffe87073ff33fae32e7f00000ffffff8f8fffffff1cd1bffffff0000007070000000ffffc0ff03ffffffc03ffffffff03f07fff03fff003c038003c01c03c040
  | 3, 11 => 0xffe32ffe328707333ff5ae3fe720000000fffc00000003ff000000cce32cce3287073ffffffe32e7200fc000ffc3fc03fffffffc0fbf0ffc30f03cc0000000000fc3003fffffffffff8f8c0000001cd180ff03fff003c03fc00001f03f04000fc000ffc3ffffffffff000fbc
  | 3, 12 => 0xcce32cce3287073ffff5afffe7fcce32fcff387073f3f3dee32e7effe32ffe3280000000000000000ffffffffffc7073ffff5ae32e723300c331c138380cccc841cd18df003cf3fcf78383cfcfbd03cffdf0000f00003ffffffffff03c03c000000000007073ffffff000000
  | 3, 13 => 0xffffffffffff3f3f3f3dee3effe0000000fc03fffffffffffc0fbfcce32cce3287c7f3f3f7be32e72fffff000003fffc000000000000ffe32ff00007070000000e32e40ff000ff00000003fffffffff03f0000000fffc0003ffffff00003fffffffffffc707000035a000e40
  | 3, 14 => 0xfffc300003ffff9c00003fcce32cc00007070000000e32e40cce32fffffc707333335ae32e7fffe32ffe3287073ffff5a000000ffffffffffc707333335ae32e72331cd331cd78f8c00cca500d180cce32cce3287c7f3f3f7bff3e730003f00003c03fc00001f000040
  | 3, 15 => 0xff1cdff00038f8ffffc00fff1bf00000000003ffffc3c39c000000ffffffffffc0003ffff18fffe7f0000000000003fc03fc1f00000000fc000ffc3fffffffffffc003f000000000038f8c0000001cd180fffffffffff8003c00380000fbcffe00ffe3007073ffff5afffe3f
  | 4, 0 => 0xfffff0000038380000000ffffc0ff000ff00038f8ffffca5fff03ff003cf0fc33838303031803cff0ffff2ffffe87073ffff5afffe7fff03fff003c03fffffc1ffff07fff000ff0000000003fc0003f000331cd331cd78f8ccccca5000000fffffffffff8f8c0000a5000180
  | 4, 1 => 0xff03c000003fffc000000ffffc0f0ffcf0fff3ffffffffffffcfff00fc000ffc3fffffc03fffc0fbfff03ffffc3f8383c3c39c03cffcfffffffffffffffc3c39cfffffcccff3cce3ec7c7f33337be32e72ffffffffffffc73ff33faff2fff00fc000ffc3fc03c00380fc0fbc
  | 4, 2 => 0xf003cf00003838000000003cfc00000000000003fc03fc1f03f040ff03cfffc300003333318e32e72cc000cc00000003fffc00ff203fff000ff00007073ffff5afff03f3000c301c138f8ccccca500c18c00fff00fffffffc000000000fc0f003cffffff8383c3c39c03cfff
  | 4, 3 => 0xfc03fc03fc03e0fc0fbffffffffffffffff33335afffff2cce32cce328707333335affffff331cd001cc38f8ccc00a01cd18dfffff00ffc3ffffffffffffffff00fc000ffc3fc03fffffffc0fbf301cc301cd38f80ccc0a41cc18dc00300000007070000000030e40
  | 4, 4 => 0xfc00003c07c7c3c3c63fc0003ccff2ccffe87073ff335aff2e7f00fff00fffc0000000000000fc0ff000ff00038383ffff9cfff03ffffc0ffffc00003fffc00fff03fcfe33cfe32c707f333f5be33e72fffff00ffc07073300340e32e72000000000038f8fffffff1cd1bf
  | 4, 5 => 0xff000fffc038003ffff80ffffbf00fc000ffc3fc03fc03e0000fbccce320000007070000000ff2e40ffff2ffffebfc73fffffaffffffffffffffffc7073fffc00fffe7f00fc000ffc00000000000fc0000f003cf0fc338383ffc39cffcfff0ffc30f03cc7c7c3c3c63fc3003
  | 4, 6 => 0xffffffffffc03fc03fc1f03f040ff03fff003c0000000000000000cfe32cfe32870733f3f5aff3e73f003c000003838000000003cfc0f0030f0e0207073ffff5a03ce7cffffffffffc7073f3f35ae3ee7e00fc000ffc38003fc0380fc0fbff003c0000038383fffc0003cfc0
  | 4, 7 => 0xcce32cfe3ec70733f3f7be32e7300000fffffc000000000000003f331cd331cd78f8c0000001cd180331cd3300038f8ccccc001cd18d00000000000707333335a000000ff03fff003ffffc03fc1f03f040ccfffccfffc707333335ae32ff2cc0300000000000000000e32e40
  | 4, 8 => 0xffe3fffe33c73ff33ff5fe3fe72fce3efcff3bf3f3f3f3dee3effeffffcfffff3ff83fffffcfffffffffff000003838000000003cfc000fc000ffc3fffffffffffc0f80f003cf0fc338383ffffff03cffc00000fffffc00000000000000000000000fc000003fc0000fc003f
  | 4, 9 => 0xf0ffc000003ff80000000ffcfc000000000003ffffffffff00000000fc000fc03fc03c00380fc0fbcff000000003fffffffffffff000ffffffffc33ffffffff9cfffffff0ffcf0fff3fc03fc03e0fc0fbffce3efcff3bffffffffffe3effefffffffffff8383c3c39c000000
  | 4, 10 => 0xfc000ffc3fc03fc03e0000000fffff000003fffffffc00ffffc0fffff0000000000000000ffffc000000000003fc03fc03e0fc0fbff0ffc00ffc3ff83fc03e0ffcffff003cf0fc33ffffffffff000000fffff000003ffffffffff000000ffffff0fc338383c3c39c03cffc
  | 4, 11 => 0xffffffffffc0003fffc00000000ffffffffffffffffffffffff03f3300d330014038c00cc0500d000fcffefcfffbfff3fff3feffefffffffff0fc33fffc000000ffffc0fffc000ffc3fc03fc03e0ffffbfff03cfffc33fffffffffffffffffffff000003fc00000000fc0f80
  | 4, 12 => 0xffffffffffc0000000000000000ccff2ccffebffffffffffff2ffffffff000003fffffc03e0ffffc0ffffff0fc33fffffffffffffffcf003cf0fc33ff83ffc3fc03cffcfffffff00000003fffc00fff03ffffffcce32bfffffffffffffff200000000003fffc0003ff000000
  | 4, 13 => 0x38383c3c39c03cffc000000000007c7c3c3c6300000000fc0000003fc03fc03e0fc0f80f0ffcf0fc33ff83c3c39cffcffcffffff0fff3ffffffc3fcffffffcce32cce32bffffffffffe32e7200fff000003fffc000000000fc000fc000e303fc03300340fc0fb2
  | 4, 14 => 0x331cd40000cccca500000dfffffccffebffffff33faffffff000000000000003fffc00fff03f00fc000ffc3fc000003e0000f80ff03cfffc300003fffc00fff03ffffffffffffff83ffc3fcffcfffccff2000003fc70000000ff2fc0f0fc0f0ffc3fc03ffc3e0ffcfbf
  | 4, 15 => 0xffffffffffc0003c3c00003c03cfffffffffc3ffffffffe0ffffff00000000003fc03fc03e0fc003ffffffffffff8383ffff9cfffffffffffff0003fffffffffffffffffffff00fc03ffffc00380fffffc00fff00fffc000000000000000000000000003fffffffffffc003f
  | 5, 0 => 0xff000ff00000000000000fff03fffffffcff3bfffff3f3defffffeffffff00003ffffc3c000fffffcffffffffffffffffc03e0ffffffff000ff0003fc03ffffe0fff03fff000ff0003fffffffc00fff03ffffc0ffffc3fc03fc03e0fc0fbffffff000003ffffc3c39cffffc0
  | 5, 1 => 0xccff2cce32bfc7333335aff2ff2fffff00ffc3fc03fc03e0fc0fbf0003c00fc33838000039c000fc0f003cf0fc30000000000003cffcffffffffffffc03ffffe0ffffbfffffffffffffc03fc03e00000000ffc30f03cc0000000000000000fffffffffffffffffffffffffc0
  | 5, 2 => 0xfffffffffffffffffffff03cffcffffffffffffffffffc00ffffff0f0000f000000003c3c00fc300300fc000ffc3ffffffffff000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf027cf0fc339393c3c39c27cffccce32cce328f0f333335ae32e72ffffffffffe4a4aaaaaf790092baa92baa92bfffffffffff4ab440ff480ff25412527fffc00fff2bf55fd455ffc3fc03fc03e0fd4fbff027c004803939141410827cfd4ffffffffffe4a4aaaaaf790092b
  | 0, 1 => 0xf027cf0fc339393c3c39c27cffcffffffffffe4a4aaaaaf790092bf0903f0268d494bc3c06327c2bcfffff004803fffd555508ffffd400000000001b5b55555086ff6d4f027cf0fc339393c3c39c27cffcaa92baa92bfffffffffff4ab440fffff004803fffd555508ffffd4
  | 0, 2 => 0x55e9055e741f403fc0340fd4ebff0274f0fc239193c3c39827cffcfffff004803fffd555508ffffd4aa92baa92bfffffffffff4ab440ff4800000012525555400fff29455fd4556d43fc03fc0100fd4fbfcce32cc6100f0f3333108e32e72fffff004803fffd555508ffffd4
  | 0, 3 => 0xc0230c0e0209093030318230e7000900009283fc03fc03e0480400aa92baa92bfffffffffff4ab44055fd455ffc36c03fc02e0fd4bbfff480ff25412527fffc00fff2bf00000ffb7fc0002aaaaf700002bfab7f004803fffd5555086fffd4f027cf0fc32929383839c230f78
  | 0, 4 => 0xfffffffffff6f6ffffef7fffbbfff480ff25400002aaa80090002bfffffff6d42fafbbbb908f32f7b00000000001b5b55555086ff6d4d0274d0ec209093030318274ffc00b7f00dabedad80003ff000d40556d4556d400000000000b54bbfff480ff25412527fffc00fff2bf
  | 0, 5 => 0xf0230f0e4219193c3c31827cefcffca2000001f5f5555508fff6d4ff6fc004803b7b5555508ffffd4ffca2ffa769f5f7ffff5afff6fff5eb0f5e761f593ffc358ffceff5025450fc039003c00380254fbcffeb2004001f5f5555508fffed4aa254aa48012527fffc004ab900
  | 0, 6 => 0xfffff004802faf9111108f32f5055fd455ffc3d803e803e0b54fbfd0274d0fc239093c30398274ffcfffffffffffffffffffffffffffaa02baa003c03fc03fc1f02b040aa92baa92bfffffffffff4ab440f027ca0d8339393c3c39c27cfd4f027c004803939141410827cfd4
  | 0, 7 => 0x331cd331cd70f0ccccca51cd18d00b7f00dabedad80003ff000d400fd83ffb7fc6c6ebebef7d8302bff4805525412527fd5400fff2bff027c50fc039393c1438827cffc0fd830f03cc6c6c3c3c63d83003ff480ff25402023bbb800f3223bff480ff25412527fffc00fff2bf
  | 0, 8 => 0x55fd455ffc3fc03fc03e0fd4fbff027cf0fc339393c3c39c27cffc556d4556d43b403fc0100fd4fbfcce32004000f0f1111108e32e50ffeb2ffe769f5f7ffff5afffeffffeb2f0e421f5f7d7d718fffefc55fd455ffc3fc03fc03e0fd4fbfffffffffffefafbbbbbfff32f7b
  | 0, 9 => 0x55fd4004803fc01540100fd4f94f5ffcf5fff2fa93bb83fcf30f7bcce32cce328f0f333335ae32e72ff480ff25412527fffc00fff2bfffffffffffffffffffffffffffffffff0048024a48000000900900fffff0048024a4800000090090088822888228f0f333335a422440
  | 0, 10 => 0xffb7fc0002aaaaf700002bd0274c0e8209093030318274ff4ffeb2ffe769f5f7ffff5afffeffff6fcfffd73b7b7ffff9cfffffff0000f024010103c3c00027c2bcd56b0d5e561b493ff0318ff4effff6b0c0e021b5b7575718fffef4ff4805525412527fd5400fff2bf
  | 0, 11 => 0xfffff004803fffd555508ffffd4fffffffffffffffffffffffffffc0230c0e0209093030318230e70ff480ff25412527fffc00fff2bf00900009283fc03fc03e048040000000ffb7fc0002aaaaf700002bcce32cce328d0d323235aa30e72f027cf06c039393c3c10827cffc
  | 0, 12 => 0xc02300040009091010108230e50cce32cce328f0f333335ae32e72554ab55257d26dbfc001ffd42fffffffffffff6f6ffffef7fffbbfff6fcff6d439393ebe908b7cfff55fd455ffc3f803f803e0f54fbf88822888228f0f333335a422440fffff004803fffd555508ffffd4
  | 0, 13 => 0xfffff004803fffd555508ffffd4ff480ff25410103ebe800b7c2bf55fd455ef43fc03fc0340fd4fbfff6b0004001b5b5555508fffed4fa27c004803b7b55555086fffd4ffefe004803f7f5555508ffffd4d5ff4d5ffe2d893ab03f8b30f7b00b7f00dabedad80003ff000d40
  | 0, 14 => 0x55ed455ff43f403fc03c0fd4fbff027c004803939141410827cfd4cce32004000f0f1111108e32e50fffffffffffffffffffffffffff556d455fd43b403fc0380fd4fbfd0274d0fc239093c30398274ffc55fd455ffc2f803b803e0f10f3bff480ff25412527fffc00fff2bf
  | 0, 15 => 0x88822888228f0f333335a422440ff4a0ffa561b5b7ffff18fff6ffffffffffffefafbbbbbfff32f7b556d4556d400000000000b54bbffffffff6d43fffffffd08fffffffffd4004803fd25555500ffff94554805525412403fc0000fd42bff027c0f4bcf939169696b27cfd7
  | 1, 0 => 0x556d4556d400000000000b54bbffffffffffffffffffffffffffffffff6004803fdf5555508ffffd4f027c50fc039393c1438827cffcffeb2ff6541f5f7fffd08fffefff027cc0e823939343431827cff455fd4aa483ffc0156a917fd4f94aa92b552543fffd5555084ab46b
  | 1, 1 => 0xffffffffffedadbababffb30f7b5a2575afc0f906fc03f83257fbcaa92baa92bfdbdbebebff028440ddff6ddffebfcf3ff33faff6ffffffffffffffdbdbebebffb7cffff027cf0fc320202828294000928ff6b0ffe561b5b7ffff18fffeffd0274d0ec209093030318274ffc
  | 1, 2 => 0xffffffffffe4a4aaaaaf790092bfffffff6d43fffffffd08ffffffff480ff25409092aaa90890046bcce3244e300f0f3311348e32e72ffeb2ffe769f5f7ffff5afffefff027cf0fc322626969694483928556d455fd439003e80380b54fbfcc630cce1209093232318a30e72
  | 1, 3 => 0xfffffffffff6f6ffffef7fffbbff027cf0fc339293c3839c274ffc2fd8b2f13df6f6cfcfce7d8b003ff4805525412527fd5400fff2bfa54a8a591739393c3c39c928443cc630cce120b0b3333318e32e72ffeb2ffe769f5f7ffff5afffeffffffffffffefafbbbbbfff32f7b
  | 1, 4 => 0xc0230fff7fc9093ababff230e7bffeb2ffe769f5f7ffff5afffeffff6fc004803b7b5555508ffffd4f027cf0ec239393c3c31827cffc55fd455ffc249b6a956e892b96b0fd830f03cc6c6c3c3c63d83003ffffffffffe4a4aaaaaf790092bf027cf0fc339393c3c39c27cffc
  | 1, 5 => 0xffffffffffedadbababffb30f7bffefe004803f7f5555508ffffd4ff4800092bd25255556f7fff294aa02b55b7c003fea956e802b06bffeb255e741f5f7fd5748fffeff0014dffbffe0a0aaaaaf700012bff6b0ff6541b5b7fffd08fffeffaa92baa92be4a4aaaaaf7254294
  | 1, 6 => 0xfab7f004803fffd5555086fffd4fffffff6d43fffffffd08ffffffd02740048009091010108274fd4ff6fcfffd739393ebeb9cb7cfffffff6004803fdf5555508ffffd405d83ffb7fc484aaaaaf790002bff480ff25412527fffc00fff2bf05480ffb7fc0002aaaaf790002b
  | 1, 7 => 0xaa92baa92be4a4aaaaaf7000000fffd4ffffc3fd27ffffe0ffffbffffffc0e822dadb030318b30f70aa92baa92bfffffffffff4ab440ff6fcfffd739393ebeb9cb7cfff000000000000000000000000000ffffffffffffe4bfeabf7fd4fbf55fd455ffc24802a802e090092b
  | 1, 8 => 0xff480ff25412527fffc00fff2bf000000000000000000000000000ffffffffffffefbffbbffff6fff00000ff25400002aaa80000002bf027cffffff9393ebebff27cfff0000000000105044444000cd084eee32eee329f5f7ffff5aebbe72fffffffffffffffffffffdabd6b
  | 1, 9 => 0xfffffff6d43fffffffd08fffffff027cfffd739393ebeb9c27cfffddca2dda769f4f3ff335aff66ffaa92baa92bfffffffffff4ab4403004c301c130300c0c08404c18c00a3200c228d0d000035a000c40fffd4ffffc3fd27ffffe0ffffbfcce32fff7fcf0f3bbbbffe32e7b
  | 1, 10 => 0xfd830a028c6c6c3c3c63d8300000903ffb7fc484aaaaaf700002b55fd455ffc3fc03fc03e0fd4fbfffeb2ffe768f0f3bbbb5af32e7bffff6ffffebfdf7fffffaffffffcffb3cfe3ecfcff3f3f7bfb3e73fffffffffffffffffffffffffffcce32cce328f0f333335ae32e72
  | 1, 11 => 0xfffff004803fffd555508ffffd400000fab6bc0002aaaaf700002800000000001b5b55555086ff6d4ffeb2ffe769d1d3ebeb5ab7ceffc0230cce328909323235a230e72ddeb2dde768f0f333335af76efffffffaadabfffffffffffffffd4f027ca0d8339393c3c39c27cfd4
  | 1, 12 => 0x88822888228f0f333335a422440fffffff6d43fffffffd08ffffffffffffffffefafbbbbbfff32f7bfffffffffffffffffffffffffffddeb2dde769f4f3ff335aff6effff6fc0048039391414108b7cfd4cffb3004000fcfd151508fb3e50aa92baa92bf6f6ffffef74ab000
  | 1, 13 => 0xff6fcff6d43b7b7fffd08fffffffffffcceb2afafb33335af32f72f5ffcf5fff3ff93ffc3fcffcfff55fd455ffc3fc03fc03e0fd4fbff027cf0fc339393c3c39c27cffcfffff55ffc3fffffd57e8ffffffddef6ddef68f0f333335af76ffffab7f004803dbd941410827cfd4
  | 1, 14 => 0xf0b4300002828294000028c8a32c8e228f0f333335a632e70cce32ffe768f0f3bbbb5ae32e7bffffff0fc33ffffd7d79cfffffc0fd830000006c6c141400d830000014d0018960a080000a500010000000000001b5b55555086ff6d4ddeb2556541f4f3fd1108ff6eff
  | 1, 15 => 0xaa02baa003c27fc17fc1f4ab04055fd455ffc3fc03fc03e0fd4fbfddff6ddffeaf8f3bb33fad22d6baa92baa92be4bfeabfeff02b040ffeb2cce329f5f777775afffef6ff480ff257d2527fffc17fff2bfff6fcfffd73b7b7ffff9cfffffffa27ffafc3f93ffc3ff9f27fffc
  | 2, 0 => 0xfffffffffffdbdbebebffb7cfffddff6ddffeaf8f3bb33faf32f7bccf7fccfbbefafb3333ffe32f72331cd331cd70f0ccccca51cd18dfffffffffffdbdbebebffb7cfffffffffffffefafbbbbbffd22d6bcffb3cce328fcff37375afb3e72a0028a00030039003c01c028040
  | 2, 1 => 0xffffffffffffe4bfeabf7fd4fbfcce32cce328f0f333335ac22c625ffd75fffcffc6ffc3fe3fd7fbf0000000000105044444002dd294ffffffffffe4a4aaaaaf790092bff480ff25412527fffc00fff2bf00000000000b0b1111108632650aa92b000003fffd5555084ab440
  | 2, 2 => 0xff6fcfffd73b7b7ffff9cfffffffffffffffffffffffffffdabd6b55fd4fffffffc03feabf7fd4fbf0000055b7c00002a802e000002bfab7ffafebfffffffffff6ffffca0028a090339393c3c39c028440fffffcceb2bffff77775afffff6fffff55ffc3fffffd57e8ffffff
  | 2, 3 => 0x331cd0008030f0c4444001cd1840fd830503c06c6c3c1460d830030a0030a000c006c003c03003000cce32c0e020f0f3131318e32e70ffca2888229f5f777775afff6d4331cd301c130f0cc4c4841cd18cc4e30c4e320f093330358e30e72fffff0f4bcffffd7d7d6bffffd7
  | 2, 4 => 0xfa27cfafc33b7b7ffff9c6ffffcffdabffb7ff6f6ffffef7fff2bfaa92baa02bc4bfc03fc7f02b040ffffffffffffefbffbbffff6fffaa92baa92bfffffffffff4ab44005d800503c06c003c0060d80003221092210970f0ccccca5089000aa02baa003c03fc03fc1f02b040
  | 2, 5 => 0xddff6004802f8f1111108f32f50ffdabffb7fffffffffffffff6ffaa000aa00012527fffc004ab000fffbbfff7fffffffffffffffefff027cf0fc339393c3c39c27cffc000000000009090000108000440ff480ff2541b5b7fffd08fff6fffffff004803fffd555508ffffd4
  | 2, 6 => 0xaa02baa003d27fffffc1f4ab040fce7efcff3af2f3b3b3dee32f7afffff55ffc3fffffd57e8ffffff331893314d70f0ccccca51cd08dfffff004802faf9111108d22d4000b7f00dabedad80003ff000d40fffff004802dad9010108b30f50f027ca04833939143c11c27cfd4
  | 2, 7 => 0xb7f00da82dad80003e8000d40000003314d50504cccca50cd08dcdfb2cde3e8fcf33f337afb2e730a0030a000c006c003c03003000c0230f0f430909383839c230e78ffeb2fff7fdf5f7fffffffffefff027cf0fc339393c3c39c27cffc0014d0018970f0c4444a50cd184
  | 2, 8 => 0xaa822aa8229f5f7ffff5a4ab440ff480f024012527d7d400fff2bccffb3cfe3ecf8fb3b3b7bf32e730000000000001b401540802b040fffffffffffffffffffffffffffeef3beef3befafbbbbbffe32e72556d4556d400000000000b54bbffce32fce729f1f3f3f35ae7eefe
  | 2, 9 => 0x552540000000000000002baa92bffb7ffffffffffff4ab46b00000aa92bc0002aaaaf700000055fd755ffcffc4bfc03e3fd4fbffffffaadabfffffffffffffffd4ffca2ffa768f0f3bbbb5ad2246bf027cfafc3f9393c3eb9f27cffccce32884028f0f113311ae32e50
  | 2, 10 => 0xfffffaadabfffffffffffffffd4002540048009090000108000d40000000f03cc0000282863000003ffefeffff7bf7f7ffffdefffffff027cffffff9393ebebff27cfffddff655ffc2f8f3b913e8f32f7bff6b0ffe5609093abab18b30e7b88822000000f0f1111108422440
  | 2, 11 => 0xffffc004803ffb5555508ffffd40fd830f01406c6c3c3c00d83003aa92baa92befafbbbbbff422440ffffffffffffe4bfeabf7fd4fbf00000aa003c000002a817000000aa02baa903f93ffc3ff9f02b440fffffffffffffffffffffffffff0014d331cd60a088888a5000109
  | 2, 12 => 0xfab7faadabfffffffffff6fffd4cdeb2cde368f0f333335af32e73fffff004803fffd555508ffffd4fffffaa483ffffd57fd1fffffd4fab7ffafebfdbdbebebff27cffcf027cf5fff39393ebc3fc27cfffeee3beee33cf2fb33bb5fe32e72cce32eee33cf0f333bb5fe32e72
  | 2, 13 => 0xddff6ddffebfcf3ff33faff6ffffffffffffff4b4aeaeaf794c9affffffffef6bffffffff5affffffffefeffff7bf7f7ffffdefffffff227df2fc37939fc3cf9d27dffc000000000002424141400483000000000000000000000000000000fffffaadabefafbbbbbfff32f50
  | 2, 14 => 0x331cd331cd70b08c8c8a514c18dffffffffffe4a4aaaaaf790092baa92bffb7fe4a4aaaaaf700002bffffffffffffffffffffffffffffffff556d43fffffd5508ffffff8a9238a82acfcff3f3f7b4a3440fffffffffffffffffffffffffffc8232c8e02890f303331a232e70
  | 2, 15 => 0xfffff004803fffd555508ffffd4ff480ffb7fd2527fffef7fff2bffef7f004803fffd555508efffd4ffeb2aac229f5f7ffff5afffed455fd455ffc3fdb7fd57e8ffffff88822cca328f0f333335a42246255fd455ffc3fc03fc03e0fd4fbf00000ffb7fc0002aaaaf700002b
  | 3, 0 => 0xaa02baa003c036c03fc1702b000fffffffffff4f4eeeeef798992bcce32cce328f0f333335ae32e72f027cf0febf9393c3c3ff27cffcfab7ffafebfffffffffff6ffffcdce76dcef28f0f333335ae76ffe00000000000000000000025429455fd455ffc3d803e803e0b54fbf
  | 3, 1 => 0x125245454004cf08455fd4556d436c03fc0000fd4bbf00000aa003c000002a81700000055fd4556d43fc03fc0100fd4fbfcce32ccf3bcf0f33333ffe32e72fffffffffffdbdbebebffb7cfff00000000000b0b1111108632650aa02baa000003fc03fc0802b040
  | 3, 2 => 0xfd830c03086c6c343442d8300205d830503cc48480000639000030fd830f03cc6c6c3c3c63d83003ff6fcf0fc33b7b7d7d79cfffffc331cd2218970f0ccccca51cd184fffffffffffffffffffffffffffaa02baa92bc03fc03feff02b040fab7ff0fc33ffffd7d79c6ffffc
  | 3, 3 => 0x1b5b55555086ff6d455fd455ffc3fc03fc03e0fd4fbffffffffef6bffffffff5afffffffffff054943fffd555508ffffd7f5ffcf5fff3db93ebc3fcb7cfff55fd455ffc34803e802e0b54bbfddef6ddef68f0f333335af76fff0094f001a9e4a480000e7000100
  | 3, 4 => 0xffeb2004000f0f1111108f32e50f5ffcf5fff3ff93ffc3fcffcfffffffffffffffffffffffffbbf7bfffffcceb2bffff77775afffff6ff4abff257d276ffffc17fff2bfffffffffffe4a4aaaaaf790092bfffffffffff6e4bfeaaf7fd4bbffffff004803fffd555508ffffd4
  | 3, 5 => 0xffdab000003fffd555508fff6d4fffbbfff7fffffffffffffffeff55fd455ffc3fc93fc03e8fd4ffffa27cfafc3393b7c3ff9c27fffc55fd455fffffc03fc03f7fd4fbf8002080802090930303180204400014d009abe0a080002f70001000090300028c6c6c141463483000
  | 3, 6 => 0xff480ffb7fd2527fffef7fff2bf00b7f00dabedad80003ff000d4055fd455fd43fc03fc0380fd4fbfccc22cca328f0f333335ae32672fffffffffffffffffffffdabd6bfffff0048036f6d555400fffb94ffffff0fc32fafb93939cf32f7855fd455ffc3fc27fc17e0fd7fbf
  | 3, 7 => 0xffdabffb7ffffffffffffdab46bf027cf0fc339393c3c39c27cffcfffd4ff6d43fd27fffd00ffffbf88822ffb7fcf0f3bbbbff42246b22009220015070c44cc050cd084cce3288c228f0f333335ae32e50ffdabffb7fefafbbbbbfff3267bfab7ffafebefafbbbbbff632f78
  | 3, 8 => 0xff4ccff3d532727fffc84fff3bf0035d0058960a080000a5000900f027cf0fc339393c3c39c27cffc50b5450fe83fc03fc03e06d4fbcff480ffb7fc0002aaaaf790002bffffffffffefafbbbbbfff32f7baa02baa003c93fc03fd1f02b440ffffffffffefafbbbbbfff32f7b
  | 3, 9 => 0xdd820d03c86c603c3062d82003fffff88ca2afafb33335ad22d40ddef6cceb28f0f333335af76ff60090300028c4848000063000000aa028aa003003b403fc1c02b040cce32fff7fcf0f3bbbbffe32e7baa02baa003c03fc03fc1f02b0400014d0008020a08000000000100
  | 3, 10 => 0xfffffaa483ffffd57fd1fffffd4aa02b00000003fc01540802b040fffff004a8ffffd55556bffffd4cce32ddf7e8f0f3bb33fae32e7b00000ffb7fd0506eeeef70cd0afddef6004800f0f1111108f76fd4aa02bffb7fc03feabfeff02b06baa02baa003c03d803e81f028040
  | 3, 11 => 0xeee32eee328f1f733ff5ae3be72000000092bc00000002f7000000cce32eef3bcf0f3bbbbffe32e7255fd4fffffffc03feabf7fd4fbf054800501400000000000900003fffffffffff4f4eeeeef79cd9af0002b00003c02d800001f000040fffffffffffffffffffffffffff
  | 3, 12 => 0xcce32cce329f5f777775aeffef6cce32fcf738f0f3b3b3dee32e7affeb2ffe7684042aaaa5290082bffffffffffffffffffffffbbf7b330cc331c530704cccc841cd18df027cf3fcf79393cbcbbd27cffdfa92bfab6bfffffffffff6ff6fc88822aa92bcf0f3bbbbff422440
  | 3, 13 => 0xffffffffffffbfbfbfbfff7effffffffffffffffffffffffffffffcef33cee3acfcff3f3f7beb3e72fffff004803fffd555508dabd40ffeb2ff6540f0f3bbb908f32e7bff480ff25412527fffc00fff2bf000000092bc00000002f7000000ffffffffffedadaaaabff900d6b
  | 3, 14 => 0xffb5700002aaaa9400002bcce32cc6100f0f3333108e32e72cce32dde768f0f333335ae32e7bffeb2ffe769f5f7ffff5adabc6bddef6ddef68f0f333335af32f7b2214d2218960b0c00cca5009100cce32cce328f4f737375aeb3e720002b00003c02d800001f000040
  | 3, 15 => 0xff5cdff2d432f2ffffc00fff3bfaa92ba09033ffffd7d79c4ab440fffffffffffffffffffffffffffaa02baa003c03fc03fc1f02b040fffffffffffffffffffffffffff0000000000105044444000cd084fffffffffffda4beaabf7b54fbfffeb2ffe769f5f7ffff5afffeff
  | 4, 0 => 0xfffff004803fffd555508ffffd4ff589ff35d72f2ffffca5fff2bff027cf0fc339393c3c39c27cffcffff6ffffebfdf7fffffaffffffff4abff257d27fffffc1ffff2ffaa000aa0000012403fc0002b000331cd331cd70f0ccccca5189109ffffffffffe4a4aaaaaf790092b
  | 4, 1 => 0xfffff004803fffd555508ffffd4fffffffffffffffffffffffffff55fff55fffffedbfc03fffd4ffffa27ffafc3f93dbc3eb9f27cffcfffffffffffffffffffffffffffccf33cce3acf8fb33337be32e72ffffffffffffefbffbbffff6fff55fd455ffc3fc03fc03e0fd4fbf
  | 4, 2 => 0xf027cf06c039393c3c10827cffc0000000000001b401540802b040ff6fcfffd72b2b3bbbb9cf32f7bff480ff25412527fffc00fff2bfffdabffb7fffffffffffffff6ff3214d321c970f0ccccca50cd18c00b7f00dabedad80003ff000d40f027cf5fd739393c3c39c27cfff
  | 4, 3 => 0x55fd455ffc3fc03fc03e0fd4fbffffffffffffffffffffffffffffcce32cce328f0f333335ae76ef6331cd111cc30f0ccc44a01cd18dfffffffffffffffffffffffffff55fd455ffc3fc03fc03e0fd4fbf311cc311cd30f00ccc0a41cc18dc8a32004000f0f1111108632e50
  | 4, 4 => 0xfd830f03cc6c6c3c3c63d83003ddff6ddffebfcf3ff33faff6fff002540048000000000000000900ff4a8ffb573b7b7ffff9cfff6fffffd4ffffc36d27fffee0fffbbfcee33cee32cf0ff333f5be33e72fffff55ffc2fafbb913e8f32f7b0000000000105044444000cd084
  | 4, 5 => 0xff6d4fffd43b527ffff80ffffbf55fd455ffc3fc03fc03e0fd4fbfddeb2004001f4f1551108ff6ed4ffff6ffffebfdf7fffffafffffffffffffffffffffffffffffffff55fd455ffc36c03fc02e0fd4bbff56fcf5fd73b793ffc39cffcfff054800501402424141400d83003
  | 4, 6 => 0xffffffffffe4bfeabfeff92b96baa02baa003c024802a817000000cfeb2cfe368f4f73f3f5afb3e73fab7faadabfdbdbebebff27cfd4faa32fae629f5f7ffff5a6ffefcffffffffffffbfbfbfbfff7efff55fd455ffc3fc03fc03e0fd4fbffa27caa4803b7b7fffd086fffd4
  | 4, 7 => 0xcce32cfe3ecf0f33b3b7be32e7300000552540000000000000002b331cd331cd70f0ccccca51cd18d331cd330c430f0ccccc001cd18d00000000000b0b1111108422440aa92baa003ffffd57fd1f4ab440cce76cceb28f0f333335ae32f72cc630004000b0b1111108e32e50
  | 4, 8 => 0xeee3beee33cf3ff33ff5fe3be72fce7efcff3bf3f3f3f3dee7effeffffcfffff3ffb7fffffcfffffffffff004803dbd9414108b7cfd4ffffffffffffffffffffffffffff027cfafebf9393ebebff27cffc00000ffb7fc0002aaaaf700002b556d455fd432403fc0280fd4bbf
  | 4, 9 => 0xf5ffc004803ff91554108ffcfd400000000001b5b55555084ab44055fd450fc03fc03d40380fd4fbcffdabaa92bffffffffffffff6d4ffffffffd73ffffffff9cfffffff5ffcf5fff3fe03fe83f4fd4fbffef7ffeffbfffffffffffeffffefffffffffffdbdbebebff928d6b
  | 4, 10 => 0x55fd455ffc3fc03fc03e0d80d2bfffffaa4803fffffffd08ffffd4556d40048000000000000b54b9400000000001b4015401006d4694f5ffc55ffc3ff93fd43e8ffcffffab7ffafebfffffffffff4abd68fffffaadabfffffffffffdabd40ffffff0fc33dbdbc3c39cb7cffc
  | 4, 11 => 0xfffffffffff6f6ffffef7dab92bfffffffffffffffffffffffffff22009220014030c00cc05009000fdffefdfffbfff3fff3feffefffffffff0fc33ffffd7d79cfffffcfffd455ffc3fd27fd57e0ffffbfffffffffffffffffffffffffffffffff004803fe49540100fd4f94
  | 4, 12 => 0x556d4556d40000000000090092bffffffffffffffffffffffffffffffff00da83fffffd57e8ffffd4ffffffafebffffffffffffffffcf0b7cf0feb3ff93ffc3fc6fcffcfffffff6d436f6ffffc00fffbbffffffeefbbffffffffffffffff60092b0092bedad80003ff000440
  | 4, 13 => 0x1919141410827c6d40a9030a028c6c6c3c3c6348300055fd400da83fc03fc03e0fd4f94f5ffcf0fc33ff93d7c39cffcffcffffff5fff3ffffffd7fcffffffeef3beef3bfffffffffffebbe7200b7f004802dad8000108000d4055fd444eb03fc03740340fd4fb6
  | 4, 14 => 0x3314d400008888a5000009fffffddffebffffff77faffffff0000000000125255554006ff29400b5400da82d8000003e0000d00ff6fcfffd732727fffe94fffbbffffffffffffffdbffebffffcfffddff6004803fcf1551108ff6fd4f5fd4f5ffc3fd03ffc3e0ffcfbf
  | 4, 15 => 0xfffffffffff4b4bebeaf7b7cbbffffffffffc3ffffffffe8ffffff55d8055b7c3fc03fc03e0fd46bffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff50fc03ffffd55788fffffc00b7f00dabe4a480002f7000900ffdabffb7fffffffffffffff6ff
  | 5, 0 => 0x554805525400000000000b542bfffffffcff3bfffff7f7defffffeffffff06c03ffffd7d508fffffcfffffffffffffffffffffffffffffd80ffb7c3fd27ffffe0fff6bfffdabff2543fffffffd08fff6fffffd4ffffc3fc03feabe0fd4fbffffffa0d833ffffd7d79cffffd4
  | 5, 1 => 0xddff6cceb2bfcf377335aff6ff6fffff55ffc3fe4bfc03e0fd4fbf0027c00d832929000039c000d4050254506c000000000000254bbcfffffffffffff6ffffff7ffffbfffffffffffffe4bfeabf7d80d2b0fd830f03cc4848282863900003fffffffffffffffffffffffffff
  | 5, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff0f4800f014024243c3c00d83003fffffffffffffffffffffdabd6b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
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
  | 6 => 68
  | 7 => 996
  | 8 => 574
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf1ff58a8f0aa62f9e9ca008ae67f3b0fe6574470dfc914aadf93dde8de7b1f4ddc2d213ad9b18e65d511171ad0cee1c1cff15572c91303dcc8519a10c20fa230c0442bcdbf1217fcbedce13ab8c391e3ad74c293a5caf22ea1a827b2a08e262b981e022996c5216b93ec6e388fc7b5f78b5de877845a07b78414107e76737ed1766e759f738a625271b5d6916fdf1ed46434e2a15c8e683356bd67515652992e535a31a6505ff6074fcc65764bf14ed24b9f6b9f42886d1f3966329b3617f75734e98e9f3347a0d82e8fb818284c12b324c74159245a0c1822d168171f42df1b1c9378fc1063c2940e68adde08a01d87083bae340734251702f249fa00e966ff
  | 6, 1 => 0xfa1bb99bf7ad6d46f5d03374f2348f6a
  | 7, 0 => 0xeda3acc0e3a65150db22c3a0d757c760d69f8b30ce1d5850c3f7a660c3bfefa0c3670f10c1cff9d0c0222b40b9cd77b0b6f40850b3b2a3a0b20270b0aef37990a91bd830a6e173a0a5779500988679109380fd4085d631f0857419007f001d1079798d6074f5184074862a9073101d60703f3cf06e1b52406da9beb069311150630f1ee062261d505ea760e05d5d5b505adbcb605809f570536ccb804f27c6e04bc7839046c56c70414915903ccfee402fecccd02f837d302f1115b02dd72760285c8da025be68501f65bcb01c1d4af01c0a2e701b36e5001701e9d016f884b01452fa9010c7b6f010131ed00fe0bba00ddacaa00b040de0060ae3200086ca6
  | 7, 1 => 0x2086e9f0200418632003596b1f83d1e61f49f7551f28eb591e99ebb21e8d2ca81e52e8751dd37b561d5ce7251cd9d5571cadccc41c9b82401c71e4881bcfc3bf1bcad3701b37b0251ae869901abab8251a8af6b41a74c35919f698881957443619352012188644d0185335d217d0b1b817bf34b417bbf6e51749637516d9da4616c0768316658c1a15e7beba153fddbe152a4a5f14e84c7414c20e4a149d5878146ac20b145c3ca413f7d32513f1825713ecef1313db80c413b0aa6913b00445137d159a130fd46b12dfbd1b12a578e8124f981e12344f221234443f1221086011ca90d311bc74d3116c38d11164664f111c0f1710d0e741109319550fd0eae9
  | 7, 2 => 0x31ddb2e431554b22314a160330f8a76830be633530b353c130a4d5ff3061e1e0305d900f30166e862f97392e2f2ce4cc2e2c100c2dc2dfc42d964cd22d926b132d8fa4172d2583f22cbc75032bbc8b712ba14e5f2b87e9732b0e75fe2aff62512a9d14172a97ccdf2a3f643f29ef0c8229d8b8d12992d30e28e9e73f28ccdb7c2899f5ac27b71d7427919899278b7ca527805611274a0dc32730c36526c7b76426bde4b626921873265d7657261946f3260f2fa525b8ea7e254d36b024b2ba8124510b1c2431991823d66c0123c3d3e623a126b0236221852351940422e832252283064e220049b521fca9e321fc0c0b21aef5ac20e5525020cdd00120cc7845
  | 7, 3 => 0x449cab7f443ebf024434ab2043c02be143bbe51b43b590c342eea78f41c2214a41642d71412b806d40f80d6b407c88214062af313f61959f3f565a033ea6761b3ea0d5ee3e06d4c33da1925e3d7fd1de3d79f0be3cf65e7f3c94d2bd3c3132a73be97a793bdd40a63b7ba0d23b772aa23b71b4d33b56b80b3ac8ab9f3a7ddcbe3a7021c33a6dfa2b39fd135939c157c739b58883399a680e399419c338b4604b37e6fc043798d139371c88c836e9b4de36be40c036b1bf2b36a54b32362e5c24352a871635179ab534fe19b334ee810e348bc674347febe2342ef2dd3416267d341521d833ac98ca338ca3333347b6d5327d376f32607e9c320b3f6d31e78888
  | 7, 4 => 0x564a2530562a450e56156b0c55cf124055a57dbc55a56d0755a2406955601229551bf51d54d16d1a547a41505476faa353f4d42853e2c52953d69f4a53ba0d8353b5266e519388af517586c751755fe350e58228508cb8124ff417044f794c924f73a01a4f3dc68f4f2eb7bd4eb01f0b4deb8f024ddd2f934dcababa4d9eef3e4d5727714d4045134cc975b84cbfb1264c999c884c76b6584bf7bf074bc22b444bb054c54b81d44b4b4d97c54b49022a4afd6da54af7ca634ad4bf8d4acb698b4ac1297b4abd17144ab3b23d4a128cd6498803884982a83a495d7fa148eba98648d1af4747d0da87472df71a47227eea470492d146a7880d45c7f05645553f88
  | 7, 5 => 0x65cee4de65cb6ba365b64721655ad61764f452d764e7d4c564e1c78564551343640b0b2163e67dd563e0daa363d7187c630d969562ccf2c46200f11861fab13061c90b86612b9dd161109d0b610723526105ed1760f5c7d660c7496560c2b5c860b4e2816090e5c36026668c5fc444005fbe7b1f5f58cc9f5e7eeda35e5e75555e588f0c5e2af37d5d98575b5d8b50955d81b6995d774cf85d2738d75d2251fb5cd40f005c6f44e05c35b7855c34b5515b839fc65b5bdba75b56835f5b24f6d95ac5f2ec5ac5551e5aa9b1995a9ace705a659f515a3f1ea55991bd9f58e63e3958909817585f81d5584ff6c55843081a57e3f66c57b3b768577cac4657070c4f
  | 7, 6 => 0x764ed881763e52c07635c75675b65fd375313dfe7522dad374d11cd3744b2fc673dba2437347d38f7340ec5072d5e8077265fc2772395a8871bb686171b92228717cb6c0715faa2e709007b370833a4e706e7105706079156f61bd9c6f14064c6ed9ebf36e295eb96e0351376def1a866dc9ac696d9299316d9071996d3ac26e6cf6ca2c6cf2dada6cd6c8606cc13a4b6caaddd26c85ab036c3955c36bfb4b7e6baec7116b7413c26b71051d6af397156acca3e36a40c5b769cebe9e698a675c6971b3f86947c99568c27bcd6889e07368825ff8684275cb6811d6916810f87c6770f194676ab94367690736675ce0b866cbbb60668d86cd66882cc0667c5d7c
  | 7, 7 => 0x854bebae85325e86852758b6851dffa684c8a2318494356b846045eb842f58ea842ce84783e6ada883d55b4e83b5fb2483b3d1098320314982f8a7a782dc400582af60f1827fdacf82649a208211b84281c60dd481a40185809a22397ff077797f7740317f570ff07f34ac6f7f16c98d7eabd55e7e1a41d17e09bf007ddf8e827ddc08ac7d3698b97d2b15527d0d2faf7cf9946c7cbaebfd7c35fc257bf5e21c7bc7bc8f7b849a017b51cb1e7b3c6fc47af61b537aa4048c7a7d51517a68497c79fe75a079f6d084798b3f53796f7775796ca7a07920274f78ea442b78d1f4b478c5c4777843119678273e62780e3b13775bb9297752afe9770b5dba770121de
  | 7, 8 => 0x915194519126458f90c31ddf90bacec990a7af9c9066cae39041c92b901edd428ff1716e8fd2c0078f9cdb348f978ba18f7a01798f15c2b78f0439188ef38f198ee289038ed7b53c8ea617348e1e958b8e1bccad8e13ba918e112fb38dafcf868da4a5348da333cb8da15e9c8d6196138d31ab898d03730c8cd699228cd57b3f8ca089dc8c7cc56f8c6299ca8c5bedf68c2801cb8bc23f968b313f378a6c67b389e1cbbf89aeb17089a8159289791292896d434e896c9c9e894eb3d1893e6377882df26788100a5d880948ff87e64047879cb8be878099b3873507008698f625868e90528676cf718645f255861c2e0f860e2510860495ee85966c7e857d0f57
  | 7, 9 => 0xa498c873a48eb513a408e3d7a25afe33a23591f7a1d88848a1bba7cca1732308a13bc272a11191f4a0d8e4b1a07761cba06bbf019fe8fbb19fe3b1b99fabd1cf9f473ef19f22ad409ee8402f9ebae6bd9e937c8b9dbfc3e49d94ea5e9d8adec59d66ebda9d1eedb49cacdeca9c542b6c9a8f70539a5746929a53094c9a3a2cdd99ffa31e99eba47299e8769b99d39a8b99a96ef6993fbe539927118b98fa0e4498ede31198dce24798d1428798cd057098b731ef98a1d40c97b68f5e97acbdb19752cf47974ef1c996d51fb7967bdb719667385795faf2c595dcf3a89537d78c94f65d6094c06ab99487dfc69430861d93023c1b92fd1237929de29c921add9c
  | 7, 10 => 0xb5a4d64fb5a40fa5b5a174f8b55c4863b4c678f3b4638db7b44b4698b3fbdbf9b3dc40a1b398956eb354df4ab34acaf8b30c7f63b28eac9cb2547671b1ce4cccb18dea06b17be717b155f416b14d27d4b12b8a76b07fffe4b03607c1b0062f0cb0040d53af95b2a8af67e2a1af18598aaf12edf9ae5f719fadcb1738ad8ac0eaac928002ac65e7a8ac52b293ac0fcd90ac013418abd93535abb50135ab51ddd3ab3d98d1aafa63baaae116caaad8b033aaa6637baa5ff9dca9cf8fa6a9c4022ca9b9bcbfa98fd9d3a84c7657a816a15ca6340c05a6317da9a620dd3fa6076445a5b7b460a5b70c88a5ae07a4a596f8baa56db6dba4e4364da4dddfcfa49e2640
  | 7, 11 => 0xc28f84f6c251f13ec244f79fc1816788c1384c06c11c134cc0db97f3c07bc497c03e47a5c03691f8bff9f808bf96f89dbf6e1062beb67797be5ac951bdc054e3bdb64b1ebd87c770bd7b3ee4bd482c64bd3a3532bc0d8811bbdc97b0bbcb0e11bbc864ccbbacd4a2bb8d5eefbb34bab4bb33d263bb0a98bebae4bf4cbadec4f6bace1b3bbab69fccba8a9739ba841ad7ba286b0cb9b0e6b0b99d2edcb98de3f4b966b376b908a40ab9012b50b8f1c043b8d73c9cb8c6f41fb89f86c5b89cf869b89c9b0fb8407714b8326cf4b7dc52c9b7ae08a2b7a087e6b78e6097b777c4cfb7599c14b6b87180b690892eb678c9cab6337197b6223002b609db63b5f12616
  | 7, 12 => 0xd5e7c505d5db0910d5c560ccd5411c2fd4faffb6d4e71ac7d4a41cafd4a27a0dd43ee6d4d42cda16d3e96be5d3e17c61d39c51fed28a48fcd1f036bad130158dcfd87c68cf6442f3ce7418f4ce4da72fce229952cdf4cdc0cdd866edcdd1fc9ccdb5eb8acdb430fbcda6858acd97494dcd955fcccd886acdcd3d5fe9cd221a8ccd09af41ccf611f9cc493475cc3ce952cc08da81cbe5e5cbcbc5e90bcbc0b069cb89f6b2cb5a5184cb503a95ca82e4d1c96865f5c8af9a56c8a1fef6c87f4718c8755623c861f688c818d4cec6b66a53c660c04bc62dc337c61e73d1c5c05a0ac579d2b2c48290e4c463f80ac45af3f8c4484cb1c439c78cc3e0e389c3b5201b
  | 7, 13 => 0xe51bf545e519b546e500e72fe4ff495fe4cb9d88e453c108e406020be3d1af63e35afae6e2646d41e24db8d6e2231d5ce20e9720e1991867e14ef3e7e13c4d92e123dac1e0a2eb0ae08e32fbe01c9ac7dfc005fcdf7e4a35dedfcd84decd7d82debbf3e3de842ec3de13fccdddf1c139dd8c6fafdd8a017bdd7ee344dd7de9dadd7500a9dd1950dedd0386cadd008727dc8ee90edc48edbadc1e7956dc16dd87dbebb762dbdf2e83db57c61adb4e918ddb126aabdad63e3ada9b2f8cda7d8061da706628da208f12d9bf5e17d953f517d9245769d8efed87d82c5dfdd7eff94dd7ef4a94d7c9d0fdd7b78622d7547389d739dc77d670a0d3d64c5e49d61e9a62
  | 7, 14 => 0xf72cb833f72a3f4ff724aca4f5aa601df5a8419df55976bbf54c801ef53ae9b1f510cbeff4e3d6c4f4d944e9f4a87c20f498790ff406f4ecf3a53ff6f2c921e4f23ccafbf22a66b7f19ea0e9f1009c85f0f93e04f0efa983f0e6f45bf0dd1ef9f0c94cbff0af8180f024e4b7f01e2c64ef04a3ddeee682d4eec8eb38ee9f484bee5db8d9ee587d50ee573222ee4b3756edc84c15ed970bf3ed10be9eed003123ec84cd3dec48cf8febe9a055ebbf6fd7eb8a2c20eb693e5beb5b6847eaf3ab7dead7139aeab87239ea86bbddea5ac554e973ebefe92c52d1e888e5d8e857d366e7da129de7889a4fe772088ce69c1567e668c321e604c103e5665bbee52a800e
  | 7, 15 => 0xffd52eb8ff6babe3fefc7330fef5b678fed01455fe2600bafde618fefdde9c9bfdc961f4fd90dc53fd3f6a72fcef2995fcead502fcd4e632fc792c06fc3f4841fc29c4fafbc7885bfbc1fe0ffbb19da8fb97cd91fb28c0b0fb1d43cffa765ac5f9e8ef85f9bce6f2f9b12052f946cffaf8b10098f89ec72ff870220ef860be5ef85763bff8230059f7c7322ff78595cb
  | 8, 0 => 0x19d9378519adf713194af0fa179e92531795e89716bebe4f165c071915d5932115c9f8f4143b447a13753dcd12dcf80212859ef011f56dd81134d98b1133706110fb98ac0fccaf800fc3b1df0f3fa5900f3808bd0f1efb710f0eb80d0ebc67fb0dd52f760dcb36fc0c773f860c61d3620c0d30c80ab35a530a7084620a39349c0a332f5109d68ccf09b19a3509362f25090539cd08f35af2089092cb0833f08107c4f17b076dbcc5074f616d074f5184069910f8068a02260611f02b0542e9eb053879fc04d9263803b7b653036a18610335e21d02aad2c5025d084f02364b0c02073845012c952501203cb50109c30d00e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x3a93fdb63a4ff25939b588833958a0f338e13390378e462f375cae6736b8da2f36a4a3bc3674907335758c3a353ad8eb3517af4534f24128343d60ba340a2dc332f7a62632ebe77731f62cad31cd2cc231caa44b31a90883315793513152d1b930290db42efd20052eaf12402e4d59812de250752dbc729b2d8692982d616a342c1b908a2c15bd4a2b6edaf12b6a57012b61d0852aa02e0c2a709c1529c1469029bd37e2298a64c928775138281f5435264ef7d7254a64ef24ebbc022406283b23c8f7f123511c7e2337f35b22e9472920e98c7920e76f1520d53b2f1f6c42e51f233dd11f1de2f31e6c691a1d6cc1251cca14431c4f9d401aea0a4d1a8a871e
  | 8, 2 => 0x5709eed657071c3856bc14ea568219115628883b55ca6f1f54e7127f54acda40547a381d5408293353a138d552d9dbb35259d3f65146eedb4ddd2f934d654bd94b8bd0864b68370a4ad6c4c94a46c813498803884979bcf2493fdda948729a87485d335648262bfc47e83f48479b573f475dbbe84732c7a146710d20465f83814601619d45f211654518904744bce07c4464ac9d43baff444319324343007ac4429c681a4273a13c426ce24241ce8a6741a5e6104127055141063c87404f1c0b403c12c63ff68f7c3f2081f13ef803273e8e344a3dd5d1c13d79f0be3d4653de3d421e443cecc7523caadeff3c82caf53c5a87423c1a0eb13b833cf43ab90383
  | 8, 3 => 0x6ff842d26fdeeb236ecbe70b6db13d6a6d9071996ce1db266c21c35c6be756ea6aa615616a49ed7c6a43e0666992b6f7696c7d4d692997356905f1de687be4eb67226952670c27f96673a3f3661c891c65a9e554659bd6d4658d4dec657e3cb1653f837664fe0ced64bf703964551b2863e0daa36379968f632cf89862fdb38362df2e22628e8b8f61ef8f4561ea5a3f61acaf40619d587e615fcb71611f4c95610435b360e2837260800df65ffebdc45f0070025e6fdd7c5dfdfb1f5d9313835cd9d4965c99a7b05c83f2055c4f4d0e5c0969285b642e405ad63cb15ab1743c5aaf22835aa50f235a718fc259e10fc758d9d417586cdc5d583fe4dd57897d18
  | 8, 4 => 0x8c564a1f8bfe1f158bbd1c568b44b64e8a31c075896c9c9e87d44ae6879cb8be878bfb7786ca8c4985618e778533b156848e7339847d64f5847427a684515c6283f51b8583a7510f838f11738335bccb8245fc6c81a96b4a8166b812813494a08065600a805cdfa17fd0a08c7fc58d287fb76cb07f4e6f717f3218677e1a41d17e1902957df89e587ddf8e827d7af2fe7cd1c3137c5139427c493b477bf5a68f7b9511f57b42f7367b0689127a915ed17a73dcc57a32246e78bbf1df78684b4e77e7dc9d775fe21d769239d87656ba3b758352767546e97a7506df3b74b531aa7432ac4a741b9d7c73f5bfea73d8428571df6540716e180b70c409cc6ffb47d6
  | 8, 5 => 0xaa8f5ebaaa179779a87d0737a85be6eea854886da8249728a7d6ccb2a7b6a8d1a7451c10a58c2264a54897d8a4df4548a44f8f04a445f1fca390573ea31aba40a2856c09a1b7ccb9a11191f4a0879d3aa02f27be9f796eda9ea809f79e937c8b9e7fde839e2ebeaa9d88b8ae9d74f3089cf9dcd99c2db8489b2729919a6fb1559980045f99563c299953801d973ed5bb96d0746a96207c3895f6170295cf9faa95a5e4029575775e9510fdda94964da393ed392e93676f2d92e93b1e92271bc39222e770913f15cc90bdf75290af3f80904481bd8fd5b8278f9deae28ed83cbc8e6174548dbd45de8dbb17a38d7050208d6196138d217f1f8cac0e998ca08ee2
  | 8, 6 => 0xc9a9074bc93813c2c8d4d1d4c7b2b977c74fc98cc6ff1725c6961c3bc665ab70c5d12534c5b466f5c467ff31c439c78cc401c7bcc319c056c2f82f95c28895cfc2838668c23db30dc2054b3fc1c961a3c1a17268c1905420c1162fb5bf932072bf203be4bee9bc69beaa9bedbe46a967be137c31bcfc50b1bca839f7bca76cc7bc493651bc1bf5eebbec2fc5bbe65413bb73ec4ebac7e909b91bb9acb91526ddb8d96746b89f86c5b87c35b6b873dd03b7687b7fb4005fd8b3f98d29b3a73663b359fd8cb2f317fab270e6dfb1c7f7b8b1c03c6db1b9b89cb1902a73b1835a13b08cb4d5afb0ccd5af18598aaec60e88ad2b887fac03c689ab8343f3ab658904
  | 8, 7 => 0xe3e7eb29e39c45fae2b31bb3e1daa23be1b418c1e18cd7c5e052c65fe02ff8c6dfdc66f4dfb9ecf3df752a01df14aed6dec9a6b6de745541de2301cdddcd5c28dd4e61d9dccf8335da67937eda3e4308d9ce1a0cd8a178c2d85ec19bd70629ebd6d9413cd6d774dfd58cc4afd5785759d4faffb6d4950c5cd3f402b4d399d939d3803890d3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd1300d07d12c9509d037d80ccfe18f39cf3c511ccf2bfc21cee4c0d7ce88a557cdfdc547cd2c68a3cd221a8ccd087d4bccf7257bccf611f9cbf8a2e1cbf453a8cbc2a3a1cb4cccc0cb0bf4d2caff024acad798a1cacc134fcaada87dc9d63b18
  | 8, 8 => 0xff4ee851ff42f187fdf36a02fc1715cdfbb07c3ffba4bd59fb97cd91fb7f6cb6fb443382fb10db2cfad91c3efa8ae9a3fa551912fa15893bf9cf5244f98822def9305a69f8213c27f7e6f7f4f76ac41ff6ba45b7f6b1a46cf6775773f65a6128f6288c93f4d53b27f4985f28f4063ffcf3f7ad9df3b5d1abf3481209f2d76f2bf2d2750bf284aa95f2721ab8f1585dc2f110d2ecf0cb414af0ca0198ee43f5cfedd61869ed407379ecdca221ec49cb77ebbf6fd7eb937f53eada512aea52f08fe9b49d18e98d012ee92179cde90c618ae7484ecae71ca81ee6c9add1e6b6c017e682d354e5b9d19ce57b7d34e548998ee4f1973be42de242
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x18820600000008000000100000002000000000030040000000010000000200000000000000000062081800000020018820600300400006008000000000000000058c404804000000100000000000000000031040c00600800000000200000004000000000060080000c01000000000000000008006008000000002
  | 6, 1 => 0x400000008006008000000000c62024020003040000000000000000200000000000000071880900800c0100000000040030040000000010000000200000000000304000000000000c010000180200000000000000000000c01000000000400000008006008000000002000000018c4048040060080000c4103
  | 6, 2 => 0x400300400000000063101201
  | 7, 0 => 0x80000000c0000000000c4103000000040000000000000000000000100000002000000100000001000c0101001882060000000c0000000000000020000000400000008000000180000002000000060000000800000020000000000000000000000000000000000000010000000200000008006008080000000
  | 7, 1 => 0x80000001000000008000000200000008003004000000001000c0101000142020010040400000010000000100000004003004040000000800000000000000000058404000000000012101000242020000000c0001080800161010000000400000004000000080000001000000080000000c000000000000000
  | 7, 2 => 0x1800000000000000600000008000b08080000002000000060000000000000010000210100000004000000000000002000000010000000000000000000000000000000000000060000000400000010000000100000000000000100000000000000030000000000000010000000000000001
  | 7, 3 => 0x600000000000000200000000000000040000000800200808000000000000000000000040000000800000020000000400000008000000200000002000000060000000400000018000000000000008000000080000001800000030000c2020030040400000020000a1010000000400000010000000200000002
  | 7, 4 => 0x40000000800000000000000000000006000000000005080800000000000420200404404000000200000000000000020000000c0003080800000020000000600000008000000100000001000000040000000400010808000000000000000000000040082880800161010000000000000004000000080000000
  | 7, 5 => 0xc20200000010000000000000000000000000030040000000000000000000000008000000080000001000021010000420200000010000b080800000000000000600000008000000000000002000000060000000000000000000000300014202000000080082880801051010000000400000000006208180000000
  | 7, 6 => 0x10000000200000004000000000000004000000040003840400000000000000100180200000000080000000000061010000000000000004000000100000000001802020003840400000010000000200000004000184040000001800000010000000400000008000508080000002
  | 7, 7 => 0x20031040c000000000000002000000020040440400000000004010100000004000000040000001000000030002c20200000000000508080000003000000000000000800090808000000100000002000584040000000000000040001c2020000000c0000000800021010000000000000008000000100000002
  | 7, 8 => 0x40000000000000000000e10100000004000000040000000000000020000000600000008000000000000003000000000000000000050808000000200014202000000000000000000c010000000002000184040000001000161010002c202000584040000002000021010000c20200000010000000000000000
  | 7, 9 => 0x242020000000400000010000000200000000000000080000001000000020002c20200000000000000000000003000000020000000c0003080800000030000000000000008000508080000000000000040000001000000010000000200000004000384040005080800000000000000600000004000000080000000
  | 7, 10 => 0x20a202000000000000000000000020000000600000000000000080000002000802020031040c000000080000004000000000002840400000010000000000000006000000040000001000000000000000600000000000708080000004000000040000000c0020080800000040000000000000010000108080000002
  | 7, 11 => 0x2000000000000002000000030002c202000000080000001000000020000000400000008000000080000000000000020000000400000020000000200000000000000080003080800000020000000000000008000b0808000000400000000000000000000001000000010018020200000004000000100000001
  | 7, 12 => 0x20000000c0000000800000000000c20200000004000000180000002000000000000000000090808000000200000008000000080000001800000000018020200100404008288080000001000000080000000800000000000000000000004000000000060080800000000001c20200000004000000100000002
  | 7, 13 => 0x400058404000000000000000000000000000000c00000000000000300000008000000080000000800000020001c2020000000000000000000000200000002000000080000001800000030000000400000010000000180000002000000000000000000000000001210100000000000000000000000800c0100
  | 7, 14 => 0x4000000040000001000000040000000600000008000000100000000000000060030040400828808000000100000000000000080000001000000000000000600000008000000000000004000000060010040400000010000000200000000000484040000001000000030000000400000004000000200105101
  | 7, 15 => 0x40003840400000020000000000202202000000100000000800000020000000400000008000308080000002000000060000000800000000000000200004202000000080000002000000000001c202000000000000001800000020000c202000000100000001000000020000000000000004000000100000001
  | 7, 16 => 0x1c202000000000001080800000020020a20200000008000000180000001000000040000000400000008000000200000004000000040000000000000010000000200000008000000000006101000000020000000400000010000000300014202000000100000000000000040000000000000008000108080012101
  | 7, 17 => 0x40000000800000000000000400000008000508080000002000142020000000000000010000000000000004000000080000002000000000000000000000008008288080101101000000040000000800000018000000200180202000000100007080800000010000000400000008000000100000001
  | 7, 18 => 0x384040000000800000000000000800000008000000000105101000000060000000000000010000000200000004000000040060080800000010001420200300400000000200000002000000000000000000000010000000000000000003004000000001000061010020a20200000008000000000040101
  | 7, 19 => 0x1802000031040c00030808000000000000000000000000000000000c4103000000040000000400000010001210100180200000000000000000000000020000000600000008000000080000000000000020000000c0000001000c010100000002000284040082880800161010000000200000008000000100000001
  | 7, 20 => 0x200000000000908080000002000000040031040c0000001000121010000000000000000000000100000001000000040000000400000018000e101000000078c4048040000001000000000020a20200000000000000000016101000000060005840400000020000e101000000020000000c000000200000002
  | 7, 21 => 0x600000008000000100000002000000060000000800000010000000200000000000000080000000000000010000000000000008000000080105101000000040000000800000000000000100000008001004040003080800c41030000000800000008006208180000001000000020000000c000000000000000
  | 7, 22 => 0x8000000000000000000c010100000004000000000000000800000010000000400000000000000000000003000000000000001000000008001210100024202000000000000001800000010000000400000004000000180000003000000020000000c00000000000e101001802020000000800000000000e101
  | 7, 23 => 0x3004000000002000000010000000000000008000000100002101000000060000000400000018000000000000004000000000000002000c410300000002000000100000001000000020000000400000008000000100000002000000000000000400000010000000000000004001004040000000000c0101
  | 7, 24 => 0x20a202000000040000000000000020020a202000000080000000000000010000000400300404000000080000001000000060000000000000010000000300024202000000000000000000000020000000400000004000000000000003000000040000000000000010000a1010002420200000004000000000000003
  | 7, 25 => 0x18020000404404000000200000002000000020000000c000000100012101000000080000000000000018000000000000008000000100000001000000040000000400000000000000100000000000000000000000800600808000000200000004000000040000000000000020000000600000010000000200000001
  | 7, 26 => 0x4202000000080005080800000000000000400000008000000080000003000000000000000800000018000000100000002000000080000001800000030000000600058404006008000105101000042020000000000600808000000200000000000000040000001000000020000000600000000000000200000000
  | 7, 27 => 0xc202000000100000001001051010000c2020000000c000000100000001000000080030040400000010000000200000000000000080000000000000010001c20200000000000000000000004000000000000001000000000000000200000004000000000000001000000030000000400000000000000000000002
  | 7, 28 => 0x20000000c0000002000021010000000400000000000000180000000000000060000000000000010000000100000000000000080000000800000030001c20200000008000708080000000000000040041440400000008000000300000004000000100000001000000030000000000000008006008080000003
  | 7, 29 => 0x4000000040000001000000020000000000414404000000100000002000000040000000000000010000a101000000000000000400000000001610100180202000284040060080800c01010002c2020000000400000020001610100004202000284040006080000000010000000000000010006008000000003
  | 7, 30 => 0x4000000080000000800000010000000600300400000000000000001000000000000000400000020000000200000004000000080000001000c010000000002000000040001080800c010000000004000000080000000000000000001c202000000000060080000000040000000000000008000000000000004
  | 7, 31 => 0x2420200000004000508080000001
  | 8, 0 => 0x400000008000000100000000000000000000000400000010000000200000002000000000000001000000010001c202000284040000000800000030000000200000008000000000105101000000080000840400000008000000200000000000000000000000001051010000000200000004000308080000000
  | 8, 1 => 0x800000000000000180000004000000040000000400000000000000100000008000000000000000800000010000000600000008000000200000003000000060000000800000008000000200000002000000040007080800000020000000200000008000b080800000010000000400000000000000100000002
  | 8, 2 => 0x200000008000000180000000000000080000000400090808000e101000000040000000400000010000000100000004000484040000000800061010000000600000000000000100000003000000080000000000000020000000000000006000000000000000800000040000000200058404000000080000004
  | 8, 3 => 0xc2020000000c000000080000003000000040000000c000000080000002000000020000000400000008000000100000000000000000000001800000040000000200000004000000100000001000000060000000800000018004010100000006000000080000001800000010000000800000004000000080000002
  | 8, 4 => 0x20a2020000000400000008000000100000008000000040000000800000030018020200000000000000100000002000000000000000800000008000e101001802020000000c00000020000000100000008000000040000000800000020000000600000008000000080000003000000020000000c000000100000004
  | 8, 5 => 0x80000002000000000000000600000004000000100000003000142020041440400000008000000300000000000384040000000800000030000c20200000008000000000000003000000020000000400000010001210100000008000000100000001800000040000000000000008000000100000002
  | 8, 6 => 0x200000004000000180000004000000020000000000000018000e1010000000400000004000000080000004000242020000000800000018000000100000000000000000000002000000010000000400018404000000200000003000000000000000c0000000800000020000000600000004000000000000003
  | 8, 7 => 0x2420200000004000000000000004000000020000000c000000000000002000000020000000400000020000000400014202004144040000000000000010000000600028404000000080000003000000060000000000010808000000300000002000000040000001000000020000000200000004000108080000001
  | 8, 8 => 0x6000000040000000800000020002c2020000000800000018000000000000002000000040000000800000040000000600000000000000000000000000000040000000c000000100000004000000020000001000000018000000200000008000000080000001000000010018020200000008000000080000000
  | 8, 9 => 0x200000000000000080000002000000080000000400000018000000100000004000000040000001800c01010000000000000004000000080000001000000040000000c000000100000004000000060000000c00000010000000300000002000000000009080800000000020a20200000000000b08080000001
  | 8, 10 => 0x2000000100000002000000040000000200000010000000180000001000000040000000c00000008000000200000004000000080000000800000040000000200000008000108080105101000000080000000000000000000000200000002000000040000001000000000000000200000000000000180000000
  | 8, 11 => 0x8000000080000002000c01010002c202000084040000000800000000000000000000004000000180000000000000080000000c0000001000000010000000800000000000000080105101000000060000000800000010000000100000008000000040000001000000000000000000000008000000200000003
  | 8, 12 => 0x800000008000000180006101000000060000000c000000100000003000000060000000400000010000000000000008000000100000000800000000000000600000004000000000000000000000020000001000000000000000000000000000000080000000800000010000000200028404000000180000001
  | 8, 13 => 0x800000010000000080000002000000000000000800000008000000000000008000000040000000000000010001c2020000000400000000000000200000002000000080000002000161010001c2020000001000000020000000300000002003004040000000800061010000000200000010000000080000000
  | 8, 14 => 0x400000004000000080000004000000080000000800000008000000000000008000000080000000800c010100000000000284040000000000000030000000000000004000000080000002000000020000000400000010000000200000002000084040000000000000010000000200000004000000200000002
  | 8, 15 => 0x80000000c0009080800021010000000600000004000908080000003000000060030040400000008000000000000008000000040000000000000010000000800000004000000000006101000000020000000400000020000000100000002000000080000000800000030000000200000010000000100000001
  | 8, 16 => 0x4000000000001080800000010000000200000000000000080000004000000080000001000000008000000200000002000000000000000800000030000000400000004000000180000003000000080000000c000000100000000000000000000000000000010000a1010000000000000010000b08080000001
  | 8, 17 => 0x2000000030000000400000000000000100000001000000020005840400000008010110100000004000000080000001800000030000000400000008000000180000000000000000000000400000018000a101000000080000000c0000000800000010000000800000004000000080000001
  | 9, 0 => 0x40000000800000010000000200000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 4 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
private theorem z6_304 : ∀ i, 304 ≤ i → i < 318 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 304 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 318 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304)))))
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
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1772 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1760 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1772 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)))))) (range_split (range_split (range_split (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split (range_split z7_1264 z7_1280) (range_split z7_1296 z7_1312))))) (range_split (range_split (range_split (range_split z7_1328 (range_split z7_1344 z7_1360)) (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424))) (range_split (range_split z7_1440 (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536)))) (range_split (range_split (range_split z7_1552 (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split z7_1664 (range_split z7_1680 z7_1696)) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 z7_1760)))))))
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
private theorem z8_960 : ∀ i, 960 ≤ i → i < 975 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 960 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 975 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896)) (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 57 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 9 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 57 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282366916219950449967950928292085760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [16, 15]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105453__k11_aux

theorem PEqualNP.Outside.V_meta_105453__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366916219950449967950928292085760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366916219950449967950928292085760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105453__k11_aux.upper, PEqualNP.Outside.V_meta_105453__k11_aux.lower⟩
