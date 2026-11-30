import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_109991__k11_aux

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
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffc0f000ffc0f0000000000000000000ffc0f000ffc0f0000000000000000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffc0c00000c0c0000000000000ffffffffc0c00000c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffffffff00f000ff00000000000000ffffffffff00f000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffc0f080ffc0f0800000000000000000ffc0f080ffc0f0800000000000000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffc0c08080c0c0000000000000ffffffffc0c08080c0c0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0f000ffc0000000000000ffffffffffc0f000ffc0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffc0f080ffc0000000000000ffffffffffc0f080ffc0000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_94
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (22, 86), (24, 88), (26, 90), (28, 92), (30, 94), (68, 76), (70, 78), (70, 86), (72, 76), (72, 88), (74, 78), (74, 90), (80, 88), (82, 86), (82, 90), (84, 86), (84, 92)]
def r1sG : List Nat := [12, 14, 22, 24, 26, 28, 30, 68, 70, 70, 72, 72, 74, 74, 80, 82, 82, 84, 84]
def r2sG : List Nat := [76, 78, 86, 88, 90, 92, 94, 76, 78, 86, 76, 88, 78, 90, 88, 86, 90, 86, 92]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [81665889556556, 90478961118296]
def xsM : List Nat := roots_94.map (· &&& dom_94)
def goalM : Nat := goal_94 &&& dom_94
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7b1311cf
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x555500000000000055550000aa00aa0000000000aa00aa0141414140000000014141414222222220000000022222222555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7c07c078f780f9cd9ab7ff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7cafbf7a5f9dd9ab7ffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_94 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_94 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_94 == dom_94) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_94 goalM u ys) : RunD dom_94 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_94 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_118
def pairsG : List (Nat × Nat) := [(22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 96), (66, 98), (68, 100), (70, 86), (70, 102), (80, 112), (82, 86), (82, 114), (84, 86), (84, 116)]
def r1sG : List Nat := [22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 66, 68, 70, 70, 80, 82, 82, 84, 84]
def r2sG : List Nat := [54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 96, 98, 100, 86, 102, 112, 86, 114, 86, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [77129397450336]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbcecb3b8
  | 4, 0 => 0x8f8d6770
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x15400000154000001540000015400028002800280028002800280028002850000000500000005000000050000088008800880088008800880088008954015400000000015401540000000200000002000000020000000200000550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d585
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f83c731cf00c03368dac00ffc00000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3d735cf48d23769daeb7ffd52148fffade
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 76), (24, 56), (24, 88), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 76), (68, 100), (72, 76), (72, 88), (72, 104), (80, 88), (80, 112), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 24, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 72, 80, 80, 84, 84]
def r2sG : List Nat := [76, 56, 88, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 76, 100, 76, 88, 104, 88, 112, 92, 116]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [92582789789792, 48499984457784, 92548831404108, 79285839476824, 57296278020152, 79337109605472]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc5e9c947
  | 5, 0 => 0xf6561b01b01a8540966cf63a965ff8fb883076ed8117df326946ba64
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008800880088008800880440000004400000044000000440000020202020202020202020202020202020011001100110011001100110011001188888888000000008888888800000004444000044440000444400004444000220020002200200022002000220020011111111111111110000000000000000
  | 0, 1 => 0x1111111110101010111111111010101088888080888880808888808088888080000000044444444000000004444444400022220000222200002222000022220000000000000001111111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc327053b2705275a05375905832755376505325405
  | 6, 0, 0 => 0x327505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe03cf800007b06ccb3e3f860003ff0781e078000c3fff8000
  | 0, 1 => 0x1837ff9f1bf2fffe007c3f0fc2007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e97cfaa0aa7b0eccb342d060a97ff57a1ea795a5d3fffd575
  | 0, 1 => 0x1d7fffbf7bf6fab400542f0ac2002a8a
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
  | 4, 0 => 0x286ce1e3
  | 5, 0 => 0xe4e4511db2968124119737c00db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 70, 71)] (by decide +kernel) (by decide +kernel) low_94

namespace S_119
def pairsG : List (Nat × Nat) := [(7, 71), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 112), (49, 113), (50, 54), (50, 114), (51, 55), (51, 115), (52, 54), (52, 116), (53, 55), (53, 117), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 100), (69, 71), (69, 101), (70, 71), (70, 86), (70, 102), (80, 112), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 86), (84, 116), (85, 87), (85, 117)]
def r1sG : List Nat := [7, 22, 22, 23, 23, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 48, 49, 50, 50, 51, 51, 52, 52, 53, 53, 64, 65, 66, 67, 67, 68, 69, 69, 70, 70, 70, 80, 81, 82, 82, 83, 83, 84, 84, 85, 85]
def r2sG : List Nat := [71, 54, 86, 55, 87, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 112, 113, 54, 114, 55, 115, 54, 116, 55, 117, 96, 97, 98, 71, 99, 100, 71, 101, 71, 86, 102, 112, 113, 86, 114, 87, 115, 86, 116, 87, 117]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [93686512170592, 42980917796918, 91427828031559, 77065257170518, 56175274450998, 77129412200288]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x16daaa35
  | 5, 0 => 0xd2b51d07c7f51215ae2fac5ca976736f51a3af223ee9ee153a6ad51335c301cf26c13547
  | 6, 0 => 0xeda32f29d3ddc9707751cc3664980b29623d3b8f6018f2275b711ee34c026c324114a7bd
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00aa00ff00aa00ff00aa00ff00aac000c000c000c000c000c000c000c0f000a000f000a000f000a000f000a0cc00cc00cc00cc00cc00cc00cc00ccff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000c0008000c0008000c0008000c00080ff00ff00ff00ff0000000000000000
  | 0, 1 => 0x3f003f003f003f003f003f003f003f00000000ff00ff0000000000ff00ff0000000000000000ff00ff00ff00ffc0000000c0000000c0000000c00000ff00ff00aa00aa00ff00ff00aa00aa0000ff000000ff000000ff000000fff0000000f0000000f0000000f00000aa00aa00aa00aa00aa00aa00aa00aa
  | 0, 2 => 0xf000f000f000f000f000f000f000f0330033003300330033003300330033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x3121e051190e02b4623214666200ab188c051990a028d264014671180a3114805
  | 6, 0, 0 => 0x51221c0668c512219631448061c4885018628990061c52440186714480618a28801803119005
  | 7, 0, 0 => 0x62891006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc6d7ff957c00e0000781ff0060781907c3ce381e799f000007ffff83ff001ff801e00000001807fffffe000000
  | 0, 1 => 0xffc7fffe1f83ffffe00001f000007fffffc0000000001ecc86d7ffffe400ffe007fe1f0000780007b321b5996559
  | 0, 2 => 0xf03f0781f87fc31c7e18660
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffded7ffb57d54e90aa781ff51e47a9b07d7ceb8be799faae5bfffffabff401ffa81e551a42a9a07ffffff55d7f5
  | 0, 1 => 0xaac5bd561f8154690000015000002a8a02954400aa281eeeefffffffec00bfe0057e1f51007a8a07b323b5996559
  | 0, 2 => 0xf53f47a9f87e83147418660
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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
  | 4 => 1
  | 5 => 5
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcd851ce9
  | 5, 0 => 0xf6eaeea6bc11c6ac8448e8c920ca0b611ea5c1f9
  | 6, 0 => 0xe1bfe3c066c2c4d11c990bba14650098
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x25040200
  | 5, 0 => 0x40100001004000040100000104000084100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 30 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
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

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 96), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [12, 14, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 68, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [76, 78, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 98, 100, 54, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 54, 58, 114, 54, 60, 116, 96, 98, 76, 100, 78, 86, 102, 76, 88, 104, 78, 90, 106, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [77163890751584, 81665889556556, 50707631202360, 55174329945144, 55105813502008, 81562271375436]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 9
  | 6 => 25
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd365e2b0d24924268def876c5f28dc4c5441e0b646b6c43842a96e170545a8f5022c8dd0
  | 6, 0 => 0xfdfd1678f8bc6304f0a615cdede55015d53f521ebf1ea4f5affe837babe7c392a419e321a29f36c09f458d09653b719e5de930955204903b3ffaa2fb3fbeb21a2f2285752e62305c2cc3c1982b0886a52863fb7d233de51b20b6c2f51e7f40b40bd32a63
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66c9dcc0d1c4b9451a9f0900429eb586be9ea5623e9629d1cc8afe4f4e77c76deb7435522363fab46e635d6ed14900c2cb45cf79b5407e183834e3af2317d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000001410141014101410141014101410141000002aaa80002aaa80002aaa80002aaad5440000554400005544000055440000aa00aa00aa00aa00aa00aa00aa00aa014141414141414141414141414141414000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000
  | 0, 1 => 0x8888aaaa8888aaaa8888aaaa8888aaab555400015554000155540000000000022222222222222222222222222222222404050504040505040405050404050500000000000000000aaaaaaaaaaaaaaab55540001555400015554000155540000282828282828282828282828282828280115555001155550011555500115555
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa0000000155555555555555554141414141414140008800880088008800880088008800880550055005500550055005500550055aa88aa88aa88aa88aa88aa88aa88aa8955400001554000015540000155400002aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000
  | 0, 3 => 0x155555555555400015555555555540002aaaaaaaaaaaaaaaaa802a802a802a8055555555550055005555555555005500aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a155415541554155415541554155415542aaaaa802aaaaa802aaaaa802aaaaa8055555050555550505555505055555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xb39062538d8502a86608156750cca720d20538c48029c833014e33140a4188205
  | 6, 0, 0 => 0x3cc8310180720c4053cc622819426d0206189a50818ea98d2063a862a81967509b463aa633019436a420601d433014f2189a0659c626958f1189b063a8627818ee189a06
  | 6, 0, 1 => 0x16750da9638c4f2818ea20c40654c620818e26d0a0659d531898ea6a68065a8626858e36a4a06
  | 7, 0, 0 => 0x1d436a40cb3a862681ceae8c4d039d43134107e1d431340fb3a862681c0754c620301431342063ab431340e78a862681cf950c4d03816750c4d63e1431340e750c4d281ee750c4d039d43b09a07
  | 7, 0, 1 => 0x3a84da01807189a50378ea189a07
  | 8, 0, 0 => 0xea189a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ffffc000000e001e18f0f00fff807ffc00c7000038000ffc00fc0007f83fcf800f9c1e1cf0ffffff800003fffffffe00000000
  | 0, 1 => 0x1cfff8e7fff33ffc001fe0000001ce390e666b338000f801e1cc0f000007fffffffffc001fe000ffc1ffc18f878c3c38ffffc7fff003
  | 0, 2 => 0xffffffffffc003fffffc1e1cf0fe3006f18014003fc0fffe01f00c1cff90e7febfff80001c0000ffcfffffff8003ff3fc00000000000
  | 0, 3 => 0x3fc001fffffffcfffff807f83fcc03f01fffffff3e003e7fffffc3f83ff9c1ffcffffffc07fff83ffffc0f9ffe1cfff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92925fffffd551909e8c9e18f0f00b6f80555c00df5240faaa8ffc49fca24ff83fcf909f9c9e1cf0f6d6da000002aaffffff25557aab
  | 0, 1 => 0x3cf7f9e777f33ffd241feaa8ffc3ce391e666b338909f849c1cc0f0000036aaa1553fd241feaa8ffc1bd818d878c3c20adbf05557003
  | 0, 2 => 0xfffffffffffffffffffedf5ffaf82004c10014002d80d76c01f00c7dffb3effebfffb5241daaa8ffcfffffffffffffffd24124000aa8
  | 0, 3 => 0x3ff6d7fffffffcfffffedffdffef6ffbffffffff7f6b7fffffffd7fb7ff9dbffcffffffda7fffa3ffffdbf9ffebcfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 31 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 31 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 31 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 31 then wireAt i else 0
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
  | 5 => 5
  | 6 => 45
  | 7 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf80c01d6d366161785674fb31d98f4c0112a494f
  | 6, 0 => 0xf14685faf0d81135e630d416d3864eabcf097fc5cd301b53b9965a73b82a80b4b6213bcdae5a0ed7adb1ba19ac45e05aa44baa9197485f95941b81308d5c9d228870eb768329b9df78a8109f7829dace721a0e6b712011f86806fd8b6554d61060d035ed60b214fe47d0e34d45a37942427ffe9d365b989034efbed1321fc6b12c0bc92f29bc494728dd5a3c24ddc6891f376cbd1d8a736a1c041e2e1756431314e06d240b71a2b90794ed70062913b10114de3f
  | 7, 0 => 0xffa47019d37497c9d208be0ace630649ce5d6c26caad8994be7047f6afb03a38a95904f9a6db651591edaff88ed503768a8e20287d9312506b3ea21160b05f565f44859744996c483b20f4e1313480692faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x84101801010000004101
  | 6, 0 => 0x20e10200000021020000300002000000000100001000001210200000000010000100000000020e1020e102000010000200002000020000300001c11020000206102000020a102121021210200003
  | 6, 1 => 0x10610202102000020000081102061020610200003000010a1020a10200000
  | 7, 0 => 0x200002000000000200003000020000300001000010000300002000030000000001000020000200002000020000200002000020000100001000020000200002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 25 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 25 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(7, 71), (12, 76), (13, 77), (14, 78), (15, 79), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 96), (65, 97), (66, 98), (67, 71), (67, 99), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101), (70, 71), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 88), (80, 112), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117)]
def r1sG : List Nat := [7, 12, 13, 14, 15, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 38, 38, 39, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 52, 52, 52, 53, 53, 53, 64, 65, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 70, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 85, 85, 85]
def r2sG : List Nat := [71, 76, 77, 78, 79, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 101, 54, 102, 55, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 54, 58, 114, 55, 59, 115, 54, 60, 116, 55, 61, 117, 96, 97, 98, 71, 99, 76, 100, 71, 77, 101, 71, 78, 86, 102, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 88, 112, 89, 113, 86, 90, 114, 87, 91, 115, 86, 92, 116, 87, 93, 117]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [56209636874296, 93661244579911, 82597309593688, 81665906526028, 49603841516088, 80440967247456, 91582767713368, 51811370557496, 77181087070560, 93782008092748, 56209668071480, 77099751126614, 82682940504160, 50707648045368, 93583901876812, 82665761421410, 93686646388320, 77099750018134, 82665761290338]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 18
  | 6 => 177
  | 7 => 864
  | 8 => 503
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5583330
  | 5, 0 => 0xd816b9a09fdbba9f9acae7ba91a3fe9c8ed4a814812a66a87b6b024b78f64ef675f10e137117510b5cb9ae544fad54104ca7e1e94c62490e463b690a3c5ab75317e9feff1245e8b9
  | 6, 0 => 0x745c7f2173241c9670a987cd70425a696d2d02c56cd957186c6544516ba6a4606a306d83667394b963ca468b638ee9cf61349fd5601dfd165fe1344d5f80fcb059e90d02570b5ef65472c89f52da1f8e50c4b4144f26c2714a219f0049ef562a4939700a48dcd5674600354f43da093240b9d19e3d0870a43adffb0b39492d1c38407f083754b5833701c371337cb715331e6ac02da0e5232c0cdf752a2b817029a47855294fdd3f23f7012c21b7d722213c2b491ec7fd361e344ad11c64f0801899f4d218792c7c185fb09f18391e36176e0ed41596114a1430cdc81394750e11cc76e70fa3194a0e233ece0ba818c40a26d20009b270880504ba1d0110ee76
  | 6, 1 => 0xca3657f6c74b49d7c735a765c5418763c50a69f3c4d69682c4c5b7f2c3d9d7afc39f0062c2e73d69c11ed75abedf963cbb3db1f9bab34785b9e6f527b92477e7b7ade4d4b65b22dab50012d4b4f82930b4dead53b2a7c5bdae8d79b9ae8236b9ae1dbc76acd56ee0ac3c8ddbaa523302a899f5e0a77118c3a4edac6ba2ded78ba1ee93e6a08973f09f328e169f1912399d8feb2a9c7af0069ba8ec309b35a13097a9cee393f671c68ffc489b8cf978fa8cdb9e198b56f8df87a5bc7986ea178283a32528839f0c80821eb95681d81ff9816a23fc7ff6089d7fe5f3cc7f6d5dca7e178e147d782c7c7c1d01a47b9e6a037b26f3a77afa768a7a0fe6e7769ec764
  | 6, 2 => 0xff4a56e1feb6a47cfbf3b3eaf9c7d885f9ae5ca8f8ac4727f7ef47faf7470781f6405c8bf6186af5f5d78a13f490ecd5f3e6645ff37d4be7f1a52cfbf02244b1ee521863ed547779ec6cae0eead6ecdde9bbc220e8f31155e86049dbe83b8b56e8024685e6ecfa57e5a608fae55bd21be4fcbae0e46b590ee445ac0ee42792d0e3770be9e25f9a7fe1989160e0b1954edf4548b4dd90ea33dbd88a9dd9649b7cd72641ead5a217efd3ad2248d2fe320dd207ab2cd12d4ba0cdb7d596cd9b62cbcd22c84f
  | 7, 0 => 0x1300b680124b489e124735061234946b11b2c035117fd5db115b715011333a9711212c48111164b510ffcc9c10d0e74110c61fff10c2f50510b361a1107ee145106f59aa10048b0e0fa9733d0f69e99c0ef3b7fd0e9ae28d0e3a65150e150fb00d16ba5e0ce5b7c40cb169890c902a490c8712ea0c7fb08e0ba052fb0b691bf30b37ca880ac3c2f00a731c6f0a35e04f09e815d90983d093097cf25e089a90f107b3f6a506e6a5af067fba650679547205e7d3b305362ebb04c274a2046c56c70453a7160439375003e23990037b898703688d6503037fac02b507200241e29602225ac90217f6ea01d9bbc60187ef960184448500bd337000957acb003959e7
  | 7, 1 => 0x27daf619269fc355265d7657263cde682634f4c4263428a3260419142603011525fe02b425c9547825b64e9e2579799f251ff9a0249ed5922457c97323daaaca239e6b4b239e17062378220f236c03ce233d998e231151c22304fb0d22c9928a2246f04722340cba20cf6a4720ae55402039438d1f3f09f71e62afa51e502afe1e2d3a7e1e15127d1e1359b71df8bd821d79596f1c8bd1f21bff9afc1bf5e1041a8af6b41a689af619fed26a1930386b187aa23a185335d21815c0da17f3691517b304a0179f56e0162a77ff1626f00815e1007b15bd1ec414e9bf2214bb08ce14b64af3149703f314918ffc143cdd4213f3707213cca60e1385109f137b7642
  | 7, 2 => 0x3a12801f39c4b5a939b6d15139a54431398eef7039319ee8390ca17338dddf433730aaf536c2c6103608647035a094a8359605a0357a787a34dbcbf63433f148343365e433abf1fe33a1d4ea33153461328181fc327dfa0531d91bea31cf58a0315b24cc30fd7c3030fc9c9530ea0506300cc5472fd2803f2fa77c282fa12ac32f4f3ae72f3605002ee83a8a2eacc6202ea2529b2e8b45ee2e5488252de1a7bd2d46e0c92cc663a72c2916912bf013192bebff812bba257a2b895bc02b7899f42ae907422adb17f52ab8bc422a45dbab2a23f4e02a23497e29ecf39b29e3487529dbb78d29c92c4f29af40fd296d635e28e73446289969d02831dca6282ad52b
  | 7, 3 => 0x4e4689044e08ec434e04f6154de81f684daf738d4da34dc14d974eeb4d7ce0cc4c83a5fa4bf834c04b9ba3ea4b4903c74afb74aa4aa582d64aa167104a256f2949dd75b749c382004991c11b498c6bec484b38dc48471d16483e998a47771f3f472c79c24684fd504666328c452a8d1e44b37bcb439c06ff43947847436df6ca434e2aa442e4dc3642d0432442b13e16428bfec142870bdb4234e402421faba541ee1c4e41c1df4a417fc0944141bd0540f8443e40f3479240ef33fa406732c9400fab323f8ec7693f0028873ed82e5f3e43a00d3e0eeced3df1af803dc122773cd70c963cabcc2d3c766e513b8db45c3b869eb03b38293d3b3596cf3af7f12a
  | 7, 4 => 0x5fa49b895f8e52905f57bf115ece81bf5ea340ce5e84028c5dde03f45d4a518f5cf5910d5c6f7e7f5c6f06355c13b8715ba7b3515b2f385c5a9addfb5a576a4c59e6eac659b96e77593190ac5922ea8658fc3f3e58712b435829c5eb57b3b768578f333a56cf2e8f56b5173b5682f50d566de424563011c755e5f96d5595cf54556ef3b355645e6454c5c3a154ac180854907275548e528e5452cfc05429d84b53fe502253c3432c53b74a9a536a91e25367d71a5346d486530a146a52e18ab5522f72ed51bceae65156c23f513cafa55127d96850da0ef2508a6fe15048f408502950cc50145d9c4fdab0ff4f9b58fd4ef179db4ee0995c4eddeff44ec64ed3
  | 7, 5 => 0x7447234b739859d47318b35072b1571271b5c23171483d0f710571fe70bbaed6709b34bc708c04e070607915705255ab70303bef700816366f6568216e93a4626e36c65d6d5798886d41c33a6cf638bd6cf2899a6ce927626cb6ebe16c5f0b096b7f01cc6b34f9f16b1685c86b04a4196b0090816af45aa56acca3e36abfb9166ab608506a4db41f6a24b61069fa57be69e5f38469dc7ee56944775e68ba7f13685310e867f50e076782860067506bad67479495673f4c2866fc8cd366e9484065f834e66566451d642f99e06403b657638863a863686534630a18df629c57616275014361dcb67b61d0533a61b2090b6181971b5ff72cc25ff310fc5fe28935
  | 7, 6 => 0x875bae1686d2dcde858ea462856d995c848f9194847892e4845e76be83bc0cd483ae5f9e833473b683134f6282c4879382b097ff828287ca8266625e82649a208218446380b06233809451948090e31c806297bd805b983780564e057ffcc4f07fcfd85c7f631a387f570ff07f43c67b7ebd748f7ea358697e8f65687e0913087e014e3d7de514707d7fd5b67d58310d7d475ee27d325dbf7d2177ed7d0d2faf7cfc958b7cea88a37bff4cd57be6b32d7b9f24317b22aca07b205a2c7b16cca47a3a7252798cf91f7911f3f078952a9f786ac26e776d562d7703b2f776f5b2c976f25705767a75a5760bd12475f567b0751cf5707481677e7480cfe87468dbe8
  | 7, 7 => 0x9a552cae9a3e72399a2aafab99a96ef6999572f6998967bc994f05359886f9ef984822e497b148d0971df7bf971c66b796ec295d96c84868965f42d896419d6d962e60869537cc969509619594a1bc98945e343893e5cbe993cbe0d29388ab5b937bc7e49360934e92cbdb9a923af0979210642891d10b0191b217d39162ab0991594fe8913fc5b290fc68cc90faa97290e847ba901e67d39004c8ca8f7116658f6d02cd8f5a87fa8eff2d2a8ebddac68e8f31768e51afca8dc931fe8d47d5e18d391bff8d32f1478d289ce68cd964bb8cd53edd8c97af848bb224cf8a55d2268a2888ea89b5f81089517772886bb654884a06e7883da61f883a1e2887ef607b
  | 7, 8 => 0xabef5dd6aba21d90ab739c09ab1e6490aa9420a4aa8b77f5aa5056b2a9f31830a9e134e3a9be5ca7a999d69aa92d13a9a8ba78a9a84fa4dfa82dbc4aa7d8b92da76d6ab2a7596435a71d0a4ba6eefa16a6b712faa6469404a5ecd2b1a59c86faa57dbc0da56f79faa55672b6a500c3e0a4c2c051a40dcb03a3e62296a30fcab5a2feb719a1d49452a1c4a359a1b458e3a16f16ea9ff356169f73db939f7181e09f56dc099f4ced1d9f3780289f3403d49f07a1fc9ef1634f9eddb0b79e36d2649e1e2fe69e0e98239e0341399dfb63cf9d6834e89cc42ee09cb31c739cb2a2349c2486ca9bc1b33b9bb322ea9b92527f9b86401d9b4af1969b0709fd9ae143e9
  | 7, 9 => 0xbf83f7c1bd3de92cbd339cbebcb8b0f6bcb84041bcb499b3bcb49530bc8c5f21bc6486b8bc59c526bc21c0afbbc3745abb30c93fb9bf602db94cd0e8b9388b3db9375b9fb846c6edb80069d2b7b5fe2fb78a7264b77241e9b75a353eb73dbb3eb6a0808bb5e996d6b5d52153b5b8f130b5af351fb55bb435b5371cfab530286ab50a61c8b48a66c7b42f5aa3b4098ec8b3e83fc9b37d6ce8b32dd002b3086b3ab30675b2b2e6f780b20a6775b1f69d32b12eba5eb112c5bab1108cb0b0eb5c7fb08b28f8b032edd5b02f8b89b0108e69b0040d53afa095e0af9c5338af750a15af586127af44ccefadbefb81ad4b575dad166f31acc4bd5cac5bd2c7ac523555
  | 7, 10 => 0xd1b7c9a9d1a91410d15ac8aad140a754d10f5981d0f96014d0a2f2ecd0563805d045cd86cfe00e55cf8e34becf5bf914cf007eb0cefcf6b9cec838b8ce860bb7ce849c83ce26e691ce183ed9cd886acdcd7b9949cd2dcdf1ccb0237dcc8bc1fbcc669e25cc517cf3cbaf31f0cb939df8cb761153cb214f4fcb03894ccad384d9ca4fc4a6ca3cf40bca3a5173c94fc850c945605bc92704a9c8c84686c8673e74c748471ec6de2ca1c5d9fc4ec5c38ed1c56630fac5186684c50741ccc470b142c427aa15c3ec82f8c3d27677c369ea01c3246cf4c2aac395c244f79fc1dcdf04c17e92afc1609695c0f11e14c0c99b53bfdf6843bfd1185dbfc350b4bfb67be1
  | 7, 11 => 0xe5661d35e53a925ee4205b86e40dfedee403b329e3e115d3e2c43c41e23cc773e1e899f6e18ef674e17f25fde154a8fae13de105e0b26669e0a04c60e02fe6a6dfd6b952df358e02defa5f00de50faa1de4894d4de1622acde096a95ddbba01fdd7740f2dd455094dd17d239dcc11cffdc9f5b07dc335ae4dc198727dbbbd8b2db2135beda1b9afdd9d910ead9c7c937d9c529f5d988d2ead969bdaed93f40abd92a8695d8b3a6c1d8726130d8124109d7e9df34d72631afd654ba97d600ba5dd5fe0f03d5b7f70fd486754ad471cf30d40d082cd3c5372bd3b13f3bd3abeb5ed39c51fed2b1965ad28a48fcd275bea4d25c038fd2178536d202a09cd1d9204f
  | 7, 12 => 0xf83a85fff7fd7f57f7ae3510f780c77cf75b0221f7215584f6d0cfe9f6c177d0f6bb2139f665e77af64e9701f5ef30d3f5e03c05f4f61812f4d3bca8f4c3c61ff4959a9af4694b06f44badfaf447d024f40e2feef403192cf30616abf27a756bf26ec657f264f621f1ee5b8bf19ff405f10f8f43f0c8d92df0b3f493f05a6807effb71ffefd50b66ef458bdfef189e53edc161b4edb5ee6dedb1d2a7ed8889f2ed853575ed096c95ec63bf3bec1a5c24ec1a55b1ec0c5124eb477ce2eb22e140eab89a10e9d2a346e9cd6afbe988f496e984d8d0e8773174e83af8b5e7d97a98e7ce666ee69d1a69e65dfd23e603d098e5d3c32de5ca3d2be5abbc3ae575d4bf
  | 7, 13 => 0xff7a5a54ff3a73d5fef68ba2fe95b362fe880d49fe0093cffdabb2f7fd9c6aa0fd998430fc792c06fc6db308fc5978d2fc23983dfbccd141fbc92630fb5e3d05fb44f4a7fb36ffa2fb0e9d19fb0084e5fa88a085fa7ee474fa6dc145fa6d2ca9fa0eb0fffa0e9511fa06cc4ff9c94e43f8d54773f8b68fc1f88a64e1f874c9fb
  | 8, 0 => 0x28e371b928d33cda278bc2742603f20d25050bbd24582c8423eb509b22643afd20d53b2f20d44a152073dbac1d29cf891cf51ab41ca7503e1a69146e1a19358c19cec221198c7073191da05119056fde1884162217beeb92179e92531783eafc168f19c115ecdf7b15c9f8f414e4c63814d87607144d75e413e03d4013d5d67113b0aa691363b45d13525e1412afea6012621fea12034bf41134d98b10cf47f7100ddd37100673930f4b63b70ea43b7c0d35e4690c5d09e50c3965cf0b0c56a20b0609310a7c280e07e8d25007a8ecb8072f7f9a0703f3cf06d3b6a904da4117039fa6b5033360f9030285c302c61e3b01701e9d0163536b0067243900274461
  | 8, 1 => 0x44a1f91244542e9c431145a44210a9cf41cdcf1041bf3ebf41bedf38416b83fa4157e95441579f7d4129e34b411db98440cb005240bb73744005044c3fb6052e3fa2db913f6bf1183f3c68383ea9d6383e70b6583accaced3ab9038339a40a0839a231d3394fb8b438bf936638b59803379bce513758d8c136703f8936703943360b263135d77e8e34a6bbf3348ca9593415ef493380ffa732a3cb593271372f326090e231aa84b7316461b03158e5f730f8a76830ce2a652f6adf782eeb9d9e2ecb0af82e8161812e33970b2de250752d9c2f0a2d3767d92d137bb42c6d94d32c54b4db2bacdc4f2b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb
  | 8, 2 => 0x6252acaa61c4ca0961aab76f6176ff9361437d3a60de9ed75fe8db155fcb7c025ed814615e76f40d5e46c38d5e2929975e10b92b5d2960755d220a4f5d16d8ca5cf92bd15c09abb45bbbe13e5b5f44915b104e755b0a368f5b03cc9f5abc8ed05a3189ca59e3bf54595bcad858afec9556cab36256bc14ea5627727b561caa3e55b5695753ad0ab1535bbafb53580fea52f4ce4052c7434051e8ca485193eedc4fd860234ef8d9b44d2c78994c976bcf4c5c6bea4c52afd94bda97b44bc1e32f4b9d19a84b7de22049d14abc48c49ed048812873485d335648262bfc47b4076a479eb2bf4750e8494747e7a84729fcca46a7880d454ab35b451c491b451304ac
  | 8, 3 => 0x8028538a7f1aac2e7e64327c7e439ce07e29734e7dc3de7e7dbe67387caee35a7c64df8a7b71e4607b6994847b4f81ea7adff66a7a915ed17a4a86af796de2c7781bbe8877666fac7761408c771805597656ba3b7646b1b37610422375f5044775ae762f7432ac4a741abbac73e2a59b73d6544573c806ee739aba4d737eae2a7349f806726882b671e3484c712eded371246430705be07b70253891701382ee6ddf9bf86dc9ac696d7021b16ccba2d86c7230226be59fe46ba28d866b6945db6aad1ab56990f250698745fb694327da67fe436466a00faf6633c4bb65c297b665a3f96a65a0717365386bc5648b31c7641f1403632f3cb562f4f7ad6256236e
  | 8, 4 => 0x9e7fde839e57715f9d7dd3be9d5b548d9d4346a79d1ccf2c9cf57c319c8471599c702a6a9af4a6149ac5a49b9a24df759a1f04419a1ae87b99f35381999d40fd99563c299953801d9856c76d9838f144973ed5bb971b78fa96c7ac3d9570bdbb94a40e8993ef512a9315886a92c712f7924c0e4490f3b9b0906cc8fd9052b6639016997d8f50254b8e53f6198e51afca8d1ef3018d0962348cf5db518c2c63ac8bf9ac1f8bf8ef468bd5dd3d8b46ae338ab1aaa88a80765f8a31c0758a2c30a9890870db88d988be88d05816873abcfc873a7812869920c38679d8ee863e8dca85d3cf8784554d6183ace74f8379858d8335bccb82912c53815e91d780761e00
  | 8, 5 => 0xc25b793ec24a4dcbc2054b3fc1c7c6d9c1905420c1162fb5c01f313fbf6fd654bf45b7d7be91cc00be9151c1bdbf2075bd29a123bceb6dddbcd86f7ebb004d94bac266c8ba7e2584ba6412eab8fca74cb8a6039ab7f3667ab78bf1b0b7304f88b6e81122b6ad522db521d7e2b3294770b2eae545b2de2e72b1b9b89cb12b8a76b0ba412eb0a24d24af890e33af1e1cf4ac857047aba938e9aba72f48aaab0016aa2928b5a9167427a8f285a3a8836763a86d7689a7a34756a7699ab9a6132c8fa570bcdca53e5d47a4dddfcfa4a1cf37a3bc95ada3a5a005a32a8da4a2dc573ea2856c09a23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9e80c2f3
  | 8, 6 => 0xdf7e4a35df333469deea97d0ded08536dd2676c2dbfc84aadba22175db9cc1d4db6181a4db194a79da3f81b9da117184d980a4dad92f797bd8bf007fd8233b4ed7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d6324223d553ab03d513ef94d4f48d21d49761c3d4289873d303e22ad2ffd68cd2ef3c3dd2e7ae7fd2353266d22a196ad18f0176d170931fd134612bd0a58c92d051f780cfd519a2cf7e006acf2a06eacd1d64afccabdf2acbeb459bcb9ed109cb56f0a8cb510693caa8a944ca6f605dca5fb61aca247a61c95ae30ec954b4f9c93813c2c8056c20c78ef939c749d4ecc50d2899c4c3a943c4852277c2938dd3c28f7a3bc2797b39
  | 8, 7 => 0xff8781e4fe9888c1fe1aa226fe120a71fcfd74c7fc53be82fbfa4a8afbd7cab9fbb7c077fba678c4faea3f8cfa46cffdfa3b72c5f9eda84ff7e6fda7f7e43a7df7705476f6968bb6f5fca222f5d284e5f589f083f4eb2b32f4e5aef1f4d26aa8f43ab31cf3af6996f2d80fa1f2301733f1551f9cefd70c9eef56e089ef463ff4ee9ef714ee573222ee43f5cfeb9a0147ea5ac554e9b0e5b2e8518078e8083267e7a23e5ee7489cb8e61bc707e60659a2e548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e144e1cadffc3c88dfb16006dfae7212df80c0bc
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fe2409462dec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35aa83b7fa904481bd867a875885e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb0136c21e2330be63352efa42272a92cbe429b90324227957f719d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ffc0ff80ffc0ff80ffc0ff80ffc0ff80f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffc0f080ffc0f080ffc0f080ffc0f080ffffffffffffffff0000000000000000
  | 0, 1 => 0xfff00000fff00000fff00000fff00000ffc8ff88ffc8ff88ffc8ff88ffc8ff88fffff0a0fffff0a0fffff0a0fffff0a0fffffffff0a0f0a0fffffffff0a0f0a0ff00ff00ff00ff00ff00ff00ff00ff00f0c0f080f0c0f080f0c0f080f0c0f0800000000000000000ffffffffffffffffffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 0, 2 => 0xffccff88ffccff88ffccff88ffccff88fffff0f0fffff0f0fffff0f0fffff0f0003f003f003f003f003f003f003f003fffcc0000ffcc0000ffcc0000ffcc0000ff00f000ff00f000ff00f000ff00f000c0c08080c0c08080c0c08080c0c080800000ffff0000ffff0000ffff0000ffffffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0
  | 0, 3 => 0xffffffffffaaffaaffffffffffaaffaaffccffcc00000000ffccffcc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffccffcc0000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffc00000ffc00000ffc00000ffc00000ffaaffaaf0a0f0a0ffaaffaaf0a0f0a0
  | 0, 4 => 0xff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f000000000ccccccccccccccccccccccccccccccccffffffff000000000000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffff0000ffff0000ffff000000550055005500550055005500550055ffffffff00000000ffff000000000000
  | 0, 5 => 0xffffffffffff0000ffffffffffff0000ffff000000000000ffff0000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcccccccccccc8888cccccccccccc8888ffccffccaa88aa88ffccffccaa88aa88f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0ffffffffffffffffffffffff00000000cccc8888cccc8888cccc8888cccc8888
  | 0, 6 => 0xf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00033ffff0033ffff0033ffff0033ffffffaaffaaffaaffaaffaaffaaffaaffaacccccccccccccccccccccccc00000000ffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 7 => 0xffffffff00000000ffccffcc00000000ffccffccffccffcc0000000000000000cfcf8a8acfcf8a8acfcf8a8acfcf8a8a0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffff0000ffff00000000ffff0000ffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00f000ff00ff00ff00f000
  | 0, 8 => 0xff00ff00ff00ff00ff00ff00ff00fff0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0ff00f000ff00f000ff000000ff000000cccccc88cccccc88cccccc88cccccc88f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffccaa88ffccaa88ffccaa88ffccaa88ffeeaaaaffeeaaaaffeeaaaaffeeaaaa
  | 0, 9 => 0xfffffffff0c0f0c0f0c0f0c0f0c0f0c0fffc0000fffc0000fffc0000fffc0000ffffffffffffffaa0000000000000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ffffffffaaaaaaaa0000000000000000c8c88888c8c88888c8c88888c8c88888ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 10 => 0xffff00000000ffffffff00000000ffffffccffccffccffccffccffcc00000000cccc8888cccc8888cccccccccccccccc00000000555555550000000055555555f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffeeffeeaaaaaaaaffeeffeeaaaaaaaaffccffccffccaa88ffccffccffccaa88ff00fa00ff00fa00ff00fa00ff00fa00
  | 0, 11 => 0xffffaaaaffffaaaa0000000000000000ff00ff00ff00ff00ff00aa00ff00aa00ffaaffaaffaaffaa0000000000000000fffff0f0fffff0f0ffff0000ffff0000ffff0000ffff0000ffff000000000000cccc8888cccc8888cccc888888888888ffff0000ff000000ffff0000ff000000f0f00f0ff0f00f0ff0f00f0ff0f00f0f
  | 0, 12 => 0xfff0fff0ffa0ffa0fff0fff0ffa0ffa0ffccffccffccffccffccffccffccffccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0033ffff0033ffff0033ffff0033f0f0f0f0f0f0f0f0f0f00000f0f00000ffffffaaffffffaaffffffaaffffffaaffffffff00000000ffffaaaa00000000
  | 0, 13 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffff0000000000000000ffffffffffc0aa80ffc0aa80ffc0aa80ffc0aa80ffffffffcccc8888cccc8888cccc8888f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffccf0c0ffccf0c0ffccf0c0ffccf0c0f0f00000f0f00000f0f00000f0f00000ffffaaaacccc8888cccc8888cccc8888
  | 0, 14 => 0xaabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc000000335577003355770033557700335577fff0ffa0fff0ffa0fff0ffa0fff0ffa0fffffffff0f0f0f0fffffffff0f0f0f00000ffcc0000ffcc0000ffcc0000ffccccc88888ccc88888ccc88888ccc88888ffccffccf0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 15 => 0x55000000550000005500000055fff0fff0fff0fff0fff0fff0fff0fff0fffffffffffff0f000000000000000000000555500005555000055550000555500330077003300770033007700330077cccccccccccc8888cccc8888cccc88880000ffff0000ffffffff0000ffff0000ffff0000ffcc0000ffff0000ffcc0000
  | 1, 0 => 0xffffffffffffffffccccccccccccccccafafafafafafafafafafafafafafafaff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffaaaacccc8888ffffaaaacccc8888cfcfcfcfcccccccccfcfcfcfcccccccca0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f000330033003300330033003300330033fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 1 => 0xffffffaaffffffaaffff0000ffff0000ccccccccccccccccccccccccffffffffffffffffffffaaaaffffaaaaffffaaaa33333333333333333333333333333333aaaaaaaaafafafafaaaaaaaaafafafafffffffff00000000ffffffff0000fffffafaaaaafafaaaaafafaaaaafafaaaaafffff0f0ffffa0a0fffff0f0ffffa0a0
  | 1, 2 => 0xffaa0000ffaa0000ffaa0000ffaaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffaaffffffaa0000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffff0f0f0f00000000000000000ffffffaaffffffaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3
  | 1, 3 => 0xf0f0f0f000000000f0f0f0f000000000ffffffffffff00000000000000000000ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000f0f00000f0f00000f0f00000f0fffffffffffffffffff00ff00ff00ff00afafafafafafafaf0000000000000000
  | 1, 4 => 0xc0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaffffaaaaffaaaaaaffaaaaaaffffffffffccffccffccffccffccffccffffaaaaffffaaaafafaaaaafafaaaaaffccffccffccffccffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0
  | 1, 5 => 0x3333303033333030333330303333303033332222333322223333222233332222cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffafafaaaaafafaaaaafafaaaaafafaaaaccccddddccccddddccccddddccccdddd
  | 1, 6 => 0xffffffffffaaffaaffaaffaaffaaffaaccccccccccccccccc0c0c0c0c0c0c0c033333333333333333030303030303030fff0ff00fff0ff00fff0ff00fff0ff00cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffcfffcfffcfffcfffcfffcfffcfffc0f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 1, 7 => 0xffffaaaaeeeeaaaaffffaaaaeeeeaaaa00ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555ccccccccccccccccccccffffccccffffff00ff55ff00ff55ff00ff55ff00ff55fffffafafffffafafffffafafffffafaffffffffffffaaaaffffffffaaaaaaaaffffffccffffffccffffffccffffffcc
  | 1, 8 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaff30303030303030303030303030303030ffffff00ffffff00ffffff00ffffff00000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffff0f0a0a0fffffffff0f0a0a0ffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff0000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 9 => 0xffffffffaaaaaaaaffffffffffffffff000000000000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000ff30ff30ff30ff30ff30ff30ff30ff30cccccfcfcccccfcfcccccfcfcccccfcfffffffffc0c0c0c0c0c0c0c0c0c0c0c0
  | 1, 10 => 0xaaaaafafaaaaafafaaaaafafaaaaafafffffffffffaaffaa0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffffffffffaaffffffffffffffaaffffffffccccccccffffffffccccccccffff0000ffff0000ffff0000f0f00000ffffffffffffaaaaffffffff000000000000000000ff00ff00ff00ff00ff00ff
  | 1, 11 => 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaa0000ffff0000aaaa0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaacfcfcccccfcfcccccfcfcccccfcfccccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffffffffccccccccccccccccccccccccafafafafafafafafaaaaaaaaaaaaaaaa
  | 1, 12 => 0xffffccccffffccccffffccccffffccccafafafafaaaaaaaaafafafafaaaaaaaaffffffffffaaffaaaaaaaaaaaaaaaaaa0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffffffff0000ffff0000ffff0000ffffffffffffffccffccffffffffffccffcc00000000000055550000000000005555ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0
  | 1, 13 => 0xfffafffaffaaffaafffafffaffaaffaaffffffffffffffffffccffccffccffccaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ffff0000ffff0000ffff0000aaaa0000ffffffffffffffffffffaaaaffffaaaafffff0c0fffff0c0fffff0c0fffff0c0
  | 1, 14 => 0xffffaaaaffffaaaaffffaaaaaaaaaaaaffffffaaffffffaaffaaffaaffaaffaa00000000f0f0f0f000000000f0f0f0f00000fff00000fff00000fff00000fff0cccccccccccccccccccc0000cccc000033333333333333333333000033330000ffffffffff00ff00ffffffffff00ff00fffffffffafaaaaafffffffffafaaaaa
  | 1, 15 => 0xffffffaaffffffaaff00ff00ff00ff00ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffffffaaffaaffaaffffffaaffaaffaafffffffff0c0f0c0fffffffff0c0f0c0ffffffffff00ff0000000000000000000000555500005555ffffffffffffffff
  | 2, 0 => 0xaaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffaaffaa00000000ffaaffaafffaaaaafffaaaaafffaaaaafffaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3aaafaaafaaafaaafaaafaaafaaafaaafffffffffffffaaaaffff0000ffff0000
  | 2, 1 => 0xffccffccf0c0f0c0ffccffccf0c0f0c0ffffaaaaffffaaaaff00aa00ff00aa000000ffff0000ffff0000ffffffffffffffff0000ffff0000ffff0000ffffffffffffffffffffaaaa000000000000000000005555000055550000000000000000000000000f0f0f0f000000000f0f0f0ffff0aaa0fff0aaa0fff0aaa0fff0aaa0
  | 2, 2 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffee0000ffee0000ffee0000ffee00000f0f0f0f0f0f0f0f0000000000000000fffffafaffffaaaafffffafaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaafffffffffff0fff0000000000000000000550055005500550000000000000000fffffffffffffffff0c0f0c0f0c0f0c0
  | 2, 3 => 0xffff000fffff000fffff000fffff000fffffaaaa00000000ffffaaaa00000000ccccccccc0c0c0c0c0c0c0c0c0c0c0c0ffffaaaaffaaaaaaffffaaaaffaaaaaacccccccccfcfcfcfcccccccccfcfcfcffffaffaafffaffaafffaffaafffaffaa0000000055555555000000000000000000000000005500550000000000550055
  | 2, 4 => 0xffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcfffffaaaaffffaaaaffffaaaa00000000f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffffffaaffaaffffffff00000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaffccffccffccffccf0c0f0c0f0c0f0c0f0f0fffff0f0f0f0f0f0fffff0f0f0f0
  | 2, 5 => 0xff00ff00ff00ff00ff00ff00ffffffffffffffff00005555ffffffff00005555ffffffffffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaf0f0a0a0f0f0a0a0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff00ff00ff00ffffff00ffff00000000ffffaaaa00000000ffffaaaa
  | 2, 6 => 0xfffffffffffff0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffaaaaffffaaaacccc8888cccc8888fffff0f0fffff0f00000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0
  | 2, 7 => 0x33333333333333333333333300000000ffffffffffffaaaaaaaaaaaaaaaaaaaa00000000000000000f0f0f0f0f0f0f0f0000ffff0000ffffffffffffffffffffffffffffcccccccc000000000000000000ff00ff00ff00ff00ff000000ff0000fffffffff0f0f0f0ffffffff00000000c0c0ccccc0c0ccccc0c0ccccc0c0cccc
  | 2, 8 => 0x333333333333333333333333fffa0000fffa0000fffa0000fffa000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf000fffff000fffff000fffff000fffffffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0fffff0f0ffff
  | 2, 9 => 0xffff000000000000ffffff00ff00ff00ff00ff00ff00aa00aa0033333333303030303333333330303030fff0fff0ff00ff00fff0fff0ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf333033303330333033303330333033300000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000
  | 2, 10 => 0xffff0000ffff0000cccc0000cccc000000003333000033330000333300003333ccccffffccccccccccccffffccccccccffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 2, 11 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffeeeeeeeeffffffffeeeeeeee00000000333333330000000033333333ffffccccccccccccffffccccccccccccff00ffffff00ffffff00ffffff00ffffffffccccffffcccccccccccccccccccc000f000f000f000f000f000f000f000fccccccccccccccccffffffffffffffff
  | 2, 12 => 0xff00ff00ff00ff00ffffffffffffffffffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffffccccffffcccc000000000000000000000000ffff000000000000ffff0000fffafffafffafffafffafffafffafffa
  | 2, 13 => 0xfffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff0000000000000000003333333333333333ffff0000cccc0000ffff0000cccc0000ccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 14 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffffff00ffffff000000000000000000ffffeeeeffffeeeeffffeeeeffffeeee0f0f00000f0f00000f0f00000f0f0000fffffcfcfffffcfcfffffcfcfffffcfc000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000
  | 2, 15 => 0xfffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000fffffffff0f00000fffffffff0f00000fffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ffffeeffeeffeeffeeffeeffeeffeeffeeffffffffffffffffffffccccffffcccc
  | 3, 0 => 0xfffffffffffffffff0f0f0f0000000000f0f0f0f000000000f0f0f0f00000000ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffffffffffffffffffffffffffaaaaaaaa
  | 3, 1 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x1808101800280c1e1702801406160101800a030582822005010200e0400280c04070a801406140582800a030104c24005018200e1100280c0408080014060f0701400a0306808100050600c040800282406020582941203010200ea020301408005
  | 5, 0, 1 => 0x6080c81c00a020582808005
  | 6, 0, 0 => 0x178b81605160018040b140b4080060102c0a2c020018062b0a02c0a00601850162a0e80185202058145024601808260514001806020b82c140060109c4c250e8918122301808161a601888161a0e80180602040144200601080161a0e80183e03010200a0060107816050e871836020586808006
  | 6, 0, 1 => 0x180816051e801846030102c780060182c0a250e8ed8060205868740061c80c040b0d0018062205814500060180870300e8018060b1b89422006010801605140018060b0d0746c0060182032350280180427028d03a24601808661a0e80180632058145031605814501102001812030104c601d6
  | 6, 0, 2 => 0x180888300e80180614058143a1c61180c161a08801812030102c0a436178b8161a0e801812030102c0e3060102c84250e801806022082c340061180c280b0d0018040b1b8940800601808800b0d00180616010206a00601808660514001812030105c160560186c040b050018043f058143a3e6
  | 6, 0, 3 => 0x1938161a0e8018460205868080060180816051293585e2e05814500060102c0a120200180602260145000601850164b0e8018060205868004a6018080a49238018060205868900060480c04081a8158061b0104c600060184c601d088018120301014504760180810350011980602199143a006
  | 6, 0, 4 => 0x10fc161a0e8018060d0102c6000601808161a2a00180617058142200601808265312801812030102c0a4960104c601d02001806022902c340060480c040b0e8f1818030102c60006018082e0b16801806022882c0a00601808a00514001806020593c3a0060480c044105815806170a02c0a006
  | 6, 0, 5 => 0x196c16052d00180417058140800601808502d2380180602028b08e0060480c3602058698720901808161a60196416051400181203058683a1160182c0a43088018060b038c0220060480c280b0d0758060b2c0943a0062b82c0a250e80180456058143a2460480c040b02955806020802c60006
  | 6, 0, 6 => 0x1850161d1e0018040b0290c0800630008160514001812030102c502d60480c040b028b18040b038c0080060000c040803801406021582c340060196c161a0e8018060205868005f601808bc05140018060204014005d6018206a05088018061b2e02c600060181450470880180602040d45a006
  | 6, 0, 7 => 0x1808ce6602801804081a814080063280c040b0d0018061b0102c7800601990040b0d001806021a8142a0060182c0a490880180663058683a006010145047020018060b0e8f0220061002cc4250e8c58064105814220060198404080280181203058145011604808161a0e811806022082c5a006
  | 6, 0, 8 => 0x186c161a088018040b0e8f00800601808163d168018040b028943a6e601104160502001806023682c0a006048081605140118061b0a02c340061180c0413180018060205814d80060000c040b05001406020c02c600060180816250e9ad8066a059a43a0060196c1605140018060205814d0006
  | 6, 0, 9 => 0x1808161a0e8718060205814ea006018084e0514001806160102c2400601900280b0d001806022814c4a00601808e866028018e603010206a0060183c1605140018060b0d074e40060480c040b1b8958060f05814e20060180816700e80180610059a44a00601808166f140018040b0292408006
  | 6, 0, 10 => 0x58683a1102001806023f05c0a0060182c502d088018060b028b0220060180816300e9f58060205868f80060180816053d8018062205814f400614808161a0e89180679058144a1d62d82c4c250e89180602028488e0060a02c341d0200180678058683a00601808161a3b80180676058683a006
  | 6, 0, 11 => 0x632058683a316
  | 7, 0, 0 => 0x182c0a254304400e0301014a62523801c061b0102c0a810038240602058950a1d701a10040b0289400e030102d061d16801c0405180748e0400380c042e05814500070480c040b02a084ae23018c81605128c5c0602028d03a4700380c16050ea04220071182c0a250881000e292d82c0a250e891c06021a82d002523380c040b02894fe007
  | 7, 0, 1 => 0x180816054707400e030102c4a2d2a001c068d1102c0a2500380c161d460b422007018d416251684400e03058144a1d1b001c06020a02c341d00380c040b02895160070480c040b130943ae8a0102c0a250e801c040b448144a040038240602058684a1d701998280b0d07400e0344008160512801c0602400943a4723380c040b02a1c3a3e7
  | 7, 0, 2 => 0x186c04251691c00e030102c0a2549001c06023302d220500380c046605a403a00701a3c040b0289400e0901990040b02895c12030102cde250eb80c4a1d1691c220070183c16250e8008ce030d964160512801c065b05814601d00380c360205a305a0070002406020581450c0301198160524001c0602058945a002eb80c040b028c0005f7
  | 7, 0, 3 => 0x182c0a2508a5c00e030d82c0a8c08801c3e030102c0a8c00380c0466058152c00701808cc0b0280094e7301808161a0e801c060b0289422002eb80c040b028940095701998161a0e84400e730180816940e801c12030782c0a250eb80c040b400943a937049940602058144ae290102c4c250e891c000301104160500300c160512844a8007
  | 7, 0, 4 => 0x1808161a0e81000e090180816051a075c061b028948e1100380c3602059884a0070180816250ea6c00e030102c601d4d001c12030109c0a250eb8000602058747800601808161a0e84400e0301264160514001c040b18074080023380c040b02a30420070180816051280130e03059884a1d08801c040b02894900400380c36023302c34007
  | 7, 0, 5 => 0x1809420b0287400e230180816a012801c060205814500018b8a40427028943a2470186c045e0289400e0330808162516801c06023302c0a860039cc169f128742200701808160512874fae032719816050e801c12030102c0a5312b88c046605814080070480816051807408e031902c0a250ea79c069d058144a1d18b80c049c028943a007
  | 7, 0, 6 => 0x18081605541f000e0332008160518001c12030102c0aa70eb9cc0602180748e00701808166f1807400e0305a984a1d52801c040b028950c0400380c04a4058144a0070198416051284400e030128c16050e801c060205a880a250038a4040b028d03a2470102c0a1d4081000e73018086a0b18001ce60301020161d0039cc360205a7c4a007
  | 7, 0, 7 => 0x18081605461f000e0001850161a0e801958030102d56250eb86cc002058144a0070480c3602058945ae0301100160512801c5202058143a8c12380c1e0b028c03a0075500c040b0289400e6501808160518001c52021a82c0a2512380c04523302c0a0071c8240602058945ae030104c0a1d46001c060205895522d003824060b128745a117
  | 7, 0, 8 => 0x1ac016051287400e390480c160512845c060b1807422a500380c6402058683a0070180816050eabc00e0301104160512801c060213814601d0038a40405128748e2470186c040b02ab800e23018080a8c23801c04661f82c0a1d00388c0614058144a0070102c3a8c1681000e021a82c4a2d02001c0602058155a1d00380c046605814a8007
  | 7, 0, 9 => 0x180898621287400e031902c0a1d460c5c06321a82c0a2518b80c04b4330143a007058143a8c0881000e030102d001a0e801c6a0b0289422040038240602058144a2170182c0ab30e84400e02128745a4702001c06025902c341d003824061b058144a1170487c0602058144ae03010144a473e001c0602058943ab100380c0466059883a007
  | 7, 0, 10 => 0xc36020586800cb901808160512801ce6023302d3e1d00380c6405128748e317028943a470881000e02059884a1d02001c0003058683a1100300d7002058683a007018096e330289400e7301808160514001c360205815180400380c16055b074220070102c0a2502000bae023302c341d02001c0602058143ab500380c36020581566007
  | 7, 0, 11 => 0x108016050ea3000e02100d4160512801c06025d82c0a2500380c040b0d0740024701858360b3489400e093980c040b18075c060205a403a8100380c16300e8b4220070180816051401000e032d82c4a1d16801c12033305016050eb80d74020594c4a00701808161a0e8007ce030102c4a2d0017dc3602028948e0400380c040b028a022007
  | 7, 0, 12 => 0x1850161a1287400e091180c040b02a31c060202b003a4700380c365b058144a0070480c0413028943ae031102c0a1d46001c0420028943a4700380c4435058144a00701afc040b0289400e03010144a1d5f001c0602058144abd00380c36020b82c0a0070480c0466058745ae030d808163016801c060b0289422002fb80c040b02af03a007
  | 7, 0, 13 => 0x1808160512b1c00e030102c0a3010801c060b028758c1100380d8a02058dc4a0070480816250e8b408e390480c046605815c0602058943ac4003b0c0602058144a007018880a250e91c00ec201808160512801c12030102c0a253e38240666058143a1173080816051281000e030d82c0a3008801c3e030102c0a3000380816051287582007
  | 7, 0, 14 => 0x6682c0a250eb3000e0319008160514001c060205a404a1d0038e41202058144a0470182c4a850e84400e09058144a1d08811c06cb058144a1d00380c04ca058143a0070180816056487400e230180816050d001cca030102c0a2c00380c3602058158c0070180816056407400e090186c046605815c06610102c6e250038244603010144a477
  | 7, 0, 15 => 0x1180c2c02058c000e030102d000514001c06d2058144a1d003b440602058144a00701990040b128b400e030d808161a12801c0602028943ad0003b3c12030102c0a2570182c4c250e84400e0205815661d02001c00030102c502d00300c161a12874220070182c0a250eb3800e030d808162542801c121b0102c0a2502388c060205acc5a007
  | 7, 1, 0 => 0x18084a861691c00e0301015aa1d23801c000305814501100300c047e05814500070180866050ea3000e03010d4660512801c0002058683a040033500602058144a0071180c044c0289400e030782c4a1d16801cca030102c4a2d00380816055b074080076980c280b0287400e030b19816690e801c061b0102c4c2500380c040b0d21c3a007
  | 7, 1, 1 => 0x1808160512b5c00e030d808166f12801c12030102c0ac00eb8a4040b028c03a2470193816051287400e0301198560b02801c0602058144a006b380cb666058143a007018084e250e8b400e0301198162a0e801c12021002c0a250eb80cc80b02894220071180c04080581400e030104c0a300e801c060b378943a1100380c046605814005f7
  | 7, 1, 2 => 0x102c0a2502000bee03138144a1d08801c12036e808160512b80c040b028a0002470180816dc0e8b400e23018080a3023801c061b0782c0a250038240622058144a1d70102c601d1681000e030102c0a256d801c06da058144a1d00380c040b028c0f8007018086a0b02b6400e030102c4ad816801c2c0b348943a04003994060b0289422007
  | 7, 1, 3 => 0xd80816051801000e030115816050e801c060b400943a1123380c160529894220070186c04051411c00e0370008160512801c063205814601d18b82c0a300e844080070180816056f89400e030104c0ac00e801c060b028d03a1100380c3602138144a0070182c0a2508b7800e5b058144a1d02001c060202b643a4700380c1019058143a007
  | 7, 1, 4 => 0x1908016051287462e030102c4ae616801c06023302c4c1d00380c040b02895ca0071780c040b028b000e030102c0a3a46001c72030102c0a8c00380c046605875c80070182c0a250eb8c00ee201808161a0e801c0602058144ae100380c360205a004a4670102c0a1d6301000e030119816850e801c12023302c0a1d02380c36020581550007
  | 7, 1, 5 => 0x1808cc0b3787400e2301808163000119c06e90102c0a28003808161a12874080070198ccc0b0287400e0362808160514001c06e80102c341d003808400b028c03a007560240602058c03ae09018081625430b5c12030102c0ad50eb80dce14058143a007018080a251d11c00e030782c0a940e801c040b12a143a040038e40602028948e007
  | 7, 1, 6 => 0x488c06020581460e030b008161a0e801cca0301198160500380c040b128b4420070102c0a250ebb048e030b00816940e801c062205814601d00382406021a82c0a8c701bac16051287400e02058984a1d02001c066401198160500380c360b128b4220070f80c040b128b400e2301ba8160512801c1203010cc0a250eb80cc2020581450007
  | 7, 1, 7 => 0x3280816051281000ef001808160512801c060b348943a9a00380c1605128842200701b1404080287400e03013bc160512801c12030102c0a0712b87c060b0289422007018c8040b02894bee09018080a1d4611dc12030102c0ad90eb9cc060205ad83a0070480c280b028943ae000102c0a2802001806027702c0a1d1f380c040b02895da007
  | 7, 1, 8 => 0x185804080587400ee20107816050e801c060b028943af400380c36022082c0a0070109c0a250e81000e0301015e61d23801c06023302d001d23380c043505acc5a0070180816050ebc800e0301198160529801de2030102c0a2800388c0602058150200701998280b0e8b400e65178b8160512801c1e0b028943a04003824061b0102c0a287
  | 7, 1, 9 => 0x3980c16300e84400ef10180810050e801c040b0294c4a0400380c0413128745a0070180898050ea3000e030d998280b02801cb60b028943a001238240602058144a3a701bdc040b0289400e03013d8160512801c00030102c6e2500300c040b02895520070102c601d023d400e03012cc3a2d23801c040b028d03a0400380c2c021a82c60007
  | 7, 1, 10 => 0x1bf0040b0289400e2f1702c0a1d46001c0602058945a7c00380df602058144a007178b86a0b0289400e730186c040b18001c0666058745a1100380d1a02058144a0070180866051807400efa01808161a0e801c06024c8144a1d7cb80c2c02180748e0071480816250e8b448e2301808168c16801df0030102c0a2500380816801287408467
  | 7, 1, 11 => 0x58943a2d0881000e290d808160512891c460301198161a00380c3602098144a007178b80a250e91c00e29058144a1d08891c460305815181100380e0002058144a00701808160514000bee03013fc160512801c0613028943a1100380c0435058dc4a0070186c0466058b400e23018084a2d23801c400b028943a0018bbf806fd058144a1d7
  | 7, 1, 12 => 0x180912051291c00e0901808160579875c040b028940904003824060205815281d701858040b028a000e030102c341d40801c0666058143a7200380c0503058144a00701808ce0b0289400e1b0102c4a2d02001c060205c084a1d00380c3666058142200701808160512c0400e23018144a4708801c46030102cc42500380c640b128745a317
  | 7, 1, 13 => 0x180816051280216e030102c0a2500429c06e90102c0a252fb808169f12876120070480c040b598745ae0301420160512801c061b1902c0a2518b86c160512844080070f80816051281000eaa0480c040b02895c0640330501605003824060205c1c0a25701c180a250e84400e032d82c0a250e801c130501808160512b824060205814341d7
  | 7, 1, 14 => 0x1808cc0b029dc00e730183c16250e801c12030b00816300eb80c050f058143a00701998ec0b0287400e030102e1c0512801c06025b82c0a2500380cc60b02875020070182c0a250ec3400e030119816050e871c0420058943a2d00380c046a058143a007018081605180e800e038602c0a250e801c72030102c0a3000380816051288408007
  | 7, 1, 15 => 0x48bc5c0b028943ae03010144a4823801c12030102016050eb80c040b028943b1270182c0ac00e84400e660a02c0a1d02001c0602058144a0088b880160512874220070488c0602058945ae033c19816050e801c06021a82c600023380c040b880683a0070480c044c028943ae031102c4a1d16801c060205814908c00380c04080587400467
  | 7, 2, 0 => 0x102c0a258981000e6501808160514001c12230182c0a2508b80c046605814f80070180922051291c00e030102c4a1d72001c06160104c601d0039cc040b180740800714808cc0b0287448e0301078161a0e801c5e030102c341d00380c040b02a30004a701ae0280b0287400e03010c03a4700119c1203010d4160518386c0420058144a007
  | 7, 2, 1 => 0x480c040b448144ae030102c4a1d8b801c0413028943a0400388c0602058156600701c586a0b0289400e03010152c2523801c063205815e61d18b80c04051291c004a70600c040b0289400e030a02c0a1d000f9c0602058c03a008ab8240602028c03a47701198161d1681000e038a008160512801c061b1102c0a250039cc06020594c4a007
  | 7, 2, 2 => 0x1bdcb60b0289400e030102c601d0024dc36023302c0a0400388c04051291c0800701c70040b0289400e001180c040b0d0018060205816361d00380c051a058144a00701834040b0289400e030102c0a2500465c06323302c0a1d18b8081605129f0080073302c0a1d0881000e033182c0a250e801c0602058144b1800388c040b02a3008007
  | 7, 2, 3 => 0x180898051807400e2301858166912801c06021a82d182d003b0812030102c0a2570182c0a259104400e030102c0b210e801c042005815e61d00380c172012874220070180866250e8b400e03010144a8623801c071f058144a1d00380c644c028943a31701808cc0b2587400e038f008160514001c06023a02c0a2500380c040b37c743a007
  | 7, 2, 4 => 0x180816056e07400e021019816050e801c06c50102c0a430038240602058683a0070480c040b0289490e0301075182d23801c0633028943a1100380c040b6c8745a007178b816051807400e030a02c4a1d16801c0602058144ad800388c0602058c05a0079180c040b0289400e03058950c2d08801c640b028943a0418b80c16056a87422007
  | 7, 2, 5 => 0x18086a0b3109400e0392808160512801c06223302c0a1d003808404c028943a007018086a0b9209400e030d808162816801c12030102d220512b8000602098c03a0061180c16051804400e030102c0a8c00175c060205815185400380c3602198144a007018d416054604400e0330808160521801c12030102c601d23388c065b058144a007
  | 7, 2, 6 => 0x1808c4250e91c00e0205815801d02001c040b02894092800380c360202a308e0070186c040b02b6400e030102c0b270e801c061b0a02c0a2500388c0602058158c0070180816059307400e03010144a472a001c060b0281c4a110038240602058152c2570488c06023302c0ae0302875184708801c12030102c0a2525380c16056c87422007
  | 7, 2, 7 => 0x480c040b028950ce03014b4160512801ce6021a82d3e2500388c0602058950a0070480c040b0287502e030102c0b2c12801c12230102c0a2502380c162595874220070180816251680130e0301198172a0e801c060205894742d0038e40602058945a0071780c040b028a000e03013b8161a0e801c0602948144a1d00380c360b028a022007
  | 7, 2, 8 => 0x1cd0040b1807400e030102c0a2599801c06610102c0a8c00380c040b180740132701808160512cc400e030d808173012801c0632058144a4818b80c1605128e8220071c80c16051284400e730127c4a1d23801c46030102c4c2500380c052f028943a0079700c040b0289400e030102c0a7740801c0602518cc0a1d00388c0602058684a007
  | 7, 2, 9 => 0x1480c040b0d07400e230183c160512801c060205814600025380c365c058144a0070480c04250e8b48ee0320050160512801c065b058984a1d00380d7402058145000701808cc330287400e030a02c0a1a0e801c060b028943a7200380c040b9a8c03a0070480c040b0ea305ae09018086a0b128b5c060205814604800380c046605a185a007
  | 7, 2, 10 => 0x18086a0b02acc00e23018084e0512801c07030782c0a2500380c040b028943a1c70480c36020581518e030102e6c250e801c5c0b028943a004f38240602058144a5d71c82406020581518e0901808cc0b0d075c12030102c0a252a3b880614058143a0070102c4a861681000e090182c0a1d46045c040b02b543a040038240635058144a117
  | 7, 2, 11 => 0x1180816051801000e0305815281d08801c12030d8080a2523b80c040b02896260070182c0b380e84400f370180816300e801c060205ab43a2d00380c040b02894ee0071c8240602028948ee021a82c0a8c02001c12030102c0a2800380ccc0b028746c0070480c0a250e91c22e0901808166212875c060205814507c00380cec0b028943a007
  | 7, 2, 12 => 0x196c4e051287400e0305acc3a2d08801c040b0281c4a0400380c36020581434007010143a8c2381000e2301808168012919c280b028943a0400380006020b82c0a0069e00c640b028943ae0301015661d23801c0602058150e1d9db80c040512876740079c80c040b1807400e0305814341d08801c060b02bcc3a1100380cf00b028943a007
  | 7, 2, 13 => 0x1808160512cf800e03010d4163016801c0616058c03a1100380cb802058c03a0070180816250ecf48ce030119816051d001c5e2e058943a2d00380c0408058745a0071c80c04660581400e032d82c0a340e801c06161a82cd22500380c360205acc5a0070d80816051401000e0939808169f12875c060202ad83a4700380c044c128745a007
  | 7, 2, 14 => 0x18d416051804400f421702c0a250e801c0608058143a1100380c040b028968200701808601d1691c00e030d808980512801c065b058143a8c00380cb635058144a0070480cc202058144ae030102e80250e801c4603058945a1100380c040b02a30005f701858d2250e91c00e030b06c040b18001c0602058143b3f00380c98051287422007
  | 7, 2, 15 => 0x32c78040b0289400ed301808161a0e801d9e030102c0a2500380c0435058158c00701814601d2384400e030d808163712801c06021702c341d003b4c060205a143a0070196c0a250e91c00e030102c0a3000175c5e1b1702c0a2500380c36020402c0a007018c816621287462e030102c0a302a001c0602028948e002fb8e4040b0289408007
  | 7, 3, 0 => 0x18080a250ed2000e090102c0a1d46011c52030102c0a2800380c0435058950a007048086a0b0289408e0901808160559875c0602028758c4700380c040b028768e0070182d12051284400e03a30d4160512801c061b01014604700380c0427130943a0070182c0a250ed1462e000180816071800180602058144b4400380c16051287686007
  | 7, 3, 1 => 0x1808cc410581400e036e808160512801c460333050160500380c040b129205a007018086a0b1309400e03010950a1d23801c1202028943a4702380c040b02876940070180898057987400e000480c040b0d0758061b011400a25003808400b310943a0070480c040b02ad83ae0301100cc0b02801c060b028943b4900380c040b0289650007
  | 7, 3, 2 => 0x1808166f0ea3000e0205acc3a2d02001c0602058945a0025380c0435059bc4a0070480c040b180745ae0301198161d1e001c0602058c03b0900380cc20205814600073988c0602058c000e0901858166912875c0602130943a4700380c040b02d2c3a007018581e0b1287400e0205814341d02001c040b02bcc3a0400380816054a07408007
  | 7, 3, 3 => 0x186c040b180008ce0305a440a2508801c12032d82c0a250eb88c0602098144a0070183c16050ea3000e6501808160546001c5e2e3302c0a1d0038000602028a08e0060180a98660287400e090180816051297dc0614058143a8100380c0427028d03a0070182c601d088008ce0332008160546001c060b02894901100388c06023302c5a007
  | 7, 3, 4 => 0x18084e050ea3000e030102c0a1d0a801c72090180816051839940602028948e0070182c0a961284400e2301998160508801c0003010206a05003008980512874080070185826691287400e030b008165312801c060b028942200253824060b028c03a1170199004051291c00e030102c0a1da6801c2c02058c03a0400380c046f128748e007
  | 7, 3, 5 => 0x1808cc0b4481400e0305816aa1d08801d58030102c601d00380c040b0d07400317010d416051801000e090180816050eb19c0408058143a0400380c160512876a953701b9c040b0d07400f52a8808160512875c0602058144b500038b81605128769e0070480c36020581460e030102c3a2d40801c4602058945a0400388c0602a70144a007
  | 8, 0, 0 => 0x182c0a250e8459800801808160512d5c3a0087100c0466058143a0080000c040b0281c4a0070000c04050ea308e0070000c040b02b643a0070000c280b028943a0070008c06020581460007788081605128740800801808cc0b028683a0080000c0435058151800701808160512876ac0080000c0433028943a0071180c040b02894003181180dce02058144a008018080a250e8b48e008
  | 8, 0, 1 => 0xc040b0289474007018580466058143a008000e40602058144a007018085c0b0287518008018085c35058144a00801ae0040b028943a008ac00c040b028943a008018081605128768a0083980c040b348943a00801198160512874080083280c3602058144a0080480c040b028c03a00801808cc0b02a7c3a00801809640b028943a008018c8040b310943a0080000c36020581450007
  | 8, 0, 2 => 0x182d4c0512874220080186e3c02058144a00801808160512876a80086980c0405128748e0080186c040b0294c4a0080182c0a250e8440046801808160512874009e81180c040b0289422008018085c05128748e0080480c040b028943a2d801808160512874003e801808160512876120086980c0435058144a0083988c0602058144a008048a40602058144a1d8178085c0b028943a008
  | 8, 0, 3 => 0x1480c040b028c03a008018081605ad0943a0080000c040b598745a0070480ea202058144a1d801809320b02875180081780c040b128745a0080000c040b028683a0077880c0499028943a0085600c040b028943a008000240602028943a4770180816056c8943a00801808160512876b2008000240602058143a8c70002406021a82c0a2570b008160512874080080186c040b0289400468
  | 8, 0, 4 => 0x4b4c0602058144a1d80180816050ea3000318018086a0b0289400318a900c040b028943a00801808168002ad83a00801b9c0435058144a0081180c6402058144a0081780c3602058144a0080480c042e058144a1d80000c2c02058c03a0077f0240602058144a1d801808160512876ba008a100c040b028943a0081780c1605128742200801d70040b028943a00801d6c16051287422008
  | 8, 0, 5 => 0x480c040b02aac4a1d80000c0405180748e0070008c060b02894220071180c047e058144a0080182ebe0512874220080480c04fd058144a1d801808cc0b0287502008af08c0602058144a008018080a250e91c003180000c0435058146000701b9c0405128748e0081180c040b400144a008000bc5c0b028943a0070000c0408058143a00701808cc0b02874004680008c0602058945a007
  | 8, 0, 6 => 0x1780c640b028943a0080180ac60b028943a00801808b20b028943a0080480c0499058144a1d80480c16051287422008019858a02058144a008018081605128740162801ae83602058144a0080000c040b448144a0070102c0a250e812c20080180ac035058144a0080480c040b128745a0080180816051287534008018081605128767a0080102c0a250e810004680186c040baf8144a008
  | 8, 0, 7 => 0x180816050ea3022008018086a0b0289422008018093a0b028943a0087100c040b028943a00801808cc1e058143a0081780c0466058143a008018081605b30943a0083980c040b0287518008018085c0b028c03a008018081765028943a00801808160512875d80083980c0435058144a0080480c3602058144a008b200c040b028943a0080186c040b02894f80081c8240602058144a008
  | 8, 0, 8 => 0x24060205814601d7018080a250e91c080080000c040b488144a0071780816051287408008018080a250e91c22008b380c040b028943a0080480c040b028943a3180000c040b18074004670180816050ea3008008018086a0b0289408008018081605128769e0080480dce02058144a1d80000c040b02894900073980c0405128748e00801808166f028943a0081180c040b029a44a008
  | 8, 0, 9 => 0x19f81e0b028943a00801809320b028c03a0080000c040b02875020070008c040b02894080071480c040b128745a0080102ebe0512874080080182c0b6a12874220081180c040b02a1c4a008b480c040b028943a008b400c040b028943a0081180d8a02058144a0080182c0a250e8454a0080000c040b02a584a0070008c06023302c0a0070000c040b02894004a701808cc0baf8143a008
  | 8, 0, 10 => 0x1808160512876d80080000c040b0ea305a0070000c0435058945a00701858047e058943a008049cc0602058144a1d81480c3602058144a008018b8160512874003180182c0a250e8b422008018c8040b0287518008018c80435058144a0087888c0602058144a0081480c160512874220080180ad60b028943a0080180816051287400f980000c040b028950c0070480c0466058143a008
  | 8, 0, 11 => 0xc040b02894a80070000c16050ea302200701808fc0b02875180080000c6a0b02894220070480c040b028943a048b700c040b028943a0080000c04250e8b48e00701809dc66058143a0080180ada0b028943a00801808168002875180080480c040b028943a118018086a0b400144a008018c80405128748e008018081605180740031804808160512874080080186c040b028945a008
  | 8, 0, 12 => 0x1dc8040b028943a0080180816050ea30002480180816250e8b401158018086a0b02894002480000c3602028948e00701808160512876e20080102c0a250e810017081180c0466058144a0080000c0a250e91c220070000c040b310943a00701808168712a143a00801dbc040b028943a0080000c360205815180070000c040b02894005d70000c0466058683a007018090005128748e008
  | 8, 0, 13 => 0x18081605180742200801808cc0b028745a008018086a0b029a44a00801808b60b028943a008018b8160512874220081480c0466058143a0081180c2c02058144a0083980c040b028c03a0086980c040b128745a008001cc040b4f8943a007018080a250e91c00248018081605128750200801808160512876c200801858040b348943a0080180816a6028943a008018085c0b128745a008
  | 8, 0, 14 => 0x480c040b400144a1d801808fc0b128740046814808160512874080086980c040b02a1c3a00801808160512874017580180816051807408008018080a69128748e0086980c3602058144a008000240602058943a2d701808168012874004680000cc202058144a00701dd03602058144a0080480c6402058144a1d80180816250e8b6e60086980c160512874220080186c042e058144a008
  | 8, 0, 15 => 0x86a0b02894080070000c040b02acc3a007018086a0b02a1c4a008018081777028943a008018081605bb0943a00800024061b0102c0a25701809320b128745a008000e412030102c0a25701808cc0b0d0943a0080180ab60b028943a00800024060b028943a1170480c047e058144a1d8019840435058144a008ac0240602058144a1d801b14040b02875180080102c0a250e8b408008
  | 8, 1, 0 => 0xc2c0b348943a007018c8040b028c03a008018085c66058143a0080180816250e8b40031801808660b028943a00801de0040b028943a0087880c040b028751800801b9c040b128745a0080186c0499058144a008000080a250e91c08007000000602058683a00601a64160512874220080480c040b028943a248018080a87128748e0083288c0602058144a0080000816050ea3008007
  | 8, 1, 1 => 0x1808160512876f40080186c040b028940031801b9c3602058144a0080000cb60b028943a007018081680028c03a0080000c040b02894005f70182c0a250e844003181180c040b028940046801b9c160512874220083980c040b02b543a0080480c040b029a44a1d86980c0466058143a0080000c040b180745a007018081e0b028943a008560240602058144a1d80180af235058144a008
  | 8, 1, 2 => 0x18081605128740170814808160512874002480480c040b02a1c4a1d80180816051807400248a90240602058144a1d8bd80c040b028943a008018086a0b02a7c4a0080fbc40602058144a0080000c040b028758c0070480d8a02058144a1d80002406023302c0a1d70000c36020581460007698081605128740800819008400b028943a0080000c1605180742200701808fc0b028c03a008
  | 8, 1, 3 => 0x1808160512874017e80000c040b130943a0070102c0a250e811ea0080180816250e8b42200801858040b02875180080000c040b0d0943a007018580435058144a0080f88c0602058144a0080182c0a250e84401538018080a9f128748e008be80c040b028943a0083980c040b128745a0080000c040b12a143a00700024040b028943a04701809dc0b028943a008be08c0602058144a008
  | 8, 1, 4 => 0x186c040b02894220080000cc802058144a0070000c040b378943a00701808cc0b0287400318018081605b50943a00801b9c0466058143a008000000602058145000601dfc040b028943a008018c8160512874003183980c3602058144a0080126416051287408008018580405128748e0080180816250e8b40800804bc40602058144a1d83980c160512874220081788c0602058144a008
  | 8, 1, 5 => 0x480c040b02a7c4a1d80000c040b0294c4a00701808cc14058143a00800008160518074080070480c0466058144a1d801808160512877020080102c0a250e810003187380816051287408008c008c0602058144a0086680c1605128742200801b14040b028c03a0081180c040baf8144a0080186c040b02894080080000c1e0b028943a007001940602058144a0070182c0a250e84408008
  | 8, 1, 6 => 0x1808cc0b02874220080000c16250e8b42200701808fc0b128745a008018086a0b0289400468018c81605128742200801e0c040b028943a0083980c0466058143a008018081680128745a0080480c2c02058144a1d80180a980b028943a0087880c040b028c03a00801e08040b028943a008018c8040b128745a0080488c0602058144a008b38240602058144a1d80000c040b400943a467
  | 8, 1, 7 => 0x18c8040b028943a3180180816250e8b4002487f00c040b028943a0080102c0a250e8440800801808160512920003180180816051287401158019f816051287422008328bc0602058144a0080186c040b400144a008018580413028943a008398081605128740800801808cc0b0287408008018080a250e91c004680182d000512874220080000c3602058945a0070186c6402058144a008
  | 8, 1, 8 => 0x180b100b028943a008018c8040b02bcc3a0080186c040b028940024801809fa0b028943a008018081605c38943a0080f80c0435058144a00801808160512874009380182c0a250e844002480180816250e8b70c0080182c0a250ed50220080180b0a35058144a008c200c040b028943a0080000c040b02894420070000c360b02894220070007c0602058144a0070186c047e058144a008
  | 8, 1, 9 => 0x18096466058143a0080000c0466058745a00701808fc0b02a503a0080180b120b028943a00801888040b028943a0080182c0a691287422008018c80466058143a008001cc0602058c03a0071780c0405128748e0081180c040b028945a008118a40602058144a0080000ccc14058143a00701858040b028c03a0081780c040b028751800801808160512876e60081780c0435058144a008
  | 8, 1, 10 => 0xccc0b028742200701ae00466058143a008018081687128745a0081900816051287408008c500c040b028943a008000a4040b028943a2470008c06020581518007018086a0baf8144a00801858040b02b003a0081480cb60b028943a00801808cc0b400143a008018c8044c028943a00801b14040b128745a0080186c040b029a44a0080480c040b028943a4689e00c040b028943a008
  | 8, 1, 11 => 0xc640b028943a3177880c040b128745a0080002c0a250e84408007011f8160512874080080182c0a871287422008019843602058144a00801808cc0b02874003e80102d0005128740800801ba43602058144a00801b143602058144a0080000c36023302c0a0070008c0602028948e0070180abe05128748e0080000816250e8b40800701b14160512874220080000c040b02894f8007
  | 8, 1, 12 => 0x6988c0602058144a008018081735028943a0087880c3602058144a00801998280b028943a00801cd0040b028943a0080180816051287401328048bc0602058144a1d81480c040b130943a0087880c1605128742200801808160512874013b80480c0405128748e0080006c040b02894080070480c040b028751800801808cc0b02874002480480c0435058144a0080186c040b02a1c4a008
  | 8, 1, 13 => 0x1808cc0b02a1c3a0089c80c040b028943a0080186c0466058144a0089b80c040b028943a0081480c0427028943a00801998160512874220080002446030102c0a2570102c0a6912874080080480c040baf8144a1d801809680b028943a0080000c440b028943a007018081605128740153801808cc0b128745a00800008400b028943a00701808280b028943a00801808cc0b029a43a008
  | 8, 1, 14 => 0x102c0a871287408008018581605128742200801970040b028943a0086680c040b028943a0081780c040b028c03a0081480c040b02875180081480c0435058144a0081180c0499058144a0080186c040b02a7c4a008628081605128740800800008cc0b028740800701858040b128745a00801e2c040b028943a0080182c0a9f12874220080186c040b02894005f81480c040b028d03a008
  | 8, 1, 15 => 0x3980c047e058943a0080000c040b12a185a0071480c0405128748e008018583602058144a008c600c040b028943a0083980c040b400943a008018086a0b028945a008
  | 9, 0, 0 => 0x1858040b028943a0080180816054f8943a00801808cc0b028943a0087880c040b028943a0080000816051287408007018081605438943a00801b14040b028943a0080000c0466058143a007018081605348943a00801808160512874002480000c3602058144a0070000c1605128742200701808fc0b028943a008018081680028943a0080000c040b128745a007018c8040b028943a008
  | 9, 0, 1 => 0x18081605128740031801b9c040b028943a00801809320b028943a008000240602058144a1d76980c040b028943a008018085c0b028943a0080000c0405128748e0070000c040b02875180070000c0435058144a007018081605128745a0081480c040b028943a0080480c040b028943a0080008c0602058144a00701808175f028943a0081780c040b028943a0080180816051287400468
  | 9, 0, 2 => 0x18081605128740800801808160512874220083980c040b028943a0080000c040b028c03a007
  | 10, 0, 0 => 0xc040b028943a007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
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
  | 0, 0 => 0xe0000000e038003fc0320ff00cf80007ff80000001ffff807fffffff000003fe0fc00ff00fc3fc03ffffffffffff80000000001ffffff00000000003ffffffffff0000007fff8000001fffe0000007ffff8000000000000000ff00c03ffffffffffffffff80000000000000000
  | 0, 1 => 0xfc000000003f000000000fffff001c07ff80300701ffff847fffffffffc000380ffffff00c83ffffffc0000001c07fffffffffffe019f0000fff00000003fffc00ffff0f000000000000001fe01807f807fc0000000000ffffffffffffffffe0001fffe0000007ffff81ffffff
  | 0, 2 => 0x3f0fff00600fc3ffff08ffffffffff8007fc1fffffe01f87fffffffffc0003ffffff00000fc00000007e000000001f80000001ffffe0000000000000003fc0000ffff0f00000000000000180018078007c40003ffffff0000ffffffc00003fc7180001c071c67f80641ffff9f
  | 0, 3 => 0xe38cfff0e6bffffffffffffffcf8000000000007e1ffffe600000038e338e039ae38ccccccab33332a07e1fffe0e00000000000000000ffffe380e6bffff33332afffffa800000078000001fe01e07f807fc000000000000000000003ffffc1c0000001c071c67fffe55fe019f
  | 0, 4 => 0xfff00000003fffc000000007e000007fc1f801fe01f800000000fc3f03c1c03f0f0f0f33c3c3f2000000000000000000000000000e38ce380e6bffffffffffcccccaffff8000001fffe0000007ffff8071cc003c651c7300003540000c000000000007fff8000000000000
  | 0, 5 => 0xffff0000003fffffffffffffff000000000001fffe00000000000000fffffc01f03ff00ff03c03fc0007e1c0000c01f87878799e1e1f10380e3800600fc3ffffcccccccafe000007801f801fe01e07f807ffffffffffffffffffffffc00000007e1c0000c01f86060611e1e1f1
  | 0, 6 => 0xfc000000e03f003fc0320ff00fffe07ffffffff81fffffff800007f8e33ffc39ae38cffffcabffff3e07e1f81e0e01f878787980000000000fff00000003fffc00ffff0f7fffffffffffffe0000007ffff83fffc000000000000000000000000000001e0000007800781e001f9
  | 0, 7 => 0xfc3ffffcc00000001f87fff838000000000000000000fff8e001a03ffc0ccc2bc3ffe3ffffffe1ffffff807f87e01fe00ffff00000000003ffffff00000ff1c671c0735c71999999566666578e338e039affffffffffffffffe000000000000007fff801fffe1e
  | 0, 8 => 0xffff000fffffffc0003ff0000f0fe000007fc0000000000000000000000003c000000ff00f03fc03fe000000000000000000001fffe0003f0fc000600fc3c3c308f0f0fc81fffff803ff801fe01f8007f8000fc38e001803f0ccccc23ffffebc7f9c701cd71fe6666655fffff5
  | 0, 9 => 0xf0000003fc03c0ff00fffff80000001ffe00000007ffff83ffffffc39a000000000000000000001ffe00000000000001fffe000000000f003f003fc03f0ff00fff1c671c0734000000000000000000e038000180380c0c0c23c303e3ffffc701cd71c66666655999995
  | 0, 10 => 0xffffffffffc00000000000f81f87fff83807e1ffffe600000000fc380001803f0f0f0f33c3c3f238e638fe328000000000066666afc000000e03f003300320ff00faf1c671c0735c7f9fffff766666540fc38e001803f0fffff33ffffea0001c7000000007fe6001fffe1e
  | 0, 11 => 0xffffe380e68000000000000000000007ff800000019998007fff8538e33ffc39a00000000000000001fffe001ff07fff8000001ffffe0ffff0000003fffc00000000000001f8700003007e181818460606440000000000ffff0000003fffc01f801ffe00ffe00007f81ffe01e0
  | 0, 12 => 0xe000fff0e03f003fffff0ffffcf81f87fff83807e1ffffe67ffffffffff8e039afffffffffffffffebc719c701cd7fffe666655999995ffff0000f8ffffc000033fffff07e000007fc1f8000000007f80783ffffffc39affffffffcabfffffe00000000007fffe666654000000
  | 0, 13 => 0xfc00000ff83f003fc03f0ff00ff8000000000000000000007fffffc00038e00000000ccccc03ffffea07e1c0000c01f86060611e1e1f1fc00000ff800ffc03fc0f00ff0001f8000780007e1fe01e07fffffff000000000fc000000003fc03c007e1c0000c01f86060611e1e1f1
  | 0, 14 => 0xff8fe380feffe3f33333bcccccaffff800000007e00000007ffff83f03c71ffe7fc0f33333dc000015f801ffe1c07e007fffe41fffffffc00000ff83ffffffffffff00ff80007fff8380001ffffe6000007c0e038000180380c0c0c23c3c3e20000001e0000007f80781fe01ff
  | 0, 15 => 0xf19400000000d50000007e007ffffc1f801fffff87fffffffffc003fe000000000000000000000038fe32800019999aa00000afc0f000ff9ff03c0000f700000001f8700003007e181818478787c40003ffffffffff0000003ffffc007e00000007fff8000001ffffe0
  | 1, 0 => 0xffffffffffc0fc3c3c3ccf0f0fcf1fffff873fc7ff99ff97e67fe57f000003fe00000f000f03c003f207e1c0000c7fffe666655e1e1f103f0fc0f0700fffc3ffcff0f0fcf0000000701f801fe01f87f807fff03c0003e3fc0f00000cc000001fffffffffffe007f807e1fe01ff
  | 1, 1 => 0xfffffff0e6bfffc000000fffff001f87e0783807e1e1e1e67ffffffffff8e039affffcccccabffffebf81e07e1f1fe0787878661e1e06e3fffff0e7f8e3333332accffca80000000001ffffffffff800007ffe338e039aff8ccccccabff33ebfffe0001c07fffff807e1fffff5
  | 1, 2 => 0xfff0e680003ffff2a00000ff0000000701f801fe01f86600657ffffffc39a000000000000000000001f81e0000007878781e1e1f9fc00000ff8000000000000000007ffffff8735c71999999566666578e338e039aff8cffccfeb33332bf81e001ff1fe07ff807e7fe01ff
  | 1, 3 => 0x3f003fc03f00000007fff800000000000000000000003ffffffffffffff00000000000000001ffe00f80007fff81ffffe1e03fffff007c0ffc03fc0f00000000007ff803e000001fe078000003ffffffffff0000ffff003fffc3dc7ffffe1cf80000000000000000
  | 1, 4 => 0xf0000fc3c3c3ccf0f0fcfe007fffffff801ffffffff807fc0000003fe00000ff00fc000003fffffc701cd71c66666655ffff9503f0ffff0700fc3ffffccfffffffffff1c0735ff199999957fe67d40fc3fffc1c03f00000003ffffc1f800001ff07e007f807e1980195
  | 1, 5 => 0xfc0f0000f83f03c3c00300f0f037e0781c0705f81e18181107878100ffffffc1f03f0f0f0f33c3c3f3f800001ff07ffffffffffffffff00000000003f003fc03f0ff00fff1c67ff8735fffffffffffffffff8fff8e039ae3ffcccccab33ff2a07e1f8fe3e81f879f9fbbe1e1fb
  | 1, 6 => 0xe38cfff0e6b8e33ffff2affffcf81f87e078380001e001e078007e7f03c0fc3e3fc000f000c03c000df801ffe0007e007fff801fffffe03ffffff07c0fffc3ffcff0fffcfff87fffff9ffe1fffffe7fffffc0fffffc01f03ff000000003fc01fffe0000007e000000001ffffe0
  | 1, 7 => 0xe3fce380e6bffff33332afcfcfaffff8007fc1fffe0001f80000784000071fc651c733333354ccccd407e1f81e0e01f87ffffffe1e1ff0000ffff1940003fffcd5ffff0f7ffff1c7ff5ffffff99fd7ffffffffff8e039afffffffffff33332bfffffffe0e7ffffffff99ffffff
  | 1, 8 => 0xe38ce380e6bffff3333ffccccfafe0000007c1f8001e0018078001bffffffc000ffffffff003fffffc07ffffe00f81ff807f81e01fe00fc000000e03ffffffffffff00fafffff1c0735fffffffffffffffffffffffffff00000000003ffffc007e0001e0001f87800781e1e1f9
  | 1, 9 => 0xe38ce380e6bffffffffffffffff80007fffffe0001ffffff800007c0003ffffffffffffffffc00003e000000000000007fffffe000000fc000000003fffc000000fffff07e007ff87c1f801fffe187fff8780fc3fffc1f03f0f0fff3fc3c3f20000001e0000007800781e001f9
  | 1, 10 => 0xe38cfff0e7f8e3333ff2fcccccaf1c67ff8734000000000000000000000003c0003f0f0f0f33c003f3ffffffe1cd7ffffffffffffffff03f0fc0f073fffffffffff0f0fcffff8000001fffe0000007f80783ffff8e039affffffffffc000001fffe001fffffff80007fe0001e1
  | 1, 11 => 0xffffe380e6b8ff333332afcfcfa800071c07340001ffffff80000578e338e039affffcccccabffffea07fff81e0e01fff878799e1fff9ff8fe3f0fef8e3333332acfcfcbffff8000001fffe00000078787800fc3f03c1c03f0f0f0f33c3c3f3c7ffffe1cff1c66666655999995
  | 1, 12 => 0xfffffc0f073ffffc3c3ccfffffcf1c671c0735c7ff99ff97e6666578e33ffc39ae38ccccccab33332a07e1ffe00e01f8007f81801fe000000ffffffc0003ffffff00000f81f87fff839ffffffffffffffffc000071fc6500000000000000015f8000001c07fffe666655fe01f5
  | 1, 13 => 0xe38cfff0e6bfe33fffffaffffcfffffffffffe07e1ffffe67ffffff8e338e039ae38cfffffff33333e000000000000000000001ffffffffff0000003fffc000000ffff007fff8000001fffe0000006666603ffffffffffffffcccccabffffebfffe001e007fffff80781ffffff
  | 1, 14 => 0xffffe380e6bffff33332acccccafffffff8735c719ffff957fffe7ff000003fe000000000003fc03fe0001fffff000007ffffe000001f03f0fc0f0700fc0000000f0f0f07e0781f87c7f81e00000007878000003ffc000ffffffffffffffc3dff19c701cd7ffffffffffff99f5
  | 1, 15 => 0xfffffff0e680003fffc00ffff0f7fff8000001ffffffffffffffffc0000000000ffff0000003ffffc1ff19c701cd7fffe666655ff99f5e38cfff0e6bffffffff2affffcf80000007801ffffffffffff807fc0003ffc00000000000000000000000038fe32fffffffffffffffff
  | 2, 0 => 0xe38ce380e6bfe33ff33faffccff80007ff80000001ffffffffff87b8e338e039afffffffffff33332bc719ffe1cd00000000001ffff9fff8ce380e6bfe3333332afffffafe000007fc1f81ffe1ff9ff87fff8fff8e039fe3ffcccccbf33332bffffc701cd7fff8000001ffffe0
  | 2, 1 => 0xf0000fc3ffffccff00fffffff1c073400019998007fff8500003ffffff0000ffffffffffffffffe0000007fff8000001ffffffffffe380e68000000000000000000000e3f8ca000000000000000000fffffc01f0000000000003fc01f801c701c07e006666641fffff5
  | 2, 2 => 0x3fffff007c0fc003c00c00f00071fe0000001c7f80000007ffff800fffffc01f00000000000000001ffffc701cd7fffffe67f5fffff5ffffe380e6b8e3333332afffffafe007ffffc00000000000000000071cc003c6500000000000000001ffffffffff80007f80781fe01ff
  | 2, 3 => 0xffff000007ffffc00000ffffff000000000001ffff99999500000000000003c000000f000f03c003f3c719c701cd7fffe666655ffff9503ffffff07c0fc3c3c3ccf0fffcffc67ff8735ff19ffff957fffffc71cc71fc650000000000000000038e6001e3280000000000000060
  | 2, 4 => 0x3f0ffff0700fc3c3c3ccf0f0fc81f87e0783807ffe1ffe7f87ffe7ffff8e039affffccccca8000001c000001fc070007f807c1fe01ffe38cfff0e6bffffffffff00000071c671c0735c719ffffffe6666540fc3fffc1c0000ff00f03fc03fff800001ff07e007fffffffe01ff
  | 2, 5 => 0xfff00000003fffc00ffffff80000e3f8cbffffffffff800002b8e33ffc39a0000ffff003fffc3dffffc701cd7e006600641fe01f50000000ff800003fc03f0f000fffe000007fc00001fe01e07f807fc0003ffc0000000ffffffffffc3fffffc701cd00000000001fffff5
  | 2, 6 => 0xffff000ff83fffffffffffffffffe000007fc1f801fe01f87fffffffffc003fe0fc00ff00fc3fc03fff800001ff07fffff807e1fe01ffffffe380e680fc3030308f0f0f8ffff8007fc0000000000000000038e338e039aff8fcfcfcef3f3f2ff800001ff07e006600641fe01f5
  | 2, 7 => 0xfc0f03f0f8ff03c3c3c330000007ffff1c0735c7199999956666654000000000003ff00ff03c03fc000001fffffffffffffffffffffff03f0fc0f07000000000000000007fff8007ffffffe0000000000783f000003fe0ffffffffffc0000000001f81e0e00007878799e001f9
  | 2, 8 => 0xfc0f03f0f8ff03c3c3c330f0f037fc60000001ff180000007ffff8000000000000000ffffffc00003fc719c701cd71ffe67fe5f99ff9503ffffffffc0fffffffff00000fffff8000001ffffffffff80000038e338e039ae38ccccccabfffffff800001ff07e007fffffffe01ff
  | 2, 9 => 0xffffffc000000000000000f80007ff80000001fffe006666053f0000003e0fc0f0f0f0cc3c000c0001ffe0007e007ffffe1fffe1e03fffc0f07c0fffc3c3cff0f0fcfe0001f87c1f8001e1e1807878180003ffffff0000ffffffc000001fffe001fffffff80007fe000000
  | 2, 10 => 0xffff00000000fc0000000f0f0f0000001f87c600001e1e1980000180fc3f03c1c03f0fffffffc3c3f3ffffffffff80007fffffe00001f0000ffffffc000000000000000000000000001ffffffffffffffffc0000000000ffffffffffc000001c719c7e1fdf1c667e7e77999997
  | 2, 11 => 0xfff0fc0fff3ffc3ffc3fcfff0fff1fe7fc7f3dfffffffffffe7e7f7f03c0fc3e3000000000003c3c0c07e1f81e0e7ffff878799e1e1f90000ffffffc0003ffffffffff0ffffffe0783807e1e1e1e678787e40ffc00001f03ff000003c00000007e1f81e0e7ffffffffffffffff
  | 2, 12 => 0xfff0003ffffffffffffffffffff8000001f8000000007f80783fffc00000000000000003fffc01f801fffff07fffffffffffffffffc00fffff800003fffc00ffff0f7ffffe0783800000000000000003fffc00000000000000003ffffc1ff19fffffd7fc67fffff5ffffff
  | 2, 13 => 0xffff0000003fffffc03f0fffff07ffffe07839fffffffffffffffe7ffffffc0000000ffff003fffc3c00000000007e0787878661e1e0603f00000003fffc000000f0f0f001f87fffffe07e1fffffff8787ffffffffffffffffffffffffc03ffffffffffffffffffffffffffe1e
  | 2, 14 => 0xfffffffffffffc3ffc3fcfff0ffffffffffffff8000000007f80783ffffffc00000000000000000001ffffff1fcf7ffffe7e7ddfffffd03ff00000000ffc00000000ff007ffffe07ff9ffffffe1fe7fffffc0000003fff00000000ffc000003ffffffffff80000000000000000
  | 2, 15 => 0xfffffffff83fffffffff0fffffffe007ffffc000000000000000003f000000000ffffffffffffc03c1ff19c71ffd7ffffffffffff99fffffffff0003ffffffffffffffff7fff8007ffe000000000000007878ff3ffff9ee3fcfffffbbfffffffffffffffffffff878799fffff9
  | 3, 0 => 0xffffffffffff003fc03f00000000000000000007fe01fe078000003ffffffffffe38cffffcabffff3ffffffffffffffffffffffffffe0ffffffffffffffffc03f0ffffff80007ff8001fffffffe007fff8780000000000ffff0000ffc0003c3fffffffffffffffffffff999995
  | 3, 1 => 0x1fffffffffffffffffffffe1e1f9ffffffffffffffffffc00ffffff7ff87e07ff9fffffffffffff87fff000000000ffff0000003fc03c1fffffffffffe007ffffe1ffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe8802493ea3a203fc0320ff00cfb6dafffbb50db6bffffa07fffffff240927fe8fc90ff00fc3fc03fedb6adb6ed40000000000155555f924a924895fffffffffff5555507fffa492001fffeaaaaa07ffff81b6d5b6dda86db5ff55d03ffffffffffffffffc925555557f55555f
  | 0, 1 => 0xfdb54924003f6d5555540fffff037dafffbb70df6bffffa47fffffffffdb6dfa8ffffff55d83fffffff5956db7ffffffffffffffeabbf4925fff24812497fffc00ffff0f3648124bb50d921fe01a07f807fc00000000006db55555501555540db6bfffed436dafffff81ffffff
  | 0, 2 => 0x6ff5fff76e1bfd7ffff48ffffffffffb6dffd1fffffeabf87fffffe4928000257924a00000fc000000dfea92480037faaaaaa81ffffe049256db24812497fd5400ffff0f124810029104921a001a078007c40002db6fff0000aaaaafc00003fd75adb67d475d6ffaae41ffff9f
  | 0, 3 => 0xfbeffffbfffffffffffffffffdf81204924028dfebffffe62aaaa838e338e079ae38ccccccab33332bffffffffffc925555557f55555fffffeba5e6bffff77776afffffab648124fb50d921fe01e07f807fdb6d52490006db55555503ffffc1d5116da7dd75d6ffffe55feab9f
  | 0, 4 => 0x4925fff24812497fffc00ffff0f7e48124ffd1f921fe01f87f807fc9fc3f03c9c27f0f0f0f33c3c3f3249524912bc925555557e000000f3cef3c9f7fffffffffffdddddaffffedb64affffffffffffffff805148003045145200003540000c1249524912bffffffffffeaaaaa0
  | 0, 5 => 0xffffdb6c95ffffffffffffffff049250000001fffeaaaaa02aaaa800dbf6d8017036f00ff03c03fc004fe1f01a4e13f87878799e1e1f163c4f3c9671bfd7ffffccdddddafe48124fb51f921fe01e07f807ffffffffffffffffffffffffffffe4fe1d00a4c13f86868691e1e1f1
  | 0, 6 => 0xfc902497ea3f243fc0360ff00ffc8055b6dfff201555555f800007faeb7ffcfbaebadffffcabffff3e4fe1f81e4e13f87878799e1e1f9db6ffffaddf6dbffffebfffff0f7ffffffffffffffffffffffffffffffd249000924a0000002aaaa804920481e4412487800781e001f9
  | 0, 7 => 0x924a924895fffffffffff55555037faffffb780481555546555557c9fffac949a27ffd0ddd2bc3ffe326dfb6c12bc9b7807f87e01fe00ffff49240024928000000aaaaa079e779e4fbfe79ddddddfe6666578e338e079aefbddddddab77776a924bffe4902492ffff801fffe1e
  | 0, 8 => 0xb6da000db7edb680003ff0000f0fe48124ffd12001540158550057ff240927fe8fc90ff00fc3fc03fe924adb64902492ffaa801fffe1e27f0fc072609fc3c3c348f0f0fcc892a494481f921fe01f82ad5281bfd7ae95986ff5ddddd23ffffebdffbd74bcd77feeeeeed5fffff5
  | 0, 9 => 0xfedab6dfffffb6bfeabffff00fffffaa492001ffeaaaaaa07ffff83ffffffffff924aaaaaafeaaaabe924bffe4902492ffff801fffe1efc90249ffa3f243fc03f0ff00fff9e779e4fbf249555555fc4444549e438014982790d0c0d23c303e3ffffd74bcd79e76666655ddddd5
  | 0, 10 => 0x924a24936a3fffd55554055555fb7faffffb78dfebffffe67fffffc9fc3a0149827f0d0d0d23c3c3e21862186c100000000000044444afc902085e23f243740360ff00faf1e679e4f3ddffbfffff76eeeed5bfd7efb59c6ff5fffff33ffffea924bdf64902492ffee801fffe1e
  | 0, 11 => 0xffffeba5e6a492a22222aaaaaaaa492fff9240924bfffe007fff87baeb7ffcfba8208aaaa8aaaaaa3ffffedb7ff47fffffaafe1ffffffffff4924003fffd555540fffff013f874029304fe1a1a1a478787c76dbd248000ffff5555503fffd41f92124880bfe482ad529ffe01e0
  | 0, 12 => 0xf9a5fffbfa3f6d7fffff0ffffdfb7faffffb78dfebffffe67ffffffffffefb7dffffffffffffffffebe79dc703cd7fffeeeeed5bbbbb5ffff492490ffffd555573fffff07e48124ffd1f921fe01f87f807ffffffffdfbaffffffffdabffffff249524912bffffffffffeaaaaa0
  | 0, 13 => 0xfedab6dfffffb6bfeabffff00ffc92549244af249555555f8000001b6d7ae95886db5ddddd03ffffeb6ff5f49b6fdbfd7d7d7ffe1e1f1fc90249ffa24496a956b0aa55afb7fab6dfb50dfebfeabe07fffffff240001000fc905500503fc03c16ff5d40b4d5bfd6c6c6d5e1e1f1
  | 0, 14 => 0xf38ee381f6fce3b33333bcccccaffffa492001fffeaaaaa07ffff824028516a67900a22222dc000015fb6bffefd47edaffffec1fffffffedab6dffffffffffffffff55ff80005b6db780001555546000007c9ec3a0149827b0d0d0d23c3c3e2dda16dbede37687fd5799fe01ff
  | 0, 15 => 0x811400000000950000007edafffffd1fb6bfffff87ffffffffffffffff924aaaaaafeaaaabe000028b4328000111112a00000a900a000891e40280000b700000013f87c069384fe1e1e1e678787c40002db6fff6db5ffffffd55557ffffe9248007fffaaaaa81ffffe0
  | 1, 0 => 0xffffffffffedfebebebfffafafff1f7fdf0f3fc7df99ff97e67fe57f240927fe8b490fa00fc3e803ff6ff5d40b4d7fffeeeeed5ebebf127fafe4f27c9fffc3ffcff0f5fcf0401040f11d921ba01b06e806d64028000243900a00000cc000001ffffffffffff6d7fd57ffff55ff
  | 1, 1 => 0xfffffff7eebffffffff6affffff93f87e079384fe1e1e1e678787e7ffffefb7dffffffffffffffffebb01e07e1b1ec0787878661e1e06e3adeba1e6b8e3333332acceecac92549244afffffffffffaaaaa83fe738e179aff9cddccdabff33ebfffed35be47fffffaafe1fffff5
  | 1, 2 => 0xb6d3ee80002aaaa2a00000ff8401044f91f921fe01f86e806d7ffffffdfba924aaaaa8aaaaaabe4b61f81e4412d87878781e1e1f9fedab6dfffe492aaaaabfaa00affffffffbf75e79ddddd95777777fce338e27daff9cffccfeb77336bf934493ff5fe4d7f807e7fe01ff
  | 1, 3 => 0x90000008903f243fc03f05500507fffedb64af249555555fd555503ffffffffffffffffffffffffffe924bffe49ba492ffff81ffffe1e036fdb6005c0dbc03fc0f00ff000000492002e00000154078000003ffffffffffdb6fffffafffffebfc7dff7c3cfc125445545f115515
  | 1, 4 => 0x2490240f22096c3c143c0f050fcfe485b6fffff921ff55ffff807fc0000926fe80000aa00ac000003fffffd74bcd7df7eeeee55ffffd5ffffffffffffffffffffffffffffffff5d2f35ffbdbb99b57ff77d5bfd7fffdbc6ff5fffff33fffffff920493ff47e487f807e1fe01ff
  | 1, 5 => 0xd80f01b0d83603c3c14300f0f036c0781d0605b01e1a1a1107878109ffffdbc9f27faf0faf3fc3ebf3f920493ff47edaffaafe1feabff00000000001b24154014055005075d6fff9f75df7bffffb57fffeff8fbfae879ae3efccddcab33ff2a4fe1f8be7e93f879797bbe1e1fb
  | 1, 6 => 0xfbeffffbfffefbfffffbfffffcf93f87e079384da1e141e678507e7603c0fc363d80a0f0a0cc3c280dfb6bffec907edaffffa81fffffe27ffff6f27c9fffc3ffcff0fffcfffaffffff9ffebfffffe7fffffc0dbf6d8017036f00ff03c03fc01fffe9248007fffaaaaa81ffffe0
  | 1, 7 => 0xf7feeb85e6bffff77776afdfdfadb6d0006d916db40001f8000078400005168650c3133333544444544fe1f81e4e13f87878799e1e1f94925fffa5952497fffc95ffff0f7ffff7dfff5ffffffbbfd7ffffffffffefb7dffffffffffffffffebfffffffede7ffffffff99ffffff
  | 1, 8 => 0xe38ce381e6b9e7333336accccdaec0000486c1b0001e0018078001bffffffd920ffffffff503fffffc024a9240000092802a80001fe00fedab2cdf7fffffffffffff55fafffff5d2f35ffffbbbbb57ffffd5b6d5b6dda800000000002aaaabe4fe0d81e4413f87828781e1e1f9
  | 1, 9 => 0xf3cef3c9f7fffffffffffddddda80001249b500000000000000007e492adb6fffffffffffffd55557e000124912b8000555557e000000ffff4924003fffd555540fffff06c92fff96c1b24bfffe187fff8789fc3f93c9f27f0f0faf3fc3c3f36db56c9f6fdb6d7d557ffe001f9
  | 1, 10 => 0xe38cf3c1e7f8e3333bb2fcccccafdf7fffdfff249555555fd55547c9b42d03c9c27f0f0f0f33c143f3fffffffffffffffffffffffffffb7fafe4fb7ffffffffffff5f5fcffffa492001fffeaaaaa07ffff83ffffefb7dffffffffffffffffea4920000a44124800002800001e1
  | 1, 11 => 0xffffeba5e6bdffb73736afefefa80005964fbe000155555f80000578e338e079aefbddddddab77776a4ffffa5e4e13fff87af99e1fff9eb8de3b1eeb8e3333332acececbffffa492001fffeaaaaa07ffff82dfebf93edfb7fafafafffc3c3f3c7dff7c3cff1e7667765f99dd95
  | 1, 12 => 0xfffffd2f273ffffd7d7ccfffffcf1e779e0f3fc7df99ff97e66ee57efbfffeffff3ceeeeeeffbbbb3e06cbb6c00a01b2807f81801fe00924ab6dbffe492aaaaabf00000ffffffffffffffffffffffffffffc000010482000000000000000015fdb5450bcd7fffeeeeed5feabf5
  | 1, 13 => 0xfbadfffbfebfef7fffffaffffdfffffffffffffffffffffffffffff8e338e079ae38ccccccab33332a000000000000000000000000000ffff4924003fffd555540fffff07fffa492001fffeaaaaa07ffff83ffffffffffffffffffffffffffffffedb7ed47fffffaaf81ffffff
  | 1, 14 => 0xffffeba5e6bffff77776afffffafffffffbf75f7dfffff957ffff7db240925da800000000002a802be00016db7f40000555556000001f27f0fc0f2709fc3c3c3ccf0f0fcec0781f86c7b01e1e1e19878781b6dbfffeb77ffffffffffffffd7dffbde79beffffffffffffffbbf5
  | 1, 15 => 0xfffffff7eeb6dbffffe2affffafffffa492001fffeaaaaa07ffff8000000000006db55555501555541ffbdc70bcd7fffeeeeed5ffbbf5fbeffff3eebffffffff6affffdfff6d5b6ffffffffffffffffaafff6dbfffeb77924aaaaaafeaaa83c000028b432b6dabbbbbaaaaaaaa
  | 2, 0 => 0xe38ce381e6bbe7377336addccdaa492fffd6ee924bffff5fffff87b8e338e079aefbddddddab77776ad34adb66d40000000000155551fffbdeba5e6bfef777776afffffafe48124ffd1f92bfe0bf87f82fff8f3b8e079fe3cecccccbf33332bfffff7dbefffffffffffffffff5
  | 2, 1 => 0x6ed0b6df6f1bfd7ffffccff55fffffff5d2f35b6dfbbbb157fffd540002db6fff0000aaaaafc00003ffffe9248007fffaaaaa81ffffe0fffffbedf7e492aaaaabfaaaaaa80000a2d0ca000044444a800002804952480000000000000002a801fb6bd74bc47edaeeeeec1fffff5
  | 2, 2 => 0x36fdb6005c0da803e80f00fa0077fea492001dffaaaaaa07ffff800dbf6d8017024a00aa03c02a801ffffd75bed7fffffeeff5fffff5efbdeba5e6b8e3333332aeeeeeafffffffffff249555555fd55557c514800304510420000254000081ffffffffffff6d7fd57ffff55ff
  | 2, 3 => 0xffff492405ffffd55554ffffff049254100425ffffbbbbb52aaaa809b42d03c9c26d0f0a0f33c003f3f7dfd743cd7fffeeeeed5ffffb527f5fd2f2709fc3c3c3ccf0fafcffdefffbf75ff7bffffb57fffffc30c430d82000000000000888894082000080000000000000000040
  | 2, 4 => 0xffffffffffedfebebebfffafaff93f87e079384febe1ebe6787afe7ffffae979affffdddddabffffebd920493fd476487f807c1fe01fffbeffffbfffffffffffffffffdff1c679e4fbfc719dddddfe666655bfd7fffdbc6ed0ffaaf33feabfff9216dbffffe487fd57fffe01ff
  | 2, 5 => 0x4925fff24812497fffc00ffff0f49254b2d4efffffffffffaaaaaabefbfffefffdb6fffffafffffe3fffffd74bcd7f6d6ec46d5ff55f52490249ffa09243e803f0f000fffe48124ffd1f921fe01f87f807fd2497ffc9204925ffff003fffc3cdb6ad34ac400000000001555555
  | 2, 6 => 0xffffffffffffffffffffffffffffe48124ffd1f921fe01f87f807fffffdb6ffe8fedaff00fc3feabfffdb4493ff47fffffaafe1feabffffffeba5e6adfeb63636afafafaffffb6dffd12495540158555557f8e338e079aeb8dcdcdcab37372bf920493ff47e487f807e1fe01ff
  | 2, 7 => 0xd80f03f0d8f603c3c3c330f0f037ffffdf6fbfe79ddddddff77775400000000000125005500001540000016db7ffb6daffffffeaaaabfb7fafe4fb7e492aaaaabfa0a0acdb6d0006dbf6db40001ff8000787fb6adb7fffffffffffffffd57fe4921681e4e12487850799e001f9
  | 2, 8 => 0x480501b048120141414000f0f037fdea492001ff7aaaaaa07ffff80000000000000000000000000001c719c703cd71d6e66ee5599bb95024ab6dbffc092aaaaabf00000fffffedb64affffffffffffffff838e338e079ae38ccccccab33332bf920493ff47e487f807e1fe01ff
  | 2, 9 => 0x24936a0000000000000000fa492fff9240924bfffe007fff87b60280b4363d80f0f0f0cc3c140db24bfff5b07edafffffe1fffebe27fafc0f27c9febc3c3cff0f0fcec0281f86c1b00a1e1e1807878180002db6fff0000aaaaafc00003f6db4001b6fdb6d00007fe0001e1
  | 2, 10 => 0xffff4924002dfe9414140fafaf0000001686c6000014141980000189fc3f93edf27f0fafafffc3c3f3ffffffffffc925555557f55555f0000b6dbffc0002aaaabf00000fc92549244afffffffffffaaaaa8000000000006db55555501555541c719c7a3fdf1c66767677999997
  | 2, 11 => 0xfff0fc9fff3ffc3ffc3fcfff0fffbff7fe7fbffffffffffffefeff5201406c1200000000000028280d6ff5f81e4e7ffffafaf99ebebf94925fffbffd2497fffebfffff0ffffffe979396ff5e1e1e67d7d7e40928000017024a000003c0000004fe1f81e4e37fafafaf99ebebf9
  | 2, 12 => 0x4925fff2481b6d7fffd40ffff5f7fffa492001fdb4aa00a07fd5783fffd249000db6f5555003fffe81ffffffffffffffffffffffffffffdb5fffffa36497fffeb0ffffaffffffe9793924954141465555565b6d524900000000000002aaaa81ff7bfffffd7fdeffffff5ffffff
  | 2, 13 => 0xffff492c903fffffd57f0fffff07fffffb7dbffffffffffffffffe7ffffffd920db6fffff003fffebc0000000000240282828000a0a00b7fa4804003fffd555540f5f5f013f87f6fffe4fe1f5f5fff8787ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 14 => 0xfffffffffffffebffebfffffaffffffffffffffdb5ff55ffffd57ffffffffd920924aaaaa002aaaabdffffff5fcf7ffffefefddfffffd036f49200000dbc01540000ff007ffffedfff9ffffffebfe7fffffc00000026df00000000afc000002db6adb6ed40000000000155555f
  | 2, 15 => 0xfffffffffa3fffffffff0fffffffedafffffd12001555558555557ffb6a493257ffffffffffffd57c1ffbdefbffffffffffffffffbbfffffffffeddfffffffffffffffff1248000291000000000000000507bff7ffffbeeffdfffffbbfffffffffffffffffffffffffffffffff
  | 3, 0 => 0xffffffffffffb6bfeabffffaaff8125492002e06de01fe07802a803fffffffffffbefffffeffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffffedb7fff9241fffffffea07fffaf8000000000024900000500000141fffffffffffffffffffffffffff
  | 3, 1 => 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffd7f6fffffffffffffffffaffffb68001000ffff5555503fd57c1fffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 397 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 397 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 397 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 397 then wireAt i else 0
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
  | 4 => 2
  | 5 => 19
  | 6 => 241
  | 7 => 1107
  | 8 => 702
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc6644a6c90f6454b
  | 5, 0 => 0xfbd89ce5fba36a23fb45fa99e2433e4fc3224322bab25bf6b872b6a3b4f97fffa7226c728550e9d783384224809dff7976d5be166afc693f45686027422f6f813505815426951c39242a3c21
  | 6, 0 => 0x516df80150af0564508a6fe14ef395974ecbe3054e7baece4d5bb0c34cf331264b5baa994ab86ccc48c388a248c09079465d1b55464aea64461d69aa4565953741d7755640debcd640b15efc40a056c13ef024873c735cea3ad36a32398124dd396127573805d04b371892c734f2d1b234e3dcaf3457d32e343365e433a9b5ce32e02d9531d91bea2f06de7e2e5e23952d8bd8002ab5814c2a3a23e62a1234ab29ef2d9e280f663c2742d58a271b5e3026c226ff2667c4c8238297471ed8dc161e4cdcd91e4937331d051fc11896e03f14bb08ce13fd840710b361a1105879710fca9b900cf4218f0c04c10409abff7906061b6505c2ed3b02725b8f0196013d
  | 6, 1 => 0x8de3ff738dbb27328d5c7e4589e8c81489ccfdcc88ae79e588a0aa4b87db0d3287cadba487ca5010861a1dd68570061684c05f8383bfd3dc83ace74f814e8e6d81430c3f7e7695c17dfc48b77bff4cd57a36ad81777f7a50777dbebf76434fab7609b3aa75f37f27733c9b5972a44a3f7141c4d47131eff770b99b776f09d33b6da93c3f6c2878966bca050c6baa22906b65ea746b37741d6aaba682699d57686851f2fa672605176468b82b644a4bcd6424f92363f02ef963d07aa663ca26cc62e535255ffe1b885e7df3df5c6681965a5f90ed598169cd596e3e7f5955289f58990fd45812fcbc5676e21b564aac7e54ebdcaf5267d0f451f84a4c51ebc01f
  | 6, 2 => 0xcd334e06cbb707a0cb594688cac875f1ca7af238c9900ed8c95345b5c85223dcc7713245c7249e7bc603d5c6c54c52f0c1f1b8b6c19d42fac00193fbbe56b643b9cbafcab8f756e3b8aa7d14b552b477b3d276a7b3a63da7b3086b3aafd9bab4ae397018ad362736ad2da2bfad135f6aac969a02ac713025ac44419baba36734ab8e85e3ab4183fbaa684679a8bfde4ea7866724a6469404a4ea2474a42c5297a4215a0da32a8da4a27127d3a13a4e2da0a5a9f99ffc747e9ff460369f1736079db0967f9d8685b99b1a5bd39abcd2dd99af525297ec637e96282108954361a093e6c85893320da092e15e5891eeb08e8fe1033e8f881c218ec3b9858ec20066
  | 6, 3 => 0xff1cdf28ff1624fbfe957f5afc865636fa5f0694f9e6706cf9dd7e30f909ba03f84af811f82d4bf6f71365c2f62cc758f6022481f4c70c62f4b32773f444b64df3f33e53f26e8c91f1ef1f68f0753d77f039228befca8250efaf7a15ee774700ed096c95ecc21ea5ec3613bce9e507c5e84162cfe5428556e4647e7de25b86e7e15be786e0faa10ce0ed13e1dda12460dc6c2a98dc66822dd9ce0a43d968b742d7f7b120d725a8c0d58623e7d3abeb5ed2bfca34d06e59d0cf963701cee46636ce1f9fa8
  | 7, 0 => 0x1101aadf10f0ded71090d49310315fad0f9bb3750f944e600f5ad0bb0e602a860e2b22870e262e370e02eb100e00591e0d69f8b30d65691d0d2eb4f20d05d0f30cf472090cea597a0cbe7aec0c51f0e90c18f2de0bc14fd20b9cd77b0b8ad0ed0aec1de60a8682730a74d4000a61ec2009fc4ace09dc967b0990f8f60908571508ff05a50891d3ec0868d31f083143310819df0f080ed280076ca8b507682a9a07538b61072b8fbc0703f3cf067b72fa06702c4b065e0f1505f4b6be05809f570538722e052e909a04bc783904b838b3039d8bc802ed822502d6b59702af43b602a5da070285c8da025ec0ba01701e9d00e3454100ddacaa005a07ef002483ea
  | 7, 1 => 0x1cadccc41c71e4881c3db6211c24695c1c1b4f211c15cf7f1c0c404f1bc4a2331bbca6341b8667f21b7ea7731b7c88eb1b63da3d1b0c98891abab8251aa030a61a3b5f2419d25a4c19bff799195e111b19542f8a1939f47c1931313f190d62d619011df918fa936918f6745818b82046187ebe001874ded0181c0ca317dbd64a175808f017496375173e0bcc173388a516aed34e16998357166030cc165ad6cc162664671615c02c160187df15d8d440157da31b157ca56d152e33751515ef1014a27132149189b61467593813db80c413cdcef513b55814137d159a13525e141320877212e3be4f1297dbf812373fbc120d0f3e11b81fcf11949130118e29a2
  | 7, 2 => 0x2993a3d42931c029290765362907432628a985ec2891e9e228727a44283e128927e6f2c8278bc274278b7ca527658a05274f2814274327e326cb33062608a2b82604df58260300c025f6fac725c10396259602d125771f2b250ef69724d1ae5b249782d92490f63624510b1c2409cb5223eb509b23e5f51023aa15062372d72e22ee679722e324e622cbbd5722776461222cbc992203a0be219409bf214186472121cb372116864820e5525020bfad6f20bf63c92095c482208cfc252086e9f0205b4efb2042c956202fec442014f6c6200418631fc4db351f83d1e61e9c7e4d1e8a09ba1d8b96251d74b63d1d3f06c81d172a851cbc460c1cb72b1e1caf0186
  | 7, 3 => 0x35d2ac5935a19fcd352a871635182b3f34fe19b334d3c21a349c32e3343e2e1c343c79b933c7430733aec01133a2557d338ca33333689a1a33444f0033414a79328d461d32607e9c3251ab9c3229cf8a31d5f72f31d1db6931cb1f3231bf09503164e7e830fdb59830e893b330ce2a6530c1874830be633530ba657c30166e8630096b342f97392e2f8b44352f6a0f682f30353c2f0206e32eecde952e8bd2fe2e51cea52e2d98992e2af0ab2e17c79a2e10974f2dd66be52dc2b55f2d7813492d457aa52d3c4e342c76e7bc2c6000622c0bc31d2bacdc4f2b87e9732b7c21eb2b2ee6b12b0f830c2b03cfe62acc7b5829d8b8d129b9032429aa2f7d299da084
  | 7, 4 => 0x4723bd6146e3fac846bbdc06467018b646168c2a46007c0b45c6b7f8459003fa45553f8844f16e8b449cab7f448c9cec446036eb4434ab2044046dfa43d6326943c02be143b7b7034392a18e429614b6424564a34238d4a84128b858412677a83fed202b3fc90f903f61959f3f5a3a443f0ca2f23ec585cf3ea0d5ee3e5784fc3e47ef593d7fd1de3d6d90453d41f7523d1524cf3c94d2bd3c760c233c0ba7ee3bb7bdcc3b8dcaae3b8770e43b6b59533ad32eb03a6dfa2b3a0ea20039f2e42d39f0f12a39823dbe395d73d2393e29753927368d39170b0e38ed7a2d38d2c4af381f1bcf3786d8fd37235dc336e9b4de367e9fd23652973f360e644d35ed1f13
  | 7, 5 => 0x568b717456650c99563da6fe5627727b55d15a345517ad0b54bedd22548765b65463fdb55442c47554096d6653ba1c82539de95c5392541d5374d8445339be945235187251f84f4f51cf51f15196b0f7515f6346505c8c7950163bdf4f92cc6e4f29e0d14ecbfa234ea8df604e7b1eec4e50438c4deb8f024deb255e4dd8066a4d8ff10f4d5727714d3882744d3320ad4cdeec904cafc42b4c87408b4c5c6bea4c350c634bf6ce9c4bda97b44b94d3bc4b82280d4b55cbb84b4d97c54b4b224f4b032b994ad4bf8d4abd17144a5ed8904a50ca294a386e6c4a2d75e249f3b1cf495d7fa1493db0844910dbce48e27d6448ce6b28481ce81547822fb4477d641f
  | 7, 6 => 0x6462d2186401096263e0daa363d7187c63abe7b763175b5762f4f7ad62ec72d162d1bbfe62ccf2c461c30af8614187b8611c07ec60c2b5c85fd7cb9f5fc444005fb94ce95f4173ee5ef28c9d5eec8e9d5ec9c80b5ec9502f5e0501665dff45cf5ddd122b5dd98a345da1de6d5d49a8ce5d448e255d2738d75d0e2af05c8581a55c3a53085c35b7855c19f3645bf34b495beec3b25bd1ca755bd03aab5bc1c96e5b5df8b65b3fd6e45b2e106e5ae63bb05a8e4d005a6aa0d55a3f1ea55a25d2055a18f8a059fde2ca5913636a58ff5b2158d128545889655a5821f3d657b36da457896fd05760a78357105f8757070c4f56b3e7e056a50eb556996fef568e2acf
  | 7, 7 => 0x735540f073405c56731551ac730835df72562a0c72397c5b72226be5721be5d971bb6861719afeef718e10147165625d71258e107114574c70e66c6970abd6ca70509656703e3a6a7014f6926fdf32616f9c2aad6f5f618a6f4ed3d16ed9ebf36e43f5286e295eb96e0351376dfee1b66df8c5416de78ef06d7d4e1a6d7b6fd76ce81dd76cd6c8606c895a616c0ff19b6be9d66b6bc734426ac6aa1c6a76d92f6a7398016a5d6d8d6a24140c6a0a1eee69fc764669e10c5868dd93a06889e07367f7f0c367ba188f679e92206748e19f673ef015672a9d2f6729c89466dbb4016602c52a65a07173653df486650b8bc764f20fea64e4a61b64d481e564bc79c5
  | 7, 8 => 0x82be731782729e028211b8428159c9f08141899c80c9e8bc809a223980381aba7f1aac2e7f16c98d7e36f1407e1641fe7deab6337dba790d7d87add67d6c15fc7d31c4957d2cd0197cff4c067cf9946c7cf842807caee35a7c8e66227c8c87a77c8bd1457c1b59ba7c09507f7bf5e21c7be600107bc7bc8f7b873a9a7b4e4f277b4e07a07b22469479fe75a0796f777578ed9a9878af36c1789757187856e101785591a87838e90977823ac77753c4ef77454c1d77353d2377210dc976abe47e76a18abe7664c19b76547652762ce7f9761b003275d2088d759330d27567283f754e146e74f0820b74d11cd3746689eb744c28c0741abbac73dba24373a2ad45
  | 7, 9 => 0x923d62e191cd47c6919a97cf9113a2ba90e1406c90c20f4b90ab7929908c724c9063591e8f212ce38ef38f198eebe2598ed7b53c8eb62a0d8eb422b48e9086588e4d7ea48e112fb38deb1aab8d9a8b918d2c90848d0962348cdd274a8b4ea12b8b4205528afb01f28abe55c88a72220d8a6c67b38a5d4af889a8159289a494668977fe13895ec3a38959ec9e88f0527d88de689b88cdd0f988a5e1be8867a2bc880948ff8775b44a86a76ee986a4b7d6868ac88b867a8758864f6fe98645f255861c2e0f860e25108608a67785af0b43857a9b8085416ee385337068851ac1ba84e4bebb84651491846045eb841b593183ace74f8395fa128327345182eac369
  | 7, 10 => 0xa359f261a2d4b0bba2d128c4a2c5ab50a2939eb3a22fb625a20951b7a1d88848a1bba7cca17419bfa0b572eaa04f7a33a025aefe9fe99a059fdc60179fd19a899f0c4dd99ef5815a9ee8402f9ecddde99ebae6bd9e8aa9979e57715f9e1bb3ea9dede79d9dbfc3e49d693aad9d577f529d1992669d16fe069d16f8909c534fe09c1426b59befbcf09b6fb6219b69b2ca9b611ea19ad328379ad212ff9abf434899ffa31e99d39a8b998be16499890587993a63059927118b98ede31198c5d58398840e3197bb0c7997acbdb196e4dc7b96908a209667385795d69e259555e7ed94a40e8993dbdd1893da54a19329b46892ce3a7a928f374992581d029254013c
  | 7, 11 => 0xb374fb76b363f10bb34acaf8b2df2d80b2b73e45b25ee802b253f4acb1eef41cb1ea7882b1cfdef2b1c90baeb0a24d24b0645f7ab01a02feafc067caaf9e39efaf52cb6aaec19b9faeac7f4fadcaebecadadf519ad87244fad8494a0ad7b7eb6acbe40f2ac9d4b7eac82173dac65e7a8ac2d1129ab4a57d0aafa63baaa1d5a1ca9f54c86a9de97f6a9873909a964a337a8dc69f8a8c8c70fa84c7657a7df69cca7beda6da7b4ecc9a7a34756a76b286fa7699ab9a75735b5a7474a8ea6f2a527a6e34638a6a4e888a6971700a5efcd55a5df2d46a5b7b460a5b5c75aa5577d20a4dddfcfa488fc3ea46c371da454e127a44971a1a3f275a7a3b624f0a3b43106
  | 7, 12 => 0xc1ef4465c1e6d52bc1ae50e5c1a5fa8ec18604b2c12b4a28c1275bc5c11c134cc10ff2eac0f31e4bc0dd9ea0c04b1454c047c27ec03691f8bf611d7cbf40bc43bdb64b1ebda6d551bd816734bd67066dbd56e148bd3a3532bd343ab3bd2d7484bd0b3f82bc9cfae4bc9c0c5fbc4b637fbbc864ccbb8b5491bb34bab4bafc974ebace1b3bba28122bba1b9cc9ba0d184db9bf6210b98de3f4b9042b79b9012b50b89f86c5b89a4bd5b88be143b88b3d03b801eb92b7d04792b7abe818b7a1f54db78e6097b777c4cfb7599c14b739b4d9b6c626e1b69c38cdb69bac16b68be1d9b5f18713b58ab7feb57b861fb5663557b5582c3eb50de9bfb4f9721ab398956e
  | 7, 13 => 0xd0463fbbd02fd559d02833bad01e5080d008803ecffe75a4cfd519a2cfb91ec9cf765337cf1b5330cf1008b0ce9ae0cdce85770ace4da72fce143b7dcdf784aecd9d804ecd811539cd679067cd3d5fe9cd277a05ccabdf2acc63f5ddcc5c66e1cc478247cc363796cbedf5bbcb82671bcb37e1d1cabc25a9ca63322bca427d5fc9e741a6c9e3a425c952a32ec90df1b9c8af9a56c8a3761ac8a1028ac831047bc80e3263c7e261f9c7b1a5d8c7ac80f8c7778c84c76058dbc6ac3bd8c639282cc5e5c489c5c05a0ac57678aac55a2346c5336dafc4e4f7ebc47e3942c46b04dbc465a25dc3f6374ac34a2fbac33a5035c2e6c6ecc2cd0c77c28f7a3bc283dc0c
  | 7, 14 => 0xde6f68a2de495e59dddf88dddda7b50cdd53bd86dd1950dedd191330dca64ce1dc8abbcedc71d6f2dc185a64dbef145fdb8b9fa6db8828b0db57c61adb321b75db126aabdafe5c63dae8fa02dac79d07da7d8061da4d867dd9ec8cf9d9dbba11d9adeb45d9521e35d8c55910d8c02ba6d8ab8c6dd83d9c09d7c9d0fdd7b78622d7b762f6d7989f31d74fbb92d74b9fccd743ead6d743d17bd723b091d6ecf6dfd6cf9d79d67b275fd633f60ad6132763d5939f41d512fa53d4eb6a13d4872c3ad45cea96d42cda16d4035e0ad3e17c61d3bf3db6d316d7a4d3162454d2f411f7d2bf24a6d2b03036d227c0c0d1d4c5dad17678aed168923cd108534dd0dc7e4f
  | 7, 15 => 0xeca9b022eca7257eec953893ec8f77e9ec86bf81ec4ed445ec3446d8ec296628ec171f70ebda0d36eb8eb04deb5b6847eb4dbf57eb12ade9eab87239ea5ac554e9dfdecfe9d6bf0ce9b23a08e97d9a48e9614a7ae95de944e8b96856e875cb50e8314373e7911db5e73c13c8e6e25abfe6bd7ad1e6ac7296e6904ae3e668c321e6422b07e5fce83be56d3d5be4d3fea7e485ba91e44caa7be42b15fce4107ca4e4002b32e3f14ce3e3d9d697e3c0d0a5e2e25028e2e238b9e2d72b5fe2bad37ce293de15e27f78bfe24d3f82e2409462e2134819e20e9720e15be786e0f8803fe0a2eb0ae08e32fbe02ea024e01c9ac7dfc005fcdf9f8c10df5e8ecfdedfcd84
  | 7, 16 => 0xfb48ea22fb3c0fc5fb3a3182faf72a31faabea9bfaa06856fa93a9b3fa7ade33f9ceb346f9b12052f9a9375ef93ef3d4f905cab7f8e60afef88a04c2f87247fdf8452433f8230059f7aedcd5f79fce03f766e720f75ce064f70d37abf6be1b59f6819ca5f64e45d9f6016e92f5ef83e5f5c285e8f5195d9ef4ffb16cf4e6690cf4cd8230f4a8c1edf494a606f48dc47df473714bf3e65ab9f367cc98f342bbfbf25f073af25056e8f2426102f1750b6bf170cccdf0f52b22f0efa983f0b3b958f08ed41ff06e3af4f042d506eefdf988eeefc172eecfa477ee9f484bee763e2eee5c41c7ee573222ee3566a3ee0f2c2aecee2738ecdf4bdaecd6a87fecd489f7
  | 7, 17 => 0xffdf9f6affa51c9eff68985bff3d0c90ff3a2508ff0ccf6afed01455fe9888c1fe611dbdfdacc1effd5aec58fd576461fd1e2335fcef2995fcead502fc56c853fc09642efc05117dfbc7885b
  | 8, 0 => 0x139e092c1398ef5013741cbf13172ba7127e0843121250461203cd3d11f56dd811aa665d1148f4dd10fb98ac10bf01891082a12f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e6e27760e0815b50d82bce40cd062b30c773f860c0d30c80bfe0a830ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c15650a1fa6d6091c8009090539cd089092cb0833f08107db97c8074f5184072b442106f8520306e1b524069910f8068a022605dedabf053879fc04f8aa7204d9263804c06354048b09aa0455b2390449746d03adfa42031a46c502b2e7c0029f3d0302364b0c0207384501dbcf080149a9e5012c952501203cb5011ae94c00ddf2a3009a68d50028e6e6
  | 8, 1 => 0x2af013f42adb030f2a7f57d22a709c152a4383fa29c14690298a64c92946da27292cd5a028f77bf628e43b1e28c93b4a27fb74ab27dc96a027b71d742770017727335ae8265163082629e4ba25cf8ed2254a64ef24ebbc0224b74147247c3e7f2406283b23d66c01237cdf7523771c992337f35b22cbe4a522a83ace224ab5592227758f21f21be5217a73ff216a7a5e209f677720413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31e4a28f41e4504de1dedaf2f1da0ad9c1d6cc1251c726da01c4f9d401c21cf931bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ab270b81a80a4a918f6971718d249fc1795e897165c07191526407d143b447a
  | 8, 2 => 0x4424224d43ce3f7143007ac4423aaae841a5e610416d3a764127055140fbaa5140e84f8e40c24e17404f1c0b404bf1993ff68f7c3f96d4a93ef803273e95daab3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c72e43a3c5548163c47a3c83c1a0eb13bef7fd43b7a38d33b6203c23ac240543a93fdb63a909cad3a5d6d8d3a3de66b39def1f937839df3375cae6737392105367490733665029135758c3a353ad8eb351f4ba5351f28e73517af4534f24128340a2dc333fa8a6f322fe9df321af59831cd2cc231579351307e3de22f2788eb2efb36e42ee480802e5e87332e5ad0f42dc2dfc42d8fa4172d85324f2d4e2c012b7606152b6edaf1
  | 8, 3 => 0x5d2578a05cd9d4965ccd19515c99a7b05c2d31435b642e405ad63cb15ab1743c5aaf22835a9e160e5a659f5159edaa74592756c65843cc1457fb0ff157b36da45709eed657071c3856f6dacc56d70d6f56be7b5a55b0691a54faa4b654b439e854acda40547a381d5464510053af9a6d536d36bc52d9dbb35288adbf5259d3f65169f3c25148bef55146eedb50f2b44d4f8c4ec84f47666b4f3dc68f4f2eb7bd4f23b3f54ee79c974ddd2f934d654bd94d1f0d0a4c3413564c197ce34beff0934b8bd0864b1a6c944a558d764a225d604982a83a48f2133348729a8747aa86504732c7a14719203d460f732745c4a49d455186bb451cc42c44bce07c44474d23
  | 8, 4 => 0x7433b9e774202eff73f2d574731551ac723112c2722f1a60709f29e0709007b36ffb47d66ff842d26fefbffa6fe334a96fdeeb236ecdba586e9f6f316def1a866def14606d9071996d0443e06ce1db266c6fb5386c3fb0cc6c2af9786bd100ab69f7689d69f4777369a020e968f2e2c1689a8b93687be4eb686b79bd67c38335670c27f966e9ba75668492776673a3f365a9e554658d4dec6589e6d0650d018564fe0ced64f452d7640b0b2163e0daa3632cf89862e4a824623d59bb61ef8f4561cbcfb861ba2ea6619d587e615cecf96123ef47611f4c9560e283725ffebdc45fdbcaf95faa0f485f9c88fb5f42f66a5f0070025ec4e5225df314645d931383
  | 8, 5 => 0x88f3d1a288d9bf08887fc317887d9a7e87eccaff878f7c00862c0e7885a5fba684cb225e848e7339847d64f584515c6283eba4b283a7510f83a2a3aa8338b34d82bdd06b81825f1681609163814eb243813494a080f8674380bf2f29805cdfa18059a252800163fe7fd0a08c7f4e6f717f3218677f19460a7eb1fcf27e66cd0b7e29b6107e22d36f7e1902957ddf8e827d8efbe07d7af2fe7d4fed507cd1c3137bf5a68f7be224367b34b1e67b0410d47a7d51517a73dcc579fcbc3979eed83c79eac4a47922f37978cb407b78bbf1df789c2ad678684b4e775fe21d7703944876f5200b769239d8768099a475a3384475846a72757c98e975799391744b2fc6
  | 8, 6 => 0xa1798e48a0d911b6a09fc5889fe86e8d9fabd1cf9f7083209f665d639f0c4dd99ed6f20d9ea809f79e6b37349ddc40279d99e6009d74f3089d1eedb49c2db8489b2729919b2579739a6fb15599e605dd99601a5b98a02c33988a940b986b230f980b978697a08bf0971576b396bfd52d95dafd7595a5e40294354ce093ed392e92fa430d92e0a5cc92b76c1d9292db5692251e7691d4f78c919acc22916cbbed90e558af90bff9e990bdf752904481bd8fd5b8278f9deae28f15c2b78e8a72468e2c693f8dbb17a38d8d8c8c8d7050208d6196138cf9d90f8cac0e998ca131358ca08ee28c564a1f8b313f378af104c38abc432d8a59084f896abc1d891d8b73
  | 8, 7 => 0xb94a71c2b917cd8fb91526ddb873dd03b7687b7fb6b87180b5f3d32ab5c96880b3a73663b36f1e86b359fd8cb270e6dfb1c7f7b8b1902a73b1835a13b02a5e0aafe6373aafb0dd90af18598aaec60e88ae97cbcaae42d19aadb40031ada8e087ad59fbe6ad0ecbffacd12ef0ac905a35ac6a2aeaac36fad4ac0707d9ac03c689abd1ae2fab8d39dcab8343f3aa8f5ebaaa0ea173a9dcb0daa9c4022ca9a9ef92a9873909a87d0737a854886da8249728a81cf1a1a7b45779a7a52599a787170ba7451c10a7325707a6c36e48a69ea38aa6762c30a641cd3da637c91aa5e1048ba4c972f6a477a994a44f8f04a4219285a408e3d7a2bcd0bba230c1eda1f93924
  | 8, 8 => 0xcd75390ecd221a8ccd087d4bccf611f9ccb1442eccaea0ebcb4cccc0cb4a5d35cb1b126ccb0bf4d2caea6e3dcaada87dc9a9074bc89dcc01c88e04d1c8755623c7ca2bc0c7b2b977c74fc98cc6b13515c6961c3bc665ab70c5d12534c5bd75a7c5abd254c57678aac4fea445c4724e40c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc30c1d85c28895cfc249bed2c1c961a3c1b2fdc6c1a17268c188a4c0c16ff612c0b1d38bbffa6377bf604b5fbeaa9bedbe46a967be447e4cbda79e73bcfc50b1bca76cc7bc9a7581bc61b383bc493651bc358b80bbe65413bba1d803bb73ec4ebb314856baf6b536bac7e909ba5dd02cba304ae5ba193071ba0fad65
  | 8, 9 => 0xe7f270b6e7b46f4be7919837e6c9add1e6b6c017e646e807e5b9d19ce5b3348ae591dc4ae5427ecae4f1973be4c3df4fe48b24f7e39c45fae2b31bb3e2699555e25122e0e1daa23be1b418c1e079795be052c65fe02ff8c6dff6d8e6dfdc66f4df632782df3590d5df14aed6dd4e61d9dcdb46dbdcae7700dbadbba2db22e5a3dadfddefdaaf06cdda79ad23da67937eda3e4308da3bba91d9ce1a0cd94d664ed8a058a1d85ec19bd85dc771d7cb2525d7202886d702bf77d6cc961cd6069045d5a17579d56e1b5dd4faffb6d4e71ac7d4950c5cd4029aa7d2cc32a8d220727dd12c9509d0a04b2ccf2bfc21cf1e1ca8cee4c0d7ce791111cdfdc547cd8669b3
  | 8, 10 => 0xff4ee851ff1600c5fea82cddfe2600bafe02d276fdcbb131fdae81a5fcd07d12fc9a46a4fc481500fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9f4cbb4f98187cef9305a69f83aaf27f8213c27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf65cc7a3f65a6128f50052a3f4ea3e47f4d53b27f4a87c20f4873ac1f3481209f2d2750bf2cdd8a2f2355aabf16dda4df110d2ecf0fd7c3cf0fa02bdf0cb414af0ca0198f0c94cbff06af465f02010b5efced22eefa70086efa22a00ee40ed3bedc89cd9ed4cb68ced407379ed235708ec49cb77ec02065ceb6e52dfeb693e5be9ece1f0e9c11186e98d012ee955a311e945017fe90c618ae905cf20
  | 9, 0 => 0xfbb07c3ffb97cd91f98822dedac79d07d292fa8ecd087d4bcbc2a3a1be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf124015d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8437099101000000000040101
  | 5, 0 => 0x1c8610c130200000000000040000000000010037099100c00000000000001000000000000400000004010300000950408100000000000010000000100410009d1008430000760c1210c080000360842020072184304c0800000000000400000000000040000210c92020072184304c08000000000001
  | 6, 0 => 0x40000038842020061055204c0001d56108130000018d8204c000188100c53000061016204c00000e610813000062040314c00000000000001000018430480801843148130000610d8204c0001840588130000048d8204c000184360813000000000000010000000000004000018430480800000000000400000000000040000620c120200000d82048000000000000010000000000010001e61081300000008432080800000001210400000000000100000000101040000084324808000032484202
  | 6, 1 => 0x40000000000010000012210808000000040104000000000000400000000a10400000483548080000620c120200000000000100000000121040004984204c000000000021040000000100410000000000001000000021041000000000000100001883048080000000000040061119204c0000001201620200000162108080000120162020017019038c00011d6108130000000840208080000000000010000000000010000000006104000018830480800002100820200000c1210808000000084102
  | 6, 2 => 0x61015204c0000000000000100000000000100000610c120200000c9210808000e610813000000000000010000000000001000001a1208080000000841030036584204c000000610c1202000001a12080801840588130000610d8204c0000000008410400000000000040184360813000037081304c000000000000010037099100c000194360813000000000000004001e3608130000000000000100000000000010062040314c0001840588130000000000000100000424842020036012204c00001e61081300
  | 6, 3 => 0x3044100012610813000040584204c0000126108130000000000084100000620c120200000000000040000210c920200078d8204c000000120c120200000c12108080000038482020005984204c000000038842020000000000004000000000004000000e1208080000000000040007984204c000000620c12020000048310808000e6108130000000000000100000000401040000048310808000000000001000000000000400000000000100000000000040000120c42020000000000010000e61081300
  | 6, 4 => 0x40188100c53000036119204c000184038813000000000000010000040484202000000000000401856108130000000121208080000000000040000012210808000000000004000000000001000000688420200000121208080000264402000000109210808018436081300006100e204c000000000841030000184304808000000040101000000000000400000000000100000483048080000120c52020004984204c0000000000000100610d8204c0000000000a1040000000100404000000000001
  | 6, 5 => 0xc031480000000000000100001151208080000210c8202000018430480801c42040e3000003984204c000000000000010061012204c000000510812040004984204c0000000000000100000000000040000000000040036016204c000184360813000004984204c00000000000001000000021041000000004010300620c4314c0000003608120000001442048100000610c120200000000384100000360842020071081354c00000000000001000000000000400000000000100000000000040000354c0200
  | 6, 6 => 0x400000004010300000000000040188100c53000065184204c0000000004010300058d8204c000000058842020045584204c0000000000000100000942108080184048813000005984204c000000000000040000101120808000000000004000000000000400000000000400000000000040000210c9202000000010041000000000000000000000404100000000000010065584204c00000000000004000018430480800000000000100000000000040000620c12020071081414c0000d936081300
  | 6, 7 => 0x3608420200018d8204c0000000000000400001843048080000000000010000000100410000040448202000008432480800dd61081300000010121080801013608130000001843048080000610c12020071081304c000000120c92020000084324808000000000001
  | 7, 0 => 0xd435480000000000e1020000000048410000000000004000000e1008000000000000010000184454800000000000001000000e10080000001640e200000000000001400000580a20000000000184080000610812000000000038400000041105200000018c4548000000000000060000000000000000000000004000000000001000000000000400000000284080000029052000000000000010000000000004000004001880000000000000500000000000040000000000000000000000004000003806200
  | 7, 1 => 0x1205880000000000000500000000000040000000061040000000000004000004816200000008101880000000000000100000000000040000000000060000000000010000036081200000000000000400000580620000000000000000000101052000000000000014000000000006000000000000000000480620000000003044080000100d52000000000000000000016002200000000030440800000000000300000d920480000000640e20000000162048000000360812000000000210408000000012104
  | 7, 2 => 0x18045480000000000000500000003104080000264402000000000000014000000000004000001201880000000000a1040000000404408000000000001000010101880000006108120000000000000040000000081020000002058800000003881200000018845480000000000000400000000000000000460d5200000000000000c0000054812000000115450800000000016100000001603880000000580e200000000000000800000000a10400000120388000000000000010000000050408000000000003
  | 7, 3 => 0x115008800000000000005000000000000400006108120000000120388000000000c410200000120288000000165142000000101038800000004806200000000a1008000000000481020000184204800000010105200000001205480000002140620000000840288080000000000010000000000010000000000001000000010041000000000000600000000000040000028162000000000028408000000000001000000000001000000000000600000000404100000059052000000000028400000000000004
  | 7, 4 => 0x8410000000000004000000000001800000000e102000000001841000000640e200000000002840800000480e20000000942108080000000c1102000000000000000000000000400000c4314800000000000001000011502880000000000000200000850388000000000c410200000000000100000000161020000000000014000006406200000000000001400000000000000000d82148000000038812000000000000018000000000001000000000001000000000a10200000000000040000350d5200
  | 7, 5 => 0x1800004310d200000000005040800002644020000000000284100000028c1200000009501880000000000000000000400388000000000000010000118354800000000000000000000003840800000001210200000121008000000631152000000012100800000000000001000000004841000000000a102000000000000400000000000400000001204080000000c1102000001210080000000480e200000000000000800000000000500000002104080000100c52000000000000008000000000001
  | 7, 6 => 0x10000000000004000000000000400002110120200000000484000000000000010000000000000000000000000000000000000000002540e2000000000000004000060055200000000a1008000000000c11020000000000000000010105200000005403880000000000000400000c4314800000000000006000000e10480000000008110400000d945080000000000e1020000000000004000000016102000000000001000000588120000000000000100000058812000000000120408000000000005
  | 7, 7 => 0x63548000000610812000000000000014000000084102000000000001000006108120000000003204080000000000000000000000010000004881200000000000000400000000a102000000000000800004048120000000000000100000610812000000000000004000000000004000000012040800000000000000000580548000000048162000000180214800000000048102000000e018800000000000004000000003841000000004810200000000584080000048062000000000000000000000000004
  | 7, 8 => 0x48410000000000000000000004840800000000a104000000000000400001651420000000d820480000000000000100000003044080000038d520000000000000100000204062000000000000010000040412200000000000000c0000000c11020000000000018000036081200000000003840800000000000200001950388000000610d520000000122048000000210c92020000000000010000000002104000000000000400000000000000000162048000000454162000000184454800000036081200
  | 7, 9 => 0x10000000010104000004041480000000000000400000000000100000000121020000000000010000002806200000000000001400001508120000000000000000000610c1202000000a00880000000651420000000d8204800000010016200000000000001000002044120000000d82048000000000000010000000000004000000000000000000004840800000388120000000541008000000000811040000115450800000036085200000001221480000000000000600000994508000000058c1200
  | 7, 10 => 0x100000600d52000000000028410000045514200000001225480000000000a1040000000000010000000104100000000000000400000485420000000004504000000068812000000000000010000045440200000000000001800000380a200000000021040800000000a1000000012104800000000048102000000000001000006148120000000000484080000000061040000180414800000000000004000000620480000001505520000000002044100000000021040000040414800000000002104
  | 7, 11 => 0x2104100000350d520000000003104080000000061000000012038800000000000004000000000000400000000000100000120388000000008062000000000120408000000000005000000000000400000000000500000000000180000204d5200000000e018800000003806200000018430480800000004810200000000000100000000000040000012018800000000000004000000000001000000388120000000120188000000000481020000000000004000000000002000000040440800000000a104
  | 7, 12 => 0x210408000000000000000000000000000000000e10400000000404100000000000010000000040410000000012104000000021040800000000810200001842048000000028c520000001842048000000000c41020000012354800000005802200000000000001400000380220000000000000040000000000000000000000010000000000004000000a01880000000000e1000000006414800000000000001000018835480000003140220000000000000040000360812000000000018408000000048102
  | 7, 13 => 0xd8204800000000010104000000000000000000000000500000000000100000610812000000184204800000015040200000000a15480000000000000000000000000040000460d5200000018420480000000000000500000122048000000000000000000000048410000000000003000005500880000000004010400000000000040000000000040000016028800000000000004000000e0288000000610d52000000184204800000061081200000000e4148000000000000000000000120408000015055200
  | 7, 14 => 0x4000000000000000000003841000000488120000000000384100000000000010000000028410000000000004000000000001000000000e10200000000284080000000841020000012028800000020406200000004031480000000000000000000d820480000004640e200000000000000400000000000000000003044080000000000010000000000004000000000004000010441480000000000000100000d9450800000000002104000000000001000000000e102000000000000c000006406200
  | 7, 15 => 0x120408000000000004000000004840000000284020000000000000140000000c110200001940388000000000000050000000000014000000000006000000000000400000000000200000000000000000610c120200000120188000000058c5200000000000000400000001610200000d820480000000000e10200000810388000000038812000000059450800000000000005000000000001000004310d2000000115450800000026440200000018430480800000181620000000122048000000000c8102
  | 7, 16 => 0x1841000004540e2000000000000008000000000005000000021040800000480220000000550588000000265142000000188314800000061081200000000012040800000640620000000000000100000350d52000000000000010000000002104000001203880000000480e2000000000210408000005884202000018105880000000008410200000810188000000454062000000000000018000020505200000000000001400006108120000000000000100000000c91000000000000014000003816200
  | 7, 17 => 0x18410000000000004000011835480000000000610400000c43148000000000c1102000000000000800000008410200000190188000000000000040000000000004000002802200000001945080000003608120000000000000040000018c12000000195204800000000000004000000040440800000000000200000000000040000000161000000012028800000000000001000018430480800006108120000000000000180000049052000000184204800000000000002000001901880000002040e200
  | 7, 18 => 0x384100000000000010000000000004000000000001000000000000c000005840200000000e10080000000010110200000000000140000000000030000000000004000000000004000018c4548000000000000000000000038400000000000005000000000001400003651420000000000000040000100c520000000000000080000000841020000000210410000036081200000005410080000000008410200000000000000000160152000000000210408000000012102000000e304800000010006200
  | 7, 19 => 0x100000000c110200000000584000000000121040000058048800000061416200000000000000400000688120000000000000140000610d52000000000000014000000000004000018031480000000000000600000000000100000000121020000012204800000000000002000000000000400001005520000001842048000000000d410000000580088000000204162000000000000000000000000000000000001840000006108120000000000000000000000021020000000000000000021109202
  | 7, 20 => 0x4000000000004000005803880000000000000100001842048000000204c120000001842048000000000000020000012204800000004915200000000000000400000000000100000020188000000265142000000000000008000000000001000000004841000000580a2000000000000000000000101102000018445480000000000000500001942048000000610812000000000000010000005802200000000000000400000010110200001152048000000000000010000058054800000004816200
  | 7, 21 => 0x4031480000000380a2000000184354800000000006102000004031480000000000000400000000000040000048c1200000000000001400000540a2000000000000000000000000004000018420480000000010110200000d8214800000065012200000000001840800000380220000000000000000000000021040000019450800000036081200000000000000400000000000100000000184080000000000020000000000000000000000001000000a0188000000000000040000059450800000061081200
  | 7, 22 => 0x1800000000000100000000000000000150552000000000000004000000000003000000000001000004310d200000000000000c0000264402000000000320408000003802200000000043440000000484020000000000000040000000061020000000000010000000000004000000000000400000000000200000000000040000000000020000000000004000000000004000000000001400000000a104000000000000400000000000100001842048000000000000010000000000004000000000006
  | 7, 23 => 0x100000000000040000000000000000005806200000000e0188000000000481020000000000010000061081200000000000000c00000000000100000991008000000000c4100000000000001000000000000100000c50188000000610c1202000000002840800000000000100000000000100000001011020000000404408000000048102000000a100800000000000006000000a10080000000000e1020000000000018000000000005000000000000c00000380a2000000104414800000000006102
  | 7, 24 => 0x58408000000000000000000000001000000000000600000000000100000000000000000000000000000041105200000000000000000000580e200000000000000000000580a20000000000000040000000000040000055018800000000006104000000000000800000580a20000000000000000000054162000000000050408000000000001000000000001800000004810200000d82148000000000c410200000c50388000000000c1104000000000000400000000e1020000000000004000003802200
  | 7, 25 => 0x2840800002140220000000000000100000000000040000012028800000000000004000010102880000000000000400000160388000000610c12020000184204800000000000003000000001840800000000000000000541008000000000000060000000000000000004802200000000000000400000385520000000c121080800000000000400000000000000000000841020000184204800000006881200000000004840000000640620000000000000140000611152000000000000014000003884202
  | 7, 26 => 0x100000000401040000000000004000000000001000010c434800000000084104000000000841000000000000100000404148000000100062000000000304408000000000000000000000001400000000000400000120288000000310c52000000000000010000000000002000000005840000000000000500000000000100000360812000000000000018000016015200000000000000c000000000000000001610080000000000e10400001842048000000048022000000000424400000005840200
  | 7, 27 => 0x1620480000000640e20000000000084100000038812000000000000004000000000000000000030441000002540220000000000000180000100c5200000000000000400000000000400001154508000000000000050000000018410000000000000000000e100800000000008102000000004841000000580a20000000c520480000003608120000000541548000000000000010000000000004000061081200000000000000400006311520000000000000180000000000010000081018800000006881200
  | 7, 28 => 0xd4354800000000002104000005805480000000481620000000000000100000000481020000012038800000040416200000000a01880000006108120000000000084100000038402000000000210408000015481200000000000001000000000000100000000000100000048c5200000000000001000000000000500000000484080000000481020000019018800000000000000000018420480000001500a2000000000000010000016002200000000a1048000000048062000000000000018000000000004
  | 7, 29 => 0x4000000000004000018420480000000001610200000000284100000008d52000000099038800000000000001000000e028800000004816200000001215480000000000a104000008505880000006111520000000000000080000620c1202000000000000000000000000100000000184080000000000000000000000008000061081200000000005840800006108120000000122108080000001011020000000210408000000000001000000e0088000000000000040000000000000000000000004
  | 7, 30 => 0xc00000000000100000000000000000360852000000000048408000000101102000000001840000000000000400000000000040000000c110400000000484100000000000040000000000004000000000001000000000000400000000000200001183548000000000161020000000000000000003840200000000000000400001651420000000000000100000028d52000000019450800000000000005000000003841000000001210400000000000140000000000040000000000010000000000005
  | 7, 31 => 0x180000000c81020000016018800000000040103000000012040800000484020000000000000000000000000010000000000010000000000001000018420480000000000000000000003004000000068812000000000000010000000000005000000040440800000001010400000003204080000000000040000000300400000025416200000000000000400001501620000000000000040000000000030000016104800000000000000000011920480000000001610200000d9450800000000000005
  | 7, 32 => 0x4000000000000000000003841000000001610200000000000000000000000030000000000008000000006104000018420480000000580e2000000000000004000004840200000000000001000000000000000000000000000000000481020000085100800000000000002000000000001000000000000100000002104080000048812000000000000008000000006102000005415480000000000000500000000000040000000000010000184204800000000000003000000a008800000000040104
  | 7, 33 => 0x480a2000000000320408000000000002000018420480000000000e10400001842048000000000c81020000012028800000000000005000009945080000000380220000000000000040000000000050000000000010000000012104000000000000c000000000004000000e018800000002806200000018c454800000004802200000000032040800003541620000000000000040000054062000000019018800000004802200000000000000c0000000481020000000000010000000000001
  | 7, 34 => 0x161000000000000000000002802200000001945080000000004010400000d82048000000009052000000000018400000025440200000000000001000000380a200000018435480000000280e2000000000000000000000000005000001620480000000540e2000000000038410000000000004
  | 8, 0 => 0x14000000000004000000000001000000000000100000000000000000000161000000000154400000000000002000000003840000000000a1000000000000004000000000000000000000001000000000000400000000184000000000061000000000000014000000000004000000020440000000000000200000003544000000001011000000000000010000000000005000000003840000000005410000000004104000000000000050000000048408000000006100000000020440000000010c100
  | 8, 1 => 0x4344000000001151000000000048410000000006100000000025440000000011410000000000000040000000000040000000028400000000040100000000000000800000000000400000001004000000001011000000000000010000000000000000000003840000000000000300000000000040000000061000000000210408000000016100000000000001000000000e1040000000048400000000000004000000003840000000001610000000000384000000000851000000000048408000000000004
  | 8, 2 => 0x2044000000000811000000000100400000000115100000000001841000000008510000000001004000000000121000000000028400000000000002000000000001400000000000400000002044000000000000010000000104400000000000002000000000001000000001610000000000000100000000d4100000000000840000000000000100000000000040000000c11000000000310400000000000005000000005440000000000e10000000000000100000000000050000000000010000000000005
  | 8, 3 => 0x40000000d51000000000008400000000012100000000005440000000000e1000000000000000000000000001000000004840000000001210000000000000080000000000010000000058400000000101102000000000001000000001610000000000544000000000000060000000028400000000000006000000004840000000000000000000000000080000000000040000000018400000000000004000000000001000000000610000000000000100000000c91000000000000004000000002100
  | 8, 4 => 0x400000001210000000004304000000000121000000000000000000000084102000000000000000000001210400000000000000000000000000000000404408000000016100000000004840000000000000500000000584000000000d5100000000030440800000000e1000000000000000000000000002000000020440000000000000400000004244000000001051000000000028400000000000001000000000001000000000000200000000000100000000000050000000324400000000000002
  | 8, 5 => 0x5840000000000000400000000000080000001151000000000000010000000081100000000000001000000000000100000000000100000000000030000000038400000000000004000000000000800000010410000000000000000000000000010000000000004000000000004000000002840000000000000400000004144000000000000020000000000014000000101100000000000001800000000000200000000584000000000000010000000204400000000081100000000001840000000000e100
  | 8, 6 => 0x400000010110200000000384000000000401000000000000010000000006104000000003840000000000a10000000002144000000000c110000000000000000000000000020000000018410000000095100000000010440000000005510000000000184000000000000040000000204400000000040100000000001840000000000000400000000484000000000d5100000000000001000000000210400000001544000000000c510000000000000040000000811040000000000000000000006100
  | 8, 7 => 0x404400000000000005000000000000800000010c1000000000000010000000006100000000000001400000000000200000004304000000000000040000000000008000000040100000000010040000000000a104000000020440000000000e1000000000450400000000002100000000000000800000010110200000000000100000000d410000000000184080000000c1100000000000000800000000a100000000040440800000000e10000000000000080000000000020000000008410000000000002
  | 8, 8 => 0x28400000000081100000000001840000000000000000000000000080000000021000000000000008000000012104000000000000000000001610000000000000100000000000000000000008400000000012104000000001840800000000000200000001504000000000000040000000000014000000000002000000004041000000000e100000000000000000000000000500000004044080000000c41000000000000008000000000001000000004840000000010d1000000000000004000000000000
  | 8, 9 => 0x1840000000010d100000000042440000000001210000000000000040000000000000000000000010000000000002000000000001400000001210000000000000100000000000010000000000000000000012100000000005840800000001210000000000000100000000000000000000254400000000000002000000000000400000000e100000000005440000000000e10000000000000140000000000030000000038408000000081100000000041440000000000000000000000000040000000c9100
  | 8, 10 => 0x8000000041100000000000000800000000000000000000000100000000000040000000000008000000016100000000000001400000001610200000000284100000000061000000000000010000000000002000000000000800000000e10000000004244000000000000020000000204400000000000005000000004841000000000000500000000000080000001051000000000038410000000000004000000035040000000009510000000003044000000000000010000000008410000000000002
  | 8, 11 => 0x38400000000085100000000005840800000001610000000000000040000001151000000000000008000000055100000000015040000000010410000000000000000000000000000000000204400000000000002000000021040800000000610000000000000100000000061020000000354400000000000003000000000000800000000a10400000000384000000000000050000000204400000000000000000000004840000000000000500000000584000000000000000000000000010000000006102
  | 8, 12 => 0x20440000000000000400000000184100000000000020000000000008000000040100000000020440000000000a1000000000210408000000114100000000000840000000001610000000000000140000000121000000000000010000000000004000000000001000000000000200000000084000000000000050000000000000000000006102000000000000800000000e10000000000000140000000000000000000000008000000012100000000031440000000000000200000004144000000000c5100
  | 8, 13 => 0x32440000000000000100000002044000000000411000000000000010000000012100000000000000400000000000400000000000040000000000040000000000004000000000001000000005840800000000000500000000284000000000000040000000058408000000000002000000000000800000000e104000000031040000000001210000000000000040000000811000000000058408000000101102000000000000400000000000200000000000100000000000040000000100400000000000004
  | 8, 14 => 0x84000000000000020000000000008000000000005000000000001000000000a104000000003840000000008510000000000000000000000121040000000058400000000002100000000010040000000000a104000000004840000000000000100000000000140000000161000000000150400000000016102000000015440000000005410000000000000000000000151000000000018400000000000004000000000001400000000210400000000184000000001151000000000354400000000002104
  | 8, 15 => 0x400000010d1000000000000008000000000005000000000001400000000000200000000184000000000c1102000000000001400000000e102000000000000800000000000500000000000140000001141000000000000014000000084102000000002840000000000a100000000000000000000000000000000000000180000000000040000000028408000000109100000000000001000000008410200000000000040000000061000000000204400000000000004000000000840000000000a100
  | 8, 16 => 0x1044000000000c110200000000000100000000c910000000000584000000000000020000000038400000000000004000000020440000000000e1020000000000004000000000004000000000000000000000610000000004104000000001011000000000000014000000000005000000000001000000000000200000000000140000000401000000000018400000000084102000000000000800000010c100000000002840800000000000200000000084000000000c41000000000154400000000081100
  | 8, 17 => 0x58400000000000000000000000840000000000000000000000000100000000000010000000008400000000000003000000000000800000011410000000000000040000000161000000000000014000000000004000000003841000000001210000000000000040000000000040000000000014000000015100000000000000000000000e1040000000000004000000000001000000005840000000001610000000000000100000000c5100000000003840000000000000100000000484080000000c1100
  | 8, 18 => 0x2044000000000401000000000100400000000000005000000001840000000000a10200000000000000000000811000000000000008000000000004000000000000800000000000200000000284080000000d410000000001004000000000c1100000000000001000000000e1040000000000000000000000002000000000000400000001610000000000000100000000121020000000000010000000000001000000002840000000010110000000000000140000001091000000000000014000000095100
  | 8, 19 => 0x400000011510000000000084100000000000050000000000014000000006100000000002840000000000a10200000000000140000000c510000000000584000000000c11020000000028408000000000002000000004840000000000e102000000030440800000000210000000000000080000000541000000000048400000000000002000000003840800000000000200000000484080000000c11020000000410400000000000004000000003840800000000a1020000000204400000000000002
  | 8, 20 => 0x100000000021000000000434400000000000004000000025440000000000000000000003104000000000c5100000000000000400000000000400000000084000000000000020000000048400000000000001000000000001000000000000400000003204080000000c110200000000284100000000000040000000038400000000012100000000003840000000000e1020000000000010000000105100000000001840000000000000200000002144000000000c11040000000028400000000040100
  | 8, 21 => 0x1000000000000100000000484080000000000040000000350400000000000004000000001841000000004110000000000000080000000000010000000048408000000016100000000000001000000000000200000001004000000000000040000000000008000000000001000000000001400000001210000000000000080000000000020000000028400000000000004000000000000800000000610200000000384000000000000000000000028400000000000002
  | 9, 0 => 0x400000000000000000000000040000000000000000000000000000000000001000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000008000000000002000000000000800000000000200000000000000000000000000000000000008000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 3 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 5 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 6 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 177 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 177 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 864 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)))) (range_split (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split (range_split z7_688 z7_704) (range_split z7_720 z7_736))) (range_split (range_split z7_752 (range_split z7_768 z7_784)) (range_split (range_split z7_800 z7_816) (range_split z7_832 z7_848))))))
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
private theorem z8_496 : ∀ i, 496 ≤ i → i < 503 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 496 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 503 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 z8_496)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920862227958487130989460979712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_109991__k11_aux

theorem PEqualNP.Outside.V_meta_109991__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862227958487130989460979712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920862227958487130989460979712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_109991__k11_aux.upper, PEqualNP.Outside.V_meta_109991__k11_aux.lower⟩
