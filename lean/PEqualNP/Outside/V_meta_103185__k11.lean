import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_103185__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfff0a000fff0a0000000000000000000fff0a000fff0a0000000000000000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffff00000ff00000000000000fffffffffff00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfff00000fff00000c0000000c0000000fff00000fff00000c0000000c0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfff0a000fff0a000c0000000c0000000fff0a000fff0a000c0000000c0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffff0a000ff00000000000000fffffffffff0a000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffff00000ff000000c0000000fffffffffff00000ff000000c0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffff0a000ff000000c0000000fffffffffff0a000ff000000c0000000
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

namespace S_93
def pairsG : List (Nat × Nat) := [(13, 77), (20, 84), (21, 85), (24, 88), (25, 89), (28, 92), (29, 93), (68, 84), (69, 77), (69, 85), (72, 88), (73, 77), (73, 89), (76, 77), (76, 92), (80, 84), (80, 88), (81, 85), (81, 89)]
def r1sG : List Nat := [13, 20, 21, 24, 25, 28, 29, 68, 69, 69, 72, 73, 73, 76, 76, 80, 80, 81, 81]
def r2sG : List Nat := [77, 84, 85, 88, 89, 92, 93, 84, 77, 85, 88, 77, 89, 77, 92, 84, 88, 85, 89]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [89358024398932, 89375137158232]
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
  | 0, 0 => 0x7807e0f8f218f9f0daafff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf2baf9f1daafffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (32, 96), (36, 100), (40, 56), (40, 104), (44, 60), (44, 108), (48, 56), (48, 112), (52, 60), (52, 116), (64, 96), (68, 84), (68, 100), (72, 88), (72, 104), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112)]
def r1sG : List Nat := [20, 24, 24, 28, 28, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52, 64, 68, 68, 72, 72, 76, 76, 80, 80, 80]
def r2sG : List Nat := [84, 56, 88, 60, 92, 96, 100, 56, 104, 60, 108, 56, 112, 60, 116, 96, 84, 100, 88, 104, 92, 108, 84, 88, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [83752337553504, 57296211697720, 83786963902548, 88082067241048, 48500051304504, 79337109607520]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff6e461b
  | 5, 0 => 0xf6561b01966cf63a965ff8fb883076ed6946ba645075020d2dd146e5
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8880888088808880888088808880888444400004444000044440000444400022000000220000002200000022000001010101010101010101010101010101088888888000000008888888800000004440000044400000444000004440000220022002200220022002200220022011111111111111110000000000000000
  | 0, 1 => 0x1111111110101010111111111010101000000000888888880000000088888888000444400004444000044440000444400000000000000022222222222222220110011001100110011001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xc36105614b05314a05936145364805367105365405
  | 6, 0, 0 => 0x361405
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
  | 0, 0 => 0x1fb3eff01e07c00003c336659003ff0001807c780f3dff8000
  | 0, 1 => 0x337ff9ffc00f8fe1f8000ffffc3f861
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb7eff55ea7d28553c736659957ff5355aa7d785f3dffd575
  | 0, 1 => 0x17bfffb6a800a8aa158000551543d061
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
  | 4, 0 => 0xf477b17d
  | 5, 0 => 0xe4e4511ddda2075ab29681240db77178
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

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

def isoMv_94 : List (Nat × Nat) := [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93

namespace S_95
def pairsG : List (Nat × Nat) := [(13, 77), (14, 30), (15, 31), (15, 79), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 88), (25, 89), (26, 30), (26, 90), (27, 31), (27, 91), (28, 30), (28, 92), (29, 31), (29, 93), (68, 84), (69, 77), (69, 85), (70, 86), (71, 79), (71, 87), (72, 88), (73, 77), (73, 89), (74, 90), (75, 79), (75, 91), (76, 77), (76, 92), (78, 79), (78, 94), (80, 84), (80, 88), (81, 85), (81, 89), (82, 86), (82, 90), (83, 87), (83, 91)]
def r1sG : List Nat := [13, 14, 15, 15, 20, 21, 22, 22, 23, 23, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 68, 69, 69, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 76, 78, 78, 80, 80, 81, 81, 82, 82, 83, 83]
def r2sG : List Nat := [77, 30, 31, 79, 84, 85, 30, 86, 31, 87, 88, 89, 30, 90, 31, 91, 30, 92, 31, 93, 84, 77, 85, 86, 79, 87, 88, 77, 89, 90, 79, 91, 77, 92, 79, 94, 84, 88, 85, 89, 86, 90, 87, 91]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [91565671143508, 91375817086040, 82579592912472, 89185454792276, 25354388198430, 29786996495390, 90254897797460, 78130137945165, 91582783902808, 82769713058893, 90259192698964, 83683399507540, 89358058084948]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 4 => 9
  | 5 => 38
  | 6 => 66
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbe7494c19babbf2b734568d96294bd6b5c70faa94bd8f1eb212c4ca713a0557d09febf0f
  | 5, 0 => 0xda339a79a82888559e336ebf8507d9bd7ceca26c7b04581a7ac1abfa79d5f9c17089db146da9aea45988b2a4594f1ec85417bf174ea6701f43d5b50c41f5707b3d8fc2883d80bffb3c3213b53787230836bfdd0e2d19792928870a9124c2955e233fe69a1bd7fda619693e1f14c8933e119594940bc589830a917ce10a62946909330b1d0869565607e037400310e8d701c9fae1015c59c6
  | 6, 0 => 0xce99a031ca612a65baaba8f4b9a2527ca8beb3d09b7b146c99809c419799932e83d52acc8214c6ed7fa5dd3b77e853b5755d2e147345504872f21ec06b7dc7d168b3f3bd668193a9667e8bdd5eaae2525da51c825b1680ff5988b2a4556cbada55526c5251b368b9518234744e5a15a94d024793497ebb46437bdd8a3ff00e5c3e11ed763a19465236bfdd0e35d291d2337f83453178bb00314287673113e9d4307215ee2b4d0e412a630b0e26e439a8232e4dfb20ec9bd02045feb6201bf7a01dd6fe441d317e9219d97745196cd320122a02340f7f6b930aee0a780a938c17092fefa807f1a7f90409fbe70395fce102ef5fc702c558b1017914a90007b398
  | 6, 1 => 0xd62ddf44d0550bda
  | 7, 0 => 0xfa27f0cbec0b32d9dc0183aab94a8c52abd398e1981c673a937eb99483d52acc7fb0708f4bba737539b48ded263adc0220ec9bd02045feb61a9ed4b00c971c4e0ab1a88408bdcc8708374284
  | 8, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0a0a000000000f0f0a0a0ff00ff0000000000cc00cc00ffffffff0000000000000000ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccffffa0a00000000000000000
  | 0, 1 => 0xff00000000000000ff000000f0f0a00000000000f0f0a000ff00aa0000000000cc008800eeeeaaaa00000000cccc0000ffff00000000000000000000f0f0f0f000000000f0f0f0f0ff00ee0000000000cc00cc00ffffaaaa0000000000000000
  | 0, 2 => 0xffffaaaa00000000eeeeaaaac0c0c0c000000000c0c0c0c0ffffaaaa00000000cccc8888ff00aa0000000000ff000000aaaaaaaa00000000888888880000000000000000ffffffffffff000000000000cccc0000f0f0a0a000000000f0f00000
  | 0, 3 => 0xffffffff00000000ccccccccf0f0f0f000000000c0c0c0c000ff00ff0000000000ff00ff0000ffff000000000000ffff0f0f0f0f000000003f3f3f3ffff0000000000000fff00000f000f00000000000f000f000aaaaaaaa00000000aaaaaaaa
  | 0, 4 => 0xff00ff000000000000000000ffffffff00000000cccc0000555555550000000055555555cccc000000000000cccc0000aaaaaaaa0000000000000000aa00aa000000000088008800ff00aa0000000000ff00aa00ffffaa0000000000ffffaa00
  | 0, 5 => 0xff00ff0000000000c000c0000f0f0f0f000000000f0f0f0fff00ff0000000000ff0000000000555500000000ffffffff333333330000000033333333f0f0f00000000000f0f0f000aa00aa0000000000aa00aa00ffff000000000000ff000000
  | 0, 6 => 0x550055000000000055005500333300000000000033330000ffffffff00000000ff00ff00cfcfcfcf00000000cfcfcfcffafaaaaa00000000fafaaaaacc00cc0000000000cc00cc00a0a0a0a000000000a0a0a0a0ffffaaaa00000000ffffaaaa
  | 0, 7 => 0x333333330000aaaa000000000000aaaaafafafaf00000000afafafaffff0fff00000000000000000cccc888800000000cccc8888ffffffff00000000cc00cc00ffffffff00000000ffff0000f0f0f0f000000000f000f000
  | 0, 8 => 0xffffcccc00000000ffffccccffccffcc00000000ffccffccfffff0f000000000fffff0f0eeeeeeee00000000eeeeeeeeccccffff00000000ccccffffffffaaaa00000000aaaaaaaafff0fff000000000fff0fff0aaaaaaaa00000000ffffffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x618884406288884064008b41e3808440e286844062860b40e2848840e18284406080804
  | 5, 0, 0 => 0x1c505441140074228b04500483833c6140201e280845001c18a3e2140073c60e845000c501382140070660d8450068c8130114003145c8845001c1862c1140070628a845001ca0a0211400314449845001c18a020140120e0c3015
  | 5, 0, 1 => 0xb4501302d40070628604500b03831405400314442235001c18602114007062958851e28098169d800f5404c045000c511521140281404c275001c19e261140031498c0b5001c1863e11400706792845001c18a0221400314905a35
  | 5, 0, 2 => 0x1c29e30114007067822351e08c81301180032278c045001c52f3011400706057085
  | 6, 0, 0 => 0x1da8a02613b00241c5013075800706d0c2e08c0038366280846063c50130105b800e0c53252118383046409808e0038304058846000c524307023000e0d08a0211838314058844ee018070628f846001c19f30b823000e0cf9e3011800706294ab08c001a81404c046
  | 6, 0, 1 => 0x1c18162b823000e0c5016e1180000e0c50110a0018a486020b600483831458c3000e280a53a118007062922908c003831461b046001c18a026043000e0c52b088d8007062993108c1c18a32042237001c18152b82300601c18a021180070604c2e08c003830278c046
  | 6, 0, 2 => 0x1c18a02f423000628b18381180120e0c51f30c009031404c1c6001c18a0261e3000e0c524088d80000e0c30108a018070629d846001c18a74602300720c501302d80300e0c53208c003837004c046001c1815c111b000e0c511301180300e0c52b08c0090706280a56
  | 6, 0, 3 => 0x1c18a030823000f04c813011800706292ab08c0038130b8e846001d68a02602300804838314058003147cc1c08c003831461f84600483831404c3071e28098089dc18f140809808e0018a0271f04600c038314044300601c18a48118003140529c08c003831498c046
  | 6, 0, 4 => 0x120e0c52430c00383150cc046
  | 7, 0, 0 => 0x241c18a02602387820c5013011c00706280a508d1c3831404c04700483831404c3390e0c5013011c3c6062809808f143831404c0470e0c54402602380601c18a021180070604c2e08cc03831404c047001c18a64602307063c5013011c007062808446c1c18a0260e847
  | 7, 0, 1 => 0x70628c813011c3831404c0416e003831404c046
  | 8, 0, 0 => 0x3831404c046
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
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
  | 0, 0 => 0xff0000ffff0000036f03fd00ffc00f00effffff0000000ffc0ffc0f000000f03f0f0ce380f3ceff003600000
  | 0, 1 => 0xffc00000000f03fd000d800f00cfc0db60f3c0ff00000000000f03ff03ff00cf800f00eff0db600000
  | 0, 2 => 0xff0db6cfbed00c038003ceff0db60f3cc000d80ffc00cc0db60c30c000000fffffff00000f3c0000036f03f0
  | 0, 3 => 0xffffff0f3ce00f03f003ceff003f003f000ffff0000fff0fc0ffc31000000ffff000f000f000fcc0db6ccb2d
  | 0, 4 => 0xffc000000ffffff0f3c033f249334d2f000000f3c0cc0db600000000d800c00c000d80ffc0dff0d80ffffd
  | 0, 5 => 0xffc00000eff0fc00fc0000ffc0ffc0000f249fffff0f31c7f0c3100f000f03ff000d80cc80dff0000ffc00
  | 0, 6 => 0xf240334020f0000f0c30ffffffffc0fffcff80ffcecc0db6fcbfd00ce000f00e000036c032dff0db6ffffd
  | 0, 7 => 0xf0c31000db60000dff0ff6cff2d00ffff00000f00c300f3ccffffff0f00effffffffff000f03ff000f
  | 0, 8 => 0xffce38ffffef0fff8fffcffff03fffffffccfbecfbeff0ffff0f3cfff0db6ccb2d00fffffffffcc0db6fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffab6dffff655f4bff53ffaaffd2ffd4fffffffaaeb9aaffd2ffd4f55a02df53f6f0ce385f3ceffffffaaeb9
  | 0, 1 => 0xaaab40ffd4655f4bff53ffaaffd2ffd4ffcdfbedfbefffab6daaeb055f4bff53ffaaffd2ffd4fffffffaaeb9
  | 0, 2 => 0xfffffffffff50c438553cefffffffffffaaffd2ffd4fcc5db6ccb2d00000055146ffab6dffff655f4bff53ff
  | 0, 3 => 0xfffffffffff55f4bff53ff55002d002b000549200009aa0b400ac00ffab6dffff600f492f514fcc5db6ccb2d
  | 0, 4 => 0xaaffd2aac09fffffffffff33a249334d2f08a285f3c6cc5db688a29885d92cc90daaffd2ffd4ffffffffffff
  | 0, 5 => 0xaaffd2ffd4faa0b400ac00aaffd2ffd4f000000551460f31c7a0c3155f4bff53ff885d92cc90dffab6dffff6
  | 0, 6 => 0x22a240334420f2145a0c30ffffffffffffacf785ffceddfdbffdbffa0ce105f14e4454b6c432dfffffffffff
  | 0, 7 => 0x549200009ee5ff6cef2dffffffaaeb9f0ce385f3ceffffffffffffffffffffff55f4bff53ff
  | 0, 8 => 0xffef7dffffefafffafffcfffffffffffffcdfbedfbeff0deba5f3cfffffffeefbdfffffffffffcc5db6ddb6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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
  | 6 => 21
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xdc0183aab5bdb607a72086c0981c673a901bf64473da72516db588ec5fd5ebf555b9ec48525fead3482f42f8319143ef23fbb2f013f27ec21081a2b40e9cbaf50c971c4e0974d91a08bdcc8708320cda0285775d
  | 7, 0 => 0x91cea01a681b1772315bc645305b944b02700567
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0xc1351
  | 7, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 38 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 38 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 66 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 66 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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

namespace S_125
def pairsG : List (Nat × Nat) := [(13, 77), (20, 84), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 96), (33, 97), (36, 100), (37, 101), (40, 56), (40, 104), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (48, 112), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (64, 96), (65, 97), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (76, 77), (76, 92), (76, 108), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113)]
def r1sG : List Nat := [13, 20, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 37, 40, 40, 41, 41, 44, 44, 45, 45, 48, 48, 49, 49, 52, 52, 53, 53, 64, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 76, 76, 76, 80, 80, 80, 81, 81, 81]
def r2sG : List Nat := [77, 84, 85, 56, 88, 57, 89, 60, 92, 61, 93, 96, 97, 100, 101, 56, 104, 57, 105, 60, 108, 61, 109, 56, 112, 57, 113, 60, 116, 61, 117, 96, 97, 84, 100, 77, 85, 101, 88, 104, 77, 89, 105, 77, 92, 108, 84, 88, 112, 85, 89, 113]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [89358024398932, 76060067444833, 58400035070008, 58468552496184, 83752354658656, 89254207436897, 75991749255245, 76060067903588]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 18
  | 6 => 62
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc30b6aff024894be909c9b4c6d1b82e9fd9752f97dff332807e88977559d01974f11e636e17243b6cf79c66552a98c24a71794d3d90965220ac850b1dcd21e2129e54f409abec4c
  | 6, 0 => 0xfd5160f5f23c4207ef75c688e27314e4e04a872ddd22299ed7ca5fdacc8fa5d9c600064cc57e3c9cc568cf9fbdc46414bc8bd3f4b5cae217b0f9ce72ab643628a426f42ba418ba4da30470f39d952cbd9bbebfce959baac091a37d288da78dc28c700fe185f13fbb85629276837102257df7bdbe79b19fd678a78b397451403e731587a7731430b7721b09456ea831c66b6a8dd46478d9876422a2ec6377741262bf36f65b7df2155b719aa55ae2ed603b42634e3ab3b6093a24a2f538f7cefc34ca3c1f2e574ab92bfbe48727d1060b230fc9072253daa81fd7840e1b6ca02618c897a50fa4fddf0a89ffb0069306bb00cc62f90095fd5e
  | 7, 0 => 0xf36265a2f0619e8fd61221bdce189fc0cdd223a0cccb0285bcf88b7eab927ca7a916c3b2a3933c6a90b8d5e98b63455082fe925773bf584e7330ab097225d74b66f7d17c62c57de85588ceb151458ca54962669d459f7b6227f2bb88159f1e9e13fcf838
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80c080c080c080c080c080c080c080c003300330033003300330033003300330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3333333000000003333333300000000cccc0000cccc0000cccc0000cccc00033002200330022003300220033002200c0c08080c0c08080c0c08080c0c080833333333333333330000000000000000
  | 0, 1 => 0xc0c0c000c0c0c000c0c0c000c0c0c002222222222222222222222222222222200000000cccccccc00000000cccccccc0000000000000003333333333333333c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c33332222303020203333222230302020ccccccccc0c08080ccccccccc0c080833003300330033003300330033003300
  | 0, 2 => 0xcccccccc88888888cccccccc8888888b3333333333322220000000000000000c0c0c0c0c0c0c0c000000000000000033003300330022003300330033002200ccccccccc0c0c0c0ccccccccc0c0c0c003311330033113300331133003311330000cccc0000cccc0000cccc0000cccf3000000330000003300000033000000
  | 0, 3 => 0x88cc88cc88cc88cc88cc88cc88cc88cf3333333333333333300330033003300cc00cc00cc00cc0000000000000000033332222333322223333222233332222ccccccccc0c0c0c0cccccccc0000000222222222222222233333333333333330c0c0c0c0c0c0c0c00000000000000033330000333300003333000000000000
  | 0, 4 => 0xcc888888cc888888cc888888cc88888b3333333222222220000000000000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c33332222333322222222222222222222cc00c000cc00c000cc00c000cc00c0033333333333322223333333333332222cc00cc00cc00cc00cc000000cc0000000000000030303030000000003030303
  | 0, 5 => 0xcccc0000cccc0000cc000000cc0000033332222333322220000000000000000cc00cc0088008800cc00cc00880088033003300330033003300330000000000ccc00000ccc00000ccc00000ccc000000000000111111110000000011111111c0c0c0c0c0c0c0c0cccccccccccccccc0001111000011110000111100001111
  | 0, 6 => 0xcccccccccccc0000cccccccccccc00033303330333033303330333033303330cccccccccccccccccccccccc000000033333333330033003333333333003300ccccccccc0c0c0c000000000000000033333333333333333333000033330000cccc0000cccc000000000000000000033333300333333003333330033333300
  | 0, 7 => 0xccccccccccccccccc0c0c0c0c0c0c0c33333030333330303333303033333030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10350b01531030805108051014320134051032d2014c10320151022d1014440f38050c22cd01440c118053040c22d4428320052440c801440c7180510308501440c20405
  | 5, 0, 1 => 0x10320b59440c20155
  | 6, 0, 0 => 0x4c420e44063040c8395610384b380610320e80061032df180611c20b44065c40c8140610378b39d670320b34066c40c83806103386015631310320e66840c82c0610320e019611820b38065c40c80156
  | 6, 0, 1 => 0x10320ba0061039c82c063040cb386610320b0266103948380610320b90061038cb380610320b7c068840c82c0610839101560040c22c050c838d01563040c8385631710320b610338518065c40cb1806
  | 6, 0, 2 => 0x10322d2c06103b0b38061032022c0612b20b380611c0c8015610b3864406a440c838060cb386340611c0c22c060040c8040510320ba80610838544065c420b4406a4c10320e60c838534064c47032006
  | 6, 0, 3 => 0x30470320b668c10320b64c40ce180610320e033620b391340611c0cb180613220b3b1613040b3806108bcb380611c0c8140610320b02e630420b391611c0c8040630320b38d6
  | 7, 0, 0 => 0x1380c82ce01c40c840b38070040cb38601b710320b38070040c838501805c40c82c064c40c82ce01c40f620b380710320b39101f510320b38070040c838055840c82ce031710320b38075c04c40c8380600470320b01b410320b3807
  | 7, 0, 1 => 0x40de20b38071320c82ce01c01082ce440600320b38d0184c0320b380710320b38601cc10320b380700c10320b39840c8e4b3807
  | 8, 0, 0 => 0x10320b3806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e78606607fc03fff807806fc7c187879878000007ffff800fc0007f8007fe00700006607f90003878604787fffff80000000
  | 0, 1 => 0x380078780787e073966665665fffff800007ff000007fffffff0383e78786787000387fe65787000387fffff8703fc0007f87f9
  | 0, 2 => 0xe07397ffffe65fc739000000000383e0000000000700007f87f90383e7fffff87ff8ffff99f80603fff807ff80100000000007f8
  | 0, 3 => 0xfc73fffe67e67fffff807f87f903fc000000000fc7397fe657ff0383e7ffff800e07397ffffffffc7c180000000fc0007f800000
  | 0, 4 => 0xe0739666657fde0739000000000383e787867fffc7396666566503800007807f9fc7397fffffff03fc0000007f8fc7c180000078
  | 0, 5 => 0xfc000000007f8fc7390000000000700007f866103fc0007f800000000780007fe1f8c68000019a0383e7fffffff038c68019a800
  | 0, 6 => 0xfc0007ffffffe03ffe787fe7ffffffffffff80003fc07ffffff90383e00000000fffffff8007fefc00000000000fffc07fff87ff
  | 0, 7 => 0xffffff8786787ff83e7ff867ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2493e70606607b4037d5007806d86c187879878924a5fffffaa8fd2527faa87fe49f482aee87f92593a78684787fffffd5557d57
  | 0, 1 => 0x2791a78780787e0f39666656656db5a00000557000002aaa82a82793e78786787b5d3b7feed7afb7dbfffffffaf4bfc82aff87f9
  | 0, 2 => 0xf2fbdfffffeedfffffd5557d572793e505065074bfc82aff87f9b7dbfffffffafb60b7d511780602dad80557801492402aaa87f8
  | 0, 3 => 0xf4f3ff7667e67fffffffffffff4bfc800550551fdf7b7feed7ffb7dbfffffffafe0f396eeed6edd86c185051850fd2527faa87fe
  | 0, 4 => 0xe9f796eeed7fdf2fbdd5557c456fb7e7afae7fffdf7b776657774bb482afa87f9fffffffffffff4bfc82aff87f94824000000050
  | 0, 5 => 0xfd2527faa87fefdf7b5544555742f882aff86e94bfc82aff87f96d2527aaa87fe0d042000001122793e7afae7af0208480112800
  | 0, 6 => 0xff6f7fffffffe6fffe7affe7fffffffffffffffdbfedfffffff9b7dbfd5557d07ffffffffffffffd25255000556fffda7fff87ff
  | 0, 7 => 0xffffffd7d7fd7ffb7e7ffae7ff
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 9
  | 6 => 66
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc367617f04f6450de68cd3e6e99d7ee62bf36f6564a16e2547c790a4d4b0dc54098f1c1
  | 6, 0 => 0xe9b9e368e9b1ff7ee269e89cd7daa985d7801811d7432c41c54e5d6bc3e03a50c3c59946c067124bbff9652cbff01cf3be60291abd54db6ebcc574f4b598b56bb4cbf2f7b162c0c1aaf3836c9ff5a5989aceb855969d4bd6954d414492e15c969245cfde81c111387d9a8d127d6910797d33b5df7a9f80fe76eb40fe746d3b22721698876fd08d8f6f59a2026e867880668cf683663b838f62fb93fc515a0da64feaa6fa46e1023444bcb20b4406d36a4081c8533e8d54623cc3300e3c5dacc6345f24ad322b20f83178ef1d2c07dfb329605de02516073023d79c132034d4b71a3d0cf5172ef73612a98a230ea60ebf0c33af110b3484ef04958a0f037808f0
  | 6, 1 => 0xfa0dd59ef56a379c
  | 7, 0 => 0xfe062aa8f2c48082f0d71c25d19c27b9c3e03a50bdf27411b31c75feaa938d879b78a8689041d7e28bf79fb68b1f343287b8ef6b7f48a6dc68cbee9b5d899d495c54911350560ced3979f2f7328aca9e3012a4f72b929a811a9e14f319fc30e90fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2840400101010003840400061010004840400c1101000084040000001000000080041101001004000084101000000025041201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x311321110
  | 6, 0 => 0xa51db57166d9c2bb151551a698687654
  | 6, 1 => 0xcd7165d6686c1bd6bc81986595151a16
  | 6, 2 => 0xa1
  | 7, 0 => 0x6656616616656655666651616
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 62 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 62 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 30), (20, 84), (22, 30), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 96), (34, 98), (36, 100), (38, 102), (40, 56), (40, 104), (42, 58), (42, 106), (44, 60), (44, 108), (46, 62), (46, 110), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 98), (68, 84), (68, 100), (70, 86), (70, 102), (72, 88), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114)]
def r1sG : List Nat := [14, 20, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 34, 36, 38, 40, 40, 42, 42, 44, 44, 46, 46, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 68, 68, 70, 70, 72, 72, 74, 74, 76, 76, 78, 78, 80, 80, 80, 82, 82, 82]
def r2sG : List Nat := [30, 84, 30, 86, 56, 88, 30, 58, 90, 30, 60, 92, 96, 98, 100, 102, 56, 104, 58, 106, 60, 108, 62, 110, 56, 112, 58, 114, 60, 116, 62, 118, 96, 98, 84, 100, 86, 102, 88, 104, 90, 106, 92, 108, 94, 110, 84, 88, 112, 86, 90, 114]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [28820612076574, 83752337553504, 28786186278968, 90280650758228, 28923085217880, 28820612079672, 85959917451360, 85994610647124, 28786181431352, 30985208225848]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 22
  | 6 => 76
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x98580cea
  | 5, 0 => 0xf405eed7dcdd7f70db784c42d3992e10b8fd33bbb3084a2baaa3c313a6075bda9a22bb808f4e7cec899b6d5088f019a875a116a452396863405cb6cb394d25a12e8c652a22cc99f72002c18e175ad2bb0b5e66ac0a3ef762
  | 6, 0 => 0xd7e49649d7dcbb9cd53f521ed2f2f7e6d13923f7ccbbaca8c5920f95c4dc8e76c47512ebc07f4ae2bfe59930becd9765b07a5041affe837bad722658abe7c392a91deb29a7c69533a757f69ba419e321a408a560a13eccf79482782b9406effe8ca359f988224fa486a2d2a28091dd527ebd19ab7a337a0e796298327541fa4072d879517220ee19721a0e6b62e1810160b214fe5de930955204903b4f3ab7d247d0e34d4683e52e437cc8c93a9f44d439a791d535b0a3a631a0173131349e7b2f2285752d59dd0c2cc3c19829f9e92f2863fb7d27436743233de51b20b6c2f51e7f40b41b5ec6e9149880960e0255b20b71c0cb089e33210618b0d3052925b2
  | 6, 1 => 0xfdfd1678fb8257c8f8bc6304f8b87f5ff76ec4ddf61df846f1baf8f2f14685faeed5a2e6ec173d00e20582fbd935c62e
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66c9dcc0d1c4b9451aade52d54a6db65159f0900429eb586be9ea5623e989b57019629d1cc77c76deb74fd9582743552236b3ea21163fab46e635d6ed1606222844900c2cb45cf79b54121a499407e183834e3af232cdfff6117d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a141400001414000014140000141400002222222222222222222222222222222200000000555555550000000055555555aaaaaaaaa0a00000aaaaaaaaa0a0000155555555111111115555555511111112a8000002a8000002a8000002a80000055555555555555550000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa00008888000155555555414141411111111101010102a802a802a802a802a802a802a802a8050505050505050504040404040404040aaaa0000aaaa0000888800008888000155555554000000015555555400000002aaa80002aaa80002aaa80002aaa800055005500550055005500550044004400
  | 0, 2 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaab41414001414140014141400141414002aaaaaaaa82828282aaaaaaaa0202020005500550055005500550055005500550000aaaa0000aaaa0000aaaa0000aaab55555555555400000000000000000002aaa8000282800002aaa80002828000050505050505000005050505050500000
  | 0, 3 => 0x8888aaaa8888aaaa8888aaaa8888aaab540155555401555554015555540155568282aaaa8282aaaa8282aaaa8282aaad5555555555555555555555544444444000000000a0a0a0a000000000a0a0a0b014101410141014101410141014101400000000000000002aaaaaaaaaaaaaaad5555555555555554444444444444444
  | 0, 4 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a154015401100110015401540110011002aaa8000222200002aaa800022220000000000001111111100000000111111110a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b55400001554000015540000155400002aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500000000000000000000
  | 0, 5 => 0xaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a154015401540000015401540154000000282800002828000028280000282800055445544554455444444444444444444aaaaaa00aaaaaa00aaaaaa00aaaaaa0154014001540140015401400154014002aaaaaaaaaaaaaaaaa802a802a802a8055005500550055000000000000000000
  | 0, 6 => 0xaaaa8888aaaa8888888888888888888954015401540154015400000154000002aaaaaaaaaaa80002aaaaaaaaaaa800044554455445544554455445544554455aaaa0000aaaa0000aa000000aa000000015400000154000001540000015400000000000000000000888888888888888d5005500550055004400440044004400
  | 0, 7 => 0x55555555550055005555555555005500aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa155554141555541415555414155554142aaaaaaaaaaaaaaaaaaaaaaa8000000055555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0x54a24d014a24c500528d313014a04715250c224d014a44114052814050143281140508a046014a3cd1c0528934e014934c100528904c014a0472c0528920701411851005
  | 5, 0, 1 => 0x64a24d314a25a500564a046154a0466005286157014a0561405
  | 6, 0, 0 => 0x64a2471546289347900624d16310062890458c062a234714062891d8500664a34715362a134716062893477c0628d1d84c06289787140608a2411c0628d7454c062893472c0670a24d1c062893456c06
  | 6, 0, 1 => 0x28d1854c06289347b0062ab047140608a24d8c06289a871406247154100634715310062811c54c06289a4716869ca24550060ca24d14069ca3454c062893661c0628994d1c0608a24d180628935d1406
  | 6, 0, 2 => 0x64a2411c56289345b40600a046140528d1634c0624d1d810062890476006667289345608a24750069ca24d600608a3474c062891c55c062893471526289185500628944d1406289358300664a24d1d86
  | 6, 0, 3 => 0x2411c510062891f450062871544c0628dcc714062891c5c80664a24d1856289347c4062893466006289347c0069ca241140600a24d300528936f1406289b87140628916350062811c502066493471446
  | 6, 0, 4 => 0x64a24d163624d185100628d1df4c062890461406289347dc062893588c06289347d006289d87140629e1c54c06d4a0471406642289347628d0461406
  | 7, 0, 0 => 0xa24d18501a7289347140700934714401802890471406289ecd1c501ca24d1c502872a124d1c501caac93471407027289345018064a24d1c562ba24d1c501c0289347600628934715301f9289347140728934715401ca24de071407
  | 7, 0, 1 => 0xa247154018028d1c54c06d4a24d1c501c02893458c0664a24d1c501c008a24d1c062893411c501ca269347140728934714081fc2893471407
  | 8, 0, 0 => 0x2893471406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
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
  | 0, 0 => 0x3c3cf0f0ce0f00000f0000e0ee3332cccca1cdfffff00000fff00000fffffe0ee3332fffff1cd0000000000ff0fffff00000000
  | 0, 1 => 0xfc000ff0001cc03c3ccccca00d03fc000ff0ff103c3cc0c0800dfc000cc0001cc00000fffff000fc000ff000ffe03fc000ff01c1
  | 0, 2 => 0xffffffffff00f03c00f0f00e0f03c3cfffff00dfc03fff00f00e03fff00fff001fc0000000000000000ff000e0e00000f0f0ce0e
  | 0, 3 => 0xe3fffccfff1cd03fff00fffff103ffff0fffe0fffffffffff1cdfc3c3000001f00303cf0c0c00f00000fffffffffffffcccca1cd
  | 0, 4 => 0x3c3cfffffe0f0330000ff01c1e0000ff0001cc1cccd00000e32fc3c30f0f31f000000f0000ffefffffff000ffefc00000000000
  | 0, 5 => 0x3ffcf0f0ce0f0000000ff0ff0fc0000f0001f0e3ff2cccca1cdfffc0ffff0fff03c0000f00ff1fffff00ff0ff103fc000000000
  | 0, 6 => 0xff332cccca1cd03fc000000ff0fc000fffffffeff33fffccf1cffc00000000ff0fc000ff00000e0000033335e3203fc000cc01c1
  | 0, 7 => 0x3fc0fffffff103ffcf0ffcfffffc3cfff0cfffffffffffff000ffffff0f0ce0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x27c3cf0f0ce4f25414f0500e4fe3332cccca3cd6d55400000b6fb7ebffffffedff3bbbfffff7dd4954055550ff5fffffaaaaf92a
  | 0, 1 => 0xfd554ff550fffb7ebfeeeefacf4bfc055ff0ff527c3ce0e0ca4ffd554ee440bef92aabfffff490fd554ff550fff4bfc055ff0ff5
  | 0, 2 => 0xb6abfaaaaf00a27c14f0f00e4fb7ebffffffedfb403faa00f00a02aab00aaf000fffffaaaaf92ab5414ff550edf27c3cf0f0ce4f
  | 0, 3 => 0xe3bbbcceef3cd4bfeb55fffff527ebff0fafe4ffffffffffffff48140000001202703ce0c0c24f00000555506d5fffffeeeefbef
  | 0, 4 => 0xb7ebffffffedf43b8055ff07d5f1110ff5507dd0c44400000822d83c30f0f31b06d554f5550fffffffffffffffffd554aa00092a
  | 0, 5 => 0x6fffcf0facf6f4bfc055ff0ff5d81400f0501b0ebff2cceeabedfffd4ffff0fff4bd4055f50ff5fffffffffffff4bfc000aa0920
  | 0, 6 => 0xff776eeccabef4bfc055ff0ff5ffffffffffffff733feeccf3cffd554ff550fffb4014aa00000a00000111104104bfc044ee0be5
  | 0, 7 => 0xdbfebfffffff56fffcf5ffcfffffd7cfff5cfffffffffffffdbaffffffafaff6f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 4 => 1
  | 5 => 14
  | 6 => 71
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb4ccc677
  | 5, 0 => 0xf6bbbcc6de18c300dbe03eb9d3661617c3ac09e0afc49d1ba61026dd930c761765ec214034413c511668816111b368a20a5dbef5032d38d3
  | 6, 0 => 0xe399ed5fdd1fa5e3d3864eabd0d2d7bacf72ad4acf097fc5cd239f1fc349234bc0e5ddb8b9965a73b82a80b4b8114d91b6213bcdb4ef6a46ae5a0ed7adb1ba19ac45e05aa44baa9197485f95941b81309151a8c78eac80a88d5c9d228870eb768329b9df7cb635c97829dace753dfea770b5af5c6a12ba9467d0031b672c3e1666e4770a6554d6105e2e1a3a572f81a651a4320145a37942427ffe9d3f58c65f38ed4b97365b989034efbed1345918ca33afad743391c0273225e6682c0bc92f29bc494728dd5a3c24ddc6891f376cbd1ef64d291d8a736a1c041e2e17564313154a00fa14e06d2410cc2e1b0b71a2b907abe1c70794ed70062913b10114de3f
  | 6, 1 => 0xfba11f5bfb95f3c1f966e2b4f5ad4878e6d7f8b1e630d416e40e2048
  | 7, 0 => 0xffa47019d37497c9d208be0ace630649ce5d6c26caad8994be7047f6afb03a38a95904f991edaff88ed503768a8e202883f0f7ea7d93125060b05f565f44859744996c483b20f4e1313480692faee1db2ebb9d3527880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x41101000084040084101003044040006101000384040000001000284040080101000484040000002941048040000000842008040040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x22101320121201
  | 6, 0 => 0x25762284d9928cc88842bb8a98476554
  | 6, 1 => 0x208cb2644aa546477289c82d4b2b8a58
  | 6, 2 => 0x2e429dc
  | 7, 0 => 0x2882848444848288888882888
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 22 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 22 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(13, 77), (14, 30), (15, 31), (15, 79), (20, 84), (21, 85), (22, 30), (22, 86), (23, 31), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 101), (38, 102), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 56), (48, 112), (49, 57), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (64, 96), (65, 97), (66, 98), (67, 99), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 77), (76, 92), (76, 108), (78, 79), (78, 94), (78, 110), (80, 84), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115)]
def r1sG : List Nat := [13, 14, 15, 15, 20, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 40, 41, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 51, 51, 52, 52, 53, 53, 54, 54, 55, 55, 64, 65, 66, 67, 68, 68, 69, 69, 69, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 75, 75, 75, 76, 76, 76, 78, 78, 78, 80, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83]
def r2sG : List Nat := [77, 30, 31, 79, 84, 85, 30, 86, 31, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 96, 97, 98, 99, 100, 101, 102, 103, 56, 104, 57, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 56, 112, 57, 113, 58, 114, 59, 115, 60, 116, 61, 117, 62, 118, 63, 119, 96, 97, 98, 99, 84, 100, 77, 85, 101, 86, 102, 79, 87, 103, 88, 104, 77, 89, 105, 90, 106, 79, 91, 107, 77, 92, 108, 79, 94, 110, 84, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [82648514443360, 91565671143508, 58399866708536, 29924435448862, 85959967586656, 78268115476557, 29889988026424, 91384474130516, 82580129790040, 85959967062368, 77198201010528, 80440901384800, 91496180365424, 91496143280212, 82580126720088, 56260972860472, 29924435451960, 49603774145080, 78302340997204, 82648547277920, 81544707914080, 29924233404728]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 177
  | 7 => 520
  | 8 => 265
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe0911607d1862952caae8e73bbc08e38adf456b66b0d60fd560af98c1655d8a70f7e3dc80027db3e
  | 6, 0 => 0x5d09fde35c0c814d5bdf13d55aa162695a0b9ab1591270ca58a8cfb657d69f47568e4fa556654e8f565162f8546cde845426508b54012b115385136a52edb1615083e0054e7f58e24a722e714a5de5d848401b4546435e3c427ad24d3f1d5d3d3de1867a3da28bd63d552bb13af0f2c93a55e29c39c05bfd393cb7cb3701c37136cfb70534e3dcaf33430b903114d51630209fd52cdcea402c6b70b12b69e8c529b05f1427ec9db926817ed5242c30bd2165b4d41d1310e81c4a57c31975e40f19636c61191bcf3417cacb7a15a44dab13fd840713d920611227029f11bea0500e5aeeb90bb430b00afd79a909925fae082eaf3d06e8a88604f345a801907279
  | 6, 1 => 0xb96108cfb91b2828b795d588b6bfe25eb5c54178b42d01a9b392fbc5b074a7d3ae1a5dd9a9d7a3f5a801e1eca4597baea351d6e1a2993d11a035da689e9e5d599d8f49669d1b0b699cb9d8e59b96d7d39b21124d9a92203f997d251b9837d6459476ea139260f886925612df91ce773f8ffef7698d5e49748cf978fa8c01536a8a3b499b8846341f85b60a3884cc852584bf385582723b2b816a23fc7ff3c7527f9096ca7b48b2357a3faa9b79c3d2ce79c0850c777350e4776d14977733e112755f9ba972ddb3b57039981a6aef9a996a4a04436a188c0869ab5da4694aae84687e96866829a40c650f451363b3c6506375c9ce6152092d5fbd98f75f89cc59
  | 6, 2 => 0xfefe2cf3fe138547fe123bd9fcef3ac7fc4c8bf6fae86eb6f8bd06acf5ee9596f5d78a13f4f17d0ff2c731c9f1b55c88f00c4d29f00641c6edbfa262ecc10123eb544d78eae63772eadfc5f2e86049dbe768ec66e71c62a2e704dad0e5ecfd0be4fbeba0e1adce11e0bac4b9dff2aeb5df61cf94da12ad4cd7ddda9cd3e1b467d2dfd360d1af2cfad12d4ba0d00b6d0acd57534acad52075c9439cb4c933d22bc675f673c487d74cc4718917c20d7f6dc10939d3c0ea7e5bc02136febbe65e32b9f81189
  | 7, 0 => 0x1bce40da1baa94c31ae8699019fed26a19f6988819a7c30b1946ae2319011df91823ad1117f36915174d79111749f11a162a77ff1626f00815eb03f415e7beba15c9631715c215b0146ac20b13f3707213cca60e126d9114125e641911b8800811925abc10ffcc9c106f59aa1063ffc61043e4081023f01b0fe8f2f00f63c4990f51ff090f00ef090e9f10b40e6fa2b50e150fb00dc3bf030c4e8eca0c18f2de0c0f1ef80c0c0fe80b7defd80b35b8ad0aec1de60a6cb8d80a3974680891d3ec07dca6b807d0f2220760fc4406eb86ba06e6a5af0549c27204c8ed3704c274a20453a71604393750031c44c002d80ab902d6b59702225ac9020c792f01c0a2e7
  | 7, 1 => 0x393cb7cb37dc1a5135a094a8357a787a34f2d6df34b92a0c349c32e333aaa627336560ba3352c3963315346132bdc41632988ce531359af930e7574830c187482fa12ac32f6d5e252f53e0b12f4f3ae72f45eb3b2edb50ff2ec13e652e5863012e2e78a52e2c747f2e2bc1752d8fa4172d46e0c92d13142b2bf013192bba257a2b8d7b032b895bc02ae907422adb17f52a84f4352a5c92ff29ef2c7d2831dca6282aaa3b2757f5d6274a69cf274810c02671e171265d76572634f4c4251ff9a0250799662457c97323daaaca239e6b4b231151c222c9928a226f8be62239875a2116864820cf6a47204dcd232014f6c61de50b0d1d79596f1d63285b1bfface3
  | 7, 2 => 0x5f57bf115ece81bf5e7a70745e21f32a5e0f10115a91c5055a68c5775a10600559b0721d594cc6fd593190ac58fc3f3e585f81d55829c5eb5705487256bc9d1656a325ad56522feb563011c755999c04556ef3b354ff352254d6a6b0537e13f9533f520a52f90146522f72ed51d1fa475025c54b50145d9c4f2f8ef04e98e60c4c68bc324c37c6724be803844b526d134afd9c0d4a35a3c049c8cacf48a08456485b9b8f478b049c4776b23b47610da5472c79c244a32a5d435ae090434e2aa441c1df4a417fc0943eb2e1db3e43a00d3cc78af23cabcc2d3c766e513c018eec3bae26813b3596cf3b05962c3afaf7193af7f12a3ad32c653ab1f082398eef70
  | 7, 3 => 0x815f164480b9885780945194802f8b5e7e8f65687d58310d7c0960437bf7a0887be6b32d7bc7bc8f7b286e4b7b22aca079c76d9279c0691e7911f3f078bfda43787a557c7596029f7514684f74cdec9b74846fdc743d0d7a7321822a7318b35072bf3727718f5416713c407e70e76e8670dab2b3709b34bc70833a4e705a60a2703d20ac702172806f0d31046e93a4626e81ef256e6c0d696d79edae6c3955c36c27a52b6b5988376b12ba756b04a4196a5d6d8d6a59cd9d69c0783c68f9e0c36861f12767f50e07673ef01566e9484064e4a61b63face04637fdd1c62fa3f2962d50a1d624bcccb6236c44d6204a61d61b2090b60171ebd600c5bfc5fe28935
  | 7, 4 => 0xa257ab6aa1d567b1a192bec6a16d477ca11e80c99fd0e7a39f5f6e149f473ef19f3874cc9e0b91d79b6496b69b11dea19b0d9c679a3e7239997d567797202e2096ec295d9659883f962e593b94bff63093ff3e4593e5cbe9913fc5b29127c9dc90fc68cc90e847ba901e67d39004c8ca8fc3ac9c8ebddac68e441ff08d391bff8d3346fe8c4661908c0fcc978bbf66068b4ec28a8b4cafeb8b00c48f8a55d2268a4a0af689ccbaf588dc4f82884a06e7880cee8687ef607b87c77d8587bd0df2875cc5a78755710b86e9adc28698f62586909a6e868b433b856d995c83fff40483ad5b2583a36f5383134f6282e3420f8278271582649a2081d05a2781ab1ba0
  | 7, 5 => 0xbf6c937fbf08a825bf071140bef609d9be901873be7605d9bda3342ebd8f8998bcd3d575bcb499b3bc6486b8bc53f60abc464da1bbc3745abb424277bb3418a8bace1b3bbac357beb9d3c315b94cd0e8b9375b9fb84bc6d0b7d46b43b78e6097b6fcd834b6c19542b6a0808bb5f03dbbb5a4d64fb59682bdb54488cab525092eb50cda0bb4c80584b3a34628b2115aa0b1c24a7fb1b2d846b08b28f8b05ddf64b0420868b0040d53ade04cb2adbefb81ad3a037dad12c37eacc4bd5cac9d4b7eab1e6490aa7c9b1ba9be5ca7a999d69aa92d13a9a8621b0aa82b1c4ca7a34756a699e0a7a5702216a4d55030a3c54633a3676284a2feb719a2ccd645a2c6791c
  | 7, 6 => 0xe0e9f8b1e0a04c60dfdd4bbcdf8a22f0df56673fdf565032df3923bede4dad80de1622acdde397fcdd455094dc9f5b07dbbbd8b2da706628da222d67d9ec8cf9d9c529f5d8124109d8034276d7f90f4ad75e0c44d73a597fd739dc77d715d519d69cd7bbd600ba5dd5b7f70fd58d2b10d4e71ac7d4460690d39c51fed2b1965ad27dc9bcd275bea4d23315a7d2306997d1740445d15ac8aad0f9b3c2d0a2f2ecd045cd86cf19ba4bcf007eb0cefcf6b9ce183ed9cded8847cd955fcccbdc9702cb0790c2caf15b03c9b8d592c945605bc813aa97c7d6f5bac59b4121c4fbddbbc2aac395c244f79fc20d637fc1ef4465c1d7e97bc17e92afbfe9d392bf83f7c1
  | 7, 7 => 0xfb3a3182fa7ade33fa663212fa0eb0fffa0e9511f9f4b883f9dc8960f992519bf8aa079bf85107b4f7bb82e7f743ed7bf6ba9977f665e77af62d4713f4d3bca8f4c4b163f4ab13bdf4216b0bf40fc289f3a93316f3412ecff2affc07f295e96df264f621f239e115f22a0267f21b92b3f1b5788ff19ff405f0e7b5d2efd50b66efc75da9ef62260bef2bee39ef189e53edc8dd90ecf4ddb2ec63bf3bebfa5a3aeb4bb17aeb1cbbc8eb10593eeaf3ab7dea20f69bea0ba1aae9f0726be9c52779e8ff6100e8773174e7ce666ee7962871e693c195e5d3c32de5abbc3ae575d4bfe4fa7372e3e115d3e35afae6e35a96c8e2a5312be1db0a1ce1a2321ce13de105
  | 7, 8 => 0xffee293efd9c6aa0fd59d46cfd31deb4fcc07c0cfc821ce0fc4f027dfb97e877
  | 8, 0 => 0x485d335648262bfc47e83f4846a7880d462e36a14483c76c438943f441ee016441bedf3841579f7d40cb00524005044c3fb6052e3f6bf1183ea9d6383e8e344a3e70b6583c82caf53c1a0eb139a40a0839a231d33969f3d638b598033878e26b3842a06a379bce513758d8c1360b26313380ffa7326090e2322fe9df31b117212fed1c872d8fa4172b6edaf12b61d085299e18fb28e43b1e278bc274263c19f423c8f7f120ed85b020d53b2f20d44a151f233dd11d6cc1251d29cf891b5611741b3c369e1a19358c19cec221194af0fa191da0511884162217beeb92175364fb15ecdf7b13525e1410cf47f71063e3d80f6354fd0ea2ab780c3965cf00274461
  | 8, 1 => 0x8245fc6c80af1c647f1aac2e7ee6df907e29b6107e29734e7dc3de7e7dbe67387caee35a7be224367b71e4607b6994847b4f81ea79fe75a07845acd6781bbe88775fe21d7656ba3b7610422375ae762f7432ac4a73d6544573c806ee709007b36ce1db266be59fe46bc50eb06ba28d8669a020e9698745fb6921447668cac95767fe4364679d2e7c66a00faf661c891c65a3f96a65a071736589e6d0657e3cb16256236e5fe8db155ed814615e7a70745e46c38d5e39d9dc5e10b92b5dfdfb1f5d16d8ca5abc8ed05ab1743c5aa50f235a659f5157897d185627727b55b56957555817c9536d36bc4c976bcf4c39fd774bc883e84bb054c54b9cd32848812873
  | 8, 2 => 0xbe91cc00bdfb7090bd29a123bceb6dddbcd86f7ebc61b383bc25a7b5bc234ea6bbec2fc5bb73ec4ebb004d94baf6b536bac7e909ba7e2584ba6412eab91526ddb8a6039ab7f3667ab77b7096b7304f88b6e81122b6b87180b359fd8cb2eae545b1b9b89cb12b8a76b0a24d24adeac070ac65906aaba938e9aa913bfaa7a34756a69ea38aa693bdeea570bcdca5131d6fa2dc573ea2856c09a12276089e7fde839d5b548d9c702a6a9b272991980b978693ef512a92251e76913ca0a89073265d8f50254b8d0962348cf5db518bd5dd3d8a80765f8a4cadd08a4c21108a31c075890870db887fc317873abcfc86f6d09985d3cf8785618e77846c584a8379858d
  | 8, 3 => 0xf4eb2b32f10c4031eeeb9debee9ef714ee43f5cfee40ed3bedc89cd9ec06ed34eb6e52dfe7a23e5ee5d309aae5b3348ae548998ee48b24f7e3db6be9e37423f2e25122e0e05891e7e02ff8c6dff6d8e6df7e4a35df3590d5de1a2cf5dd836026dcdb46dbdc3c4b8bdbfc84aadb6181a4db194a79da3bba91d909a4cbd8bf007fd8a058a1d8233b4ed4e71ac7d4289873d422d79ed303e22ad2ffd68cd2ef3c3dd2e7ae7fd0a58c92cfe6e6c3cb56f0a8caa8a944ca4e20e1ca247a61c749d4ecc610d8dfc42f1e97c3b68ee5c39c7c4bc30c1d85c2938dd3c2797b39c25b793ec2054b3fc1905420c1162fb5c0b1d38bc068b8e9c01f313fbf45b7d7bf344d4b
  | 8, 4 => 0xff350b83fe9888c1fe120a71fbb7c077fba678c4fa551912f65a6128f5fca222f5d284e5
  | 9, 0 => 0xf4ea3e47dec9a6b6d54d50f2cd3d5fe9b777c4cfac905a35904481bd6992b6f74d8b8bdc3d421e4431caa44b2eaf12402a92cbe4227957f7158a5a4a1467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c00000ffff0000ffff0000ffff0000ffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00aa00ff00aa00ff00aa00ff00aa00f0f0a0a0f0f0a0a0c0c08080c0c08080ffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0000000000000000ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ffff000000ff000000ff000000ff000000f0f0f000f0f0f000c0c0c000c0c0c000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0f0e0e0f0f0e0e0c0c0c0c0c0c0c0c000ff55ff00ff55ff00ff55ff00ff55ff
  | 0, 2 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffffffffffff00ff00ff00ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ccccccccccccccccccccccccccccccccffff0000ffff0000cccc0000cccc0000ff00ff00ff00ff000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xccccffffccccffffccccffffccccffffff00ff55ff00ff55ff00ff55ff00ff55ffffffffffffffffccccccccccccccccf0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffaaaaffffaaaacccc8888cccc88880f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffff0000ffff0000ff000000ff000000ff00aa00ff00aa00ff00ff00ff00ff00
  | 0, 4 => 0xff00aa00ff00aa000000000000000000ffccffccffccffcccccccccccccccccc00000000000000003333333333333333f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0ffffff00ffffff00ffffff00ffffff0000ff00aa00ff00aa00ff00aa00ff00aaff00ff00ff00ff00ff00aa00ff00aa00f0f0a0a0f0f0a0a0e0e0a0a0e0e0a0a0
  | 0, 5 => 0xffccaa88ffccaa88cccc8888cccc8888ffff0000ffff00000000ffff0000fffffff0aaa0fff0aaa0fff0aaa0fff0aaa0f000f000f000f000f000f000f000f000ffff0000ffff0000ffcc0000ffcc0000aaaaaaaaaaaaaaaaffffffffffffffffff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffff00aa00ff00aa00
  | 0, 6 => 0xfff00000fff00000fff00000fff00000aaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff00ffff00ff00ff00ff00ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000ff00ff00ff00ff00ff00cc00ff00cc00ffffaaaaffffaaaaffffaaaaffffaaaa
  | 0, 7 => 0xf0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0ccccddddccccddddccccddddccccddddf00ff00ff00ff00ff00ff00ff00ff00ffff0faf0fff0faf0fff0faf0fff0faf0f000a000f000a000f000a000f000a000f0f00000f0f00000f0f00000f0f0000000ff0fff00ff0fff00ff0fff00ff0ffff0f0f000f0f0f000f0f0f000f0f0f000
  | 0, 8 => 0xfffaaaaafffaaaaafffaaaaafffaaaaaffaaaaaaffaaaaaacc888888cc888888ccffddffccffddffccffddffccffddfffffff0f0fffff0f0fffff0f0fffff0f0ffaaaaaaffaaaaaaffaaaaaaffaaaaaafcfcfcfcfcfcfcfcccccccccccccccccf0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 0, 9 => 0xffff0000ffff00000000000000000000000fffff000fffff000fffff000fffffff00aa00ff00aa00cc008800cc008800f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f000005555000055553333777733337777ffffaaaaffffaaaaeeeeaaaaeeeeaaaaff00f000ff00f000ff00f000ff00f000ffcceeccffcceecccccccccccccccccc
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f000a000f000a00000ffffff00ffffff00ffffff00fffffff0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0ccffccffccffccffccffccffccffccfffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffffffffffffffffffff0000ffff0000
  | 0, 11 => 0xf0f0fff0f0f0fff0f0f0fff0f0f0fffff00ff00ff00ff0000ff00ff00ff00fff0f0f000f0f0f000f000f000f000f000f0f0f000f0f0f000f0f00000f0f00000ffffeeeeffffeeeeccccccccccccccccfff00000fff00000ffc00000ffc00000ffffaaaaffffaaaa0000000000000000ffffff00ffffff00cccccc00cccccc00
  | 0, 12 => 0xff00fa00ff00fa00ff00fa00ff00fa00ff0000ffff0000ffff0000ffff0000ffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0af0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00ff00f000ff00f000ff00c000ff00c000ffffccccffffcccccccccccccccccccc
  | 0, 13 => 0x3300330033003300ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ff00aa00ff00aa00ff000000ff0000000000ffff0000ffffffff0000ffff000000005555000055550000555500005555f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5
  | 0, 14 => 0xccccffccccccffccccccffccccccffccfffff0f0fffff0f0ffffc0c0ffffc0c0ffffffff00000000ffffffff0000ffffccff0000ccff0000ccff0000ccff0000afaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafafff000000ff000000cc000000cc000000a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0
  | 0, 15 => 0xf000f000f000f000f000f000f000f0afafafafafafafaf0000000000000000ffffffffffffffffccffccffccffccffffcc0000ffcc0000cccc0000cccc0000ffffffaaffffffaaffffffaaffffffaafff0ffa0fff0ffa0fff0ffa0fff0ffa0ffffffffffffffffffffaaaaffffaaaafff00000fff00000ff000000ff000000
  | 1, 0 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffffaaaaffffaaaaffaaaaaaffaaaaaa0000ffff0000ffff3333ffff3333ffffaaffaaffaaffaaffaaaaaaaaaaaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fcfcf0000cfcf0000cfcf0000cfcf000000ff00ff00ff00ff00ffffff00fffffff0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 1 => 0xffffffffffffffffff000000ff000000cfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0afafaaaaafafaaaaafafaaaaafafaaaaf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaffffaaaafafaaaaafafaaaaa
  | 1, 2 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c0fff0ff00fff0ff00fff0ff00fff0ff00aaffaaaaaaffaaaaaaffaaaaaaffaaaaffffffffffffffffffffccccffffcccc000000000000000000ff00ff00ff00ffaf00af00af00af00af00af00af00af000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000
  | 1, 3 => 0xaaaaaaaaaaaaaaaaaaffaaffaaffaaffffffaaaaffffaaaaffffffffffffffff00ff00f000ff00f000ff00f000ff00f00000555500005555555555555555555500000000000000003333000033330000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ccccccccccccccccccccffffccccfffffffffafafffffafafffffafafffffafa
  | 1, 4 => 0xccccffffccccffffccccccccccccccccaaaaaaaaaaaaaaaaffaaffaaffaaffaaccffccffccffccffcccccccccccccccccf00cf00cf00cf00cf00cf00cf00cf00aaffaaffaaffaaff0000000000000000aaffaaffaaffaaffffffffffffffffffcccccfcfcccccfcfcccccfcfcccccfcfc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
  | 1, 5 => 0xcfcfcccccfcfcccccfcfcccccfcfccccccffffffccffffffccffffffccffffffccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafaf0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cfff0fff0fff0fff0ccc0ccc0ccc0ccc000555555005555550055555500555555
  | 1, 6 => 0xccccccffccccccffccccccffccccccfffffff000fffff000fffff000fffff00000ff00ff00ff00ff33ff33ff33ff33ffccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00aa00aa00aa00aa00ff00ff00ff00ff00aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 1, 7 => 0xccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fff00cc00ff00cc00cc00cc00cc00cc00aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 1, 8 => 0xffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c00000555500005555ffffffffffffffff00003333000033333333333333333333ff00f000ff00f000ff000000ff000000000055000000550000005500000055000000fff00000fff00000fff00000fff0
  | 1, 9 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0fffff0fff0fff0fff0ffc0ffc0ffc0ffc000ff00ff00ff00ffffffffffffffffff00330033003300333333333333333333fffffcfcfffffcfcccccccccccccccccffffaaffffffaaffffffaaffffffaafffffcfffcfffcfffcccccccccccccccccffff0000ffff0000ffffffffffffffff
  | 1, 10 => 0xaaaaaaaaaaaaaaaafafafafafafafafafafaaaaafafaaaaafafaaaaafafaaaaaccffccccccffccccccffccccccffccccffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcfcccfcccfcccfcccfcccfcccfcccfccffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa
  | 1, 11 => 0xf0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffccccffffccccffffffffff00ffffff00ff00ff00ff00ff00a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0fffffffffffffffffcfcfcfcfcfcfcfccc00ff00cc00ff00cc00ff00cc00ff00ffffaaaaffffaaaaff00aa00ff00aa0000005555000055550000000000000000
  | 1, 12 => 0xff00ff00ff00ff00ff00f000ff00f000ffffffffffffffffffccffccffccffcccccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0000000ff000000ff000000ff000000ffffff000fffff000fffff000fffff000f
  | 1, 13 => 0xffffffffff000000ffffffff00000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffff00ffffff000000000000000000ffffffccffffffccccccccccccccccccff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ff
  | 1, 14 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff00000000000000000f0f0f0f0f0f0f0fffffff00ffffff00ffff0000ffff00000000ffff0000ffffffffffffffffffff00ff00ff00ff00ff00ff000000ff0000fffffffffffffffff0f0a0a0f0f0a0a0ffccccccffcccccccccccccccccccccc000f000f000f000f000f000f000f000f
  | 1, 15 => 0xaafaaafaaafaaafaaafaaafaaafaaafacccfcccfcccfcccfcccfcccfcccfcccfc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0ffaaaaaaffaaaaaa000000000000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00aa00ff00aa00aa00aa00aa00aa000000ffff0000ffff00ffffff00ffffff
  | 2, 0 => 0xf0f00000f0f00000f0f00000f0f00000f0f0f0f0f0f0f0f0000000000000000ffff0000ffff0000f0f00000f0f00000fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00ff000000ff0000000000000000000000ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000
  | 2, 1 => 0xfffffffffffffffff000f000f000f000fffffffffffffffffff0fff0fff0fff0ff00ff00ff00ff00f000f000f000f000fffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000fffffffffffffffff0f00000f0f00000
  | 2, 2 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x8030103c00a0e0200c0e0150701006020328100601068014080c0582800a0401808120050200c0c080028100e0102801408020301400a040180802005
  | 6, 0, 0 => 0x1006071004800c0002008201f028018000401878281300300008030a0741a0060001006020e04c00c000701006070806d800040a04c1a050030001c0401808281360001006070a06c00c0007010060709869800040386428130030001c0401860201360001006020b85800c000200c2a14098458080c08048140008b8000803010400c006
  | 6, 0, 1 => 0x1006070a07c00c000200c5a2c09801800040181c3a01003000082b080a414006000a808030381800c000200c04101480180004018083a060030001c040181c281d60001006280804c4ec00070100e1409815800040181c28260030000803010404a006000100e191204c00c000208c1814098018000401850262200300008031085026006
  | 6, 0, 2 => 0x100e130d01400c000200c0c360680180004018d4201305300008031a018140060001006021984c00c000200c0432098018000401808201b00300008020c840260060001006071007400c000701006060503580004018c40c0a00300008300181c120060001006020986800c000200c0e10178018000401840260800300008070804c142e6
  | 6, 0, 3 => 0x10063f0503400c0007010041009815800040181c283e0030000803010404c0060001006020a07400c000200c7a13050018000403840360500300008031e0ec260060001004140981400c00020e8260a1c8018000e0200c04130b30001c04060e0260a6000106e070a04c00c000200c0e1d0d00180004018281e0d00300008030386c2c006
  | 6, 0, 4 => 0x1006020811400c000211c6e2c0980180004038503a050030000803010403e0060001006070811800c000200c204504001800042200874130030001c040181c140f60001006430381800c00000100607008014000401808204200300008032084c1a0060001006070310000c0000010060203001400040180820170030001c0401808201d6
  | 6, 0, 5 => 0x1058130513800c00020dc041009801800040180870130030000830018181a0060001006020813400c0002018140d02801800040192428130030001c040181c981360001006070d80400c000201c320605001800040181c204b0030000803039280c0060003808491d04c14c04018300c0a00045c000401808204800300008030a81814116
  | 6, 0, 6 => 0x1006070a04800c000200c28130400180004060e03a0a0030000830060e0260060001004130b01400c00070106003038198002a0701006070330001c0403818140560001070130515800c000201caa0a02801800040181c285400300008030114c26526000100602080f800c000208c1806050018000403944260a003000085003850264f6
  | 6, 0, 7 => 0x10061009828bcc0002030ba13050018000406170260a003000080303850b60060003808371604c14c00021680e0605001800040181c12002cb00008300181c1e006000100e0a0781400c000200c0e06001658000406040b00a0030000802080740a0060001006022b84c00c0007010061009821800040186020130030000803010742c006
  | 6, 0, 8 => 0x1006020804800c000200c0e130518d800041800c0e010030001c0401850260d60001062100902800c0002040260a31001800041800c0406003000080301040a80060001006610302800c00020dc0e060500180004248e83a0a0030000819080a4140060001060491d04c00c000214004100993d800040181c2860003000080c09828be006
  | 6, 0, 9 => 0x1006100e82000c000200c04102d801800040199c28130030000810098200a0060001006070101800c00021982013050018000401850a80d00300008070a07c0a0060001006130b02000c000200c0e1b03001800040181c0c650030000830038180a0060001006340a04c00c00020d0201205001800040180826640030000843060e026006
  | 6, 0, 10 => 0x1006100d83400c00020dc581d0500180004180dc5813003000085003818144f6000100607030d800c000200c0e1414801800040184c340d003000086b03840260a6000100607031a800c000200c04690980180004019240c0a0030000803038504a0060001006020818000c000200c046809801800040181c204d003000082b0381814006
  | 6, 0, 11 => 0x8033604026006
  | 7, 0, 0 => 0x100e103b8280a00700010060708074e400700010ec030381814007000100e19098282c007001d406070804c140070001006103a0281a0070001006070804ce6007000100653098281a527000100e10099c80a0070001006100a04c1a007000100602080e826007000100607081c414007000100615098282c11700038080303840e013700010060708028de00700010dc1009828da007
  | 7, 0, 1 => 0x100602080b0260070001060070c84026007000100607081283a007000380803038e0260a700010260a0b0340a007000100607081f0140070200c18100e8280011800010f6030104026007000100615080741411700010067a038502600700010f203010402600700010460301040260070001060030a84026117000100e780804c140070001060030384c34007000102a10098280a117
  | 7, 0, 2 => 0x100e33098280a007000380830018082013700010068009828fe0070001006070804c007e7000100e32098280a0070001006020804c001170001060030384036007000100607030280a00700010061d050581a00700038083703840260a7000106003098581a0070000008491d04c140060001060030105026007000100e190807414007000100607081f414007000100602080ec26007
  | 7, 0, 3 => 0x1060030f0402600700010061009a101a0070001006100982872007000380803038402813700010461009828ac007000106003080741a007000100607198741400700010460c098282c007000106003038cc260070001006830804c1400700010201d050340a0070001006071907414007000106010098340a007000106003038c826007000100607410282c0070001006100982902007
  | 7, 0, 4 => 0x1006020804c0059700010060709a2c2c007000380807098282c057000100607080f8d4007000100e8a09829120070001006860384026007000100607130282c00700010460c0807414007000104630060402600700010060744040260070001060030804c44007000380803438b0260a70001006020804c1a0070001060031084026007000110c070c84026007000100607080290a007
  | 7, 0, 5 => 0x100607298181400700010060709829220070001120070804c14007000a81c040384026057000106003038404c007000100e8f0804c144f7000106003038503a0070001006070823814007000100e10130280a0070003808030387414167000100607090181400700010a00303818140070001060070a04c0a00700234080303a30260a70003808300181c26167000a81c040181c26167
  | 7, 0, 6 => 0x106003038402e0070003808300181c201d700010060706018140070001006341904c140070001006371604c14007000000807030280a0060001006870381814007000a81c040181c201d7000108803010402600700010060701050260070001006070804d240070001006340804c14007000100e100b8280a0070003808070807414057000380830038402605700010061009834d4007
  | 7, 0, 7 => 0x8030804c10006000100615080a4140070001130030385026007000100607098580059700010600303840840070001006070825c14007000112c0c0804c1400700038080303808201370001006070816c005970001006070804d2a00700010a010098281a4f70001006070f8282c007000100e10210280a0070000008300181c0c00600011280708048140070001006100982926117
  | 7, 0, 8 => 0x2780803038402600700038080303840266a7000100607080740059700038080324840260a70003808030385026007000100610098293a0070001006070804d380070001006070a04cd40070200c0e0c0804c00598000100e10098140059700010060708029360070001006074d074140070001006070826414007000106003038403e0070001088071d07414007000108830038e826007
  | 7, 0, 9 => 0x8371604c14006000100e10538280a0070001006a60384026007000100610528281a00700010063c01040260070001006020804c00527000100607082901400700010060208050260070001006100983400a370028808030384026007000380803038402636700010460303818140070001006070828414007000100610090281a007000100e10500280a0070001006070804d3e007
  | 7, 0, 10 => 0x100607082b814007000100e10568280a00700010060709ab02c007000106003038e0260070001006070804d56007000102a190804c141170001060030104c2c0070001006070e82954007000100e38098280a007000100607082a414007000100613390581a0070001006020804c002770001006070804d50007000106e07098282c00700038080303840a80a70001006070302800117
  | 7, 0, 11 => 0x100e53098280a527000100e100a04c0a007000100e190804c140070001006151984c14117000106003010403a0070001060020804c0a00700038080303840240a7000100607030281a007000100607081dc14007000106e0708074140070003808b00181c20137000100607578282c007000104643060402600700010603703840260070001006020804c100070001006071c07414007
  | 7, 0, 12 => 0x10068716074140070003808030384ce4167000106003438b026007000a808030804c1a007000110e2c098280a0070000008030a04c1a0060001006103e8281a007000100610300281a0070001006072987414527000100607080503a007000100e191984c1400700010060708160140070001060030394c2652700038080303ac420137000100607081506c007000106003038407c007
  | 7, 0, 13 => 0x10060709829740070001006020804cd4007000100e1009829720070001006070804d70007000106003038742c007000100607082dc140070001006070820814007000116c0c0804c14007000100e1d050580a007000100607080296a007000100607082d014007000106007098580a0070001166100982964007000108803038181400700011300301040260070001006074d0284a007
  | 7, 0, 14 => 0x100e020804c0a007000100607080743600700010060c080a41400700010060708074ca007000100610030281a007000106007080740a0070001006105f8281a007000100e3a098297c0070001006070104c2c007000100607082f4140070001006070804d780070003808030104026007000100e0c1c04c1400700010a003038402659700010061508098141170001006070982976007
  | 7, 0, 15 => 0x1006073404cd4007000100607628741400700010060709858d400700010560708074140070031008030384026007000100649098282c0070001006070802986007000100607010403a0070001006070804d160070001006c20804c140070001006070804d82007000100617050581a007000100607030284a007000001c040181c28136000100e10098298000700038080303840c00a7
  | 7, 1, 0 => 0x1006076784c140070001006ce038181400700010061009a541a0070033408030a840260a70001006490807414007000100607098d82c007000106003248402600700010060708029980070001006070832c140070001194030384026007000109210098280a007000100607083241400700010060714818140070032008c703840260a70001006150385026007000118c071d04c14007
  | 7, 1, 1 => 0x1006020804c2c007000100e10098d80a00700010201f050340a00700010060708354140070001018101c04c140070001006070a04c004f700010a00708180144f70001006470384026007000380803038400c0a700010060708074d400700011a8070804c140070001006070804da60070001006076904c1400700010a007098282c4f7000100607688282c0070001006070804da0007
  | 7, 1, 2 => 0x3808031a040260a700010600303840a8007000100e491d04c14007000100e106d0280a007000100e102a0280a0070001006076c840260070001006070804c00d8700010a00708074144f700010f20303840265970003808030385c1416700010062d038402600700010605003840264f7000100607080746c00700038080303b5c201370001006072a0282c0070001006d60804c1a007
  | 7, 1, 3 => 0x8030384c340060003808070807c1405700010600303840240070001006070a04c0a0070001060030804c10007000100610148281a00700010061d030281a0070001006430804c1a007000100e10090280a0070001006070829c1400700010061009b701a0070001006076d818140070003808030804c6c0d7000100610099001a007000100607090282c007000100610050941a007
  | 7, 1, 4 => 0x2781c040181c201370000008030384036006000100610099c81a00700011c0070804c1400700010a0340804c144f700000080301050260060001006076f87414007000106e070804c140070001032100982800117000100e106f0280a00700011ba0c0804c140070001060030384cc8007000112803038181400700038080303b5820137000100607081944a00700038080308150140d7
  | 7, 1, 5 => 0x3808032181c2013700010a00708048140070001006102a0d81a007000103210098281a00700010460c1c04c14007000100607081d014007000100607082bc140070001006077104c140070001006070e9c82c0070003808030384026407000001c0401808201360001006070804d58007000100607099cc2c0070003808030381814007000100e13390580a00700010181009829c2007
  | 7, 1, 6 => 0x3ac080375040260a700010600303840b60070001006070804c002770001006e90804c14007000100632098281a007003a006070804c14007000100607300282c0070001006e70804c1400700010a00303850260070001006e603818140070001006070839414007000100615010402600700010061009829c8e3700038080303840520a70003808035301c20137000380803038740c0a7
  | 7, 1, 7 => 0x1006020804c004f700010060706050260070001006070804c100070200c0e1009028001180000008070a04c0a0060001006870385026007000106003039a026007000100e10300280a007000100e0c0804814007000100607083b82600700010060709858007e70001018100982800ed7000100607083b014007000a808030384c2c0070001006072985026007000100633098281a007
  | 7, 1, 8 => 0x1006070e8281e0070001006077905026007000100607083c414007000380803098282c0d70001006070804d080070003808070c840260a700010681009828004f7000a80803038403a007000106003039a42600700010a0070804c804f7000000803038503a00600010062c09829e0007003bc06070804c14007000a808070804c0a00700010600303840c00070003808030384026727
  | 7, 1, 9 => 0x38080308074140d700010061009829e6007000106e071604c140070001006310807414007000106003038400c00700038083001840260d7000380803038cc260a7000100607470282c007000a81c0401840260d7000100e10030280a007000380810098281a057000380803038c8260a7000108e37038402600700010060c1c04c14007000100610130281a0070001060030a04c1a007
  | 7, 1, 10 => 0x10060709829ec5270001060030385c2c007000100610210281a00700010f603038502600700010f20303850260070001194030804c1a00700011ea0c0804c14007000104603038502600700010060709a482c007000100634098282c007000100e17050580a0070001006020804c0a0070001006490804c14007000000803030281a006003d0085003840260a70001006100b8281a007
  | 7, 1, 11 => 0x100e1f050580a00700010061009834005970001020131b0340a00700010061e0804cd400700010060708344140070001006106a8281a00700010063408074140070001006070a04c001170001060031a040260070001006100f8281a0070001006077b84c1400700010883a098281a007000106810098280a00700010068f0804c141170001006131b0581a00700038082306040260a7
  | 7, 1, 12 => 0x1060070807c0a007000380803038402e0a7000100ed60804c0a007000102054050340a0070001006070836814007000100e1009829f64f70001006070804df4007000100e10098289c0070001006070804df20070001060030387026007000380803038404c0a70001006100e8d81a007000100e1009829f0007000100654050581a0070003808300181c2813700010a0071904c144f7
  | 7, 1, 13 => 0x1006107e8281a00700010060229840260070001006070804c00fc7000100607099002c00700038080303840840a70000008030104c2c0060001060033384026007000100607050942c0070001006076b0403a00700010a003010402600700000080c1c04c140060001006c61604c140070001006070812824007000001c040181c0c0a6000106003081501a0070001006070a04c1a007
  | 7, 1, 14 => 0x1006070804c00a37000100607148282c0070001006430384c2c007000106003038404a007000380803038403e0a70001006491d04c140070000008020804c0a0060001006870104026007000380844038e8260a7000100607520282c00700010060708180800070001006150381814007000100e10050940a007000100607083f8140070001006070a04c005970001160030384026007
  | 7, 1, 15 => 0x106e10098281a007000110e371604c14007000100e10148280a0070001088491d04c140070001088030385026007000100e1d030280a0070001086070804c0a00700010061009bfc1a007000100638098281a00700010060708074800070001006070829414007000100607083781400700010060758840260070003808030384026597000000803010403a006000100e10099000a007
  | 7, 2, 0 => 0x803038281e006000100e100982a03007000100643038403a007000100628010402600700010600303840520070001006e6080a414007000106003038740c00700010060703028004f7
  | 8, 0, 0 => 0x200c0e100e82800528020c006070804c005280201d1410098280a0080200c0e800804c140080200c0e100982a02008020c0060708050260080201c201305014005280200c0e100e8a4140080701006070804c14168000a8080303840260070200c0e1009829f6008000000803038502600600010060708180140070200c0e100e8284a0080214006071904c140080200c2013050581a008
  | 8, 0, 1 => 0x200c0edb08074140080001006340804c140070200c0e10098280102864038080303840260a8022cc0e10098280a0080200c2a10098281a0080001006070b8282c007022d806070804c140080200c0e1009829c800800010060708018140074681006070804c140080003808030804c140d70200c0eea0804c140080200c2a1009828001180200c0e1009829e00080200c0e100f8280a008
  | 8, 0, 2 => 0x70100e10098280a0080200d0e071604c140080200c0e100982a0600802260600303840260080001006076b040260070001006102a0281a007070100607098282c008000100e100f8280a00702250060708074140080200c0e10098297c0080200c0e1009829ec00807010060708230260a80701006c703840260a80200c201305034004f8020c006070104026008000100610098d81a007
  | 8, 0, 3 => 0x7581006070804c140080701006070804c144f80200c0e1013028001180001006070804c800070200d8c070804c140080000008030104026006000100607080284a00707010060708074140080200c0e108284c140080200c0e190804c140080701060030384026008020c006070804cd400815038080303840260080200e08070804c1400807010061503840260a80200c0e100982800e38
  | 8, 0, 4 => 0x20c006070804c2c0080201c2013050580a0080200c0e490804c140080200c181009828001180001006150804c141170200c18101604c140080001006070804ce40070221c6e070804c140080200c0e8f0804c140080208c060c0804c140080201c20130501512008000100607080a4140070001006070e8181400700010064303840260070200dcc0708074140080200c2013050340a008
  | 8, 0, 5 => 0x1060030804c1a0070001006071984c140070200c0e1009829c20080200c1810098281a008000102013050340a0070001006071904c140070200d0e10098281a008021b806070804c140080200ca610098281a008000100613050581a0070200dba070804c14008000100e190804c140070701006070804c140580200c0e100e8282c008021400610098281a0086681006070804c14008
  | 8, 0, 6 => 0x200c2013053901a0080200c0e100982800ed80200c203a098281a0080003808030384c141670200c0e53098280052807010a00303840260a80200c0e130505a0e00800010460c0804c140070200d0010098281a0080211006071d04c140080208c06071c04c140080200c0e8a0804c140080201c201305015640080200c0e1305058010680001006100e8281a0070200c0e1009828da008
  | 8, 0, 7 => 0x200c202c098281a00800000080303818140060001006070805c14007000380803038403a0a70208c0610098281a0080200c0e108404c140080003808300181c201370200c2a07098282c008000a81c040181c2013707010060706040260a80200d66070804c140080003808070804c1405707010068703840260a80001006070809814007000106003038502600707010060729840260a8
  | 8, 0, 8 => 0x20c006070804c004f80001006070804c005970201c201305014004f8070100607080e8260a80200c6e070804c140080001006070807c140070200c0e1030028004f846838080303840260a80001088071d04c1400707010060775040260a80200c0e1305058004f80200c2a070807414008020c0061503840260080200c201305034001180001006070810814007020540e10098280a008
  | 8, 0, 9 => 0x701006070804c140d80200c0e100e8280a008020c006070804c0a0080001006071c04c140070242806070804c14008021400e1009828004f8021100610098281a0080200c0e1009828010980200c0e13050580a0080201c201305014010080701006070804c14118070100607080b0260a807010460303840260a80200c20130503400e38023d406070804c140080200c0e100e828004f8
  | 8, 0, 10 => 0x21400e10098280a0080243006070804c140080200c0e10098d81a0080200c0e53098282c00807010880303840260a80001006871604c140070200c0e340804c14008021400607098282c00875838080303840260a80001006072984c1452700010060708050260070200c0f0b0804c1400800010600301040260070200c0e1009829260080201c181009828004f8000106e070804c14007
  | 8, 0, 11 => 0x211006490804c140080001006070e8282c0070200c201305034005280201ca610098280a0080001060030384c2c0070200c201305034da0080200c0e100e8481400802140060708074140080200c0e1009828ac0080200c0e100982964008020c0a00303840260080200c0e0c098282c0080200c0e108684c14008000100e13050580a0070200d0e07098282c008021b80610098281a008
  | 8, 0, 12 => 0x106003038403a0070200c0e0c0807414008000100e100e8280a0070200d0e070807414008020c0060706040260080001060070804c0a007020c0068703840260080214006070804c144f86401006070804c140080200c0e1009900004f80200c0e1009828010680201c1810098280a0080200c0e5308074140080221c0e10098280a008020c0060729840260080200c0e102a0281a008
  | 8, 0, 13 => 0x200c201305034fe0080001006070804cd40070001006490804c140070214006340804c140080200c0e101d074140080208c0607098282c008020c00607080e8260080701006070804c145287a01006070804c140080201c203a098280a008020540e190804c140080200c0e100982a0e0080200e1c070804c1400800010060701040260070200d8e070804c140080201c2013054040a008
  | 8, 0, 14 => 0x20c006070804c001180200c0e1016074140080200c2a070804c141180201c2013050140011800010a0070804c144f7020c00607080b0260080001006070804c6c0070200c0e108784c140080201c202c098280a0080208c06070807414008021ec60030384026008021e4600303840260080208c600303840260080200c0e1305058001180200c2a071984c140080208c0e10098280a008
  | 8, 0, 15 => 0x20c006070804c0059800010060708048140070200c0e100e8281a0080200d2c070804c140080200c0e1009828010080201c18101d04c14008020c006070804c1a0080200c0e100e818140080201c2013050340a0080200c0f110804c1400800010060708150140070200c0e13050581a0080200c0e1009828011080200c0e130505a06008070100610098281a0080200c0e100e82800118
  | 8, 1, 0 => 0x211006070807414008000100607099c82c0070211060030384026008021100e10098280a0080244c06070804c140080200c860706040260080208c0e0c0804c14008021100607098282c0080244806070804c14008
  | 9, 0, 0 => 0x701006070804c140080200c0e1009828005280211006070804c140080200c0e10098281a0080200c0e1009828001180200c0e101604c140080208c06070804c140080200c0e101d04c14008000100607080741400700010600303840260070200c0e0c0804c14008000100e10098280a0070200d0e070804c140080200c0e530804c14008000100607098282c0070214006070804c14008
  | 9, 0, 1 => 0x200c0e10098280a0080200c0e1009828004f80200c2a070804c1400800038080303840260a7000100610098281a0070200c0e10098282c008
  | 10, 0, 0 => 0x1006070804c14007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 67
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
  | 0, 0 => 0xffff00000003fffc03fffc0f000fc00ffc3c003c003000003ce000fffffffc0003fffffc00000f00000000003fffffffffc000000fff00000003fffc000003fffff0000039c00000003333003fffc0d0000000e703c0030002000003ccffffffffffc0000000000000000
  | 0, 1 => 0xfff03ff003c3ffc3ffcfffffc3100000000003fffffffffffffffffff0000fffffffc0003fc0003f0000000000000000000003fffc00000fc000003c003c000000003cee38039ce72b33333332ab8e332d000e000ff03c003c003000003ceffffc63fffffffccccffc0003f2
  | 0, 2 => 0xfffe3fff83fc3ffc3ff3c0fffcefff03ff003c03fc03fc3c0ffc00ffffffffffc0003fffc03fffc0f0000000e703fc03300283f003fdfc0e3e0f833c3c3c3c3300fc3cefff00000003c3c00000000fc3c0000ffff00000000000000000000000fc00ffc3fc03fc03c3f003ff
  | 0, 3 => 0xfc0ffffffffc3c3fffffc0fc3cf000ffff18d40003fffd57fffc0ffffffffffffc3c3c3c3300fc3ce000fc00e703fc03fc0283f003fffff039ce72bc3c30302200fc3ccfffffff18fc03fccffd7c0ffc02fff000000000000000003fffc00000039c00000003fffc03fffc0f
  | 0, 4 => 0x39c00000000000000000000fc0fffff833c3c3c3c3300fc3ce000000000003c3c3c3ccff03c310000000e7033003300283f0032dfffffff0003fffffffc03fffffffff0000e72bfffc0002a80003f0000ffff00000003333003fffc0d0000000e703f0033002838003ed
  | 0, 5 => 0xfc0039ce023c3c30302200fc3ccfff000000000003fffffc00000f000039ce703fc03333283fffffd000fc0000000003fc0003f0000ffff00000003c3c0000003ffffc0e38039ce72bffffffffffffffff000ffff00000003c3c0000fc00effffffffffc0003333003fffc0d
  | 0, 6 => 0x3fc00000003fffff0fff039cffffffff3333ff8e33fdfff0000fffc0003fffc03fffc0f000ffff00000000000003fffc00000fc00ffc00003fc0003f0000f000fc00ffc3fc00000003f003f0000ffff00000003c3c003fffc0efff039ce72bffff3332abfffffd
  | 0, 7 => 0xfc00ffc3fc03c003c00003fefc0ffe3f8f7c3c3cfcf740fc3ceffffc00003c03fffc003ff0000f000ff9cffc3fc03ff33c3ffffff000000000000003300003f0000d00000000003fc00000003f003f0fff03fffffffffc03fffc0003f0000fc000003fc03fc0003f003ff
  | 0, 8 => 0xe38039ce72bff333332abfffffde38039ce72b03030302200fc30cfffffe3ffffffffcfcffc0fc3feffffc00ffc3fffffc03c3ffffffe38039ce72b33333332abffff2dfc0ffe0fff3c3c3c3c3300fc3ce0000000ffc3fc033003c3f003fdfff039ce72b33333332ab8e332d
  | 0, 9 => 0xfff000000000000000000000000ffffffffffc03fffffffc00000f000039c000000030300000fc00c0000000e703fc03fc03c3f003ff000fc6318d43c3cfcfddff03c33fff039ce72bf3f33332ab8ff3ed000fc0000000003fc0003fffc0ffc0e3fcf833c3c3c3c3300fc3ce
  | 0, 10 => 0xfc00ffc00003300003f0000dffffffffffffffffffffc0003ff000fc00ffc3c003fc03c00003cffffe3e0ffffffffc3c3fc0fc3feffffffffffffc03fc03c3f003ff000fc00ffc0000000000000000000003ff003ffc0003fc3ff003f0ffffffffffffffc000003fffff0
  | 0, 11 => 0xfff03fffffc03fc03fffc0ffc00000ffff0003fffc0003fc0003f0000fc0000000003fc0003f0000f000fc000003fc00000003f003f0fffe3fcff3bc3c3c3c3300fc3ce00000000003c000000003ffffc0fff039ce7280000000000000000fffffff0003c3c3c3c0000fc3ce
  | 0, 12 => 0xff9c00000003ff3003fffc0f0000000fffc00000003fffffc00e38039ce72b3f3f3f3eeffe3f3dfff039c002803fc0330280ffc00000fc00ffc003fc03fc3c0ffc00fffffff0003fffffffc000003ff000fc0000000003c00003fffc0efffe3e0f833c3c3c3c3300fc3ce
  | 0, 13 => 0x3c3c03f03c01fff0000fffffffc0003fffffff0fff00000003fffc0000000003f0000039c00000000000003fffc00000fffffffffffc000003fffff0000fc6318d40000cccd54000002000fc00ffc3fc03300283f003fd000fc63ffd7fc03fccfd7f003ff
  | 0, 14 => 0xfc0fffff833c3c3ffff300fc3cfffffc00ffc3ffffc00303fffffe00000000003fffffffffc00000ffff00000003fffc0000000fc3f0e3803ffe72b333333feab8fff2dfff03ffe73f33ff33febf8fff2d0000000000000000000000fc0000000000e703fc03fc03c3f003ff
  | 0, 15 => 0xffc3fc000003c00003f0fff03ffe73c0000000000000000fffffffffffffffc3c3fc0fc3fefc000000003c3c00000000fc3c0fffffffe72bfffffffeabffffff000ffffe703fc03fffe83fffffffffffffffffffff3332abfffffd000000000000000000003fffc00
  | 1, 0 => 0xffffffc3fc03ffffc3fffffffff039ce72b33333332abffff2d000fffffffc3c3ffffffff03c3ffff039cffff33333332ab8e332d000ffff003c0003fffc3ffffc0ffff00000003c3fc0000000fffc0fff0000fffffffffffffc0003ffffffc00fffffffffc03fff003ff
  | 1, 1 => 0xffffffffffc0000000003fffc00fffe3fff83fc3c3c3c3300fc3ce000fc00ffc3ffffffffffffffff00000000003fc03fc03c3f003fffff039ce72b33ff3332ab8fff2d000fffffffffc03fffffff003ff000fc00ffc00003fc03c000000ffff039ce72bff333332abfe33fd
  | 1, 2 => 0xffffc00ffc3c3c3c003000fc3ce000ffff0003fc03fffc03fffffffff039ce72bffff3332ab8e33fdfffffffffffffffc3c333fffffe00000000003fffc0003fc0003f000003ff0000000333fc038ffc0dfff03ff003c03fc0000000ffc00fff00000003fc00000003fffff0
  | 1, 3 => 0xe38039ce72bffff3333ff8e33fdfff039ce72bfffffffffffffffffff0000ffc3fffc0003c00003f0000fc6318d4cccccccd5471ccd2000000000003c3c000003f03c30000fc00ffc3fc3ffc3fcff03ffffc0e3e0f833c3c3fffffc0fc3cffffff9cffebffffff33ebffffff
  | 1, 4 => 0xfc0ffffffffc3c3c3c3300fc3cee38039ce72b3333fffeabffff2ffffe3e0ffffc3c3c3c3300fc3ce000e3ff00000003c3fc000ffc0efff039cfffc0000000000000000fff039cfffffffffffffffffffffc0e3fff83fc3c3c3ff3c0fc3ce000fc00ffc3c003fc03c00003cf
  | 1, 5 => 0xfffe3e0f833c3ffc3c3300fffceffffffffffffffffffffc0fc3fffc0ffe0fff3c3c3ffc3f00fc3cffff03ffe73f33333332ab8e332de3803ffe73f333333febf8e332dfff03ff003c03c003c0300fc000000ffffffc3c003c3c3000fc3ce1c7fc6318d4cccccccd540000d2
  | 1, 6 => 0xfc0e3e0ffffc3c3c3c3fc0fc3ceffffc000003fffffc0003fffffffff0000fffffffc3c3ffff03ff1fc0e3e0f833ffffc3c3fc0fc3fe000fffffffc0003fffffffffc0f000ffff00000003fffc0000000f000039c00000003fffc03fffc0fe38039ce72bffff3332abfffffd
  | 1, 7 => 0xfc0e3e0fff3ffc3c3c3f00fc3fe00003ff003c000003fc3c000000000e3e000000003c3c0000fc00ee38039cffff33333333ff8e332dfff03ff000003fc03fc000ffc00fff03ff003c000003fc000ffc00000fffffffc0003fffc0000000fe38039ce72b3333ffffff8e332f
  | 1, 8 => 0x3fffc000003fffff0000fc00ffc3fc03fc03c3ffffff000fc00ffc3fc03c00303f003fe000fc6318d7ffffffffffffffff0001c1f07cc3c3c3c3ccff03c31000fc0000000000000003fffc00000fc6300000000cccc00000002000ffffffc00003ffffc000000f
  | 1, 9 => 0xfc00fffffc03fc03fff003ff000ffffffc3c003ffff03ffffcffff0000ffffffffffffffffffff03f000007cc3c3c3c3ccff03c31fffffe0fff3c3c3c3c3300fc3cefff039cffffffff3333fffffffdfc0fffffff3c3c3c3c3300fc3cefff00000003ffffffffffffffff
  | 1, 10 => 0xe38039ce72bff33ff33ebfe33ffe38039ce72bff333332abfe33fdfffe3e0f833ffffc3c3300fc3fefff00000003fffc0003fffffff0fff039ce73f33ff3332bf8e332d000fc00ffc3fffffc03fff003fffc0e3fff833c3c3c3ff300fffcee38039ce72b33333332ab8e332d
  | 1, 11 => 0xfc00ffc3c003fc0303f003cffffffffffffc3c3fffffc0fc3cffffffff00000003fffc03fffc0f0000000ffc3fc033003c38003fdfffffffffffffc3ffc3f3ffc3ff000ffff00000003fffc000fc00ffff039ce7280003333003fffc0d000fc6318d40000000000000000
  | 1, 12 => 0xffff00000003fc0003fffc0ffffffffffffc3c3ffff33ffffcffc0e3e0f833c3ffc3ff3c0fffceffffffffffffffc0003fc0003f0fff0000fffc0000000000000000000fc00ffc3fc03fc03c3f003ff0000000fffc00000003fc000000fff0000003ffffc00003ffffff0
  | 1, 13 => 0x3fffffffffc000000fff039ce72bfc03300283f003fdfffffff00000000000000000000ffffffff833c3c3c3c3300fc3ce000ffff0003ffffffffffffffff000000000000003fffc03fffc0f000ffff00000003fffffffffc0f00000000003fffffffffc0003f0
  | 1, 14 => 0xfc00ffc3fc03fffffff003ff0000000000003fc03fc3c0ffc00fffffff0003fffc000003fffff0000fffffffffffffffffffffffffff0000fffffffc0000000003f0ffffffffffffc03300283f003fdfc0e3e0f833c3c3c3c3300fc3cefff0000003c03fc00003c000000
  | 1, 15 => 0xe38039cffebff333333eb8e33fdfffe3e0f83fc3ffc3c33c0fc3ce000e000ffc3fc03c003c00003fee38039ce7280000000000000000000000000000003fffffc00000fe38039ce72b33ff33febf8fff2d000039c000000033330038e300d000fffffffffffffffffc0003ff
  | 2, 0 => 0xfff0000000003fc0000000ffc00fff03ff003c0000000000000000fff00000003fc00000003f003f0000ffffffc00003fffc03fffc0f00003ff0000000003fc000ffc00000000000000000000000000000ffffffffffc0003fffffc00000f000fffffffc0000000000000000
  | 2, 1 => 0xffffffffffc0003fc0003f0000fffffffffffffc03ffffc3ffffff000ffff00000003fc0003f0000fffffffffffffffffc03c3ffffff000ffffffc3fc03fc03c3f003fffffffffffc3ffffffffc3ffffff000ffffffc00000000000000000ffffffffffffc00000003f003f0
  | 2, 2 => 0xffffc00ffc3fffc000003fffff0ffffffffffffffffffc03ffffffffffc00ffc3fc03fc03c3f003ffffffc00ffc00000000000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x492ffff21015557fffc03fffd4f249fc84ffc3e803e803c2d243ff000b6d6b5bc0002aaabfc000009924925294bffffffffffd249400fff49294a43fffd555403fffff64926fbd21015557777403fffd4f2496c84ef43e803600282d243ffffffffffffeaaaaaaabfe492ab9
  | 0, 1 => 0xdb6037b003c17fc17fc3d2dbc00000000000015555555401b6d546b6d0000defeaaa80003fc0002b0492492900015555555403fffd46249fc846b43e803e80002d243ffe38279ce72b33333332ab8e332d249ec84ff43e803e00382d243ffb6d9042defeaaa8888bfc0002b0
  | 0, 2 => 0xff6e3fbf83fc3ffc3ff3c9fffcedb6037b003c03fc03fc3c0dbc00fffffffffffffffffffffffffff2496c84ef43fc03740283f243fffc0e3e0f833c3c3c3c3309fc3cefff49294a43ebe9414002dfebf6492ffff21000002aaa802492809249fc84ffc3fc03fc03c3f243ff
  | 0, 3 => 0xfc0f7f6fdbfc3c3ebebfc9fc3cf492ffff31955557fffd57fffd4ffffffffffffebebebebfedfebff249fc84ef43fc03fc0283f243fffff6fbdef6bebeb6362aadfebffdb6937b10bc03fc8bfd7c0dbc00fff49294a43fffd555403fffff64926fbd21015557777403fffd4f
  | 0, 4 => 0x4926fbd21000002222002492809fd2fffff933c3c3ebeb32dfebcf0000000000014141414012014002496c84ef43fc03740283f243fffffffff6b43fffffffc03ffffffb6d0000ce6aaaa80002a80002b0492ffff21015557fffc03fffd4f2496c84ef43f803700283d243ff
  | 0, 5 => 0xfd26fbde923c3c3636222dfebcffff49294a42aaa8000002492ab06db6fbdef43fd57777683ffffff000fc8421015403fc0003f2414ffff49294a43fffd555403fffff6e38279ce72b77777776abbef76f492ffff21014143ebe802dfe94ffffffffffffffffffffffffffff
  | 0, 6 => 0x6db49294a43fd55555403fffff6f7d279cffffbbbb3333ff8e33bdb6d0000defffffd5557fdb6d7f6492ffff21015557fffc03fffd4f249fc84ffc3fc03fc03c3f243ff249fc84ffc3fc03fc03c3f243ff492ffff21015557fffc03fffd4ffff6fbdef6bffff7776abffffff
  | 0, 7 => 0x249fc84ffc3e803e803c2d243fffc0f3e2f8b7c3c3cbcb749fc3ce924fc84213d56abfc003ff2414f6dbffbdffc3fd57ff77c3ffffff0006c8421015403740003f2414f24948004a43fc01540003f243f6b6d0252defeaaa802abfc0002b0249fc846b43fc03fc0003f243ff
  | 0, 8 => 0xefb6fbdef6bff777776abffffffeba6fbde72b63636362aadfeb6ffedf3e2feffebebcbcbfc9fc3feffffdadffc3fffffd57c3ffffffeba6fbde72b77777776abffff6ffc9ffe4fff3ebc3ebc3f2dfc3ff2496c84ffc3fc037403c3f243fffff6fbdef6bbbbb3332abcf3bbd
  | 0, 9 => 0xfff49294a42aaa8000002492ab0924b6d6b5bc02aaaaabfc0000094926fbd21014143636002dfe94f2496c84ef43fc03740283f243ff0009042109414149c9d55201400fff6fbdef6bfbfb7372abdffbff492fdad21015557fd5403fffd4ffd2effdf933c3c3e3e332dfebcf
  | 0, 10 => 0x249fc84ffc3fc03fc03c3f243ffb6db6d6fffeaaaaaaabfc0002b9249fc84ffc3e803e803c2d243fffede3e0feffebebc3c3fc9fc3feffffffffffffeabfeabfffb6bff249fc84ffc2a802a803c24002b92494a524a7ffc0156a83ff243f6fffffffffffffffffffffffffff
  | 0, 11 => 0xdb6037b94bc03fc03fffc0dbc00492ffff21000002aaa802492809249fc846b43fc03fc0003f243ff249fc846b43fc03fc0003f243fffffeffdff7bebebe3e3badfebff6db49294a43fd55555403fffff6fff6fbdef6aaaaa2222aa492ab9fffffff6b43ebebebe802dfebff
  | 0, 12 => 0x492ffbd21015557ff7403fffd4f492492994bd55555557fffffd46e38279ce72b37373736abae372ddb60339002803fc0374280dbc00249fc84ffc2a956a957c24496b9b6db6d66b42aaaaaaa8000002b9492fdad21015557fd5403fffd4ffffebe9fa73ebebc3c332dfebfe
  | 0, 13 => 0x1414141401201400fff4929defffffd5557fffffff6b6d00004a42aaa80000000002b04926fbd21015557777403fffd4f000b6d6b5bd5557fffffdb6d54f000904210940000888954000000249fc84ffc3fc03fc03c3f243ff249fcc6ffd7fc03fc8bd7f243ff
  | 0, 14 => 0xfc0f7f6f933c3c3ebeb309fc3cfffffdadffc3fffffd57c3ffffff924925294bffffffffffd249400fed41204a43ebe94140009fc3f6eba27ffe72b337733feab8fbf2dfbe27ffe73f33ff33febf8fbf2d492492900014141414002dfe9462082484e7037403740283b2436f
  | 0, 15 => 0x2490000dec2a8000003c00002b0fbe27ffe73e22aa22aabe092a29fffffffffffebebebebfedfebfffd249294803c3c1414002dfebc6fffffffef6bfffffffeabffffff6dbffffef43fd57fffe83fffffffffffffffffffffffffffffffff6db49294a43fd55555403fffff6
  | 1, 0 => 0x6dbffffffc3fd57ffffc3fffffffff6fbdef6bffff7776abffffff000b6d6b5bc1416bebffd201409f7d279cffffbbbb3333ff8e33bd492ffff213d5557fffc3ffffd4fff641294803c3fd4154009fffc6b6d0000defeaaa80003fc0002b0b6dfc84fffffeabfc03fff243ff
  | 1, 1 => 0xfffffffffffffffffffffffffffff6e3fbf83fc3ebc3eb3c9febce249fc84ffc3fd57fd57c3f6d7ff000000000015401540001b24146fbe27bde72b33ff3376ab8fbf2d249fed6fffffc03feabfff243ff000b484b5800002a803c0000009fff6fbdef6bffbb7732abff7bff
  | 1, 2 => 0xffffdadffc3ebebe943c2dfebff6dbffff6b43fd57fffc03fffffff7d279cef6bbbbb3332ab8e33bdfffffffffffffffffffffffffff00000000000000000000000000049227ff2101115733fc038fbd0ddb6037b003c03fc03fc3c0dbc00fff49294a43fffd555403fffff6
  | 1, 3 => 0xe38279ce72b33333332ab8e332dfff6fbdef6bffff7776abffffffb6d0000dec2aaa80003c00002b0000904210944444cccd5430c442000000000001414141401201400249fc84ffc3fc17fc17c3f257fffc0e3e0f833c3c3c3c3309fc3cefffffbdffebffffff77ebffffff
  | 1, 4 => 0xfc0f7f6fdbfc3c3ebebfc9fc3cfe38279ce72b77777776abbef76ffede3e0feffebebc3c3fc9fc3fe492e3fb20014157c3fc009ffd4ef7d279cfffeaaaa2223fe0822b9f7d279cffffffff7777ffbef7fffc0e3f2f83fc3c3c3eb3c9fc3ce240f484fd83c003e803c09243cf
  | 1, 5 => 0xff6e3e9f833c3ffc3d7309fffcefedf7f6ffffebebebebfc9fc3fffc0f7e4fdb3c3c3ebc3f09fc3cffbe27ffe73f33bb33babf8f3b2de3827dee73f333333babf8e332ddb6037b003c03e803e83c0da8006dbffffffc3e943ebebc2dfebff145904218d48888888954000090
  | 1, 6 => 0xfc0e3e0fcbfc3c3c3c3fc9fc3ceffffdad6b43fffffd5403ffffffb6d0000defebebc1417fd2016b0fc0e3e0f833c3c3c3c3309fc3ce492ffffb5bd5557fffffffffd4f000b6d621000002aaa800000009410279c21015557777403bef54fe38279ce72b77777776abbef76f
  | 1, 7 => 0xfc9e3e0fef3ebc3c3c3f09fc3fe0000252003c000002a83c000000492ebe920014143c3c002dfe94ee38279cf7bf33333333ff8e332ddb6037b000003fc03fc000dbc00db6037b003c03fc03fc3c0dbc00000b6d6b5bc0002aaabfc000009e38279ce72b33333332ab8e332d
  | 1, 8 => 0x15555555401b6d5466dbfdadffc3fd57fd57c3ffffff249fc84ffc3fc03fc03c3f243ff000904210955555dddd55b6d5460001416058c14143c3ccd201401492fdad21015557fd5403fffd4f000904200000000888800000000000b6d6b5800002aaabc0000009
  | 1, 9 => 0x249fc84fffffc03fc03fff243ff6dbffffffc3fd57ffffc3ffffffb6d0000defffffd5557fdb6d7f602d000006cc3c3c1414cd201430fffffedfff3ebebebc3f2dfebfffff6fbdffffffff7777fffffffffdbfffffff3ebc3ebebf2dfebfffff49294a43fffd555403fffff6
  | 1, 10 => 0xe38279ce72b77337732abbe736fe796f9cef6bff337732abfe73fffede3e0fa73ebebc3c3309fc3fefff49294a43fffd555403fffff6f3c279ce73f33bb3332bf8e332d249fc84ffc3fc03fc03c3f243fffd2e3fbf833c3d7c3ff309fffceeba6fbde72b33333332abcf3b2d
  | 1, 11 => 0x249fc84ffc3fc03fc03c3f243fffffffffffffebebebebfedfebfffffffff6b43fffffffc03ffffff2492484ffc3b8033003c38203bdfffffffffffffebffebffffebff480f7f621014143ebe8009fc14ffff6fbdef6bffff7776abffffff000904210940000888954000000
  | 1, 12 => 0x492ffff21015557fffc03fffd4fffffffffffffffffffffffffffffc0e3e0f833c3d7c3d7309fd7ceffffffffffeaaaaaaabfe492ab9b6d0000defeaaa80003fc0002b06dbfdadffc3fc03fc03c3fb6bff000000094bc00000003fc000000fff49294a7ffffd55543ffffff6
  | 1, 13 => 0xdb6db7b94bfffffffffff6dbc00fff6fbdef6bfeab7622abfb6bfffffffff6b42aaaaaaa802492ab9ffffffffb73ebebebeb32dfebff492ffff21015557fffc03fffd4f000000000015555555401b6d546492ffff21015557fffc03fffd4f924925294bffffffffffd249400
  | 1, 14 => 0x249fc84ffc3fc03fc03c3f243ff000000000000154015400049400fffffff6b43fffffffc03ffffff000b6d6b5bd5557fffffdb6d54fb6d0000defeaaa80003fc0002b0ffffffffffffeabfeabfffb6bfffd2ebe9f833c3c3c3c332dfebce9240000003c02a800003c000000
  | 1, 15 => 0xe79279cffebbb333333eb8e33bdfe4e3e0f83fc3ebc3c33c9fc3ce249e080fec3e803c003c09243feeba6fbde72a22222222aa492a29000000000000000000000000000e38279ce72b33773376ab8eb72d4926fbd21011113333003cf390d000b6d6b5bc0002aaabfc000009
  | 2, 0 => 0xdb60129000003fc0154000dbc00db6037b003c02a802a83c092800fff49294a43fea9540003fb6bf66dbffffffc3fd57ffffc3ffffff492037b0000015403fc000dbc00492492900000000000002492800ffffffffffeaaaaaaabfe492ab9000b6d6b5bc0002aaabfc000009
  | 2, 1 => 0xffffffffffffeabfeabfffb6bfffffffffffffffffffffffffffff492ffff21015403fea803fb694ffffffffffffffffffffffffffff6dbffffffc3fc03feabc3fb6bfffffffffffc3ffffffffc3ffffff6dbffffffc2a802aaabc2492ab9ffffffffffffeabfeabfffb6bff
  | 2, 2 => 0xffffdadffc3fffffd57c3fffffffffffffffffffffffffffffffffffffdadffc3feabfc03c3fb6bffffffdadffc2aaaaa803c2492ab9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 276 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 276 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 276 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 276 then wireAt i else 0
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
  | 5 => 12
  | 6 => 310
  | 7 => 1119
  | 8 => 650
  | 9 => 46
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd865d253c5300d59951f37598e1b4d7b6ba7bf4168f7e4176829a40c6152092d4f81843135072c9e334eb9d92e2f91bf
  | 6, 0 => 0x31359af930ef617f30d8569630ad0758303904592fe1b5352f40d9a02edb50ff2c7210212c407c392c4006712c0913932b9db5632974bf142964e0a22856f4332841108f273c58fb271469c026d13d0b26cc1f0326c1d4c9241d934523acc9992287d5f3227f91d722396908218ab9fa1f76d1001f746f8d1be2f3fd1b3ef74b1ae76c3e19bd6b5619bbb2ab194644c418d7a5ef17d72e371697420c1457a24414049f321176bde11063ffc61063e3d8101cdc240e47d33e0daa05f30ca54e5f0c04c1040baf4c2e0b3dc79f0afd6ddb09a55b30097313b7089d188708680d580729071506addba5061a405d0549c06c047958ca041fcc3e0367a84603555a6c
  | 6, 1 => 0x66169b5166038cc464cceaec6458e7ed643fd24f63face0463c3cbad6360bd346273d2f861f71ba261c5e7e4616bd5576143bcdd60f2640e601bba915f821c7c5f4eb9445eaae6cf5e65ebb35ab6fbef5a9fcb6e59bfba9c594449a4592751995881c2f857c4b7fd5670739456594c9c538ac20052a601385174fdb4507c2b11500d76f44ed0e8384e386a314d94b7174d5bede64d04f6b64c68bc324b2cc8f447022a47469df1b044a1d4f34483c76c42e3fe774267b6d23fcf2fc23ea636f63dc53ec43d2ad4bf3d1ee08f3cefd2323cac987d3b8b510d3acdbf393ac8140939df798b39310713384db1653512a0e4332e1c7032fdac7b3211281831a2ea15
  | 6, 2 => 0xa1238f22a0e411209f0718749ccfa5bf9c2c05039c2076fd9b74d1f29b65df789ae8839298fca8d498bd5de4985f99f59811205b97ec637e97ec479096ddce89965d41f494a8fbd994867f6490c1a2fd9010961f8f71a4c18f3d1d678efd5c218eeaec118d9e0afb8b6da10589997383891fc8f2890e09fe88f4729687f160f8870dc88b817bd17a815a7afd80af1c6480a55a3d800c6c327f3bcd787ba217f97abdd54479c0691e7985e729792f912b782f6072775a23ad757cb6ad753fa39c7481af6572f5b43c710fb5c6706566886f3533fc6f0268e76d8a53176c91fec56c4660f66c0c08506b549771697012fd68e03a3d67f71ae7674139a966f8c584
  | 6, 3 => 0xd528f003d4993ca6d4460690d427ddd5d407f69ad0597536cfffe8aacf1e8063cedf74a5cd708ee5cccbb1d0cc7f1f51cc0c2b24cafdb21dcab14746caa16787c97823e9c8d5fc1fc7509e00c66fb6c1c665e1dbc6557acac437dc7ac43079b3c35ce37bc30acfa5c20d637fc1de2c50c1bdee8fc18e893ec11ed75abf8d8499be901873be425b80bab405a2b9d26644b7ede1d0b79c718ab744a18eb6e92a3cb5e11c66b53515ddb3d276a7b3b288cfb25a026cb1bbaaa7af322db4af14592cade04cb2ac189136aa7c9b1baa2fd7d4a99c9a41a6873e17a5c21363a54ddceda4854a1ca46b6e6da422f551a3e17beca257ab6aa252c6e8a1fcf778a1ad76c4
  | 6, 4 => 0xffee293eff6eeca7fe92072afe13238bfde4b463fd98077dfbb8d991fa879753f82741fff82022ddf819d5d5f77cc70ff6dfb345f62d4713f5fe0fe4f5782c85f46157bef332014bf2affc07f20f6635f0f69517f07fde3cf0295605ee5fae43ed517e0aecf4ddb2eb56ed6ceb10593eea756e9cea0ba1aae9ea7e2ee954f971e62556f6e5b3c075e5a9c753e4a50fbfe451d096e434c3ebe3c1cc53e399db1ce34971ffe25a87c3e244ba6be12d79b7e0448147dff8a220de9bbca4dd418858dbd7c590daf649cedaa721abd9084facd896a68dd672aa7c
  | 7, 0 => 0xfb2c18e0f9d2ef00f9bb3750e9dc66a0e820af00e68cf550da8d0900d69f8b30d5877940d46fbed0d1410b50ca807f80c902a490c51f0e90c451f2e0b691bf30b5397580b4e86960b47ee570ae9daa00ae66ab50ae101ee0ac65b250ab151050a448bfe0a35e04f09fcc31209c30b5709882cc4095ced4b08ff05a508c604af086cb65f08314331079d593f079c6dbe076b1da6072b8fbc0708e14206efe27e067fba6506702c4b06477c6805f4b6be05edd87405b5f86d0593684105566afd04f632b004ea1047042dcdd10393a405029cf2ff029be8b60285c8da0217f6ea01adefc00133703400fe0bba00e7463600e6e35400e34541005a07ef002483ea
  | 7, 1 => 0x200418631fc4db351fc36eba1f60509a1f459c611eeae19e1e8a09ba1e89ccb61e42d59d1dc68fde1d9db5ae1d6063d91d04ddf91caf01861c9097a41c8d0fad1b86f3c51b6db82a1b2429571acd78dd1aa030a61a82b8fc1a5bc94b1a1c587a1a05dbac19d25a4c19cbb68819269e7119178609190d62d618ee90b718a60c7a188ddd5718780cfb17c643f817a8afc017650aec16d5794f163115271615c02c158a5a4a1588fb1315809823157da31b15670eae14e04d8314b539b51467593813a5ece61385109f13525e1412e3be4f126be413124b489e1217d218120d0f3e11bef23911614ffe11523d8b10c61fff1090d4931066cc861063e3d810215d4f
  | 7, 2 => 0x2dc2b55f2d8598e42d457aa52d3c4e342cf7359b2cdd6e902cc663a72c9b14692c76e7bc2c46766c2b5f5dba2b57f9062b46e2812b433bc42b2ee6b12acd8b622ac54a2929d8b8d128fb3b4428d519c928727a44286a1f73283e12892829122c2800a8b127daf619279c0d67278bc27427848d53277ca5ed27658a05274327e32736b71326fe7916268b5817263cde682637f027260d67ab2603011525c8bcd825a9658c259602d1249ed592244f871423d89a0723cbd7ca23bd7fd62378220f2304fb0d2303c0fb22e906b422e324e62248501022253089221de1df22112bac2206bbbd21aab8b82119327220ed85b02095c4822078c91f205b4efb2040fe80
  | 7, 3 => 0x3944da053927368d3926d0fb39170b0e38fe333738dddf433878e26b386169bc37878bda3724771637235dc336e9b4de36d57e9336a779463636526735fecd0835d2ac5935c4d8d83580e82b34e232f434dbcbf634b1ebf234b07cb8347ab70e3442dad0343c79b9343c0d4d340361eb33abf1fe339b819433444f003312508032a3d4e2328181fc327dfa05326cc3e3325632be32184cac31fd01b231fa49f931b1172131aae3a531a30c9731a26fa23164e7e8311dc93430ea050630cdbf4d30c2c5b130bb446530b1fb2c3065364c30437f8e30166e862fc5c9d62fc3c1782f3605002f324b102f0206e32eecde952e8bd2fe2e3cf7822e2d98992dd1e7c0
  | 7, 4 => 0x4b39864a4aa167104a77870c4a256f294a1cc89e49a8dea7498c6bec497468f24966a7df493fe19848addaa048471d1647fa249147cdac8a4711c5bb46dbfe3246d36b8c46b64bf34661f1fd4598f8e7452335684483c76c4473163844119b1b44019ca943f6006e43bbf7bb439270b443873265436df6ca42e63196429614b6428bfec1424ae69e4238d4a8421faba541108cbc40f347924019330d3ff50f153fd65ae43f67d1eb3f4799b83f341a963f0b15ba3f0028873ed3e4373e9ab4e33e87bd2c3e22b2093df1af803d6d90453d2ab8d13d1524cf3c763adf3bc25cb53b8dcaae3b38293d3b28c4d63ac8ab9f3a9d51493a13611739ce82b73969f3d6
  | 7, 5 => 0x5ae63bb05aa413825a82492a5a56791059e6eac659809cae594ce2995913de895913636a59131a6058ff5b215881a70a5821f3d657b36da45756bf36572a366257105f875706c12f56b5c9b656b38935569aa0ae5682f50d56650c995627727b561e39fc55e5f96d5595cf545592c8a454ff0d6654d37ec054c5c3a15498acb353b74a9a53905fe45346d48653387eaa531d9966529eb81251f84f4f515f63465149e0dc50f773b7502950cc4feffdfe4fdab0ff4f29e0d14e53b6504e50438c4de81f684de6d95e4d9b1f0e4d95b4044d8ca4f64d7ce0cc4cea12304cb89b3b4c940c4e4c39fd774c350c634c0ef5b44bf834c04bcddd2b4bc468224b7d5401
  | 7, 6 => 0x685310e868432bc1681828b067f3029567d1b34a679e9220679d2e7c6792fae0678eeb5e673f4c28672a9d2f66991e53668ca777666906cc6622f0a965f834e665e8e1c765a0717364bc79c5642bfda963e0daa363bab28b63522ea4631001db630a18df62d1bbfe62ccf2c462b8b0a9627e36556256676762369c91620cfb8261f528b461b8fef361816562615a5d37603d677f6039df88601b9ea35fd6473d5f2c42f95ec9c80b5ea340ce5e8fe5905e7a48b85e77ec1a5e248cf35e1e3d015e0501665dde03f45ddd122b5dd98a345d81b6995cb9cc0e5c8a03075c8581a55c79e6b45c6f7e7f5c19f3645c03a08b5bffbba95b7021465b30b8b05b128f20
  | 7, 7 => 0x76abe47e769aab27768628ac76547652761484827603029975ad674975a999bc753b1e1e7497e3b57480cfe87468dbe87415c86473fad5ba73c50db873a2ad45739859d4736e5d06731dec597263b16172378e6172226be57200dd8a71f18ee771f0a60171b5487e719899b9718e1014716ac3be714a9c6570abd6ca708c04e07047e4446fdf303b6fd187b46f7b38ca6ef1ab4c6eeaaa406ed3aa2c6e872d706e6463096e62309d6de78ef06da50fba6d71e4736d46661a6d25bd346cd6c8606caf316e6c7b64d06c543ca86c0f96cf6c0ef7276b5863be6b2975c86ac05b686aab71546a43689a69d17f0b69031bbb68fe19c468f20d4768e3348068c92074
  | 7, 8 => 0x87745722875bae16872c744a86e7af448660f8b8864f6fe9864a176185c4ae328550838c84e61be58493198884518e9283f37ebe83bdb7d783ae5f9e83a1def08395fa12836a64388364c48482ee477482a18ab28285c691828287ca81bff5058168d1ec8141899c813abf1b81141d2980b9fb4580af1c6480a62af78031dae57ffa9d427fefb15a7f1aac2e7f05c65f7e1f40d17e0913087d7fd5b67d475ee27cff4c067caee35a7ca5710b7b488a797b3c6fc47a9de7747a9af9cf79ceda5379b41a43798b868079804da579802c0d794318fc791d8ecf78e8352578975718787729be785591a877e13310776d562d77658d677753c4ef771ff8517713c9a1
  | 7, 9 => 0x9506cb2f94c5185d94a40e8994640375943b823794140b7f93da54a193ce17f793646bf09329b4689306621792ee617192cbdb9a926ace639267466c91b9c18591b217d391a1805b919a97cf90c20f4b90ab792990a7af9c909417778f9cdb348f7116658f4736618f2cd8398f212ce38f0fd9888ec54b3f8ec39d978d32f1478d0962348cd964bb8cafb00e8ca18a9e8c27b2438bfea3308bd8affb8bd3b9018bc33f108bbaf12b8ba4d5568b4205528b41456d8b26a4c38b04d2788afb01f28ad8f9228ac96ee18abe55c88aba84428a5080b98a4cadd08a36db3189b5f81089a81592898c180c896ab4c88959ec9e88f93b39883da61f883a1e28877ae398
  | 7, 10 => 0xa1ff49c0a1e14259a1c4a359a1bba7cca1b458e3a189e56fa1808c45a0b572eaa02c928a9fdc60179fac8b849f78bc5b9f73db939f6954d89f3780289f3403d49e6d2d9b9e5494c79e4535ad9e40d3f99e36d2649e0341399db3b2ca9d8085719d693aad9d577f529d56dcac9d4c36309d2030b59d1992669c9822559c60dd669c30737d9c0444fb9befbcf09bab27c59b6fb6219b69b2ca9b680f909b4af1969b30f06b9ae143e999fa15aa999572f6998be16498c5d58398b557ff98935c5e9886f9ef986353b6984822e497d4481497bb0c79979656a297457b0a972ba97396b9a3f3966ae86f965f42d895e27266958a33a095738f3a9537cc96952eabf5
  | 7, 11 => 0xadbe34a5adb2e3d5adab6a14ad3c9579ace65a85ace5c93aac5bd2c7abef5dd6abc4f88baba21d90ab915a7fab4a57d0ab392a54aafb1cfeaaf7b587aacb30b6aa8ab377aa66fef0aa1d5a1ca9873909a975b853a964a337a8cdcb30a8338574a830697da8069e47a7f7c580a7d3d57ba74de5aaa7474a8ea70604ffa6f4aca9a69833a6a6746854a6563c48a651fbc7a611727ba60b2c13a5fdff43a5df2d46a5414124a5131d6fa50c81cfa500c3e0a4cde5cda47c67f6a476667ba46c371da46a0129a454e127a3ff13cfa3fbf24ea3b624f0a39b1c5ea348c919a30a8dd4a2d4b0bba2d128c4a2c2d255a294f7bea2836283a2754b28a23cb56ba20951b7
  | 7, 12 => 0xbaa2c51eba700658ba1b9cc9b9d0372db9388b3db8f8d12bb8adcae5b89a4bd5b894dea5b801eb92b7e2a621b7b5fe2fb7abe818b777c4cfb754e947b72f2cf1b6e45495b665f7e0b6348951b5f18713b5cf45d4b58526fbb57b861fb55bb435b5582c3eb5179399b4acccbbb43b05b8b4098ec8b3e0c6e7b3a55e1fb37d6ce8b2e5cbcfb2df2d80b2c32d25b2b73e45b2b0923cb2ab3aa7b21132e4b1e2c690b1c5f320b151df95b14b1425b1108cb0b0e010e0b0b93c27b0a26912b0a24d24b050b63ab032b5edb0281313b01f7f16b01c0696b010d0e0afc067caafbaf1aeafa095e0af5fa4cfaef18a41aef12931ae98a93cae322b3fadc1bc9cadc0bf04
  | 7, 13 => 0xcb214f4fca4e20e1ca3efc4eca3cf40bca100e84c95e9bf6c90df1b9c8df6f7dc86f33eac7fd67a1c7acca24c784c775c77d6521c76058dbc751f9bbc7508212c6ebced0c68f7498c67ed741c65c40bac65511a7c639282cc5e1a1b0c5c6048cc5b7c08ec57678aac56630fac55a2346c50741ccc506b13dc4e94653c4cca68cc45d49c2c3f6374ac38757b6c320bfdbc2e3812bc2af464cc27ba007c21e179cc19d0f9bc11c134cc10ff2eac0f31e4bc0e45179c0b3447cc0637008c047c27ebfe8fc01bfdf6843bf9eb5febf4c849dbe70644dbe4ffcfabde9c8c3bddfd3b5bdcc3961bd67066dbd51e54fbd343ab3bc4b637fbc1796e1bbefa7a6baaa81e8
  | 7, 14 => 0xdb089521dac79d07da35eb6eda2b0fa7da17b84ad9521e35d92c6563d8c55910d8c02ba6d889e4bdd7c0e84fd7b762f6d79fc674d7244ef1d6cf9d79d682427ad66abc28d654ba97d56c63b2d56132d8d5272566d4f9c91cd4872c3ad46a1c4fd45cea96d445a30ad4035e0ad3c5372bd3984e2ad3885ee8d3678eead2b03036d29b90dad256b5f8d202a09cd1d9f268d1b7081dd1b12bfdd1a91410d14c61b5d126340dd10f5981d008803ecff30c36cf8088dccf47edd7cefc612ccec838b8cea4dce7ce428ef9cdd59e19cdbe22e3cd88a925cd7b9949cd3d5fe9cd203388cd12cf75cc669e25cc63f5ddcc4a92edcc478247cbedf5bbcbaeb235cb761153
  | 7, 15 => 0xe8314373e776ca17e776c717e744fa7de70272e5e65dfd23e6503b9ae5e5d6b4e5d309aae56d3d5be4d7559fe4d3fea7e47c4251e43165f4e42b15fce4205b86e403b329e3ae8bf7e3ac261ee37f4679e3452758e24d3f82e243d4c0e2409462e2134819e172a024e0f8803fe0c069efe0951d45e06c77bfe02fe6a6e00806dadfcc4edcdfc67156df6f9a27df5e8ecfdf5a293cdf4694d9dedefa8adea0c571de635fcdde4894d4de1a2cf5de0c226bddf25f6fdd99ddf7dd69221ddd416c6add191330dd18b4c9dd17d239dce44364dcda2a33dcc11cffdc8abbcedc536908dc40dd8fdc3ecb7bdbb49797db8b9fa6db7d4b5cdb640746db43e105db321b75
  | 7, 16 => 0xf780c77cf75b0221f714f5daf707a615f6be1b59f6a56695f6016e92f5eb921cf5e03c05f5cfbdb3f5cda1f4f4e6690cf4cee2faf4cad83af483539cf473714bf4694b06f40e2feef3e928d1f3e0c51df38624b5f3288bb9f3006995f26323a3f25056e8f2411646f10c4031f0f52b22f0e53804f0ca90eaf0b138d6f08ed00df0806e1df0780128f0771b39f040f900f008d9a9efc10a88efabf436ef613c4fef5a62cceeefc172ee5c41c7edd8a7d4edcb0e42edb1d2a7eda63b9ded853575ed30e0a1eca7257eec953893ec3446d8ec1a5c24ec1a55b1eba5ae46eba38b26ea4dbb54e99f4477e95de944e94558f2e8d49d57e89db55be890e562e875cb50
  | 7, 17 => 0xffdf9f6affcb5020ffa51c9efef68ba2fed634b2fe9888c1fe8e9fb3fde20363fd942647fd1e2335fcf7da3dfca4eae2fc23983dfc1d4b35fb7065a6fb531aaefb32c630fb2c27e1fb0e9d19fb0084e5fac55874fa7c244efa6d2ca9f9c94e43f9494da8f905cab7f8c01056f83a85fff7b57b24f7aedcd5f795dec8
  | 8, 0 => 0x155b231b14577e2613e03d4013741cbf13172ba7127e08431203cd3d12034bf411aa665d1134d98b1023c85f100ddd370f4b63b70f3fa5900f3ad1d20f0eb80d0ea43b7c0df8ccb50dc3730b0d82bce40d1f0d050ca67d530c8c6ab90c773f860c5d09e50b907baf0b0c56a20b0609310abeb7b10a7b81a90a6e173a0a4627ff0a2c15650a1fa6d60a165c0409de22d10958a75709362f25090539cd07db97c8074f5184072f7f9a072b442106f8520306eb5efe069910f8068a022605dedabf05133d1404d9263804c06354048b09aa04782a16031edf8a030b9f2e02b2e7c0021425eb01fbde7801dbcf080163536b00e490f200e34df100ddf2a3001a2430
  | 8, 1 => 0x2d3e919c2d137bb42c6d94d32c6412602c54b4db2c07c3d52b7606152af013f42adb030f2ad6a3842a6571862a23fcd82a134ad92a03bd0c29c14690298a64c9294880552946da2728d33cda2770017726e82b0126e769e82629e4ba2603f20d252c39f925050bbd247c3e7f24582c842406283b23d66c0123d4433c237cdf7523771c9922cbe4a522643afd223364cd21b11340211ed878209f6777207f553120413c611f5f298b1f598dcd1f1de2f31e1e5e521dedaf2f1d6b14241d12c60c1cf51ab41cb620801c4f9d401c4f95081c4397801bfa5e071b5837d81ab270b81a69146e198c707319056fde18d249fc182751241783eafc168f19c1165c0719
  | 8, 2 => 0x45c4a49d455186bb454ab35b451304ac44cc331244bce07c44a1f9124424224d43cc671743007ac441dca50e412e2e3140fbaa5140bb7374404f1c0b3ff68f7c3fa2db913f4c73e93ef803273ed3e4373eb9d19d3eaffdf93d4653de3d421e443d0801793cecc7523bef7fd43b860e3b3b7a38d33b20111c3a93fdb63a909cad3918c5e2382406ff37db8c59378e462f375cae673740a3f83674907336703f89367039433665029135d77e8e357b370535758c3a351f4ba5351f28e734a6bbf3348ca9593415ef49340a2dc333fa8a6f321af59831cd2cc2316461b03158e5f72eeb9d9e2ecb0af82e8161812e5e87332e5ad0f42de250752d9c2f0a2d9095e5
  | 8, 3 => 0x5c851c6a5c2d37a15c09abb45b75e7395b642e405b104e755b0a368f5aa362225a9e160e5a3189ca5a2ad2705a10bfd659287c4758d9d41758afec955843cc1457b36da45759a0dd57273c3756f6dacc56dcfc7455b0691a54c439e7547a381d546fb41b5464510053af9a6d53ad0ab152f4ce4052d9dbb352bb119b529792315288adbf5287781551e8ca485169f3c25148bef55146eedb4fd860234fb656414f47666b4f402cf04f3dc68f4f23b3f54ef8d9b44d654bd94d2c78994d1f0d0a4d0926484c3413564beff0934b9d19a84b8bd0864b7de220498946894982a83a4824f9f147b4076a47aeab8247aa865047311ff74729fcca4719203d460f7327
  | 8, 4 => 0x75f5044775a3384475835276757c98e97579939174a1af3c7433b9e773e2a59b739aba4d737eae2a7349f80672b08f16723112c2722f1a6071246430702538916ffb47d66efb5b9c6e9f6f316e6463096ddf9bf86ddf391b6d7021b16c6fb5386c3fb0cc6bdfc9916bd100ab6b6945db6aad1ab56a971b296a37b7066a08f33d696c7d4d686b79bd67c38335670c27f966849277650d018564fe0ced642c250c641f140363e0daa3637cf86f62e4a824623d59bb61cbcfb861c4ca0961aab76f619d587e61437d3a6123ef47611f4c9560e283725fdbcaf95faa0f485f9c88fb5f2c42f95e9179445e76f40d5d2960755d2251fb5d220a4f5cd9d4965ccd1951
  | 8, 5 => 0x8d1ef3018cf9d90f8ca08ee28c711cae8c39ef2c8c2c63ac8c11d1b58bf9ac1f8addefd28abc432d8ab1aaa88a59084f8a1e349e896c6154891d8b7388f3d1a288d9bf0888d988be887d9a7e87eccaff87d44ae6878bfb778754b390869920c3863e8dca85a5fba6855fe17685096e7584cb225e84554d61843c7a358429fe238338b34d8335bccb82bdd06b82912c5381825f168160916380f8674380bf2f29800163fe7f3218677f19460a7e66cd0b7e439ce07e1a41d17dd906fd7d8efbe07d6c23487cd1c3137b34b1e67b0410d47a915ed17a73dcc57a72d5957a5260d57a4a86af79eed83c79e8677d796de2c7789c2ad676ccd572769239d876552a80
  | 8, 6 => 0xa8f285a3a8b166afa87d0737a86d7689a854886da7b45779a787170ba7699ab9a7325707a729c84aa6c36e48a641cd3da6132c8fa595d4a4a50c4a0fa4c972f6a4219285a3bc95ada35d48d6a23a47c4a22ad984a1f93924a1798e48a0d911b6a0580e3aa01ea3699fdffdca9f697f699ed6f20d9ea809f79e6b37349ddc40279d99e6009d4346a79c2db8489af4a6149ac5a49b9a24df759a1ae87b99f3538199601a5b988a940b9856c76d973ed5bb971b78fa96bfd52d96598bf095f6170295b644f095a94f0e9575775e94228548936e5d7d92c712f792b76c1d916cbbed90f3b9b090e558af90bb5efa906cc8fd9052b663904481bd8e53f6198d619613
  | 8, 7 => 0xc6961c3bc5d12534c5abd77cc5abd254c57678aac51ebd74c4c3a943c4724e40c401c7bcc3c94e1ec33e8f23c2e1d632c24a4dcbc1c961a3c1c7c6d9c1a17268c1666d39bffa6377bf932072beaa9bedbe46a967be3cff8dbe28080dbd0b56b6bca76cc7bc493651bbe65413bba1d803bad1e529ba193071b94a71c2b8d96746b7bcad2cb6ec6992b6e1f9a3b5f3d32ab5c96880b428e0a8b36f1e86b3491b5db2de2e72b21132e4b1b07a29b1835a13b0ba412eb07cfb78b02a5e0aafe6373aafb0dd90aea6f46eadb40031ad0ecbffac905a35ac857047ac36fad4ac03c689abd6dc81aba72f48aa8f5ebaaa0ea173a9dcb0daa990779ba9873909a9167427
  | 8, 8 => 0xe17f6a1ee144e1cae11b01c6e079795bdffc3c88dfdc66f4df80c0bcdf632782df333469deea97d0ded08536dd2676c2dcae7700dbed03a1db9cc1d4db22e5a3da3e4308da117184d9ce1a0cd980a4dad965f631d96314cbd9572f2ed92f797bd8a178c2d86244efd85ec19bd76b586dd7575791d7202886d702bf77d5785759d53e2f9dd513ef94d4029aa7d3261dd9d2cc32a8d18f0176d12c9509cfe6bf07cf7e006acf2bfc21cf2a06eacd8669b3cd75390eccc3229fccaea0ebcc5e2bf6cbeb459bcb82b72ccb53f772caea6e3dcaada87dca6f605dca5fb61ac9723d2ac8f9ad78c8df9adec8056c20c7d6cdfec7ca2bc0c78ef939c77f12c8c74fc98c
  | 8, 9 => 0xfdae81a5fc53be82fc481500fb8c9ad2fb7f6cb6faea3f8cfa8ae9a3fa0434e2f921b10ff9073b8ff83aaf27f80e543ff7e6fda7f7e43a7df7705476f6b1a46cf5cfbdb3f589f083f4ea3e47f4ae1d67f4a87c20f43ab31cf42ebc7ef3af6996f2d80fa1f16dda4df1551f9cf0fd7c3cf0fa02bdf0cb414aefd70c9eefced22eefa70086ef83ac5cef7f5168ef56e089ef463ff4ed4cb68ced235708ec02065ceb9a0147eb693e5bea5ac554e9c11186e98d012ee955a311e90c618ae8b74285e86b9dcae7f270b6e7919837e7489cb8e646e807e5b9d19ce59bb07ae5439b84e4f1973be4ee52bee4c3df4fe43e99c8e38d8ceae27ec387e2699555e267e2dc
  | 8, 10 => 0xffa1947eff958801ff8781e4ff86af3aff4ee851ff42f187ff1600c5fea82cddfe1aa226fe02d276
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f1b3c92fe2409462ddcd7784dac79d07d292fa8ecd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b398956eb2f317faabfe9dd5aa83b7faaa179779a31aba40a11191f49222e77090a7af9c867a875885e9baae7be7163e7b9511f56aa6156163e0daa35e7a48b85c4f4d0e5c19f364586cdc5d51755fe3475dbbe84328eb013f2081f13dd5d1c136c21e23343d60ba30be63352efa42271acd78dd19d9378515d5932113753dcd0542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x5916015300001c8304063030011c324c83020005c0540e300000c8610c9303000161601530000000314c82000005c0540a300000003100e200001c43040e3030010c6210d302000162605530200016610c13030001662101302000c9610c1303001c8314c43000011526055302001c8404123020001e63101302000c8610c9300000d5620c130300085620c130300188610c1303000dc21484303000000000000100000000401010005c650c1303000c816015300000c5320c43008710126055402000c9320c43008310126055402
  | 1 => 0x189610c1303000003200e200001d840455302000c9620c1303001c8314c43030001e160153000010126055302001cc404123020018c621013020009c15412302001cc4040a302001cc42508302000dc21484300000c8360153000000030454203001c84040e30200185610c130300055610c1303000000385420300000314c42000001e620c130300016620c13030005516015300001c830454303000c5160153000009d16015300000d5631013020019562101302000d916015300001c83040e3030001e26055302001c43040a303
  | 2 => 0x324c8200000851601530000095610c1303001cc4551430200189620c1303000d926055302001c830484303000dc26454300001d5620c1303000166310130200000058c42000005c0640a3030001e62101302001c4324c8303000000000a1040000000012104001194605530200185620c1303000003100a200001c8304553030009d610c1303001c4324c83000000025454203000dd16015300001c4620c1303000d5260553020001e610c130300195631013020005562101302000003545420300115651013020009816015300
  | 3 => 0x11926055302001d56310130200000028542030009916015300000d5610c130300085610c1303000c5620c13030011563101302001c8354d4302000c8610c13030005c0640a300000d93605530200195610c1303000556310130200000054c420000095620c13030011c354d4302001c8455143020000000000004001c5620c1303000001545420300000058c820000000650c1203000d516015300000d5360553020009c1540e3020009516015300000c916015300001c8304c4303000c5610c130300115621013020011546055302
  | 4 => 0x620c1203000001640e20000000605082020000021484203000001640e202000000000e100000000640e20200000324062030000016412202000004040a20200000068c1203000006310120200000604c820300000028122020000000000003000004551420200000620c5203000000640e2000000000000000000000540e200000006041620200000610c1203000000180e20000195620c130300000054c8200000d56210130200000324c420000000320062000000005854203001d5610c130300195651013020005c05494300
  | 5 => 0x620c5200000000280e20000000028942000000025494203000000590120200000314c4203000000685520200000000c4100000002600e20000000058c120300000604162030000026055202000000580e20200000304c9203000000580e20300000460552020000006406203000003040620300000354d4203000003100a203000003240e20300000160152000000062016203000000640a2030000040412202000000000a100000000180e203000006210120200000354d42000000005884203000000580620300000064d4200
  | 6 => 0x61416203000000640a202000000640a20000000058c42030000000054103000002140e20000000069012020000000000002000000640620000000320d4200000003040a203000003608520000000610c920300000064542000000063109202000000280e20300000610d520300000631152020000021406200000003640a20300000260152000000036055202000000580a2000000061095203000006050c202000000180a2030000036455202000003609520300000065142020000000016100000000580e200000003040e203
  | 7 => 0x620d520200000614c12030000030455203000000381220200000621152020000005495200000001540e203000000545420000000068c8200000000000a10300000054c92000000036015200000002540e200000000681520000000038542000000016514202000003240e20000000460d5202000006109520000000154062030000062416200000000280e2020000025406200000000589420000000324c820300000354d420200000324062000000065501202000003608520300000620d520000000614c82030000005485200
  | 8 => 0x2549420000000624c120300000304842030000065101202000002100e203000000009410300000154162020000005895203000000580a20300000610c9200000000581220200000164d420200000000c810000000164942020000063016203000006210d20200000054d5200000003140a203000000000e103000000580a202000004540e202000004350c2020000000006103000003540e200000006540e20000000610d5200000001640a202000001540e20200000354062000000005406200000004040e202000002540a203
  | 9 => 0x64d420300000320842000000006494200000006500e200000003200a20300000058c52000000005494200000000580620000000464552020000003894200000006540a2000000026415200000000541620000000304c4203000000189420000000604c4203000003100e20300000320c4200000001540a200000002640e20300000000161030000015454200000003140a20000000620d52030000040455202000000180a20000000360952000000000006100000004250820200000058c52030000005915202000000540a200
  | 10 => 0x2640e200000001640a200000002100a2000000021484200000001551520200000304c5203000001600e2000000040515202000003140e203000004541220200000430d4202000003540e2020000031406203000004540a202000003049520300000614162000000015412202000002540e203000006101620300000058d520300000000d41000000005885203000002540620300000058c8203000001540a202000001649420000000324c820200000254942020000005855200000003540a203000002140a20300000460c9202
  | 11 => 0x30485203000002540a2000000002854200000003540e203000003240a200000002140e203000001640e20300000304c8203000003200e2030000035406203000002140620300000654c1203000003200620300000058c9203000002140a200000001640a20300000054552000000062416203000001540e20000000054c520000000154062000000036415200000003140e20000000264542000000005884200000003240a2030000031406200000001641520000000058d5202000003041620300000360062000000065006203
  | 12 => 0xe10200000000151000000000084103000000005510000000000c5103000000005510200000000d5100000000009510300000001011020000000114102000000010c1020000005484200000002100e20000000058d5200000004311420200000154d5202000002100a20300000404d520200000000d410300000354122020000005855203000003540a2020000005895200000000585420000000058c92000000032094200000003540a200000003600a20000000058852000000063416203000001540a20300000304d5203
  | 13 => 0x5410000000000c410300000000c510000000000d5103000000009410200000000c910200000000951020000000055103000000011510200000000c8103000000009410000000000c910000000000d4102000000000a10200000000d510200000000c81020000000109102000000010d10200000000841000000000016102000000009510000000000c91030000000108102000000008510300000000c110300000000121020000000085100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x301c0c06000080a04018080200
  | 6, 0 => 0x1007c3c1d0e06c0e1a0c8600c17038582a140404c24100881c2007078381a0c058281208
  | 6, 1 => 0x1881c6013178ac5c2d160ac5429038700c2806068380d038244e26108944823110840e07
  | 6, 2 => 0x71000e101f81c0c1819848663e1e88854071e0ec74160f0e4701b1b8d812350a8d06632
  | 6, 3 => 0x278ac544e1d934364c259289248038687647049187633100408a1c1a0800e44219086c41
  | 6, 4 => 0xa96c1a1c2d164b0572b154a808038f42c370e01c4413298742653038703c522881ca007
  | 6, 5 => 0x330a8126504820ac09321140e631e8ecc461039803a202197c185e219741c33039705608
  | 6, 6 => 0xb860da350a8ac0c141a85820200b1b00c6b350c0d2681104c381b1519c081e0384c3607
  | 6, 7 => 0x49f8fa7c0d1ecf4450c01c42183c9e0ee760981c76753a0707272399c8e212381bcdc38
  | 6, 8 => 0x15a190a840b018a6831d0880c220606836073907818200d208701e330d1028015020fe2a
  | 6, 9 => 0xe070c0e4da2a1b0e8741304a20cc872b0c028061f1140e37
  | 7, 0 => 0x4da2942a04fa7914944ea71369a49a6530974b255149449a49229047a391a8c459ad1489
  | 7, 1 => 0x5b27c0eb55a2cd640758ac15e91572255a69562ad48aa54aa122a75329540a403a3146a2
  | 7, 2 => 0x63a3522074a3192e07462918a076227d688d5830d84c14a3017ebe5ea5178bb5d2e570b7
  | 7, 3 => 0x6c35d3ed64cb55a8c85fb4d14d268a8da0cf553259c9166b3196074f81d68aa6532590b4
  | 7, 4 => 0x4ea6dcae44ca5dc6e21633d1ee17027d1adf6f3751e915ab5c0eb455235b8db03a29b4d9
  | 7, 5 => 0x46bc9e2917801dd4a1163bd5eee76ad1d8e74fa45d6ea74a911ae24a25520d77439d1ae6
  | 7, 6 => 0x553f1f68a58a51e0a6533e9baaa44ae5f28e7c3dd1cf65524508f556a29148d46bd1e6a8
  | 7, 7 => 0x63c1d1b0643a951ce64fc100e8d82ad1970481aa87d0280c016cff71bf986dd61ad5fa8e
  | 7, 8 => 0x862791aa4883016aba552500e8d87c3a1b0c48bca170a45425dcf2842b93e914623594dd
  | 7, 9 => 0x552ee310546a51168d8bc593f157301d551465b7954ff5244d9712551a5bd115a2cdb607
  | 7, 10 => 0x90ad11efc9047d131e8927d9d1d4b2440eaf8e01e2f1b5a22e324d504680eee82afe3207
  | 7, 11 => 0x94aaa4d288e245332503c9d1aa49326922977129209254525547245a48d4f018fae2449f
  | 7, 12 => 0x4681d69205f41914ed9581daae346aa214aa64ab57d0603b75292a5423d1a9b69a2d1897
  | 7, 13 => 0x6fcc8d6f46501c0f144538c0f314fcc172909781daeb446c813f2e5acb51ace2aaa9db2c
  | 7, 14 => 0x9c22a72a44a22994917b2d2709c9bac1228d82c666c8a9aaecbee25522dcf348aace665f
  | 7, 15 => 0x84b763e9c553059c8e554f680b67101d5cc14ecfc0f3e9ecf2248a884ec0e0752a7e7517
  | 7, 16 => 0x8e01daed247511492873309a4aa46c724a996ba2a66c04a2a9554349afd2f4203b5e6741
  | 7, 17 => 0x5524979476da69409686a3a8d284fbb4d22ca2a4994af47239d49d540b13eee7936c0e91
  | 7, 18 => 0xa5d298c9448d1d228f4dc116a8d62251688da397e489f45239fe9646d259730553f1f748
  | 7, 19 => 0x5435522c84fc9ea6c703c280d27a93419f4f5ad45855067a469e9153d3a9b064ab0d154c
  | 7, 20 => 0x3d6eb525ac81d267d5cd6129570381d68c7ab2aa18aa64c7c0e94aaab67ea45a5528007
  | 7, 21 => 0xb0a91a2d882a46328d03b522c0756a7ec117afb4dbca152456bcb846b79cf16aec9a295c
  | 7, 22 => 0x7701ec5204fa2948af5a81d14d976ad1c48a5201d3eb198251689f5f41aaa9173285a807
  | 7, 23 => 0x7da313e8d4bcad21289548ddcbeb1aa932715b235788d5aca9228a58baa04910ba2a245f
  | 7, 24 => 0xb3ce22e894da454c91525729e8348d980cb86e81d4e9180aa2caff6323ab8aab2311f85f
  | 7, 25 => 0x48bc92269605b214c1814c128d5b5af9913d03daa04d45d2bed2d067a263f68672464eae
  | 7, 26 => 0x4ba362acb4faa9a37069245829fb7db948e7553651b164fa3160aa865b53e8d6bccd18db
  | 7, 27 => 0x58c4d6b404981c0eff6222a20de475d1688a48dcee4a4488b177716cb0942d89fd725c8b
  | 7, 28 => 0x45252f8d303deef51f91de4d68e5f81d7095bc245233d03ad982bf482d65577bb5d532de
  | 7, 29 => 0x7a235229f51d153ebc5d2522ea35e2464d8203e040f258e2355ee3c04f6ff44bf245377d
  | 7, 30 => 0x46ad1ec914dc1656b046b194cdd35e1114a4afc2924ba621a57c9f782358983452340e07
  | 7, 31 => 0x3597f0ea5c33569e946ea3590d49401e488b6844d969c522362c9103c4f0a8aa3b751720
  | 7, 32 => 0x48c153d5fc650114aa6039e55145a2ce1b288801a708d7de2de88ac52bb12f403aa15588
  | 7, 33 => 0x68b8d3e07c9229af9116a4666de49b4d288d82a86b8a4c844f1f8e60a731a8d9eb60d530
  | 7, 34 => 0x309f68d6fd16489948cfd7cf003ad93e9f6965204b58081d28ce58d100ea418e4d12aa
  | 8, 0 => 0xd067f3d9dce361b00746bd9859c922694c07cca464924cde6a2799cc65d359646a364995
  | 8, 1 => 0xd3ea34f2b926980fa5534af3da4cba451a9a95e7b3d2489a6b40c2d1e3745a189a69849a
  | 8, 2 => 0x926bf592b86e55ecdbd06b94cd848eb758b895ea1859ed5d2c0eb8d565dec9ad4e873ed8
  | 8, 3 => 0xcf6cb2fb0d3ec75f09cce7f3596d0ec1348dd401f1ac2d46594da7d7e6345ad922474a91
  | 8, 4 => 0x84e694c9146edd1bb6d14adeca646e5585a1dac3585994d235edb4d6caf1aa684e9f679a
  | 8, 5 => 0xdc01f3fa4d7a361ac2cf01db1a284ed534d8d96c51b0dd1c4d22a6d0a4585b303eaa489a
  | 8, 6 => 0x84e621a07d5a6b69137b6e535a0d636352f603e9b392b9267d1b24dc36f2b9995cae139c
  | 8, 7 => 0xcbe6a139d9269f2f95d16df43b5cae7f430d4d6976c07da52f3ca6d6eb93598d6bdb3db2
  | 8, 8 => 0x5301f5ea6924ad1bbad1236132bd8eea1ba36c69db69a46e7d719595c6b678d48e9db19f
  | 8, 9 => 0xd16991bad84e6a49a286e5e1ba9dca3743aa6c6c34ef684ebb3fb94d6a135adcde933af6
  | 8, 10 => 0x9269d22f68d6661a9a46b091b9dd9a374fa2cf30a1b249581d4d9bd2a6b5dad95ead23b9
  | 8, 11 => 0xd9bd9b19ecc6db610d616e2139f03c4f709ad06dd84077b24627b784e733e07dd67f3d2b
  | 8, 12 => 0x95e6d239fd26b74f985c42657a7d4bd9b79fc6ea94c078d689eca6d96c7570dd1b0b448d
  | 8, 13 => 0xd2ec25797614340f976149375bad0ea33f2484c373597d64275fb9d6e9f429103a440edb
  | 8, 14 => 0x48e6b3d24cba9b43acd3a9b6cd8d3ae234a65366b5b9d924af44a686e59b1a286e691ba1
  | 8, 15 => 0x4681f66c26167b65b84d01e13acd6b0b429adb81d228d922991b2b6c36248f6d3e71b691
  | 8, 16 => 0xd6e6d85b048e8d23a6cfa9b5ba6616c40f96cde6b4407616df2fb186e8f42c203eb73cd8
  | 8, 17 => 0xd2e5d23ba95b634595d6e876b0d84e7b68f69267d1af6dcd2e13ad46e9d2309d901e9607
  | 8, 18 => 0xd126b3da495c35349a84a45b124cfe814d1acd36e13979229b3ba76168744f6cd6861b9a
  | 8, 19 => 0x7b6d213ab61685232b5c6680fb2d665f52a648e8535ad536d9eda2d569a1ab8dc01f4fad
  | 8, 20 => 0x3439fdae7922f603ebb3f4b
  | 9, 0 => 0x46b61b09146a351a916c245b08d46a351a8d46a35b0d848a451ad848b6122916c2351ad8
  | 9, 1 => 0x122916c361229146a35228d48b611a91
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 9 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 4 => checkCutEntry dom_124 roots_124 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 520 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 265 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 9 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 265 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920919876247272718991099953152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_103185__k11_aux

theorem PEqualNP.Outside.V_meta_103185__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920919876247272718991099953152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920919876247272718991099953152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_103185__k11_aux.upper, PEqualNP.Outside.V_meta_103185__k11_aux.lower⟩
