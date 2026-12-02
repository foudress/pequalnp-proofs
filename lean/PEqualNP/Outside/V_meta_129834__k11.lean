import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129834__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x5055505550555055505550555055505550555055505550555055505550555055
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xd055d055d055d055d055d055d055d055d055d055d055d055d055d055d055d055
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x30333033f0fff0ff30333033f0fff0ff30333033f0fff0ff30333033f0fff0ff
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xf055f05550555055f055f05550555055f055f05550555055f055f05550555055
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xb011b011d055d055b011b011d055d055b011b011d055d055b011b011d055d055
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf0003033c000f0fff0003033c000f0fff0003033c000f0fff0003033c000f0ff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xf000b011c000d055f000b011c000d055f000b011c000d055f000b011c000d055
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (5, 4), (8, 12), (13, 12)]
def r1sG : List Nat := [1, 8, 5, 8, 13]
def r2sG : List Nat := [0, 0, 4, 12, 12]
def mpG : Nat := 0x1f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6a95
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6380
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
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

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (3, 2), (10, 2), (5, 4), (7, 6), (7, 15), (8, 12), (10, 14), (11, 15), (13, 12), (13, 15)]
def r1sG : List Nat := [1, 8, 3, 10, 5, 7, 7, 8, 10, 11, 13, 13]
def r2sG : List Nat := [0, 0, 2, 2, 4, 6, 15, 12, 14, 15, 12, 15]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb2daeb8d5ebc1266d39896716bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f5555ff00f000f0f0ccccaaaa00ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa8f4ad64b1146884
  | 5, 0, 0 => 0xad14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38f18af8ac00c7036ce75075
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf5bffc0fc0ff0b6ca4003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772b64cd905927dd4de57e3d3b039f01725
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_46
def pairsG : List (Nat × Nat) := [(8, 0), (10, 2), (34, 2), (38, 6), (8, 12), (10, 14), (46, 14), (34, 32), (40, 32), (38, 36), (40, 44), (46, 44)]
def r1sG : List Nat := [8, 10, 34, 38, 8, 10, 46, 34, 40, 38, 40, 46]
def r2sG : List Nat := [0, 2, 2, 6, 12, 14, 14, 32, 32, 36, 44, 44]
def mpG : Nat := 0xfff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5ab4c0cf
  | 4, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55550000000088880000888954000001540282800002828444400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfccaeed73a48acc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8006ec70e78000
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_46 == dom_46) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 5 := S_46.noCircuit

def isoMv_45 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_45 : Lower dom_45 roots_45 goal_45 6 :=
  lower_iso isoMv_45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (3, 2), (10, 2), (34, 2), (5, 4), (7, 6), (38, 6), (7, 15), (8, 12), (10, 14), (11, 15), (13, 12), (13, 15), (13, 45), (46, 14), (33, 32), (34, 32), (40, 32), (37, 36), (38, 36), (37, 45), (39, 47), (40, 44), (41, 45), (43, 47), (46, 44), (46, 47)]
def r1sG : List Nat := [1, 8, 3, 10, 34, 5, 7, 38, 7, 8, 10, 11, 13, 13, 13, 46, 33, 34, 40, 37, 38, 37, 39, 40, 41, 43, 46, 46]
def r2sG : List Nat := [0, 0, 2, 2, 2, 4, 6, 6, 15, 12, 14, 15, 12, 15, 45, 14, 32, 32, 32, 36, 36, 45, 47, 44, 45, 47, 44, 47]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 111
  | 5 => 1262
  | 6 => 2002
  | 7 => 446
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7874a145738524fa706752a56f7463896eefe60e6e74a7406d6f1fec6c61a08869656630664e2ee0664049cd63f71f87620dd430613828685ed2d85c5eb7661a59dd702957011763525e8cf2512c8a954f91ccf74ef7fea14a704946494bc57747d7bdf746115ee8425a705f40564bed3e6f59253e4638303bbb4a7b3af3a52139ee5a4b37c69bde36f9698036b68cea36a11d5c34af7e2a343598e433cbfe10339ddc1c31ef081e30392bba2fe0236c2ef7b98b2e2f95732a9fb670291d35e425b91a9424e4501e20d06c611d39827d1b6c5b5c1b49676b19ea3dfb19dd88fd18bae9da14a31c8e1428c8f50cd120e10783a53b0368c6e402155e92015583db
  | 4, 1 => 0xfa507569f19f1377f108b270eff19080e35eeb9cdec9735ad97bd244d5835024d1b4e460d1b0ab8cd0da72e3cc49f1a8cb48b9eac3926793c05ad8eab8e2d858b736f1d4b6fc3cd9b50dc689b4592b2aae68258ca906c6eca7fb70caa6921513a5c9c818a43c3154a38d4996a227e9cca1937f28a15388c19c2f099a9bffe60d9b5a723d95c717f89078846a8cc465038c6b7bd086915c8b865c7361847325cc8383c129813d03607fd89a9b7ecd67697ad511be7a2524a278d38c29
  | 5, 0 => 0x949eea80941f5fd09310e03091e23a40908a0d70905854f090183b908eed56308e11f6c08dc2db808d6b98108c4963e0864cbe6084733900830136f0826ce80080723c707dd36a207d293a50736d96006d3b9b006cfb0b906bbc33306aeb6db06674fd306636abc0659101306441ea30631bf700631958a05ff9bda05f7c81905d829080580312604fe18270410b44403de4c9303b4104903a6c551038582d50384ae5a0328154e0322a40f03127a1902f2491a02da045b02c265e3027d7f9d0243d8e00224991201d6db4701d5a5d701aa0a1501a40623017012be012f60a30106f5a600ef531700e591e500ae3d00008b302d0078ee610046c539000900a5
  | 5, 1 => 0x10ab93c810a41f4010a1f69910851dce10841051105da1f11049e681103ab46e1001f6ae0fea1cc20fc6b1370f9099380f8615460f69755b0f49110e0f4481af0f367db80ee9d37c0ee011f10ec2d7660e6eb22c0e638def0e44e3c10e065ba10dddbf340d8d0bfe0d5325160d389cf40d314b4c0cf7a48f0cf320150cf157e90ce1c7010ccb5c5e0cb7c8ca0c9ab8b20c8971860c678d7c0c0b84520bff5b700bf65e8c0be0cb7e0bacef850ba630c30b9dc39f0b995d940ad9fbfa0abccc540ab94ae50ab12cc00aa09a530a9ce7a30a5e60230a428a890a3f251c0a3a04f70a0eb6f30a0a554109f2936309e91a720987ab810985cd82097849410954e061
  | 5, 2 => 0x18194bde180ac4d918009b3017ef172e1792a69f174b5abb17370fb61732911e172f4eda17206782171b592b171641fb17149fe41711a78816ed0f7016e2bb7f16dc12df16daf36216cd27ed16bb46dd16b4c83a16aaff2e15ea37e515b193c0153a9398152a907b1505aa8614fe7ff614fb3db214cb7f9114be8ca814baa2bf14b5c8ed14a20c0e1490fd6e147c125514025d0113f7efef13d5a64b138b4c4c13159bae1302aa5412f6678712f4cc6212dc87d712cc991c12c0368012aadbc3129c54be127983aa12783f1d1265ac171252da42122a4e1c120e226511f33c2e11e1f5bb1187b9171162828a114994581146442d11459d50112f3e9510c8231c
  | 5, 3 => 0x2082beaa2069408f2064f251205711c8201d55792016d0e91fdd77a31fa448a21f9c9feb1f3588e11f2154f31f1d8d401f1c8f7b1eb2ac3c1ea4f6651e8492181e6b53671e5f9d811e5d5a711e3f81531e0a5f821e08c9d51e0213c31db676031d7bcae31cf54c2c1ca852df1ca101391c949b541c9159101c871acf1c71cf551c62f69f1c5fa0731c5dbda81c5843bc1c3786351bfc4de21bef046a1be856001bdab88f1b9b8aaf1b951b0b1b1409761a9dedab1a720e0c1a403b081a3d97ed1a32ccf51989afbb196109e3195cbe04194a37fd1934ae49193465c918eaa22518c2856718b6b35118b3915118a906a318748aa2184adba31849e75d18290f88
  | 5, 4 => 0x27dc47d627d8e95b27b8a48a279d33662798217e27856867275b3d61274157e5273c1c3a272257fd26cd9f7226cba24226c31a6e26b2705b26a7fb252649e6a5261c234825faa62425bd0dc925b91a9425b4282725abb0a8258f56d82577a32c2536237024f1639c24f1469024f0f5ea24e5489724c4ec77245e1a6f245a74532444d815241bb4882407009b23fa6b6d23aa5cac239e2736239a9c01239281592355a899234d650c22e5292122918768228e6c3b22643f84225249042237c2372206e0dd21a0db1f2195f49f217bfb182176062f21746d5f2149a36f213eb13d21279e7a20f7254120e0159c20d20ff820d1b13120c3446620b81848208b2299
  | 5, 5 => 0x306eaf3e302e43bd3023fc8d300213632ff828b12fe0236c2f8bf5b12f4799882f3e32042f38649c2ed820f52eade3302e6e6c192e5c9fe42e27f8da2e1f74712df9d1592df0cdaf2dd6a0292db80b1e2d9587442d8b1d092d8a499f2d5ed1b92d2599882d0d630f2cd391762cbf20b32c66322b2c3fa6a22c30cd362c1477fc2b9f89762b9dd5b02b9c47322b9766f82b76d56d2b1c8e582b1acbd82b18045b2b0367d12aa4fb9f2a9e93582a72665a2a6332932a4c65d12a4b24bc29e87b6c297918f729685fb42928f5702921d4c629073f2828f4c65928e5cfca28d739ea28d072fa28ba3aa628983f0e2881d49d283b23ce2837be2a28335a28282155ec
  | 5, 6 => 0x39c9512639b41dbe3998f18e39985515398c763a396c3aff39525f8c38d3e93d3876160f383e154e380ec53737b7d046379d2feb377acc0e376910c0375932bd371896cc370cc81636f3ffda36b59b3c36a7493335d7e01a35b8ddcf35385a853522d7b834f011c534a8fa49348ec4353489c8be34744887344af33b344a4a5034397894340a82643406990833ec656233c6c97433963f83336e2a71336e065533615f8433271255332651c73304e9883304495d32e0b98632bb683a324bcc6b322781d13212d2643205c75231d0852c31c98944319fc08e319992983182bd7a31353e4930de925d30dc702e30cc5e3d30b77c2230b0a52a309806d5308ecb70
  | 5, 7 => 0x437937b3435f5522434f549e42d36858429882df4250fb9a4240637f420520db4191104c416dbad74141485c4116a444410ebc424102565d40f7240240dd156940be3e8440902fde4063114b405f1c2d405cbf73402730c1400ff88d4000e3303fba1d773fb0a4863fa7ad5d3f81bca13ee418aa3ee19a8e3ec90dcd3ebfa64b3eb2e9083e8cbe993e8ba7f43e73e5a63e60bd723e4638303e2c55fa3e22c9473e13419d3dd20ba83d7cb96b3cf7d1f53ce7fedd3cc5caa93cb993013c6b76b63c2e994f3ba04c273b8cd3333b664fb23b3029713b1dcdd23aff79e13aef2cef3aa7ef133aa6caa03a9a64bb3a6de9a73a3531343a2fbc353a1409b139f4cdd1
  | 5, 8 => 0x4c2f95fc4c0262174bfc22cd4bfb472e4bc287f14bafb2dd4b9982214b8583b94b8150c34b130bcc4ab4aedf4aa45a054a7049ab4a2496634a0cfcbb49bb7e4a49a552dd499d305f4976049c4971dab8496709794907cf094904d23048eb69d248e2539348ca42b848bdf19b48979a424893fe18487265d748410dbe48031a8f47f1d83047f0853b47d5ac7947cd0c0f47c9c9cb477d48ac476e291b475b2dda46fc274446e4055c469f3af6469c5227468bfc6c4686cb13465417d646279222461daeb5461a2ebd4617139e4585a2c04580a2564530ff6f45077a624503bde54503471144f079b344b9bd4844b15d904447c0d844363c4043f221f943995eee
  | 5, 9 => 0x5717fdd457112d8356d9b2a456446cc65637a84e562aee4555def41455902b135541d1f8553c0ba755286d7155239acd5520ec27548b3f1b546c8079546896d954642b875464297c545a73e15459a24a5450e1c554272795538937bb5362c689535364f2534354f7530f8d76530956f352ff6e5652ecdb5052c41d48522a80b3522572b1520ee962520ee85051dc704851a98db95184268a5183488b517afd6e515ca51f512699d4512587d5501173d5500d447f4fc2fca34fa0dd334f86a0994f67412a4e8a0f7b4e7e3d654dd61abd4dcb47e04d9f628c4d990f504d2f74d04d168a5e4d072c984cfe99ca4cfa1b324ceebcb54cb866b34c8377704c7eba6e
  | 5, 10 => 0x6413839b6402870a63f71f876321927262e7722d62571f43622ce641620a7b5b618c0df0611226aa60f0105560df8e6f60deb9f460b67e78606c85b3603935765fb266ab5f7ee22d5f7c40b65efb92465ec7f5e95eb94c6d5e91b9c55e918ebb5e7ca3895e495eb15dc99a435dc1db335d41a4465d2830725cdf72f55cbeb56e5cac89715c6f85395c52444c5c1c4a445c1222845bb27f4c5ba289b95af93d455af29c9d5aaa7bc25a7add865a7623c159f1d08959dd31dc59b022cc59a8be77598e01a7594796b5593242145927af0759144f145889e66c5849fda858212f2c57cf33ce57b9c05757b67e1357a796bb57a2886457a213c5578f980257743ea9
  | 5, 11 => 0x713d3bf27137d46370e557e670ad210b709753b6705073217026a4b66f936e946f607ba26f50ad9b6f199b616f130c416ed80c5c6ebc18fa6eb7c1c06e6d0aa76e6b327b6dfd1ceb6de581d76daada666d1fc2f36d1d0bf56d0e7b056cfefc6b6cf795976c9e8d496c9653896c82fb396c7e17916c7d25506c79aa416c5dea496c469b3e6c22bfce6bd454586b9d43116b3921cd6affe4996aea61cc6a7d66446a5725e96a11d4646a10662769656630691208d668b09d336894d7e368426634682fb75967ec44fd67b90e65675c72c2674f93df66bb7d0466b7d1516659f84165dea99c65d2d576658bff68657af8e365666f4f6548971765270f5b64b06660
  | 5, 12 => 0x7e1d64687ddcca447dc2973e7d9e5d6b7d284e8e7d0d0c607cfebb0b7cfd9eed7cd90c527cbbc0487c9fd50e7c5b43fd7c4141777c4080cf7c277b607bef1c367bb7660b7b85379f7b821c487b62d56f7ae14a947ad2567e7aa379527a7b933b7a6afa8f79fb0cd379eea6ee79a16ae8795b8b4a78ee45e378e39c20782d4be277fefb5e77d058ed77bdc2f077b4dd2d77acfb48779fc605772ac203771c6f4d76de2e5876c3c1ab7695ad4b764aa1237611d7dc75fd893475db3f7275c86d4475bf89be75b27d5775a4e73d74fc8a74748c9cb8744d73797344437f73004fcc71a1136f7182d48f717f26fd716eba4f7167d63b715c689b7145fc65714509a6
  | 5, 13 => 0x8c1586e38c0384828ba1893b8b0395bb8ab413f88aabc59c8a519699898e0d21894520d489367a7a88f9951088f7491188eb0e0b88df732988c6c0528848fffe8839af1a881996c688175ec287fd425487dbd2f687cfd6c68776ed16877117cd8742870686db470f869514678676c511866d595b863fdb6485e6e58185e1c230853e6fa0853c44058531437484bd6b79849627d4842cbf3284244ba9840416e283d52f288393328c8388f48383719f838313b1ab82c36dc982a7728e82a3fb3c82a3c3ef821ef811819ed115816f964d8142a45280dc947980d0c12580a04d4f806be419805e4680804109418037d3bf8020d8f07fec20777e54b4867e413a02
  | 5, 14 => 0x9bd936b89baa80d19b7af4099b12d5c79af5f11a9ac2ac0c9aa84f999a9b76e49a35570499e448bb99cb040f9999913b996bbca398fa57c198d87deb98a3d2b798058ff39800d63a97f8086697f0527b978b64f9964ce4bd9638d48d95fc68489513626e94fa12fd94428b6194271f6793f06bcf93da582493cf97e093ca8430930a356392b1afec9292661f9257739a923be1159216edde91e3d45891a0e97d918860d9915e19e691082d0390fbde0990f27f9d90aaf6da8fcd86728f9476a68f5710b18f4f16de8f2394de8f0250c68e35306d8e333d298dbb0c5f8db6a4098d8e5f9b8d85c9038d814a6b8d7e08278d7974e78c8352068c5dfe178c391ff7
  | 5, 15 => 0xa94e2350a9100b4ea909be77a9095f22a88d7505a859e0b9a836a8bba835d8cba8218de8a7df53c1a725de7ca6ff5e77a693bdc9a67a8be9a66c7bdea63d297da617fd35a5ad9864a565a4e8a55af8a8a537e952a4a451dba4943beda43c3154a432bc8fa3edc583a374c2f8a33762d4a336aa00a3149dcea2aef50ba27de15aa24a854da225d155a1f1ef17a1e07905a19bde6ca19955e3a17ac769a166bda8a1257720a0d2502da0195236a0048a3c9fa3c71f9f503c239f0836fb9efdb3469ed08dea9ea34fa29ea09cdd9e8a67b89e68c7dc9e1a2e6c9d681f749d2b962c9ce3bf1f9cbf53bd9c412cdd9c2182559bf797759bef0a589be293ab9bdeb287
  | 5, 16 => 0xbb3f3538b9a96f64b95abca0b9276829b9140355b8e2d858b80de697b804875cb77a1c22b75bbd53b72aadc6b71fd69bb70a2e66b6fcf4b5b66dc713b5fc7588b5393358b4d4f740b4a125f2b43c8354b387c8d5b365e77fb359c544b2c6451fb2bf7687b2b33b59b2961741b28530a0b2162efab1860657b0e2b5a9b0a8d4a8b005d571afff11a5afcd69fbafc597e5af7150c4af0c1182aef566a7aed141b6aed08499aeb12c28ae9e9a5dae897f8aaddc3985ada448e6ad675019acc458a5ac806dc0ac520a3bac12ce1aabc98b4eabc51348abbf40b8aba838e5aba672bfab994a5fab7ada60ab127c0daac41488aa7f1340aa5426ccaa4d2edbaa3c7146
  | 5, 17 => 0xd3274b4fd2ff52f5d2f24b3ad2b13c72d29fe54bd28581d5d24569e3d1f61b50d0065f4bcffce118cf71d547cf66e264cf4903d6cec1e1d5ce9cdcbece3d5b5ecd777980cd54f515cc49f1a8cc3eb696cc146ed1cbd2b566cb8bc6e0cb27c903ca665d18ca590805ca428647c96be1aac90d48efc859f033c7b2a677c6a05fd3c6966fbfc5a9481dc5951086c57a9256c51319ffc4965a64c46e36d5c33dbcedc3251b0bc2d230bdc2a5574dc2068225c18ecf8ec176ca41c15e1423c12c12c1c07b9e0cc028988bbf5f5862bedd7a9bbe8e4a66be3b0f71bdda1b67bdcbfd08bdc50094bdc3406dbdbeb276bca4ea84bca2d123bc5c9e7bbc4b0027bbea2dbc
  | 5, 18 => 0xee14a864edd570abedd29004ed834b6aed3bc9a3ec4324c5ec205da4eb8f3c07eb846a45eb831a28eab8820bea97cc96e98061d4e948ce59e8cfd7f6e8514d36e8491dc4e7f9d273e7919af1e70f99f2e690b9a8e66ffc21e620cbece594f40fe583d287e56c9cede557821ae54a3b62e535de90e52414c8e4aa83f8e43552a9e3bda8dce30b4a94e2e0dcb7e238a7c4e16a88ede125855ce11c8804df686871df2d026dde1d2857de0fc494ddfd62dfddd61dd7dd25f1a6dcb2fa8adcb0b509dc47991edc4609e3db9b459cdac939b0da6717fad92cb389d848c9f9d83bad45d81f3a9fd7ed5b69d6a21778d62aee63d6014eb6d5dfa77cd3be436ed38d564d
  | 5, 19 => 0xffd7ecf4ff355c01fefa8d68fcc30e7ffc158dfbfb6db435fb2196bdfb17150cfad4b5b3fa8dc444fa7da043fa405a4cf9a10f03f9a0acaef98f6e34f959f1a7f9054701f8844f63f7ce0c39f76fbf93f75d016bf6112ff1f56a11aef55d8343f4d70944f4afda0df49ba87ff47c9a06f4029985f393871cf392e027f3820ce8f338bb0cf2d6f0d5f2ab1667f194e703f11cec36f10f137bf1030e88f04876d0efe9f3e7efd56936ef7a062beea21733ee92ea3fee32e159
  | 6, 0 => 0x56137be055f0807055d327e053fdb7b05395f5b05353e5e0514ee4f0514dc9304e60a0004d6d11304c4592d04c33b850485df1f0471105404559a0804407216043f57a203ea311e038afbb30352024a0332627803235b9502f700fd02e92d5f02d4e18702ccca400291f4ec025be0c9025a0a1d024cf25e023a23f0022d1ca7022c3467022a85e8021ee342021a9763019c759f018b3ef60185000b0180eee40171f03a01675cc8014fc6f001487c40013944b6011436ec00e903b900e448e4008d2738007e1eec0079cdd60072984b007238fe006e62e80062d542005b38a9005a20ce005880d6003a03430038407200326c1b002e38d0000c61f2000900a5
  | 6, 1 => 0xaec0c210adf02e80ad9d1e50ad8b2bf0abf0dfd0aa1e3370a7363370a5d26990a5ae0680a325a5e0a129ff60a11b0e409f7519609cc2b7309c790d609928116098b4d370985cd820975abfc093cbb2d092d1693091e23a408fca0ad08eed56308e11f6c08d2d43708bc714b08bc0d8108950e49088e27220888f35c08374507080e977808054bf807e7754f07d883a007c4380207b89eda07a4e73507a4266d07a136580759537607332a940724c6f506e64d7c06e1bf7806cbd7ac06c32a4b06a6168f06a2129606a1f4e506a01d970692cc3b0650fd640641460f062f2ed105ff9bda05c51afb05c3e2b405afc937058fe465058847cc0586193f057b9d40
  | 6, 2 => 0xffa72b80ff8c0db0feba7040fe6b86b0fb99ff60fa4accf0f9401e00f8615460f7c6e260f73c17c0f49110e0f3319780f190ee30ef71fbd0ef6904d0ee011f10ecf7e430ea58fdb0ea203b30e9f36a90e99663f0e76891a0e7023560e5476780e4075420e28fd9a0e10540d0e02e0420df09feb0dee37fb0de2e4dc0dddbf340dbb5ba00d9bc4600d560bd60d2b38b10d15dc7d0d11beba0d013f390cfd36fe0cf7c5c80cf59a650ccebfb60cce63120cb8ef060ca690260ca0a5620c9bb6240c8240e80c678d7c0c1b28770c054bfc0bf0396e0bde11390bdc0e820ba350450b49232f0b47e8a20b432dcd0b2c56a00b2b2d270afe54800af7dd4a0af3f793
  | 6, 3 => 0x14abc546146cc86a144f80bd143e5f2514313dd81411d72413f7efef13e581fa13bdfd7813a72f031377275b136930db135d8c07133dbecb13170dc1130e81c81304ecec1302088212e1a01512d5676c12d47e78127edd32127bf8c712783f1d126bcac912695a651265ac17125f5f25124cf71412483c3f123fce6e123eef5e12391ac1123608d91224ca691210df1811f929ee11ddc13111d7edf711b6f9ad11a9671711958b271187b9171176efe1115fceec115be935115886ef1156186d1155c0941153ddcf1141c3871140a4611120911c110ad0fb110a812c1100b5f310b6cbb9105f43381047ecf11042f0a0102112421015036d0ffda3820ffd5088
  | 6, 4 => 0x197e6ec91979b26d196f1ee6196b3a7519592c14192a54c9192499d219011bfc18efd46d18c750c71870e821186912ff184a1d881845b2d3180f9773180551401801c43817ec674a17da745217d08f5317cafa6417c5b2fb178ca3f4176af61b176629e4173d961e173a7eb3173a6d611736ec311732911e172f4eda172af4851727b2411720d1bf17206782171b592b170c9fe7170419d61700d79216f9767916ed0f7016dcb76216c52f6016bf856116bb06c916b4c83a16afde9316a8010416934367166de8e615def8d615dd75ef15da11fe15b2419a158100851569adc7156609b4155ab9b1151bb3021509f55514ef6d5d14d49efd14bc681a14baa2bf
  | 6, 5 => 0x1e0a5f821ddab7b31dc83fc51dc24d771db20a241d92e6271d8fa3e31d8a50a51d6753d01d43eef41d426b0a1d2d7cf61d2777031d04408e1cfe882a1cd3b5f21ca526cc1ca101391c99b7aa1c6faf471c5843bc1c42c22c1c3a42fc1c3786351c2407c71c139a9b1c0fb4e41c06dd681bf58f361bf470101bf181331beb6c4a1be856001bc222bc1bb76bd81bb31a601b951b0b1b8d7e721b8af34b1b72a25b1b66a3c31b5f9adc1b568c471b3427011b283f851b24eacc1b1f0c2e1ae6a9b31aae3e671a9f58811a720e0c1a66ae311a62c4691a58787e1a4d739c1a2ad3771a1222ad1a0f20a51a05ec0819fcdcbd19d207ad19b49d0d19b1053419a50bc1
  | 6, 6 => 0x23af131b23941d5b2385a21d237b1c76236c3230234f2385232e17c5230ba68322f97e8222d7a0e922d31d4022cc3c7722c95e0622c34ba822bc7a4a2291ecac228bf96922761c7f2264a94e22643629224a02d2222a145e221b0c022202185b21f5701421dabeaf21cebffc21ba231321b8d82e2185dc322168edd5213433532114de4c21074a2320ec007520aee545209b4ff620976a3f207d4491207423b8205e97e6205cd930204df0eb20479feb2034cc341fd394131fc4ee9d1fbdc1041fb93f411f9ac4421f8c9b4b1f7033c91f57c60f1f35f3c21f17085a1eeef0571ee177821ee02dd91eb522651e8492181e78d96c1e2d6c101e2cc11c1e1b95bf
  | 6, 7 => 0x2988f4a6297347f92969449b2952bec5294aa1af2947dff9291d9294291274e629018ea228f9de4e28c37e7828bba05c28725cfc286d0f9d28543e852846b1d628436f922842b0512809ad9e2809866527f6552627f0917b27db42b2279f0646276b1910274709eb27421708272ff8042727775027175e8c26ed09f426e2ef9926c9fd0f26b5e28d26b43cf5268119bd267dd779264e71ff25c85b96258bf8ee2565c534256128de2542f1e22538f3fb251e7d0d251cb63825013f4b24c2ec5424bc818f249a15122481ed0224776629246658272450b2f3244a99252445765f2442441624415c022439f0492428896523e9c98723e4002023ce03cf23cd8407
  | 6, 8 => 0x305d61bf3051f0f93050d727303af15830378bb4301552d130147b632ffc32442ff5e56c2f9f757d2f2601342e8b00b22e4e70a62e1ffddf2ddc104b2dce8b552dbd3bfb2da828e12d8b6c982d631f822d532f8b2d4c41cd2d31eeb12d2608652d2599882d20e6362d08502e2cdeb0ac2cced7b12ccb24ed2cc6641f2cb952632ca93bc32c9f51112c66f4a72c62f80d2c5399fb2c304d382c29638b2c2393a52bf6e8582bd1d9282bbc17cf2bbb15d22bb4f3c62ba742a72ba0e59d2b907ffc2b7964bd2b14943d2b03c8442afe007f2ae3a3aa2adf57cb2ad312412ab5dd1b2a8e38012a6332932a1704bd2a0b15632a044a0f29ce8d8629bf584329bd076e
  | 6, 9 => 0x35f1639735ad773a35a2d593359b38fa35953fef3593237a3585e6253583217135385a853527df7d3509e33d3502a11b3500c66734fc63d234f9426a34f89f9634cc12b634c0d03034ab4d6334a85e03346cabee344d68ea3434db8e3421f46e33ce93b433ccde0933cc69b733b54008338ab390332144053319a7ee32f67c0032e8b19832a7b33a328eb19f327bce6b32731c7c326b344532596b6132570329325198d4321321f33205e4bd31ca001831c77a73318135703165f221315a125c31568d0c3130f11e311dcebd30faff2530ead76830b5a7a730b0a52a30ae5e9a30a95f28308ecb703083451230822de2308068173073070530698f8d306555bd
  | 6, 10 => 0x3b76e4a33b6df7fb3b6bce423b6818073b502d9f3b3be64d3b2eca0a3b28c1d23b1e114d3b133f053afcc8723adc66a73a9c9a683a6f93a53a547f923a53ad593a1ad8d53a07fc2a39c54d5839be870839b8682739aca5cc397042b73953dfe3395285c7390eb71b390e61663904469838f6a34138e899f338d3f7d838d325e738bfefaa38a8db4a389a511b38355f58382c1e12381bd1ac37ebb3b637e5ba6037e0009a37a4360f377e315b3752c90a374878f8373c0a2037268366371896cc3715c7a93710fa3336ea1f8436dbc10036c63be936bc1c9236a852593689a1433668a1323654b14c364bd813363e10e736339e9a362be7c5361783c23602a4dc
  | 6, 11 => 0x42be05b7429692e5428496d3427ef63142779dc84277320a426e1a3a426df203425cc50f420694b941f92fb741d06c1e41c612a041a6c6bb4195a14b412ea93e40e777da40a1732b408d0d2d408255f340594fc7402fc06d3fff2dc93fd834593fce10093fbbd1853fb0a4863f986e383f687b893f6310d93f4a0a253ef4a0a73ee302ef3eddb7a43ec90dcd3e96d6093e8750fd3e6f38e83e4aa4293e426d143e3b74313e2c55fa3e098afa3dedca803dd50fb43dc55f833db719733d37583e3d18dc803d06448d3cd89f6e3c76a36c3c699caa3c63c1153c4e40543c28e5013c032a9c3bfd31913bf267513bb8f7453ba6b5dd3ba04c273b98af8e3b91e672
  | 6, 12 => 0x4832244b4829ebc5480ea6f1480d2e6b4801b42c47ff687347fd92ed47e8534847b283f747960377476f8371472d45c8472788b147087c5446ff5dd146ea479546c947df46c8754846b4251b46b0fd4046a41d894696ae3f468e4a14468c8c2346671f6b465417d6464c7b3d4642c8ea4625a08e461d2cfc4617139e460f770545f0cb5b45e89c5645dc8d8145cfb2b645c70ab445bf42a245b7a609459c1d88459733f54590cb5a4576a3ab456d39394558234c454a6abe453c80244530ff6f44e5385d44b15d904486e32444543b6644363c40441f0b154419775443d931834391b9cc438880b24386f196438160874380ce22435927294354a442432df373
  | 6, 13 => 0x4edba5b14ebf8eaf4ebc03784e7e3d654e67a4954e2b8f8a4e25db444e19fc474e18aad44e11a79c4e104d5c4e10109f4dccdb544dab7cdc4da83a984d868cf94d706df64d4387ab4d3cba624d3139814d2f74d04cfe99ca4cfa1b324cf5d9cd4cf47dc54cedeacc4cc207954cb46cdf4c7768a74c6a6d394c5b16774c4f03154c1f97ab4c0699c84bfc22cd4bd2f1294b791dd44b7266994b38b29b4b3137db4b0c16cd4aeed4c64abc2d084a9409a14a8c00084a6f9d344a4ec00f4a2cf4f24a24966349c3ea6649c118cb49bc95e449b42f6749ad0c0e499d305f4995e515491a7cca48dd25c248d60bdc48bdf19b48a92a29489f355b487265d748410dbe
  | 6, 14 => 0x5601bdda55de5afd55a8691455a2a075556ff8b75547e332554397535532f47f551a2cc854fcb94b54c48152546c80795460e8b75453a178541b67095407ed0953f5799353e31fd353a8910d5376142e535a8c1f5355dc6e534354f75329f937531e138c5301ba5a52bc4f2c52b15e9c529ada145272d749526e8b6a522a80b3521497e2520e06c9520a4c4051e2937551e1c3e751c8754f5188f98951814eb5515ca51f513a7c325132036451277911511cd19d50fc70ea50ec74e050e5594550e217015084eb6c5070b4b7503fa7425014fdb0500522014ff25d8b4fefb5604fa696b64f7eb5964f45f8dd4f36a8fa4f17e9ed4f13b5634f11441f4ef7528f
  | 6, 15 => 0x5c16ee815c14adab5c105ab65bf3f2be5bf08eea5be6cb335b69a3745b5b18b55b38b71b5b1664ef5aff5cf45ad5f30a5ac8c95f5a698a7c5a3a34c05a1b908959cf58d259b7c5dd59abb65c59a5a37959869b55597a627359731f025966bcbc5965ddce5959fbf9594f185b5935f2d85916ad9958fc99d558f816ee58e90e9258e1c91e58c372a4585976c0584416a0583b8ff0582439a5581fa4415819d31858118ce657efe34557ed591d57e5053057a8c74d57a800f857a065a5578813f157739fe057733f9357423602573bf773573913f7573077e956fea4e556f5181f56ea267d56da3b5856d3635a565a8670563970d35626c73d5625c89f5619e38e
  | 6, 16 => 0x63d211fa63b8e0e263b5d134638bcb0a638a0c1f63788b3d636bb2776351d3b3632b311462fe4fc862915d78626ee82d62657a4161ff62d061f5c09961f48d4d61aa0c746199633c614f3d2a611226aa60e8a59660e1a5e860df8e6f60d17c1e60cfa8bd60913a9b606c85b36026d5da601235f45fd741b75f9de47a5f7f8cde5f7a2cb35f507eba5f40a30b5f3bcd5b5f337e2a5f22c40c5f207ad45f10b2e15ef62c145ec168625e81c4ba5e545e7c5e495eb15e39395d5dffffe75dee83095de7cbe85ddc3dc15dd3d9705db115b95d854b205d83e51d5d73e6ea5d6620b95d498c765d3756e95ce9e2115caf4e7f5cabef005c737ccb5c6f85395c2ffecf
  | 6, 17 => 0x6b4bdbc06b4843956b45fd8d6b2d61ab6b15673a6affe4996af061096af01f846aea61cc6ab95a526a8a9e796a6fe8176a1dc2d66a11d46469c575d369bf4175698be1a8695f5796692d96de692a549a69253ff16917f55e68a5529a689a7e816853d6376833f4b16832be59681479506813567f67d0f2636793ec5b67918a2c6748bf846741099567341cf7672990e86723e34a67219c70670f649166dfd91c66d9f4a866cc7de566b5930d66363952663472cc6621d62765fb3f7065c3bc5865c023346595a3c7657ecc5b656149946523195664c57009647f185d6471d8536467c4b1643bcb12643589ab641b4c946407f67563fff14163ffc1c263d33330
  | 6, 18 => 0x7266b21e722899327206e5e27204dc4a71f6c46271f52df671e1419571e117b571c4bba5716e3ff17167d63b715e2f1b7147175070e557e670c121447064e697705edff6705073217048d688703596b6702733177026a4b66fc353656fc260496fc02e7d6f99da086f8bd1fb6f37cccb6f1be43f6f130c416f0270236efdb1426eeb22ac6ed965846ebbc7d96eb8c4956ea190fe6e9aaffb6e6b327b6e20cb9a6e127c366e0ce8406e059f626dfce96c6df3a8266dda5ec46dbd23096db822146d91828a6d9020cb6d8bd4ec6d7b1e896cf46a376ccdcd166c9e8d496c84a0df6c7d25506c2814d66c1964aa6c1616c36bf371d96bd454586b5cca036b5ba5a8
  | 6, 19 => 0x7a4ed0b27a2360f27a134c4a7a0f48517a0806a079fcd36279fb0cd379d8852979b63bd279ab6921795943e0792a141f7924cee47907413278fd1a2078e5bc3778cea3c078c8c7c178c759c878c4492978b4f60878a4b60c78720f627849095777d9f84377c0b9cb7765347d7758ce98773930c1773843f9772f8192772912e676dbe08576ccd83976c53cef76b337ae76b0c82a7689d41576575b6b7649e0077634a67376244b0c7617ad4975dcd57775dc785d75d782a175cd8f66759fbe6d75975c057553144e7547ff6975347fec751b5430748c9cb874881f927485001f7400abab73a8733e7393cc0273774c1c7344437f728d54bd7281564c727e0865
  | 6, 20 => 0x831ba837831acfd782ed4aff82953fa282867ae5825f57088216735081cf659681bcd756818a2f98814a0f6b8143d521810252a181003caf808f1b5b8072afbf805210658047b8307fec20777fe6bc2b7fe2577f7f9efbc07f8cc0867f62b4217f17c1d87f0ca7ae7eee6efd7ee7a6677ecb957d7ea3af097e46a1757e3df12d7e2076297e07ade57e050aab7df748e37df175d97dd631057dce9c877db8a3807d96c0d27d7551747d6cdba97d5aa4df7d26d3167ce858337ccd03947cc755f67cb2de357cb1d1a97c9c049c7c40267e7bff01ff7bf765667baff10b7b84d4597b6395e07b506fd77b4c71a07aed0da57aecf1c17ae1eb097ab2745c7a68e2b5
  | 6, 21 => 0x8ad0cf538aceb8458a877a328a5dcc698a343b478a2cf1638a2872cb8a138ca889f7fbc789bd03a7893c8dfa892a7a668926020a892337c588d0e107889245b9886db9d2884f35fd8822085e87ffd5a087a2f95b87848a61877117cd876520fd8752edfc874f7bb78742365b8733604586e3004086dce9bb86d3249186cb87f886ba0207866493f08663bcba86409fd9863fdb6486257356862489c3861d8a12860859438602c54d85ec4934856f65578556609f84db3f7784c5bcaa84793d358468ddb18457dd748449c5d8841f889083ff3c1183eb3e5d83db255783d75e8a83c2805583b5349183a87d998383750b83829c14835da4d3835abc04834534f0
  | 6, 22 => 0x9292661f927d8a1892618d52925650e1923f70199217700991e3d45891d7e4ca91b5f40891b409b191a64293916c85bd910f4ba290b72c4d909c2ce990798cc49071ac90904144bb902dcd7c900b4531900b01e59003d3339001bed48fbdd8338f6d2d8d8f6cddfe8f551e938f2eb6218f27155b8ef9cc288edf865c8ed5ab748ec841908e9e98308e97a4ff8e8afcb88e89fa008e540a8d8e4828b88e457fbe8e1187bc8e083f988dcd129f8dc5f0718d9b51e78d814a6b8d7e08278d40dfab8d33799a8d0742df8cdc54a18cbd35948ca8917b8c450a768c322c8f8c2210848c1199e38bed52b38be4cc038bd521648bacf8b48b6ff3288b2b1afd8b0395bb
  | 6, 23 => 0x9ce595d49ccc3c139c76de299c1f9c239c1aa1189c1938909c06557a9be412859bcdf1409bc529e79bb01c539b865fc69b77b64a9b72a5109b5023a29b4ff8989a8cfa1d9a1f9c769a1089eb99f15efb99e14a2b99c77b5599c2fb3c99bdccaf999ddcd298fa57c198f2bb2898a08e68987f61ab983672419807e41597f4705597db83b097bd25b697b7a722979f7eae975a244497348d9e96ca129096bfe1db967da432966bc4d596644a71960f470395f5831195f0f0f495a07ec59599b780958f6af295510287954fc74a95482ab19533a296953095cc94fd2eef94eb797294d2f809949ee1f093e8cf3693b60d1d93a89849934bd77f92e681da929c0204
  | 6, 24 => 0xa7be4e76a7bae2b5a7692feba72e2f5fa6ff5e77a6f535a7a6e2e878a6b40f0aa6a73267a6798601a674ab1fa6670bf8a617fd35a5bf7563a5a745dfa589ca69a55af8a8a541ae18a507d2faa4fcdd8ea4ead9a6a4e1025da45f851aa459d77ca437aad2a432bc8fa4235379a40e30b5a3e855aea3b47d6ea2b751f9a285e7f3a24a854da1fe6397a1da96b2a1ae4700a19bde6ca16c3686a13deaa7a11365d4a0f4ebbfa0cc099ba0ca6832a06bd7d8a01dd215a0048a3c9feb4a129fd7adf39f5783c19ebac1659e5c61f79e5b08a99e112c7e9e0de6089dc57b0a9d937d489d8cbd289d86dd349d3b71db9d3204329d2dfef29d27d37d9cf79f539cf2ee63
  | 6, 25 => 0xb0306cc9afba07ecaf76c5faaf66b7e3af57cbadaf55dfa6af170be7aeff1c2daec5e1cbae966fb7ae962dd4ae3f64dfae3ba8e7ae1be28dae1b8f93adf71576ada448e6ad9adac9ad97e301ad9546d3ad7ecabaad7e9473ad675019ad4ada1aad3a561aacf73a6bacf24c17ac966fd4ac2eb177ac2116deac1ee57fac0f1778abfe4ab6abe7dc8dabe2af93abe0abb4abc1b02fabb64e6eab6a58f6ab64cf30aacabcc1aac41488aa8b451baa5426ccaa2d4474aa0ac631aa033b48a9fc634aa9dd9d92a9d91efaa9cabb5ba986c50fa96fda97a94c0af5a9037209a902abf1a8db2695a895ce83a892be35a871fab0a835d8cba82e3c32a81638a2a7cc665e
  | 6, 26 => 0xbca4ed06bca2d123bc865b24bc5c9e7bbc24632fbc15134cbbcdf3e0bbc12426bb9344f7bb87173bbabb67e8baa2632fba62b920ba55b145ba4c0f55b9f737b6b9f6c2c1b9e8d267b9d5aae3b9cff1b9b9c6c625b9b0a5a9b99cb93cb98a0a69b985009db95abca0b9097a58b88d6a10b855fa5fb7ffbc90b7c39616b7965c42b792fcc1b751b9acb729646cb70a2e66b70378d1b6fe90b7b6d14041b6b996e1b68d9660b66bc655b6698126b65ac316b5daaa3eb5234b8ab4931f91b47c2ccdb40bccfcb40974d9b3e41db3b3dad92ab3c969a5b365e77fb2bbf311b1cfcb33b1baf451b1623f3db14bc311b0f29158b0969f15b07751e1b05ee0eeb046bd60
  | 6, 27 => 0xc859f033c849636fc831ed54c81365ecc80026dac7f6e972c7dee861c7c2ec79c762af4ec6d76fccc6d3811ac63a11c1c62d303cc5e3961ac5a10eb9c51f3eaec51ca8a7c4c485b8c49f6f66c49b647ac49b152fc4856fe9c468a4f9c4518414c441733ec43bfc08c4266c8ac3da31d1c3b30f87c376940bc36e32fdc3052696c303226bc2c63298c286a98fc226b132c2125477c19245efc18ef7d0c1557cc2c116291ac0dab955c0ceeb71c0bda2e7c07b9e0cc009c46dbfdd1bd0bf9efc0abf04180ebe8e4a66be6e3ba0be5c9416be42b130be3372d8be2b87b8bde99272bdd9819cbdc3851cbd92a4d2bd880497bd1a7810bcfeb3febcd172c8bcaa8a54
  | 6, 28 => 0xd628af5ad6287913d61e54c3d5dc1de8d5c7386bd566b803d4935654d44058ddd40006c2d38d051ed37cf448d3753119d346b919d31faeb6d2ec826cd2eb1e10d2afc0fad25218e8d24569e3d21458ffd1e22b2cd192e7add1410f2bd104c6bfd0b7e329d070b7e9cffce118cff923f1cfd813ffcfc0bdb8cfc08771cf4d643bcf492fafcf236aa1cec1e1d5ceb30203cea007ffce68187cce51b5a5ce4d370dce46da03ce240600cdfcb439cd6708c2cca934a2cc9b3597cc792a77cc0cf3d2cb4a73f6cb196045caac5fc0caa3edaaca6ff9d0ca4cc978ca3c00b9ca1b0129c99e11f6c987905fc970225dc96d1838c8f05981c8bb78ffc8a5e75ac86d1477
  | 6, 29 => 0xe54bdee2e535de90e51d922ee44cbb21e43552a9e432f9a3e42db610e418dcaae3d856bfe3bda8dce35cd0e7e34654cee2d45c5de2a11c56e2895041e274046fe25df9e8e25344a0e22676d4e211023de15947abe1374eb0e0f37cb5e0adfb07e06e05bbdf6aec42df139509dee43b32deca3605de9ee2e2de5eebabde5a4849de36a013ddfd62dfdda39986dd32e1d5dcf65f7bdcf4df45dccb243fdcc2f419dc392ab4db8c6b62db79ec3edb61b97fdacf5d0edac6e743daa274e4da6eeecbd9f8bd70d9f61036d9df6eb4d9568233d9530fb2d8ddc3c2d8a89942d83b562ed7ed5b69d7d13fa4d7a900cdd78115e9d7326a7cd70574bbd68abdacd62a2680
  | 6, 30 => 0xf9d04ed0f98af614f9054701f8ef7365f86ce161f83a81b7f7e613a2f7ce0c39f78ba577f71d06d6f6f995def5d95b89f5bb8eaef5744e06f56f548bf49ba87ff47d9263f43885fff4241e2af4029985f3d7f7caf39f7558f31c231df2c63e12f2baf216f217a41af1dc9d60f1c8b647f1766fedf1357345f11df46ff0943f18f072cfbaf06e3431ef7169e7edd570abecf10eb1ecd2e958ecbd7b82ec8120f5ec530074eba23452eb8d48c3ea9aeb45ea95a7b2ea34a8dbe9fcc277e9801c1be93ed79de8837d25e864dc9ce7f26c21e7e5fc7be7e2748ae79795afe7827e65e6d68e5ce661ecd0e620cbece6192f53e5c5f45ee594f40fe5819200e563fa1d
  | 6, 31 => 0xffd7ecf4fefa8d68fef9461cfed4d303fec4ec02fe6d716efda9f5a5fd59b9f1fbf50cc1fbbca1fffb87bd84fafbfd88fae18456fac24d90fa8c0fccfa8a66e5fa5035fbf9d66c4f
  | 7, 0 => 0x16b4c83a167dd83815aafbc615118c4414bc681a14b23fdf14abc546137fdc2e12a80b8812a2c9fe1255020711722359115886ef11517b4b0ffda3820fdb77810f49110e0f4215a10f1082c50e7023560e5476780dff79080d8a78630d2f80320d066b980ca19b180c3ad85c0bf0396e0bde243f0ba2fd160b101f820af1ee9b09e86dfb09dfeacd09c790d609bd6021097b2278097385df094cab30093cbb2d08e11f6c06fa6a9606a6168f069e79f606779f470641460f0639a976062b20790612cec7058fe465058847cc057ad9f905616d1d053fdb7b0514ee4f04c33b85049d523e035bd33d0352024a0345a2390301517902a510990144182d008b727d
  | 7, 1 => 0x34c0d030348c761633214405316976a1315a125c315275c3312b9b1430e710b830d6ffe23059e93d2fddb75e2fda8cfa2f9f757d2f41e4922e6961b52db05b7e2d8b4cfd2d532f8b2d183feb2c267a9e2ba0e59d2b3f99ab2ac1145c2a8e38012a63329329ce8d8629af788e2966ff6c29116a5128b930c1287d5e912835f8ce2823b51a26e19bf92616333a2538f3fb242e517f23941d5b22bc7a4a21de4b0821c3601121bbc3782194e8c9208b2880204879841f7033c91f1124c81e8492181db20a241c8c6d131be856001bd883b61bb76bd81b8d7e7219fcdcbd19e066be19ba1ec419898e1c17fdb4a717fa5bd417e3da93176629e41720d1bf16bb06c9
  | 7, 2 => 0x4dccdb544d81105f4cfa1b324caa10e14c7768a74b5bf3624a9c29114a08bc2349b9123c49ad0c0e48f8b06447e3055c47971c9c466b12c6462662154617139e460f770545e89c5645dc8d8145812a0a45512d7b443e8d7143aa6ef042be05b742b403ca41f1931e413b5f0540a89afb407063f93fe1c5723f144ed93d6e2c573d3837b33d1f024d3c6da0a33c699caa3c62f9e53c08d0233bb8f7453b576e793b28c1d23b24bc923afda5203adc66a7399bc38338551ee13815205b380f406737bdd50337ba67653752c90a374878f837397a4e36dbc10036b08dcd369b9063365ed8e43654b14c3645a900362a5f563602a4dc35fb084335ad773a3587aec6
  | 7, 3 => 0x6f37cccb6eb024076e9aaffb6dfce96c6d6cc8776cee0d7a6ce0611a6ccdcd166c512b576bf371d96bca2ef06b6a5fa76b2fc32c6b0cda836affe4996a9a7a286a6fe81768f4ceb268cf3d366837ce9a6832be5967918a2c6779fa3d67219c7066e558d166c97f406631b1d6643bcb12638866ec626ee82d62674b946199633c60d0de43607d672f5f8491825f507eba5ec168625dd3d9705c83587a5ac8c95f59dec8c05916ad9958bbd60b58808c99585976c0573077e955ae3e4a5580c95554ce01505406ddd253e95e6253e31fd352247391520a4c40515ca51f50ec74e050ae33c7502e92735014fdb04ff25d8b4f66dc0f4f45f8dd4f36a8fa4e9c2b0e
  | 7, 4 => 0x935188d792f789349292661f928010ea920c23b390253ae59001bed48f6d2d8d8ebfa1028e8afcb88db76d598d4355498bf27ac28bed52b38a2872cb89bd03a789202c7387fdaa9c86e3004086db63a784db3f7784546d548387b1bc8355181c82168d29819395d981454d018112a5437fec20777fe9b84c7fa40e6c7f841ff87ec1478a7df175d97dd631057cf4cfdc7cb1d1a97c8fff5c7c3a39737bde9db27b34c34d7b00d6f17a58c20d791c2e5678fd1a207857196b7853142b77c0b9cb7649e0077620d9db759fbe6d752a9aed748120a374126c6673d4318673774c1c7353b39b7234d19e71f6c46271ef27c971bd70cc7167d63b704f9b9e6fb56d03
  | 7, 5 => 0xbd1a7810bcb27791bcaa8a54bc9aaea5bbacd8dab9c6c625b98a0a69b784616ab751b9acb656a56fb6522288b64a85efb623ab40b587319eb56b9880b4931f91b469ededb3515cf1b2ce1606b1c4b535aee8949fae962dd4ac6dc0fdac662464abc90794aba98c89aa5426cca8d480a0a892be35a848e060a835d8cba82e3c32a7be4e76a79e3fb0a617fd35a568b28ba56115f2a50cf6aaa4f920a9a413b06aa3e855aea1e0eebea16a22ab9fb6d0a99db35b619dabbec89d0893a99c21b0549befbffb9b02310999c77b55994ca46b98fa57c198f2bb289836724197945ce79774e46f9727f459963188df958f6af29587ce599560f3aa94d83cf593e75aab
  | 7, 6 => 0xff45136cfe6d716efc9b85adfb710033fb1f86a4fae0e8cefa8c0fccf8333900f71d06d6f4241e2aec8120f5ec4c3155ec224d2aeba23452e9f8bff7e874b84be7827e65e69c076fe57737f9e5543860e36264dde35cd0e7e34b7d3be34654cee2354b11df16e2f0df139509df0f4657de5a4849ddfd62dfdc466ec9db51547ddb303c9fdacf5d0ed88393c4d8310eedd7c2ee4fd70574bbd6b34f7ad628af5ad62112c1d3887c6dd1e789e0d1e22b2cd0d157b6cfd813ffcfc0bdb8cec1e1d5cd6708c2cc33711ecb17515ec9c5acbcc970225dc8a932b8c8a5e75ac859f033c400a038bfeb6912bfbf85dbbf04180ebdc0bc7ebd52b618
  | 8, 0 => 0xe2354b11ddfd62dfdb303c9fd37ae575d0d157b6cec1e1d5c859f033bcaa8a54a7be4e76983672417bde9db26bca2ef067219c70578aea253f42ac8c3c6da0a33c08d0233b576e792c66de4114de6d040bf0396e058fe465058847cc05616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xafaa0000afaaaaaa0000aaaa0ff000000ff000000000ffffffff00000000f0550000f055cccc0000ccccaa000000aa00
  | 0, 1 => 0xf0f000000f0f00ff000000ffff000000ff00a5a50000a5a5333300003333f00f0000f00fffff00000f00f0000000f000
  | 0, 2 => 0xcccc00003300a0000000a0000faa00000faaaf000000af000aaa00000aaaffff00001111f0f00000f0f0999900009999
  | 0, 3 => 0xcccc0000ccfff05500000000c3330000c333cccc000022225aaa00005aaaffff00009999ff000000dd00cccc00000000
  | 0, 4 => 0xf0ff0000f0ffcc000000cc00aaff0000aaffff000000cc000f0000000f000fa000000fa0555500005555ff00000000ff
  | 0, 5 => 0xfcfc00000000aaaa00005555cccc0000cc00ffff00000303c3c30000c3c3f0f00000d0d00f0f00000f0fffcc00000000
  | 0, 6 => 0xfff00000fff5faa00005faa5a5a00005a5a55aa000055aa505500005055ff000000cf00afff0000afffaa550000aa55
  | 0, 7 => 0xa5000000a500cfcc0000cfcccc330000cc330f0c00000f0cf0f50000f0f5f0f00000f0ffa0550000a055cfee0000cfee
  | 0, 8 => 0xcf000000cf00ff0000000000eeee0000aaaaaaaa00008888111100005555a0a00000a0a0f0050000f005f0a00000f0a0
  | 0, 9 => 0xcccc00003030a5550000a555cccc00008888f0c00000f0c0ff5a0000ff5aeeee000088880ffa00000ffacccc00003333
  | 0, 10 => 0xfff00000fff0cccc0000c0c0cccc0000cc88ffaa0000ffaa55ff000055ff333300007777333300003300f05f0000f05f
  | 0, 11 => 0x88880000888855000000550088880000ffffff500000ff50dddd0000dddd444400004444f00000000000cccc0000c000
  | 0, 12 => 0xf0f00000f0a0aaaa0000000000000000eeeeffff0000ff00fcfc0000fc00c0c00000c0c000aa000000aaeeee0000eeee
  | 0, 13 => 0xffaa0000ffa0eeee0000cceef0fa0000f0fa00000000f0fff0f00000f0c0f0fc0000f0fcc0cc0000c0ccffff0000aaaa
  | 0, 14 => 0xff080000ff0800000000aaaa88aa000088aa0c0c00000c0ceeee00000000fffa0000fffa333300003f3f030300000303
  | 0, 15 => 0xcccc0000ccc0eeee0000ccccf0f00000c0c0313100003131ffff00000033f0100000f0105f0000005f00a8a80000a8a8
  | 1, 0 => 0xffff000000aaffff0000f000f0f000000000ff5500000000fff00000ff000aff00000aff331100003311fafa0000fafa
  | 1, 1 => 0x333300003232f5f500000000ff000000af00cccc0000ccfcf0400000f040fccc00000000ffff00008888f0f00000f080
  | 1, 2 => 0xffff000000ff00ff0000000033330000222200a0000000a0f3f30000f0f0303000003030ffff00001010ffaa0000ff88
  | 1, 3 => 0xffc00000ffc000ff000000cc00000000fcfcffff00001133ffaa0000ff00000000000f0ff0f30000f0f3c0c40000c0c4
  | 1, 4 => 0xcc440000cc44a8880000a888ff0000000f00fc000000fc000fcf00000fcfff0a0000ff0a0f0f00000f3ff0f00000f0f5
  | 1, 5 => 0x3333ffff0000ccccf0ff00000000f0800000f080005500000055ff000000fff00faf00000fafffff00000aaa
  | 1, 6 => 0x2222f0f00000f000ff000000f000f0ff0000f0fa0f0a00000f00f0cc0000f0cccccc0000cfcfffff00000a0a
  | 1, 7 => 0xcccc0000c8c8f0ff0000f0f0ffff00005555feee00000000ffff0000cfcf0f0f00000fffafaf0000afaf0a0a00000a0a
  | 1, 8 => 0xf5f5f0500000f0500f0f00000f00cccc0000c0cccece0000cecea0aa0000a0aacccc0000cfccf0f80000f0f8
  | 1, 9 => 0xcc000000ccecec0000a0a0f0000000f0a05f5500005f55000f0000000faaaf0000aaafc8cc0000c8cc000000005555
  | 1, 10 => 0xf000000fffffffc0000fff0ffee00000000f0e00000f0e000aa0000ffffcccc0000ddcc0f5f00000f5fccff0000ccff
  | 1, 11 => 0xffff00000333f5000000f50005050000050500af000000affaff0000faffffff0000f0f0aaaa0000a0aaffa00000ffa0
  | 1, 12 => 0xffff00002222333300000000cfce0000cfce0f0a00000f0a00000000ff00aa880000aa88faaa0000faaaff0f0000ff0f
  | 1, 13 => 0xff55303300003033ffcc0000ffcc505000005050cfcf0000cfcfcccc0000fcfc00000000ccccff100000ff10
  | 1, 14 => 0x555000005550afaa0000aaaaecec00000000fcff0000fcffff550000ff5500fc000000fc0f0500000f050a0a0000ffff
  | 1, 15 => 0xaa0a0000aa0affee0000ffaaff000000aa00aaa00000aaa000f0000000f0ffcc0000ff00c4440000c444ffff00000088
  | 2, 0 => 0xfffc000000000000000000ffffff00000a00111100001111ff880000ff88bbbb0000aaaa22220000222200000000fccc
  | 2, 1 => 0x555500000000fefe0000fafacccc0000cc0cf5f50000f5f5333300003030ffff00000003ffff00000500ccee0000ccee
  | 2, 2 => 0xfcfc0000fcccfaff00000000ffff0000fafaf0f00000a0a03333000033ff5f5f00005f5ffffc0000ff00ffff0000ffaa
  | 2, 3 => 0xcc880000cc88ffff00001313ffff0000ccffff440000000088ff000088ff0f3f00000f3f33330000333000f5000000f5
  | 2, 4 => 0xc0800000c080fa000000fa00ffc80000ffc8ccec0000ccec5fff00005fffee000000ee00eecc00000000ffee0000ffee
  | 2, 5 => 0xffff00000f0fffcc0000ffc0f0a00000f000cccc0000ddddfefe0000fefeffff00000c003f3300003f33fcec0000fcec
  | 2, 6 => 0x3b3b00003b3bf4f400000000f0e00000f0a0ff330000ff00330000003300ffff00008a8afccc0000fcccc0000000c000
  | 2, 7 => 0xcccc0000cffff0f50000f0ff333300003000c0cc0000c0c000330000003333330000220011110000ffffcccc00008800
  | 2, 8 => 0xf0200000f020ffff00000fff0fff000000000f0000000f0fc4c40000c4c4fffc0000fffccecc0000ceccff0000005500
  | 2, 9 => 0xff0f0000ff0000000000ececbbbb0000333303330000fffff0000000f0ffaeaa0000aeaaf0ff000000ff0f0f00000a0a
  | 2, 10 => 0xf0000000c000f0c00000f000a0ff0000a0ff00770000007750ff000050ff003f0000003ffffa0000ffaa00000000f0f0
  | 2, 11 => 0xeeff00000000f0aa0000f0aaf555000000000f0f0000000000330000ffffcccc00008080af0f0000af0ff0ff0000f0fc
  | 2, 12 => 0xf0300000f000fff000000000f0a00000f080ffff0000fff00f1f00000f1fff300000ff30fcfc0000fcfc0fff00000f0f
  | 2, 13 => 0xff000000ffaacccc0000cdcd0f3f00000fff0a0000000a0000000000ffccf5550000f5555000000050000033000000ff
  | 2, 14 => 0xc0000000c00c8c80000c8c8005f0000005fff220000ff22f0f00000f0f3fffa0000fff0000000007777033300000333
  | 2, 15 => 0xccff000000ffffff00003300055500000555ffee0000ff000f5f00000fff000500000005fff00000ffc000ff000000aa
  | 3, 0 => 0xfcec00000000efef00000000c0c00000c000f0f00000f0e0fff00000ffa0050000000500fafa0000faaaa0a00000a000
  | 3, 1 => 0xf5f00000f5f0eccc00000000aa0f0000aa0f8a8a00008a8a0f0f00000f0cf0f30000f0ff03030000ffffcfcc0000cccc
  | 3, 2 => 0xffff0000001100000000ffeeeecc0000aa000f0f00000f0a55f0000055f0cece0000cccc0f0c00000f00ffff0000dddd
  | 3, 3 => 0xaaff000000ff50f0000050f000fa000000fa0fff00000f00000000003300abaa0000abaa000000003030ff000000ff30
  | 3, 4 => 0xdcdc0000dcdcffff0000a000ffcc0000ccccffff0000a0a0000000000f00aaaa0000a0a0aaaa0000aa0000ee000000ee
  | 3, 5 => 0xccc00000ccc0ffff0000fc00ffff0000cc00ffff0000fcfcdd000000dd00ffff0000eeeeeeaa0000eeaa554400005544
  | 3, 6 => 0xddcc0000ddccffea0000ffea115500001155fffc0000ffccfff00000f0f0ffff0000ffcc00000000fafaffff0000aa00
  | 3, 7 => 0x5f5feecc0000eeccffff0000c000ffff0000f8f8ffff0000aafffeee0000feee8c8c00008c8cfc000000f000
  | 3, 8 => 0x10100000101000ff00000fff300000003000ff000000ff55ffaa00000000feaa0000feaa00000000f000ffff0000c0c0
  | 3, 9 => 0xffee0000ffccbbaa0000bbaaff000000fa00aaaa0000ffaa545400005454ecec0000ececaaff00000000ffff000000cc
  | 3, 10 => 0xfaf00000aa00faea0000faeafcfc0000f0f0e0e00000e0e0aaee0000aaeeff0f00000000fac80000fac8332200003322
  | 3, 11 => 0xf0000000a0008f8f00008f8fffff0000eeccffec0000ffecffaa0000aaaaaaaa00000a0a00000000fff00ccc00000ccc
  | 3, 12 => 0x50500005555ffcf0000ffcfcf0f0000cf0fffff0000ff88fff80000fff8f0f00000fafa0000000000f0c0f00000c0f0
  | 3, 13 => 0xf4f40000f4f405ff000005fffaf00000faf0000f00000f0ff8880000f888eeee0000e0e0ffff00005050ffff0000f0ff
  | 3, 14 => 0xaaaa0000a000ffff00003030cccf0000cccf0f0000000000cfcf00000000ff030000ff03baba0000babaf8000000f800
  | 3, 15 => 0x500000005000ff000000f0ffff0000e0e0f0f000005050aabb0000aabbffff00004444ff0c0000ff0cffe00000ffe0
  | 4, 0 => 0xeeff0000eeff333000003330ccfc0000ccfcfafa0000f0f00000000055ffffcc0000f0c0ec000000ec00eee00000eee0
  | 4, 1 => 0x303ff000000ee0000000000aa00ffff000000f0cccc0000eeeeffff0000aa88c8880000c8880a0a00000000
  | 4, 2 => 0xf0f00000fff0050f0000050f0f0f00000c0cd0d00000d0d0ffaa0000eeaafccc0000f000ffff0000fffc000000000fff
  | 4, 3 => 0xffff0000ececdddd00000000aafa0000aafaa0f00000a0f0afaf00000f0feeec0000eeeccfcf00000f0fffff0000fa00
  | 4, 4 => 0xfaaa0000f000ffa00000a0a0fca80000fca8fafa0000aaaacfff0000cfff00000000000f010100000101ee000000aa00
  | 4, 5 => 0x110000001100fffc0000fcfccdcd0000cdcdffff0000ffeeaeae0000aeaef1f10000f1f1000000000055efef0000efef
  | 4, 6 => 0xfcfc0000ccccf0f00000fcfcffff0000fefe55550000444411ff000011ffff000000fc00eaea0000eaeae0000000e000
  | 4, 7 => 0xfafa0000f8f8fffe0000fffe008800000088ffff0000fcccfefe0000eeeeffff0000f0a0fff00000faf0fefc0000fefc
  | 4, 8 => 0x1111000000000033fafa0000faf000000000a0a0fefa0000fefaeeee0000ecec070700000707ffaf0000ffaf
  | 4, 9 => 0xfcf00000fcf0ea000000ea00ccff00000000ffff0000eeaaffff00000c0cffcc0000aa88ffff0000ee00f3f00000f3f0
  | 4, 10 => 0xabab0000ababfefe00000000030300000f0ffff00000fcf0fefe0000fcfcf0f00000a000ff440000ff44a0800000a080
  | 4, 11 => 0xe0e00000a0a0aaaa0000eeeef0f00000e0e0ff050000ff05aaaa0000fafafafa0000eaeafaaa0000aaaa1f1f00001f1f
  | 4, 12 => 0xf8f80000f8f8ffff00000055f0a00000a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0200406400c0d0740640341107006400c0d0041b40680d044104064110600640341105c06400c0105815400c010501340480d04410403c010180e400c0d0300b402801018044024080040740040601404400c02004004
  | 4, 0, 1 => 0x34080042e4080110b40640b00d0ac0640342a0600640800101829400c0101c1340a02709806400c0200425400c0a004214090180182340800800406400c0800407400c0101822400c010840540801107c0640081e004064
  | 4, 0, 2 => 0xc38018154004070dc0440342b01804400c08004364044010b80e400c010d40e4034010d404400c110d00b400c080043340c81106006400406054044034010b829400c010c415400c110043040340f0042140342f0ac064
  | 4, 0, 3 => 0xc4100406400c4000434400c0801c0b400c010303f400c010300e400c01084154080110042140243e01837400c0a0040640443d01804400c020180b400c010180540a0260183c400c3b0043040803a00406400c08004394
  | 4, 0, 4 => 0x44480180e400c0200416400c08004344044451100e4034480182940240101c37400c01018494034081200640a0470182941183a0b40640344511029400c0100015400c110c00b4034081144440341111043400c01108154
  | 4, 0, 5 => 0xc0101c3740444a0180e40341113c06400c0d0044e4034111342e40341104004400c400043040344a01829400c0101c1640a02601823400c0101815400c4c0f406400c4b0043540340812806400c010183f400c010d0294
  | 4, 0, 6 => 0xc0200442400c500040640a01111c06400c02004214024080f8064034111282140c81801829400c0101c15400c1100439400c010c029400c010cc37400c0d0040c400c080043040341112021409027060064
  | 5, 0, 0 => 0xc6017c29039403150080045e5034110045d085403170010842950341116c5a01140d020591600650342d0182901140315c0815806500c54020550194030ec010180e500c54004530a54090343e01823500c0d018520a54030200101c29500c0d020061454030340101c295
  | 5, 0, 1 => 0xc6f020010194030446e0180e50346d00406011468020011980e503401018231b1428034080180b503408134061994031ac010180e50441f0180e0114031a8690180e51a00d19c011994110040603865500c240040608d464118080b406500c0d18c62019403004250a4615
  | 5, 0, 2 => 0xc0d044010c14031500800478500c77004060a540d0444d01876500c11180750394641186b00406500c0d0f8061d1403034061442950447309806039403034081a406500c7210001001403044061c40e500c1116c5a03940d188061c004500c54020010014030b4060a40e5
  | 5, 0, 3 => 0xc11018810394641182d01829500c0d200010d540800406038045150080180b0114030447f0180e500c0d0207e08540315c0101837500c0d0200602d4111f4180180e500c0d044061f140000c110043441ec0d044010854030347a004065034670040601140302001018795
  | 5, 0, 4 => 0xc62018700394030348b0042150348a020620194890348800406521c0d0440602d4030f8060002352180d2140602d484034080042150344d018660a540320c01018375020010845e0114120341100421500c11004060c14031b4010180e500c0d0440103140304401018825
  | 5, 0, 5 => 0xc11160060394030346901829500c67004060394030340801895517011004210114031500100029500c2700406251403034930189252440d044010194032400800406500c0d0440623d40d2380800421500c8d044010194540440114c04500c0d0448c01940d0440101c045
  | 5, 0, 6 => 0xc270040627940d044010849d50240d0440101949c03411004065034400042101140d0207e1cc065034801080b01140309c6901861500c9b02001019403150110b400503485158062694280349900406504401094610114111805f03804500c0d0ec980194970440602c965
  | 5, 0, 7 => 0x442d0180e01140303401018a352100d004210a54032880800406500c270180b18540303401018a150000303411041003034a00040651904619c0101940d0444512806500c110185203940327c08004215004060a40e0114030347e08429500c0d0180b0a54030440101c0e5
  | 5, 0, 8 => 0x2b41100421039403034ac00421500c08004062ad4030349900406500caa0200101940303401084a950348e004210a54a80340800406500c0d020a70194280344c004065034110185101140315008004a6500c0d0f8070a54642941100406500ca409c0101940315c081805f5
  | 5, 0, 9 => 0xc0d2d00101940303401018b350000d0444a01900315c080b406500cb200406039403034112c406500c0d020560854b0004060a40e503411060212bd4030340625429500c4000421039489034081800652b80d044730854032004202c0e50a00d0440624940d09c01084045
  | 5, 0, 10 => 0xc0101c140a54030342d018ba500c0d0443e0854280340101823500c0d13001019403004b9050b8500c110185103940d044730840b51ec0d264010194272b40800406503411060062dd48909c010180e52240d2d80101940d1f873018295034b52145601940d09cad004065
  | 5, 0, 11 => 0x3427004c20114ad044013080e500c0d004330a54030341130406500cc000406039403034802fc42500c720200108540309c010840e500c0d2d8010854032f8010180e515011004000114bd0341113406500c320440101940d2f00800406500ca2004060a54bb03411060065
  | 5, 0, 12 => 0xc273240603947b0344c0040652240d004060dd489034600182950444d0186603940d02001198c85190460440614540d04401084c7500c0d3182102d40303401084c5500c0d0180b0f14680341119895500c080940602d40309cc40180e500c0d29c060a5403034c32e4b85
  | 5, 0, 13 => 0xc110041408541100406038d3500c0d044d20194030200101823500c0d004063454280340809806500c273400633d403034010182352b80d044ce01940d3340101804500c0d004210dd40d2140813406500c0d004cc08d40302001018cb500c08004ca01940303456084295
  | 5, 0, 14 => 0xcde0040637540304401084dc500cdb004c20394da034850840b515c080040601140309c013640e52c00d0440602d40d0440625404500cd80200108540d004060a4d7500cd60200101940309c013080e509c730040603940d2d87300406500c0d1007e0194d5034d4004065
  | 5, 0, 15 => 0x24270040603940d004062e804539c0d04406399403034e5018e450240d0443e01940d04418110215210110042103940d0442d018e35034011982932140315008004e2500ce1020010954032940101837500ce00040708d4df0341100406500c111f8210394030440602c0e5
  | 5, 1, 0 => 0x240d004063154a20440101804500c720200110940d2144d01829500c27004060594030344c0840b52381100421039403034eb08474500c010182304d40d1cc01018375034113a8063a540328811004b9500ce804401019403034271f80650240d0040708d40302001094ab5
  | 5, 1, 1 => 0xc541000002d40309c01018f250447e1cc0603940303401018f150348a004060a540d04401084f0500c0d2d85501940d0bc113ac06500c0d1340608d40d044010186c500cde0440602d40d04401018ef500c0d09c063b94280342601829500ced0202608540315008004ec5
  | 5, 1, 2 => 0xc140180b0a54f8044010180e500c0d3844202d40000c0200406400cf3044013dd403034013d823509c01018000114d5034110042150a0540200101940d04456084045034803d401109403004062e80e50240d004060dd4033d0690180e5034e1004160114033cc01018235
  | 5, 1, 3 => 0xd03004060dd403034114090150341100406401403004063fc2350348021456019403044a70180e500c0d100560194033f80800406500c1100433039403034080b421500cfd0040608d40315008004fc509cad004063ed4033e80816006500c0d0840b08d403034083e4065
  | 5, 1, 4 => 0xc111582103940309d080180e500c0d200010314271a40603804500c54004160dd4ad0040608c0e500ce10041603950715c08004065034081807317d4033b42608429522411180060394030343b00421519046004062e94460440602d0654140d004060a540303411041045
  | 5, 1, 5 => 0x9c0602c0e011403034080190b5034b60180b011403034271580652185900406039428034eb0182952b80d0204d0194030346b0042154280d0440101940d0440108465500c010185e0dd4280348000442500c5402001019403004070002354240d044010194111ccd00180e5
  | 5, 1, 6 => 0x34111cc260854030040608cfb500c0d044211c54030340101805500c080f80608d40d2000144804500c0d0b4210a55110bc0800406500c0d0f80608d5103f411004665034b62142d0194bd034080050f500c0d438011094030350d01829504401018d70394030350c3b00b5
  | 5, 1, 7 => 0x34111f4180854030341101919500cb60180b03940d0180b0dc0450240d0180b08d40000c0800407400c01018294614030351718806500ca230c060a540d1807317c295044011980e32140d458270040654540d450011994033800602c23500c0800406015403034b6019135
  | 5, 1, 8 => 0x4780d04401019403200014480e500c0d0190b0a5403150081340654741106006039428044260180e54700d044010854ae0344d01829500c5c02001019403020010191b500c0d044212054030342b018705044851340603940d0200108404500c0d0447f085403034010191a5
  | 5, 1, 9 => 0xc0d30c0608d403045240180e500c0d3840148d40309d2200406500c27004060dd40302808004065190462d80602d4ed0442608404503408484010194bd0340143c29500c0d028010194034800847c06522408004060394030343b00442500c010500608d40303462084705
  | 5, 1, 10 => 0x3401084290114030348013442500c0d1006017d487044010840e500c0d0192908d4033b44009806500c0d4a127019403020010840e500c540202102d427004060386c500d2609c010194031501100434500c0602c370394030341116021500d250200101940303467004215
  | 5, 1, 11 => 0x3521004060a5403034eb0183c500cde0200108540300801018ab500c060000b08d489004060a40e54a80d0040608d4870342700406500c540200109540d0442d08404500c0d394060a543a0040603804500c5c004060a54030343a0180b5368851580603940303411084525
  | 5, 1, 12 => 0x341117d04011403004210a40e53680d03c010194030ec0101800500c0d09c6017d4b00340108429500c54004ff0a54034804c09806500c0d1002d019403020013080e5020730040603940d0452c198c850352b0bc62019403150d400400500ced09c26019403020d0018cf5
  | 5, 1, 13 => 0xc0d2f8010855101180800406500ce00440101d4111807317c0e500d2e0200101940000c110043041ec0d044010194540200105804525c0d0442d01940315ce100416500c0d044211455030200101804500d2d004060394030442d0840e5034110190b01140d0bc08188065
  | 5, 1, 14 => 0x2b811134060394030340702c2952185716401019403034b902cb8500cd00182933d40903411004075190460442d08540337801084295020010185e011412034110040654c80d004060a5403150081080b500c0d09c2d01940d4c48a4c006500c0d0207e01952f034110b4065
  | 5, 1, 15 => 0x4060dc23011403150114e000500c0d019370a540d0bc6201829500c0d2200101945c044010180450343a2140101940d4d81100421500c010182318540d2380800406500c110190b039403170c600421500c0130829039473004060a40e500c0d4d4010194034d011019335
  | 5, 2, 0 => 0xc54004140a5510118110b406500c0d0442102d40303401030dd5034b1018290114030347e0182954bc0d134060a54680341112806500c0d38401449409004060a40e500c0d044064e940d044010189d503408004064e540d10001018045034110042134d403034111a4215
  | 5, 2, 1 => 0xc0d004062a548915c080040650348e004060a542809c010180e50a00d2d8010194030453c0180e500c084200603940d020734c006500c0d018ee0a540d0447301933500c08098064ed4030204700406515c2804426019403150080000b5044010840e01140309c0114c215
  | 5, 2, 2 => 0x200602c0e0114030340815806500c570180b0dd403034084fc06500c72020013f1403034111a4c250452100406039487045080180e509c08004060114030353e00406500c40004060394540447300400500c0d020064f540d09c0101804500c0d2b001019403288012e4b85
  | 5, 2, 3 => 0xa00d004060dd403151314c006500c0d004423754ae03418018235044013080e01140309c013300e5034111f873085403034113080b500c114202518542c034080040653781100421011403500080042150480d0442102d40315c0800421500c6d0180b0394030440101c005
  | 5, 2, 4 => 0x240d0440602d403034c60180b500c0d00406315403420060a40e500c540200148d4030200101c23500c54004310dd4030340101c2350341150c21011403098060a53b500c720200101940309c010180e500c540000b0a5403508a418806500c0d004212e940303541018235
  | 5, 2, 5 => 0xc11004302ad42f044620180e50a00d1300602d4033cc1100425500c2700400085454004060dc04500c540080101942c0340101829500c0d004060dd464080110040653685421401001403004065100e50180b0a40e0114030340807c06500c540445500145702073004065
  | 5, 2, 6 => 0xc0d2d84d01940348011098e2500c5413001001403034012e4e4500d490200101940304401018dc500c540441602d52f0340101948500c0d51c01019403360080040655180d004065154860345900421500c080180b2ad403034990180b5034272b46901940304401050065
  | 5, 2, 7 => 0xc270040030948e044010180e521c0d020010194030341118010500c11018ee0394030341f01829500c01050060594030440114cab5034272b40602d40309c690840e503401018e40114030354b0040650a011340060394030340152829500c111f8060394031710c004ec5
  | 5, 2, 8 => 0xc540040008d403150081600650a00d0442608540d044010194e500c0d0214d01941142006038045034112144d08540331801018ab52240d0440641140309c2102c0e500c0d2d82102d4032f80602c0e5150110000b01140d020010194c508011004064194032880602c295
  | 5, 2, 9 => 0x40608c0e0114030340602c23503411134065414030342102c37500cf30445e02d4280346b0040652b80d020450194030200602ccb52b80d0440610d40309c693080e509c01018fb0114ae1500806006500c0d1a40608d40315001000d1500c01018e403940353c01018235
  | 5, 2, 10 => 0x2b80d200181094030040654c29500c0d534060a54da0348515821500c54020014494030ec0800406500c08004065494570200602c04521c27004061854030343b0040650348a0200602d4035440800406521c0d004060a540309cc202c0e500c080180b08d4030340602cd15
  | 5, 2, 11 => 0xca20040608d403004070502350000300406015003558010180e500c1100801019516044010180e5034081cc010854ae0344501829500c110055518540304401000ab500c01094060dd4030346b0040650341107c0601142c044010180e5034110040619540302001019545
  | 5, 2, 12 => 0xc01050060dd4033b4260183c500c2701929039403034010c4135034081642d0194033cc3b004065034080040656d4030440108518500c0d0215a019428020010180e500c015640608d403560010180e500c1107c0603940d0215706006500c0d0043308d40d214b10189a5
  | 5, 2, 13 => 0xc0d568060a54030340103042500c080042117940d2284c00406500c0d02060111403020010180e500c540200602d4b0034080040650a00d130260194030346700406500c54044010c140000c0a00406400d03020010854641181107c06503473004210a540303528188065
  | 5, 2, 14 => 0xc5c0440108540303401018155034081340601140d0447317d045034010182956d41157c010180e500c110200101d403578010180e50342004401019403034110040750355d02001085409034010842954bc0d0180b571487044010180e5034111cceb019486214010180e5
  | 5, 2, 15 => 0xc0d0040658d40d0202102c0452c00d004060a54033b44c09821503411484010854030344000421500c0d2004202d403004210dc23500cde02001019403588080180b51181107c064194030440109461500d611a406039403004065800e500c115340603940302001018155
  | 5, 3, 0 => 0xc080840b03940d1007300406500c0d09cc401940309c0800421500c0d09c0108540d134060a404500c0d044061454030356500406500c0d180440a54000340f00406400c0d19c4d019564118110b406500c0101829039403034b20040652b8111140603950703408004065
  | 5, 3, 1 => 0xc0d2d87f0194111cc010840e500c08004065a1403035670180b541c0d004060a540d0840b0a404500c113402133d5645980800406500c5c318010194da034850190b500c0d0212c01940d004060f00450348a0202601940302001084f7500cfe0440100140337801018295
  | 5, 3, 2 => 0xc0d36c013094645980800406500c115680603940303427004d9500cc600421039403004060f00e50344c004065ad4030356a00569500c270200130940303427004c25034271cc0101940d0bc1118821500c01050062e140315001564295024010183708d40d044010182e5
  | 5, 3, 3 => 0x343e018290114090342700406500c54100010594031500108437515024044180194ae09c180180e500cf309c010854030352c01829503531228620194030344015406500c0d004075b1411004060395b500ce009c010194460442d01906500c2102c2903940309c01018535
  | 5, 3, 4 => 0xc0d004070dd403034f41a406500d200451f0014ae0341801837500c0d00421391403044601100e500cfa004060dd4032f93c0180e500d40020010194da214010840e500c0d160060dd412034110180b52c0110040603940315c08004065034240444501940309c0101c0e5
  | 5, 3, 5 => 0xc0a0040632d403034115b8065034c30182901140d1000602c04500c0d044010cd4032d82d0180e500c0101c060dd4030ec01000ab500c11098214ed403130010840e50444d0180e0114030440101c14500c08004070dd4032900101823500c0d004065b5468034114b0665
  | 5, 3, 6 => 0xd720200101940302001058ab5035314c0060114031500110837500ce10044203940d04460019715190462d82d01940309c01018005034111ccd00194110840b03804500c27004213ed403035300197052b4111a406039403034e1004165034801f41801956f02001018045
  | 5, 3, 7 => 0xc0d5cc0101940309c01308fb500c0d0044239140309c690180e500c0d5580108540315c080840b500ced11c060a54031500800569500c400180b0394b0034c3018295034270180b01140338001018e452b4110180b0394031512600442500c010842303942c03411004215
  | 5, 3, 8 => 0xc6a004210394030352b5d84254740d044180194031500100037500c0130823039403430013b00e52d8010180e0114030340702c23500c08004065d54031c8080180b500c270180b039403034b60180b500d74020010194030344202cdd500cfa0202d0194030452c0180e5
  | 5, 3, 9 => 0xc010181608d403044140180b500c0d020010854030347e01823503408004065c54090040608c0e500c0d0180b0dd4030343e019775034460204d0194030902700406500c0d430012e54030352b1887852b80d1ac18019403264260193b500c573180108540d0bc080180b5
  | 5, 3, 10 => 0x21c6d0040603940303408004c2500c0d1305601940d1184d01829500c0d004060314030440108553500c270043303940d0bc0602c29500c27004065e1403130260193b525c11004065e140300406000e452180d214010854033b4080b406500c0d004072e1403360080180b5
  | 5, 3, 11 => 0x5f0081cc01019403034010197b500c01018372ad4ae020180180e52a00d004060dd403020010197a5034d4004060114031b40109461500c2700421185403020580180e503485004063154030e8010180e500d7902001019403034010842952b80d0444508540d004060a5715
  | 5, 3, 12 => 0xc0d0ec0602d4030217f0040650342f044062494033b40847c06500c0d004c20a540d04401110c850342f1300101940303456018235190460e801019403004060a482500c0d0187c0a5403044010191855f80d044063994031503b0040050240d02001019403034010597d5
  | 5, 3, 13 => 0x240d004060a5403020010942151a00d0206602d4030200101982500c08004061794030440002cab52b818018290394030346b0180b500c1100406015403150081f806500d42130260194031500800416500c27004c21854030358100580500c8d004060a540303408154065
  | 5, 3, 14 => 0xc0d1000101940360c0800406500c0d154060a5403004060dc2350bc110180b0394030341139406500c270044218540000c0101815400c5c0440101940d044010855b500c010183732d4ae0341111442500020044010190030341156821500c0101c29039403004b92e00e5
  | 5, 3, 15 => 0xc11310060394ae1501106000500c0d09c01331403020690180e500cf3020011794680346602c295034850202d019403044010840e503424020180194110040603971500c0d45d8501940d0200602c04500c11028010194030358400406500c54004160a540349801018235
  | 5, 4, 0 => 0xcdb0200101940000c0d00435403411114062bd40303401448dd500c08004063dd403034b60b421500ced0980608d4031500815806500c27004001854031c92600442503586004060a540309c0800406500c32004060a5403034270040652ec0d060060a54ae03411114005
  | 5, 4, 1 => 0xc0d020bf0194ae15c0806006500c01050210a54680344c00466500c6901829039403044013640e500cf30045e0a5464118080180b500c570205801940d0440f004065034850b4060a540d090180182950358710001019403044013080e50340602c290114030346017c235
  | 5, 4, 2 => 0x190460180b0a54030041401842500c1115406039403288012e42950240d0f8060a54031500101837500c0d628010194033cc2700406503408004066254031501100414500c0d09c6908540303588018295034112c406011409044010180e500c0d20056109403318010180e5
  | 5, 4, 3 => 0xc540206017d4090340108423500c4c0040603940d004060a5895034111140611140000c0101c37400ce00042108d403034271a4c2500c08004063914032d0010180e500c01018370154030346063029500c0d0040639140d0bceb01829500c0d2fc060a5403034010198b5
  | 5, 4, 4 => 0xc0d558010194030343e18806500ced20026109403004063440e500c0101823039403004210dc0e5044850b40603940363c08004215090110600603940d0218e0040652100d0442102d4641184c0040650440602c0e01140309c01018fb5584620180e011403044010198d5
  | 5, 4, 5 => 0x6400d04418019403044bf0180e500c573180101940309c6901800500c0d09c064a54031500800431500c0d188065c14030040008423500c0d604011094030340602cba52b80d020180854033e80800421500c830200602d40303408160215024e00040608d4030343a004215
  | 5, 4, 6 => 0xc0d004cc0a5403200013080e500003034010310035f00800406500c110040654d40310001000ab500c0d648060a54030ec010840e500c08004065554030355e00406500c0d0040664540d0447d1140652b80d060210a54030340800406500c54020012e5403004063c40e5
  | 5, 4, 7 => 0xc57004210dd428034010183c500c0d004066514570901106006500c0d158060dd4030341100434500c80004420394033800101c29500c540040605540309c0101861503411004215c54030440101993500c0d00407109403034010182954bc010195c03940309c560180e5
  | 5, 4, 8 => 0x3418018292bd4033600101837500c0d09c0101d4030352d0180b52b80d09c180194031b4013080e52b81106021039403150400045352b80d045950194030200109406500c0101c3708d4ae0344006006500c72004060dd40d02018018af500c6d0042103940304401084825
  | 5, 4, 9 => 0xc54100010015970341100406503408060061114030346017c37500c11004060554032880108429500ced098060dd40d0440101996500c08004140194031b4011080e500c2700425185403044010180e500c271805f0394030040700029500c11004cc03940302001084ab5
  | 5, 4, 10 => 0xc54384010594031502700400500c010182937140302001108ab500c080042108d40303401084d1500c0d0042108d4030041401829500c540440156540d044850b4215034240441808540315c0101805500c0d38401109403044010c000500c080042132d40d0442102c045
  | 5, 4, 11 => 0xc08004002ad403380010182350000d044451110030040614c23500c0d044bf085403020560180e53680d214b10194030340130823500ca2004420a541106006038af500c5702801019403004062a40e500c0d044010d540d0600611029500ce1020011794030340101ce45
  | 5, 4, 12 => 0xc0d09c010cd4035a8080045e50347d0201801940d044180199b500c5601829039403034110059a500c27004c205940d044180199950a054044260194036601100406500c02020010194030040708c0e500c0d00801019403004423740e500cf30042108d40303401084f15
  | 5, 4, 13 => 0xc27004066754000341112006400c010180008d411060061100e500cfa02001019403004060dc1550a00d350010194030440101c37509cad1a406039403034010199c500c010845e0dd40315001000e4500c5402001085403004000a4ab500c010183703940363c08004065
  | 5, 4, 14 => 0xc0d004b92e140328801018e4500c5402001109403150110059e500c08004251854031700800421500c080040701940304401058ab500c0d004425f540d0180b08c04500c540200114d4031501115800500c0d0200101d40d1f418018295
  | 6, 0, 0 => 0x34800440108404600c0d1180108429600c08004060840e600c0d044066880b64400303411005a1600c0d04401019a0600028034110042150a00d044080040661a003034110b406600c0d2140602c2961a0030340813406600c0d200011082961a054034110046662180315c0800406600c0d0440167c066000030340101c295
  | 6, 0, 1 => 0x698030341100406600da5044010180e600c0d0046201837600c0d1806201829600c0d264010193b600c0d004b908429600c0d16401018376690030341100421600c0d0447d00421600d61004060a40e600c0d2d80101906600c0d04401019a3600c0d02001018e963b4280341100421600c0d044450042162b80d04418018216
  | 6, 0, 2 => 0xc11450010180e600c54020010185f600c110042143c0e600c0d4ac110040661a00d0205900406600c08004180180e600c0d2004000406600c113ac010180e61900d0440101950647403044010180e60000d0bc110180b500c0d045a700406603401018210a404600c6a044010180e60000d5842f18806500c0d0207e004066
  | 6, 0, 3 => 0xc0d004210a40e600cf303411004ec600c0d020014c02161500d044010180460000d0440101971500c0d045ab0042166a8030341100406600c80044010840e600c0d044010853364400d0448500406600ced0344c18806600c0d4c4080040660000d1181113406500c5403411004b9600c0d045a900400600c0d04401085a86
  | 6, 0, 4 => 0x2b803034110042166c003034110042161a0030344d01829600c0d2d41115806600c0d004b9018426034080040610804600ced0341100421600c0d04401018656000031500800400500c57020016bc0666b803034110040661501102001018046000030341100421500c0d044080040666b468034110040666b0da03485004066
  | 6, 0, 5 => 0xc0d020d00040660342f044600040660000d044851580656b4030340800406600c0d2144c00406600c0d004420a4b862b868034110180b63692f0340101829600c0d004060a4e9600c0d0440639892600c0d2002700406600c0d044010195562180d0448500406600c01018210a40e66c003034114e00660a00d04401018296
  | 6, 0, 6 => 0xc01060060a40e6000031b4010180e500c110040603894600c0d0200101816600c0d044213b00b6000080040603804500c54584110040060000315c0101837500003034080180b500db3044010180e66c803034b600406600c0d1000147c06600c0d1f8010182963800d004060a404600c0d04401019b1600c0d0200602d336
  | 6, 0, 7 => 0x34800440110804600c0d004066e429619003034080b406600c08004061080e600d74034110180b600c0d6e01100406600c2f044010180e62180d1180800406600c0d045b700406600db60341100406600c0d04401019b56034a4044010180462b803034080180b600db40341100406600c54044010180e600ced034080180b6
  | 6, 0, 8 => 0x6a803034111340660000315001000295584110040603804600c2700406038cf600c0d044010182966f003034110040666ec03044010180e63b40d0447300406600c0d6e80800406600c0d044450044262b80d0441801842600c110180b03896600c0d4c4010182960000303411004c2500c0d0200602d01600c0d020010189a6
  | 6, 0, 9 => 0xc110180b0393b600c0d11840004066034080040600004600c270440101861600ce0004060a40e6190541181100406600c0d02001158066000030341113421500c0d2140101823600c0d044081340663680303411134066034111806201804603401018420a40462f4030340800421600c11004060389e66f40303408004066
  | 6, 0, 10 => 0x190030346b00406600c0d200111f806600c0d021be00406600c0d0180b4cc29600ca4044010180e600c0d340010182961a003044010180e600c0d020600040666b4030340101829600d2015011004006000ae044180180e500003034c600406500c110180b3980e600c110180b03861603411004210107660000326c08004065
  | 6, 0, 11 => 0xced0340602c29600c0d0443e00406600c575840800406659003034111fc06600c46044010840e600c0d0040605829600c112140602c0e60000101829038045034110180b010e3600c80044011080e6000030340602c29500d34034110180b600c9f0340800406670003044010180e600c0d04401019bf60000903411004065
  | 6, 0, 12 => 0x1a00d0444d01804600c5470c11004006190030342d01829600c01018420a40e600c540440106000600d420344c00406600d20034110180b600c0d5846201821600c0d708110040662b8030340602c29600c0d044080840b600c110040646c0e636803034110840b6034110042103804600c0d3f41100406600c0d04401019c16
  | 6, 0, 13 => 0x3b4280344c00406600c0d004210a4dd6034ad044010180e600c0d04401019c7600c0d04401019c6600c08004060000e600c0d1182700406600c0d02001019c5600cfa044010180060440101821038046000280344c00406500dc40341100406600c0d0180b40429600c0d004060a49a600c0d044060840b600c11180620180e6
  | 6, 0, 14 => 0x3411005cc018046000031501100416500c0d04401085cb600c0d045ca098066218030340800421600c0d100010180e600c0d0440129c2160000302001018ab500c11005c90180e600c54034400180b6000030349900406500c0d2d40800406600c0d044450040062b80d0441801800621c03044010180e672003044010180e6
  | 6, 0, 15 => 0xc0d0440109406600c0d0440173806619003034111fc06600c0d04401019706368ed0348500406600c724981100406600003034112c406500c570340800421603401018000a4046368030340815806600c0d7341100406600c0d0045601829600c0d0444d01829600c0d0040608c74600ced034990040662f40303401084296
  | 6, 1, 0 => 0xc0d7441100406600c0d04401019d0603531044010180461a0030444d0180e600dcf034110040665f8030341100406600c9f0340101829600c0d044c600421600c570200101821600c0d044010183c600c110200109406600c0d6f80101829600068034111980b500c9b0341100421600c0d180010182960000d09cad004065
  | 6, 1, 1 => 0xc0d2d80800406600c0d04401018fb6000032f8010180e5000540440100004500c0d044c30040663680309c010180e636803034b600406600dd203401018296000032880101829500c1100406038e9600c0d11c0101829600c720340800406600c0d09c010180e6000030344c00406500c0d0442102c2962c00303401018296
  | 6, 1, 2 => 0x190030346700406600c0d044620193b600c54044010940e600c111f8010180e62b8030344c004066000030341142006500ce0034110180b600c0d3f41113406600ced0344c00406600c0d00406108dd600c0d0440614c0b6034080046201804600c11005d30180e60000309c010840e500003034b600421500c27020010180e6
  | 6, 1, 3 => 0x25c030341100421600c0d2001115806600c0d04401084ab600c0d044eb01870600c1134006038cf6034113400101804600c0d7584c00406600c0d7540101842619003020010180e600c0d2d40101829600c0d0040701823600c0d4add400406600cf3034110840b600c01018000a40e600c570200106006600c0d38411004216
  | 6, 1, 4 => 0x3b40d0440602c04600c0d021d40040660000302001018cb500d31044010180e61a00d04460004666034110040605804600c57034010842964bc030341100421600c0d0040676829636803034560182961a003034114b00660000d0440602c04500c0d04401019d9600c0d02001019d8600c0d75c110040660000d58462018045
  | 6, 1, 5 => 0x30340101823500c08004620180e600c0d044061080b600c0d02122004066000030340108437500c0d02001018376000033cc110045e500c5421408004066368030340101837600c0d5846201842600c0d384080180b60000d044850b406500c08164010180e603411180730042160000d090110600653680d04485004216
  | 6, 1, 6 => 0x6c8030346b0040660000309c013080e500ced0340101823600c0d498080040660000302001018235035610bc1100421600ddc034110040660000303401018d1500ddb03408004066034110180b40404603411004060109a600003044690180e51900d0442d018046044010184203804600c0d004060a56c600c0d04401050066
  | 6, 1, 7 => 0x570200101804500c110180b4cc0e600c0d004070a42362f40d0440108404600c11340010180e600c27004060a40e600c0d2d80101829600c0d0040677829600c0d0440108504645403034110180b60000d2280800406500c0d0443e01829600c720340101829600cd8034080040662b803034010182367740303411004066
  | 6, 1, 8 => 0xc0d044660840b62b8030440602c0e600c0d044604885f6034111800101804619003004060a40e600ced0440602c0e600c0d004060a4c563680d0440101950600c0d044061780b600c11004060580e600c0d044b60b4066000030440602c0e500c0d044607505f600c0d0447e0180e600003584620180e500c0d0444c004216
  | 6, 1, 9 => 0xd044730185f500c0d7500101829600c540444000400600c0d2008500442600c110180b4040e600c11004060389a6190030442d0180e600c5403411005a2600c11005e00180e600c0d004060dc13600c0d020010b406600c0d021df00406627c0d0440101804600c0d0040602c23600c5702001018426034116f801018046
  | 6, 1, 10 => 0xddb03401018296035e20440101804600c0d5846201800600c0d384110044262f403044010840e600c01188060a40e600c0d4880101829600c573800101829600c0d004060dc29600ced0340809806600064118110180b500c0d04401019e1600c0d0440101948600c1100406038f2600c0d04401084cb61900303411018516
  | 6, 1, 11 => 0xc0d020010190f600c0d04401018c8600c5729011004066034b50440101804600cd80340101829600c0d04401084236790890341100406600d4203411188066044010180003804600c0d4980101829600c0d4a04000406600de303411004066034111cc0101904600c110041401829600c0d044060000b600c0d58408004216
  | 6, 1, 12 => 0xc9f044010180e600c0d044061e00b600d6f0341100406600c0d020600185f600c0d2381100421600c0d1000149c066440030344000406600c116f8010180e600c0d5846201878600c0d044c30182963b4280341118806600c0d045e500406600cf4044010180e64bc030340602c29600c0d04401108ab600c0d044400180b6
  | 6, 1, 13 => 0xc570200101800600c0d0042d01829600c1100425018fb600c270040617c0e600c0d2d8010185f600c27004250180e6034080040601150600c0d09c111a406659003034110180b60a00d044010193b600c0d04401019e7600c0d2000800406600de6034010182961a00303411005a2615c0d044010840463680d04456018046
  | 6, 1, 14 => 0x34112d80101804600ced0342601829600c0d09c110180b64540d0448500406600ced2001109806600003035311880651c80d0440101804600c0d3ac060a474600c570344000406600c0d045ea00406619046044600040666c8ae0341106006600c0d4c4114c00667a4030341100421619003150110040067a00303427004066
  | 6, 1, 15 => 0xc57044010840e65900315c0800406600c0d3841100400600d200341109806636803044560180e600c547b41100400600ce004401018cb600c0d200111805f600c0d044560180e600c0d5840108429600c2700406038fb600c0d43011004ec600c0d04401019ec600c0d7ac1100406600c54034d400406609c1100406038046
  | 6, 2, 0 => 0x2b8031500800406600ced1500800406600ce00440101823600c0d0200147c06600c0d0040617c37600c0d1800617c29600c0d04401000ab600c0d0200106021600c0d044010193b6000031500800406500c0d0040643c29600c0800406038cf600c0d04401019ee619003034110180b600c540440118800600da503411004216
  | 6, 2, 1 => 0x3411004060dc0460240d0440101823600c0d7c01100406600c72044010180e600c1100406000ab6034010182901150600c0d7b4110180b600c0d7bc110042160012f034010195c500c0d0451400421600c0d604110040660341175001018046224030341118006600c570342700406600c0d200010182966900303480004426
  | 6, 2, 2 => 0xc0d7cc01018296368030341101871603526044010180461ec0d044010193b66b0030341100406600df20341100406600c570040600029600c0d004060dcfb6000030343e01823500c0d045f10180b600c0d0180b0a423600c0d584113ac066034114880101804600c112d8010180e600c0d200110b406600c0d02001018b86
  | 6, 2, 3 => 0xc01018295700e600c0d63c1100406600ced034800044261900303401018ba600c0d0440602d06619046044b600406600c570205900406600c0d0440108569600c0d0040608df460000303480004425224540341100406600c0d0445b0180b600c54020010180b63600d044010180461900315c0800406600c0d020010c4066
  | 6, 2, 4 => 0xc11488010180e600c11004060dc0e600c0d0041808429600ced034eb01829600c0d020012e40662b803034800044260000d0200108404500c570200118806600c0d045f500406600003034010191a54bc03034010182363680d02001018046508280341100406600c0101829038cf636803034111fc06600db303411004216
  | 6, 2, 5 => 0x7e8030341100421600cd8044010180e600c0d0200101876600df90340101829625c030440602c0e600c0d0200110821600df80341100406600c0d02001019f767d803034110180b600d26044010180e600c0d0bc1100421600c540440800421600ddb044010180e600c5c04401084ec600c0d0051f01829600c5403411004216
  | 6, 2, 6 => 0xc0d045fc00406600c0d020010180e600c54034080180b600ce00340108429600c0d0440816006600c1100406000cb600c0d3ac0602c29600c0d0e8110040661a0890341100406600c0d044017ec06600c570440101816600d49044010180e600c0d200011080b600c0d004060a4b8600c57034111f80663b40d04426018046
  | 6, 2, 7 => 0xc110042d0180e600d4203411004066000ae034110602152b80d0440806006600c0d020010845e6034111800617c04600c0d20011004b9600c0d0442102ce6600003020010840e56a8ae0341106006636803020010180e600c0d044eb06006600c0d04401019fe600cfa044080040667f403034110040661a00d11811134066
  | 6, 2, 8 => 0xc08004060845e603408004060a40463680d004060a40463b4280341100406600c0d04401019ff61500d0447300406600c0d0440101851670003034110042165180303408004066034800440101804600c0d0215700406621c0d044010180e600c110040600023600c0d2901100421600c0d584400040661a00303411004216
  | 6, 2, 9 => 0xc0d0460100406603411004063a476600c0d0446017c0e600d61044010840e600c5c0341100421600c0d0042601823600c0d0460000406615c110040600004600c0d0440101c0666c803034110180b600ced044260180e600c0d004b9018296690030341100406600c540341100453600c0d044850840b60000d004210a4045
  | 6, 2, 10 => 0xc111800617c0e600c0d04401019a8600c0d810110180b600c0d0440101a03600c0d044d400406600c5c0440101821600c0d020010002161a003034080180b600c110040643c0e600c543801100406600e02034110040661900d04401018e3600c0d004060a476600c0d0446018821600c0d0440109461600c0d00442084296
  | 6, 2, 11 => 0xc0d0460700406619003034b60180b6044010180e01150600c0d200061080b600c0d0440602e0661a0890341113406600c0d0440602d50600c0d004060a40e60340800406011c1600c540340602c29600c0d045ab00406600c80044010180e60b00d0440101870600c11814010180e600c110042501861600c0d58427004066
  | 6, 2, 12 => 0xd660340800406600c0d044012e4b8600c543840800406600068034111f80656c0030341100406600c270040603861600c0d0442d0180e600c54044080044262b80d0441801829600c0d0042117829600c0d044063880b600c540341100442600c0d430110840b600003004210a40e500c08004060a40e600c0d10001018216
  | 6, 2, 13 => 0xc54034110045e61eced0341100406600003034081f80650342f0440101870600c0d004060a608600c0d04401084e96034111807318806600c5402001018ab600c0d100010600660007b0341100406500c27214010180e600c570341115806603411004062e004600c540341115406600c0d0207300406600c0d0440101c296
  | 6, 2, 14 => 0xc0d0200182406600c110051f0180e600c0d04462019046190030340800421600c11004180840e600c0d04595004066034080040617c04600c0d0040008429600c0d09c010182161a0030340602c29600012034110040651900d118110b4066035610bc1118806600c0d0447e004216368540348500406600c0d044063b00b6
  | 6, 2, 15 => 0xc540341100400600c6f0341100406600c0d3506000406600c540344c00406600c0d09c0106006600c0d0445b0190462f403034080040661a0030341115406600c11004062e00e603411004b901804600c0d4c411004216828030341100406600c0d584111f806625c0d0440106006600c0d02001018dd600c0d04456019a26
  | 6, 3, 0 => 0xc0d044010187960000d044010189d500c080040617c0e600c08004250180e60000d1000101804500c0d1cc010182961a00d2140800406600c0d4ac110180b600c11004530840e600c0d044063f00b6034110044208404600c0d4ad6118806600d660340101829600c0d7540800406600c0d0200118821600c5404408004006
  | 6, 3, 1 => 0xc0d1000101842636803034110180b6034110040603804603411004060120d61500d0440602c046000030356118821500c0d584081880666a803034110180b6830030341100406636803035611880660341182c0101804600c0d0442102d3360000327c0800406500c0d4c4080180b600c0d09c01018c26000030347e018295
  | 6, 3, 2 => 0xc0800406038fb600ced034110840b600c6d044010180e6034110042117804600c0d8381100406600c540200109806600c11004b90180e64400303408004066034010185f0a40460001100421038045044080040603804600c5704522004066368110040603804600c570440101837600003034110840b500c0d044080180b6
  | 6, 3, 3 => 0xc110040603876600c0d044010849a600c11004420840e6024030340101829600c5403401018d1600c0d0200101a10600c0d004060a4dd600c0d0440101a0f600c540340101823600c5702001018fc62b803034110845a62b803034110840b61a0030344c00406600c0d021ca00406600c57498110040661900303401084296
  | 6, 3, 4 => 0x315c0800421500c0d020060580b600c0d7540101829600c0d004620842962b8680341118006600c5703408004066000030340815806500c540440100029600c0d130010191a60000d04418018af52f4030340101829600003100010180e500c0d04401019cb600c90034110040660000d09c0101804500003034ac004065
  | 6, 3, 5 => 0xc0d584620182962b803034081800660000303401108dd500c0d200010984260000d044730180b500c0d30c060a4b8600c11004211780e600c0d044c600406600c9b0440800406600c010185f0a40e600c01094060a40e6844030341100406603411004000840461a00d0440602c04600c540440602c0e600c0d09c01018426
  | 6, 3, 6 => 0xc0d7280101829600ca203411004066034114840101800600c0101829038fb6000030340101c235000031c8080040650000309c010180e500c0d10001018006440030340101829600c0d02001019a2600c0d0200602c046044010182903804600c0d0440602c29600c573b4110980661a0030340101823600c9f03411004216
  | 6, 3, 7 => 0xc0d020600180b600e130341100406600c0d044015640660000303401018c5500c27004690180e600c540901100406600c012e41401829644003034110b406600c0d8480800406600cf3034110180b62b80309c010180e60b00d5841100406600c0d3841100406600ced09c010180e600ced034b600406600c57034111805f6
  | 6, 3, 8 => 0xc0d2d8010180b600c570200101829600c0d3840800416600c0d004060a615600c570340101829600003034560182954bc030341100406600c0d0461400421600c1102001018ab600c11004061d40e625c030341100406600c0d04401018ab6000030341129c21500c11004000840e600caa034110040661a0030440602c0e6
  | 6, 3, 9 => 0xc0d0445601821600ced03401018376035610bc1100406600c0d044012e4dd6860030341100406600c0d85c1100406600c0d20011005a2600c0d38401018166000030340101837500c57034110b406600c0d09c0101800600c0d044ea00406600c0d0440101a16600c0d004060a5776034111807300406600c270040602c0e6
  | 6, 3, 10 => 0xc720341100421600c0d0444c004066000030341130c0651a003034112fc06600c111cc010180e600c0d00406688296000033600800406500c0d0180b0a404600c0d4c44c0040662180d0205900406600d66044010180e6034110040637404644068034110046662b803034010183762b803034600182960000304401050065
  | 6, 3, 11 => 0x3411004061c00460000d0441801844500c0d02001084ec6044010185f038046044010940603804600c0d0040602c37600c0d1800602c29600c0d044250180b600c0d0461a00406600c0d8640101829600c0d09c690180e6000030447e0180e500c27044010840e600c0d044010199d600ca2044010182961900303440004066
  | 6, 3, 12 => 0x341100406198c86190970341100406600c0d09c0602c0e6000030344c0180b500c11004063740e600c0d04401018cb600c0d0440132806600c0d0440602dd0600c0d2007d00406600c0d1000118806603561044620180460341116c010840465f803034110180b600c0d0440186c06619003044010840e63680d214010189a6
  | 6, 3, 13 => 0xc0d0440101a1c600c0d0440108437600c0d58408004066190030342700406600c0d36c2700406603411728010180461912f03411004066000033b4080980652f403044010180e600c0d004210a55c600ced0344c0180b6044010180e3ec04600cf304401018ab600c0d0440602cfb600c1102001018cb60480d04401019046
  | 6, 3, 14 => 0xc27044013080e62180d04401018046035312280800406600c0d4981100421600c11020010182363680d2146000406600c57020010185f600cd60341100406600c0d04401018d1600ddb0341100421600c0d0440187406600003034081805f500c0d0440101823600dd5044010180e600c11004620840e600c0d04522004216
  | 6, 3, 15 => 0xc0d0461e00421600c0d0200602c37600c0d004213b029600c5403411004e26354ed0341100406621c110040603861600c540348000442600d61044620180e615c110200101804600c0d09c0118806600ced044d00180e61a0031500800406615c0d0440101804600c080040603861600cd80341100421600d2004522004066
  | 6, 4, 0 => 0xc0d0446001892625c0d0440101906600c0d0200101821687c03034110040663680d2d48500406600c0d044010b421600c9f0344c0040666b0ae0341106006600c0d04401094ab6034111cdd400406600003034080b406500c0d1306000406600c11728010180e600c0d04456018426000030340602c23544003044010180e6
  | 6, 4, 1 => 0x440641181100406600c57044010180e600003044560180e500c0d0440101a21600c9f0440101800600c0d0462000406600c0d2d801019a1600ced0341109821600c5403411004ec600c0d58401018296000033b42601829500c7203411004426000030343b00406500c113400602c0e6454030341115806600c0d0442102d046
  | 6, 4, 2 => 0x2b803044600180e600c0d0451400406600e26034110040660000304401000ab525c0309c010180e600c0d89411004066000030346b00406500c010182903861600c0d890110180b600ced044260182160000d0440101865547403034110040661a0030348000442600c0d04623004066000030346017c29500c0d0440101a226
  | 6, 4, 3 => 0xc0d3840101837600ddb0341100442600c0d02001018536000030341116c5a500c5403411004fc600c0d0445601800600c0d044010197d6000030342d01829500c0d02001084296034110042101150600c11004066880e600c0d2001100421600c110180b03804600c0d044010190b62b8030346b0040660a05403411004066
  | 6, 4, 4 => 0xc0d200080180b641c570341100406600c0d8a00101829600c0d0442d018216590032d41100406600cf30340800421600c111800602c0e600c0d89c080040661a00d5841100466600c0d0040608429603401018291d004600c0d0440602cc8600ce00340800406600c570440100021600cfe034110040660b00303411004066
  | 6, 4, 5 => 0xc5c04401018ec600c1100421038cf600c0d8a8110040663b40d0200101804600c0d0206009806600c540341100406603411180730185f6000030346d00406500c720440101800600c544c40800406600c0d044063993360000d0447d06006500c0d0440101a296590030341115806600c0d044010199e600c0d04401019696
  | 6, 4, 6 => 0x190032d41100406600c0d09c01018cf600c27004260180e600c0d2d8010980664bc0d044010195c600c0d0040608d6c636803034110190b600d030340800406600c0d0200101892600c0d0440147c21600c0d020010184268b003034110040660000303462018705034800447300406600c0d0062b01829600c5404408004066
  | 6, 4, 7 => 0xc11004213b00e600c0d0440602c61600c540200101816600cf30340108429600c0d0440602d3b600003020010180e500c0d0462d00406600ced0442601842600003150080180b500c270040608c0e6190030341115806600ce00340101829600c0d0040614c296000030346700406500c54034080041664540303408004066
  | 6, 4, 8 => 0x3b40d004060a404600c0d0042601837600c0d18026018296000031501100453500c0d43001018dd600c0d20011004426000030341100407500c0d0440101a2f600087044010180e500c0d2000602c29600c0d0200117c2162b803020010180e600c0d2901100406600003020010845e500c0d020010185e600e2e03411004066
  | 6, 4, 9 => 0xc080040602c0e6000030446017c0e500c0d0040624829600c0d090111800664800d0440101804600c0d00406108296000031701100421500c0d044012e42161a00d118110180b61a12f034010182960000d0442d01804500d61044010180e600c5c034110040666b003034110180b600c0d044010191a63680d04401084046
  | 6, 4, 10 => 0x3680d20085004066000030344000421500c0d1000800406600ced0344c098066454030340101829600003034801080b500d200341147c06600c0d0463000406600c0d0442d01842621c030341100406600c08004060dc23600c0d0200101800600c0d004060dc236000030440109461500d030340101829600c0d045be188066
  | 6, 4, 11 => 0xc11020010840e600c0d0ec01018ab600c543f4110040662f40d0440106021600c0d044010840e600ced0442601800600c54034110840b6590030340800406600c0d0040617829600c0d430110180b600003004060a40e500c0d0440602ce361904658411004066000b00340101829500c0d0223100406600c0d118080180b6
  | 6, 4, 12 => 0xc0d2d80161406600c010180b0a40e600c0d0200602c0e600c54034110042561900d044850180b6000030342700421500c54100010180e600c0d09c0800406600c0d8c81100406600c0d0180b0a4b8600c0d2004c00406600c11004060840e60000303411018515000030442d0180e500c0d0045f0842962b803004060a40e6
  | 6, 4, 13 => 0x34800440602c04600c0d1180602c29600c0d0442d01800600c0d044d0018cf600c0d100010182961a003034110840b600c0d37811004216190030340800406600d42034110180b600c0d04460004e2600c0d0440101a33600d420356118806600c0d88c0101837600064118110b4065454680341100466600c0d00406000296
  | 6, 4, 14 => 0xc11004210a40e600c721500800406600c0d2000101823600c5409c010180e600c0d0455a01842600c0d7b40800406600ced034084c0066590030340101829600c0d2e40602c29600c0d4c41100406600c0d044013080e6034111cc010180e68d4030341100406600c0d0440108634600c0d0440602c51600c0d8c401018296
  | 6, 4, 15 => 0xd660341100421619003034111805f62b803150110040066c0031501100400600c0d8e01100406600c0d8dc111800660000303427004c25036360440101804640c0d0440101804600ce0044010180e600c110040614c0e600c5404401018fb600c0d09008004066190033b411098066000031501100400500c11004063080e6
  | 6, 5, 0 => 0xc0d0200101906619003034010182961a097044010180e600c54034111080b600003034111f821500c0d044081f806600c0d0180b0a40e600c0d044064480b600c800440602c0e62ec030340101829600ca2004060a4b8600c0d0447300421600c0d09c010182968e8030341100406600e390341100406600cf3044010840e6
  | 6, 5, 1 => 0x8f0030340800406600c115fc010180e600c720348000442600c11004062480e600c0d044010189a600c11004061080e600c0d8ec1100406600c0d0440178006600c540200101837600ce1020010180e61a00309c010180e62180d1181100406600c540340101837600c54044010000b63b4110040603804600c11180260180e6
  | 6, 5, 2 => 0xc0d020015d806600c0d0040608cb860000315c080040653680d214010180e600c0d200112fc06600c0d100010185f600c0d0900101829645403044010180e600c0d45c1100406600c0d7b40101829625c03020010180e62b80d04401018c8600c0d04401084dd60000d2381100421500c0d6e81100406600d03044010180e6
  | 6, 5, 3 => 0xc0d130010180e600c0d004060a506600e3e034110040666900d0448500406600c9f0440800406600c0d0447e0182961a00d8dc110040661a0030340101837600c110045f0840e600c11004250840e600c0d2011400406600c0d3d0110040662b80315c0800406600c11004061780e600c0d7541100421600c110040603a3d6
  | 6, 5, 4 => 0xc0d8dc0800406600c0d7881100406600cd8034800044266c8030340800406600c1100421038fb600c0d044ce00406600c0d09c010185f600c57020010180b6440030341100421600c0d2012600442600c0d09c0109406600c0d0440602c956000032881100406500c0d044260193b600c0d0444700406600c54034110000b6
  | 6, 5, 5 => 0xc0d0057601829600c118c4010180e6034110180b03804600c0d8100800406600003034e100416500c7203411004fc600c0d0441f00406600c0d09c01018fb600c460440602c0e64bc03004060a40e600c11100010180e600c0d044ac00406625c03004060a40e600c11004060000e600c54044060000b600c0d004b9018236
  | 6, 5, 6 => 0xc0d02001018e2600c0d0040608c0e600c0d4300800421600c0d8fc1100406600c0d004060a4e4659003044010180e60000309c0101800500c0d02001018cf600c570440800421600c0d020010195c600c542000800406600c08004260180e600c57034110042166c8033b411098066000030341115821500c0d04408158066
  | 6, 5, 7 => 0xc0d8dc0101829659064118110040666c8030340101829600c0d0440101c23600c57034080180b600c720440800406600c27044010180e600c540343b00406600c0d0442102c04600c72034110040662b8030341118021600c0d04401108dd600e400340101829621803034080180b6000860345900406503411004060109d6
  | 6, 5, 8 => 0xc0d0445601829600c540200147c06600c5404401000ab600c0d0440101a41600c0d8100101829615c0d044730040660000d04401198c850341116c0101804600c0d044600840b619003044010180e600cdb044010180e600c0d0180b0a47066c803034110b406600c0d02001018ec600ced04426018e260000309c690180e5
  | 6, 5, 9 => 0xc24044010180e62b80d044601cc06600c573801100406600c0d0440101837600c0d4300108429600c0d384110180b600ded044010180e600c57044010185360000d0448513406500c0d044066840b600c0d004060a4cf600c0d4c40101837600c01098060a40e60000309c0602c0e500003034b60180b500c0101829038cb6
  | 6, 5, 10 => 0xcd80440800406600c0d90c11004066440030341115406600c0d0464200406600c0d20011004ec600c0d02001018fc600cd80341100406600c0d0440602cab600c0d49811004066000030348000512500c573cc11004216698030340800406600c010182908c0e6000280341109806500c0d1a8010180e600c0d00406388296
  | 6, 5, 11 => 0x30340800421500c110040603978600c573840800406600c110040603906600c0d004060583766a80303408004066000030340602c37500c0d004063b029600d20034d400406600de60341100406600c0d91411004066034110040601244600c0d5241100406600c0d45cb600406600c570340602c2964bc03034110180b6
  | 6, 5, 12 => 0xc0d5841100421600c0d0440101a476000033b41109821500ced04408098066024030340101823600c540440109800600c0d438110040660341118006010e96368570348500406600c0d20011004fc62180d2140800406600c0d0440602d0462b8030340800421600c0d0440101a46600cf409c010180e62b9a403411004066
  | 6, 5, 13 => 0xc54034012e42962b9b00341100406600c0d0440602ccb600c110042103861600c0d020010181362b8540341106006600c54020010180e600c0d020010845a600c0d020010840b600c0d004063f029600c0d044081805f64540303411005a2600c11005760180e66a803034111805f6190460440101906600c0d920110180b6
  | 6, 5, 14 => 0xcf30340800406639c03034110040662b8030340108429636803034110b4066924030341100406600c57044010180066c803044010180e600c0d09c0101861600c0d0440602c236000030340108429500c0d0200101829600c0d005120842966a8030340101829600c0d2001100406600c570344c0040660000d02073004065
  | 6, 5, 15 => 0xc0d0042102c29600c0d0446017c29600c0d04460018af600c570200109806600c540344000421600e4a0341100406600c0d200011080e600e04044010180e60000d044601cc5f500c5702001018cb600ced0442601829600c540341100512600c0d0ec110040661a003020010180e600c0d0440101952615c0d0440602c046
  | 6, 6, 0 => 0x340800406010e9692c03034010182960000d1cc0101829500c0d020060840b600c11004063880e600c0d0446b00406600d0c044010840e61a00303411018526190032d8010180e600c80004061080e600c570340101823600c54004060a40e600c54020014c006600c0d0042116829600c0d0440101954600c11004065700e6
  | 6, 6, 1 => 0x90340101829500c11004420386161a003004060a40e600c0d0200109406600003020010185e500c0d0442143c0b600ce00341100421600c11004063b00e600cf30340101829600c0d044010c406600c0d044eb0180b6034111cc010182164800d044730040660000315008004165930030341100406600c570440602c0e6
  | 6, 6, 2 => 0x3004060dc23500c0d0446201870600c0d3840800421600c0d93c0800406600c0d2d8010b406600c0d0464e0040663b40d0440108404600c0d0446009821600c0d004063fc296000031701100406500c0d02001018fb600c0d1b41100406600c0d044012e406600c570901100406600c0d004060ddd8600c11934010180e6
  | 6, 6, 3 => 0xc0d044010180e66a803044010180e600d31020010180e62b803034400040660000d0200602c045454030341100421600c0d02001018af600db3034110180b60341100406011b1600c5403440004426000033b44c098065034111800101865600003034400040650340101829010e9600c11004063f00e600c0d04401084926
  | 6, 6, 4 => 0xc722000800406600c8009c010180e600c11004065540e600c9b0352d0040661a003150110040062b803044010840e600c110040003861600c11020010845e600c0d20001108dd6440031500800406600c0d044010845e600c0d1300101a50600003044010840e500c11020010180e600c0d004250182962f40d04401060066
  | 6, 6, 5 => 0xc0d0442601904600c0d5840101823600c08004060580e600d200344c00406600c0d09c011a406600c57150080040662b8030342700406600c0d93c01018296034111cc010184260000309c0800406500c0d004060a4fb6000030342700406500c0d0465200406600e510341100421600c0d100010180b6035610440602c046
  | 6, 6, 6 => 0x3044013080e500c0d118110840b6000111cc010180e54bc030340108429600c0d0444000421600c54034400040060000d0180b0a404500c0d004060a4af6190033b40800406600c0d0452c00406600003044d0018cf5000033781100421500c0d1300101821600c110042102c0e600c0d3781100406600d62034110180b6
  | 6, 6, 7 => 0xcf3044010180e600c0d5a808004216034110182102c04600c0d3840800442603411728f500406600c0d00414018296590030341100421600c541000101800600c0d020010982166b0030341115806600c11004060a40e600c0d09c010180b600c0d20001018376034fd044010180460341100406011c1600c0d04631004216
  | 6, 6, 8 => 0xc0d0041801823600c0d0440101a55600c0d02001018446591660341100406600e5403411004066000031500101837500c0d04401084f76034111cc0101800600c0d09c1100421600c0d00406084236190890341100406600c570348000442600c0d02001018c8600c0d384010184261a00315c0800406600c0d94c111f8066
  | 6, 6, 9 => 0xc0d7940101829600c11004250180e600c0d09c11004c260000303401018e4500c0d0200101923600c0d004060a4c8600c0d0043101837600c0d004210a423600c0d1300101842600c0d3840800400600ced0340818806600c0d0901100421600c0d7b41100421600c0d004060a548600c0d04401018dd600c0d04401019686
  | 6, 6, 10 => 0x34110180b24804600c0d04401085066034110184202c04600c0d0447d18006600c1100406038fb600cfa0355600406600003044260193b5440030341100406600c0d0440195c06600003130010180e500c0d020590180b600c0d3844000406600c0d04631004426036565841100406600c0d0200101861600ce003401018236
  | 6, 6, 11 => 0x1a00d04401198c86000110180b03804500c1100406038af60000309c01018fb525c03044010840e600c1100421038ab600c0d0440101a58600c0d0040610823600c0d044d00180b61a00d04401018e3600c11004b905006600c0d0200116006600c54584080040666b0030340800406600c0d0040611029600c0d10001018ab6
  | 6, 6, 12 => 0x2b80303411180066000030040608c0e500ce0004060a423600c540340800421625c030342700406600c08004060dc0e600c0d004060a461600c0d4300800406600c0d02001018e3600c0d004060dc0e600c0d1300101800600c0d044015d821600c570440800406600c0d0200108569600ced0346201829600c5703411004066
  | 6, 6, 13 => 0xc0d0440101843600c0d0040600023600c540200106006600c0d045be0180b600c0d0440101999600c0d0461900406600cfa034080040666c8030341100421600c0d84811004066034110180002c04600c57020010181666b0030340101829600003035560040650240d004060a423600c540200101821600c0d58480004426
  | 6, 6, 14 => 0xc573cc1100406600c540340108429600c270440101800600c01018370a40e600c0d04401084cf600c0d044010855c645403034112fc06600c0d4300101829600c0d004060a4e3600c0d1f40800406600c0d10001018d1600c0d044010199b600c0d0204500406600c0d8101100421600c0d384110041661a00303408004216
  | 6, 6, 15 => 0x3034080040652b80d2001106006600c27044690180e600c0d09c0101823600c0d0200101912600cfa0340101829600c80020010180e600c0d2000106042600c7215011004006034116a40101804600c0d9681100406600c1100406038c8600c0d09c01018cb600c0d9640800406600ced0452200406619003034b6004216
  | 6, 7, 0 => 0xc0d0040701829600c0d004b9018b8600c0d044b60180b600c0d1f401018296190030341101913600c0d0440101975600c540200101842600c0d1140101829600c01018000a423600c11004061100e62b803034080040661a0030340108429600c0d200012e429600c540340800442600c0d04401084ec600c0d3ac18018296
  | 6, 7, 1 => 0xc0d0440196c06600c5403401108296000030340101829500c5704401018fb6000ae0341111406500c0d0040644829600c7215c0800406600c5709c010180e600c80004060a40e600c0d045d40180b600c542901100406600c1100406038616035312281100406600c0d2001100512600c543800101829600ced044620180e6
  | 6, 7, 2 => 0xc570340101837600c541000800406600003200011080e500c0d0462800406600c540344000406600c0d0465d00406600c5402001018006454030348000442600e5c0341100406600c0d004b90a4b860000309c010186156b003044010180e62b8030340101829600c0d0440800421600c54034080040066a80303411004216
  | 6, 7, 3 => 0xc0d0440108429600c540340100029600c540342700406600c542001100400600c01018292e00e66900d0440101804600c0d045b7004216034110065e01804600c54044010840e600d0c044010180e600c1100406038e3600c0d0200105821600c0d1b4010180e600c57020010183760352b0447300406636803034080180b6
  | 6, 7, 4 => 0xc012e4060a40e61a0970341100406600c111f4010180e600c11114010180e6368030340602c29600ced034010183c61a003044010840e600003034c600421500003020010940652b80d044180180e600c540040600029600c0d044010197a600cfa044010180e600ce0034110040661a0030344000406600d7903411004066
  | 6, 7, 5 => 0x30341118044500003044010180e500c11004064480e600c540440800416600c0d584b60040664bc030340800406600c572000800406600c540341100416600c0d02001018ab6034110040640404600c110042503861600c0d0457f00406600c0d384080040661a003034270040661a12f0341100406600c0d045be098066
  | 6, 7, 6 => 0x33781100406500c570440101861600c0d0055901829600c0d0442d019a1600c0d04401084fb600c0d3840101829600c0d09c010840e600ca20340101829600c0d585d400406600c11004690180e62b803044010180e600c0d0440109421600c11020010185e600c0d0440101982600c54044011080e600c0d044010185e6
  | 6, 7, 7 => 0xcf3034110045e600003034e100442500c27004180180e625c11004180180e60000d0442102c04500c0d02001018cb6034110200602c04600c0d04401084af600c0d0465f00406600003150400040054bc030340101829600c0d0444000406600c5403401018e4600c0d004060a4ab600c11004060dc23600c27004060840e6
  | 6, 7, 8 => 0xc0d36c1100406600c0d04401018f7600c540341115806600c27044080040662ec030341100406600c27004063080e600c0d200015d842600c0d09c1100406600c0d0040608437600c0d09c013080e6000030340108423500c0d0200101823600c0d02001084376000030041401829500c0d5a80800406600c54044010000e6
  | 6, 7, 9 => 0xce1044010180e600c0d020010197d600c0d20008004216000033800101823500c08004060a423600c27004061080e62b8570341106006600c0d004060a423600c57020010180e600c0d7b411004066000030350c004ec500c0d004060a4cb6034110180b0a40461a1a50341100406600c0d0466000406600c0d00418018376
  | 6, 7, 10 => 0xc720344000406600c0d04401018e4600c540340800406600003004060dc0e500c27004060000e600ced0341118821600cd80200101842600c0d0200101969600c57004060a40e600c0d4980101842600c1100406038ab600c110042501800600c544981100406600c0d004061083768f0030341100406600c5404401018376
  | 6, 7, 11 => 0xc0d2000800442600c2704401018fb6000030040600023500c6d00406038616000ae0340806006500c0d0040600037600c0d4ac115d8066000033e8080040656b003034110042166c8030341100406600c11004060399d600c0d2000108429600e4003411004066984030341100406600c0d0040617c2360000315008004215
  | 6, 7, 12 => 0xc0d020010840e6000ae0341801829500cfa0341100421600c0d04401018ec600c0d0455600406600c0d004210a4b8600c110061d0180e600c110040608c0e600c11004068700e600c540200101829600cdb09c010180e600cd80344000406600c540340101829600c0d63c1100421600c571501100400600c1100406038cb6
  | 6, 7, 13 => 0x3034012e4b850000315008004425
  | 7, 0, 0 => 0x368033b40d04401019c00000030341100421500003034110200101986400c0d04401098067000da00c0d044010198001500d04401018046001aa00c0d0440101980000c0d4c40800406600c0d2001100406039c000008903411004065000030352b0440101980303411004060a47470000303411004063f180315c0d044600040671a0030341100406085c0315c0d04401018047
  | 7, 0, 1 => 0x68034110040601180000c0d9881100406600003150110040603980000c0d044010845a600003034110042102d80303411020010180b736803034110040602dc0000c0d020010181660000000c0d0200602d4031500d04401018427000ae00c0d044010858ae00c0d04408004067368ae00c0d04401019c0000ced0341100421600ced0341102001019daa2b80303411004067
  | 7, 0, 2 => 0xc0d0180b0a540303446044010180e700c540341110001019c001a003044010180e60000303408180010198031500d04401018007000033cc0d044010199151a003034110040672b80303411004060a5c033b40d0440101829700003034080040601180000c0d0440101829600003035610440602d86800c0d0440101842700c7215c0d04401019c000000d04473004065
  | 7, 0, 3 => 0xc0d130010194034800d0446000406700ced0341100406199c6400c54034110040670000303460004060a58030341100406084047000030341100425019800000da034850040651a0030341100406001c0000c0d004060a40460000d04401018043a58030348004401018dd700003034110182102d803035610446000406700003034fd04401019803034110040602c297
  | 7, 0, 4 => 0x3044d00040603986800c0d044011880670000000c0d0040608d40000c0d0440602c92600003034110184202d80000c0d0200101837600000034110180b01140000c0d04401018af61906800c0d04401019c0315c0d2001100406700c0d3841102001019c0000c0d93c1100406600c540341100462019c0000ced0344c0040660000303411004063ed80000c0d09c010180e6
  | 7, 0, 5 => 0xc0d04401098060a5c0000c0d0440101844600c0d0440101800011c0000c0d2000800406600c570344604401019c0000c0d04401018c8600003034110180002d80000c11004060380460000303411004260858030341102001098067368030341100426019d2f00c0d04401018297000030362404401019800034111800101804600c0d0440101842011c00000030440602c0e5
  | 7, 0, 6 => 0x6803446044010198006b0030341100406600ced0341121401019c0303411004060850f70000303480004060a58033b40d044010193b700003034110040618580000c0d044010193b60000000c540200101940019003034110180b600c0d044010182908dc0000ced0341118806600c570341100406039c0000c0d045a900406600c0d045be00406001c030356120011004067
  | 7, 0, 7 => 0x3034080040603980000cfa034110040660000303401018292e180315d6603411004067000031500d044010858031500d04408004067368031500d04401019c0000c0d4301100406600003034110040638d80303480044010600670000303446020010198033600d044010184270000000c0d2000110946400c0d044600040676b0ae00c0d04401019c030348004401018217
  | 7, 0, 8 => 0xc0d5841100406039c031500d0440101829700003034012e4060a5800690030341100406600003034111f4010198003b4280341100406600003034111140101986800c0d0440113406700d423b40d04401019c0003480044010180460000303446004060a580000028034110040650006800c0d0440108586800c0d04408004067000035080d044010199aa1a00303411004067
  | 7, 0, 9 => 0xc0d0440101821039cae00ced03411004067000ae00c0d044010198006c003034110040661a00303411004060a5c0000ced03411004066000031500d04401109800000030341100406500003034010182903980000c0d020014c006600003034110040644980000c80044010180e6454030348004401019c03034460440101821719003034112d801019c030348004401018427
  | 7, 0, 10 => 0x3034110200602d80036803034110180b60000d044010180e01180000c46044010180e61a003034110040617dc0000c54044010180060000d04401018041d980000c540341100400600c0d1181100406109c03035310440800406719003034110042d019c031500d044010185f71a003034fd04401019c0303411004180180e700c0d2001100406001c0000c0d04401019016
  | 7, 0, 11 => 0x3034e10440101980000c0d04401019a160000000c270040603940315c0d5841100406700003034110180b0a58da00c0d044600040670000326c0d044010198da00c0d0440115806700c0d1181100406001c0000c570340800406600c0d2001100462019c03035610440101870700c0d0440101842039c030341102001018167190030348004401019c0000003034110840b5
  | 7, 0, 12 => 0xc570341100418019c6800c0d04401018c8700c0d09c1100406039c0000c0d0444c00406600c570341100406085c00035610bc110040660000000c0d004060dd4000341118073004066000da034112140101980303480044015d80670000315c0d004060a58004bc030341100406636803034b504401019c0025c03034110040660000303411004062ad80303411004060000e7
  | 7, 0, 13 => 0xc0d5841100406085c0000c0d02001060066000036940d0440101980000c57044010180e60000303561004060a580000c0d0200101821600c570341100406109c0015c0d0440101804600c0d045ca00406109c0000c0d0440101823600c0d04408004060ddc0303411004620180e700003035610200101980000c0d04401018cb6190030341100406039c0000c0d044061980b6
  | 7, 0, 14 => 0x33800d004060a5803034110041801821700c0d20011004060a5cae00c540341100406700003034080040610980000c54044080040664406400c0d04401019c0000c54034110040660000303401060060a58030341100406038cf75900315c0d04401019c0000c0d0040608429600c570341100406001c0000c0d2001100421600c0d2001102001019c0000c0d04514004066
  | 7, 0, 15 => 0x3034080040600180000c0d044601880660000303401018420a580000d61044010180e600c570341100462019c0000c0d044850180b62b86800c0d04401019c0000c0d20011004426001c000c0d0440101980000c0d290110040660006800c0d04401019800000ae0341106006500c0d5841100406109c031500d044010180b70000000c080040603946400c5703411004067
  | 7, 1, 0 => 0x6400c0d0200101980000c11004180180e60000303401018000a580000c0d0447e00406600c0d044012e4060a5c03035610440101878700c0d0440101821179c0000c11004060840e600c0d0440106006109c03035610440101800700003034110042103980303411020010180e700c0d200110040617dc0000003004060a40e500c0d04401018292e1c6800c0d044010180b7
  | 7, 1, 1 => 0x190030341100406085c0000c0d044010189a60000304401018420398002b803034110180b60006400c0d004060a580000ced034110180b600003034110040605980000003034110180b500003034110180b4cd8031500d04401018ab700c0d0440106006001c0000c0d020011880660000000c540440100140303411004060a40e700c0d0440800530019c0000c0d4c411004066
  | 7, 1, 2 => 0x190030341100406109c6800c0d044010980670000315c0d0440108580315c0d0440800406700003044010180003980315c0d04401018fc700c0d044010180e3edc031500d044010980670000327c0d04401019803034110046201821700c0d044010185f039c0303411004250180e70000000c57020010194033b40d04401018047000bd00c0d0440108580000c0d00462018296
  | 7, 1, 3 => 0xc0d4ad6104401019c0303411004620180070000000c0d02001085403035ed044010180071a0030341145001019c6400c0d04401018007000033600d0440101980000c0d4981100406600003044011880603980000c0d0440101837600003034010182957180315c0d0440101829700c0d0440118806109c0019003044010180e60000309c110040603980000c7203411004066
  | 7, 1, 4 => 0xc0d58411004060a5c0303411020010182170000315c11004060018ae00c0d200110040670000000c0d004210a540000c0d0200101829600003034800440101986800c540341100406700003034111800617d803034110040603861700c57034110040617dc0000c0d5841100421600c0d5841102001019cda00c0d58411004067000033b40d044260198030341100406084ec7
  | 7, 1, 5 => 0x303411004060398033800d044010182970000000c0d1000101940000c0d0440110821600c0d0440800406109db2190030341100406700c0d5841100406199c0303411004180182970000303411004b901980000c0d020010185f600c0d04401018210a5c0000c0d04401018b86000030341100418085803034110200106006700003044010180e33d80303480044010180b7
  | 7, 1, 6 => 0xc0d2001100426019c64368030341100406700c0d04401018000a5c6800c0d04460004067590da00c0d04401019c0000c11004060a40e6000030341100400085803034110200101800700c0d04401018420a5c03034110040602c0e70000000c0d09c010194ae00c0d044010180e700003034110042117980000c0d0040617c2960000000c110042103940000c11020010180e6
  | 7, 1, 7 => 0x315c110200101980303411004620182970000315c0d04401019800000030341115806525c030341100406039c0000c1100406038fb60011000c0d0440101980000c110040617c0e600003044010940603980000c0d754110040660000303411004620858030341102001188067368030341100462019c031c85403411004067000bd00c0d0440101980000c0d04401018dd6
  | 7, 1, 8 => 0x30341102001085800000030340101829500003044010180e18580000003034111805f50000000ced044260194031500d0440147c067000ae00c0d0200101986800c0d200110040670000303411004213b1800000030340800406500c540348004401019c0000c0d04401019a2600003034110180b0118002b803034111800662b80315c0d04401019dac00c0d58411004067
  | 7, 1, 9 => 0x2b8030341100406109c0000c0d0440101892600003034110040610980000c0d3840800406600c57034110040632dc6800c0d044010180e7000033cc0d0440108580000ce00341100406600003034110040614d80000c0d0440108429600c0d04408004060a5c031500d044010180e72b8030341100406085c0000c54034400040660000303411004060858002b80303401018296
  | 7, 1, 10 => 0x190033b40d04401019c0315c54034110040670000303427044010198031c80d2001100406700c0d044010185f0a5d1000c540341100406700003034460440602d8004bc03034010182962b8030341100406001c0000c0d0444000406600003034110040600180000c0d0440117c216000ae00c110040603980303411020010185f700003034110040617980000003044010180e5
  | 7, 1, 11 => 0xc540341100418019c0000c0d04401018ec600c540341100406085c6400c0d04401019a17000030350c0440108580000c0d20001018426000031500d004060a59b22b80303411004067001b200c0d0440101980000c540340800406600003034010182908d803034804981100406700003034240440101980000c0d7b411004066
  | 8, 0, 0 => 0xc0d044010180e600c0d2001100406600003034110180b51a0030341100406600c540341100406600c0d0440109806600c0d044010180b62b8030341100406600ced03411004066000030341100406500c0d0448500406600c0d044010185f600c0d04401018296000030341100421500c0d044080040663680303411004066
  | 8, 0, 1 => 0xc0d0440101800600003044010180e500c0d0440101842600c0d0440106006600c0d044010182160000303401018295000030340800406500c5703411004066
  | 9, 0, 0 => 0x303411004065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ed7f6f36979653fc0fea0007f6ffff8090c12f090e528ddc3007800
  | 0, 1 => 0xc788e8f07b01f5f84fe0a0ee777a1ad7223c03f015fff8e9ac00f000
  | 0, 2 => 0xe52f29200070003ed0f6f3847e0a3690965fff8292c78f1e02c40b46
  | 0, 3 => 0xe528dfdc128090dad8223e52f0b1f698965fff8bd6f848e0ae528090
  | 0, 4 => 0xc7bf1f5e008c0837b79f5f848c083840e0a3ec0f6ac96869af848165
  | 0, 5 => 0xe7a8090369060ae528c98fff8293dd583c3c7881c03870e1ffd68090
  | 0, 6 => 0x3ff0ffffed8f6ff118885ced876fc128090f848e0a3ff7fff3127890
  | 0, 7 => 0x84760afd68fdee298c293860e1ec7af1f0c78f1e50127090fff8fff
  | 0, 8 => 0xf848e0af848000f7bf9f53690944084060a0687160c02f010c68f160
  | 0, 9 => 0xe52f0b0096769ae5289d4c50f1c0f95fe8ff7b89d43fd0fefe52f2b3
  | 0, 10 => 0xffcffeae5281d0e528ddcfedff6fcff87ff1ad762b1ad7202c13f095
  | 0, 11 => 0x2400944c84860a2407f6ff94fe8aed68fdec128498c008000e528090
  | 0, 12 => 0xc78f1e036900000007d6dffffe9ae7afc98c5081c00690165f7bfdfd
  | 0, 13 => 0xfedff6af7b8dfdc79f1e50007165c78f1c0c7af1f4c5281d4ffff9f5
  | 0, 14 => 0xf84fe0e000796526909652020c1cf7b8090ffdffef1ad7e2f1850203
  | 0, 15 => 0xe528dd8f7b8ddcc7881c00ac7222fff80b1c00f000f848e0a2687964
  | 1, 0 => 0xfff81f5ffff090c788080f968090ffcfe8a37b09f51847202f79f9e5
  | 1, 1 => 0x1ad7021cfe8090f84fe0ae528dfcc10f080e528090fff89d4c78f1c0
  | 1, 2 => 0xfff81f507b00901ad70210680160dfdf1e00287020fff8090fedff4e
  | 1, 3 => 0xfd4ffca07b01d40007d6cfff82b3fedfe0a0000e0fc79f1e1c5281d0
  | 1, 4 => 0xe128c982407944f848e0ae00fc083d70fdff85fe0f3870e3fc78f1e0
  | 1, 5 => 0x7223fff8ddcc7b8090c40f1400120090f84ff6a3ef0f7ffff89f5
  | 1, 6 => 0x7021c78f080f84f000c7bf1f53850e0ac52f1d4e528fdffff8895
  | 1, 7 => 0xe5289d4c7bf1f0fff869af7b8090fff8fdf3870f7f3ef7f7f3010805
  | 1, 8 => 0x776ac10f0803870e1ae5281d4f538ddd0697165e528fdec78f1e4
  | 1, 9 => 0x5201d4e7af1f0c00f160f968e9a003001536b7975e5289d4000060a
  | 1, 10 => 0x3847f6fffefffafff8090c78f1e00697f6fe528fde3970e9fe7b8dfd
  | 1, 11 => 0xfff82b3c84f60a086061a06b0175f7bf9f5ffff1f03697165fecff6a
  | 1, 12 => 0xffff0b11ad0000fd78fdf3850e0f0007e0a3407944f69f965f87fe1f
  | 1, 13 => 0x7e0a0297021fd6ffdec108080fd78fdfe52fdfc0000d4cf84fe0a
  | 1, 14 => 0xc94868a3ed7965e7a8090e7bfdfdf96fe9a07a01f43860e1a3017f6f
  | 1, 15 => 0x3017805ffffffff84f800368796007801e0fd6fe9ac128498fff81d4
  | 2, 0 => 0xffe80900000165fff88900840202fc4ff4e3ed796512970210007d4c
  | 2, 1 => 0xc968090f7bf9f5e528c9ccfef7fa1ad7020fff8091fff869ae7b8dfd
  | 2, 2 => 0xe7afddcf7b8090ffff9f5c78f1e01ad7367f978e9fffefe9afffffff
  | 2, 3 => 0xe408d4cfff8293fff8dfdf96809027b09f53af0e3f1ad722207a01f0
  | 2, 4 => 0xc408140f00f800fd4ffcee7a8dfcfff8ffff00fc08f528090fffffff
  | 2, 5 => 0xfff8e9ffd6ffdac68f000e528fdef7bfdfdfff8c983ad7e2be7afdfc
  | 2, 6 => 0x3ad7a27c7a8090c78f1e0fadfe0a1847202fff89d5e52fddcc008000
  | 2, 7 => 0xe528fffc7af1f51ad7000c5281d002900211ad70000847f6fe528890
  | 2, 8 => 0xc28f020fff8fff3ff00903840e0fc5285d8ffefffef528ddcf84860a
  | 2, 9 => 0xf87fe1a0007d6c3ed72231ad7f6fc00f1653697d6dc7b81f53870815
  | 2, 10 => 0xc008000c50f08007b71f503b00b1c7b81f502b0035ffdffef0007160
  | 2, 11 => 0xf7b8090c69f165c96809038700100297f6fe5281d03877e1fc7bf1f4
  | 2, 12 => 0xc28f000ffc8080c68f140ffffffa3870e1ffacfe2ae7afdfc3ff0e9f
  | 2, 13 => 0xf84ff6fe528fde3af0f7f30008000007f4ec96f69ac0080000290165
  | 2, 14 => 0x2000c08e5089c40130095fadfe2bc78f1e1ffdffea000762b1ad0223
  | 2, 15 => 0xe7b81f5ffff292096069affffe9a3970fff0020010ffcffca07b01f5
  | 3, 0 => 0xe7a8090fff8090c508080c78f1e0ffcffea084060af79f9e50687000
  | 3, 1 => 0xcfcf7eae528090303781534109453870e1ec79f1e51857f6ffd68ddc
  | 3, 2 => 0xfff80900007f6ff52f8903870e1fcfc87eaf538ddc3860e1afff8fde
  | 3, 3 => 0x37b01f5c7881e007901e53ff0e9a00072023ed7b670007020f84fe2a
  | 3, 4 => 0xe528ddcffff090fd68ddcffff1f00000e0a3697160369780007b01f5
  | 3, 5 => 0xe508dc8ffffc98fff8c98ffffdfce848e0affffdfdf69fd6dc96869a
  | 3, 6 => 0xed68fdeffdffef0960292ffeffdeffcf1e0fffffde0007965ffff890
  | 3, 7 => 0xe0ff52fddcfff8090ffff9f4ffff9f5f7bfdfd2420d5ce00f000
  | 3, 8 => 0x7b0fff0007000f84fe0afed8000f69fd6d0007000fff81d0
  | 3, 9 => 0xfffffde3ed7b67f84f8003697f6fc128498e7afdfc37b0090fff81d4
  | 3, 10 => 0xf78f880f79f9e5e7af1f0c78f1e037b79f5f878010f50f9c41ad7223
  | 3, 11 => 0xc00f0003c70f5fffffddcffefffefedf96536908050007f6a2520ddc
  | 3, 12 => 0x86061afd7ffdff878e1ffffffdeffcffeec78f9e50000160c7881e0
  | 3, 13 => 0xc7af5f80ff07fff78f9e00030e1fe40f944f7bf1f0fff8090ffff1f5
  | 3, 14 => 0x3697000ffff0b0e538ddd3840000fd78090f85fe0b3697965e00f800
  | 3, 15 => 0x10008007b01f0ffff1f0c7880803697965fff8498f86fe1effcffea
  | 4, 0 => 0xf7bfdfd1ac7222e7a8dfcf79f1e0000076ffd6f1d0e00fc08f78fde8
  | 4, 1 => 0x203f84fc080007800fff81f0e52fdfdffff9d4e4089443010000
  | 4, 2 => 0xc78ffea087061f3870c1cc5081c0fedfd6de52f090ffffffe0000f6f
  | 4, 3 => 0xffffdfced6809037979e507871e03ef0e1ff7afdfcfd78e9fffff890
  | 4, 4 => 0xf69f000fecf160e68fd6cf79f9e5fff8fff00000050840202f00f800
  | 4, 5 => 0x840202ffefdfced68fdefffffff36b7d7dcfcf3e20000000fffffff
  | 4, 6 => 0xe7a8ddcc78fdecffffdfdc9684980ff03f7f84fc08f79f9e5c00f000
  | 4, 7 => 0xf79f9e4fffffff0400144ffffddcf7bfdfdffff1f0ffcf9e0f7afdfc
  | 4, 8 => 0x2020000021f79f9e00007160f79fdedf7bfdfc187061bfefff7f
  | 4, 9 => 0xe78fde8f00f800e7b8090ffffdfdfff8c9cfd6f9d4ffffc98dfcf3e2
  | 4, 10 => 0x3ed7b67f7b80901850e0fffcfde8f7bfdfcc78f080f96fe9a0407140
  | 4, 11 => 0xc78f1e03697d6dc78f1e0f86fe1a3697965f79f9e5f69f9653870e1f
  | 4, 12 => 0xe78f9e4fff8090c68f160
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb606900b60690001800e0000bffffff4000fffffffa40addcb606900
  | 0, 1 => 0xff8401f01f00fffe0ff00b67691f5bf5223fe7ff1ffff4000fe0ff00
  | 0, 2 => 0xa401200b6069000000000b6069000000000fff5223ff8ffe0edf3b23
  | 0, 3 => 0xa40adfffff4000a5fad23a4000004809600fff7b23fe0ff00a400000
  | 0, 4 => 0xfffffffa40ad00b7f69fffe0ed000000000000000049f96fffe040ff
  | 0, 5 => 0xff84000b60d6ffa40ad00fff4003a47adc3ff8ffe0007001ffe04000
  | 0, 6 => 0x1f00ff480960049896e0480960049f96fffe0ed00b7f69ffb7f69ff
  | 0, 7 => 0xb606900a40addca5fad23000001cfffffffff8ffffb7f69ffa40addc
  | 0, 8 => 0xa40ad00fe04000b606900b60690049f96ffb606900fe7ff1ffe0ff00
  | 0, 9 => 0xa401220b7f69ffa402900fe0ffc0ff8ffe0b60690001800e0a401223
  | 0, 10 => 0xff8ffe0a40adc0a40ad00fe0ff0049f96ff5bfd6ff5bf5200fffffff
  | 0, 11 => 0xa4029004809600a40bfffff8ffe0edfbfff00084dcfe04000a40ad00
  | 0, 12 => 0xff8ff00b604000000addcfffff00ff8ff00a40adc00000000b60eddc
  | 0, 13 => 0xfe0ff00b60eddcff8ffe0000bfffff8ffc0ff8fffca40addcfff6900
  | 0, 14 => 0xfe0ff000002900a402900000001cb604000ff8ffe05bf523f0070003
  | 0, 15 => 0xa40adc0b60eddcff8edc05bf5223fff4023ff8ff204809600b606900
  | 1, 0 => 0xfff4000fffff00ff84000fff4000ff8ff0001f00ff5bf5223ff8ffe0
  | 1, 1 => 0x5bf5220fff4000fe06900a40adfcfe0ffc0fe04000fff6900ff8ff00
  | 1, 2 => 0xfff40ff01f00005bf40000000000fffffe05b85220fff5220fe0ff00
  | 1, 3 => 0xfe0ffc001f00dc000bffcfff5223fe0ff00000001ffffffe3a40addc
  | 1, 4 => 0xa40addcb606900fe04000fe0ff0000700dffe0ff00007003fff8ffff
  | 1, 5 => 0x1223fffeddcfff4000fe0ff0001f00fffe0ffe0007001ffff4000
  | 1, 6 => 0xff8ff00fe0ff00fffffe00000000fe0ffdca40addffff4000
  | 1, 7 => 0xa40adc0fffffe0fffd6fffe04000fffeddf00700ffb67691f0000000
  | 1, 8 => 0xbfffff8ffe00070000a40addca40addcb606900a40addcff8ffe0
  | 1, 9 => 0xdcb606900fe0ff0049f96ff007001fb67691fa40addc00096ff
  | 1, 10 => 0xbfffff8ffe0fe04000fe0ffc0000bfffa40bfdc01f00ffa5fadff
  | 1, 11 => 0xfff4023fe0ff00007001f007001fffffffffffffe0b606900fe0ff00
  | 1, 12 => 0xfff40005bf4000a40addc0000000000bf00b606900fe0ff00fe7ff1f
  | 1, 13 => 0xbfff5bf5223fe0ffdc49896e0a47addfa40bffc000addcff8ff20
  | 1, 14 => 0x49896e0b606900b604000ffffffffffffff01800fc007001f000bfff
  | 1, 15 => 0xb606900fe0ff00fe06900b60690001800e0fe0ff00a40addcfff4000
  | 2, 0 => 0xff8400000000fffff400049f1223fe0ff00fff69001204000000bfdc
  | 2, 1 => 0x49f0000ff8ffe0a40ad1cfffffff5bf5220fff4003fff4000a40addc
  | 2, 2 => 0xff8ffdcfff4000fffffe0ff869005bf52ff49f96ffff8ff00fffff00
  | 2, 3 => 0xa40ad00fff5223fffedfffe04000a5f29ff01f003f5bf522001f00ff
  | 2, 4 => 0xa40ad00fe0ff00fe0ffc0a40addc49f96ffb60ed00b604000fe0ffdc
  | 2, 5 => 0xfff401ffe0ffc0fe0ff00a40bfffff8fffcfff40005bf5223fe0ffdc
  | 2, 6 => 0x5bf5223ff84000fe0ff00fffff005a05200fff6900fe0ffdca40ad00
  | 2, 7 => 0xa40adfffffffff5bf5200a40adc001f00235bf400049fbfffa402900
  | 2, 8 => 0xfe0ff00fff40ff01f0000000001fa40addcff8fffca40addcfe0d600
  | 2, 9 => 0xfe7ff00000addcfff522301fbffffe0ffffb606900fff40ff0070000
  | 2, 10 => 0xfe0ed00fe0ff00b7f69ff01f00ff49f96ff01f003fff8ff00000bfe0
  | 2, 11 => 0xb7f4000fe0ff00fff4000007000001fbfffa402900b67691fffffffc
  | 2, 12 => 0xff8ff00ff84000fe0ff00fffffe001f003fff8ff20ff8fffc01f001f
  | 2, 13 => 0xfe0ff00a40addf01f00ff0000000000bfdcfffffff480960001f00ff
  | 2, 14 => 0xa40adc001f00fffe0ff00ff8ffe3ff8ffe000096ff01f0023
  | 2, 15 => 0xa5f00fffff520001f00fffe0ff0001f00ff007001fff8ffc001f0000
  | 3, 0 => 0xfe04000b674000a40ad00ff8ffc0ff8ff000000000ff8ff00b606900
  | 3, 1 => 0xff8ffe0b604000b67691fa402900007001cfffffff007bfffa40addc
  | 3, 2 => 0xfff4023000bfdcb606900007000049896e0a40addc0000000fffffff
  | 3, 3 => 0xb7f40ff49896e001800e001f00000001200b6069000001220fe0ff20
  | 3, 4 => 0xed8bffcfff6900fe0eddcfff69000000000b606900b60690000000dc
  | 3, 5 => 0xa40adc0fffff00fffed00ffffffcec0bf00fffeddcb60ed0048096dc
  | 3, 6 => 0xec0bfdcfe0ffc049f12ffff8ffdcff8ffe0fffffdc000bfe0fff6900
  | 3, 7 => 0x96ffb60eddcfffed00fffffe0fff69fffe0ffdca40291cfe0ff00
  | 3, 8 => 0x498122001f00ff5a05200fe0fffffe04000fe0ff00000bf00fffedc0
  | 3, 9 => 0xfe0ffdcfe07b00fe0ff00b60ff0049896fcb60eddcb7f4000fff40dc
  | 3, 10 => 0xff86900fe0ffc0ff8ffe0b60edc0b6069dcfe74000fe0ffc05a05200
  | 3, 11 => 0xfe06900a47291ffffeddcfe0ffdcfe06900b604000000bfe000000dc
  | 3, 12 => 0x796fffe7ffdfa47ad1ffffff00ff8ffe0ff8ffe000000e0a58ade0
  | 3, 13 => 0xff8fffc01f00ffff8ffe0007001ffe0ff00b60edc0fffd6e0fffffff
  | 3, 14 => 0xb606900fff5220a47addf0000000a470000fe7ff03ff87b20fe0ff00
  | 3, 15 => 0x1800e001f00e0fffedc0ff8d6e0b7f6923fffc4dcfe0ff1cfe0ffc0
  | 4, 0 => 0xb7fedff5b85220a58adfcff8ffe000096fffe0ffc0b60ed00b60edc0
  | 4, 1 => 0x3fe0ed000002900fff40e0a40addcfff6900a40ad000000000
  | 4, 2 => 0xff8ffe0007001f007001ced8bfe0fe0ed00fe0ff00ffffffc00000ff
  | 4, 3 => 0xfffeddcedf0000b7869e0b7869e0b67401fb60eddca47001ffffff00
  | 4, 4 => 0xfe0ff00fe06900fe0ff00ff86900a5fadff000001f0070003b606900
  | 4, 5 => 0x4801200ff8fffca47addffffffdcb60691cfffffe300000ffb67eddf
  | 4, 6 => 0xff8eddcff8fffcffffffc49f84dc49f12fffe0ff00b60edc0b60ed00
  | 4, 7 => 0xff8ffe0ff8fffc0000000fffffdcff8eddcfffff00ff8ffe0ff8fffc
  | 4, 8 => 0x12230000023ff8ffe00002900ff8ffe0b60eddc007001ffe7ff1f
  | 4, 9 => 0xff8ffe0b60ed00a5f0000fffed00fff401cfe06900fffed00ff8ffe0
  | 4, 10 => 0xb676903ff84000007001fff8ffe0ff8fffcff86900fe0ffdcb606900
  | 4, 11 => 0xb606900b60eddcff8edc0fe7ff1fb60ffe0ff8edc0fe0690049f123f
  | 4, 12 => 0xff8ffe0fff40fffe06900
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 611 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 611 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 611 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 611 then wireAt i else 0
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
  | 4 => 13
  | 5 => 421
  | 6 => 882
  | 7 => 140
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xedd29004cbf2de12c36275faac520a3b8c9fc0a6891920eb771fcdfa717583e25323cb9e2af0910825e8330d25d6751508c4963e
  | 5, 0 => 0x14ef6d5d14979c6113c8551e137fdc2e137f62aa13254851131b24161302088211fb318c11c10441110dfe4110a500a11014abf00e948be70e5db60b0e337b750e1b78620e10540d0e02e0420de49ecb0d23b8f40d16c0800d1520d30cfd36fe0c661d1c0c4fb3330b3efbdc0b151dae0afe54800af1ee9b0ae59d170ac925d60aba712b099f7e6609514c550931cbc5092c71850890203c085a11a606af195806ad2f3106a82eea064eeaf806318c7c05b9a97b05a5c9fe058fe465058d2d53048f4c1d0485df1f047dcff404048be2039ccd3f035bd33d0352af9702a14a29023a23f00233be07020ea61701bc694801154d8a0102cd450062d542001b2aee
  | 5, 1 => 0x2c8ca88c2c5759af2bfcf0a82bf6e8582abe70ae2aaf00af2922d55628bcc5ee28506c1527f0917b27e0fd6727a2493e26d76f3a268a70622616d80625bcf4cd259ffa402471e6292437fe9323b5633f230353b722fdb30c22af921b2278a65f21ebc3e221cebffc2176ef002154ba42213a579c20267d321ff901af1f90ead11f25df601e2cc11c1e076ed51de106f91d7bf2fe1d426b0a1c94475b1c8009fc1c50a1dd1c06dd681b8af34b1b83d2401b4295471b3427011b03a2cb1aed2ec71a3c7ed01a32480419fcdcbd19e7544c19a50bc119893b2718130cb317c851ae17c5b2fb17a808b1177f280d164c431c15a72f98155e654c1504bf4314fc7d89
  | 5, 2 => 0x48bd2ea748a411eb489d5c8948125bea46cd4e5746c7b96845c08e9445bf42a245b854ac4558234c43e30276438aae08436feb96431baac9431ad2e341017ee440dcb9833fb3f4ee3fa6a6d53f6bed2a3e46cf5b3df3dec13c76a36c3c449c073bc697f23b9875283b7733f13b576e793a5b7fbe3a0d062439e087ec3919476c38c18f443879e34d3860498238553b723791cd4d36e24eb736ddca483686bf23362a5f5635a2d593355bd4183558dba3354d569d352b0958342fb0ee334e8f0632b2b4b1329991773284bc69327e1b303129dbab312744ec31184f0830c0beb330bef30b30a93f8c2fb5958f2f9f757d2f2513772eb85db72dbb67192d0d4cd9
  | 5, 3 => 0x665f90e96586604765229d056512f8d364a1136764394c8964365e75642dc54a6428210963c74da86351d3b362924457626d2e2c6210518f610d32875f9de47a5f40a30b5f2bc7d75e81c4ba5ce9e2115cbf5d9b5cbd8ade5bfa2c215bd0ab345b92d7155b041cce5a5d08b45965b14a59648c8c5935f2d85911057258b9c6725871f73b5819f6e95819d31857af7263573bf77357056aad561661ac550b8fea545a67825412393c53a8910d536476375313bf9c52e6c858526e9da251caa898514780c1512c8a4f51067025509d790b500522014f17e9ed4e6429e24dccf6a54dbb12004d2a72e04c36cc234bfa63a54abc2ea64a9328344910760848bf26e4
  | 5, 4 => 0x8cc3cc0f8c322c8f89ee26ae8978ac5e8960e17d88d0e107870c732e86ecae1386d32491868e0434867ce0f0865bda6d86462b72861e76c285f6070084df740184a2964c848c1280847fb15d83eadeb983829c1482de14728271cca981920a2d80fe78ee7ea3af097d9e18997bff01ff7bde9db27aa5c0ee79b9ac0d7960e902791561cb78fd1a207659bd9375d782a173386e557328d06572a770b8728d54bd714600ca71306ec5700c22a26ed965846e5fcfdd6d7b1e896d20bcd16c93ca6d6bbb02ca6b6a5fa76a3bd29b6975327c6943448268f8300268e6b76c68c3edda6887653c682f94406813567f67ccd0a666eaf36d66dfd91c66867d1f667f8b2e
  | 5, 5 => 0xc77ac788c59f0ba7c472b8adc27b7ae8c1fd1e16c0c8c626be6de82ebd4c0727bc9aaea5ba53a68cb99cb93cb9926905b8dc38a8b7eb53d6b6e29392b69ed70bb554eda3b46b391db40e9a12b2be0e22b1ac5793b17d4467add12035ad97e301acf24c17acb4746aac966fd4abfbfe3fabf840e2ab0c0137a7950685a790cadfa674ab1fa60e9317a4a36e67a420773fa40718afa3d7e886a1003f569ee3a3869ec2abed9e6f539d9e5c61f79bcdf1409bc65c799babb7c19ab1d18097f4705597ebc51b976eff3e96841438954fc74a940fa6d69293d432928514f2921b42a1917d68a391070d9c90cee5ab8fdd365e8f6cddfe8e1187bc8df3fe068dd36d3d
  | 5, 6 => 0xfed4d303f86ce161f4ab8b9ff1d35688eee8c22eee366514ee17fbf9ebcb2193eb8d48c3e688f6dce3c764f5e25df9e8debc6972de3e5751de36a013dd4d27fdda4d1225d9814edbd846155dd83b562ed827e1c6d7e2e9ecd74d75d2d241e63fd21456d5d1ae4adad0e58430cf943277cf80e868cea007ffce3d01cecc33711ecb17515ec918f6c6c8cee48ec7e706acc7e2ccb5
  | 6, 0 => 0x9dfeacd09ca2f7909bd602109981bec0984048b097b22780968ea900931a3dd092674080923517c08480d060815841d07d4066807baffa207a6a24307956c2107471150072f58de072d68fc07239e3706c7cf5b069e79d906922bef066da5f0065d7da3064b0def0628cfec05ebaddc05c60ffd05c2e5b805b9a97b05ae651205a428b6058d4978057e6b8d0577dcef0574b3cc057104a105616d1d055822f205427a1e05361b0c050d3e68050397dc04720567044b1edc040d34e704048be203d375ba03c82c0a035bd33d03015179029534ea028140a001e1643001b7983601a36c19012b00940101d65e00f369cc00edfc5c007b96ce005fddb900345dfa
  | 6, 1 => 0x16a08a2a1673e0431618cf0f1603506515f1ee1115e1e69c155fd3b714de6d0414960e581458fb21143f18e614356161140cbb9b13c84880137fdc2e1348d9f8130e9c1412a2c9fe12550207122d947911fb318c117b9b0a112d08c5112563e611245d8e1111d7a31108d4d810cd3776101459470fe424b40fcc8af90fb8b96f0fb15de10f6cfc360f65f3c40f2a314a0ef839870edd2cae0e88dd680e77035d0e3b6a980dbaa2400d955a9e0d8a78630c70a7320c41349c0c3ad85c0c2e373e0c1d021b0c1405810c0820c50bf8e2700bde243f0bc014940bbbcef60b31ea9b0b0c4c850af1ee9b0ac925d60aba589b0a6f6a620a57a28a0a5425c509e86dfb
  | 6, 2 => 0x2278b91d22583b17223e853c223807c621eaa55f21de4b0821c873e221c36011219e33fe214af3d720ada2c32091f630204879842038078e20125633200b068d1fed9efe1fe04fd21facb8561f9e12291f98cae31f6d56951f612e861f2a5c971ed32b121e5d74471e1cfc8a1e1a2fba1d7aa6631d3667181d27567b1cd0dba81c8009fc1c7437ad1c66ecb51c4bbf9d1c353e581c1f2c001c08c3c71bd883b61b9a2bbf1b6569cf1b130ee71b0c39401afb959e1ad032d31aa0064d1a74ad3d1a6a4a2b1a0df80019e066be195a4f7b194a533e194269d718f93ce418f440f118dd5d5318d5e846186b39701829c0f017fa5bd417b9864b17b23e18176b1a41
  | 6, 3 => 0x2d3fc5182ce3197e2cd3ec302ca97c632ca2685e2c999f432c8ca88c2c66de412c478f282c2ba6c32c06f89e2b85c7ea2b7c8cba2b7765592b505de72b4d31872b13ed9b2ad6e9632ac37c4c2ac1145c2a9948692a00f71729ea8bf929e43aaa29c39fc3298e8cde2966ff6c28cdfb6928c866bf28bd821a28b930c128a676de285ab59227ff330127b91a122739cf1e27256a472723b5532723449526efd9e426e19bf92699049126631afb25cf3be725bcf4cd256ed3c325631d91255da87e25157a3825149b1824d7fee224c565e92445cec3241e75d0240ebd1623edfdc723e2980523c08c0923625ab62312c33d230353b722b7863222a6255a229797a2
  | 6, 4 => 0x37916e36376b27823763c8813740918037397a4e3719e91336febbfb36dcd79e36b08dcd3645a90036305869362a5f56361c2e5e35f894c035745e4b3544dd9d35368836352182433511a85734cad06c34bc754634b01af6349e05c7348c76163443f9a43400e6f333d6bde433d430da33b73849331e190f32e843e632acd744329b188932510655321f1ebd31f4d5ad315cb0ff31297c9430e710b830d6ffe230b8b24330a93f8c303c473e2ff352832fddb75e2fb357da2f7931982f64e3912f5f66f32f45ac242f3d66202f3058612ecd3e5b2ea931d62e9caf902e938a252e4829542e0eac1c2e0a8cdc2db5bf032d9fe1752d8b4cfd2d699a7e2d55b0c4
  | 6, 5 => 0x44f6190744c51b0f4498653e443e8d7143f29ca543eb9c0043e3027643aa6ef0437622bc42f49d6e4299dca0428e1724424539e541da46ba41909a5e418cae34417aee894110937940ad272b401bafd9401a5ae14000f4103f84ea353f42ac8c3eeadb903ed68a613e6bd96b3e084d953e0648b63de21dbd3d95d1eb3d8289b63d6e2c573d3a40dc3d2120be3cc4f7dc3ca7f3e73c971ff33c6da0a33c16750c3c08d0233bd19a6c3b64af123b576e793b388eb53b24bc923afda5203af491993ae9ce7c3ad429363ac6721f3ab80dc43a85c5783a08527139cf7df339cc30af393df59a393b917b38bc91da386e98bf3848cab437e1f7e8379e655b3799e59b
  | 6, 6 => 0x552b9e1a5528f85954f7397e54dfc56454be25a15483fc3e5474e47a5443881a5410bea25376750453320c1552e114ba528418ab5232f5255202ca4351be5441519f5a39517596965142afcd5133291d5113558c50c82f3e50ae33c75097bce74fe91c144f956a084f64fde54f4a8af24f4222d84f3abcab4ee53b074e4caadf4e120b6b4ddb96784daafabb4d81105f4d42742e4ce2c0cb4cd37d7e4cc2d9d84c9a35324c2186e84bb3b7914ad75bbe4a9c29114a671a064a448f5a4a2491104a21e74b49f357ec49ea030f498a56104956598248a411eb484382db47407550473cbb6646ccef4046afff2546824c834672af5f45d2da7a45c9a95745812a0a
  | 6, 7 => 0x649f6744641f28df637f0924634917dd634254ed62d82a136288ca3662630fda61d226a761ad5a5b617c58f86173da806117e7fb607d672f6033e78f601f0c935f8491825f74796e5f4ea8085f32001a5ef83cbe5ef73f025eb1f9355e850c2e5e11e6f05def90a85dbd96515cbe457c5cae4a125c32f7ab5be894ac5be879b25be4493d5b9368795b88e5c65b883f5c5b16d7eb5ab09a955aae514f5a78b0445a6795f75a2de23b592498da58a468ab587f104658771c2f586daf6e58607cba58272b3458170ac157b66df357b27f57578aea2557879f0657127deb56f48d2756497eff56430671562f311655d9e04755bdcd8d55a12da25580c95555435388
  | 6, 8 => 0x734bf9ab733a260d7334067d73114db672cd03d672bae6e77217101d71cc713370bc1bad7082407770565af170491f2f6ffab5876f93bac36f7a9f016f69a0a16ecf588d6eb024076e5f70c66d5cecc86d2b11b26d20bcd16d1eafd56cee0d7a6ce311c76cd9f4b06c963c7e6c73ff6c6c605f256c512b576c0c3f446bf35fce6be2e9026bca2ef06b7e1d866b6a5fa76b27fb7d6adf9a686a3bd29b6a1d3b9669fab0fc69ef469569d8b9f969b4314e68e12d1968c366726886623a68759f9c680ad75367cd6ed1678b68cb6785e9ab6768cb32674c6b7c6728f69667243b1366e558d166cfb79666c37efb66ac327366867d1f665f90e96641537665fe5af1
  | 6, 9 => 0x857e0638852d914d852a7c47850246bf84df740184de057c84643010838f031d82e1a2fa82cc691e82582df882168d298204658181920a2d812df404810732008067d9567feb15de7fa40e6c7f841ff87f394d7f7e19b3317ddb7ec47d73d1577d62a7a17d370d857d0848827d00c8167cf4cfdc7c8fff5c7c3a39737c382e607c07fc297bde9db27bd08ab77b7f4d847b67ecf27b34c34d7b0041627abdbfc77a2ae7427a0b477f7960e902791c2e5678a1a6fc7885e18578609175785ab0c477c0a9877737bd0676a056e0767fc3f97620d9db75fbcf0775e6061675374a2f752a9aed7513a54f74740ab474661b6e7462b11d744e2b7e74335148735d5bff
  | 6, 10 => 0x9d0893a99c4036bc9beae5a29bdd201e9a52c89f99630dda9910a1f198aced7a9864ec5d9799b0bb9774e46f963cda489621ad3095efd11f95ee77e795849b02954a8ec094d83cf594bd9338934b6f31928514f2924eedca9244fbd89209cee691de7895918396a7915af28d9146b2d4907824a98ff183358f8672588f7ffa9f8ebfa1028e8150868dcbe0b08db76d598d5be2e88d2024298ceadf398cca56bc8cb21b538c6645748c43c98c8c12e91f8b84ab8c8b68b7b68b4d8a9e8b2281d78b118aaa8ad2158a8a8ceb338a23defe8a0aa942899e0870893cd5f88905058a88870dd7886df93587f06ab1870a39e186ff062b86cfcaf8867ce0f085afaf36
  | 6, 11 => 0xb6522288b57393a5b56b9880b5029f87b46b391db4218f70b3e4f620b3d64b12b3d2fd2bb3cc1514b37579e9b3172bb2b2dad6a8b282bf34b248a6f9b228b8a4b104dc88b0165ac6b010bc9faff53db3aed83f36aed0c42aae223ad8acffce0dacaf3a10ac808994ac6dc0fdac31cdf7ab1cdda1aafc0879aa848fd7aa6e6018a9fadb5ca9781364a9495659a848e060a7e86e84a63606d4a5d59cc1a568b28ba554816fa4e60e66a4b97d01a4977c21a4470ef7a42759f1a345273ba3156597a2d5fbdba2261213a1e0eebea145a79aa11cf321a1049668a0ebc566a09773739fb6d0a99f74bc289e7e1cc49e2f8a7f9dfb7ec59db35b619dae26819d50b993
  | 6, 12 => 0xd7ed9c27d7c2ee4fd733c09ad6b34f7ad67d5215d63fc7d1d586210ed439ec08d41b93ffd37ae575d2c4479fd29fc851d1577f64d0d157b6d0a61bdcd098c201cf7af00acdc57779cdc2df21cd7ea5d3cd49a348cd39c765cc33711ecc2d8388cbd8d633cb36eb97cb17515ec94b37bdc80ef6cdc70e3ce8c5d27ceac5aecc9bc5195ebac41a36d8c3cc50d2c3a8371ac396190ec38d12cec252acbcc0f6d01fc0e5507cc0e1b54cbfeb6912bfbf85dbbf677cd8becbe1cebdb0e0cfbcd533e6bc9aaea5bc09ac58bba30b7bbb77394abb5d311fba3dfd29b9ed7d79b9dfe51ab913489db8dcd071b843a17cb79df201b784616ab75b5db7b6cebc14b656a56f
  | 6, 13 => 0xff586f31fccec7c2fbcfd930fb1f86a4fae0e8cefadb820cfa2bc86ff885d502f4f98a48f386ff35f383db48f34f8eabf11a11e5f00f0d44ef56a7b3ec945826ec224d2aec06e3c7eb6f8da8ea05e76fe926e1aae7f042b8e7e1fe44e6cc669ce669969de62c6684e608eb82e4784961e36264dde2354b11e221d338e0fba812e0e21503e053340ae035ea2cdf4cd23ddf16e2f0df0dcb2cde437bd3de348b6fde26f9f0dd091a9bdbb410f6db657eb1db51547ddb48d195db303c9fda548d51d956cdc0d8f9ae1f
  | 7, 0 => 0x41596a6a40f974af4058deb63f84ea353f42ac8c3eeadb903e98d2273e8882fa3cb8f94d3c4a71d63b388eb53afeaca0384fac78342dd78033e95c0132d8cb4c32b0e35532acd744321432e1312d15c83111e8b02ffa94c52f60ded22f3d66202eaeba5f2d7d106b2d2846762ca0dbd52c66de412c4a52472ac37c4c2a888a8427ff330127f7ce23243e54b4241a32262318160b1facb8561f337dd01ec7ac1f1d13697a1c1307991af698e818e4d82f18c9ab17175bcd9e15f49f2e158fceae14de6d04140214ae117b9b0a1157e94c112d08c508df91c3084d2848075a67fa069c1e6a0628cfec060909e405eddccc05427a1e0447b54c03eda5ec0349ac30
  | 7, 1 => 0xc70e3ce8c660f9f5bf0eb150bbbc499cb73e4428b4b73b2ab0165ac6ae223ad8ad01e400ab05233caa585641a4ddf391a426fadaa30461a0a145a79aa0b0688b9dfb7ec59d85706a9c7b86cd9bc5e5059b6bd24e97097d9294891ce4934b6f31915af28d907824a98bf6bb2a8b68b7b6870a39e1853d32d1843d2398832394b5820e1937816ad5497d912c127c1933297a2ae74277af344e735d5bff70aa25dc7047c66a6ce5344867cd6ed167243b13637a6c025ee478fb5e850c2e5b7628385929e4ca58a11c4f578aea2555d9e04755659c3d54bf01675303909051d3815550cb25784eccc6904e7a1c6b4ae581bd49425546489a59ed456c5a9344ecac6d
  | 7, 2 => 0xf34f8eabf14d5bc6ee8098a7ed387f54dd291c64dad67346da56ce15d491179fd37ae575d2e049c2ced404c9ccafed12
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c103481030c1010c1024c10348101c8101c0102c4101041030e101061038410340103061010a103021010a1010e1034c101c81038410102103c010100003000000000100002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4088021884310820
  | 5, 0 => 0x48c4450440305620a809108411842541c02298a2
  | 5, 1 => 0x809e33804008802119695a80b139ab0084c00d61
  | 5, 2 => 0x3a84099c4152807188521044c8c40900c401086d
  | 5, 3 => 0x19c4c10125318cd1104310940089616404030682
  | 5, 4 => 0xce664d40aac420242600c403a40358cc04b442
  | 5, 5 => 0x38c4249a2b7982a10ce0a04492a862118013820b
  | 5, 6 => 0xcd334261080eb2228310466ac420083205406
  | 5, 7 => 0xae000344010dac4902d509a60142200c0381845
  | 5, 8 => 0x2b710aaa3080a280211842285c11109a250020
  | 5, 9 => 0x6144209c4f5946710081a904400b011144008861
  | 5, 10 => 0x300409884210d9911b270b42b0006b89b030084b
  | 5, 11 => 0x13702182b7089431086210c45100495100700806
  | 5, 12 => 0x12a05080a1821710802134411984d0ac2134aa1
  | 5, 13 => 0xd30862
  | 6, 0 => 0x38c011ac661802c08c21624200ac211a46183ce3
  | 6, 1 => 0xa56112e0102c210ac10080e06346000c230c023
  | 6, 2 => 0xa842d16520185800c4e31847a0b54580c2310003
  | 6, 3 => 0x3886948461181223dc630b22108c310046011863
  | 6, 4 => 0x8a41104e1bb84b500cc68c43190c2180e0080e2
  | 6, 5 => 0x800e10a46b180611856112c6b185a36184c30429
  | 6, 6 => 0x10c03c8c6b01c6318c621182d0bc2168d62080a3
  | 6, 7 => 0x184421c4630c4416b4014c0200802308c233142c
  | 6, 8 => 0x108052980308c0138a201806d00d473243108c29
  | 6, 9 => 0x6dc23108230b2231846100463134211a832128c1
  | 6, 10 => 0x8c012882109461098000886a78860d88070a461
  | 6, 11 => 0x8c201a82308c4b8804d10420380210b142384a1
  | 6, 12 => 0x498401882308c23185620086308c201282c00209
  | 6, 13 => 0x1086308c6d3802100e03008a01a8601846000020
  | 6, 14 => 0x1ac6b0ac0c10c40004611042609c020056149602
  | 6, 15 => 0x8d4018c430002101a031945908023bb02300409
  | 6, 16 => 0x18d6100823100c90a44308c8710803680230842b
  | 6, 17 => 0x18c20404e300140180e3305614841000c4100401
  | 6, 18 => 0x84630846318c26184cb104c15042d1842c18003
  | 6, 19 => 0x804008e230c461004003440d98c21005aa08401
  | 6, 20 => 0x50c2c084600a54208c015840010c2300c430b460
  | 6, 21 => 0x504031880c0802f08463304a118ce21c42509821
  | 6, 22 => 0x4d484000304c10c59180c101802028e70ac60
  | 6, 23 => 0x58c031a42b485ac0080000c20304223840518800
  | 6, 24 => 0x4a318d3705c1000c2208400084601046250001
  | 6, 25 => 0x400002100421000012846a080210882208d80
  | 6, 26 => 0x840000026002000046300960000512942100a21
  | 6, 27 => 0x150000588018840003442
  | 7, 0 => 0x1886100c030804208c210846318c230846218c63
  | 7, 1 => 0x8c21084230842310421084220882308c6118460
  | 7, 2 => 0xc011806018c6308461084210846318c2018861
  | 7, 3 => 0x180401806108c010802308461104210842318422
  | 7, 4 => 0x84021006108c21
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 4 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | 2 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 111 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 111 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1262 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 1248 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1262 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288))))) (range_split (range_split (range_split (range_split z5_304 z5_320) (range_split z5_336 (range_split z5_352 z5_368))) (range_split (range_split z5_384 z5_400) (range_split z5_416 (range_split z5_432 z5_448)))) (range_split (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528))) (range_split (range_split z5_544 z5_560) (range_split z5_576 (range_split z5_592 z5_608)))))) (range_split (range_split (range_split (range_split (range_split z5_624 z5_640) (range_split z5_656 (range_split z5_672 z5_688))) (range_split (range_split z5_704 z5_720) (range_split z5_736 (range_split z5_752 z5_768)))) (range_split (range_split (range_split z5_784 z5_800) (range_split z5_816 (range_split z5_832 z5_848))) (range_split (range_split z5_864 z5_880) (range_split z5_896 (range_split z5_912 z5_928))))) (range_split (range_split (range_split (range_split z5_944 z5_960) (range_split z5_976 (range_split z5_992 z5_1008))) (range_split (range_split z5_1024 z5_1040) (range_split z5_1056 (range_split z5_1072 z5_1088)))) (range_split (range_split (range_split z5_1104 z5_1120) (range_split z5_1136 (range_split z5_1152 z5_1168))) (range_split (range_split z5_1184 z5_1200) (range_split z5_1216 (range_split z5_1232 z5_1248)))))))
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
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2002 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 2000 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2002 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608))) (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)))) (range_split (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992)))))) (range_split (range_split (range_split (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 z6_1104))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168)) (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 z6_1232)))) (range_split (range_split (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296)) (range_split (range_split z6_1312 z6_1328) (range_split z6_1344 z6_1360))) (range_split (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488))))) (range_split (range_split (range_split (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552)) (range_split (range_split z6_1568 z6_1584) (range_split z6_1600 z6_1616))) (range_split (range_split (range_split z6_1632 z6_1648) (range_split z6_1664 z6_1680)) (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)))) (range_split (range_split (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 z6_1808)) (range_split (range_split z6_1824 z6_1840) (range_split z6_1856 z6_1872))) (range_split (range_split (range_split z6_1888 z6_1904) (range_split z6_1920 z6_1936)) (range_split (range_split z6_1952 z6_1968) (range_split z6_1984 z6_2000)))))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 446 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 446 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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

def isoMv_62 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (17294016159384916053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [11]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [13, 12]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129834__k11_aux

theorem PEqualNP.Outside.V_meta_129834__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294016159384916053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294016159384916053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129834__k11_aux.upper, PEqualNP.Outside.V_meta_129834__k11_aux.lower⟩
